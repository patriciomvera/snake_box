import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2690340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066832859176) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 44535120437257) (lf 131407076245678)) (node (lf 110512261111943) (lf 4058562945784431820814) (lf 62128917192781) (lf 141303956250849)) (node (lf 1237015) (lf 105015642742935) (lf 68725718605909) (lf 3244331)) (node (lf 2214846487) (lf 35738356260897) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 1044949476249731208) (lf 9445818464107210014928)) (node (lf 927837191354310790) (lf 26941055115281) (lf 114912724066449) (lf 3326211)) (node (lf 84022336846697872777953286) (lf 12819325083) (lf 794715) (lf 3178813)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 132506789388457) (lf 116557896908816))) (node (node (node (lf 1543626759) (lf 117661166649416) (lf 1543626759) (lf 1543626759)) (lf 385069) (lf 6241755149) (lf 2072789)) (node (lf 5570207763) (lf 106114751766697) (lf 51132995625029) (lf 3293461)) (node (lf 118208171532423) (lf 106115557138605) (lf 6510321697) (lf 3293511)) (node (lf 864779649745617040) (lf 117111747322053) (lf 68727060930605) (lf 123155503644696))) (node (node (node (lf 40134925950983) (lf 138552827412566) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 909391) (lf 68727664902236)) (node (lf 46732801122309) (lf 33538661834773) (lf 14430027926) (lf 3277089)) (node (lf 720660063086346376) (lf 4228341815) (lf 59930162274341) (lf 3244381)) (node (lf 99517145063557) (lf 12027664488512367419398) (lf 1080994217999302828) (lf 1966192)))) (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 43985364631560) (lf 62129856716849)) (node (lf 92919001325701) (lf 11745419407) (lf 62127843385361) (lf 1157563659344281824)) (node (lf 17044108140551) (lf 12282282134) (lf 68725718556749) (lf 3178801)) (node (lf 105014032031895) (lf 35738289143856) (lf 1071984270166769830) (lf 3244399))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 22542538801160) (lf 181425459019852) (lf 1007715)) (node (lf 44533509529617) (lf 62126769446953) (lf 123709085524113) (lf 3227913)) (node (lf 100615582834835) (lf 68723839311931) (lf 794703) (lf 3326269)) (node (lf 10625756967207516225560) (lf 55530505183301) (lf 136905372803273) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 136352864600136) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 15906513101) (lf 1745077)) (node (lf 3025491222364862709779) (lf 106114751733905) (lf 50583239802948) (lf 3227927)) (node (lf 7895918115861830975622) (lf 1135011022429913260) (lf 140752589652176) (lf 3244363)) (node (lf 29139809902597) (lf 125907571875973) (lf 13429788193594314358828) (lf 138548666662936))) (node (node (node (lf 40133852209157) (lf 138553498501216) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 16040714439) (lf 68726725247036)) (node (lf 99516071190675) (lf 32988906012692) (lf 1794139) (lf 3195173)) (node (lf 87971199090824) (lf 4228309023) (lf 59380406452260) (lf 3211615)) (node (lf 125906229436549) (lf 127007486189767) (lf 7584211047) (lf 98966650126366)))) (node (node (node (node (lf 1089541) (lf 109963242962996) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 128107132035271) (lf 62129789599792)) (node (lf 110512261177481) (lf 1450033) (lf 101553901350691461298487312) (lf 3187075)) (node (lf 47830433718279) (lf 4094124083) (lf 12839492372788973043788) (lf 3309873)) (node (lf 1318945) (lf 106115691421873) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 14631420108) (lf 811059)) (node (lf 2951695242168969052172) (lf 91882494649641645491191848) (lf 5839167571) (lf 3260685)) (node (lf 118208171548823) (lf 68723839311917) (lf 745503) (lf 3178821)) (node (lf 123705863954585) (lf 55530236715013) (lf 9150666052579048063144) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 125358553464916) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 15906480269) (lf 8389615707)) (node (lf 84672462880915) (lf 3691421747) (lf 14832804037) (lf 3162395)) (node (lf 18143619768329) (lf 4362592315) (lf 140752589553824) (lf 3211601)) (node (lf 55528894341157) (lf 1630279) (lf 139104396091621) (lf 1490998))) (node (node (node (lf 40134926082057) (lf 138553901154406) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 53331750412361) (lf 909375)) (node (lf 117108257235077) (lf 1499191) (lf 6241869851) (lf 3326245)) (node (lf 120407194820755) (lf 106115691405471) (lf 61029808365607) (lf 3318163)) (node (lf 25841275035655) (lf 127008023109831) (lf 7449927759) (lf 116558836432926)))) (node (node (node (node (lf 1409392645) (lf 131953475846196) (lf 1409392645) (lf 1409392645)) (lf 1035923583082487942) (lf 936859236700815496) (lf 141303419347177)) (node (lf 9961593105864873598982) (lf 35737416622097) (lf 132506252353743) (lf 3260675)) (node (lf 30238650327047) (lf 4228341787) (lf 123709890928845) (lf 3227955)) (node (lf 35736342749201) (lf 869299194305052832) (lf 136904835915977) (lf 86871082516496))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 7315529805) (lf 2040037)) (node (lf 1204243) (lf 132503030849705) (lf 5839151123) (lf 3178773)) (node (lf 100615985488019) (lf 11658900734477227950124) (lf 647199) (lf 3342661)) (node (lf 106113677861009) (lf 11953868503918762827780) (lf 68727060930661) (lf 105563317338136))) (node (node (node (lf 13745036271623) (lf 123159664394326) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 663631) (lf 2072701)) (node (lf 46732801122323) (lf 3691405331) (lf 47834326425623) (lf 3326235)) (node (lf 13745371906056) (lf 35738356146207) (lf 1876069) (lf 3227987)) (node (lf 10773348927599370608644) (lf 47833655336967) (lf 132507057627309) (lf 1753174))) (node (node (lf 92918464454791) (lf 3154436111) (lf 62127843434513) (lf 141304224751809)) (node (lf 954846693886673028) (lf 34088551858214) (lf 14765744282) (lf 3309863)) (node (lf 119859250970779) (lf 105015911309471) (lf 60480052543526) (lf 3309923)) (node (lf 56627600613383) (lf 1035945575865442438) (lf 132507192058031) (lf 126454441230366))))) (node (node (node (node (node (lf 155653) (lf 105564391079976) (lf 155653) (lf 155653)) (lf 10846928735012546469894) (lf 43985364631620) (lf 1974385)) (node (lf 84122371432581) (lf 11879702695) (lf 53331750395921) (lf 141303956250817)) (node (lf 17044108140563) (lf 104465886920854) (lf 53332555767885) (lf 3260715)) (node (lf 4228128799) (lf 35738356162593) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 647245) (lf 9445818464107209818288)) (node (lf 1187857) (lf 62125695672361) (lf 132506252353741) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 104466222637210) (lf 6510272591) (lf 3244349)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 136904835899593) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 3984911095072614285324) (lf 2072757)) (node (lf 1812127763) (lf 132503030833321) (lf 51132995624981) (lf 3326229)) (node (lf 118209782210711) (lf 139101174472885) (lf 6510223393) (lf 3342663)) (node (lf 1351717) (lf 112713432342661) (lf 62129722466349) (lf 125354526933016))) (node (node (node (lf 13745036271621) (lf 125359358771296) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 647183) (lf 68727664902204)) (node (lf 10182836929063844724740) (lf 29140480991253) (lf 1761430) (lf 3293473)) (node (lf 87971199107220) (lf 4228341791) (lf 59380406698052) (lf 3277149)) (node (lf 125906229469349) (lf 12027736546106405347334) (lf 1135039063399170220) (lf 2031736)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 43985364615176) (lf 62129722499121)) (node (lf 110511187370117) (lf 16040452263) (lf 62128917192721) (lf 1157563659344281792)) (node (lf 30238650343447) (lf 104465886920854) (lf 12839366271999406669900) (lf 3211569)) (node (lf 105014032031887) (lf 35738289143840) (lf 127558852591782) (lf 3285391))) (node (node (node (lf 10000375941) (lf 131953610063926) (lf 10000375941) (lf 10000375941)) (lf 26391030841352) (lf 1695949) (lf 1007699)) (node (lf 1771031555610981269512) (lf 62125695639569) (lf 132505178546321) (lf 3293449)) (node (lf 118207768879251) (lf 68723570860085) (lf 794655) (lf 3211583)) (node (lf 10625756967207516225552) (lf 42336097181701) (lf 136905372803241) (lf 131951059927056))) (node (node (node (lf 11208302727) (lf 138551887888456) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 14832738501) (lf 2039929)) (node (lf 10134659219) (lf 132504104607913) (lf 50583239802900) (lf 3277079)) (node (lf 1253401) (lf 1564735) (lf 123709823778976) (lf 3260747)) (node (lf 55528894308389) (lf 117111747289221) (lf 13429734148748914294828) (lf 1294366))) (node (node (node (lf 22541666230281) (lf 126459138850916) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 13893165199) (lf 1153060608667254972)) (node (lf 117108257235091) (lf 29140413874196) (lf 761947) (lf 3227941)) (node (lf 1269787) (lf 4228243487) (lf 1062977070777794724) (lf 3244383)) (node (lf 1026919682631049348) (lf 127008023060679) (lf 62129856897103) (lf 100066161770526)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 114912455614601) (lf 62129655382064)) (node (lf 110512261243017) (lf 35737416622121) (lf 101553901350691461298454544) (lf 3195139)) (node (lf 47832447000599) (lf 4094124059) (lf 12839492374438441812044) (lf 3326257)) (node (lf 18144022437905) (lf 106115691421857) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 13221666949) (lf 117660629778496) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 1679437) (lf 679987)) (node (lf 6493974569610265067656) (lf 91882494582086001678942224) (lf 6107603027) (lf 3211535)) (node (lf 100615582834823) (lf 68723570810925) (lf 712783) (lf 3227973)) (node (lf 106113677910161) (lf 55531042086981) (lf 9150666052579047833768) (lf 92369177608216))) (node (node (node (lf 13355901063) (lf 126458065109076) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 8707854109071898083468) (lf 8389615675)) (node (lf 1220629) (lf 3959857203) (lf 120960574849172) (lf 3195163)) (node (lf 18143619751945) (lf 35738356211759) (lf 1153045214430625952) (lf 3244369)) (node (lf 55528894275589) (lf 47834058006599) (lf 132507057823949) (lf 1572928))) (node (node (node (lf 79791760533807327459983364) (lf 138554572243056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 62127843434569) (lf 8188182590)) (node (lf 117110136316053) (lf 34638307680295) (lf 745555) (lf 3162407)) (node (lf 120409073901723) (lf 106115691372719) (lf 56631493189671) (lf 3342687)) (node (lf 56628003282983) (lf 127008023044231) (lf 7449927727) (lf 117658348077086)))) (node (node (node (node (lf 2483134469) (lf 138550545711156) (lf 2483134469) (lf 2483134469)) (lf 1035927981531652230) (lf 8560226109437932765320) (lf 132507057856721)) (node (lf 87420906365063) (lf 62126769446959) (lf 123709085573265) (lf 3285391)) (node (lf 47830836371463) (lf 4501284810151336230938) (lf 139103322218709) (lf 3277107)) (node (lf 53330676293663) (lf 1153027620231151792) (lf 136904835915945) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 131954281152576) (lf 1543577607) (lf 1543577607)) (lf 1044928033423917192) (lf 6241755205) (lf 2040021)) (node (lf 1543675923) (lf 106114751783057) (lf 6107586579) (lf 3195157)) (node (lf 118208171532435) (lf 106115557187765) (lf 12913153246644708950046) (lf 3162439)) (node (lf 123705863905425) (lf 11953940561512800755716) (lf 62129722662989) (lf 109961363914776))) (node (node (node (lf 40133315338247) (lf 125358687682646) (lf 40133315338247) (lf 40133315338247)) (lf 3020201997) (lf 7449747535) (lf 68727732019293)) (node (lf 29138736029701) (lf 3959840787) (lf 5839052823) (lf 3178785)) (node (lf 17593863946248) (lf 4362592303) (lf 59930162520133) (lf 3277139)) (node (lf 99517413531813) (lf 56629748359175) (lf 139104127590605) (lf 1835104))) (node (node (lf 110510650499207) (lf 7449468967) (lf 53331750395977) (lf 141304224686305)) (node (lf 954862087250813074) (lf 34088551858198) (lf 1810525) (lf 3326247)) (node (lf 1302559) (lf 105015642808479) (lf 56631426072614) (lf 3342691)) (node (lf 30239724199943) (lf 1646665) (lf 131407143362735) (lf 131951999451166))))) (node (node (node (node (node (lf 155655) (lf 109962437656616) (lf 155655) (lf 155655)) (lf 10847144907794660253702) (lf 360328107062231048) (lf 62129856946257)) (node (lf 92918464454789) (lf 16040468655) (lf 62128917192777) (lf 141303956119745)) (node (lf 30238247673875) (lf 12752183462) (lf 68725987057749) (lf 3309867)) (node (lf 4228112407) (lf 35738221944865) (lf 130857454854342) (lf 3342701))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 745549) (lf 9445818464106941382832)) (node (lf 26940249612297) (lf 62126769446957) (lf 123709085556881) (lf 3178761)) (node (lf 84023517546408279781031942) (lf 1548349) (lf 794711) (lf 3277117)) (node (lf 10625612834976808763408) (lf 1613893) (lf 136904835899561) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 125357748158536) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 14027432133) (lf 1876181)) (node (lf 3422740499) (lf 106114751766673) (lf 46734814781461) (lf 3162391)) (node (lf 118209782145159) (lf 139101174472877) (lf 53332555735073) (lf 3162443)) (node (lf 29140078370853) (lf 125908377215173) (lf 68726792429645) (lf 126454038577176))) (node (node (node (lf 40133315338245) (lf 126458870415456) (lf 40133315338245) (lf 40133315338245)) (lf 12684992677) (lf 14027448519) (lf 68727664771132)) (node (lf 10182981044251920580612) (lf 33538661720085) (lf 14430027926) (lf 3326241)) (node (lf 84122707067016) (lf 34638307647519) (lf 59380406698020) (lf 3293533)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 1135037413527748780) (lf 2064508)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 114912455614661) (lf 62129789829200)) (node (lf 110512261111941) (lf 16040583343) (lf 101553310987325458780586000) (lf 1157561459784024256)) (node (lf 47830836387863) (lf 1531963) (lf 12839492374438441861204) (lf 3244337)) (node (lf 720663361889681550) (lf 35738289045536) (lf 130857387475110) (lf 3309935))) (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (lf 26391030824968) (lf 1794253) (lf 1007667)) (node (lf 2951623176328392572936) (lf 62126769446929) (lf 132506252353681) (lf 3326217)) (node (lf 87421443301511) (lf 35738221977645) (lf 745559) (lf 3277119)) (node (lf 88521357598865) (lf 55531042054213) (lf 132506789159081) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 13758931085) (lf 17181909224)) (node (lf 10403094675) (lf 132503030800529) (lf 46734747664404) (lf 3293463)) (node (lf 18143619768341) (lf 35738356244535) (lf 140752589652128) (lf 3293515)) (node (lf 55528088969221) (lf 954875284611965060) (lf 13429788193594314162220) (lf 1376296))) (node (node (node (lf 40133852274697) (lf 131956697071716) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 1071971074416623758) (lf 1007727)) (node (lf 117110136283283) (lf 32988905898004) (lf 6241869907) (lf 3260709)) (node (lf 1270064574955216914) (lf 96111964126363120197550110) (lf 1892455) (lf 3277151)) (node (lf 1368103) (lf 118210990497927) (lf 7584211023) (lf 105563719991326)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 128106595147913) (lf 132507192107217)) (node (lf 7379454313395251101828) (lf 26941189333009) (lf 123709085573321) (lf 3227907)) (node (lf 30238650327059) (lf 8254890043) (lf 123709890978005) (lf 3162419)) (node (lf 35736342749209) (lf 106115691323553) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 5436448837) (lf 67076786634802)) (node (lf 7674638247921714299016) (lf 91882494649641645491191824) (lf 5704933395) (lf 3244303)) (node (lf 118207768879239) (lf 11658630518499585720364) (lf 5839118367) (lf 3260741)) (node (lf 123705863954577) (lf 46734412128261) (lf 9150666052578913616040) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 131955623329876) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 1695823) (lf 1007707)) (node (lf 29138736029715) (lf 3557187603) (lf 1761367) (lf 3244315)) (node (lf 144128933447761928) (lf 35738356211743) (lf 6913040483) (lf 3293521)) (node (lf 10773132750418941878276) (lf 56630151028807) (lf 132507057823917) (lf 1638472))) (node (node (lf 79791760605864921497911300) (lf 7449485359) (lf 62128917192783) (lf 141304224751857)) (node (lf 117110136283269) (lf 30239992635415) (lf 1007707) (lf 3211559)) (node (lf 102265185853586) (lf 106115691372703) (lf 61029808136231) (lf 3162467)) (node (lf 30239321546759) (lf 963883583378350214) (lf 13503521126143398363182) (lf 123155906297886)))) (node (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 1044945627757707400) (lf 132507057660081)) (node (lf 96217938927759) (lf 62125695688721) (lf 123709085556937) (lf 3293443)) (node (lf 47832447049751) (lf 12819341499) (lf 139103322218701) (lf 3309875)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 128108608430249) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957384) (lf 7315497029) (lf 2039989)) (node (lf 1812111379) (lf 132504104607919) (lf 12470404365078758055954) (lf 3227925)) (node (lf 118209782145171) (lf 139101174472891) (lf 1843297) (lf 3211591)) (node (lf 123708011454617) (lf 11953940565910847266820) (lf 62129722662957) (lf 116558433779736))) (node (node (node (lf 22541666164743) (lf 126458199326806) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 647239) (lf 68727731888189)) (node (lf 46730922074117) (lf 11289668611578937106450) (lf 47834259308566) (lf 3211553)) (node (lf 17593863929864) (lf 4362592287) (lf 59930162520101) (lf 3342675)) (node (lf 95119098552453) (lf 56630687948871) (lf 139104127590573) (lf 1867876))) (node (node (lf 92919001325703) (lf 4228243471) (lf 62127843418185) (lf 141304224686273)) (node (lf 954862087049461892) (lf 30239925518358) (lf 53332555817045) (lf 3162411)) (node (lf 18144022454295) (lf 860289795624386718) (lf 60480052314150) (lf 3178861)) (node (lf 56628540203047) (lf 40136939708425) (lf 131957436235982) (lf 138549069316126))))) (node (node (node (node (node (lf 141838207991812) (lf 117659019165736) (lf 141838207991812) (lf 141838207991812)) (lf 10847144912193109417990) (lf 40136872591368) (lf 62129856946225)) (node (lf 110510650499205) (lf 12819226791) (lf 53331750363153) (lf 141303419248833)) (node (lf 47830433718291) (lf 12752183446) (lf 68725987057741) (lf 3326251)) (node (lf 88521357615255) (lf 292768064666468384) (lf 130857454854310) (lf 3211631))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 26391030841380) (lf 745551) (lf 9445818463007429755056)) (node (lf 44533509398537) (lf 35737416572945) (lf 132506252353737) (lf 3211529)) (node (lf 87421443301523) (lf 35738222026805) (lf 6510272543) (lf 3309885)) (node (lf 10625756950164884619280) (lf 46734412161093) (lf 128108474212521) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 126457259802696) (lf 4765048839) (lf 4765048839)) (lf 163831125229612) (lf 14832771277) (lf 1876149)) (node (lf 5570224147) (lf 132504104607917) (lf 51132995510293) (lf 3211543)) (node (lf 6715326495144419672198) (lf 139100905971885) (lf 53332488618016) (lf 3195211)) (node (lf 55528357437477) (lf 117111478853765) (lf 68726792429613) (lf 131951596797976))) (node (node (node (lf 22541666164741) (lf 131956428636256) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 16040730831) (lf 563017030879117372)) (node (lf 10182981059645083369476) (lf 32988906012708) (lf 14430027926) (lf 3178789)) (node (lf 87971199107208) (lf 4228309039) (lf 55531914428452) (lf 3342685)) (node (lf 125905692565637) (lf 118211393167559) (lf 1957999) (lf 92369580261406)))) (node (node (node (node (lf 9798992004) (lf 105565196386356) (lf 9798992004) (lf 9798992004)) (lf 127005875314855) (lf 128106595147973) (lf 62129789829168)) (node (lf 92919001391241) (lf 16040452239) (lf 101553901283135817486237712) (lf 3162371)) (node (lf 30238247673863) (lf 4228358203) (lf 12839492374438441861196) (lf 3260721)) (node (lf 855771900802154638) (lf 35738154827808) (lf 128108608659657) (lf 3342703))) (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 1794255) (lf 811091)) (node (lf 2951695233922430500872) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 3178765)) (node (lf 100615985504407) (lf 68723839311925) (lf 6107619359) (lf 3350935)) (node (lf 106113677910169) (lf 46734143692805) (lf 136904835670185) (lf 1245208))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 12483674284) (lf 15906611405) (lf 1024123)) (node (lf 10403111059) (lf 132504104607889) (lf 50583239688212) (lf 3326231)) (node (lf 13745439023113) (lf 35738356244511) (lf 1153045214430625952) (lf 3342667)) (node (lf 29140078338053) (lf 1026937276964839556) (lf 13429788191944442740780) (lf 1474612))) (node (node (node (lf 40134926016521) (lf 138553766936676) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 1712209) (lf 1007679)) (node (lf 99516071190661) (lf 103366241058964) (lf 8255152219) (lf 3309861)) (node (lf 1270064576834289691) (lf 106115691405495) (lf 61029808365639) (lf 3293535)) (node (lf 30239724216359) (lf 127007083520135) (lf 7584210991) (lf 109961766567966)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 819750800968704134) (lf 1044949476249747652) (lf 141303419363505)) (node (lf 1207006484530044932) (lf 62125695688745) (lf 132505178595529) (lf 3252619)) (node (lf 47832446984211) (lf 4228341811) (lf 139103322218715) (lf 3195187)) (node (lf 53328528793625) (lf 106115557105825) (lf 132506789404841) (lf 1179664))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957412) (lf 6241787981) (lf 2072825)) (node (lf 7674638256168252850312) (lf 106114751783081) (lf 6107619411) (lf 3260687)) (node (lf 118209782161559) (lf 11658900736126696767532) (lf 712735) (lf 3293509)) (node (lf 123708011454623) (lf 55531042021381) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 138552693194836) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 5436465223) (lf 1007675)) (node (lf 46730922074131) (lf 3959873587) (lf 5839151127) (lf 3277083)) (node (lf 17593863946260) (lf 4362592311) (lf 194620404039779) (lf 3162451)) (node (lf 10773348923201055662084) (lf 56630687899719) (lf 139104396091597) (lf 1736788))) (node (node (lf 84122371432583) (lf 4228243495) (lf 53331750412305) (lf 141304224751841)) (node (lf 810731505810817156) (lf 34638307581975) (lf 745499) (lf 3227943)) (node (lf 119857371898002) (lf 106115691307167) (lf 60480052543558) (lf 3228003)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 132507192058063) (lf 125354929586206)))) (node (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 1044949476249747592) (lf 141303419314353)) (node (lf 783713206245908614) (lf 35737416605737) (lf 132505178579145) (lf 3318163)) (node (lf 47832446984199) (lf 12685107355) (lf 6510305367) (lf 3326259)) (node (lf 53328528744465) (lf 9445602264933595480224) (lf 132506789388489) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 116561655005256) (lf 4764803079) (lf 4764803079)) (lf 1044931881915941000) (lf 7315628109) (lf 2072805)) (node (lf 3422724115) (lf 132503030849681) (lf 1744981) (lf 3277077)) (node (lf 100615985488007) (lf 139100906021045) (lf 6510321745) (lf 3227975)) (node (lf 123708011454609) (lf 11953940565911115702276) (lf 68727060930637) (lf 117657945423896))) (node (node (node (lf 40133852209159) (lf 131955757547606) (lf 40133852209159) (lf 40133852209159)) (lf 4094009357) (lf 7449731143) (lf 68726792364093)) (node (lf 46732801155093) (lf 1482805) (lf 1761478) (lf 3244321)) (node (lf 720660063086346376) (lf 34638576148511) (lf 55531981545509) (lf 3178845)) (node (lf 125905692598437) (lf 56630687883271) (lf 1135039063399366828) (lf 1884262))) (node (node (lf 110511187370119) (lf 7449600047) (lf 44535388905489) (lf 141304224555201)) (node (lf 954862087250813060) (lf 34088551759894) (lf 68725987057755) (lf 3195179)) (node (lf 34636831121435) (lf 1581121) (lf 131407277777063) (lf 3195245)) (node (lf 56628003266567) (lf 44535120453641) (lf 131957436039342) (lf 98967321215016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d6330862b0991 0x21de2dc83ad0ad1 0xb4443cc0df05d1 0x15ec31882fc90f7) (w 0x174033800690fb 0xd9c0f782f890ff 0x1b9c38081d7048e 0x1a3c34a86910d2e)) (q (w 0x44c0ab4881800e 0x22162f486729107 0x56a443c0cd02e9 0x18b417d488980da) (w 0x223616882fa9117 0x12c4265488f823a 0x3a4077800e9123 0x225632786649127))) (q (q (w 0x225e093812d001d 0x1ff244cc3e709c1 0x226e434883d036e 0x93a44ec1b102cd) (w 0x59a1b8c37106ee 0x15542bb4377835e 0x22863ca8746913f 0x228e0de81af0fe9)) (q (w 0x1e5437f48a582ce 0x22964528834914f 0x22940de81b10fd9 0x16bc32648a582ce) (w 0x22ae31785669153 0x1392456c3eb0b15 0x193c33948af87d6 0x22ce1f684e09163)))) (q (q (q (w 0x1b4a34dc69b0d6d 0x1b4e3b486b78f2a 0x22d63e780f30fad 0x93a45bc6c70245) (w 0xb4417548b98582 0x22f600a80131177 0x9e613e827905f1 0xe3213ec3c109a5)) (q (w 0x3cc40848bf86ae 0x18b433948c1907e 0x1a7e34f86cc9187 0x1b3632186411025) (w 0x10a438287710e99 0x3b40074813848e 0x23161f6800e81db 0x1c1e12386a30e0d))) (q (q (w 0x159a463c20d0605 0x1e4436448c98c62 0x1074222841e8d93 0x1b3e35186ce9197) (w 0x1832466c5d70cd5 0x6f440748cf8bd2 0x6f441848d1902a 0xb2c11f48d3909e)) (q (w 0x235e2aa856691ab 0x152246cc5b70cd5 0x18cc26648db8a3a 0x1c16382824691bb) (w 0x189246fc4690c01 0xb2c1d048e18d0e 0x2396094800e91c7 0xb2c11e48e78266))))) (q (q (q (q (w 0x3d407648e98b5a 0x3d61ab838a81db 0x3a475c2d105d1 0x23be07888ed81d6) (w 0x2252478c64f0cc5 0xd5c17c48f3865e 0xba247bc2d111eb 0x22843c348f98c66)) (q (w 0x23f62fa88fb8852 0x1a5247fc35d0719 0xd1c12749018f22 0x24043a4433f867e) (w 0xb9a1a3c429000e 0x1e443a4490185a2 0x241631485649207 0xbe2483c63105f1))) (q (q (w 0x72c2b3490985a2 0x1a8635186a09217 0x10a435787930e89 0x18bc2b146a3812e) (w 0x38a487c4c9121b 0x17d433949118002 0x24560e582269227 0x15a248bc64f0cc1)) (q (w 0x18cc26449198396 0x20dc1d6882e9237 0x247e192839e923b 0x248641385b91055) (w 0x1022491c4850a8d 0x249e242892580e2 0x198a494c5c10cc5 0x18ec3eb492b8c0e)))) (q (q (q (w 0x24be1d684c8925b 0x132a498c63d0f9d 0xcbc33249338c56 0x24de3278505126b) (w 0x1a5c380c701048d 0x1a49cc0070d2a 0x132a49dc6970d2a 0x1604326493d8c66)) (q (w 0xa1c141839a927f 0x24f649e82ea9283 0xbfa4a1c3ad080d 0x1c420349458202) (w 0x20441d68816928f 0x25261e88946902f 0x55a4a5c7070f1d 0x1e54349494d8202))) (q (q (w 0x253e2fa80070f0e 0x254641383ad103d 0x205a4a9c43d0cc1 0x193c49a86390c7a) (w 0x8aa4aac50507d6 0x25243ff495780e2 0x24d41f589551022 0xbe24a4c64f0a0a)) (q (w 0x83c40683571236 0x24d44aa81ed1292 0x1ebc31e864f0a0a 0x252606f84ce9237) (w 0x10224aac34b0ce5 0x37c45d4959890a 0x25264a487ce92b7 0x25761db83af1089)))))) (q (q (q (q (q (w 0x133c3ea83ad0fb9 0xba24afc50501be 0x24d419780df0c5a 0x132c3158660926b) (w 0x2014107881e92c3 0x2596314856292c7 0x10a24b3c6830fa5 0xcec12747498e92)) (q (w 0x25a62dc87dc8677 0x12144b5c3ad0805 0x1f743f087d512db 0xfac48d896707a2) (w 0x199248dc639127e 0xbaa4b7c4c90c56 0x37c175497191ba 0x25d60d087d292e7))) (q (q (w 0x21fa4bbc0df0f9d 0xbfa34ac6970d2a 0x140c26446978216 0x1a44347800690ff) (w 0x1a5a348c10f0d1f 0x18dc3f2497986d2 0x1f6248dc91b12f7 0x246e48d897d8a4a)) (q (w 0x1f5a4bfc10f02b5 0xb4417e491b9236 0x260e29587f09303 0x261626e863305f9) (w 0x19824c3c07102b5 0x36c0ae49898b72 0x26360e582289317 0x246a4c7c10109c5)))) (q (q (q (w 0x18b4332491b8c76 0x1b424c9c2e91323 0x1c44c646d18f26 0x265e15487e0932b) (w 0x6324ccc52b0f95 0x4c427140cd819a 0x266e1aa8908831b 0x1fb4341896d0ff5)) (q (w 0x18e429587f70fde 0x14140c688f307a2 0x246c4be83eb125a 0x138c3ec491b92f6) (w 0x2676282866492db 0x1bfe3ca86ff048d 0x1f5a4cfc94b0be9 0xccc33149a18a0a))) (q (q (w 0x22843b449a38b82 0x24c0b448a18852 0x246e48d8930934b 0x24fa19dc3410675) (w 0x18ac266491b9236 0x269e1d284d2927f 0x26a617586310ac9 0x26ae26e862f0aed)) (q (w 0x2da4d6c4890811 0x229c37a409d813a 0x240a448a7848e 0x4f427241498016) (w 0x26c609e800e935f 0x158c4d9c6290cc1 0x26de2f4857c936b 0x15542bc49b987ae))))) (q (q (q (q (w 0x14c02a83089377 0x26fe0e182ee937b 0x204a4e0c4690bfd 0x15ea4e1c5f10be6) (w 0xa1c10c49c58c5e 0x27260258166938f 0xc2418389bd138d 0x15da4e3c13709ca)) (q (w 0x17a430749cb8bd2 0x273e3148576939b 0x274628e849d0aa5 0xe741d182c706e1) (w 0x27562dc866293a7 0x15a24ebc3d10b19 0x14dc3fe49d98b72 0xc224eec86113b7))) (q (q (w 0x160609b84e50b02 0x277e0b3802502c5 0x19324f0c4fb09a5 0x278e34085938b26) (w 0x1bc4f2c4890815 0xe8c162837093cf 0xb1c12749e9873a 0xe741d1836f06e6)) (q (w 0x27b6109830493d7 0x15ea4e2c9c509b9 0xdbc12749ef87a2 0x9401382ee93e3) (w 0x27d606989be93e7 0x27de42a85e910a5 0x162a4fcc3d709b9 0x16342d949fb809a)))) (q (q (q (w 0x27f64df85688b67 0x18924ffc4490aa5 0x1a500c59f094e 0x1bc20546a18d42) (w 0x281615e833a9407 0x2772503c2150611 0xcea504c12f026e 0x282e1d183a106e6)) (q (w 0xc1204dc09b016d 0xa1c1844a0d8516 0xfbc20f4a0f860e 0x26fe19289be9423) (w 0x1eae15482a70f55 0xdec1818289031d 0xa262448612831f 0x2152509c5550af5))) (q (q (w 0x107a50ac7a10556 0xe8250bc4a70b2a 0x93a50cc1b706e2 0xd2250dc345067a) (w 0xc0a1a4c249049a 0x4bc0b14a1d86ea 0x285e1f78a16943f 0xeec21489030e65)) (q (w 0x282c50289ea9207 0xd0416383a29417 0x212c1d6886e9443 0x27a60d989e89447) (w 0x1a34ec69d000d 0x1a6400346938d26 0x1a6637e8246800f 0xb72123c703048d))))))) (q (q (q (q (q (q (w 0x1c6c16e46fd8e32 0x1c5e38b82dc8e07 0xb7238cc71d05b9 0x1c7c16e47158e2a) (w 0x1c6e3a2842885bb 0x10a238ec7470851 0x1d34214471f8e96 0x10a63a784288e8b)) (q (w 0x12f23a3c7590979 0x1d7425e474b8eb6 0x12f63ab84bc8e9b 0x155a3a7c7770aad) (w 0x1de42ab47578ef6 0x155e3ba85568eb3 0x1bca362c7930d89 0x1e4c39d46f38f26))) (q (q (w 0x1a663c986988e77 0x1c6a38ac7930e29 0x1e4c25e471b8f26 0x155e3c98556897b) (w 0x1ba235dc7950d75 0x1e543bf46e98f2a 0x1a4e3ca86928eb7 0x1c7238bc7950e2d)) (q (w 0x1e44354471d8f2a 0x1af63c886bc8d53 0x1bda375c7910dd5 0x1e4439946f78f22) (w 0x1cfe3c8873e8e67 0x1d1a37ec7910df9 0x1e443a747478f22 0x1bb63c586ec8e9f)))) (q (q (q (w 0x1ac239ac78b0e69 0x1e2c38746b18f16 0x1e3c580068e1f 0x1c7a123c78b048d) (w 0x1dc4355471f8f16 0x1b063b886c08d57 0x1cda371c7710dc5 0x1dc43a047378ee2)) (q (w 0x1d563b887548e83 0x1dba3aec7710ec9 0x1dc434e47658ee2 0x1d163b887448d3b) (w 0x1b62378c72f0de1 0x1cbc37d46d98e5e 0x1ab639786ac8df7 0x1ca2361c72f0d85))) (q (q (w 0x1cbc37247298e5e 0x1c4e39787128dcb 0x26a216ec72f05b9 0x2324173472f8396) (w 0x1fc50b476f8396 0x1dd61e3800e8ee3 0x24e23bbc32f0fc9 0x7243bcc2d505a6)) (q (w 0x10823bdc2ed05d2 0x1dfe2cf84a70792 0xd543c5c11d05f5 0x1e4e107858a8f23) (w 0xe2a3cac369111d 0x3c4007488f86ba 0x289621e88129353 0x289e2b2856704ae))))) (q (q (q (q (w 0x3a514c3d91275 0x72c1734a2b8266 0xaec16289f0945b 0xe824f8c3a3073a) (w 0x286c15d8a2f86e6 0x18b451649f193e2 0x6844914a3193aa 0x73439883b89467)) (q (w 0x28d62b285630e36 0xd1a4d9c9b30ac9 0x102a51bc4b50966 0xd0c3e94a39890a) (w 0x28f624085469477 0x18bc17781c30acd 0x28fe26784c901a6 0x24e2520c8dd05d1))) (q (q (w 0x93a521c1f303f2 0x24ea15dc2c50576 0xfac2da42c5820a 0x12042144a458b1a) (w 0xbdc0ac4a4788ea 0x30c0b64a498456 0x29362dd860c9497 0x14a429086710e8a)) (q (w 0x293e1b087050a86 0x29460ac822305fd 0x10a2529c521148d 0x14a42908671149a) (w 0x294e1b0870714a6 0x291c33986570e0d 0x26ea52ac5210c12 0x4141a34a5783ee)))) (q (q (q (w 0x7b4522858694b3 0xb5c49c4a45843a 0x8a417c81cd14b7 0x180c2f38a4494bb) (w 0x1592522c1f710a6 0x4143188a5d044a 0x291417f82f9021e 0xa8c14b88510c0e)) (q (w 0x1a643908338948b 0x7d406b893894bb 0x8ac52481c7039a 0xaec3cf4a49845a) (w 0x2986290874894bf 0x494531c0070d95 0x1d143c185ce94cb 0x29a621e84ce94cf))) (q (q (w 0x1a82535c4b30995 0x56c06e80d7021e 0x35c0ab4a6d82ba 0x1743504a6f820a) (w 0x29c65378a6d00ce 0x151c28185290851 0x29ce2908a71148e 0x41453ac2d905f5)) (q (w 0x29e61ba830694ef 0x156c31a4a7b8286 0x25360c8894c94fb 0x89a53fc4fd0991) (w 0x13ec46c4a81840e 0x2a162af86349507 0x2a1e06b810302ad 0x1332544c63305f5)))))) (q (q (q (q (q (w 0x140c51e4a8b946e 0x50409d800e947b 0x2a3e00386be951b 0x13ac38d875f0a21) (w 0x2a4e0fb857a9523 0x184a4e5c5551395 0x102c1168a958ac2 0x1f4a54bc071090a)) (q (w 0xbe254cc325071e 0xfac3ef4a9b8c5a 0xbfc0fa86a0953b 0x2a861d6840a953f) (w 0x7d417e4aa380e2 0x3740fa8a5a954b 0x29dc52882ff05f6 0x1ee03d809a94a3))) (q (q (w 0x25d404dca7b0fa1 0x28da52dc1970f96 0x132c26783b3076e 0x4240ad4aa7821e) (w 0x29ec3cf4aa980ba 0xb12555c9990366 0x2ab617e82c5821e 0x22ca557c10b05f5)) (q (w 0x141448b41418282 0x208441689211563 0x14a40a68aa69567 0xa8c14b8a510a82) (w 0x2a9e2dc856294a3 0x193c33086070ce5 0x2946528886f0a0a 0x1a2414881910745)))) (q (q (q (w 0xe8a55ac53d0c06 0x183255bc2911556 0x16e45298a55148a 0x2adc539885710a2) (w 0xa8c14b82ab156a 0x291629e86030d12 0x29543fe85050a8d 0xe841a583750a56)) (q (w 0xa5c1558aab0522 0x2752529ca5b0546 0x215c4288a558c9e 0x180c5298ab29557) (w 0x294452787dc94a7 0xc945558a5314e6 0x1a241518297148a 0x2ac2522c53d0c06))) (q (q (w 0x20dc4188a4f8b72 0x29161548a45107a 0x1a64528c7210669 0x291a539c31514a7) (w 0x151c32883150e0e 0x26ca559c6690cc2 0x291255ac5b90a0a 0x1c6c5284a458c86)) (q (w 0x11d42408651062a 0x71c30986690cc2 0x2ade2828ab50b72 0x1f941bf82df0fba) (w 0x2aee23086109573 0x2ae255eca470852 0x28d255cca450c86 0x198251ac6290ca2))))) (q (q (q (q (w 0x11d42408a350a7e 0x21442dc8a970c26 0x29143218ab910ae 0x68455b8836946b) (w 0xe3413f8ab2952f 0x16e455b81c70c1e 0x2a5c3ee8505156a 0x2af254bc2df0fca)) (q (w 0x9fc3838ab309fe 0x183c19483310902 0x6841c7838d0c26 0x215c42888310b72) (w 0x190c5228a35152e 0x19a45398660946b 0x1c141878672948b 0x192451a4a738e8a))) (q (q (w 0x15a403383b8946b 0x194c3324a97845a 0x28d651a87d89567 0x26c255bc5b9122d) (w 0x9d433949b1828a 0x190c3f24ab984e6 0x19cc2f38622957b 0x56c0218228957f)) (q (w 0x1c743a84ac180ba 0x1c6c3be85cc9587 0x2b1e1d687d4958b 0x2ae2564c2571589) (w 0x2a6e13982711536 0xad4565c6990e11 0x2b3e00f8568959b 0x1732568c3eb09bd)))) (q (q (q (w 0xf9c2184ad384ae 0xee4350873895ab 0x263c0ad4ad7803e 0x56c11182fc95b3) (w 0x2b6e00f815c8447 0x2b0409286cf0851 0x4941d88a6295bb 0x57405d8ac10ad2)) (q (w 0x138a56fc07102b6 0x2b8e4168ae18286 0x10a2572c6310af5 0x171415a8ae78e26) (w 0x14a43308ab904aa 0x2ba632788950a42 0x2bae139827105fd 0x2bb60d0819f15d1))) (q (q (w 0x2ba4577c3291025 0x116444a82551572 0x19842e285210a8e 0x15ec2fa4af18c9e) (w 0x10c0228a730aba 0x56c06b81251582 0x14ac578806b02ba 0x1b2c44a82551572)) (q (w 0x14843a2878d0e3e 0x116432786610b8a 0x11642148a710a8e 0x19842e285210a8e) (w 0x40734a718c9e 0x1c7c35c86cb024a 0x5740ad80bb0e36 0x116416f8af100d6)))))))) (q (q (q (q (q (q (q (w 0x1714290852b0a8e 0x2bc6538864f0cc2 0x9543278ab915dd 0x2bce2aa863495df) (w 0x204c53982d70bea 0x1c7c3a587450f1a 0x1ac0ae815b0176 0x29c45788aef15d2)) (q (w 0x198455c82550b8a 0x28d432788950a42 0x19a2538c54708b2 0xecc4874a7384aa) (w 0xca45594ae98b8a 0x171421a89b495df 0x2bc639b8710936b 0x29c2547ca8f01cd))) (q (q (w 0x29c655e8a3515da 0x26ea576c0450af5 0x57257ac27504e2 0x159257bc06701ba) (w 0xecc51b4af98aaa 0xbba57dc4cb099e 0x11842bb4afd8676 0x2b6a580c45d15ff)) (q (w 0xd0c3f24adb80ce 0x2bb60218aec8687 0x158a581c93b0e19 0x7345674b058aaa) (w 0x2bf4321883c959f 0x39a57ec15d01a6 0x1c2c35d871d0a06 0x57413780bb056a)))) (q (q (q (w 0x8940e68afd02b6 0x1aee16f81c304a6 0x2bf621d843f0ad1 0x24ec3b180d70a21) (w 0x19ca288c7490e3e 0x17d41218b0786da 0x1c4c3c68ab9056a 0x10a43a286290e5a)) (q (w 0x2b2457c85650e3e 0x13ac2a086bb15fa 0x110435146bb8a52 0x7345328041015a) (w 0x2bf456e46a38176 0x56c0ae80bb0d46 0x14a435d806b0542 0x150429f84eb0a56))) (q (q (w 0x13b406084bc8d47 0x1a8c53846bb8986 0x41434946a3946a 0xad40ad870b021e) (w 0x1cb61298225039a 0x18c456d8a590445 0x2bf456485650ad2 0x110404b42239582)) (q (w 0x1acc3578099015a 0x43c08286930d1e 0x8940e6872d02b6 0x14ac294822304a6) (w 0x2a6c2a0853f09d6 0x88e5388a350d46 0x39a220c43f1591 0x204c12385030d7e))))) (q (q (q (q (w 0xbbc192838b06a2 0x56c0ae80d30176 0xb7c0e18225039a 0x13ac14f82930342) (w 0x1e1c48946a38a52 0x18a4409871d06a2 0x1abe57e856515f2 0x13ac29484410d46)) (q (w 0xa7c1498a71146a 0xd0c17742238446 0x110621f85628687 0x2bb2351c3eb0b09) (w 0x14fc056472d8aaa 0x1ac43878097056a 0x2a3c07380410d7e 0x15040ad815d0176))) (q (q (w 0x14141298225039a 0x1063278ab90a0e 0x81c37a85290e39 0x2b6c2b38555012f) (w 0x56c0ae80bb151e 0x2b043278ab90452 0x29662e385688d63 0x2a3e2e382550cc5)) (q (w 0x1ac40fb82f71225 0xad4035822902b6 0x1c6c38e87090f0e 0xb7c02085410a52) (w 0x2ae427f85070a0a 0x1ae2020c64f151e 0x57405d80e70e36 0x39e11281cd02b6)))) (q (q (q (w 0x197c358c3510715 0x14a407386af1026 0x141416f80410342 0x2a3c55c84ff0a0e) (w 0x157431a40418c9e 0x259433140e78cb6 0xca41a7838a8d5f 0x2b6e35b816c9227)) (q (w 0x24162e38905151d 0x28d453880410445 0x1744bf40418fba 0x29c600e82288447) (w 0x2a3e06b80c70995 0x204a539c25714e5 0xe341878add8a52 0xcc41c6835b071e))) (q (q (w 0x2c2628384ff071e 0xe341c7830f14b9 0x81c37d87389617 0x2b7c57c8a97952e) (w 0x9841138afd1582 0x2b7e1c78b0b038e 0x2c2e0e680670459 0x2bf457c8071152d)) (q (w 0x71c1308227045a 0xc3c56f8aa914ba 0xe3254bc38f071a 0xb7c5848a9706b6) (w 0x25a54bc38d06ae 0x9841138af91582 0x14141878a5d038e 0xd6c16f84fd0a06)))))) (q (q (q (q (q (w 0x10454b838f071a 0xbdc2638156812f 0x71c13082270ad2 0x88c00387250672) (w 0x2a5c282809714de 0xe3c1c6830f1616 0x1f5a04bc04105be 0x29ec4cc47258c92)) (q (w 0x25c3e987d1152f 0x2b062948748812f 0x2b7e0ae89f50459 0x29bc111893b1581) (w 0x140c27e809715ee 0xc2a04bc5410e4a 0x24ec3a94a6f8286 0x1ac57d848f01ae))) (q (q (w 0xc9444a448f80ba 0x10d421c890e8ea7 0x123c54c8ade9613 0x151c22c8b0915ee) (w 0xf442704a99946a 0x101c586c10115bf 0x2a6403883ad02b6 0x2a6639280970082)) (q (w 0x132427a85610cc1 0x10c49d8a370e92 0x56c116822b151e 0x2a3e22c8af7091e) (w 0x5740e180d30685 0x1164547848f045a 0x28d457b85471612 0x2a6439280970082)))) (q (q (q (w 0x13240218a36891f 0x2c24238815b0456 0xeb40ae80dd0816 0x104392848f00e2) (w 0x14a457d448f812e 0x28d6585805d02a6 0x53417d830f1491 0x1324267896f0c66)) (q (w 0x8ac0f78a450ac2 0x28d452d822d038e 0x1c9455e81a105be 0x10604b8041091e) (w 0x19ca04bc3590719 0x179c4aa448f8cae 0x25560b6831a8e4b 0x28d621a843910e9))) (q (q (w 0x29163a287830b95 0x1043ee4a4984c2 0x296e2db86268083 0x1c12358c3290d61) (w 0x161a547c293053e 0x1043ec42138426 0x2a664d884e28083 0xfb4587c14509c9)) (q (w 0x2c4e25984c89623 0x101a1bcc379049d 0xd843824b158762 0x295e3388a56962f) (w 0x165458cc3eb083d 0x2c7629587fc9637 0x2aa45438af71275 0x29660e38a589553))))) (q (q (q (q (w 0x2bde29485210e89 0x204a530c52914c1 0x12cc53f4b1f84aa 0x140c23d854694ff) (w 0x2c8e0c2815a9643 0x2c9616382bd049d 0x25ba593c4870f41 0x243a51fca3f064a)) (q (w 0x1082487c5050b72 0xf9c26f43c38786 0x232c1e7841c9653 0x161414582169657) (w 0xa420b42178b16 0xf3c20b4029883e 0x2cb629587ea879f 0x1382597c0490831))) (q (q (w 0x193c4424945928a 0x2cce29587f89663 0x10259ac52b0fed 0x119c2ff40418c7a) (w 0x2ce622e8402966f 0xa6404b447188e2 0x2cee57a838c812f 0x158a59ec3d515fd)) (q (w 0xbea59fc3a90b8a 0x137a5a0c10b06aa 0x11c1f04b4387a2 0xeec39b8782968b) (w 0xbe25a4c5cb168f 0x2d361a98b4b83fa 0xb145a7c20105f9 0x2d4638287010d3a)))) (q (q (q (w 0x2d4e22d84570aed 0x1e4042c085001d 0x2d561e8840280f3 0x133a0eac25d03a9) (w 0x198a5abc3b701ba 0x14542184b59865e 0x1a643be85ca96b7 0x1c365812096bb)) (q (w 0x16a4341864c96bf 0x2d8624a85508b53 0x5a25b1c5b90c1d 0x2525b2c08b01de) (w 0x58c0b380fd001a 0x286c1ce409593be 0x286c5928a2e96cf 0x28fa5b4c9eb067a))) (q (q (w 0x4dc0b14a3f875a 0x27ee02589fa96d7 0x2da25b6c13709c5 0x20c0b44b698cfa) (w 0x2dc6245861296df 0x6b45b9c12d02cd 0xf542bb407780ee 0x49c00745eb8bd6)) (q (w 0x2dde1d684ce96eb 0x2de60b1804902d1 0x2dee34787310775 0x246e2c2891b0b0d) (w 0x862506c28d1419 0x4443504b7d80a2 0x15545534b7f820e 0x2e063758748954f))))))) (q (q (q (q (q (q (w 0x27925c1c3ad0acd 0xa0c10c4b8580da 0x129c3134b878606 0x26b603689ac9713) (w 0xe3a4f8c1bf13e1 0x1542539c33114e6 0x13ac5354b8b894e 0x2e3608984dc94d7)) (q (w 0x28c25c7c35705f5 0x193c31a4b91865e 0x2e560d081569727 0x19ca5cbc3550719) (w 0x129c2a4492b9256 0x19ec256854e9733 0x2e760cc88fe9737 0x5925cfc1af02c5))) (q (q (w 0xa41e74ba18126 0x2e2425385d7079f 0x2e960de81629747 0x57a5d3c2d1155d) (w 0xe325d4c1ad011e 0x1a143264bab854e 0x2ebe1688634975b 0x138a5d8c369174d)) (q (w 0xe325d9c4df00a6 0x13825dac3550336 0x27ec5954bb780a2 0x16641f7863b0c72) (w 0xdc41cc43ef8012 0x27fe4ff866a9773 0x19fc5ddc1bd0a99 0x2efe1b48b30977b)))) (q (q (q (w 0xd545e0c1950715 0xf161e284d29787 0x2f1609580e901a1 0x22ca3bfc08b0efd) (w 0xd5c1c448b3826a 0x2f260de8550978f 0x2e3a494c3311251 0x2f360898bcb85a2)) (q (w 0x162a5e7c2a90c21 0x2ede1f58217176e 0xfdc26f4bd18b32 0x2f5628284c897a7) (w 0x59a5ebc4a70841 0xc225ecc13300fe 0x24c0b34bdb841e 0x21e043841897bb))) (q (q (w 0x22e25efc2850bfd 0x12c426e42b7856e 0x11a402683f89173 0x10a25f0c4170842) (w 0x2f9621f8be389d6 0x2f9e1b083671025 0x15dc2bd827b0405 0x198421d840297d3)) (q (w 0x1e625f5c5bf08fa 0x1a825f6c1a30336 0x25ba5f7c0d901c2 0xcbc2e7496f8a0a) (w 0x32c0664bf18396 0x2fce28b84f8819b 0x198c00e86a117c9 0x2fd6173866505d2))))) (q (q (q (q (w 0x8e01680230469 0xb601880250469 0x19923bcc77905d1 0x16443c94bf78666) (w 0x39c12e8b5c97f3 0x2fee3328663087e 0xccc173825d0cd1 0xbf402384dc97fb)) (q (w 0x115c1f14bff823e 0x300e3c385f49803 0x22522c0c581138d 0x1ac0ae49c789f6) (w 0x301e0d7839c980b 0x1d2a604c43d0805 0x6f41d04c0b8e3e 0x303e2e58662981b))) (q (q (w 0x2ee2608c5051121 0x1f40af4bb9835e 0x77411f4c138266 0x305e19288d8982b) (w 0x3066228826b0bc1 0x5824d3c0d3134d 0x195431a41618126 0x10fc21b86129837)) (q (w 0x16e419788f0983b 0x30860448168983f 0x22ba541c3251505 0x128c3134c238256) (w 0x14744ff4c258bae 0x2ba62848ae893ff 0x27c204bc199012d 0x9645f849f18cfe)))) (q (q (q (w 0x2416129890497e3 0x3fa5d1c67b1745 0x2c22005c0fb0016 0x10dc4da40fb886e) (w 0x26d62848a3481ff 0xce20e80331655 0x10a251ac1cb1175 0x242a584c4fd0a06)) (q (w 0x2a0c48c490b8aaa 0x89a541c76f125e 0x1d5c31a4c2795ea 0x30ae0e982ea9853) (w 0x30b60fc805d0451 0x30be089807102b1 0x1372618c4a90aa5 0x30ce1eb84b9020e))) (q (q (w 0xbe261acb030565 0x15e261bc30f0622 0xf5c2bb4907920e 0x30ee08981589873) (w 0x17a426e80430af9 0x1d14350875907b2 0x30f631785330852 0x80a61fc62f0995)) (q (w 0x16ec2b14c41807a 0x1322621c62f0752 0x1a845bd84290a02 0x45c16c82fc988b) (w 0x14244a984c8988f 0x1a3c35c80e29893 0x313612981d89897 0x58a5b7c0ef16dd)))))) (q (q (q (q (q (w 0x5a2627c12b01d2 0x47c6254c51837a 0x1842629c113022e 0x1cba62ac27104f6) (w 0x95c5334c5781be 0x1d2a62cc60d0c22 0xcc4332474b89e6 0xbe4021812298b7)) (q (w 0x1542704c5d85f6 0x1342704c5f80a2 0x4ec2714c618092 0x21e1e380868277) (w 0xf8a631c88b0ce5 0x204a632c6a10e86 0x21e2633c52d0a66 0x126c218487985a6))) (q (q (w 0x6540ad44a5894a 0xd745e04c69821a 0x1f1404787a89783 0x1a7437c82048f53) (w 0x31b6322885a98d7 0x161a637c58f0d45 0x201a638c20f0b22 0x1a92639c85b0396)) (q (w 0x31de03a8c758d1e 0x31e60eb869d0ddd 0x31ee38086f70405 0x188263ec4850c21) (w 0x2422310c5d7093e 0x138a63fc1fd06ce 0x72c1754c81827a 0x8f401382369907)))) (q (q (q (w 0x321e0c987ca990b 0xba4644c0df0fad 0x1c6c3af850a9917 0x31e2278c4f1191b) (w 0x323e17382e9003a 0x32461348263073d 0x18320f3c1e70ad5 0x15a2649c5ed08b2)) (q (w 0x32561d684cd05ca 0xf640ff85f30af9 0x10a43a48bef0e9e 0x2fbc3ab4c979026) (w 0x55a64cc3d707b2 0xb9a64dc195021a 0xfcc2c54c9d83a2 0x2ec6254c9f8422))) (q (q (w 0x148c28f87489943 0x329613a85f49947 0x134a653c3a7068d 0x1062654c3c701e2) (w 0x32ae1e384d3004a 0xbea656c1ed13ad 0x24f2657c2d10226 0x1341fa4cb18396)) (q (w 0x32d60e5822c9967 0x32de3a4873f07c5 0xbe265cc1370611 0x32c0b44cbb8ae2) (w 0x7dc4844cbd82ce 0x1a5e0fb8696997f 0x270a660c5e916c5 0x56a661c6730a62))))) (q (q (q (q (w 0x37c0ac4cc58326 0x2f4e5d98bd2998f 0x1932664c5c11025 0xcac38245a38b46) (w 0xc145be83069997 0x31460788c5096fb 0x154a078c0f102d1 0x18cc5c64ccd837e)) (q (w 0x12e431a4ccf85fa 0x334633786348973 0x23fa028c0511391 0x2a245c649c9832a) (w 0x96437f4cd38226 0x4bc1814cd58dea 0x336617284ce99af 0x284c66dc4db05fd))) (q (q (w 0x964130856499bb 0xc9c196870699bf 0x290a671cb0919c3 0x24d2672c2d305aa) (w 0x2b9447a49358a0a 0x1a843a14ae583ee 0xca4198881299cf 0x33ae1d6890a99d3)) (q (w 0x22de16c8693116d 0x271263acc7500e5 0xe324e2c3df023e 0x1bac3804ced8342) (w 0x1944280866099df 0x33760fb8cdc99e3 0x8b2679c1370605 0x336c5724cf580e2)))) (q (q (q (w 0x86266dc1f706ae 0xe3a118c04b0462 0x72c57c4cf785ca 0x7dc47b4cf98b72) (w 0x33f61ab8b3099f7 0x272a67fc4ff1385 0x37c5204d0187ae 0x341623e86129a07)) (q (w 0x1332027c04f07ed 0x3545a843f7875a 0xb143804d0781b6 0x342e2828a3e9a13) (w 0x158a3a6c6a10e99 0xd1a686c56703aa 0xb4c1734d0f81aa 0xee606d83b89a23))) (q (q (w 0xefa689c97305d6 0x290268ac6a10e72 0x2c4a68bc0df075a 0x299268cc3ad0a02) (w 0xa7c1164d1b85aa 0x2b0c2484d1d838e 0x136c0898be89587 0x56268fc5550e5a)) (q (w 0x159a690c10701ae 0x284a691c1cd076e 0x10a2692c1f907be 0x10ec2a34d278a66) (w 0x2c0a694c47b0816 0x2c0e159806900be 0x184a695c351091d 0x22c2696c5bb01f6))))))))) (q (q (q (q (q (q (q (q (w 0xc3c45846058c0a 0x34c619588789a5f 0x2aea699c6e30355 0x9dc1154abb88b2) (w 0x1c040fa893a9a6b 0x194427586609a6f 0x194c19586629a73 0xe2269ec8131a77)) (q (w 0x35061988d3f854a 0x350e30882570c19 0x351638f87630a1d 0x35126a3c3a90805) (w 0xf46674d498876 0x5ba667c113007e 0x10dc306416f8632 0x2ce218cc5bf0cc2))) (q (q (w 0x229c1024b3988b2 0xd6c1a88704914f 0x35361ba83a09a97 0x31224e7c9cf1109) (w 0x122462a4d4f8962 0x8b40e28d4a9aa3 0x354e153806f0712 0xcda6aac6290af1)) (q (w 0x24ea6abc6990e42 0x8044e24d59823e 0x9dc13f85789ab7 0x242410f82e69abb) (w 0x298c62e4d5f8712 0x3586130861294c7 0x2eaa455c3ad1155 0x38449d4bab8346)))) (q (q (q (w 0x17408881589ac7 0x359e023822a9acb 0x13746b4c3e3007e 0x1c74214873d16fe) (w 0x35b65358abb1ad7 0x22c419485ef18cd 0x2aec38d875f0a1e 0x132c266843b14d6)) (q (w 0x35be15483890962 0x1a8426e87431ad1 0x13726b8c05d029e 0xd2c1c6814d13ae) (w 0x35c411581ed0616 0x12c458580d71576 0x319a4ebc2a90ada 0x184430780fb0b7a))) (q (q (w 0x35ce1a8835b0ce2 0x38c6b480bb1171 0x10a43a486c30e7e 0x35de55d852d1aeb) (w 0x73600981cd0459 0x275c6968d799aee 0x275e2b682df0552 0x132c266843b1ad9)) (q (w 0x35046b74d6d8962 0x1c6c3af850f1ae6 0x133421d82a91576 0x350625884cb14d6) (w 0x8b26b7ccb709b9 0x275c6a04d7b8042 0x275e1fd87cd0fba 0x1f826bec45d09b9))))) (q (q (q (q (w 0x14b46b549d793ae 0xaa45858d2d1576 0x275c40087b7104e 0x1f842b684b107f6) (w 0x11c6738c0093af 0x35c0a6822b09ba 0x3006258815301ba 0xb7c6008d790f85)) (q (w 0x300621c82a9071a 0x197c3218d4110dd 0x18443078c010996 0x15b425882a90712) (w 0xfec185834b0f9a 0x35cc6004d418bce 0x18443078b0b1ada 0x20043db88270552))) (q (q (w 0x179c2b683fb1a82 0x163c4eb857f0fc2 0x7d4349457f8b2a 0x35a46b8873d0456) (w 0x2e3406e80d708ba 0x15b46bb48018962 0x20043e18d2d039a 0x1f342b682df0552)) (q (w 0x5c6b6480187f6 0x2c2e25884cd1876 0x22e408b811f0d41 0x10a43a4873f1ad2) (w 0x1f0c1db8a6b1576 0x133421d82a91616 0x10a2585c4b10996 0x333c03a8a6b0d5a)))) (q (q (q (w 0x30ec1db845d033a 0x1ecc4048b8d1106 0x132c266843b1616 0x15b41fd88010962) (w 0x16543f0857f0b1e 0xc3c12c87048aff 0x8ac116869d04ee 0x53c088838d071e)) (q (w 0xf7c26e4801829a 0x2c4a585cb7f0d42 0xec45c4b1389d6 0x22e60fc83df0456) (w 0x1c6418b83110711 0x13245f285629803 0x117427a87490766 0x374258880109ba))) (q (q (w 0x24ec600863501ae 0x3742588b0b0d3a 0x34b62aa88b901ae 0x35061d984410991) (w 0x26ec2f8852d0851 0x1e145698af9043e 0x5346be4ad39616 0x140418b87490716)) (q (w 0x194c57783290c6a 0x12c434e893b0e0a 0x18d26b6c0d701ba 0x300428784ef89de) (w 0x3006585869d0ece 0x1374535845d1a89 0x10ec16f8c01020e 0x12c426683b70996)))))) (q (q (q (q (q (w 0x2bfa600cd250aaa 0x12c4585842907ba 0x204c2e38af895ff 0x270a6b8c1f30442) (w 0x35c44dd8227038e 0x1554327863505b6 0x41c69084dd08ba 0x1554258850115fe)) (q (w 0x132c21d8c011ae3 0x300625884cd076e 0x2be26b9c19d00e9 0x894535845d1592) (w 0x2b4c0838d2109ba 0x13341db84cb0876 0xb6c31a4ac98962 0x117457c8a270cb6))) (q (q (w 0x41c69084dd044a 0x1554564850115fe 0x13341db84cb0876 0x1f7a513c2930962) (w 0x289c3ef4ac99802 0x143a564cac90552 0x13745bf8a6b0ece 0x12c426584cd0876)) (q (w 0x35de213850e9803 0x3004535845d1ad5 0x12c426584cd0876 0x14042998d6a9af3) (w 0xeb4265843b1af2 0x15b425884cd076e 0x143c21383e29af3 0x2dfc3a187671aff)))) (q (q (q (w 0x107402b81590222 0x10ec1d28c0107a2 0x13341db83ad0996 0x36062ca856d0962) (w 0x194c11485610cc5 0x1a7437a8705040e 0x57408883850d26 0xa7c1db8d2102b2)) (q (w 0xc5c31a4d838526 0xca4331838b0ab6 0x54434e87050ca6 0x10741e884dd020e) (w 0x36046c1805700ba 0x13341db83a50b2a 0xa4c14f856d0962 0x1d9c6bf8c009b03))) (q (q (w 0x5640888b7f0e86 0x12c426584cd0876 0x2dc14789c09aff 0x2de2bf89d70836) (w 0x2dc02b8d831afd 0x219c3fd84a9036a 0xa441548d810f56 0x52c564856d1af2)) (q (w 0xeb41d28c9b0ab2 0x2de25884cd076e 0x2dc2588ac70999 0x6d622e871a816f) (w 0x1d7c2878d711ad5 0xeb4265843b036a 0x149425884cd076e 0x32da147c45d14d6))))) (q (q (q (q (w 0x180c147841b944e 0x13341d684cb0876 0x17422e8a6b0962 0xa3c154841a8aff) (w 0x564535845d00ba 0x149405b810109ba 0x13341d684cb0876 0x349a05bc7cd0962)) (q (w 0x35b4569441b96fe 0x34b4154829f0526 0x12c42aa8d251a82 0x2dc06b80dd05be) (w 0x137402e8d668f57 0xe1a4ebcb7f0d42 0x81c12282770672 0x5340a78d1d0456))) (q (q (w 0x137422e8d688673 0x275c3a188010962 0xe1e06b80dd0962 0x3ec4a383d317c5) (w 0xe1c55183ad125e 0x35c06e84b113ae 0x2b1e652848e944f 0x1c04564cd4b0a66)) (q (w 0x1a8449d869d0f1e 0xa7c30180d701ba 0x2b1c3804ad38526 0x18a43394ac78f12) (w 0x1e3c2148ca51a82 0x18c46a0871c97c7 0x195c2fa831b0f0e 0x1b64383816d091e)))) (q (q (q (w 0xe142968be397c6 0x31a40ad845d0706 0x2b4c088805d09ba 0xa7c30180d70962) (w 0x198a513ca270526 0x8a4314855d0652 0x1bd41038d6d0e02 0x53c088893b0d26)) (q (w 0xa4c14f80d701ba 0x1c042808aee8abb 0x19443324ad38e92 0x2b22692c5011937) (w 0x1bd419c8a8f0552 0x1a4c34e878f0e46 0x4445bf8d1d1276 0x13ac2884339829e))) (q (q (w 0x2a8c49783d901f6 0x144622e80dd0962 0x13742888997070d 0x35c06e84b10672) (w 0xb7c05b87ab144e 0x3742ae88008673 0x10a22aecae901ae 0x12c41c389d71a32)) (q (w 0xe1e57480d701ba 0xe0c1c28d2517c5 0x24ec02e8c6902b6 0xaa414f829315a6) (w 0x157426e845d070e 0x374258833915d2 0x2de05b87ab01ae 0x1d0c2148d1907c5))))))) (q (q (q (q (q (q (w 0x171c33143398d42 0x2de05b87cc870f 0xd1a2aec3b30991 0x333c65b81f7188e) (w 0x29ac21d83ad076e 0x117426584cd1876 0x33723d5c4b1171a 0x3ec19c480186ae)) (q (w 0x11746328aa30a22 0x8aa07dc0d701ba 0x7d402e82ff0706 0x1eac40080fb0446) (w 0x1f3408984b1171a 0xc5c38c40b7816e 0x8b413882068447 0x28ec17743178452))) (q (q (w 0x1b9429b81aa8673 0x1ac22e85410852 0x41c69084dd02ae 0x2dc2658a6b15fe) (w 0x12c42aa8d411a46 0x35c2968afe8a23 0x15546918d410a22 0x6d43af45118962)) (q (w 0x10ec535850f1802 0x200625884cb099a 0x2dfc350805d02b1 0x137400283e2944f) (w 0x1c745bf8a270e7a 0x10ec53585330852 0xeb425884cb099a 0x28ee25884cd076e)))) (q (q (q (w 0x1374569c0470451 0xc5a57fc11100ba 0x1a4c26e86f5029e 0x3742588aff01f6) (w 0x1c545284c0181ae 0x157c33386350622 0x13ac27a84c90ac2 0x29462b089168e2b)) (q (w 0x39c3314c69898e 0x17d42478223061e 0x6ac55c82ab0e0a 0x88e0e385370c9e) (w 0x8940ad8c690992 0x1b945bf89d70f0e 0x374214871d0e8a 0x30040e3871515d2))) (q (q (w 0x12c416f8a3b01ae 0xce441e85250a66 0x28ec60081c301a6 0x56a19cc511016e) (w 0x1e1c112850f0446 0x1b945bf89d70ebe 0x10a438d871d0e8a 0x374258852d0a66)) (q (w 0x1322111cc0101ae 0x3004258822314a2 0x34c0e1834315d2 0x149416f8a3b1802) (w 0x2de05b85110672 0x319a111ca5719b9 0x8ac0e382731a82 0x2bfc17f863105ae))))) (q (q (q (q (w 0x3ec0fa8bff00ba 0x12c45c687ab0446 0x2de3e680b70226 0xb640c9816f0191) (w 0x1ab4350807514ee 0xedc66784290db2 0x30ec535843b075a 0x117426584cd1106)) (q (w 0x3ee08984b1171a 0x14b45f38cdf070d 0x88e3af850e82df 0x1df419cc653181d) (w 0xd0e280871b1026 0x245a288c6530cc5 0x9041034715887a 0xc5c62681d90456))) (q (q (w 0x249422c84288f57 0x136c0838b7f16f6 0x1c6c1a182229107 0xce619483388447) (w 0x1eaa4ebc3570ce5 0x1a4c34e86f50dde 0x10a41d38c649477 0xd5c66d82ff03ea)) (q (w 0x12c426e845d0a5a 0x295e32387dc94a3 0x2bfe1148c4d0455 0x240a05bc0b714ad) (w 0x56422e801707fa 0x10ec5358c0189ba 0x303e25884cb099a 0x72c634c65f05d9)))) (q (q (q (w 0xaa440c4c5798ae 0xb545138d2699bb 0x3002513c1cb12e6 0x3372441cd651106) (w 0x13740ac828f0afe 0x29ac62b880f0836 0x12c426584cd0876 0x220a147c0b71002)) (q (w 0x132c266843b14d6 0x30c43ce457f8962 0x5640ab806b0322 0x206c40b867f0836) (w 0x10ec27d8a6b102a 0x156425884cb099a 0x10ec5358a270afe 0x15fc25884cb099a))) (q (q (w 0x106c62b87ce8837 0x12c4265857f051e 0x14b4693428f816e 0x193c6a784288837) (w 0xa3a2bfc52d0a66 0x1f3a147c0b712ee 0x15dc18b40b7816e 0x204c37f84610dea)) (q (w 0x220e114822d04e2 0xbb4169825518cd 0x8b413880b712e6 0x133421d80210452) (w 0xa3c06e80670996 0xbb205bc5250962 0x1f32147c32d03a2 0xfc6b94a27816e)))))) (q (q (q (q (q (w 0x2dfc26e815902ae 0x2e4c4004c318d5a 0x1a841f182d50aaa 0x1cfc26e8159007e) (w 0x14cc214874916fe 0xedc53584cb0876 0x12c406f84cd075a 0xe1e19883869003)) (q (w 0x105a62bcaf307c5 0x18d266ec595094e 0x1bc43ab4d1d8ade 0x17442cf86269a4f) (w 0x1b9c37d87aa9a5b 0x88a6b3c5570eae 0x88e28088130652 0x1bfa288c3290a21))) (q (q (w 0x1bd419cc75b0672 0xaa411183dd062e 0x8b41148271053e 0x1d6e21d80170042) (w 0x35ae1d783d3068d 0x35b61ee81f31025 0x35ea6b8c3150c69 0x8542c54d73802e)) (q (w 0xdbc1b9824e842b 0x29c26bdc3071af3 0x741164a718026 0x6ec3cc4d7f8026) (w 0x1bd418b4d818362 0x115c22f860c9b07 0x361614a870088af 0x361e0e2832d05d9)))) (q (q (q (w 0xde26c4c2570459 0xdee183837986f6 0xe9c6b58c991835 0x306e06c84b1075a) (w 0x28ee00f83ad1475 0x32665b085170861 0x1cbc17682610b99 0xdd41ce4d8b8396)) (q (w 0x209c5b4886c9b1b 0xff41eb83169b1f 0x8b40588c749b23 0x2a0a058c25504be) (w 0x2c41734a83875a 0xd843808099038a 0x10d46328cbf06ce 0x1ce460d83bb0846))) (q (q (w 0x38449d86b517de 0x220235ac2d101b2 0x306e0e582d1038a 0x1c046b686f7062d) (w 0x128c2184d938452 0xf4c1dd4d958932 0x1d7c3b1871b0e6a 0x1d6239ac43b0a1e)) (q (w 0xf4c1eb8d978e8a 0x1cc41ee85569b33 0x18d46cc83bb1206 0xf7621d87350cba) (w 0x366e15182970e01 0x367628485010e91 0x8a2150c2a11b09 0x1c04150827118ea))))) (q (q (q (q (w 0xcac6884c759276 0xc5457982069a23 0xd643804af3848a 0xff451d4d85869e) (w 0x108c6bb4a3b87ae 0x290c63a82269aef 0x10a437d820698eb 0x1c021e9c3d307ae)) (q (w 0x2dea6cfc22703de 0x368626584cd0876 0x368e07081c91175 0xcb41938a8f1b3d) (w 0x20da6cfc2d105ce 0xf646b54d8f9b1e 0x46c5f74da5874e 0xe9c6d2842909ba))) (q (q (w 0x14d429780d90962 0x148c3ae8d769b4f 0x2bf42e68ac50f06 0x132c3978a6b1b0e) (w 0x1f2a2e6c1cb0962 0xfc5694da98362 0x2fbc08d84dd15a7 0x12c429a852f0852)) (q (w 0x10c01d82288237 0x1332569cad309ba 0x36b62658dab9a92 0x10241728d530921) (w 0x1d446d2806115a6 0x1d1438e890317de 0x36407084b10852 0xe2c15381a69aa7)))) (q (q (q (w 0x7141728d4b0712 0x19ec5c587d49b5f 0x36c63d787db1b52 0x1e9a6a9cd53074e) (w 0x36045cd8db38c7e 0x36045018db09b03 0x12c426484fb144e 0x351421b87af0fb6)) (q (w 0x36b429b8d530992 0x289c292852d0a66 0x354e3f287e10962 0x36062148afd0ab9) (w 0x2b4c07080d90d42 0x14cc6a981cb0b9a 0x20d22e6c4b10a5a 0x363a6a9c67b0cfa))) (q (q (w 0x1f6c3d781b10c7e 0x18fc3ee4d8f8f96 0x14dc6c787e49b63 0x24ec3c04d8f8a4a) (w 0x2bf41db82d51b16 0x72c26584cd05d6 0x14b42998d809b17 0x72c5698d8b17de)) (q (w 0x289c25885cd1b1e 0x184c29f8d448b9b 0x29ac6c3843b14ce 0xaa455d84cb099a) (w 0x362e21e86129b03 0x369c6c7c903086a 0x36d629780e11576 0x132460ecc1d1a89)))))))) (q (q (q (q (q (q (q (w 0x2aec258852f1b6a 0x2aec2758c1c8a5f 0x291c6c58428983b 0x36d621e8a669b17) (w 0xb941c785430c26 0x362c5f78ad3038a 0x12c46c082a91576 0xb945694db78a3e)) (q (w 0x2c242a08bef071e 0xaa455d8db70992 0xe226dbc4b11b02 0x19c421e8a67065a) (w 0xaa455d8bcf0c26 0x2fbc6d78ad29b73 0x10d421487450dca 0x3074264852d1b72))) (q (q (w 0x2aec6c08db70a5e 0x173451384b10552 0x14cc2588dac8a5f 0x36de2928d818a5a) (w 0x18d414b865718cd 0x10c0e282e30456 0x2fbc26e8ad300c2 0x240c61e84291b4a)) (q (w 0x384299852d0962 0xdd43e54db981b2 0x287c3fa4dbb8742 0x1f444518dbb0cfe) (w 0x10f43098dbb8522 0x14dc2928db9086a 0x36ec60e4db981a6 0x1f4c3d78db90992)))) (q (q (q (w 0x289c2588db701a6 0x173429b85250a5e 0x27745048a789b73 0x36e441e87c9105a) (w 0x14be51384d50a5e 0xedc5f282d50d41 0x132c266872f05d6 0x2d7c26e4a098396)) (q (w 0xb5422e8db98a6a 0x13341758a09076e 0x31d2504c1cb0962 0x18d42de8c7585a6) (w 0x10a42aa8af909ea 0x2d7c26e845d18ca 0x3841d683b30236 0x2b4c5048bef01b2))) (q (q (w 0x143a6ddc4b10396 0x132457e84eb1946 0x2fbc49d87671b76 0x2b4c50480e101b2) (w 0x12c42e6852f0396 0x45c347452f944e 0x143c39a875f09ba 0x133453585250876)) (q (w 0xb445ff8da30996 0x36bc6cf45cd8962 0x1b6c49d869d0f22 0x2ffc2e680d90d1e) (w 0x1cd66d184b105a2 0x137417e81f718c9 0x12c408e85351b4e 0xc6a08ec0d905a2))))) (q (q (q (q (w 0xb9444083610cae 0x15f2440c2d1038a 0x367e0fb8cbf0ce2 0xcdc12080990161) (w 0x367c3ab8635062a 0x10d444082e70163 0x14cc0b68429074e 0x4740d486b50a5a)) (q (w 0x1b6c5f784b105a2 0x1c36b868f0e42 0x47606c86930d66 0xbec0fb866f1851) (w 0x100c05846b585fa 0x220417386b509b6 0x10dc29b81a902da 0x1324275850f1aee))) (q (q (w 0x2fbc3b38735023a 0x1b5c34787210db6 0x36434986b3000e 0xb445ff8da30b9a) (w 0x1494513852f0962 0x2bf4275850e8163 0x13241d9841a823b 0x1d9c0e584b1023a)) (q (w 0x2c242ae411d97de 0x24ec08e85231946 0x72c45d80d917de 0xb446d18bff0162) (w 0x10a2058c4b10a5e 0x2dec3508d6b1b72 0x15f208ec4b105aa 0x204c3a781f31386)))) (q (q (q (w 0x88420443b38e92 0x1ce43ab83bb0afa 0x18d429983b28837 0x714195865d07ba) (w 0x141408e82eb05d2 0x133453584cb0a12 0xa54248411d8962 0x7c4204822b052e)) (q (w 0x204c1ec80610ea2 0x14cc14ac9030e3a 0x14be56981c505a6 0x15f41dd87370eb1) (w 0x118401d80430812 0xa5431a84dd08b2 0xba4195865d07ba 0x47456981c50a5e))) (q (q (w 0x29ac26585090a0a 0x220a08ec4b1099a 0xb4c19982711b26 0xbb4114822d0c62) (w 0x40e4801705d6 0x13345358509023a 0x137208ec4b10996 0x46c5bd8b5f1b22)) (q (w 0x18b42638667087a 0x2b4c34986f505c2 0x36407084b105c6 0x36745af8d7c852b) (w 0x12c4569893b0236 0x14be28480d901c2 0x12c417182950992 0x2fbc2bf4295823a)))))) (q (q (q (q (q (w 0x22522e6c11d0abb 0x131c2e68ad305ca 0x289c058811d0962 0x199e09084dc8b9b) (w 0x10a4365845d0a6a 0x3842588bef000e 0xaa41a146b581b2 0xe221a1c5090526)) (q (w 0x13ac3a283431a96 0xf7c4db43438a12 0x198c3a785cb03f2 0x1d143c1864f0c6a) (w 0x142427584b11b3a 0x71417286b50a66 0x132427585090a5e 0x289c08e82950b9a))) (q (q (w 0x31d208ec4b10162 0x155457c86350b8e 0x109c27a84dd18ca 0x14bc35a8b5f125e) (w 0x282407080d90236 0x4740e58ae915a6 0x46e0588a270962 0x116423086a10835)) (q (w 0x18d426e83b3022e 0x714195865d07ba 0x29ac17485050a12 0x368c26584cd1176) (w 0x157425882d117fe 0x12c41688bff0162 0x9cc484411d8236 0x1a7438281ef122a)))) (q (q (q (w 0xb9c06c832b0666 0x2ffc08e81cb1176 0x2c408d82d11b46 0xff43d540b18962) (w 0x31408dc4dd13f2 0x206208ec3bb0d42 0x1bba14ac8150cf6 0x102457f83bb0e6e)) (q (w 0x116426e803b0086 0x13721eec00108ba 0xf640308aff0086 0xf743a289030dde) (w 0x1be408d441b8002 0x137208dc0bb0dde 0x7c2588b5f1476 0x106c3a2811b084f))) (q (q (w 0x46e258801f074e 0x2e6c2378a030f39 0x46c26484fb0a9e 0x206414a8b8b1022) (w 0x1fa43da81b10962 0x46c6c74295902a 0x3074264452f9afe 0x12c414a82a90a5e)) (q (w 0xa56299852d0a6e 0x14be00f811b1205 0x157609781b102c5 0x287a14ac6430529) (w 0x1ed440687e911a2 0xa5432180d30b9b 0x15743fe42958a6e 0xa543e4882d10d2))))) (q (q (q (q (w 0x2c451380d30a6e 0x29d214ac5251b6e 0xb64668865d822e 0xf8c17a84dc8e6b) (w 0x841d780170452 0x1d6439a86350d42 0x8a23d5c5330962 0x311c3508021002e)) (q (w 0xaa46bf8c4a9023 0x7c6d28c649103 0x234601f8afe9107 0x234426e49b783ea) (w 0x1ba4349811f03ea 0x28261d383e291a3 0xd5c32e8a9f14a1 0x1bfa50fc01f18a6))) (q (q (w 0x312c3c38d7f053e 0x7d40f788810bea 0xbec17f8c6305ae 0x69c1c54a3b86ae) (w 0x195c1238a5d0dc2 0xbd4563874f0c6a 0x8a4149829f054e 0x314c009801d1afe)) (q (w 0x336c51d811f1102 0x12c429983570cba 0x2c414a85371b02 0x94c56646e1944e) (w 0xb5c3758aeb0542 0x2ffc56989b71ad2 0x234439e88831b4a 0x1d12150c01f0962)))) (q (q (q (w 0x1cd43ac87411412 0x14b425882a1000a 0x366a150c4db0a66 0x26dc6b482d70dd6) (w 0x220c6d2873d17fe 0x220600f84b111a2 0x366c3a285c30c1d 0xd843ac874f0e02)) (q (w 0x197439a81ef0ce2 0x12c41508881188e 0xa866c085330a5a 0x20543da8bbd101d) (w 0x2c4370864309f6 0x87432c84c9016e 0xb5c31a45c38962 0xa8462984dc9103))) (q (q (w 0x360425885c3003e 0x196437080b1052a 0x29c462542a1843a 0xa840fb8c47138a) (w 0xa5405b80b11b02 0x38a150c21d0cb2 0xa822e1cc4714e2 0x7c62542a18a4a)) (q (w 0x234616b8d709107 0x1c0a4dbc25d03b1 0x1bb42ab86350622 0x34e469289b70dce) (w 0xa5405b852f09ea 0xf745698005003e 0xf76258821d0162 0x137431a83fd1acd))))))) (q (q (q (q (q (q (w 0x12c421380bb017e 0x7c10e80b1016e 0x1cc42ab8634884f 0x109c62283bb017e) (w 0x2c4258852f09ea 0x7c10e8295016e 0x2ec5af442787ba 0xf742138d7d0e07)) (q (w 0x12c410e80b7003e 0x10c01d8afe87bb 0x1c541ee442789ba 0x14dc263821d052a) (w 0x1bb422e842687bb 0x38c35c86bf0e36 0x2e4a213c0050002 0x2fc22e8cb71b32))) (q (q (w 0x1c563818c4b09ba 0x1c7434f845d0ccd 0x7418b86f50df2 0x109c38a80030026) (w 0x13ac28485370ccf 0x12c414a83dd0992 0xf7610e80b70162 0x15fa38ac8a302bd)) (q (w 0x1d3c39a4a098d42 0x106c21487490d42 0x2c4258852d0a66 0x289e00f83dd043a) (w 0x2d945bc8b7502c5 0x206c3e4889b1096 0xe9c21e891713ba 0x2dc05884d5144e)))) (q (q (q (w 0x149406982a1043a 0x32924eec537098e 0x35fc63386730546 0x18d462582d705e6) (w 0x7d40f7878d0e6a 0x1b0c2e187450e9e 0x15fc32785091b3a 0x13ac05b80b10962)) (q (w 0xa843f282f3843a 0x12c41ee89dd0992 0x194c44043dd8a66 0x22e43768c4c8b87) (w 0x38c62586bf15a6 0x87405b80b10962 0x1f040db87b08d7f 0x6f43ed46ed9146))) (q (q (w 0x22063438a0a8e6b 0x295c2e648b98fc2 0x87405880b70a6e 0x28222e6c52501a6) (w 0x7dc62389c514e2 0x5a22e6c3dd0b9a 0x1a3c3738aff00ae 0x7dc6238a71138a)) (q (w 0xa543e485371136 0x34c1ee85250b9a 0xa8410e80b70162 0x1cfc0fb87aa852b) (w 0x4bc53c42a19022 0x1f442e6c7cb07bb 0x106c15047ab8f5e 0x12c42bf8d9d0e8a))))) (q (q (q (q (w 0x874299852d0162 0x1eac150c5090c9e 0x2dc2588891099a 0x87429b87d3052a) (w 0xa5614a85251b02 0x1cec3d5c1f31ad1 0x137435386a50dfe 0x89c116870300e6)) (q (w 0x1eac11546a795a6 0x1405d807309ba 0x1a6435586c101c6 0x76437386ef0e76) (w 0x68c19883850d4e 0x10d421e85470cd2 0x2c405b852f0236 0x2bbc28f85230a4e))) (q (q (w 0x7c14a821d0a0a 0x220a08dc4b117aa 0x76632e82ff03ea 0x2bbc62d8d4f1025) (w 0x8b44db86688a4f 0x1bac54783fd0662 0x328c3a289031026 0x1a9e577851f0a46)) (q (w 0x10f42a383810cd1 0x7641a986a7086a 0x7c08d8c5309ba 0x2c4258850517aa) (w 0x46e14a821d016e 0x1b1a0ecc2a90c25 0x89a19cc1210672 0xa9c198892917f6)))) (q (q (q (w 0x1cc1ad83511a96 0x15cc2b78aff1162 0x2fc26e89f90c6a 0x1d1421386bf1942) (w 0x353c29b86670a66 0x12c4058852d0c9e 0x2dc2bf86ad0de2 0x88a213c21d052a)) (q (w 0x35fc149829f0552 0x12c429784c9084e 0x14dc08d80b70162 0x193c6a785330a5a) (w 0x132208dc21d052a 0x46c50f8cdb05e6 0x87405884b10a66 0x14d419c411b852a))) (q (q (w 0xa4c14f82a90446 0x5c3ad822d09ba 0x106c60880030042 0x29ac2658509099a) (w 0x2dc05882950236 0xeca179c4b1043a 0x69a19cc3290662 0xe3c11683b380de)) (q (w 0xd0c331829f04ba 0x47431a8d990672 0x1bc437d86e50e66 0x193c2bf87491206) (w 0x106c17985370a66 0x29ac26680b70162 0x46c26585091822 0x47610e82950962)))))) (q (q (q (q (q (w 0x1332179c3530e09 0x47425884cb0542 0x1494370411b8236 0x46e10e82950236) (w 0x476115803b09b9 0x29f214ac9bf0cd1 0xcd2150c91705ba 0x35b4613433999be)) (q (w 0x117465b88130687 0x171c5698ca109ba 0x199433486530ac2 0x87405b80b11a4a) (w 0x13241db892f15d2 0x312a20dc11b0962 0x156c5698635017e 0x109e27a8d390ac2))) (q (q (w 0x156c07180bf0c69 0x193c2bf89170d86 0x2c425884c9076e 0x224408d821d016e) (w 0x199e15a8a808a5f 0x19a613d82771161 0x1a9e3278ab9044e 0x39c18b806f0cce)) (q (w 0x193c35789d50b8e 0x8ac1ff86128ccf 0x894304840a8d57 0x2bcc33985f50d56) (w 0x71c19a8245061e 0x32dc333865f0ad2 0x2fc26e86350aaa 0x1e3432780050176)))) (q (q (q (w 0x155418b46098e8a 0x4009801d1a46 0x1c4c304866781c6 0x15fc37d86c30e52) (w 0x142427584b10a66 0x87405b80b10236 0x1c12304c52f098e 0x171c31a82db0686)) (q (w 0xd0e2aa85650cb6 0xd0a355c65b14f9 0xce426e86630ac2 0x155431a82db018a) (w 0x329469787048d7f 0x1cc11382ab120a 0x157c3538317040e 0x31435586350cc6))) (q (q (w 0x1435f8cb709ba 0x81e3a2878d0c9e 0x18d4331831105b9 0x1a84569855f0ac2) (w 0x1bec3568729040e 0xeb4299864f0afe 0x142430484cd076e 0x2c4258852f09d6)) (q (w 0x81e08d821d016e 0x8ac13f8bab00e5 0x1c1c00281f31376 0x2a3c19880e31aea) (w 0xedc20d86a90d7a 0x10a43a2892f15de 0x14145ea8c111946 0x2c425885230a3e))))) (w 0x87408d8ae9016e 0xe7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,116560313385109),(17,792726454290980997),(20,1044949476249747589),(22,792726454291046533),(25,70126110207819738898407560),(32,8412530502476195242009),(39,1035941177416278159),(40,91819959591047),(57,4612122915425703436329),(59,87421443252359),(60,92918531629193),(61,62871559003799854343397511),(66,761188611106349190),(67,7859249834636969386117),(74,524947029589566527259999912080),(75,35737282273297),(77,118210453299254),(78,62870636662092569238446216),(88,756652571858739241),(91,756652571858640921),(102,720663361554112654),(115,37782953708079925550268453),(118,117110136283270),(120,959354691828908165),(122,35738154885152),(125,30528587061574419704127508),(127,68726255394893),(141,54981420556329),(142,26297162157924637863100423),(157,14429708435),(160,118210990170247),(164,963857191877664901),(176,7416352313939464470676),(183,2535603288355037334744369166016567),(198,14429708441),(199,824254949814952086),(218,213861052022855),(230,454889953395122181),(234,10773389459995748507652),(236,508966136890007593),(243,8707908163811694452869),(259,4612077878328508727337),(265,1071984270166646959),(266,1044962120432017543),(267,8560329690579020873862),(273,170159794680888893517279396277449465905196),(280,1035925232752582793),(291,220455974060076),(316,30239925592079),(318,990909029768831124),(324,508966136420106257),(327,454899300049461268),(330,6678387956154433765413),(336,556722723944793528878353846225607089094674),(347,106115355779241),(349,106115355779217),(354,1787959290313760772),(377,14905261980171605827628),(395,88859811120683203371794438),(396,563017031214809165),(412,95508866433246546079727668),(413,106115557138606),(415,139100905971886),(417,36904310279393325409949768162122838430387185942547),(419,3320765255821304053764),(420,138551150149807),(440,106115691282591),(443,869282149525799048),(444,105015642783903),(445,100616857968790),(451,563017030409134125),(473,713082479541459089932360548361),(476,802210535703367721661031981077),(481,8560226111637156855941),(482,1031445275242733716),(487,70126110207823587592184006),(489,1825632288867770111421064421892102),(494,106115154305177),(503,136904701452423),(507,454910297112125460),(525,37782326455726625119346709),(531,170157966809830716579245566018844681740292),(532,224306412503116),(544,454917444675936324),(555,62129655373895),(568,53331616145476),(583,7382483003),(594,123709689569425),(604,549493036447842323),(606,14351972260597132320786),(631,441403896880578610),(632,3542193743102302847003),(648,68726725025851),(659,2535603285634659092710122595033134),(663,563000536795357225),(683,213861857525859),(686,1013410532143866004),(703,224308761387093),(704,1049456922959610009),(713,140754200436967),(721,140754200338633),(724,136905372541121),(729,614090803816425121863823589542),(737,563003834994483255),(742,106115154255902),(757,508963389319012425),(770,563012083143811134),(784,77380587593335931865243849),(814,47832917008403),(819,48854727040235845792048114989097197586),(820,8388993063),(839,213856219611140),(840,14351814601070975533060),(841,216055242866692),(842,1787951593732325385),(843,3800308532600386084889),(844,213858904293420),(845,3285263),(846,222652312633348),(847,3318039),(848,224851335888900),(849,1071984270166909129),(851,68722631188516),(852,3252489),(853,37782953708079925550424114),(855,563009333827764284),(856,68723839295520),(858,1825632291587963809456677424635910),(859,3219739),(861,1751951388109856789),(862,3252501),(864,3318037),(865,3350805),(866,3186967),(868,3252503),(870,16979230772),(871,3350807),(872,3186971),(873,2875675),(876,3350811),(881,3318049),(882,3350817),(884,3219749),(885,3252517),(886,869283245211238424),(888,3350821),(889,3186983),(891,3252519),(893,3350823),(894,14646976032994075500562),(895,216057927548972),(896,217707194990636),(897,16321605477540953281576964),(898,222105241501740),(899,224854020571180),(903,3285297),(905,3350833),(906,58336316175713729895989278),(907,14499402080404399087634),(908,14905230450026009223186),(909,213861052039244),(910,216060075294796),(911,220458121805900),(914,16040583290),(916,3350845),(918,56631627014151),(919,486444288650321940),(921,3252549),(922,106113677860960),(923,3318085),(925,3187015),(927,3252551),(928,3318087),(930,222657145061452),(931,14647120165776485146642),(932,217709342736460),(933,1801487135586017298),(934,27204004159657834113449988),(935,218259904036963),(937,12684599388),(938,3318097),(939,224307217989731),(940,222108194734179),(942,3318109),(946,3318111),(951,454900949786730537),(952,8892371098750474723463),(954,959377234770149510),(955,138542827675701),(956,18135842856281024290144260),(957,18135842856281025699545094),(959,8892362091551219982469),(965,391847256133091359),(968,391848905400533023),(969,1044962120432017577),(970,47832447229983),(980,8486263457566811160592),(1024,3726674696288017489945),(1033,3320765255823988736044),(1035,8412616116498780954676),(1082,563009333223923780),(1083,4612194980716322824228),(1084,382838957635182617),(1085,382838957366747161),(1086,463909248217432086),(1087,436895898602676292),(1088,8892344059559316725920),(1090,67077793439806),(1091,102265185853589),(1092,328780366661992465),(1093,67624126308374),(1094,34088551882774),(1095,35738154696735),(1096,50583374045204),(1097,99516071190662),(1098,8389361724),(1099,87421443301508),(1100,118211393167510),(1101,9297884160865784561694),(1102,1013397337601654920),(1103,60480052568134),(1104,192970331111500),(1105,869283249036984350),(1106,5645379301272462032926),(1107,30829748429675369062522886),(1108,140754200109225),(1109,454910297179234340),(1110,1044962121573015718),(1111,127008023060630),(1112,8389509182),(1113,118210990121095),(1114,84122639433780),(1115,212942311368808125136680042500),(1116,8301904128514842689648),(1117,30240126828564),(1118,30240126607365),(1119,35737819283488),(1120,7379386762146062336052),(1121,7382482995),(1122,968384434159108228),(1123,855784545856962695),(1124,55529901023268),(1125,1044947826982305928),(1126,9445872508950931939516),(1127,62129655570512),(1128,441397847553171511),(1129,7822144650911939199040),(1130,8892375584755768656008),(1131,56631627382820),(1132,1153060607593250925),(1133,1153060607928959181),(1134,46733808001044),(1135,131407076188334),(1136,72846562326919316090921136),(1137,9445818439365110866080),(1138,824242854582861956),(1139,100615582834820),(1140,8892235973167320187016),(1141,32989040254996),(1142,959350843269759108),(1143,117108257235078),(1144,8389492796),(1145,68725651284021),(1146,35737819299878),(1147,35737819324454),(1148,45633759518740),(1149,201766424133708),(1150,33854018585810625662386222),(1151,35737349390367),(1152,32989040255012),(1153,30226466255621554296102916),(1154,68726255132717),(1155,495452588020785190),(1156,34088551882790),(1157,463926291520200745),(1158,59380406575172),(1159,4612194980717128228932),(1160,10182836929063844724743),(1161,562985691508899871),(1162,454892702644117542),(1163,8389492828),(1164,486444289657053225),(1165,1121527164670107745),(1166,8412616123095850721344),(1167,9445602264932790042685),(1168,8855464076159572877366),(1169,508960090381426720),(1170,360328107062009881),(1171,4169401049959085973529),(1172,563017031214440493),(1173,4612235519708495314993),(1174,2039892),(1175,454914145604223049),(1176,2039860),(1177,67626139820052),(1178,4612122914324849532953),(1179,563003285440045109),(1180,2140029502323630850052),(1181,218254266122244),(1182,414377898519330836),(1183,67625669918740),(1184,1153027620096827559),(1185,454910296508121096),(1186,968382775697006630),(1187,328801260268757017),(1188,810698516166377497),(1189,201764276387884),(1190,88520819679252),(1191,277332120254906584634660798468),(1192,8412616117598292582454),(1193,563017029805252677),(1194,5719941592802475300182913255194642),(1195,328789163828887577),(1196,508960089106333704),(1197,382836208453320729),(1198,1026930671908069381),(1199,68916150978666632218845209),(1200,563009333223923732),(1201,8523296573793340145704),(1202,67627213692996),(1203,141303956250688),(1204,125352715100269),(1205,454910296977907782),(1206,1228886),(1207,563003285440069692),(1208,382843355278901268),(1209,382835108740366361),(1210,105559626096665),(1211,98961750958101),(1212,30239120154649),(1213,2039932),(1214,1753185),(1215,247715573369208839),(1216,30240126844950),(1217,116558836539476),(1218,391851654179504150),(1219,328785314934104086),(1220,563017031214735452),(1221,238708374114467845),(1222,454892702174330888),(1223,1761303),(1224,68725651243059),(1225,563000534983155732),(1226,3726571094801937383449),(1227,131945757810729),(1228,1294433),(1229,292764215905927199),(1230,563017030140862524),(1231,33854018585804027250196524),(1232,116556621946973),(1233,563017031214342189),(1234,905316444572688532),(1235,120960573808661),(1236,959350843269857414),(1237,495452589698629654),(1238,508946894765105169),(1239,118210789040275),(1240,118209782145156),(1241,563009333827960868),(1242,68725181653069),(1244,508963388580765734),(1245,60480052568102),(1246,13356163207),(1248,131957435981998),(1249,4095641104608263618604),(1251,14832083004),(1252,35737349382169),(1253,62129320009798),(1254,62129655570480),(1255,508967237945180222),(1256,9445872500153832251552),(1257,9445818439364976574623),(1258,563017031214735420),(1259,67077591801911),(1260,563012082606833700),(1261,138549069316183),(1263,87971199107205),(1264,117111142907997),(1265,136905372786913),(1266,508946894630821896),(1267,508946894631018513),(1268,1153027620096696465),(1269,9445818439364976763040),(1270,127006345191599),(1271,109408319979558),(1272,1139534413736370321),(1273,103366240837765),(1274,103366240018453),(1275,1080990368634101844),(1276,463918595878494230),(1277,127558852092039),(1278,6936791004618454507588),(1279,9445872500153832145056),(1280,77380144857962415681773744),(1281,360328106927792145),(1282,1085473625753428145),(1283,127005875159175),(1284,4612077878325421326340),(1286,16040517807),(1287,12282355862),(1288,8560329696077853819015),(1289,56631627399206),(1290,8855391997672062066729),(1291,8892371098750474584199),(1292,9445746381770133438623),(1293,139101174472878),(1294,869295344537821334),(1296,9445818439364506919072),(1297,9298185943824139460677),(1298,32946549349750620708782124),(1300,14647106647829904506884),(1301,824242854582960260),(1302,454896551270432809),(1303,9445602261084499468448),(1304,4612194980714644938793),(1305,4169401060404647960601),(1306,454893802491289620),(1307,3136320334185749331972),(1308,508960089106317320),(1310,508960089911697440),(1311,6678284360167790911561),(1312,382843355748802580),(1313,31131979875570177766735876),(1314,33853944789827131569438764),(1315,1837530776884428881),(1316,33853944789827131569438781),(1317,1270064574955216919),(1318,508967237811044429),(1319,563012082607071317),(1321,2361457992901419450412),(1322,68727060865084),(1323,1482852),(1324,563005483322286121),(1325,9445818460806795624557),(1326,4575067281746565644332),(1327,7121280982050014674960),(1328,26575904844),(1329,1744440747103489872843257378029572),(1330,25993897505195122300600324),(1331,37480722248671019093557292),(1332,490942942623146004),(1333,6107602964),(1334,15089819488501457166344),(1335,968378385771577503),(1336,22542538678277),(1337,563000535318634528),(1339,34088551653395),(1341,118210453495967),(1342,4501496501875354673202),(1343,53332421550148),(1345,633901768398830479986183807017),(1346,4501460462632102674469),(1347,382823562593116179),(1348,45633893752854),(1349,25692551701197325070286852),(1350,118208171532420),(1351,1819489987478298665),(1352,558497486722416716),(1353,463924642386993193),(1354,4169419068205819101221),(1355,118210453495905),(1356,14429905028),(1357,3691388975),(1358,118210990497894),(1360,454910296977907720),(1361,3726625152843020312601),(1362,247725470047715335),(1363,563012082741321796),(1364,14647097623035846582297),(1365,9298185950420471021628),(1366,14646962519995230396420),(1367,279253416822431769),(1368,68726725288021),(1369,68725651243067),(1370,4612194980717128228900),(1371,68727060865116),(1372,8187682863),(1373,7583948848),(1374,1482876),(1375,77380144848943668265959486),(1376,217709812596812),(1377,33853465129440271045066768),(1378,37480832969667857997201452),(1380,8194999685837718226485474987745324),(1381,167679415926828),(1382,33852284393686771224117264),(1383,486444287844851717),(1384,15503909065),(1385,391858250309730311),(1386,981902929958609095),(1387,25390246441303524251942918),(1388,118199647674376),(1389,1769964133593341970),(1390,3579073716051450904620),(1391,14429634631),(1392,14429905055),(1393,1135025314268676150),(1394,463909248888660009),(1395,167681563672652),(1396,68726255427661),(1397,30239858483222),(1398,56631425687559),(1399,68725651284027),(1400,2662705),(1402,56631627227183),(1403,27179884620),(1404,59380540940324),(1405,30528771529027799841030148),(1406,55531578957860),(1408,6913015887),(1409,18610672678221916912980718385530798089),(1410,59380540940356),(1411,787366741281572059507386073118),(1412,1837521980522930254),(1413,123616465476733266517180420),(1414,14428987415),(1415,118210789040263),(1416,118210990366855),(1417,6107603012),(1418,454903699236519941),(1419,1819488887765319724),(1420,8560329699926614810760),(1421,8892371093253386739848),(1422,138549069316193),(1423,27203708975711765798461486),(1424,436895898267099168),(1425,283744370790965256),(1426,132504104681649),(1427,7822068058931142991945),(1428,14430101705),(1429,70126110207819738898301060),(1430,100066162122806),(1431,7674750867053080666247),(1432,68727060881470),(1433,126454441230433),(1434,125354929586273),(1435,131957436063918),(1436,5302198340),(1437,3800484178484821090336),(1438,56631426146377),(1439,563005485335814217),(1440,292764215704543257),(1441,1761351),(1442,12027664488512367419431),(1443,13466573575556983988228),(1444,277331515718200808123054522372),(1445,463904850171019311),(1446,463906499438460975),(1447,463901001544548359),(1448,2089231806845254059076751080964100),(1449,56631426162767),(1450,109406776270916),(1451,454914145603756037),(1452,563017030878896181),(1453,1013431426489106636),(1454,33853944789819433645621292),(1456,1153045213558153376),(1457,563012083211083824),(1458,905323041642455173),(1459,9445872482560639352992),(1460,1139543209829392544),(1461,968374535937269908),(1462,14429905049),(1463,815239503753126021),(1464,508966138030718993),(1465,720663361822457991),(1466,716156463525970052),(1467,454914145604149268),(1468,87971199090823),(1470,1035932380182200488),(1471,1842020078028251140),(1472,161084493905996),(1473,454917444139032612),(1474,508946894630887441),(1475,69520245214845237038596230),(1476,77380144848956865694474416),(1477,1153054010859135136),(1478,391858252256043033),(1479,35737819299862),(1480,4612194980714980483113),(1482,436884899660742676),(1483,292764215570333727),(1484,1153054010859290825),(1486,35737349382161),(1487,869282149525799060),(1488,905316444102901908),(1489,5132046386948918436923737523142832),(1490,1013416029299327124),(1491,279253417023758361),(1492,6235715653377287422097),(1494,136904768757953),(1495,549493036112338997),(1496,30240126787609),(1497,1761415),(1498,436884901674221599),(1499,8560329699926144893096),(1500,7121289985950399848601),(1501,1153045214430503065),(1502,1139534415548391577),(1503,563012082740944927),(1504,35738154688537),(1505,292766964819157017),(1506,968373436022988947),(1507,35738154885168),(1508,1153045213625196697),(1509,35737819324438),(1510,391848905400557593),(1511,508967236401635369),(1512,9187518998432269648040),(1513,126458267287752),(1515,8892375602350102446216),(1516,905324141154082951),(1517,127005875314838),(1518,905316444572688534),(1519,131957436039345),(1520,72241878047169870420320452),(1521,83817668090351429750174463972108966541871640085774354),(1522,224307687694414),(1523,3320765255824324354092),(1524,88859848212345678522023942),(1525,4612235519709502054470),(1526,711647912471830561),(1527,1842018980395655174),(1528,901253294632539205489865859109),(1529,139103322202266),(1530,309521884936805635531355602950),(1531,563017029805056045),(1532,1040457421293019305),(1534,563000534513369133),(1535,391858251249369095),(1536,2028463815869400595801986396504084),(1537,14462751817976295047214),(1538,184665178586120209),(1539,9445602264933595340953),(1540,490936345016475718),(1541,27204004159657838140555282),(1542,9445746381771072995481),(1543,3689740674640413638676),(1544,563003285574426644),(1545,6752269527285920596103),(1546,8560081978854747472005),(1547,1153060607592603709),(1548,131957302001805),(1549,143617669242663352779558404100),(1550,558508482644123696),(1551,563012082606809141),(1552,761196308224704645),(1553,1040449724912705683),(1554,77380587593332632860598448),(1557,454892702778163205),(1558,463893304023654407),(1559,3210062261837581459476),(1560,8295720954246004785564738170028036),(1561,463918595274121235),(1562,2271751207637107473949635981131780),(1563,33539064520742),(1564,495452590436966473),(1565,391843405828882440),(1566,2292159903144730675211312935616516),(1567,54432000286740),(1568,10846928735012546469897),(1569,508962288800735305),(1571,47832447107091),(1572,563017029335531597),(1573,1918569481602930360324),(1575,968373436425642131),(1576,8301994206003068993669),(1577,3209981195393813356548),(1578,62127776063527),(1579,6612367618688432753611712451985414),(1580,307043285955912527111399260236),(1581,563017029805154349),(1582,688320656035437137980463185938),(1583,14429773959),(1584,14429528199),(1585,60477300727830),(1587,391854952915779628),(1588,4612176961917619044372),(1589,30829305680793252013326340),(1590,117662039179350),(1591,1071983720276877513),(1592,1071983720276615337),(1593,8412679160296561352741),(1595,21762140573662811898560516),(1596,30224768984008543076139012),(1597,17531416839961858464342022),(1598,508967237542551600),(1599,56628540252207),(1600,14429905043),(1601,454892702778335252),(1602,1044931881915957381),(1603,86863633391633),(1604,116551789518869),(1605,954796109908557849),(1606,3542193746401240399948),(1607,247606143699950350403966746630),(1608,9445800424966601416864),(1609,7584186447),(1610,32644723754748930249170997),(1611,1115172026699411581397522211702699762328633365),(1612,77380587521268990099398816),(1613,68725651497020),(1614,454896551270432813),(1615,1044962121572753543),(1618,13503521126143398363185),(1619,222854899623056136557652131844),(1620,990909029500002437),(1621,8117526773515532419205),(1622,130857386434599),(1623,391847256133115929),(1624,3726656680787848798228),(1625,963883583378350217),(1626,454892702644117512),(1627,30830929165428868883472390),(1628,118209782268057),(1629,4095641109555126394930),(1630,87971199082632),(1631,463904850171043881),(1632,563012082741321776),(1633,36876037869833034429464607),(1634,139625333820366856),(1635,382835107062530056),(1636,309519165997544756920166334510),(1637,14905532195049400811564),(1638,9445746396615688069265),(1639,391843405828792327),(1641,391851654649405465),(1642,1328595429071634469),(1643,855784545655709849),(1644,3394583752918373408805),(1646,8892371098750475092164),(1647,55531914371117),(1648,1842007985816510510),(1649,240188478282967622498522669102),(1650,31131795439656287464644612),(1651,179771359150084),(1652,37782252628212986168188974),(1653,3800484189480675614761),(1654,436884902143983641),(1655,161082346160172),(1656,68726725238869),(1657,968378385771577497),(1658,328789163828871193),(1659,2398315446753254703125),(1660,4612194981816908029993),(1661,463906499438485545),(1662,563012082741026871),(1663,309518561313305554164793163820),(1664,508963389520404553),(1665,382843355748802585),(1666,508966136688746544),(1667,2089231806845364757556692634509333),(1668,17531453733450004876681220),(1669,6678284360168126455881),(1670,88255311515560969450618884),(1671,222852783928994738480156295172),(1672,68723436593188),(1673,802208117704141020217829785625),(1674,30226244885681618611650564),(1675,3726625148993857298457),(1676,563005484866117705),(1677,212942009211234776664934236164),(1678,4501505510174121058354),(1679,88859848225865822313324567),(1680,391859898503290888),(1681,454917444138770437),(1682,68725584339004),(1683,161085299392611),(1684,436891499951816712),(1685,7382507579),(1686,77380587593330982452273328),(1688,562996686625349657),(1689,14942295080455551303696),(1690,283753167957860360),(1691,143617668984422448746939432964),(1692,8389492827),(1693,68726724976693),(1694,309517654139239919536151314476),(1695,508942496182009901),(1696,454917444139106381),(1697,62129789599789),(1698,4575224926977527496780),(1699,454907547997511750),(1700,4575224926977527496773),(1701,222105711403052),(1702,9445602261084499345567),(1703,563017029469773901),(1704,508946893221715985),(1705,1157564208629153856),(1706,67627347927078),(1707,4575080794195117850668),(1708,14647106637931078631428),(1709,56630687752199),(1710,56631426015279),(1711,19647332235249081842548777),(1712,508950742452011053),(1713,14647097629632178044934),(1714,391835709247488007),(1719,2069028635076703945660931598630918),(1720,441397847553171506),(1721,37936372719621),(1723,1567320846489067599),(1724,106115691372716),(1725,106115154411670),(1729,118478493701241618152095750),(1730,1783461190794838047),(1731,292763115857453076),(1732,490917101146767368),(1733,123314603001751481291939888),(1734,9445602263833748177055),(1738,132506252427473),(1739,3763586205431351590988),(1740,30226798351064124178899015),(1741,1783487578738401321),(1742,1783494178157273166),(1744,247613700556333164107648778244),(1745,382836208453361669),(1746,27204041057644087159070738),(1748,123705863905310),(1749,307038147393944827686363447316),(1750,37480242588286357860892692),(1752,2072676),(1753,139097885409296),(1754,37480722248671019093499948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690340,get4 s2690340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3c22e81f10239 0x1ae4360871b0d32 0x245a08ec0e31896 0x47405f864f14fa) (w 0x106c1db8331084e 0x12c444884c915de 0x46c57480b1016e 0x39c2b142dd843a)) (q (w 0xf4a20dc5550686 0xf4e113838904ee 0x109e35e86f70ccd 0x143a28343196d) (w 0x1aac67486628687 0x1a9c1a184dd018a 0x270c6b743438c9e 0x18d433982db018a))) (q (q (w 0xd0c0e3855f1a96 0x1d1432784b1075a 0x13ac08d8ae90a66 0x2b241e940c5800a) (w 0x171c2dc865f18ce 0x1d143c685690d4e 0xb6e2758533196e 0x9ec11583b30719)) (q (w 0x19cc1948813151e 0x71c0738d4b0d5e 0x137420d8cb705b6 0x31426680bb017e) (w 0x14dc03984b1000a 0x2ba429987450c9e 0x1b9416e84eb0236 0x87410380b70afe)))) (q (q (q (w 0x198c19486fc80e7 0x2b4c2af85610c6a 0x109c26683b71276 0x14cc327874900e6) (w 0x2c425882dd09d6 0x81c08d8ae9016e 0x29645f34073843a 0x7dc22e8cb7075a)) (q (w 0x45c623865d09ba 0x1cc57484b1000a 0x2822062c4eb0236 0x14bc06284b115a6) (w 0x28220e3c11b076e 0x46c1db852f018a 0xbfc22e816e840f 0x2ffc0fa84dd0c5a))) (q (q (w 0x71c2af8207023e 0x46c0398ae90962 0x2f9c3c58be2838f 0x46c0398ae90962) (w 0x2b60d480ac840f 0x6a63828acd0dc6 0x1c3c36d80ad0569 0xc6c52586d70da2)) (q (w 0x14d426e82f70352 0x81c22e845908c6 0x640e68a7103de 0x18c42aa8c4b0026) (w 0x196c2e385b90cbe 0x2c42b4856715a6 0x8742758505016e 0x71c266852f018a))))) (q (q (q (q (w 0x6608d80730962 0x38c26e81b50d71 0x133400c801d18a6 0x14bc27580c5038e) (w 0x87405b80b10962 0x6608d807315d2 0x1b7435b89550dfd 0x137417b838b034e)) (q (w 0xa4c153820708ba 0x312c3c881cd14e2 0x159c56986310aaa 0x141400c80b70162) (w 0x1334062821d09d6 0x196c03984b1038e 0x197c08d85b90b8e 0xb5c08e40ad8a5e))) (q (q (w 0x171c056801d01ce 0x6457480b1016e 0x14bc062821d09d6 0x1cc25881c7099a) (w 0xcc408e40738236 0x1cc3578acf0652 0x13ac06281c7099a 0x2c405b84b10a5e)) (q (w 0x6408d8ae9043a 0x14943ed40198fca 0x1f3c321801880e7 0x1e5a00cc21d0162) (w 0x132a056c7d30366 0xb445ff40b181be 0xb2c5108a18816f 0x6dc3e540c58d0e)))) (q (q (q (w 0x16c204411b8fb6 0x77c2ea856a80b7 0xcf415b411d8b42 0x6d60d787ca8353) (w 0xe8c1ce836f056d 0x286c15b8a2e838f 0x1eda0e6c1c7067a 0xb9a103c80d01be)) (q (w 0x94c1c442a78c5a 0x81216dc2e7191e 0xcb438242dd8ae6 0x37c40a4343864e) (w 0x17442b543b38f82 0xf6426e43d38b42 0x1f540d889a48837 0x37c40c44278f96))) (q (q (w 0x25dc3d744638f8e 0x106e08f841a8a3f 0x1e5a291cda90fb5 0x2e220d6c7cb035a) (w 0x12c45c6452f8b5a 0x1f445c687ae8a6b 0x196e21387da8c13 0x303a333c133118d)) (q (w 0x1faa07dc0fb0226 0x6f43e946a7836e 0xb7616e86348d57 0x3532356c55517d1) (w 0x38438141a98352 0x129c2d686248d7b 0x1b060108da08d7f 0xe32368c32d1939)))))) (q (q (q (q (q (w 0x1f3236bc3530536 0x9dc10246e18032 0x1c0e623865d0dfb 0x27f23adc3af080d) (w 0x27544c48325098e 0x3143e187c70b72 0x1f043d886ed0c8e 0x16743c9478b81a6)) (q (w 0xdd410783048f1b 0x1f443c8c7cb0fbe 0x35c258857f1616 0x1b84327878b01ba) (w 0x15fa3c5c5370a4a 0x1e2c3e947ab96fe 0xbfc0b78a568f17 0x1a845ff80470c62))) (q (q (w 0x44c5c680d701ba 0x1e2c2bf84b10f5e 0x5be3278d4f0a66 0x1554598830f0671) (w 0x1f843c887dd13aa 0x1f6c3e888810c8e 0x1c9c370811b0c9e 0x193c6a785330e8a)) (q (w 0xce629285370a5a 0x6419c80fb0f5d 0x5be3e787d302de 0x1f2219cc6a71049) (w 0x82418246a78c86 0x1e460b78abc8f17 0x71a07dc01901f5 0x3ec40681a98352)))) (q (q (q (w 0x1fa433f81b70a3e 0x205440787b51036 0x14dc29286e10f22 0xd9c16e40fb82de) (w 0x5be17d82fd0cde 0x6a633f81b70351 0x76c0f088e51af5 0x16e445c41c785de)) (q (w 0xc9433187db0fba 0x228c6098647038e 0x71e32785250a6e 0x2ee411988970e29) (w 0x1f2c17781e103b6 0x2cc43ac85c28467 0x16e42e08be718ce 0x1f2c3ed80c50fc2))) (q (q (w 0xc9419d866304de 0x1d1445184b10466 0x14cc296864f1a9e 0x149429b81c70fa2) (w 0x71e6cc8634818b 0x1f2c03e812d1149 0x31407480ef001e 0x1b8455e85370a4a)) (q (w 0x8c2062c7d301f6 0xe640af8209041e 0x3ee1ba812f19ae 0xdc2062c0c50f9d) (w 0x4b660383a30582 0x3072104c10102c5 0xed42fa84c9054a 0x1a4c37f878f0afe))))) (q (q (q (q (w 0x81437a86fb0e3a 0x15d413d82d7008e 0x137463182fb05fe 0x14cc29685250962) (w 0x8c600c83570cba 0xebc2668013080d 0xb061d78ca68467 0x12c426383b71861)) (q (w 0x37435042dd8032 0xb7460043b581ae 0x12c42bf852d1122 0xa8216ec64f1a9e) (w 0x374263890315de 0x14cc29682dd01ae 0x3146a784b10afe 0x2fc38c42a18c9e))) (q (q (w 0x2bbc48b855b0c6a 0x193c00f84c71206 0x1e343ef42dd8e8a 0x35c06e8b0b0faa) (w 0x1c561e884b10f5e 0x1c5426682a10f5d 0x12c426e857f0dc2 0xed43d742a18fa2)) (q (w 0xff469087ae8e2b 0xf6438a84cd1b4a 0x13742bf852d0542 0x740ea42a18962) (w 0x1f142aa85670ac6 0x2f6c3ef41d58f86 0x1c56129838e87fb 0x2242150c2a11579)))) (q (q (q (w 0x1bc40ea47199b56 0x12c42bf82dd03ab 0x353c299852d0032 0x1eaa3c6c64f018a) (w 0x191c3c6879181ba 0x1f44150810117b6 0xeb40ea478d8dc2 0x1e4400c87c30afe)) (q (w 0x4045ed86470f1a 0x75637087d10542 0x1f14356c72d0d59 0xedc52b478d8f86) (w 0x15fc37d878d0f56 0x6425881d5099a 0x4045ed864709b6 0x75637087d10542))) (q (q (w 0x18d41c583110e2d 0x155437a86710cda 0x1f743ef8d1f113e 0x136c00c84b1029a) (w 0x7543538719020e 0x4043e8864717b6 0x1b8406284b10542 0x756299852d0a4a)) (q (w 0x88e59885f30445 0x136c17884b10c11 0x75606281d50462 0x172c150c5ef0ce5) (w 0x149c48b83ad1a96 0x12c426382dd18b6 0x193c6a787450f06 0x149e4d2881e85bb))))))) (q (q (q (q (q (q (w 0x315a304c9a51089 0xf8a05fc005017e 0x38c000801d11ae 0x52c3238609017e) (w 0xc14392858c817f 0x27e43e887df041e 0x193c26e83d1017e 0x14b4299871d0e7a)) (q (w 0x2fe29285370a46 0x2fc05d89110241 0x14dc37084b105ba 0x193c6a785330a5a) (w 0x52c2bf86cf0d86 0x295a05fc0c503aa 0x269442340e3875a 0xb7609787ca8243))) (q (q (w 0x486291812117b6 0x16360af8089001d 0x163409789a50fdd 0x4841ef86a10172) (w 0x149c6098a57076e 0x148c25884dd01c6 0x2fc26685230412 0x14dc29284b10afe)) (q (w 0x1f4205cc1d50dc2 0x102c02b815f05ba 0x148c6a284370cb6 0x137401d8406817f) (w 0x131c05f412187b2 0x14cc29685370a4a 0x2fe05c81d50dc2 0x12c405f80e30991)))) (q (q (q (w 0x149c16e8162817f 0x14dc2928523017e 0x288a05fc6e103aa 0x38e1fd86470c86) (w 0x196a104c37919ad 0x2e405f84cd01c6 0x75429b85250962 0xeb411140b98dc2)) (q (w 0x1f543ef867304a2 0x2f645ed834b06f2 0x1f44007812f0cce 0x10ec32785230f96) (w 0x351444884b1099a 0x3bc44884cd0876 0x12c405c80d301d2 0x14b429b8525018a))) (q (q (w 0x2e60ea86e10a66 0xb041198c530999 0x3141ab865d0962 0x2f743ea40bf823e) (w 0x136c05f80e38a46 0x75405c82310202 0x149429b852d0a66 0x71a05cc6e1018a)) (q (w 0x2fe258864f0a02 0x31c205cc0b90f9d 0x1fea062cbf91382 0x8d42cb8291183a) (w 0x1fdc57e81c30476 0x4bc3fc820f17f2 0x102c1e8805702be 0x15fc21b84dd13f2))))) (q (q (q (q (w 0x2fbc35a86bd0a46 0x12c409084cd01a6 0x14b429b85250172 0x147c26641218296) (w 0x2e416f84b1038f 0x88e16f851e83ab 0x13240ea81210fa1 0x34c21341218962)) (q (w 0x14dc25884cd0463 0x148c0af42dd8242 0x4bc266842781a6 0xb7442187f50126) (w 0x48429b85250962 0x163612e82e685bb 0x352c33986070711 0x193c19786631346))) (q (q (w 0x19cc65283888c13 0x75616e81d48cb7 0x6c426680d30a4d 0x81c26642dd904a) (w 0x4840ea87eb05ba 0x149405c82df0962 0x12642a741218a6e 0x4843e641d58cf6)) (q (w 0x9740eb41218032 0xb7619782ed0cc6 0x1f4c1ba868711c5 0x83c4dc87de8a4f) (w 0x1f843e98a1d03da 0x6432782dd0a4e 0x6c409784c70172 0x20f216ec3ad075e)))) (q (q (q (w 0x3512293c6870cf6 0x10a4378852505ba 0x484299852d0876 0xb7409780e285bb) (w 0x1f2a071c5370a4a 0x2ae41c442dd8a6e 0x38e07182dc8ccf 0x245c417855b192d)) (q (w 0x34c31a8d4f01f6 0xb8419783330656 0x193c44a8891064a 0x82207dc0b90962) (w 0x1f8408e83d3045e 0x4761d287e50fba 0x2bb43d380c50f51 0x4743018c3d0912))) (q (q (w 0x369402b84dd0812 0x3642138bef1752 0x2e4258889101a6 0x6c4097818f0296) (w 0x10a41d683a7075e 0x3ec29b8525074e 0x38c0d8812f17ba 0x31629685330242)) (q (w 0x14dc06282311121 0x1f6c29b87cb01c6 0x14b46a440c58a4a 0x2fa071c5250a66) (w 0x2fe1d68da505aa 0x1eba062c0c50fa1 0xebc05f84dd0f56 0x12c43278d4f0a5a)))))) (q (q (q (q (q (w 0x149440080b8817f 0x4400740fb8f5e 0x4fc09c80fb0776 0x193c6a7871b0e62) (w 0x2e405f852d0a66 0x4762f7860e81f7 0x344c3188be907f9 0x303c000802109b6)) (q (w 0x3ec3d788010776 0x1c6c39886fb0a4a 0x131c29685331a9e 0x31405f864f0afe) (w 0x1f2c00c80b90242 0x2c43d740bf8a6e 0x12c405c80c5017e 0x2c407181208163))) (q (q (w 0x2c428f88908163 0x1f4406280b905be 0x8da058c0190f9a 0xbaa05fcc8503d6) (w 0x9640eb40c583ae 0x327207dc2e901c7 0x2f9431a8757192a 0x9dc33783610dfe)) (q (w 0xbf417d86f50df6 0x12c426d83d702de 0x100a090c53305a2 0xb042148139886e) (w 0x137411981170d42 0x12c405b80190242 0x14cc29680b90162 0x18d42b983e28243)))) (q (q (q (w 0xbec37c866f0e82 0x14cc26d816f05fa 0x148c0b087d4827f 0xd1a0b0c53d01a6) (w 0x1334175843b0042 0x40408b816102df 0x14cc090813f09ba 0x2dc16880190a5a)) (q (w 0x2c405c87950962 0x45c28f816e82c3 0x14cc090813f09ba 0xb4416f80190a5a) (w 0x2e405884b1016e 0x109c0b7416182c2 0x1f0408081170126 0x210c09f853509ba))) (q (q (w 0x149429685330242 0x12c405b82d10032 0x58405880b90f2a 0x147c29181628243) (w 0xb0409f84dd0202 0x64292852d0a66 0x13243ca82d105be 0x132c06c80b701a6)) (q (w 0x2e405884b10242 0x27042c340198dc2 0x2de14689c08163 0x3e205cc26114a5) (w 0x3e606580090266 0x100a090c5f90b0d 0x1a04326413f8872 0x26220b7c5ab02c3))))) (q (q (q (q (w 0x2544266418f92ca 0xb610d802c83d7 0x30e2104cab90239 0x1414265422f8bd2) (w 0x8ce2df8cc88463 0x6dc50c82650745 0xa3613d867284cb 0x183a1a3cc5518d5)) (q (w 0x10c21e9c61308b6 0xdc21f1c5170a3a 0xb8c2b343fd8bba 0x116e1ad8666884f) (w 0x16e41d6896513a9 0x15fe14d811c8acf 0x27522fcc05f02b1 0x24ec3b54667865e))) (q (q (w 0x1ad60808bca8d4f 0x23aa35ec0211481 0x26f400746c3865e 0xa0e141821a8dc3) (w 0x1c5e28485011025 0x1c1238cc55f0999 0x24ec6c247258dc6 0x1e3625185528eaf)) (q (w 0x193224fc49f0c4d 0x32f451547918b36 0x16ac32647a982ce 0x1ede10089388f57) (w 0x75a3e2cd411a89 0x200617482eb065a 0x1532406ccef03ad 0xbca407c9d11932)))) (q (q (q (w 0x1b0417642f3869a 0x9646ab46c19482 0x351240ac30f1023 0xe14309481988fa) (w 0x22e65d687da9107 0x306a463ccd50409 0x121c50148e38392 0x24460cf8c0491cb)) (q (w 0x2df24aac6430f9d 0x1cba4a0c3051282 0x1f9a4b2c2ed182e 0x17dc31247e7836e) (w 0x26960d78d8c9313 0x218a4dbc2b70479 0xa1410945d18ba2 0x2c6058858a8427))) (q (q (w 0x3682142c4a71a59 0x38c43d49b985aa 0x125c4c449bd92b6 0x27615f809c892f) (w 0x59a15fccfb0fa1 0x6740ae4989825e 0x1a741a149bf80d6 0x2756038815c938b)) (q (w 0x25624eec2d31025 0xa6c1a149fd80c2 0x28260e282e69407 0x1c12505c0610455) (w 0x19ec6124a1d838a 0xa1633d8284943f 0x2e8a096c1af0259 0x143814285850a)))))))) (q (q (q (q (q (q (q (w 0x289e1b0848e8e07 0x15aa515c1910a99 0x1b40ae4a2f879a 0x183a528c19d1477) (w 0x7241754a5784c2 0x29c66aa888494b3 0x271253ac17309f1 0x72c4b24a7981c2)) (q (w 0x29f600c87d692cb 0x1de2540c2d505d5 0x2a3e14782ed03a6 0x134a54fc6370fc5) (w 0x1cbc3ee40318062 0xe2c501838c957b 0x1f5a563cd4b1407 0x72418b4ac98c82))) (q (q (w 0x2b3e00c8ac8862f 0x184a569c6450fb9 0x1082579c25d04a6 0xa946a54aff893a) (w 0x2dee1a18a8e96bf 0x2d7e1c58b5f071d 0x2e4e17681d10ef1 0x74c61583b11191)) (q (w 0x2d7c12083428763 0xb4c1744241958e 0xd8466788c69193 0xbf461d88eb06ce) (w 0x44c16888bb05f6 0x203e33f880e918f 0x1c56196871505d9 0x360a563c1a10715)))) (q (q (q (w 0x6440ad4b5f8d26 0x2e8e0a9840a9737 0x8b25d4c731077d 0xb445a04bab99ee) (w 0x16e244805a97ab 0x39634786b901c9 0x7bc48446b98176 0x47c5524bd986ce)) (q (w 0x2f6e0de8b68954b 0x269e3b789a705d9 0xbf25eec2d11459 0x2fe61688be383ee) (w 0x351a5fdc1af16d1 0x122c3d34bff88f6 0x301e1388acc9803 0x3da607c3a51231))) (q (q (w 0x146c5dd4c138196 0x305e24e85489777 0x286a60dc6010c45 0xa4c1c64c25857a) (w 0x2fee5fd87d0984f 0x125a614c19b0f95 0xd6c61344978b2a 0x30c664885e0984f)) (q (w 0x1b7a61ec0671315 0x1dc0074c459276 0x311e08b8d5880ef 0x10242018017077d) (w 0x36c06a86a0989b 0x26dc1b7830498a7 0x1f9e3f38802936f 0x2eea401c67b1731))))) (q (q (q (q (w 0x2dfc39c4bbb8cfe 0x315e08d854e96ff 0x27ba544ca8913f1 0x23b40b14c5b83da) (w 0x94c4e64c6593be 0x2c560348b1498e3 0x44608883df1355 0xf7e4d582f70af9)) (q (w 0x44c66986711355 0x1bb629b86ec9357 0x1e5a63acacb0565 0xc9c17341a38346) (w 0x31ac37a81d30dfe 0xbec08f86d1040a 0x47e16889090cba 0x22ba368c3ad121d))) (q (q (w 0x72c5c148af826e 0x2e0e0808158921f 0x6160c1818502ad 0x132a648c029001d) (w 0x16642c248f991f2 0x325e06d893a992b 0x39264cc1ef1a6d 0x2ab2072c93b1b3a)) (q (w 0xb4406a80db1932 0x274c5028a18955b 0xebc2664a059442 0x33c18f81749443) (w 0x221c01b431f830e 0x3c125826b04ce 0x2ecc2f0840d0826 0xc7c335863f09be)))) (q (q (q (w 0x2fcc27180cf030e 0x1524253854d085a 0x61c4b6440d8a2e 0x145c2a68acf09f2) (w 0x104e00c87d8830f 0xbfc3e8440d881a 0x2f2c3f4488786ba 0x100a3f4c8870fd6)) (q (w 0x7b43f4882f123a 0x190c30d86150b0e 0xc7c09b83d10cd6 0x2f4c27184df0202) (w 0x2ef40c3846f17e6 0x15340dd84af0c7e 0x10b428b842f0a92 0x185600c87d9081a))) (q (q (w 0x18540c381c10a99 0x186e28b8549095a 0x1f0c1d68b5509bd 0x152423787bb0f7e) (w 0x145c31f840d0032 0x18741cd47e98c2a 0x51c0ba866b06de 0x138c5d980cf063e)) (q (w 0x15340c3854917e6 0x1b4550461d8a2e 0x18743d1885b1082 0x18fc256861b0fd2) (w 0x6428b854908de 0x1782206c40d0c2a 0x19ac12585e18c7e 0x138c067831f02ea)))))) (q (q (q (q (q (w 0x10b4206841317e6 0x2b240c385170a9a 0x92e3208830830f 0xc7e0ad8b0d0811) (w 0xec03482d11a35 0x10360ab815d05d2 0x10b631982d50d81 0x61a30ac3ad13cd)) (q (w 0x9c4116461b8cfe 0x18760e58071131a 0xc1c068836f02f1 0xc8c15b40d1827a) (w 0x15c0aa41798736 0x9b20aac267046a 0x8e00781dd0046 0x25dc0e6819102a9))) (q (q (w 0xe5418080230cfe 0x5dc0e681791af2 0x186c0d4867f01a2 0x8e27181450202) (w 0x286a068c3ad1609 0x2c01183930f16 0x12fc33f81cd0c86 0x3554339400b9592)) (q (w 0x1f6400587ae8047 0x2b22005cac90032 0x179c2d941558826 0x3204648417787a2) (w 0x5e624a83e71622 0x25dc4a48cb1102d 0x1f0a0d4c7cd0fba 0x1ed428f87b31962)))) (q (q (q (w 0x2c56486430352 0x25943da41a989f6 0x1f3a0eec7b30f86 0x6a4321851f12ca) (w 0xade3ee867f1592 0x19ac26685b71219 0xeb4180cd03064a 0xadc3ff88051012)) (q (w 0x2b2433f851f03ba 0x6a600581a90c86 0x55c0eecc870f2d 0xc8e1b582a0856f) (w 0x10c20d4c63f0351 0x190c4bb43939652 0x1e9c4b2879c8737 0x1ab44054495980a))) (q (q (w 0x1be427283d107d6 0x18c08081030d3a 0x1e6c0ae815700b2 0x190c24a88090fce) (w 0x18fc1cd83930a3a 0x19fc1bf8191037e 0x6a4005861b05e2 0x3312005cac902aa)) (q (w 0x2d84218405980d6 0x186c33f800b13a2 0x203a005c7af0352 0x1532035c00b037a) (w 0x2ef400541a98cfe 0xeb431f885a8737 0x1e8c420806f13ca 0x1ac00c880710be))))) (q (q (q (q (w 0x19fc0e689f117b6 0x2b3c426800b037a 0x25224ac39b0a36 0x27c43218495026e) (w 0x1ac1cd851b039a 0x2e33f800b037a 0x10c42a8846509bd 0x145c28e81bd0cfe)) (q (w 0x25609a800e80d7 0x15320e6c36905fd 0x1ae33f81bd00d6 0x10c21cdc12b09c5) (w 0x61c1c94495830e 0x253444c451f8cfe 0x4c0ab45b396c2 0xcc41c7461b82b6))) (q (q (w 0x2bbc3804643853e 0xd141b846ad94e6 0x1e2e1998a088d83 0x132c01d8017146d) (w 0x1e6e0ab815d099e 0x56c01e803f0af5 0x2bac1c6479d8e5a 0xb5c01e89388f67)) (q (w 0xbec17f861b02b6 0x208230dca770f66 0x20ca3d9c8230032 0x1e142e747b58032) (w 0x120452647e78e0e 0x1ffe19783888fd3 0x201e00c8641109d 0x2026487862f07ed)))) (q (q (q (w 0x313209cc43b0271 0x3232305c5b90c16 0x228429d480b887e 0x3640708a62902f) (w 0x1174409488785a2 0x243e06c8d629143 0x252610083db0af9 0x3644a6c4b50995)) (q (w 0x2c24394833692cb 0x25b60c185468e53 0x20224bbcacb055d 0x16fc43a480981be) (w 0x2d142bb4875874e 0x14144b0498d8af2 0x27c634288a893a3 0x1532504c1b70aa1))) (q (q (w 0x1a2c2a64447888e 0x29361b48aae9437 0x193c1ab892b178d 0x298e296850a9257) (w 0x562539c75d01be 0x23642b14aa1807a 0x4c427048d989f6 0x21d628488749597)) (q (w 0x35e06b80dd0d39 0x162c2c2828b0bfd 0x1d2439f898c8b0b 0x61606f818495d7) (w 0x2782577c071198d 0x16e439749e181a6 0x15a417286ae968b 0x1372357c3ad07ee))))))) (q (q (q (q (q (q (w 0x12b466644dd8c56 0x35434944ad8d0e 0x15546ae8b3a96ab 0x16641f483ce9677) (w 0x26464c88a2c97b7 0x151a264c8ab0991 0x2d82602c47b0a0e 0xd40184b61836e)) (q (w 0x17c021815a8063 0x325e06a8c96990f 0x1e3264ec3f109bd 0x95c1c7478d8a32) (w 0x17c4bf4ca184c2 0x328e1958c9892ff 0x24043c580d501b6 0x329e16882fd1176))) (q (q (w 0x2062658c435077d 0x1a042a4481988e6 0x94c1764cb78932 0x26d42a34cc984aa) (w 0x176424f49b58a0a 0x333609584e4893f 0x1614215846717b5 0x12645ad4bdb992a)) (q (w 0x1e342a884998a9a 0xe8c192866296b7 0x193c2dc8cc10522 0xc7618e837c9983) (w 0x2baa1bec73f14c1 0x138a575ca3d1602 0x2407b4a8d951a 0x2c062a0838c81ef)))) (q (q (q (w 0x153a667c503146d 0x142c3304cd1938e 0xdac1b18cd38466 0x193c38f88170ec6) (w 0x33560c088168ec7 0x2c3a66dc0690815 0xb5c64c4b0f87e6 0xd841b38a5299d3)) (q (w 0x33de242860c99df 0x2fa67dc6830b25 0xdf44c640bf8492 0xa8e15186129a27) (w 0x24ea68dc5990c99 0x33ba68fc06900be 0xab45ce4cef86ae 0x273e2f489ce855b))) (q (q (w 0x15da5a7caed169d 0x18bc26f8b9d87a2 0x163c145858a9a43 0x17f62fe85ff07d6) (w 0x2baa445c88b13ad 0xe9c43f4aeb8a42 0x102c01f83e490ff 0x3046054d2d8806)) (q (w 0xfcc27240c189e6 0x34de0d080f49a5f 0x15a26a0c13d0611 0x3574339456984b2) (w 0x3de00680f69a8b 0x34dc6a3c2550719 0x35360d083570c36 0x24e2444c19f1111))))) (q (q (q (q (w 0x24e62aa8af50f3a 0xbe017844d0799 0xeb42dc890d07ed 0x113606d8b54879b) (w 0x22ea486c13106ed 0x2bd64c580db002a 0x172634c877d0b91 0x1d5e08181090ead)) (q (w 0x2d5608181091275 0x143628984250a19 0x852289c9b51025 0x3504007421587e6) (w 0x26d60ca87ca87e7 0x281e0078133140d 0x1efa2c8c5910f99 0x1f5a6a7c7bd0032))) (q (q (w 0x6643fa4d598826 0x13ac47e4d638f4a 0x19cc13a860708c2 0x193c5ac843f0712) (w 0x2e2303c32f112a 0x2e63308665061e 0x261601f803d1309 0x198c32d843f11f5)) (q (w 0x1994275864f112a 0x196e45884610c9e 0xe2a20dc6330835 0x1bf417e48fb829a) (w 0x2a6c4a546fd85f6 0xeac09f494b994a 0x1c1409c869d122e 0x198a09fc5f31386)))) (q (q (q (w 0xeae198838904ae 0x135c16b8cbb0b85 0x1974544852d027e 0x4fe3388d5b07ae) (w 0x4e448b84391811 0x26260d8898889af 0x2812544c519182d 0xeb42644a058d0e)) (q (w 0x2a0606a8a808993 0xc02510c0e11441 0x37c40d430181be 0xb2c11b481b8f92) (w 0x1a1c0de8b8a9813 0x32ee198861a982f 0x24026b3cd970c69 0x35a619988f104ba))) (q (q (w 0x1c6c3af864f19a5 0x194427586648ebf 0x334e3da88308ca3 0xbea376c14b0dd9) (w 0x22b26b5c311061e 0x3740ac48ad8b1e 0x111c2a84d6d80ce 0x643208852888f)) (q (w 0x35d6197838e9adf 0x1f5c6bec6410fc9 0x9dc13f857c9aff 0x102465884069b03) (w 0x361606f83f69b07 0x105e20b844b079d 0x8fa225c08d1829 0x361c5334c1583ca)))))) (q (q (q (q (q (w 0x261601d89849b1b 0x1b8607780e90dc1 0x132c25984b50581 0x2bd44e24d8f899e) (w 0x329451e86cc9b23 0x1bd437d871d0f1e 0x30dc6958529040a 0x95429087e514ba)) (q (w 0x2a6c6a6810f1b22 0x34dc1ab8a77117e 0x1982366c56d0342 0x252c40982330a0e) (w 0x193c45883290a52 0x148454d856d0d9a 0x68445f825506ae 0x28da366c7df1a6e))) (q (q (w 0xeb426783f7087e 0x2f9c3678c5c8df7 0x18cc25984b50852 0x252e10789b68f1f) (w 0x9ae13584510bc9 0x11462e38cdf11e1 0x102a4dbc1931551 0x134a07fc3a901fe)) (q (w 0x28345be43cb8796 0x329606b8704941b 0x16121e1c08d0785 0x18c45494d4d993a) (w 0x2e632780b89527 0x1ea554caa90e91 0x305203dc2cf0956 0x14e455442cf811a)))) (q (q (q (w 0xa8a554c5310306 0x148411942a38b82 0x364656f896a982b 0x7dc5728b0d05fd) (w 0x65465d4ae586ae 0x17e2586cbc30216 0x2f0e6c785f9821e 0x198a65dc06d1989)) (q (w 0x220e23e85bf1106 0x1834308825712ed 0x13e235804e92ef 0x15da19dc33b0f9d) (w 0x10ec4a9446b88ba 0x26ae1eb89aa92a7 0xc6a662c10516a1 0x364e32b82d706c2))) (q (q (w 0xe3a20dc41b1549 0x254c4094aa58342 0x36662948d8e9b2f 0xf2a48cc5b91231) (w 0x4d469743cb8a32 0x33a616c8ce89a5f 0x367e3ea85a90fc1 0x2dd403fc07f16e5)) (q (w 0x2dd63428d1a96e7 0x238c45d814f0451 0x2fe41b08105021e 0x2d2a68dc1f71212) (w 0x2bd41624b4b86ce 0xa0654d82809b4b 0x329a559c32b1565 0x9dc4084ca78396))))) (q (q (q (q (w 0x369e17e82fb1ad6 0x134a6d4c43d1691 0x303e27d865f181e 0x133c01085611691) (w 0x1eda5a4c8bb12c2 0xb4444682fd04ee 0x9f628c827c8f6f 0x2e86074812b1741)) (q (w 0x108225cc2d50971 0x32ac01283eb0b62 0xf1c24e85190796 0x252e2ce894a9b57) (w 0xb3c1e1844b0bc9 0x2c16585ad1712 0x2df2167c4a70d0e 0x113c2f243c38692))) (q (q (w 0x188c2ca8a0c8897 0x129c34383971712 0x16541f58028872f 0x5e430086248053) (w 0x237c26f4179894e 0xf9e1f3846c889f 0x55c3e489610f79 0x13ec28a803701a6)) (q (w 0x1524080840f082a 0xf9c21884e309be 0x16dc2ec826b04ce 0x27c0bc844f0c46) (w 0x6fc1ca8d7906e6 0x27ac4a08191037a 0x2c3438a090012 0x27e16784a70052)))) (q (q (q (w 0xe44134844f0c45 0x129c3438d7906e6 0xaf615e8b7c8723 0xe5e34383970741) (w 0x1a1c134844b1731 0xaf41cb42698016 0x191c1e142bd8722 0x2c4a082bd04d2)) (q (w 0x1a1c16784a70052 0x5e42cf809e84d3 0xdbc1b98391164a 0x129c014868704d2) (w 0x27e55e87cc8053 0x1a1c54480291ab1 0x942ca8bd682f3 0x145465584d307f2))) (q (q (w 0xf1c00484a70862 0xaf61f48cdc84d3 0x1ff21b7c395170d 0xade15b810d122e) (w 0x1f221c8c91710c1 0x34c1c882b7122e 0x9ac2f28267006e 0x188c50084150b6e)) (q (w 0x13ec0a4836f0c4a 0x15445cc81b7037e 0x129c3438469182e 0xaf4167800b0012) (w 0x56a004c3c704d2 0x15c3e5810d03ba 0x22c5b087d90f5e 0x9a400480870832))))))))) (q (q (q (q (q (q (q (q (w 0x262538687078e 0x356201bc0df1279 0x1f8401481790012 0xa644087ce8013) (w 0x21e25386870aa1 0x1e5c08680590f99 0x22e2d680598236 0x12602580490605)) (q (w 0x52629e81bf00b1 0x125c5f084d11731 0x22c0a482cb0d7e 0x10c425386870a7a) (w 0x22e6ac8087037e 0x1a1c2a881bd0f5d 0x3022045c08b094e 0x9241338601041e))) (q (q (w 0x16b435f852f0bca 0x526343800b0596 0x154429e80590f5d 0x12b421786450292) (w 0x129c3438c170a2a 0x1f843ec8d590116 0x306a02cc0091532 0xb1c24f85d90b2a)) (q (w 0x129c3438d7b0492 0x3562045c9b10856 0x2402c808b1512 0x204a004c7e10d0e) (w 0x243ea405988a2 0x254c2598a448013 0x72c265808b899e 0x2584332893d04c2)))) (q (q (q (w 0xb1c1cc41498c9e 0x5e61ba812f06f6 0xccc478825d05d9 0x1f2c53d87d883bb) (w 0x204a133c52b0a4a 0x1992134c36306d6 0x99c3ed426b9342 0x35bc42e42678012)) (q (w 0xaf64038858856f 0x33fa167c43d15ad 0x1cac1b6436f8a0e 0x1a0c2ff437b8dfe) (w 0xe5606d8d0e8723 0x323a1cbc32710f1 0x1f4a1e1c2e901aa 0x18b45ac43e7865e))) (q (q (w 0xfe600c885887d3 0x2dc2c3440f8fae 0x83c2cd83050f26 0x2bdc12040b78fa2) (w 0x7ae10381ea882b 0x26cc39780d3181d 0x2dc3e642078396 0x281a225cb910833)) (q (w 0x1c1a227c0ef01d2 0x112c498446d8662 0x125e16f89308897 0x201224fc4b10d5d) (w 0x127e2dc849f0e5e 0x1f543e686150f2d 0x58c094800f0106 0x34c355816916f2))))) (q (q (q (q (w 0x1f5c24b87cf093e 0x1f4431d844b016e 0x125c5ba87d2892f 0xeb40e344978896) (w 0x1ee45ba863d0f76 0x1f5c258844b092e 0x112c3e941c78c76 0x210463988768897)) (q (w 0x19343e787af0b02 0x112c3428b750c7a 0x18e431d87d7038e 0x1f720e3c0b70fa2) (w 0x71c3ee444b8c72 0xfa417441c78c72 0x1f745c887d287d3 0x20245ba87d4892f))) (q (q (w 0x1f743e687d7092e 0x71c31e87cf0c76 0x2de4bd80b70c72 0x20dc4188809105d) (w 0x125e0e589a6838f 0x125e24b84fb1321 0x27b205bc0b70fc1 0xfac5ed437386e6)) (q (w 0x20243ee449f8b32 0x2d0c20444ad8faa 0x1eba268c48500e2 0x1f44297c4e3026e) (w 0x10602087ce8b03 0x1f5224fc63b093d 0x127c2c087e109a2 0x10664be84190c72)))) (q (q (q (w 0x2de20c80b70fb5 0x1f320e3c1c70f71 0x278c05b4419895a 0x164c05b449f8fb6) (w 0x37c608883289a3 0x321c5af4581926a 0x2dc4b384d08b27 0x17dc1f885888b3f)) (q (w 0x134433a87e48b13 0x18ec13540b7816e 0x2dc197849f0c9e 0x1bf205bc9310b3e) (w 0xcbc43d426b8202 0x63e2dc818e893f 0x34f2268c271023d 0x166c45c459f9346))) (q (q (w 0x1f822f2c97d0bb3 0x24b41fc85f793c6 0x18f422587cf183e 0x25ec2f2892d0f6a) (w 0x1f3c479883287f3 0x18dc3f285050c7a 0xfe42f2892d0a4a 0x1796021888687f3)) (q (w 0xd5c5e588f705d6 0x179417c460185a2 0x29e22f2c2d105f6 0x2f2c17382eb0232) (w 0x2fa30ac2d10c02 0x2fe4e08bdf0b06 0x2fc2c381ed11ed 0x166c31c87cf0b0a)))))) (q (q (q (q (q (w 0x246c3ed4675816e 0xe6c00746ab8b36 0x185c26f8583190a 0x327433a86810d56) (w 0x18f43d7864d193e 0x1fb22c1c3f90b36 0x179c4588369031a 0x18dc05b8cfb107a)) (q (w 0x166c1fc87af1236 0x2fc2c246178b06 0x18f448d8617017f 0xfe42cd8c9d0c72) (w 0xf3426186ae87f3 0x1f4a0c7c5b9031e 0xfe61fc85d90b06 0x1f3c48c84c7156d))) (q (q (w 0x1f3c2dc872f0c7a 0x17dc1fc87cd0c7a 0x25ec496844b0fb6 0xbec67482fe8987) (w 0x166e1688d5e8b07 0x25427145f7865e 0x185e32487ce812b 0x252324c3331945)) (q (w 0x18ec3f840958736 0x6343fd87ef0da2 0x33ec1fc82f117a2 0x130a1cdc4c3016e) (w 0x18e43ee839b0a56 0x130a1cdc6370fca 0x1f4c1cd87d90a4a 0x81c518439b8f5e)))) (q (q (q (w 0x27ec50844c38b72 0xe6c1ab80b68ceb 0x16e414a8ab48d57 0x17dc3e642958a0a) (w 0xe6c355863d0f9e 0x21321cdc0b707f2 0xe6c4bd43f98a4a 0x128625084208737)) (q (w 0x205a355c2ab0459 0xc944fa46af8caa 0xeb42b383cd13b2 0x159e52787e0879b) (w 0x8ca35fc5b916e1 0xc9c45346d18bda 0x229c13780b08f27 0xfe23ddc56d03da))) (q (q (w 0x18dc3f2839b0b02 0x201620785819262 0xe443c883ef042d 0x162c14580b705e2) (w 0x2012145cc950b32 0xf3c233828b09be 0x166431c863b192a 0x216429a884e8723)) (q (w 0xf441f5852507df 0x258229ac0b70736 0x24d44198d9f0b72 0x213442d80df0a0a) (w 0xfac3f283ef0a6a 0x24c431d839107a2 0xfec31b839b016e 0x130c3ee43918c72))))) (q (q (q (q (w 0x246a1f7c9310f9a 0xb7c6cf8603017e 0x18e42cc83fb1262 0x201205fc3910856) (w 0x2fe05f863b15a2 0x3d2250c0910941 0xcbc25087a5033a 0x24c420788350782)) (q (w 0x2fc4bd83910b32 0x14d2207c0b70736 0x2164207828b0c76 0x2b4405f83910856) (w 0x10ac29a828a817f 0x293c42d428b8722 0x367c31c828b109a 0xfbc4bd87db07f6))) (q (q (w 0xfec6cf80bf0c72 0x2dc1788bb712f6 0x1602145c0bf0b32 0x1f6c1458bd10c76) (w 0x2fe05b82f1017e 0xe6c4988bcd0fb1 0x1612145c7d3016e 0xfac5e88c9d02de)) (q (w 0x166405b82f10516 0x2fe05f8b75017e 0xb44173864905f9 0x141406f8b768517) (w 0xfbe55b87dc8723 0x1f5a207c0df13a1 0xccc38044a19012 0x24c44af87d68a6b)))) (q (q (q (w 0x2fc31d839b12f6 0x2b605687ca8b03 0x10622c0c6390b01 0x1764498839b017e) (w 0x1f5a05fc92d0c72 0xcbc31d841990f6 0x24c41cd80b70fa6 0x160405f86370fca)) (q (w 0x1c045568c2e816f 0xb4408982fd03de 0xe6e38d8ba8817f 0x1606199858d0cc5) (w 0x2fe168878b017d 0x23ac2c2caad0e01 0x21022c6c2d10f16 0x158a2ccc83f0032))) (q (q (w 0x1766049841d074a 0x1f0a33bc6770c99 0x18f431c87cf0cce 0x16bc33b87e50c9e) (w 0xf442ec46678faa 0x112c2aa85b91396 0x112e3ea87e50b5e 0x199c22580b70fbd)) (q (w 0x112e3ea85af0cee 0x1f542d7c9f10fa5 0x5bc3f0444b8896 0x158446e444b8896) (w 0x37c17682e90cc6 0x18e43ee832f0c9e 0x16bc31b844b0fca 0x18ec3eb89310faa))))))) (q (q (q (q (q (q (w 0x16bc55888348b5f 0x270c19586648bb3 0x263429085050c9e 0x171c2e28a610e7e) (w 0x18f43e785550bb2 0x20e43da84d50a52 0x20f42d78835016e 0x18dc4188639106e)) (q (w 0x22a433c87e48bb3 0x137c42c463d949e 0x272c1e8863d0032 0x18f62ec8d9f0b5e) (w 0x18f44328a4f10e1 0x19e46cf85af016e 0x2ada31ec5d91152 0x141c68946678e2e))) (q (q (w 0x19de2aa8529156e 0x2dc42985af109e 0x27dc42788570a4a 0x367c2d780b70c7a) (w 0x176445486790b52 0x19da2d4c6390fba 0x98c0f345d98bd2 0x17862f0866a83cf)) (q (w 0x313231ec727066d 0x2e7a33bc5b90b7e 0x60444646798262 0x36c0ac479192da) (w 0x80465247b580d2 0x30941ce41fd83fa 0x1584267439d8742 0x20166468ab68f87)))) (q (q (q (w 0xc6429983670ebd 0x193c29688b1144e 0x18bc38c89728ebf 0x245a38cc0df0c62) (w 0x141426b899d1492 0x202629485210c9e 0x2c32420c3571115 0xcbc4c9487786aa)) (q (w 0x1c544ee82e89103 0x9ce1c5838f04e6 0x1842445c6dd0355 0xf0a454c5ef1572) (w 0x268c19582d314aa 0x9744e648b98c9e 0x2d6412982a691bf 0xa9e1968ca1071e))) (q (q (w 0x24664a9847d0815 0x1f3a0edc1db0f9d 0x3cc3e743418682 0xbbe17787ce81e7) (w 0x1f3a07ec2df01f9 0x3bc3e740e981d2 0x191e32387ce81df 0x1f3a0f0c1e10f9d)) (q (w 0x7a43e741e383c6 0x246e4f987ce83d3 0xd2219fc33f0f9d 0x3b43e7434985be) (w 0x24d65b287ce81db 0x1f3a4a0cbc50f9d 0x313c3e748939126 0x259e5b787ce92bf))))) (q (q (q (q (w 0x1f3a4b6ca3f0f9d 0xb7c1d9497d9a16 0x118e16f84628767 0x304a4c8ca050f9d) (w 0xb7c40d49a785be 0x3de16f80f69037 0x1f3a370c6e10f9d 0xb7c0f5444f889e)) (q (w 0xb7e5d087ce83d7 0x1f3a14ac2950f9d 0x237461543cd879a 0x18cc4b943b7876e) (w 0x5e00b8015099a 0x324c67882090b3d 0x9a23e7c64f0b72 0x1f3a134c5390a62))) (q (q (w 0x118440b47cf95d2 0x56246ec64f0ce6 0xd9438249b1858a 0x1a74365812306be) (w 0x1af4176435f800e 0x29ac40b436581c2 0x26ce5358cd48d7b 0x10240f681770ad5)) (q (w 0xe940e185b70c22 0x1aac14484890456 0x192c155806f13ca 0x1be10e83fb0c06) (w 0x5de1158cad0811 0x3422144c1c505d9 0xaae16882fd17b2 0x15aa355c36111c5)))) (q (q (q (w 0x11162e98627088a 0xaaa2e9c0db14b1 0x7240e2890906c2 0xc3c55c8b1e8557) (w 0x23c4649860f1a72 0x189e32783191162 0x1d8e29885390ec5 0x189a236c32908d9)) (q (w 0x17a43ef48e38b72 0x9404f86271296 0x1f7426985b901a6 0xfec004800f078e) (w 0x2c4432286170fca 0x1a2a04fcc810016 0x108422985490c32 0x18ec32080250056))) (q (q (w 0x127413e809f0782 0x252e5888c81001e 0x70405a861f0d15 0x2d62a4854b0842) (w 0x129c25481c11435 0x5d412680a1016a 0x134c27c80250056 0x32a41e386410862)) (q (w 0x2ca45888ae10c76 0x3c4a58c81013e 0x137a04fcc811622 0x2cbc27240a1953a) (w 0x98c01640b587da 0x36ac22985df0492 0x1914065800f0056 0x1904050856d013e)))))) (q (q (q (q (q (w 0xf0405a863b04fa 0x23b2016c4e3093a 0x186422941759952 0x269c012802b0842) (w 0xb40ba8a8909c6 0xf0413e8617016a 0x3484064402b893a 0x35ac12c86710f6e)) (q (w 0xb44475888d1176 0x10c427c816b0fa2 0x138c08089a70022 0xac050809f1652) (w 0xb60a080ed01a6 0x3dc27180cb028d 0xb604f802d0c2e 0x32a407588b3001d))) (q (q (w 0x1dd4269402d805a 0x13e2016c02d1766 0xb421884e3019e 0x330a015c02b1652) (w 0x27e16b802d8c9e 0xac28c85150725 0x145c28e8ad48057 0x1a7458a85ca816b)) (q (w 0x1a643828d390efa 0x80416b84d71386 0x17cc17f82fb0aea 0x2822065ca771162) (w 0x1d7a067c4a70d0e 0x2a4c17c40ed8a4a 0x50653e884c81ef 0x14ea0a3cbe71161)))) (q (q (q (w 0x18d427987470ed6 0x124c0ce8d5682d7 0x1334203850d0886 0x8400a801b0b92) (w 0x1d543ae8af51856 0x9643828b511386 0x17a416888eb1176 0x193c31585f30be2)) (q (w 0x110a0bac6570caa 0x360c05583bd0926 0x95412f82610157 0x97405541c199be) (w 0x24040e8825304b6 0x1cc404c850d0382 0x1acc3a887610e92 0x53449d868f16a2))) (q (q (w 0x37c06d844d029e 0x193c32a865702ea 0x17cc2f885e905a2 0x133c21b80ae8157) (w 0x6c04c81ab0562 0x338457a8021002a 0x1a4c387869b0dca 0x9643b4876d0ee6)) (q (w 0x25cc25988170a76 0x18d40b5887b01be 0x8042ba85710156 0x24244468caf197e) (w 0x17c42f482d1174e 0x2c125401b8be6 0x201c32087b30133 0x2b8c43040ab89aa))))) (q (q (q (q (w 0x6dc0d440af8ffa 0x20843f5881d0a36 0x26605787db0132 0x2ae04c80ab0fc9) (w 0x2c33f833916cd 0x20940a1830682d7 0x640b588590fea 0x334a0b5c0ab0fca)) (q (w 0x5ac3f6881d15c2 0xdac1b380ab097e 0x2ae1a5826f06b6 0x5ae1e885751289) (w 0x141426789531691 0x29a45a441758c9e 0x7dc07b41a992c2 0x7060e584c881ef))) (q (q (w 0x5f60be817f05f5 0xe720bfc1c51b11 0x10fc2e5424b8cfa 0xcbc3328b59049b) (w 0x97e4548c1484b7 0x19f41ce86c113a5 0xac627d8a2a84fb 0xe4e65e89a902d1)) (q (w 0x24221cec6830f55 0x184413fc27b04fe 0x72c12643bd852e 0x9361218d111a76) (w 0xb3a1e0ca371b09 0x159445d88d701aa 0xb3e168855512e6 0x1f6a1e3c1b71321)))) (q (q (q (w 0x339417544218056 0xfc35044378442 0x95c3588adc8887 0x116c1c7850709fe) (w 0xcbc44a8b590342 0x18c421342578c9e 0x114e0238c7a884f 0x326a249c3271191)) (q (w 0x2942254c8130e2e 0x170425444f981be 0x94c480450d91e2 0xda447e88b08a2b) (w 0x31a401b45198a72 0x37c2f2451b81be 0x172e39e8d2c8b93 0x17a44548c551aa9))) (q (q (w 0xe9c23d84028bbf 0x187e6a3838a8c33 0x54c34e8ccb1895 0x2c8420584b50026) (w 0x29141d3847b1892 0x245c1ed82611b1e 0x14a4282899d1012 0x10a234dc64f0a42)) (q (w 0x2632359c5310a72 0x19cc37f86290e7a 0x9c46aa46c1891e 0x10bc5e9470f9572) (w 0xe9c5c0442f816e 0x133c01081d70966 0x1d7e06f80370996 0x35ac17f81fb14a5)))))))) (q (q (q (q (q (q (q (w 0x10c44641fb821e 0x384673476d9212 0x28e469684b5007e 0xe9c43f8619099e) (w 0x243c6c74619890a 0x133c21a879a8f57 0x20262f48aea8f37 0x14442bf8c930ccd)) (q (w 0x250a288c64f1252 0x1c742e5466787a2 0x206624288188b97 0x15a21dbc0e1076d) (w 0x3364264456984c2 0x1cf429f8d2c90ff 0x140c562871d01a2 0x115421848b38a52))) (q (q (w 0x13ec28e85171b1e 0x19fc4f48db291af 0x23ac52f8a1891fb 0x23f4192833d068a) (w 0x233247ec00b0cfe 0x369c17448cd8a3a 0x243e168810b1176 0x353a4a1cbbb1ab1)) (q (w 0x1eba4a1c9430c82 0x236a4a1c94300d6 0x356428f867f093a 0x1ac6ac449d8c82) (w 0x236e27a853a8a3f 0x74c2b185f90df5 0x1fdc1d688bb0e32 0x11041e0494581be)))) (q (q (q (w 0xeb438c81d310fe 0x87c1d78c6a8883 0x29dc5c285ef0036 0x1e9c30686131212) (w 0x11bc24d85b70696 0x153c335886d1862 0x11045e184fb03aa 0xba445d83250bf2)) (q (w 0x10ac168867f0a7a 0x18fc4a281b701be 0x243c56484551286 0xdfc32c8ac901be) (w 0x6e24e87d51286 0x75664482230f79 0x175c335832511d6 0x158a215c67f0a3a))) (q (q (w 0x1fbc3fb83ad0e32 0x10ac24a4441921e 0x190428f801b0cfe 0x2cc02680848857) (w 0x30c40c4818b09ce 0x5c40b982bb1832 0x158c2ed87dc809b 0x133c27d866b0b6e)) (q (w 0x18bc43d83250cfe 0x1fda042c0df099a 0x21b44878b8511fa 0x158c04285e10bba) (w 0x13ec317866b0b6e 0xdfc32c84cf099a 0x21ec192842b0cfe 0xe8a042c7af01be))))) (q (q (q (q (w 0x98c48787f7036e 0x145c33585e10bba 0x19fc1bf86590862 0xc9406f842b0036) (w 0x153a059c7af10f6 0x11245d887f7036e 0x2cc28e866b0bb6 0x1ebc43d83250cfe)) (q (w 0x153c02684ae8167 0x10c428b8bf30cd6 0x13633f81b713fe 0x5c62ac80df0881) (w 0x158448780850fdd 0x320c3e6804d02e2 0x21ec19280b30ab2 0xdfc32c80df12b6))) (q (q (w 0x1274215801b05a2 0xc9420c404d8f5e 0x2ec43f881b713fe 0x19fc3d7804d092a) (w 0x104c026c6410036 0x136320804d0282 0x6c02683e31779 0x784177401b92aa)) (q (w 0x2161b487ca809b 0x2ce1b3828d1211 0x352a03cc0790f99 0x17a45384141870e) (w 0x5ce2ca86a282e3 0x102c20180130885 0x6261ab86068027 0x1bf20c5c1050d21)))) (q (q (q (w 0x62c4c08cc7007a 0x98e4de86e70de6 0xa361b38d69162d 0x98a201c9a10fc9) (w 0x6f4610441985a2 0x110e0228a648883 0xaee15d81b30741 0xe8600d800b1045)) (q (w 0x146211fc23f0f99 0x23c42c181f70b82 0x1f2c3e88369039a 0x4444a85090a02) (w 0xcec13783250f9a 0x19e408087d71236 0x2dac0b181690fca 0x1f6c22081bd12aa))) (q (q (w 0x73630b87d901de 0x1f6c0de895f001d 0x59a0e6c7d9039a 0x4d43ed81bd18c2) (w 0x22520e6c7d9039a 0x246c19dc3251342 0x257c6308617001e 0x112629581b48883)) (q (w 0x14ac3cc44418882 0x73422087d888ab 0x12563a982ee8883 0x1b8422785b11655) (w 0x191c30180ef01e6 0x192c09b826702ca 0x21f2227c7d907f6 0x243459981f71686)))))) (q (q (q (q (q (w 0x214224dc7cd0202 0x12763d08a150d7e 0x127414a8c010a8d 0x1f4214ac7cd0fc2) (w 0x1f64220844f0936 0xfac10b449b839a 0x85c2ca8294842f 0x24d44d081910372)) (q (w 0x3c07786170c8e 0x113c09581350936 0x85e3ec81cd0882 0x3bc07488c509c1) (w 0x11043ec821702ca 0x4d437084e6842f 0x34c01c8d98852b 0x207c0e680f31342))) (q (q (w 0xa563ec8893052a 0x113e29585290f1d 0x984267843d0296 0x2584265862b0cca) (w 0x26840698295039a 0x85c45a81cd01e6 0x6e45938546852b 0x4c44c1449b8322)) (q (w 0x20fc201849b02be 0x125224dc6590c2e 0x25f40078b3503d2 0x14ac3f741e98a0a) (w 0x4ac09a81e9092b 0x7a624d815f0262 0x151c22a84870929 0x7a40c881af0372)))) (q (q (q (w 0x85c14a849b0a0a 0x6e60e687d90882 0x6e40f4c9550fc9 0x7844628b2a8373) (w 0x24c2d688d50c8e 0xcec026421785be 0x1f72026c61701de 0x26843eb829592da)) (q (w 0xe44ae8a3685bf 0x132c2678ae90a52 0xb7c4608845001e 0xc9417780d301d2) (w 0x13446a85a1112a 0x185c4d087d9042e 0x260a01cc1cd0372 0xc945dc87d5052a))) (q (q (w 0x78c026c9a1112a 0x85c165803903b6 0x7340dc87d90c2e 0x76c026403983d2) (w 0x185c10b82cb05de 0x1320f1c0e90c8e 0x85c16581e30682 0x1f400786470c2e)) (q (w 0x1f640dc80390112 0xe64aa87e5039a 0x13630b89550805 0x2254192812d1331) (w 0x192c29e8689009a 0x6e401c89550fca 0x17644234039839a 0x1364248845016e))))) (q (q (q (q (w 0xe601c89310fc5 0x29f2096c137141d 0x356201cc0390c2e 0x191442741b98c2e) (w 0x1fe0d7807e839b 0x1f3203ec07d0f99 0xb720f1c2d117c6 0x1f720f4c7d107ba)) (q (w 0x2dc10bc7df1982 0x85c3f042958b46 0x1a1429286ed016e 0x1f6c5d685a502de) (w 0x3674448416f8a4a 0x311c5d280d30a66 0x2dc3ef81e30202 0x7a40b78a2100e6))) (q (q (w 0xa520b7c0390962 0x149437687d50d0a 0x5be0b78d9f00e6 0x192c2d4804d1085) (w 0xdfc31c85af097e 0x1f72026cd9f02de 0x1f3431c87df19f2 0x367c05b8039009a)) (q (w 0x2dc67587de809b 0x1341ce87cd0072 0x159c0f1c6390fba 0x78e0f187e083d3) (w 0x2dc0de8685042d 0x2a9c43242178ab2 0x2dc0f481e3042e 0x1fda026c04d075a)))) (q (q (q (w 0x85e31c81e9831a 0xa5605b863910d5 0x2db45df8639104d 0x1f64026829503c6) (w 0x1f64026821702de 0x1363eb897b02de 0x1320b7c53317cd 0x28c43e6404d8c76)) (q (w 0x8ec3e641e38896 0x59c2248734842f 0x7b44844135826a 0x1f8447487cc8477) (w 0x308c007429583da 0xcee268890885bf 0x337a187c30f091d 0x20446ab82eb0c62))) (q (q (w 0xd4414f87068683 0x309c670838b071e 0x9b6163826c873b 0x275c163c461133d) (w 0xa82220c62d07bb 0x16fc46744498156 0x115600e86b88897 0x26d43d744958eda)) (q (w 0x3c04187968937 0x5a409487cb0332 0x5a60c8816316f2 0x224c07c80510611) (w 0x1460c8816901e6 0x3ce3d180190f41 0x144097804b0611 0x1572025c0511312))))))) (q (q (q (q (q (q (w 0x12e028804b1126 0x259c028cbed1ac5 0x4bc0998129001e 0x1f6a07cc04b0322) (w 0x3bc0af80830346 0x20e07c804b0322 0x68a025c04b0fb5 0x20c0748c2900ee)) (q (w 0x1f94201889480ef 0x3e403b81628107 0x6e2025c04b0322 0x12e025849b15c2) (w 0x245a03bc4250a75 0x334427d83810c0a 0x3e60c8846f0a9e 0x23320b4ca6b0a75))) (q (q (w 0x19043d941a38cf6 0x347c57681588373 0x12d41d387491b1e 0x132c2678a6b0bd6) (w 0x1db46c7449b987e 0x1bec068449d8bca 0x12c62d687cc81a3 0x1f4a180c3ad0601)) (q (w 0x646bf44d18072 0x1ee0d9807a8a2f 0xa120bcc1af02f1 0x38461541b38056) (w 0x9d613a870e850b 0xfa228cc5ef0da1 0x193c22d43e9865e 0x14762df860a88b7)))) (q (q (q (w 0x221a00bc0dd002d 0x15543ce451f81be 0x81e10384968a9f 0x1f322b1c5ab0f99) (w 0x76c3e642c38586 0xb2616487cc83b7 0x1f32165c2cb0f99 0x165c3e645678b4e)) (q (w 0x165e2ce87cc8b2b 0x1f32166c2cd0f99 0x23c3e642b98572 0x24604887cc811f) (w 0x1f32049c0930f99 0x2043e640898112 0x7860f087cc8103 0x1f32105c20b0f99))) (q (q (w 0x83c3e642118422 0x77e0ef87cc841f 0x1f320f2c1e50f99 0x8343e6408d811a) (w 0x8de11b87cc841b 0x1f3211ac2350f99 0x8e43e6423d847a 0x86610e82188473)) (q (w 0x3b210ec21d0b69 0x95430d40ed8032 0x23c22cec38d0716 0x8f22d0c33302fe) (w 0x40c68f45a38596 0x169e107858a8b4b 0x351220ec0930839 0xb945bb45a98be6))))) (q (q (q (q (w 0xeb428284c912de 0x16ae2b181608993 0x16b61ba820f0605 0xbb4318865f0ac9) (w 0x53465345af85d6 0x241460345b1946a 0xdea2dac22d0452 0x2ae463a45c183ba)) (q (w 0xb5c13d84408baf 0x1ab2220c2fb05fe 0x17662a78b3b1276 0xd5c4eb83870881) (w 0x1ed463544418c9e 0xbaa2edc04707ae 0x177606d8159002a 0xfca013c02707e5))) (q (q (w 0x18cc4dc43f38112 0x179621d83ba8bc3 0x129c58c4605899a 0x1cb401e8cc68c17) (w 0x3461ea80d08c37 0x369a348c0170eb5 0x14e46d646ad8316 0x1a7235cc62b0caa)) (q (w 0x2c2235fc0d7129a 0x204a368c5470a52 0x141c294853f1152 0x17c444f46e18c9e) (w 0xb0c15c824e8ddb 0x1b9c00181d68573 0xcb434f86990246 0xba41758343064e)))) (q (q (q (w 0xbe42e482fb0402 0x12c420f412385a2 0x14c18342c38126 0x14e2d38d7907ea) (w 0x1d2439c84731899 0x1a402f8d1f0d42 0x2e342b9898085f3 0x3412379c62f0226)) (q (w 0x1c2428582af0b7e 0x1bee38386990ece 0x3142075c0eb02c5 0x4a4075470f8112) (w 0x1ea4024800e81d7 0x36c3bd88b88093 0x3a396c32b0002 0x3ac3d4873580fa))) (q (q (w 0x740eb40eb8e1e 0xcac1698d1105d2 0x8da3a9c6e90dfe 0xc643b1475b83ca) (w 0x1d8e32785e91662 0x4043148b9d09c1 0x17a41b4888d0ce6 0x4d603e81348f1f)) (q (w 0x32423cec32d1a7d 0x163c2fe84670cea 0x2d7a233c3eb18de 0x56416a8ce50086) (w 0x1c40e58c830762 0x1140ac458f932a 0xcbc24b403f807e 0x19d61078cb88bfb)))))) (q (q (q (q (w 0x7323d1cc5f0431 0x230c55747a781be 0x1f445247cd86d2 0x212604988a4908b) (w 0x1ea243ecadf139d 0x158c32640f181e2 0x3bc0f082ee8f53 0xfce10783f281df)) (q (w 0x350418382870431 0x1f4477413d827a 0xa1e0b181670433 0xa0e11f8283042d) (w 0x22c243fc4351585 0x4fe1eb813f07be 0xf7e1ab892b0cb5 0x19745a6833b05b5))) (q (q (w 0xb442cd876d0712 0x165411e42db86a6 0x9ec48a433b841e 0x22ea32ec29716c6) (w 0x232200fc021003e 0x1ccc1df48878656 0x1fd40288b969123 0x22960c0838a80a3)) (q (w 0x162e10785910b15 0x69e1948725034d 0x1c961ad85f31161 0x228245acc331a3d) (w 0x270c339889f1aba 0x31e244fc64f0aaa 0x22ac54148a1875e 0x82c09048ab8396)))) (q (q (q (w 0x7dc48341218b2a 0x6c005881e83ef 0x6c00588209183 0x5ac0fb48c39062) (w 0x6f41d140f781ee 0x7de1a5823a82d7 0x6f45e4878d0931 0x6de0db8b5a8477)) (q (w 0x3a075c1bd01d5 0x280a03ec07d0112 0x1e363ab84998d3a 0x51610681450611) (w 0x83606c84c70025 0x151a462c2551ac1 0x206420547918f22 0x133c26680150966))) (w 0x2066070801f1176 0x1b9a24cca770931 0x1e02356c9bd0d5a 0x3c0c1d70dd6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,1013416031312281672),(5,139103321989303),(9,15089796980401340850194),(11,382835107062423557),(12,712789),(13,139103321989175),(15,37936842579973),(17,60480052248614),(19,7932924201697455186054),(20,8892344059559316553780),(21,123709488275657),(22,37782732234544006310494239),(23,116561655931021),(24,120960574595205),(25,70126110207819738898407560),(27,414377898519330841),(28,12953264180),(31,39034340671495),(32,8412152194057900466201),(36,7010586994712637489284),(37,100609676443681),(38,16711688345),(39,126457260597391),(40,67705675718117653263867952),(41,4706091021030469692809835504304168),(44,309515538814257543411032080430),(45,508946894765039623),(53,1139534415212847257),(55,8449153783441192722449),(57,1835095),(59,12913153244445148815390),(60,80274080735272),(61,8892235973166648926343),(62,84122438541352),(63,905329638645112967),(64,110510113611816),(65,138552692973628),(66,10603716663),(67,1085491218744877216),(68,84121834528808),(69,170161456459304728462840461282468753145876),(70,110510113595432),(71,84122371432488),(72,110510650499112),(73,110511187370024),(74,14429659268),(75,35737282273297),(76,37480242570271408387440670),(77,118210453299254),(78,72845455265533977341075592),(79,309516142465384498046771232799),(80,14430052454),(85,68176163889199),(86,88514981249040),(87,1134975281590091806),(88,1080991469421314214),(89,67073900716079),(90,9335065932723656401095),(91,2040039),(92,4612100384781706362926),(95,309511306651407560689439809561),(96,3173218328681709666325),(98,722987208043732522256977526788),(101,2535578530157792087139863077527574),(102,720663361554112654),(103,1085491218744877215),(104,255046176606008900353307754500),(107,1824004580007124998),(113,10773348932546904498180),(114,309513120224451282288920018948),(115,37782953708079925550268453),(116,84122639949876),(117,8301994206005082398760),(118,563012083210969143),(119,846760851511083048),(120,959367336682528904),(121,117661972430864),(122,35738154885152),(123,968330548894687273),(124,77379554053181517744054305),(125,722987208043732520057752944644),(126,954845044417790005),(127,563005483926495240),(136,495452589698260999),(141,106113677393950),(142,62129655119919),(143,2069055869756940962659333069717544),(144,132506654728232),(145,1148624504962020587629576353270351408063037464),(150,118209782341785),(154,968380033025499176),(156,51132458672198),(157,14429708435),(158,8486470648441458442281),(159,4612149937022662271020),(160,14905532228587726839871),(162,118209782013992),(163,37782990552020230328475692),(164,309518863138878036757067407380),(170,2072790),(176,136905372795105),(180,105784551378498507453480980),(181,9445746381770938777753),(183,3320805788220970688556),(184,62129319690278),(185,1085498367583903945),(186,2535578528344846124611685222547476),(187,71939609023160595293478920),(188,8892199941622461620377),(190,247725469510918171),(191,490921499461754888),(194,382840606499790873),(195,140754468741339),(196,563006032876855349),(197,1751930493294796804),(198,14429708441),(199,37783101282028116576337973),(209,1139543211977056444),(211,20771134706411903997629874393642631184),(212,2535578526833688850093398754164756),(214,88520953937936),(217,626470506219336878835113705648),(218,106113677860894),(219,9445818456958840610975),(220,139102583701558),(224,3726656680789191073833),(227,564564738362135384879714967593),(230,125909114552404),(234,116558433525781),(236,508966136890007593),(237,95118829191208),(238,68723033874452),(239,125905692565544),(240,90718635196456),(241,5050877102110045638707539054338072),(242,125905155432488),(243,8560320682279919001733),(244,1026938922808934430),(245,564561110920413573521120608309),(251,105014568083509),(253,158475065629483205501621837831),(254,255041339906525182220868722709),(259,7858875984734096629801),(260,67077793480751),(261,127005338427432),(262,123616096532843496781291541),(263,127005875298344),(264,127004801294376),(265,1044962119425335471),(266,1044962121572868231),(267,1044926384022028328),(268,959350843269783592),(270,9150666052578913615913),(273,83568588398613),(279,508963389319077961),(280,563003285440184340),(281,37783101318059662709833774),(282,792724804889280552),(283,1044931881714614312),(284,8560081975006121230376),(285,9445818456958840610969),(286,1044931881714384936),(287,1044931881580167208),(288,1819516376227160096),(291,220455974060076),(293,1139543209829449888),(294,110016861775403971802210345),(299,563003284097769497),(301,901258132033129809411611992108),(303,309521886228298421264034938938),(305,2069053393272030506674848195092484),(306,9445746381770133381279),(307,106115153920072),(308,41785670074399),(309,88861619117782906542817286),(310,72846488364282292471103628),(313,222852783929048800919285923860),(314,6912614447),(316,30239925592079),(318,1139543209829204127),(319,61026586763311),(320,4058562949632722518030),(321,70126183859667699789512744),(322,454910295165779973),(323,959354691829022760),(324,270245117720600596),(325,309501634506904309066553769988),(326,1819522973162725429),(327,454899300049461268),(330,7416460387133629464615),(336,67077793103919),(337,563012081197359145),(339,562985691106353184),(341,2029380561430840123417),(342,62126769299473),(344,140752588611617),(347,139103657705574),(348,132503634845736),(349,9445602264933461123217),(350,139103255052384),(351,819711761392771113),(352,27203967239142594794635270),(353,8892267502764704342056),(354,1787959290313760772),(355,4132570628148563394604),(356,106114751537192),(357,132504104607784),(358,132503030603816),(359,255046176126312479749035991046),(365,3210026235790281318447),(366,1294423),(367,8523364146484884848772),(375,103365100077108),(377,1819489987813892140),(380,18777373904276899189622926607334391817),(384,633901772789227628772362461209),(391,7382474811),(395,727939572700690847966047551493),(396,563017031214809165),(398,860291444891828382),(399,7932460279799618936840),(401,67077792981023),(412,7121262956101197283358),(413,8892371075659052679208),(415,139100905914420),(416,307039657481177570463130697748),(417,1819489987679658030),(419,279805279438555332391464910852),(420,138551150108725),(431,1744443222983347055652775141621764),(434,46733271146501),(439,37783027504065619404734508),(440,106115691282591),(441,127006546518191),(443,869282149525799048),(444,105015642783903),(445,19345137664825822487609374),(446,21945393228),(451,563017030409134125),(456,37782658542155949037494297),(457,959354691828908166),(458,27203708975707365537128454),(459,382841706414252057),(461,30226466282644251840389124),(462,1842007985279541280),(464,1139534415145738326),(469,563017027993190445),(472,454903698095767557),(473,8264825944947502260245),(474,1842018978516606982),(475,55531041890309),(476,802210535703367721661031981077),(478,4169324478868675223593),(480,2048733843352354943841789523574788),(481,247606143699950350403966803974),(482,1031445275242733716),(483,1085491218207727668),(485,1013427027905249413),(486,4612194980716322824244),(487,70126110207823587592184006),(489,62129655373872),(494,302091223272010553594334265388),(495,563006032876896311),(497,139103322218702),(499,105561505374261),(500,563009331411722260),(503,125352715100252),(505,69823399006939383589814312),(507,454910297112125460),(508,117661972045908),(510,9335119980315754881183),(513,138552692973661),(518,212947751867141371484684099604),(519,4612172460519162552345),(521,1753173),(522,4169401051608017969184),(523,70126110248358183530209478),(524,252569994295902161458660843524),(525,391853303446970375),(526,8560194582591139160104),(528,118211795820640),(531,454900949316952085),(532,224306412503116),(533,9335137992515239993397),(534,247613700187344257582085865478),(535,136903896260808),(539,255031667983396377978766172164),(544,37783064393052364340650006),(545,25994524802583868108587012),(546,77380144830940816575168676),(547,140752589529248),(548,558513431587323951),(549,563012082741149773),(550,1769943792292634630),(551,240186362662805820942515011608),(552,68726255534125),(553,21460573363691889757585447),(554,3099219650765100589062),(555,62129655373895),(557,68723839303727),(561,8855121764102300934165),(563,8855477612803018793106),(565,60480052543567),(566,1842040971433844782),(568,53331616145476),(583,7382483003),(585,35738087759892),(586,207992666979528472166138044437),(587,7858875980883054469161),(588,2292073236158125441925010654543876),(589,34155954847770358214500372),(590,15287866449225830007551260837210734616),(591,4612068860133533720601),(592,7821874390950945824793),(594,123709689569425),(596,309510702373046261654355296300),(598,8412616064269830922265),(600,132506789158952),(604,549493036447866899),(606,14351972260597132320786),(609,7858875987482875699241),(612,4612140935321771122741),(616,10268180532),(619,68724644716614),(622,67625804152854),(631,441403896880578610),(632,3542193743102302847003),(636,3136275291041106698257),(646,309519165112046997085994041390),(648,4612194984565687361601),(649,2535541388028047405901083754987552),(650,270246217769164845),(651,1015895),(652,4612194986215491715130),(653,4612176957519572533273),(654,802222928558244474498472001585),(655,212951378718396210411173224454),(657,88520954478622),(659,1157557610485874752),(663,14429904920),(666,14610384289870383587374),(679,463926289104052231),(683,213861857525859),(686,1013410532143866004),(689,136905372803112),(691,128108474212392),(692,55529901105197),(703,62129655259183),(704,563017027187785773),(705,2287643987311497232388),(706,143617669242685874627529613333),(708,8892375605649576943782),(709,1040457421293019176),(710,309503145848709327832360493081),(711,250085952824341857444951171092),(712,128108608659496),(713,138847336004556071919163742092154506379268),(714,132506789404712),(715,128108608430120),(716,117661972889672),(717,2398355985748178935849),(718,2398355982997856133142),(719,2535603291982183741980529763196974),(720,562979093499682824),(721,8892375584755567099944),(722,14647043574342290169865),(723,1044962120432017448),(724,67077122310191),(725,136905372737576),(726,8523265057397880832040),(727,4612140933120600080404),(728,37782658352987170354241561),(729,77379554458557169306640404),(730,2535578529552997117917126090424328),(736,2535459675824209056135073331658772),(737,563003834994483255),(740,25995041347460474903707669),(741,252566972018359216770139103300),(742,106115154255902),(744,9335137999114390503520),(745,238718270792998917),(747,36876369830154420143587344),(748,2535556246633323030260554492166148),(749,14456835245865532232684363010661335058),(750,238718269719232517),(751,62129319837743),(752,247613700187312731283102154756),(754,11953940570858649591812),(757,508963389319012425),(763,4611978786491718869033),(764,328793011045695495),(766,7858875980883390013481),(768,212951378829076674853833261080),(770,802215372033894032627111985156),(771,563006032876912693),(772,1819522976518250549),(773,72846340961486832418758792),(778,1744497695367796120408100035559442),(779,1744948),(780,18777414486429685263587256680030216245),(781,31133566480214698580189191),(782,3726571094802340061209),(783,35738289020960),(784,77380587593335931865243849),(787,68727060938860),(798,14905527693099577851948),(801,562985690569449504),(803,1876020),(804,309503447969474753250602401796),(808,8389353532),(813,4612190477665109000252),(814,4612194980714175127593),(819,896271856888782856),(820,8388993063),(826,1040449723704746024),(827,802222928558244474498941788230),(828,968380033428299924),(839,213856219611140),(840,3136275293789885767685),(841,216055242866692),(842,1787951593732325385),(843,3800308532600386084889),(844,213858904293420),(845,309518863544773970820596310062),(846,222652312633348),(847,3318039),(848,224851335888900),(849,1071984270166909129),(851,192965498683396),(852,3252489),(853,19042611039491840274481158),(854,1382782329380012690635274217673422236358483972),(855,4538331434981012373534),(856,68723839295520),(857,27381039135),(858,83017490423861),(859,3219739),(860,4575346525816398012436),(861,1751951388109856789),(862,29017392893580632616321044),(863,14942277077601376845828),(864,272377941655830038214613516332),(865,562985691240636436),(866,3186967),(868,3252503),(870,3763572675938422685721),(871,3350807),(872,1837521979986018336),(873,2875675),(875,508942495712141344),(876,3350811),(880,37783101264018117254135852),(881,3318049),(882,3350817),(884,3219749),(885,3252517),(886,56631627472966),(888,3350821),(889,3800475183379724541977),(891,3252519),(893,11419241664435279027390014461144656218284850741264),(894,88859811125191751070040070),(895,216057927548972),(896,217707194990636),(897,10847144930335655264275),(898,222105241501740),(899,224854020571180),(903,8301994206003068969000),(905,3350833),(906,292763115857379348),(907,37782363340203724858834988),(908,454917993894682649),(909,213861052039244),(910,216060075294796),(911,220458121805900),(914,68726389481519),(916,2515258979331090100191407926362156),(918,309519164152703698768664666117),(919,486444288650321940),(921,3252549),(922,689131016531509288),(923,3318085),(925,3187015),(927,3252551),(928,3318087),(930,222657145061452),(931,14647120165776485146642),(932,217709342736460),(933,1801487135586017298),(934,27204004159657834113449988),(935,218259904036963),(937,118781573913544846685339688),(938,3318097),(939,19647369056666439204921348),(940,222108194734179),(941,8560320671284064198696),(942,3318109),(943,2028468767024947240043588029317145),(945,37783101291041364017578015),(946,3318111),(950,34088551882759),(951,454900949786730537),(952,8892371098750474723463),(954,959377234770149510),(955,138542827675701),(956,18135842856281024290144260),(957,18135842856281025699545094),(959,8892362091551219982469),(960,13466573557962650198020),(965,562979093835259945),(966,153818430900806595316458679577159116308484),(967,7932608915081540313119),(968,3579082725449527631903),(969,2068966730215651793863039443591174),(970,47832447229983),(973,27808430162463454560198676),(974,508942496181952557),(977,1035946123473510441),(979,8449617644855620739093),(980,140754200436776),(981,119989282180510362326441990),(985,117661972742198),(986,328791911534084101),(987,255033179546553311831286497284),(989,594281345077177175467853406214),(993,4021845122214286106644),(994,2515268884362967553689804870402126),(998,60476830769177),(999,563012082606972981),(1011,37480722248663321169739820),(1012,508967237811183693),(1023,562985691710398512),(1024,722987208486467894123423760388),(1025,1139543211977179337),(1026,309519165702423879936184533068),(1027,139103254085719),(1028,279805582334349753724082651168),(1029,4021822604766240997454),(1030,30225285519868054475153412),(1031,1139534414273323168),(1032,4575080794195117850661),(1033,3320765255823988736044),(1034,4575080795294830805029),(1035,3542180233402932363294),(1036,37480869755060266966884357),(1037,9297843628468399939605),(1056,60477502054422),(1058,46246947231520409346441246),(1060,60754167814914396110782494),(1082,563012081533165641),(1083,562985691240456217),(1084,382838957635182617),(1085,382838957366747161),(1086,968356390840885310),(1087,33853465129440271045009424),(1088,563000535318700052),(1089,37783433377460240830177313),(1090,67077793439806),(1091,68723436593172),(1092,436889297707253777),(1093,14462679734539102961680),(1094,34088551882774),(1095,35738154696735),(1096,14647165200672710238212),(1097,84122639843380),(1098,8389361724),(1099,87421443301508),(1100,118211393167510),(1101,9297884160865784561694),(1102,1013397337601654920),(1103,37782732347149391365619756),(1104,2028451432237287613870988656263174),(1105,869283249036984350),(1106,292768064666329111),(1107,30829748429675369062522886),(1108,67077793251375),(1109,77380586962747860722294825),(1110,1040457422434017446),(1111,1040449724912951449),(1112,8389509182),(1113,168798665233490025147340642506701896450092),(1114,14647178713120658104329),(1115,212942311368808125136680042500),(1116,37783101092859337825787910),(1117,30240126828564),(1118,30240126607365),(1119,35737819283488),(1120,1139534414206214216),(1121,1139534415010627648),(1122,62127776178221),(1123,30830818381368988665061396),(1125,1044947826982305928),(1127,62129655570512),(1128,441397847553171511),(1129,7822144650911939199040),(1131,76472860120800716390563846),(1132,77380587354569826074599492),(1133,12913274847133182836766),(1134,37782474043190564507598878),(1135,508963385963290661),(1136,72846562326919316090921136),(1137,68727060938853),(1138,436889300593090577),(1139,100615582834820),(1141,32989040254996),(1142,959350843269759108),(1143,117108257235078),(1144,8389492796),(1145,68725651284021),(1146,35737819299878),(1147,35737819324454),(1148,414377898989232148),(1149,2398355985746165424149),(1151,35737349390367),(1152,32989040255012),(1153,30226466255621554296102916),(1156,34088551882790),(1157,463926291520200745),(1158,968380033428299912),(1160,436871705521192977),(1161,562985691508899871),(1162,454892702644117542),(1163,8389492828),(1164,4612235519709502054408),(1166,8412616123095850721344),(1167,9445602264932790042685),(1168,8855464076159572877366),(1169,508960090381426720),(1170,360328107062009881),(1171,4169401049959085973529),(1172,563017031214440493),(1174,2039892),(1175,454914145604223049),(1176,2039860),(1177,67626139820052),(1179,563003285440045109),(1180,2089338270595290063989420543066116),(1181,218254266122244),(1182,414377898519330836),(1183,67625669918740),(1184,968358592548855860),(1187,328801260268757017),(1188,495452588758982663),(1191,277332120254906584634660798468),(1192,8412616117598292582454),(1193,68727664648261),(1194,2072628),(1195,328789163828887577),(1196,508960089106333704),(1197,382836208453320729),(1199,968361891083739188),(1201,8523296573793340145704),(1202,50583239565331),(1204,125352715100269),(1205,454910296977907782),(1206,4612140932572992053300),(1208,382843355278901268),(1209,382835108740366361),(1210,105559626096665),(1211,279807697290302658488111005712),(1212,30239120154649),(1213,2039932),(1214,4612140935321771122740),(1215,328793011515498503),(1216,30240126844950),(1218,47832446869511),(1219,328785314934104086),(1221,238708374114467845),(1222,98531513046213137300832328),(1223,1761303),(1225,563000534983155732),(1226,3726571094801937383449),(1227,131945757810729),(1228,1294433),(1229,292764215905927199),(1230,563017030140862524),(1231,33854018585804027250196524),(1232,116556621946973),(1233,563017031214342189),(1234,9445602263833748168857),(1237,463918595274367001),(1238,508946894765105169),(1239,118210789040275),(1240,14646962506250126950404),(1241,237710482584212542393103343636),(1243,14647097623035779424273),(1245,60480052568102),(1247,292756517445337105),(1249,4095641104608263618604),(1250,19647295310230786880356356),(1251,14832083004),(1252,35737349382169),(1253,62129320009798),(1254,62129655570480),(1255,62129319755838),(1256,563009333559468052),(1258,328785314934104084),(1259,67077591801911),(1260,563012082606833700),(1261,138549069316183),(1263,87971199107205),(1264,117111142457365),(1266,508946894630821896),(1267,508946894631018513),(1268,1153027620096696465),(1271,109408319979558),(1276,463918595878494230),(1278,4169401049959085973511),(1285,328789163828887559),(1289,56631627399206),(1291,8892371098750474584199),(1292,9445746381770133438623),(1294,14905230449475850674213),(1295,9335137996365679403184),(1297,9298185943824139460677),(1298,32946549349750620708782124),(1299,7382458423),(1300,14647106647829904506884),(1302,454896551270432809),(1303,584377824689800799288105926788),(1304,4612194980714644938793),(1305,4169401060404647960601),(1306,454893802491289620),(1307,3136320334185749331972),(1308,508960089106317320),(1309,328780366661976081),(1310,508960089911697440),(1312,382843355748802580),(1313,31131979875570177766735876),(1314,33853944789827131569438764),(1315,1837530776884428881),(1317,1270064574955216919),(1318,30239925461017),(1320,328798508603834385),(1322,68727060865084),(1323,508967235126427693),(1325,9445818460806795624557),(1326,4575067281746565644332),(1328,26575904844),(1329,12839366271999205343308),(1330,25993897505195122300600324),(1331,37480722248671019093557292),(1333,6107602964),(1334,15089819488501457166344),(1335,968378385771577503),(1337,1002760449472315026431040233493),(1338,120960977428639),(1339,34088551653395),(1342,1736791),(1343,53332421550148),(1344,29139474259987),(1346,4501460462632102674469),(1347,382823562593116179),(1349,25692551701197325070286852),(1350,14429708420),(1351,30527775292244086690578438),(1352,558497486722416716),(1354,4169419068205819101221),(1355,118210453495905),(1357,3691388975),(1359,2072696),(1360,175654130839355399),(1361,3726625152843020312601),(1362,436884902009765913),(1364,3136288800739671924761),(1365,9298185950420471021628),(1366,982941922646356913473246666773),(1367,279253416822431769),(1369,68725651234869),(1371,68727060865116),(1372,8187682863),(1373,7583948848),(1375,77380144848943668265959486),(1376,217709812596812),(1377,33853465129440271045066768),(1379,436884902144081945),(1380,2072660),(1381,118210788843673),(1382,33852284393686771224117264),(1383,2072663),(1384,15503909065),(1385,1744996),(1386,981902929958609095),(1388,118199647674376),(1389,1769964133593341970),(1391,14429634631),(1392,14429905055),(1394,968330549096013865),(1395,167681563672652),(1396,68726255427661),(1398,56631425687559),(1399,3136275284443231625238),(1400,2662705),(1401,62127776047141),(1402,247727118711201797),(1403,27179884620),(1404,59380540940324),(1405,30528771529027799841030148),(1406,55531578957860),(1407,8560302672830822645896),(1408,436900295508213808),(1409,18610672678221916912980718385530798089),(1410,59380540940356),(1411,787366741281572059507386073118),(1412,1837521980522930254),(1413,123616465476733266517180420),(1415,127008022913159),(1417,6107603012),(1421,8892371093253386739848),(1422,138549069316193),(1424,436895898267099168),(1425,283744370790965256),(1429,70126110207819738898301060),(1430,100066162122806),(1432,68727060881470),(1435,131957436063918),(1436,5302198340),(1438,56631426146377),(1439,563005485335814217),(1440,292764215704543257),(1441,1761351),(1442,4612194980714175078420),(1443,13466573575556983988228),(1445,56628540227631),(1446,463906499438460975),(1447,463924641380319239),(1448,2089231806845254059076751080964100),(1449,56631426162767),(1450,1787946096174227460),(1451,454914145603756037),(1452,563017030878896181),(1453,1153054010859233440),(1454,33853944789819433645621292),(1460,1139543209829392544),(1462,14429905049),(1465,7416311780993062330500),(1467,454914145604149268),(1469,122105234316143551899140102),(1471,1463717709329129476),(1473,83014805782536),(1474,508946894630887441),(1477,1153054010859135136),(1478,391858252256043033),(1479,35737819299862),(1481,30527590793274302167826436),(1482,436884899660742676),(1484,1153054010859290825),(1485,88512363937800),(1489,2951807851951936446485),(1493,19647000139804861551255560),(1495,549493036112338997),(1496,30240126787609),(1498,436884901674221599),(1504,35738154688537),(1507,35738154885168),(1509,35737819324438),(1510,391848905400557593),(1511,508967236401635369),(1513,126458267287752),(1514,292764215905869849),(1515,8892375602350102446216),(1516,30240126918697),(1518,454896551404675113),(1519,131957436039345),(1522,224307687694414),(1523,3320765255824324354092),(1524,88859848212345678522023942),(1525,4612235519709502054470),(1527,1842018980395655174),(1528,901253294632539205489865859109),(1530,309521884936805635531355602950),(1531,563017029805056045),(1532,463901001746030614),(1533,9335137974920773050422),(1534,563000534513369133),(1535,454916893846347846),(1537,14462751817976295047214),(1538,563003284903239712),(1541,27204004159657838140555282),(1542,9445746381771072995481),(1547,1085491218744877209),(1550,558508482644123696),(1555,35737282355232),(1557,454892702778163205),(1558,463893304023654407),(1559,3210062261837581459476),(1561,463918595274121235),(1562,2271751207637107473949635981131780),(1563,33539064520742),(1564,495452590436966473),(1565,391843405828882440),(1566,238713322386694149),(1568,10846928735012546469897),(1569,508962288800735305),(1570,158880638222340),(1572,563017029335531597),(1577,1842001386330562566),(1578,62127776063527),(1579,77379554481075716663017502),(1580,307043285955912527111399260236),(1581,109412614987874),(1582,688320656035437137980463185938),(1585,60477300727830),(1586,959354691829022854),(1587,391854952915779628),(1589,30829305680793252013326340),(1590,117662039179350),(1591,1071983720276877513),(1592,508966138433347621),(1595,21762140573662811898560516),(1597,17531416839961858464342022),(1598,508967237542551600),(1599,56628540252207),(1600,14429905043),(1601,454892702778335252),(1603,328784215422476295),(1604,116551789518869),(1605,954796109908557849),(1606,3542193746401240399948),(1609,7584186447),(1611,1787958190802116614),(1612,17531453724441157293981700),(1614,15503909071),(1616,59927746158624),(1619,37782658352987170354176022),(1623,391847256133115929),(1624,11953940565911451246596),(1625,963883583378350217),(1626,454892702644117512),(1627,1121528813467697359),(1629,328779816906178577),(1631,463904850171043881),(1634,2089231806845254059076751081005060),(1636,29140346839060),(1638,118210788794515),(1639,29319882602904070756810756),(1640,9445746390015396519996),(1641,117661972824128),(1642,29017540472036821920129047),(1643,855784545655709849),(1645,360328106927661061),(1647,55531914371117),(1648,1842007985816510510),(1649,240188478282967622498522669102),(1653,3800484189480675614761),(1654,436884902143983641),(1655,283760315320401964),(1657,968378385771577497),(1658,328789163828871193),(1659,508967238280945737),(1660,4612194981816908029993),(1662,563012082741026871),(1664,508963389520404553),(1665,382843355748802585),(1667,2089231806845364757556692634509333),(1670,88255311515560969450618884),(1672,68723436593188),(1674,30226244885681618611650564),(1675,3726625148993857298457),(1676,563005484866117705),(1677,463901001746030617),(1678,4501505510174121058354),(1679,1787969185918369801),(1681,454917444138770437),(1682,68725584339004),(1683,161085299392611),(1684,436891499951816712),(1685,7382507579),(1686,98531217821736868141146180),(1687,127008022667399),(1688,562996686625349657),(1689,14942295080455551303696),(1690,283753167957860360),(1691,436884902009823257),(1692,8389492827),(1693,68726724976693),(1696,118209782268051),(1697,62129789599789),(1700,4575224926977527496773),(1701,222105711403052),(1702,1080991469421650118),(1704,508946893221715985),(1705,1157564208629153856),(1706,67627347927078),(1707,4575080794195117850668),(1708,1753300),(1709,56630687752199),(1710,56631426015279),(1714,391835709247488007),(1715,302088200883787143912926838834),(1716,68723168157741),(1718,382828509992763397),(1720,441397847553171506),(1721,37936372719621),(1722,562985691106377760),(1723,1567320846489067599),(1725,106115154411670),(1726,1745020),(1727,1015892),(1728,56629546967087),(1729,97926681115942210632744964),(1731,292763115857453076),(1733,123314603001751481291939888),(1734,20605244964928205628136988629046468628),(1735,3394583758416736583686),(1736,7932775547170254880841),(1737,32989308706842),(1738,132506252427473),(1739,309521885379608566890307633196),(1741,1783487578738401321),(1742,1783494178157273166),(1743,136902150586440),(1744,247613700556333164107648778244),(1745,382836208453361669),(1746,14646962521644095184919),(1747,37479061866044756433608726),(1748,33853944789817235360546820),(1750,37480242588286357860892692),(1752,2072676),(1754,37480722248671019093499948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba464c7151989 0x1a43ab44ed89da 0xe3c0ae8157054a 0xbfa152c1950716) (w 0x56a0fec14d03fa 0x36c38087571a3e 0xd3c1ac82a701aa 0x96a152c195054a)) (q (w 0xb44356425b8f02 0x2792153c95b10f6 0x1c5c3af406580ca 0xd662ea8a2e869f) (w 0x13be00f88bd1471 0x6a61688bfd0351 0xfa2356cda502ad 0x2fa23abc88716ba))) (q (q (w 0x1d7e2aa854f07c2 0x15610b80550505 0x22ec44383331019 0x9543c9428391d6) (w 0x2ed4138838b0eda 0x9c64cd819b06aa 0x165c20e83c905bd 0x846456821107d6)) (q (w 0xb7e2778485068d 0x98a0c7c3ad031d 0x274426785b9003e 0x1efc168850501be) (w 0x9ac6c8426390be 0x28dc34984730dea 0x133461584b51886 0x212c1688a2310de)))) (q (q (q (w 0x156440c82a684d7 0x21cc42585f904d6 0xe32135c7c91036 0x1d1453682f3014e) (w 0x120c0d084770852 0xd1e1ec805a85e7 0xd5637b87031275 0xcbc0ca82a50715)) (q (w 0xf660fc8a0a854b 0xd7a23bc3db13f9 0x2fe465f847709de 0x120e5768a6488ef) (w 0x26723c0c2211175 0x1c02329c32b0ca6 0x1e4e4b2893b1566 0x2bbc4ab81050c91))) (q (q (w 0x1f241628d9a8f93 0xf4c24647c995de 0x173c5a38a7e87a7 0x183c23a826114ce) (w 0x2542246c61118fa 0x173e40f89e700de 0x18d240dc0610451 0x2f3a16cc2d9096a)) (q (w 0x1c4239840908be 0x16e422b859e90e7 0x277c02444578cba 0x22b609b83068093) (w 0xd7c06f80710351 0x1e2c4b28da30076 0x32644c0822b05a2 0xb4432989650f16))))) (q (q (q (q (w 0x27421afc5051b46 0x19823c5c5050f86 0x1c02130c66504c2 0xcbc2c647c39362) (w 0x2e521a6c353069a 0x6841688b4d1192 0x22f60368b0286a7 0x1a434e83430ef1)) (q (w 0x55c0ae81090206 0x40c3c648c98e2a 0x424034871502ae 0xd4a081c15702ba) (w 0x68457a88eb064e 0x159c0f2823e86a7 0x1db416f478d811a 0x204a466ca771212))) (q (q (w 0x101a46acc8d17fa 0x15c11a48e99a3e 0x2416548854691fb 0x34ea483c2c51301) (w 0x17da487c243148a 0x2eac4ea434d869a 0x2fdc52245f780e2 0x2ebc3f5491b922e)) (q (w 0x31643a7866d0cea 0x1cfc69684c1075a 0x13543f8850314c2 0x14ac29484850ada) (w 0x2c8420a87d28cdb 0x34249ac7d71257 0xeb44e5806507b6 0x31f46a18c59055e)))) (q (q (q (w 0x1c4c10685e90bbe 0x12145908b090fbe 0x24d41bf85290fae 0x151a068c4850a8e) (w 0x1f8424280d11342 0x25ac6d8493589d2 0x33ca4a1c403090a 0x1f5a4a2c20f06ea)) (q (w 0x4c427383d11286 0x12142a389a10cda 0x1ebc3f0893509d2 0x1414565866c926b) (w 0x9d4670466d89d6 0x1c546a5838b071a 0xfdc1d780e29287 0x83469688bb11d6))) (q (q (w 0x19b43eb494b8a8e 0x1ebc1f884850a8e 0x151c27589a101a2 0x24d421887e1090a) (w 0x75c540466d8faa 0x17c4628d1f0782 0x103453086f1002e 0x37c51e86d102ba)) (q (w 0x1b46294852b090a 0x1bac68f80e31501 0x5c2948a610782 0x100454540e380be) (w 0x32244c781568783 0x15c416c44018cda 0x252c4a287d08cdb 0x24ac26087af0f96)))))) (q (q (q (q (q (w 0x15b4696852b0a8e 0x1f5c29484d5090a 0x10a4375873f01a2 0x14a453085211342) (w 0x10cc3f084850a8e 0x1b443eb40d18802 0x1f543f080d109aa 0x200431685d681a3)) (q (w 0xebc1d6838d0532 0x34b46a583270686 0x8344a1871504e6 0x151c59085210852) (w 0x1db4336820484e7 0x195c61b8a2718ba 0x96419b8be7048a 0xa6616888bb11d6))) (q (q (w 0x2ddc38a81d71279 0x10ce09b815e8803 0x23aa24ec3570939 0x2002260c8bb1022) (w 0x103205dc93b0176 0x2c8426a852b01c6 0x1f2a071c0df02ba 0x1f4c14c87af17f6)) (q (w 0x83413984031342 0x10a429586030a8e 0x1d1439386f90dde 0x1484294871f0d96) (w 0x9ce5908a610e7e 0x6b4069808f0865 0x10043e887af0f2e 0x1bbc29584d5093a)))) (q (q (q (w 0x1eac00085210e8a 0xa662948b2114c2 0x1f4a200c1af04f9 0x6b63e581ad04fa) (w 0x14a432784c91235 0x6b43f2427d8a42 0xa6413e87af0a56 0x135413984870a7e)) (q (w 0x38c0688b210c06 0x28e2068c7d50fae 0x25dc5f380a5074e 0xd841b38d430c22) (w 0xeb42628d66814b 0x2fbc0098949074e 0x1d04696401385a2 0x1324146869b074e))) (q (q (w 0x38e1b3852904fa 0x1b1c267801f0d25 0xb443b68c5d0b92 0xeb415341ad92ca) (w 0x369c0a8840b075e 0xb440d085450a0a 0x2282139c95b10f6 0x9f64b284cf16ee)) (q (w 0xb7a14cc79d114d 0xc9c6c988850186 0x23dc02183570cae 0x2332061c2d1171e) (w 0xa9e51383610bd2 0x14ac16fcae10f95 0x15040d644338fa2 0x13540cd81a106ae))))) (q (q (q (q (w 0x3420cdc43301a2 0x92c3fd449d8a82 0x10043f2424b963a 0x294071824b0fc2) (w 0x14a42a1819109aa 0x19c41a5852b0a42 0x1f4c29581ad0faa 0x344219819b093a)) (q (w 0x9f2052c7af09aa 0x1f5413985f904b2 0x294644887b12e6 0x1f5c068843305a2) (w 0x9b4017856a814b 0x97a017c5d503be 0x118a068c64f090a 0x20ac3fd8149134a))) (q (q (w 0x24dc29480d11076 0xc9432989170a56 0x355a071c505112a 0x38c3f2419b861e) (w 0x14f4325863f0d12 0x1f720efc0a50faa 0x77c3ef87d519d6 0xaa40bb41df814a)) (q (w 0x179c36d8061034a 0x298462c871b0f56 0x14a42a386190a42 0x18624285590ada) (w 0x4040a18aef0f61 0x140c1068d8c82ef 0x17b40308b0909fa 0x121429581d9179e)))) (q (q (q (w 0x17da030c06f0ab2 0x38c154806112ea 0x14f4325868d0fa6 0x14ac2e6406189aa) (w 0x196434480e280df 0x2b7a071c53d0c96 0x1ebc295892702ee 0x77c3e8806100de)) (q (w 0x1bc3464061814a 0x12b43ee87af1156 0x1f4407187e500c2 0x1f84052853d0c96) (w 0xe7458440618faa 0x1dba037c5290a82 0x14141d688b30ad2 0x2942018db109fa))) (q (q (w 0x5de030860309aa 0x24dc0d2cdb10fc9 0x77e05281770382 0x14ac3e981b516d1) (w 0x1f2c1928178836b 0x1f9429588950fa6 0x6920bcc7d1036a 0x77c0bc82230292)) (q (w 0x180c0bb81c10a52 0x1863ea80a500c2 0x31f4309845f14cd 0x30dc110821f12b2) (w 0x23ac45d84c1118a 0x359a0a4c485077a 0x14a465f876d146e 0xb44260865706c2))))))) (q (q (q (q (q (q (w 0x140c27e85051b46 0x7d440d417797b2 0x2f9c58481c50d42 0x131c238850309fa) (w 0x5220bcc0d90b92 0x7042678a6b074e 0x316423b86188293 0x37c2e486711a86)) (q (w 0x14a40e089650292 0x52624285210f22 0x52448b8ab301a1 0x4c21440d18a52) (w 0x14a429086710cde 0x4e4728487074e 0x27120a4ca3502ed 0x2f641ab859b0eda))) (q (q (w 0x10f4155844e82ef 0x13040ee89d10c92 0x23ac45d84cf0996 0x368c4b2817717b2) (w 0x5242958178834b 0x1846d184d500de 0x2b341af406f814a 0x4c31f87e51ad2)) (q (w 0x7043ee8361034a 0x368c4b2817701a2 0x17246c7401397b2 0x14a429580130eda) (w 0x29403084d500de 0xa5c63e40138faa 0x205417540618bde 0x14a4522406f85d2)))) (q (q (q (w 0xb4c69d832b145a 0x34627f85070486 0x100a0a4caed0249 0x5de54f87e30c76) (w 0x10ba0bcc92d0fc5 0x143a0d2c6811732 0x1ad443e41b589da 0x3409e41c186ae)) (q (w 0xebc12d400d816e 0x1f445e082de827b 0x25ec3d7832f093e 0x223c29141df925a) (w 0x1ddc25185530322 0x1a040d286370862 0x6963ed84fb196e 0xd7400685230091))) (q (q (w 0xafc59881370696 0x69431b87e50fc2 0x205a006c0b70fbe 0x155459885eb06ba) (w 0x1f7c3f087dd03c6 0x1f943bb85010a12 0x342d586390c6e 0x77c0a5892d0fb6)) (q (w 0x360bb84d5016e 0x1f8a024c4a70a95 0x1a0c3d4400d801a 0x69620187da82ef) (w 0x18420efc3330511 0x18ec0d241e3853a 0xf6c1ca41a58c6e 0x6943f1420d87aa))))) (q (q (q (q (w 0x87e01083be834b 0xefc10f80db05d5 0x3c5ef875a843f 0x8546a0858707e2) (w 0x336a125c20f0b4e 0x1644125425b875e 0x97e1ea853a8497 0x137c2a4846517a5)) (q (w 0x2ec43e840b7816e 0x137c20880b684db 0x13ec34285490c9a 0x343e981a50fc6) (w 0x4d438788ec801b 0x13602687d2816f 0xd9c13c8c550501 0x6961958534826b))) (q (q (w 0x43c24c4273858a 0x8aa13cc3571796 0x174c6d44281959a 0x132c26786610c66) (w 0xa2606f893301be 0x1e214ec0470811 0x79c2f140799902 0x79e2b3878d0ad6)) (q (w 0x61c50f8ad50365 0x2d420b41b38cf6 0xddc10c8678816b 0x45449d42bf8262) (w 0x21d440941198232 0xcac119435f9566 0x29dc1cb8b508467 0x9d4115437785a2)))) (q (q (q (w 0x7e42be439583e6 0xe7631c83ee83f3 0x1f920f5c1eb1041 0x1f8c54f800d073a) (w 0x23cc3f2439d8fc2 0x112a1d7c637074f 0xef62908af7148e 0x367c3d783910fad)) (q (w 0xe4441843ef8c06 0x18ec1f7882f0f72 0xe7431c897b0fba 0x58441a43918fc6) (w 0xe742b1839102ee 0x12843ee41618fc6 0xe463018d9f02ef 0xe443de822316ed))) (q (q (w 0x3431d86390fba 0xe743018d9f02c2 0xe9a0b0c7d30fc6 0x30b434e4223801a) (w 0x58454f82228723 0x20a457087f882c3 0xfec6cf87d28447 0x5843f1839d0c06)) (q (w 0x5863f1800d075e 0x1f8c0b083af0099 0x17ec029400d801a 0x83c05885870492) (w 0xdcc058404d8b22 0x161a029c20f0b2e 0x2d420b0c20f0b22 0x202c33142498972)))))) (q (q (q (q (q (w 0x4f21b9c64f112a 0x290468b82ed04ba 0x355a09ec32f07d2 0x83c184439d918a) (w 0xebe4228c64874f 0x6c42ae821901e1 0x4a6094807c8433 0xf240f28aff03cd)) (q (w 0x11141ac41e58ace 0x6ec04780f083cf 0x6ee00587d081e3 0x14a42cf823311d5) (w 0x31fc242844b0a42 0x1ccc33b42338c9e 0x1484530820d119e 0x8ce11984850896))) (q (q (w 0x2060468081001d 0x86a006c00d0fb1 0x4f2046c239013a 0x1914431409d81be) (w 0x14b42998372827b 0x640bc421b865e 0xd9c406400d801a 0x24ec14e82fc82f3)) (q (w 0xd9c38082c51a3e 0xb441538485119a 0x240400e87e1053b 0xd6616882e901aa) (w 0x13fc07387471581 0xb4444a88f10a0e 0x7441ac43c99202 0x1ebc3ed8ad31202)))) (q (q (q (w 0x13bc153817886b3 0x231414e4179919a 0xa7606a80db090a 0x5e417543ef8fc2) (w 0x5e6242829d118a 0x360a200c74b0c69 0x5e44364411808e 0x3b20bcc2d10c8a)) (q (w 0x5e43ed44178ce2 0x9141028c3682f3 0x1c8434983370dea 0x9646d3818b020a) (w 0x10be45389068317 0x193c19580b3034a 0xbac61582590316 0xfbc0c5c2d10bf2))) (q (q (w 0x10bc380417982f2 0x5e60bc87da87df 0x4d6168827f0269 0x141c27f8c930e89) (w 0xcac55b85b90e0a 0xd640bc87ae84ff 0xd6643d83f882f3 0xa74131813500dd)) (q (w 0x217c4268485119a 0xfec05282d10a4a 0x5e41fd80a506b2 0x10640088a8c84c7) (w 0x2ec40c588590fea 0x213c1d9801910f6 0x1efa131c17904c6 0x1f043de80190026))))) (q (q (q (q (w 0xfec006817904c6 0x5e63b688a68027 0xd5c47b88bf1536 0x3d419683270342) (w 0x23ec17442638342 0x2aec23e8816853b 0x112454d8c5509ea 0x1e7414e8327114e)) (q (w 0x2f3447b81890eda 0x98c4338357171e 0xa62131c2d11682 0x30c47b81350eda) (w 0x1f1c3e0848506ae 0x2d42009c01304c6 0x121415385e91a86 0x354480801d1696))) (q (q (w 0x1b52061c2d105d2 0x1484446816d058a 0x14ac32b83610636 0xba406a8901003a) (w 0x30c3f0426385a2 0x1214153839c8187 0x8ce1688b4b0466 0x298214cc4d715ed)) (q (w 0x1f82153c2c51a52 0x30e06184bf0466 0x30c05284131099 0x34da061c3fb1356) (w 0x3544bf869d0686 0x2d34119c1a101b6 0x30e16880c306a6 0x3545a8825d18e1)))) (q (q (q (w 0xb4448082e9003a 0xb445a584c084bb 0x87a1acc5e9144e 0x16e432f8b850936) (w 0x193c31381ab0632 0x9745d886ad06b2 0x1c1437187010e66 0xb445a585e9144e)) (q (w 0xb445a58701192e 0xd662f48a271292 0x1f6a1cec25514ad 0x4e3d780130186) (w 0x564204803f0249 0xba416a8d1f0a4a 0x30e364852b090a 0x67c1d9c2af1b15))) (q (q (w 0x35468f8d291472 0x148429487450186 0x1c1438386990e12 0xabc30940c38e02) (w 0x34b453285611112 0x1a4c39e870b090a 0xb9c00e83c307f3 0x12f2209c2e901aa)) (q (w 0x1b9c2ab863509e6 0x13cc573442f83ae 0x157c3098635055e 0x11444483a90ac2) (w 0x104c02f8a390812 0x7406a842f0a56 0xb4c43c82e705d2 0x149424280c30cae)))))))) (q (q (q (q (q (q (q (w 0x1fa421440458a52 0xb9c00e86a10786 0x36d200ec2e901aa 0x7402f8a390ac2) (w 0x14a4316864f05ce 0x17bc4548cf70a42 0x1f42022c485008a 0xf0e3ef87dd02c2)) (q (w 0x2174411804d10b5 0x16f42b244139066 0x2bcc17386310786 0x12140228d430bce) (w 0xf9439d86e6808b 0x2414034813903ae 0x4e6242815d1246 0x111603480211471))) (q (q (w 0x1c340cf83b31a59 0x1bc437581390e76 0x10bc0eb80050dce 0xfec20980a5097e) (w 0x11142f685ef090a 0x1c4c3a1400585d6 0x2ffc30983e5055e 0x1b4451d89050b76)) (q (w 0x4e62f685ef090a 0x56451c80c71509 0xabc54a8d2c8767 0x1d143a487110e7e) (w 0xecc0a880c91886 0x12141fc8139033e 0x11142f685ef0a56 0xfc20440c985d6)))) (q (q (q (w 0x324002413980be 0x195c18883130a42 0x11446285251aae 0x162f784850272) (w 0x14842928d971a59 0x193c19581a50e7e 0x23142f785ed000a 0x34b2002c485008a)) (q (w 0x75c21e86e70e76 0x15842e540c994ce 0xbac22280c90fd2 0x22a429085290c5a) (w 0x121446285251aae 0xdea064c30f19ee 0xc4632788b11152 0x14ac002830f0192))) (q (q (w 0x162428045118a 0x347c309870d055d 0x2414694843f00da 0x184a064c4851246) (w 0x1c4431a82af0ab6 0x28e41d487450182 0x3240a9819f0786 0x14946ab86570a42)) (q (w 0x35406f8485118a 0x179c022800505c2 0x204a060c5ed0bde 0x69468f85211232) (w 0x17b4060864f0656 0x121402288c50bde 0x34b2002c00501aa 0x14a457b873b087a))))) (q (q (q (q (w 0x149419b87210e4e 0xc3c1888485118a 0x114462800519ee 0x16b2002c4850a56) (w 0x23f40ae40458286 0x1f82060c2eb0386 0x132002c013000a 0x10ec696404d8496)) (q (w 0x90420a85290e82 0x6842428a330a4a 0x1022002c0050fc2 0x72064c3db00be) (w 0x30c16985290a42 0x3242f48d430bbe 0xdec598401d890a 0x350c00e830f1aae))) (q (q (w 0x12142f4852b0bbe 0x10fc20a401d8fc2 0x6842f48a3319ee 0x4c002801d0fc2) (w 0x347c5aa815a800b 0x36c06a87010027 0x40c3ce83270536 0x761ae888f11fe)) (q (w 0x1d8a002c0050fb5 0x143d740c3830a 0x1c41538986800b 0xd141b882ba830b) (w 0x3262120c9e9067a 0xd8433880d51a86 0x40417e82fb02b2 0xf44242807109ce)))) (q (q (q (w 0x1f6427782d1124e 0x92e00287e5159e 0x224214dc2630b19 0xa6c19581a50f92) (w 0x92c32789190b62 0x1c451c84ef030a 0x6163e8800500c2 0x1f945678a970fb1)) (q (w 0x1cb41cd424b830a 0x117429084571026 0x193c15180e31232 0x249c0c282f10496) (w 0x1840388a39090a 0x1f843e9800d000a 0x6844cb85f680c3 0x163ed800500c2))) (q (q (w 0x1864ab80430ef5 0x1cdc34e84110451 0x2acc332870505ca 0xa5c69a82a081c7) (w 0x21cc197850c830b 0x60437f86dd0356 0x268c06f8aef110e 0x1c432781851232)) (q (w 0x323422c89248497 0x35407184eb041a 0x1c461e89d501be 0x143d742a38c9e) (w 0xa9e15b8870800b 0xade44389e11565 0xaee00181250f69 0x2f9a17ecc450355)))))) (q (q (q (q (q (w 0x17ac25b89a317d6 0x32bc3798b8d09ba 0x9e2188c3d70226 0x1904057427995ea) (w 0x10640c5887a8627 0xd16461833d81be 0x2bd41a2833d10ad 0x19ac1fe81ea867b)) (q (w 0x1fac19284b5073e 0x55c1fd840d14ca 0x37c0ae806900be 0x14c41608d2c83d7) (w 0x2a1c35087430a72 0x1e7c0df82c903d6 0x17c51d867f0016 0x7ae06f815d00d2))) (q (q (w 0xb06239847d0781 0x17c03488d703d6 0x1446180df02ba 0x18cc16480c083d7) (w 0x288c51d84cd0f5a 0x215c107804d01be 0x1f4c0f58871105a 0x35f400283fb067a)) (q (w 0x155c3ae81b48183 0x10ec0eb86e70dde 0x12d44b284cd07ee 0x4e453282d51502) (w 0xb020dac0df04b6 0x1c540da805f00d2 0x37c0ab815d0206 0x14f406082790fae)))) (q (q (q (w 0xd12060cd7d000a 0x215a081c8c31032 0x141fd810304d6 0x6d60dd87e48207) (w 0x1408181bb8fa6 0x133c1c28c1c8207 0x36c20f5c0df1a06 0x1f5c29e81eb075a)) (q (w 0x35f406081030fca 0x71a060c7d9000a 0x40e1fd801b0c7e 0x173c3f582410f3d) (w 0x1f4c005867f0302 0x37c57789d50206 0x3400286411186 0xe84419410387f6))) (q (q (w 0x40e08180c0838f 0x2bbc0218c1d1b1d 0x21cc29e87d701be 0x40c32082a912ae) (w 0x10e3f280050182 0x2bd405988b907dd 0x30632789a312fe 0x4742ff85b90785)) (q (w 0x40e327826f1572 0x3040f5c2df0fa1 0x55c2d2870084d7 0x2352137c88702ba) (w 0x324c2188afd09d2 0xf2c19582e105ca 0x3c52a85b9156e 0x1345878d410fba))))) (q (q (q (q (w 0x12fc29e87d1041e 0x1f7c13ccc9d01a6 0x30419189a304de 0x9ae13583fb0c9e) (w 0xcbc07a82a503d5 0x6aa07ac26b0fa6 0xfbc371801f00ca 0x35a444385f90e0a)) (q (w 0x34ca032c64f0166 0x31ac146804700b6 0x3540a6898105f6 0x193c059806501b6) (w 0x19629e805b85a2 0x1b8c0d58b431359 0x222a135c53d0e0a 0x29541d28753170a))) (q (q (w 0x40c135832b056e 0x88c64e864f1346 0x19629e80f500ca 0x23ac2fc833307dd) (w 0x2adc0e185ae8207 0xb2403c87dd046a 0x1f443cb820f009a 0x1f7c327832304f2)) (q (w 0x1f4c03281931762 0x7aa032c0f507f6 0x3d403281950312 0x1c1c22e8be480cb) (w 0x116c44a87370a3a 0x18245ac8d750d62 0x1e632789a3065e 0x16a032c0650fb1)))) (q (q (q (w 0x1f2a02dc1891762 0x1163ef87d1008a 0x12d40eb8d270c69 0x1a453282d51502) (w 0x63c0ab815d00be 0x3d632789a301be 0x13455580130349 0x36c06a88531042)) (q (w 0x114191826f01be 0x19641fd80c10fa6 0x193c4d1800500ca 0x3d403c40138086) (w 0x10c00980c1054a 0x117438b87928027 0x26b412d88a90272 0x221c32789a30912))) (q (q (w 0x16c02240c181be 0xabc55d834e808b 0x63c44387530e16 0x3d632789a301be) (w 0x2adc19585310df5 0x208402688511556 0x64c19180f510a6 0x19641fd87d3008a)) (q (w 0x14f4009806500b6 0x10c32789a3000a 0x13a42528cd0808b 0x2aec25483730f42) (w 0x1a2c22d838306a2 0xcbc0ce86071106 0x193c4d1804506fe 0x19432c853d0c96))))))) (q (q (q (q (q (q (w 0x64400680050086 0x140328d590026 0x1c456c40138086 0x13644387c2808b) (w 0xbec14581f50d55 0x13406a814d1302 0x353202dc2d10ba6 0x251c10e886b07a2)) (q (w 0x13ec26983a50c8a 0x56406980d501c6 0x341fd864b0f6a 0x7aa032c4bf00e2) (w 0x268c02d80650302 0x114038864f030a 0x19602180130986 0x1f5c060c0c10495))) (q (q (w 0x13b207ac0050a7a 0x11c285822905c6 0x1d3c49d875d1b06 0x1c438087050e66) (w 0x24644d180e301aa 0x3d209cc0d500e2 0x4c021804500ca 0xaa419780608027)) (q (w 0x56438286e30356 0x1f62021c071110e 0x26ec05d40138026 0x1ab468f820305aa) (w 0x1c046ab86eb0dee 0x103402f8069061e 0x1162f4815d02ae 0x190405781c106b1)))) (q (q (q (w 0x97418940618a7a 0x17a40308243073a 0x11cc23e86ae80c3 0x112032c5df0892) (w 0x1f5c06f840d073a 0x17a429e806500c2 0x17c0348778808b 0x237c176406182ba)) (q (w 0x8340ae40bb9992 0x18a432a857707fe 0x17a42ef832308fa 0x66c06f806081eb) (w 0x742f48d7d0fae 0x322405d401d81ea 0x74030c39d1afa 0x143ec85e9008a))) (q (q (w 0x230c42b401d8026 0x21e440682ec808b 0xb4c1bd867281eb 0xd640cd82e90c5a) (w 0x195412f418f8bd2 0x17a41ab89d7139e 0x15dc2298578843b 0xba41c08884846b)) (q (w 0x87411a86310c52 0x87669587050eca 0x14f403285e9031e 0xd641898044831f) (w 0x2b24057424b8a7a 0x37c0a6824b1796 0x1862f48061031e 0x360a0c7c5e90439))))) (q (q (q (q (w 0x54c34e83db1396 0x63c06f80db01aa 0x17a469587050e6e 0x4c0308004831f) (w 0xb4c11a4061803a 0x8760cd82e90c62 0x195417487450c79 0xc8c239847d0c5a)) (q (w 0x17a410e82450bbe 0x71c430424b9762 0x2ee1ce80ba838f 0x112125c5e90496) (w 0x92c06f825d9afa 0x1400e8061032a 0xffc6c0401d8026 0xcbc1ac837b0bbe))) (q (q (w 0x2cc4443815d081a 0x1022030c64f1346 0x205c106845905f2 0x189c2dc864f0632) (w 0x92e06a80df0bd2 0xf6c1ff8a6502b5 0xcac1bd85df1b02 0x1e41ac824b0ca2)) (q (w 0x18406f80db01aa 0x18632789a31662 0x75a03cc0c31661 0x1ba436280c38576) (w 0x6ac17586dd0db6 0x3604244863107b6 0xd641bd85df1aba 0x16e432789a31662)))) (q (q (q (w 0x1e403085e90c4e 0x1c940c7425f910e 0x1e4030864f1346 0x12241ed82fc831f) (w 0xcac1bd85df1b02 0x36c06a824b0ca2 0x1840c7835904be 0x2cc432789a300f2)) (q (w 0x4c002853d003a 0x1861ed81f8803b 0x63e4ea80df1afd 0x2ea0fcc19b0ef5) (w 0x1840fc40bb8bd2 0x2ec29e80650bd2 0x273423e8bf084bf 0x2a0412f82a9179e))) (q (q (w 0x1c1c34f8785024a 0x2ec3bd830f0e0a 0x18468d807102b2 0x97e29e80650bd2) (w 0x33d2135c6410089 0x9ac1548d2b143a 0x36c06a80af0d3a 0x14f4032825f01be)) (q (w 0x1962f480611a36 0x6540c08aef04b9 0x4c002818f00ca 0x6741bd4065803a) (w 0x38a021c8870086 0x36c06a824b09d6 0xc6415180c10086 0x17a403c89a3030a)))))) (q (q (q (q (q (w 0x1c45988d1b0c9e 0x14f400e806519f2 0x145c009c013000a 0x1bdc18b893a803b) (w 0x1961ba83048087 0x1f7c3e8820f0fa6 0x298a03cc2dd118e 0x16fc00c86090eba)) (q (w 0x14f403c83e91102 0x6ac6a8895680f3 0x30636f87011b36 0x3044ab82770ffd) (w 0x43402187011b36 0x30bc6b28159020e 0x1e403889d503be 0xdea021c8870a7a))) (q (q (w 0x221c59881dd1b02 0x10c18883d700f3 0xba4318822e8183 0x10c29b80c1065e) (w 0x10e0098005003a 0xe6c3a48a29080d 0x41e00c89190183 0x1d2438085bf0411)) (q (w 0x268c02f8d1f1172 0x2014083410d8c9e 0x64296810d1232 0x13b2086c5330c9e) (w 0x4e453982d30eb2 0x36c00c80e3020e 0x6144d1853301aa 0x4e632780711232)))) (q (q (q (w 0x4e42dc8d390b3d 0x43403881851232 0x14cc32780d501b6 0x10c00e80050a7a) (w 0xbe408340058026 0x14cc680852d09ae 0x41e1eb80190c9e 0x12086cb7f1b05)) (q (w 0x36c06a801d020e 0x432002c0130086 0x18ac1fb4013829e 0x1600287e0803b) (w 0x22c2021cbd900b5 0x101202dc37b058e 0x41e4a981ab08fe 0x314c55987850499))) (q (q (w 0x2fe617841b017e 0xb9417181f117e9 0x2ae42998cf50456 0x43632780d500e2) (w 0x93421f8a730f05 0x14dc02d41399a76 0x2fc03880e30272 0x43432780d501b6)) (q (w 0x3fc6888c6681c7 0x4342d080e30396 0x6040ac40e380e2 0x9d4464410d82ba) (w 0x204c6c088b08273 0x14b426b81dd1386 0x53e44383d70a66 0x18cc5598bfd113d))))) (q (q (q (q (w 0x22d45858c8d0182 0x53c3a4842901b6 0xf5c299852d09ae 0x143d740c19866) (w 0x1bf426c8406800b 0x400f80150c6a 0x22ec16882830e9e 0x61647581a50dee)) (q (w 0x2aec32a847d19a9 0x2a6c22481350dae 0x2f427b8ada826b 0x1bd4475838b02fa) (w 0x229c10283271b26 0x2e3c3ce876d026a 0x2f616888f506ae 0x1aca09ac6b90ce5))) (q (q (w 0xc7a0bec8870e0e 0x1f643ed819f090e 0x19f4120418f80da 0x63c3cb87e50f96) (w 0x1f6a0c7c0051762 0x63e0c787d30d9a 0x7c642780a51099 0x826036819f02b9)) (q (w 0x1ff20c7c18f0fa1 0x8be343842b036e 0x8e427380570ccd 0xbc08081ed10de) (w 0xd2c1b882fb1212 0x256c19281c3073e 0x1143fe889b10f6 0xdfc34382cb0856)))) (q (q (q (w 0x1654168853d07f6 0x133c38c88d8805f 0x906022891d106e 0xae41668a750f31) (w 0x162411b83e30862 0x90447a8a5103da 0xfec33d81a30c7e 0x2ec4017859505a2)) (q (w 0x22ec0e188eb064a 0x7b416682368347 0x20f427c88f50f5a 0x22ec0e181a310ae) (w 0x2ec4017859505a2 0x1f646be87df03aa 0xbe3e8818f000a 0x168c11b8215004d))) (q (q (w 0x9e10785950596 0x110c203418f8fa6 0x14ac3ed41a382b6 0x35f405287da842b) (w 0x1f72120c7d907f6 0x18fc33d87d70602 0x1654107858907c6 0x1f7c6be87e5000a)) (q (w 0x145c3ec802f0482 0x1c461e8592805f 0x92e0e58a81132a 0xbc320863f02ed) (w 0x14840a3402f8fca 0x51e60285290bea 0x240406d80d5085d 0x35a4168864f11d6))))))))) (q (q (q (q (q (q (q (q (w 0xc06a810282ef 0x91c3a786350e96 0xb440bb832b034a 0x5de32780b31ad2) (w 0x1e1c3c4844d0d59 0x2cc6b4814712fe 0x62c1e441478c9e 0x5da0c5c105029a)) (q (w 0x11c14c4177897e 0x26041b0828d114e 0x5dc0a3818b111a 0x2cc0c48d69097e) (w 0x17e413e40478c9e 0x7c406f895b0a0a 0x11e6b483fb008e 0xd842e284eb11b9))) (q (q (w 0x40a0bbcd3b1566 0x11c3ed41038762 0x11e0028603005e 0x23c2073cc0b01cd) (w 0x1f420c5c3330b8e 0x63c3ec4047808e 0x91e12b818f8fbe 0xd741a58a6f0fe9)) (q (w 0x83c01388350c0e 0x11c123886510b2 0x51a013c02f000a 0x10e03885a10086) (w 0x72c30e8d1100b5 0x1f42023c0710b42 0xbc00286030086 0x8aa021c7db004e)))) (q (q (q (w 0x51e3278ab90cd2 0x95c02d80d11565 0x1c40a385a10a56 0xcac43c81cc81a3) (w 0x1684023805b10c6 0x180c0688071028e 0xbc406887da839b 0x1430180270086)) (q (w 0x46c5ad4027805e 0x10e29e87d30d0e 0x96c348845907c9 0x1f5c0ea84190bf2) (w 0x2cc6b487530e7a 0x40a123c02f0c9e 0x14f4123817703aa 0x9c32780b31762))) (q (q (w 0x6245d88043005e 0x1f44002802f004e 0x40c0c780048207 0xc2c68f8b8282ef) (w 0x774174870105aa 0xe1c4748700831f 0xe942d387f707a2 0x34c06a84d30c8a)) (q (w 0x181c1a58351031e 0x88c5708595041e 0x2f0422d82f10c9e 0x63e197889509f6) (w 0x1f5a04ec64f0139 0x63e301809d031e 0x347c547803f080d 0x1c045ae82d50ac2))))) (q (q (q (q (w 0x116c0ee82e905da 0x22543278b59087e 0x19442854223865e 0x216c1c387070ece) (w 0x213430383510c8a 0x116c21f809d031e 0x5dc1978b59112a 0x193c00286030206)) (q (w 0x40e013853d005e 0xb442e981d50099 0x2084698805a82ef 0x1684301804302ee) (w 0xbc002826d028e 0x10e0818071004e 0x40c021834d0fa1 0x1aec31a4043805e))) (q (q (w 0x2acc126877d0aae 0x11c02d82d3110e 0x1c40a385a10c9e 0x4045cd8b5a808f) (w 0x1c43e984e30d0e 0x1f64023810d03aa 0x9c01780050c06 0x10c178810300e2)) (q (w 0x32d41c1824a804f 0x225421f835116ba 0x9c1978b590c0e 0x16840a3804305e2) (w 0x14301810300e2 0x41a013c02f0c9e 0x14cc5f386e300be 0xa3434e8c870bb6)))) (q (q (q (w 0x36c06a852d1302 0x35a40898caf0166 0x1f443278525118e 0x16a021c027005e) (w 0x10a023c1dd110e 0x9a021c0270a6e 0x9943e5410380e6 0x1f7c2ca820f046e)) (q (w 0x14dc3e986870596 0x34ec4058ab2820f 0x10c083810282ef 0x732021c005004e) (w 0x40e3018537017e 0x6429b80e3008d 0x14f405f8071028e 0x9c01780430206))) (q (q (w 0x88a021c0050c06 0xe1c09e4047910e 0x95c539884f1a96 0xcbc44a843f0c0e) (w 0x274023864f16b2 0x14f410d40bf8c06 0x276301809d017e 0x34405fc0190435)) (q (w 0x9c0218bcd013a 0x9e01780050c06 0x29dc290874d11a1 0x21ec19283a2805f) (w 0x10ac117889b10ae 0xb2c293853d1762 0x1f4c1208005036a 0x27619582628087)))))) (q (q (q (q (q (w 0x227a068c2d11a0d 0x155459f86350976 0x3443da87b70506 0xb445a58d690c9e) (w 0x15145ae891681c7 0x7c615840b08f6 0x1ab407182c502a2 0xb445a5870101a2)) (q (w 0x34e2081c09d1ad2 0x11fc3a2810796ba 0x30ac203840b07aa 0xb140a881ab003e) (w 0x1c0407186e30d5a 0xb445a588870e0a 0x13c2071cbb11ad2 0x289c6c9843f0be2))) (q (q (w 0x3441958d3b1566 0x35a408180e301be 0x30a081c2d11696 0x245c23d85c50192) (w 0x1bac458836f15ee 0x1c14380837b0d3e 0x562061c1dd110e 0x1c0434f8d1f0292)) (q (w 0xbac31885a90e0a 0xc941cc413d9502 0x22c4318834b05d2 0x4f406185f30b52) (w 0x40c165864f015a 0x221c10480050c06 0x14ac021802703ba 0x1a741ed8298815b)))) (q (q (q (w 0x254c5d140c38e0a 0x832081c47b180a 0x17cc4588d810a42 0x243a09ec64f0206) (w 0x34ec55984ff01ce 0x23a2073c2d31a22 0x13fc10687490736 0x37c294818b17ee)) (q (w 0x193c08180d501b6 0x14a409e80e70186 0x40c06a80db01be 0x10c05680c38c9e) (w 0x2b60028603004e 0x155459f834b0059 0xc9454081d70732 0x1c043bc869d0dd6))) (q (q (w 0x17c0ee88870e0a 0x22c2034c10d00d2 0x9ba073c5f306d6 0x39c0ee80690322) (w 0x135c22c849080d3 0x2d541ed80c91976 0x1c1438087550d3a 0x14e40bb410381ce)) (q (w 0x1f6a09ec32b0ca2 0x13dc46e40ad815a 0x2acc1b08d93087e 0x3545a8832b1a76) (w 0x35a45d880e301b6 0x14f430182d11696 0x16dc6ca8abe81c7 0x17c429d84e91a72))))) (q (q (q (q (w 0xdec38288b10eca 0x247a0a4c53d0c9e 0x357431882e90236 0x5242f988b10696) (w 0x77444386870a7a 0x52416580688293 0x35ea034c0e30596 0x40c65d82510202)) (q (w 0x6fc3e8813d0f2e 0x3543eb8b5b0236 0x38c03480df01b6 0x180c056853d0d0e) (w 0x10e0218027000a 0x22c43b285f102d1 0x1f4a034c37b0e0a 0x1dc24840438086))) (q (q (w 0x7c205840707aa 0x2d443aa87651a3e 0xc9c1a183530e02 0x22ec4758a7704b2) (w 0xb445a58bb106ae 0xd6c676407794a2 0x4e44e440ad84ea 0x7ac3ec40e3832a)) (q (w 0x10c03b80e30207 0x1de0028603004e 0xefa071c0ad0465 0x34a40d189390e6e) (w 0x2b1c45e83511a96 0x35406d80df154a 0x38c29580ad0342 0xf6c2a78d828273)))) (q (q (q (w 0x1c0439b869d1a3e 0x4e419383430293 0x68406a80db01be 0x19c42bc4139815a) (w 0x17c22686f50406 0x17c241815a80bf 0x2a9412982e70c62 0x38c09c832d0c3e)) (q (w 0x68406a80db0a56 0x271414e405f815a 0x2d2c1ab8b8f0eda 0x2b606a80db05a2) (w 0x1a74071c3db1b05 0x22f449c81398e6e 0xe3c05583511a96 0x13dc0b641518716))) (q (q (w 0x1bfc16986570636 0xe24159870b0d6e 0xea4376849082d3 0xf6c06484071b06) (w 0x32639b87550d3a 0x352c1c4827502d1 0x5440ce81530192 0x5a606a80db01be)) (q (w 0xe320a4c1490e09 0x5de0a482750156 0x2cf40ff86a70a75 0x19cc31486551aaa) (w 0xe0406483430be6 0xc9c0bb819d02a6 0x35406d80df02d2 0xc9c0bb40c980be))))))) (q (q (q (q (q (q (w 0x3240ca8bc102d3 0x17c06a80db01be 0xcb45e0810280bf 0x10c03b80ad00be) (w 0x17e0028603004e 0xcbc5e080ad0205 0x9c021805f008e 0x3312021c0050c06)) (q (w 0x21a2023c2d1169a 0x1494060825d100e 0x6e4416405f8032 0x2b60a7851680ef) (w 0x27e2064c16902a1 0xb9c57c86330026 0xcb4650838f04a6 0x30406d8c330192))) (q (q (w 0x4e1eb80190a4a 0x101c204853310fd 0x1494009819d02a6 0x180c296805f015a) (w 0x9c002804307ae 0x10e6648d568027 0x33d417682d304ea 0x27540d081c90ba6)) (q (w 0x355c2b78d7080bf 0xba40e280ad8336 0x299416a8a81018e 0xe5468d815900be) (w 0x27540d0819700e2 0x15d4458405f87b6 0x77c566837b0456 0xe5468d805f110e)))) (q (q (q (w 0x6840cb820900e2 0x332467a405f93aa 0x150c49240c9838a 0x17e4ea805f0207) (w 0x2b40c080c714c9 0x27546ab82d30ba6 0x3241ed877b02b2 0x2b668d8071072a)) (q (w 0x255c2ba88db0ce5 0xd0c1c083850eca 0xf543bd80ad032a 0xe5406489d507b6) (w 0x2bb2056c05f00e2 0x53e3bd82e90c62 0x15c40d580a90455 0x13cc39c86350dca))) (q (q (w 0x6044d988171962 0x17c416983150ba6 0x163c4ea819b1aae 0x346c1ca814f00be) (w 0x10d403881590192 0x5460568947124a 0x360c2488d7712c9 0x1d741ec8d731276)) (q (w 0xe1438087370eaa 0x54452884930686 0x2b44928947086a 0x53c02f858f13aa) (w 0x5640648d1b072a 0x109408340ad80e2 0x19cc3b285f10a76 0x434327870506f6))))) (q (q (q (q (w 0x53c056832f0656 0x346c1ca858f00be 0x180c064807102b2 0x17e0098027000a) (w 0x153c10f8af10569 0x29940d1848707b2 0x34a4169852b120a 0x1c41ca89870292)) (q (w 0xa02056c5291a36 0x15cc20040c99486 0x1c38582b50456 0xb4c06f83db089a) (w 0x3541ca80c90cae 0x40c064c07101b6 0x37c06180ad033e 0x3472056c0d501b6))) (q (q (w 0x1c1b1848f0e96 0x195c16983db14ca 0x179c2e88622800f 0x153c6a9826b0522) (w 0x299405783d900c2 0x1aca030c07102b6 0x10d4030810918a6 0x1c492894708de)) (q (w 0x36c06f815b0292 0x346c038839501aa 0x4e2003c603015a 0x1c45218705132a) (w 0x18606a80db01be 0x14e4492887f128d 0x2640c980c90a62 0x180c05680df000e)))) (q (q (q (w 0x1cdc07140079a36 0x9343be87830d1e 0x1c1958ab3145a 0x37c301806105a6) (w 0x1c41ca80d501b6 0xdb40c18b22800f 0x18b46c185750ce6 0x113417387390e56)) (q (w 0x8a457c825518a6 0x7140bf8cf5185a 0x36c06f80070486 0x1e03883951a36) (w 0x13dc29d86d302d9 0x2f04563831b0be2 0xb4c1a886571a56 0xa7c67a4099864e))) (q (q (w 0x1c04c8061038a 0x17c06a8071072a 0x160098027000a 0x6429280c10a2d) (w 0x163d78027000a 0x1e47582591175 0xd5c5e588a50b91 0xcb428a8bc68027)) (q (w 0x1db407f816e804f 0x1c042968355130a 0x22ec443818503a6 0xbea02fc64f0166) (w 0xb441b08d11092a 0x1db4009845480c3 0xd5c5e586c31202 0x118461c4013865e)))))) (q (q (q (q (q (w 0x16040e7862901ca 0x1c480811717fa 0x1c619982d11ab6 0xb4403884dd0b01) (w 0x19a448a407187ae 0x319a04cc64f1572 0x225422d8351087e 0x184a056c65b11e2)) (q (w 0x2c1a057c7e707a6 0x56c4098b550caa 0x2a405384791316 0x1f9c306860f055e) (w 0x1bfc395870b0e02 0x2a609285dc814f 0x572060c641107d 0x2162061c1570076))) (q (q (w 0x11442740c9838e 0x40e24581e281c7 0xba2083c0030249 0x1d143168727066e) (w 0x91429482a10a42 0x57406180748213 0x45e53085430d52 0x4e61ab817911ed)) (q (w 0x1f7c3ec8ad10fa9 0x2a600180a88293 0x1f4a0a4c0050291 0x20820a7c7d104ce) (w 0x119a0a8c8510b16 0x145c0a44153935e 0xb4c294872882d3 0x99c41b416d85da)))) (q (q (q (w 0x5b401b416f904e 0x30ea0b6c0df05d6 0x5de08989810f02 0x23ac260806f005d) (w 0xb94131402f85a2 0x7440e9802f01a2 0x2d2c2aa8b4f059e 0x191425f87dd05a2)) (q (w 0xbe00281690866 0x1f741db8ccf15f5 0x14a431f85710c6a 0x66c32b8c370eda) (w 0x322c00384c100de 0xb445a587d703aa 0x872037c02f02d2 0xf820bcc5e90176))) (q (q (w 0x4241be8d81007e 0x5e42ef848108ea 0x5a400281d50176 0x5be31f816e8213) (w 0xbc0028109029d 0xbe56787d900de 0x5a40178d1b0865 0x89424682e880df)) (q (w 0x202451e815d0c62 0x7240e580df0bd2 0x177c240848c8213 0x53e2f4819b052e) (w 0x4240a7854111f1 0x2ec0b681cb0392 0x99c292884d01be 0x346c0378cd300ee))))) (q (q (q (q (w 0x5a4002802f0c82 0xe2c1938046805f 0x2bd41ab8bcb004e 0x5a401784330342) (w 0x2304421402f82aa 0x1be2108047905e 0x18fc34983b710c5 0x14ec25881b30ed2)) (q (w 0xc343f082b914d6 0x43c08285e90be2 0x2d2c6d3819b1022 0x2ec443d895b000e) (w 0x37c26a804705a2 0x25ca003c06f01c6 0x3ee06f85e101f6 0x41640e880f1049))) (q (q (w 0x2ec053843512ed 0x20d2053c0df0bd2 0x1f841338d531716 0x299a082c047020a) (w 0x18a432a8b53086a 0x9d422485df023a 0x29e06f80bb014e 0x1cdc35f80c70c09)) (q (w 0x3ec37386ef0d1e 0x117437640fb81be 0x259426684ed1a92 0x155406f82d5018e) (w 0x1cf429c875e8213 0x299434e86930df2 0x30c00b80fb0212 0x42606f815702ba)))) (q (q (q (w 0x18a45a984390d79 0x9d422485df023a 0x47626a810502f2 0x91422480a7127d) (w 0x29e06f816f02f2 0x37c01f861b1425 0x189425587a4829f 0x179c18682b90366)) (q (w 0x2e4c66f819b0682 0x5e43f08d530962 0x4d20b6c555008e 0x53c0b685f30156) (w 0x4740c980a7076e 0x135400381090322 0x1e03780e301be 0xaf4064801904d5))) (q (q (w 0xeea003c007014f 0xdec39b86c10846 0x355422440c98e0a 0x35dc35e410983e6) (w 0x10ec1dd87330ec2 0x29940638965099a 0x14e41f0411d81be 0x1a4c317873d0af6)) (q (w 0x88408e8a871b42 0x30c61e85e112e6 0x346c06f815702ba 0x19c1ca81f8823b) (w 0x4d605d85e90002 0x3260cd80c91a05 0x322084c5e90211 0x4d4084819b10f2)))))))) (q (q (q (q (q (w 0x37c08285e90176 0x38c08e81911a36 0x29c26a800700de 0x8b416980428177) (w 0x7242e98365072a 0x1792021c0df00ce 0x1c1447c8d030e6e 0x25ca064c0df1aae)) (q (w 0x41606f8c2d0bc2 0x17cc0f980ab0045 0x19cc2f4816e8047 0x714064865706c6) (w 0x10c01180bb020a 0x29c03780e31a36 0xb4c1a04043800e 0x10c0e58c8305da))) (q (q (w 0x29c03780e301be 0x11aa003c0070046 0xd5c4eb86c10c52 0x27240b882b28087) (w 0x574092806306ba 0x1be000800302ae 0x8d45f485f107c1 0x4942ee8631014f)) (q (w 0x463d806f032a 0x1c143a0869f0006 0x124c37f870b0dea 0x2bb4550857a8007) (w 0xb5434e806f807e 0x1b9c00188010c62 0xe24987050d32 0x1bc5328c7702b1)))) (q (q (q (w 0xbb431882d5039e 0xcb44e4819d05d2 0xe0018cc90e2a 0x1bd43828741014d) (w 0x1e9c431406f8dfe 0x14ec39f876a814f 0x19542bb845d131a 0xd6c33989c90c52)) (q (w 0x14ea055c5f304ea 0x17c43b284cd0966 0xddc02187050042 0x2f541ab802712b6) (w 0x861cb80df0156 0x1554249828f00dd 0x840558003029e 0x1c564801901be))) (q (q (w 0xe0028169005e 0x57400b803b01f5 0x1f5a010c0df02ae 0x1be3ed80c10056) (w 0x27343088439015d 0x200a055c2a90bd2 0x1f8433d85b307c6 0x1c143aa87d50156)) (q (w 0x26fc1cb8d870fb6 0x1c011806f01be 0x53c540869c8157 0x2ac0e585551a46) (w 0x37c1cb8d870e0a 0x554003802300de 0x140b4802f0006 0x1b8448b40038fca))))) (q (q (q (q (w 0x1e45885210a32 0x30c0ab86c9020d 0x40c2a18a61022e 0xdec2f788a90632) (w 0x774443864f000e 0xbe44385c08047 0x132037c5250291 0x15546158b4f00ea)) (q (w 0x1d66b482d11696 0x24403d84ab0119 0x20c43f887a10596 0x12c403a87dd0c8a) (w 0x6440cf87e102ea 0x1a9435683bd0386 0x1c0438387051176 0xbc42b680d10d32))) (q (q (w 0x35a41688b4b0a56 0x8c03ac7d5013a 0xc0c62d84e48047 0x1f740a183750aaa) (w 0x1f643e887cb0fa6 0xc03780750c8a 0x22a03ac52b000a 0x8c4207851b0f16)) (q (w 0x77401187d71342 0x193c294800503aa 0x14ac03780750006 0x8e292800304ae) (w 0x208a037c13b08cd 0x33c3f8407580a6 0x11741f0407b9062 0x17743a082f70afa)))) (q (q (q (w 0x2d2c141828d0002 0x2a40eb400185a2 0x1d0c17586e90d9e 0x35741f086310e7a) (w 0x1e4017845d007e 0x16e459881dd0002 0x1ea000c5e90c4e 0xbe3ed87d50056)) (q (w 0xfe1658687073d 0x1f6c01f8049105d 0x1ab446e81910696 0xc9427d85010a12) (w 0x2d2c43d81a90e02 0xbc44381dd05a2 0xfe00087e10fb2 0x1f545c586870fa5))) (q (w 0x84024c1910fb6 0x17cc45882771376 0x221c017803f00d2 0x43f087d903ba) (w 0x8601580a68003 0x16e40ea87d50fb2 0x8c00085e90c4e 0xfe0a480050006)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,170158299218239231923894561355536451969044),(1,83571205644313),(2,10201145397),(3,4612194978515755941932),(4,1013416031312281672),(5,139103321989303),(6,983093),(9,4612073363733161091096),(11,382835107062423557),(12,712789),(13,139103321989175),(14,553998285208625172),(15,37936842579973),(16,532378599608649527584268427285),(17,684600473231360025),(19,35737819324461),(20,8892344059559316553780),(21,123709488275657),(22,37782732234544006310494239),(23,72845713164124851431538718),(24,120960574595205),(25,70126110207819738898407560),(27,414377898519330841),(28,12953264180),(31,376367927270287957037456539673),(32,8412152194057900466201),(33,272377941655803012768088834092),(34,1013426472713093184),(35,1139520663330553920),(36,1085420291586785313),(37,100609676443681),(38,2535437389880744603344391999913988),(39,126457260597391),(40,67705675718117653263867952),(41,8855477597408379461672),(42,70126183936238790938525736),(44,309515538814257543411032080430),(45,2535578529855228572827930880999454),(47,2535553766521303069549551493120020),(48,37782031181704163055829013),(50,106115154362527),(52,1393936787195815820106985452574941691154513940),(53,1139534415212847257),(55,8855477612803018793119),(56,309516142871262407264416669720),(57,1835095),(58,594281042219177069967852355624),(59,117659959001142),(60,2535581006037759986442620721414164),(61,72846082621488204633079838),(62,84122438541352),(63,905329638645112967),(64,110510717607976),(65,138552692973628),(66,10603716663),(67,1085491218744877216),(68,84121834528808),(71,84122371432488),(73,110511187370024),(74,14429659268),(75,35737282273297),(76,563005482315669545),(77,118210453299254),(78,4612122900030527283225),(79,309516142465384498046771232799),(80,14430052454),(82,7933054824773782511656),(86,37783064393044667759296556),(88,1080991469421314214),(89,67073900716079),(90,5132024102819174781986969403130057),(91,68010010412647419955290152),(92,4612100384781706362926),(94,20605326099520194075824021842015199272),(95,563002735818448949),(98,722987208043732522256977526788),(101,2535578530157792087139863077527574),(102,720663361554112654),(103,1085491218744877215),(107,1824004580007124998),(113,954831297166606400),(114,309513120224451282288920018948),(115,68726389334047),(116,84122639949876),(117,8301994206005082398760),(118,563012083210969143),(119,846760851511083048),(120,8301994200505510928424),(121,117661972430864),(122,16617074100696583481937785751116873732),(123,968330548894687273),(124,77379554053181517744054305),(126,954845044417790005),(127,563005483926495240),(134,17044108115976),(136,495452589698260999),(140,1787959290716413956),(141,106113677393950),(143,2069055869756940962659333069717544),(144,132506654728232),(145,1148624504962020587629576353270351408063037464),(148,824242854582886440),(150,118209782341785),(156,252559415198856353473469186088),(158,4612118410175063695391),(159,4612149937022662271020),(160,14905532228587726839871),(162,118209782013992),(163,68722631188488),(164,83569729519669),(168,69823288393999795127500840),(169,72544072604082329953550519),(176,1071983720276615208),(181,9445746381770938777753),(185,1085498367583903945),(187,3209981195944777162772),(190,37781736006772437532532756),(194,170161456256458345575906595051218632245268),(195,140754468741339),(196,563006032876855349),(197,68726255165485),(198,14429708441),(210,1783494176009527342),(211,20771134706411903997629874393642631184),(214,227806962269857431056342564888),(219,9445818456958840610975),(221,123703380148278),(224,7932608915082211418165),(234,116558433525781),(236,508966136890007593),(237,95118829191208),(238,68723033874452),(240,90718635196456),(242,623994323798630742484820467752),(243,42540184500305185039403686236934930564),(244,1026938922808934430),(245,14428848158),(248,67707668218673696745103400),(251,105014568083509),(253,158475065629483205501621837831),(254,2089298657723290842374773225496597),(259,7858875984734096629801),(261,127005338427432),(263,127005875298344),(264,8523427204579470811176),(265,1044962119425335471),(266,1835039),(267,1044926384022028328),(268,8301994200505913647144),(269,4612118411826008956981),(283,1044931881714614312),(284,8560081975006121230376),(285,9445818456958840610969),(286,1044931881714384936),(287,1044931881580167208),(292,1360485669730347099899032106072221965416079364),(299,563003284097769497),(301,382849953690755077),(304,68727664771117),(306,9445746381770133381279),(307,106115153920072),(308,41785670074399),(312,30831187361287559513964575),(313,309503447969474755998441988100),(319,309519165702428367590812663852),(322,454910295165779973),(323,959354691829022760),(324,20771459311630735788407439703673217049),(330,7416460387133629464615),(333,309514328486327739447064731673),(339,126458199507046),(341,2029380561430840123417),(342,62126769299473),(344,140752588611617),(351,7933059324529280753704),(353,8892267502764704342056),(354,1787959290313760772),(355,4132570628148563394604),(357,132504104607784),(358,132503030603816),(364,549493036313665555),(365,3210026235790281318447),(366,1294423),(375,103365100077108),(377,1967616586453945731687391428812817),(396,563017031214809165),(398,860291444891828382),(401,67077792981023),(412,7121262956101197283358),(413,8892371075659052679208),(415,139100905914420),(417,1819489987679658030),(419,508954591547760647),(420,138551150108725),(431,20771479574232694348629004531435683884),(434,46733271146501),(441,4612118413475276505148),(444,105015642783903),(445,19345137664825822487609374),(451,563017030409134125),(456,122407539449927765715992580),(457,959354691828908166),(467,127005875159080),(469,563017027993190445),(471,527410819413735861554096963614),(474,1842018978516606982),(476,802210535703367721661031981077),(482,1031445275242733716),(483,1085491218207727668),(486,4612194980716322824244),(487,70126110207823587592184006),(494,302091223272010553594334265388),(495,563006032876896311),(499,105561505374261),(500,563009331411722260),(505,69823399006939383589814312),(513,138552692973661),(523,563012081667268663),(526,8560194582591139160104),(531,454900949316952085),(532,224306412503116),(534,247613700187344257582085865478),(539,255031667983396377978766172164),(544,37783064393052364340650006),(547,140752589529248),(552,68726255534125),(554,3099219650765100589062),(557,68723839303727),(566,1842040971433844782),(585,35738087759892),(587,7858875980883054469161),(600,132506789158952),(609,7858875987482875699241),(616,10268180532),(619,68724644716614),(630,53882311630898),(648,4612194984565687361601),(649,2535541388028047405901083754987552),(651,1015895),(652,4612194986215491715130),(653,4612176957519572533273),(655,212951378718396210411173224454),(663,14429904920),(703,62129655259183),(705,2287643987311497232388),(706,143617669242685874627529613333),(709,1040457421293019176),(712,128108608659496),(714,132506789404712),(715,128108608430120),(716,117661972889672),(718,2398355982997856133142),(721,8892375584755567099944),(723,1044962120432017448),(730,2535578529552997117917126090424328),(737,563003834994483255),(740,25995041347460474903707669),(741,252566972018359216770139103300),(745,238718270792998917),(747,36876369830154420143587344),(748,2535556246633323030260554492166148),(750,238718269719232517),(766,7858875980883390013481),(768,212951378829076674853833261080),(771,563006032876912693),(773,72846340961486832418758792),(778,1744497695367796120408100035559442),(779,1744948),(784,77380587593335931865243849),(787,68727060938860),(801,562985690569449504),(803,1876020),(813,4612190477665109000252),(814,4612194980714175127593),(819,896271856888782856),(826,1040449723704746024),(828,968380033428299924),(842,1787951593732325385),(843,3800308532600386084889),(844,213858904293420),(846,222652312633348),(849,1071984270166909129),(856,68723839295520),(857,27381039135),(862,29017392893580632616321044),(863,14942277077601376845828),(876,3350811),(885,3252517),(889,3800475183379724541977),(891,3252519),(894,88859811125191751070040070),(895,216057927548972),(896,217707194990636),(897,10847144930335655264275),(898,222105241501740),(899,224854020571180),(903,8301994206003068969000),(907,37782363340203724858834988),(910,216060075294796),(914,68726389481519),(919,486444288650321940),(922,689131016531509288),(927,3252551),(931,14647120165776485146642),(932,217709342736460),(937,118781573913544846685339688),(939,2535578529251208416403032958664724),(942,3318109),(946,3318111),(950,34088551882759),(952,8892371098750474723463),(954,959377234770149510),(955,138542827675701),(959,8892362091551219982469),(967,7932608915081540313119),(969,309512818251381413798393987076),(970,47832447229983),(973,27808430162463454560198676),(977,1035946123473510441),(985,117661972742198),(989,594281345077177175467853406214),(994,2515268884362967553689804870402126),(998,60476830769177),(999,563012082606972981),(1033,3320765255823988736044),(1035,3542180233402932363294),(1056,60477502054422),(1060,60754167814914396110782494),(1082,563012081533165641),(1083,562985691240456217),(1088,563000535318700052),(1091,68723436593172),(1094,34088551882774),(1095,35738154696735),(1097,84122639843380),(1098,8389361724),(1099,87421443301508),(1100,118211393167510),(1102,1013397337601654920),(1103,37782732347149391365619756),(1105,869283249036984350),(1107,30829748429675369062522886),(1108,67077793251375),(1110,118210252169369),(1111,1040449724912951449),(1112,8389509182),(1115,212942311368808125136680042500),(1116,37783101092859337825787910),(1117,30240126828564),(1119,35737819283488),(1121,1139534415010627648),(1125,1044947826982305928),(1129,7822144650911939199040),(1134,37782474043190564507598878),(1136,72846562326919316090921136),(1137,68727060938853),(1139,100615582834820),(1141,32989040254996),(1143,117108257235078),(1144,8389492796),(1146,35737819299878),(1147,35737819324454),(1151,35737349390367),(1152,32989040255012),(1153,30226466255621554296102916),(1156,34088551882790),(1157,463926291520200745),(1158,968380033428299912),(1160,436871705521192977),(1161,562985691508899871),(1163,8389492828),(1164,4612235519709502054408),(1168,8855464076159572877366),(1172,563017031214440493),(1175,454914145604223049),(1176,2039860),(1181,218254266122244),(1184,968358592548855860),(1191,277332120254906584634660798468),(1193,68727664648261),(1194,2072628),(1197,382836208453320729),(1199,968361891083739188),(1201,8523296573793340145704),(1204,125352715100269),(1206,4612140932572992053300),(1208,382843355278901268),(1212,30239120154649),(1214,4612140935321771122740),(1216,30240126844950),(1218,47832446869511),(1223,1761303),(1225,563000534983155732),(1228,1294433),(1231,33854018585804027250196524),(1233,563017031214342189),(1241,237710482584212542393103343636),(1243,14647097623035779424273),(1249,4095641104608263618604),(1251,14832083004),(1259,67077591801911),(1260,563012082606833700),(1261,138549069316183),(1263,87971199107205),(1266,508946894630821896),(1271,109408319979558),(1289,56631627399206),(1291,8892371098750474584199),(1292,9445746381770133438623),(1298,32946549349750620708782124),(1299,7382458423),(1304,4612194980714644938793),(1312,382843355748802580),(1315,1837530776884428881),(1317,1270064574955216919),(1318,30239925461017),(1322,68727060865084),(1325,9445818460806795624557),(1326,4575067281746565644332),(1328,26575904844),(1333,6107602964),(1334,15089819488501457166344),(1337,1002760449472315026431040233493),(1339,34088551653395),(1342,1736791),(1344,29139474259987),(1357,3691388975),(1361,3726625152843020312601),(1364,3136288800739671924761),(1366,982941922646356913473246666773),(1367,279253416822431769),(1371,68727060865116),(1372,8187682863),(1373,7583948848),(1377,33853465129440271045066768),(1381,118210788843673),(1384,15503909065),(1385,1744996),(1392,14429905055),(1394,968330549096013865),(1396,68726255427661),(1403,27179884620),(1404,59380540940324),(1406,55531578957860),(1408,436900295508213808),(1410,59380540940356),(1412,1837521980522930254),(1417,6107603012),(1421,8892371093253386739848),(1429,70126110207819738898301060),(1430,100066162122806),(1432,68727060881470),(1435,131957436063918),(1436,5302198340),(1442,4612194980714175078420),(1445,56628540227631),(1450,1787946096174227460),(1451,454914145603756037),(1452,563017030878896181),(1462,14429905049),(1465,7416311780993062330500),(1469,122105234316143551899140102),(1479,35737819299862),(1484,1153054010859290825),(1496,30240126787609),(1509,35737819324438),(1515,8892375602350102446216),(1516,30240126918697),(1518,454896551404675113),(1519,131957436039345),(1530,309521884936805635531355602950),(1537,14462751817976295047214),(1542,9445746381771072995481),(1547,1085491218744877209),(1555,35737282355232),(1562,2271751207637107473949635981131780),(1563,33539064520742),(1568,10846928735012546469897),(1572,563017029335531597),(1577,1842001386330562566),(1578,62127776063527),(1579,77379554481075716663017502),(1585,60477300727830),(1587,391854952915779628),(1590,117662039179350),(1591,1071983720276877513),(1599,56628540252207),(1609,7584186447),(1619,37782658352987170354176022),(1623,391847256133115929),(1625,963883583378350217),(1629,328779816906178577),(1638,118210788794515),(1641,117661972824128),(1643,855784545655709849),(1649,240188478282967622498522669102),(1655,283760315320401964),(1662,563012082741026871),(1670,88255311515560969450618884),(1672,68723436593188),(1674,30226244885681618611650564),(1676,563005484866117705),(1682,68725584339004),(1687,127008022667399),(1692,8389492827),(1708,1753300),(1710,56631426015279),(1715,302088200883787143912926838834),(1716,68723168157741),(1718,382828509992763397),(1723,1567320846489067599),(1726,1745020),(1727,1015892),(1737,32989308706842),(1742,1783494178157273166),(1745,382836208453361669),(1750,37480242588286357860892692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfc3f0802f0fb1 0x140a4800101be 0x207a000c0230006 0x20bc16e896300ca) (w 0x2440f402f908e 0xce4043403f905e 0x105c65740658012 0x1f7c02987d0810f)) (q (w 0x4043802f0fa6 0xbe30180050006 0x229c01e804902b5 0x35a41b083671302) (w 0x1f4a01eccaf0226 0x1f6c01f87e100ca 0xbc3f0803d0093 0x40118003000a))) (q (q (w 0xd842ee8248805f 0x44c3798c7f1ad2 0xf632782d1195e 0x136c31885dd0189) (w 0x314c38380791aba 0x1d2421488b90dd6 0x189c18c81110b72 0x2cc429685e91346)) (q (w 0x14e01e85330c9e 0x1964a985c51609 0xf601e80530091 0xba024c03f1085) (w 0xc0028001007a 0xfac2d340018046 0x210c42c88250b2e 0x1d442e402f90ca)))) (q (q (q (w 0x14e01587d8807b 0x1f4c30180a10079 0x140008bb10faa 0x1d616588e0807b) (w 0x21e411802b1041 0x1f4c045c0090fa1 0x1401e8bb1005e 0x9a2017c0010046)) (q (w 0x17a459883191346 0x2ec401f403d8c9e 0x20cc0158830811b 0x75a048c0870012) (w 0xe941e889711426 0x5c6208bd7083e 0x37c25384b100ae 0x1c0437586f7021a))) (q (q (w 0x37c0ee80e7110e 0x1f6c0468bb10122 0x14017803d0fc2 0x14dc00080230006) (w 0x29cc0a040018002 0x193c1e287dd0c0e 0x2254478843f09f6 0x13b200bc0d3065e)) (q (w 0x1f741b98555084e 0xcbc1e284d3074a 0x2fa017c0d309f6 0x23600180010046) (w 0x37c053c0530fad 0x1f6c00287d5011a 0x116c07a40a98046 0xfa452082ed0ac2))))) (q (q (q (q (w 0x2ae197836503ba 0x23405580a70fa9 0xc00080a9000a 0x1f52000c0230fb6) (w 0x2aea011c00500a6 0x72c3ab87170552 0x77424982ed08b6 0xcbc06f88810a12)) (q (w 0x54a046c7d700a7 0x2ab40d240a787d6 0x1740a3837a8153 0x14240e5842d11ba) (w 0x264c17682e91a4a 0x2ae06f888703ba 0x143e8800907cd 0x1e43ef40af8006))) (q (q (w 0x50c27083d107d6 0x1af414b8aba8177 0x193c2f480690632 0x1fe2034c88703ba) (w 0x180c05d87f7014e 0x209c03788288177 0x1f3c03480bb0fd6 0x14f405580af0c06)) (q (w 0x1f5c06f808d1ab2 0x1400180010046 0x13411082aa80d3 0x2cc037c95b009b) (w 0x37c0ee80691b46 0x4011864f0fae 0xee439740698006 0x2adc39889d915fa)))) (q (q (q (w 0x214434c81cb0b72 0x29c4d1813d0646 0x21c301803d10a6 0x356429e864f0122) (w 0x15f201ecbb1011a 0x1e4c38b845d0be2 0x2c6c41c80e7086e 0x43402b806700ba)) (q (w 0x129c06f888703ba 0x22e5d887e10116 0x19c02e85090d7d 0xc8c086870502fa) (w 0x774443808b0123 0x3564034803d01be 0x193c0008005011a 0x14ea01ec0230006))) (q (q (w 0x22c43b28a6b0bda 0x1af2034c37b0e0a 0xa5c2f78abb0632 0x774327804900d2) (w 0x2f640374069910e 0x1be06f81dd1b46 0x1bc024809100d1 0x37c02981dd110e)) (q (w 0x14f4011803d107e 0xc3278001000a 0xf612b87da8047 0x2a042da86950349) (w 0x1f740e58099092e 0xf432287db1222 0x1e46b34049910e 0x55c1f082d5018e)))))) (q (q (q (q (q (w 0x29842a1873f1276 0x19c02e83190a42 0xdec0a385ef1152 0x2d1444381dd000e) (w 0x1f6c003c64f0a52 0x16a024c03d0092 0x62c68887050722 0x14e42d81cb0132)) (q (w 0x344438285c515ed 0x1760e58099040e 0x1f72033cae10fee 0x17441340698316) (w 0x1f6c034805d80ce 0x36c01e864500a6 0x9fa01ec04901aa 0x193c4d18a310cba))) (q (q (w 0x1f6a024c85918da 0x268c024864500ba 0x2f7201ec64f007a 0xb442e98ca704e6) (w 0xa6c04e80a88093 0x2f6402688ba80a7 0x13616885d31ad2 0x134029802110b1)) (q (w 0xf46b48bd90092 0x146c3974021842a 0x289201ec0df0396 0x14a44858af90a42) (w 0x2640c58d1100b6 0x77414440498396 0x1243eb80df0a0a 0x754003404984ae)))) (q (q (q (w 0x843ed82570092 0x8c00180050002 0x126037884e800f 0x2743808aad0099) (w 0x1265ec8d690092 0x179c4e18c6f10c9 0x13455488b0809b 0x240a026c5010a12)) (q (w 0x16fc0e484b30a72 0xdc26584cf0512 0x221c431804d122e 0x213c06f803d03ba) (w 0x1c295802110b2 0x400280210092 0x143ea80030046 0x14b42e2889e800f))) (q (q (w 0x62c1038d1100b6 0x860e585fd0132 0x19144138009106d 0x8e0ee87568013) (w 0x8c00b8533005d 0x22545ac845b087e 0x193c0108009065e 0x2b4a004c0190a7a)) (q (w 0x2600480178986 0x2f646b483610b09 0x14dc0048caf02ee 0x400387d514fa) (w 0x1c03980050006 0x9c02140018f5e 0x2f5c50b87748007 0xfd2002c4b10102))))) (q (q (q (q (w 0xe9c47381330efe 0x11a43ed885f000f 0x40b0858b0cea 0x24c5ef823c8013) (w 0x303418e816a8043 0x8e0c682cb0d0e 0x22c43a985391805 0x8c0c487d2805f)) (q (w 0x1f9201bc0010242 0x179c513403d8c7e 0x1db40f687bb0b0e 0x1261ab802711ee) (w 0x182a026c6870475 0x1faa029c5950126 0x181c1ae805b831a 0x17600086750312))) (q (q (w 0x19e00086750fa1 0x1a6033898f1795 0x1a1c011834902d5 0x8e00086750596) (w 0x1fb41b4898f1119 0x8c40e8001031a 0x1be00086750cb2 0x1e6416806b1039)) (q (w 0x1f4a040c0231079 0x1bc000808100d6 0x1f7c3ec87e100d2 0xd740f440698fb6) (w 0x4197860714aa 0x20633a800080df 0x22e3ec80670fbd 0x2b4404580bd0fa9)))) (q (q (q (w 0x1f6403487df00de 0x2234008811880df 0x29541b48095034a 0x40c687dd0f96) (w 0x46033864f0166 0x2dc66686670089 0x59c0b1805700fa 0x1ff41b4888d0202)) (q (w 0x6f4425886f031a 0x4403c87d300d6 0x2040008ad100de 0x1f6c3ef80690fb2) (w 0x20ec01b881c8023 0x193c059802e806f 0x20ac3fd83691ad2 0x17401b8023031a))) (q (q (w 0x4004803d0cb2 0x1f7c3ec80110ab2 0x83c66b87f28013 0x181c411834b06ba) (w 0x8e42e80010312 0xbe2c8804900cd 0x36407080e506bd 0x5f429885390eda)) (q (w 0x1f2c3eb887506d2 0x35a4059818d0faa 0x1f44000814b0c9e 0xbc3e940378102) (w 0x4400486030fb2 0xf603587e4805f 0x8443228037005e 0x43ec80090022))))))) (q (q (q (q (q (q (w 0xc12004c7db0fbe 0x62c0564011841e 0x181c1a58011104e 0x276a008c009065e) (w 0x1f6c008882d0432 0x4600486410002 0xb3407981990719 0x1fc419d835d0522)) (q (w 0xe9c473812f0112 0x135400888550f66 0x4600480010032 0x85c01883e7138d) (w 0x3ac473883d0112 0x1f6c320820f074e 0x2072017c5950002 0x43ed802f009a))) (q (q (w 0x20ac075883a805f 0xbe00087db005e 0x83c1d381290b45 0x21543d98cd30b2a) (w 0x6426a8011005e 0x58a008c0090002 0x40d88005024e 0x47c3bb82da800b)) (q (w 0x19041ab818910de 0x143f6402f8012 0x43b88c1711de 0x261426d86fc800b) (w 0x1bd463380ff09ae 0x193c05982d10dfe 0x20bc02f80611ad2 0x400c814b106e)))) (q (q (q (w 0xc600880091ad2 0xc201bc04d0001 0xdc41e8537000a 0x190400887db005e) (w 0x145a002c7e10012 0xc6004802f8312 0x99460681f7046d 0x14dc16586870fe2)) (q (w 0x21542ca803119a6 0x6426a8011000a 0x1600480010fb6 0x24841ae82190fed) (w 0xcbc47886070b72 0x4630180010fb6 0x8643d682ad0ff9 0x1904008882d01e2))) (q (q (w 0x1542008c0010fb6 0x31543fe846f0362 0x21bc08f853711ee 0x1a2c00883570312) (w 0x1904301864b06fe 0x400487db001a 0x3ac10c87ec801b 0x225c1d740118002)) (q (w 0x1fac0de80318e1e 0x460008011103a 0x46008817b05b9 0x2dcc42440378fb6) (w 0x6c401887d28093 0x1f2c00680010fb6 0x2400680370f2a 0x2426a8d59000a))))) (q (q (q (q (w 0x8f2006c645000b 0x2c42348cb30426 0x164410781610b16 0xde14380008063) (w 0x58423480070001 0x1c0108030800f 0x544107816108d2 0x16442ac80010f66)) (q (w 0x14006802f000f 0x2426a87db0032 0x305c0f280488043 0x22411f402f8126) (w 0x1a1c1328a1903ce 0x7c68a40318596 0x246407989e5068e 0x13540008057011e))) (q (q (w 0x2232024c0190c9e 0x1240af81010ce2 0x21540c280ed01a6 0x1d4c37a87030062) (w 0xbc41f8d690166 0x334c32785370fe2 0x8446180e311a6 0x15642c8800d000e)) (q (w 0x1f6c00c84d5000a 0x163ef80090002 0x1e09b83f302c9 0x23bc003852b00b5) (w 0x1400087d91a5e 0x149400240078ada 0x1e003800d8ada 0x35f2010c2710009)))) (q (q (q (w 0x1c1ab856d0c0e 0xbe03f8392800f 0x1f2a003c0070fa5 0x1429587d9057e) (w 0x4003800d0ada 0xbe0d7802e800f 0x20ca006c00d0fb1 0x15b400285250046)) (q (w 0x2cc00e885a8047 0x147c24981390c7e 0x9c292876d03e2 0x166466983570a56) (w 0x1429e80230fca 0x2c0200ec0070ada 0x6b40e182390522 0x14940f6884d0c02))) (q (q (w 0x334c010835711ea 0x52c00e80930b2e 0x1c2b680050002 0x2b44052401d85a2) (w 0x15b40028007003a 0xb2c59b86a2803b 0xd410b823f0416 0x232c1e7841d1656)) (q (w 0x844049859707d6 0x400e800d014a 0x76003856d000a 0x3405288af0fa1) (w 0x15b40028007003a 0x115417d40078002 0xb4417480010296 0x1c409f400d9202)))))) (q (q (q (q (q (w 0x52c40e882f003b 0x149400280bf0002 0x8043bb800c8043 0x1dc41e83571212) (w 0x12fc0038021054e 0x743f7400d8c82 0x44000814b0a6e 0x6f43878037112e)) (q (w 0xdfc29280050fb6 0xda002c001001a 0x14943ed870f112e 0x3400289db035e) (w 0x1f4a002c6410002 0x3629284bf0436 0x24c006802f05b9 0x166be8001000a))) (q (q (w 0x14943ed821905b9 0x35643ec8001000a 0x52c00987d0800b 0x1426a87d30002) (w 0x23aa008cd7d001b 0x1f5c2e481ad19c6 0x52c5a580030be2 0xb4405283fb0002)) (q (w 0x1f7c002835709aa 0x1f4400380110a56 0x188421840138fa6 0x1f8433d84b1030e) (w 0xa441668050803b 0x8643384b10472 0x70c01088990039 0x179c3f287d70c2a)))) (q (q (q (w 0xfec04980430382 0x9c00880010296 0x4c00482d11696 0x23dc0f6810109aa) (w 0x145e5811502f6 0x18ac2ba89d6803b 0x7c00a84cd080e 0x7e1a182e50d3a)) (q (w 0x223c1c481991869 0xd5c3b6802706ca 0x1f52010cbcb022a 0x1db447b8021003e) (w 0x40a5861506ae 0xb445a58bcb022a 0x8600284d50012 0xc0c0801f111d))) (q (q (w 0x1f5c30a80210bd2 0x40a58115003a 0x2d2c47b8bcb0022 0x1354009800905a2) (w 0xe00283570eda 0x19540d68d771b59 0x1a743ae84b505b2 0x48c2aa828516f6)) (q (w 0x1db400187d70b92 0x52c16883571696 0x4c00480110002 0x1f4c3e8800509aa) (w 0xa544844003801a 0x24c00283690f1e 0x24343e5400d8002 0x3400280010126))))) (q (q (q (q (w 0x4600387df001b 0x4405282bf1331 0x460008003000a 0x1426a800d0011) (w 0x401e87da801b 0x3842674013800a 0x4643a3850912a6 0x2fd419581a5005a)) (q (w 0x14c42b881150c6a 0x242417d876d0a72 0x2d2c26a83691162 0x146b4864f05a2) (w 0x9406680fc803b 0xafc098889d009e 0x1f2c3ed8acb0cf2 0x44518005000e))) (q (q (w 0x240068013003a 0xc008800509aa 0x40028b6d0fa2 0x165b680008007) (w 0x138c08080851119 0x2b2a003c001031a 0x1c3e8400987e2 0x1f82002c7d9000a)) (q (w 0x1cc0024007809a 0xc2fe8ad2801b 0x1c3e940119afa 0x5c0008011001a) (w 0x643eb80031afa 0xe30b8001800a 0x24c2002c0010c8d 0xe43d740078002)))) (q (q (q (w 0x1ac41ee400d8002 0x1342008c64f184e 0x17a415940138002 0x1c44536820500c6) (w 0x2bdc58486f71276 0x289c61b852914c2 0x954282850314ba 0x1c4415940178002)) (q (w 0xbcc1da80d7148e 0x5c2a385290f36 0x29dc54d8255021e 0x22fc290859d0716) (w 0xbba00bc1a106ae 0x407440198002 0x7e0008334803b 0xcfa010c00112a9))) (q (q (w 0x402040238002 0x9e0008940804b 0x25b2016c00112bd 0x44be402f8002) (w 0xa600080288063 0x343201ac00119dd 0x405c40378002 0xf600088928073)) (q (w 0xf1a020c0010799 0x40fd40438002 0x13600081e08093 0x76a025c0010095) (w 0x4077404f8002 0x25c23686b28003 0xcc416340518a12 0x15e32d88b10652)))))))) (q (q (q (q (q (q (w 0xd5c42083ab1385 0x10c3e9405b8c9e 0x1ff400d87ec80bb 0x18627d8c5680bf) (w 0x7d40f78539129d 0x25e46b68c6314ee 0x1f92031c10b06d2 0x140440b401b8036)) (q (w 0x2e3a01cc0390a12 0xca46c986d91496 0x19e409842905ae 0x1982023c0471095) (w 0x14c42a6851909f6 0x1a61ab864f1162 0xf2005c00b0fc9 0x12c40b2803307da))) (q (q (w 0xc3eb40338126 0x1ae00287dc807b 0x1eba037c0210fc9 0xca038c999031a) (w 0x1442eb4033800a 0x193c47f838b1226 0x110416b805a80a3 0xbc0288181171e)) (q (w 0x193c68c838715d2 0x2ba446e405186ae 0x1c43ed405b9a32 0x9400b87d080e3) (w 0xf403887db000a 0x12449d40178fa6 0x2ba4130803514c2 0x1265ab864f112a)))) (q (q (q (w 0x984024803514ed 0x93a024c64f112a 0x9c00c8321009e 0x76000800f003a) (w 0x7419280230105 0x5143d788ad025a 0xca4289401d897e 0x1bc2828643112a)) (q (w 0x7461385210a52 0x14a43cd401d8096 0x6420180d30a8e 0xe2c0278021064a) (w 0x50c183834b06f2 0x12fc00e80251332 0x1400b804b007a 0x5e3ec87d30fb6))) (q (q (w 0x5a007c04d001d 0x1414024400d801a 0x141bf87e50fba 0xf400680170042) (w 0x661338b2c801b 0x14ac3fb8ab70ff9 0x12fc2018019000a 0x1fdc01887fc8033)) (q (w 0x8400c852b000a 0x5c01e800d0136 0x18c45748058801b 0x14c429c8aaf05ae) (w 0xda40858c6304f6 0x343ed401792f2 0x1c8c2e1801e801b 0x13cc58982c50ab6))))) (q (q (q (q (w 0x98401a88dd0b06 0x193c44a8b570cc2 0x18a00ccae9002e 0x1f6200ec3690d2e) (w 0x1f42006c525001a 0x1f6a00fc3fb04ce 0x2d45cc400d801a 0x190433d84a70962)) (q (w 0x4ac0074021800a 0x24c01983ed00aa 0xac25382c30962 0x18cc62489b2801f) (w 0xe3447a82ff029a 0x3429e8a9b04f6 0x193c4eb846106ae 0x9606e8b548047))) (q (q (w 0xb40b389df0e69 0x3a013c1b10262 0x1443ea400f80a6 0x9c3e5806b0fae) (w 0x34178800f001a 0x3c5b687d0801f 0x204a007c06f0006 0x14c402b802780ca)) (q (w 0x23fc4588ab908c2 0x193c1c386b106ba 0x3c3ec402d80d6 0xec45b400f8fc2) (w 0x8ac11388f5002a 0x110414981ef0302 0xd5c57280570022 0x1ac037864f070e)))) (q (q (q (w 0x15c2b687a28023 0x22b409683090696 0x1f440258137184e 0x1f64007806f0022) (w 0xbec032809e801f 0xe1c01681810882 0x4603583570c9e 0x3e009800f0f5d)) (q (w 0x4e25384b100e9 0x1f92007c00f0f5d 0x7f42ec40158042 0x13ac2aa80dd0b86) (w 0x19c02b86bd0966 0x3429e802315d2 0xeac458801108c2 0x3c0358a770c9e))) (q (q (w 0xbd44f7402186ae 0x13cc080863509c2 0x1943ea80670196 0x4423085550e4a) (w 0xd5c32783ab1162 0x843eb802b00d6 0x1102008c00d001e 0x1bc0358011131e)) (q (w 0x7ac0ca802c8023 0x46007801100de 0x56006801d0029 0x17c00ec0cf0fa5) (w 0x440078045002a 0x214a00ac00d0056 0x179c009817301ee 0x1ec41883690f9a)))))) (q (q (q (q (q (w 0x245a009c00d0056 0x1a1c03082cb14b6 0x12c43e9800d0a7a 0x62010c00d094e) (w 0x14f43f6868700c2 0x5c010800d094e 0x7400640138026 0x4400780150026)) (q (w 0x1f14497401380d6 0x18c431985390a62 0x56006853d149a 0x35fc00a805d00bd) (w 0x3c006853d008e 0x56009806b0022 0xb5c2288027133d 0x14e4298827b0c62))) (q (q (w 0x1ac3e68979149a 0x6dc3eb40178c9e 0x5c3e587d30d0e 0x340078011002a) (w 0x20bc02187ee8033 0xd9c59c8038803b 0x14f400e805b075a 0x1ac0078017001a)) (q (w 0x4400980150032 0x440dd800c8027 0x155401b40158026 0x1f4a00bc25b0b96) (w 0x4c00f40198022 0x94086401d8032 0x124403687cb1976 0x1c743758751002e)))) (q (q (q (w 0x34640178b391b3a 0x10c00e803f075a 0x4c008800d0a7a 0x1ac007801515d2) (w 0x1f4200bc03d0032 0x2b0c4db811b0052 0x34645518b390e92 0x5c00f803f075a)) (q (w 0xf400a8ae90032 0x1ac007800d0a7a 0x1f843ec80130022 0x13540018d58801f) (w 0x282007c00f0023 0xe2a009c00f19fa 0x5600688950562 0x4e03780130fb1))) (q (q (w 0x209c4908511010d 0x140078603001a 0x252009c06f0026 0x12ba000c3250002) (w 0x28c3fb886b0012 0x1a40ec81a70b72 0x64407c8551088e 0xcc400082a9071a)) (q (w 0x22c400a85ef0652 0x3c301853d19fa 0x1a2c002800d06ae 0xdfc00786030cb2) (w 0x1ebc009806f0fb2 0x14bc3ec40018fa2 0x34e2000c0070002 0x1dcc43b853b12d2))))) (q (q (w 0x17bc2f683df08da 0x14f41ab8cfd1162 0x1bc000800f001a 0x1f5a000c7d1000a) (w 0x2adc649857f0e2e 0x1ac4494806b0b72 0x4025800f0006 0x1f4c000c06f0c9e)) (q (w 0xe3e8800d0036 0x34001800b0fa5 0x238c03540018002 0xe000800f0bd2) (w 0x28401e80410fa9 0x4001806b001e 0x110fb2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4018,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,Z1831,(R (R Z2858 u117 117) u127 127)⟩,⟨Z177,(R Z1154 u151 151),Z2025,Z3307⟩,⟨Z512,Z1384,Z2335,Z3521⟩,⟨(R u47 Z731 47),Z1609,Z2630,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R Z1870 u108 108),Z2906⟩,⟨(R Z352 u69 69),Z1194,Z2050,Z3327⟩,⟨Z533,(R u85 Z1487 85),(R u63 (R u47 Z2385 47) 63),Z3598⟩,⟨Z796,(R Z1657 u92 92),Z2686,Z3907⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1044 21),(R u37 Z1914 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u1 Z415 1),Z1219,Z2122,Z3418⟩,⟨Z556,Z1537,(R u47 Z2439 47),Z3649⟩,⟨(R Z824 u78 78),Z1749,Z2768,Z3931⟩⟩,⟨⟨⟨Z151,Z4131,Z151,Z151⟩,(R u21 Z1085 21),(R u47 (R u37 Z1972 37) 47),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z479,Z1294,(R (R (R Z2218 u105 105) u108 108) u111 111),Z3472⟩,⟨(R Z613 u108 108),(R u63 Z1566 63),Z2560,Z3745⟩,⟨Z923,(R Z1787 u33 33),(R Z2802 u117 117),(R (R Z3957 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2869⟩,⟨Z181,(R u85 Z1167 85),Z2030,(R Z3311 u127 127)⟩,⟨Z517,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2346,Z3545⟩,⟨Z762,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2643 u113 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2923 57)⟩,⟨Z373,Z1200,Z2055,Z3353⟩,⟨Z541,Z1504,(R u63 (R u47 Z2390 47) 63),Z3604⟩,⟨(R Z800 u14 14),Z1724,Z2690,Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4111,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z429 u137 137),Z1225,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3425⟩,⟨Z560,(R Z1551 u78 78),(R (R Z2482 u108 108) u111 111),Z3665⟩,⟨Z897,Z1754,(R Z2775 u53 53),Z3938⟩⟩,⟨⟨⟨Z156,Z4139,Z156,Z156⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z488,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3489⟩,⟨(R (R Z617 u92 92) u108 108),(R u63 Z1572 63),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3752⟩,⟨Z929,Z1797,(R u63 Z2811 63),Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,Z972,Z1850,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z186,Z1182,Z2035,Z3318⟩,⟨Z521,(R u21 Z1452 21),(R Z2354 u14 14),Z3550⟩,⟨Z777,Z1634,Z2677,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2927 57)⟩,⟨(R Z377 u136 136),Z1204,(R u57 Z2067 57),Z3376⟩,⟨Z545,Z1515,(R u63 (R u47 Z2398 47) 63),Z3632⟩,⟨Z810,Z1728,Z2695,Z3919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨(R (R Z455 u89 89) u105 105),(R u57 Z1239 57),(R u122 Z2160 122),Z3441⟩,⟨Z570,(R u63 Z1557 63),(R (R Z2486 u108 108) u111 111),Z3690⟩,⟨Z901,Z1765,Z2790,(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z4152,Z161,Z161⟩,(R u21 Z1130 21),Z2016,(R u63 (R u47 Z3231 47) 63)⟩,⟨Z500,Z1341,(R u37 Z2285 37),Z3496⟩,⟨Z657,Z1582,Z2607,Z3756⟩,⟨Z942,Z1808,(R u63 Z2823 63),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4046,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z985 u81 81),(R Z1866 u108 108),Z2896⟩,⟨(R Z326 u5 5),Z1190,Z2045,Z3323⟩,⟨Z529,(R u21 Z1461 21),Z2366,Z3557⟩,⟨Z785,(R Z1653 u92 92),Z2681,Z3897⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,Z1038,(R u37 Z1908 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z406,Z1215,(R u57 Z2080 57),Z3412⟩,⟨Z550,(R Z1525 u14 14),(R u63 (R u47 Z2402 47) 63),Z3641⟩,⟨Z820,(R Z1734 u33 33),Z2764,Z3925⟩⟩,⟨⟨⟨Z146,Z4124,Z146,Z146⟩,(R u21 Z1081 21),(R u47 (R u37 Z1960 37) 47),Z3158⟩,⟨Z469,(R u57 Z1251 57),Z2185,Z3449⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1561,Z2541,Z3701⟩,⟨(R Z908 u17 17),Z1774,Z2795,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨Z173,(R u21 Z1141 21),Z2021,Z3303⟩,⟨(R Z507 u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3505⟩,⟨(R (R Z668 u69 69) u78 78),Z1591,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3773⟩,⟨Z946,(R Z1817 u97 97),Z2839,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4019,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z957 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2859⟩,⟨Z178,(R u85 Z1156 85),Z2026,Z3308⟩,⟨Z513,(R (R Z1388 u89 89) u92 92),Z2340,Z3522⟩,⟨(R u47 Z734 47),Z1614,Z2639,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,(R u37 Z1873 37),Z2909⟩,⟨Z353,Z1195,Z2051,Z3328⟩,⟨Z534,(R (R Z1496 u89 89) u125 125),(R u47 Z2387 47),Z3601⟩,⟨Z797,(R Z1658 u92 92),Z2687,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R Z1931 u166 166),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u1 Z417 1),Z1221,Z2124,Z3420⟩,⟨Z557,Z1539,(R u47 Z2444 47),Z3651⟩,⟨Z883,Z1751,Z2769,Z3932⟩⟩,⟨⟨⟨Z152,Z4133,Z152,Z152⟩,(R u85 Z1106 85),(R u47 (R u37 Z1973 37) 47),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z480 u14 14),Z1296,(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),Z3473⟩,⟨(R (R Z614 u92 92) u108 108),(R u63 Z1569 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3746⟩,⟨Z924,(R Z1788 u33 33),(R Z2803 u117 117),(R (R Z3958 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2875⟩,⟨Z182,(R u85 Z1168 85),Z2031,(R Z3312 u127 127)⟩,⟨Z518,(R (R Z1393 u89 89) u123 123),(R Z2351 u14 14),Z3546⟩,⟨Z764,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4061,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨(R Z374 u136 136),Z1201,Z2056,Z3357⟩,⟨Z542,Z1507,(R u63 (R u47 Z2392 47) 63),Z3608⟩,⟨(R Z801 u14 14),Z1725,Z2691,Z3914⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z1936 101),Z3052⟩,⟨(R u65 Z434 65),Z1226,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3427⟩,⟨Z565,Z1553,(R (R Z2483 u108 108) u111 111),Z3666⟩,⟨Z898,Z1756,(R Z2776 u53 53),(R (R Z3940 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,Z4141,Z158,Z158⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R Z3208 u125 125)⟩,⟨Z489,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u47 (R u37 Z2278 37) 47),Z3491⟩,⟨Z618,(R u63 Z1573 63),(R Z2590 u113 113),Z3753⟩,⟨(R Z934 u81 81),Z1799,Z2812,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,Z1851,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z187,Z1187,Z2036,Z3319⟩,⟨Z522,(R u21 Z1455 21),(R Z2355 u14 14),Z3551⟩,⟨Z782,Z1635,Z2678,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4069,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,Z1905,(R u57 Z2928 57)⟩,⟨Z400,Z1205,(R u57 Z2070 57),Z3384⟩,⟨Z546,Z1518,(R u63 (R u47 Z2399 47) 63),Z3635⟩,⟨Z811,Z1729,Z2698,Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),Z1957,(R u57 Z3112 57)⟩,⟨Z459,(R u57 Z1242 57),(R (R Z2165 u105 105) u108 108),Z3443⟩,⟨Z576,Z1558,(R Z2487 u108 108),Z3691⟩,⟨Z903,Z1770,Z2791,(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,Z4163,Z163,Z163⟩,(R u21 Z1131 21),Z2017,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z501,Z1352,(R u47 (R u37 Z2287 37) 47),Z3498⟩,⟨Z660,Z1584,Z2610,Z3757⟩,⟨Z943,Z1811,(R u63 Z2824 63),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4048,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z988 u81 81),Z1867,Z2897⟩,⟨Z331,Z1191,Z2046,Z3324⟩,⟨Z530,(R Z1470 u157 157),Z2367,Z3559⟩,⟨Z787,(R Z1654 u92 92),Z2682,Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1039 u92 92),(R u37 Z1910 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u1 Z408 1),Z1216,(R u57 Z2083 57),Z3413⟩,⟨Z551,Z1527,(R u47 Z2404 47),Z3642⟩,⟨Z821,(R Z1735 u33 33),Z2765,Z3928⟩⟩,⟨⟨⟨Z148,Z4125,Z148,Z148⟩,(R u21 Z1082 21),(R u37 Z1961 37),Z3166⟩,⟨Z473,(R u57 Z1254 57),(R u47 Z2188 47),Z3469⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u63 Z1562 63),Z2547,Z3703⟩,⟨Z920,Z1775,Z2796,(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨Z174,(R u21 Z1142 21),Z2022,Z3304⟩,⟨(R Z508 u78 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3506⟩,⟨Z724,Z1596,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3774⟩,⟨Z953,Z1818,Z2851,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4022,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z959 u17 17),(R (R Z1840 u44 44) u164 164),Z2862⟩,⟨Z179,(R u85 Z1159 85),Z2028,Z3309⟩,⟨Z515,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2341,Z3524⟩,⟨(R u47 Z743 47),Z1620,(R (R Z2641 u113 113) u123 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R u37 Z1875 37),Z2910⟩,⟨Z370,Z1197,Z2052,Z3351⟩,⟨Z538,Z1500,(R u63 (R u47 Z2388 47) 63),Z3602⟩,⟨(R Z798 u14 14),Z1712,Z2688,Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4106,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u1 Z420 1),Z1222,Z2126,Z3422⟩,⟨Z558,Z1541,Z2450,Z3661⟩,⟨Z894,Z1752,Z2770,Z3933⟩⟩,⟨⟨⟨Z154,Z4134,Z154,Z154⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z481 u14 14),Z1305,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3475⟩,⟨(R (R Z615 u92 92) u108 108),Z1570,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3747⟩,⟨Z925,(R Z1791 u33 33),(R Z2804 u117 117),(R (R Z3959 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1845,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z183,(R u85 Z1170 85),Z2033,(R Z3315 u127 127)⟩,⟨Z519,Z1447,(R Z2352 u14 14),Z3547⟩,⟨(R Z772 u111 111),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2646 u113 113) u123 123),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨(R Z375 u136 136),Z1202,Z2057,Z3359⟩,⟨Z543,Z1511,(R u63 (R u47 Z2394 47) 63),Z3610⟩,⟨Z808,Z1726,Z2692,Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨(R u65 Z437 65),Z1227,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3428⟩,⟨Z566,Z1554,(R (R Z2484 u108 108) u111 111),Z3668⟩,⟨Z899,(R Z1760 u97 97),(R Z2777 u53 53),(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,Z4144,Z159,Z159⟩,Z1128,(R Z2009 u111 111),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z495,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3493⟩,⟨(R (R Z640 u5 5) u14 14),Z1574,Z2594,Z3754⟩,⟨Z936,Z1800,(R u63 Z2814 63),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,Z1854,Z2888⟩,⟨Z190,Z1188,Z2042,Z3321⟩,⟨Z524,(R u21 Z1456 21),Z2356,Z3553⟩,⟨Z783,Z1640,Z2679,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1036 u92 92),(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z402,Z1206,(R u57 Z2074 57),Z3385⟩,⟨Z547,(R Z1521 u14 14),(R u47 Z2400 47),Z3637⟩,⟨Z812,Z1730,Z2699,Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),Z1958,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z462,(R u57 Z1245 57),Z2170,Z3445⟩,⟨(R (R Z587 u44 44) u140 140),Z1559,(R u57 Z2490 57),Z3694⟩,⟨(R Z904 u17 17),Z1771,Z2792,(R (R Z3949 u14 14) u78 78)⟩⟩,⟨⟨Z164,(R u21 Z1133 21),Z2019,Z3301⟩,⟨Z505,Z1355,(R u47 (R u37 Z2290 37) 47),Z3500⟩,⟨(R (R Z665 u69 69) u78 78),Z1585,Z2613,Z3765⟩,⟨Z944,(R Z1813 u97 97),(R Z2829 u53 53),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R Z1868 u108 108),Z2901⟩,⟨Z334,Z1192,Z2048,Z3325⟩,⟨Z531,(R u85 Z1475 85),Z2369,Z3560⟩,⟨Z794,(R Z1655 u92 92),Z2683,Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4077,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1040 u92 92),(R u37 Z1911 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u1 Z411 1),Z1217,(R Z2086 u33 33),Z3415⟩,⟨Z554,Z1530,Z2435,Z3644⟩,⟨Z822,(R Z1736 u33 33),Z2766,Z3929⟩⟩,⟨⟨⟨Z149,Z4126,Z149,Z149⟩,(R u21 Z1083 21),(R u47 (R u37 Z1969 37) 47),Z3168⟩,⟨Z474,(R Z1256 u17 17),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3470⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u63 Z1563 63),Z2548,Z3706⟩,⟨Z921,Z1782,Z2797,(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨Z175,(R u21 Z1143 21),Z2023,Z3305⟩,⟨(R Z510 u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3517⟩,⟨Z725,(R Z1605 u127 127),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3810⟩,⟨Z954,Z1822,(R (R Z2853 u117 117) u127 127),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4024,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z962 u17 17),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2863⟩,⟨Z180,(R u85 Z1166 85),Z2029,Z3310⟩,⟨Z516,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2343,Z3525⟩,⟨Z751,(R (R Z1627 u28 28) u160 160),(R (R Z2642 u113 113) u123 123),Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1879 37),Z2911⟩,⟨Z372,Z1199,Z2054,Z3352⟩,⟨Z539,Z1501,(R u47 Z2389 47),Z3603⟩,⟨(R Z799 u14 14),Z1723,Z2689,Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4107,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u1 Z421 1),Z1223,Z2135,Z3424⟩,⟨Z559,Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨Z896,Z1753,Z2771,Z3936⟩⟩,⟨⟨⟨Z155,Z4137,Z155,Z155⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z484 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3488⟩,⟨(R (R Z616 u92 92) u108 108),(R u63 Z1571 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3749⟩,⟨Z928,Z1796,Z2806,Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4035,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z971,Z1847,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z184,(R u85 Z1171 85),Z2034,Z3317⟩,⟨Z520,(R u21 Z1449 21),(R Z2353 u14 14),Z3548⟩,⟨(R Z775 u111 111),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2676,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨(R Z376 u136 136),Z1203,Z2060,Z3372⟩,⟨Z544,Z1513,(R u47 Z2395 47),Z3613⟩,⟨Z809,Z1727,Z2693,(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1939 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z443 65),Z1228,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3430⟩,⟨Z567,Z1556,(R Z2485 u111 111),Z3670⟩,⟨Z900,(R Z1763 u97 97),(R Z2778 u53 53),(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,Z4146,Z160,Z160⟩,Z1129,Z2011,(R u63 (R u47 Z3227 47) 63)⟩,⟨Z499,(R (R Z1335 u89 89) u92 92),(R u37 Z2284 37),Z3495⟩,⟨(R (R Z642 u5 5) u14 14),Z1580,Z2606,Z3755⟩,⟨Z941,Z1801,(R u63 Z2815 63),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z983 u81 81),(R Z1865 u108 108),Z2894⟩,⟨(R (R Z272 u5 5) u14 14),Z1189,Z2043,Z3322⟩,⟨Z528,(R u21 Z1458 21),Z2358,Z3555⟩,⟨Z784,Z1646,Z2680,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4071,Z87,Z87⟩,(R Z1037 u92 92),(R u37 Z1907 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z404,Z1213,(R u57 Z2076 57),Z3386⟩,⟨Z548,(R Z1524 u14 14),(R u63 (R u47 Z2401 47) 63),Z3639⟩,⟨Z813,Z1732,Z2753,Z3924⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z463,(R u57 Z1248 57),(R u47 Z2183 47),Z3446⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u63 Z1560 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3697⟩,⟨(R Z906 u17 17),Z1773,Z2793,(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨Z172,(R u21 Z1140 21),Z2020,Z3302⟩,⟨(R Z506 u78 78),Z1358,(R u47 (R u37 Z2291 37) 47),Z3501⟩,⟨(R (R Z666 u69 69) u78 78),Z1587,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3769⟩,⟨Z945,(R Z1814 u97 97),Z2838,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,(R Z1869 u108 108),Z2903⟩,⟨(R Z347 u69 69),Z1193,Z2049,Z3326⟩,⟨Z532,(R u85 Z1481 85),(R u47 Z2383 47),Z3561⟩,⟨Z795,Z1656,Z2685,Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1041 u92 92),(R u37 Z1913 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u1 Z414 1),Z1218,Z2117,Z3417⟩,⟨Z555,Z1533,(R u47 Z2437 47),Z3645⟩,⟨Z823,(R Z1737 u33 33),Z2767,Z3930⟩⟩,⟨⟨⟨Z150,Z4129,Z150,Z150⟩,(R u21 Z1084 21),(R u37 Z1970 37),Z3178⟩,⟨Z475,Z1288,(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),Z3471⟩,⟨(R Z612 u92 92),Z1565,Z2551,Z3742⟩,⟨Z922,Z1785,(R Z2801 u117 117),(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨Z176,(R u21 Z1144 21),Z2024,Z3306⟩,⟨(R Z511 u78 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,Z3519⟩,⟨Z727,Z1606,Z2627,Z3811⟩,⟨Z955,Z1825,(R (R Z2856 u117 117) u127 127),Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
