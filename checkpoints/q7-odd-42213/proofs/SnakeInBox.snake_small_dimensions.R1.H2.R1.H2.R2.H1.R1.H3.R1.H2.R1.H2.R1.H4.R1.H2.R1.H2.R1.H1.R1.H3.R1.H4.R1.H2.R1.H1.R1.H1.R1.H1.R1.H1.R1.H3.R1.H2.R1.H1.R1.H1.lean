import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2637238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871887822876) (lf 57349) (lf 57349)) (lf 106113677910169) (lf 1153027620231151776) (lf 679987)) (node (node (lf 9887797121270329483268) (lf 136354743648356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92919873962120) (lf 16040714439) (lf 9445872513899808129212)) (node (lf 810733704834072708) (lf 3959857203) (lf 1810525) (lf 3162411)) (node (lf 102815008776339) (lf 68723839311925) (lf 9445746396616225063072) (lf 3342691))) (node (node (node (lf 9463472261) (lf 123155906297886) (lf 9463472261) (lf 9463472261)) (lf 29140078370853) (lf 56630687883271) (lf 1728691)) (node (lf 927837191354310790) (lf 3020201997) (lf 114912791199888) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 1387137825643986964) (lf 139103322218653) (lf 3408183)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1099008066820014244) (lf 3506547))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 810742502202318980) (lf 647245) (lf 141303956283609)) (node (lf 10403094675) (lf 3288719375) (lf 52232641372183) (lf 3490067)) (node (lf 118209782210711) (lf 11437260579116744491030) (lf 6375989279) (lf 3162443)) (node (lf 7010483411371519295630) (lf 4362592303) (lf 9076870067985174806694) (lf 3539325))) (node (node (node (lf 2751537157) (lf 126456722931776) (lf 2751537157) (lf 2751537157)) (lf 127004935774343) (lf 15906480325) (lf 2072701)) (node (lf 1677893637) (lf 1450033) (lf 123709622509721) (lf 3326235)) (node (lf 119307817394313) (lf 94905178124558541550665754) (lf 12986944728738600452128) (lf 3539287)) (node (lf 18143888220177) (lf 860289795624386718) (lf 1639378441399271468) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 1613893) (lf 2007267)) (node (node (lf 95118293082253) (lf 2031736) (lf 95118293082253) (lf 95118293082253)) (lf 483373) (lf 16040714383) (lf 210014909087806)) (node (lf 30238247673875) (lf 12282405043) (lf 8389402717) (lf 3309867)) (node (lf 981886983952629915) (lf 68723570810925) (lf 1876069) (lf 3178861))) (node (node (node (lf 10000375941) (lf 136350046027806) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 127008023044231) (lf 16712114357)) (node (lf 97317584773257) (lf 11879686309) (lf 679955) (lf 3293443)) (node (lf 118207768879251) (lf 846776247694688404) (lf 1826911) (lf 3440955)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 7449927719) (lf 3408249))) (node (node (node (lf 11208351879) (lf 1474612) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 1794255) (lf 136905708437720)) (node (lf 14161207443) (lf 7449600047) (lf 1540282755446259734) (lf 3277079)) (node (lf 7896026205551422750854) (lf 105015642742935) (lf 123710025162959) (lf 3342667)) (node (lf 8191210140627843072142) (lf 4228309039) (lf 991335) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 125358687682646) (lf 84122371432583) (lf 84122371432583)) (lf 127005875298439) (lf 15906480269) (lf 1711436586065559612)) (node (lf 3556941829) (lf 11215841098488869093392) (lf 123159866687640) (lf 3359007)) (node (lf 972861642219094152) (lf 12819325107) (lf 141302345490649) (lf 3178845)) (node (lf 53328528777233) (lf 1441187619047702560) (lf 130307430383788) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 6778626117) (lf 2023651)) (node (lf 918828892453707908) (lf 1532077) (lf 6510223437) (lf 141304224751809)) (node (lf 30238247673863) (lf 12282388627) (lf 8389369933) (lf 3309873)) (node (lf 33537319477275) (lf 106115557187765) (lf 59930162274341) (lf 3342701))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 4765294601) (lf 16712130791)) (node (lf 7674638256168252850316) (lf 11611185293) (lf 14430134419) (lf 3416479)) (node (lf 100615582834823) (lf 9002857884217955877012) (lf 6510338135) (lf 3408193)) (node (lf 86441664369572614550798358) (lf 7084401006900703232156) (lf 131407143526567) (lf 3539321))) (node (node (node (lf 13356032135) (lf 125356540198966) (lf 13356032135) (lf 13356032135)) (lf 56628540203047) (lf 7315529805) (lf 1024123)) (node (lf 1220629) (lf 11879702671) (lf 122609976533143) (lf 3424537)) (node (lf 1261021641035644936) (lf 1107989974220161174) (lf 122609976598687) (lf 3424597)) (node (lf 18144022470673) (lf 106115691405471) (lf 8120999977) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 5436465167) (lf 141304224768221)) (node (lf 99516339626131) (lf 106114751766697) (lf 6376087635) (lf 3178789)) (node (lf 10404368998033204142098) (lf 16845856923) (lf 123709890961569) (lf 3408225)) (node (lf 53330676293657) (lf 106115691323553) (lf 7449927727) (lf 100065759117336)))) (node (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 1630279) (lf 2056403)) (node (lf 96217938911367) (lf 3288703013) (lf 12396644407632502292496) (lf 141304157438144)) (node (lf 47832446984211) (lf 33538661834773) (lf 123709890977949) (lf 3424565)) (node (lf 85837127663780156267462668) (lf 139100906021045) (lf 1099008066820260004) (lf 3342703))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (lf 99517413499013) (lf 5436383241) (lf 16577781943)) (node (lf 1812127763) (lf 8707709976289488437388) (lf 186922480205844) (lf 3383707)) (node (lf 118208171532435) (lf 1396149973036711974) (lf 6376087639) (lf 3547567)) (node (lf 105014166282391) (lf 4362592315) (lf 1108016365720846502) (lf 3391869))) (node (node (node (lf 1677795335) (lf 138550679928886) (lf 1677795335) (lf 1677795335)) (lf 96218610196615) (lf 7315628109) (lf 1007675)) (node (lf 3556941843) (lf 16040452263) (lf 9076770979996205891734) (lf 3195163)) (node (lf 119307817394327) (lf 4228358203) (lf 53332690051105) (lf 3359063)) (node (lf 53328528793625) (lf 105015911309471) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 756683911430455428) (lf 136354475212896) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318121808009) (lf 14027448519) (lf 141304224653501)) (node (lf 99516339626117) (lf 797232803100295312) (lf 14832853147) (lf 3211559)) (node (lf 87421711769747) (lf 68723839311931) (lf 8302034753247350751392) (lf 3539297)) (node (lf 88521357631633) (lf 141300197728433) (lf 16040706222) (lf 125354526933016))))) (node (node (node (node (node (lf 141838207991812) (lf 92369446043676) (lf 141838207991812) (lf 141838207991812)) (lf 123705863954585) (lf 9445602264933595480224) (lf 1666398938913718322)) (node (node (lf 9887797121271134814221) (lf 138553766936676) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 96768366002312) (lf 13893165199) (lf 9335178535360133824700)) (node (lf 810733705035423876) (lf 3557187603) (lf 6510321755) (lf 3195179)) (node (lf 120409073868947) (lf 35738221912093) (lf 1859683) (lf 3457381))) (node (node (node (lf 10000343173) (lf 125354929586206) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 12027736550504854511622) (lf 9224480056518695862450)) (node (lf 26940249612297) (lf 7315234853) (lf 1728595) (lf 3227907)) (node (lf 84023517546408279781031942) (lf 11363464594523139899412) (lf 139103053652125) (lf 3424567)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1892455) (lf 3539315))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 1026919682631073957) (lf 181425459019852) (lf 1153058410315284696)) (node (lf 12013707411) (lf 7449485359) (lf 1540282755446358086) (lf 3178773)) (node (lf 118209782145159) (lf 105015642841255) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 8191075032088930599054) (lf 4362592287) (lf 8121016421) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 1572928) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360903) (lf 13758931085) (lf 68726792364093)) (node (lf 3556974613) (lf 35737416622121) (lf 136903762043033) (lf 3440925)) (node (lf 720660063086346376) (lf 12819341499) (lf 1585320401457250336) (lf 3391835)) (node (lf 35736342732825) (lf 1581121) (lf 139104127590605) (lf 1179664)))) (node (node (node (node (lf 9798992004) (lf 117658213859356) (lf 9798992004) (lf 9798992004)) (lf 88521223381137) (lf 630853) (lf 2007251)) (node (node (lf 95118293049477) (lf 2064508) (lf 95118293049477) (lf 95118293049477)) (lf 483375) (lf 1712209) (lf 210014908956734)) (node (lf 47830433718291) (lf 12550840499) (lf 6510321693) (lf 3326251)) (node (lf 981886983818403986) (lf 68723570810909) (lf 7315693667) (lf 3195245))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (lf 10773348923201055662084) (lf 126458200178887) (lf 16980549861)) (node (lf 6493974569610265067656) (lf 12685025453) (lf 6107619411) (lf 3326211)) (node (lf 87421443301511) (lf 1098981675319574692) (lf 53332690034775) (lf 3277117)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 6912794663) (lf 3424633))) (node (node (node (lf 13355835527) (lf 138550545711156) (lf 13355835527) (lf 13355835527)) (lf 30239724216359) (lf 14631420108) (lf 140754200477912)) (node (lf 12013756563) (lf 7449468943) (lf 119311441748167) (lf 3326231)) (node (lf 1253401) (lf 135802505322663) (lf 123710025162911) (lf 3178833)) (node (lf 8191210140077751713934) (lf 4228309023) (lf 8121016361) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 819750800968704134) (lf 1695823) (lf 14020088513050138345532)) (node (lf 83417800140907063963435012) (lf 106114751783081) (lf 136354476007576) (lf 3440927)) (node (lf 972865490711134344) (lf 12819325083) (lf 123710025179297) (lf 3211615)) (node (lf 53330676293661) (lf 1441187619047604256) (lf 138554371571884) (lf 86871619387416)))) (node (node (node (node (lf 2483101701) (lf 1277980) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 125907840311429) (lf 2023635)) (node (lf 87420906365063) (lf 1532079) (lf 5436448785) (lf 141304224555201)) (node (lf 47830433718279) (lf 12550824083) (lf 8389369885) (lf 3326257)) (node (lf 33537051025429) (lf 106115557187741) (lf 13134568224772871192612) (lf 3211631))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 663623) (lf 16712130775)) (node (lf 7674638256168252850312) (lf 15906218149) (lf 119861130453138) (lf 3449251)) (node (lf 118207768879239) (lf 1098981675319459988) (lf 53332690001951) (lf 3440961)) (node (lf 86441664369572614550798350) (lf 9298023808194401632412) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 126456051843126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540137479) (lf 6241755205) (lf 8389615707)) (node (lf 29138736029715) (lf 16040468655) (lf 9076798002144061571270) (lf 3490073)) (node (lf 1261025489527685128) (lf 1107986125593821334) (lf 1008928926708973774) (lf 3473749)) (node (lf 35736342749213) (lf 106115691372719) (lf 827433) (lf 86871082516496))) (node (node (node (lf 92919001325701) (lf 125359358771296) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 6375989319) (lf 141304224768189)) (node (lf 86321931657349) (lf 97318390276241) (lf 6376087579) (lf 3227941)) (node (lf 10404369013426501156891) (lf 9224227824150620029082) (lf 141302345441489) (lf 3440993)) (node (lf 53330676293649) (lf 141300197744817) (lf 7449731119) (lf 105563317338136)))) (node (node (node (node (lf 4630683653) (lf 100066161770526) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 5839118407) (lf 2056371)) (node (lf 113810124955783) (lf 4094042157) (lf 123709085573265) (lf 141303889002688)) (node (lf 47830836371463) (lf 11363464594523139899412) (lf 139103053766813) (lf 3506485)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 1062975421309026468) (lf 3482023))) (node (node (node (lf 1543626759) (lf 138549740404776) (lf 1543626759) (lf 1543626759)) (lf 125906229502117) (lf 565257) (lf 16577650871)) (node (lf 5570224147) (lf 1433647) (lf 1531274456344330260) (lf 3178765)) (node (lf 118209782145171) (lf 1396149973036711958) (lf 6376087583) (lf 3342663)) (node (lf 122608365609119) (lf 35738356211759) (lf 1071983720075411622) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 117660629778496) (lf 13745036271621) (lf 13745036271621)) (lf 127005338443943) (lf 7315496973) (lf 16980599003)) (node (lf 29139004497941) (lf 12819226767) (lf 9076798002144061472918) (lf 3244315)) (node (lf 119307280507017) (lf 8254890043) (lf 1585320401457348688) (lf 3408215)) (node (lf 35736342749201) (lf 105015642808479) (lf 68726792429645) (lf 117657408552976))) (node (node (node (lf 756688309476966532) (lf 138553498501216) (lf 756688309476966532) (lf 756688309476966532)) (lf 792726454291169416) (lf 14966989007) (lf 9445872513900345131228)) (node (lf 702645114753925252) (lf 864788446912544912) (lf 14967070875) (lf 3309863)) (node (lf 102815008792731) (lf 68723570860085) (lf 9445746397716005191840) (lf 3195235)) (node (lf 106113677910173) (lf 141300197728417) (lf 1007715) (lf 126454038577176))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 1153027620231053472) (lf 2023669)) (node (node (lf 86321394720901) (lf 1884262) (lf 86321394720901) (lf 86321394720901)) (lf 96768365985928) (lf 16040845519) (lf 9445872510601273245884)) (node (lf 1237015) (lf 3959873587) (lf 8389369947) (lf 3244331)) (node (lf 837756402579759250) (lf 68723839311917) (lf 194620404039779) (lf 3211625))) (node (node (node (lf 11074084997) (lf 126454441230366) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 127008023109831) (lf 16980582645)) (node (lf 44533509398537) (lf 7315365933) (lf 712787) (lf 3252619)) (node (lf 87421443301523) (lf 1387141674136010772) (lf 1135030266232520908) (lf 3506487)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 6913024039) (lf 3252619))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 1026915284316102788) (lf 1695949) (lf 140754200477940)) (node (lf 14161191059) (lf 4228243495) (lf 1540282755446358038) (lf 3227925)) (node (lf 6715326495144419672198) (lf 105015642841239) (lf 123710025195735) (lf 3244363)) (node (lf 8191210140627843104918) (lf 4228341815) (lf 843877) (lf 3383707))) (node (node (node (lf 1677860873) (lf 138551351017536) (lf 1677860873) (lf 1677860873)) (lf 127005875364007) (lf 15906611405) (lf 1711436586065690716)) (node (lf 29139004465157) (lf 35737416605737) (lf 136904298930329) (lf 3490077)) (node (lf 7969714099905612644488) (lf 12685107355) (lf 1585320401323032608) (lf 3440987)) (node (lf 53328528777241) (lf 35738356260897) (lf 139104127590573) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 827461) (lf 2007219)) (node (node (lf 918828891648401540) (lf 138555109113976) (lf 918828891648401540) (lf 918828891648401540)) (lf 163831125229612) (lf 6510223439) (lf 210014103650366)) (node (lf 30238650343447) (lf 12148170899) (lf 68725987057741) (lf 3178801)) (node (lf 981886983952621714) (lf 95509714830349899919622172) (lf 6778806309) (lf 3244397))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 117661570228358) (lf 16980549813)) (node (lf 7674566190327676371080) (lf 15906250925) (lf 5839151123) (lf 3350935)) (node (lf 100615985504407) (lf 1098981675319574676) (lf 6510338139) (lf 3350935)) (node (lf 1302559) (lf 139100905971869) (lf 61029808136231) (lf 3449251))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (lf 30239321546759) (lf 5436448837) (lf 140754200461528)) (node (lf 14161240211) (lf 11879702695) (lf 122610110881991) (lf 3375385)) (node (lf 18143619768329) (lf 855784546461073558) (lf 123710025097375) (lf 3375445)) (node (lf 1318945) (lf 4228243487) (lf 843817) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 1753174) (lf 92919001325703) (lf 92919001325703)) (lf 1035923583082487942) (lf 6376005711) (lf 1711436585126035516)) (node (lf 86321931657363) (lf 97318524493969) (lf 6376104027) (lf 3522847)) (node (lf 972865490711117960) (lf 16845889723) (lf 141302345490593) (lf 3318163)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 1957999) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 15302492357) (lf 2023603)) (node (lf 96217938927759) (lf 12483674284) (lf 53331750395921) (lf 141303956119745)) (node (lf 47832447000599) (lf 837769598330101906) (lf 105181121531399715726917660) (lf 3375413)) (node (lf 51129237069845) (lf 139101174472891) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 581641) (lf 16712130743)) (node (lf 7674638256168252833928) (lf 12684992653) (lf 186923151409220) (lf 3514795)) (node (lf 118209782161559) (lf 1499191) (lf 6510338127) (lf 3506497)) (node (lf 86441664369572614550765582) (lf 1564735) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 1122313) (lf 1490998) (lf 1122313) (lf 1122313)) (lf 10847144907794660253702) (lf 7315497029) (lf 8389615675)) (node (lf 1677893651) (lf 12819226791) (lf 8191327264458147414166) (lf 3522841)) (node (lf 1261025489527668744) (lf 1107989974220062870) (lf 1004422578034032798) (lf 3490133)) (node (lf 53328528793629) (lf 106115691372703) (lf 991273) (lf 92368640737296))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 10920688686960707141640) (lf 7449731143) (lf 139105067180253)) (node (lf 99516339658901) (lf 106114751766673) (lf 8255135771) (lf 3309861)) (node (lf 10404369013426366930962) (lf 1548349) (lf 141302345441441) (lf 3490145)) (node (lf 87046200935750735069642768) (lf 141300197744801) (lf 1648378493358686254) (lf 117657945423896)))) (node (node (node (node (lf 4630814725) (lf 105563719991326) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624773784) (lf 6912925767) (lf 1859795)) (node (lf 113811198828687) (lf 7315267629) (lf 123709085556881) (lf 3162371)) (node (lf 47832447049751) (lf 1387141674136125476) (lf 139103322218701) (lf 3522869)) (node (lf 103914654638235) (lf 106115557138605) (lf 1099004218327990436) (lf 3359091))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 125905692565637) (lf 663561) (lf 2039929)) (node (lf 82814444134824463330082835) (lf 3288719399) (lf 186923151294484) (lf 3244301)) (node (lf 100615985488007) (lf 1396146124410372118) (lf 6376054863) (lf 3408201)) (node (lf 87421577519247) (lf 35738356211743) (lf 1108012517094375590) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 123158187999296) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 14027432133) (lf 16980598971)) (node (lf 1946361877) (lf 16040583343) (lf 9076798001593970114710) (lf 3277083)) (node (lf 119307817394325) (lf 4228341787) (lf 12986944728738600452128) (lf 3424599)) (node (lf 53328528793617) (lf 864796144299327662) (lf 68726792429613) (lf 123154966773776))) (node (node (node (lf 756688309946753158) (lf 126459138850916) (lf 756688309946753158) (lf 756688309946753158)) (lf 96768366002340) (lf 16040730831) (lf 9445872513900345131196)) (node (lf 810733705035423890) (lf 1466419) (lf 14698569883) (lf 3408169)) (node (lf 120407194837147) (lf 35738221977645) (lf 9445746397716005126304) (lf 3228003)) (node (lf 123705863954589) (lf 869299194305052832) (lf 1007699) (lf 1245208))))) (node (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 1153027620096835744) (lf 2056437)) (node (node (lf 95117487743109) (lf 136354877866086) (lf 95117487743109) (lf 95117487743109)) (lf 385069) (lf 14966972559) (lf 210014909087838)) (node (lf 17044108140563) (lf 3691405331) (lf 6510321741) (lf 3260715)) (node (lf 981871590655615122) (lf 68723839311901) (lf 15504023779) (lf 3228009))) (node (node (node (lf 13221568645) (lf 1294366) (lf 13221568645) (lf 13221568645)) (lf 55528894341157) (lf 118211393151111) (lf 16712114405)) (node (lf 97316510998665) (lf 7315234829) (lf 745555) (lf 3260675)) (node (lf 100615582834835) (lf 99517816152213) (lf 1008927827197264028) (lf 3522871)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 7449927751) (lf 3375481))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 1026919682631049348) (lf 1794253) (lf 1153058410315284696)) (node (lf 10403111059) (lf 7449468967) (lf 1540278906820018198) (lf 3211543)) (node (lf 7895918115861830975622) (lf 100617327796375) (lf 123710025195679) (lf 3293515)) (node (lf 8191210140627843104910) (lf 4228341791) (lf 6913040425) (lf 3408255))) (node (node (node (lf 2751668233) (lf 123159664394326) (lf 2751668233) (lf 2751668233)) (lf 127005338427527) (lf 14832738445) (lf 1711436586065690684)) (node (lf 3557007381) (lf 35737416572945) (lf 136354476007638) (lf 3522845)) (node (lf 972865490711134356) (lf 16845873339) (lf 123710025212065) (lf 3490139)) (node (lf 35736342732817) (lf 1441187619047702576) (lf 139104127393965) (lf 138548129792016)))) (node (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 565253) (lf 2056439)) (node (lf 918828892453732493) (lf 1433773) (lf 53331750412305) (lf 141304224751841)) (node (lf 47830836387863) (lf 12550856883) (lf 68725987057693) (lf 3244337)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 59930162520101) (lf 3309933))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 126457663250566) (lf 16443547829)) (node (lf 7674638247921714299016) (lf 12684992677) (lf 14698602707) (lf 3375365)) (node (lf 118208171548823) (lf 1098977826827436180) (lf 53332690034719) (lf 3375425)) (node (lf 34636831121435) (lf 139100905906333) (lf 131407143526599) (lf 3506553))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 6241787981) (lf 2056315)) (node (lf 7748434236364146507923) (lf 12819243183) (lf 119311441649815) (lf 3408153)) (node (lf 1261025489527685140) (lf 1107989974220161190) (lf 122610245099679) (lf 3391829)) (node (lf 18144022470681) (lf 106115691405495) (lf 991333) (lf 83572547584016))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981531652230) (lf 7449747535) (lf 141304224768237)) (node (lf 99516071190675) (lf 106114751783057) (lf 6241869851) (lf 3244321)) (node (lf 10404224882845128286226) (lf 12550824091) (lf 141302345474265) (lf 3375457)) (node (lf 53328528744465) (lf 106115691421857) (lf 7449927759) (lf 98966247473176)))) (node (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (lf 106113677861009) (lf 13691822212) (lf 2056419)) (node (lf 113810124972175) (lf 1417261) (lf 6510223377) (lf 141304157634784)) (node (lf 47830836371475) (lf 1482805) (lf 139103322218715) (lf 3391797)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 1099008066820260036) (lf 3309935))) (node (node (node (lf 1543577607) (lf 1376296) (lf 1543577607) (lf 1543577607)) (lf 125905424130181) (lf 663621) (lf 16577781975)) (node (lf 1812111379) (lf 15906349229) (lf 186923151409172) (lf 3547567)) (node (lf 100615985488019) (lf 34638307680279) (lf 6510338079) (lf 3522881)) (node (lf 88521357615255) (lf 35738356244535) (lf 1108016365720846534) (lf 3375485))) (node (node (node (lf 22541666164743) (lf 136351656640566) (lf 22541666164743) (lf 22541666164743)) (lf 100617059377319) (lf 5167947789) (lf 1007707)) (node (lf 29139004465171) (lf 11745419407) (lf 9076798002144061571222) (lf 3162395)) (node (lf 88520954929301) (lf 9076653868811560468630) (lf 1843297) (lf 3539285)) (node (lf 35736342749209) (lf 106115691307167) (lf 1621361843396968488) (lf 100065222246416))) (node (node (node (lf 684626317392527492) (lf 1835104) (lf 684626317392527492) (lf 684626317392527492)) (lf 92919941079177) (lf 7449862223) (lf 141304224653533)) (node (lf 99516071190661) (lf 106114751733905) (lf 104576584825608357357961242) (lf 3162407)) (node (lf 10404369013426501148690) (lf 35738222026805) (lf 9445746397716005191888) (lf 3514795)) (node (lf 88521357631641) (lf 106115557105825) (lf 131407143362735) (lf 123155503644696)))) (node (node (node (node (lf 78582687194285503361908741) (lf 117658348077086) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1351717) (lf 5839052807) (lf 1859763)) (node (lf 927837190414786694) (lf 4094009381) (lf 123159329751244) (lf 3187075)) (node (lf 47832446984199) (lf 1387141674136125460) (lf 123709890863261) (lf 3359031)) (node (lf 86322065875085) (lf 106115557138589) (lf 9003074083391570215076) (lf 3391859))) (node (node (node (lf 4765048839) (lf 105565196386356) (lf 4765048839) (lf 4765048839)) (lf 125906229436549) (lf 1477224662940811272) (lf 3080313)) (node (lf 10134659219) (lf 4228259887) (lf 1761367) (lf 3293453)) (node (lf 118208171532423) (lf 1396149973036613654) (lf 6376054815) (lf 3424585)) (node (lf 105014032031895) (lf 4362592311) (lf 1108016365720617126) (lf 3506557))) (node (node (node (lf 1677795333) (lf 125357211287616) (lf 1677795333) (lf 1677795333)) (lf 127005875314855) (lf 15906513101) (lf 138555311210682)) (node (lf 29138736029701) (lf 16040452239) (lf 136904298930391) (lf 3293467)) (node (lf 119307280490633) (lf 8254873627) (lf 1585320401457348640) (lf 3490135)) (node (lf 53330676293663) (lf 864796144299262110) (lf 1639370194458083372) (lf 125353990062096))) (node (node (node (lf 756688309946753156) (lf 1867876) (lf 756688309946753156) (lf 756688309946753156)) (lf 792726454291169416) (lf 14966972615) (lf 9445872513900345000124)) (node (lf 810731505810817156) (lf 3691421747) (lf 9224371956933029675162) (lf 3424553)) (node (lf 102814874558611) (lf 35738221977629) (lf 9445746397715736690848) (lf 3309923)) (node (lf 88521357598865) (lf 1153027620231151792) (lf 1007667) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd52447c41d0985 0x1dca1a6c34d0c2a 0x224636883558f5a 0x14240a788938abe) (w 0x1834199489581c6 0x8e41d483298652 0xc241a8489781f2 0x3e411983289133)) (q (w 0x2276328868a9137 0x1294262489f8796 0x19942fe84b49143 0x22962fe868a9147) (w 0x1a0634286070d01 0xbfc342c0e3063d 0x22a61cf832c914f 0x1c7a455c7c50eb1))) (q (q (w 0x22be36688ad8f8a 0x38c17f814f0676 0x22ce29b889e9163 0x1dc445ac7bb0f71) (w 0x22e62af8665116f 0x166e2cd86090b41 0x168630a861f0b71 0x63245dc115029d)) (q (w 0x22f60d181ab06ca 0xcea45fc8ab0d99 0x1f24392868b0bfe 0x1d743af86b30d6a) (w 0x230e30084c49183 0x474462c2ff0675 0xc4c18883dc918f 0x232e25284b69193)))) (q (q (q (w 0x233607780f70015 0x1edc467c7c50f85 0x14fc334868b11a3 0x4ac00548d38ca2) (w 0x230426248d5824a 0x235e252811d0a7e 0x135626a861309b5 0x1a3226dc0db063d)) (q (w 0x19ea46cc6b90f86 0x80c0b548db8c1e 0xf441eb829491bb 0x237e100816a87af) (w 0x18fc3e187c50f4d 0x1d643e2874c91c3 0x1c643d686e291c7 0xc6e18d819b11cb))) (q (q (w 0x192a473c7bb0e61 0x1d0a326c64d0c0a 0x80441048e98f6a 0x1f143b748eb8432) (w 0x158c477c7c311db 0x1ae43ce860291e3 0x23ce31286428f3b 0x23d635c87c30d15)) (q (w 0x1d3a47bc7ad0e31 0x23ee3b888f98f76 0x23f635987ab0c7d 0x23b626188ed0eb1) (w 0x1dd247fc8d90edd 0x239c38b49018eee 0x13d41af81769207 0x13d6328868686bf))))) (q (q (q (q (w 0x1b8c482c7ad0ea1 0xc8225dc19b0976 0x241e3aa86b50e36 0x1a1a484c54b09ad) (w 0x1dc42b2490b8bfa 0x1dca486c74f0d62 0x23c4345490f91fa 0x244e1df868a9223)) (q (w 0x1ea431f49158ca2 0x23f439949178d62 0x21ca48cc3eb11fb 0x1ed436c491b8b86) (w 0x1ae439783ea8db3 0x13bc2b0491d8f86 0x22b439744ef89e6 0x247e1f583390ac3))) (q (q (w 0xcb2490c1f70381 0xbc414a49238c2a 0x245e48b8716924b 0xfaa493c2ff0642) (w 0x7dc0e14929877e 0x24b617f83209257 0x212e31486251095 0x1b92497c6350c91)) (q (w 0x8d419546e58d6a 0x1c243b687469263 0x191a499c28d0886 0x9741a949358c66) (w 0x24e631a8646926f 0x19fa49dc30d0659 0x1c2a49ec62d0742 0x130a385c28d0d5a)))) (q (q (q (w 0x9741a6493f914a 0x250e12e80529283 0x25161d6862d0cfd 0xcb24a3c65d0529) (w 0x1ab436549498612 0x252e15482948d97 0x19fa4a6c7bb0e2d 0x1ddc38d494f8c16)) (q (w 0x241c25c49518eaa 0x16fa4a9c2ff120f 0xcb24aac25f0c72 0x95c1a64957875a) (w 0x247648e868c92b3 0x1d52486c90d0979 0x15b433f495b8eee 0x25763d687aa8adb))) (q (q (w 0x18fc25c88f90f51 0x152c26a495f894a 0x258e32b868a92c3 0x2596309862106a5) (w 0x13fa4b3c5ff0d15 0x180425c49698cb6 0x1c26384828c92d7 0x1c824b6c5211289)) (q (w 0x3d40b6496f8d62 0x4a40054971841a 0x207a4bac13312e7 0x66a46ac97511aa) (w 0x18ec1a949758a1e 0xc24316895692ef 0x25e6093800a92af 0xe9c203497b8262)))))) (q (q (q (q (q (w 0xa4c18a497d841a 0x26062b083e892ff 0xc7c4c1c8f70f79 0x36c287838b0cd2) (w 0x261e3d687bc930b 0xfa24c4c9830cd1 0x1ac4398898b877e 0x263617f831f0e2e)) (q (w 0x19a24c7c50f0cd1 0x194433349918ca2 0xce445687b69327 0x265632883bf0cd2) (w 0x1c7c4cbc3bf0671 0x19a24ccc7150d72 0xb341fe499b8a12 0x3b4005499d85aa))) (q (q (w 0xce24d0c0f3133f 0x1ee24c0c3bf1302 0x26961f489a391ce 0x17aa4d3c0f302d9) (w 0x13ec2a949a988c2 0x13ee0e481c108fe 0x1d644d5c5310985 0x180418f49ad8d72)) (q (w 0x26c60ef87ea935f 0x17d422188e90f25 0x1f243af893e9367 0x1c8c39286b30d6a) (w 0x24fe1df85310672 0x1f244dac7ad0eb9 0x180448984c3136f 0x24fe298893f0bfe)))) (q (q (q (w 0xfaa4dcc6310c91 0x1cfa4ddc1df0786 0x1eb4391473f8f5a 0x1a2c19c87238f92) (w 0x26fe3d286a2937b 0x17aa4e0c0030e0a 0x270e2cb859d0566 0x17ac15682b30509)) (q (w 0x271e32f8622938b 0xe661cc83ab0529 0x26fc3a249c9865a 0x197a4dfc4430006) (w 0xc44311835106da 0x22de45b86689397 0xbfc18e49cd8aca 0x2746184832e939f))) (q (q (w 0x13fa4d6c9ad0e99 0x16624e9c17d0a36 0x197431149d58bc6 0xce24ecc31313af) (w 0xebc14a49db85fe 0x23bc345439b8736 0xf0c29b891093bb 0x70c1b583dc9223)) (q (w 0x1ab435543dd8392 0x1ab618680ce8d57 0x26a24efc3750665 0x1664142859d055a) (w 0xabc14a49e1846a 0x2264197832d07b2 0xc3c31149e38612 0x155c1f1869893cb))))) (q (q (q (q (w 0x724267864893cf 0x12d4204859693d3 0x27b62ab869893d7 0x1c943afc7770ebd) (w 0x24ee078893a93df 0xa524f8c89b0016 0x3e44ab49f3861e 0x19a41f2889c93eb)) (q (w 0x1dbc3db87c90abe 0x1d643ae86b90d66 0x142432884a50986 0x27e6328866493ef) (w 0x26f24fdc3bf13b5 0x196c31149fd877e 0x142c07384b693ff 0x280e31486449403))) (q (q (w 0x26f24f4c1fb13d1 0x281632885370796 0x1912503c5d30ff1 0x174c3f64a098c62) (w 0x23b6476855e9417 0x190a506c40d10bd 0x12942614a0f8c4e 0x26964d286689423)) (q (w 0x284e18f890307d1 0x199a45bc8b70abd 0xe044c049a39346 0xcf250ac2ff03e2) (w 0x1adc36a4a1793de 0x28661d183d68dab 0x286e0fd8407080a 0xa541eb83930801)))) (q (q (q (w 0x28760fd8a1b05e2 0x212250fc40d0979 0x103425a4a218c52 0x289606e88049447) (w 0x18c4513ca210c89 0x28ae31386449453 0x12f4516c9050f79 0x17642048665145f)) (q (w 0x12da518c5990b3a 0x1d54519c6690bfa 0x1c6c35986b50f7a 0x256c50f4a358e32) (w 0x285433488510f7e 0x194407185090702 0x28de50f8850942b 0x1a7c378840d0455))) (q (q (w 0xcf408880030d3a 0xc841c4801d146e 0x12dc30084a9063e 0x1c7c38c8751097a) (w 0x1edc3de86b90d66 0x38c50f4a3781c6 0x28744074a398a12 0xa50ec85f1046)) (q (w 0xa3251dc6a50d46 0x44411489c19382 0xcf419083c90212 0x1ad438f871b0672) (w 0x28e43a687550d72 0x96c17f8a05143a 0xdec1c48a1501c6 0x97c51b86690716))))))) (q (q (q (q (q (q (w 0x1944284824904e2 0x229a50ac25f10aa 0x189c50a4a1d86ea 0x28c250aca291412) (w 0x1d4425b4a298c4e 0xc7c3de86010d66 0x165a51bca350cd2 0x26b425b4a398c4e)) (q (w 0x13a432649ad894a 0x18c45154a3d8aae 0x29061088406947f 0xffa521c5d310bd) (w 0x12da522c2d5059a 0x1c5c3a783210c02 0x189c2038a42948f 0x9d40e682e10c8a))) (q (q (w 0x1bf4033824902aa 0x18c452386b10d9e 0x194451b838106ea 0x1bf63fe80e30a12) (w 0x76429b889302a9 0xd441ea80671046 0x19343068627099e 0x291413548938c8a)) (q (w 0x894514885f1126 0xe0451e86fd043e 0x1443188a3706ea 0x38c50a85090b66) (w 0x285441b86510ffa 0x174c42246fd8ffa 0x174c41b482d905a 0xa4432f489390fe)))) (q (q (q (w 0x290e0bd81c4947b 0x191431486271059 0x1bf43fe8a150c62 0x20b62ab84e88dfb) (w 0x28562988537103d 0x29160718381146d 0x1992523c70b0f31 0x27cc1a84a4988aa)) (q (w 0x272a526c2651497 0xcc0058417088e 0x12f24e5ca390b32 0xc241954a4f81a2) (w 0x15941aa86fe94a3 0x1bfe1b6862286ab 0x99414a8a4d061e 0x1c9e35b872694a7))) (q (q (w 0xa5252ac30d0015 0x19844f34a5784b6 0x272e31389ca93cf 0x28c452cc0e31091) (w 0x133c4e58a530566 0x128c44986270c92 0x19842d980510c62 0x272a52dc25f0ca2)) (q (w 0x189c32484cf0996 0x19942ec88931397 0x12d43a886b30f7a 0x16cc028863114b6) (w 0x296e12f86510cc2 0x294a52ec40d10fd 0x192415984cf0996 0x29743138a390b3a))))) (q (q (q (q (w 0x16cc3188a5b0812 0x38c4964a5b8a12 0x1c6442a884914bf 0x87c33287bd0d66) (w 0x194451c859d0bb2 0x1c7238cc6270a12 0x1d5c52f86b78d6e 0x38c51484bd043e)) (q (w 0x102428486511092 0x21fa38cc8550e32 0x1a9435180030452 0x444084828d0e0a) (w 0xce419e8a5f0792 0x1ae435a871f0e36 0xe2417f874d0eaa 0x38c3288a3706f6))) (q (q (w 0x297425e46a38a12 0x142407182490d46 0x296c38c884910aa 0x1992351c7fd0b66) (w 0x8ec52846a58bb2 0x1c6623084168d6b 0x27842cc859d004e 0x9aa38ec629046a)) (q (w 0x188c32f82931396 0x105c258830d088e 0x28e42cc80330016 0x270a3aac62700a2) (w 0x9ac149865f088e 0x294a4e5c6270cc2 0xc3431189cb0276 0x8ec11f800b0962)))) (q (q (q (w 0x272e31386310b3a 0x2744135828f0bd5 0x165423084bd01a2 0x1acc3a889cb0812) (w 0x176438e86650f7a 0x142433085b300a2 0x165635186510c4e 0x16542cc82350ea9)) (q (w 0x19842d986310d46 0xd5413a45958c4e 0x19c3f182e7092e 0x10242ce427583e2) (w 0x28d418f4355843e 0x38c3aac5ff0e3b 0xa324e5ca450702 0x17f433247058e0a))) (q (q (w 0x174c43f49e1896e 0x1d163a284429453 0xa524f8c39f13e1 0x21c52a4a458722) (w 0xf5c11682b90656 0x1f8c17b820507fa 0x209c0f2890d092e 0xdd42ec89f11026)) (q (w 0x1ef4459899b0cca 0x1d4435c86b30f86 0x215452e84bd0e9a 0x18a434c889304be) (w 0x1442ab86510d46 0x1bf428486610ffa 0x281441340878b2a 0xb5c16a89e910aa)))))) (q (q (q (q (q (w 0xcb417e830904d6 0x1334409839f13e2 0x9242ab86990c92 0x1656314866100a2) (w 0xe5e1d483970529 0x1bf431885950d45 0x1ff404380dd01a2 0xcb41198a54810f)) (q (w 0x17f433445958666 0x1ac43a787b9096a 0xa5425889d88d47 0x1bf611b82310016) (w 0x1f0e38b87bb0d9d 0xc824ecc6251411 0x1c5e38b874f12d6 0x38c0aa86cf0d62))) (q (q (w 0x2ba4f4c0671092 0xcc22e846300f6 0x27c62048a3880f7 0x188a52ac2af0659) (w 0x294c337826b12fe 0xcc11e8a39047e 0x8f63128631000e 0x9044f482b313e1)) (q (w 0x9d24bfc21f1452 0x3c403d88130a16 0xcb422582d7059a 0x19cc32d826b1472) (w 0x8ec3118a530cde 0x8f4005897f061a 0x218c41b81f11452 0x1ff42d980510492)))) (q (q (q (w 0x2764348821f084a 0x18c432484cb099e 0x275c14a407b8c4a 0x1c5a11ec22d061a) (w 0x212407189db12de 0xefc43f840d047a 0x92443188550dfa 0x8f612d825f043e)) (q (w 0x9d617f899914bd 0x144318823d0015 0x212211ec6250b66 0x8cc431885504ea) (w 0x132c03d825f047a 0x87c4ec86910c92 0x18943fe82490c62 0x8f6071832080f7))) (q (q (w 0x9d608683cb1161 0xfac02a82e10509 0x1ae4366872f02aa 0xefc17f89970e3e) (w 0x218c42a81f101c6 0x1ff412f807b0492 0x1a4432246fd9092 0xdd419547178c4a)) (q (w 0x1ccc4cb83e905fa 0x1b4435c86b30e3e 0x204a359c3bf0d9a 0x34406e8595075a) (w 0x197418586228d73 0xa143f182f3052a 0x1ae40aa805500ca 0x215426581f10d66))))) (q (q (q (q (w 0x92437e864910c6 0x18943fe85b300a2 0x1c5c12d825f00f6 0x19cc31146b98c62) (w 0x38c51246738656 0x1c7e06583148dfb 0xa141df82e1123d 0x19c03287d4923f)) (q (w 0x25be44885648fab 0x28a44bfc5e50b31 0x16cc318883714a6 0x275451449998c4a) (w 0x275e25788370896 0x189432449e98c4a 0x27c4267899893e3 0x10942d9863113d2))) (q (q (w 0x276c45781549333 0x277c4c049e981c6 0x19cc0aa82fd01a2 0x19c4f488490d66) (w 0x215441b81f1077e 0x18c4322869110c6 0x2022339c6250492 0x19ca359c1f103ca)) (q (w 0x1ff403d86b91332 0x22bc0a946738b66 0x275c3394999867e 0x16cc312807b0d72) (w 0x23e4367407b884a 0x12d235cc4b90ce7 0x1a7400149d78a0e 0x174c441469d8d3e)))) (q (q (q (w 0x21c03d888a8d3f 0x21e28589ac80f7 0x9aa4efc50b096d 0x22fc26349e9933a) (w 0x22ee25281151176 0x19224f8c4a51355 0x155c3188a2589d2 0x2976285855e94b7)) (q (w 0x26b250bca17098d 0x298e2848a6181c6 0x13224fbc53113ed 0x298c5104a65820a) (w 0x1adc11e4a638832 0x298e531886c94cf 0x29a625b8673029d 0x1ec4458a6314b5))) (q (q (w 0x1ee44c84a5b8ffa 0x262c39886b18d62 0x28962ab8a249317 0x54a531c4090969) (w 0x8141fe4a6b8222 0x1b463d686d094db 0x29c60a78a6f8e66 0x14c44764a7387d6)) (q (w 0x18c43128a2494eb 0x1d3a03dca5b00f6 0x140453a48e791ce 0x296e3e18320944b) (w 0x279253bc2ff0679 0x218a4f2c2950cde 0xe642ca4a798d22 0x272253dc62504b6)))))))) (q (q (q (q (q (q (q (w 0x131a4e4c26b0612 0x19c0a94a7d8c02 0x2a06306835094ff 0x19a2541c0df02a9) (w 0x1b5a542c31f0bfe 0x109443646d78f66 0x2a262e9880e950f 0x28f630c8a3d14a5)) (q (w 0x33a545c5d310d1 0x24fc42a4a8d82f2 0x218c2718a8f90da 0x1a4453d89c904ca) (w 0x18c432484190492 0x222c03d8051119a 0x18c4322884b1092 0x334259484b9096))) (q (q (w 0x21e07380869393 0x21c429281a5102e 0x155c32e836706e2 0x189c34f883a94f7) (w 0x138c324869f8c4a 0x2a4603d825f0c62 0x2792549c06f0159 0x1c2cc897f0966)) (q (w 0x279620a84170066 0x1c54ac4b30c45 0x179414a8241061e 0x2a5e2cb859d0cde) (w 0x2a664348087101d 0x2a6e04385d31005 0x7dc0c68a250351 0x12940ae81cd1536)))) (q (q (q (w 0xd4157886d10fe 0xa440ae8161000e 0x2a6454d886c82bb 0x294c0ae808b8116) (w 0x279454b864902b2 0x106434f888b088a 0x1c259831704ca 0x97c548842d0892)) (q (w 0x18c42d9807b1096 0x22c14a415d80a2 0x58c1a3862314f6 0x632014c0210052) (w 0xc3c1a1834709f6 0x6840d586710c46 0x22e028839b1342 0x22c0b0ca9b1531))) (q (q (w 0x12cc0ae802910da 0x2a5c2418557000e 0x1a7c445844513ca 0x14421684490832) (w 0x97c132807b1522 0x18c42d9884b062e 0x5e40bf83de8053 0x209c0ef8a748117)) (q (w 0x17a4341850114f2 0x33c1ef86190522 0xe6c4d0808b1256 0xd4443684a502c2) (w 0xa44bd800b0622 0x222c34889e5152e 0x11242228265062e 0x10b434f848308fe))))) (q (q (q (q (w 0x97c2d98a9100a2 0x1ec31884191096 0xa434f86448053 0x1922014c25f0c62) (w 0xbfc4fe415d89c6 0x5fe318815c82c3 0x106454742af80f6 0xa615780290492)) (q (w 0x1912157c3cb11ad 0x222c318802914f2 0xa4312888a8053 0x26840fb81668053) (w 0xe2c073871c8ce3 0x3440e681668d3f 0x285c08289ad14ea 0x142417f84190492))) (q (q (w 0x20ba38ec641094a 0x5b446a80730ba6 0x207c4d081f70ce2 0x21a434f8a051016) (w 0x14412485090e3a 0x1904313802900f6 0x1d4135471d85fe 0xed40e082d7013e)) (q (w 0x3043dd87c70d16 0x8c4cd800b0f72 0x237c40981670716 0x14432086710402) (w 0x39c517899a8183 0x189c50688090716 0x3040b0884b8a12 0x14432086710492)))) (q (q (q (w 0x4bc26b85290ca2 0x2812060c6410c16 0x30441382ff0492 0x1ec318871d084a) (w 0x77c45b40c18052 0x30442a41618702 0x59c06884b68183 0xed429481bb114a)) (q (w 0x1c760738a368377 0x1d440dd84d71016 0x1ef43dd87ad0f8e 0x14244fb86690f72) (w 0x18c442586710702 0x1904338860b0832 0x4b454083d50ca2 0x174c2ef41bb8c62))) (q (q (w 0x17d43c987b50f16 0x114415283cd08de 0x19a42ad868b0d0e 0x1edc3b787c90cca) (w 0x1d643ae87c50f5a 0x21b429b86510992 0x142409a81050832 0xe2c0ea88b68ce3)) (q (w 0x229450684b48ea3 0x1ddc3dd87cb0e9e 0x8342af87750ee2 0xed44d08167039a) (w 0x14240b087511026 0x190431386311502 0x20da0b0c5370ca2 0x209c2d181610ce2)))))) (q (q (q (q (q (w 0x144060825f0376 0x2a52060c02900f6 0x24ac27d81790686 0xe2c38e416183ee) (w 0x120c51e81611016 0x138c40f842d0892 0x16cc02886310c92 0x304330807b0aae)) (q (w 0x188a0b0c0290a12 0xdac38f865f1392 0x27b20ddc4fb0386 0x112424181bb0402) (w 0x155c02884e3085a 0x6ee32483170cc2 0x5840dd815d103d 0x16cc31885290a62))) (q (q (w 0xa432880c100f6 0x1c7623f842c8ce3 0x1440ae881f0376 0x1d3e52385f48377) (w 0xa941bd846f0592 0x19a42ad8687113a 0x1edc3b787c90cca 0x1d643ae87c50f5a)) (q (w 0x1d46284865113e2 0x192423f84e30859 0x19c43a881bb02c2 0x14420c86310b46) (w 0x1944060807b0b66 0xc544e341618052 0xdc41b786228377 0x71c1b486fe86e3)))) (q (q (q (w 0x49425981bb06e2 0x19c629887508377 0x19c440f812d0375 0x56421684490906) (w 0x18c42d1864909c6 0x1ec2d980510832 0x30418b80290cc2 0x134438e41bb82c2)) (q (w 0x5860b081bb00a2 0xa420c85a30ea1 0x57443681610a6e 0x306060807b0c62) (w 0x57622188e90ed5 0x27a0b0c2d70155 0xb9c1f6409f85ae 0x13464f784c68377))) (q (q (w 0x18a432443418682 0x138c38ec8490dff 0x1d46060807b0c62 0x2832060c0c11091) (w 0xcb451c830913d2 0xdd42ec84090b2a 0x1d343348665096a 0x1d640e687c50f6e)) (q (w 0x129432889ab14ea 0x18a402888cd0832 0xe7452245958a12 0x16cc2ca8a868ed7) (w 0x1d4403d80c1085a 0xa2060c02900a2 0x2122060c0c113ce 0x10642d1886d0ce2))))) (q (q (q (q (w 0x1914325862909c6 0x304014807b0c62 0x1ee23085988053 0x15e2060c4e50dfd) (w 0x144c34f459588f2 0x14fc1e1868a8b67 0x19c609683508c97 0x1a7e1c58513146d)) (q (w 0x232c3a8ca2d0cd1 0x1dd61c580e70a26 0xd061e5811d0681 0x1daa3c5c42509d1) (w 0x1ee6202840105de 0x24d23dec0dd100d 0xaa4195484b89be 0x2356156867d0c36))) (q (q (w 0x144c3a8c751096d 0x12da46fc65111af 0xa441ef48e98a26 0x161c2de4935851e) (w 0x140a3499b8c62 0x1a5442549c9800e 0x151426949e58c52 0x15ac26c49e7895e)) (q (w 0x238c25b456b89ba 0xe8c14a49e99142 0x10242cf43938726 0xc2c122832a8747) (w 0x1441a9459f8522 0x12042fc49fd809e 0x17bc2f88932940b 0x28962c385b8941b)))) (q (q (q (w 0xcba517c04302d5 0x28f607b816d004a 0xe4a44fc53f113d 0x2916202840707a6) (w 0xd44166813104d9 0x10642e04a47869e 0x1e0e3cd878294a7 0x1e6e0b5802302cd)) (q (w 0x18c453ac6270c91 0x29ee07a832894f3 0xf5a540c2cd0809 0x2a1e200840705ea) (w 0xd3a547c61b0659 0x261c3d54a9184ca 0x22ac3d347ab8cd2 0x2a561e78294930f))) (q (q (w 0x228254bc17b06e5 0x15c426b4a99936e 0x8c01283289537 0x2a7e0bd81a4953b) (w 0x252a550c41d10d9 0x2a6444f494b859e 0x16f244fc11d0a7e 0xc2c4a54a99808a)) (q (w 0xcce203832d0666 0x2a8e304861f0655 0x2a96304861f065d 0xa553c45f0b01) (w 0x18dc2de46ab8d56 0xed42004aa98b0e 0x174443f4aab86ea 0x2abe1348352955b))))))) (q (q (q (q (q (q (w 0x722558c89f1051 0xd8c1ef4ab3812a 0x234e1e188d2956b 0x2ade317823f065d) (w 0x12e425a81950361 0x1f143d6874d0dd6 0x103426287590eba 0xb641a746eb894a)) (q (w 0x226416a83528eb3 0x18e4548475d8612 0x2a4631c88988f5b 0x2ad644c875d1569) (w 0x52252aca55065d 0x1f8a55cc007000a 0x1ce439b4abb85ce 0x2af6166834c8e6f))) (q (q (w 0x14fc32589b70989 0x278c55a4abf8ca2 0x278e184832d0eba 0x2ad631486951271) (w 0x2b0602180490155 0x2b0e10483d70809 0xa52562c04d069d 0x23a2563c3a5072a)) (q (w 0x161c2db48e981ce 0xf4c55e84049593 0x27a625289e8957b 0x1bb2565c6510ee9) (w 0x194432546ed8e72 0xe841998400959b 0x220e20688828667 0x526184830d0291)))) (q (q (q (w 0x2b3e01582b10489 0x2942024c049013d 0x18d444c409f8c52 0x274631489d095a3) (w 0x280a38fc36f0e3d 0x3d44544ad38c6a 0x275631589d49153 0x19c24bfc62b12fd)) (q (w 0xeac46a46718c6a 0x235631c8a4c8757 0x2a1a34fc0e70d3d 0x1aa40014a4d840a) (w 0x1a8635080028d53 0x7a001c6a70005 0x1b0405e401f8d5e 0x1a9e380828c817b))) (q (q (w 0xa32357c7030519 0x1ca41b0428d8e0e 0x1b063a0844286c3 0x110a380c7430885) (w 0x1d2422147038e8e 0x1c1e3b184f68887 0x13da394c76709ed 0x1df42c244f78eca)) (q (w 0x1d0e3c085848e83 0x16123a3c77b0b09 0x1e7c30145858efe 0x1d8e3d186028e93) (w 0x1ba2301c7a10c05 0x1eec38346e98f8a 0x1d263dd87488e0f 0x2f2369c7770da5))))) (q (q (q (q (w 0x1ddc39440bd8eee 0x1b9e39c86e68e53 0x1a9a37bc7b30ded 0x1ecc36046a78f66) (w 0x1a863da86a08d83 0x1c02357c7b50d5d 0x1ed43a347018f6a 0x1b163d286c48e73)) (q (w 0x1e1a379c7a50de5 0x1e943a047478f4a 0xe3ca80028e83 0x1afa146c7950519) (w 0x1db436f46bf8eda 0x1aa63b686a88dbf 0x1b82381c76d0e05 0x1cb438946e18e5a))) (q (q (w 0xeae31683aa8e27 0x2442396c8d50699 0xc044e0476583be 0x9412247678606) (w 0x1dde1978a550edb 0x1dee1de811d0675 0x97c3bec6390b79 0x1e06393833a8eff)) (q (w 0xb3c17d47878f9a 0x8d4186832e85f7 0x1e7e20e88468f2b 0x1324256841f1475) (w 0xbfc3bd47a1898a 0xcba3bdc84910aa 0x208a3d1c3090466 0x173c42847a58b9e)))) (q (q (q (w 0x259412e800a8f67 0x1eee46088a08f6b 0x2a523e2c25f0b71 0x101c20082ef05ea) (w 0x24461e9840491ab 0x235646a8ac705de 0x18ec0a18ac106a5 0xb3c16d80aa950f)) (q (w 0x2b56017832a952b 0xb3c14a859f0616 0xccc20384010756 0xca456781aa8667) (w 0x12a425389be8b3f 0x2b6606e84bc95af 0x2b6e28580dd1219 0x55456ec6730979))) (q (q (w 0x2b8628580dd15bf 0xcac23282b30bd1 0x183c30a867d0cfe 0x23e44b5831e88cb) (w 0xab44a3496b929a 0x28da4a3c6810cfe 0x18b419947558eaa 0xbbc14a43338742)) (q (w 0x42451d42f585ea 0x258e2968962946f 0x157a0b8c0b902e1 0x12bc4e9452f8a5e) (w 0x33a4e9c65b0a9e 0x5e418684b10272 0xc3644ae381e2 0x157a572c1230d93)))))) (q (q (q (q (q (w 0x14b44b18ae791de 0xc1c19d4ae98a06 0xd42576c10915d7 0x157a577c14107aa) (w 0x14ba578c5030a5a 0x41c0a7452f8a06 0x229425b410781aa 0x1dc43b788f9119e)) (q (w 0x180419d4af38abe 0xa36146872a95eb 0xaa4122438f871e 0x2bde23180908e57) (w 0x1f663ec81f91011 0x2be61e585370d19 0x2aa57dc5ff0671 0x1a2a57ec0930112))) (q (q (w 0x44451b43c7878e 0x2bfe0a0881c946f 0x2c0610881fb0fa5 0x1592581c10d0675) (w 0x154426a4b058a12 0x2c2645a89f8960f 0x2c2e15f82c30d11 0x2c3615f82c30d19)) (q (w 0x178636087890bc1 0xafc15e8afb1615 0x1d2e360874a95f7 0xcfa365c6cb0885) (w 0x552587c2bf057a 0x252202ec05d01c2 0x1ec2588c62d0742 0x28ec3874b138daa)))) (q (q (q (w 0x18b41d08a508e1f 0xcc430d867e962b 0x2c6632c868a962f 0x18b458b4b1b8772) (w 0x158c2378686962f 0xee41f44b1d8a6a 0x2c86019800a963f 0x29aa591c26506ad)) (q (w 0x2ec25b4a6b80ae 0x14426e40bb81aa 0x16443324b2586ae 0x2c9e32c86888b23) (w 0x2ca6381878f0bbd 0x1c2258fc379163d 0xfa2595c2e305ca 0x2c6c4994b2d8e6e))) (q (q (w 0x2cbe25384b49637 0x2cc6368873307d1 0x1a0a599ca6f02a9 0xf243844b358cba) (w 0x2b9e573889c966f 0x14dc59cc651116d 0x143c1c389a49677 0x268e4d183e8934b)) (q (w 0x2cf629a852d0e05 0x2cfe29a852d0e89 0x15725a0c7cd0d19 0x22442b14b43967e) (w 0x18742de4b4582aa 0x22b419d4b4789ba 0xb641354b498e5e 0x24725a5c5bd0b6e))))) (q (q (q (q (w 0x12da5a6c3c30a6e 0x2d462af8b4f91f6 0x2a56acad50659 0x23bc3434b538962) (w 0x2540584b558abe 0x2d6623e85f896af 0x228a211c73b0845 0x22d447c85db0822)) (q (w 0xeec12883388823 0x2cc01080b08e77 0x2d6e12b834e9147 0x191a5aec3810ccd) (w 0x2425afc63309c6 0x2d8605880b30042 0xcb25b1c1eb14b9 0x1a3c4794b6581ea))) (q (q (w 0x159e2b3856c91e7 0x15b6272863511e5 0x5ac080800900f1 0x2aba5b3c79b02ce) (w 0x4d40b34aaf8c72 0x1524022842e96d3 0x166a5b5c4d709b2 0x10c54c4b6d8bb2)) (q (w 0x2dbe45584c49533 0x23b25b8c55f0ede 0x16d413648ed883a 0x5b25b9c05105b2) (w 0x1a443234b7580de 0x259426c46478c4a 0x11fc2174b77826a 0x18cc25884d909ae)))) (q (q (q (w 0x7fc095816a89b3 0x172441a4b7980d2 0x59c020816c96f7 0x2dfe2f2868296fb) (w 0xa62db80290b71 0x2e060ef85330ac5 0x238e44788e31445 0x58a5c1c5870b31)) (q (w 0x28e25c2c0f300de 0xb340554b878b0e 0xb743ac4b89812a 0x2e2e134899a8eb3) (w 0xc2431a8ac515a1 0x1dbc2fe8b6e958b 0x2b623b2c5630eca 0x27742af4ad9881a))) (q (q (w 0x18c42c3802893bb 0x2e36166826c96df 0x1ad246ac21b11a9 0x45426346b58752) (w 0x261e4c3863e971f 0x101c200836b1295 0x2e4e45687a69723 0x188a5cac33b0c7e)) (q (w 0xc7a5cbc6270b0e 0xefc19d4b9985fe 0x2b860f28ae09737 0x269a56ecadd029d) (w 0x36c0a749a780e6 0x2e7e0f8814e973b 0x2e8606e850b0979 0x2e8e29883bf1181))))))))) (q (q (q (q (q (q (q (q (w 0xc7a5b1c53116c5 0x1e9c31f4ba592a2 0x2ea635d8080974f 0x16525d5c2350651) (w 0x1ac43d445958a92 0x2eb6073831e8d63 0x18fa3cac62f0f29 0x261c2634baf8f5e)) (q (w 0x2ece1d386809763 0x18fa5c8cb910651 0x2db433646b18d62 0x1e063c0876096db) (w 0x24224b6c68f12d9 0xbfc581490989be 0x7fc03a81629607 0x190e3188642976b))) (q (q (w 0xfaa5dbcb4907d1 0x18a41964bb985ce 0x2ef634a864c9777 0xbfc3a44bbf89ca) (w 0x283e3188a0e9783 0xc82581c3cb1605 0x13c26b4bc38d6e 0x18cc3224bc589a6)) (q (w 0x4fc26e4bc78c4a 0x2f2e03281529793 0x24fa5e6c24f1379 0x14c448a493f849e) (w 0x2f460368282979f 0x13725cac5ff1729 0xf5c1fe4427884e 0x253e30c894e97a7)))) (q (q (q (w 0x2f125eac3cb0675 0x18ac2f444eb89d6 0x2a9e553868097af 0x2aa25ecc1e307d1) (w 0x2eba554c42904c2 0x75c1f44baf8da6 0x23f647e83ec97b7 0x25a25eec5870b39)) (q (w 0xefc1f34bdf8a8a 0x212e312884a97c3 0x4545f1c2ff1735 0x2f9e15b85ea97cb) (w 0x1a7a5f4c6310dfd 0x1c9c5a0469f8ca2 0x19e401883289683 0x16742cc89d5082e))) (q (q (w 0x1a325f5c625046a 0x2140d048f191e2 0x2fbe21784d297db 0x2fc610680f50349) (w 0xa025f9c4af09ad 0x18d453a4bf584be 0x2fe631d835697ef 0x2dda5fdc25f06a5)) (q (w 0x2dde31d8043008a 0x2ff6184862f065d 0x18bc11a80ef065d 0x3006107816297ff) (w 0x2ff2601c18106e5 0x230c19e4c05846a 0x135c2148b52980f 0x26f25a9c63709aa))))) (q (q (q (q (w 0x19444c089950ab2 0xb4c2fc4981877e 0x8d4185832a9813 0x249617589249817) (w 0x2ec2606c639069d 0x18dc2164bb1894a 0x110a607c5b90b76 0x24ca608c45909da)) (q (w 0x22e2609c3c50792 0x90245cc5090ca2 0xeb44044c158066 0x30662c3877e982f) (w 0x306e284865116a9 0x30760f981df0fa5 0x2cd24d8c1f11361 0x1aaa59ac2950736))) (q (q (w 0x2f7a60fc0d901d2 0x62a5efc517095e 0x17244424c2186d6 0x454461833a9847) (w 0x2e72612c8ab115a 0x1c9c3ab4b9d839e 0xac010827a984f 0xbc011827a9853)) (q (w 0x1d9e3b3831e9857 0x263a610cc210385 0x19a24c7c6510716 0x139c0b34c2d8712) (w 0xc74151866c985f 0x19b645a894d0712 0x22ac19e803f098d 0x47c3d887a70e4e)))) (q (q (q (w 0x1c943af88a09863 0x280a463c8c7023a 0x3dc55b4c338d22 0x30de2528abe986b) (w 0x2d6a598cb31029d 0x50c49b4b5b87a6 0x30e630580ce926f 0x2c4e31f8b1302a9)) (q (w 0x30ee11980230501 0x25625d7cbaf029d 0x9945124c3d87a6 0x242e48584c4944b) (w 0x5aa61fc06302a9 0x17a433e4b7796ee 0x8ec4bf4c418a3a 0x311610084009887))) (q (q (w 0x2faa623c4890bf1 0x18a45af4beb8b0e 0x1c8e39186889893 0x3445184c4b877e) (w 0x313e0a584e8989b 0x2f4a628c5091195 0xe446054bd38402 0x7840aa4c538c5e)) (q (w 0x315e240842c98ab 0x1b40b14c598b72 0x31643bf4c5b8262 0x317e30485b898bb) (w 0x1932630c30f069d 0x18d43224c6389ca 0x319e290867e98cb 0xfa223dc47b0b01)))))) (q (q (q (q (q (w 0x18e45124c698786 0x31ae1878a96944b 0x1932636c2ad0bd1 0x14243aa4c6f89be) (w 0x31ce039816c98e3 0x2a9a63ac033082d 0x5f44e34aa78a3a 0xa24e3c3710e3e)) (q (w 0x18bc35a40298c62 0x242631989088d6b 0x24da5cbc631172d 0xe7c5f849378c76) (w 0x302e3178c0a97e3 0x1042491c6051245 0x2426c44118a22 0x1196302846489b3))) (q (q (w 0x2d324d2c1eb1349 0x1a4c46a4b4d83be 0x2b6e0f28ada91ab 0x1fa3b2c5310ec9) (w 0x40a03ec07d000a 0x16fa03fc0fd000e 0x2ffa07ec5bb0c22 0x174443e4103861a)) (q (w 0x8b458a45bb8b96 0x140c28384428b7f 0x2dee2ea8b7a97ff 0x1d02426caff1099) (w 0xb241ac8705141a 0x199444e8687054a 0x22d43a487070f96 0x2dc450875b0ebe)))) (q (q (q (w 0x2de25283070232 0xa9416483590e09 0x1f2c332889d0d0e 0x131c3ad875f116a) (w 0x1b1434e841f023e 0xd6459b46c58d86 0x1f2c332889d054a 0x1c1e3ad875f116a)) (q (w 0x1edc33282a50e09 0xcdc1ac83c90f3a 0x3ac0c9872895ff 0x1f2c3a483190886) (w 0x1d0c57f868b0f8e 0x1c1c261841b083a 0x45451d86a90d56 0x177a0c9c6c5023e))) (q (q (w 0xd641e486a70f12 0x1f2c332889d054a 0x22843ad875f116a 0x103425280b70326) (w 0x1e7205bc40b081e 0x46419b86ab0e86 0x131444e841f083a 0x64e45588cf0986)) (q (w 0x1d3433480b7096d 0x103420781930f6e 0xa943a740b7894a 0x106c20e83590792) (w 0x227434386650cd2 0x22ac46787bf0986 0x2dc25a874d12b6 0x8a419040b7894a))))) (q (q (q (q (w 0xc664a883248327 0x6ac00381fd0319 0xcde56782450352 0x1b1632d851b1289) (w 0x1c1e45688ab180d 0x1074256810b098d 0x53c45f88a08e53 0x254638782e88f3b)) (q (w 0xa0257fc11502a1 0x131a59bc06d04ba 0x7dc0c54c07883a 0xcf20c5c1c90396) (w 0x12d263bc119060e 0x22d447c85111492 0x1a7436180ea9493 0x1b0e07b8b7481d7))) (q (q (w 0x21ca5bac5cf10fd 0x7a44004c798b9e 0x7743e84c7b8fa6 0x26020eecc7b03aa) (w 0x15ea4c0c2ff0702 0x47c075447b88f6 0x1a0a075c1150232 0x1eac31f4c7b8a42)) (q (w 0xbfc5a483e68f57 0xf40904b49877e 0x1352090c33b0672 0x70a63ec041008a) (w 0x14fc48541c3840e 0x14f44994c7f821e 0xc043424c818a72 0x127424d844a8d0b)))) (q (q (q (w 0x158c227855e9907 0x2f6e1e18bda990b 0x321e036825d0505 0x14dc4b381df1425) (w 0x1bec12a4c898786 0xec3554c8b8d52 0x65406b81b10366 0xec0d940d781ca)) (q (w 0x36460f81750362 0x11bc22186e101ae 0x1ba42af8563190a 0xfa439a89010e5e) (w 0x258c34586591912 0x14dc1e1868d03be 0x35e2d083528077 0x1f12072c0e31425))) (q (q (w 0x2cb43e641958b0e 0x77c1e1803b0363 0x8ac35486f48077 0x1f1626f88f28deb) (w 0x14ae295850316a1 0x276a596c1150f39 0x9442f883c90e46 0x32262ed89328e47)) (q (w 0x3236141802504f9 0x1602647c1cf04e9 0x592648c21909c2 0x13520b2c13318fa) (w 0x1bd263ecb53085e 0x6618e831f0032 0x18dc13084290b79 0x324e16185f48deb))))))) (q (q (q (q (q (q (w 0xd341a8825713e5 0x39c54249f38c6a 0x2a1645a894d0a26 0x26fa5d6c37f1759) (w 0xc40b64c958816 0x2fea64bc417004e 0x45419d4bfb8c72 0x43c2624c9985fe)) (q (w 0x9242dc4c9b8a7e 0x327e31c8194993b 0x2f22650c0450859 0x14c405b4bc98852) (w 0x2fc0b640b78ca2 0x14ec5064ca382d6 0x54229dc689113a 0x1b540a84ca581c6))) (q (q (w 0x1c6c3698b9c994f 0x31be34a8c6e973b 0x1322654c1150e0d 0x10645324cab822a) (w 0x4144504a6586ae 0x32be0188416995b 0x30562cc8c150b2d 0x28ba658c0f302c5)) (q (w 0x6c0754a2f809a 0x22c06740eb896a 0x11b623689be8117 0x1c9c46789670671) (w 0x10b24b3c7b10f4e 0x75c1f54cb389be 0x259426b4cb58786 0x32e6096834c996f)))) (q (q (q (w 0x1c2a65dc1410699 0xf9a65ec37706fa 0x307c60849039206 0x199c4c882530bde) (w 0x276c3448913063e 0x22b4467894d116a 0xbfc1f3872f0e62 0x30461c08651077e)) (q (w 0x272a60fc60d069d 0x2f145f749cb8a12 0x32fe0f883ea97df 0x330632985050cc9) (w 0x25960a0896509b9 0x24a2661c051085d 0xf5465d4cc585c2 0x331e071896a9977))) (q (q (w 0x1e1e46088c30f0d 0x23061df8115122a 0x1994461ca2d1445 0x4bc3cd8b52945b) (w 0x89418e4cc98406 0x332e20684b8844b 0x53a655c5311955 0x28343434ccd8212)) (q (w 0x33461828338999f 0x334e29a85ef0d0d 0x3356071840d12d5 0x2cbe2068505165d) (w 0x1c3a24cc74b0931 0x1c3e174805f00b2 0x28ea05dc0bb15c9 0x199a126c705049a))))) (q (q (q (q (w 0x10ba3a5c65506f6 0x10244af4cd797f6 0x336e283856499b3 0x337612a86af0df1) (w 0x292266fc3d50809 0x14845d94ce1894a 0x11bc4994bb38d26 0x32c60398cb088df)) (q (w 0xc72671c11f1475 0x1adc1f389db04e6 0x482139c7370e4e 0xc4454646c98d92) (w 0x2ee60f98bb899cb 0x339e5d686011401 0x13d266bccd709b9 0x11d629e84c308ea))) (q (q (w 0x199a389c71305d1 0xe8460b4ce98bba 0x2c5401780fa982f 0x12946654b119622) (w 0x33b6327868699d7 0x1a2232ac6550ccd 0x10c40a84cef877e 0x5ec0e04431898e)) (q (w 0x129421884b899e3 0xa36146838c8863 0x33a21c6c41b0885 0xe7c2cf4ce9870a) (w 0x3d44ab4cf381ea 0x19561bc865499eb 0x26fe207841b137d 0x33de1d08693080d)))) (q (q (q (w 0x16f2679c20d19e5 0xf4c14a4cf984d2 0x33f61a88cfb879e 0x33fe110837d0649) (w 0x110a1e3c659078d 0xf1458c4d018cae 0x19641ac868a9633 0x1da420d86c08cb3)) (q (w 0x1612229c4530a2a 0x14143a245158e06 0x148440747698a22 0x107c4df4d0390e6) (w 0x46405e49bf8816 0x3416315859c817b 0x902575c11915d5 0x8243f54d078bca))) (q (q (w 0xd32475c8eb0fee 0x18bc4544d09827a 0xeee1dd87089153 0x1f6410281fb0fa1) (w 0x30c617f8c308fb3 0xff2685c2570ed5 0x2492686c3d7124a 0x24942024d0f872a)) (q (w 0x2f4c11882849a23 0x314c32e8c409a27 0xbac1d58925128e 0x310631683a119ee) (w 0x101c20083cf1249 0x2b1c492891099ef 0x722488ccf7072a 0x26e095809b1842)))))) (q (q (q (q (q (w 0xf9a610c0e30fe1 0x6618e80190532 0x34561bb837d0e11 0x345e3fb80e31085) (w 0x131a68cc1ed0fa1 0x29643fe4d1b883e 0x1fa407387ee94b3 0x47c68d47ef8dfa)) (q (w 0x7dc0ff87d09a37 0x200410587d283ff 0x8d45ee41ff83fe 0x4c44a04d1d8c5e) (w 0x347e08a84309283 0x3486317823514a1 0x348e1ed83d90529 0x349610a83a719ed))) (q (q (w 0x112a66fcd0f19bd 0x1ef43f84d0f8a36 0x3c407c800a8f7b 0xc72694c7e91a4f) (w 0x2fea695c37d044e 0x2a7c14a4d2d8622 0xb1412a4a9f8736 0x34c612f8c0c9a5f)) (q (w 0x11e0e380470389 0x11a686c17b1a19 0x3102023cd0d07ae 0x22ac68f4c418d26) (w 0x1ea43d386d511f2 0x9746844d1f8f62 0x337e66f8cf69a13 0x337a692c6931a49)))) (q (q (q (w 0x58a66fc6930412 0xf5a699c06d0256 0x31142038d3585e2 0x2b0e4928ac2988b) (w 0x95269bc3a5072a 0x103c64a4d39858e 0x4dc09e800a992b 0x35407086aa9a77)) (q (w 0x34fe1cb83309a7b 0x6526a0c3db12b1 0x65631c8c19140a 0xa526a1c2a30639) (w 0xf9a521cd231486 0x28ec3b44d459616 0x12d406c80e91a8f 0x91c13e4d498972))) (q (q (w 0xa7c1154d4b991a 0x276c69c868c9a9b 0x291417583929a73 0x80c0b34cf799ee) (w 0x31642de4d4f825a 0x354650285b898b3 0x354e10784e502cd 0x35564008b631041)) (q (w 0x355e40680dd0fed 0x278a6acc2dd1409 0x356e1848a5519fa 0x2afa6aecb5b0ed5) (w 0x142c5a74d5f821e 0x35862528b4f96c6 0x235e328838711ad 0x2fc002813101f5))))) (q (q (q (q (w 0x35761848d5c81f7 0x319a6b1c1f718b5 0x32841414c678d1e 0x35666ac877e9acb) (w 0xd4c30f834d0b42 0x8c44bf4d678c6a 0x14cc0ef8b709ad3 0x5e461c832c9ad7)) (q (w 0x2a61cc30d01e2 0x2e8c4504d6d80da 0x35be08a8ba38a62 0x23e4369875f0861) (w 0x2bf26b8c7210e4a 0xeb453d4afd80d6 0x35ce2f2829494f7 0x302c551897f0529))) (q (q (w 0xa0414282cd0732 0x35d620e88ba9817 0x19a2108c21107f9 0x4ac46e48c39186) (w 0x142405b48dd80da 0xa541858b64816f 0x26a42cc4d77872e 0x35e638c85989353)) (q (w 0x35ee07a83970651 0x2f426bec4e511e5 0x187c2dc8c5905a6 0xeb46bb8b6504b6) (w 0x288a5b2c22d0c52 0x218c2858b6311f6 0x166247dc4a51026 0x35de1948aa50cf2)))) (q (q (q (w 0x1d82605c2351815 0xeb45474ca7994e 0x3744078a8f92da 0x1c626bfc62901a2) (w 0x1c662ce85990062 0x36063088615065e 0xca4185822d0529 0x36161cb8d83865a)) (q (w 0x112a57ec2f315f9 0x20fa28fc5190a3e 0x20fa402c805074e 0x20f641e81151746) (w 0x232163c2c70d11 0x5f4225483f8936 0x362620b89c29b0f 0x92420c899b0f3d))) (q (q (w 0x1c9c455833f171e 0x1e7e08a87570e9a 0x33da55ac4e51569 0x36045014cf7842a) (w 0x2a8c38c4d8b846a 0x35d25d5c2351756 0x18a46c54d7583c6 0x24544db8a109b17)) (q (w 0x3512508c53d0836 0x1640a84d458782 0x363e2f680fc9b1b 0x10c26b3c25f1acd) (w 0x1c6c45586d312b6 0x97c62c44318e2a 0x364631a858718b3 0x16724f9cd2313e5)))))))) (q (q (q (q (q (q (q (w 0x2a6c9c6050c22 0x39c6b04d9593fa 0x238e25288e29b2f 0x28326ccc2cd04dd) (w 0x231a6cdcc8506fa 0x2e8a299c533077a 0xfe402348c7820a 0x34340d3404785e2)) (q (w 0x31820d3c2f107f2 0x3522630c92507e6 0x26d4261841b137e 0x1f1c3e4850511f2) (w 0x14fc46981170236 0x2f3a469cabf159a 0xd5a468c99111a2 0x2afe12f819507b6))) (q (q (w 0x316242bcab110ad 0x4545344ab18c6a 0x75c1de88b098b3 0x367664682469a93) (w 0x367e4398bbf0ff1 0x2c6a6c7c4191b1d 0x6d434684710596 0x1d843af86ed0f96)) (q (w 0x1d946b588a1089e 0x77c5748531094a 0xfcc643444f8786 0x2340d344719282) (w 0x121c2a984470a36 0xfcc0238d0d1242 0xe9c68982f105ee 0x131a023c20d1962)))) (q (q (q (w 0x2eb425c84b708a6 0x1c944a688f90ebe 0xbfc252833b0e42 0xfce3c088a0834f) (w 0x27c434685ad1a71 0x27ec229c8ab119e 0x154e3bc876f0e4e 0x1a844fd86f908a5)) (q (w 0x1d5c3a682290e4e 0xefc25284b912a6 0x114e5d18119023e 0x1d5a3b2c639157d) (w 0x108450b478194ce 0x10b42e0442184a6 0xec1be844e9283 0x1cbc37481b2889f))) (q (q (w 0xedc1dd46e982ea 0xe541eb8d10876f 0xeee1008c45074a 0x69e29c83bf034d) (w 0x25f41d382eb128d 0x1d8435b88a692a7 0x2cb445083f307ca 0xf9608a82ff01c6)) (q (w 0x285e28581e514d1 0x2f72534c6571929 0x114a55fc21f0812 0x343a229c531081a) (w 0x34d42004b1b8a46 0x19fc5068cec988b 0x229c52f8375053e 0x1d843af86b70f96))))) (q (q (q (q (w 0xf1428085030a0e 0x14c41f989e9098a 0x321e17f80e3094a 0x1d8433f86b71439) (w 0x12944f484c50a02 0x31142034a1d81c6 0x33b61048d37188b 0x1082622c2091889)) (q (w 0xb3c4a34421823e 0x34363188d7c928f 0x319a687ca0910e9 0x12241ee4c67874e) (w 0x266a1eec5f7090a 0xb6416e82df09f6 0x18d44294d118bf2 0x2a32689c6451412))) (q (q (w 0xf746884a8d8c3a 0x315e62b8b4a9a23 0x17944bf8b211471 0x12144958a4302f2) (w 0x4b42c385f70912 0x10b416c899a9257 0x2812495c92b0bf2 0x9a45c5834d07b6)) (q (w 0x100a495c12d1256 0x20443f083a705ea 0x7bc643865d076a 0x28743dd8a17039a) (w 0x14c42528115165a 0x329c450440381c6 0x1064124899a942f 0x2cb66538c06943b)))) (q (q (q (w 0x43c29f81cf0f39 0x14fc1e583f2990f 0x319e3128c6687e7 0x38c2988067142d) (w 0x34d635b8324994f 0x218a323c4e50c8d 0x10d45c747178e2e 0x1d3436a88ab02a2)) (q (w 0x34de20684b90eae 0x171469cc6311109 0x3645344d6b8e2e 0x26b425a846b1782) (w 0x140422582530b4a 0x254c291851b0682 0x1d6c409882711f2 0x26ac17f80870776))) (q (q (w 0x362c20e884910aa 0x173441b87fd10fe 0x18d431284a51a72 0xd066b586910e2e) (w 0x19343fe84e510ed 0x11921a0c6910682 0x100c42384658742 0x18c442986910c4a)) (q (w 0x37469b44038c6a 0x100c43a8c671022 0x183c2528853022a 0xd0438b86350c62) (w 0x34e2201c5c50b12 0x73445d44b58b9a 0xdd41da85ab0802 0x10c418f8c99067a)))))) (q (q (q (q (q (w 0x38c08a82ff1ae2 0x1a4469c863510aa 0x21121a0c7170682 0x24c2218c69108ca) (w 0x20dc21888490742 0x12d41a086150c4a 0xd0643187170806 0x47617f811d07e5)) (q (w 0x18ac2cb8d070b39 0x100e10f8bdc87e7 0x16f2218c3411111 0xbac1ff404d809a) (w 0x21ca232c19519f6 0x20da25ac8310ba2 0xc3c606451b955a 0x169649282828a47))) (q (q (w 0x35a44928a5704f9 0x16ae2c38c53046a 0x209c08e846510a9 0x1ff42c383bb1ad2) (w 0x16ac5ba446596ea 0x20dc61184651092 0x49c39644658baa 0x47442a464d99f6)) (q (w 0x209c5e8800b0c9a 0x21241dd8925191a 0xe541d28a570ffa 0x20dc2328c230742) (w 0x209a1cac4310baa 0x261c45043bb823a 0x11c4326800a88cb 0x11e095804688e3)))) (q (q (q (w 0x140433b88f913d5 0x31c45081a50eb6 0x12fc0768c2f020a 0x209a095c62b094a) (w 0x2154036811d008e 0x269c09584710016 0x14c41a084bf041a 0x161c6b4869310ee)) (q (w 0x156a023c5ab1092 0x142c47c84330ee2 0x14c42528a01010e 0x204c1d38046810f) (w 0x21dc2d58849010e 0x2dd427388370ffa 0xe5434985d51846 0x11e1a084bf0862))) (q (q (w 0x21e100812d1579 0x16f208ec2d31449 0x4143ce412b9aa2 0xd064888959039a) (w 0x209a1cac11508c9 0x349466f8813190e 0x297c6a688a688cb 0x16ae68f863e88e3)) (q (w 0xc921a0ccfb0681 0x14c468b464d8f86 0xe560a585ab072a 0x16aa33bc5cd110d) (w 0x35a41a045ab81c6 0x2dd442a8587032a 0xd062ea88371846 0x14c442a846510ed))))) (q (q (q (q (w 0x212407185ab0682 0x11c21885d5106e 0x4742fb8d648683 0x1dfc0ca8c9f04be) (w 0xe5441b858710aa 0x10c42ea8c2316ea 0x11c25f83410d26 0x20dc5d5887e808f)) (q (w 0x173c2ea83a10c5a 0x249a023c0470862 0x218208ec95f157e 0x4145d843418b92) (w 0x11e0238862872b 0x1ba206bc63901ad 0x1b745a689bb0596 0x1aa40018b2b0e12))) (q (q (w 0xdf41bb8ae90236 0xf0c01d81df089e 0x3640748d970a62 0x10c663582948597) (w 0x363a232c5c70ff1 0x233c48945ab8492 0x1c5e20e893e8dd3 0x35ca3cec12d02d5)) (q (w 0x348c21848538cba 0x285a218c6830bca 0x2dba02bc11300ae 0x19c5a248619a22) (w 0x1462b48a183e2 0x19fc42986809177 0x14cc41348538736 0x105c1f9453390aa)))) (q (q (q (w 0xfca498c00507e7 0x1734442493f800e 0x261e41b89d912a7 0x12340858c950d71) (w 0x329c02b852b02aa 0x14c403381f11142 0x7dc4954057894a 0x218446388548217)) (q (w 0xf8c25f81f70216 0x42e43b8b6f008e 0x184111840f003d 0x233c35f86a90106) (w 0xb8c34687090a0e 0xdf41bb8b5105ce 0x2d341e1811b022e 0x209c01d81df089e))) (q (q (w 0x14c45b785ed0216 0x174c43f8d971026 0x21dc02b87fd094a 0x28a200fc953008e) (w 0xb2c4a988270216 0x365c409801f14b2 0x261c347804710ee 0x1484429401f906e)) (q (w 0x7e00f884880af 0x12ca030c2210639 0xc7a041c0cd09fa 0x33617f83bf1206) (w 0x27404c82df1281 0x2760168af68133 0x30d208bc6330f89 0x18dc5a3411b8612))))))) (q (q (q (q (q (q (w 0xb9e31d89648597 0x2f227ec63b196d 0x18ac02b40bd860e 0xc1e2a58cc880af) (w 0x360204dc0090135 0x4346a4452b8c0a 0x1afe3178baa8d73 0x10c204cc2d70131)) (q (w 0xeb449d44318c56 0x12b405e48538c5a 0x231e0fc8afc817b 0xc1a495c38b1509) (w 0x112404d430789c2 0x25063498cec8137 0x10c24b2c0dd190d 0x19c57f44318736))) (q (q (w 0xeb407a8922930f 0x27ae3478ad29377 0xf9a534c5c710e5 0x24bc42a48e791ce) (w 0x189425f84e9150b 0x21544f5814b155b 0x2e3c4df84b8957f 0x23e445688ab15d6)) (q (w 0x285c36786cd0a72 0x2afc1df8115130e 0x26fe02384a500ce 0x204a47dc8fb10ed) (w 0x285e2528877169e 0x12fc53c84e919ea 0x23b255fca29008e 0x221429881eb0a16)))) (q (q (q (w 0x33d425288771026 0x11c4df8abf0ffa 0x27ae4f588ed90aa 0x1a3c4f58c630fe1) (w 0x21fa476c9bf11da 0x42c41348fb91f6 0xabc5148a1713d7 0x11c4df88ed0ffa)) (q (w 0x21dc38b8884957f 0x1c5a57bc0470e2f 0x1c5e02388ed157e 0x1ff2476c5c50ff1) (w 0x1c5c55fc68f18c6 0x1c5e00f8837137e 0x185c32e8d690529 0x69c1f249bf8862))) (q (q (w 0x34da0d3c1151746 0x36421f2c115094a 0x55257ecd670262 0x13a25a2c1ed00ca) (w 0x18945424b478d1e 0x1a3c6328854950b 0x189425f8a8509d2 0x10ec25c4b4f8296)) (q (w 0x4542528b2d0877 0x2cb44ec8846965b 0x2114421879f0d1e 0x69c1f283bf107a) (w 0x12943308b4f066a 0x32b20d3c04707c6 0x215443b8d670a62 0x344c455868f110a))))) (q (q (q (q (w 0x129466585c50e9a 0xa3c4df479f8c4a 0x2e04413812d13e6 0x23e43b784b9086e) (w 0x26b43ad88ab0a02 0x2bf4442841d111e 0x21dc2988d611026 0x21fc02384a5097e)) (q (w 0x1e7c25f8a8509d2 0x31943f8443790aa 0x2a1421b868f09ca 0x21da21bc1a70c4a) (w 0x9c421b884908a6 0x42c50b4453808e 0x21fc43b8533110a 0x42e19a80471092))) (q (q (w 0x1f2c4fd85a90d19 0x27c43b0875f0e4e 0x107442488770a62 0x11c21b83bf0216) (w 0x42e0d387fd08a6 0x1c5a0ffc1ff10c1 0x42e0d38abf0216 0x35dc324815f168d)) (q (w 0x302c11a8d8b0a56 0x29ec409415f8c4a 0xa1c2f08593043e 0x141c38087930bea) (w 0x106c21985fb0ab6 0x26ac4b189130d1a 0x103433085311ac2 0x1dc43a98783119e)))) (q (q (q (w 0x11c1df85c511f2 0x1294665874d1156 0x1e7c1f287fd10ee 0x69e25f815f10fe) (w 0x1e7c2e283e50ff5 0x21f46ba880e87cb 0x25b41f288510ff2 0x2b4c6318a090c1e)) (q (w 0x57c0d3868f1406 0x12fc02387170216 0x31b4203410b8c4a 0x42c44441a78cfa) (w 0xf962e988388217 0x10ce6918ab31485 0x10de44385c51101 0x255c229c0dd1025))) (q (q (w 0x142c5b8459381a2 0x12942c987e90a62 0x1fa22c9c0d112ae 0x355c2c981eb03e2) (w 0x35bc42a4593820a 0x255c2c989e28b53 0xf8c31280d10c6a 0x16a40234593808e)) (q (w 0x7c43b85930ffa 0x2d8c40945938216 0x285426288ab0ede 0x41467a84a5097e) (w 0x11c1f189e3025a 0x16a606886250c6a 0x14fc1e186eb10e5 0x2c41081d30236)))))) (q (q (q (q (q (w 0x4c409685a9101a 0x33d44f18105024e 0x344023801f07c6 0x164c31a86250216) (w 0x2d8c0ff8d548b53 0x1f2c39b89011772 0x2dbc2f6868d0f9a 0xabc0828af713d6)) (q (w 0x12fc42a83bf0f76 0x20dc023853107c6 0x164c2d488771126 0xf961f2888083ff) (w 0x1fe20ffc1ff1111 0xacc19b45939afe 0x1b143408b170cba 0x1a3c290896d075a))) (q (q (w 0x9141018ab8866f 0xcbc52a816d02d2 0x15b447986150eee 0x2a220b4c62509ca) (w 0x12fc0b48a0701ba 0x200a2b6c0d1066e 0x5a42b687ed01ba 0x42c0688337097e)) (q (w 0x2a3a0b4c01f03fe 0x2b4c3de43378c4a 0xcde34780d1066e 0x9242be81cd1331) (w 0x16dc2dc847f08f2 0xefc033844b0bee 0x45429080470d1e 0x183c30b86c512a6)))) (q (q (q (w 0x15f22b6c68f12da 0x7f42a681ab107e 0x16a622582af0fd6 0x15c2d4856d106d) (w 0x1a0411d823f0bc6 0x14841d686c5162e 0x114c3fe456d8d1e 0x34419b856d08a7)) (q (w 0x5a400f81ff0216 0x7e0ff868f18c6 0x22220b4c2190665 0x2d0439d401f803e) (w 0x42a0ffc3bf0be2 0x113c413433394b2 0x22146b38105025a 0xccc00f885510ee))) (q (q (w 0xc445464337808e 0x32c44f9800b1ad2 0x113e0fb8d63025a 0x14bc1e38d9b0d19) (w 0x209c1e181df0076 0x1d7c3b787cb089e 0x204c29889ab1156 0x171442a887f10ee)) (q (w 0x3442528337083a 0x39c0238333003e 0x154c2b143378216 0x1f8c37d81f3092e) (w 0x41408f8bb50d52 0x21dc29985311746 0x3a41df833504e2 0x34400f804701b2))))) (q (q (q (q (w 0x212419983370216 0xcdc3478c62866f 0x35bc43b43338666 0xcde55680470ffa) (w 0x221453d89bb16c9 0x12fc0af83e311f6 0x7c1998337008e 0x113e2e2887e866f)) (q (w 0xccc25f815f066e 0x374408415f803e 0x17142c943378ff6 0x280c307896d066e) (w 0x28246c5810b18c6 0x7c199815f0d1e 0x6200fc8890c4a 0x1c84456894d0e5e))) (q (q (w 0xbfc6458d1513f6 0x208a00cc6a9077e 0x20d2085c8190ba2 0x57e2dd88330b86) (w 0xcce41885cb10e9 0x1a3219bc5d5106d 0x14c44d589670b56 0x14be3d388cf1156)) (q (w 0xdfc4af83550649 0x18fc3d886b701ce 0x14be1df852e86ab 0x14ce308861f06a1) (w 0xb7420c83950e59 0x18e41328a250b7a 0xcdc00f43958b0e 0x15b648d88748aa7)))) (q (q (q (w 0x17b41ab83b50d19 0x4142de80fd0c3e 0x233c4d584c50832 0x164e29886391156) (w 0xaec00c45a9974e 0x169e2d384c28033 0x97c00f84a50b51 0x182433f45a98aa6)) (q (w 0x2dd400f45bb8c2e 0x178616e81948ba3 0x21dc00f85a91845 0x17ee07187fa8b53) (w 0x161c6b483950329 0x6562a985d1003e 0x18fc252852f10a9 0x21dc00f80470b52))) (q (q (w 0x308a1cac01f1846 0x21520cac01f032a 0x17443158195023a 0x6454f411d803e) (w 0x209c6188521041e 0x1dec42a881314b2 0xe542c48271094a 0x168c31f87b10e4e)) (q (w 0x6541aa85531ad2 0x11c2e885870c56 0x3a406c80d1003e 0x7c6118849023a) (w 0x7c66c8d1c8033 0x4762a985d10032 0x6560688c0510a9 0xeb419882fd1735)))))))))) (q (q (q (q (q (w 0x1ff408a80dd1026 0x34402382350c56 0x154c2e88019032a 0x7c31f87b10e4e) (w 0x1cc6b64047823a 0x154c02381031816 0x7c61180190ba2 0x20c42e988728033)) (q (w 0x40e448814e808f 0x5f40de8c830159 0x7220cac1a3023b 0x101a04bc54d012e) (w 0x1dfa0dec401128e 0x91a1aacab1009e 0xe5613e8c8d0566 0x3172297c2cf0529))) (q (q (w 0x9f22a9c25f0c72 0x243c2af45a98566 0x3f42d08a648ba3 0x229434383b50bda) (w 0x18e429885930bfa 0x16e22c9c8cf1156 0x8bc5fa46c59ab2 0x4f409b800b1a46)) (q (w 0x17862f08c9e8dd7 0x47604281fd0239 0x14e4255865709ed 0x13cc36c81728957) (w 0x13ce180831e82e7 0xed42e0861f1819 0x242c45284190bda 0x22ac46784c50992)))) (q (q (q (w 0x294c26144198c72 0x13de34688a50bda 0x13140d7819102e5 0x95425680bd0df2) (w 0x16402f83591916 0x2bfc0a78b99058a 0x1adc4558c99067a 0x1e9c3d787270daa)) (q (w 0x45417f863f0f62 0x5ce2568c8a817b 0x32ac38385ab1215 0x13141e481728323) (w 0x4544558c250e0e 0xc9414c83ec82e7 0x233c0c841af86fa 0x64629881151156))) (q (q (w 0x20a201fc03f0991 0x175440a43ed8f4a 0x13c1a644ad9006 0x16ae19b88888993) (w 0xe9c34982150379 0x1c1c01f8172837b 0x276201fc8ab022a 0x92c4ed41738d22)) (q (w 0x49c69645c18792 0xbee49a82fa8caf 0xe8a36cc0930159 0x18ac5c143a38bb2) (w 0x89648182248e03 0x101420382d5158d 0x184c310834e8e0f 0x1d4e116832a8e2f))))) (q (q (q (w 0xf86147829107c1 0x217a326c64d02a9 0x296c4c3477b8b9e 0x1e4e4a988368f07) (w 0xfae1e082e307d5 0xad605882b516c1 0x1f8a3cfcc171009 0xb242fa47bb892e)) (q (w 0xf3434645f58d0e 0x101416d8ac6879b 0x1d410b80b3080e 0x4b45da421785ee) (w 0x1a1e40387d11002 0x165a08cc11919c5 0x203a22ec45f08ba 0xf3c29145978b9e))) (q (q (w 0x17f444745238b4a 0x233c455864b0a7e 0x1ef617b8a6c8c97 0x1c32401c8f50f4d) (w 0x20e2386c2e90d4e 0x1f42402c8810b8e 0x20c2407c1eb03e6 0xddc18e48318ba6)) (w 0x322c37c82290d5e 0xcec08f8d2b04aa 0x1c9c35b89db15d6 0x11f85fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(12,2072663),(15,16979525719),(20,1121527164602957921),(29,436884902009806879),(31,1022569303526504009374862876676),(35,125359359328352),(36,113260906021007),(38,9076838540037124710535),(43,9445872502354197463197),(46,1261030437799796741),(48,11363464594523139973161),(61,9003042556543501901988),(62,92369178460297),(63,98966516727957),(65,14363025563),(67,9445602261084432228505),(69,4259781443474712086255924619149459),(75,68009715161141307633746065),(76,74357461319992923332534415),(77,67103020661321796974485639),(78,108313439338637),(79,1121499673590669476),(91,68725987008567),(93,6896247072202693959308869023875076),(94,299612320325443395514253123604),(96,1121531562246447257),(102,2398346975800010866708),(107,1071983717189468310),(114,19647332235247982129446937),(117,6896247072505958544485488479363093),(125,824244503850426503),(126,130857387475110),(129,1589788262325731348),(131,1261025489930362899),(133,1026913084621398046),(139,139104932864215),(140,1787976884513071108),(141,1031424932129742981),(142,557121078272726585324201902213),(143,71946534327728328561881216470743367720),(144,6288235297788053268561628361850898),(149,1108012517094178982),(164,7896021713497137275014),(174,192970331111500),(175,126459139391609),(176,53199193175658590463164552),(178,67103352950413652806238343),(180,633901773084934039686385827993),(184,10404368998033204142103),(185,139104932913345),(191,1121530463137751193),(197,4503234731298638596562915014361230),(200,15238050989730165088281),(201,11363649242107861958661),(202,37388999907752435458521975505206476936),(211,5192923331761572794904767146459296),(215,96725429056282854917668884),(216,1724914395572043808),(221,11806208974137992675345),(222,9335151503315935174813),(225,68010268423848631332905102),(238,711654512695975969),(255,3800452653286959759407),(264,7121298999746992775313),(267,77380587444692400922108049),(274,250083535267882063511752671273),(286,1387137825643986969),(294,143617668984422448746939432964),(313,1072075721353374567144484126761),(314,247727118711250969),(326,37479061866046405432672284),(343,5838921759),(346,515044718533180521813973803150),(355,1720442132025958439),(357,8523395679381877997718),(371,8191322751510859006111),(378,106115355779217),(381,864796143695151248),(387,1040455223410417817),(396,1535760461839237140),(397,1866130252360779871084523250941964),(404,103366241058964),(409,1035951070872805472),(411,1376377),(416,126456723087424),(422,104465886920854),(426,75264155684703895750516887),(431,1270082716897075218),(432,126941712344346214680379418),(440,9076897086833086128283),(454,1837518131829506119),(455,37478951172067865758367772),(457,106115557081245),(458,8744783610621226983590),(459,103915996954781),(460,139100905971886),(461,139100905914525),(465,9003042556540749717573),(469,1153060604975915181),(475,1819489987813892140),(477,86867257516085),(483,210013029621791),(486,1720435537103675423),(491,106115691282591),(494,591805161882311353947127013526),(496,105015575683230),(498,136354744041592),(501,1441187618040913952),(502,136354743959582),(505,76473007717336732327542916),(513,1099005318040944677),(520,229256563826765),(524,124830114095222513684111382),(528,3800421137435417001991),(529,15053002578593220976646),(531,74357129229057803783684231),(536,626473226191728011716364329117),(537,549700692145356836058130727057),(539,136354878750840),(541,186922479812617),(545,224306412503116),(551,1867879),(553,10470227989),(558,1099004218328096973),(562,1026904284836732952),(566,28715308994614063085436932),(567,33551012273072582468943916),(568,762659319474222659128772468740),(570,14094852772111974023247),(573,9445746396616225054880),(588,3542180230654153293840),(597,1891562427138105370),(598,136350717411356),(602,1026943871618064480),(605,227805752716839498075793948684),(612,896320791733649543),(616,1400667318371532822),(618,999917878962077846),(620,9187514495383337353363),(621,11363464594523139842073),(629,614092616688596178394959511687),(631,12986944727088527310875),(633,1387141674538803220),(634,210015110414430),(635,7748727293939270622022410609287230),(637,554661822473859659052858130574),(638,8191327264456335212694),(650,3763586205431351590988),(653,15302197369),(655,123709890871453),(657,8523265057398552051848),(661,135805055443108),(663,105015844151468),(665,124807321936022),(669,7748189990480797316849609201778719),(681,8523413693229625057414),(688,2629943),(691,76473782561664169179316385),(693,74357239909522245437104278),(694,1035953273654157408),(706,222108194734179),(712,114852565098902885035974693),(713,15238051037014467027031),(714,68010194893611054185111712),(715,125354795540508),(717,129757741613220),(719,564567155771003225575670390932),(720,130857387319462),(722,869296994006646920),(723,12618072902607129206866),(724,1067449880321269926),(725,2031784),(729,68723033915421),(733,1153060608063275196),(735,9334921796642577686697),(736,1396146124611772457),(744,544988887534764064),(752,1040457420823257257),(762,115465919339354277517312063),(765,1035911484024463381),(769,1927607717301207090),(801,1153058410180960472),(803,9335174032859279663257),(805,1860043276791848991),(806,18135842811238431282331656),(810,1711436585125814331),(811,1040432130579177619),(812,210013029638203),(822,15385147558008279416877),(824,9187334333253817720985),(825,2793753),(827,136354877866025),(832,1153060608667254972),(834,1387141674538803225),(835,418470887030793752442518601744),(846,213856219611140),(847,8389042205),(848,216055242866692),(849,1878069770264805436),(850,1711498158918287452),(851,213858904293420),(852,222652312633348),(853,224851335888900),(854,7748447747163028619411),(856,68727597662268),(857,864776896871931929),(858,1031424932129906845),(859,3547445),(860,292764215905869849),(863,125906699329705),(864,213861052039244),(865,7969808679346279424133),(866,74357461319980279485767846),(868,51509329277412593564895366843241381892),(869,153387912511564),(872,3449113),(873,3514649),(874,3547417),(875,3186971),(876,62870046294216368882516103),(879,3318043),(880,3350811),(882,3514653),(883,3547421),(884,1860053722622074935),(885,69822513563232643100893320),(886,3547423),(889,3252517),(890,1040455773166313607),(891,3186983),(894,98966515687445),(895,136905708208309),(896,1139540463600836772),(897,222657145061452),(898,217707194990636),(899,9445872482559699771552),(900,222105241501740),(901,224854020571180),(902,2140043014223769698320),(903,121332028120386471392262094857),(905,15089657353967874932752),(907,116011228913830),(908,1099004218327728277),(910,136905708208180),(911,100067639189659),(913,549495783079452719),(915,3547447),(916,1540287703248216083),(917,1026918033095172228),(918,1040435979809554582),(923,3547457),(924,216060880781411),(925,11437445232199360462895),(927,3449161),(928,218259904036963),(929,224307217989731),(930,217709342736460),(931,3252585),(932,1878068121400131634),(933,1711436585125765173),(935,4095636594410358423596),(936,4612235508164965400596),(937,9002857884217955950761),(938,563000534983155732),(940,1108016912255041711),(942,1107986125795221654),(943,3514711),(945,1945622115810689074),(946,69823915515787193500295318),(947,762589200042650530362150666244),(948,217711691669582),(949,106115557138606),(950,1026915284316102793),(954,563017029469511709),(955,73752887527039391577047177),(957,125357211459648),(958,1040455772025577638),(959,1040455772025577641),(960,1535756613347213337),(961,215418191521255943320585314324),(963,14130629346659406372886),(965,8523404687681248616600),(969,1884328),(970,1031423831812767891),(973,972865490711134341),(974,7969817686545936883848),(975,1139514613868953628),(976,14648255077280829849604),(977,9002835366219214913669),(978,125354929758238),(981,563017031751532604),(982,1040435979809603759),(985,125356540370998),(986,7785350250756039655556),(988,9445602264933125587089),(989,9664471121),(990,7121298999746523029649),(993,2531609),(994,1139547611433017559),(1002,92368640614409),(1004,725166955476254736),(1015,98966516727829),(1025,207266129887294),(1026,1117018063188721767),(1031,702640713217089569),(1046,119311374155873),(1048,123156577427552),(1061,1153060609539711191),(1062,7932964725840985636894),(1065,139100368904339),(1067,9150404802561927217239),(1089,138553766936645),(1095,1540287703718486098),(1097,1867944),(1098,37782510954674965541232662),(1099,99517413433477),(1100,1107989974220185750),(1101,846776247090651269),(1102,210015110283326),(1103,68725315657759),(1104,29319919473864321951539220),(1105,7674638256168252850309),(1107,1387141674270367769),(1108,8449478080004806123673),(1109,3383639),(1110,3383607),(1111,2547993),(1112,2287643992258695602198),(1113,1720443783642275871),(1114,3416445),(1115,37783433305411993916112928),(1116,563009333559541792),(1117,609138741169542762573115752581),(1118,544759509646406076895413289100),(1119,2810137),(1120,4612109404625479065625),(1121,4612235513113438994492),(1122,1396149973036736534),(1123,6383334645262242160775),(1124,864796143829500051),(1125,186923151450132),(1126,99516071190662),(1127,3383679),(1128,37782510945686460199043127),(1129,37782141965756894770798623),(1130,1139534413736370321),(1131,562995037760364564),(1132,227056533880894),(1133,9445872512251077689564),(1134,8302007703608214364295),(1135,562995037424820244),(1136,3137657),(1137,463926293265350743),(1138,2531613),(1139,1535763211222482992),(1140,1531292598286065693),(1141,869283245211238424),(1142,125354526957592),(1143,3137889),(1144,4058720597062372016160),(1147,3449141),(1148,3416405),(1150,544971293066657824),(1151,194071185047614),(1152,3514721),(1154,3449173),(1155,3025572302003441532948),(1156,9187491976835109216406),(1157,14094852763866106617878),(1158,3579082725450399875092),(1160,9445872482560169549984),(1161,1720442134173589559),(1162,1720443783441031223),(1163,2531449),(1164,544971293200875552),(1166,4058707070319363227680),(1167,418473304254869884976769581088),(1168,57429843203460139597349006),(1169,135802303979668),(1170,106115355779241),(1171,544965795038658580),(1172,1441187618577842208),(1173,229256563433501),(1174,1387138925356941332),(1175,136905573990583),(1176,76473007717336732327542919),(1177,3320765255823988736044),(1178,105565935476894),(1179,968374537145360519),(1180,1153058410180837559),(1181,1098981675319402643),(1182,9445872513898734166197),(1183,76473007717336732327542931),(1184,1139534413736255647),(1185,59848580340445931772117127),(1186,9445872513898734067869),(1188,1098981675453816980),(1189,105015844151461),(1190,3416373),(1191,1153060607593439420),(1192,121332028120386467543837097988),(1193,1884201),(1194,1071983718196240553),(1195,1139511323186667668),(1196,855784546259771542),(1197,3514709),(1198,3449209),(1200,8302007728899599098006),(1201,210013231210558),(1202,47830836420633),(1203,1697908740726382630),(1204,9335052421375286984858),(1205,1878038432035807252),(1207,1265564827779727392),(1208,7969862734086948462728),(1209,968358042658717828),(1210,703187724824897537175839735820),(1211,968374537145335958),(1212,824242854582861956),(1213,100615582834820),(1214,9445872482559699689625),(1215,1139536614974136484),(1216,4612122903329062166566),(1217,3121461),(1218,37783433305389451108917273),(1219,10330568524684251570196),(1220,1391681012522254396),(1221,4612100385331260874784),(1222,2398346975800010735636),(1223,1711436584387518493),(1224,208915598639164),(1225,208915598770236),(1226,37782326356633689086378022),(1227,1396151622304153638),(1229,1121523316177813670),(1230,869298093920936096),(1231,707149264137011332),(1232,86321931657350),(1233,37783433354935644885319712),(1234,4612235510912603635741),(1235,7969754636151019479173),(1236,76171329678278180971315364),(1237,1540284404713799750),(1238,436899747228860436),(1239,1387154318989631508),(1240,711652310518341665),(1241,4095636601008770613294),(1242,3449175),(1243,3137879),(1244,136905574113496),(1246,4501428926438655279142),(1248,2140029502323630850052),(1249,9298258017367942070468),(1250,1135037411916849288),(1251,41875671944170399535920279178701938843),(1252,963857191877664901),(1253,563003284097769497),(1254,37783433305410893599178784),(1255,1387141674270367780),(1256,1121496924677243028),(1257,1139531116677685405),(1258,1139536614974398628),(1259,1531277205123473476),(1261,1396149973036736550),(1262,4501442454832206561312),(1263,1531277205123080212),(1264,14021056788619290443796),(1265,74357940782199410422628500),(1266,1121520016703365301),(1267,9076811514592278274246),(1268,423388948346355732),(1270,141304157175905),(1271,2810167),(1274,1139511323186667653),(1275,563003285574303809),(1276,208915598770268),(1277,1396151622304178214),(1278,1107994922022486151),(1279,76473634987712128990462130),(1280,1531277205123276829),(1281,140754200477877),(1282,16040648878),(1283,125354526449688),(1284,140754200461543),(1285,92369178107928),(1286,4095641104608263618604),(1287,1153058409308528856),(1288,562997787479253047),(1289,19647332235247982129446932),(1290,117658348167263),(1292,869299744127836317),(1293,1153027619291390109),(1294,1121523316176773159),(1295,186923755470868),(1296,16712114228),(1297,186923755470930),(1298,1071983720276615343),(1299,140754200477748),(1300,1867817),(1301,140754200477925),(1302,4612235516962333753426),(1303,972869339471618183),(1304,604183958513105492054295412756),(1305,14021056788618216439828),(1306,1391681010508726292),(1307,1787959290313760772),(1308,1121526064957112516),(1309,218254266122244),(1310,73752444805181622010978437),(1311,140754200355045),(1312,9445602263833278390417),(1314,9445602261084499345565),(1315,609136019573621941037767655577),(1316,1878069772278186061),(1317,9076653868811292082326),(1318,1153027620096696465),(1319,186926976696388),(1320,1098981675453816996),(1322,1098977826827509908),(1323,1040433780048076967),(1324,12080840725),(1326,1585320401456857117),(1327,1387138925356941337),(1328,3579082729298824962073),(1329,186930197921874),(1331,1950087779065298969),(1332,1026943867255783465),(1333,10330424401798990340103),(1335,2629913),(1336,1445673074249875476),(1337,19647332181193240051105812),(1338,136905708314840),(1339,1396146124611698710),(1340,136904701681880),(1342,1540278906014556182),(1343,1261030437799796758),(1344,9445602264932722991264),(1345,10330415389651463372805),(1347,532369531816794499237045960839),(1349,125358687567913),(1352,1040435979809628310),(1353,62870046267194771252543621),(1354,7047444454062500708488),(1355,75564874335441879278280861),(1356,1108012517093875847),(1357,609134509597110200597730304150),(1358,103366240837765),(1360,14362140743),(1361,124807187701924),(1362,124806717800596),(1363,77380587521266241387331744),(1364,1040457422433755271),(1365,1153027618216861757),(1367,1040432131183132807),(1370,9187491964738669551769),(1371,1031423832416747653),(1373,79169199677481),(1374,9445602261084432236694),(1376,6494006103054195196039),(1377,77379554359466430687420575),(1378,1121500773102297223),(1379,139101174472878),(1380,1108016365720871110),(1381,68725315641373),(1382,1720443782971269151),(1383,125355601207437),(1384,1121500773102297238),(1385,140754199961781),(1386,1098981675319574661),(1387,373841655125557252),(1388,1531279404817424409),(1389,436893148883689497),(1390,3394507171931082637332),(1391,3394507171931082620936),(1392,436886549196644360),(1393,968373436358566035),(1394,25993897505195122300600324),(1395,4612122919274463871008),(1396,53332421361696),(1398,1396149973036507155),(1399,9076766464300138512543),(1400,193520556793888),(1401,3579091739246321729556),(1402,1396161518378606614),(1404,1720435537305067551),(1405,1720545485649223727),(1408,869283249304879120),(1409,1396146124611641369),(1410,1585335794821365792),(1411,7969961827575153287318),(1412,229256563884124),(1413,210014908588079),(1414,210013029539887),(1415,1396146124343336982),(1416,76471679358095995268432018),(1417,544953148775759880),(1418,1139516820879220900),(1419,77380587498732848476881044),(1420,210013029621815),(1421,139103053660317),(1422,14094897806459651350560),(1423,1441220604597854240),(1424,108312969494662),(1425,74357461157846294518423702),(1426,4990022472863264925714901640593543),(1427,210014103388219),(1428,4021840617514677665836),(1429,1819489987478298665),(1431,186925366157403),(1432,19647332235236435579551764),(1433,1445673074249859080),(1434,76473561164703735578198173),(1435,824251651548455047),(1436,4612122919274463854624),(1437,4612122918172804513823),(1438,222657614962764),(1439,217709812637772),(1441,119696643086575926579396640),(1442,1261043631469527057),(1444,2398346975800010866710),(1445,74357461319984127709347974),(1446,495449289687171103),(1448,3579091739247663906836),(1449,8523395679932774531204),(1450,4501501003276764282912),(1451,62870636662092569238446220),(1452,16040730798),(1453,9076667379610442653865),(1454,14020088513050138124341),(1455,1153058410180829337),(1456,515044718053547161499015979150),(1459,534844504831993607548247916688),(1460,7969961814378463568020),(1461,609136020865042665328319053961),(1462,114856402354971225879183420),(1463,1121527164602982497),(1465,131404995559591),(1466,1867897),(1467,65289927183388373549236359),(1468,972864940955279495),(1469,15436415097),(1470,972865490711117959),(1471,76473782561666368001245357),(1474,5903665252851260727429),(1475,1121526065091354820),(1476,52896666541324006669254792),(1477,9187519006128649724039),(1478,1035925232349929606),(1479,12617964804669589348377),(1480,77378373745324965554774164),(1481,3088695),(1482,554009278781251606),(1483,9224493560170953719986),(1484,1387141674270367764),(1486,11400326545377130127382),(1487,10330613566177009647636),(1488,1531277204183556121),(1489,436896996973273110),(1490,1535760461839351828),(1492,14315015698960621871108),(1494,1387144422915194909),(1495,544953148775776276),(1497,1139540463197888669),(1499,19647332235249081641074710),(1501,1121499673456427156),(1502,136904298922177),(1503,136904298733721),(1504,15385134050509878386741),(1505,1950087779065298964),(1506,9076798002144061571207),(1507,140754468937943),(1508,74357461301979076927676551),(1509,1261025489527685137),(1510,36876037950897827520856105),(1511,14093875475599671697463),(1512,792726454291079303),(1513,7121289985950399848601),(1514,1396146124410314774),(1515,1139545411805610156),(1516,11806208975238779346969),(1517,1441187618913247257),(1518,1099005318040944804),(1519,1139534415481462938),(1520,1441187618913443888),(1521,1396151622304178198),(1522,11437373174605322559513),(1523,138554371571901),(1524,136904701575349),(1525,77682819084264537685663913),(1526,56825417187140972093513861),(1527,74357424408491479600349390),(1528,8117436686676624883865),(1529,9076798003793396162710),(1530,1040432130579267720),(1531,136904567357623),(1532,7932955736241568268438),(1533,1040432131183288470),(1534,1031424932129833108),(1535,224306882388046),(1536,8301741982433502462088),(1537,75564874335441879278280851),(1538,1031424932129874068),(1539,1540287703248683030),(1540,16040706225),(1542,1040435979809603750),(1543,8781690634858308878470),(1544,4612149924926826389552),(1545,3320765255824324354092),(1546,73753182891143742128226472),(1548,1040457421293019305),(1549,563010433071169568),(1550,711647912471830561),(1551,1108020211259728038),(1552,819738698689454101),(1553,1884281),(1555,2793783),(1556,792726454290980997),(1557,792726454291046533),(1558,14020088513049064284205),(1559,74961665921310322167300244),(1561,1139547611432755381),(1563,562997786539450390),(1564,6936791010669057196179),(1565,815244452427899013),(1566,869295345141883030),(1567,10330361346455935025169),(1568,9335065917328211648672),(1569,1139536614974202029),(1570,9445746381770938720415),(1571,16040444047),(1572,1153058408234393753),(1573,1400686561704026167),(1574,604183958513105505248636518492),(1575,123159866687513),(1576,1531292599292977172),(1577,1031430430090764457),(1578,10330307299411780313096),(1579,609138741169542762573115752582),(1580,27808503953930704642056212),(1581,6752269527285920596103),(1583,1108020214481346726),(1584,77682560577619534850367654),(1586,140754200461495),(1588,1441187618913255455),(1591,136904298913985),(1592,563003283762225172),(1593,7969754636150751002757),(1594,13691822245),(1595,1396163716931960851),(1596,125359358943328),(1597,76473782561670216627486877),(1598,67103352950438941372235908),(1599,14094852763865636397081),(1600,3505273228957730586668),(1601,123709689569425),(1602,1585320401457225760),(1604,309517956776577237110430744620),(1605,30829305680793252013326340),(1606,96768366002309),(1607,247727118644125721),(1608,77379554481079565961142425),(1609,1648378493358686257),(1610,405366852047486982),(1611,972889682919817369),(1612,11437373172956055117849),(1613,1540278906819698713),(1614,1108016365720846375),(1616,117661570228361),(1617,972865490711109768),(1618,1261037034399776776),(1620,15237433991081509568537),(1621,12618009843414642122777),(1623,13691822229),(1625,9187491977934352736390),(1626,1441187618107940889),(1628,855784545655709849),(1629,968380035039019167),(1630,1842007985816510510),(1631,11806353092076257017881),(1632,208915598770267),(1633,126457663250599),(1634,1441249191900143648),(1635,1878038432035807257),(1637,186923755388948),(1638,10330424396850718212115),(1639,945823066051981443245023903788),(1640,1396149973305188390),(1641,1720442134777831503),(1642,1878056573977665561),(1643,40878264097695866861752284599723147398),(1645,1585320400517701664),(1646,30829748429675369062522886),(1647,9335065917328345866399),(1648,1878069772278227021),(1650,63475357754257671850197139),(1651,12545173132138401669149),(1652,14020088513049668362285),(1653,186923755429908),(1655,1720442135247331383),(1656,57430876234641815261855886),(1657,68916889154720540321357977),(1658,1139511323186667673),(1659,9445746381770603176093),(1660,9076838540037124972679),(1661,106115691372716),(1662,9076667379610442629270),(1663,11363487112520941248532),(1664,224308627095628),(1665,9335079443514820132892),(1666,1139536614974324900),(1668,855784545857036423),(1669,7121294493398921978023),(1670,1139547610426384537),(1671,9445854496201957490784),(1675,1008905282778824725),(1676,5756032705080064180249),(1677,1540278906819895303),(1678,1040457421158785193),(1680,1031427681043259561),(1681,105015642783903),(1683,99516339626118),(1684,6678405983748827086872),(1687,10847144917140509089798),(1688,1040435979809603753),(1689,6235720160275651002503),(1690,1950091627557322772),(1693,100615985488004),(1694,224851805773830),(1695,73751153519583464705466516),(1696,824254950418931862),(1697,11363685274753373192237),(1698,14094753691269427855407),(1699,4612104896074894852100),(1701,8412526042313049579686),(1703,8302007711304795758740),(1705,9187491944945446731924),(1709,9076897063191639670932),(1710,9076667382909313130665),(1711,4612077876679308206105),(1715,1121523313090568342),(1716,1139536614974136489),(1720,1400667314545934356),(1724,9003042556542964760708),(1725,815247201072816281),(1729,9002857884217687482516),(1730,9002826355171669549204),(1731,927853684095951003),(1732,9298258017367942070404),(1734,1261021641035644935),(1735,127004733988935),(1737,135805055565988),(1738,9076694401208206639236),(1740,1035927981732978822),(1742,68915413338628502156787877),(1743,9187505475531980931096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2637238,get4 s2637238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2637238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ec176816104f5 0x1d410580850466 0x1abe1c089a282c3 0x24e241ac60b09a5) (w 0xf0c35748398c52 0x26bc25b46af83ae 0x20fe071814e907b 0x210e287838b116d)) (q (w 0x2d72125c24b0499 0x116c040424d8bb2 0x115622a85de88b7 0x37c1258a370679) (w 0x9aa069c2ff01a6 0x1462dc85b700a2 0x144c18f89830cd5 0x2232135c38b01ce))) (q (q (w 0x23a2335c01f10ae 0x2a02422c0e7174a 0x6740c2484785aa 0x6760db80c706ca) (w 0x6de22384490941 0x145c2bd82070aee 0x215e2e7886890a3 0x61426a8009085d)) (q (w 0x2fba430c365033a 0x2186430867f0c0a 0x2f5a43ec01910d9 0x61433f86810522) (w 0x18dc5f980c7033a 0x21f42578bdf10c2 0x111c22484a10426 0x145c2bd85770cb6)))) (q (q (q (w 0x192c3d3457790a2 0x214601b81548c97 0x21860f681d70fa5 0xfbc563819d12b1) (w 0x6140638cd6833b 0x18ac49b85e90522 0x67433f86810c1a 0x50c592419d8c76)) (q (w 0x105412180350016 0xdbc047867f0c56 0x614148836b06ca 0x12bc31d865b088e) (w 0x33ec5918294806b 0x2dd431583e4811f 0x23c1d2867f0c56 0x60c06584dd085e))) (q (q (w 0x1f401a8009018e 0x86c10a807f033a 0x24f422384490412 0x196c31d8bdf0a2e) (w 0x15dc27084df095e 0x6da01ac6930a8a 0x151428b857d11aa 0x307a01ac0350d26)) (q (w 0x7c437407d8c0a 0x6401a886c803f 0x8ec67d8400806b 0xffa047cb150742) (w 0x4ec67e40cb924a 0x18ec18485bf1622 0x33c1e781888307 0xc44258813b06a2))))) (q (q (q (q (w 0x2dd421b41858c76 0x15c4340819d8bca 0x15ac661854909ae 0x1a4c48881170c76) (w 0x182c0ce867c836f 0xd4c1f781b70c32 0x18ec5fd835119fa 0x6763498911022e)) (q (w 0x6de1f78959158d 0x6dc2b38a9b0cfd 0x67430d860d0c42 0x67634989110c76) (w 0x32e18783450195 0x6de1ff83731249 0x33ec1f883490b51 0x61c488867d036e))) (q (q (w 0x32c01a8cdf19ee 0x30a415c421b8d26 0x19d4117c00b045e 0x1a042f283948487) (w 0xffc67d83490486 0x1a4c10d865d124a 0x18ac1ca421b8286 0x33ec1f88349045e)) (q (w 0x32c10d8607036e 0x33dc0c281871222 0x50c01a8cdf0d26 0x1dc14140cb833a) (w 0x2b1c12b8185991a 0x6740a180cb07ee 0x244446a818300fe 0x1fe43e869319ee)))) (q (q (q (w 0x21f444486931095 0x32c03f83368197 0x2af409a855480ff 0x12845538ac7010e) (w 0x1a4c2bd847b0b02 0x1fc46a8219006a 0xd4270887c806b 0x23c0b4403580fe)) (q (w 0x1fc10c86931222 0x138409a8b66810f 0x244446a808710fa 0x1fc10c80350a42) (w 0x187426940358d26 0x1fe315859d1b26 0x2222043c4790895 0x18945af408f977e))) (q (q (w 0x5a619b808e8197 0x2a5424e8c2b0121 0xe9456382170e0e 0x101c202897d02da) (w 0x86434982f700ea 0x324428b844a8307 0x5a427081830942 0x181446d41838d26)) (q (w 0x211c30b85b8833b 0x1a4c175840505ba 0x317c33d41b78432 0x12c40ce8b6b036e) (w 0x117c08081291946 0x31040c1851d1922 0xb744be884709c2 0x5a434982eb080a)))))) (q (q (q (q (q (w 0x2df44b941018432 0x864270810102ce 0x4046158c728203 0x86434982eb108e) (w 0x15da080c16909c2 0x2b1c55341838a8a 0x112c10c869309c2 0x138434981830202)) (q (w 0x60e30288348203 0x11140d38c9700fd 0x8642bf84790306 0x1a4c27081010a92) (w 0x31cc017892506da 0x2b1c00584070802 0x1354094813302d2 0x864349857f08f2))) (q (q (w 0x1fe27081010a92 0xbc175884704f5 0x2c03f807318e6 0x11e426a81330252) (w 0x5a408085490afe 0x1fe34984e10432 0x12f2080c10517a9 0x1b540708155002a)) (q (w 0x60e3b888f90ef2 0x67627a8d8f0985 0x460a98011029d 0x9fa0d3c69b0d01) (w 0x6de11b859d004e 0x2b5a030c38900c1 0x12f425b8037002a 0x2c3a10bc14f02aa)))) (q (q (q (w 0x86e48c863f1726 0x54c18280391381 0x86c19d833f0022 0x1ec43938aed0daa) (w 0x238457d40118c7e 0x1cb416e80d68437 0x1002117c28f04ca 0x9ee10a82438726)) (q (w 0x27120ddc1ed0375 0x9342cd427f804e 0xc9418f821f0bfe 0x1cc005424d8702) (w 0x195c12f8281166e 0x5760ae8542868b 0xbfc06c80e90d91 0xd9625484b68693))) (q (q (w 0xf14593436f81b2 0xe9658487a8872b 0x1ea447c88b513c1 0x30fa1e7c5090c7e) (w 0x50421943e583da 0x18cc26f84d287df 0x1384097896087e3 0xffe282866887ef)) (q (w 0x105617f8381176d 0x10ce06a80e10d51 0x16f42db82d90bf1 0x117e0338ca4886f) (w 0x11ee200894b080d 0x26e2a682030135 0x3002261c5451789 0x18043a844d781ea))))) (q (q (q (q (w 0xc8e51a83230bfe 0x1e0a28bc38b1089 0x4345ce451d85fe 0x134a2a1c0db125a) (w 0x134e31b85b7090a 0x1df2026c04d1695 0x31c0d0454d8b0e 0x13e40c640c7817e)) (q (w 0x15162a28bf289f3 0x1bfa2aac62717b9 0xe845f3456789c6 0x78c06d8a128ad7) (w 0x152c63e457185fe 0x274234859a8aef 0x1fbc56f409d8122 0xfac59e87088af7))) (q (q (w 0x16062988b388aff 0x2d122d4c0ed1aa5 0x35a2dfc49712de 0x1866267822f140a) (w 0x2d4c09f81390015 0x1404290857a8273 0x1674230827e8af7 0x192213fc2370b32)) (q (w 0x192631880290c12 0x352a32dc63515dd 0xdd42c04675851e 0x4543c3889c8cfb) (w 0x20c4e3467f8a62 0x261c33988ca8107 0x40e08185648ce7 0x1a060a0863b09b9)))) (q (q (q (w 0x1b2602f80591475 0xcf2383c6371591 0x1d4630084a90496 0x18cc271812f17e5) (w 0x18fc5ca88028f07 0x1a323c3c3cb021a 0xad2401c5370786 0x8161778205012a)) (q (w 0xad6310834709b9 0x275a177c5370f0d 0x17d434547878816 0xfbe0fc83ee8beb) (w 0x20d629a848d0ab5 0x18ec188813b06a5 0x211e0f78bca908b 0x2802421c6511085))) (q (q (w 0x1adc073884b935e 0x22463b888f90ef2 0x2bc059820b0121 0x82e16e85f88123) (w 0x105a452c5871ad1 0x14ba016c02d08c6 0x2742155c3630556 0x14be119825f1876)) (q (w 0x2a0c06f8013124d 0xbd41e88cf0916f 0x36c40541f983f2 0xd5a17ac8410fea) (w 0x18e41328a2505ba 0xc241b1832c86af 0xf440648a9087a3 0x10b2062c62f018a))))))) (q (q (q (q (q (q (w 0x2fc54840c98276 0x188c1b3836d1292 0xc242c38639018a 0x1c6419840c58c5e) (w 0xa5411d8599056e 0x18bc184858704ca 0x2fc1a94367818a 0xdb631c83670612)) (q (w 0x8ec2cc82b70661 0x3241ab43d18c5e 0x12041b683d1052a 0x3141b3877d0b72) (w 0xc242c386390012 0x8fc38c8ab6818b 0x27f43be40c98c5e 0xc242c3863904d2))) (q (q (w 0x161c06480c50016 0x10a467c40c58612 0xe9431f40c98c72 0xd9e25789fe86af) (w 0x70e0be85470385 0xdb632f84490bf1 0x1fd21d2c143155d 0x6441743d18032)) (q (w 0x1f740ed88208efb 0x21c42d9880a9083 0x21b425285168b67 0x2e1a438c88b1026) (w 0x197a231c46908c6 0x26ca234ca050526 0x1a24161847709da 0x1ec439b83e70d16)))) (q (q (q (w 0x2d7422c87a7119e 0x22d41c089910ca2 0xc3c4a5468b8f52 0x235606d8c549197) (w 0x236e19d8d2f0679 0x1da406a80e11475 0xf9c14e866681ab 0xb2427a429d870a)) (q (w 0x1e72470c89d0593 0x12e23cec20309ca 0x134419f43198632 0x7a268c4a5022a) (w 0x1a4406548e98c4a 0xa9e153845a8197 0x1e0a22dc6330acd 0xe743a9454f8a9e))) (q (q (w 0x25e10380968acf 0x130a103c2011a65 0x14840de44c3895e 0x134e21284d2837b) (w 0x16fa3a9c13116ed 0x52c2bd45bf83de 0x2b416880a08af7 0x170c41140b5816a)) (q (w 0x11cc60942d1904a 0xbfc6b8833c88e7 0x1e0e67d8d308b87 0x172e40c85cb1049) (w 0x13d2351c6a30f51 0x172440845a78b4e 0x23e45318d1c91e7 0x18fc34f87a91092))))) (q (q (q (q (w 0x308c5ba863d0b56 0x349c69f48f58a26 0xbfc424862f046a 0x2dd431e85ab05fa) (w 0x1da40b784aa91f7 0x16143a086df0e06 0x23ec19c8749078a 0x1294124825b18ee)) (q (w 0x1ea432885a30b12 0x1ec4393881312ba 0x154c42a889f0c7e 0x161c31e85ab097e) (w 0x644458c2316ea 0x12ae28a874882df 0x18bc68e82351351 0xbfc47d8849051e))) (q (q (w 0x5bc0ce85390956 0x16ac25f855310aa 0x168c5ba85870b12 0x18f447a88131846) (w 0x11d432887a919c2 0x18fc3d388ab119e 0x5be25280191116 0x18bc68e82351af1)) (q (w 0x4f43b245158b0e 0x12ac17e82ff10aa 0x14e441385151092 0x14130819d0a7e) (w 0x22ac467847502de 0x18fc3d487a719c2 0x222c2c485a30ca2 0x642d58b751846)))) (q (q (q (w 0x17d20b7c4a50c7a 0x34043cc84430a72 0x264c15189ce833b 0x22d43d886b70712) (w 0x14243d544ab8f52 0x54c0888d3c8aa7 0x110c364815382aa 0x336a2c2c535167e)) (q (w 0x34f466645f58922 0x54c02f80590d56 0x14841d681aa8d57 0x148667d834e8357) (w 0x86400c889f10f5 0x136a36fc14b11d6 0x3dc19444db8716 0xefc0d88cee8ecb))) (q (q (w 0x11cc26241b183c6 0x22b44558b8f1932 0x1142bb4473822a 0x1384101879b02d6) (w 0x33ba022c12f07ee 0x117a101c5b90bda 0x13162528c07117e 0x13fa2bbc42d086d)) (q (w 0x9f20bec17d0a32 0x146611a8c53124a 0x32822d6c5ad1215 0x1dfc2d284810c32) (w 0x187c18785a1125e 0x170a2d2c25f0c1a 0x13ea2e1c115049e 0x26416e842d009e)))))) (q (q (q (q (q (w 0x362204cca050902 0x10dc5a58445000a 0x10b45a544fb8b0e 0x19c61ea86708c1b) (w 0x14523d5c4bf189d 0x325228ac58704fe 0x12f425b84a70952 0x23ae1848976917f)) (q (w 0x126247ac6991891 0x148a24cc5050a22 0x14c4470452384be 0x23ee0f88b0491c3) (w 0x240e2ed85111459 0xcea485c5311181 0x243e45688ab14fa 0x2772488c63314e9))) (q (q (w 0x246e1e181df0a6e 0x2d2a493c4670341 0x359a49ccca11532 0x1dc42fa435586aa) (w 0x251e3558442927b 0x330249ec4111279 0x1e463c884430bbe 0x19924aec62b16fd)) (q (w 0x1436286855b08a2 0x36322adc70b0f21 0x3bc5dd47918222 0xa6c237495f861a) (w 0x258c1e38c850ac6 0x24046348803161a 0x1e9c3d78737119e 0xf0c0ef89190f62)))) (q (q (q (w 0x11be3b58848878f 0x21222b1cc531091 0x184c4f1476b8742 0x245c45348038c16) (w 0x25861948848922f 0x178612f85e11819 0xfec5dd81571131 0x18d441c830907ea)) (q (w 0x20e628484b682af 0x31c24b6c2f70509 0x1f0c46a496f81c6 0x38c4f4497389b6) (w 0x9be16a826e92ef 0x1d3a16ac53715e5 0x129c506474f941a 0x5f62a3817c92fb))) (q (q (w 0x11b22a3c72715e9 0x129c00a844d0222 0x53c2b281550952 0x3744ef8ba114ba) (w 0x1ec436a81e50a16 0x1ebc48087a911f2 0x342c28c446d8c7e 0x121c0e049939a42)) (q (w 0x4ec0054487838a 0x95c03e49998286 0x26be0b7880a9347 0x26ee02180410699) (w 0xc924dfc16f10d5 0x8e43b249c58546 0xccc4c9856c8473 0x6443349939092))))) (q (q (q (q (w 0x275e2fc8050938f 0xc541b349d9851e 0x17e41478c1493bf 0x166411f8c1493c3) (w 0x11144e185eb082e 0x16dc1478267085a 0x99e2c380510b72 0xa3c20b84450bf1)) (q (w 0x189c51c8c150066 0x24cc24688a093d3 0x22860f883eb0afe 0x2bc445083770d09) (w 0x1cd43bc8cff0bea 0x1b3c36986d5129a 0x19c0f880e302aa 0x9a42648b8a8d0b))) (q (q (w 0x228634c8a3e8993 0x30524f5c3e30aae 0x272c44545eb8bd6 0x161c623802893e3) (w 0x127e23e849e93e7 0xa424f89f3015d 0x1ff24f9c5570b0e 0x18641aa49f193e2)) (q (w 0x161c12f8bf71832 0x27fe5b9861893fb 0x21244fe8685106d 0x1a1642a87fd018a) (w 0x1a1449784e310f9 0x1a1642a89eb0c4e 0x2c8418884b1172d 0x24ba50bc5870192)))) (q (q (q (w 0x1a144314a2589c6 0x132430c842c8d0b 0x9942fb82dd1336 0x13262c3802914f2) (w 0x18660a5882d14f1 0x1d5c36a87d502a9 0x6a40ee86fd0972 0x128c15b82ad13e6)) (q (w 0x16640038027031a 0xb4657865b0c46 0x186415a8a171b12 0x1494148840906da) (w 0x12142de85eb1386 0x17e450284450892 0x31431386310992 0x1a442c380290aae))) (q (q (w 0x6a63428855147e 0x1ff2156c5a50bc1 0x362215bc627144a 0x188c15b84b3000e) (w 0x11242f5829106da 0x18c43ac85f9088a 0x161c01482ad018a 0xade3138a3f0d22)) (q (w 0x90422280050aed 0x2e1c2aa89c30566 0x9062c386270c62 0x62c0e68a151171) (w 0x16f41a3834302c6 0x281422484850912 0x166414785d90bf2 0xcc01880270bd6)))))))) (q (q (q (q (q (q (q (w 0x31431386310826 0x28fc34885870052 0xc61878311055a 0x25ec222822f0bf1) (w 0x13a412080311b12 0xab453c8557018a 0x1a4444585870052 0xc615b8627147e)) (q (w 0x16f421b84850569 0x6a415b803113fe 0xa43428a79055a 0xc642a85870c62) (w 0xce51f869510ed 0x29e40c5c4df10ed 0x1a62117c0310353 0x2d72156c8670032))) (q (q (w 0xc7c2ec82b38bfe 0x87c35b87bf0b32 0x12e418c875712b6 0x1ff41c080e3094a) (w 0x72445e869f1012 0xd0c51f85750ade 0x12cc32f8623068e 0xb42f580070522)) (q (w 0x11fc2048417195e 0x90422284490906 0x31442486271966 0x18c42dc82690b6e) (w 0x1a6468742698b0e 0x189c2d18269056b 0x32ca134c03314f2 0x22f443842b78902)))) (q (q (q (w 0x28fc2ba856f0392 0x2e5c17e83470686 0xa44003836d0966 0x12242f58d89195e) (w 0x9942228449090a 0x189c31885bd086e 0x90401688490b0e 0x11842f54265818a)) (q (w 0x994502828f182a 0x3142c386270482 0x189c2d18269056a 0x8bc019888b14f2) (w 0x8bc43688550062 0x90427288a08483 0x21f40188a790066 0x19443574031845e))) (q (q (w 0x8be4c18b5c8067 0x207442d89651011 0x27f401842418fe6 0x23fc2af403190aa) (w 0x1824362807c84cb 0xd52134c25f0c62 0xd3430f877f099e 0x24bc12f8631069e)) (q (w 0x345c2068adc856b 0xbf62808d030fee 0x213218cca71197d 0x414071831905aa) (w 0x6840e682fd0ffa 0x149c015802f031e 0x17a43418bf50a02 0x24d434c807106d6))))) (q (q (q (q (w 0x318415582fb07be 0x14bc646884905c2 0x28941f882e71332 0xed4632825f0c62) (w 0x82c2428449088a 0x2fec082861d0c2e 0xb74502877f0c3e 0xbe0188269056a)) (q (w 0x21a441184a51abd 0x233c63f882685ab 0x21b4675874d1156 0x348c43187fd05aa) (w 0x360c19580d10552 0xaac274868f1116 0xbc318825f18c2 0xb74502877f0c3e))) (q (q (w 0x319449782b50bda 0x33aa16ac03104d2 0x2c06387ef11ce 0x91c5fa8041014e) (w 0xed44e482fb126a 0x18c412f8c6105c2 0x24bc2ba82b50556 0x1a3c44588490702)) (q (w 0x1fa2173c26918ca 0x346459842fd91be 0x6943f782fd0d3e 0x1bac005802300e2) (w 0xb9c09e8137037e 0x2fec08283b5094a 0x15d415a82ab0c3e 0x21241c0892f0ade)))) (q (q (q (w 0x9a4632868f1116 0x218c0d2c87f10da 0x18c463084e905aa 0x1dfc4978c6504be) (w 0x9a415a82dd140a 0x2c2017c02f0062 0xb5649a82b107ea 0xa5412383631b05)) (q (w 0x2c09b80bf05aa 0x9f4141804100ee 0x319412f802f191a 0x2fec105848916b2) (w 0xb74502877f0c3e 0xbe0188269056a 0x2c17d802b1525 0x56c09885230506))) (q (q (w 0xd1432b812d02b2 0x1dfc30f8bfb005e 0x82c5028b590912 0xad4497825f05ba) (w 0x2b417d402f84d2 0x365429182830056 0x195c096815902b6 0xc6203bc25f068a)) (q (w 0x26c416ec7f505ea 0x69434c82ad0032 0x318417082b5076a 0x18c412f826918ca) (w 0x2a405380c710c6 0x2fc4a4824717ea 0x27240a382fb126a 0x97c6328c61020a)))))) (q (q (q (q (q (w 0x9a415a82ab0c62 0x6440782dc814f 0x218c0d28699055a 0x1c40108a550342) (w 0x1bac6918d950046 0x29c09b81bf0372 0x97c1708c610556 0x1dc08283b518ca)) (q (w 0x133c21684790906 0x9a449782b5009e 0x30dc43640218c62 0x214c4458863104e) (w 0x214c34c407196c2 0x91c0388575043a 0x2c09b82d50f06 0x84646827d030a))) (q (q (w 0x319412f863100ee 0x11e42228105056a 0x24bc267842d0906 0x35c2d0804f04d2) (w 0x97c01789550b72 0x8642a80310c62 0x202a017c2b3063d 0x34f41c640718032)) (q (w 0x84018889280ef 0xe8459d888a8043 0xf4c3d6403186ea 0x2a6481819c814f) (w 0x2fe41185d31031 0x884288850508e5 0x117c28e86730d9a 0x45400c888b094a)))) (q (q (q (w 0x314444540d781c6 0x1c4ef41478032 0x2d2c2228930830b 0x6762c38a050bf2) (w 0x696312868f0c85 0x6e612d82eb04f9 0x80a0dfc6410a29 0x26543db8249119e)) (q (w 0x82101c6511322 0x2dc436421d816e 0x91e0b9888b0042 0x1ff4134cbbf10ed) (w 0xbfc28b4247848e 0x3043fe42ad8042 0x4942d440c18c62 0x209c4d388dd0016))) (q (q (w 0x1394409889f041e 0x351408f42b38042 0x2f043b187310f8e 0x19441c084a505fe) (w 0x8bc4e7411f877e 0x194408f858d0b16 0x1f1c48a411f8702 0x1ce43b48bc10a7a)) (q (w 0x161c3c287470406 0x194408f87f90bae 0xab415987f30702 0x9c431885a30c7a) (w 0x84060884905fe 0x21dc123886d094a 0x26e430482028183 0xe0401082ff0c62))))) (q (q (q (q (w 0x219c27289b8823f 0x222c312801907a2 0x306436821d0182 0xc84101c03d0691) (w 0x1c9c35b8be313f6 0x222a10ec2ff077e 0x306060822f90fa 0x23e45d180eb18a1)) (q (w 0x2f3c46887c70702 0x1ff2075c509094a 0x2f8a123c0c108b6 0x26443e087270406) (w 0xe041df89810076 0xcec1018338855b 0xc4c5cb420385fe 0x137c0d242b38cba))) (q (q (w 0x30242da8674834b 0x11dc4d942b5940a 0x1cbc3e68d4519de 0x27ec4de88ad0e4e) (w 0x141415a85b90492 0xe0408f86510a22 0x18c42d184371116 0x182453c884905fe)) (q (w 0x134c01083bf0c4a 0x138c0bf86090c16 0x47e06082470ffa 0x1924123c2b5086d) (w 0x134c53c845b0c62 0x5fc30484e30c16 0x218a0bfc0c10ffa 0x31bc43b411f823e)))) (q (q (q (w 0x3040bf811f056b 0x1a545078a068183 0x30413487ed0fee 0x138c26f87f6823f) (w 0x304418411f823e 0x227c04c882082ff 0x161c13384fb0dbe 0x18c40bf88730c4e)) (q (w 0x19840608021066a 0x5fe3fb811f10ce 0x30450542d5977a 0xb560bf82d509ca) (w 0x147c0d180831179 0x111c23187e9042a 0x3fc6c48517088a 0x2124004800505fe))) (q (q (w 0x161c1338a0318ae 0x1fd43fc84a50c4e 0x8419a863109ca 0x20e06086950cc2) (w 0x47c0418a0f1b3d 0x20e16a817f0d2a 0x3fe32380cb138d 0x3fc3fb81a507a1)) (q (w 0x20e31880831116 0x1c7207fc01910b5 0xefc431411f89ca 0x9ca0bfc0830042) (w 0x8942ef41a585fe 0x26cc3c7828705c6 0x13b422c84770e06 0x264433389150d12))))))) (q (q (q (q (q (q (w 0x19440d287c10f9a 0x168c112c38105fe 0x21dc686888b0042 0x30441b87fd02fe) (w 0x9ce46b881282ff 0x21dc318817f023d 0x20e04188630ffa 0x29e40bfc0c11125)) (q (w 0x4bc58342d589c6 0xf2c0ea89dc85bb 0x28fc51442e38a6e 0x30444586910efa) (w 0x21b2173c86305aa 0x20c01080b705aa 0x17dc0ce42d585ce 0x67601083350c62))) (q (q (w 0x3aa16ac2d50ff9 0x841df8083134a 0xb52173c65105aa 0x1ec2aa42f593d6) (w 0xbee5dd884880f7 0xb9c434866105e9 0xefc01042e78106 0x162454542f585aa)) (q (w 0xb9e060882f05ce 0x277217ec5891451 0x20c32885310a12 0x8217ac2f505ce) (w 0xbd40f582e701d6 0x2122075c2d50106 0x1a641df8c49044a 0x842d187fd106e)))) (q (q (q (w 0xf8c04185570182 0x3ae075866105aa 0xb72173c8f51091 0xac44bf42dd89c6) (w 0xb8455d80af0122 0x14c416e886c815f 0x209c1ee81cd123a 0x10c00280af169a)) (q (w 0x161c4cd804d1696 0x11f4445883710fe 0x18c42f684890902 0x3ac06083e3066a) (w 0x20c16a8021077e 0x21fa026c4450ffa 0x136041804d16de 0x189c31886ff13c1))) (q (q (w 0x189c4f042dd8b0e 0xc4e075822e85eb 0x30434c85e305b9 0x2dbc16a83e30aae) (w 0x1ff42718a0f0106 0x13443f83130896 0x2474298886c809b 0x73404c8c1c85bb)) (q (w 0x12c04880af05ba 0x310c21b8c09093e 0x14445877d07e6 0xcd4318860d1272) (w 0xefc07580c10aae 0x11243fe82d50042 0x17b42c3804d088e 0x16041887f16de))))) (q (q (q (q (w 0x17e4149893f0629 0x111c224863106ce 0x2dbc2c38627009a 0x30401083350106) (w 0x21fc3fe800508b6 0x166463a8b86809b 0x283c02686988123 0x1ff443f800509c6)) (q (w 0xb541f180830aae 0x142c4817e800b 0x1360bc81ca800b 0x202c42d83870361) (w 0x10a407e40838ca2 0x2be5f488488133 0x161c13388bb1b11 0x197c14980508183))) (q (q (w 0xc342238b9708d2 0x13ec2c3800b1b12 0x18c401083350c52 0x68c04284a080a3) (w 0x123447840eb9b0e 0x2ba435585850886 0x32fc172857e82ff 0x233c39a83950d1a)) (q (w 0x7c41df86cd0da6 0x29fc084817e8363 0x5fe0f883bf0362 0x26d419f8a1d171d) (w 0x33bc3e687c90e4e 0x840028115077e 0x6c42a387cc8363 0x1408a83bf19de)))) (q (q (q (w 0x161c03d41b18042 0x20c0d8824080f7 0x12cc5cb8327117a 0x1ec00481c908d2) (w 0x17b4105844708c6 0xadc02784810096 0x194427d82670182 0x15bc2b4888b037e)) (q (w 0x13a451f868f0aea 0x52c01083350c62 0x2bc4248629000a 0x12e0c580ae8013) (w 0x1744e040098012 0x2c7c1f58aed14d6 0xefc39b87270daa 0x2bc62780048107))) (q (q (w 0x346c03b40c18096 0x22ac5978ceb171e 0x1b3c36688f90822 0x3545114077894a) (w 0x107c20d84a519d6 0x236c2ff80a881ab 0x34f421986fb0ba6 0x106c25281150b46)) (q (w 0x233c3ab8727083e 0x8400280d50e9a 0x2a421a81508153 0x84002811500ee) (w 0x14f44d98cee80ef 0x361415d86511182 0x842d1883708a6 0x212431480050296)))))) (q (q (q (q (q (w 0x2cbc67585d301a2 0x1d7c47c84110f96 0x45403b84c70eb6 0x218c0108005094a) (w 0x1a3c501407790da 0x212431880771116 0x12c00480c110fe 0x2bc3d580048013)) (q (w 0x16645f383288097 0x14411f871900f6 0x14627d84cb0852 0x21dc34a86311405) (w 0x13a2004c8490012 0x8419a863100a2 0x2bc31480050296 0x1a442c380090aae))) (q (q (w 0x1464498849147e 0x17b41168aa30051 0x304c3de868907ae 0x199433485dd06ea) (w 0x233c3b887bf15e2 0x1d3447c895b0fc6 0x24f424b848d104e 0x79456d82e315b2)) (q (w 0x1432885091026 0x103401088490012 0x6fc43f81731116 0x18a405781731412) (w 0x2a5c49240779092 0x2a60fd83d707fa 0x76429b8c1b1115 0x159c2f680a9104e)))) (q (q (q (w 0x10a430b861f01fa 0x226c00582610dea 0x13a403b839f1276 0x155c05780050296) (w 0x212431481730012 0x155c025405180a2 0x108c21f404b8012 0x1b5439f86ab14d6)) (q (w 0x124420587790ee6 0x17b40bf84410bea 0x20dc514806716de 0x8400285a303e2) (w 0x12c02888630012 0x2c13080988097 0x1b3429488d880ef 0x15402081550596))) (q (q (w 0x10613084290506 0x26669386f509d1 0x2a054c3ad0d31 0x328434c842910a6) (w 0x17dc64685bd0506 0x2646c2825b05a6 0x2a6054832c8133 0x29cc244810500a5)) (q (w 0x10417082791812 0x27b41d6832b077e 0x2a40688d2709d2 0x26430f85b10b5e) (w 0x18a40a580210bda 0x280c0288557015e 0x7c402586311092 0x13a2020c0050012))))) (q (q (q (q (w 0x52c07c80f100ee 0x155c0578849000a 0xa430f80a90012 0x242ab86290082) (w 0x18c44248a0300a2 0x10602888630096 0x103456f843d1219 0x21fc229850b00a7)) (q (w 0x104359814b1026 0x2fac002800900a2 0x14400485570d32 0x12c31888491406) (w 0x1060c283f28013 0x242025c37f0ae1 0x295c4cd40518b0e 0x1441f984cd0bca))) (q (q (w 0x21f4312844712d2 0x1c38f86210b0e 0xcd40048317062a 0x38c32640078042) (w 0xa0c0d18055039a 0x229452b83750762 0x1a0c10f8c090d22 0x1ec231867b05ea)) (q (w 0x30c003844b0bc6 0xcd430d871f062a 0x140108009062e 0x1e5b785870c4a) (w 0xbfc6778a670f99 0x132c5cb864f10c6 0x1ec10f843702e6 0x18c400383670896)))) (q (q (q (w 0x17b400480050042 0x21f42c3862516de 0xefc0258812800f 0x2c6c010817310c6) (w 0x1e0048005000e 0x2c410804d1019 0x133c26686b90096 0x10dc16f83bf036e)) (q (w 0xa546078c090416 0x22945548a5710ba 0x14010863102e6 0x137c00385870c4a) (w 0x112a003c00910fa 0x276460a40418082 0x18c400380410bc6 0x2418b8021066a))) (q (q (w 0x1e2c3887d0c4a 0x8419a863113ad 0x2032020c2930b0e 0x217458d83bf0096) (w 0x17e42668b6f09fe 0x18c42578371086e 0x189400480050042 0x1974149858709be)) (q (w 0x12e43e800702e6 0x8dc00584b10565 0x2aa4025844b00f6 0x21f431280070082) (w 0x27ec61384b8800f 0x247a020c85d01c6 0x10401382ff03e2 0x2c11b85550812))))))))) (q (q (q (q (q (q (q (q (w 0x9242518aa90962 0x6740b980211336 0x52c26f878b0b6e 0x21f42c38631000a) (w 0x218c0038009062e 0x1b4c41f402782e6 0xcf40e38725039a 0x13741b48105028a)) (q (w 0x9c1b882b3172e 0x122414a8aa90cba 0x92416c819d090a 0x1444cd85b70bca) (w 0x161c00384450f16 0xc5c0a583350c62 0x14010800905fe 0x1e43e84df0c4a))) (q (q (w 0x17c54187c30325 0x12342f988f0804f 0x28dc59f87450e0a 0x22c402980270a0e) (w 0x284c1be837715d2 0xbfc0f880e3077e 0x1c0b9886310fe 0x21dc01080050012)) (q (w 0x284a003c87d09be 0xaec095402786ee 0x1062d1824919ba 0x1c5429485fd0dd1) (w 0x8a40c98139120e 0x26e2025c2ff001a 0x117a003c0070c4a 0x92c51b833d115e)))) (q (q (q (w 0x2f8a026c2ff0e0a 0x2612028c6511896 0x3c00186dd06be 0x65c08681090222) (w 0x1b940aa814f12ea 0xe2c287871b0da6 0x36c01082ff09b6 0x14e00281e50012)) (q (w 0x10e42058a371685 0x5540a784bd00be 0x84369895b1202 0x25b43f34077800a) (w 0x15403380651076 0x220a03dc007000a 0x1ec57084090aaa 0x2eb452f8865043e))) (q (q (w 0x14c28580770e36 0x1c01082ff03ca 0x1de004800501b6 0x2a2c0238909017d) (w 0xd744ed825504e2 0xa9c0cc81770516 0x1a8435e86db0df2 0x17645c3840f146e)) (q (w 0x128c253840904d6 0x144c28b84bd0bfa 0x41408681090222 0x36c2d1897302a2) (w 0x1b4c38a88ad0716 0x136c38d895b0dca 0xbfc00380771116 0x11e00280210012))))) (q (q (q (q (w 0xd740318c8b13b5 0x1b6c0bb82a70516 0x28dc0cb819b0d7a 0x36c0868111029a) (w 0x1b9438a88ad0716 0x18e17f84db0e36 0xe416280671915 0x9ac031833d118a)) (q (w 0x17f425384a9002a 0x168c2898517097a 0x256c38a88ad01b6 0x2417f84db0e36) (w 0x222c02380050042 0x134c1234047800e 0x222a031c6090c16 0x102c6094077800e))) (q (q (w 0x12f441a84f100f7 0x240427a86891072 0x1c5438d88cf12b6 0x1944518821f0642) (w 0x2dbc2f6896f0712 0x8417f86270b0e 0x24002850901c6 0x14b41e48c888123)) (q (w 0x20d427a86890cca 0x8401485ed0ca2 0x304c51b88c48133 0x180c2ed84a70e8a) (w 0x1c9c32888350cca 0x256c3df88f90ee2 0x297c11382ff0326 0x38c50f87570d6e)))) (q (q (q (w 0x2642c180a98a12 0x23e43b8874d119e 0x297c113895b0f7e 0x1d5c35b88a706f6) (w 0x1428480e3143e 0x217c04cc0090042 0x2400289cb0122 0xdec3a8409180ee)) (q (w 0x22b445380611072 0x1b3c366894d11f2 0x2be07182ff08be 0x224c4dc80630c91) (w 0x18e00483170c62 0x1424336807b0979 0x14b447c82ff01c6 0x1c9c3e6868909ea))) (q (q (w 0x1c1203dc6510e42 0x3451b896f0712 0xf1426e84b10016 0xcf44ed81050792) (w 0x12142de824900f6 0x1bd4123846b0f16 0x155c17f83170296 0x164425e40bf8bda)) (q (w 0x23e445a847114be 0xe40a886cf129a 0x1c1466e86f30002 0x14244b7838901c6) (w 0xcf41e483c50ca2 0xb2c03d81050676 0xbfc2d1846b090a 0x6e2000c5ed04e2)))))) (q (q (q (q (q (w 0x3024147807b9b3a 0x16bc2d880010bf2 0x140108631017e 0x18c03b8009062e) (w 0x96c175807a8003 0x2a443f4063851e 0x2400080290b06 0x600280770042)) (q (w 0x103c11187810979 0x14d445f402981c6 0xf2439089bd11f2 0x444026824b0b82) (w 0x20cc01480af0212 0x25bc1c4837b0132 0x194400080e30a12 0x2403b802105fe))) (q (q (w 0x1f644004001800a 0x55408680651602 0xa61f181cd029e 0x2418b89e90b31) (w 0x1f02026c5870c4e 0x28c4332821f1786 0xbfc02686510bb2 0x2dbc2c386270042)) (q (w 0x1424004800501c6 0xa601483fc809b 0x1c6c1058c090da6 0xdd46c48321088a) (w 0x28c44b7827f043e 0x38c284804d0ca2 0x1dc003802105fe 0x161c31380050012)))) (q (q (q (w 0x11c048800116de 0x11e17b8a408003 0x33a4025811112a1 0x10345f18aed15f6) (w 0x22b446787c1104e 0x7b40eb887f044a 0x39406687150d6e 0xbfc2d180e3114e)) (q (w 0x218c1df83810ca2 0x1c44580050042 0x21dc26f82b50012 0x643680010352) (w 0x3112025c6951455 0xc5c03186950726 0x27bc3d0404d8012 0x37c08a870501a6))) (q (q (w 0x840008009130e 0x1b3438a8061000a 0x1dc010800905fe 0xf241e285310322) (w 0x1403b80010cfe 0x87c0dc40618042 0x1ef41ba8393063a 0x204c41b88470fc6)) (q (w 0x8408a82ff10c6 0x1dc00280530012 0x350c33340538002 0x1c5402940638712) (w 0xed403081910d9a 0x14010890b0cfe 0x22029c0770002 0x4002802101ae))))) (q (q (q (q (w 0x12c026887080c3 0x1c010800905fe 0x1e00084bf0c62 0x22d43cc80630e25) (w 0xb0c64981ed129a 0x14420a87210a7a 0x2d241df8be51182 0x20dc00388630702)) (q (w 0xbfc2d1887700c2 0x194401081150012 0x14000805300ee 0x841578826800b) (w 0x932000c0050002 0x233c2d340058812 0x279a003c74d1156 0xe7c42440098c66))) (q (q (w 0x12e2fe8b548043 0x542026cad51091 0xf1a028c05f01be 0x3d442440538a6e) (w 0x1861c0875480bf 0x2122031cad11091 0xc34424407788b6 0x24647c878680f7)) (q (w 0x2660f180db035d 0x2a63ab87c11465 0x144c05486e70335 0x2be1d488488153) (w 0x212205fc22d1091 0xcbc42440c18656 0x34e44b88488187 0x212206ac8991091)))) (q (q (q (w 0xe4442440d7865a 0x3d61ce884881cb 0x212207ec3311091 0x3e442441399136) (w 0x3c6078884881f3 0x2122077c0ef1091 0x18b442440f781ee 0x5363178848828b)) (q (w 0x21220a7c2331091 0xc2c42441518612 0x5fe11a884882e7 0x21220c2c23b1091) (w 0xeb4424418b847e 0x6664ab88488323 0x21220cec9711091 0x294442441a3928a))) (q (q (w 0x27e04f88488353 0x21220d8c9f51091 0x274442441b7872e 0x6fe18b871e8373) (w 0x21220e3cad31091 0xeac42441c9953a 0x82e52a88488397 0x2122111c3991091)) (q (w 0x1d74424422593c6 0x8a651e8848844f 0x2122116cab71091 0x2a8c42442338f72) (w 0x8ee5528848846b 0x212211fcae31091 0x1e5442441498292 0x91e3bb88488483))))))) (q (q (q (q (q (q (w 0x2122125c9491091 0x2b14424424d962e 0x9862cf884884ab 0x2122133c6b51091) (w 0x2fc4424426b9722 0x9e6356884884e3 0x212213fcc051091 0x248c424428b97fa)) (q (w 0xa9e36188488527 0x212208dc11b1091 0x33cc42442b399ea 0xade6ad8848856b) (w 0x2122161ca911091 0x22a442442c59aba 0xb4e18b87ee8597 0x296216acd291091))) (q (q (w 0x30e442442d9862e 0xb7e690884885bb 0x212217acd7b1091 0x24ec42443098a56) (w 0xc366c188488617 0x2122189c6bf1091 0x584424431590a6 0xc6626b884882c3)) (q (w 0x212218ec56b1091 0xc5c2bd431f93ca 0xc866938848862f 0x2122062c0c51091) (w 0x6ac4244327956a 0xca647588488357 0x2122195c5191091 0x1e8c424432d8eca)))) (q (q (q (w 0x55e0ab8848865f 0x2122198c8cd1091 0x8e442443399006 0xcf64af88488473) (w 0x2122018c0311091 0x180411e433f9866 0xd0e00a80130972 0x5721a2c66b10dd)) (q (w 0x1944344889d08ee 0x90e55e824282bb 0x21aa110c2210649 0x207a1a3c0010b9a) (w 0xd1c4178941191e 0x18f447481bd1016 0xd2600c881e868f 0x84c16682d70165))) (q (q (w 0x8ec2ce40b3836e 0x253445a802e8427 0xd56328853a805f 0x30a1aec0191115) (w 0x20521afc6050c2a 0x7540184363935e 0x534165824b102a 0x2b2c1ae403182a2)) (q (w 0x253447c883c83ab 0x2d7422c85de86d3 0x254a1b6c3810cd2 0xab403043718002) (w 0x14c31f42ad8a12 0xe4603d80d6871b 0x2df21cbc2350e31 0x16b401f439989ce))))) (q (q (q (q (w 0x14c408a8ca91956 0xfe06f88cf1156 0x2dea06fc8b516d9 0xb244b1439d8b46) (w 0x1e3c59486a7167a 0x198c2ef88350f12 0xe7e2d187928593 0x14341ac82a50591)) (q (w 0x22742a9850906ae 0x38c5a242a58ca2 0x38c0028cc68593 0x273a002c8b50702) (w 0x4cc0b142998532 0xe8c25e435780d2 0x80e071820286b3 0x137c00484c3085d))) (q (q (w 0x2600084490c66 0xf64ed803d1189 0x85e25e844d042d 0x4021d0ca4f01f9) (w 0x78c62c410185fe 0xd7428984a501ba 0x1ff403f887c81bb 0x8161028ac68747)) (q (w 0x222400c8117068d 0x1a4c52643478746 0x6f631581bc8753 0x11f423c87071845) (w 0x297a1d5c5490afa 0x253461184090806 0x23540f086cf062e 0xd1c40987e300ca)))) (q (q (q (w 0xea20f0c62b0746 0xeac0f0849b040a 0x21f42228693037a 0x209a0dec827068e) (w 0xd1c5ba81bd0412 0x204c12d8056837b 0x10942c381cf0b7a 0x2dd461182750c6e)) (q (w 0xe8c34985d5106e 0x15e0de834710fa 0x6f65ef81bf06cd 0x25044098543104d) (w 0x178c4ea8bb3043e 0x161c31b81bd0896 0xcd45ba8c230c56 0x1ff42ea883700ae))) (q (q (w 0x15e1a3887d00fe 0x25820decb751111 0xc7c2d541bf829e 0xc4c5ba41cf80ae) (w 0x1dac0e7888903c3 0x15e43e8057063e 0x22b446782c713b5 0x2dc1ae41cf8792)) (q (w 0xc2c026800a840b 0x3546a08605036e 0x6da026cd0902a2 0x3e409c832f1346) (w 0x2fe2026c04d1a76 0x8260a1826307b6 0xffa131c2df106d 0x295c19542758ca6)))))) (q (q (q (q (q (w 0xefc34542c78ac6 0x424088869c8627 0x329401c88da862f 0x1bc437b831714ee) (w 0x1c9c36a86b708e2 0x1201cc63f0f62 0x163d887a90d6e 0x21ba01cc2ff0071)) (q (w 0x234a18bc4e1186e 0x1d0218fc4a50702 0x1d142c78d470842 0x273c5ae899104ea) (w 0x253445a8ce11782 0xbfc25283810ca2 0x10fa13ac0d901d2 0x32540fa84930146))) (q (q (w 0x14e426086ef0e8a 0x2f8c68d89130232 0x1d6c3e383e907ce 0x9d439887210e7a) (w 0x12941c080e901b2 0x2dc18f86510eea 0xa7422a40a39422 0x1e2466584b916ba)) (q (w 0x1b044ad87310f82 0x144438d894d0d6e 0x28c0308b990a0a 0x12941c086511422) (w 0x121c024892080c3 0x12c5a8404983ee 0x28e351863e8097 0x21ca05bc285106d)))) (q (q (q (w 0x17542e788370482 0x3a6010896081b3 0x466304861f01ad 0x3a20bfc17f106d) (w 0x1ec06140e980be 0x3d411c41f581de 0x204c17188268473 0x62c196424190aa)) (q (w 0x308c1638b7484eb 0x78619b81e101ea 0x78443680771111 0xa16271891083c3) (w 0x101c20081731295 0x3a610680e90596 0x1f92163c0ef0721 0x1a5c11942a7854e))) (q (q (w 0x19f2119c76b0402 0x78440a81e90a1e 0x7a63b5888d0042 0xf5c0f482330fc9) (w 0x2a0f4c55701ea 0x78425f82010732 0x8cc0928c2e8467 0x4960f084bf0402)) (q (w 0x4940e484e702d9 0x4960f084bf0402 0x8ce303861b01ad 0xad60d084f90569) (w 0x902171c35d03c1 0x21dc40986510a1e 0x222218fc2e30483 0xc7e18f815105f6))))) (q (q (q (q (w 0xc7c125814d16e9 0x232120c2e30482 0xac5678467008e 0x9ac14882710342) (w 0x8344b080e908f6 0x2c4ce8bd0808f 0x8340df830d124a 0xbec0b9833d1442)) (q (w 0x258456782b4811b 0x249c13840e9841a 0x9d46c48447031a 0xcf40b9808d01d2) (w 0x46434b8a2105f6 0x641208047041a 0x5bc1a2408d83c2 0x4660f080e9897e))) (q (q (w 0x54462d897919f9 0x2fc0df8119031b 0x1a5410c89610526 0xb2a120c08d008e) (w 0x15bc130811902a2 0x11e02386950432 0x52406382cb159d 0x2df40b380250016)) (q (w 0x12fc1208047033a 0x23410c896103c2 0x9141f083fc808f 0x35c093814d0e56) (w 0x59c01281490016 0x78425f8b7d02da 0x31e046821912c2 0xdcc05a8449030d)))) (q (q (q (w 0x26742b9829505f2 0x33ec290840107fa 0x56c093800b0472 0x2d60a882190262) (w 0x2c40c484490141 0x11ec03c80cf0ae6 0xa4415480430016 0x33f41138353004a)) (q (w 0x53456780b502c6 0x4640a8824b0c16 0x8cc14980c709ca 0x11c046821912c2) (w 0x1e617d8118808f 0x5cc23d86950231 0x2fc0df818d00f2 0xa4c0468219008e))) (q (q (w 0x1ec601404792c2 0xf5c5e9800b124a 0x8cc05f81bf040e 0x16aa03cc04712c2) (w 0x16aa03dc07905f6 0x5cc23d869500f2 0x11c100896100f6 0x236102885480f7)) (q (w 0x20dc03d83710249 0x2222023c04700f2 0x1e60f0869502de 0x39407a8ac301d1) (w 0x1e45df804703c2 0x7443ee407982d2 0x1ee0ee8821101a 0x21da050c1e910f1)))))))) (q (q (q (q (q (q (w 0x1e603c81e1011a 0x20dc005811b14d1 0x18c12a82c5024e 0x21d44c988790c6a) (w 0x3d42378cfb014e 0x23603c8151008e 0x1602058c15902ad 0xb5c05880ab00f6)) (q (w 0x91c2908a47159e 0x19c431a81b900c6 0x8428483751442 0x11bc05380f519f6) (w 0x1dac445807902a2 0x19dc04681e1008e 0x544023846f014e 0x20a203dc83700f2))) (q (q (w 0x142403c80310142 0x11c3b5888b011a 0x18c12a89788063 0x33ec03d811b0062) (w 0xc603c804701ea 0x30f4302832f12f5 0x11c237803116b6 0x2dd2018c07902a2)) (q (w 0xc419b807904fe 0xc419388888063 0xc60f0816f00f2 0x26b2023c5c9011d) (w 0x21dc03cc35d0a12 0x1074023803101a2 0x5bc0f0403183c2 0x1b60368836808f)))) (q (q (q (w 0x2212023c0471111 0xc601880470002 0x20d447086590ab5 0x1dbc3e58669185a) (w 0x22ac3af88b51492 0x14c44d588e30eb6 0x1424442841d0ca2 0x9a425280310002)) (q (w 0x1ee2e28884808f 0x4a426c408d8002 0x21fa047c4e30002 0x18cc27180a194ea) (w 0x11e046804710da 0xd7443680cb1115 0xa0441b4047808e 0x8fc1ab800a811b))) (q (q (w 0x29e0978b8500be 0xfa404c82bf0ecd 0x1ec401b87370d6e 0x18fc5898baf11fa) (w 0x57204cc0db06fe 0x14443d380b1919e 0x5bc358863f0a0a 0x58400540b59056)) (q (w 0x6e41b140c79002 0x1f4a065c161029e 0x20a2067c1e703a6 0x2a074c81f02de) (w 0x75c3fb4119854e 0x2002092c9b11042 0x207a094c1eb03be 0x74c074414982de))))) (q (q (q (q (w 0x3a627284e106c6 0x2c0f3806f0fa5 0x1bc3e841579002 0x55c0e981db0016) (w 0x59c5be816d024e 0x33c1b14157839a 0xd4c19480690c6a 0xcc407d8a2f02d6)) (q (w 0x7340a880e902ae 0x1f6c0b787e4819f 0x18d41b181e701d3 0x544034804306a6) (w 0x33c04d8045025a 0x3ee25288d680d3 0x2dec00f886f111a 0x79c07480931286))) (q (q (w 0x58c3ce80d106c6 0x2abc022842b00d2 0x4b40e681510136 0xcc40b14045819e) (w 0x5bc4364069825a 0xeca0abc4e10137 0x22040a682c70416 0x194428981811186)) (q (w 0x223413c84a5070e 0x55c005801f10de 0x1394270836307c6 0xd8c0f380e900de) (w 0x353c19c84e509c2 0x4b402280690662 0xf8c0e68151019e 0xd4c302820a803f)))) (q (q (q (w 0x5444dd80431a46 0x348c1af80d4808b 0x11400580d3004a 0x4b418c833919ca) (w 0x1a600f805f07c6 0xbd449a82770ed9 0x89c06a8353029a 0x33e02f8151044a)) (q (w 0x2b3425289b7111d 0x2dec41488870a7e 0xfb20abc4e110da 0x9fc03a80e903b6) (w 0x59c2708d5300d2 0x55c0e6801f00be 0x354c0b380cf0c72 0x222c02f81cd07c6))) (q (q (w 0x55e034801f0566 0x49c098811b0015 0x20a40ed811882b3 0x8a40054119839a) (w 0x5220b0c1511442 0x25ec03780e903b6 0x49c0ad81610232 0x7340ab81350262)) (q (w 0x5bc42b411980d2 0x4640b18159026a 0x55e00f805f039a 0x13940ab83171051) (w 0x4640b1816d020a 0xacc02f888b00d2 0x222a00fc1cd003e 0x77c40682b3186e)))))) (q (q (q (q (q (w 0x208a034c01f03a6 0x408d88250b8a 0x41403488290016 0x21b40938131025a) (w 0x30744204069826a 0x77c06584b48233 0x46c07b813503a6 0x49c005811900d2)) (q (w 0x32e00f812d0262 0x20840f580c70215 0x46c08c80690196 0x4b409881270016) (w 0x79c4064069803e 0x89c17a880f0fba 0x58c037802506be 0x1a400f81cd01ee))) (q (q (w 0x114672800a80df 0x17c0b18339018f 0x11406c800a8197 0x288431a82b6808b) (w 0x58c022887901b3 0x7c0e6806900de 0x219c07d888a808b 0xac454340fb938e)) (q (w 0x3ec49b839e824f 0x3bc0058aaf10ea 0x32c406804501a2 0xf8c0e681511042) (w 0x1160378069003e 0xf640d4894b024d 0x82406a82231a46 0x5440a280710c76)))) (q (q (q (w 0x2abc49b8b7a80e3 0x1c0a340cb82a2 0x32c40584a50a62 0x544557881101a2) (w 0x107403c400780be 0x1c40a84e31016 0x2de440880711116 0x4a4407800b155e)) (q (w 0x544068805f01de 0x7ac0378069039a 0xcd434384ac800f 0x1c06c81f303d6) (w 0x30ba038c069008a 0x1e641487e5014e 0x18ec112814d0a35 0x3640b18075185e))) (q (q (w 0x29c0638118814f 0xce406c807100f2 0x1140f9800702c6 0x1a400f83e3039a) (w 0x192c433400780de 0x18e431d863f10ea 0x58c06c80cf10f2 0x74c0ef880d00be)) (q (w 0x7c0348007035a 0x1ff4003c1cd07c6 0x172a022c1d7003f 0xd2402fc3a5126e) (w 0x20ac18a81b10016 0x54402f406982a2 0x9b4062810a80bf 0x3c4258827880df))))) (q (q (w 0xca403781390016 0x2fb2037c16f103e 0x1bc09d800b01f2 0x7341f183df06d6) (w 0xdd40b7881f10c2 0xed43308557016a 0x11400387eb00d2 0x2140e480aa80df)) (q (w 0xb6c167813b0016 0x2d41ba806f044e 0x21842ab81cd076a 0x5bc40f805f0cc2) (w 0x11400387eb00d2 0xd3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,220453289377796),(2,13909876424615509008409),(3,824242848810827809),(4,136904298946775),(8,299601136839274751560570314774),(12,2072663),(15,824194469426634776),(16,106115556941876),(19,19647332230744382502076436),(20,5679552591308545075621714878210068),(22,1613965),(23,126035128867268016761905172),(24,12953264180),(25,4612172442924828844057),(26,139103321989303),(28,299612320805058741430701465604),(29,436884902009806879),(30,1396149973036736519),(31,1022567792110830957768873287701),(32,609136323132679394372253704198),(34,824194469426634783),(35,16711688345),(36,470467693448185180483509993616),(37,4058720597063177076756),(38,7010586999660842557492),(40,1261037034399776773),(41,1697923586482249759),(43,139103321989175),(46,1261030437799796741),(47,64986515024260262116360222),(48,37782141889194051502514200),(49,1121500773102043188),(52,40878324885495393910778348489899671585),(54,84121834545192),(59,136903627317300),(61,1884261),(62,134702926586022),(63,1139534415212847257),(65,1072093855351326726978105770009),(67,119860794851527),(69,4259781443474712086255924619149459),(70,91270472073256),(71,136903627317395),(72,229254684622925),(75,8301967182756440096913),(76,36572404358780489159614468),(77,1753209),(78,8449383495065305981060),(79,1121499673590530100),(80,136905708208228),(81,563016480049365052),(84,4611956251999162499084),(87,103915459944500),(88,1022576254923767297631184207902),(89,557135888794662531743066685492),(91,96768030212136),(93,6896247072202693959308869023875076),(94,299612320325443395514253123604),(95,95119098552372),(96,1098981675118133300),(97,1098976176620339252),(98,127008962437172),(100,1040455773166428295),(102,2398346975800010866708),(105,95118292983860),(106,1107989974219931700),(107,1098981675118002228),(108,1121496922596737076),(110,391848905400360985),(111,126038966186406545745215548),(114,106115557187636),(116,136353804320784),(117,4462647634006995484622141202268293),(120,86321663205428),(122,106115557072948),(123,84122639835188),(124,86321663090740),(126,9002857882567748780084),(127,139102583783488),(128,1396198901304172575),(129,29319845686869884097708052),(131,1261025489930362899),(133,1026913084621398046),(139,139104932864215),(141,1031424930250530868),(142,557121078272726585324201902213),(143,1121531562246217780),(144,6288235297788053268561628361850898),(146,1008893188150665249),(149,1108012517094178982),(156,846769649215381556),(164,117658348363806),(166,16443547700),(167,92919806599220),(168,12282388532),(169,15090697690428794413064),(174,945823972488073720587438506014),(175,126459139391609),(178,67103352950413652806238343),(183,991319),(184,10404368998033204142103),(185,12550823988),(190,9224385467181551575197),(191,125905154768936),(193,1589821248144351237),(194,125905692565556),(197,125905155432500),(200,139100905775156),(201,11363649242107861958661),(202,37388999907752435458521975505206476936),(204,1139511321575981108),(209,9445872513898733871156),(210,130868618329269356340879401),(211,76473708738658527365038268),(213,76472859846120726573711412),(215,96725429056282854917668884),(219,103915527053364),(221,11806208974137992618001),(222,2031844),(225,68010157743385838343037070),(227,140754199961652),(228,103363288014900),(229,1153060604707446836),(231,1860053720004730927),(234,5838905373),(250,1098968479300739124),(252,58337201659966613343051918),(255,3800452653286959759407),(257,93694924139367856106356757),(258,6510272567),(261,1098976177224319028),(264,7121298999746992775313),(265,9003042540048075620404),(267,841883854915997354989109583892),(269,1396182408629723183),(270,1072082068324585489291119149080),(272,11363464594522804396052),(273,139100905914420),(275,1107986125392363572),(278,1031422181135917108),(279,1753212),(282,124807187562548),(285,124805576818740),(286,1387137825643986969),(287,968361341596360756),(289,77378373754333264321159318),(291,73752887513523093794529332),(294,77380587498732847335899188),(305,1031427681042202664),(306,4058720597063177322528),(307,1031424931592904756),(311,1035932929870848134),(313,702630266849992724),(317,9445746381771072979101),(322,136904567349401),(325,1031424930988851252),(326,37479061866046405432672284),(329,135802303709236),(332,11363464595622852960301),(334,114859759342613973703311405),(338,945901050953964764166638805086),(341,12819341489),(342,37782510918652767135768600),(343,5838921759),(353,1040435979809374260),(356,1261043633348616209),(360,1035953269224972318),(361,85772107948053),(362,5608481308422950846488),(364,10200981525),(366,6936691930377273630772),(367,1031427681043161140),(371,76171514123194872280326196),(375,544988884917018649),(382,827433),(387,1040455223410417817),(388,135805055303732),(389,1098981673708707892),(393,13909408037609878773813),(397,1866130252360779871084523250941964),(398,1067465274826399796),(400,86321663098932),(401,4612100382582011887636),(404,968374536339898420),(407,9002835359620735737908),(409,1035951070872805472),(415,1139547611432755252),(416,126456723087424),(417,102770058100297410422054917),(422,104465886920854),(426,945823972746265074029241401375),(428,841872979638681768753091018772),(430,1015895),(431,135800693096500),(432,126941712344346214680379418),(434,186923150901267),(436,1878051626175340564),(438,940944446718709452740103675948),(439,186923151171603),(440,2039849),(454,66526963572767),(455,37478951172067865758367772),(457,106115557081245),(458,210014103363639),(459,9003042535650029117492),(461,139100905914525),(462,11275280487),(464,841872978125832581925652955188),(475,1819489987813892140),(477,86867257516085),(486,1720435537103675423),(487,563016481123344404),(491,106115691282591),(498,10330469437794794242065),(503,67103315912816914783772817),(507,1013428126947205273),(524,124830114095222513684111382),(531,74357129229057803783684231),(536,626473226191728011716364329117),(537,222652782518278),(541,186922479812617),(545,224306412503116),(551,1867879),(553,10470227989),(558,1099004218328096973),(562,1026904284836732952),(566,544988884917002265),(567,106115557081140),(570,14094852772111974023247),(588,4612118415124342620176),(597,1697925782686834733),(605,227805752716839498075793948684),(610,3800421121491558670358),(616,3210048754887929675801),(618,999917878962077846),(629,614092616688596178394959511687),(631,12986944727088527310875),(633,1387141674538803220),(635,7748727293939270622022410609287230),(638,8191327264456335212694),(653,15302197369),(655,123709890871453),(656,9076667379610442629286),(665,124807321936022),(674,9076811514592278274198),(678,1040457421293019302),(679,1121516718168203417),(681,563017031751573564),(688,2629943),(694,1035953273654157408),(713,15238051037014467027031),(714,68010194893611054185111712),(715,125354795540508),(717,129757741613220),(729,9298122869237550063666),(733,1153060608063275196),(735,3579082717201176887313),(737,31133049836272646025846804),(744,544988887534764064),(762,193520556679200),(765,1035911484024463381),(810,1711436585125814331),(832,8191322758108935544991),(837,13909408037609878831157),(846,213856219611140),(847,8389042205),(848,216055242866692),(850,1711498158918287452),(852,222652312633348),(853,1842126182913671193),(856,68727597662268),(857,864776896871931929),(859,3547445),(864,213861052039244),(868,218254735982601),(869,153387912511564),(872,3449113),(873,3514649),(874,3547417),(875,3186971),(876,62870046294216368882516103),(880,3350811),(883,3547421),(886,3547423),(889,3252517),(896,1139540463600836772),(897,222657145061452),(898,217707194990636),(900,222105241501740),(901,224854020571180),(902,2140043014223769698320),(903,121332028120386471392262094857),(907,116011228913830),(908,1099004218327728277),(913,549495783079452719),(915,3547447),(916,1540287703248216083),(917,1026918033095172228),(918,1040435979809554582),(923,3547457),(925,11437445232199360462895),(929,224307217989731),(930,217709342736460),(932,1878068121400131634),(933,1711436585125765173),(935,33551012259561783586832428),(937,7969961814378463568007),(938,563000534983155732),(943,3514711),(949,139101174472756),(957,125357211459648),(968,1261038133911388167),(969,1884328),(973,972865490711134341),(975,1139514613868953628),(978,125354929758238),(982,1040435979809603759),(985,125356540370998),(986,7785350250756039655556),(989,9664471121),(994,1139547611433017559),(1026,1117018063188721767),(1050,193520556802127),(1055,1261037034869563414),(1057,4612122919271846379549),(1058,118209782268051),(1061,102770058298475037694599188),(1064,10330320810210863775751),(1072,711647910324084761),(1096,1589823998802698269),(1098,37782510954674965541232662),(1105,7674638256168252850309),(1107,1387141674270367769),(1109,3383639),(1110,3383607),(1111,2547993),(1113,1720443783642275871),(1114,3416445),(1115,84629271732816998652125189),(1119,1531274456075501574),(1120,4612109404625479065625),(1123,6383334645262242160775),(1124,864796143829500051),(1125,860288146155643045),(1127,3383679),(1131,562995037760364564),(1138,2531613),(1142,125354526957592),(1143,3137889),(1144,4058720597062372016160),(1145,126454307168284),(1147,3449141),(1148,3416405),(1149,12987070831176628838425),(1150,544971293066657824),(1152,3514721),(1154,3449173),(1156,9187491976835109216406),(1158,3579082725450399875092),(1159,15237402456538739040278),(1163,544968543952085017),(1164,544971293200875552),(1165,549492487027695647),(1166,4058707070319363227680),(1172,1441187618577842208),(1173,229256563433501),(1174,1387138925356941332),(1177,3320765255823988736044),(1187,84628128138279866016727065),(1189,105015844151461),(1190,3416373),(1191,1153060607593439420),(1193,1884201),(1196,855784546259771542),(1197,3514709),(1198,9335178527112722612397),(1200,103365100077108),(1201,210013231210558),(1203,1697908740726382630),(1205,1878038432035807252),(1211,3468402264855426572310),(1214,4095641100759972921388),(1220,1391681012522254396),(1221,4612100385331260874784),(1222,2398346975800010735636),(1223,1711436584387518493),(1227,1396151622304153638),(1231,707149264137011332),(1232,86321931657350),(1236,76171329678278180971315364),(1242,3449175),(1245,104465886683271),(1247,126458199482470),(1250,11363685274753373151252),(1254,37783433305410893599178784),(1257,1139531116677685405),(1261,1396149973036736550),(1272,1134990675491168309),(1275,563003285574303809),(1276,208915598770268),(1277,1396151622304178214),(1280,1531277205123276829),(1286,4095641104608263618604),(1289,19647332235247982129446932),(1292,869299744127836317),(1293,1153027619291390109),(1296,16712114228),(1298,1121530462063747225),(1299,140754200477748),(1301,140754200477925),(1304,604183958513105492054295412756),(1307,1787959290313760772),(1309,218254266122244),(1314,9445602261084499345565),(1317,9076653868811292082326),(1327,1387138925356941337),(1328,3579082729298824962073),(1333,10330424401798990340103),(1335,2629913),(1338,136905708314840),(1339,1396146124611698710),(1349,125358687567913),(1360,14362140743),(1365,1153027618216861757),(1367,1040432131183132807),(1373,79169199677481),(1376,6494006103054195196039),(1387,373841655125557252),(1394,25993897505195122300600324),(1395,4612122919274463871008),(1396,53332421361696),(1398,1396149973036507155),(1400,193520556793888),(1404,1720435537305067551),(1405,1720545485649223727),(1409,1396146124611641369),(1410,1585335794821365792),(1413,210014908588079),(1417,544953148775759880),(1420,210013029621815),(1422,14094897806459651350560),(1428,4021840617514677665836),(1429,1819489987478298665),(1432,19647332235236435579551764),(1433,1445673074249859080),(1434,76473561164703735578198173),(1437,4612122918172804513823),(1438,222657614962764),(1439,217709812637772),(1442,1261043631469527057),(1448,3579091739247663906836),(1451,62870636662092569238446220),(1460,7969961814378463568020),(1466,1867897),(1476,52896666541324006669254792),(1478,1035925232349929606),(1484,1387141674270367764),(1487,10330613566177009647636),(1488,1531277204183556121),(1492,14315015698960621871108),(1495,544953148775776276),(1507,140754468937943),(1508,74357461301979076927676551),(1510,36876037950897827520856105),(1513,7121289985950399848601),(1516,11806208975238779346969),(1517,1441187618913247257),(1520,1441187618913443888),(1523,138554371571901),(1531,136904567357623),(1535,224306882388046),(1539,1540287703248683030),(1540,16040706225),(1544,4612149924926826389552),(1552,819738698689454101),(1553,1884281),(1574,604183958513105505248636518492),(1591,136904298913985),(1596,125359358943328),(1597,76473782561670216627486877),(1600,3505273228957730586668),(1601,123709689569425),(1609,1648378493358686257),(1610,405366852047486982),(1613,1540278906819698713),(1614,1108016365720846375),(1626,1441187618107940889),(1628,855784545655709849),(1629,968380035039019167),(1630,1842007985816510510),(1633,126457663250599),(1634,1441249191900143648),(1639,945823066051981443245023903788),(1640,1396149973305188390),(1641,1720442134777831503),(1642,1878056573977665561),(1646,30829748429675369062522886),(1648,1878069772278227021),(1650,63475357754257671850197139),(1651,12545173132138401669149),(1655,1720442135247331383),(1661,106115691372716),(1666,1139536614974324900),(1681,105015642783903),(1690,1950091627557322772),(1693,100615985488004),(1696,824254950418931862),(1738,9076694401208206639236),(1740,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2637238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x42a037c7ad05a1 0x8b403781b70272 0x35409d800b01f2 0x5bc40f805f00d2) (w 0x52202fc04502a2 0x116022805f0c76 0x94015819501d1 0x5bc3fa800b03da)) (q (w 0x1c0e6813d026e 0x25641ce402b8c7a 0xac28086b080bf 0xdd40db8d2300be) (w 0xa4c1af820b1116 0x26fc30281510332 0xae31d80450c72 0x112c0cf849d0db1))) (q (q (w 0xd2c02180970382 0x24c309860f02fa 0x20dc0b78a8a80bf 0xd3469188c704ce) (w 0x1ff40f680e900be 0x3e40788d3b0016 0x1c0e6863b0056 0x682015c0450c7a)) (q (w 0x1a604281c9023a 0x365434087b50a35 0x35469180d304ce 0x26c0a0854b047e) (w 0xae0a880450056 0x1163e781f10fb9 0x1be0f681f30fed 0x2c4638aaf0665)))) (q (q (q (w 0x348c0db80d305ba 0x1c60a880d5044e 0x34ec07c822d18f1 0x57a038c15100e2) (w 0x34ec07c822d065e 0x1e631c860502a2 0xccc6a081b705bd 0x1c431c80790ada)) (q (w 0x1bc02287fd03e2 0xae003802b024a 0x2c04f894b1581 0x3e407881b70112) (w 0xd4c1138d2307b2 0x21e431a806301b2 0x1cac04f407182a2 0x99c04488c71582))) (q (q (w 0x348c07c82d5036e 0x18c06c8353044e 0x1c40f887ff0c6a 0xac0c781cd02a2) (w 0x1c0378045024a 0x945c4834e80e3 0x30c0428d23036e 0x18d4012c20b01ae)) (q (w 0x1ffc16a800b1442 0x9203cc18f02a2 0x34ec510863501f2 0x4dc03c81f110f2) (w 0x1bc0228071027a 0x1c0e68151024a 0x147c07540258056 0x3e4451849b093a))))) (q (q (q (q (w 0xb34022c00b012a 0x2b2037c137027a 0x3e41168085048e 0x5f469d8c83009a) (w 0xd3c03e87170c1e 0x5441ed809500de 0x2c07c806880df 0x1bc09b813d036e)) (q (w 0x1a40eb882680d3 0x1c3fe81cd004a 0x2c11688ec80d3 0x1fac09e813705aa) (w 0x1f3c00081db0ff6 0x63c00381510ffe 0x1f7a037c0690056 0x3e411680718b8a))) (q (q (w 0x4dc000800b0fc2 0x7b443087e5027a 0xac0a8806900de 0x348c133807080d3) (w 0x1f9400080630fc2 0x1a401581ed10c2 0x20dc133846480df 0xb543f5825d1a46)) (q (w 0x3640ed87fb06a6 0x1f3c000863500c6 0x1c0a8806f0ffe 0x18e034802b031e) (w 0x4005825d0f25 0x3641a980f101f2 0x1be03481510c6a 0x6dc06982dd0015)))) (q (q (q (w 0x112038c3db1a46 0x184c1368b8d19ca 0x354161834d009a 0xa4a022c32100e2) (w 0xd344dd805f0166 0x231c402404d81aa 0x320c0268d2304ce 0x2abc04988870386)) (q (w 0x75c0378829008a 0x940348063003e 0x7e0e681510056 0x1ff400f81e31025) (w 0x27dc1ae4007800e 0x96670835c803f 0x84a015c1510a41 0xe040174045829a))) (q (q (w 0x1362848498805f 0xd0a02fc8c90115 0xbc441b406381c2 0x1be179883680d3) (w 0x20da038c0bf106d 0xbdc41b407985d6 0x216176883680fb 0x20da03ac075106d)) (q (w 0x1ac41b407380e6 0x22e0a7883680d7 0x20da04ac257106d 0x96c41b409784b2) (w 0x27e12f88368137 0x20da053c231106d 0x97441b40ab846e 0x2ce13e8836815b)))))) (q (q (q (q (q (w 0x4205ac283106d 0x32d45ed80118536 0x2fe1df810d03ae 0x4648c801107d1) (w 0x30e0a6817f0b39 0x31e31c809f0b79 0xd341fe80950725 0x1c32065c14107aa)) (q (w 0x211400540cf9616 0x4c69a40d380e6 0x18fc04c8b130f62 0x78c04cc0db06fe) (w 0x10cc1b286a881ab 0x5dc21c84ee81af 0x2e401b80030dba 0x157424780808007))) (q (q (w 0x2b5c0018b3f0512 0x256c5d08a0108ae 0x28ec45386bb0e36 0x55401b8ae50d3a) (w 0x38c44883690d9e 0x239445340038172 0xdc0018ae50336 0x38c1b486cf02aa)) (q (w 0x180425d40038172 0x4c00a800f0636 0x241447b884a801f 0x3c00181970dc6) (w 0x38c1b486cf02aa 0x10b4027872c8007 0x2d5a007c0c719f6 0x187c27b4013810a)))) (q (q (q (w 0x4141a68353076a 0x22ac31c809f0832 0x2ac0594015919e 0x1e6c3a9899e809f) (w 0x50c1a6408196d2 0x22c4b04085815a 0x27c069408b81ee 0x2dc6cc808c8157)) (q (w 0xd4c46580b481a7 0x1841ae40b5869a 0x5fc1454061877e 0x7400d892c81b3) (w 0x761bd84f28037 0xb9459583b719a1 0x38604f854c81b7 0x2ca05ac0b50119))) (q (q (w 0xaa074c34f0556 0xae07a846f012a 0x10c14a8071016d 0x94c45f4043812e) (w 0x10e02180b280e3 0x29c044806f0571 0x1794053859880df 0x1cc00540898c56)) (q (w 0x3ae18880a780da 0x3be05681430651 0x1e32078ccbd0885 0x3de1b6822b0de6) (w 0x2002037c5e500dd 0xe8207dc7eb08da 0x166c2cc84090c3e 0x4362ec810b829a))))) (q (q (q (q (w 0x21ec42c846d102d 0x47602a80b68233 0x28c3d4840901bd 0x1f410840a38c7e) (w 0x4361ba810c81bf 0x854202807904f5 0x4d405580b4824b 0x49e2c380c9013e)) (q (w 0x1c642308be712c1 0x5fc0a685990b3a 0x5cc06041298b0e 0xedc0528918825b) (w 0x123c221870302a6 0x7c431f87b10daa 0xc744b040a5892a 0x16642ce871908c2))) (q (q (w 0x4de2c3817f029a 0x4e62848359079d 0x2e7a09dc4eb0015 0x42635484330212) (w 0x1c3a09ec13f084d 0x2fc413406580ca 0x11ac22541438ffa 0x51e51b8a76828b)) (q (w 0x5261448b290e95 0x5d20a1c14310c5 0x2e60da81b30172 0x58a0a7c0f30015) (w 0x2c0798157826a 0x2141a88311014e 0x6c35040858c76 0x48410186c7097a)))) (q (q (q (w 0x3ce1b782ff007a 0x2094090c637024d 0x26820acc81b0f4a 0x18ec05a8157015a) (w 0x2684258805e82af 0x55c1ed806d014e 0x7dc0978855010a 0x17c2e4815880bf)) (q (w 0x17e3fe838d07c6 0x18ec3bd81270681 0x1b40558c22810b 0x4d4042820d02ae) (w 0x17e02f87fd10aa 0x10ea042c0891669 0x23e40318ae50952 0x1ea402980370d6e))) (q (q (w 0x18fc5d78b130f62 0x17c07184bf03e2 0x2d404f8c22806f 0x2ebc589810500aa) (w 0x27c65d406381c6 0x7644318c23104e 0x18e42a863b00c6 0x1fa201bc05f006e)) (q (w 0x165c47988070242 0x1ea435b88f919ce 0x204a02fc63f0f62 0xf8c02f86b30132) (w 0x308c0938b7480bf 0x18c42a87fd0c76 0x10201bc03700be 0x308c44585bb0c6e))))))) (q (q (q (q (q (q (w 0xdd41bb863d0d36 0x8742808b99053e 0x27ec01e80f30406 0x12fc1df82ad00a6) (w 0x1ec435b87270aae 0xdc31f87a911f2 0x331405b405387c6 0x8f4589821f00aa)) (q (w 0xbfc02980e303e2 0x18fc3d886b70e6e 0x1564318053806e 0xf2c2f68c9d12cd) (w 0x1e9c467853715f2 0xa540bd804880bf 0xf5c03e80790256 0x161c1d3808917a6))) (q (q (w 0x1ac455580f28093 0x12444586970a12 0x161c02f8827025e 0x308c5ba820d0c6e) (w 0x155c25f863d0ffa 0x23e43d886b70e4e 0xdc02a863f0f52 0x2c640e7828c8093)) (q (w 0x12e42ac85090bfa 0x1b5400d88b7097a 0x1e9c46787a911f2 0x1adc11e829f01c6) (w 0x245c17f863f0f62 0x173c2e480388037 0x63c02980490036 0x87c682401b806e)))) (q (q (q (w 0x12f4496888b0812 0x161c28580e71256 0x1adc6118b751026 0x18fc3d488f90f62) (w 0x24ca00dc0370036 0x9a01bca0d079a 0x179c0a240278602 0xe6c14b86831266)) (q (w 0x186c1878095052a 0xee41e08351069a 0xe60a089d3076a 0x1d4271812f02d5) (w 0x22bc39d404983ee 0x123c38640538d56 0x14d447881ff123a 0x15841014055877e))) (q (q (w 0x17e1df803b07d2 0x1f3416086ed0171 0xa1c2f88037123a 0x17bc47840378a6e) (w 0x2142031c535091a 0xc0c39981230da2 0x1d650983e91662 0x1d202fc05f1319)) (q (w 0x1d601d80630d96 0x2ffc49980530ff9 0x283443f8055050a 0x141c28188850b8a) (w 0x17c1be83770002 0x14e42a84bf05fe 0x10c430b866f0109 0x32f415d8037104e))))) (q (q (q (q (w 0x9c03a8bff0dc2 0x140c0c7850100c6 0x209a01bc3350a0e 0x21fc01b83c30072) (w 0x221416c87fd0b8a 0x12fc28385030a02 0x40298a250c8a 0xde44486250c66)) (q (w 0x1ff43f18049104d 0xdc0f981f103be 0x142c40940379112 0x14244454037806e) (w 0x292a01bc0370073 0x138c04040499a46 0x44a9803680a7 0x4d402940379112))) (q (q (w 0x1561d7806e80a7 0x112a02fc03710ed 0x1f1402f406f8bc6 0x29bc0dd40758c66) (w 0x103c07b408187ca 0x2660588714810b 0x135430e845d010d 0x18cc0a089090a8a)) (q (w 0x189c2a584df0af2 0x308404087d6810f 0x17ec06640818fe2 0x320c55d80811822) (w 0xe0400080870012 0x21fc2a584df0af2 0x2cca004c1fd05fa 0x209c0eb8bdb00ce)))) (q (q (q (w 0x241c087fd01c6 0x17c03a888b0a02 0x34406688548013 0x10bc64181651576) (w 0xfdc2a785790b2a 0x137c1c080010a96 0x2f32033c20f00a6 0x215441382ff077a)) (q (w 0x24cc2e381488103 0x6942a082e50f82 0x2041de8c110e46 0x19441c08855104e) (w 0x14140008067110a 0x140410780530a22 0x17c03a888b0012 0x13542ca8cc28013))) (q (q (w 0x152c000814109fa 0x264453405389be 0xe043fe8855077e 0x7f402981ad097e) (w 0x25344e2835480a7 0x9c3978731119e 0x75c1e1803317b6 0xe0416c87fd104e)) (q (w 0x9e0008053110a 0x5ac0b68133029d 0x9c107808f014e 0x144402f84df0012) (w 0x140403a888b0a0a 0x2540244009806e 0x9e299834d0112 0xce43b81171115)))))) (q (q (q (q (q (w 0xdc01985131025 0x2f1a004c8890012 0x24019c8630d22 0x2dc035826e806f) (w 0xdd410f80df0166 0x14e03e88a714be 0x21da02fc3890441 0xde44480370072)) (q (w 0x2f22033c1fb0195 0x3024027406b8c6e 0x21142dc84250016 0x161c04f80c70192) (w 0x1a467d404f8c76 0x31bc4444075948a 0x260048863006e 0x50403480790091))) (q (q (w 0x66a01bc63b00ce 0x124424b86c11752 0x273429685350dce 0x263c32888430f82) (w 0x26245cc40498716 0x157c0c18a3680cf 0x1c143848b3d112a 0x60c47c80ba80fb)) (q (w 0x124407840818ee2 0x24a42b28835057a 0x1de44fd896307d2 0x1b5445688cf0e6a) (w 0xefc0f886cd0da6 0xc367883e810f 0xe0f280e306d2 0x1994253840b1651)))) (q (q (q (w 0x23e445a84b7097a 0x12f420780d68113 0x1c6c0e7895b0e12 0xfba047c0e30e2a) (w 0x5c02440998a96 0x5e05483230542 0x29a024c3d70801 0x29e0b5816701da)) (q (w 0x2a666988ef1069 0x27ec031820300e1 0x2444994071877e 0x18c2fe87710be2) (w 0x157c132837d06ee 0xec1e1891b15d2 0x12201dc1df0a6e 0x12650d81fb00d2))) (q (q (w 0x12e29b81d90095 0x204c01d837f0005 0xe43b87fd110a 0x202013cd23004d) (w 0x23e4038815500b2 0x1de43b887270daa 0xec0f881030aca 0x1aac574844280b3)) (q (w 0x1a60f883bf010e 0x1a442a8141004d 0x15402c8491091a 0x16fc413887f0fc6) (w 0x221416c803b0b8a 0x400484bf0ffa 0x137c43b88890c66 0x12fc01980031112))))) (q (q (q (q (w 0x222426f80010012 0x7941c580168007 0xb4c3fe88131116 0xe2404440178012) (w 0x24344e68771081a 0x1b4c3c84027960a 0xdec1c4871b011e 0xdc42a806700a6)) (q (w 0x7640f788270fc6 0x1f2019c6510002 0x19c391837b0712 0xe244be403b8ca2) (w 0x2cec0258b5106f6 0x215401b88270a6e 0xcc01384910076 0xb6444586510152))) (q (q (w 0x5c3fe888510c6 0x27c444480010012 0x222426f88770006 0x282001c88906e2) (w 0x1d409240098b8a 0x244424017842a 0x222400186330002 0x422788848007)) (q (w 0xe0018889050a 0x260248a190249 0x16e414785f7001d 0x161c31c809f0256) (w 0x161c04f85b8801f 0x17c00e8cce804f 0x1d843af86b70f96 0x25dc64d85110a0a)))) (q (q (q (w 0x129408786510a7e 0xa8c042403381c6 0xbc4b58cd5064a 0xbe1c0894d116a) (w 0x286c02480790725 0xd4c07580b4806f 0x7e201dc639013e 0x11c3fe40498126)) (q (w 0x754436404790c6 0x8ba025c8130006 0x107453040538006 0x22240008885008e) (w 0x21dc01c800310da 0x7a01cc0530cc2 0x21b400088851542 0x21dc01c88890006))) (q (q (w 0x5e34a8016803f 0x2152004c6950011 0x2600b80090776 0x41441383d50485) (w 0x170c262803310aa 0x38c00088850012 0x264318695042a 0x1d1464a86c9087d)) (q (w 0x301c23a804d0226 0x1d6c3e382c90e52 0x2a8401786cf0e7a 0x14142888651094a) (w 0xe0443680e30eaa 0x21b40048001110a 0x12c44480530006 0x444285cd003e)))))))) (q (q (q (q (q (q (q (w 0x2fdc42a40099112 0x22142e2806110fe 0x1ff427280470002 0x2224001886d0012) (w 0xfc05e4003803e 0x26001863f0f4e 0x5e3828cdd028d 0xc00d800910d9)) (q (w 0xc2e487fd10ee 0x7e31c80268013 0x2154431804f001d 0x21b2007cc2316ea) (w 0x215404f85930036 0x2431f87a71846 0xc2ea88770006 0x15c01a88548013))) (q (q (w 0xbe06a8002804f 0x1e441be83770081 0x1c9c17f89971732 0x18fc3d886b70daa) (w 0x1ea2019c5870006 0xd6001863f19aa 0x6bc0aa810700c9 0x209c15d81d7196a)) (q (w 0x215404f80990256 0x2dd42c380550066 0x204c0718b450fc6 0x222c0138863005e) (w 0x1cdc44286370012 0x18fc3d886b70daa 0x1ac00540278006 0xed40e284a302f2)))) (q (q (q (w 0x1d0c4ed81050e92 0x152c00680510326 0x209c00b870b19ba 0xbfc5818791039e) (w 0x1c9c3d387a9110a 0x18fc3d886b70daa 0x3c001400d8006 0x74006400f87c6)) (q (w 0x85432887b10d6e 0x3c255869f1026 0x3607180030c7e 0xe0401a800510fd) (w 0x24013800d10c6 0xa002c0030c7e 0x1600280098baa 0x21b4006c16f0005))) (q (q (w 0x1ff400185c9000a 0xdf414c8be0800b 0x5e5ba8002801f 0x120401d81310859) (w 0x18e400f80e1024e 0x7600b8885000a 0xc1c0538101104d 0x18fc10787b10e4e)) (q (w 0x138442a869f1026 0x21b443b80050006 0x17b41ca401f803a 0xf412480410b72) (w 0x1adc467800f13f6 0x1ec43d387370e4e 0x1fc431863f077e 0x161c00288551116))))) (q (q (q (q (w 0x7c43b86370006 0x221400b801d10da 0x27c65c881e801f 0x1a2c42783b50786) (w 0x1643580050626 0x3e001816f001d 0x18fc102800510b5 0x8bc00185a3001e)) (q (w 0xc2d1800f0036 0x16cc01b881e800b 0x19844598697001a 0x233c00282ff0c7a) (w 0x3c2ab863f0f4e 0x6c11780030b46 0x1600185a3001e 0x24043d985890549))) (q (q (w 0x1ebc45a88cf002a 0x1431f87a90f4e 0x168c00785310006 0x6c43680191116) (w 0x1600185a3001e 0xe0028c230005 0x16288850502b9 0x2ca2001c0090005)) (q (w 0xaac4dd400988a2 0x3605680b3011a 0xc1fc80e50085 0x28c08689f8801f) (w 0x2c03980d2802b 0x88c0968294802f 0x2dc04681cb012e 0x88a00cc00300da)))) (q (q (q (w 0x1cc045808d0136 0x7d400c800b002e 0x53444580178006 0x155c1f1869b02fe) (w 0xc00a40198006 0x6e6118888802b 0x6400186610252 0x6644485d50ffa)) (q (w 0x64001803110c5 0x2c7464940198ffa 0x36c1ad8395049e 0xefc49483e91656) (w 0x4ea00ec79703e2 0x178c07c844b0aa2 0x69c4a7824d0c1e 0x8fc4e981910346))) (q (q (w 0x16c174401f8006 0x2ffc51d871102a6 0x2c6458e8b3f167a 0x1424283838f06b6) (w 0xba2013c0030536 0x85c05284330e22 0x9c2e885650a6a 0x11b410d829b0222)) (q (w 0x2bc400883e915da 0x1cdc0f883bf1252 0x23e43d886d50e4e 0x24043d388cf0f52) (w 0x72008c63f0f5e 0x44535805d0212 0x1c9c36a88cf1202 0x1ec43d387af0e6e)))))) (q (q (q (q (q (w 0x6442a81f10c7e 0x159429680088023 0x4e2004cb1d0abe 0x5fc4b0823501a2) (w 0x20ac00ec003029a 0x9e0018021006e 0x19442a983750039 0x23e417780270232)) (q (w 0x155c34b863f0f52 0x175400c801110c6 0x207400f8808803b 0x10a00fc0ff0d36) (w 0xa2013c00302fe 0x9c19080fb07ae 0x5cc4ae829500f2 0x258406080d10c36))) (q (q (w 0x1404285879f003e 0x5fc0a58557029a 0x1024061401f8006 0x258411a80d1097a) (w 0xbbc00f88630ed6 0x1ec436a800302fe 0x7e31f87a911f2 0x7a013caf1128d)) (q (w 0x64008801d0baa 0x1a94085401190aa 0x6600188f9116a 0x2bec06784950e9d) (w 0x1f1c49488fb19de 0x6439887210ee2 0xe145738ae90a6a 0x262c1df837506f2)))) (q (q (q (w 0xc328817f03e2 0x258411a8c4c8033 0x7e1cb8960803b 0x1f043e680090cc9) (w 0x262c1c280830ef2 0x72004c1f10ca2 0x222200ec003029a 0x1dc11740118022)) (q (w 0xa600880030ffa 0xf8c10282e710d9 0x198402387fd10aa 0xc00885570052) (w 0xbe1ba801e8053 0x9a004c5090011 0x1cd436889010bea 0xfa2013c1f10e66))) (q (q (w 0xefc0318027005e 0xc0f8814d02fe 0x9e000888512a6 0x222c013833f10c5) (w 0xc1ae886d0c66 0x11405789a8804f 0x34422989610476 0x62017c003029a)) (q (w 0xa442a80270a12 0x9c2c480090022 0x26008802910aa 0x122c3dd809d0025) (w 0x27340698023104e 0x3c1fd823b1676 0xdd401080f508de 0xbc328801d1462))))) (q (q (q (q (w 0x5340bf8309144e 0x1424330814b0002 0x218c0148855004e 0x173400180110012) (w 0x3e0088001110a 0x2c1fe813f0091 0xc2c0c2818b07ae 0x740018021029a)) (q (w 0x84102865110da 0x7643f18813104e 0x3c0e681ef03ca 0x9c284800910c6) (w 0xc008802910aa 0xc0a6801e8013 0x4600180fc801f 0x542009c0030299))) (q (q (w 0xc0c840198006 0x7e001811e803b 0x88a010c003038d 0xc08d40238006) (w 0xa600182d4804f 0x312017c0030611 0xc0d540318006 0xd600183208067)) (q (w 0x5fa01bc0030185 0xc00340398006 0xee00181f4800f 0x36201ec00304c5) (w 0xc077403f8006 0xae001802a8083 0x4da021c0030251 0xa1400d40038006)))) (q (q (q (w 0xbc00f401b8b46 0x6c436401f8072 0x21dc00f888902de 0x6e2e687fd0012) (w 0x1c0400b8679001d 0x1ff42ea80130072 0x6c44280011112 0x3c2ea8042801f)) (q (w 0x6c44280011112 0x5e0048876801f 0x233c05f80050029 0x1e9c39b88f9116a) (w 0x2431f87b10f52 0x1b5c3c44005877e 0xcec1b085df02e2 0x320418283790caa))) (q (q (w 0x1edc3938025053a 0x1d6c4da82510e5e 0x301c268890f0ec2 0x45432883bf083a) (w 0x14e415780dd094a 0x1c6400840099182 0x5600986110c2a 0x44016861f006d)) (q (w 0x7401c80130066 0x31ec09e806e8023 0xd438c86170c3a 0x744e980150022) (w 0x12fc00980051116 0x50c0fe854b0072 0xf8c31f87b10e6e 0x1600b800f0296))))))) (q (q (q (q (w 0x222431984df14e9 0x5600b85c90023 0x5541c1821b00c9 0x114c0f18bd91232) (w 0x1cdc0a580051026 0x1ec43938aed0daa 0x221400088890c7e 0x17541df800f002a)) (q (w 0x5444280011112 0x22240018c22800b 0x31bc44485d518de 0xe00b800510c6) (w 0x444285890011 0x161ae816f1112 0x17345158039005d 0x444288630d2a))) (q (q (w 0x21b4002816f1112 0x215400780170006 0x254011888a8007 0xe400c863b01d2) (w 0xd744368003007a 0x9c01d800a800b 0x2600180390026 0x2e00180410ffa)) (q (w 0x3400488d70051 0xe4005886d094a 0xc01f80d1007a 0x4740aa4009800a) (w 0x23f43d882e10daa 0xf41ba80390c7e 0xc003803f01a2 0x1a6401040078012)))) (q (q (w 0x1433083e31112 0x1c0088003000e 0xd42528272800f 0x14003800d10da) (w 0xfc068803d0072 0xac43140058006 0x14001803d0c76 0xac31a8888800f)) (q (w 0x1c436886302de 0x16001803d000a 0xc002803112a5 0x21fa002c1bd0007) (w 0x14000807b0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h52 h56 h58 h59 h63 h64 h92 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u42 := (R (R (R Z4120 u56 56) u106 106) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2637238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3940,(R u1 Z3 1),(R u1 Z3 1)⟩,Z809,(R Z1655 u92 92),(R u57 Z2928 57)⟩,⟨⟨(R Z270 u5 5),Z4145,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1996 101),Z3208⟩,⟨(R Z510 u106 106),(R u57 Z1242 57),Z2329,Z3517⟩,⟨Z656,Z1513,Z2487,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3972,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,Z1785,(R u121 Z2944 121)⟩,⟨(R Z352 u69 69),(R u21 Z1082 21),(R (R Z2060 u100 100) u120 120),Z3319⟩,⟨Z534,(R (R Z1312 u28 28) u58 58),Z2371,Z3574⟩,⟨Z718,Z1539,(R Z2593 u116 116),Z3840⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z930 u81 81),(R u37 Z1873 37),Z3090⟩,⟨(R u65 Z437 65),(R u21 Z1132 21),Z2188,Z3408⟩,⟨Z557,(R Z1367 u59 59),(R u63 Z2402 63),Z3661⟩,⟨Z771,(R u63 Z1562 63),Z2646,Z3879⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4072,(R u36 Z157 36),(R u36 Z157 36)⟩,Z972,(R u101 Z1937 101),Z3158⟩,⟨(R u42 Z474 42),Z1182,Z2256,Z3449⟩,⟨Z609,Z1470,(R Z2459 u64 64),Z3724⟩,⟨Z788,(R Z1605 u127 127),(R (R Z2777 u53 53) u56 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,Z1712,(R u121 Z2932 121)⟩,⟨⟨Z287,(R (R Z4162 u56 56) u120 120),Z287,Z287⟩,(R u21 Z1046 21),(R u101 Z2000 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z515,(R u121 Z1265 121),(R u42 Z2341 42),Z3524⟩,⟨(R Z668 u69 69),Z1518,Z2541,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,Z1811,(R u121 Z2976 121)⟩,⟨Z396,(R u85 Z1103 85),(R u57 (R u42 Z2074 42) 57),Z3325⟩,⟨Z542,(R Z1335 u92 92),Z2382,Z3593⟩,⟨Z722,Z1543,(R u52 Z2601 52),Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4046 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,(R u101 Z1895 101),(R (R Z3102 u92 92) u116 116)⟩,⟨(R u65 Z447 65),(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨Z564,Z1384,Z2413,Z3670⟩,⟨Z775,(R u63 Z1571 63),(R u52 (R u36 Z2655 36) 52),Z3883⟩⟩,⟨⟨⟨Z172,Z4125,Z172,Z172⟩,Z982,(R u101 Z1941 101),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u42 Z479 42),(R Z1205 u56 56),(R (R Z2271 u100 100) u106 106),Z3460⟩,⟨(R Z615 u92 92),(R u85 Z1484 85),Z2467,Z3742⟩,⟨Z792,(R (R Z1629 u28 28) u64 64),(R (R Z2802 u117 117) u120 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,(R u42 Z1729 42),(R u121 Z2936 121)⟩,⟨(R Z298 u69 69),(R u85 Z1062 85),(R u36 Z2022 36),Z3303⟩,⟨Z520,(R u121 Z1277 121),(R u42 Z2346 42),Z3550⟩,⟨Z674,Z1527,Z2560,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,(R u36 Z1822 36),(R u121 Z3027 121)⟩,⟨Z403,(R u85 Z1108 85),(R u121 Z2106 121),Z3331⟩,⟨Z546,Z1339,(R u63 Z2388 63),Z3615⟩,⟨Z747,Z1547,Z2633,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,Z954,(R u37 Z1908 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z459,(R u85 Z1158 85),Z2214,Z3434⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1390 u92 92),Z2426,Z3710⟩,⟨Z779,Z1582,(R u52 Z2662 52),Z3896⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,Z989,(R u37 Z1962 37),Z3187⟩,⟨Z491,Z1219,(R u37 Z2287 37),Z3488⟩,⟨(R Z640 u5 5),(R u85 Z1493 85),Z2474,Z3759⟩,⟨Z796,Z1640,(R u63 Z2824 63),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z822,Z1765,(R u121 Z2940 121)⟩,⟨Z343,(R u21 Z1077 21),(R Z2035 u56 56),(R (R Z3314 u120 120) u127 127)⟩,⟨Z528,Z1294,Z2359,Z3566⟩,⟨Z696,Z1533,(R Z2589 u116 116),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,(R u36 Z1831 36),(R u121 Z3040 121)⟩,⟨(R u1 Z417 1),Z1128,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3341⟩,⟨Z551,(R (R Z1363 u28 28) u59 59),(R u63 Z2394 63),Z3620⟩,⟨Z756,(R u63 Z1557 63),(R Z2642 u116 116),Z3874⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4063,(R u36 Z150 36),(R u36 Z150 36)⟩,Z968,(R u37 Z1913 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u42 Z469 42),(R u85 Z1168 85),Z2220,Z3443⟩,⟨Z598,(R u21 Z1449 21),Z2439,Z3716⟩,⟨Z784,Z1591,Z2753,Z3903⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4138,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1027,(R u101 Z1985 101),Z3199⟩,⟨Z502,(R Z1231 u120 120),(R u101 Z2311 101),Z3500⟩,⟨Z645,Z1504,Z2483,Z3764⟩,⟨Z805,Z1647,(R (R (R Z2856 u117 117) u120 120) u127 127),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3943,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z810,Z1656,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z271 u5 5),Z4146,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1997 101),Z3209⟩,⟨(R Z511 u106 106),(R u57 Z1245 57),(R u42 Z2330 42),Z3519⟩,⟨Z663,Z1514,Z2488,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3973,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R Z1791 u33 33),(R u121 Z2945 121)⟩,⟨Z370,(R u21 Z1083 21),Z2064,Z3321⟩,⟨Z538,(R Z1313 u58 58),Z2375,Z3575⟩,⟨Z719,Z1540,Z2594,Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z931 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3099 u116 116)⟩,⟨(R u65 Z440 65),(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3412⟩,⟨Z558,Z1378,Z2404,Z3663⟩,⟨Z772,(R u63 Z1563 63),(R u52 Z2649 52),Z3880⟩⟩,⟨⟨⟨Z158,(R (R Z4075 u56 56) u120 120),Z158,Z158⟩,Z979,(R u101 Z1938 101),Z3178⟩,⟨(R u42 Z475 42),Z1187,Z2259,Z3454⟩,⟨(R Z612 u92 92),(R u85 Z1475 85),(R (R Z2460 u44 44) u64 64),Z3735⟩,⟨Z789,Z1606,Z2796,(R (R Z3914 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3951,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z814,(R u42 (R u36 Z1723 36) 42),(R u121 Z2933 121)⟩,⟨⟨Z290,(R (R Z4163 u56 56) u120 120),Z290,Z290⟩,(R u21 Z1050 21),Z2011,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z516,(R u121 Z1268 121),(R u42 Z2342 42),Z3525⟩,⟨(R Z669 u69 69),Z1519,(R u52 Z2542 52),Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z906 u17 17),(R (R Z1812 u97 97) u100 100),(R u121 Z2977 121)⟩,⟨Z400,(R u85 Z1104 85),(R u57 Z2076 57),Z3327⟩,⟨Z543,(R Z1336 u92 92),Z2383,Z3602⟩,⟨Z723,Z1544,(R u52 Z2604 52),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3103 u92 92) u116 116)⟩,⟨(R u65 Z449 65),(R u21 Z1145 21),Z2198,Z3430⟩,⟨Z565,Z1385,Z2415,Z3689⟩,⟨Z776,(R u63 Z1572 63),(R u52 Z2656 52),Z3885⟩⟩,⟨⟨⟨Z173,Z4126,Z173,Z173⟩,(R Z983 u81 81),Z1958,(R Z3183 u58 58)⟩,⟨Z480,Z1213,(R (R Z2275 u100 100) u106 106),Z3463⟩,⟨(R Z616 u92 92),(R u85 Z1487 85),Z2468,Z3752⟩,⟨Z793,(R (R Z1631 u28 28) u64 64),(R (R Z2803 u117 117) u120 120),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3957 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,Z1757,(R u121 Z2937 121)⟩,⟨Z331,(R u85 Z1066 85),(R u36 Z2024 36),Z3306⟩,⟨Z521,(R u121 Z1280 121),(R u42 Z2348 42),Z3551⟩,⟨Z677,Z1529,(R Z2566 u58 58),Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,Z923,(R u52 (R u36 Z1824 36) 52),(R u121 Z3028 121)⟩,⟨Z404,(R u85 Z1109 85),(R (R Z2112 u97 97) u106 106),Z3333⟩,⟨Z547,(R Z1340 u92 92),Z2389,Z3616⟩,⟨Z748,Z1550,Z2636,Z3866⟩⟩,⟨⟨⟨Z139,Z4058,Z139,Z139⟩,Z956,(R u37 Z1910 37),(R u57 Z3111 57)⟩,⟨Z462,(R u85 Z1159 85),Z2217,Z3437⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1391 u92 92),(R Z2429 u127 127),Z3712⟩,⟨Z780,Z1584,(R u52 (R u36 Z2663 36) 52),Z3897⟩⟩,⟨⟨⟨Z181,Z4133,Z181,Z181⟩,Z990,(R u37 Z1969 37),Z3188⟩,⟨Z496,Z1220,(R u37 Z2291 37),Z3491⟩,⟨(R Z642 u5 5),Z1496,Z2478,Z3760⟩,⟨Z797,Z1641,(R u63 Z2826 63),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3965,(R u1 Z44 1),(R u1 Z44 1)⟩,Z823,(R u36 Z1770 36),(R u121 Z2941 121)⟩,⟨Z344,(R u21 Z1078 21),Z2046,(R (R Z3315 u120 120) u127 127)⟩,⟨Z530,(R Z1309 u28 28),Z2365,Z3569⟩,⟨Z697,Z1536,(R Z2590 u116 116),Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4032,(R u1 Z99 1),(R u1 Z99 1)⟩,Z927,(R u52 (R u36 Z1834 36) 52),(R u121 Z3041 121)⟩,⟨(R u1 Z421 1),Z1129,(R (R u42 Z2142 42) u58 58),Z3372⟩,⟨Z554,(R (R Z1364 u28 28) u59 59),(R u63 Z2398 63),Z3651⟩,⟨Z760,Z1558,(R Z2643 u116 116),Z3875⟩⟩,⟨⟨⟨Z152,Z4069,Z152,Z152⟩,Z969,(R u37 Z1915 37),(R u121 Z3137 121)⟩,⟨Z471,(R u85 Z1169 85),Z2221,Z3445⟩,⟨Z600,(R u21 Z1456 21),(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z785,Z1596,Z2770,Z3908⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4139,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1036 u92 92),(R u101 Z1986 101),Z3205⟩,⟨(R Z507 u106 106),(R Z1232 u120 120),(R u101 Z2317 101),Z3505⟩,⟨Z647,Z1507,Z2484,Z3767⟩,⟨Z806,Z1648,(R u57 Z2923 57),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,(R Z1657 u92 92),(R u121 Z2930 121)⟩,⟨⟨Z284,(R (R Z4150 u56 56) u120 120),Z284,Z284⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1998 101),Z3210⟩,⟨Z512,(R u57 Z1248 57),(R u42 Z2335 42),Z3521⟩,⟨(R Z665 u69 69),Z1515,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,Z898,Z1808,(R u121 Z2973 121)⟩,⟨Z372,(R u21 Z1085 21),(R u57 (R u42 Z2067 42) 57),Z3322⟩,⟨Z539,(R (R Z1314 u28 28) u58 58),(R Z2376 u106 106),Z3578⟩,⟨Z720,Z1541,(R u52 Z2598 52),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z932 u81 81),(R u101 Z1889 101),(R (R Z3100 u92 92) u116 116)⟩,⟨(R u65 Z441 65),(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3415⟩,⟨Z559,Z1379,Z2409,Z3665⟩,⟨Z773,(R u63 Z1566 63),(R u52 (R u36 Z2650 36) 52),Z3881⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4077,(R u36 Z159 36),(R u36 Z159 36)⟩,Z980,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z476,Z1193,Z2268,Z3456⟩,⟨Z613,(R u85 Z1481 85),(R (R Z2461 u44 44) u64 64),Z3737⟩,⟨Z790,Z1609,Z2797,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z815,(R u42 (R u36 Z1726 36) 42),(R u121 Z2934 121)⟩,⟨⟨(R Z296 u69 69),Z4165,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2016 36),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z518,(R u121 Z1271 121),Z2343,Z3545⟩,⟨(R Z670 u69 69),Z1524,(R u52 Z2545 52),Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,(R (R Z1813 u97 97) u100 100),(R u121 Z2979 121)⟩,⟨Z401,(R u85 Z1106 85),(R u57 Z2080 57),Z3328⟩,⟨Z544,(R Z1337 u92 92),(R u63 Z2385 63),Z3613⟩,⟨Z724,Z1545,Z2613,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,Z944,(R u37 Z1906 37),(R (R Z3104 u92 92) u116 116)⟩,⟨(R u65 Z450 65),(R u85 Z1156 85),Z2201,Z3432⟩,⟨Z570,(R Z1388 u92 92),Z2417,Z3707⟩,⟨Z777,(R u63 Z1573 63),(R u52 (R u36 Z2657 36) 52),Z3886⟩⟩,⟨⟨⟨Z175,(R (R Z4129 u56 56) u120 120),Z175,Z175⟩,(R Z985 u81 81),(R u37 Z1960 37),(R (R Z3184 u58 58) u64 64)⟩,⟨Z486,Z1214,(R u37 Z2278 37),Z3467⟩,⟨(R Z617 u92 92),(R u85 Z1488 85),Z2471,Z3756⟩,⟨Z794,(R (R Z1632 u28 28) u64 64),Z2806,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,(R (R (R Z1759 u97 97) u100 100) u106 106),(R u121 Z2938 121)⟩,⟨Z334,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2026,Z3309⟩,⟨Z522,(R Z1282 u81 81),Z2353,Z3563⟩,⟨Z678,Z1530,Z2586,Z3823⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,Z924,(R u52 (R u36 Z1828 36) 52),(R u121 Z3029 121)⟩,⟨Z405,(R u85 Z1110 85),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3337⟩,⟨Z548,Z1341,(R u63 Z2390 63),Z3618⟩,⟨Z749,Z1553,Z2639,Z3868⟩⟩,⟨⟨⟨Z141,(R (R Z4061 u56 56) u120 120),Z141,Z141⟩,(R Z959 u17 17),(R u37 Z1911 37),(R u57 Z3112 57)⟩,⟨(R u42 Z463 42),(R u85 Z1166 85),Z2218,Z3439⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1392 u92 92),(R Z2434 u127 127),Z3713⟩,⟨Z781,Z1585,(R u52 (R u36 Z2667 36) 52),Z3900⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,(R Z1010 u28 28),(R u37 Z1970 37),Z3192⟩,⟨Z497,Z1222,(R u37 Z2296 37),Z3495⟩,⟨(R Z643 u5 5),Z1500,Z2480,Z3762⟩,⟨Z799,Z1642,(R (R Z2829 u53 53) u56 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3966,(R u1 Z45 1),(R u1 Z45 1)⟩,Z826,(R u36 Z1773 36),(R u121 Z2942 121)⟩,⟨Z346,(R u21 Z1080 21),Z2052,Z3317⟩,⟨Z531,(R (R Z1310 u28 28) u58 58),Z2369,Z3570⟩,⟨Z700,Z1537,(R Z2591 u116 116),Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z928,(R u52 (R u36 Z1837 36) 52),Z3052⟩,⟨Z429,(R u21 Z1130 21),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3375⟩,⟨Z555,(R (R Z1365 u28 28) u59 59),(R u63 Z2399 63),Z3653⟩,⟨Z761,Z1559,(R Z2644 u116 116),Z3876⟩⟩,⟨⟨⟨Z155,Z4070,Z155,Z155⟩,Z970,(R u101 Z1932 101),(R u121 Z3138 121)⟩,⟨(R u42 Z472 42),(R u85 Z1170 85),Z2222,Z3446⟩,⟨Z604,(R u21 Z1461 21),(R Z2457 u44 44),Z3719⟩,⟨Z786,(R Z1601 u127 127),Z2771,Z3909⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4141,(R Z192 u100 100),(R Z192 u100 100)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1987 101),Z3206⟩,⟨(R Z508 u106 106),Z1235,(R u101 Z2320 101),Z3509⟩,⟨Z648,Z1511,Z2485,Z3769⟩,⟨Z807,(R Z1653 u92 92),(R u57 Z2924 57),(R (R Z3936 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,(R Z1658 u92 92),(R u121 Z2931 121)⟩,⟨⟨Z285,Z4151,Z285,Z285⟩,(R u21 Z1044 21),(R u101 Z1999 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z513,(R u57 Z1251 57),(R u42 Z2340 42),Z3522⟩,⟨(R Z666 u69 69),Z1516,(R u121 Z2516 121),Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3977 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,Z1809,(R u121 Z2974 121)⟩,⟨Z391,(R u21 Z1086 21),(R u57 (R u42 Z2070 42) 57),Z3323⟩,⟨Z541,Z1322,(R Z2377 u106 106),Z3579⟩,⟨Z721,Z1542,(R u52 Z2600 52),Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z934 u81 81),(R u101 Z1891 101),(R Z3101 u92 92)⟩,⟨(R u65 Z443 65),(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨Z560,Z1381,Z2412,Z3668⟩,⟨Z774,(R u63 Z1569 63),(R u52 Z2651 52),Z3882⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4124,(R u36 Z161 36),(R u36 Z161 36)⟩,Z981,(R u101 Z1940 101),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u42 Z478 42),Z1199,(R (R Z2270 u100 100) u106 106),Z3458⟩,⟨(R Z614 u92 92),(R u85 Z1482 85),Z2465,Z3739⟩,⟨Z791,(R (R Z1628 u28 28) u64 64),Z2799,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3953,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,(R u42 (R u36 Z1727 36) 42),(R u121 Z2935 121)⟩,⟨(R Z297 u69 69),(R u85 Z1060 85),Z2020,Z3302⟩,⟨Z519,(R u121 Z1274 121),Z2345,Z3547⟩,⟨Z671,Z1525,Z2548,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,(R (R Z1814 u97 97) u100 100),(R u121 Z2981 121)⟩,⟨Z402,(R u85 Z1107 85),(R u121 Z2102 121),Z3329⟩,⟨Z545,(R Z1338 u92 92),Z2386,Z3614⟩,⟨Z727,Z1546,Z2632,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,Z945,(R u37 Z1907 37),Z3105⟩,⟨Z455,(R u85 Z1157 85),Z2205,Z3433⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1389 u92 92),Z2421,Z3708⟩,⟨Z778,Z1580,(R u52 (R u36 Z2661 36) 52),Z3895⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,(R Z988 u81 81),(R u37 Z1961 37),Z3186⟩,⟨Z488,Z1216,(R u37 Z2285 37),Z3471⟩,⟨(R Z639 u5 5),(R u85 Z1490 85),Z2473,Z3758⟩,⟨Z795,Z1635,(R u63 Z2823 63),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3959,(R u1 Z41 1),(R u1 Z41 1)⟩,Z820,(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z2939 121)⟩,⟨Z335,Z1076,(R u36 Z2029 36),(R (R Z3311 u120 120) u127 127)⟩,⟨Z525,Z1288,Z2358,Z3564⟩,⟨Z694,Z1532,(R Z2588 u116 116),Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4030 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,Z925,(R u52 (R u36 Z1830 36) 52),(R u121 Z3039 121)⟩,⟨(R u1 Z411 1),(R u85 Z1111 85),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3339⟩,⟨Z550,Z1353,(R u63 Z2392 63),Z3619⟩,⟨Z751,Z1554,(R Z2641 u116 116),Z3873⟩⟩,⟨⟨⟨Z149,Z4062,Z149,Z149⟩,Z967,(R u37 Z1912 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z465,(R u85 Z1167 85),Z2219,Z3441⟩,⟨Z592,Z1393,Z2435,Z3715⟩,⟨Z783,Z1587,(R (R u52 Z2669 52) u56 56),Z3902⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4137 u56 56) u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1018,(R u37 Z1972 37),Z3198⟩,⟨Z499,Z1225,Z2299,Z3498⟩,⟨(R Z644 u5 5),Z1501,Z2482,Z3763⟩,⟨Z804,Z1646,Z2851,Z3931⟩⟩⟩,⟨⟨⟨⟨Z61,Z3971,Z61,Z61⟩,Z883,(R u36 Z1774 36),(R u121 Z2943 121)⟩,⟨(R Z349 u69 69),(R u21 Z1081 21),(R (R Z2058 u100 100) u120 120),Z3318⟩,⟨Z532,(R (R Z1311 u28 28) u58 58),Z2370,Z3572⟩,⟨Z702,Z1538,Z2592,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,Z929,(R (R u36 Z1840 36) u44 44),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z434 65),(R u21 Z1131 21),Z2170,Z3378⟩,⟨Z556,(R (R Z1366 u28 28) u59 59),(R u63 Z2401 63),Z3654⟩,⟨Z762,(R u63 Z1560 63),(R Z2645 u116 116),Z3878⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4071,(R u36 Z156 36),(R u36 Z156 36)⟩,Z971,(R u101 Z1934 101),(R (R Z3155 u117 117) u127 127)⟩,⟨Z473,(R u85 Z1171 85),Z2255,Z3447⟩,⟨Z606,(R u21 Z1467 21),(R (R Z2458 u44 44) u64 64),Z3722⟩,⟨Z787,(R Z1603 u127 127),(R (R Z2776 u53 53) u56 56),Z3910⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z4144 u56 56) u120 120),(R Z193 u100 100),(R Z193 u100 100)⟩,(R Z1038 u116 116),(R u101 Z1995 101),Z3207⟩,⟨(R Z509 u106 106),(R u57 Z1239 57),Z2325,Z3510⟩,⟨Z650,Z1512,Z2486,Z3773⟩,⟨Z808,(R Z1654 u92 92),(R u57 Z2925 57),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
