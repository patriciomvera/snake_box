import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2652165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (lf 1351717) (lf 56630687883271) (lf 57731273269289)) (node (node (lf 110512261111941) (lf 98965710602256) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915957412) (lf 14832771277) (lf 1007715)) (node (node (lf 46732801122309) (lf 138549069316126) (lf 46732801122309) (lf 46732801122309)) (lf 11879686289) (lf 972894631594852500) (lf 991329)) (node (node (lf 981886983818403986) (lf 15772155968) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362592311) (lf 1826911) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 8486466157489704943750) (lf 15638241481)) (node (node (lf 25840603766799) (lf 10200834072) (lf 25840603766799) (lf 25840603766799)) (lf 3288703013) (lf 14027448519) (lf 1728691)) (node (node (lf 117110136348821) (lf 100066832859176) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 119311441666201) (lf 3350935)) (node (node (lf 990878240020267148) (lf 16644595832) (lf 990878240020267148) (lf 990878240020267148)) (lf 860289795624386718) (lf 53332690051153) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (lf 88858040197222780681601030) (lf 119311039013001) (lf 1925347)) (node (node (lf 82208726765350394861289480) (lf 138548666662936) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228259887) (lf 12396644407632502292552) (lf 2056315)) (node (node (lf 5838921747) (lf 13087703092) (lf 5838921747) (lf 5838921747)) (lf 3691405351) (lf 8255135771) (lf 3211543)) (node (node (lf 53328528793629) (lf 14227955796) (lf 53328528793629) (lf 53328528793629)) (lf 811075) (lf 13134568226422340206628) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 1695939) (lf 7449731119)) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 14698586323) (lf 139105000063196)) (node (node (lf 118757524668552) (lf 12214599734) (lf 118757524668552) (lf 118757524668552)) (lf 12819325083) (lf 68725987057749) (lf 3178785)) (node (node (lf 87046201075363972919820304) (lf 16912449632) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 125907840344261) (lf 13208364209916567371814) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 118211393167559) (lf 66527500509225)) (node (node (lf 7379454317793297612932) (lf 109960827043856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1044931881915941000) (lf 13758931085) (lf 811059)) (node (node (lf 117108257235091) (lf 12885426211) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 6376054855) (lf 8389599297)) (node (node (lf 33537319477269) (lf 13423370312) (lf 33537319477269) (lf 33537319477269)) (lf 4228309039) (lf 6510338135) (lf 3408175))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 810742502202318980) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 87420906365063) (lf 105563317338136) (lf 87420906365063) (lf 87420906365063)) (lf 3020201997) (lf 16040714439) (lf 16712130743)) (node (node (lf 7822230220957683957892) (lf 109962437656616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136125476) (lf 136903762026649) (lf 3522821)) (node (node (lf 4228112411) (lf 117661166649416) (lf 4228112411) (lf 4228112411)) (lf 35738221944865) (lf 53332555735073) (lf 3473719))) (node (node (node (lf 13356032135) (lf 3359091) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 8560262138234951729288) (lf 13429788191944845393964)) (node (node (lf 82209907429036952849072136) (lf 98966515908636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449468967) (lf 14027432137) (lf 1007707)) (node (node (lf 10256632915856673882118) (lf 12080382004) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 104465887019174) (lf 14967070931) (lf 3424537)) (node (node (lf 53330676293663) (lf 14362083414) (lf 53330676293663) (lf 53330676293663)) (lf 1859779) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 57727649128457) (lf 1925339) (lf 16040714415)) (node (node (lf 29139004465171) (lf 98966650126366) (lf 29139004465171) (lf 29139004465171)) (lf 26941055115281) (lf 1744981) (lf 16980476124)) (node (node (lf 50029859676187) (lf 15772074038) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026805) (lf 51132995575837) (lf 3309861)) (node (node (lf 106113677910173) (lf 136354743648356) (lf 106113677910173) (lf 106113677910173)) (lf 125908377247941) (lf 9076870068535266394310) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (lf 88255274378863047984037892) (lf 118210990497927) (lf 128108608659625)) (node (node (lf 9887797121270329483268) (lf 125353990062096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 876591) (lf 5436465223) (lf 2023651)) (node (node (lf 86321931657349) (lf 14362001443) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 1108007568621101266) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 14362894422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115691405495) (lf 6376087639) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 44535120437257) (lf 136904835670185)) (node (node (lf 113811198713999) (lf 116558433779736) (lf 113811198713999) (lf 113811198713999)) (lf 90673421238059478307602444) (lf 8781650092566125265038) (lf 2039929)) (node (node (lf 2080579591) (lf 125355600674856) (lf 2080579591) (lf 2080579591)) (lf 1387141674136010772) (lf 1117012018962530456) (lf 3178765)) (node (node (lf 855771900802187406) (lf 13422649416) (lf 855771900802187406) (lf 855771900802187406)) (lf 12953567408) (lf 106993846205060452603936802) (lf 3391803))) (node (node (node (lf 40133315338247) (lf 3539315) (lf 40133315338247) (lf 40133315338247)) (lf 127005875364007) (lf 745549) (lf 16980484301)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 1728595) (lf 16980598971)) (node (node (lf 1677893641) (lf 136351522422836) (lf 1677893641) (lf 1677893641)) (lf 135252682399910) (lf 16846119067) (lf 3244315)) (node (node (lf 35736342732817) (lf 15772336214) (lf 35736342732817) (lf 35736342732817)) (lf 55531042054213) (lf 1062977070778040516) (lf 3408201))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (lf 10920940888539839889416) (lf 6241787981) (lf 15906709713)) (node (node (lf 29139004497941) (lf 109961766567966) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 1531270608053633044) (lf 909375)) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738221977629) (lf 121510733455517) (lf 3408169)) (node (node (lf 106113677893785) (lf 136354877866086) (lf 106113677893785) (lf 106113677893785)) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 3473749)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 127007486173319) (lf 136904835915977)) (node (node (lf 112710479126669) (lf 136349106503696) (lf 112710479126669) (lf 112710479126669)) (lf 1532077) (lf 7449731143) (lf 2056403)) (node (node (lf 117108257235077) (lf 1925155) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 119311441764553) (lf 3252619)) (node (node (lf 121506840682645) (lf 15302418532) (lf 121506840682645) (lf 121506840682645)) (lf 106115691307167) (lf 122609976598687) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (lf 56628540153895) (lf 12101532530700077006856) (lf 876643)) (node (node (lf 927837191354318991) (lf 126454038577176) (lf 927837191354318991) (lf 927837191354318991)) (lf 15906218149) (lf 53331750395977) (lf 16712122600)) (node (node (lf 5838675975) (lf 138549740404776) (lf 5838675975) (lf 5838675975)) (lf 99517749035156) (lf 8255152219) (lf 3244303)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 12953452704) (lf 59930162520133) (lf 3277117))) (node (node (node (lf 22541129293829) (lf 3449251) (lf 22541129293829) (lf 22541129293829)) (lf 1035923583082487942) (lf 1695949) (lf 9298226494919463764140)) (node (node (lf 221203) (lf 10469769244) (lf 221203) (lf 221203)) (lf 12819226767) (lf 6107619411) (lf 68727732019293)) (node (node (lf 119307817394313) (lf 13087719478) (lf 119307817394313) (lf 119307817394313)) (lf 8254890043) (lf 53332555816989) (lf 3440925)) (node (node (lf 53328528744465) (lf 15435874400) (lf 53328528744465) (lf 53328528744465)) (lf 55531042021381) (lf 1062977070777794724) (lf 3539273))) (node (node (node (lf 84122371432581) (lf 83572547584016) (lf 84122371432581) (lf 84122371432581)) (lf 128104447402149) (lf 7315497029) (lf 130857723297968)) (node (node (lf 46732801155093) (lf 125354929586206) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 121510599237781) (lf 1720442135247568958)) (node (node (lf 120409073885339) (lf 12885688384) (lf 120409073885339) (lf 120409073885339)) (lf 95509714830349899919622172) (lf 139103053717661) (lf 3522857)) (node (node (lf 303139) (lf 16912449643) (lf 303139) (lf 303139)) (lf 56630687899719) (lf 57731273498697) (lf 3408215))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (lf 29140078370853) (lf 98530627489893313900199942) (lf 66527500738633)) (node (node (lf 110512261177481) (lf 100065222246416) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 15906513101) (lf 1007699)) (node (node (lf 83417800140907063963435012) (lf 11274616867) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460905) (lf 990909030104334484) (lf 991297)) (node (node (lf 981886983952621714) (lf 136352327729216) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592303) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 1646665) (lf 15638241449)) (node (node (lf 43432789811215) (lf 92369177608216) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 14966989007) (lf 1126035161941164210)) (node (node (lf 117110136283269) (lf 105564391079976) (lf 117110136283269) (lf 117110136283269)) (lf 29140480991253) (lf 136903762043033) (lf 3416479)) (node (node (lf 990879889489035404) (lf 16912449603) (lf 990879889489035404) (lf 990879889489035404)) (lf 1581121) (lf 6510338141) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (lf 88859811120685952352403462) (lf 8560262142083443769540) (lf 2056427)) (node (node (lf 82209907356971112272592904) (lf 86871887822876) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449485359) (lf 12396576851988690042896) (lf 1024123)) (node (node (lf 5838725127) (lf 109963242962996) (lf 5838725127) (lf 5838725127)) (lf 4228309031) (lf 104576584825608357357961242) (lf 3277079)) (node (node (lf 35736342749209) (lf 15772319828) (lf 35736342749209) (lf 35736342749209)) (lf 1614019) (lf 13134550210374361710628) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 1794255) (lf 13503516619794991923246)) (node (node (lf 945853788618653843) (lf 138548935098396) (lf 945853788618653843) (lf 945853788618653843)) (lf 35737416622121) (lf 14295916691) (lf 16980590828)) (node (node (lf 118757994471560) (lf 125356540198966) (lf 118757994471560) (lf 118757994471560)) (lf 16845889723) (lf 53332555767837) (lf 3211553)) (node (node (lf 87046201075363972919787536) (lf 126459138850916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 125908377215173) (lf 13208337187768711561254) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 127007486189767) (lf 15638257893)) (node (node (lf 15944059559941) (lf 116557896908816) (lf 15944059559941) (lf 15944059559941)) (lf 385069) (lf 15906611405) (lf 679987)) (node (node (lf 99516339626131) (lf 1597475) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 1540282755446358086) (lf 8389402689)) (node (node (lf 51131384602653) (lf 14227767363) (lf 51131384602653) (lf 51131384602653)) (lf 4228309023) (lf 53332690001951) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (lf 1026915284316102788) (lf 57729796874311) (lf 16712016073)) (node (node (lf 113809185431687) (lf 10201096216) (lf 113809185431687) (lf 113809185431687)) (lf 7315234853) (lf 16040845519) (lf 16577781975)) (node (node (lf 2080579603) (lf 116559507521576) (lf 2080579603) (lf 2080579603)) (lf 1387141674136125460) (lf 136903761928345) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 13422559304) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4362477601) (lf 12986944728738600452128) (lf 3506487))) (node (node (node (lf 891803995215036551) (lf 3391859) (lf 891803995215036551) (lf 891803995215036551)) (lf 100616656707719) (lf 8560262142083443769480) (lf 16980484325)) (node (node (lf 114909770817673) (lf 100066027552796) (lf 114909770817673) (lf 114909770817673)) (lf 4228243471) (lf 14027432081) (lf 1007675)) (node (node (lf 10256777044239291924486) (lf 125356405981236) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 1107989974220161190) (lf 16846151899) (lf 3473689)) (node (node (lf 18143888220177) (lf 125358687682646) (lf 18143888220177) (lf 18143888220177)) (lf 1613893) (lf 130307766132901) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920688686960707141640) (lf 1053962173398220994) (lf 1076488969238724782)) (node (node (lf 46731190509587) (lf 100066161770526) (lf 46731190509587) (lf 46731190509587)) (lf 11215908654132681342992) (lf 51132995510293) (lf 1007727)) (node (node (lf 50029725442067) (lf 136351656640566) (lf 50029725442067) (lf 50029725442067)) (lf 33539064504349) (lf 68725718556701) (lf 3211559)) (node (node (lf 88521357598865) (lf 138553766936676) (lf 88521357598865) (lf 88521357598865)) (lf 125908377182341) (lf 9076870068535266394278) (lf 3375445)))) (node (node (node (node (lf 106662426886276) (lf 3440993) (lf 106662426886276) (lf 106662426886276)) (lf 88255274414894044026257412) (lf 127007083520135) (lf 16712016103)) (node (node (lf 9887797121271134789636) (lf 126453501706256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 876603) (lf 6376005711) (lf 2023635)) (node (node (lf 99516339658901) (lf 786467) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 1108004270019068102) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 786499) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405471) (lf 6376054863) (lf 3277107))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 12101532530700077023300) (lf 9150634525732254580904)) (node (node (lf 113810124955783) (lf 117657945423896) (lf 113810124955783) (lf 113810124955783)) (lf 11879686309) (lf 1712209) (lf 25233924200)) (node (node (lf 3691241497) (lf 126455112319016) (lf 3691241497) (lf 3691241497)) (lf 99517816152213) (lf 1117012018962432152) (lf 3244301)) (node (node (lf 999887088878043278) (lf 15772221512) (lf 999887088878043278) (lf 999887088878043278)) (lf 12953567392) (lf 15504023779) (lf 3178813))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 22541666164743) (lf 22541666164743)) (lf 127005875298439) (lf 745551) (lf 16980484269)) (node (node (lf 7674638256168252850312) (lf 109961632350236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819243183) (lf 5839167571) (lf 16846119099)) (node (node (lf 1261025489527668744) (lf 138550545711156) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3277083)) (node (node (lf 53328528777233) (lf 136353804124246) (lf 53328528777233) (lf 53328528777233)) (lf 46734143692805) (lf 1062977070778040484) (lf 3424585))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (lf 10920940892388331929608) (lf 7315529805) (lf 15906709681)) (node (node (lf 46731190542357) (lf 116558836432926) (lf 46731190542357) (lf 46731190542357)) (lf 12953460911) (lf 12544200348022960848916) (lf 778303)) (node (node (lf 87421711769747) (lf 109964048269376) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311925) (lf 139103053766813) (lf 3424553)) (node (node (lf 106113677893777) (lf 138553901154406) (lf 106113677893777) (lf 106113677893777)) (lf 1630279) (lf 9076870067985174806694) (lf 3490133)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 127008023044231) (lf 136904835915945)) (node (node (lf 112711552868493) (lf 138548129792016) (lf 112711552868493) (lf 112711552868493)) (lf 1532079) (lf 5302181903) (lf 2056371)) (node (node (lf 117110136316053) (lf 16643981347) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 136903762043093) (lf 3260675)) (node (node (lf 121506840682637) (lf 15435874371) (lf 121506840682637) (lf 121506840682637)) (lf 105015911309471) (lf 122610177982622) (lf 3424565))) (node (node (node (lf 319495) (lf 3244397) (lf 319495) (lf 319495)) (lf 56627600613383) (lf 114912455614601) (lf 1007723)) (node (node (lf 927837191354310790) (lf 10201423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 1062946280693858444) (lf 44535388905489) (lf 16712122584)) (node (node (lf 5838921753) (lf 100067638165556) (lf 5838921753) (lf 5838921753)) (lf 99517749035156) (lf 6241869851) (lf 3522833)) (node (node (lf 18144022470681) (lf 14227865684) (lf 18144022470681) (lf 18144022470681)) (lf 565315) (lf 59930162520101) (lf 3309885))) (node (node (node (lf 22541666164741) (lf 3473785) (lf 22541666164741) (lf 22541666164741)) (lf 1035927981531652230) (lf 1679555) (lf 1957999)) (node (node (lf 417811) (lf 125354795368476) (lf 417811) (lf 417811)) (lf 16040583343) (lf 5839151123) (lf 68726792364093)) (node (node (lf 87971199090824) (lf 109963377180726) (lf 87971199090824) (lf 87971199090824)) (lf 3959840795) (lf 68725718605909) (lf 3490077)) (node (node (lf 53330676293657) (lf 876640) (lf 53330676293657) (lf 53330676293657)) (lf 97926090784102505085681668) (lf 1892455) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 85771570872336) (lf 110510650499205) (lf 110510650499205)) (lf 128104984289445) (lf 5167947789) (lf 130857723101360)) (node (node (lf 29139004465157) (lf 126454441230366) (lf 29139004465157) (lf 29139004465157)) (lf 11879686313) (lf 121510330671253) (lf 1024121)) (node (node (lf 102815008776339) (lf 125357211287616) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 139103053652125) (lf 3162411)) (node (node (lf 319523) (lf 16913358972) (lf 319523) (lf 319523)) (lf 47833655336967) (lf 57731273498665) (lf 3473751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 98531217785703672605851654) (lf 66527500738601)) (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (lf 1044928033423917192) (lf 14832738501) (lf 1007667)) (node (node (lf 86321931657363) (lf 12080021539) (lf 86321931657363) (lf 86321931657363)) (lf 11879653521) (lf 990910679573102740) (lf 794689)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 4228341815) (lf 6510338139) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 44535120453701) (lf 136904835899593)) (node (node (lf 43433863667727) (lf 98966247473176) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 16040730831) (lf 16712130791)) (node (node (lf 6641530511650192507012) (lf 11274838056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 136903762026697) (lf 3449251)) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (lf 35738356260913) (lf 53332690051105) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 82209907429028706310520840) (lf 10469269532) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228243495) (lf 14027448521) (lf 8389615707)) (node (node (lf 5838921759) (lf 116560312827956) (lf 5838921759) (lf 5838921759)) (lf 1396149973036711974) (lf 14967087323) (lf 3375385)) (node (node (lf 53328528793625) (lf 136353669906516) (lf 53328528793625) (lf 53328528793625)) (lf 1630403) (lf 13134568224772871192612) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 57727112241161) (lf 1925327) (lf 16040911055)) (node (node (lf 1220629) (lf 10603487262) (lf 1220629) (lf 1220629)) (lf 26941189333009) (lf 14698602707) (lf 16980590812)) (node (node (lf 972865490711117960) (lf 126456051843126) (lf 972865490711117960) (lf 972865490711117960)) (lf 16845856923) (lf 53332555702301) (lf 3244321)) (node (node (lf 88521357631641) (lf 15301697636) (lf 88521357631641) (lf 88521357631641)) (lf 117111478853765) (lf 13208364209916567142438) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 113812943986823) (lf 136904835916005)) (node (node (lf 24740957921293) (lf 117657408552976) (lf 24740957921293) (lf 24740957921293)) (lf 483373) (lf 14832738445) (lf 1666398938913718322)) (node (node (lf 117108525670547) (lf 13422362659) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 9076798002144061571270) (lf 8120967233)) (node (node (lf 85837127537679366701088780) (lf 14228676692) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4228243487) (lf 6510338127) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 1026919682362613892) (lf 44535120453641) (lf 16712016041)) (node (node (lf 96217938927759) (lf 13087473688) (lf 96217938927759) (lf 96217938927759)) (lf 4094009357) (lf 14966972559) (lf 16577781943)) (node (node (lf 3691192339) (lf 117659019165736) (lf 3691192339) (lf 3691192339)) (lf 1387137825643986964) (lf 1117012018962530504) (lf 3383707)) (node (node (lf 122606218076303) (lf 125357748158536) (lf 122606218076303) (lf 122606218076303)) (lf 106115691323553) (lf 1859683) (lf 3522871))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 8560262142083443753096) (lf 15906676941)) (node (node (lf 6493974569610265067656) (lf 105563585773596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449600047) (lf 14027399313) (lf 8255135803)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 135252682399922) (lf 14967070875) (lf 3490073)) (node (node (lf 35736342732825) (lf 126458199326806) (lf 35736342732825) (lf 35736342732825)) (lf 46734412161093) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929636) (lf 1679437) (lf 16040960209)) (node (node (lf 46732801122323) (lf 105563719991326) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 1531274456545771588) (lf 1007711)) (node (node (lf 10404224882845128286226) (lf 138550679928886) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3309863)) (node (node (lf 106113677910169) (lf 15435915366) (lf 106113677910169) (lf 106113677910169)) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (lf 99517413531813) (lf 127008023109831) (lf 15638257865)) (node (node (lf 86321394720901) (lf 9664552976) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 7449747535) (lf 2023603)) (node (node (lf 117108525703317) (lf 15301640227) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 1108007568621101254) (lf 3195139)) (node (node (lf 121506840682651) (lf 1597536) (lf 121506840682651) (lf 121506840682651)) (lf 106115691372719) (lf 6376054815) (lf 3309875))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 12101532526851584983048) (lf 893035)) (node (node (lf 113811198697607) (lf 10201333784) (lf 113811198697607) (lf 113811198697607)) (lf 15906250925) (lf 53331750412361) (lf 136905775456473)) (node (node (lf 5838725145) (lf 11275165736) (lf 5838725145) (lf 5838725145)) (lf 12148162724) (lf 1117012018828214424) (lf 3326221)) (node (node (lf 999903581619609742) (lf 136352864600136) (lf 999903581619609742) (lf 999903581619609742)) (lf 106115624206496) (lf 1053968771944571074) (lf 3195197))) (node (node (node (lf 40133852209159) (lf 3375481) (lf 40133852209159) (lf 40133852209159)) (lf 819750800968704134) (lf 876635) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 6107603027) (lf 1135045110511911098)) (node (node (lf 88520954912905) (lf 105565330604086) (lf 88520954912905) (lf 88520954912905)) (lf 4228358203) (lf 1810525) (lf 3375389)) (node (node (lf 53330676293661) (lf 138552827412566) (lf 53330676293661) (lf 53330676293661)) (lf 55530236715013) (lf 1044961022799544484) (lf 3457353))) (node (node (node (lf 110511187370119) (lf 3211649) (lf 110511187370119) (lf 110511187370119)) (lf 10920940892388331913224) (lf 5436448781) (lf 15906513073)) (node (node (lf 29138736029701) (lf 117658348077086) (lf 29138736029701) (lf 29138736029701)) (lf 11879702673) (lf 1531274456545656852) (lf 8255168575)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 33538661785629) (lf 139103053717709) (lf 3457321)) (node (node (lf 106113677861009) (lf 16643981419) (lf 106113677861009) (lf 106113677861009)) (lf 47834058006599) (lf 1908841) (lf 3539285)))) (node (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 918820095555379332) (lf 85772107743256) (lf 918820095555379332) (lf 918820095555379332)) (lf 128655344124076) (lf 7449862223) (lf 1859795)) (node (node (lf 99516339626117) (lf 16912449571) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 119311441764505) (lf 3293443)) (node (node (lf 720662262378037388) (lf 15436636262) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015642808479) (lf 122610177917086) (lf 3473717))) (node (node (node (lf 581639) (lf 3342701) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 119311039013061) (lf 1941739)) (node (node (lf 1187857) (lf 15771828248) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 53331750395921) (lf 136905708339416)) (node (node (lf 3691241491) (lf 105565196386356) (lf 3691241491) (lf 3691241491)) (lf 12148048020) (lf 6376087635) (lf 3178773)) (node (node (lf 18144022470673) (lf 125358553464916) (lf 18144022470673) (lf 18144022470673)) (lf 581699) (lf 55531981545509) (lf 3211583))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 1794253) (lf 7449927759)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 6107586579) (lf 14020088513050138345532)) (node (node (lf 972865490711117960) (lf 116560447045686) (lf 972865490711117960) (lf 972865490711117960)) (lf 8254873627) (lf 51133398294557) (lf 3522845)) (node (node (lf 53330676293649) (lf 1925216) (lf 53330676293649) (lf 53330676293649)) (lf 97926681079912863791333380) (lf 61029808365607) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 86871082516496) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289417) (lf 7315628109) (lf 130857454665904)) (node (node (lf 46731190509573) (lf 10604077086) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 990910679573217476) (lf 1024097)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 995415378645057692) (lf 3195179)) (node (node (lf 417827) (lf 138555109113976) (lf 417827) (lf 417827)) (lf 56629748359175) (lf 66527500755017) (lf 3490135))))) (node (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 98531217821735768159698950) (lf 57731139051561)) (node (node (lf 6198790635083801870468) (lf 9664225296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915957384) (lf 15906480325) (lf 811091)) (node (node (lf 99516071190675) (lf 12214255651) (lf 99516071190675) (lf 99516071190675)) (lf 12953460881) (lf 1761367) (lf 8389599329)) (node (node (lf 33537051025429) (lf 13422362691) (lf 33537051025429) (lf 33537051025429)) (lf 4228341791) (lf 53332690001999) (lf 3522861))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 57729259987013) (lf 136904835899561)) (node (node (lf 9961593105864873598982) (lf 100065759117336) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094009381) (lf 14966972615) (lf 16712130775)) (node (node (lf 7822122132367603810436) (lf 13087604776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 119311307448473) (lf 3514795)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (lf 4362592317) (lf 6510338129) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 8560226109437932765320) (lf 68726792429613)) (node (node (lf 82209907429036952849072140) (lf 92369446043676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3154436111) (lf 14027448465) (lf 8389615675)) (node (node (lf 5838921735) (lf 117659824472116) (lf 5838921735) (lf 5838921735)) (lf 105015642841255) (lf 14832853147) (lf 3408153)) (node (node (lf 53328528793617) (lf 138552693194836) (lf 53328528793617) (lf 53328528793617)) (lf 1728707) (lf 13134568226422339960868) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 1794243) (lf 16040911023)) (node (node (lf 46730922074131) (lf 92369580261406) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 14430134419) (lf 139105000063196)) (node (node (lf 32437673631771) (lf 12214689846) (lf 32437673631771) (lf 32437673631771)) (lf 1126004372998078618) (lf 68725987057693) (lf 3178789)) (node (node (lf 88521357631633) (lf 15772450916) (lf 88521357631633) (lf 88521357631633)) (lf 125907571875973) (lf 128108608413863) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 42333143965709) (lf 9664462864) (lf 42333143965709) (lf 42333143965709)) (lf 483375) (lf 1695823) (lf 2056439)) (node (node (lf 117110136283283) (lf 14227767331) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 999917878962176198) (lf 1729450434685042752)) (node (node (lf 85837127663781805736280084) (lf 14362001475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 96111964126363120197550110) (lf 6510338079) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 1026919682631049348) (lf 57729796874309) (lf 15638012073)) (node (node (lf 113810124972175) (lf 109961363914776) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 16040714383) (lf 16577650871)) (node (node (lf 5838675987) (lf 11275075624) (lf 5838675987) (lf 5838675987)) (lf 11363464594523139899412) (lf 977398781112287384) (lf 3178761)) (node (node (lf 122608365592719) (lf 126457259802696) (lf 122608365592719) (lf 122608365592719)) (lf 106115624206496) (lf 6913040483) (lf 3359035))) (node (node (node (lf 22541129293831) (lf 3506547) (lf 22541129293831) (lf 22541129293831)) (lf 127004935774343) (lf 647245) (lf 15906676909)) (node (node (lf 7674638247921714299016) (lf 10469531676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91277957943850287122137102) (lf 941365585509941392) (lf 16980599003)) (node (node (lf 2214797333) (lf 12080472116) (lf 2214797333) (lf 2214797333)) (lf 135252212596902) (lf 14698569883) (lf 3522841)) (node (node (lf 53328528777241) (lf 14362173526) (lf 53328528777241) (lf 53328528777241)) (lf 55530505183301) (lf 130307497435301) (lf 3375433))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (lf 89464347790445215167578120) (lf 5436448837) (lf 16040960177)) (node (node (lf 15944596496389) (lf 10603749406) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 1531274456545771540) (lf 909407)) (node (node (lf 10404368998033204142098) (lf 12885450816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977645) (lf 139103053766869) (lf 3375401)) (node (node (lf 106113677910161) (lf 15772467302) (lf 106113677910161) (lf 106113677910161)) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 118211393151111) (lf 15638257833)) (node (node (lf 95118293082253) (lf 15771762704) (lf 95118293082253) (lf 95118293082253)) (lf 1433773) (lf 6375989319) (lf 2056419)) (node (node (lf 99516071190661) (lf 15435874339) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 1108007568553951430) (lf 3227907)) (node (node (lf 121506572230797) (lf 15301640259) (lf 121506572230797) (lf 121506572230797)) (lf 106115691372703) (lf 122610245099679) (lf 3375413))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (lf 30239321546759) (lf 12101532530700077023240) (lf 909419)) (node (node (lf 113811198828687) (lf 125354526933016) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 53331750412305) (lf 136905708339416)) (node (node (lf 3691192327) (lf 136350717116456) (lf 3691192327) (lf 3691192327)) (lf 12148162708) (lf 6376104027) (lf 3211535)) (node (node (lf 999903581552459918) (lf 138551887888456) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115624206496) (lf 1876069) (lf 3244349))) (node (node (node (lf 40134925950983) (lf 3408249) (lf 40134925950983) (lf 40134925950983)) (lf 1035927981531660455) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 172051) (lf 117658213859356) (lf 172051) (lf 172051)) (lf 16040452263) (lf 5704933395) (lf 2072701)) (node (node (lf 119307817394325) (lf 12214362166) (lf 119307817394325) (lf 119307817394325)) (lf 4094124083) (lf 53332555817045) (lf 3391773)) (node (node (lf 35736342700049) (lf 15301640288) (lf 35736342700049) (lf 35736342700049)) (lf 55531042086981) (lf 1062975421309026468) (lf 3490121))) (node (node (node (lf 110512261111943) (lf 3342721) (lf 110512261111943) (lf 110512261111943)) (lf 92919941079177) (lf 6241755205) (lf 130857723298000)) (node (node (lf 46730922074117) (lf 10603986974) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 121510599237829) (lf 7449862207)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 121510330736797) (lf 3506473)) (node (node (lf 725166411895472272) (lf 16644923512) (lf 725166411895472272) (lf 725166411895472272)) (lf 56630151028807) (lf 66527500755045) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 8486430125394151096454) (lf 16712016101)) (node (node (lf 918828892453707908) (lf 86871619387416) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 6375989263) (lf 1859763)) (node (node (lf 117108525670533) (lf 98967321215016) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 136903762043081) (lf 3326211)) (node (node (lf 990879889489084564) (lf 16643981379) (lf 990879889489084564) (lf 990879889489084564)) (lf 864796144299262110) (lf 122609909481630) (lf 3506485))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 119310502109321) (lf 1958123)) (node (node (lf 44531361882121) (lf 136349643374616) (lf 44531361882121) (lf 44531361882121)) (lf 3288719399) (lf 53331750363153) (lf 16712007896)) (node (node (lf 5838725139) (lf 12080144436) (lf 5838725139) (lf 5838725139)) (lf 1499191) (lf 6376087579) (lf 3162391)) (node (node (lf 35736342749213) (lf 126458065109076) (lf 35736342749213) (lf 35736342749213)) (lf 680003) (lf 13134568226422340206660) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3539321) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 1925325) (lf 7449927727)) (node (node (lf 12013707411) (lf 10469859356) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715618958) (lf 14430150867) (lf 139105067180253)) (node (node (lf 118757994471572) (lf 117659958689846) (lf 118757994471572) (lf 118757994471572)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 3522847)) (node (node (lf 87046201075363972919820312) (lf 16643981408) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 117111747322053) (lf 13208364209916567371846) (lf 3260747))) (node (node (node (lf 110511187370117) (lf 92368640737296) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 14027432133) (lf 129757943038128)) (node (node (lf 46732801187861) (lf 136350046027806) (lf 46732801187861) (lf 46732801187861)) (lf 12953460909) (lf 990910679573217428) (lf 1024065)) (node (node (lf 981886983952629915) (lf 12885778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356211759) (lf 1135028616763637916) (lf 3244331)) (node (lf 811043) (lf 56630687948871) (lf 66527500754985) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd424ffc3f90a15 0x204a1a4c3490d2a 0xc541a6435190b2 0x280e10d833c9403) (w 0xcaa502c8651045 0x28261858a0781f2 0x1f3c505c86b0fed 0x283e43587a2941b)) (q (w 0xa541c482330689 0x1c643b3877f0422 0x1438887170e26 0x1a5434f85ea9423) (w 0x27c05580ce9427 0xc41f740ab88d6 0x1b8427e84ff0c96 0x13fa50ac4e10d9e))) (q (q (w 0x13ba50bc6e10d32 0x21ac4344a1989a6 0x143c349851490d3 0x48c1f285008a1f) (w 0x286e078832a8a2b 0x28764a9864b1295 0x1b8250fc6e3138d 0xe6414e4a218d1e)) (q (w 0x7b40b14a238726 0x289e36086f8944b 0x269a514c5af0bbd 0x2712515c5290a56) (w 0x28b651589b50a4e 0x22fc45785251161 0x14ac4d54a2f945a 0x22d4519c9df1463)))) (q (q (q (w 0x1d5e4328756946b 0x28de3fb886b0fd5 0x28e63cd88590eb1 0x23da193c3270326) (w 0x21ac4074a3b83da 0x28fe51b84f0947b 0x1a32520c4d30a16 0x1e6a424c72d1092)) (q (w 0x14844e4479b90b2 0x18c435f4a439356 0x291e34385c2948b 0x2044524c8650fd9) (w 0x22dc31288be9497 0x203c2d54a4d915e 0x294632585d0949f 0x1fda529c6290ba1))) (q (q (w 0x205a3fbc5ab147a 0xd740b848179032 0x103c289435d8a82 0x28f642c87ee8a83) (w 0x29560c984f30eb2 0x13f2525ca4b0b55 0x10442874a5787be 0x296e2fb89d694b3)) (q (w 0x52252ec1f11185 0x18ac35f47418e82 0x14fc29d85aa94bf 0x298634a83368a77) (w 0x2542531c2f70539 0xd12532c9430a56 0x1412165c2cb058e 0xc0c1dc4a6787be))))) (q (q (q (q (w 0x29ae3d1834494d3 0x1b9a536c30b0659 0x2712537c5550c8a 0x1ba2538c9510236) (w 0x1a6c3714a738c96 0x1c9e393875a94eb 0x115c3c1880d0fc1 0x1a9c35d475b852a)) (q (w 0x29e64da89a914ef 0x1aea53dc24b069d 0xc6419b4a7d8d52 0xec2540c10f14ff) (w 0x10440094a838606 0x1c943f784f4950b 0x1c962b1818d0eb2 0x1e1614a87210f09))) (q (q (w 0x170a3f7c24b0691 0x1b4414e4a878d12 0x2a2e2bc84fe9513 0x2a36224847f0895) (w 0x1e62547c2b30539 0x26840094a9190ca 0x2a4e32886e89343 0x20643cf4a958af6)) (q (w 0x2a661968a978fe6 0x2a761858a9b89e2 0x2a7e290852b13a5 0x2a7c4da85231351) (w 0x209c42387f0953f 0x2a8e2e184f11543 0xd22552c4110a25 0x20643f94aa7848a)))) (q (q (q (w 0x2aae2b088c09553 0xa22542c3c51509 0x7c44bc4aad8606 0x2ac60f288f6955f) (w 0x215a559c6450dd1 0x2ade2788ab59492 0xe641c982b50539 0x2aee435882c9573)) (q (w 0x192c33b4abd9042 0x1a4c350834e957f 0x2b0e55e85e29583 0xa52562c68b09e1) (w 0x12a433547838f06 0xbdc10a8288958f 0x194c17d867e9593 0xa2415c86789597))) (q (q (w 0xc5419b4acd8c5e 0x18bc1818286959f 0x2b4e0f883b895a3 0xd12533c57714cd) (w 0x21943b84ad58702 0x175256cc79915af 0xb841354adb87c6 0x2b7629286bc84d7)) (q (w 0x227a56fc68b0655 0x21643e94ae18392 0x10dc571c8130fa7 0x1e9e42c87a695cb) (w 0x1c5a573c06510f1 0x143bf8ae990a6 0x1457487dc95d7 0x841384ae988ae)))))) (q (q (q (q (q (w 0x2bbe185832895db 0xce2578c8530fb9 0x1a9435c4af3862a 0x142a2f3c5e715eb) (w 0x21943e84af78b12 0x15cc2a94af98fda 0xc2c1a2417782ee 0x2bf610485c295f7)) (q (w 0x1f6a38fc7210e3d 0x1c8622b873110c2 0x13b457fc6870b7d 0x1c8e39187ed1046) (w 0x29fa3fec8190ff9 0x82413648238216 0x2c0618d829c94ff 0x13ba581c38115f5))) (q (q (w 0x22a2582c56301fe 0x8041964b078e0a 0x82430385c29613 0x2c361c883b29617) (w 0x2c3e4bd83d112e5 0x1ada588c4d30a15 0x20643eb4b138a36 0x1d3e395874e8faf)) (q (w 0x7a41dc4b1582a6 0x2c661e884ec962f 0x219a58dc0f31191 0x1c5c0024867947a) (w 0x1cb453547178e32 0x1cb63a381528e33 0x134c2778a3715ed 0x9c456b87ec946f)))) (q (q (q (w 0x29ae1e8860709ea 0x2b5e16a82d10761 0xcb458ec68b09dd 0x2c862598676963f) (w 0x10d2591caf90869 0x252a592c0670c0e 0x256a593c94307a2 0xd32594c96307a2)) (q (w 0xcd2580c2511602 0xd443b94b2b862a 0x1dce395877886a3 0x29b23bcc72b0f59) (w 0x1cac3d047ad81f2 0xf641e989ac8e57 0x2bae57582948f43 0xa52596c2231655))) (q (q (w 0x1a241a2477f8efe 0x2cc60dc8152965f 0x174a3eec7dd08ad 0x21943a34b338c96) (w 0x28143e847998f32 0x2cde5028770966b 0xcb259cc02f066d 0x1c1449e4b3b81f2)) (q (w 0x1f5642387d4967b 0x3e458d4b3f8e96 0x2cfe59f81529637 0xcea5a0caf909e1) (w 0x18c43f4b438612 0x195c2e94b4580ce 0x2d263828922968f 0x2d2e0ed81cf1199))))) (q (q (q (q (w 0x13c45a6ca490e8d 0x2d462af84ec969f 0x1c4638987110009 0x13ba389c307162d) (w 0x1dd25a9c8e30ac6 0x2d563a58775908e 0x26125abc3970765 0x1cac59d4b598e0a)) (q (w 0x7e40fe8b3a96b7 0x2d7e0f783ae96bb 0xd9a3a4c8590e91 0x134c57b4b618636) (w 0x2d9609a88ea96c7 0x2d9e0a987990659 0x54a5b4c3eb0ba9 0x181c1384b6b81ea))) (q (q (w 0xfac2824b6d8412 0x23c403388e696df 0x2dce0338b6c96e3 0x1f3a5bac17301c5) (w 0x158c51b4b7790d6 0x20a42e34b7981fe 0x14a435b4b7b9032 0x2dfe435876e96fb)) (q (w 0x14ac35b47a38f46 0x2e0e07284ee9703 0x2e162e08aa109dd 0x56a5c3c4df0a21) (w 0x1844474b89809a 0xcb434485c09717 0x19f42418678971b 0x2e465aa8152971f)))) (q (q (q (w 0x1be25c9c2b30455 0x28625cac5df0d02 0x172c19a4b978ad6 0x1aec34786950dc6) (w 0x187c35c45cb8d7e 0x1a6c15983349733 0x13ba5cdc2b50dc6 0x5a43ad4b9d8ad6)) (q (w 0x21644374b9f82ce 0x2e8e30986b89743 0x2ce45954ba58d4a 0x139c2894b39862a) (w 0x291c2784ba78d5e 0x22225d5c3d11753 0x175a5d6c06700c2 0xbfc1dc4baf8796))) (q (q (w 0xc5c11583349763 0x21944174bb38532 0x2ede315895a976b 0x10d25dcc049069d) (w 0x197c3ad4bbb966a 0x1a1c2f14bbd8cba 0x2f0630986be977f 0x9625e1ca0d0869)) (q (w 0xd3c1a68bb905aa 0x2c3414e4bc58a26 0x2c361dc82ff05e6 0x13cc36ec8670db9) (w 0x209642c882490cf 0x16fa5e3c8191051 0x19143714bc99542 0x1be45d088309797))))))) (q (q (q (q (q (q (w 0x288a5e6c5df1743 0x2f3e1d983b905fe 0x1fb2419c8471065 0x2dfc41647ed976a) (w 0x2ed631589a696ff 0xd3a3f9cb7b0fe5 0x211c4134b7b8462 0x58c012815e904f)) (q (w 0x1a9430686b697a3 0xee417e8a2297a7 0x2b416f4bd58766 0x1b9434d833697af) (w 0x13c42aa80e517b3 0x2f2c2e34bdb89da 0xcf419b82010d36 0x2f7e1f985e297bb))) (q (q (w 0xcf25f0c3910539 0x26ba5f1c025004e 0x1b8a5f2c6090bfe 0x1b8c4fd4be78c96) (w 0x2fae072833c97d3 0x2a3a5f6ca750669 0xcf418b8a8f85a6 0x14025f7c3b9066e)) (q (w 0x1a7c19a4bf18236 0x2fd626f8bf097e7 0x2e7a38fc71f0009 0x6f40c78193011a) (w 0x2fde16d867a973f 0x34a5fcc0650871 0xb541a74bfb8152 0xa745fec3151402)))) (q (q (q (w 0x30062d785e097ff 0x178a5a0cb410869 0x30161fc8c038b5e 0x1d32603c2b90dd1) (w 0x1140664bc7978e 0x3843514c098082 0x20b45bb84349817 0x20c642c8830905b)) (q (w 0x17a242cc0ff1739 0x283421b4b778b66 0x5940148500941b 0xd220b2c6930232) (w 0x1f043af4c0d872e 0x115c57887c48ebf 0x5144b64af187ba 0x18f43714c0f9202))) (q (q (w 0xecc19b8bef0d36 0x23ec0a2896497df 0x26dc1e889ea9823 0xac15b822a9827) (w 0xade32186d48057 0x1082335c63f0cd5 0xf1420f4421878a 0x16d61e485b4883f)) (q (w 0xfc220ec3c50839 0xf0c1f643f18786 0xfbe1e183ee87db 0x2b1a32cc63d0cb1) (w 0x1aa4500463f8c7e 0x2b1e3538b128dab 0x2fd2589c6a90d71 0x44c19b4bf58a3a))))) (q (q (q (q (w 0x192631a8648982b 0x90a120c1fb0481 0x7f4189424383f6 0xf761dd83dc8627) (w 0x101a201c3bd0805 0xef42024407877a 0xf6e1dd83da880b 0x16c2331c6370cc5)) (q (w 0x7e410845b18c72 0x84e0fc82128423 0x2b32602c5f91809 0x1ab45804acd85f6) (w 0x2f560f78bd49603 0x2ef250ac4671429 0x3c0554bbd8c6e 0x28460fc8a108157))) (q (q (w 0x1238ec71d0009 0x1c6c00247158e2a 0x8e3948022800b 0xa5238dc77b0529) (w 0x1e0414a47298efa 0xac63c382b0852b 0xb3a3bdc78b059d 0x1e4c18942cf8f12)) (q (w 0xc4e3ca83128efb 0xd7a3c0c7af06bd 0x1f6c22b435f8f62 0x1e263ef84568f0f) (w 0x115a3c5c7e108ad 0x20042a144578fc6 0x150e40185428f27 0x16c23cac81f0b61)))) (q (q (q (w 0x212c34645b1903a 0x1ec6428868c8f5f 0x1a323edc84f0d19 0x21ac3c0468d909a) (w 0x1e4e43587928f03 0x150a1afc86506bd 0x21943d7454390ca 0x1dee423877a8f5f)) (q (w 0x1d723a6c8190e99 0x1f0439d475d8f82 0x8e3e080228e77 0x1cfa158c7c10561) (w 0x218438d473f90c2 0x1e1e43087868e37 0x1c523dac8630f69 0x218c394471590c6))) (q (q (w 0x1f0642987c48e53 0x123e2c8530f95 0x210c14a40059086 0x1e264218788852b) (w 0x20223e3c80d0f8d 0x203438e47cb901a 0x1e2e406878a8e3b 0x4a39ac7bf0e69)) (q (w 0xf1c009446188c2 0xf0e1e18012878f 0x4a3dfc90b0025 0xf2400943c5878a) (w 0x116e22d80128793 0x4a233c4670025 0x266400947df924e 0x1f8e4c480128fc3)))))) (q (q (q (q (q (w 0x4a400c98d0025 0x2694009480392e2 0x20364c880129013 0x4a40cc9590025) (w 0x22b4009481d933a 0x210e4ca8012903f 0x4a423c9410025 0x44235401391a2)) (q (w 0x2e005846a8023 0x1e52007c00f08d5 0x7fc2d8446b83fe 0x1e5658083488b63) (w 0x2f12425c45d1429 0x1c055484d8d5e 0x213e1048b8c8157 0x26b2428c2090b8d))) (q (q (w 0x2baa429c6090c0a 0xcac103830f061a 0xf8c22648618662 0x444d048638c42) (w 0x21964fb800b001e 0x934435c6ad0bdd 0x234655b86b2915b 0x18d415284790eb5)) (q (w 0x2532485c5c10b86 0x1702493c94307f2 0x2f824a0c79d104e 0xee41d982f105fa) (w 0x25c6017833492b3 0xa744c4cbb3062e 0xee41d98b9b05a6 0x1f0c1ed498d97de)))) (q (q (q (w 0xcf401581a29323 0x135c26a8ae8932b 0x267607984f49333 0x26960a98b4d09e9) (w 0x170a50ac56301e6 0x394343833d0402 0x281455bc4f509da 0xad45444b019492)) (q (w 0x1aea15ac6e90dca 0x2d363538a898a36 0x2e3611a823b15d5 0xcdc01782b90455) (w 0x1ba4372869b066a 0xc5c4c483369767 0xbf4178829c9313 0xbf6096871685e3))) (q (q (w 0x30025e2c6990a25 0xc445754be18472 0x305e13883450416 0x30660fd81f904d9) (w 0x1b3c2cb84e502ed 0x306e27380e282ef 0x307608581730632 0x307e441896905e1)) (q (w 0x308647c81ef1121 0x52e0a580050e85 0x1d0e44181f31195 0x39c611c1370e3d) (w 0x1c7a612c15301ee 0x4b4612805b00a6 0x30a61cb834c984f 0x30b63578c2b862a))))) (q (q (q (q (w 0x216a617c96b11fe 0x2dec1364c318eea 0x30d6100833a9867 0x1b443724c3781ca) (w 0x2cac1008c329873 0xfba619c6af062a 0x1464243833b0066 0x1ba427f85030d36)) (q (w 0x137c2bc81210dca 0x30f611c85e29877 0x13fa61fc48510c9 0x295a620c5790242) (w 0x165c4324a578aea 0x295c2888c438b32 0x444014c4589be 0x10e2623c00b001e))) (q (q (w 0x352624c06707a2 0x2fea03dc09500f6 0x25c0664bfb80e2 0x30b44ad40cd8152) (w 0x25ec61689629897 0x313e1cb83ae989b 0x7e40ff85c11229 0xbf609b82fc98a3)) (q (w 0x308a629c5190a21 0x3be0a9812d01de 0x310a611c5191889 0x39428185170aea) (w 0x19c21c81530796 0x311626f8c23136a 0xfba62ac37b0769 0x68c2818489005a)))) (q (q (q (w 0x146427f44898242 0x143a62cc12118af 0x2fec4d04c5b8b32 0x15c4432407b80f6) (w 0xefc1dd84ec97f7 0x317e32d867a98bb 0x1dcc029803b04e1 0x1e1c41c864898c3)) (q (w 0x18d4152847318c7 0x318e31a8c6298cb 0x318a633ca230769 0x1c6c3c64c69854a) (w 0x1e1c3f24c6b85d6 0xe141a24c6d8986 0x1aac207850c98df 0x31ce152864898e3))) (q (q (w 0x314a637c31118dd 0xe745eb4c5389be 0x31d61008b4297af 0x31de50285c10f5e) (w 0x178a63cc6390b81 0xb041a24c7b8d12 0x7ec0fc827098fb 0x32063558c5298ff)) (q (w 0x3002641c03d0bc5 0x54a642c2c3057e 0x216a643c05b01ee 0x1acc2e08c89904e) (w 0x4ac38a4c8b8b5e 0x2662646c2eb0f1e 0x317427784f507ae 0x3246100833c991f)))))))) (q (q (q (q (q (q (q (w 0x8aa649c49d0bbd 0xc545678335005e 0x320e01d8c82992b 0x217a64bc8570d65) (w 0x11cc6394c998e9e 0x1a243428c769937 0x2d0c1a24c778d16 0x1c5c3c882eb0582)) (q (w 0x804150825f0416 0x1e462d785be84bf 0x2caa5a1c06704e1 0x11442614c9d8402) (w 0x216c3594c9f88a6 0x171a650c2710eea 0x315a651c47708fa 0x4b438a4c5789be))) (q (q (w 0x194c5114ca5826e 0xcec34d86e4994f 0x32ae55985be9953 0x18d463987851079) (w 0xbac652878e8f0b 0x11f623e85be8f1f 0x31ca652c0e5159d 0x103c2f44cad9076)) (q (w 0x32c626f8502995f 0x10da659c4cd088d 0x18d463c4cb580ce 0x316626f8c5898f3) (w 0x10e265bc0330785 0x194c1154cb9897e 0x318461b81529977 0x9c261bc74f00a6)))) (q (q (q (w 0x1abc500401d803a 0x54c5aa827498c3 0x60e0f4818296ab 0x311a65ec2f30539) (w 0x11cc3914c479302 0x1c1c4c24cbf88de 0x394648470d8e1a 0x312e62588f09923)) (q (w 0x330631a86390b7d 0xa72661c3070761 0x65c0684cc59312 0x3c2cc84c70366) (w 0x105425841978152 0x166405784c70cca 0x332600883c4998f 0x332e04b86530575))) (q (q (w 0x329e1da8ca70cfd 0xb8e17182e70f05 0xb9e33382510bd5 0x44005800f1019) (w 0xe541d84ccd93a2 0x33461cb83b0999f 0x334e28b869d0bd1 0x23820cec11d0339)) (q (w 0x15842b389c518b2 0x1abc2884c598aaa 0x2a963578aa499ab 0x14042a68409187d) (w 0x43c0718ba709fe 0xc5466a8aa51342 0x178a5d3c4df0a2a 0x2c8c2764c3f8476))))) (q (q (q (q (w 0x144428784d107e6 0x26d44e2853507a2 0x99c63285c69647 0x14645d3426784d2) (w 0x15ec2b98864974f 0x1c04382898298cb 0x335e621850e99ab 0x33660f985770911)) (q (w 0x17ca66dc8170b55 0x7a42444cdd882a 0x159c4e288e109be 0x10d266fc5550ac2) (w 0x145c38b83f307aa 0x9c2670c12d026e 0x16bc11c85c3166e 0x1d2c3ea8ce099c7))) (q (q (w 0x15943ee845701de 0xbcc1da81e911c2 0x1a643688a23053a 0x1ba437286530d1e) (w 0x27dc4fa891b0aaa 0x33860338607133e 0x2194367856f0dc9 0x2aec5f089f1082a)) (q (w 0x10dc22b87cf08da 0x145c47083f301de 0x53459184df1876 0x181c4cf89f51236) (w 0x3be4da806713d2 0x2f8461dcb7f04e1 0xcec4f882010472 0x39407786950d56)))) (q (q (q (w 0x19c4f4860702a6 0xf3c57440ef936a 0x1d2c3ea843907aa 0x246c096813701de) (w 0x27a4303899f13ea 0x160437789b500ce 0x33842d385850b1a 0x16142c788ff185e)) (q (w 0x26d44e985810b1a 0x335437e89fd13d2 0x2dec13840ef8e02 0x8040a9874b0eea) (w 0xc545678b2b01ca 0x2382672c6af0b4f 0x33841da855903d2 0x21942478c431446))) (q (q (w 0xa7417986cf0ca2 0x1b9436886e90ca6 0x23fa670c9f70aaa 0x274c6708ce78266) (w 0x33a611c827099c3 0x1aac19d89f10402 0x271447f8c450d2a 0x3124072813307e6)) (q (w 0x1dcc3e98153086e 0x16ac40d88130e9e 0x2852622c0670c0e 0x15ec4e288e107a2) (w 0x18cc33288650aea 0x1ba433f867b0d9e 0xed451186530dc6 0xc1c09988ff03de)))))) (q (q (q (q (q (w 0x311425984bf1132 0x3bc672896b19c2 0x181c03386fd13fa 0x27a44fb825d136a) (w 0x3be66a870113a6 0x2192622c58f185d 0x194c04d86e30d9e 0x27dc4fe83b51446)) (q (w 0x1bf404dc1ef060e 0x7bc06a80d3015e 0x18444c8307099a 0x3dc4d24ce1809a) (w 0x314c38b89c507b2 0x267c48d812d026e 0x82c61d85e299d7 0x4b409b871f0806))) (q (q (w 0x1e0a61dc2390b5e 0x13142584ced870a 0x219433480b70812 0x194c36886cf053a) (w 0x27dc37486e50ca2 0x27d467587dc99df 0x8043f94ceb933e 0x1b8c19d84ed0c8a)) (q (w 0x145c34c86a109a2 0x23840bb88650812 0xf5c4d28a1501ca 0x308c4e28ceb08da) (w 0x155462285850b1a 0x16042c788ff19de 0x115c3e28c3a8fe7 0x39463b4c3b8fba)))) (q (q (q (w 0x1de43a7834502a6 0x1bbc5f08837105e 0x2d7a63bc2390de6 0x191463b4b5f860e) (w 0x1a3c35586e313e2 0x311437e89fd0fe6 0x33bc4fe47f393a6 0x329a62cc55518b2)) (q (w 0x31de18384cd03de 0x329e355858119d5 0x2384675c1e91319 0x271465383d7142a) (w 0x316437e89fd1846 0x1fcc2fd89f10d56 0x16142c788ff19c2 0x9742c08c450b1a))) (q (q (w 0x1c044e989e913ee 0x178a3f9c0ef19aa 0x16bc2fd8be10932 0xa942e04c238472) (w 0xc4019833c988b 0x111c33f848707e2 0x338630a8ca7881e 0xd3c28b841104b1)) (q (w 0x33c618a86af17fa 0xa7433d8655001d 0xe44335825909ca 0x28045fe834f19e2) (w 0xc1c18a86af091e 0xf5c1334cf1899a 0x1f942618c9f1866 0x4ac2d587110dfa))))) (q (q (q (q (w 0x29243b988271022 0x33c464787f50fe2 0x7cc470856301e6 0x246c12e8ce1161a) (w 0x108c4cf89f713ea 0x25ac5d389c5185e 0x14c02d804d13d2 0x18444c84cd060e)) (q (w 0x17ec65389f084cf 0xc1c26682670bea 0x27a402680611132 0x16aa133c96b174e) (w 0x1ba440984b30aaa 0xbfc32987490cfe 0x394017822b02a6 0x1bf44fe8acf1656))) (q (q (w 0x25ac1338ce50bea 0x2ac4d0426784ba 0x1b94329810f0d9e 0x31044fb86e909fe) (w 0x1b8c65d833a8157 0x1114347869509f6 0x15bc43284090a1a 0x1bf44fe8a570156)) (q (w 0x97426f85190a2a 0x22642668307009a 0xcc19d44c380c2 0xa741f883170062) (w 0x111c33386530ca2 0x1854207867d0cfe 0x219405880d28fcb 0x1b4436781f3053a)))) (q (q (q (w 0x1b9447086530ca2 0x27dc2aa85630dd2 0x1f3420140b1860e 0x2aec6138c230bc6) (w 0x16bc40d880f0e9e 0x20bc2f140d38472 0x16bc6368403197e 0x30ce3f48c9f0f9a)) (q (w 0x23fc0f7809b01a9 0x26e183848f0266 0x39c3a38a49191d 0x26c619871f184e) (w 0x8e405880d30b56 0x1bf44fe87e513e2 0x246c261809b938a 0x27a44cf89f713ea))) (q (q (w 0x274c3f982670846 0xc1c029805b009a 0x18444c84cd19aa 0x145a058c0ef0e02) (w 0x1994243886509ca 0x103c223867d0cfe 0x17d42fd89f10d56 0x226418384cd0162)) (q (w 0x3bc4f4804d00c2 0x2c638089d319aa 0x1b3c286840910c9 0x102428744c38d1e) (w 0x130c372856f10ca 0x146437e89fd14ae 0xb5c14e44c389be 0x1a5c36885ef0bd2))))))) (q (q (q (q (q (q (w 0x17be37486e50ca6 0x17a4613c66510c9 0x238434e84e50af6 0x1aac0a980f30a2e) (w 0xd9c5118ce698db 0x219414e8547062e 0x194436f86650cce 0x27dc33f867d0ca6)) (q (w 0x17c433786e28dbf 0x9cc14e82310da2 0x19be17082ff05e6 0x204c36f84b30b55) (w 0x1d2c3a487750cde 0x103c2f7855518da 0x19be4fb86ab0c2a 0x150c346831102d9))) (q (q (w 0x30ec41788330d92 0x100c25e85e31332 0x15ec432848f1866 0x1f34470875302ee) (w 0x321c61280f3000a 0x246c09b8153025a 0x16bc4e9899f13ea 0x5b611c813311fe)) (q (w 0x8140968137182d 0x2f84138865f0de2 0x1d2c5078abb0eea 0x246c2d5816d0e8a) (w 0x5b611c899f13ea 0x33bc0b6813701a5 0x27c409988ff18b2 0x271437e89fd0cde)))) (q (q (q (w 0x274c4cf891b0986 0xbcc66244038846 0x16ac25986df05fe 0x155463687491026) (w 0x271437e89fd0bde 0x27c4355840f1902 0x2c420185f50bf6 0x27a44fb825d04ce)) (q (w 0x3bc66a870113a6 0x3405d40b18fe6 0xbc0678127095a 0x2b3c5958ccf0056) (w 0x27dc0a68b0d03e6 0x18444c84cd060e 0x2e9c616825d009a 0x11642ce40bb92d6))) (q (q (w 0x17bc2a281990afa 0x103c37e89fd159e 0x17d42fd89f1161a 0x30b45d380bb19ca) (w 0x27a44fb896b0d5e 0x1854207844a8177 0x33c329809e84cf 0x167425584ad0cf6)) (q (w 0x31040558c430ade 0x145437e89fd14ae 0xc1c4e984df0a32 0x27d448d809b099a) (w 0x108c4f4899f13ee 0x274c3f980b10176 0xc1c029805b009a 0x18444c84cd19aa))))) (q (q (q (q (w 0x27f204dc0ef0e02 0x99c28c86fd0fca 0x133404d85fb13e2 0x1340308899060e) (w 0x335407789e913ee 0x1be204dc70113a6 0x1464289409f8cb6 0x2ae20786ab09be)) (q (w 0x100e26284c910c9 0x1b8c3288c4319cd 0xbfc179829d0da2 0x17bc2a284030dbe) (w 0x185420786fd13fa 0x27f2261c9f70d56 0x146452b85438dfa 0x30dc069466f89be))) (q (q (w 0x1a6c2aa816d1036 0x27f432886e30dd2 0x310c33789c50dfa 0x27c42fd813311fe) (w 0x267c48d809b0986 0x2c405d842313d2 0x274c66a80ef0fe6 0x1c74676409b8e02)) (q (w 0x9c4172820b182e 0x2c63bc877304e6 0x137c2448cd917f5 0x118404a80d08177) (w 0x15c40cb80af098e 0x137c24480bb19b2 0x2561838c1d13ee 0x2ee4f48cdf1645)))) (q (q (q (w 0x27f40bb8a9510c9 0x2543558cc70176 0x143c55d8bde81a7 0xcec07284f50fd6) (w 0x14d466f80bb0d2a 0x16bc4da89c507a2 0x332c51140bb93d2 0x80405d89fd076a)) (q (w 0x34c4f8823919c6 0xf44303830713ee 0x27a44da8095138a 0x6b40ce8088812b) (w 0x132c06880d50152 0x19c04a8c430132 0xc1c12e814d136a 0x224266807a8113))) (q (q (w 0x30bc44c8c1d060e 0x764470898311fe 0x6e40e781db038a 0x1ee38089d30136) (w 0x25ca044c6131625 0x26e03380958e0a 0x13fc280848507dd 0x2ee36886e28153)) (q (w 0x1b8a069cbc702a5 0x169a077c29d0ca6 0x146c288416d8c0e 0x1c5a0cec6a709be) (w 0x6b6098812b190e 0x1c144bd816d12a9 0x1ec04d80950d4e 0x5b63828974812b)))))) (q (q (q (q (q (w 0xfba244c00f196d 0x13fc28084850016 0x169e2ba8a928987 0x20da337c70512a9) (w 0x16143ee468d8ef2 0x6744ba45858b1a 0x1dfa36fc07b0e0a 0x1f96105820505fa)) (q (w 0x1f542df8c9b1891 0xd143d287a9140a 0xbf441d877f0622 0x181c2d78ce30416) (w 0x1c643b747f387a2 0x1dfc13983110e33 0x82c17e82050fe6 0x1fce1e8860719c6))) (q (q (w 0x7fc63f8b370b85 0x10546694a9383f2 0x2b8c2d54b238cca 0x17bc25f85551892) (w 0x184c6638415110a 0x260630389810d4e 0x26044be87e519c5 0x24241c283890de6)) (q (w 0x311c303897f12de 0x1bf44c28177152a 0x2c8a379ca15119a 0x97a3f2c6a70c26) (w 0x2c40a9827301ca 0x20dc3bc874f0ee6 0x1fcc102865f17c2 0x4dc3f2897d19c6)))) (q (q (q (w 0x2a5462386f3025a 0x1bf4476898502ee 0x25fc4b789090266 0x2854466897b0c0e) (w 0x23b40bb8c4684bf 0x261454a81330fca 0x97c11c897d0dfa 0x25cc5878a15119a)) (q (w 0x26c03d86df0e0a 0x146c27f425f812a 0x2d344ba46df89be 0x311a379c07b0e0a) (w 0x23b23f2c5970b32 0x261454a87e50266 0x2c3c50a88cd0dfa 0x25412f86f30e0a))) (q (q (w 0x9641a740958136 0x2ce4093800d0137 0x2c340f98acf199e 0x184c0a6895b062a) (w 0x2d3435386b91366 0x4cc5b8425f860e 0x9745d6825f17aa 0x1354634425f9366)) (q (w 0x1be413a846f092a 0x26942d584ef0b82 0x281443487751026 0xdec2aa86c11492) (w 0x1d1c3a2874b0e92 0x54c1d886e90dc6 0x39410082b30572 0x26dc5678b2b192a))))) (q (q (q (q (w 0x312c4ad858f0dfa 0x2ed44c385f504ba 0x184c4d785af169a 0x1bce4d686a70d72) (w 0x158c4db8ceb11a5 0x323a4c0c9b30ac2 0x1d145248abb1846 0x4dc0a983d90e8e)) (q (w 0x7a446980f3142a 0x260437e89b7131a 0x97c379813311e2 0x26c44d98bb5135e) (w 0x2d3412e89ad121a 0x1a9c04a86b90c26 0x132c62f425f80f6 0x21a42be81f70df2))) (q (q (w 0xdec36086cf0332 0xec450f86e90e8a 0x39415982b902a6 0x271c5678b2b192a) (w 0x2c34479858f0dfa 0x5344ae89c3185a 0x2ea2379cb4d04ba 0x54c3a38a49140a)) (q (w 0x2cac567820101ca 0x26ce17f8cbc9303 0x28140a980e517b9 0x10e43ec87d10e9e) (w 0x25b44c68743097e 0x285437e898112d2 0x1ae42fa825d07a2 0x8ec646474380ce)))) (q (q (q (w 0x9c43d080bd0592 0x26940fb86f904ea 0x66436088690eea 0x1d143a5837b0aaa) (w 0x54c1d886e90dc6 0x80415982b9053e 0x2b3c5958c9501ca 0x23e42c786fd13d6)) (q (w 0x258c62689e3161a 0x1d0c4f38915132e 0xe8c12e814d0de6 0x1a9c35c86130bea) (w 0x2fac4d240bd80ce 0x338c379c5610402 0x16aa3a1c8fb1202 0xbf42c287dd0ab2))) (q (q (w 0x10e461183d5079e 0x12fc3ec881b106e 0x222c46a829f0162 0x7a4511812d026e) (w 0xee409988f317aa 0x26fc4d982390762 0x243c4e189c11316 0x1fca4b4c067137a)) (q (w 0x23ec36b82bd0472 0x1d0c1d088ef11fa 0x19c1e88a93067e 0x4dc058474386f6) (w 0x8e462487d9025a 0x237c467829f097e 0x7a4511887b11ba 0xf445498a1517aa))))))))) (q (q (q (q (q (q (q (q (w 0x4cc3a140b180ce 0x26cc1d883b90162 0x338c37989fa8163 0x190c31e89ef0dc6) (w 0x2c603383d10162 0xbf440985850b55 0x54c3d083cd0e92 0x236c2b180f3142a)) (q (w 0x23e461081e9097e 0x265c4d983b90266 0x2c44f389e5122a 0x19c12e898912d2) (w 0x1bce37e89c68163 0x2f23a1c6fd13d5 0x17d45a6825f0162 0x1a9c04a86b90c26))) (q (q (w 0x664093409580f6 0x2f64d983b08163 0x25b212fc3f30a2d 0x20442d547498ac2) (w 0x2cac1008a6a8fe7 0xd3c567823101ca 0xb0c3c748cf862a 0x1dcc55d827317c2)) (q (w 0x16fa3c7c7d90f9e 0x312463187d1140a 0x181c2d485570abe 0x8e43c745a987a2) (w 0x13b43f68be08f1f 0xff425889990cb6 0x312459284b907e6 0x82c10285a90f1e)))) (q (q (q (w 0x331c4be85af19c6 0x311c24780af098e 0x26140bb8a950fca 0x25bc4848b4b0dfa) (w 0x22140e288ed12fe 0xf4430381d903b6 0x2ecc4c240af80ce 0x97446785550ac2)) (q (w 0x25522d4c97b0d4e 0x25d403385a9015e 0x2d340ed897b12e6 0x16a618383b8815f) (w 0xc1c44b478f90fa 0x6e43c783b9179e 0x25405781d9038a 0x1044664409580f6))) (q (q (w 0x43c1e240af8812 0x1f6626f85148f1f 0x1f9654683f10891 0x110a2dac6410b69) (w 0x110a014c44b0052 0x43c280464187e2 0x225e4b88336821f 0x233e353862b0d6d)) (q (w 0x1ec04a88ef8a3e 0x25a627383c6812b 0x34617a80ad01a1 0x2544b8c70512ed) (w 0x279e3158adc9303 0xcea4f7c5250d7d 0x4cc47a4a1f89f6 0x2f64c480bc94d7))))) (q (q (q (q (w 0x13e4549c62b0a5d 0x1aa45678b130d76 0x225c65d833495bb 0x2b8e34786950dc6) (w 0x8041a287a304e1 0x8e419b833d0612 0x14bc4e6806709f2 0x17d431586131352)) (q (w 0x257c57186b90d76 0x2ecc05e837b15ba 0x9740a686fd13aa 0x1ec4c0809513a2) (w 0x2560318cb880f7 0x13b205ec48707dd 0x177a4c0c8291552 0x261a4e8c4950922))) (q (q (w 0x2b761de83bb0866 0x2c8e1ec80f709e9 0x1aea2f3c5e70bd5 0x2e9e3538b718a46) (w 0xd225d4c52514bd 0x192c3704bc78462 0x2fae309893297bf 0x219e340868710cd)) (q (w 0x1b8a5fdc3d10869 0x58260bc3b90ce6 0x1ba260ec34f0082 0x2b042894c218ca6) (w 0xecc55c86e2984b 0x1c840484ab9962e 0x30be03a83c68e43 0x1444619c4a7083d)))) (q (q (q (w 0x1b40f58162986f 0x24a42fe893283d7 0x1c443e183dc9877 0x35604b80d48f87) (w 0x24ca5dfcbbf13fd 0x179c2f44c4b974a 0x31362d985d28bcf 0x31663f888270b85)) (q (w 0x317e30685b30ba1 0x1f7a634c4df0a25 0x2aec6024c6d8216 0x326e259867a991b) (w 0x1ae24cec3d11339 0xec2653c6a50c1a 0xaac6314cb98ce6 0x4bc09c871e8557))) (q (q (w 0x28845cc4cbb88ae 0xbc41dc4cbd8c96 0x196c64d4cbf83e6 0x8ac5f180ce9937) (w 0xfe421b40cf85b2 0x332e26f84fc9993 0x1af6312851f0d79 0x2a8a669cb010fa1)) (q (w 0x16bc2fc8cd987a2 0x7bc17883ae99bf 0x1b4415c8bfe85e3 0x2cac37286e90d1e) (w 0x2ffe5e484f0875f 0x31b2670c3d109e9 0x14f42774c6d823a 0x7f41a2453d8a6e)))))) (q (q (q (q (q (w 0xc2c1954ce583f6 0x13f401884fe99d7 0x28560e78a1499db 0x1aea677c56118b9) (w 0xc6465b4cf18a5e 0x1ae265bc33d066e 0x158c27a4cf38bea 0x30f44924cf581e6)) (q (w 0x17d4309862d1336 0x33de41983c1077a 0xcaa67cca0b15ed 0x21543594cfb952e) (w 0x47c1f2850499fb 0x3406380899299ff 0x102c2f44d03933e 0x341e10e833c9a0b))) (q (q (w 0xcaa657c6ab195d 0x32242e14d0981fe 0x7b40be4c898d66 0x1aac2894d0b83e2) (w 0x343e5028c969a1b 0x2b4a688c2b90451 0x2140b04d138606 0x150635585409a2b)) (q (w 0x345e1e083bd1879 0x1b9a68cc3e30a01 0xa43204d1b8af2 0x1fac5058b628c83) (w 0xef429184ed131e 0x20aa68ec3bb077e 0x1a4c2804d1f8e56 0x144425385129a43)))) (q (q (q (w 0x21243cb832a9a47 0x144c253859c9a4b 0x12142804d278a22 0x14a435d4d2989fe) (w 0x345a696c6931a57 0x7c40af4d178c02 0x20d43eb8b249a5f 0x34ce18587ae9a63)) (q (w 0x1ae269ac4170a1d 0x1a9c35b4d378d4e 0x192c32883ee9a73 0xc16182867c9a77) (w 0x12cc25f865b110e 0xeec1de84330bbe 0x146452b48878782 0x105c28b4d3d89be))) (q (q (w 0x350608a8a8a9a7f 0x11326a1c4df0a3a 0x1a643724d45898a 0x153c2a384fe9a8f) (w 0x352620984488a9f 0x352e34786990a21 0x14126a6c3030cfd 0x1aca6a7c11b07c6)) (q (w 0x138c27f4d518c0a 0x2ee32580ba9aa7 0x1aca6aac4e31a31 0x33ec2784ab5956a) (w 0x13f434c86e09aaf 0x1afa6acc47f0906 0x345c4cd4d5b8c5a 0x35763158613130e))))) (q (q (q (q (w 0x15026afc13b1155 0x14ac6af4d6189ce 0x297c477898f12ae 0x358e31586b89abf) (w 0x27fa6b2c13b12ad 0x1ff45d3898f0b12 0x24944cd8d5d106a 0xefc35f862d0c26)) (q (w 0x357c4c3899312ae 0x1f5c2d08adc9acf 0x1fec41a89ff1632 0x35744cd89970fe2) (w 0x17d4309861f19ee 0x261c4c983bf0d72 0x263c294898b1abe 0x16864ab8d670a46))) (q (q (w 0x249456ec62d0d71 0x155468e45a18b42 0x221c2fc8997197a 0x33bc68b89a3124a) (w 0x1fec52487d51066 0x1ad44cd8af70ff2 0x263c4c585a10d4a 0xef46b385230a52)) (q (w 0x261c4c98957077e 0x14bc35f45a19abe 0x16846b288aa8d6b 0x221c69b898e910f) (w 0x17d44168d5c99ef 0xeec1de806719ee 0x261c2d088ab12ae 0x1a9c56e45a19abe)))) (q (q (q (w 0x2494443898f105b 0x19e22d0cd030b42 0x110a443c67f094a 0x1024262862107c6) (w 0x33de10085d892af 0x353a319c25d0c65 0xf8c6654d038a4e 0x345e27285109997)) (q (w 0x174268ec69d0ba1 0x1a74688c5d51a22 0x35560848d549a9f 0x2e626aec07502c5) (w 0x193c2ec4d5f8d52 0x267c6af85a09acb 0x29bc2df4d019a02 0x1b0419187ae9acf))) (q (q (w 0x80457986e1127e 0x155407289a30c8a 0x13c467785bf0b86 0xefc695898b18ba) (w 0x168435483c10776 0x1fac4108af70ff2 0xef467c83bf077a 0x14ac5224c5d877e)) (q (w 0x17ec4c3892519df 0x266a62ecc5d0bf2 0x267c3548c5d1746 0x34044cb85a10e02) (w 0x168435786ba9747 0x263c380899f0a46 0xd3a5d1c9931746 0x10c6124c5d849a))))))) (q (q (q (q (q (q (w 0x167267cc6af0082 0x1abc5c3445d88ba 0x34063548d2a970f 0x1ada6b4c11b159d) (w 0x41c19c4d6b8c3e 0x5ec1b34d6d843a 0xa424383f082f7 0x444004d6f8886)) (q (w 0x270e4e1800f0016 0x143c288841b12d1 0xc5c19a49698d56 0xffc5b14d71843a) (w 0x298e1768a629ae7 0x2e021a5c6ad0695 0x13ec1f84b818d4a 0x98421a4d758062))) (q (q (w 0x8a26bbcc0507f2 0xb241204d798066 0x22b2120c5df0bc6 0x76c5704d7b8b66) (w 0x3b4080871e95c3 0x3c008881e9afb 0x60245ec8bd0016 0x35ea0d9c1b306c2)) (q (w 0x1a5c37143618c22 0x35fe24884049af7 0x1b4415c8ccf0539 0x1b943748bb304f6) (w 0x1ae459586bb09f2 0x9ee3548919159e 0x360648487051225 0xd8c6054d83872a)))) (q (q (q (w 0x93414e87bf0b6a 0xc5448c82150496 0x22412c47bf8d52 0xcdc354834f0f7e) (w 0xc546c183351672 0xebc0ab80b08113 0x246435d827b0772 0xc5419b8b390d52)) (q (w 0xacc044800d1b02 0x1aa41a787bf198a 0x360c19b8b39066a 0x1aa45cc83151232) (w 0x1bf448940898daa 0x226044891d04f7 0x178a1d7c6a915b9 0x1efe0ff81fb07f2))) (q (q (w 0x2d0e0fc81fb1685 0x244a3ecc5190fb1 0xf442e14c0b8e0e 0x36060ff81f9198b) (w 0x2246c1c7011235 0x1c0448940899226 0x302e605891c9b0b 0x2a9a64ccc9902a5)) (q (w 0x2ad42774d87872a 0x36260308152956b 0x2b526c5ccf902c5 0x33f256ac1fd03f6) (w 0x13463f4cfd941e 0x363e3478be69b1b 0x3646044813b120d 0x36446c9c82d1221))))) (q (q (q (q (w 0x365e09d89109b2b 0x301448a821d1665 0xfe458887fb1066 0x245c487890d0b12) (w 0x1a4435285290a56 0x244431686b90d7e 0x7ec6ca88a1174e 0x14a44504d959226)) (q (w 0x1ff45b1890f0276 0x18041fc87bf106a 0x366e09d88a09b33 0x36644868d9d8a56) (w 0x1a9c3528911122e 0x22448386bf0d72 0x36666ca89031226 0x18ac48b87bf1219))) (q (q (w 0x17d43d488330c26 0x7b41d94d9f9b32 0x239456a89091b43 0x367c672814506f6) (w 0x36444508089120e 0x367e30f807a9b23 0x240c4898ba71142 0x36444888d991b2a)) (q (w 0xfb26c1c9131b06 0x18b44814d91890e 0x18b46cf89029b2b 0x141c29188a10d72) (w 0x244c35386bb0d4e 0x7f426987ae9b33 0x31546724d9f83fe 0x1dc45248a1898ab)))) (q (q (q (w 0xb844878c190ac2 0x56c62a852901ca 0x244c6c1891d144a 0x4ec45081ed0bea) (w 0x224483814511ca 0x1dcc6c68d991222 0x245c3df88370ef2 0x17d46cc89110c26)) (q (w 0x24223dfc62b121a 0x244c3df8c558e0a 0x367435f47bf9b2a 0x36644888089120e) (w 0x36646cb4d8d8f7e 0x2c42044c089120e 0x14a44878d9f0ff2 0x16241fc80891142))) (q (q (w 0x1afc35289170d86 0x1efc6c1891d0d72 0x24444898d8d121a 0x158450c40899b32) (w 0x246c6c18c0a8f7f 0x7b463340898112 0x302e0e581529433 0xa1a633c61f1229)) (q (w 0x1afa6c1c3030c2e 0x2af46c04d8d8a52 0x243448a8917180a 0x7ec315861f0c26) (w 0x361448d4abd8bea 0x361655e86b89237 0x2ae255ecabd1235 0x2de447288c503da)))))) (q (q (q (q (q (w 0x244c48683f9028a 0x1a3c35289170a56 0x246455e86b90d7e 0x247448d8089120a) (w 0x315409d88a104f6 0x1aa46c249139226 0x244e48d8913120e 0x1aa42948d9b120d)) (q (w 0x244c48786b90d7e 0x2ae627b8c5e9233 0x15e468d86990a05 0x34ac48748c5918a) (w 0x246255ec6a91226 0x2dfc6024c558c3e 0x184c48689171686 0x7ec62a89150c56))) (q (q (w 0x2af445089190bea 0x19141e588c49687 0x31442e180e501e2 0x20bc3958a05065a) (w 0x245448b8c05106e 0x18c4313861b121a 0x7fc0fc81fd03f6 0x244c4878089120a)) (q (w 0x24642fa827b123a 0x9ec5a1890284f7 0x34aa462cabd1142 0x170c07283cb1a42) (w 0x20bc3958a05065a 0x22846028529106e 0x9ec4868915122e 0x7ec31886270c36)))) (q (q (q (w 0x24140ff81f903fa 0x243c48c85f50112 0x7b448441fb9226 0xe9407288e502ba) (w 0xcb41948145009a 0x1cac6728c7f1832 0x7e40fe87790ee6 0x241c2fa8089120a)) (q (w 0x7ec4818919118a 0x9ee489890f0a52 0xe964898d2d121d 0x24241dbc1ed076d) (w 0x51417088e515aa 0x1dd46728c1906f6 0xcb43cb879d141e 0xf2c1d2850101ca))) (q (q (w 0x14a413d882b0b86 0x243c0ff81f903fa 0x241c0fd89031226 0x241448c85f5118a) (w 0x23144838d9b0112 0x1b920fcc91918ce 0x1b243d741fb8af2 0x7e60fc891a83fb)) (q (w 0x364a0ffc6071b01 0x2e9c450427b83f2 0x22865a6890e874b 0x23160fc8d371221) (w 0xe940448b5d1209 0x24340ff882b0e56 0x231430f862b122a 0x9ec48181f91222))))) (q (q (q (q (w 0x2260fc89111142 0x19e433f84a50cd5 0x226044891a83f3 0x2cc20ffc03307d9) (w 0x14842a0427b809a 0x22865d188aa874b 0x11aa2d8c3c10b61 0x12146ba446b8782)) (q (w 0x231628c8cca9157 0x3582472c5271aa9 0x17dc60149038a42 0x179e35285e6920b) (w 0x31a2483c4811ab1 0x1abc53d49098d5e 0x243e30c8b80921b 0x212a488c51912ad))) (q (q (w 0x17dc645484b8ade 0x24563578c249227 0x338a48bc6071891 0x79c0cb49198bf6) (w 0x166c231859e832f 0x17b434885f08b37 0x17b618c8d6c8b3f 0x1f922f8c5fb17c1)) (q (w 0x2caa48dc4490062 0x34058491d842a 0x157c22b40b1800e 0x16bc57e49578aae) (w 0x1226008848894f7 0x2af62bc812117b1 0x22ba56acbe51875 0x2baa573cbad15ce)))) (q (q (q (w 0xb041aa80d71906 0x2bec136832d0652 0xc2c3bc87730e56 0xca2575c0890472) (w 0x1cac575826d0546 0x2bae11c830b0ee6 0x3214166871904d9 0xb362f882390bf6)) (q (w 0x7c64180d70e39 0x2a44502832d0b86 0xcfc2d0830b0ee2 0x2242fd82090b5e) (w 0x2bac00b832c8e33 0xcfc2d0830b0e56 0x1b1426b87b095d7 0x11e4639871d07b6))) (q (q (w 0x1704485801b0852 0xe4575882b0b86 0x20e438c827104da 0x16843c1871b0f8e) (w 0x17ec2f18c23067e 0xc2c16685af0472 0x2242f886370412 0x1b3426e87b0859b)) (q (w 0xf6c4cc87b089bb 0x1f7463187c10d8e 0x26421edc08908f2 0x13743d8871109aa) (w 0xa9416683db0d9a 0x170c2e0842908f2 0xcfc2d08aeb1056 0x9b42f886371846)))))))) (q (q (q (q (q (q (q (w 0x17ec2f182710072 0xf6e04485af0472 0x1f0a26ec20f0659 0xc0433f46c58112) (w 0x4ec45446c78ca6 0x179a38cc9550d9b 0x1b923d8cc470cca 0x2eca3e0c6cf0ae6)) (q (w 0x1b94539868f15ba 0x2e9c03d88a88f87 0x255411c8c0512ee 0x13d2485c97b1246) (w 0x2cac072820118b2 0x2c04417890b159e 0x25ec4b98b0f0b5e 0x184c30f862b12fa))) (q (q (w 0x1c62485c5f50c5a 0x1a9c53089770226 0x25d44858b130d72 0x1f0c2aa857912f2) (w 0x1f0e3f68c048e33 0x1fb622c84630af9 0x209c485cd770b85 0x1fac3f88abb0faa)) (q (w 0x26462d784d31632 0x2d2c04a80910e49 0x1c4439a816b12f2 0x318c3248839107a) (w 0x12441fe820b040a 0x2c942e185bf08e6 0x1fc43ea8827122e 0x2e9c454899d01e6)))) (q (q (q (w 0x25bc2aa899112ee 0x17d438c88cd0dae 0x16bc4b9862d1246 0x18ac587861312fa) (w 0x22430f897b12ea 0x1fc44138caa82d7 0x25dc5d388a9133a 0x25e2392c5af1322)) (q (w 0x2c3c0b587250ac6 0x17d438c88cd12ea 0x184c4be862d1246 0x18ac4b9861f12f6) (w 0x1c9624386e882d7 0x2eca39acb4d12ed 0x1aa456786bb09f2 0x5ac39a813b12aa))) (q (q (w 0x1cd6454862d0c3e 0x14a408d8a610d75 0x5ae0b58735122f 0x2c4c39ac13b12a9) (w 0x25da575c8a902d6 0x2bae0b58aeb1a6e 0x174c0ffc48503fd 0x2bf63258cbd0ba2)) (q (w 0x1fe45248b1912f6 0xfe42b184d315ee 0x25f44bc897512e6 0x1a4435285290a56) (w 0x2e9c35c86bf12ee 0x1c64466816b15d6 0x13c46be895682d7 0x170a38cc0891632))))) (q (q (q (q (w 0xd12575c32d1a3e 0x17821aac35506ae 0xd5e16182c1165e 0x173601985cd07dd) (w 0x2c3e2d783f90bbd 0x4a2592c70113ad 0x2ba2094c00d000e 0x224285812f07fe)) (q (w 0x1e3e091878e95d3 0x224388873d0205 0x2c4424984368207 0xa84109473d87ea) (w 0x2cbe08d83368543 0x23d2501c11b1405 0x2fa2598c58f0b12 0x1a6c4fb863d0e0e))) (q (q (w 0x27de294811b066e 0x23fc4b5814513a5 0xc0c4fb8a190e02 0x46c567833d042a) (w 0x23da4fbc5290a3a 0x298c50c8b43828a 0xcf418b8961042a 0x277408d8337159e)) (q (w 0x27de4fb851d1392 0xcf25aec6fb13c1 0x9dc0b04b818236 0x9de5c089f70236) (w 0xf0c1f7807315a1 0x1a8418c8d290a02 0x27dc501811b066e 0x9de13b8b81043a)))) (q (q (q (w 0x21f643e81d31185 0x21f40e081c710f5 0x5040a3810290fb 0x281442749f78276) (w 0x217c42b872b1407 0x143a5c0c0f90d66 0x1f342024ba38086 0x16442c9875a97c3)) (q (w 0xc345034be58112 0x2e7e0448b9e940f 0x21825dec0891779 0x2245c648618112) (w 0x1c460448710971b 0x1c52002c0890009 0x2244cc47158112 0x1c7e044871e9333))) (q (q (w 0x1c7238bc0890e2d 0x2243c1471d8112 0x1dfe044877e8f07 0x1ca238dc0890e35) (w 0x22414a47298112 0x2fa60448c8e852b 0x1d6a0a5c0890295 0x224171475b8112)) (q (w 0x300e0448c6a85c7 0x1e120d6c0890359 0x22417e47858112 0x30660448cba85fb) (w 0x19fa044c0891af9 0x14744e94c238966 0x14a44594c25917e 0x2592612cc250a36)))))) (q (q (q (q (q (w 0x148c4584c3b8d4a 0xebc4534c499372 0x4444d04c518a52 0x15142ce4111820a) (w 0x316638e878298ab 0x31263588c251891 0x317e4e582091259 0x319e4db84bf1135)) (q (w 0x1b441a782450539 0x1cba635c68f0d36 0x16bc66c4c7f8e22 0x2c00788429917) (w 0x115a4eec9dd0022 0x15cc45e4c8f8e3e 0xfd42194cbb8af6 0x16ec4334ccb896a))) (q (q (w 0x1fac3958849065e 0xed2279c4f30fea 0x192c33f45bb83e6 0x336638088b490cf) (w 0x15f2392c4850e49 0x338e37186e90d9e 0x207a672c2090659 0x9c1404d1b8102)) (q (w 0x3c446a4d21850e 0x2eec2df4d2d81f2 0x164c1fa850a9777 0xfec044846a9aab) (w 0x1c543a04d5987f2 0x161c2c187dc8e83 0x358616186628b07 0x323a684c3711a11)))) (q (q (q (w 0x1ab462e4d6d879a 0x1a5c34f836698bb 0x1cac5248b1e9aeb 0x17ca58fc85f10ae) (w 0x190c3714d7784aa 0x10c20e463d8c7a 0x190e21e85d0883b 0xcd26bec20904e9)) (q (w 0x1f142024d818402 0x1bf44ee44058fba 0x27ec234846508be 0x30c4139445f8c7a) (w 0x8e457d44658d66 0x18f635386bc88d3 0xca41c282af0599 0x283c548830b08d2))) (q (q (w 0x28142e0876f1576 0x17ec2d782090ee2 0x2f8235ec26d059b 0xc41f647c58e3e) (w 0x174c6bc85d093f7 0x30c6084816097c3 0x35e601880dd0789 0x40c2ae85690fb9)) (q (w 0x2b042884d858e2e 0xa9c15785c09583 0x8e410486bc9b27 0xc3c5c646bd8bf6) (w 0x1c5c2c24b8d861a 0x365e1e88a7a9b2b 0x1aa5dfc3f9177d 0x31ec1a2406b98fe))))) (q (q (q (q (w 0x31fe34a833498f7 0x144a6ccc06704e9 0x2aec5df4d9b8092 0x12420f4d9d9416) (w 0x107e30089908093 0x58a6cfc11502bd 0x824194406d80da 0x36961e884f09b47)) (q (w 0x170a6d3c2fd0efd 0x24126d4c20b07b2 0x10e26d5c23b0802 0x8dc38b4dad80ce) (w 0x4e438f42378efe 0x2a4464b4daf825e 0x47e08f8b6e9b63 0x5825b7c1470e2d))) (q (q (w 0x148468a4db38232 0x367e0f88d9e9a2b 0x1c5a523c3d1148d 0xd6c3c94db58202) (w 0xf5c23e84ec86b7 0xa4c3be884888fb 0xffc64942938c76 0x1c5c14987dd15d2)) (q (w 0x2aec50584d3000a 0x1e24403856c8efb 0x14c629884488f13 0xa4a403c4530ad9) (w 0xf5c27642938c72 0x36066c089129927 0x27846dbc5b71765 0x15542ab855b1b73)))) (q (q (q (w 0x1acc42b8a4909de 0x31d44244dbb89a6 0x215427585390b86 0x31d60728857140a) (w 0xd6e342835b0625 0xd6c6dec6c91091 0x2154269832118ea 0x1c743be8dbb0d66)) (q (w 0x134c2d78da908fa 0x281452488550642 0x4e409786b310ae 0x30ae3568c2a86b7) (w 0x36da63ac6c10dc9 0x215c52484ef0aaa 0x26126dbc6b309a6 0x30ac4804dbb8df6))) (q (q (w 0x1bec4f9896d130a 0xd6c09a87031b6e 0x9d415f82429857 0x1dac6488db784e2) (w 0x54409780f70e2a 0x1dcc09c835b1856 0x49a1adc6b310be 0x30ae5678b2b005e)) (q (w 0xc8429e812f0ef9 0x215455d8dab06b6 0x28142d7847d1b52 0x134c35988571492) (w 0x39c2c8877c9b7f 0x36ac6d4847d1b7e 0x292419084d30b5e 0x215455d8857140a))))))) (q (q (q (q (q (q (w 0x255a6d5c35b0d66 0x32744b34dbf9b5e 0x164c60c4c9d98f2 0x11dc29e8a05193a) (w 0x134c27883d909de 0x327635988571492 0x1c543b581511b6d 0x3dc42f87730272)) (q (w 0x36ac64e8c9101ce 0x2582073c6b306b6 0x170a1adcacf0b12 0xeec1e084f11922) (w 0x39a1e0ca051492 0x1acc42b83c10276 0x1b9449c40e789a6 0xf643be855b0783))) (q (q (w 0x134c27784f10aaa 0x4e409789250642 0x1ab449985af0d1e 0x4d447383971402) (w 0x16bc23e8ca51242 0xe5c50086ad1266 0x248c269813511ce 0x215c5028a490e06)) (q (w 0x39c49086b310aa 0x1c044bc40e78276 0x84c146831288fb 0x1da429c8db71092) (w 0x19c1fa8c190ed6 0x1b1438a871d08d6 0x4e4097813b1b5e 0x11dc505850b077a)))) (q (q (q (w 0x321c1d582748627 0x1b143bec01b0042 0xc4a648c3bd07f2 0x4bc09d80050526) (w 0x282c28583bd0272 0x324623b8c908627 0x11f4648877d0625 0x1d3c19084ef09e2)) (q (w 0x215c524885f0ee6 0x215450584d30a16 0x1df609c812f0d66 0x25e2648c55514e5) (w 0x13b4362846f0b56 0x8046db83f91922 0x292442f8773067a 0x1dac42e881710ae))) (q (q (w 0x282c28583bd0e2a 0x25ec26986b310aa 0x9cc1458242993b 0x90e6db82a10426) (w 0x5443818c9d1b75 0x1df407280f7029e 0x4e4097813b01ce 0x327617083b88efb)) (q (w 0x321c652c2750372 0x1b146d5c01b0042 0x217c3b9874f07f2 0x142c1de8139025e) (w 0x13c423b88551416 0x215c52484d309de 0x36ac1894dc18d66 0x1dcc3a783211b82))))) (q (q (q (q (w 0x13bc278885510be 0x1acc42b8a4909a6 0xc4c1fc86c49b57 0x142c1de8139025e) (w 0xed2189c4771416 0x29c51180c1183e 0xcec14f828b062e 0x80415082130552)) (q (w 0x7a442f873b0642 0x30622f8acf11d6 0x304109cc9d04e9 0x2b3c47588cb03d2) (w 0x1da412183ff0e6e 0xef438a876b0e3a 0x142c190885f0ee6 0x1acc42a8a0b09a6))) (q (q (w 0x3cc07b814f02a2 0x4d43be8dab01ca 0x39c09d812f0272 0x32d424984568183) (w 0x36bc00286c50526 0x1424097813b0776 0x25fc2c98786829f 0x1b5c2b688050756)) (q (w 0x5461d58dbb0b4a 0xeec0a881cd12f1 0x6c3b9802104ea 0x11dc0a78c870b4a) (w 0x1f5c278853d0272 0xc84073885510ba 0x134c277885f0e9e 0x30435988571492)))) (q (q (q (w 0x217c3b98ca482a3 0x8464381510d66 0x39c190814f0036 0x14f442e87d710aa) (w 0x217c3a781390182 0x134c27784f108ee 0x53e35988571492 0x23da0a8c70312f1)) (q (w 0xd6c060424383d2 0x3060a7813b01ca 0x27820a7c70912fd 0x2b3c4b0429394e6) (w 0xd6e4ed84568553 0x169613882a104e5 0x1b12384cacf12c5 0x6c2214c01b0852))) (q (q (w 0xb44022829d02ea 0x313c1a48b2d18da 0x24844738acf072e 0x7a422f813b026a) (w 0xf02022c13511ce 0x231c5008b9d0d1e 0x24844738045072e 0x1c0c491813b026a)) (q (w 0x24c426984ef0aaa 0x1acc42b8a4901ce 0x1c0c49141758182 0x231c0738931008a) (w 0x116060817501e6 0xcc41868d9306f1 0x2124381893d0412 0x114c29c87c50b5e)))))) (q (q (q (q (w 0xef438e87bb0ada 0x82436d83308183 0x1bec06040e79702 0x4e4502872b07a2) (w 0x292427784f108ee 0xef46d7880b10ae 0x215450584d30a16 0x614359885f025e)) (q (w 0xf06164827282eb 0x1c0c4bd8c911309 0x1acc42b8a4909de 0x53c60c46db89a6) (w 0x1b141fa86db0ab6 0xef409c812f02ea 0x11dc42a8a0b0a16 0x292426984ef09e2))) (q (q (w 0x1be20a7c6b310ae 0xc24342834d06f6 0x12644be8b3b0d5a 0x255422b8ae90412) (w 0x142c1de897f127a 0x3042ae870309a6 0x4ec4348a050e56 0x202c09c84ef08ee)) (q (w 0x282c28583bd1b5e 0xf4442f812f10aa 0x215c52484d309e2 0x39c46440c18d66) (w 0x217c39580c1172e 0x215c52484d309de 0x2332060c14f0d66 0x25fc60c41758e06)))) (q (q (q (w 0xfd41de855d039a 0x54c0ba84d30a16 0x53c06084290d8a 0x4e4097885f0e9e) (w 0x2154505850b077a 0x134c27784f108ee 0x30635988571492 0x53e1bc82950f71)) (q (w 0x2cec198830d0546 0xcc20bac97f127a 0x24f40ba82958316 0x13bc42f872b0756) (w 0x1acc42b8a4909a6 0x9c413a86fb057e 0x30400d8021190e 0x1dcc3a784d309e2))) (q (q (w 0x1acc42b8a4910be 0x3e4381893c8183 0x1922060c0450182 0x8240bac331055e) (w 0x217c39589491702 0x142c1de8daf107a 0x13c423b88551416 0x215c52484d309de)) (w 0x3ab8d66 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(14,89464347758918367367462917),(17,130868728892618215167950853),(20,8560262142083443769477),(21,125355601207437),(34,54710091988563471920439321),(36,1035941177416278183),(53,178283313818643190094904737796),(54,972865490711093383),(61,8412530502476195242009),(68,15089819494550180372486),(74,99135754568056224505602065),(77,74357424232830200660164742),(79,1720506457483100222),(84,68916741670855888258367620),(85,127008023158985),(87,70730204196258027646017668),(88,8154415732221512163463),(93,16980418747),(94,1067478469435760772),(96,31904879643264319550892847820741877785),(102,435807185773826451725500874887),(103,310372082434174708282176697775766365151372),(104,7674633752569565028492),(105,1607802660835196936),(106,62870636653085369849487496),(115,419248647688459410396223541238256514572308),(119,1139548160383205550),(129,163423802254450952530827460612),(135,7969952822025031950483),(136,9150292209824074612856),(143,8449599696438547423365),(148,954862087519248519),(165,25994340335143130677428228),(167,307041168638452088749129302044),(168,12885893216),(178,9113664467040757555333),(181,1139547607808778304),(182,116561118240852),(186,901313440463150630997365915668),(187,1139531116677685405),(189,9224227823600260079763),(193,65893578449967793822720146),(203,38884401829038040719894438059518861447),(206,136904097587413),(214,983009019136208714960300400665),(217,549711270947254738864305225870),(245,972864940955279495),(252,1062977070844739758),(253,139104999874717),(254,1878054926790836274),(255,995412079304810661),(264,10773348923201055662084),(265,89467631815328128550862856),(283,17613609726801645310645872814238875652),(288,7261830578286269596025549368918022),(289,869283249305419806),(303,1108007568553951303),(307,8523368657784785150088),(309,10921269651312637935624),(315,959372835650085017),(317,1261096415543894036),(329,125908846346336),(330,93090719443434730103742484),(336,10773348927599706152964),(340,99515735212086),(341,37480722203628425615786021),(344,130870204740245898366582796),(346,1139539363350585518),(347,138555311210682),(357,1396146124410445839),(358,10957829906074121445417),(359,125732343802867218601263118),(369,14905446628855839596585),(371,9076843046387410460847),(376,8633945525690240852113),(382,1787965339640995844),(386,1071984268623028369),(393,37728311665467396004192060167694795687650841010180),(403,1866130252360779871084523250941964),(420,12752183462),(421,1040435979809603750),(424,2892073),(426,1396149423549374502),(427,886458763716739078921877053478),(429,15052975559194480050242),(430,1270082716897075218),(431,126035017979635242799349786),(432,1040457421293019305),(466,1040449725517078681),(469,16443276230888914330866732674540530730876142780420),(471,16711606441),(475,869299193499607193),(480,89464606297067675128766472),(481,108311694327940),(482,109411205955716),(483,116008275722372),(484,124804368744580),(493,59488956659663841706005026728650768388),(494,11953940561512800755716),(502,954875284611965060),(503,1026932878649892996),(504,1026937276964839556),(513,1117012568382709880),(514,2150187984958800258232302042628102),(515,12027736550504854511622),(526,963883583378350217),(527,255046176864326375480163336233),(528,1035945575865442438),(532,247610980067397176060280905734),(555,15053020595190753755202),(557,112709740839044),(558,122609372602526),(559,235),(560,113809252466820),(562,4464580466589988864008),(563,120406322233476),(564,11437445230550093045801),(565,224307217989731),(574,12885893184),(580,8634058124478226407589),(609,4746648413806832134428326526255252),(622,11363649242107861958661),(633,170161456236156128327495548679529095905300),(647,122060287959238),(650,7969952822025367494789),(664,5030612050569196355788775116439688),(669,12986944727088527310875),(670,1531276106215890964),(672,1040450275608510665),(673,138555109081185),(679,986407079945396372),(705,119687567288493311217205314),(706,14610298741271156064322),(717,14967029918),(719,1071984270166769830),(720,1491011),(722,6004316231099598000573751083728900),(723,16980287693),(724,12953321617),(728,222108194734179),(730,15436906723),(733,869299193499590801),(741,1139547610292093109),(742,1049450876786745509),(755,1121527164670107874),(758,1031423831812808851),(759,76473634942679432057028806),(760,13208364209366676987945),(793,9150634525732254580777),(798,136904567349449),(799,131407076188334),(800,574473094970082798742581878982),(801,71335183677961896585732297),(804,1639378441399271468),(812,1135037413527748780),(817,1648378493358686254),(821,131407076245678),(823,105565330874422),(838,2941239),(858,9187523501482879549592),(862,3800484172986658979881),(866,247610980104290664207699984388),(867,1139538263033618577),(870,864774697177841719),(874,136901949841589),(878,12581242475300793319484),(879,1121517267924459668),(889,138552692973652),(900,1026920230775717942),(902,138551350992993),(904,1751936540138848260),(905,106113543676049),(906,1769950938648330244),(907,1787965337157812228),(908,3791270980257251462960290220463081835398078470),(909,1751958533056086060),(910,1823994134176776196),(911,1842008532686258180),(912,2150158270771006118234128973406212),(913,126034501659974905484714052),(914,16980222149),(915,3514653),(916,1769972931565568044),(917,3547445),(918,1873515038850056200),(922,864791189852258329),(925,3547409),(926,846850122625723134857041223688),(927,3186967),(928,19949268407122526182883332),(929,138553766740065),(932,9297978721614351212598),(934,3514649),(935,3547417),(939,3416349),(941,262470492037476332793191841836),(942,3547421),(943,3547423),(953,3547433),(954,3481897),(956,3547447),(957,128452426897000134244352014),(959,1783483730447679532),(960,124826092160020613624643610),(961,1819512527466643500),(962,37480722140567033904218156),(964,2515281263158786803703400460992540),(965,14942340130748496445506),(967,959376134184804486),(968,13134568226422474448964),(969,124826092304153396034289690),(970,1053969319149887660),(972,2531609),(973,3449141),(976,1026930671908069381),(977,2548009),(979,3449143),(982,11363577185613537116185),(983,1878068121400131634),(984,616564265785070720821954609216),(986,3219773),(991,12544348973408069525524),(992,16980336797),(993,12581143384562709635110),(994,252563344724350999821138575364),(995,3318085),(997,3318109),(1001,3449161),(1002,3481929),(1003,3514697),(1004,968391031363379333),(1005,1927607717301207090),(1006,14610298737421724516418),(1007,756685010740740136),(1008,1026900988382969956),(1009,900800198816596040),(1010,574473094970082794893887996036),(1014,121510263644316),(1015,104465886945415),(1017,15348127970173423058976),(1019,12654903335411828523040),(1022,3514711),(1024,954843394345042004),(1025,864771401797632064),(1027,105181121531399714988720156),(1028,1134987379439861884),(1030,963850593599782998),(1035,3514721),(1036,819735405523927094),(1038,1035908187637710950),(1039,684627416702812184),(1041,12147990675),(1042,3449189),(1043,3481957),(1046,16711868585),(1048,3449191),(1049,3481959),(1057,80273342496864),(1059,810728206269186100),(1060,1860053722890649650),(1061,1139531116745236680),(1062,69521204589670400959856808),(1063,881506399244266231986032812052),(1064,107598382910851808959569961),(1065,1026930674324283433),(1068,12544348966810663952413),(1072,51177427936563469212387987541813526534),(1073,8449581680390435315848),(1074,1117012568181407864),(1075,1139538264443191472),(1076,3383679),(1077,8560329705973257527462),(1086,711654512695975969),(1091,129757943029936),(1099,12148162693),(1104,548888),(1109,125359158239381),(1110,8560329705973257527465),(1118,981897982155882520),(1122,1031445275377049801),(1127,136903694934217),(1128,4464580486933705687060),(1138,1031441426146336915),(1143,16711868617),(1153,1040449724912705683),(1154,13208413748962578186278),(1155,1139529467276435661),(1156,972895731307823287),(1157,487343506729484181095382454188539709521961),(1158,968374537145360519),(1159,136904701452441),(1160,1031442526463713481),(1161,544994935452770340),(1162,972895730301067430),(1163,136903493329049),(1164,31133566403654604560826376),(1165,574473094970082794893888102536),(1166,100617462063273),(1171,8486403092793753395252),(1184,11400574283493642354724),(1195,123314344747336099095494722),(1196,1053948427959009425),(1204,1040453574210543748),(1208,117660629868630),(1216,1607835650211070020),(1220,125356876406952),(1222,76473192193778621430956192),(1224,2109625644956638050465994297081897),(1226,68916889100670197430460564),(1228,262468981064678267941168398340),(1230,102762421323924269040902169),(1232,1116972980930379896),(1234,27808430103891370167140360),(1241,128655813984433),(1249,981901280825409620),(1256,13208337187768711651407),(1262,119860593524832),(1267,136905708183753),(1271,136904768659657),(1275,26296571794562482897592324),(1277,954875284611965077),(1279,12618036868861838114889),(1280,135252682399925),(1281,1032535084037082625523725967380),(1282,3416421),(1283,11363577188362718978073),(1284,11363577188362450542617),(1285,3383639),(1286,12654934852911363571720),(1287,3383607),(1288,3456759802112509794809503356636015011421011972),(1289,1071984270166614182),(1290,3579051193653321211912),(1291,9335115471769868869780),(1292,8633945517992719933593),(1293,11363464594523139842073),(1294,1067452076055625780),(1295,8154420255614295228580),(1296,139104798736604),(1297,1053948428495978655),(1298,972883633055670408),(1299,1720513053747560510),(1300,13208364209916567396422),(1301,1121515614495211592),(1302,977365239832674376),(1303,977347095474798616),(1304,1121515614495309896),(1305,977365239832772680),(1306,977347096280104984),(1307,3579082729299831734292),(1308,2531613),(1309,869283249036984350),(1310,3449173),(1311,1544781406935744532),(1312,3468379745758919294996),(1313,977365238222078024),(1314,136903694819497),(1315,107598235323379625314820132),(1316,3416405),(1317,12581116359116990316576),(1318,8596867351469420511256),(1319,15200554017583746646048),(1320,1139538264443338948),(1321,8707894651363880632489),(1322,1866192158128120523177374324523020),(1323,9335025395928628043977),(1324,999917878962102407),(1325,1026887242541228128),(1326,7121168378863580069916),(1327,16711876809),(1328,16577372308),(1329,1053948428160475305),(1330,8006697660043565269044),(1331,7969952819276588228756),(1332,12953395360),(1333,963857187447693337),(1334,1387138925356941332),(1335,139104999022685),(1336,9150274193224595308596),(1337,16980418780),(1338,16980476083),(1339,16711876823),(1340,972887478728573000),(1341,107598235332395619655786537),(1342,16711876791),(1343,89464348029142593159110694),(1344,14295670931),(1345,12953567401),(1346,968384434159108228),(1347,13134550210372348305444),(1348,136905708200149),(1349,9335025395928627650708),(1350,8560262140434176327816),(1351,1053947328648847525),(1352,3416373),(1353,9187528006731908677784),(1354,16980222109),(1355,2793781),(1356,1535756613347213332),(1357,25692699239112873404039188),(1358,25692699239113973116993556),(1359,977365239832690760),(1360,2924885),(1361,257522057164249056065618214932),(1362,7969961829224622252167),(1363,104465886994601),(1364,3514709),(1365,9297843613625530097688),(1366,1044941227764777096),(1367,725165861937872960),(1368,725165861937872926),(1369,16980344941),(1370,4464580490782197825556),(1371,881516073344047783783642603588),(1372,75264340174670879870623957),(1373,3383655),(1374,139102516584605),(1375,1139541563179573456),(1376,9076798002144061350054),(1377,13171443699621292458022),(1378,1531270607113969684),(1379,136904768676053),(1380,8560158544446727987336),(1381,1139538263033618601),(1382,1071967223843987592),(1383,12282405012),(1384,905329639316308104),(1385,106114684526745),(1386,1035937876733272169),(1387,12953444519),(1388,2531625),(1389,8560320698775009566884),(1390,16712122537),(1391,1387154318989631508),(1392,711652310518341665),(1393,1139546510713069736),(1394,13023869734385554604040),(1395,900803498021822473),(1397,257522057164172478927826354196),(1398,89464347885020807342129157),(1399,1387141674270367780),(1400,2150183033198643116711202311913476),(1401,100617461989524),(1402,16712007911),(1403,1540284404713799750),(1404,2793801),(1405,1396149973036736550),(1406,76473745614135025456545992),(1407,13134568226422340083780),(1408,126037194884609667079249988),(1409,1396151622304178214),(1410,12544222866021097578525),(1411,105563317608472),(1412,1387199398496583700),(1413,107598124629397786098835497),(1414,128655813959840),(1415,108202919607636520111628361),(1416,1540282755446382662),(1417,16712007863),(1418,1950076232515354632),(1419,106114684543133),(1420,12544240884268099321929),(1421,810733700538114069),(1422,1531274456545517588),(1423,13909259409475521249300),(1424,130857723297873),(1425,12544240884268098854917),(1426,15301812324),(1427,8412616116498780954676),(1428,8412616117598292582454),(1429,12282405028),(1430,125906363785389),(1431,117110136520857),(1432,117658348167263),(1433,1139538264443338916),(1434,2924873),(1435,2924841),(1436,12282404997),(1437,11363577184513824161817),(1438,105565196656692),(1439,1481701871268823048),(1440,257517220870620737397615394824),(1441,86867861758007),(1442,756683907134595081),(1443,9335097462319832473764),(1444,105564391350312),(1445,864776896871931929),(1446,16711868629),(1447,1265558230038773780),(1448,12544222866021097775172),(1449,841875394796636959252603879444),(1450,257506036793989633953746812936),(1451,106115154313375),(1452,138551351017569),(1453,15975263202941212065817),(1454,16912425056),(1455,106115624067217),(1456,1126004372998119578),(1457,1540284404713824326),(1458,819741999438938137),(1459,16020111946448387969286152),(1460,8560320698775009263749),(1461,10330415389651463372805),(1462,89464237222577360865640456),(1463,14647106643980540067844),(1464,136905708200089),(1465,89464237222577360865640473),(1466,7748434239113395339411),(1467,9076870068535266418886),(1468,3579060210201176481821),(1469,135252212596775),(1470,1121531562716471449),(1471,2941225),(1472,299614134341569299140057571353),(1473,1531305793096949842),(1474,2190757759251544686369216355663892),(1475,999917878962200759),(1476,87971199090697),(1477,648571125651152905),(1478,2150190453584401461496005454520324),(1479,130857454641328),(1480,1337586683192967176),(1481,1026918033095172228),(1482,945894392933638166542572634174),(1483,12544348967910376710164),(1484,16712122597),(1485,139100369068205),(1486,12544348966810663755796),(1487,3166850113202627131669033295454382120826470417),(1488,1616859343818047550),(1489,999917878961578119),(1490,2040039),(1491,16711868569),(1492,16711852233),(1493,881516070503235676836121051156),(1494,900799093062967305),(1495,1062975421308764229),(1496,12953428128),(1497,1139536064815734952),(1498,1121524414547656776),(1499,1121524412534292534),(1500,1107994922022486151),(1501,267426484283635815526437519368),(1502,33551491928950896100589612),(1503,886468435123296017398301794342),(1504,16711999704),(1505,12654934849062871531528),(1506,1130538760897487046),(1507,12752183335),(1508,12581165904211053658180),(1509,16980590701),(1510,302090618883058881353275195454),(1511,128655813771423),(1512,118757994471557),(1513,136904701681880),(1514,128655813763217),(1515,71937838568131166416920721),(1516,139102986346644),(1517,12544925480339727073348),(1518,107603732813436196976631876),(1519,139105000005852),(1520,71335183677961894102401192),(1521,12147826821),(1522,262472003526792244406432153644),(1523,16980590821),(1524,6896281739058667973788143892611076),(1525,1121524411595014184),(1526,139104060088484),(1527,1139516820744831124),(1528,7969952822025031950489),(1529,15235195044),(1530,968391031027835033),(1531,1062963874087960751),(1532,99135754491495030840434705),(1533,99135754586077220420763656),(1534,135252212621487),(1535,267426484283635822124312592404),(1536,13208364209916567396390),(1537,32038895664264827462058000),(1538,13208332683068834390054),(1539,139102986281125),(1540,6494006103054195196039),(1541,10330307299411780313096),(1542,106115154362527),(1543,1135007172259709015),(1544,1035927980457377879),(1545,9298185943824139460677),(1546,99517748977817),(1547,1139548160316154016),(1548,262470492369526738817313349636),(1549,968371786755506323),(1550,74356907723996135383269511),(1552,16980345005),(1553,129757942775889),(1554,977398225181523992),(1555,9150661547879103561848),(1556,1107991623487602847),(1557,7822243745500931227794),(1558,968380035039142047),(1559,7785431306752970793092),(1560,972894627769245832),(1561,1035950523265114246),(1562,99517748903973),(1563,609136020532996765652469997702),(1564,16980345019),(1565,1121532109115932726),(1566,108202698242201285109932073),(1567,108202698242201285109817351),(1568,9335025395928627847325),(1569,9150589481488032718968),(1570,107598235323386769858469924),(1571,981897982156210240),(1572,1121515609998917656),(1573,136900472782888),(1574,1062977070912282788),(1575,869295345208918175),(1576,9187455946935826300952),(1577,1108007568553976009),(1578,122610379243678),(1579,990910129817329812),(1580,262463237744553761983627837444),(1581,972895730905170079),(1582,127005875388585),(1583,8412679160296561352741),(1584,118210252169397),(1585,37480722203628425615786028),(1586,9335169515514481582200),(1587,9298059812248247607377),(1588,1108004270019092678),(1589,9335183033458645893289),(1591,170428262178854),(1592,8523395679932775022793),(1593,1639378441399271473),(1594,16980344955),(1595,76473192211797418792181905),(1596,1603340298196131876),(1597,886458763716739087169086742566),(1598,11437229051170506792998),(1599,16577372324),(1600,1040453574143418569),(1601,1612345848116297735),(1602,13208337187768912715823),(1603,10330559509787811454981),(1604,4464580495730872451108),(1605,257522661737839327822798422036),(1606,15237474531176885067814),(1607,262470492037476332790507159556),(1608,16980418653),(1609,12544240884268099321933),(1610,1026921332502528168),(1611,27918278760),(1612,1697874653382606856),(1613,129754184147025),(1615,1513259508011958288),(1616,4464580462741496823816),(1617,13134550210374026240036),(1619,16711999717),(1620,1139531664151838868),(1621,107603732989052392986918980),(1622,1783493629475127345),(1623,8781695141208057897161),(1624,990910129817288852),(1625,8560194582591139094664),(1626,99135754491495030974652441),(1627,108314043252870),(1628,130307765838014),(1629,9335047910074916995096),(1630,139104932896988),(1631,1053948428160311441),(1632,1603340298196131908),(1633,12953567377),(1634,107598235323386772274618404),(1635,1040449725315408017),(1636,99135754595085519656919048),(1637,99135754568063921825587268),(1638,981902380337037398),(1639,106115154444463),(1640,106115154444447),(1641,99440826853087825235714116),(1642,16644571233),(1643,74961370777932934717628536),(1644,10201538584),(1645,15827743316089871400992),(1646,74357719596934553157623974),(1647,31133566480230643780583444),(1648,12544240884268099248148),(1649,1139540462325563548),(1650,11363649242107862130708),(1651,1116979577059991577),(1652,89464348038150891455676424),(1653,1387141674270367764),(1654,990910679573217413),(1655,136902687924377),(1656,9187586551877662736536),(1657,16712122473),(1658,12544222866020157857817),(1659,1062977070777794597),(1660,972895729294057607),(1661,1535760461839351828),(1662,20871848040),(1663,8117540287063193264261),(1664,136903493345433),(1665,8449599694788474871961),(1666,74357719601440902302261449),(1667,125906229469332),(1668,11363577191111095369757),(1669,8043649699386536173714),(1670,1040450275608510662),(1671,23958855784),(1672,70126147164355531113824388),(1673,106114214764697),(1674,968384432145899668),(1675,1108007568822436055),(1676,8449581680390569533588),(1677,60754758119759446761586712),(1678,1062977070777917636),(1679,2924853),(1680,1044931881915957381),(1681,1108004270019068111),(1682,36875853429412795251048468),(1683,9076779987745552089246),(1684,972894631594926228),(1685,136905708183705),(1686,954848886466486293),(1687,972883632921452692),(1688,108504818881517118028062745),(1689,15385134050509878386741),(1690,999917878962151559),(1691,16712007895),(1692,136904768684247),(1693,1139541011276013700),(1694,1139528917520589001),(1695,9076798001593970188423),(1696,9335025395928627650713),(1697,1139528917520195737),(1698,8560262141533687939208),(1699,16980345043),(1700,70126220906298579530875015),(1701,138003609223383),(1702,1062977069368484009),(1703,70126147096801536703266948),(1704,206716307021865),(1705,990910679572709523),(1706,1540278906820091977),(1707,25692699239116721896177684),(1708,2028486098790218399601680219283477),(1709,16711876777),(1710,972888031169290375),(1711,16711983287),(1712,1648378493358686257),(1713,16712122569),(1714,1044961020786090148),(1715,881489781753121847771413585988),(1716,117110270763161),(1717,136905708314840),(1718,17614096571487847391846150224063021060),(1719,586853704731496090487578239174),(1720,125906632220841),(1721,12618036870511105581135),(1722,124807321968794),(1723,4990062091780815668180820811907206),(1724,896324638145159302),(1725,16980476131),(1726,89464348029142593159110664),(1727,12027736547755672788998),(1728,6678523061944231714917),(1729,1040437628137422984),(1730,144295177574126863061208438789530416365572),(1731,106115154436265),(1732,10330361346455935025169),(1733,7969961814378463568007),(1734,136904768659609),(1735,16980566245),(1736,1067469673342738564),(1737,13134550210374361653293),(1738,262472608284849956897687650308),(1739,881444743842984925567394422825),(1740,89464347903039054343864345),(1741,9076770979996205637767),(1742,124825428261900238379884582),(1743,972894630453682329),(1744,106115624067225),(1745,11363649245956354228265),(1746,12544240880419607224340),(1747,262463237744594295481530785796),(1748,107598235323386772274356229),(1750,99135754491495030840434713),(1751,1842020080779730948),(1752,20737630312),(1753,972894627769155717),(1754,119989023840511190087385094),(1755,6004321182859828938078344638955526),(1756,8117382636332055830624),(1758,1860040528281354290),(1759,2150175606465433851069546549682180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652165,get4 s2652165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9413982c70189 0x14e4424830d0f06 0x15b404981e108aa 0x18dc1c786f883c3) (w 0x3064503863b0522 0x80c0f0855d0316 0x10941fa85b11b6e 0x10a4362815307f2)) (q (w 0x1dcc3a783ab0626 0x21a442f873b0e56 0x1c741d181350276 0x1dac3b18daf1016) (w 0x1c4439887150f7a 0x282c28583bd025e 0x13c423b813910aa 0x215c52484d309de))) (q (q (w 0x25220f0c6fb0d66 0x7860f0829181f2 0x1c6c3e584550ad9 0xa8c1bc87b30f76) (w 0x2cec198830d0316 0xafc37d83a31292 0x11dc010827104ea 0x16c64384ef09e2)) (q (w 0x134c06081e101ee 0x217c39587730e9e 0x11435988571492 0x32d4249835a8183) (w 0x4bc2848daf0d8a 0x11dc29e83bb0272 0x62e26984ef09e2 0x364c6d7883d0c91)))) (q (q (q (w 0x2e0410485b90662 0xeec502872b1292 0x134c27784f108ee 0x292442e87d70316) (w 0x786359885f10ae 0x62c0f080e71291 0x217c39584d309de 0x21743eb88571492)) (q (w 0xa4406080450d66 0x1144a440e7808a 0x62e4bf8be4808b 0x12743b585df1b6d) (w 0x9d415f875b0e52 0xd2c4f641e184e2 0x259c47e85df072e 0xa8c0c581e10c6e))) (q (q (w 0xc24344830d0752 0xafc0228b3b0662 0x142413882750462 0x4ec0d384770042) (w 0x321c27784f10a7a 0xc00080f700b6 0x1d3c26980c101ce 0x292442f872b0ee6)) (q (w 0x1acc42a8abb10ae 0x1c0449780038e02 0x30603a8808808b 0x2652073cdb91291) (w 0x1bec07340f78226 0x215c52484ef0aaa 0x2302073c4d30d66 0x44c567418b8df6))))) (q (q (q (q (w 0x8e457686c4834f 0x323a0f0c42907f2 0x275a189c3d307ea 0x1bec149c5550526) (w 0x1acc42b8a4909de 0x2122073c0e709a6 0x7c407b435b86b2 0x1c0407340f791c6)) (q (w 0xe441ca829c81cf 0x323a1c7c45f069a 0xea607e855d0ad2 0x212200ec0170039) (w 0x1be21d5c63b0c72 0x114c36484558cc6 0xb96172877e893b 0x210a2adc0451169))) (q (q (w 0x56c110852d00ea 0x23dc0f68a1902be 0x117c19b8319067a 0x156c19b83171366) (w 0x13a435882a9028a 0xc8407380e50a0e 0xcc2073c45f02a2 0xcc2110c20306de)) (q (w 0x12722adc2030546 0x2844189828f070a 0x80c42286c503c2 0x504536871f0412) (w 0x1cac3b987790616 0x142c01e886910be 0x13c423b88551416 0x215c52484d309de)))) (q (q (q (w 0x35646de41e18d66 0x134c1e883cd0626 0x1264331449d81da 0x1b2c1a286f90472) (w 0x16e614783850622 0x213a073c0e71291 0x7820bac20902ea 0xf020f0ca6d040e)) (q (w 0x1dfc1c686f90586 0x14e41018849061a 0xfe41898db708d6 0x1dcc0ba86c50852) (w 0x21a4502885f0e56 0x292427784f108ee 0x1c7c41e871710ae 0x142c01e87150ed6))) (q (q (w 0x134c35988551416 0x142c01e88a10e82 0x134c35988551416 0x117c58689628587) (w 0x9d4063806a8783 0x228415182ad018f 0xe1436586f8855b 0x126424d82ad06f2)) (q (w 0x1c5c3db8d7f0f8a 0xab4194449b9142 0xe143bf80a70406 0x11bc3e284690712) (w 0x1f2424e83dd089e 0x40438b87390112 0xc2c1d588a101da 0x80c508453989a6)))))) (q (q (q (q (q (w 0xc3c16145df8616 0x1cac10483d9065a 0x292426984f110be 0x275a161c6b310ae) (w 0x1b5c161868594e6 0x134c277855513b6 0x78435988571492 0x1acc42f872b1142)) (q (w 0x2c344b041e193b6 0x78407f88d9155e 0xb0e22f83a3116a 0x14b22efc2090bbd) (w 0x8e40ae849b0846 0xa8c13a826d009a 0x77c2ef832906f2 0xb0c0a2830b0b72))) (q (q (w 0x211455787650f6e 0x22446c87170f9a 0x39407f810101da 0x39c4ed88b503c2) (w 0x1ac436b81510746 0x114450850709d2 0x1cec39587730ef2 0x142c01e886910be)) (q (w 0x134c35988551416 0x78636487dc81cf 0x9b2073c0e716b9 0xe041a183790546) (w 0x39e38080e68587 0x1762172c2e905c9 0x9c2174c64b0c42 0x1dfc17282bf00d6)))) (q (q (q (w 0x252224dc8a10e2e 0x113c40345b98552 0xb1416381aa8db7 0x30e06182ea858f) (w 0x8cc3bf42eb8982 0x11dc362471b84da 0x29b2394c4ef09e2 0x1c6a39cc101040e)) (q (w 0xca41b7836905c6 0x24c17542e38616 0xa8c1aa849a85d7 0x31e45080c68e37) (w 0x30e06382630185 0x22da3adc1e30321 0xf044bd476597ce 0x1dae41e81748783))) (q (q (w 0x1df61ec830f0e3e 0xc4e1e683fb0625 0x1e1e01d803704e1 0x26ac17482010e82) (w 0xf2c1e688a113ae 0x115c6518c9285d3 0x1ee614984ee8f6f 0x8043ddcd7b0bad)) (q (w 0x192c22b80890f0e 0xf2c45089d713b6 0x1a142aa84ed05d2 0x2784076810109a6) (w 0x16542c885930f72 0x1df2174c4d30b12 0x13bc278832d1946 0x164c3db477d8412))))) (q (q (q (q (w 0x1e1c3be80890b22 0x134c174820918f2 0x1dcc07380451142 0x2814524885f0e56) (w 0xcc2174c6b310ae 0x1c423bec20306ea 0x11dc2b688050282 0xdac0a085de8f6f)) (q (w 0x21541d587390ef2 0x134c185832b028e 0x1acc42f872b14da 0x160c0a087168f73) (w 0x14f423b87b90f6e 0x215c52484ef09e2 0xeac42f872b0e72 0x1acc185814710aa))) (q (q (w 0x1b2c3c047b789a6 0x80c1928a11070a 0x1bdc2f243258616 0xab23dcc23908d2) (w 0xd641bc828b014e 0xa2e3dc846b1092 0xf3423783250652 0x16442c9816f08ae)) (q (w 0x2aec0a281df0a72 0x3fc269830b0756 0x1c443d987610112 0x1c5439b80050ea6) (w 0xa2a1acc8a101da 0xc9419485090866 0x11c42ca81df02de 0x13b429b856d0db6)))) (q (q (q (w 0x1dcc3bc870306b2 0x2aec42b8a490e76 0x21541d5885d0fae 0x1d84044880b01fe) (w 0x143a987110f66 0x1edc07687150e6e 0x217c395873901ce 0x134c359830b028e)) (q (w 0x162402288a105d2 0x98c175416f81ce 0x13041568093018e 0x2284388878d0e62) (w 0x1cdc1048233014e 0x77c1e883d70e2a 0xa2e45087110ec2 0xbae104871b14fd))) (q (q (w 0xf4417587e90515 0xa2e269830b0756 0x127c15680930185 0xbac119828b0926) (w 0xf441eb814503be 0x824269830b0756 0x1d84398808901fe 0x228407687110f1a)) (q (w 0x328c29b856c8127 0x30c04984ec8187 0x202c07f820909a6 0x324a049c8a10112) (w 0x24c2c3858312ae 0x22438e871705c6 0x824536832901da 0x1ce41d5814702de))))))) (q (q (q (q (q (q (w 0x228426982e90616 0x1de442a80e7008a 0x217c39d872b0ee6 0x1acc42b8a051492) (w 0x15c21a40458df6 0x8e42f2409387f6 0x13bc2d182928187 0x134c35988571492)) (q (w 0x2584595894882df 0x5be0b780e683bf 0x16941ee87c70ed1 0x124c01b803b086e) (w 0x1692145c001092e 0x2bc43b480570076 0x6000828b0f16 0xea2145c6970ba1))) (q (q (w 0x3942dc40eb81d6 0x39c2c4816f008a 0xa4e30585d082df 0x8400d834104e1) (w 0x16c40a088490e3e 0x6c13842ad89a6 0xb8e0a0871f0042 0xb8c11c8c750559)) (q (w 0x2284000878b08ae 0x217c3b989db0b26 0x14f442e87d710aa 0x13bc27884770aaa) (w 0x1acc42b8a4909a6 0x51c38a400193c2 0xba632b8228855b 0x2874149c5b30525)))) (q (q (q (w 0xa72175c94b129a 0x117c511429d88be 0xd6622f8794864b 0x2c321d4c45f179d) (w 0x117c54743ab88be 0x11c622f8bd487bb 0x2632005c45f0015 0x117c4ac449f88be)) (q (w 0xad622f82b48983 0x42007c45f001d 0x117c63b401188be 0x14e622f85ee8a6f) (w 0x65a077c45f01dd 0x117c261419788be 0x14f622f89b28987 0xbc2057c45f015d))) (q (q (w 0x117c65f42f188be 0x161e22f8a628adb 0x31aa244c45f0911 0x1554342445f88be) (w 0x1acc42b8a4909da 0x31bc17245a389a6 0x228438b806b04c6 0xb94151875a80d7)) (q (w 0x2124365835d0936 0xa8403585a50682 0x1d9c00287530e2e 0xac2131c8a10e22) (w 0x29c3c180c70312 0x1bd41a2823304c2 0x1dcc3bc88490d96 0x31e450871d0e76))))) (q (q (q (q (w 0xc241a08c3504d9 0x64406281e28313 0x284411982a7014e 0x1b2c1ae827504e6) (w 0x98c0c48849018e 0x11bc1e6847908f6 0x1dcc3bc89db08ae 0x13ac072873b0eba)) (q (w 0x35c00287530e3e 0x11ac17588a1003e 0xab438f87370ec6 0x7c06b814713ee) (w 0x228426985a30796 0x4359885510be 0xc022816f0b2a 0x164c2c886d70e06))) (q (q (w 0x30a053c25d01ce 0xc2428483450dee 0x1ac13682010676 0x3944ed8457079a) (w 0x169417185930b22 0x2aec0a387110ece 0x1de40a088a110aa 0x400f80a70472)) (q (w 0x1dcc00180e7008a 0x1b5c0b786b310be 0x974022894904ba 0x40c4ed80ea818b) (w 0x51c06284ed003a 0x164c05382390282 0x11407384d30002 0x217c3b980031142)))) (q (q (q (w 0x5bc35988571492 0x39c2c4825d0dae 0xc441ad400184ba 0x9742c480e6814f) (w 0x228406b8740818b 0x40e51d88b4818f 0x2d720b7c1f111b1 0x60008189818a)) (q (w 0x1e0a0c8c00b108d 0x35c27741e386fe 0x134c35988571492 0x1e1c10081de81af) (w 0x16442c987dd0e2e 0xf641eb80d70b12 0xc450804501ce 0x217c3b9800104ba))) (q (q (w 0x215c52484ed0d66 0x2dba06bc4d30d66 0x2dbc3ee41df8282 0xf5c0a085910b26) (w 0x215c52484ed07b2 0x39c26980d71aa2 0x412e80031142 0x16dc5d981888007)) (q (w 0x97400185550002 0x97406280451292 0xbd43338bd68003 0x3c40e400384a2) (w 0x276a022c00b0022 0x97407380010b12 0x31607c8ab48003 0x35e24b84930865)))))) (q (q (q (q (q (w 0x642073c24311b1 0x5ba0c4c011001e 0x98e4a4819181fe 0x86631182191ac9) (w 0xa8600580110fbd 0x161a156c1ed14b9 0xac61dc83b30722 0x6d2175c5af0b81)) (q (w 0x22d2059c0b30366 0x16bc2e141b38522 0x227407f88a4836b 0x3e445b42919636) (w 0xcee55888d88623 0xbbe17782fb0539 0xbee15681e511d9 0xd061ce839b0539))) (q (q (w 0x31a120c5af0481 0x47440f40c78202 0x142a1adc89d0216 0xd844eb437f8ffa) (w 0x3c150447993b2 0x124e1c8829c8543 0xc0c24bc3b1199e 0x185c456449b923a)) (q (w 0x24ba2d1cc5d0d3e 0x16c600085a58e02 0x25822f2c11317dd 0x40c56785ef8276) (w 0x91414e468594d2 0x23dc1928c0d06ce 0x247461580dd08be 0x17bc12184e9062a)))) (q (q (q (w 0x1a14534810313c2 0x1b6e09d88b48d0b 0x1bec2d887010d09 0x15543228b848d0b) (w 0x1a1409a88b48deb 0xd9c14e46858e02 0xd24401824501ba 0x8541a0845f0fde)) (q (w 0x2b3c18a8b2b112e 0x37409a88ec81bb 0x4ec4aa86fb130a 0x25242d886851152) (w 0x161c14440dd8e02 0x117e10e8d710c52 0x165451d83a911ed 0xee417b83248d0b))) (q (q (w 0x51415446f79b42 0x124a154c7011476 0x24743f78493872a 0x1cde0a289608e37) (w 0x1c0451d88430e36 0x16c41548107022e 0x3762d88a6901ba 0x91e123807304fd)) (q (w 0x252206ec0dd08f9 0x37606e82a98e02 0x22da2d8c3d31ad9 0x7f21b0c8b906c2) (w 0x1c0c06e41fd88d6 0x1c6e51d83aa81bb 0x1a246318375065d 0x1fd43958aa30b8e))))) (q (q (q (q (w 0x1ce627887f1104e 0x1624381871b12f1 0xc840d9471b8b2a 0x134c3adc8d10e83) (w 0x25823b0c58901ba 0x16243b0871b8e36 0x3fc19d815a8ec3 0xc0c58b433b81ca)) (q (w 0x1c6e2c4871a8ec7 0x6c010829516d5 0x115c27580dd1b5e 0xeec2c9859108ee) (w 0x1acc42f872b0e9e 0x162423b8789116a 0x1d841dd85930b22 0x22d214ac6fb0e36))) (q (q (w 0x37414a80c50b12 0x142a14ac71b09a6 0x2c9238dc3f91786 0xa24100873914e6) (w 0xffc4d580850c5e 0xfcc2d189d907f2 0x5bc52085690aba 0x27841d5830304c6)) (q (w 0x134c381870112f2 0x1bec14a80dd0642 0x1d860a688a10aaa 0x1d843b4c70112c1) (w 0x1d84380875a8ec3 0xa2a3adc0dd09a6 0xa2e5ef86230c96 0x23743b0c1f10755)))) (q (q (q (w 0xe4415c829c8f0f 0xa2412283b10dd2 0x26ac042862f15a2 0xc0c1458b2507a2) (w 0x1c0c38089e112f2 0x1d6c1e585550df6 0x155c60c83608f1b 0x35541f983f908f2)) (q (w 0xf4c1e884d30a16 0xeaa1b0c4770776 0x26ac317853104f6 0x1c0c38088b512f2) (w 0x282c28583f306c2 0x1acc42f88550e9e 0x134c28384e90f1a 0x13ac1e582950d62))) (q (q (w 0x344c4aa427b8eb6 0x9ee13d876886c3 0x2b3423cc4c50cd5 0xec41c8829d1596) (w 0x2143178287048a 0x168c4ec83f91356 0x1fac505850b07e6 0xc0c1d5826309de)) (q (w 0x1c0c380897913c2 0xa5406e832109a6 0x31466c827b0df6 0x1da426980dd04f6) (w 0x3761538210818b 0x31600080c50b49 0xf442d8871f03f9 0x14f41da41fd87a6)))))))) (q (q (q (q (q (q (q (w 0x25e40818a688423 0x1c0c0a28001125e 0x6062813b0e02 0x4062c70113b5) (w 0x9ee0f882b08003 0x21642b583770db9 0x238407988be852b 0x236407988b489d7)) (q (w 0x107620e82868a63 0x17aa30dc61b15e9 0x13421a45eb8cce 0x1d6e1eb87888dbb) (w 0x3323c4c0731341 0x188c2e940cd80de 0x2d1c14e478d8c96 0x1ede24283ec8f2b))) (q (q (w 0xb446b88bf30f29 0xcf2142c2850512 0x1c5c2c147958226 0x2f745508bda8f7b) (w 0x35c00b8d848f8f 0x2aa458884351632 0x20844148a0b0fae 0x322c2e18141028e)) (q (w 0xf4426985af07f2 0x1f264c085c281af 0x2c82142c21d0509 0xfe458784330cb6) (w 0x1f7e2978d5a8f97 0x17542e980311b21 0x1a4434a83390063 0xc5c10a829c8fd3)))) (q (q (q (w 0x3323f7c337067a 0x39437a40cd85f2 0x16bc37186e50402 0xbe63478c7f14c2) (w 0x275c30d86b913b2 0x1b9434786b88deb 0x201e5e484ec900b 0x1f5458c8ccb12ad)) (q (w 0x1fe43fd871f1492 0x35c4ff871b0032 0x87c3db40d789a6 0x2e64348878d0ba2) (w 0x16dc36b8a1d197a 0x359c27647b78c4e 0x207600d84f09017 0x2e52423c7d5086d))) (q (q (w 0x1fec3fe883310e2 0xffc2c9865d0a16 0x23461d78960915b 0x277a4acc00113be) (w 0x1fa435c49818002 0x260a3f4c627043a 0x44b587050936 0x2d924cac3af131b)) (q (w 0x55c10a88a7064a 0x29a41d88a6118fe 0x25541818d5b15ba 0x25644c689950e0a) (w 0x1f2c322880692b3 0x1fac55d83d10b5e 0x134c58c87f10faa 0x1f403983c88f97))))) (q (q (q (q (w 0x17b431182850f1a 0x1c144c04285843a 0x26560a288fe931b 0x27de53489b383da) (w 0x2f6a503c5450af9 0x2fcc0184a1987a2 0x8743118a239a0e 0x13a44da8a1913d2)) (q (w 0x297609d88be9483 0x44c6898313ee 0x1bfc4f04a6392b2 0x276417c89d6951f) (w 0xbe656e861b09a6 0x1a4417c821d0f19 0xbe65318a8f15ba 0x2362550c6310a5d))) (q (q (w 0x30544eb87cb0ad6 0x14ac4ec89e10fd2 0x1a5430d84e91462 0x28c631686bf0d72) (w 0x28c4558c5ef1169 0x28c65318959067e 0x2b743478be70de9 0x298c2698a310c5a)) (q (w 0x5040a380d68deb 0x26dc4f58c1301af 0x13a40a68cef0fd2 0x16244ac833f0b42) (w 0x1bd437e861b13e6 0x4ec4604a3194c6 0x1bd44ac86fd1462 0x28c60ab8a6092b3)))) (q (q (q (w 0x356c56e816b14d2 0x10840418cb2956b 0x15f4192846303ee 0x122c32980b11156) (w 0x1b8c5308be70332 0x14bc34783b90762 0x2b740b58303100a 0x20e30d862d1ab6)) (q (w 0x141c2748705156a 0x122e53186f512b2 0x122c4a986fd1291 0x122c38289488deb) (w 0x2c9c0a680d692b3 0x141c27489430a5e 0x16244a5894d127e 0x24ec30d8d5b1292))) (q (q (w 0x122c0008951075e 0x24fe56b825a81af 0x14ac531c13b1149 0x356c1d7893b01ae) (w 0x35e245800112a2 0x192c321c6430cfd 0x356c34880d70f6e 0x256449e83030d72)) (q (w 0x254437a84e90c5a 0x170a06bc0010916 0x28143d784f10646 0xbbc20e448b9492) (w 0x168c18d8a130952 0x2a7220ec24d18ba 0x3945ff45a3841e 0x113425084208b87)))))) (q (q (q (q (q (w 0xfec64746f58892 0x256634885d48f6f 0x28da509cbb90789 0x27fa566c91b07e6) (w 0x28fe26983d1147e 0x292a2dec5bd09e1 0x238444c8b05097e 0x292e0dc81f103ea)) (q (w 0x4574c6fd13bd 0x2bc60f68c4e95db 0x2bb60008aed13f9 0x27f2586c4c90cfd) (w 0x2c543fa4b1b95d2 0x2eec026833a962b 0x1bf44bc4b2197fe 0x189c35c4b478dfe))) (q (q (w 0x2dbe38289e08c4f 0x1f2a5c0cb47130a 0xac25c2c56b0c5a 0x5be45a8b8502de) (w 0x27625c2ca351ab5 0x2e140b78b958c36 0xddc279416f8002 0x98c1dc44f38ad6)) (q (w 0x2abc1dc4bb98642 0x13cc46c4bc38746 0x13ce1818bb91786 0x13ca590c3d11641) (w 0x2c8431687cb0db2 0x22d44b0830b028a 0x5bc26983d107f2 0x2bb20b7cb950b5e)))) (q (q (q (w 0x40b78a351ab6 0x1bf45768b8101ae 0x13ce1d785ee82df 0x1bf40b786d995da) (w 0x174c100832e82df 0xa543fa86450e56 0x236214ac85906ee 0xc0c5dc47cb95a6)) (q (w 0x2b4c14a88d89643 0x22d44b0830b1642 0x1a441d7830309a6 0x275c361862d0d72) (w 0x22dc67789ac852b 0x35c37e82948d87 0x1b640b78aed1702 0x2b4c471416f8dfa))) (q (q (w 0x186c4f983f916f2 0x33bc4db89e10606 0x2bb45c080d71182 0x108c3ef429582de) (w 0x2c4a36cc50709d2 0x4ec4b68b218c62 0xa540a686d9136e 0x323a0b7c16f15da)) (q (w 0x10d214ac40107fe 0x1de43ea8a110032 0x1fd43f8836f06d2 0xc2c54e84f11aae) (w 0x1ca401084f086d3 0xffe5488a49065a 0x13ba200c5570625 0x292468484f10eb6))))) (q (q (q (q (w 0xf642d146d99522 0x13bc1ec8dbe8b47 0xcba3adc4d309e2 0x2602197caa30d12) (w 0x194c14e4a9d8b12 0x78a5c0c6e915db 0x30044f841e386fa 0x19f4118824d0cb6)) (q (w 0x12cc1818ad10c5e 0x20444da85ab010a 0x1fac5248a4b1576 0x23840dc8b050ac6) (w 0x134c4b5827b0562 0x7b437b437d8002 0x260c4fb837c8def 0x35c54e89810e0a))) (q (q (w 0x221a1bec001117e 0x188c32580bb05de 0x188c181886685df 0x162c40885ab0966) (w 0x2c142b188ff1492 0xac447081b903da 0x25aa13dc4d304f6 0x260c13d886793ee)) (q (w 0xdf44f48981131a 0x40b780d7117e 0xc6c2f5829c84f7 0x1ab41a083530d3e) (w 0x17ae1cb8a8286fb 0x26061818653092d 0x17ac54ec13511fd 0x2ee609d896a8bd7)))) (q (q (q (w 0x26344c18bc38bd6 0x2cea13dc00104f6 0x1a54071498d8402 0x23dc0b98add0d26) (w 0x1f4039884311b2 0x6cc07f80e50676 0xc841d78961028a 0x25920b9c0d704f6)) (q (w 0x5ca5e4c62d1626 0x12ec03441738e0a 0x1cbc22b84350866 0x1b64388871f0fa2) (w 0x22842d883690b46 0x50428480698616 0x134c2c98591028e 0x5bc36b80d704ba))) (q (q (w 0x1774581436982e6 0x1de443887af0df2 0x1ffc3fc87fd0d92 0xfe44568b1100d2) (w 0xda40a38141172a 0x23441858381170a 0x97400084d3029a 0x5bc13d86d701ae)) (q (w 0x1c7c235406982e6 0x34941e983d102df 0x1a445a41739aae 0x2f7a034c27b09e6) (w 0x28fc51b89630aaa 0x1ae45e4868f07f2 0xda631685890c36 0x229a034c70500d1))))))) (q (q (q (q (q (q (w 0x26ba25dc95b19de 0x202a279c8b919de 0x2924502848b0d82 0x1f4436e815a8917) (w 0x134c2d783d10916 0x14bc53e450987f2 0xf442454591914e 0xd84465448b8b5e)) (q (w 0x2f241fc8b79075e 0x13a421185910c36 0xd8606b88d10a0e 0xd861b083af0975) (w 0x16464bd8d1311b5 0x122c2c88d8f0c4d 0x35c5bc8af70ff2 0x30422c9c4d307f2))) (q (q (w 0x164c4be85a38dee 0x1f7c1b0833f0c36 0x164e28384e90846 0x1bdc2eec14511e1) (w 0xa02313ccef12e6 0x1bac2f082311612 0x2aec424830b0606 0x2c143fa87eb0e56)) (q (w 0xc84269889d0522 0x1b662d780d70616 0x38c22380771a35 0xb6c0ca81990c7e) (w 0x13141d883b90cfa 0x191440383cb0606 0x1b9437185551976 0x363c36185af0db2)))) (q (q (q (w 0x1ae434786930d2a 0x189c45488af0c62 0x186c269859309e6 0x164e45a84f386c2) (w 0x164c4bc86f71685 0xec21b0c36109e6 0x23ac5658303064a 0x18b42d58b130966)) (q (w 0x73c52481351022 0x16242698563160a 0x232c59088d289e7 0x23ac59088f08b27) (w 0x13cc2c981350ec6 0x2554590897289e7 0xda2279c13b09e6 0x4ec07c84f3075e))) (q (q (w 0x2c4c5508a7c86d3 0x72c238888e8b27 0x1b6609d83608d87 0xda436c859312c1) (w 0x141c1b0814d01ae 0x14ac52f436189d2 0x1b6649488a306d3 0xf6436ecabb07b5)) (q (w 0xb341968aeb0f2e 0x1bae18582090b5e 0x9b42efc2070bbd 0xdec1c283b105c2) (w 0xffc3d2877108d2 0xc2c2698141028e 0x1aa397c6eb0472 0xb3413883db0d1a))))) (q (q (q (q (w 0x8e418582090d7a 0x14ac156815e8ec7 0x1f7e072829111a6 0x22dc5268d8f0d71) (w 0x1e8c23448078d62 0x1343d1c37b04e6 0x7c40ad82e10766 0x1d8c3ef880715a6)) (q (w 0x1cbc07280ff0202 0x8e40a08145028e 0x1b6619088a10db2 0x1cbe13982e10f95) (w 0x2e6236cc3610db1 0x1f7e49887cb9b1e 0x1f7c06186f108d1 0x1fec3bc848b1066))) (q (q (w 0x134c57b87ff0ff2 0x1ee428546f187f2 0x1ee65078a0b1576 0xee41d982d30569) (w 0x201e27785550fbf 0x3fc19d804d0e5d 0x1dbc3f588070366 0x8e40a281030f72)) (q (w 0x1b641fc86f1125e 0xcee190836109a6 0x1b6610483d11535 0x22e2378cba513b1) (w 0xc4c57b472f974a 0x5cc3cb86c91416 0x5ce269832b1aae 0x2bdc277840109e1)))) (q (q (q (w 0x1e5c3cf8a0b1552 0x29c2ef440189a6 0x29e3fa87eb0ef2 0x1b2c189837f0fb5) (w 0x13bc27883790aae 0x11ac3d980a7160a 0xa9c103871f0e22 0x51c0b98401065a)) (q (w 0xc2c36c85890282 0x12e421c417389a6 0x1cf4364849d08ae 0x282c42487d515ee) (w 0xc2c26987eb0fe2 0x8cc33143138112 0x21b436483450df2 0x13b40fe85b10f4a))) (q (q (w 0x142a0fec84512ae 0x7f41fa84b5141a 0x13418983b306f6 0xc2c26982ad02b6) (w 0x3b407f80e50b12 0x7f60a38089028a 0x14bc45c8bd3116d 0x141c274846b03fa)) (q (w 0x22840a380890846 0x1f5c39e871883fb 0x1dbc3bb8a491416 0xee417082750ee2) (w 0x134c156815b009a 0xf4410480ff01ca 0x14bc5e088b88627 0x51c18981fc86ff)))))) (q (q (q (q (q (w 0x108c1bf88a1028a 0x312c0b984e90a0e 0x22841b086d70de2 0x2a6427741fd8676) (w 0x1aec35289d88627 0x228a1bfc6b1146a 0x10064998929121e 0xcb4103816f014d)) (q (w 0xc2c3fa872b0656 0x6c0108212814f 0x2c1439484f1055a 0xc2c1ff8771014e) (w 0x234c48788dc814f 0x1b941bd8a2682df 0x157c20284990766 0x13bc15685550aae))) (q (q (w 0x21a45548af7160a 0xcb43cb879f1416 0xc2c26980a70412 0x51c0a281410b12) (w 0x22e430c8af4814f 0xea447842ad915e 0x7c40a28d2f0a56 0x29c07280ff02de)) (q (w 0x7f41bf8401055a 0x29e45083610676 0xe142ef82c30651 0x1de43b9872b08d2) (w 0x2aa440e416f8616 0x9b4138879f00d6 0x11a41c285df065a 0x22841ff87a50ee2)))) (q (q (q (w 0x1ae37582390616 0xde4147838508a9 0x209c1948851055e 0x1a04247872b10d2) (w 0x311c3fa87eb0fe2 0x15ec2b98b190f92 0x233418586d70aaa 0x1ec20fec3d10412)) (q (w 0x1a5c3678a950c26 0x21143d981fd0dca 0x134c0a380890e22 0x243c4b983611246) (w 0x2334076810112fa 0x25e20fec58901fe 0x25f4487897302e6 0x25e40fe897a82e7))) (q (q (w 0x25f40b98af50c1a 0x5ce1b089230dae 0x200c6a7869516e9 0x189403a807f0d6e) (w 0x14ac4bd83cb02ba 0x255c4b9876309da 0x1fd43ff8d7313fe 0x5140b788ed05f6)) (q (w 0x39445483210b12 0x1ecc07f88cd0112 0x51c45081010e22 0x25e407684d31246) (w 0x228445481730dae 0x28da0aec361014e 0x50403583f91922 0x1bac4bd84d3028e))))) (q (q (q (q (w 0x248c0b9815d12f2 0x22841b080a71152 0x1ae430988b880d7 0x13a454940a78d52) (w 0x57635c86bb0a0e 0x322a0b9c8a70d52 0x1aa44b241fd8412 0x256a147c6b915ea)) (q (w 0x2592156c965121e 0x1e1a161c28f0c26 0xb0e14782c30c26 0xbee035817301fe) (w 0x1aec2958613135d 0xab614782ad0d52 0x522194c4bf17f1 0x20e406c81690e7e))) (q (q (w 0x11b439c86490f26 0x1554161818519c6 0x191415786810dd2 0x8244288b0b065e) (w 0x1cac45086d709d2 0x1fc441387eb0fea 0xfec5f583d109e2 0x282c3ea8af71996)) (q (w 0xf4427887eb0fe2 0xab42c4828f09a6 0x184c30f89e28293 0x5261478149055b) (w 0xbec0a4861313b1 0xd840358173051e 0x14ac354895a8293 0x2edc157c6bf0d72)))) (q (q (q (w 0x14ac3b088d28587 0xb0e16186a90d76 0xb0c4ff848b0ff1 0x258a17dc0ff09a6) (w 0x1a3c354832f97ce 0x236c0f883c08677 0xcee19d86b90c3e 0x1ac0b9858905f6)) (q (w 0x258217dc0ff0292 0x2ebc38d43798d52 0x195c03285951af6 0x124c44783dd11ee) (w 0xecc2608391072e 0x23642848ad313ae 0x1aec5198961125e 0x3fc17d826306f2))) (q (q (w 0xc8435884d301ca 0x5241b0806b02e6 0x1b240b4879284c7 0x23c414ac13f052a) (w 0x36a41d583d703da 0x1aec295892914f6 0x1fc44138bb70d52 0x158c5828b790fd6)) (q (w 0xd8426985af0586 0x258a161c2af0b12 0x26b217dc95b0c4a 0x1aa435d852b0c3e) (w 0xb0e15782c305f6 0xfe451f8b790675 0x5cc45085890586 0x5ce131814900d6))))))))) (q (q (q (q (q (q (q (q (w 0x1ac451a83790d75 0x7f430f89d68587 0x2584354892f0d72 0x52413181730586) (w 0x526035836109a6 0x1fe4245861f12f5 0x5ce2c484d313fe 0x25cc0b9861312f9)) (q (w 0x25e435c86bb0a56 0x52445489550d52 0x1dcc36e406b80d6 0x8242e0882b1042) (w 0x256a0a4c30b0b5e 0x2fbc56781ed0bba 0x1ac435d852b14ca 0x250c5328a5e82e7))) (q (q (w 0x98e6b188ae83fb 0x1a3c161cbe715c5 0x98e452826305f7 0x29940ab8b99093d) (w 0x5ce35886bb02e6 0x7f63588ae303f9 0xcee29586250d7d 0x5cc3478be703f9)) (q (w 0x5ce035836104c6 0x7f64528a6119e1 0x2534131c3d10f8d 0x242a156c613055a) (w 0x1fec50287d51066 0x2c9c57b85af0ff2 0x134c48f89491296 0x23e21bcc3f90846)))) (q (q (q (w 0x98c384837f828a 0xab41bc849f03da 0xab65cc86b909a6 0xde61bc86131299) (w 0x108c4a58b271321 0xf042db8a1c8783 0x1b9448f894d0aaa 0x1a3c36b8a610dc6)) (q (w 0x13a40fe82ad0d4a 0x33c20fec4230a0e 0x229417d84230a0e 0x2e6424f8378855b) (w 0xbee35d81570d72 0x2c9c48f89911299 0x2f9c2118ae31296 0x1a9434786e50aaa))) (q (q (w 0x5cc0fe82ad05f6 0x5ce035836109d2 0x1ac0b9816b1279 0x3fc54c8b0480d7) (w 0x2a44502817482e7 0x1cac413817483fb 0x35cc3ad87f50fe2 0x36bc41e81fd0ff2)) (q (w 0x82455183d707b2 0x5d607c84d30b5e 0x236a0fec1d91b11 0xab644888f90e26) (w 0xbee35d8a930d71 0x576035814d02b9 0x2ecc05882970135 0xc54567849f192a))))) (q (q (q (q (w 0xde63448aa28163 0xf0610483d10db2 0x16c21ffc1ef0981 0x5d419744018776) (w 0x25942d0868f0dae 0x1ac352813b1242 0x5d61b0815d0d52 0xb0c202c13b1275)) (q (w 0x1ac1b086a90d1e 0x24820bac17502ba 0x1aa42f742c38276 0x1ae035817502ba) (w 0x1fc43958827109d 0x1df4430415d8fea 0xd860ae84ee82eb 0x9d222acab3109d))) (q (q (w 0x21b43b987af0646 0x9f437c893510e6 0x56c170837b009a 0x237c0f88ad30766) (w 0x18dc31d80e501fe 0xf445ff427d8c72 0x26c413e8b9913ca 0x134c35d86b90a56)) (q (w 0xbec2c486390c6a 0x1ac4bf850709d2 0x98c1e885c284fb 0x18d42698b9913ca) (w 0x4ec4b342fb8c72 0x186431288bb0162 0xbec4d886310a56 0x9f44a786b90d76)))) (q (q (q (w 0x276c035897f09d2 0xd0c37c40b180d6 0x9f6417886d0bc2 0x292434a8b83066d) (w 0x34cc4a786e50aaa 0x18ec31c86a912ce 0x162413e868f09a6 0x27b431c86370c76)) (q (w 0x276c35489670d4a 0x167a035c06b0162 0x33cc03540b18cca 0xbee36786e484fb) (w 0x26bc30385a31265 0x17d445c86bf0a56 0x24a2191c6a90d4a 0xec21a1c8a30a56))) (q (q (w 0x194c192446b86f6 0x227c236c6e30762 0x189c1818499828a 0x1afc1a184bb0d1e) (w 0xc8c2fc85fb0bea 0xc8e13e86a900d6 0x2bf21a1ca350d7d 0x13a445c89e30676)) (q (w 0x127635286910bea 0x26b225dc68f0ec9 0x180425d852b15fa 0x12ee2fa86bf0d22) (w 0x228c498852b15f9 0xc0c32145578bea 0x13a429788b70c96 0x157e35f86910a0e)))))) (q (q (q (q (q (w 0xfe455a8b791295 0x1afc29589ad0b22 0x157c2958afd0bea 0x127435f84bb0aae) (w 0x1a4403585f509d2 0x2bf224ec32304fa 0x275c35f8a350846 0x1ac42748323093a)) (q (w 0x9f4348806b0bea 0x1a9409d89648647 0x1276191827d0d52 0x101225dc6a90585) (w 0x13a425d84f30106 0x17ec0a686a90a0e 0x9f4191849d0bf2 0x9f435485ef00d6))) (q (q (w 0x4ec19740838646 0xc8c04186a90d1e 0x33bc491408384fa 0x22a42fc85fb12e6) (w 0x180419d89728647 0x33bc2fa8afc865f 0xc8c4bd832f1246 0x1a4403584e91152)) (q (w 0x9f404186a512fa 0x1aa4041873480d7 0x19f2035c06b04fa 0x100c29e80838cca) (w 0x1b8c36786d110ca 0x16cc32585d107c2 0x1c941f6427d8c1e 0x17442e980330647)))) (q (q (q (w 0x16cc325860b065f 0x5141d488fe87db 0x5cc47088bf03e2 0x1ac26982090616) (w 0x2d5a24ec001080b 0x16401144bb83da 0x22643e283d90116 0xeac2d581f50922)) (q (w 0x292401e8811027e 0x2c142b18b790fea 0x23fc47081c101fe 0x82426984bb0ec2) (w 0x12744b580238b12 0x9ec49b88bf1142 0x268201ec06b0002 0x45c083834f04a6))) (q (q (w 0x5144b58acf062a 0x127c57181ed11fe 0x22fc13d803d12a2 0x16dc035800113e2) (w 0x39469788e0807b 0x134c18586d902e6 0x13a4211852d0002 0x2382045c2090a0e)) (q (w 0x292c0f881738ac6 0x25ac2c483ab04a7 0x9ec49b84d30116 0x1f54194408b8002) (w 0x28640fa87f11132 0xf440458951093e 0x24dc45f84d3007a 0x16dc035800104f6))))) (q (q (q (q (w 0xf6035800113be 0xf44f4827d1369 0x22e035800113e2 0xa7224ec1f10bc9) (w 0xee41698b9b0176 0xf8467144f38766 0xfb2296c64b0ba2 0x13ca2abc4e90846)) (q (w 0x155c045455f9366 0x44f8803d13d2 0xba42ea403d80d6 0x27dc49b408b8ba2) (w 0xba603588bf080a 0xc0c042824d050d 0xba44b58023126e 0x22fc01e85f51142))) (q (q (w 0x8e03589b513e2 0x27c4011827d13d1 0x25aa011c06b136a 0x8c4ef42e98562) (w 0x181c4f4402380d6 0xba2202c9370aae 0x101437b88ff028a 0x277c269858904a6)) (q (w 0xf4011806b117e 0x127a011c06b13e2 0x55456642e989e6 0x25ac56780e502ae) (w 0x158c2748405828a 0x7b447f849d11c2 0x14b62d9852c89e7 0x127429684f305d1)))) (q (q (q (w 0x124c43342e989d2 0xc0c56483b109e7 0x22fc4ef82e9010a 0x1752174c5f5136a) (w 0xf21f3c3e7044e 0x8c4a889f105d2 0x89c19142e980d6 0x16cc32585d30ba2)) (q (w 0x108c2fa860713d2 0x164625f85aa8aaf 0x29240fa88111132 0x158c0e08a4114d2) (w 0x1bdc4ef88ff1662 0x12744708557126e 0x108c269850709d2 0x27c4011895105d2))) (q (q (w 0x8e01e806b117e 0x131433f42e999b2 0x1b3c29e83e10912 0x214a244c5d30ba2) (w 0x275a24ec92907da 0x2ec2abc92f0c0a 0x14b42ab45a38a7a 0x1c042d185f515a6)) (q (w 0x8c274849d05d2 0x1cdc081449d807a 0xa1c042841c8a5b 0x1c0429645a3849a) (w 0xc0c28383b90b46 0x16c618d834a8a5b 0x12722e1c587050d 0x8c01e85f50a5a))))))) (q (q (q (q (q (q (w 0x1a5c24442e985d2 0x12263258be70176 0xba424ec70113b1 0xfb449842e98046) (w 0xc8c2e843ed95aa 0x16cc3c6864b043e 0x17d42748b25043f 0x120425284ce8647)) (q (w 0xee433f867903ea 0x278c181864b14e6 0xfb42fa83231172 0x13a421186090c06) (w 0x14b624983588647 0x8c01e832305d1 0xf606289f48047 0x25aa011c02300d6))) (q (q (w 0x2b4c3b082e10d7a 0x12ec14a88fe818b 0x1fac4b583d907ae 0x2de42b186eb1546) (w 0x31447080ff160a 0x134c10489df0b12 0x9ec49b88bf1142 0x23fa062c5af13ea)) (q (w 0x7b42aa89df080a 0x3144a8849f1766 0x27d413d88bf09d2 0xa564da848913d2) (w 0x1dd44198da907b5 0x16bc3d287a9140a 0x27a2174c30b0412 0x26d414a8621018a)))) (q (q (q (w 0xfcc2018444818b 0x22ac0778a370d9e 0x333c072815702aa 0x23fc0a2896b159e) (w 0x14f40f6855513be 0x25444c4849f1766 0x22fc14a8621018a 0x3164fa827b136a)) (q (w 0x17d42fd848913d1 0x16ac4c08c2282ab 0x29240a2881112d6 0x23fc2c584d3160a) (w 0x158c1dc81b90dee 0xa561818ad311c2 0xa544a88ac909e5 0x2144ef83030762))) (q (q (w 0x55449b88bf136a 0x26d401180c50bea 0x35424940c580d6 0x22bc24488b681ab) (w 0x24a42448930852b 0x338c240867e8647 0x2b4c592864b14e6 0x42fa84e90606)) (q (w 0x42fa82950646 0x31400085ff0bee 0x23c5cf40c58046 0x26544b5408f8326) (w 0x94a14ac3ab0752 0xa5426989df0b12 0x94e03588bf018a 0xf445d985551321))))) (q (q (q (q (w 0xa56300825d0b6e 0x88c2af849312d5 0x14f434d83b1066a 0xa544f480bb17ce) (w 0x17e414289e8852b 0x254414a893701ae 0x27d4062802304a6 0x2129c06b117e)) (q (w 0x31412982858bfa 0x7a454e40238046 0x1840e58b54818b 0x1fd43a781fc84a7) (w 0x277c0f78b051132 0x314470813511fe 0x2a72062c0f909a6 0xecc09d896b072e))) (q (q (w 0x17ac4b540c5818a 0x8c0358bc2852b 0x334454e4323926e 0x1016595822b1736) (w 0xd2a279c13b0045 0xc54126891d0926 0xd2c279896a8697 0x8c06289508abf)) (q (w 0x188424440c580d6 0x10122c5c9e90913 0x1ac011825d0912 0x13cc4b58315112e) (w 0x1ac19180c500d6 0x275a191c06b136a 0x17764d585d58912 0x24bc00086050e02)))) (q (q (q (w 0xec41cb88f68bbf 0x4ec181813512c2 0x2c00787e28bcb 0x17942ef45eb8022) (w 0x37450445df8e02 0x177c19140dd8f5a 0x1e6419843238046 0x24dc27982948bbf)) (q (w 0x316011806b018a 0x87e4b1821f12c9 0x13a410f841d0939 0x17f400085f50a0e) (w 0x4301860907da 0x31409d84e90846 0x14f2062c3230046 0x124c1d8821f8176))) (q (q (w 0x225c2028b2b0446 0x974279896b062a 0xa5603580c50046 0x27c2202c21d1445) (w 0x10144f485f90abe 0xa5449b827b0bea 0x314191842309d2 0x258a13dc06b13ea)) (q (w 0x10144f1834b0276 0x182421184e907da 0x42fe85f50c06 0xc8c01180c504f6) (w 0x1ac23e89828047 0x102c05840238046 0x4d41be88ec80d7 0x20e26280828163)))))) (q (q (q (q (q (w 0x8a062c6510cfd 0xa564ef827b8e0a 0x1b442f386670539 0xa52191c6530d2e) (w 0xb9c5c0434b95ea 0xdf637286970da2 0xfb630986151369 0x1c144ef434b8696)) (q (w 0x12763328d0488fb 0x1daa279c2d10cf1 0x1fc439588271b5e 0xf5c1ec84ef0fea) (w 0x134c10485af1546 0x31622afc5fb01f2 0x2124110830f061a 0x20ac41082bd0e56))) (q (q (w 0x1b0436885c1053a 0x1ba437286450ca6 0x4e41ec855f0aaa 0x8242fd85af1546) (w 0x275c4ec899313b6 0x3e401186d709a6 0x1aa435b827b146a 0x88613d89aa8273)) (q (w 0x4e61a581390c56 0x17ec174c2e908d1 0x17ec4b2430f8702 0x13bc189815d0616) (w 0xc3c4ad43138412 0x25822afc9ad135e 0x4044ec85fb0292 0x1b9432285550626)))) (q (q (q (w 0x1ae434789d70dc6 0x4e42af862b04f6 0x4e61a5802309a6 0x4e609c827b1291) (w 0x13ca175c5fb05d5 0x18ac58942d785ae 0x4e609c82948627 0x4e21a5c1cd11b1)) (q (w 0xacc2e941398f96 0x4e414a44f397c2 0x1b3c2b986e68273 0x174e13d892e8abf) (w 0x165406341398272 0x1f443fc80930a16 0x184c4ec83f90916 0xf041e880f91626))) (q (q (w 0x275c19f84d30c0e 0xe0417486f08127 0x24c011860712c2 0x9ec4eb813904f6) (w 0xcba049c27b1292 0x187c3258be70d2e 0x174c3e58092818f 0x182c6264093852a)) (q (w 0xcbe2fd86ea8273 0x1ba21e0c74703f9 0x15c139448b8cae 0x174e28e8b868a17) (w 0x29ea035c61500d5 0x147461845e58bf6 0xb9e35682e68c1b 0x266224ec6150939))))) (q (q (q (q (w 0xa943c243bf877e 0xeee1dd86c48c33 0x2b02312c6071b2d 0xef421446278d5e) (w 0xc8e3098322877b 0xd5a059c00d0165 0x17ec0a44357847a 0x107630b841c8293)) (q (w 0x2c3a1edc20907b5 0xe41de44298bf2 0x3360f380cc877b 0x2ca20fc3d1083d) (w 0x98464640b388c6 0x369466f8b410fd6 0x18e60898a608c6f 0x18ee26987c31b49))) (q (q (w 0x190e13d83131355 0x1a0609d827b12c1 0x2762362c7051355 0x1c141a146c98e0a) (w 0x190c34080230c56 0x98431d42218442 0x275a1a1c4d319be 0xf4431b46438e0a)) (q (w 0x17d436483f90c86 0x31c01184d31626 0x18de5d284e90846 0x162430383430e35) (w 0x25844b18b2912ca 0x13a40638ba50c6e 0x190a1a1c42309a6 0x18e435c85f504c6)))) (q (q (q (w 0x31c01184d30226 0x190a131c4e90846 0x2e9436482390c76 0x108c01184e9018e) (w 0x369449843438686 0x27fc3fc8a49018e 0x108c26984e90b12 0xd0c5d28933125e)) (q (w 0x26c403443438442 0x2bb2318c5f50c62 0x18de37286e90da2 0x2e1231cc27b11a1) (w 0xd0a31dc13b04f6 0x18e61a1863b0c72 0x258a31dccc100d1 0x2532340c0c7075e))) (q (q (w 0x1c145ca46d9974a 0x209c31d80230bf2 0x134c1e88da50fe2 0x31c321463b8046) (w 0x108c01184e90c87 0xd0e1a186390c76 0x18e655d877507b5 0xd4a1a1c3430529)) (q (w 0x294231dc68f0d36 0x1d422546dd8c42 0x20c16882548dcf 0x2272035c61500d6) (w 0x2ac212ac1d503b6 0x1bae18982d184f6 0xb42384cd8f0d6d 0x141c375852f14fa)))))))) (q (q (q (q (q (q (w 0x1bae1b482d189d2 0xd0c0728acf0125 0x51c45680ea8e27 0x275c46c8601083e) (w 0x2e94063826313b2 0x53445084d309d2 0x8c1c089db1356 0x1c4c13d892f12c2)) (q (w 0xd0c16886eb0126 0x196c2f84093852a 0x1de44198c7a81d7 0x6ca131c7ff0ff6) (w 0x33bc0d9c34304f6 0x18c4157427b8126 0x1a42fc8680855f 0x13a4589828f12ce))) (q (q (w 0x8c157862d0046 0x79447e428f8126 0x17e4034850911be 0x3fc011809301ca) (w 0x51427486430686 0x1b143648023051e 0x8c04981b30c36 0x17e44a541b384f6)) (q (w 0x35c4a180c70db2 0x13a413d81b3129e 0x17e417c40d78126 0x1fa43828b9513ae) (w 0x24c06b84e90846 0x24e14a82210046 0x35e49785ff13b1 0x8e04987030045)))) (q (q (q (w 0xa72049ca5b13b1 0x17dc4d741b39872 0x17f44f142218c06 0xf22110c221135a) (w 0x9ee00780110016 0x252a147c6970dc9 0x18da14ac91f0c0e 0x2d9a001c5790006)) (q (w 0x1152157c0670412 0x280a168ca91140a 0x2ae429742f99522 0xd0e5e0864b14e6) (w 0xa862b785750541 0x115608684e31515 0x2d2c47680031109 0xe0ec81c512aa))) (q (q (w 0x2d5a284c2d10e59 0x130443c45f78372 0x6e42fb889f038e 0x17de2bc86e8838f) (w 0x19e442583e9184d 0x192c29985d109e6 0x9f62d9827d0c16 0xfac5b4802f0a09)) (q (w 0x1ab430a837c89e7 0x18dc17983b48c63 0x1a065c581528c87 0xa0469082b9045d) (w 0x15bc2ba88648d8b 0xc8e19186e48d93 0x1a643678a5710c9 0x1c4e423874a8dd7))))) (q (q (q (q (w 0x19fa38cc24d1819 0x1e0a38dc3031302 0x2a1a394c36b06ea 0x83e10784dd07aa) (w 0xf0a396c10d1341 0xfac1f4800f0022 0x946128863687d7 0x10e421b83cf0f6d)) (q (w 0x15e419185f68e6b 0x1ce609d8b648647 0x190e31b83990c85 0x2bea0a1c1430e2d) (w 0x12a39ec3890466 0x106620c85f3095e 0x12be08481191085 0x170239fc07d0f11))) (q (q (w 0x191432589d70412 0x185c18185a28eb7 0x3a407d871c8b47 0xc2c6d147638e52) (w 0x1dae5488ce48ecb 0x1bae36486eb0dc9 0x100c20586e700d5 0xd22035c56f0d92)) (q (w 0xd9c685800d04b2 0x14f41d686d10636 0xbaa205c3ab05e6 0x3462373c645140a) (w 0x192c1f186211a3a 0x1e1607d84dc8eef 0x1e1e2b784e109f9 0x20cc67280fb07b5)))) (q (q (q (w 0x1e943d48a910eea 0x1dd417147898616 0x3ec26e8aeb0f3a 0x16bc0a381410e2a) (w 0x8e418582090bf6 0x1e36104891285c7 0x27a23c9c6f714b9 0x1ebe170821f0d7a)) (q (w 0x12244da8601177d 0x1e2441987fd13d2 0xdec23487a90f56 0x15e447087af076a) (w 0x8e452e81ed0c86 0x16244ca8793126e 0x2f1c6ce47b193e2 0x20c421447b38f9e))) (q (q (w 0x1be44da89e910de 0x2b2c32d862f0c46 0x2dec6ce47b78cf6 0x26d433c880f0bea) (w 0x12cc26284a50b56 0x1b041bd84930f6e 0x1554364868f0d36 0x1ba437181b90762)) (q (w 0x162418189810562 0x1ee609a88be8f6f 0x2d420684030961 0x21941e180bd0cd2) (w 0x1a6436784fd19da 0x115431b86e514e6 0x2d62bc8a950dd2 0xbcc205856f0569)))))) (q (q (q (q (q (w 0x12fc6ce8a4e856b 0x12242e889b50bea 0x27427d82bb045a 0x8c412c8007183a) (w 0x1a3c34b869b069e 0x1ba437185550aea 0xec41ca84930ca6 0xeac0fa8899056a)) (q (w 0x2d447081c10f72 0x141c2cd88ff0f6e 0xad64f885890642 0x54c3a38a9102e9) (w 0x5d60e780f100ce 0x94c1868c850c31 0x27a410482f919ca 0x12f44da848902aa))) (q (q (w 0x2aec40d85ab097e 0x1d1c3a2874f1522 0x155449b86d703fa 0x15e447081cf01e2) (w 0x94e16883c082ab 0x27a427f85fb01ca 0x5543728a730d32 0x1edc49b8b5f1132)) (q (w 0xad41cb84bb117e 0x16244f887b112d6 0xf063a681fc856b 0xf541fa85590e69) (w 0x12fc19484370b56 0xa1a1fac60700ca 0xac438d81f70196 0x23fc0a2896b049a)))) (q (q (q (w 0x25aa065c6170606 0x102e2d182b1828a 0x141c2cd80b50196 0x4fc38a40cb91fe) (w 0x35841ea83fb107e 0x9bc37c8329086e 0x8243b988690fa6 0x206c40788130462)) (q (w 0x1942d585f313d2 0x12cc25085f50c16 0x127433d8679136a 0x1a5c360848f0cca) (w 0x1ba437185550d92 0xec41bd84930ca6 0x7040a2896b0d5a 0x9be4cf85890bb6))) (q (q (w 0x226413782ff0a59 0x5144b583ab03ea 0x238406589370f72 0x141c2cd88ff016a) (w 0x22fc38c8bb8816b 0x7a432140cb8dee 0x20a22ac57907f7 0xd4c364823104d6)) (q (w 0xc244da83ed0c62 0x1f5440d8ce507ea 0x1d2c3a78a910eea 0x226403081fd0e8e) (w 0x25ac356839716be 0x27a409782090276 0x22fc13e80f1039e 0x27d44cf83210a0e))))) (w 0x9ae49b845511c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,5132021622404406344033317842853913),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(14,10920940888539839766533),(17,16979255381),(20,8560262142083443769477),(21,125355601207437),(24,70126147164364328548991125),(30,2031723),(34,1035947774888738918),(36,1035941177416278183),(52,6235476935654773530689),(53,2821381866274407059975815096794497080800518264),(54,972865490711093383),(61,8412530502476195242009),(65,1044962121036144816),(68,15089819494550180372486),(69,626467786025566774630070681732),(71,3166850113202627106908418604445470220431294481),(73,1035953266741813344),(74,99135754568056224505602065),(77,74357424232830200660164742),(79,1720506457483100222),(83,1121496922730577944),(84,68916741670855888258367620),(85,127008023158985),(87,8043748802220925706372),(88,4706091014380529008586344987361305),(89,8191286701821508419719),(90,344406966077630530339923322276563361914933),(93,16980418747),(94,1067478469435760772),(96,76169742915970285777748092),(97,108202919607636518030991401),(98,1139538263033880752),(99,1139547610292060360),(101,74961924081156710130974807),(102,6383334645262242160775),(103,310372082434174708282176697775766365151372),(104,7674633752569565028492),(105,1607802660835196936),(106,4219219100147671792618166002262152),(107,1035920281392980064),(110,6247705145133938837241673724141572),(115,869283245211238428),(117,13208945173718607781929),(119,139104999653550),(123,5111731787276176417501019619950620),(129,869283245211238424),(135,7969952822025031950483),(136,9150292209824074612856),(143,8449599696438547423365),(148,954862087519248519),(156,129757876101284),(161,14647106643978929455108),(164,32644797613767974375989252),(165,25994340335143130677428228),(167,307041168638452088749129302044),(168,12885893216),(170,23112760233544527159783729562678584690888709185553),(174,103064911087296948547690516),(178,9113664467040757555333),(181,1139547607808778304),(182,116561118240852),(183,39555411746806596435698845819193185020217271664646),(185,9150287688079015387221),(186,144295841944706127901030259635487275950086),(187,1139531116677685405),(189,9224227823600260079763),(193,65893578449967793822720146),(196,981897982156111924),(197,138548666638360),(200,58336611337101117405700117),(203,4482952329251437458081546318782599),(206,136904097587413),(211,100617461932185),(214,983009019136208714960300400665),(217,139102986289324),(218,13134550211474074664996),(227,7121267454753089265688),(239,1787976885251530756),(240,14610375307411482837058),(241,14905446628856175190060),(245,972864940955279495),(252,1062977070844739758),(253,139104999874717),(254,10330613552982870097937),(255,995412079304810661),(263,881506399096678753204311326725),(264,106115624288416),(265,89467631815328128550862856),(268,125907236135081),(271,139103590424753),(272,1035953272043544681),(283,17613609726801645310645872814238875652),(288,7261830578286269609536348251029510),(289,869283249305419806),(291,6494042136800291659911),(296,1139537714083192999),(297,42041297754332824975287596863897894929),(298,702645111263600673),(303,1108007568553951303),(305,103669226418631032005124134),(307,8523368657784785150088),(309,23112760247155821836621279890048194734460876021813),(311,189339731944700492485763687560157012665436091845943313),(315,959372835650085017),(317,124809201172684),(322,544992185599828041),(325,1139536614571671721),(327,16980402396),(328,810733705034899477),(329,129757876101316),(330,8412526037910505988148),(334,12483674284),(336,9335047913926496157736),(340,12080586804),(341,37480722203628425615786021),(342,8412584547317232926736),(343,250085952787434856848778534932),(344,1116992771199787039),(346,42041865973797378019564389734275538997),(347,138555311210682),(353,819747496996962329),(355,86441664302022468498087962),(357,1396146124410445839),(358,10957829906074121445417),(359,125732343802867218601263118),(360,1032518465439133596883513319444),(363,129757942767783),(369,67964752526524235788448089883464245277),(370,14610298719827592028177),(371,1044962122311065775),(372,257522661737839316826474324009),(373,13134568225872583925796),(375,139103590539433),(376,869299194170695825),(380,126034501659974902867107860),(381,16980345051),(382,1787965339640995844),(386,1071984268623028369),(391,31133566480221296723927081),(392,8412399899736201928725),(393,16711753911),(401,1139547610426286237),(402,106115691282591),(403,1866130252360779871084523250941964),(404,99135754568056224505733137),(407,31133566480215799031472148),(413,136904567234713),(416,105015642783903),(417,76473745609631425023770776),(420,12752183462),(421,702614322790277145),(424,2892073),(426,1396149423549374502),(427,108210298305266000844955695),(428,127006345191596),(429,6678405983748827086872),(430,1270082716897075218),(431,126035017979635242799349786),(432,2190757759251323293913483235893268),(436,16711753881),(444,257522056684620191652565516308),(446,9335160514364219031735),(447,1026907583170666551),(455,1107991623487602860),(466,1040449725517078681),(468,12953321631),(469,12953510048),(471,16711606441),(475,869299193499607193),(477,30225949719762040749342724),(478,3689691127350883926025),(479,32039670540121858879045636),(480,15827743286948316479505),(481,108311694327940),(482,109411205955716),(483,116008275722372),(484,124804368744580),(493,7261835529744121302002566739337220),(494,105015844151461),(499,8560320698774204096645),(501,1031444175731146949),(503,1026932878649892996),(504,1026937276964839556),(506,263427633051966916757319367289642729525668698338246673),(509,1139531664957104285),(511,106115154305169),(512,262470492295739760873408970758),(513,1117012568382709880),(514,8560320691077555593385),(515,12027736550504854511622),(517,5030609574688416664613492166942751),(524,74357461319989074437668999),(526,1040449175090028713),(527,31133566511758590756855849),(528,1035945575865442438),(532,13208364209366677250121),(554,1139527816666407069),(555,15053020595190753755202),(557,112709740839044),(558,122609372602526),(559,8449514115399096279176),(560,113809252466820),(562,4464580466589988864008),(563,120406322233476),(564,11437445230550093045801),(565,12953452607),(566,1139548157631660191),(568,12953313425),(572,1076486768806142126),(574,16643981377),(580,139103590490305),(581,139103590645933),(585,106115691372716),(587,106115154444460),(588,626473224863364262977402757144),(589,106115154485417),(590,1108012517094449353),(591,9335079428127093751968),(599,959350843269759072),(605,106115154305177),(608,106115154313361),(609,564566552341255224669725327508),(622,11363649242107861958661),(629,9150287705672744869909),(633,70126147164368727669645445),(644,42041297754332823351920070234126581768),(645,89464347903039054343880711),(647,122060287959238),(650,7969952822025367494789),(662,127006546518188),(664,702645111196655637),(667,9335097446924454977681),(668,9335160514364219031750),(669,12986944727088527310875),(670,12953534641),(672,1040450275608510665),(673,138555109081185),(679,986407079945396372),(683,1026913082138239072),(685,11363433067126389547028),(687,139104060399773),(694,106115355615377),(705,119687567288493311217205314),(706,14610298741271156064322),(707,106115355779241),(709,9335169504518492586084),(712,106389051217826614434070545),(713,9187442435588128841880),(719,1071984270166769830),(720,1491011),(721,8523359638489224519833),(722,11275280424),(723,16980287693),(724,12953321617),(728,1040435980078080166),(730,15436906723),(732,81370303348788),(733,869299193499590801),(734,102762421355449467036540948),(737,8560158547195238596744),(741,1139547610292093109),(742,1049450876786745509),(745,999917329071923353),(746,1139521219596157024),(750,1139516815308488776),(751,1265544484197007380),(754,13134545706772720951337),(755,1121527164670107874),(757,981897982156275784),(758,1031423831812808851),(759,100062001291289),(760,13208364209366676987945),(763,139104060350621),(774,968391028141875336),(780,4575283464424686755886),(781,16711999657),(786,107598198429891477224464425),(787,999917878961954982),(793,9150634525732254580777),(795,16980345006),(796,8621046651157975999391358970568708),(797,138001461469350),(798,136904567349449),(799,131407076188334),(800,574473094970082798742581878982),(801,1139531664957112479),(804,1639378441399271468),(812,1135037413527748780),(817,1648378493358686254),(821,131407076245678),(823,105565330874422),(832,84630120467685376943923220),(834,869278847165259863),(838,2941239),(858,9187523501482879549592),(862,3800484172986658979881),(865,7121159337571411795993),(866,71637415128336662732808358),(867,1139538263033618577),(868,9335169515514951745656),(870,864774697177841719),(874,136901949841589),(876,136901278089268),(877,83569326874679),(878,1139536614974365892),(879,1121517267924459668),(883,15385651967217080016932),(885,76473708648580486564225144),(888,16710942816),(889,138552692973652),(890,574473699433001609407595872390),(891,106114214781081),(900,1139547610493526232),(902,138551350992993),(904,1751936540138848260),(905,10367538587771379171336),(906,1769950938648330244),(907,1787965337157812228),(909,9335097450772745871529),(910,1823994134176776196),(911,1842008532686258180),(912,2150158270771006118234128973406212),(913,126034501659974905484714052),(914,16980222149),(915,3514653),(916,14905446626656480772125),(917,3547445),(918,74961259836229473207877752),(919,136899399041048),(923,100062001291295),(924,100066162040857),(925,3547409),(926,1396146124611772457),(927,9150346253019401756792),(928,684599925623136277),(929,138553766740065),(932,9297978721614351212598),(934,3514649),(935,3547417),(939,3416349),(941,881489781273506500205563256873),(942,3547421),(943,3547423),(944,106115154288793),(945,262463237855265752723526688774),(946,11363649245956488470569),(948,12214804534),(949,15385039450176544382996),(953,3547433),(954,3481897),(955,9335083944373252595860),(956,3547447),(957,128452426897000134244352014),(958,11363433064927097757716),(959,1783483730447679532),(960,124826092160020613624643610),(961,1819512527466643500),(962,11363649242107862032389),(963,1139531116745236676),(964,93997782959210404992327709),(965,14942340130748496445506),(966,4464598511229094764585),(967,959376134184804486),(968,13134568226422474448964),(969,74960522020515216972505143),(970,99516809453721),(972,2531609),(973,3449141),(976,1026930671908069381),(977,3874197756957509645713084594307080),(979,3449143),(982,11363577185613537116185),(983,5132063706320559650171539226533929),(985,814621976578188677739522482249),(986,3219773),(987,42041865931700464253485945456723501143),(988,1116976278525370399),(989,1139540463466348708),(990,2150175607069896720337864199553028),(991,12544348973408069525524),(992,16980336797),(997,16980582629),(1002,3481929),(1003,3514697),(1004,968391031363379333),(1006,14610298737421724516418),(1007,139102986444960),(1008,1026900988382969956),(1009,900800198816596040),(1010,574473094970082794893887996036),(1014,121510263644316),(1015,99517480640660),(1017,15348127970173423058976),(1019,12654903335411828523040),(1022,3514711),(1024,954843394345042004),(1025,864771401797632064),(1026,139104932921564),(1028,1134987379439861884),(1030,963850593599782998),(1035,3514721),(1036,819735405523927094),(1039,684627416702812184),(1041,12147990675),(1042,3449189),(1043,3481957),(1046,16711868585),(1049,3481959),(1057,80273342496864),(1061,1139531116745236680),(1062,69521204589670400959856808),(1064,107598382910851808959569961),(1068,12544348966810663952413),(1073,8449581680390435315848),(1074,1117012568181407864),(1076,3383679),(1077,8560329705973257527462),(1086,711654512695975969),(1091,129757943029936),(1099,12148162693),(1104,548888),(1109,125359158239381),(1118,981897982155882520),(1122,1031445275377049801),(1127,136903694934217),(1138,1031441426146336915),(1143,16711868617),(1153,1040449724912705683),(1154,13208413748962578186278),(1155,1139529467276435661),(1156,972895731307823287),(1158,968374537145360519),(1159,136904701452441),(1160,1031442526463713481),(1161,544994935452770340),(1162,972895730301067430),(1163,136903493329049),(1164,31133566403654604560826376),(1165,574473094970082794893888102536),(1171,8486403092793753395252),(1183,1035934029382475910),(1184,11400574283493642354724),(1195,123314344747336099095494722),(1196,1112516666678870180),(1204,1040453574210543748),(1208,117660629868630),(1216,1139541010806137001),(1220,125356876406952),(1222,11363937490076401287193),(1230,102762421323924269040902169),(1232,1116972980930379896),(1234,27808430103891370167140360),(1249,981901280825409620),(1256,13208337187768711651407),(1262,119860593524832),(1267,136905708183753),(1271,136904768659657),(1277,954875284611965077),(1279,12618036868861838114889),(1280,135252682399925),(1282,3416421),(1283,1004424227167240348),(1284,11363577188362450542617),(1285,3383639),(1287,3383607),(1288,3456759802112509794809503356636015011421011972),(1289,9076694401208206639236),(1290,3579051193653321211912),(1291,9335115471769868869780),(1293,11363464594523139842073),(1295,8154420255614295228580),(1296,139104798736604),(1298,972883633055670408),(1300,13208364209916567396422),(1301,1121515614495211592),(1302,977365239832674376),(1303,977347095474798616),(1304,1112508417120149657),(1305,977365239832772680),(1306,977347096280104984),(1307,3579082729299831734292),(1308,2531613),(1309,869283249036984350),(1310,3449173),(1313,977365238222078024),(1314,136903694819497),(1315,107598235323379625314820132),(1316,3416405),(1320,1139538264443338948),(1321,8707894651363880632489),(1322,1866192158128120523177374324523020),(1324,999917878962102407),(1326,1116976278525370423),(1327,16711876809),(1328,16577372308),(1329,810731501649322036),(1331,7969952819276588228756),(1332,12953395360),(1333,963857187447693337),(1334,1387138925356941332),(1335,139104999022685),(1336,9150274193224595308596),(1337,16980418780),(1338,16980476083),(1339,16711876823),(1340,972887478728573000),(1342,16711876791),(1343,89464348029142593159110694),(1344,14295670931),(1345,12953567401),(1346,968384434159108228),(1348,136905708200149),(1349,9335025395928627650708),(1350,8560262140434176327816),(1351,16912220225),(1352,3416373),(1353,9187528006731908677784),(1354,16980222109),(1355,2793781),(1357,25692699239112873404039188),(1359,977365239832690760),(1361,257522057164249056065618214932),(1362,7969961829224622252167),(1363,104465886994601),(1364,3514709),(1365,9297843613625530097688),(1366,1044941227764777096),(1367,725165861937872960),(1369,16980344941),(1371,881516073344047783783642603588),(1373,3383655),(1374,139102516584605),(1375,1139541563179573456),(1377,13171443699621292458022),(1378,1531270607113969684),(1379,136904768676053),(1383,12282405012),(1384,905329639316308104),(1385,106114684526745),(1386,1035937876733272169),(1387,12953444519),(1388,2531625),(1389,8560320698775009566884),(1390,16712122537),(1391,1387154318989631508),(1392,711652310518341665),(1393,1139546510713069736),(1394,13023869734385554604040),(1395,900803498021822473),(1396,16644022392),(1397,257522057164172478927826354196),(1399,1387141674270367780),(1400,869295345208909977),(1401,100617461989524),(1403,1540284404713799750),(1404,2793801),(1405,1396149973036736550),(1407,13134568226422340083780),(1408,126037194884609667079249988),(1409,1396151622304178214),(1410,12544222866021097578525),(1411,105563317608472),(1413,107598124629397786098835497),(1414,1062977069167222960),(1416,1540282755446382662),(1417,16712007863),(1418,1535745066797269000),(1419,106114684543133),(1420,12544240884268099321929),(1421,16913465464),(1422,1531274456545517588),(1423,13909259409475521249300),(1425,12544240884268098854917),(1427,8412616116498780954676),(1429,12282405028),(1430,125906363785389),(1431,117110136520857),(1432,117658348167263),(1433,1139538264443338916),(1434,2924873),(1435,2924841),(1436,12282404997),(1437,11363577184513824161817),(1438,105565196656692),(1439,1481701871268823048),(1441,86867861758007),(1442,756683907134595081),(1443,1572989),(1444,105564391350312),(1445,864776896871931929),(1446,16711868629),(1447,1265558230038773780),(1448,12544222866021097775172),(1449,841875394796636959252603879444),(1450,257506036793989633953746812936),(1452,138551351017569),(1453,15975263202941212065817),(1454,16912425056),(1455,106115624067217),(1456,1126004372998119578),(1457,1540284404713824326),(1458,819741999438938137),(1461,10330415389651463372805),(1462,89464237222577360865640456),(1463,16912449601),(1464,136905708200089),(1465,89464237222577360865640473),(1467,9076870068535266418886),(1469,135252212596775),(1470,1121531562716471449),(1471,2941225),(1476,87971199090697),(1478,2150190453584401461496005454520324),(1479,130857454641328),(1480,1337586683192967176),(1481,1026918033095172228),(1483,12544348967910376710164),(1484,16712122597),(1485,139100369068205),(1486,12544348966810663755796),(1488,1616859343818047550),(1489,999917878961578119),(1490,2040039),(1491,16711868569),(1492,16711852233),(1493,881516070503235676836121051156),(1494,900799093062967305),(1496,12953428128),(1497,1139536064815734952),(1498,1121524414547656776),(1500,1116992771199787033),(1501,267426484283635815526437519368),(1502,33551491928950896100589612),(1503,886468435123296017398301794342),(1504,16711999704),(1506,1130538760897487046),(1508,1121522762394681398),(1509,16980590701),(1510,302090618883058881353275195454),(1512,118757994471557),(1516,139102986346644),(1517,12544925480339727073348),(1519,139105000005852),(1521,12147826821),(1523,16980590821),(1524,6896281739058667973788143892611076),(1526,139104060088484),(1527,1139516820744831124),(1528,7969952822025031950489),(1529,15235195044),(1530,968391031027835033),(1531,1062963874087960751),(1533,99135754586077220420763656),(1534,135252212621487),(1536,13208364209916567396390),(1537,32038895664264827462058000),(1538,13208332683068834390054),(1539,139102986281125),(1540,6494006103054195196039),(1541,10330307299411780313096),(1543,1135007172259709015),(1546,99517748977817),(1547,1139548160316154016),(1549,968371786755506323),(1550,74356907723996135383269511),(1552,16980345005),(1554,977398225181523992),(1556,1107991623487602847),(1558,968380035039142047),(1559,7785431306752970793092),(1561,1035950523265114246),(1563,609136020532996765652469997702),(1565,1121532109115932726),(1566,108202698242201285109932073),(1567,108202698242201285109817351),(1568,9335025395928627847325),(1569,9150589481488032718968),(1570,107598235323386769858469924),(1572,1121515609998917656),(1576,9187455946935826300952),(1577,1108007568553976009),(1578,122610379243678),(1579,990910129817329812),(1581,972895730905170079),(1583,8412679160296561352741),(1584,118210252169397),(1585,37480722203628425615786028),(1586,9335169515514481582200),(1587,9298059812248247607377),(1588,1108004270019092678),(1592,8523395679932775022793),(1593,1639378441399271473),(1598,11437229051170506792998),(1600,1040453574143418569),(1601,1612345848116297735),(1603,10330559509787811454981),(1604,4464580495730872451108),(1608,16980418653),(1611,27918278760),(1612,1697874653382606856),(1613,129754184147025),(1615,1513259508011958288),(1616,4464580462741496823816),(1619,16711999717),(1620,1139531664151838868),(1621,107603732989052392986918980),(1622,1783493629475127345),(1623,8781695141208057897161),(1624,990910129817288852),(1626,99135754491495030974652441),(1627,108314043252870),(1628,130307765838014),(1630,139104932896988),(1632,1603340298196131908),(1633,12953567377),(1634,107598235323386772274618404),(1635,1040449725315408017),(1636,99135754595085519656919048),(1638,981902380337037398),(1639,106115154444463),(1640,106115154444447),(1641,99440826853087825235714116),(1642,16644571233),(1643,74961370777932934717628536),(1644,10201538584),(1645,15827743316089871400992),(1646,74357719596934553157623974),(1647,31133566480230643780583444),(1648,12544240884268099248148),(1649,1139540462325563548),(1650,11363649242107862130708),(1651,1116979577059991577),(1652,89464348038150891455676424),(1653,1387141674270367764),(1654,990910679573217413),(1655,136902687924377),(1656,9187586551877662736536),(1657,16712122473),(1658,12544222866020157857817),(1659,1062977070777794597),(1660,972895729294057607),(1661,1535760461839351828),(1662,20871848040),(1663,8117540287063193264261),(1664,136903493345433),(1665,8449599694788474871961),(1667,125906229469332),(1670,1040450275608510662),(1671,23958855784),(1672,70126147164355531113824388),(1673,106114214764697),(1674,968384432145899668),(1675,1108007568822436055),(1676,8449581680390569533588),(1679,2924853),(1680,1044931881915957381),(1681,1108004270019068111),(1683,9076779987745552089246),(1684,972894631594926228),(1685,136905708183705),(1686,954848886466486293),(1688,108504818881517118028062745),(1690,999917878962151559),(1691,16712007895),(1692,136904768684247),(1693,1139541011276013700),(1694,1139528917520589001),(1695,9076798001593970188423),(1696,9335025395928627650713),(1697,1139528917520195737),(1698,8560262141533687939208),(1699,16980345043),(1700,70126220906298579530875015),(1701,138003609223383),(1702,1062977069368484009),(1703,70126147096801536703266948),(1704,206716307021865),(1705,990910679572709523),(1709,16711876777),(1710,972888031169290375),(1711,16711983287),(1713,16712122569),(1716,117110270763161),(1717,136905708314840),(1719,586853704731496090487578239174),(1722,124807321968794),(1723,4990062091780815668180820811907206),(1724,896324638145159302),(1725,16980476131),(1726,89464348029142593159110664),(1728,6678523061944231714917),(1729,1040437628137422984),(1731,106115154436265),(1733,7969961814378463568007),(1734,136904768659609),(1735,16980566245),(1738,262472608284849956897687650308),(1740,89464347903039054343864345),(1741,9076770979996205637767),(1742,124825428261900238379884582),(1743,972894630453682329),(1745,11363649245956354228265),(1746,12544240880419607224340),(1747,262463237744594295481530785796),(1748,107598235323386772274356229),(1750,99135754491495030840434713),(1752,20737630312),(1753,972894627769155717),(1754,119989023840511190087385094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c25080b31aed 0x1b8c33d868f0d2e 0xed419283990ca6 0x2ce33284bb03da) (w 0x9f613a83510b55 0x26d430384bf00ca 0x1b8c104867300d6 0x226436889e903a6)) (q (w 0xb84183853d043e 0x190c2aa86c90166 0x24dc13581ed0976 0x2d422a88e10196) (w 0x1c6a035c589056a 0x1aa05ac62f098a 0x124a035ccd50e02 0x16ac1a485551842))) (q (q (w 0x1f546ce88150462 0x12fc03284370f9e 0xeac0dc81f51132 0x28b41fc86010562) (w 0x162449b87b90046 0xad43db82b0856b 0xeb41ac42b591fe 0x238444c826f05fe)) (q (w 0x25ac1d581f103ea 0x23fc15a89f1028a 0x9bc205893684df 0xad44f888ff0a0e) (w 0x2efa137c8ff0f72 0x11a413187a91066 0x1ebc11c83b506f6 0xad62c483f90c02)))) (q (q (q (w 0x194104860704f9 0x22644f481d3097e 0x2cc1708307043e 0x155436482b513e2) (w 0x25ac22a864311c2 0x1bdc51684bb126e 0x9bc2c4802303da 0x22640aa82528167)) (q (w 0x17ec4b5839716be 0x24dc13589f114ba 0x115447080f10b12 0x1edc4b54155917e) (w 0x55406589f10f26 0x2cc299848913d2 0x1ac283870104de 0x85419a406b99aa))) (q (q (w 0x32e50f85d68167 0x11b4192869b0165 0x127a059c3031506 0x87c115415583da) (w 0x18c4da42539736 0x35a4158426b9132 0xe82137c8ff0f72 0x254213ec2970532)) (q (w 0x9be035870104de 0xac60f6811b17dd 0xc54668889704a5 0x2ee4129c0b31656) (w 0x9bc66a82b1117e 0x1ae035870112a2 0x228a004c0090179 0x2f427e426f8276))))) (q (q (q (q (w 0x239a158c6e119da 0x51447d42b5828a 0xd6665c86e286a3 0x1b9c3d243ed8d1e) (w 0xdfc23482090dc6 0x102e3478351056a 0x7d440b85911105 0x19cc17583b91052)) (q (w 0x8240e086e30c8a 0x2594465892112b6 0xdec20588eb12c6 0x2f042838b3107da) (w 0x15546a086bf14fa 0x34ac34786930562 0x11a2158c5291752 0x7b460b43ed8f12))) (q (q (w 0x1afc3478d8f0562 0x3392158c5291a56 0x20ac3b9872b003a 0x17ec104814905d6) (w 0xdfc00ec2390616 0x1b8c3228351056a 0x229a0a4c6a50d1e 0x1aa40a488eb026a)) (q (w 0x4ec0a2889e8293 0x239c09a88a2856b 0xdfe3458af686a3 0x131c33d865b1799) (w 0x15bc2ba86c1117a 0x124c32986e90dc6 0xc1c1fc83b106f6 0xeac6b181f7115e)))) (q (q (q (w 0x22dc45385af0bf6 0x3392205c5071662 0x1d145488a0b06fe 0xfe403381530e8e) (w 0x73c6b188f106ff 0x12c609a88c301e2 0x102c258813511f1 0xd460a482b506a2)) (q (w 0x23ea053c0a7114d 0x278a205cba5026a 0x102c05344b1974a 0x229a1a8c2b506a2) (w 0xe3c5b2440b871e 0x1b94329869b0816 0xad41a885790dd2 0x52615887cb0292))) (q (q (w 0x1dfc60180590e2d 0x51c39e82a5070a 0x7457d82710282 0xb3435e85fb0f12) (w 0x82419f85a10472 0x227445b872f00b3 0x9bc09d83a31176 0x1c4c0a9426f88aa)) (q (w 0x17d403184bf07f2 0x1ae443f89291266 0x1aa41ff89e7174a 0x248445180f1039e) (w 0x1a6c1ac42b5918e 0xd461cb86b9069a 0x220a1acc8a70d52 0xc943a38b5f03fa)))))) (q (q (q (q (q (w 0x1b8c322865305f2 0x1a3c35488cb01e2 0xdfc4ad440b8bf6 0x279c1a881cf01e2) (w 0xdfc1a888ca86ff 0x1c4a1a8c2b50816 0x17d425f81fd07f2 0x1ae44488bad135a)) (q (w 0x3c435483ff13ce 0xd641a888db12c6 0x30ea1a8c26f056a 0xafc60143598d52) (w 0x156c13883f5061a 0x1dd43ea881b19ca 0x1d1c3a5874f1522 0x19c0a98b55061b))) (q (q (w 0x259c4ad85890c0e 0x73c078812f0b42 0x206c1fa437f8412 0x16243a5874f0faa) (w 0x266c4f689af02a6 0xffc5d28bad1126 0x3c40e7812f06fe 0x2372053c0a70746)) (q (w 0x29c258437f974a 0xd441ac89e706fe 0x52422a826f056a 0xea2053c7cb0562) (w 0x514474814983da 0x1ac2948a7d1276 0x12fc3d98cb484df 0x250c49385fb1102)))) (q (q (q (w 0x2ea436c839707fe 0x23a409d893b174a 0x162413788a5026a 0x1f2c053891f1296) (w 0x2f2c00e40a780d6 0xac6382897a84df 0x368a15ac70512f9 0x1de43958469074e)) (q (w 0x45450b43518616 0x1c1402c88cd0af2 0x19bc00e86350c8a 0xd66035852914fa) (w 0xd64158861f0e11 0x1ac2948bc1056a 0x1b321acc0a71692 0xd64053837f8e0a))) (q (q (w 0x23b409a88a8874f 0x18ec37243f58e0a 0x30145bf8b6c8817 0x18dc1ce840a8963) (w 0x2814107439d8af2 0x1d1c38e840b9522 0x5d409781530e52 0x17ec4668b4b01e2)) (q (w 0x8d411d896f12fe 0x8c41ce80670962 0x22a44b980670962 0x1aa44f383f50e0a) (w 0x1a5c5f3417580d6 0x187c35b84f70ba2 0x5d41588a730c96 0xe9c33786a91692))))) (q (q (q (q (w 0x5d6053835900d6 0x3c411ac5df02a5 0x4bc186439d86e2 0x824078815316aa) (w 0x2c2186c0670c0e 0x15e431b8251052e 0x25cc001830d119a 0x16244bf896f1152)) (q (w 0x184c1a182b10e0a 0x1aa44f38175056a 0x141c1ac83a70cde 0x2cf40538b4900d6) (w 0x1b143714003814e 0xc0c24c8c50814f 0x2b743478d5b0a52 0x7bc03188828163))) (q (q (w 0x3c43a2873902a6 0x256c46585f91b3a 0xebc2c480b10276 0x2b7434781fb1752) (w 0xc0c1dc81b90462 0x258c09d88b68163 0xc0c1d780a70162 0x1a3c6ad85290c5a)) (q (w 0x13dc2e840a795ba 0x22e2058c64b197a 0x186c0538bc90276 0x356c34880b10a52) (w 0x24ea053c62d15ba 0x356c29480a714c6 0x14a46ad40a7875e 0x29c1bf866e82eb)))) (q (q (q (w 0x1ac0018175075e 0xa2c36783ea8007 0x149452240a797be 0x1aec2e58ae28517) (w 0x19c406781f68563 0x1b8c23680ef0ca6 0xcdc19e869b0056 0x1ae429e84f90762)) (q (w 0x127c57189891766 0xae1588917157a 0x187c5cc86910161 0x2c60b582b10056) (w 0x33e001806b0e0a 0x20140b5c4f9066d 0x18b46ad8add0d2a 0xe03580cf0006))) (q (q (w 0x24bc4eb878d13b1 0x2142035c94913be 0x1a6432285030796 0xb4407286e50dd2) (w 0x24bc3598857140a 0x33e001855713ae 0xeac1d48b4312c1 0x1a3c34d834e856b)) (q (w 0xec424986530dc6 0x2db413a823105c2 0x217c3b9820900ca 0x16b4356849c861b) (w 0x24bc322875b00d6 0x1ae4ef89490aae 0xd3433d837b013d 0x1a6c36086d10a7a))))))) (q (q (q (q (q (q (w 0x131403586e30d1e 0x16542ab830d1356 0x28ec39b81f5111e 0x24bc4eb89df056a) (w 0x21a442b8a051292 0x277c2ab86b310aa 0xffc3a7868080d7 0x1acc47b885f0bde)) (q (w 0x1ac45a80f1026a 0x23644ee82b50372 0x33c2bc856f0aea 0x25244ef892f0aae) (w 0x347c198406b8006 0x19466489d8813f 0x19e444784b30c16 0x22d432d81f50cf6))) (q (q (w 0x18242ca81350df2 0x40c1cb85ee819f 0x21a43eb80cf11ee 0x1acc1bd885510ba) (w 0x182436083b10772 0x24bc2ee8be7043e 0x33e32585b713be 0x1aa15ac4ab0cf5)) (q (w 0x2bea035c003019e 0xc361bd80cf99fa 0x1ac001815113bd 0xd0e11c8c0480d7) (w 0x46c0aa8b430b71 0x4d447b41558642 0x55445a85ef04a6 0x277c035870312f2)))) (q (q (q (w 0x333c2f741558006 0x22d40658223053a 0x29cc34b869b165e 0x192c5f3821f0176) (w 0xc4ef815502a2 0x361c39b406b80d6 0x55631b86f711ee 0x4ec4b08493154d)) (q (w 0x55445a8637052e 0x24c04189aa82ab 0x94e4eb85f50c06 0xd6655d8b7b1809) (w 0x1ff422b84d913fd 0x241409f88350e3e 0xf3c028834f0462 0xfe4219843707aa))) (q (q (w 0x10a2028c3590f9e 0x12cc33d865b1742 0x2d44d5859500a2 0x2764347869b0d82) (w 0x25844c085a30dc6 0x276c4c98507028a 0xdec37b88f7091e 0xee40fa888f1506)) (q (w 0x277412989d70606 0x14618185750ade 0x23dc09d8cd112c1 0xc0c02888b5026a) (w 0x277c03581550006 0x131422540518006 0x277c0288150816b 0x15d44ee40518006))))) (q (q (q (q (w 0xbbc053813f8ade 0x146035800300a2 0xfe44ff86ef1451 0x5040b7406b8bf2) (w 0xd0c02c8837028e 0x18dc1798cce82ab 0x25840aa86f082df 0x24bc015894902de)) (q (w 0x275c4ed89930dae 0x18b4402402b8746 0x21d43da802b02ab 0x14435886d70e1e) (w 0x682015c3a30006 0xac4d541838306 0x20dc1a1402b8006 0x2f044a489d906a2))) (q (q (w 0x24bc0288529122e 0x275c36d82538006 0xac0aa800312f2 0xae00189ab00a2) (w 0x1ac072868b19c9 0x1cac5058abb0a06 0x2eec41588210796 0x1a6437486450eb6)) (q (w 0xc2d783f90dca 0x184c1be406b80ce 0x1aa44a4806b13b2 0x24bc4d58d01116a) (w 0x275c0158961075e 0x6ca035c00300a2 0x1aa40358c2117fa 0xc028802b12c2)))) (q (q (q (w 0x252417189d88057 0x5d448b8bc1125e 0x21dc43a89930a52 0x1c52035c9d70db6) (w 0x54c11d87470816 0x2764078812f0962 0x6e445a80671292 0x340449780b1174a)) (q (w 0x1ac4b083af0756 0x1b5c4bc870f10ea 0x275c4c980510d62 0x5d4129406b8006) (w 0x2c600186db00a2 0x4be0e682090739 0x252453e831502d5 0x24bc45a8067025e))) (q (q (w 0x2c44b083af1a02 0x23644eb805100d6 0x26ac01580030af2 0x2ea402887cb0006) (w 0x17e4378402b80a2 0x1ae01580510006 0xc03587cb13ad 0x17d44f7406b80a2)) (q (w 0xc015806b1356 0x19ac33d400380a2 0x26fc13789448057 0x1aa43528ae312ba) (w 0x24ac4e289bd0d1e 0x23ca028c0030046 0x4ec45881450292 0x1f72035c0030046)))))) (q (q (q (q (q (w 0x136426d865d0286 0x27fc21483cf07aa 0x28145058abb0bca 0x251421b87d10f9e) (w 0x222c56784bf00ca 0x12ec0fa815711e6 0x25746788a7d0756 0x2e944df806b07f2)) (q (w 0x27044c585070b12 0x1444958607138a 0x269c4de89bb0e02 0x26ec0b680230006) (w 0x23ca028c0030046 0x1afc29786f7028a 0xebc4ae862d0a0e 0x26ec38089c500a2))) (q (q (w 0x26ec0b680030046 0x26fa028c0230006 0x1a0c37c406b974a 0x271406380508163) (w 0x8c00189bb0e02 0xc38089ba80a3 0x13144e1412f8046 0x235433f8a950abe)) (q (w 0x7402c82e10c8a 0x24ac02889c10d7a 0x16600180230746 0x22c20a1cae30d71) (w 0x1644df890f0276 0x50c4a2831312ba 0x26f409789c5176a 0xc01180510846)))) (q (q (q (w 0x164244805080b3 0xc01189bb02da 0x26ec38089c480b3 0x2572097c0230006) (w 0x33bc2c988b10276 0x8c0288507025e 0x22e2001c0590006 0x20a028c8dd039e)) (q (w 0xf7c4ee40598c2a 0x4be17a829c8107 0x50e1f1852709f9 0xcaa0aac5271a31) (w 0x3ec107416b8e52 0x18a41f1844681f7 0x83e16b8ad0839b 0x8ee241847f0ba1))) (q (q (w 0x2c00783c90ba1 0x241c252801107d6 0xc0c6a686791096 0xe442d842538c96) (w 0x4646a742d78b86 0x1134021844285c7 0x1314264800a85df 0xcae1c88b6085eb)) (q (w 0x21ea0d9cc070365 0x2a8a1a8c1d503ba 0x181c1e88aeb0d16 0x1fc6d943598412) (w 0xdfe5d3803c86fb 0x33d444a81f311bd 0x20a43eb8aa9012a 0x17d44e083d11982))))) (q (q (q (q (w 0xeac5a689e51362 0x25fc5cc8d630d72 0x22ec35789db0e0a 0xe9e64c86b2873b) (w 0x2dda01ec39d0079 0xdfc01e439d8cca 0x13ba01ec967139e 0xd9c29e437f95be)) (q (w 0x8cc11b43678762 0xd7e0b3835e846f 0xb8e28282e309f9 0x21621efc6f31375) (w 0x26e21fac0ff19f6 0x72c1d3440b8006 0x9d222bc0610897 0x8240338b6d057e))) (q (q (w 0x11b61e88790857f 0x339224cc4a90cf5 0x191457f449f9282 0x292450286e909e2) (w 0x13663578512897b 0x136e66680231385 0x150a27bc68f1789 0x15242ce44fb8006)) (q (w 0x2e2299c50f0a26 0xe7a0d7c1af095a 0xd3c169831b0b0e 0xdc5f4439f8692) (w 0x5ea2adcb2302a6 0x6c1df417b8da2 0x54c27a84ef006e 0x139c18e80e28abf)))) (q (q (q (w 0xf141e3850c81c7 0x257c011895c8b0f 0x164e0ab8ace8b23 0x14f22cac6fd1375) (w 0xc624459b8636 0x18b455645a394fa 0x170e03d892c8b63 0x250c48f82951b59)) (q (w 0x36922e5c945164e 0x34422ebc3590d0e 0x192c09c45dd8c3e 0x174c61985128273) (w 0x177e28e84df0d5e 0x2744318c3f70865 0x3b60768db48c77 0x175a321c7011341))) (q (q (w 0x18e43ce45d781f2 0x32aa31cc30b0f2e 0xd4a337c6870aaa 0x14021a9c6af072e) (w 0xf741dc46718a36 0x46428046738766 0x34a42e685008d03 0xfd61bb83f48b9b)) (q (w 0x29245028a4709d9 0xe7620a839c8d5b 0xa5c15982b903f1 0xace30f8ac683f3) (w 0x1132366c5971a2d 0xbc33842f585ea 0xa72338c4df0066 0x94a18dc38f0636)))))))) (q (q (q (q (q (q (q (w 0x36c453642538c46 0x12a4255850e8db3 0x1b9e0338ce88db7 0xe9a378c51d02c1) (w 0x16bc64446f780ce 0x43e271810e8e13 0x1a02387c9890a79 0x15c427f43e587ca)) (q (w 0x179411c8ac28d03 0x18e2389c5fb0b5e 0xc2c6d1871307aa 0x1c5624480c68e27) (w 0x15fa38cc6551619 0x2a38fc45908c6 0x254a057c0af0812 0x1cd64a3872f8006))) (q (q (w 0x62239bc0671429 0x2bc28941898ae6 0x137c69e8c530b2e 0x250c47787348eb7) (w 0x31626580c48e6b 0x1e36397882d128d 0x1e3448f80671629 0x31c59347938e6a)) (q (w 0x108c4a9879319ea 0xa4427481cf0e6a 0x4923c9c8c9029a 0x2a244a247af800e) (w 0x1cbc4a386a70f26 0x1e4c5b888a48f27 0x1e4e39789470d4e 0x8c42df8b3704e5)))) (q (q (q (w 0x167c32285ad05c2 0x184c33b85e70cfa 0x18dc2bd81888f63 0x172a0c4c6650cce) (w 0xfcc3e887b10966 0x19142aa8bbb0e46 0x179c2d68d7b051e 0x25144a58295164e)) (q (w 0xc8c30980c70312 0x229403387930846 0x1cbc4a38953174e 0x6263c6891f0e6a) (w 0x2f667680bd0bed 0x146c26f857909fa 0xc8e38a8952852b 0x13f456385c90bed))) (q (q (w 0xc8c28d84df0af2 0x1e4c397894712a6 0x7cc2d44323967a 0x2c5c2c788e88af7) (w 0x1b442aa853d0b56 0x11b432286e30dd2 0x1f443ea8a05102a 0x22040ec84bf0652)) (q (w 0x18043c9893d0af6 0x1e3448f8189129a 0x2c9c29188a512a6 0x146c4a287350846) (w 0xc8c4a5872f128e 0x34c42f141898e0a 0x1aea191c5af0c02 0x1cbc4a386a70312))))) (q (q (q (q (w 0x1a9c6b541899292 0x17261fe84348b53 0x172e33b82f30cd5 0x29122cdc59b0761) (w 0x1bf40c445e78a3e 0x172c33f418992a2 0x17de0f483a88b97 0x1a8a0c4c1891291)) (q (w 0x37e06f85110a96 0xa4a1cec6ab0739 0x145a38ac3eb0c9a 0x15438b472f8d5e) (w 0x1474286405580ba 0x30ba39ac6ab09be 0x116422e478d80fe 0x1334317830488bb))) (q (q (w 0x16ee18385ba860b 0xe723c9c3cd16a1 0xe4203439d8c16 0x343201cc4330872) (w 0xc741a744078836 0x10340e647b18d5e 0x1aac28841cd80ee 0x62635881888f67)) (q (w 0x6260c482a912a1 0x154a154c00d0f5d 0x2c122a9c4fd1af2 0x1cac07f87af95be) (w 0x1ed64088a491036 0x235a3dbcc2509fd 0x1c5a3dcc8b301e2 0xeea3e1c12b0262)))) (q (q (q (w 0x11de27884ef08ee 0x124a3e2c6fd1169 0x8c45947c7965a 0x8c49647c99162) (w 0xfac2e847d39256 0x271401189d287d7 0x13f42b882a88fb7 0x11823f4c4e10a02)) (q (w 0xdf208cc1090232 0x3c4605437d8a4e 0xa4c0ff81388ff3 0xb640d741398c96) (w 0x7fe3548c28835f 0x2fea0bdc39302f5 0xc2c1ed47fb8c06 0x1b9e30086e687b7))) (q (q (w 0x23a356c3d10d59 0x3e44a9408f837a 0x5e419547ff9182 0x17f42f541798da6) (w 0x136440c4045808a 0x9b2195c3c5078e 0x51408144d998fa 0xddc50d46d3829a)) (q (w 0x202e32587ba900f 0x18e400d801715d5 0x8e41668aef04e2 0x5e10485af0616) (w 0x11231cc10d1aa5 0x129405385750ade 0x17d43258d4d0cf2 0x11656a83030442)))))) (q (q (q (q (q (w 0x1f741df80550b91 0x15626a84d70c76 0x35f2053cb1312d9 0x98c4ff48158c0e) (w 0x134c11c860107f2 0x339407a83da9033 0x20cc3ba87a51522 0x2e944f9481d8f52)) (q (w 0x1fd43448b5a905b 0x3e410485d706b2 0x29245028baa8baf 0xde61bc8a9a9063) (w 0x2daa41ac1d91135 0x16e02d83d9169e 0x278441cc70113f9 0x29e2fa80a7107b))) (q (q (w 0x17ec4f986a519e5 0x2302352c83d1272 0x20fe09d89b706d2 0x20fa422c4711135) (w 0x27ac65389f30c02 0x29c49c883d0d4a 0x9c400d8476814f 0x1e7c3ba8aa90282)) (q (w 0x8e454d832d0f3a 0x11de269830b028e 0x2842352c83f1079 0xc2c4fc8469070a) (w 0x268c10382090406 0x1e4c2c189fe907f 0x1e943d58a490ffa 0x5040ef86a5107e)))) (q (q (q (w 0x27840a389a313f2 0x254c49c820709a6 0x303c0f2815a83bf 0x230407288e3009a) (w 0x1eb41968b0504e2 0x1ea45488a490eea 0x8e419f80a70f4a 0x27844a9830b1272)) (q (w 0x78a2c1c1df09a6 0x27e41d4898506de 0x1dd45c4827086df 0x7941b78aef0f3a) (w 0x3fc08088e30e3a 0x36720f2c9a301ca 0xdbe1e983cd0f7a 0x9c423b801b07b5))) (q (q (w 0x1e7455d877506de 0x79454d832d0f2e 0x11a409d8c0f1182 0x29c4d189f90b06) (w 0x51c49c8239067e 0x134c4f089530616 0x20f20efc14103be 0x77c0f2c9f3174a)) (q (w 0x15542b180f683bf 0xdbe1028c4481ef 0xdbc0f183b71309 0xdbe1bd89f905c2) (w 0x289420f852b136d 0x8140f1898501ee 0xdbc139826d009a 0x8e405389e113f2))))) (q (q (q (q (w 0x20f409d88c11272 0x7944f585af03be 0x2d4a07bc8210ede 0x3020f1c0e50226) (w 0xcdc0b0831900fe 0x20644db852b0183 0x504607871d01ee 0x36a441e833f1346)) (q (w 0x16bc05389391042 0x27ac3f581e303ca 0x27840ef813b1182 0x18ac48d40f789a6) (w 0x45c083880900ea 0x14ac060852b09d2 0x367458889b707e6 0x4ec46080f71416))) (q (q (w 0x8e40a381df107a 0x30605381e51272 0x20f409d833b1181 0x11c463340c18182) (w 0x7b40ad804d086e 0x1fac0f18b6f130a 0x26dc1fc8d9d0f9e 0x27842698c0f0182)) (q (w 0x79411c833f014e 0x77c09d88c11272 0x20b2053c9e10b12 0x26dc4718563083e) (w 0x24e44f083690ec2 0x25b43548b9913d6 0x3064c2883d014e 0x30435d8a931625)))) (q (q (q (w 0x25b435484e90a0e 0x29e5b7883d014e 0x2612060c83d075e 0x10ac2d540f794d2) (w 0x2924505881116c6 0x2d8a0a3c5890fd6 0x13b4213842f0fee 0x51e2c484d3028e)) (q (w 0x2784053870501ed 0x3040f68c0e81ef 0x23044fc8069130a 0x2d62034c0f7014e) (w 0x51c2b188e303e2 0x1a467789e1136e 0x2304053883d01ee 0x2614422890080d3))) (q (q (w 0x1a40ea81c103a6 0x344c4c2406993c2 0x238c05388c116de 0x4ec4b6406980d2) (w 0x1a603480c1014f 0x29b2060c70113c1 0x20e207bcaef0ec6 0x284a0a3c9e1122e)) (q (w 0x74e18a8117020e 0x10020efc6ad0fe5 0x13d427784d509ae 0x7962908d5c83c7) (w 0x27540608ba713f9 0x3060a389c700d2 0x27220a3c53d0771 0x16dc2eb894700f6))))))) (q (q (q (q (q (q (w 0x9ce12682d684db 0x2b6a097c301025d 0xb5e34e8d4f004e 0x1c3a180c05d0871) (w 0x2eca19dc303043e 0x1ab4408436f94e6 0xcf44e585ab0402 0x312406384bf0c02)) (q (w 0x245c4d489cd02ae 0x274c1b48ba50562 0x24b41b785550e02 0x7b459881b9029a) (w 0xee40fa888d1392 0x28c46ad43a98676 0x1c044e943b795ba 0x27241dc83a9076e))) (q (q (w 0x1dcc26c43a98676 0x33aa119c2330ef2 0x2f9c03d43b781fe 0x2722200c3a91166) (w 0x36040c4441f8e02 0x9b613689b8884f 0x10ae0018707138d 0x10be5f784f90fbd)) (q (w 0x26a221bc563138d 0x1bf403444778006 0x28ac26cc02309ab 0x13b63588a33153e) (w 0x29f2295c5930755 0x1e24469458389da 0xee41bd81f115f6 0x8e435e82e10762)))) (q (q (q (w 0x1bf44d545899252 0xac4352c9b70b27 0x26bc2c481890e1f 0x187c4d6862d1782) (w 0x13b42c1895b0d7e 0x1ec49444ed86d2 0x141c3538add1732 0x160e45789ab0a5e)) (q (w 0x1a922c4c6fd136d 0x1c3a217c583085e 0x10be21786bf0c5a 0x271a352cb431391) (w 0x1bf4387c9d500d2 0xee2352c6a50ec7 0xc94352476f8676 0x1a963b78bb10766))) (q (q (w 0x1a943c9c6fd12c1 0x147c292876f0e1e 0x6241d5842f14be 0x184601442f89da) (w 0x23d4099895e80c3 0xe441c986a58e72 0x147c1dc853d0766 0xc387439394be)) (q (w 0x27ca3d5c9b90dfa 0xd5403047bd8dfa 0x9c431a82a50e7a 0x1af4166881d002e) (w 0xc2c10485fb003a 0x207423440618472 0x2b1c06342a58616 0x16121aac0031352))))) (q (q (q (q (w 0xf5c34186f905fa 0x2c8c27a84ef06f6 0x199c31b8555076a 0x16342d546358cb6) (w 0x234c0e785630ab6 0x17ac33e81770966 0x22240628635198e 0x205c09981fd11e2)) (q (w 0x1e7c434874d1552 0x18467289af0f2e 0x269c07c8355135a 0x26c44c383a3158e) (w 0xc4d489290616 0x256c37e89b714d2 0x3161c9842f0756 0x187c4d780611359))) (q (q (w 0xf043cf46138c26 0xc1c07c8ce51112 0xd5406289a7135a 0xc4d48613158e) (w 0x1bf44db8a691252 0xe4c1d5895b0616 0x1d8a062c42f0746 0x297a1c9c51f0f92)) (q (w 0xf0645786b1145e 0x13a41c98a5f115d 0x13b406288af0782 0x22bc51a8a5e818b) (w 0xc4c4b043938d62 0x4ec4e443c1818a 0x10ba31ac8cf085f 0xe4c1e086350a3e)))) (q (q (q (w 0x3144d584ed018a 0x96e16a825a818b 0x256c353813b1351 0xe4e31683af0d72) (w 0xd543a3876b1359 0x222430980f103fa 0x7a40f788d31356 0x26dc18589290746)) (q (w 0xd5606283930b26 0xd561aa813311e1 0x20ec2aa864906c1 0xa7c38b83d70c6e) (w 0xe3c02d8379072a 0x824184868b069a 0x124c1a4405b81f2 0x192453f829f0462))) (q (q (w 0x1c5c175883b18e6 0x1e841eb8775104e 0x16c59d8aeb0f3a 0x82407c812b0262) (w 0x2d3423b405b8b5e 0x7f43cc8b3a853f 0xffc0ff88890612 0x269c07c805b11e2)) (q (w 0x17d44d78209053e 0x1ae45d289ab135a 0xd544ad86a91abe 0xe4c4948593136e) (w 0x16e06281b9130e 0x272c1978ba51399 0x3e401185910fa6 0xa7e18988ef09d2)))))) (q (q (q (q (q (w 0x23bc14f8ba90815 0xa7c6c78d62853f 0xb0e161892c853f 0x1ce40fe81ef1105) (w 0x4ec3df87f50e9e 0x3142f787ab01f2 0xd5637e89c88627 0x16c14f870f0626)) (q (w 0xb0a14fc05b11de 0x2c4c02d829f11de 0x16c5d4805b0c56 0x1bf42f789c8853f) (w 0xc4e09d87928587 0xd8633f84790cf1 0xb0e2f383af0585 0x1c03b822f0b61))) (q (q (w 0xc843628653127e 0xebc30d83030c56 0xd84220820e8727 0xe4a107c3030cfe) (w 0x1c3c30d820f0c96 0x179c145862b0586 0x16e02d829f148a 0x28d445987c909a9)) (q (w 0x2ea452f88b10a3e 0x16c14fc8af0d62 0xc4c14f405b89da 0x2ea4387862b1626) (w 0x162214fc0030a0e 0x13b414f89ab0006 0x29e45a68582853f 0x1d8a161c6b11352)))) (q (q (q (w 0xc4e35c868f0802 0x19aa1c9c0b30ec5 0x15f4182846305b6 0x2a0c19b819903ee) (w 0x1bf438788050ca2 0xc4c496820f0726 0x297c35c89c90d2a 0xb0c31588ef1752)) (q (w 0x16c0c48ba5053e 0x1dea02dc0c509da 0xb2c32f823d06ae 0x103422140c58712) (w 0xa7e0838d14841f 0xd32161c5190eb5 0x103c01442cb8b36 0x3c417c40298c2a))) (q (q (w 0xc1607c8b1e85f3 0xe5429e86550055 0xae22c83910926 0x182c325821f0cfd) (w 0xd5e38089aa8627 0x60a1c9c49b06dd 0x15441b285030012 0x2302004c1a10d32)) (q (w 0x159c46a41838182 0x1c045ae41a18ac2 0x1c6430a802a86cb 0x1184335402b8992) (w 0x1b1c222861500e2 0x7dc50984cd0cf6 0x338c6b48a8109f2 0x2b8c11586530056))))) (q (q (q (q (w 0x333c66881991156 0xe4c44b84890762 0x2cac567876f0676 0x62418a83650936) (w 0x1c04d407186ae 0x107a1e0c22d0727 0x19ec33584ab18a6 0xaec1c9809d099a)) (q (w 0xac1ca86150782 0x1a3c1c8853d0926 0x174c0fb409d8d36 0x1314266859d199a) (w 0xe5c1d5809d0cfe 0xe4429e802b0912 0x15e400186e30d9e 0x27624986530dd2))) (q (q (w 0x1c00580590135 0xeac0cd82bb045a 0x1a6c367809d19c6 0xe5424486e30d1e) (w 0x1ba41c8853d0056 0x107a015c4930ca6 0xc84015409b8006 0x21aa015c35700e2)) (q (w 0x9cc126843b1af6 0xac317871b06c2 0xd5c249853d0ca6 0xb2a015c3950722) (w 0x2722015c02b0d5e 0xac04d409d8006 0x9ce35782c28057 0xada161caf909e9)))) (q (q (q (w 0x1bf44c242b78a96 0xd8601189c886af 0x12f21c9c6ff12f1 0x54c4d287470aaa) (w 0x25d42eb89728783 0x175c46d440192f6 0x175c4f5440b91a6 0x1ee03d8188881b)) (q (w 0xd661ac868706f1 0x22a21bcc40b1139 0x8241ac44018802 0x167a1acc3d10c0e) (w 0x2baa205c665082a 0x13f2217c30b0412 0x26ea220c4df0a36 0x1ab43e8436186c2))) (q (q (w 0x2adc0c444458652 0x11e6270868088ef 0x24aa19bc3370311 0x167a24dc92907a2) (w 0x4ec53540418082 0x135600583c6897b 0x272a281c5c31391 0x3c26a426d84da)) (q (w 0x2dac3cc84dc89ab 0x1a22a8c0f500ba 0x13fa2b3c023172e 0x154e367856f0aa6) (w 0x231c50a84711689 0x9022bec05b0bee 0x20443b685ab085a 0x292402e871d1576))))))))) (q (q (q (q (q (q (q (q (w 0x285409581310fd6 0x7142fc8563133a 0x2d1459f80948263 0x231c1d581f310fe) (w 0x7142c789210262 0x24942be88e70266 0x16c5d289330bf2 0x2fb40c4413181f2)) (q (w 0x331432282010262 0x26743f8882708da 0x108c495849b0ac6 0x2e9449985f90b5e) (w 0x24b2120c8a300b6 0x10b649c8003169a 0x2ecc04a855519a5 0x4c42bd818910fe))) (q (q (w 0x2e9c4518241118e 0x10b449587d30936 0x2e9449985b70bf2 0x24e4497805b0846) (w 0x129415080c6812b 0x192c10f867f0cf2 0x254498861f197a 0x1bf402d84231272)) (q (w 0x2ef437c4095925e 0x9062048c5a8263 0x1a2434385bd1675 0x215c524885f0e56) (w 0x3e42af42a181f2 0x149c1f182e2885b 0x486090818885c7 0x2d2224dc1670f01)))) (q (q (q (w 0x169449b892f012a 0x44e0898188812b 0x622252c6d50311 0x2ce40c443198632) (w 0x101630884048abf 0x62210ac2150311 0xcd40c4457d982a 0xce619c8188866b)) (q (w 0x6222c1ca010311 0xcf40c4411b8236 0x4961908124867b 0x62208ec11d0311) (w 0x41c0c4410b8216 0x45e08b8188820f 0x622091c1230311 0xc540c4421b8436))) (q (q (w 0xcce1998188862b 0x62218bc3170311 0x88c0c4421d843a 0x89e11381888447) (w 0x8b2114c3210451 0xc84117422d8642 0x16265678188845f 0x6222c8cb2b0311)) (q (w 0x2f8c0c4459395e6 0x16965f881888b37 0x6222d8cbf50311 0x2fcc0c445bd97b6) (w 0x174e62081888b87 0x6222f3cb010311 0x30b40c4461198c2 0x145628a81888c27))))) (q (q (q (q (w 0x62230dcca90311 0x340c0c4462b95c6 0x195659681888c6b 0x622340cd070311) (w 0xc846a746c5996e 0x1b563ec81888d8f 0x6222f6c5ed0311 0x9dc0c4471994c2)) (q (w 0x1c6e55e818884ef 0x4a239cc78f0311 0x69c0c441298642 0x117e22f8188834f) (w 0x622148c3210521 0x208c0c4435b86b6 0x1d8e5ec81888eb7 0x22a3b5c7950311))) (q (q (w 0xf9c0c4408b8642 0x2ce059818887cf 0x622158c2b10311 0x1fbc0c440cb8196) (w 0x177619085dc8edb 0x622087c10f0311 0xc843ff477b8f8e 0x1e3e19087e88f03)) (q (w 0x622154c3210551 0xc8416b40c18182 0x74e0e9818885af 0x6220c1c1830311) (w 0xea40c4476f8ede 0xcee19d81888753 0x6221b7c36f0311 0x14ac0c4429f853e)))) (q (q (q (w 0x140e28181888a57 0x622171c32105c5 0x2b1426e4189880a 0x107c4e9432187b2) (w 0x1ae03589c487b3 0x369a202c0630ff1 0x1a1c2f044dd8e7a 0x1e56100880a8bc3)) (q (w 0x13722f0c5e109dd 0x81c1018afb070a 0x13763e589ca8407 0x1ee44038ce513aa) (w 0x4cc47a85f711ae 0x1b9a3ccc30b029a 0x1e7450787750406 0x273c11c87990f2e))) (q (q (w 0x1e665d289cd131e 0x1d3420284711119 0x8ba3a6c9a90f3e 0xa0469081f917ce) (w 0x283c2358afa8f3b 0x7bc44684050e8a 0x27543ce82310772 0xc2c5d2874d100e)) (q (w 0x24b431683030d1e 0x12f446b89a90f32 0x7bc2fb8a6a83df 0x27320f7c05b0846) (w 0x5fa235c06b0046 0x142c38e417f8a8e 0x120443244bd846e 0x33fc396450b8a8a)))))) (q (q (q (q (q (w 0xd143448c3c8e5b 0x217c42a87791576 0x1a6c4fd83388e9b 0x2f9c244880b090a) (w 0x17544f0448594e6 0x18da2eac9791356 0x137c3578d23027e 0xe9c20a80448f3b)) (q (w 0x16640e580630e5e 0x236409f888f01e2 0x22d422a863716be 0x137c4d5879d0a3a) (w 0x26ec4b0861104e6 0x27844e4897911ee 0x1e7600189e084e7 0x8c034427384e6))) (q (q (w 0xbc414c831a8047 0x18242328065111e 0x258449786af0056 0x1a601189c911ee) (w 0x1abc18d82f70761 0x8c03489c912c2 0xb144bc827313c2 0xe0c1c683890582)) (q (w 0xce2034c37b057a 0x8e43a642738d2a 0xbc63838022858b 0xbc4497841d13b1) (w 0x17f430485070846 0x277a178c7690002 0xe3a178c2f109f6 0x268418e86af1762)))) (q (q (q (w 0xa4c0ab884c85ef 0xf2c4f480e30432 0x194c27a8ce102fe 0x27f44088a491842) (w 0x3fc37e85630b56 0x7c444c88e1097e 0x163c17b81b903ea 0xc741c7829913be)) (q (w 0x69435789a109ce 0xe1c1b5849a82ff 0x28c38b80c905ca 0x1a2c34184d707a6) (w 0x292458284f503c6 0x206c408880f0e76 0x3fc25f858f0b56 0x24dc051c0650ac6))) (q (q (w 0x22640dc8035133e 0x277c0f888e103ea 0xae437189fc8193 0xc6c1cf827f0dfa) (w 0x361c125873f0d36 0x1abc4ef80c9121a 0x5fc1d5800d034a 0x89432b87ba8193)) (q (w 0x13d467083cb13d2 0x16ac4fe88111492 0x3fc0dc858f0dfa 0x12fc0f888e10ac6) (w 0x5fe4ef81f51132 0x28c2d583fd15c9 0x24dc30080650b1e 0x14b418d89f11b0e))))) (q (q (q (q (w 0x238425f856302fe 0x7d40f889df1132 0x267c06483ab0372 0x29241bf40a38d5e) (w 0x28c4e940c99522 0x28e4fa82f112d6 0xf8432686210ba1 0xbc15c822882ff)) (q (w 0x1a4c4ac85d10a02 0xbd210cc6b70d22 0x9cc35d42258c42 0x9cc34985cc84e7) (w 0x9fe38289c884e7 0x209c0da429392ee 0x235c0f887de85cb 0xa4a178c5550ac6))) (q (q (w 0x17e40ef42f594d2 0xa244e582f10402 0x31c25f8c4902b2 0x356c0ba83030c5a) (w 0x1bf44ea8cef00b6 0x7d40f6888d1662 0x53414982f50372 0x27244e98ba5139a)) (q (w 0x11a43c484dc82eb 0x24b45d289cd0752 0x235c0efc9d302ea 0xbc64e4897103e2) (w 0xbd644681f512e1 0xbd2178c38b05e1 0x189441487d70652 0x17d44e583d10b12)))) (q (q (q (w 0x2e646248a9f02ae 0x27340a68a7d0d72 0x5d449689c9174a 0x274c178895f0d52) (w 0x14ac53e42f193aa 0x272437e82f085eb 0x23d40f6829285e3 0x7c1ed429385e2)) (q (w 0x7e1858ce50bca 0x19ca178ca4919c1 0xdec0ef42f7862e 0x27541d583b312be) (w 0x25dc14989c90dfa 0xc5c0a341df84fe 0x1e8c1d941478afa 0xb84183888d00ca))) (q (q (w 0x51c56982390c02 0x273402d876112be 0xa4c0ba892d174a 0x235c4e9827f12ee) (w 0x5d620f814783be 0x257c496879907b1 0x77c02d83d883bf 0xf645cc850283bf)) (q (w 0x4540aa429383be 0x232c1bb896c82ab 0x1e34293886286ff 0x1884171438391ca) (w 0x120426284d485c7 0x23942708383070f 0x128426a42e385c6 0x18a452984490906))))))) (q (q (q (q (q (q (w 0x138434e852707c6 0xb8c1c188e50f1a 0xb8c1c3863485c7 0xb8e47284e10706) (w 0xf121c1c60f1a91 0x1d6226844300ea 0xf2422480850bb9 0x169447283c51342)) (q (w 0x149c17183e507c6 0x33bc10c43878c42 0x188429382e30b4a 0x3c2b78b1b07c6) (w 0x13140a18481070e 0xb8c1f2862100ea 0x8661f188e50a4e 0x1204007856f06c9))) (q (q (w 0x188403a84c50286 0xb8c10c88e507ca 0x22a10cc3e30a4e 0xf24224857f010a) (w 0x120410c83c508ce 0x50c1f2862100ea 0x149c17185a502aa 0xfaa03ac3e311ca)) (q (w 0x22e2bf827b0c96 0x22d41bb81cb0469 0x1c044f088d9111e 0x2b6c1458b1b0402) (w 0x1334026862100ea 0x5564f385428287 0x277c4f0805b0725 0x1a441b2842302aa)))) (q (q (q (w 0x39401280870286 0x22c270856f1a32 0x110c24084cd098a 0x188403a83e30892) (w 0x34f43c3808a810f 0x50e488862107c6 0x1c040aac09d16b9 0x9416b8d188433)) (q (w 0x2d72012c3e30102 0x9ee38082190286 0x50c3108ac71635 0x9ec58d414384f6) (w 0x50c13d89d30006 0x12a455f871e84f7 0x2e9437a84210876 0xf8c043814304f6))) (q (q (w 0x5fc2bf40878c42 0x1e3c68c87770d3a 0x1d41f180870552 0x138c2798124810f) (w 0x21c27e85050d3a 0x21e310807507c6 0x5fc03b8d45001d 0x1a7427086c7078e)) (q (w 0xf8c27e811f0c72 0x73208fc0870c42 0x135436383c7098a 0x50e31083e309c6) (w 0x5fe00784c5041d 0x2ea41dc870d1341 0x210c22185d10cea 0x4340cc83c50792))))) (q (q (q (q (w 0x5fc2bc81431a32 0x21c08f85770ae2 0x892086c3e30c42 0x47c2b8810d004a) (w 0x9631083e3010e 0x13540bf83e708c1 0x299c68c84790d3a 0x9408786210242)) (q (w 0x22c27e408787c6 0x188422d8461078e 0x21c1f18025021e 0x5fc26482ee8117) (w 0xf9c34e8514821b 0xf8c086808a823f 0x22e3108025023e 0x1e1c090c3651635))) (q (q (w 0x1a4435b808b07c6 0x2e8c22441438c42 0x13ec4e9417f8822 0xe0a107c9df039b) (w 0x115a020c4130082 0x2364447892f01ae 0x83c020818b0e02 0x8743368ba902fe)) (q (w 0x13340a18adb0ba2 0x13f4072854505de 0x13843c384671a32 0x43c043811f0116) (w 0x188403a83e3004a 0x9428c8218804b 0x21e41a88c08083 0x83a045c64b06c9)))) (q (q (q (w 0x9402085190a4a 0x10600189d2804b 0x11c0f683250361 0x14442898d230b3a) (w 0x35e37f8022808f 0xc8201dc03b15f5 0x12443fd411f8202 0x88c3dd41438872)) (q (w 0x1eb20bfc3250cae 0xa842df418b8406 0x3946d241b187a2 0x86618c8336841f) (w 0x1e0a112c21b0679 0x9ee19f85a1097a 0xf442f3866f0b79 0x1f6a145ca051492))) (q (q (w 0x15a402a409b8136 0x54c4ce8da500ba 0x1d3c55d87d71552 0x17e441588211052) (w 0x15607983d10b5e 0xf442fc82e50fe1 0x2a7c52c42d799c2 0x22fa171c507136a)) (q (w 0x22d46af82e58e02 0xc8625182b485df 0xf4450285e50515 0x16ac64d86f88707) (w 0x1b041c1881110da 0x2b742aa86e3012a 0x17d429e8c210ca6 0x22e40e388af0d72)))))) (q (q (q (q (q (w 0x336445f8ba511de 0x163c45887c90d5e 0x168a0e3c8b7116a 0x71c45a82e509d2) (w 0x124c1c8837b05de 0x23020e3c397113e 0x11b20e3c1c70f8a 0x4dc38842e58bf2)) (q (w 0x1d244ae42ef825a 0x68421b88e28707 0x19c5c886e6870f 0x1c6427c86e48723) (w 0x2b74149439f8d1e 0x1b941d8868f0926 0x308435881471166 0x9fc4bb863705e6))) (q (q (w 0x317c03382348753 0x7bc19b43d9812a 0x257c34a852f09f2 0x22cc1d78add1ab6) (w 0x16c21186b1028e 0x7be1d4827f12ee 0xdd407d8b8d16e5 0x2a445028775055e)) (q (w 0x1d1c3a589cb07b2 0x1ee40ef81531abe 0x22cc033898f139e 0x25430086b1028e) (w 0x235c02d8ba5139a 0xe7c2c4829281f7 0x3ec158852f09f2 0x16c21188d7039e)))) (q (q (q (w 0x22cc4e4827f12ee 0x7bc1d486b1028e 0x15e4063826c81f7 0xea40f7809501f6) (w 0x9fc4bb805b0846 0x3ee35881471166 0x16c201fc03f0869 0x31a20efc11b0d8a)) (q (w 0x46c0b080430e32 0x5d4021c1df0a3a 0x7be37d89de83bf 0x45c0b0426d974e) (w 0xa4e144809484ff 0x171a13fc59b04fd 0x215c50285e714de 0x275c2ab83d11aa2))) (q (q (w 0x1a6c1008227012a 0x45c19b833d044a 0x290c29189df06ca 0x77c0ba89bb04fe) (w 0x8660838218844b 0x352a112c2251086 0x89e5398be718aa 0x89c4eb828b192d)) (q (w 0x1b92113c5fd082e 0x143c27b845d140e 0x106c11389d884ff 0x277c4d589bb04fe) (w 0x89c208827e844f 0x2abc5d3826d0182 0x1aca113c1ed0746 0x892136c5fd058a))))) (q (q (q (q (w 0x89e0ef8175044e 0x1a044eb83d10e11 0x8041bd826d012a 0x1fb462a85168563) (w 0xd9419b87630d42 0x1c640f683a3155e 0x19411c8ca0858b 0xfcc162439f812a)) (q (w 0xac619e89bb0562 0x145c05c869d0831 0x106c02581af05b2 0x2540328ca0835f) (w 0x6bc162c231049e 0x223c0f682b113b2 0xcf4100871903ea 0x275a0d7cba713be))) (q (q (w 0x180c4ec80950312 0x16e20c4c5fd0c12 0x2e9c4ef8189035e 0x5d4290822503be) (w 0x89c0ac81571486 0xac65418094835f 0x6d450288571aa2 0xcf410085fd07a2)) (q (w 0x275c10e839e85b3 0x17f419e820105b2 0x25840fa888f13b2 0xb665d389df0c22) (w 0x2e21cfc69f066d 0x12c20c85f305ba 0xcf4100839f058a 0x6240fa888f03da)))) (q (q (q (w 0x6bc16c86ab0836 0x1484521815702b2 0x26ec5d389df044e 0x2e60ba822503be) (w 0x2520acc2010669 0x15a41de41af8606 0x78c6d284f104e2 0xcdc19a80e50402)) (q (w 0x292442f877313b6 0x2362113c6b310ae 0xc2434582270afa 0x217c3bc834501b6) (w 0x8e413686b307ee 0x26ac01a8a69012a 0x2e9c4ef837b03ca 0x9d41708ad281b7))) (q (q (w 0x1dac0ad8201009a 0x13410942278226 0x6cc060421382b6 0x13442778b9d0aaa) (w 0x88c14e83630d46 0xccc41889d70b66 0x1aac100821301ca 0x89c46c88571492)) (q (w 0x26ac359885f0ee6 0x6ce5d389df03ca 0xc62e1860b0061 0xd141df82610285) (w 0x179c345820b0ad2 0x275c1e88da51062 0x6cc19e80e50062 0x29243eb822711b2)))))))) (q (q (q (q (q (q (w 0x215c42e87790ee6 0x276c01a86b310be 0x62406d89d906f6 0x2e9c4ef81e51356) (w 0x360a018c9bb0766 0xc404a8073049e 0x6241d980db13b2 0x2e9c4ef81e51356)) (q (w 0x87404a40319376 0xc416983b881b7 0x2e4c1dc40318766 0xc543bd890d0b22) (w 0xecc003803112c2 0x5d40ef82250172 0x74c0ab827e8063 0xc205cc6af0b12))) (q (q (w 0x2a143f241438e02 0x18bc556845f0436 0x62614f8521010a 0x1a3c34c86cf1a4d) (w 0x1dbc3b186e502ae 0x1cfc14441578166 0x6ce2f6821d0c46 0xa1c4f882490ed9)) (q (w 0x33842fa85f901ca 0x16ac4088a490516 0x23fc44c858f097e 0x1cfc2aa81b903ea) (w 0x55c3b780b313d2 0x3040d989b50432 0x271437e83030312 0xc40ba8277174e)))) (q (q (q (w 0x179c3f940b38286 0x55e30384bf07a2 0x5820c4c68d1879 0xb8c2c3811700fe) (w 0x18ac0ab89b5153e 0x6e410c80950b6e 0x7d444c8555138a 0x2cc1b787ed18aa)) (q (w 0x1dbc0f688ff0b1e 0x304021833b15a6 0x50c0ba80310dfa 0xe842408bf680ff) (w 0x27a432580bb19c6 0xdbc0f680b900fe 0x1dbc56980430762 0x5d437e80c10676))) (q (q (w 0xc60a180b30062 0x10e30383d10889 0x1fe51e882508ed 0xc60ba8ba70061) (w 0x91a036c1f500d9 0xbdc19b40b385da 0x50e37e81ee8173 0x30205cc0b90679)) (q (w 0x50e01881430006 0x30437e86d312c1 0x2e40a182f50006 0x6f444740b98062) (w 0x55e43e88f711b2 0x8c21184ed15d1 0x10ac4dd41b38062 0x13b408d803114e2))))) (q (q (q (q (w 0x6ca0dec4230172 0xc40de80230df6 0x6f600180308367 0x6f40e9c6fd0181) (w 0x2e408d89bb037b 0x8c0d08a3683bf 0x282c34289fe8343 0x68446c85670fd6)) (q (w 0x2e408d811301ca 0x13b41fc81df09a6 0x87455641138062 0x17d41108ad500e6) (w 0xc44da87e30002 0x176c05c8107022e 0x608981df0366 0x40de828513bd))) (q (q (w 0x601881df0226 0x74a039c0730129 0x1ac4283811b08d6 0x44ec80310172) (w 0x252000c143174a 0x1d8446c40318c5a 0x275a05cc6fd12c2 0x1bbc21489611abe)) (q (w 0x2aec4ec84d313fe 0x13b42b387eb1416 0x2e400080ff174a 0x17dc46c40b98dfa) (w 0xfd40a284d911ee 0x405c830b09a6 0x44e10480428173 0x2e40a1cba7028d)))) (q (q (q (w 0x2aec1ed40b98d62 0xcbc16688210202 0x8c0a141018c4a 0x303a05cc6b10172) (w 0x51c3878d010292 0x51a0a1c6b1174e 0x50c3588ba70006 0x2e605c85950287)) (q (w 0x1dcc1198c0304f5 0x50402f806506da 0xd0c2588713106e 0x8e42fc830b07f2) (w 0x17e00e86470412 0x50c5d286fd13b1 0x4540b280a880cb 0x34ac349852903e2))) (q (q (w 0x45605c8d8d0c3e 0x275a0a0c6fd0285 0x50400089610e26 0x14a46ad809514fa) (w 0x51c1fc8d8d0c3e 0x19435880b9169a 0x237c02f414189da 0x5041bb837f11b6)) (q (w 0x363404a81470c3e 0x29f46ad8115169a 0x1b5c35880010746 0x108c05c85290286) (w 0x25b202fc06509da 0x1964b087071096 0xeb431f864f0cf5 0x1941a48493072a)))))) (q (q (q (q (q (w 0x1b944fe406582c6 0xfbc03289df0dfa 0x3154267854b09fa 0x348c22e8a850b3a) (w 0x17c2888d9b18d2 0x2894306832b00da 0x15bc455810c80cb 0x2ca05cc6370c5e)) (q (w 0x2e40008297045e 0x1abc3b4896a8167 0xcac203805f00ca 0x17c57440658c1a) (w 0x436425859c8173 0x289425380b913fa 0x12b408640b980be 0x1bf44fe8a250096))) (q (q (w 0xfba08ac05f13be 0x20a20a0c4fd17be 0x1c720a1c4bf19b6 0x16fc2e08021027a) (w 0x17e42d787290286 0x5163ab87f28287 0x514047c143011d 0x5a43ee4143897e)) (q (w 0x4f43af87170356 0x197c0508c01106e 0x170401083cf0286 0x17e42d7838b0b7e) (w 0x300432f808e8043 0x51401088211576 0x95c12989e90bf2 0x534450864515ae)))) (q (q (q (w 0x23fc4f889f5067e 0x26d425f86fd13fa 0x1554118805f0002 0x43424781410dc6) (w 0x117437e89fd022a 0x1942c080b909ee 0x58407281b9006a 0x28942038d9f11c2)) (q (w 0x17c44c816313be 0x121c0a0402180da 0x27f436484fd0dc2 0x846a58d350dfa) (w 0x1b82010c05f13be 0x846a583651a76 0x1a3c023403589fa 0x30844258bdf02fa))) (q (q (w 0x183422e836507de 0x13f40108d9f144a 0xc341b34047806a 0x1a3c34a804b0462) (w 0x348c20b84ad008a 0x101c22e8c550afe 0x28942a2817d0002 0x84023860d1b3e)) (q (w 0x15bc007404580ca 0xd41b280478aea 0x8601080451a6a 0xd9413780b30129) (w 0x403a89d913ae 0x183454284f70e02 0x2cc0b0403582c2 0x277c37e89fd00ea))))) (q (q (q (w 0xfb404a404580be 0x23fc4f4838b008a 0x1d401a88e113e2 0x42038d9f0042) (w 0x860328a2500be 0xd60a6838b0205 0x19fc37186d10a79 0x12e3448ce4808b)) (q (w 0x1e3424e8a8d13b9 0x1b630a869d0a92 0x1d62cc859713b9 0x137c69e8553015d) (w 0xbfc15d408f8822 0x308424982ca8143 0x23dc0e188b48167 0x75400940b995c2))) (q (w 0xd2c45a40139086 0x69c46c410d84aa 0x236208ac1bf0392 0x1dac1a8888f03a2) (w 0x45c0ad8079004e 0x1bfc06040798372 0x11786c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,2072663),(2,1805979735667294212),(4,341682879392931493082508766518321676976268),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,5756041750219114160161),(11,31435871794156094114668585),(14,3984960646211910934569),(15,7261984144513478249273217291558953),(16,4381532852988701921359624315920516),(17,8322211925),(18,15369674953),(20,8523368657784785150085),(21,1139516820878729288),(24,16712015912),(26,7121168376110976065591),(28,6653437518339196800118881595760708),(29,1396149973036736519),(30,7181353014),(31,99135754459967082723344391),(32,139104865665144),(33,250093207781356225952919879697),(34,1139540463667773633),(35,1139532216055480455),(36,1035941177416278183),(37,11363649267396830896148),(40,8486204919017993150497),(42,59318949502366034511406226078980874265),(44,127007486189744),(45,16711688264),(47,16711688345),(48,31133566385640206856691737),(50,4381532852988701921359624315895862),(52,558512880690389039),(53,116556286443604),(54,40878446659191153928630122991563456608),(56,869295341517209652),(57,84121834545192),(58,1004420928095117408),(60,689123864873435169),(61,8412152194057900466201),(63,127243279892121197828669492),(65,8043739796121182576736),(67,9297843639466133823521),(68,15089819494550180372486),(69,15906676857),(71,76472749417889753648931015),(73,1035953266741813344),(74,1376296),(77,139104865665236),(78,16980295776),(79,1607818055877165076),(80,1062955626542694540),(81,5030515472806618623608389731000351),(83,1135007169977704473),(84,68916741670855888258367620),(85,127008023158985),(87,981902929958609095),(88,1720435537103970366),(89,1139545960420483255),(90,8560262141533687955592),(92,86871619674145),(93,16980418747),(94,5132014196880676782290638485364893),(96,138548733771828),(97,108202919607636518030991401),(98,1052357243690878499665100554287),(99,1139547610292060360),(100,15384998935372755279892),(101,584376917884796161216939851828),(102,6383334645262242160775),(103,4464580474287509905446),(104,7674633752569565028492),(105,1607802660835196936),(106,4219219100147671792618166002262152),(107,5839167553),(109,125905154768936),(110,6247705145133938837241673724141572),(111,609134811717862121814629720211),(113,968374535534575763),(115,869283245211238428),(117,13208945173718607781929),(118,14647097636781151133702),(119,139104999653550),(123,6247244621162348395399592877989894),(125,139104932773974),(128,31133566480225694770438185),(129,869283245211238424),(131,84122639949876),(133,86321663205428),(134,85772108046369),(135,972894630654926900),(136,9150292209824074612856),(137,250093207781356225953725227025),(138,6752197417458301411359),(139,7896161310787773145140),(140,959380530352267398),(141,117108257234996),(142,86321663090740),(143,12545173134338767101957),(144,2064632),(145,117107988668468),(146,5756068780064155664437),(148,954848892909838389),(151,12483698833),(152,63473111507745439605254032235312922668),(156,9335092958719869878472),(159,1139532216055480416),(163,117658012811350),(164,12953313433),(165,25994340335143130677428228),(167,307041168638452088749129302044),(168,12885893216),(170,14362288224),(171,86871888756769),(172,11945803813),(174,103064911087296948547690516),(181,1000348642941646050462498267156),(182,116561118240852),(183,139102986444983),(185,9150287688079015387221),(186,14362550358),(187,1139531116677685405),(188,986394433817075869),(189,9334921798841399500947),(191,76473007582222696930598964),(193,138546787024920),(196,93997819861729392307134505),(197,51513832081292395226898473336812388377),(200,58336611337101117405700117),(203,4482952329251437458081546318782599),(206,136904097587413),(211,100615851286580),(214,983009019136208714960300400665),(215,12953460776),(216,7647349866529485447856457723060249),(218,13134550211474074664996),(227,869299743725125656),(230,136353804124257),(240,14610375307411482837058),(241,841831266642862133021270769670),(245,972864940955279495),(252,127558785278117),(253,139104999874717),(254,10330613552982870097937),(255,1121502422369714335),(257,6287809440369651736244738735775769),(263,12544457061998015430729),(264,106115624288416),(266,95119098552372),(271,139103590424753),(273,125905692565556),(276,774711505958502453),(278,1026913085091250229),(279,1026915284114505781),(281,130870057143776410199203876),(282,18135842811238431282331656),(283,2150098843603716459575852614696964),(285,1044961022799651021),(288,972895730905194655),(289,869283249305419806),(296,1139537714083192999),(301,1035932929870848134),(303,1108007568553951303),(305,103669226418631032005124134),(307,8523368657784785150088),(309,9150485859658302169097),(313,616568799330636213230876393524),(318,105015575683230),(327,16980402396),(328,702645110458195989),(329,1044931881580167208),(330,76473745596112929493155997),(334,12483674284),(336,13909299949570896601113),(338,31133566376633007601950745),(340,702645114753835061),(341,37480722203628425615786021),(342,8412584547317232926736),(343,250085952787434856848778534932),(344,12953567272),(345,136904567349461),(346,1062972121566273712),(347,138555311251642),(351,732891939054826197901163962393),(353,1481734860644581396),(355,86441664302022468498087962),(357,135252883783863),(359,125732343802867218601263118),(360,1032518465439133596883513319444),(363,31133566511757490439618580),(370,13134568225872584286281),(371,1044962122311065775),(372,257522661737839316826474324009),(373,13134568225872583925796),(375,1751936542622031876),(376,15385039471619370197012),(380,1032474637598514404287347662873),(381,16980345051),(382,1787965339640995844),(384,99135754491495030840303621),(386,13909259409475521249305),(391,31133566480221296723927081),(392,8412399899736201928725),(393,1139537714687377601),(394,12282388532),(395,12550823988),(396,12013690932),(397,1107991623487570092),(400,129757339050160),(401,255046176163273530137538510873),(402,106115691282591),(403,1866130252360779871084523250941964),(404,99135754568056224505733137),(407,31133566480215799031472148),(410,11946721332),(411,11946590260),(412,97867541938228),(413,139101174374452),(414,11007066164),(416,105015642783903),(420,12752183462),(425,7932969247040450379935),(426,14362320982),(427,138551350796352),(428,3726625148993387438100),(429,5608481308422950846488),(430,1270082716897075218),(431,1032478867289171909012273487901),(432,139102583947360),(434,2064505),(436,16711753881),(444,564561109961182881686277660700),(446,117111478493317),(449,9298113876332685008950),(451,1135023664799686749),(455,1107991623487602860),(456,255037713018322819097787834388),(457,12885925984),(462,127008962699471),(466,1040449725517078681),(467,4464580457792821952520),(469,12953510048),(475,11363577188362450542621),(477,30225949719762040749342724),(479,32039670540121858879045636),(480,5131707151780557174380119403429896),(481,108311694327940),(482,109411205955716),(483,116008275722372),(484,124804368744580),(494,105015844151461),(495,16913170516),(503,1026932878649892996),(504,1026937276964839556),(509,1139531664957104285),(511,106115154305169),(512,564564738362135384879714967593),(513,1117012568382709880),(514,10330505473189151449105),(515,1040450275608510599),(517,1044962121573064870),(518,623990693146725068796143673369),(527,14362288214),(531,6567585885176053145652),(534,56497869158019043824780075128464867353),(535,257522057164172480027539349524),(544,1121517267924459716),(549,36573843096727998553006088),(554,1139527816666407069),(557,112709740839044),(558,14966956190),(560,113809252466820),(563,120406322233476),(564,11437445230550093045801),(568,12953313425),(574,16643981377),(578,9335083942172886859828),(580,139103590490305),(581,139103590645933),(585,106115691372716),(587,106115154444460),(588,1062963875161890992),(590,1108012517094449353),(591,2190757759251544510709586683265044),(594,136901949841460),(599,959350843269759072),(600,255046176679795866753950859272),(605,106115154305177),(608,106115154313361),(609,564566552341255224669725327508),(620,6510272597),(621,9335034403677772824780),(629,9150287705672744869909),(637,136347495702615),(644,42041297754332823351920070234126581768),(645,9150589484786903531640),(647,122060287959238),(662,127006546518188),(664,702645111196655637),(665,9076770979995937456286),(667,9335097446924454977681),(668,9335160514364219031750),(669,12986944727088527310875),(670,12953534641),(672,1040450275608510665),(673,138555109081185),(679,986407079945396372),(680,30528070408622418444886021),(685,56497869158021764166160151371535556628),(687,12282011700),(694,106115355615377),(701,12953297041),(705,135252682399796),(706,14610298741271156064322),(708,12282134580),(709,9335169504518492586084),(712,12282265652),(713,100616321007668),(719,1071984270166769830),(720,1491011),(723,16980287693),(724,136904567357655),(730,15436906723),(732,81370303348788),(733,106115624050833),(740,99135754595077822269685767),(741,8707908164362255843521),(745,9335025395928627650612),(746,558501335818371136),(747,3726625148993387438105),(750,75264081897717704300724277),(751,69521167687169556727668870),(752,7261944470583309496451026114625556),(754,13134545706772720951337),(755,126034354072506568653963316),(757,981897982156275784),(759,100062001291289),(760,13208364209366676987945),(763,12953313437),(777,968380035038961716),(780,4575283464424686755886),(781,1139531663010857012),(787,999917878961954982),(792,99135754595081671299113028),(793,9150634525732254580777),(795,16980345006),(797,886464203882927368394676707396),(798,136904567349449),(800,574473094970082798742581878982),(801,1116972980930379873),(804,1639378441399271468),(810,125906363719732),(812,1135037413527748780),(817,1648378493358686254),(821,131407076245678),(824,1121514519010779269),(850,117659959279641),(854,126034354072506568654004260),(858,9187523501482879549592),(862,3800484172986658979881),(865,7121159337571411795993),(868,9335169515514951745656),(870,1108005919353659551),(874,968391031362986036),(876,4464580470439084851220),(877,131406136795343),(878,1139536614974365892),(879,1121517267924459668),(883,89464311009554755215458329),(885,76473708648580486564225144),(888,968391028141883528),(889,138552692973652),(891,36573843294895179055702036),(903,138552828133500),(904,1751936540138848260),(906,8523427206229543993549),(907,1787965337157812228),(909,139102516387892),(910,1823994134176776196),(912,2150158270771006118234128973406212),(913,126034501659974905484714052),(914,16980222149),(915,3514653),(916,14905446626656480772125),(917,3547445),(918,5030582340612753309935096401281144),(919,999917328870719671),(922,8523395679382884892825),(923,29319587400947447055491097),(924,959376132037197876),(926,1396146124611772457),(928,684599925623136277),(929,138553766740065),(935,3547417),(939,3416349),(941,10537295924),(942,3547421),(943,3547423),(946,11363649245956488470569),(951,139101174235188),(953,3547433),(954,3481897),(956,3547447),(957,1031430430359216180),(958,11363433064927097757716),(959,1783483730447679532),(960,9297843628468399939605),(962,11363649242107862032389),(963,1139531116745236676),(964,93997782959210404992327709),(965,14942340130748496445506),(966,950370032562618505),(968,13134568226422474448964),(969,12214837302),(970,139103590449189),(973,3449141),(974,8322285655),(979,3449143),(982,11363577185613537116185),(983,841892317581220102634742194196),(984,118209782268051),(985,1040453574210543826),(986,13023838211936069525533),(987,66498779337617298539855896),(990,138553900974177),(992,16980336797),(993,1787965338030383108),(1002,3481929),(1003,3514697),(1005,1139547059529613432),(1006,14610298737421724516418),(1007,139102986444960),(1008,1026900988382969956),(1014,121510263644316),(1020,10330415388002196004872),(1024,954843394345042004),(1025,864771401797632064),(1028,1134987379439861884),(1029,139103590449316),(1030,963850593599782998),(1034,89464237222577361335427080),(1039,684627416702812184),(1043,3481957),(1049,3481959),(1057,80273342496864),(1061,1139531116745236680),(1064,107598382910851808959569961),(1074,1117012568181407864),(1076,3383679),(1091,129757943029936),(1104,548888),(1122,1031445275377049801),(1143,16711868617),(1153,1040449724912705683),(1156,972895731307823287),(1161,544994935452770340),(1162,972895730301067430),(1164,31133566403654604560826376),(1195,123314344747336099095494722),(1204,1040453574210543748),(1222,11363937490076401287193),(1230,102762421323924269040902169),(1232,1116972980930379896),(1234,27808430103891370167140360),(1262,119860593524832),(1267,136905708183753),(1279,12618036868861838114889),(1282,3416421),(1284,11363577188362450542617),(1287,3383607),(1288,3456759802112509794809503356636015011421011972),(1289,9076694401208206639236),(1290,3579051193653321211912),(1291,9335115471769868869780),(1296,139104798736604),(1308,2531613),(1310,3449173),(1313,977365238222078024),(1316,3416405),(1320,1139538264443338948),(1322,1866192158128120523177374324523020),(1324,999917878962102407),(1337,16980418780),(1338,16980476083),(1339,16711876823),(1342,16711876791),(1343,89464348029142593159110694),(1349,9335025395928627650708),(1351,16912220225),(1352,3416373),(1354,16980222109),(1355,2793781),(1359,977365239832690760),(1362,7969961829224622252167),(1364,3514709),(1365,9297843613625530097688),(1367,725165861937872960),(1369,16980344941),(1373,3383655),(1379,136904768676053),(1385,106114684526745),(1387,12953444519),(1388,2531625),(1390,16712122537),(1395,900803498021822473),(1396,16644022392),(1399,1387141674270367780),(1400,869295345208909977),(1405,1396149973036736550),(1409,1396151622304178214),(1410,12544222866021097578525),(1411,105563317608472),(1413,107598124629397786098835497),(1417,16712007863),(1420,12544240884268099321929),(1421,16913465464),(1422,1531274456545517588),(1423,13909259409475521249300),(1425,12544240884268098854917),(1433,1139538264443338916),(1434,2924873),(1443,1572989),(1446,16711868629),(1450,257506036793989633953746812936),(1452,138551351017569),(1455,106115624067217),(1465,89464237222577360865640473),(1470,1121531562716471449),(1478,2150190453584401461496005454520324),(1479,130857454641328),(1481,1026918033095172228),(1484,16712122597),(1490,2040039),(1491,16711868569),(1512,118757994471557),(1519,139105000005852),(1523,16980590821),(1524,6896281739058667973788143892611076),(1537,32038895664264827462058000),(1540,6494006103054195196039),(1549,968371786755506323),(1550,74356907723996135383269511),(1552,16980345005),(1554,977398225181523992),(1563,609136020532996765652469997702),(1567,108202698242201285109817351),(1569,9150589481488032718968),(1572,1121515609998917656),(1578,122610379243678),(1579,990910129817329812),(1581,972895730905170079),(1585,37480722203628425615786028),(1586,9335169515514481582200),(1588,1108004270019092678),(1592,8523395679932775022793),(1600,1040453574143418569),(1601,1612345848116297735),(1603,10330559509787811454981),(1608,16980418653),(1615,1513259508011958288),(1622,1783493629475127345),(1623,8781695141208057897161),(1624,990910129817288852),(1626,99135754491495030974652441),(1633,12953567377),(1635,1040449725315408017),(1639,106115154444463),(1640,106115154444447),(1642,16644571233),(1643,74961370777932934717628536),(1646,74357719596934553157623974),(1647,31133566480230643780583444),(1648,12544240884268099248148),(1649,1139540462325563548),(1650,11363649242107862130708),(1651,1116979577059991577),(1654,990910679573217413),(1658,12544222866020157857817),(1659,1062977070777794597),(1660,972895729294057607),(1664,136903493345433),(1671,23958855784),(1681,1108004270019068111),(1686,954848886466486293),(1690,999917878962151559),(1691,16712007895),(1692,136904768684247),(1694,1139528917520589001),(1695,9076798001593970188423),(1697,1139528917520195737),(1699,16980345043),(1711,16711983287),(1719,586853704731496090487578239174),(1722,124807321968794),(1733,7969961814378463568007),(1738,262472608284849956897687650308),(1740,89464347903039054343864345),(1753,972894627769155717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c291870313bd 0x46c083801303d6 0x23640e8888f0b12 0x1c1403c88f7034e) (w 0x76c4474013822a 0x77445a407990f2 0xf74604410783ae 0x42c04b88430b22)) (q (w 0xd3c1a0839b023a 0x277c35484a50b12 0x2e4c2c84115862a 0x195404b80cd1812) (w 0xd3c1a0811d06b6 0x22fc35484a50b12 0x6e418a811503b6 0x1e405c8703030a))) (q (q (w 0x4c0868013020e 0x167462a82fa8027 0x2e63118a50812f 0x2032066c7031005) (w 0x1c0442141158006 0x21945a68114822f 0x116c2338461022e 0x45c4d041159012)) (q (w 0x119c08a84db11de 0x506404846108b6 0x17aa0a1c62f0129 0x119c22d84610282) (w 0x2e605c85dc8283 0x175c0a2cadd0129 0x2e43f08ba7103e 0x50408b88650d4e)))) (q (q (q (w 0x136c40083c30792 0x116c4048467022a 0x1ec42140b988c2 0x2e9c40f88010046) (w 0x136c3538add012a 0x118422d8467022a 0x3ea08bc8090172 0xc7c0bd41418006)) (q (w 0x58638084fa82b7 0x142a0b2c5210481 0x41c03c417b8946 0x41e0c8800080f3) (w 0xafa0bec4590e29 0x7cc26041918c0e 0x37e07080de8343 0x68a00bc5fb002d))) (q (q (w 0x85c04a40098012 0x68e10a809481c3 0x2520d3c2ed0129 0x185c04a41ab8c46) (w 0x6f630e80948367 0x252042c0850129 0x1bc04a407d80fa 0x1de03b809480df)) (q (w 0x2520dfc2450129 0x93404a41c38492 0x20604080948393 0x2520e8c2790129) (w 0xa0404a41d38496 0x75e143809483ab 0x96204ac2830129 0x97411541db84ba))))) (q (q (q (q (w 0x77e12e822883bb 0x190a0f2c25d0459 0x144a08bc843022e 0x45f385350d1e) (w 0x119c26d83c7078a 0x1b7422d811508c2 0xf0c32585d10c3e 0x33405c88090792)) (q (w 0x192c2e8861f1342 0x45c40483c90786 0x148404284488173 0x45634385c0819b) (w 0x2e642186fd0171 0x51208bc0310d7d 0x1ec405c41eb8d4e 0x3cc22541ef804e))) (q (q (w 0x2fa421883ba81e7 0x1d4c0b884530a76 0x1606c8037000a 0xa342d584b70121) (w 0x11ec1df80050b0a 0x1e7c5548cf5160a 0x1c4438b8a090e62 0x1d1c0a980370296)) (q (w 0x36407c87b50192 0x64c51c8a08800b 0x54c01b80050296 0x36407c80c90e8e) (w 0xc9c3458a54800b 0x5600c801b002a 0x1d6451e879b0f5d 0x54c00a8005031e)))) (q (q (q (w 0x1607c80c90e8e 0xb242ad858d0df1 0x1e6c39e8afb01ba 0x1d645078869147a) (w 0x561c480f90eaa 0x2544f881bd1369 0x6bc118823d133a 0x1e9c39e8afb1422)) (q (w 0xe241ba836b147a 0xdc44c1871d0e52 0x198437c40198402 0x33d423d842d0b0a) (w 0x2540d989f08037 0x2bec0d78231047a 0x6c3fa87790e7a 0x134100801910de))) (q (q (w 0xe2438b80f902a6 0xdc44c1871d0e52 0x21a4554801a8033 0xcb201bc7970f3e) (w 0x1ca41c480370032 0x6607c87170e3a 0x1de452488730035 0x18c4d7401b8f4a)) (q (w 0x273423888ef1126 0x645d2897d11f6 0xdc400d8afb047a 0x1c0418583770046) (w 0xdac1ba877f0712 0x1be200cc0f902a6 0x1de44348afb0592 0x14fc21687f50fd6)))))) (q (q (q (q (q (w 0x6340b8845308a2 0x1d4407c80150032 0xdac1ba877f0712 0x24405f85aa802b) (w 0x16aa00cc7330b0a 0x63400c84750dda 0x1fd4524875d1022 0x54341835d09de)) (q (w 0x1d441ba80f902a6 0xb242c286f8802b 0x2bec50883d70d06 0x21a41968cf5160a) (w 0x1d145488a49141e 0x1d9c1c480150e8e 0xc2c17e82ef0efe 0xdac07c812d026e))) (q (q (w 0x23bc4b9401586ea 0x2c8a00cc05b12ee 0x6e1858785152e 0x4cc0e780150009) (w 0x281408a84ee800b 0x1a1c24f40159492 0x8240ae84ef0d16 0x22e402f897c806f)) (q (w 0xe8c66a4091974a 0x15c01f8270817f 0x1cb201fc7d10ee2 0x15e428c8a8b154a) (w 0x41405c40d989be 0x7c40af8bd11b16 0x456039802081bb 0x13fc0328cf9095d)))) (q (q (q (w 0x1abc691813f19da 0x2e2032c4df12c2 0xa3c2f4414b8212 0x57630a840f0d56) (w 0x5760ae866d0dd1 0x69401484c50a65 0xa620786ab0a42 0xa41d2806d12d1)) (q (w 0x1484355840f1206 0x1841c082a48053 0x5c6026829280db 0x43e36a810f1085) (w 0x36ca0c6c4c513b9 0x30dc63441a580fa 0x19ec0758142837b 0x153c04140eb8cfe))) (q (q (w 0x102439c83191836 0x29642878843021e 0x343c3c840838daa 0x1b3c1e586e10c8a) (w 0x43e2318787027e 0x137c0038cf90041 0x34d40238a208043 0x1672023c4df0a22)) (q (w 0x192c10f80470642 0x1c26f8114808f 0x6260c48468822b 0x2be4ee80af0169) (w 0x1aec08d82730d7d 0x46e5098908816b 0x48e09186710b25 0x76a0dec4df0379))))) (q (q (q (q (w 0xc743d8834d05aa 0x278468083608417 0x8560188b7c8427 0x26ec011805f0725) (w 0x2d208bc1170a52 0x25e406b89bb0a52 0x30a05ac36900be 0x1a1c41989ff0dde)) (q (w 0x2c0c0c482630f52 0xfe430082390702 0x84a061cba513b2 0x26ac06189610dfe) (w 0xda405a805f12f2 0x55205ac507022e 0x2d605a89df0a0e 0x30e0e481b303ad))) (q (q (w 0xa4a06bc00306c9 0x25a08bc641087e 0x45c640815580ea 0x24c207805906ca) (w 0x121c06b841f0116 0x552045c5f50cfe 0x24c32c8c8100b2 0x173c15c841f07e2)) (q (w 0x121c04580d70066 0x25e40d785f50cfe 0xc4c1b2408b8e06 0x17fc30289d913ae) (w 0x23da06bc70312f2 0x2e40ad81178266 0x111c45a808100ee 0x199c207829d019a)))) (q (q (q (w 0x192c32989610126 0x108c1b2809d0056 0x6bc33f867d0116 0x17d4381897901ae) (w 0x206244809280ef 0x1b8a045c5b30db9 0xc9408b40938cda 0xa7431b85471aea)) (q (w 0x19e42cf86530386 0x22d436781af0126 0x35c0498cae81af 0x2584040840f019a) (w 0xd9404e802b0d9e 0x108c38189790bea 0x1dc26284c913ba 0x275c0458364819b))) (q (q (w 0x3342ff860513b2 0x31c42a286e48117 0x277404e84e50d9e 0x2041b284c50992) (w 0x1dc045843d06ca 0x24a03bc70312f2 0x8ec33c89dd0d9e 0x274189864b073a)) (q (w 0x27644eb85b306ca 0x18242fe8603035e 0x25e42fa80771356 0x3ac4ec40778e06) (w 0x11436886150a7a 0xe8c21185d50dc6 0x1aac24e40818dae 0x244c2e089d90b5a))))))) (q (q (q (q (q (q (w 0x277426280810c8a 0xce454a87c10402 0x175404e80e50a62 0x281436b83a30846) (w 0x1acc42a8abb10ae 0x19140ac80148117 0x1b3c264818c802b 0x5437180450127)) (q (w 0x103c30a85390aaa 0xe8c21185d50d56 0x24c04040158dae 0x109c4ec40818dc6) (w 0x53404e808b002a 0x1b5c1d184230baa 0x2aec040864510ae 0xec200ac6b310aa))) (q (q (w 0xc9400a83170a7a 0x215455d80810ca6 0x5609988f70d66 0x544dd85190105) (w 0x2aec040865100ea 0x23dc04e86b310aa 0x2dc0db40158266 0x3bc2b7813f0302)) (q (w 0x1a6c18b83190dca 0xe9c07283370e36 0x2d7c44780630396 0x1c6c46c8653064a) (w 0x206250849880c7 0x22e29e80838a2e 0x1ba434786d1027e 0x27426f80630dc6)))) (q (q (q (w 0x544d5813311ee 0x18c2d3807480c7 0x18e09988f7013a 0x5fc37b81b90421) (w 0x267402289d70356 0x14c436885550902 0x1c9437186e911b2 0x1160a68651152a)) (q (w 0x14344ee853d0101 0x1a3c34c86cf0da2 0x83c30d40938dc6 0x16fc2aa82010d0e) (w 0x275c1e887230b8e 0x1d404986450c96 0x215c5248a05008a 0x18c4dd85350d66))) (q (q (w 0x4cc47b80151356 0x560a6809d0d62 0x2540348231019d 0x50c17e804d0efe) (w 0x39c4d583a706d6 0x16fc1da83d10372 0x3394150811f035e 0x192c32989d7064a)) (q (w 0x1b5c4ed89930c8a 0x215c5028a490616 0xa9c07c813311ee 0x1cac3d682011412) (w 0x11600a86b310be 0x15cc46c817101e5 0x223c26484c513ba 0x26ac0a185370cfe))))) (q (q (q (q (w 0x275c67283d1035e 0x155427a83cb1016 0x1eb410080450dd2 0x2924395830b01f2) (w 0x217c09988f710ae 0x22a022c0150d66 0x4fc34786d100ea 0x137c37486e30aea)) (q (w 0x276408780ae80c7 0x1340a18c810a32 0x223c20287f91356 0xc9403a8ce516be) (w 0x192c329865113ae 0x115446c80f100c6 0x4cc47b80451376 0xc2c42f874f0e56))) (q (q (w 0x27403b80150d66 0x10141ff888e802b 0x2364359885f0e9e 0x145a022c4550056) (w 0x2042638063856a 0x3084329813f00d3 0x223c0d783b10926 0x6ec07884050dee)) (q (w 0x23dc04e84df0d5e 0x1acc42f874f008a 0x23642bc80b2808b 0x258404e86af008a) (w 0x275a022c9610056 0x8041e583d11016 0x292407c830509ea 0x19140d8408b90ae)))) (q (q (q (w 0x155453986e913ae 0xac42b8a050116 0x1144dd89610d66 0x68a022c077002a) (w 0x6e41d884930dee 0xeac2c880e50676 0x258402280710b72 0x26ea00ac077002a)) (q (w 0xd6401780270de2 0x7e2013c5b703ca 0x29d41a781c903a2 0x6bc1d884930ca6) (w 0x2743578001004e 0x177c67140278056 0x12341a781d30392 0x308432980a114ea))) (q (q (w 0x1abc0d783b10926 0x11628e8064805f 0x40138359005d 0xac21183a3155e) (w 0xcfc02289bb020e 0x145a013c3ab013a 0x1a641a7845d0092 0x2f9c53a8ce30fda)) (q (w 0x275c3258a730272 0x2abc2118045004e 0x1abc25d83ab0056 0x9e04e83a3067e) (w 0x3fc58f87250f29 0x155432589bb19c6 0x4fa015c8d914e6 0x29cc04e851d1a46)))))) (q (q (q (q (q (w 0xbe5f386990d1e 0x87c0178ad30055 0x6bc569402b8002 0x316c01488f6805f) (w 0x1ab420a89ab1486 0xc2aa857313ba 0xa604e8d431376 0x103c30a815d1add)) (q (w 0x171c1e889ab1486 0x276401486e90c8a 0x26ec017801f0412 0x2740018d43152a) (w 0x281442f872b0ee6 0x275c42a8abb10ae 0x9c4b086b30056 0x5445a800100ee))) (q (q (w 0x9c40278c02803f 0x3dc074823714fe 0x3394119837506d6 0x1e143b987650412) (w 0x1eca014c30b0e56 0x276426f851d0b02 0x61c06289bb058e 0x1b6457780f701fe)) (q (w 0x216c18589db1326 0x215455d872b0ebe 0x116359885f0ef2 0x1ca43bf86cb06bd) (w 0x7540d989d9018a 0x1c740228201041a 0xec118813d0e2e 0x6e40818035019e)))) (q (q (q (w 0x1e1401481af0772 0xac4eb801f11b2 0x216c3bc872b1576 0x1acc42f885710aa) (w 0x264c01389610616 0x2741d1807713b6 0xd9400a88b50002 0x18ec155401582a2)) (q (w 0x7e2d782e5036a 0xee41d881ed04f9 0x29cc2448138804f 0x2601680088053) (w 0x52015c08100c5 0x4405c40158e02 0x77a005c00b001e 0x1e041c8400f8066))) (q (q (w 0x27cc4e388c112da 0x271c20688c08023 0x1cc03e80b8805b 0xd60d185908067) (w 0xee45a80b51391 0x2a022c3170669 0x350c46c40498ade 0x13e1b9837113c2)) (q (w 0x18e43c85d71121 0x2a032c2090d59 0x19e434b86690476 0x23c66b40718cfe) (w 0x146469e80739886 0x42420380b880ef 0xc469c407d89be 0x2c2da80de8117))))) (q (q (q (q (w 0x6f46918d3d118a 0x23e26f82a9024a 0x24e1ce817d10c9 0x256104809f0bc9) (w 0x1a5c599800f0ba1 0x33b4047400f97be 0x2e9426f851b0dbe 0x192c007409d8d4e)) (q (w 0x148c2d4400f8c3e 0x110428d80bc813f 0xa5c00788ef09be 0x26ea050c9bb0c6e) (w 0x15540508031158e 0x2863828a8f0e0a 0x3c057c5d713ad 0xa5c3538145016b))) (q (q (w 0x2de47789ab0c6e 0x2584007830f13ad 0x22d42918a7d0116 0xa5c5d289d9016e) (w 0x28438285550c6e 0x34433586768143 0x79c26580990c9a 0x2e94006820a8133)) (q (w 0x284547400d8d4e 0x2744dd40a18e0a 0x275a05ec6ff13c2 0x26ac05a85d70916) (w 0x2dc4f040b591de 0x155446c88b50ad6 0x2843828555017a 0x25415989d6816f)))) (q (q (q (w 0xf2c0278ba513b2 0x13c3538214809f 0x26ec22086df01ca 0x187c1ac89d6809f) (w 0x148c4778d391356 0x148c46c808b01fe 0x155405080b7009e 0x13e38289df0e0a)) (q (w 0x22dc4b1813311f1 0x25e42b089848117 0x158405788b4812b 0x3c20040a1805a) (w 0x155431b8297028a 0xa944ae40af8d4e 0x2de624806b137a 0xf444288b350871))) (q (q (w 0x2dc031808b097e 0xec40598ae706f6 0x12ac33e85f50ada 0x191400585990946) (w 0x141c3748a950f82 0xa6c28f851b0d4e 0x3084007863705e6 0x2f62b18378816f)) (q (w 0x19c30081cf0a11 0x1ac4de88d501e2 0x3c05b80bd1892 0x13c00c851f0a36) (w 0x2de2aa8c210a0e 0x2dc45a80b51375 0x13c2aa80af028a 0x29dc28f851b0d4e)))))))) (q (q (q (q (q (q (q (w 0x25604a8974816f 0x42066c51b0de5 0x172c043847f19ee 0x1664005864d0132) (w 0xe0c09989010b2e 0x2304016861f1abe 0x2e941c380cd0ac2 0x1b9a008c05b0a36)) (q (w 0x176410087ad15b2 0x166432685cb08fe 0x258409988f700ea 0x175c4eb861f1abe) (w 0x4445a89d91376 0x2dc04a805b174a 0x5140278a770a36 0x192c03840118d4e))) (q (q (w 0x333c4ae402d97be 0x312403589bd00c2 0x404453406b85e6 0xfec04585d71172) (w 0x30840078ba50166 0x2d445a4071828a 0x3c0358071017a 0x2bc6108637028a)) (q (w 0x1a9c02785070032 0x147c2aa8011033a 0x2e64050400f94ee 0x7ac04a805b07be) (w 0x13c008819d001e 0x2acc00e400f8d4e 0x6655588b08023 0x1ae2f2806701a5)))) (q (q (q (w 0x19f425184a10a2d 0x3372038c5db0c66 0x19a403889f104a2 0x18dc54a853d10ca) (w 0xa3c3e086af09be 0x324406c81fb0da2 0x1c602789830aaa 0x26d403386070a11)) (q (w 0x33b4055808e810f 0x21c045c51918ae 0x73c0788c9113d2 0x1554357807111c2) (w 0x3c26f88bf13be 0x1f7c0f48ce680e3 0x2ac4f8408f8aaa 0x29cc4f480870022))) (q (q (w 0x23c47081cf01e2 0x277c2aa807112d6 0x3c45f804f1306 0x1abc26f808a80e3) (w 0x23e0d38cce8117 0x2560f483990769 0x2660fd868f0165 0x2644b5845519cd)) (q (w 0x26602789830aaa 0x2f7c0d586cf0059 0x5aa016c637035e 0x123c3a3878b1522) (w 0x226413588650ff2 0x1ba45af86cf0ca2 0x3c44cf89f50dca 0x30841928637057a))))) (q (q (q (q (w 0x15541858ce700ee 0x13c2ac85651306 0x284047896a8143 0x1c404c88e113be) (w 0x260c2aa8637117e 0x18da038c04f001e 0x125c4b5408f812a 0x6bc04788ff0266)) (q (w 0x5e4432408f9842 0x27c4173849d053a 0x281416882eb0bea 0x16ec44c81fd0e8e) (w 0x4cc4b586af0926 0xd644da83fb11fe 0x19144f4808f0412 0x1ba454a8a73051e))) (q (q (w 0x22fc07c85551842 0x1c44e2856311c2 0x13c007898313be 0xc02007c00f1636) (w 0x4540a5407187a6 0x137c61287b719da 0x23e0a68507138a 0x2562aa802f02e6)) (q (w 0x16bc2fd842f12d5 0x2e41e589f10042 0x13f4072810900fa 0x137c61287b719da) (w 0x5342aa8507138a 0x2660278983001e 0x1394050c54d04bd 0x123c25a88650866)))) (q (q (q (w 0x1f5c01f808912ae 0x3944148a05033e 0x181c1e883590b8e 0x22842aa8507153e) (w 0x7c410489f5029a 0x13c4c1856311c2 0x744f886ab001e 0x14442a68864815f)) (q (w 0x101c088819f1a46 0x27c435580af1a8e 0xeac322896b003a 0x238454a86e903e2) (w 0x32444f480990ac6 0x3c2aa89fd012a 0x1bf44ef804f1306 0x3e0078ba713be))) (q (q (w 0x1b2200ecb5f1131 0xb40d5864b110e 0x3140b5402d835e 0x1d2c5488a0f1576) (w 0x13e18587470e8a 0x1c7402784050039 0x23fc4cf89f5025a 0x7609b80f10266)) (q (w 0x310c040868f0a2d 0x194c2ba86c90dc6 0x137c1cc83250c6e 0x15442fc801c809f) (w 0xb44f4830b136a 0x73c09988ff009e 0x23fc03b81af11c2 0x17450a401d8266)))))) (q (q (q (q (q (w 0x3c283800507a6 0x162a02ec99f13ea 0x1744da80050036 0x3c283801d138a) (w 0x150c470899f13ea 0x194c03486c8803b 0x6bc1d884931842 0x338a034c4df0d5e)) (q (w 0x1fb4335867b0996 0x124c1ca8c210ca6 0x33440fb80690762 0x25ac2a183ab035e) (w 0x22fc4ef89f1003a 0xb7c05684ce803b 0x199c2058b8f0cfa 0x145a034c1b30386))) (q (q (w 0x15d43648c43082a 0x137c02780690c6e 0x2712027c1af0d56 0x277c4da804f00ba) (w 0x13e0d78cd112d6 0xa44f4801b0009 0x25ac02780ab138a 0x27d4007850719a2)) (q (w 0x23844ef81af133e 0x7ba002c01d117e 0xeac0ea81f700de 0x6cc0d781c90186) (w 0x13e099896a8037 0x22fc00288ff0036 0x164ef8543003a 0x6e45f8ce70bee)))) (q (q (q (w 0x38405c81d3069d 0x65453a82bb01c6 0x308432981990336 0x1abc1d583b10926) (w 0x140d7801b12d6 0x164ef8cd51636 0x23fa00dccd513bd 0x34f428c813300e6)) (q (w 0x292458e8ce4803b 0x1644f8405d9522 0x18dc00886eb05e6 0x260c06c857912d6) (w 0x16601289e90a32 0x32c40fd800907dd 0x2a542bc8a730dd2 0x8e410183908013))) (q (q (w 0x2044f8872f12d6 0x15d436480931886 0x192c10f8a730ade 0x1d14507899f13ea) (w 0x1a626f806702a6 0xc2c118835312d5 0x27a41578b730612 0x54c3a5877500d2)) (q (w 0x5a4390406980ce 0x8d40c78193040e 0x1d1c548877d0eae 0x1b22037c0f102a6) (w 0x137c3258a730056 0x2052015c3070d5e 0x181c17c81910c32 0x1bc1b5802b13d2))))) (q (q (q (q (w 0x12e425a84bf1132 0x4cc2d5896b0966 0x3c03488ff0b1e 0x1dd43a3899f13ea) (w 0x54c3a7881b0e96 0x1b5c07881cf00ce 0x1a2c4c6880a8057 0x1cdc27789e90796)) (q (w 0x3c01589c50bae 0x54c3a38a491522 0x150c07881cf00ce 0x348c364402b936a) (w 0x744b586af0116 0x7645f84df0a32 0x13bc0d484950161 0x1c9c554818f0ab6))) (q (q (w 0x1a607883310f3e 0x1cac413804b0b89 0x1fd43f8847308de 0x1d1c104855b0fba) (w 0x994167404b80ba 0x294324803704d2 0xe34025844f092a 0x327c03483750e52)) (q (w 0x20ec38e858f0b56 0x23fc0d6812b0fce 0x54c44c805308e2 0x20444368c8703fa) (w 0x27a4104805d0e8e 0x1b5c00e89c50912 0x73c4cf89f5001e 0x260c015842301e2)))) (q (q (q (w 0x22fc4ef800511c2 0x277c05f89df0a86 0x27a40e28086803b 0x15e453988ff01ca) (w 0x277c45f85f70012 0x150c4c1801d000a 0xc84286400993be 0x319434786990102)) (q (w 0x192c10f8a7317ce 0xde4f485430057 0x244e285350bae 0x26d44ef801d1306) (w 0x277c05f88bf000a 0x12e02c85428013 0xc1c0f980d50b75 0x2264026896b099a))) (q (q (w 0x1d1c0fe81530266 0x23fc4f481c500ba 0x260c00785f70912 0x2402589c501f2) (w 0x22fc4ef8005003a 0x277c05f89df0a86 0xf4c1618070800b 0x130c676807c8013)) (q (w 0x4640d280a8803b 0x454047802d0d92 0x271461284df1306 0xb62838005029a) (w 0x27a2025c1490009 0x15d400884fd07d2 0x143c0bd867a809b 0x4640408a170db6))))))) (q (q (q (q (q (q (w 0x27a4023821f0c96 0x23fc1c584690f12 0xb402688650096 0x25ac4c188e11096) (w 0x271461284df13e2 0x150c2838005029a 0x1a0c098402d93be 0x5a40b3847b011a)) (q (w 0x63c0c984f5160a 0x203c3ae8a4910d2 0x12fc2d5881b1022 0x11e2c781c101fe) (w 0x12e0d781f50771 0x8fc09e83d31421 0xd1419684f519c2 0x20443bc872b1492))) (q (q (w 0x16ac1ba836b1036 0x12c44c84bf008e 0x23fc0e0858f0716 0x267c4fa800f0292) (w 0x238407f830b1306 0xefa023c00513be 0x1a1c64185e307ee 0x13d458283d3079a)) (q (w 0xedc417879f1552 0xec2026c0ff0192 0x120433d866b05b6 0x192c5398ce30fda) (w 0xddc4fe4053843e 0x18044f4804d00a6 0x13a402381010472 0x23844fa800f005a)))) (q (q (q (w 0x25ac4ef8983136a 0x5ec39a402d93e2 0x1b2433284150cfa 0x6cc0d789c5011e) (w 0x27a41788810808f 0x13a407f80290b56 0x55c2c784bf008e 0x52402588ff1132)) (q (w 0x144ef88e1001e 0x11e4ef85431306 0x309426f86c90039 0x24c6918507029a) (w 0x271426f8c251096 0x1aac002814d0a0e 0xa41ac89e8803b 0x238400e84e901fe))) (q (q (w 0x11c2a18983136a 0x764ef89b5005a 0x141c61280210bbd 0x12ec47f402d829a) (w 0x26d401689c50146 0x3082016c005067e 0x30946918b1b0d92 0x1abc0a6850709be)) (q (w 0x11e002802d0a5a 0x27140518af111fd 0xb429682ff008e 0x26d4002801d067e) (w 0x764ef87051306 0x96a016c4b50c61 0x12241d8822f000e 0x75c37e89fd004e))))) (q (q (q (q (w 0x2140a181af0526 0xc6a003c005003a 0x1c35781bf03f2 0x50c0d781d70526) (w 0x260c002801d010a 0xe2c0b288fe800f 0x1e2400884690d92 0x2384002802513d2)) (q (w 0x162a012c96b003a 0x944e280ff065e 0x27c44c1801d11c2 0x150c4ef800712d6) (w 0x82c4d0402593be 0x1abc290802106fa 0x189c20480968043 0x3072013c521122a))) (q (q (w 0x2b5c1a381db0252 0x148425d80270596 0x1c01280210d5e 0x1400e898313be) (w 0x277c05f89df0a86 0x100c3c68266800f 0x1aac29086cd0a82 0x1a7424e40219206)) (q (w 0x1aac29083a50a66 0x740038021081e 0x4140194007800a 0x1a00ec16302be) (w 0x72010c005005e 0x76002800703e2 0x20a010c0211305 0x310c432868f0d32)))) (q (q (q (w 0x5dc10f864b17ce 0x17dc4c14025952a 0x87c1dc4027800e 0x40437e89e913fa) (w 0x271401388ff0146 0x7c44da89f10a3a 0x8400280071306 0xbe6a18542804f)) (q (w 0xbc4e28101006d 0x1401380dd12d6 0x260c4da89f1000e 0x9e4ef80bf0042) (w 0x53a00ec01d1305 0x5c16082a3070a 0x27a435e85fb05d2 0x27f46a189c50056))) (q (q (w 0x3744b5818513ea 0x7400280071306 0x14844f889df0dfa 0x5e23e8005004e) (w 0x764ef80bf0041 0x331c10480431131 0x5dc012886513d2 0x5c003800f152a)) (q (w 0x1c0028d43138a 0x744ef89b50a86 0x78437c40218036 0x210401c86630972) (w 0x67c6a380a0804b 0x12d463288650866 0x1cf43e68025091e 0x21b407280ed0112)))))) (q (q (q (q (q (w 0xd6401f87a50fa2 0x82430383d100ca 0x25ac4f4838b0b1e 0xeac54a89c50052) (w 0x267c00785071a86 0x5c35585db13ea 0x150c002800703e2 0x7401088ff1306)) (q (w 0x7623e89b513be 0x1ba4147866d195d 0xa432084030ae6 0x103c2908d43152a) (w 0x1bf44fe8cd50c2a 0x1400e8017000e 0xff46ca400593be 0x13bc65a85ab09ae))) (q (q (w 0x1d3c52487d51036 0x54c1e687470e96 0x1e0048067134a 0x13bc0f18687187d) (w 0x1d1425a8a491576 0x54c00384250e8e 0x62a003c067134a 0x2639587790472)) (q (w 0x178200bc13703c5 0x2411c87f5106e 0x16844f289bd003b 0x7ac0024021867e) (w 0x237407882ae804b 0xa543de402780a2 0x2e9404889e3004e 0x9e185861f00b6)))) (q (q (q (w 0x212c2ba8d230015 0x27ac14a809d005f 0x1428d84df0d4e 0x230401780108067) (w 0x137c353803300c2 0x1bf401280050a36 0x94002861f004e 0x278c2eb89be8023)) (q (w 0x5a013cba50122 0x2401087f50cba 0x22dc4f289bd01f2 0x22c200bc33f0b42) (w 0x5e00b806d0202 0x940078011004e 0x1430f85f500b6 0x865a680048023))) (q (q (w 0x7140e781d90559 0x265c4de8311000e 0x1dd45b94007916e 0xf54151874b171a) (w 0x8d45aa8153055e 0xbe033820900d6 0xbac3e183cf1959 0x1dcc5028d991616)) (q (w 0x12fc2d5881b1022 0x684479888b0b1e 0xbc07a8d2d0bee 0x16bc10483ab0372) (w 0x257437e85d71316 0x16c01e80070bae 0x18c0d082908067 0x22c4453811305ae))))) (q (q (q (q (w 0x1e00382090066 0x4401e8021004e 0x3c28385f50c3e 0x46002805b004a) (w 0x2432e87f503c5 0x180419f85a1003a 0x1a9c5cc4009826e 0x9c3008016803b)) (q (w 0x5e563805b003a 0x2e640138601000d 0x445638017007a 0x94353800f0a0e) (w 0x275a003c00500b6 0x27644b088b500c2 0x465d2851b14fa 0x5e4eb85d71375))) (q (q (w 0x22d430f801100b6 0x25843a080088023 0x357c4ec89db1376 0x16c00b805b174a) (w 0x1c00888b5158e 0x1e0128005001e 0x8420080c706ad 0x25e40028007004a)) (q (w 0x2d1c4f04007800e 0xe8c1598705018e 0x3e38280068013 0x26ac0f58009002d) (w 0x1c002800f0042 0x1c00788b4800f 0x145d3800511de 0x1e4ef81cd000b)))) (q (q (q (w 0x26460805f1309 0xd54007c0fb13a9 0x5e00380050023 0x1c002814112d9) (w 0x960a089848043 0x1a92013c13b002d 0x25b43718653064a 0x1a3c00b80050276)) (q (w 0x2c4c0d781450762 0x1c01280070062 0x140a04025800a 0x9c3c94033800e) (w 0x9400380311626 0x860138020804b 0x9401389610e16 0x9e0198a8e804b))) (q (q (w 0x1c0188b130049 0x8637e8020804b 0x8601085ef002d 0x1ef2018c05b12f1) (w 0x1c5d289d90066 0xe5c37e8900806f 0x12c411881350692 0x6e41d5403980ce)) (q (w 0x357c01c8742807b 0x5c0128021000e 0xe601b803306ae 0x23641d581350485) (w 0x94300802f01e2 0x275c4c989db002e 0xf400380211abe 0x25e401c80370042))))))))) (q (q (q (q (q (q (w 0x1c1401340258072 0x279c4b9402f804a 0xbc02d80210d52 0x9c3828021800e) (w 0x13644ba40218042 0xbc02d80170042 0xc200bc705000e 0x5e00b8007004a)) (q (w 0x1401986ff0e1d 0x2200bc0170042 0x5c00386fd0282 0x5c01d8705000a) (w 0x166469f4005800a 0x1600a8004800f 0x1722004c5750091 0x2e9c66a401780ae))) (q (q (w 0x2e9c4ef80050002 0xc0ba4021802a 0xe00280210182 0x8600a82b313f9) (w 0xacc00dc0150035 0x19ec0bd8516804b 0x32c111829d0cd2 0x2434786970102)) (q (w 0x29cc05d86e314ea 0x1426f864b043e 0x2d340128021002a 0x544fe80410013) (w 0x187c58980a68043 0x23040048021001e 0x240a040038006 0x1bf4001c0030042)))) (q (q (q (w 0x8600a89df0013 0xe00183550566 0x96283813b0075 0x2582001c0030012) (w 0x82001c0030012 0x260a001c0031abe 0x2fc00a88bf0002 0x14d40154009800a)) (q (w 0x150c00187db0912 0x240a680bf1306 0xe444f84021802a 0x1214014820101b6) (w 0x150a013c0050006 0x5405f89830912 0x26d401385428053 0x73c05f89830052))) (q (q (w 0x53401088e109d6 0x25ac00189c50012 0xc0b64009802a 0x3a010c42300b6) (w 0x2401080230c7a 0xc06389c68043 0xa60028044804f 0x9c0118d37001d)) (q (w 0x1bf400480210c3e 0x1ae435386b48013 0x3e011800e8043 0x160a011c0050669) (w 0x1419c4027800a 0xbe002833c8057 0x1622018c0050629 0x142c84033800a))))) (q (q (q (q (w 0xe6002855e806f 0x179a01ec0050ba5 0x1430d403f800a 0x10e002807a8083) (w 0x1d6a022c0050b71 0x143bd4047800a 0x12e00281828093 0xcea026c0050edd)) (q (w 0x140854051800a 0x15e002861280a7 0x202cc0050239 0x1403f4001800a) (w 0x4e002801280bb 0xd202fc0050345 0x140914035800a 0x18600a89de800b))) (q (q (w 0xec00a809f13bd 0x18e00488b50012 0x2400a801d13bd 0x16c211802080cb) (w 0x19400786ff12f2 0x26ec00a89df0c3e 0x18c0a680090006 0x8602c80b88013)) (q (w 0x3e387800f0fb5 0x7600e801508f9 0x74001809b0e1d 0x760048d5f0dfe) (w 0x274c02486af004d 0x7400480151306 0x2714574800e803b 0x742838003002a)))) (q (q (q (w 0xe3a001c0091abe 0x2601886af006a 0x17c3298a750045 0x82007c2b1064a) (w 0x17e400f401d80a6 0x13a00fcabb0faa 0x274c00788ff0012 0x6c0008015117e)) (q (w 0x6640b740098242 0x22007c033009a 0x544ef88bf0086 0x26001801b0002) (w 0x44004401583d6 0x10c5834011802a 0xc4002811a802b 0x52002c51b0d4e))) (q (q (w 0x240088003174e 0x6e5a68008802b 0x62010cba70011 0xfc17285551566) (w 0x21e419487d1140a 0x22e42bd85fb07a2 0x16c5d288b1116e 0x145a00cc0030002)) (q (w 0xa6426886a3056e 0x10c00c402399be 0x3f41df40198006 0x20a45548b1919c2) (w 0x12e433d864505ca 0x227c2c785ab0966 0x17c443c865b08e2 0x20bc0168329002e)))))) (q (q (q (q (q (w 0xfc0dc88130fa2 0x12c026805100ba 0xf442fd88bb0dfa 0xc2b18001116e) (w 0x9e37e804a802f 0x71c1d58cc303ed 0x227400b88a700ae 0x16c5d288b11172)) (q (w 0x6c00a80190002 0x49a00ac0090022 0x5200bc0330072 0x5600180110086) (w 0x5e000800d002d 0x137c28d803d151d 0x7200cc009002a 0x1e6a38041000e))) (q (q (w 0x39428b86a10055 0x22d44eb80790782 0x65c00e401b8006 0x1c017801b025e) (w 0x80403a83f30052 0xf4448c81170646 0x2a544d5800b00ce 0x1bfc4f088ef0f82)) (q (w 0x27642fd86a70472 0x644dd8009174a 0x5401088b513ae 0xf02003c0030022) (w 0x1bfc4f0803301ca 0x23bc4d5806707a2 0x22d400389610026 0x17ec00c89bb0042)))) (q (q (q (w 0x245d289d913ae 0xc00a89790022 0x15a41fb8c62800f 0xc8c17282050aba) (w 0xf4402a8919134a 0x276c4c989d70a62 0x22d4033823911b2 0x2d344dd400b8006)) (q (w 0x1bfc47789ab0016 0x4340048ba513b2 0x544bc8021000e 0x15a400f40138022) (w 0x26943a2874b0aba 0x15403386ff02a6 0x26ec4d5853107a2 0x2584006800511de))) (q (q (w 0x8445a810d0026 0x444bc800711b2 0x27644ed899313ae 0xc0048ba5002a) (w 0x80401181dc800b 0xe401b80e51426 0x25840228031001e 0x17dc02388f70266)) (q (w 0x27644eb86a70b6a 0x22d4008805b174a 0x145a689bb0002 0x1e00180150012) (w 0x4cc4d286c311ed 0x132006c001116a 0x15ac4f0800b0372 0xf4445a8067001a))))) (q (q (q (w 0x429888d913ae 0x5c4b040018006 0x2d344dd80070002 0x544ec800500b6) (w 0x60088009174a 0x1ac40a380431165 0x2400089c90022 0xe0b080018006)) (q (w 0x4002c5070281 0x1e37e800316b2 0x2402002c005004d 0x1aa41a68397026a) (w 0x141c0a080a70062 0x40038003000a 0x1e7400040038dfa 0x182002cb470006))) (q (w 0x9400040078006 0x7fc47b40098006 0xc4283803b026a 0x14003800912c2) (w 0x30002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h58 h59 h63 h64 h81 h92 h94 h112 h120 h122 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,Z883,Z1785,Z2657⟩,⟨⟨Z183,Z3901,Z183,Z183⟩,(R Z1037 u92 92),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨Z479,Z3979,Z479,Z479⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z669 u69 69),Z4074,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u63 Z1560 63),Z2382,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1817,(R u120 Z2685 120)⟩,⟨⟨Z308,Z3920,Z308,Z308⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z504,Z4018,Z504,Z504⟩,Z1288,Z2258,Z3328⟩,⟨⟨(R Z722 u94 94),Z4098,(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z1605 u127 127),Z2437,Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,Z957,Z1862,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z374,Z3938,Z374,Z374⟩,(R u21 Z1131 21),(R Z2032 u56 56),Z3105⟩,⟨⟨(R u11 Z528 11),Z4037,(R u11 Z528 11),(R u11 Z528 11)⟩,(R u11 Z1355 11),(R u37 Z2296 37),Z3424⟩,⟨⟨Z781,Z4118,Z781,Z781⟩,(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58),Z3620⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,Z992,(R u101 Z1894 101),(R u63 Z2826 63)⟩,⟨⟨(R u65 Z441 65),Z3958,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R u121 Z2096 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R Z615 u75 75) u92 92),(R Z4056 u112 112),(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R u85 Z1487 85),Z2341,Z3469⟩,⟨⟨Z801,(R Z4139 u112 112),Z801,Z801⟩,Z1750,(R Z2616 u59 59),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1796,Z2667⟩,⟨⟨Z191,Z3906,Z191,Z191⟩,(R Z1041 u92 92),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨Z489,Z3987,Z489,Z489⟩,Z1235,(R u11 Z2188 11),(R u64 Z3277 64)⟩,⟨⟨Z683,Z4080,Z683,Z683⟩,(R u63 Z1571 63),(R u63 Z2388 63),Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z930 u81 81),Z1822,Z2689⟩,⟨⟨Z331,Z3925,Z331,Z331⟩,(R u21 Z1082 21),(R u101 Z1996 101),(R u121 Z3029 121)⟩,⟨⟨Z510,Z4022,Z510,Z510⟩,(R (R Z1310 u28 28) u58 58),Z2265,Z3338⟩,⟨⟨(R u11 Z736 11),Z4104,(R u11 Z736 11),(R u11 Z736 11)⟩,Z1620,Z2450,Z3577⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1868,(R Z2777 u56 56)⟩,⟨⟨Z378,Z3944,Z378,Z378⟩,(R u21 Z1142 21),(R u120 Z2049 120),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u11 Z533 11),(R Z4041 u112 112),(R u11 Z533 11),(R u11 Z533 11)⟩,(R (R Z1388 u75 75) u92 92),(R u101 Z2313 101),Z3434⟩,⟨⟨Z787,(R Z4124 u112 112),Z787,Z787⟩,(R u101 (R u65 Z1704 65) 101),Z2579,Z3641⟩⟩,⟨⟨⟨Z162,Z3880,Z162,Z162⟩,Z1008,(R u101 Z1901 101),(R u120 Z2842 120)⟩,⟨⟨Z465,Z3964,Z465,Z465⟩,Z1194,Z2117,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z622,Z4060,Z622,Z622⟩,Z1501,Z2347,Z3495⟩,⟨⟨Z806,Z4145,Z806,Z806⟩,Z1755,Z2641,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,Z1800,Z2677⟩,⟨⟨(R Z270 u5 5),Z3910,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1052 21),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨Z496,Z3997,Z496,Z496⟩,(R u57 Z1248 57),(R Z2219 u75 75),Z3317⟩,⟨⟨Z695,Z4084,Z695,Z695⟩,Z1580,(R u63 Z2394 63),Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,Z1831,Z2693⟩,⟨⟨Z336,Z3929,Z336,Z336⟩,Z1102,Z2009,Z3052⟩,⟨⟨(R u11 Z517 11),Z4026,(R u11 Z517 11),(R u11 Z517 11)⟩,(R (R Z1314 u28 28) u58 58),(R Z2272 u112 112),Z3372⟩,⟨⟨(R Z771 u75 75),Z4108,(R Z771 u75 75),(R Z771 u75 75)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2511,Z3591⟩⟩,⟨⟨⟨Z148,Z3841,Z148,Z148⟩,Z980,(R u37 Z1875 37),(R u120 Z2793 120)⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,(R u85 Z1156 85),Z2064,(R u121 Z3138 121)⟩,⟨⟨(R u11 Z567 11),Z4047,(R u11 Z567 11),(R u11 Z567 11)⟩,(R (R Z1392 u75 75) u92 92),(R u101 Z2322 101),Z3445⟩,⟨⟨Z791,Z4128,Z791,Z791⟩,Z1726,(R Z2588 u122 122),Z3653⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,(R Z1013 u28 28),(R u37 Z1907 37),(R u120 Z2897 120)⟩,⟨⟨Z471,Z3969,Z471,Z471⟩,Z1216,(R (R Z2141 u44 44) u58 58),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R Z644 u5 5),Z4066,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1512,Z2362,Z3509⟩,⟨⟨Z815,Z4151,Z815,Z815⟩,Z1763,Z2645,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,Z1810,Z2681⟩,⟨⟨Z288,Z3915,Z288,Z288⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z500,Z4006,Z500,Z500⟩,(R u121 Z1271 121),Z2251,Z3322⟩,⟨⟨Z710,Z4088,Z710,Z710⟩,Z1587,Z2426,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,Z945,(R Z1844 u44 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z350 u69 69),Z3933,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1109 85),Z2022,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u11 Z521 11),Z4032,(R u11 Z521 11),(R u11 Z521 11)⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2284 37),Z3385⟩,⟨⟨Z777,Z4114,Z777,Z777⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2547,Z3602⟩⟩,⟨⟨⟨Z153,Z3861,Z153,Z153⟩,(R Z985 u81 81),(R u101 Z1889 101),Z2804⟩,⟨⟨(R u11 (R u1 Z417 1) 11),(R Z3952 u112 112),(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u85 Z1169 85),(R u57 Z2076 57),Z3166⟩,⟨⟨Z609,Z4052,Z609,Z609⟩,(R u21 Z1456 21),Z2333,Z3454⟩,⟨⟨Z795,(R Z4134 u112 112),Z795,Z795⟩,Z1732,(R Z2593 u122 122),Z3660⟩⟩,⟨⟨⟨Z178,Z3895,Z178,Z178⟩,Z1019,(R u37 Z1911 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z475,Z3973,Z475,Z475⟩,Z1220,Z2156,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z654,(R Z4070 u112 112),Z654,Z654⟩,Z1524,Z2374,Z3515⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4158,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1773,Z2650,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,Z894,Z1787,Z2661⟩,⟨⟨Z186,Z3902,Z186,Z186⟩,Z1038,(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z480,Z3981,Z480,Z480⟩,(R u120 Z1226 120),(R Z2168 u122 122),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z670 u69 69),Z4076,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u63 Z1562 63),Z2383,Z3524⟩⟩,⟨⟨⟨Z61,Z3776,Z61,Z61⟩,Z927,Z1818,(R u120 Z2686 120)⟩,⟨⟨Z309,Z3922,Z309,Z309⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z505,Z4019,Z505,Z505⟩,Z1296,Z2259,Z3331⟩,⟨⟨(R Z723 u94 94),Z4099,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1606,(R u64 Z2438 64),Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1865,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z375,Z3940,Z375,Z375⟩,(R u21 Z1133 21),(R Z2034 u56 56),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u11 Z530 11),Z4038,(R u11 Z530 11),(R u11 Z530 11)⟩,(R u11 Z1358 11),Z2299,Z3427⟩,⟨⟨Z783,Z4119,Z783,Z783⟩,(R u101 (R u65 Z1692 65) 101),(R Z2565 u58 58),Z3632⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,Z995,(R u101 Z1895 101),(R Z2829 u56 56)⟩,⟨⟨(R Z455 u75 75),Z3959,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1187,(R u121 Z2100 121),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4057,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R u85 Z1488 85),Z2342,Z3470⟩,⟨⟨Z802,Z4141,Z802,Z802⟩,Z1752,(R Z2618 u59 59),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,Z1797,(R u120 Z2674 120)⟩,⟨⟨Z258,Z3907,Z258,Z258⟩,(R u21 Z1044 21),(R u101 Z1939 101),(R u57 Z2928 57)⟩,⟨⟨Z491,Z3990,Z491,Z491⟩,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),(R u64 Z3280 64)⟩,⟨⟨Z687,Z4081,Z687,Z687⟩,(R u63 Z1572 63),Z2389,Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z932 u81 81),Z1824,(R u120 Z2690 120)⟩,⟨⟨Z333,Z3926,Z333,Z333⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨⟨(R u11 Z513 11),Z4023,(R u11 Z513 11),(R u11 Z513 11)⟩,(R (R Z1311 u28 28) u58 58),Z2269,Z3339⟩,⟨⟨Z748,(R Z4105 u112 112),Z748,Z748⟩,(R u64 Z1626 64),(R Z2457 u44 44),Z3578⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3835,(R Z139 u75 75),(R Z139 u75 75)⟩,Z970,Z1869,(R u120 Z2790 120)⟩,⟨⟨Z397,Z3945,Z397,Z397⟩,(R u21 Z1143 21),(R u120 Z2053 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u11 Z538 11),Z4042,(R u11 Z538 11),(R u11 Z538 11)⟩,(R Z1389 u92 92),(R u101 Z2316 101),Z3436⟩,⟨⟨Z788,Z4125,Z788,Z788⟩,Z1712,Z2580,Z3645⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,(R Z1010 u28 28),(R u101 (R Z1904 u69 69) 101),(R Z2858 u127 127)⟩,⟨⟨Z466,Z3965,Z466,Z466⟩,(R Z1206 u56 56),Z2135,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨Z625,Z4062,Z625,Z625⟩,Z1506,Z2348,Z3500⟩,⟨⟨Z808,Z4146,Z808,Z808⟩,Z1758,Z2642,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3760,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z908,Z1801,(R u120 Z2678 120)⟩,⟨⟨(R Z272 u5 5),Z3911,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1057 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨Z497,(R Z3999 u112 112),Z497,Z497⟩,Z1256,(R Z2220 u75 75),Z3318⟩,⟨⟨Z697,(R Z4085 u112 112),Z697,Z697⟩,Z1582,(R u63 Z2399 63),Z3559⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,Z941,(R Z1839 u44 44),Z2697⟩,⟨⟨Z344,Z3930,Z344,Z344⟩,(R u85 Z1103 85),Z2011,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u11 Z518 11),Z4027,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1322,(R Z2274 u112 112),Z3375⟩,⟨⟨(R Z772 u75 75),Z4109,(R Z772 u75 75),(R Z772 u75 75)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨Z149,Z3854,Z149,Z149⟩,Z982,(R u37 Z1879 37),(R u120 Z2794 120)⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4048,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1393 u75 75),Z2325,Z3446⟩,⟨⟨Z792,Z4130,Z792,Z792⟩,Z1727,(R Z2589 u122 122),Z3654⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,(R Z1014 u28 28),(R u37 Z1908 37),(R u120 Z2898 120)⟩,⟨⟨Z472,Z3970,Z472,Z472⟩,(R u120 Z1217 120),(R Z2142 u58 58),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z645,Z4067,Z645,Z645⟩,Z1513,Z2365,Z3510⟩,⟨⟨Z817,Z4152,Z817,Z817⟩,Z1765,Z2646,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,Z923,Z1811,Z2682⟩,⟨⟨Z289,Z3916,Z289,Z289⟩,(R u85 Z1066 85),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z501,Z4011,Z501,Z501⟩,(R u121 Z1274 121),Z2252,Z3323⟩,⟨⟨Z712,Z4089,Z712,Z712⟩,Z1591,(R (R Z2431 u112 112) u127 127),Z3566⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3813,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z946,Z1851,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3934,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1128 u94 94),Z2024,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u11 Z522 11),Z4034,(R u11 Z522 11),(R u11 Z522 11)⟩,(R (R Z1339 u94 94) u122 122),(R u37 Z2285 37),Z3399⟩,⟨⟨Z778,(R Z4115 u112 112),Z778,Z778⟩,(R u37 (R u1 Z1666 1) 37),Z2548,Z3603⟩⟩,⟨⟨⟨Z155,Z3862,Z155,Z155⟩,(R Z988 u81 81),(R u101 Z1890 101),Z2806⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3953,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3178⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4053,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u21 Z1464 21),Z2335,Z3456⟩,⟨⟨Z796,(R Z4135 u112 112),Z796,Z796⟩,Z1734,Z2594,Z3661⟩⟩,⟨⟨⟨Z180,Z3896,Z180,Z180⟩,Z1028,(R u37 Z1912 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z476,Z3974,Z476,Z476⟩,(R u120 Z1221 120),Z2161,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z656,Z4071,Z656,Z656⟩,Z1553,Z2375,Z3517⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4159,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1774,Z2651,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z896,Z1788,Z2662⟩,⟨⟨Z187,Z3903,Z187,Z187⟩,(R Z1039 u92 92),(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨Z486,Z3983,Z486,Z486⟩,(R u120 Z1227 120),(R Z2169 u122 122),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z671,Z4077,Z671,Z671⟩,(R u63 Z1566 63),(R u63 Z2385 63),Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,Z928,Z1819,Z2687⟩,⟨⟨Z320,Z3923,Z320,Z320⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u121 Z3027 121)⟩,⟨⟨Z506,Z4020,Z506,Z506⟩,Z1305,Z2263,Z3333⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,Z1608,Z2439,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,Z1866,Z2753⟩,⟨⟨Z376,Z3941,Z376,Z376⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R u57 Z3111 57)⟩,⟨⟨(R u11 Z531 11),Z4039,(R u11 Z531 11),(R u11 Z531 11)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2304 101),Z3432⟩,⟨⟨Z784,Z4121,Z784,Z784⟩,(R u101 (R u65 Z1698 65) 101),(R Z2566 u58 58),Z3635⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,Z999,(R u101 Z1896 101),(R u120 Z2838 120)⟩,⟨⟨Z459,Z3961,Z459,Z459⟩,Z1188,(R u121 Z2102 121),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4058,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1493 85),Z2344,Z3471⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,Z1753,(R Z2619 u59 59),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1798,Z2675⟩,⟨⟨Z261,Z3908,Z261,Z261⟩,(R u21 Z1046 21),(R u101 Z1940 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z492,Z3993,Z492,Z492⟩,(R u57 Z1242 57),Z2217,(R u64 Z3283 64)⟩,⟨⟨Z693,Z4082,Z693,Z693⟩,(R u63 Z1573 63),(R u63 Z2390 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z933 u81 81),Z1825,(R u120 Z2691 120)⟩,⟨⟨Z334,Z3927,Z334,Z334⟩,(R u21 Z1084 21),(R u101 Z1999 101),(R u121 Z3040 121)⟩,⟨⟨(R u11 Z515 11),Z4024,(R u11 Z515 11),(R u11 Z515 11)⟩,(R (R Z1312 u28 28) u58 58),(R Z2270 u112 112),Z3341⟩,⟨⟨Z765,Z4106,Z765,Z765⟩,Z1640,Z2488,Z3579⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,Z971,Z1870,(R u120 Z2791 120)⟩,⟨⟨Z400,Z3946,Z400,Z400⟩,(R u21 Z1144 21),(R u120 Z2056 120),(R u57 Z3124 57)⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,(R (R Z1390 u75 75) u92 92),(R u101 Z2317 101),Z3437⟩,⟨⟨Z789,Z4126,Z789,Z789⟩,Z1723,Z2583,Z3651⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,(R Z1011 u28 28),Z1905,(R u120 Z2888 120)⟩,⟨⟨Z469,Z3966,Z469,Z469⟩,Z1213,(R (R Z2138 u44 44) u58 58),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R Z639 u5 5),Z4063,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1507,Z2353,Z3505⟩,⟨⟨Z809,Z4148,Z809,Z809⟩,Z1760,Z2643,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,Z920,Z1808,(R u120 Z2679 120)⟩,⟨⟨Z284,Z3912,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨Z498,Z4001,Z498,Z498⟩,(R u121 Z1265 121),(R Z2221 u75 75),Z3319⟩,⟨⟨Z701,(R Z4086 u112 112),Z701,Z701⟩,Z1584,(R u63 Z2401 63),Z3560⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,Z943,(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z345,(R Z3931 u112 112),Z345,Z345⟩,(R u85 Z1106 85),Z2016,Z3086⟩,⟨⟨(R u11 Z519 11),Z4028,(R u11 Z519 11),(R u11 Z519 11)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2275 u112 112),Z3380⟩,⟨⟨(R Z775 u75 75),Z4111,(R Z775 u75 75),(R Z775 u75 75)⟩,(R (R Z1656 u94 94) u128 128),(R Z2537 u81 81),Z3599⟩⟩,⟨⟨⟨Z150,Z3858,Z150,Z150⟩,(R Z983 u81 81),(R u37 Z1885 37),(R u120 Z2795 120)⟩,⟨⟨Z405,Z3950,Z405,Z405⟩,(R u85 Z1166 85),(R u57 Z2070 57),(R Z3155 u127 127)⟩,⟨⟨Z602,Z4050,Z602,Z602⟩,(R u21 Z1449 21),Z2329,Z3451⟩,⟨⟨Z793,Z4131,Z793,Z793⟩,Z1728,(R Z2591 u122 122),Z3656⟩⟩,⟨⟨⟨Z176,Z3888,Z176,Z176⟩,(R Z1015 u28 28),(R u37 Z1909 37),(R u120 Z2901 120)⟩,⟨⟨Z473,Z3971,Z473,Z473⟩,(R u120 Z1218 120),(R (R Z2143 u44 44) u58 58),(R u63 Z3227 63)⟩,⟨⟨Z647,Z4068,Z647,Z647⟩,Z1517,Z2372,Z3512⟩,⟨⟨Z820,Z4156,Z820,Z820⟩,Z1770,Z2647,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,Z1813,Z2683⟩,⟨⟨(R Z295 u69 69),Z3918,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨Z502,Z4013,Z502,Z502⟩,(R u121 Z1277 121),Z2253,Z3325⟩,⟨⟨(R Z718 u94 94),Z4090,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1596,(R (R Z2432 u112 112) u127 127),Z3568⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3817,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z954,Z1855,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z353,Z3935,Z353,Z353⟩,Z1129,Z2026,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u11 Z524 11),Z4035,(R u11 Z524 11),(R u11 Z524 11)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2287 37),Z3412⟩,⟨⟨Z779,Z4116,Z779,Z779⟩,(R u37 (R u1 Z1672 1) 37),Z2551,Z3608⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,Z989,(R u101 Z1891 101),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z437 65),Z3954,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u57 Z2083 57),(R Z3183 u58 58)⟩,⟨⟨(R Z613 u75 75),Z4054,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u21 Z1467 21),Z2336,Z3458⟩,⟨⟨Z797,(R Z4136 u112 112),Z797,Z797⟩,Z1735,Z2607,Z3665⟩⟩,⟨⟨⟨Z181,Z3897,Z181,Z181⟩,Z1034,(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z477,Z3975,Z477,Z477⟩,Z1222,(R Z2164 u122 122),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R Z666 u69 69),Z4072,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1554,(R Z2377 u112 112),Z3519⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4165,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1775,Z2655,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,Z1791,Z2663⟩,⟨⟨Z188,Z3904,Z188,Z188⟩,(R Z1040 u92 92),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨Z488,Z3985,Z488,Z488⟩,(R u120 Z1228 120),Z2170,(R u64 Z3276 64)⟩,⟨⟨Z677,Z4079,Z677,Z677⟩,(R u63 Z1569 63),Z2387,Z3534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,Z929,Z1821,Z2688⟩,⟨⟨(R Z326 u5 5),Z3924,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u121 Z3028 121)⟩,⟨⟨Z507,Z4021,Z507,Z507⟩,(R Z1309 u28 28),Z2264,Z3337⟩,⟨⟨(R u11 Z731 11),Z4103,(R u11 Z731 11),(R u11 Z731 11)⟩,(R u64 Z1610 64),(R u64 Z2443 64),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,Z1867,Z2771⟩,⟨⟨Z377,Z3943,Z377,Z377⟩,(R u21 Z1141 21),(R u120 Z2047 120),(R u57 Z3112 57)⟩,⟨⟨(R u11 Z532 11),Z4040,(R u11 Z532 11),(R u11 Z532 11)⟩,Z1378,(R u101 Z2311 101),Z3433⟩,⟨⟨Z786,Z4122,Z786,Z786⟩,(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58),Z3639⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,Z1001,(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨Z463,Z3963,Z463,Z463⟩,Z1193,(R u121 Z2106 121),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z621,Z4059,Z621,Z621⟩,(R Z1496 u94 94),Z2345,Z3488⟩,⟨⟨Z805,Z4143,Z805,Z805⟩,Z1754,Z2630,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,Z1799,Z2676⟩,⟨⟨Z262,(R Z3909 u112 112),Z262,Z262⟩,(R u21 Z1050 21),Z1958,(R u121 Z2935 121)⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R u57 Z1245 57),(R Z2218 u75 75),(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z694,Z4083,Z694,Z694⟩,Z1574,(R u63 Z2392 63),Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z934 u81 81),Z1830,(R u120 Z2692 120)⟩,⟨⟨Z335,Z3928,Z335,Z335⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z3041 121)⟩,⟨⟨(R u11 Z516 11),(R Z4025 u112 112),(R u11 Z516 11),(R u11 Z516 11)⟩,(R Z1313 u58 58),(R Z2271 u112 112),Z3351⟩,⟨⟨Z770,Z4107,Z770,Z770⟩,(R (R Z1653 u92 92) u94 94),(R u57 Z2490 57),Z3589⟩⟩,⟨⟨⟨Z147,Z3840,Z147,Z147⟩,Z972,(R u37 Z1873 37),(R u120 Z2792 120)⟩,⟨⟨Z402,Z3947,Z402,Z402⟩,Z1154,(R Z2059 u112 112),(R u121 Z3137 121)⟩,⟨⟨(R u11 Z566 11),Z4044,(R u11 Z566 11),(R u11 Z566 11)⟩,(R (R Z1391 u75 75) u92 92),(R u101 Z2320 101),Z3439⟩,⟨⟨Z790,Z4127,Z790,Z790⟩,Z1724,Z2586,Z3652⟩⟩,⟨⟨⟨Z173,Z3883,Z173,Z173⟩,Z1012,(R u37 Z1906 37),(R u120 Z2889 120)⟩,⟨⟨Z470,Z3967,Z470,Z470⟩,(R u120 Z1215 120),(R (R Z2140 u44 44) u58 58),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R Z640 u5 5),Z4065,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1511,Z2361,Z3508⟩,⟨⟨Z811,Z4149,Z811,Z811⟩,Z1761,Z2644,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,Z1809,(R u120 Z2680 120)⟩,⟨⟨Z287,Z3913,Z287,Z287⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z499,Z4003,Z499,Z499⟩,(R u121 Z1268 121),(R Z2222 u75 75),Z3321⟩,⟨⟨Z706,Z4087,Z706,Z706⟩,Z1585,Z2421,Z3563⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3792,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z944,(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z346,Z3932,Z346,Z346⟩,(R u85 Z1108 85),Z2020,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u11 Z520 11),Z4031,(R u11 Z520 11),(R u11 Z520 11)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u37 Z2278 37),Z3384⟩,⟨⟨(R Z776 u75 75),Z4112,(R Z776 u75 75),(R Z776 u75 75)⟩,(R (R Z1657 u92 92) u128 128),Z2541,Z3601⟩⟩,⟨⟨⟨Z151,Z3859,Z151,Z151⟩,(R Z984 u81 81),(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3951,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u85 Z1168 85),(R u57 Z2074 57),Z3158⟩,⟨⟨Z604,Z4051,Z604,Z604⟩,(R u21 Z1452 21),Z2330,Z3452⟩,⟨⟨Z794,(R Z4133 u112 112),Z794,Z794⟩,Z1729,(R Z2592 u122 122),Z3658⟩⟩,⟨⟨⟨Z177,Z3892,Z177,Z177⟩,Z1018,(R u37 Z1910 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z474,(R Z3972 u112 112),Z474,Z474⟩,Z1219,Z2154,(R u63 Z3231 63)⟩,⟨⟨Z648,Z4069,Z648,Z648⟩,Z1519,Z2373,Z3514⟩,⟨⟨(R Z825 u112 112),Z4157,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1771,Z2649,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,Z925,Z1814,(R u120 Z2684 120)⟩,⟨⟨(R Z298 u69 69),Z3919,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,(R u37 Z1973 37),(R u121 Z2943 121)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,(R u121 Z1280 121),Z2257,Z3327⟩,⟨⟨(R Z720 u94 94),Z4097,(R Z720 u94 94),(R Z720 u94 94)⟩,(R Z1603 u127 127),(R (R Z2433 u112 112) u127 127),Z3569⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,Z1859,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z366,Z3937,Z366,Z366⟩,(R u21 Z1130 21),Z2029,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u11 Z525 11),Z4036,(R u11 Z525 11),(R u11 Z525 11)⟩,Z1341,(R u37 Z2291 37),Z3422⟩,⟨⟨Z780,Z4117,Z780,Z780⟩,(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58),Z3613⟩⟩,⟨⟨⟨Z157,Z3864,Z157,Z157⟩,Z990,(R u101 Z1892 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z440 65),Z3955,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1180,(R u121 Z2093 121),Z3192⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4055,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1470,Z2340,Z3467⟩,⟨⟨Z800,(R Z4138 u112 112),Z800,Z800⟩,Z1749,(R Z2615 u59 59),Z3666⟩⟩,⟨⟨⟨Z182,Z3900,Z182,Z182⟩,(R Z1036 u92 92),(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z478,Z3978,Z478,Z478⟩,(R u120 Z1223 120),(R Z2166 u122 122),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R Z668 u69 69),Z4073,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1558,(R Z2379 u112 112),Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2656,Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
