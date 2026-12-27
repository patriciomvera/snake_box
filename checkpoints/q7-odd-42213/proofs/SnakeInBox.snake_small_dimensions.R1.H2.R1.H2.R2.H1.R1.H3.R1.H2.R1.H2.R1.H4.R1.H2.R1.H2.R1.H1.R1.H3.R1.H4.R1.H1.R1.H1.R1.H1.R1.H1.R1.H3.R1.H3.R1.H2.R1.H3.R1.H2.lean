import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2732400 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087604776) (lf 286725) (lf 286725)) (lf 483373) (lf 15906480325) (lf 16577650871)) (node (node (lf 112710479093893) (lf 16913031292) (lf 112710479093893) (lf 112710479093893)) (lf 12953460881) (lf 119311441649815) (lf 3473689)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 123710025179297) (lf 3293515)) (node (lf 811043) (lf 1630279) (lf 15638012073) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 14966972615) (lf 8389615677)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 1387141674136125476) (lf 16711885001) (lf 3457321)) (node (lf 103914654638235) (lf 69823350956091) (lf 13134568224772871192612) (lf 3318163)) (node (lf 99517413499013) (lf 7896134315035445444742) (lf 16980484325) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 15772074038) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 15101206735) (lf 8523817025)) (node (node (lf 237573) (lf 136354877866086) (lf 237573) (lf 237573)) (lf 12953510057) (lf 1826911) (lf 3473717)) (node (lf 7010483411371519295630) (lf 105015642808479) (lf 9076870068535266394310) (lf 3260781)) (node (lf 88858040197222780681601030) (lf 8560262142083443769540) (lf 16040960209) (lf 92369580261406))) (node (node (node (lf 40134926016521) (lf 13422362691) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 1728659) (lf 3326211)) (node (lf 47832446984211) (lf 12685107379) (lf 123710025162959) (lf 3522881)) (node (lf 6510092321) (lf 1728707) (lf 66527500509225) (lf 3449251)) (node (lf 10920688686960707141640) (lf 1925325) (lf 1666398938913718322) (lf 12214255651)))) (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 876591) (lf 1695823) (lf 16712130793)) (node (node (lf 918828892453707908) (lf 123158724870216) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 9076798002144061571222) (lf 3522845)) (node (lf 102815008792731) (lf 106115557138605) (lf 123709957996704) (lf 3211601)) (node (lf 55528357437477) (lf 47833655336967) (lf 893035) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 14966972559) (lf 139105000063164)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 8255152219) (lf 3244331)) (node (lf 103364831715468) (lf 69823350956063) (lf 1062977070778040516) (lf 3375461)) (node (lf 1026919682631073957) (lf 40136939708425) (lf 16980484269) (lf 105563585773596))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 15101206733) (lf 8389402689)) (node (node (lf 1243022086335774724) (lf 16644923512) (lf 1243022086335774724) (lf 1243022086335774724)) (lf 16711688373) (lf 69825498701911) (lf 3408183)) (node (lf 8191210140077751713934) (lf 12953575613) (lf 9076870068535266164902) (lf 3211631)) (node (lf 96218610196615) (lf 647245) (lf 15906513073) (lf 10603749406))) (node (node (node (lf 110512261111943) (lf 15033172035) (lf 110512261111943) (lf 110512261111943)) (lf 35737416572945) (lf 14497235140) (lf 3514795)) (node (lf 100615985488019) (lf 12550824091) (lf 122609976598687) (lf 3293509)) (node (lf 123705863954589) (lf 55530236715013) (lf 16712016103) (lf 3187075)) (node (lf 10920940892388331913224) (lf 1794243) (lf 2056419) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 6375989319) (lf 8389615675)) (node (node (lf 96216999387271) (lf 136352864600136) (lf 96216999387271) (lf 96216999387271)) (lf 12282405043) (lf 15101272279) (lf 3326241)) (node (lf 120409073901723) (lf 139101174472877) (lf 6913040483) (lf 3473751)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 1958123) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 105565330604086) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 53331750412361) (lf 8523735135)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146124410372118) (lf 14967070875) (lf 3391789)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 1062977070777794724) (lf 3359079)) (node (lf 1368103) (lf 12101532526851584983048) (lf 69826438291535) (lf 123155772080156))) (node (node (node (lf 2751537159) (lf 123158187999296) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 15101206673) (lf 3162371)) (node (node (lf 5838659603) (lf 1925246) (lf 5838659603) (lf 5838659603)) (lf 136352328237236) (lf 69825364451415) (lf 3522871)) (node (lf 2214846481) (lf 869299194305052832) (lf 57731273498697) (lf 3482023)) (node (lf 100617059360903) (lf 745551) (lf 130857723101360) (lf 125354929586206))) (node (node (node (lf 900812294115631236) (lf 15435874371) (lf 900812294115631236) (lf 900812294115631236)) (lf 106114751783057) (lf 1769668) (lf 3211535)) (node (lf 118208171532423) (lf 68723570860085) (lf 1843297) (lf 3375433)) (node (lf 106113677893777) (lf 13758963909) (lf 136904835915945) (lf 3416479)) (node (lf 11342749833) (lf 5436448837) (lf 1859763) (lf 1925155)))) (node (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14027448519) (lf 16980598971)) (node (node (lf 113811198713999) (lf 125358687682646) (lf 113811198713999) (lf 113811198713999)) (lf 12282388627) (lf 136904298930391) (lf 3227943)) (node (lf 4093911069) (lf 139100905906333) (lf 59930162274341) (lf 3162463)) (node (lf 88255274378863047984037892) (lf 118210990497927) (lf 68726792429645) (lf 136349106503696))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 12396576851988690042896) (lf 8523849849)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 9076653868811560468630) (lf 53332555816989) (lf 3260721)) (node (lf 105014166282395) (lf 106115691372719) (lf 13208337187768711561254) (lf 3539303)) (node (lf 56628540153895) (lf 119311039013063) (lf 16040911055) (lf 136349911810076))) (node (node (node (lf 2751537157) (lf 15772155968) (lf 2751537157) (lf 2751537157)) (lf 16040452263) (lf 5839151123) (lf 3252619)) (node (lf 3691175943) (lf 1531963) (lf 105785658228184424664121374) (lf 3326269)) (node (lf 4362346525) (lf 680003) (lf 57731273269289) (lf 3252619)) (node (lf 1384489) (lf 12175328519692063703106) (lf 1007699) (lf 138549069316126))) (node (node (node (lf 86321394720901) (lf 1925315) (lf 86321394720901) (lf 86321394720901)) (lf 12953460909) (lf 1540282755446358038) (lf 3522833)) (node (lf 153933775552520) (lf 68723570810909) (lf 6510321697) (lf 3539273)) (node (lf 864779649745649808) (lf 15369609413) (lf 136904835899593) (lf 3178881)) (node (lf 15637815465) (lf 7315628109) (lf 16712130775) (lf 98967321215016))))) (node (node (node (node (node (lf 548869) (lf 109962437656616) (lf 548869) (lf 548869)) (lf 876589) (lf 13758931085) (lf 1117028512710705334)) (node (node (lf 112711552966797) (lf 1032259) (lf 112711552966797) (lf 112711552966797)) (lf 7084346957107568115856) (lf 135804250415255) (lf 3490073)) (node (lf 10404369013426366930962) (lf 139101174472891) (lf 123709958062288) (lf 3342667)) (node (lf 1351717) (lf 47834058006599) (lf 136904835670185) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 125356405981236) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 16040714439) (lf 14020088513050138345532)) (node (node (lf 44533509529617) (lf 138552827412566) (lf 44533509529617) (lf 44533509529617)) (lf 12685058213) (lf 136904298930377) (lf 3506473)) (node (lf 87971467575436) (lf 35738356211743) (lf 13134568226422339960868) (lf 3490145)) (node (lf 125906229502117) (lf 8486466154191170060422) (lf 15906676941) (lf 92369446043676))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 14027448465) (lf 8523620417)) (node (node (lf 434205) (lf 138553901154406) (lf 434205) (lf 434205)) (lf 16711688375) (lf 53332690034775) (lf 3506485)) (node (lf 8191210140627843104918) (lf 1581121) (lf 9076870068535266394278) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 16040960177) (lf 98966650126366))) (node (node (node (lf 4899282953) (lf 13423370312) (lf 4899282953) (lf 4899282953)) (lf 26941189333009) (lf 14698602707) (lf 3350935)) (node (lf 47830836371463) (lf 12685107355) (lf 123710025162911) (lf 3547567)) (node (lf 87046201075363972919820304) (lf 1859779) (lf 15638257893) (lf 3473785)) (node (lf 10920940892388331929636) (lf 1695939) (lf 2056439) (lf 12885426211)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 5436465223) (lf 16712130777)) (node (node (lf 9961593105863934074886) (lf 125357748158536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3557187603) (lf 9076770979996205891734) (lf 3359007)) (node (lf 120407194837147) (lf 106115557138589) (lf 1013431976446263456) (lf 3293521)) (node (lf 29139809902597) (lf 56629748359175) (lf 909419) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 136351522422836) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 16040714383) (lf 16980590780)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638307581975) (lf 6241869851) (lf 3260715)) (node (lf 1302559) (lf 34638576148511) (lf 1062977070778040484) (lf 3391845)) (node (lf 1026915284316102788) (lf 57729259986953) (lf 139104127590573) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 14027432081) (lf 8120967233)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 16711590057) (lf 53332690001951) (lf 3424567)) (node (lf 1318945) (lf 12953575601) (lf 9076870067985174806694) (lf 3244399)) (node (lf 127005338443943) (lf 630851) (lf 130857723298000) (lf 109961766567966))) (node (node (node (lf 110512261111941) (lf 15033983072) (lf 110512261111941) (lf 110512261111941)) (lf 11215908654132681342992) (lf 1769682) (lf 3547567)) (node (lf 118208171532435) (lf 16845856923) (lf 1008928926708973774) (lf 3342661)) (node (lf 106113677910161) (lf 55530505150469) (lf 15638257865) (lf 3219847)) (node (lf 92919941079177) (lf 1925339) (lf 2056403) (lf 15033172003)))) (node (node (node (node (lf 106662426886276) (lf 11275321384) (lf 106662426886276) (lf 106662426886276)) (lf 1532079) (lf 7449731143) (lf 8523833403)) (node (node (lf 113809185431687) (lf 138551887888456) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 14564384969) (lf 3178789)) (node (lf 837756402579759250) (lf 139101174472861) (lf 15504023779) (lf 3490135)) (node (lf 55528357404677) (lf 98531217821735768159698950) (lf 1925347) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 53331750395977) (lf 8523735103)) (node (node (lf 1204243) (lf 15033417824) (lf 1204243) (lf 1204243)) (lf 1396149973036613654) (lf 14698569883) (lf 3178801)) (node (lf 86441664369572614550765582) (lf 96114251527134608856825886) (lf 1892455) (lf 3408231)) (node (lf 30239724216359) (lf 12101532530700077023240) (lf 69826438291503) (lf 125354795368476))) (node (node (node (lf 4899020807) (lf 125357211287616) (lf 4899020807) (lf 4899020807)) (lf 12819243183) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 2080563207) (lf 138555109113976) (lf 2080563207) (lf 2080563207)) (lf 136351657132200) (lf 52232909938719) (lf 3391803)) (node (lf 4362346527) (lf 1597507) (lf 57731273498665) (lf 3391859)) (node (lf 127005875364007) (lf 876623) (lf 130857454665904) (lf 126454441230366))) (node (node (node (lf 24740957921293) (lf 15436636262) (lf 24740957921293) (lf 24740957921293)) (lf 12953460911) (lf 1761367) (lf 3260687)) (node (lf 118209782145159) (lf 35738221977645) (lf 6510338129) (lf 3408201)) (node (lf 123705863938193) (lf 125907840344261) (lf 16712016101) (lf 3383707)) (node (lf 15637749925) (lf 7315529805) (lf 1728691) (lf 16643981347)))) (node (node (node (node (lf 106501) (lf 13087703092) (lf 106501) (lf 106501)) (lf 3288703013) (lf 14966989007) (lf 16846119099)) (node (node (lf 96217938911367) (lf 126458199326806) (lf 96217938911367) (lf 96217938911367)) (lf 837769598330101906) (lf 136903762043081) (lf 3309863)) (node (lf 6241394717) (lf 7084401006900703232156) (lf 13134568226422340206660) (lf 3211615)) (node (lf 125905692598437) (lf 127007083520135) (lf 68726792429613) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 12396644407632502292496) (lf 8523849825)) (node (node (lf 945853788618670227) (lf 138553766936676) (lf 945853788618670227) (lf 945853788618670227)) (lf 12953510069) (lf 53332555702301) (lf 3326257)) (node (lf 122606352326807) (lf 106115691372703) (lf 128108608413863) (lf 3178861)) (node (lf 56627600613383) (lf 119311039013061) (lf 16040911023) (lf 138548935098396))) (node (node (node (lf 4899020805) (lf 136352327729216) (lf 4899020805) (lf 4899020805)) (lf 16040583343) (lf 6107586579) (lf 3260675)) (node (lf 5838659591) (lf 4228358203) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 6509830173) (lf 811075) (lf 66527500738633) (lf 3375481)) (node (lf 26940786663461) (lf 1695949) (lf 811091) (lf 10604232734))) (node (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 11879686289) (lf 1540278906820018198) (lf 3277077)) (node (lf 17044376608787) (lf 95509714830349899919622172) (lf 6510223393) (lf 3162443)) (node (lf 303139) (lf 13758931077) (lf 136904835899561) (lf 3211649)) (node (lf 15637749897) (lf 100344827939109294114897932) (lf 16712130743) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385059) (lf 15906480269) (lf 2039929)) (node (node (lf 918828891648401540) (lf 1597566) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 9076798002144061571270) (lf 3522841)) (node (lf 10404369013426501148690) (lf 139100906021045) (lf 1013431976446263456) (lf 3391821)) (node (lf 29140078370853) (lf 56630151028807) (lf 9150634525732254580904) (lf 100065222246416))) (node (node (node (lf 13221568645) (lf 126455917625396) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 13893165199) (lf 139105067180221)) (node (node (lf 82209907356971112272592904) (lf 14362329174) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 103366241173668) (lf 1117015867454570696) (lf 3522857)) (node (lf 103364831715482) (lf 69823350956087) (lf 128108474179749) (lf 3514795)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 15906676909) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 123709085556937) (lf 8389599329)) (node (node (lf 434181) (lf 15436071014) (lf 434181) (lf 434181)) (lf 16711606441) (lf 53332690034719) (lf 3522869)) (node (lf 8191210140627843104910) (lf 4362592305) (lf 8781695141208057757862) (lf 3342701)) (node (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 15906709713) (lf 100066161770526))) (node (node (node (lf 92918464454791) (lf 14362001475) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605737) (lf 14430134419) (lf 3416479)) (node (lf 47832447049751) (lf 12819325107) (lf 123710025097375) (lf 3195205)) (node (lf 88521357631633) (lf 1613893) (lf 136904835916005) (lf 3506553)) (node (lf 10920940888539839889416) (lf 1794255) (lf 2023651) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 6376005711) (lf 136905708339416)) (node (node (lf 9961593105864873598982) (lf 126457259802696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959873587) (lf 9076798002144061472918) (lf 3490079)) (node (lf 120409073885339) (lf 139101174472885) (lf 123709555343520) (lf 3359063)) (node (lf 55528894308389) (lf 56630687948871) (lf 876643) (lf 109960827043856))) (node (node (node (lf 882795696314450053) (lf 138550545711156) (lf 882795696314450053) (lf 882795696314450053)) (lf 12685025453) (lf 8781650092566125265038) (lf 139105000063164)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149973036711974) (lf 6376087635) (lf 3309867)) (node (lf 52231030448159) (lf 69823216705591) (lf 1044961022799544484) (lf 3457381)) (node (lf 1026919682362613892) (lf 12101532530700077023300) (lf 9298226494919463764140) (lf 109961632350236))) (node (node (node (lf 7305658333200028598407) (lf 109964048269376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 15101206729) (lf 1729451534465105984)) (node (node (lf 2080563219) (lf 16913358972) (lf 2080563219) (lf 2080563219)) (lf 16711688361) (lf 53332689936415) (lf 3473719)) (node (lf 2214846493) (lf 12953559217) (lf 1908841) (lf 3285391)) (node (lf 127005875314855) (lf 745549) (lf 130857723297968) (lf 117658348077086))) (node (node (node (lf 900812293645844612) (lf 15301640259) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751783081) (lf 14497235140) (lf 3383707)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 1008928926708908190) (lf 3227975)) (node (lf 123705863954577) (lf 11953832472922519257092) (lf 15638257833) (lf 3375485)) (node (lf 11879653543) (lf 1053962173398220994) (lf 2056371) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 5302181903) (lf 8255135803)) (node (node (lf 96217938927759) (lf 13422805064) (lf 96217938927759) (lf 96217938927759)) (lf 12148170899) (lf 16711885015) (lf 3309861)) (node (lf 981886983818403986) (lf 139100905971885) (lf 1053968771944571074) (lf 3539287)) (node (lf 55528894275589) (lf 127007486189767) (lf 2056427) (lf 9664552976))) (node (node (node (lf 2617368583) (lf 13087719478) (lf 2617368583) (lf 2617368583)) (lf 15906218149) (lf 44535388905489) (lf 8523604031)) (node (node (lf 188435) (lf 126459138850916) (lf 188435) (lf 188435)) (lf 12819292327) (lf 16846119067) (lf 3211569)) (node (lf 86441664369572064459407374) (lf 106115691405495) (lf 13208364209916567371846) (lf 3457383)) (node (lf 56628003282983) (lf 12101532530700077006856) (lf 13503516619794991923246) (lf 126454307012636))) (node (node (node (lf 40134925950983) (lf 126456722931776) (lf 40134925950983) (lf 40134925950983)) (lf 12819226791) (lf 1728595) (lf 3195139)) (node (node (lf 3691241495) (lf 16644030584) (lf 3691241495) (lf 3691241495)) (lf 136352328237224) (lf 69825364418639) (lf 3440955)) (node (lf 6509830175) (lf 565315) (lf 66527500755017) (lf 3506547)) (node (lf 127005338427527) (lf 745539) (lf 129757943038128) (lf 15771877406))) (node (node (node (lf 42333143965709) (lf 876611) (lf 42333143965709) (lf 42333143965709)) (lf 11879702673) (lf 52232641372183) (lf 3326223)) (node (lf 963857191810515078) (lf 68723839311925) (lf 6510338081) (lf 3457353)) (node (lf 123708011454621) (lf 15369576645) (lf 15638241481) (lf 3441023)) (node (lf 128104447385737) (lf 6241755205) (lf 1126035161941164210) (lf 16912449571)))) (node (node (node (node (lf 303109) (lf 109963242962996) (lf 303109) (lf 303109)) (lf 4094042157) (lf 16040730831) (lf 1135045110511911098)) (node (node (lf 113811198828687) (lf 14362173526) (lf 113811198828687) (lf 113811198828687)) (lf 1482805) (lf 15101272265) (lf 3375401)) (node (lf 6241361933) (lf 1564735) (lf 13134568226422340206628) (lf 3244383)) (node (lf 125906229469349) (lf 127008023109831) (lf 13429720636300764741676) (lf 9664708624))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 123709085573321) (lf 8523849793)) (node (node (lf 237587) (lf 15301853284) (lf 237587) (lf 237587)) (lf 12282405033) (lf 68725718491165) (lf 3375413)) (node (lf 122606352326799) (lf 106115691307167) (lf 127008828350631) (lf 3195245)) (node (lf 56628540203047) (lf 128107668906181) (lf 16040714415) (lf 10470015004))) (node (node (node (lf 2751602697) (lf 138551351017536) (lf 2751602697) (lf 2751602697)) (lf 16040452239) (lf 1761491) (lf 3285391)) (node (lf 5838921751) (lf 4094124083) (lf 123710025195735) (lf 3350935)) (node (lf 4362346513) (lf 1614019) (lf 66527500738601) (lf 3408249)) (node (lf 26940786663433) (lf 1679555) (lf 811059) (lf 11274616867))) (node (node (node (lf 112710479126669) (lf 16644595832) (lf 112710479126669) (lf 112710479126669)) (lf 12953460905) (lf 1540282755446259734) (lf 3375385)) (node (lf 32437673631771) (lf 95509714830349899516968988) (lf 12986944728738600452128) (lf 3195211)) (node (lf 319523) (lf 15369543813) (lf 16712016073) (lf 86871082516496)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 16577781975) (lf 105564391079976))))) (node (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 483375) (lf 1062963875027648652) (lf 25233924200)) (node (node (lf 918828892453732493) (lf 117661166649416) (lf 918828892453732493) (lf 918828892453732493)) (lf 3691421747) (lf 8191327264458147414166) (lf 3244315)) (node (lf 87421711769747) (lf 139100906021021) (lf 123709958062240) (lf 3178833)) (node (lf 24741763391493) (lf 56630687899719) (lf 1925227) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 16040845519) (lf 16980590828)) (node (node (lf 82209907429036952849072136) (lf 125359358771296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1499191) (lf 1794139) (lf 3162411)) (node (lf 103364630364300) (lf 69823350956079) (lf 130307497435301) (lf 3539297)) (node (lf 810742502202318980) (lf 1646665) (lf 16980484301) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 12214845494) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 14027432137) (lf 8389599297)) (node (node (lf 3557007365) (lf 16643981419) (lf 3557007365) (lf 3557007365)) (lf 12953493673) (lf 53332690001999) (lf 3359031)) (node (lf 8191210140627843072142) (lf 11806208975238779502624) (lf 9076843046387410583718) (lf 3162479)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 15906709681) (lf 105563719991326))) (node (node (node (lf 110510650499207) (lf 14362894422) (lf 110510650499207) (lf 110510650499207)) (lf 26941055115281) (lf 14564352197) (lf 3482023)) (node (lf 47832446984199) (lf 12819325083) (lf 122610245099679) (lf 3227973)) (node (lf 106113677910173) (lf 55530505183301) (lf 128108608659625) (lf 3539321)) (node (lf 10920940892388331929608) (lf 1925327) (lf 2023635) (lf 13422362659)))) (node (node (node (node (lf 1597575) (lf 136350717116456) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 7449747535) (lf 8523849851)) (node (node (lf 87420906365063) (lf 15772221512) (lf 87420906365063) (lf 87420906365063)) (lf 3691405331) (lf 9076798001593970114710) (lf 3522847)) (node (lf 120407194820755) (lf 106115557073053) (lf 1859683) (lf 3408215)) (node (lf 55528088969221) (lf 56630687883271) (lf 1941739) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 12080627764) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 1712209) (lf 16980476092)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396149973036711958) (lf 6376087579) (lf 3326251)) (node (lf 52228882882575) (lf 69823216672815) (lf 1062975421309026468) (lf 3539301)) (node (lf 1026919682631049348) (lf 12101424440460528091144) (lf 1957999) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 14027399313) (lf 1729450434685042752)) (node (node (lf 3691175955) (lf 1032299) (lf 3691175955) (lf 3691175955)) (lf 105565331554472) (lf 69825498701855) (lf 3506487)) (node (lf 53328528793629) (lf 12953559201) (lf 66527500755045) (lf 3342703)) (node (lf 127004935774343) (lf 647235) (lf 1071986469257216176) (lf 123155906297886))) (node (node (node (lf 900812294115631238) (lf 15302418532) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702697) (lf 1720516) (lf 3244301)) (node (lf 100615985488007) (lf 1548349) (lf 1004422578034032798) (lf 3342663)) (node (lf 123708011454623) (lf 11953940561512599404548) (lf 136904835915977) (lf 3391869)) (node (lf 11879653541) (lf 1679437) (lf 1859795) (lf 15435874339)))) (node (node (node (node (lf 73733) (lf 105565196386356) (lf 73733) (lf 73733)) (lf 128655344124076) (lf 7449862223) (lf 16980599003)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 12550856883) (lf 123709622509769) (lf 3211559)) (node (lf 981886983952621714) (lf 139100905971869) (lf 1876069) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 127008023060679) (lf 1941613) (lf 15771762704))) (node (node (node (lf 4764852231) (lf 109963377180726) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 53331750363153) (lf 14093884496544365527102)) (node (node (lf 12013756563) (lf 15772450916) (lf 12013756563) (lf 12013756563)) (lf 12282290327) (lf 1126021967331868826) (lf 3244337)) (node (lf 88521357615247) (lf 106115691405471) (lf 13208364209916567371814) (lf 3506535)) (node (lf 30239321546759) (lf 114912455614661) (lf 13503584176538449985582) (lf 15771861020))) (node (node (node (lf 22541129293829) (lf 12885778496) (lf 22541129293829) (lf 22541129293829)) (lf 11745419407) (lf 6107619411) (lf 3227907)) (node (node (lf 5838725143) (lf 16912466044) (lf 5838725143) (lf 5838725143)) (lf 136352328220840) (lf 69825364418591) (lf 3195197)) (node (lf 2214830097) (lf 581699) (lf 66527500754985) (lf 3539315)) (node (lf 819750800968704134) (lf 876635) (lf 1007715) (lf 136350046027806))) (node (node (node (lf 9887797121271134789636) (lf 1925187) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686313) (lf 1540282755446358086) (lf 3490065)) (node (lf 270359) (lf 68723570810925) (lf 6510321745) (lf 3490121)) (node (lf 123708011454609) (lf 13490495621) (lf 15638241449) (lf 3539327)) (node (lf 11879653513) (lf 7315497029) (lf 16712130791) (lf 1032227)))) (node (node (node (node (lf 565253) (lf 117659824472116) (lf 565253) (lf 565253)) (lf 3288702989) (lf 14027448463) (lf 2072701)) (node (node (lf 927837191354310790) (lf 15772336214) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074917) (lf 16711950553) (lf 3408169)) (node (lf 85837127663781805736280076) (lf 35738356244535) (lf 13134550210374361710628) (lf 3277151)) (node (lf 125905424130181) (lf 127008023044231) (lf 13429788191944845393964) (lf 86871887822876))) (node (node (node (lf 9597689991) (lf 12214689846) (lf 9597689991) (lf 9597689991)) (lf 3288719399) (lf 14027448521) (lf 8523817057)) (node (node (lf 434195) (lf 15772467302) (lf 434195) (lf 434195)) (lf 16711606453) (lf 12839492372788972978204) (lf 3391797)) (node (lf 122606218076311) (lf 105015911309471) (lf 131407143297191) (lf 3244397)) (node (lf 56628540137479) (lf 119310502109321) (lf 1076488969238724782) (lf 10603487262))) (node (node (node (lf 4899086345) (lf 12885934144) (lf 4899086345) (lf 4899086345)) (lf 8781505959783715618958) (lf 1794259) (lf 3293443)) (node (lf 47830836371475) (lf 94905178124558541550665754) (lf 123710025195679) (lf 3506497)) (node (lf 6509830161) (lf 1630403) (lf 57731139051561) (lf 3424633)) (node (lf 26940786647049) (lf 1794253) (lf 679987) (lf 12080021539))) (node (node (node (lf 95118293049477) (lf 16912449603) (lf 95118293049477) (lf 95118293049477)) (lf 11879653521) (lf 12617996332616565440534) (lf 3408153)) (node (lf 50029859676187) (lf 106115557187765) (lf 123710025179345) (lf 3244363)) (node (lf 417827) (lf 8412634141899923931268) (lf 16712016041) (lf 9663963152)) (node (lf 368675) (lf 15906513101) (lf 16577781943) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1caa46cc38708ed 0x1c3423e472b8ee2 0x236e07c867d0cda 0x100c04248dd8996) (w 0x1c363b9870c91bf 0xec423e88e18de2 0xac2471c3870ab2 0x1cd436785390bba)) (q (w 0x1c4438986670cd2 0xe1c2ac81b908fa 0x19a63b986c68ccf 0x1dc43b748e58cfa) (w 0xcbc0d982ac8edf 0x1a4c35481990416 0x194432b86530cb2 0x24c0554199800a))) (q (q (w 0x11aa049c3ed0112 0x1c3433e48e788be 0x23a602f80f908f2 0x23ae27284df07d9) (w 0x11aa476c5df08f1 0x23c631388ef8bd6 0x23ce0728287055d 0x121e24385e70919)) (q (w 0x123614c82970229 0x22c442e816f0fb1 0xcdc19e821691eb 0x23de2888534866f) (w 0x23e641584a11039 0x23ee42d84a11099 0x22bc3eb816f10b5 0x23fe3b586fc91fb)))) (q (q (q (w 0x1c5e38b874d0e81 0x1d0639a87510e21 0x14a2480c6690d79 0x1c9439149038b42) (w 0x24161cb848a8e47 0x19ca483c37108d1 0x73c026465d8cba 0x73e2a788a6809b)) (q (w 0x402339c44d0789 0x91c15641018956 0x1b1c15642478496 0x1b1e226850c8497) (w 0x18ba484c5f91149 0x1c84380490b8b42 0x243610583d90d5a 0x18aa487c30d0c55))) (q (q (w 0x198c357491185de 0x117423546af8416 0x24562ee851e9227 0x85a48bc3170c55) (w 0x1dc435f49198c32 0x21f643e80129237 0x152248ec5a70c5d 0x1d7a0e6c1cd0bfe)) (q (w 0x1dcc398475f8ec2 0x1ab6356820a923f 0x1752490c4010b95 0x18aa491c5a904ee) (w 0x199436449258bc6 0x199614386bf055e 0x1a7a493c3250559 0x13aa494c6bf0ee2))))) (q (q (q (q (w 0x51c0a084210962 0x11fc335871489d7 0xdd4296492b8da2 0x24be250860c925b) (w 0x1b2a498c5f70c19 0x174a365c7750ec2 0x1d6432b476184a2 0x24ce00286a90eeb)) (q (w 0xc161828315042d 0xf6400287750dfd 0x24d614382a08eeb 0x12da49bc4c908ed) (w 0xa1c15649398216 0xc1c18c82169277 0x24f60c6851e8633 0x2ea330c6630cc1))) (q (q (w 0xa5c2fa4295852a 0x1c4e39287128cc7 0x10bc2e9493f8d9e 0x6342af851e9283) (w 0xee61dc85d29287 0x172a4a2c5a30a51 0x18324a3c5d3045e 0x24fc23e4949892a)) (q (w 0x172c4a385ac9297 0x9440f681d6929b 0x254649f82b0929f 0x132406e828708fa) (w 0x255620c85d292a7 0x9441dcc3b90742 0x12c1af82c303ae 0xee61af83b892af)))) (q (q (q (w 0x256602581d704a2 0x52c0aa84eb0f8d 0x35c46e44eb89e2 0x1fe43e1806311bb) (w 0x1bde39286f692b7 0x18ec4aec64910bd 0x17dc306853f12ae 0x7b41dc49578a76)) (q (w 0x183429f804b12ae 0x1a124abc53b0bee 0x25244ab46858cd6 0x3e24abc53b0bee) (w 0x195c002495f8196 0x19b412546578cb2 0x196602e879c8497 0xd42336c2c3108d))) (q (q (w 0x16b212ac25504a2 0x25862e685d307fe 0x3e24b1c55f0761 0x18c4b1496580ba) (w 0x1a9633586a492c7 0x85a368c66b0da1 0x19ac36249678396 0x1b16499820a8cd7)) (q (w 0xab2354c6a90415 0x18c1d849338bba 0x1bfe37f83d892d3 0x198a17fc2ff042d) (w 0x7b410b81d70c32 0x198e2e9894704a2 0x19fa4b5c5a10a55 0x1bca35fc6bf0ee2)))))) (q (q (q (q (q (w 0x8c036496d8e56 0x1bd63a886f480db 0x2dc14d496f8d02 0x25c603c8128816f) (w 0x14aa4b9c2850549 0x35415945ab8b56 0x25de32187fc92eb 0x25e60b0815b0f51)) (q (w 0x124bdc8e501f1 0x25d2328c6530ca2 0x1d4435046538662 0x25464a8847a8d43) (w 0x21724bec0dd050e 0x36407c497f8c86 0x260e0aa88dc9303 0xaca4c2c29705d9))) (q (q (w 0xb0c41c49878646 0x35c3e24989909e 0x256624a89589317 0xd7c4c6c4a10741) (w 0x25564aa8949131f 0x14fc0e581d312b1 0x256629d85f70c1a 0xc6417182390635)) (q (w 0x18324c8c62b0c4e 0x1e7a1dcc4730772 0x18c46e89938186 0x30c3d6495b92b6) (w 0xc644ad88f9132b 0x17ac4c8862b0292 0x75c15a82b70cc6 0x190c409495b82c2)))) (q (q (q (w 0x109420c842112b6 0xe041af83a107ce 0x1814250804b08e6 0x75c15f860d0a7a) (w 0x14fc29d804b12b2 0x26440a4495b8bee 0x198c46e85eb0f8e 0x109420c842109d6)) (q (w 0x1ff425080630742 0xad44ad88fb10b2 0x18140eb82bf056e 0x14fc025838106be) (w 0x14ec2fb860d0a7a 0xee2275c47312b2 0x14fc02584eb03da 0x25521dcc53b0bee))) (q (q (w 0x183429f804b03da 0x1eba0f6c53b0bee 0x18ac18c84eb8186 0x207c20c86630bd6) (w 0xafc24a898f113e 0x25641dc81ed03ae 0x183429e853f0096 0xac20f6c53b0bee)) (q (w 0x255430643b9850e 0x17dc0f682c3129e 0x7b629f853b0096 0x14f623d85df0561) (w 0x3e2331c37d0a59 0xafc0eb495580c6 0x256602582cb12b2 0x256e0c6855f03c9))))) (q (q (q (q (w 0x254e45189531089 0x4a24c7c1070249 0x25bc07c407f80fe 0x2646031895a92df) (w 0x235a05dc1070175 0x1eea083c1b112a6 0x51c0b289538186 0x251c46e82830fb2)) (q (w 0x217403181610ba6 0xb0c15a82b71022 0x224c08382c503a6 0xe544ab882d1146) (w 0x108420c8425073a 0x7b429f853b0702 0x25244c6410792b2 0x41c0f6c35f0c1a))) (q (q (w 0x41e29d804b0bee 0x492141c7730d39 0xba42fa42b78216 0x23fc38d442585d6) (w 0xbfa46ec4db07b2 0x128c30642ff8612 0x23fe24f89308613 0x14ee29d81071166)) (q (w 0x11c24a3c49f0c19 0x1174236495786ca 0x26362ee851c92b3 0x265e2e983ff0b99) (w 0x266606a897b12e9 0x266e1c384d708f9 0x267623d85db0a69 0x17dc2b285130a8d)))) (q (q (q (w 0x2400380f4933f 0x268603d812881eb 0x180407684650915 0x18c02e878c88cb) (w 0xc3446682fe8f1b 0xc0418782169347 0x269e1b2852e934b 0xec2372c76b0dc9)) (q (w 0x8cc09449a992da 0x26b622683c69357 0x1432470c8e10761 0x15f444749af888a) (w 0x20a447587c29363 0x1d4439a48eb9036 0x26ce271850a8e6b 0x26d622084e10a15))) (q (q (w 0x141a4dbc4490a19 0xa0c39849b989ba 0x1cb63a8872c8507 0x151a398c09504bd) (w 0x147a3a8c1b10702 0x155c44649bb86ca 0x168431449bd8ac2 0x27062028088937f)) (q (w 0xed2330c6610009 0x18e442349c380c2 0x271e2888536938b 0x4a2370c6e30dc1) (w 0x144429c49c9804e 0x6aa4e6c3871397 0x15ac1e249cf86ea 0xc0c10b49d1889a))))))) (q (q (q (q (q (q (w 0x144c2a049d38622 0x1a3e371868e93ab 0x20f24e8c39b13a1 0x6aa4ebc7d301ca) (w 0x237a4ecc0270466 0x165430e48df8052 0x16fe2c885be8c3b 0x14521d2c35f0749)) (q (w 0xd7c1d0436386c6 0xdfe1ae837e8743 0x16b21afc35f0745 0x17e44a443a38b1e) (w 0x2de17480b68a2b 0x1672174c5890b3d 0x5f40e0459d8b12 0x7160be81c48383))) (q (q (w 0xdba0e1c17d0385 0xd5c1c9436f86aa 0xe461ab83908727 0x16da0cbc17b032d) (w 0xd541b6459f8b16 0x16b62c585b486db 0x266a2dac5511399 0x3c04945b781ae)) (q (w 0x6660bd81988127 0x1232fc65f0009 0x196c00246558caa 0x196e353820a800b) (w 0x8a2105c6ab0415 0x1b4c16f42298d62 0xb7e36a82de8d4f 0xf62355c6fb07b1)))) (q (q (q (w 0x1c041ec46b18dfa 0xf6638183d88da7 0x17821fdc70507f5 0x1d5c2f046d58ea6) (w 0x17863aa85e08df7 0x8a2345c7730d15 0x1dc435342298ee2 0xfee3b883fa8d4f)) (q (w 0x19da36ac7710da9 0x1c9434146778e4a 0x1a36392868c8d07 0x19e2344c6e30d11) (w 0x1da438c46798dc6 0x1bf63b487468dc7 0x1aaa32dc7690cb5 0x1dac36b46ab8ed2))) (q (q (w 0x1c063b5873c8daf 0x1ac232ac76b0ca9 0x1d6434c46b18ed6 0x1b9e3ac86e68d33) (w 0x1ae2376c7590dd9 0x1d3400246b98e9a 0x82e3a6820a800b 0x1c2a374c7210dd1)) (q (w 0x1c8432f47038e42 0x1b4e39086d28cbf 0x1b6233ac6dd0ce9 0x1b7434846d98dba) (w 0x1aee36e86ba8d23 0x4a36ec8790025 0xd8400943e387c6 0xd761ae801286c3))))) (q (q (q (q (w 0x4a1a9c3530025 0xfa400943dd87ba 0x1c16400801287d3 0x4a385c86f0025) (w 0x212c009471990c6 0x1c9644080128e43 0x4a39ec8850025 0x20d4009474790ce)) (q (w 0x1d4e43980128e9b 0x4a3aac86b0025 0x1e2c00947579036 0x4600883ec8027) (w 0xfb2005c00b07d9 0x1c049400f801e 0xfb60c685228127 0x1d660c689150541))) (q (q (w 0x11c4230837706c1 0x1574445476988d6 0xdd41e3476b8ac2 0x1d623b8c44d0aea) (w 0x21f23acc91b0e56 0x2324005800f0022 0xc8c07282ae8ee7 0x20062ff85468f17)) (q (w 0x23ca40dc6d1055d 0x16041e248358662 0xe1c412484b889a 0xe2432b4863903a) (w 0x219e23c847d08b2 0xd9c03a843507f5 0x211a1fdc599097a 0x22f221ac3290646)))) (q (q (q (w 0x235a25ec8950ab6 0x140a435c6470c82 0x156c411486f8882 0x156c4494873903a) (w 0x1cb428e48799176 0xd9423748818d82 0x245614282ae910b 0x24624a4c63b11a9)) (q (w 0x8be317862b045e 0x6d60da81bb0d89 0x271a48cc0cf0cad 0x33c3ba499b8372) (w 0x5f40bd81e2939b 0x3dc48a82a493b7 0x277614782ae922b 0xaec42149df819e))) (q (q (w 0x278e2ef82ae93c3 0x19ea4f2c6190c55 0x100c04449e7800a 0x27ae06a80f893d3) (w 0x146c28e818f06d9 0x27be015837e93db 0x17b42498401054a 0x18ac317846b08de)) (q (w 0x6e429c49f188ba 0x3c008872093e7 0x6dc15849f58016 0x2c007873c93ef) (w 0x34c07c49f991a2 0x14743f649fb80a2 0x24624fec17b0302 0x354157491981b2)))))) (q (q (q (q (q (w 0x2806249891293ff 0xb6c199820b0db5 0x280e014837e8417 0x2816094846f0806) (w 0x80e101820904d5 0xb52104c0d30ee9 0x7923bac2a50522 0x1a1402880f90072)) (q (w 0x1c0435a4a078d4a 0x8841f9826b05d2 0x1aac39d82e89413 0x283602c81e49417) (w 0x1ba4135836d047e 0xba43a287430d76 0x1466110851907ee 0xd4235dc5891415))) (q (q (w 0x88435d4743866e 0x9ac32d86b28d77 0x283e00f85229417 0x27b2355c6ab0e0d) (w 0x1c2437286b106b6 0x76c15647078872 0x1b4428d85230bba 0x28463ae872b0ece)) (q (w 0x12162fe83970909 0x1baa509c22105d1 0x7c50ac36d0cc2 0x16344f64a1786aa) (w 0x1b943808a130e0e 0x1222383c4390e12 0x1cc250cc45d0926 0x77415847318682)))) (q (q (q (w 0x286e34286d101f2 0x1954507c18f141d 0x286c50ec0cf01b2 0x284c4fe89ed0bba) (w 0x1c241ea86e50e02 0x1cac3b384390e0e 0xd544b144398eba 0x1ae4101470786ae)) (q (w 0x80e26d88dd0e3e 0x211a104c20911b9 0x8fc15947098576 0x90415648dd8482) (w 0x5f40bd81e4943f 0x279e4f380c89443 0x225446285fd1431 0x211c15d885e9433))) (q (q (w 0xee01d85389447 0x2896121823f138d 0xa3432a80d91435 0x289e1358a0b0d6a) (w 0x181c28e872d0ec5 0xaec41f4a298a22 0x76c514483f90ae 0x167c1e689c71426)) (q (w 0x1d6c48f8a2509b6 0x105c29a49c78c0e 0x1b8c37e89c70822 0x9ac35a86b30e02) (w 0x181c3ad891f144a 0xdac28f46b38a22 0x1c741018657031e 0x284c508420389b6))))) (q (q (q (q (w 0x80c1aa83cb06d7 0xacc15680d90bba 0x9ac120823f13be 0x1c6c38f87010d72) (w 0x1cac3b386d109b6 0x284c50e42038eba 0x1ad414687011436 0xf341ea826b1416)) (q (w 0x284c1d989ec8d73 0x1bac37787450726 0x1b8e0ef818f0cc2 0x147c0f280630a31) (w 0x177437189ed8a3a 0x277c15982ad01b2 0x1a943688241047e 0x1bdc3ae872b0ece))) (q (q (w 0x1ae2371c6070eca 0xf541e686e307ae 0x1cac3b386b30406 0x285a101c6070eba) (w 0x63c02c85230766 0x284c06c80cf0caa 0x1ad414687011436 0xdaa1eac26b1416)) (q (w 0xecc3308a170e8a 0x1d9437b81df031e 0x27b43b386d113be 0xacc15680d90bba) (w 0x10441ea8241047e 0x80c1e483cf07a6 0x1b44352872b0dee 0x181c3b3875d0eca)))) (q (q (q (w 0x279a101c7f71446 0x7c257811f823e 0xdac082811e86d7 0x33c00f86570d0e) (w 0x148c2ee835b1436 0x1a24503872b0a3a 0x288c30387670eba 0x88410f821b043a)) (q (w 0x1fdc14e82030402 0x3e405a8660820b 0x1eea08fc1df031e 0x20ca101c30d0616) (w 0x146428e421f8576 0x177403181df0a3e 0x1a9450d872b01f2 0x181c3b3875d0d0a))) (q (q (w 0x13d40828a2301aa 0x192c322863f09e6 0xee01c803a820b 0x197400d808d0149) (w 0xdae38d871f0caa 0x271c1c983b31431 0x198439f874b0dde 0x1d9437b84c10cae)) (q (w 0x181c3b3867906d6 0x19d43a2439384c6 0x148c05282e9011a 0xe4c0c7801f0036) (w 0x99c1b584db079a 0x1cac3b3867904c6 0x2182046c6070eba 0x2862131c7071402)))))))) (q (q (q (q (q (q (q (w 0x104420b83b31336 0x3640678263011a 0x247c37b80f90196 0x1d9c3ad87650d0a) (w 0x13043fb8a230c0e 0x1d94303408d80ba 0x87c42442638d06 0x279c03a8208843f)) (q (w 0x4bc06680a50036 0x1a1433c89fb01f2 0x20fc10f86070ece 0x23402e87f7053a) (w 0x3e434287668037 0x6c06a80758c0e 0x17404684c5099a 0x192c27a84f3020a))) (q (q (w 0x235a00dc63f0c8a 0x56c42f820313e2 0x1774504851c811b 0x3e450d88dd03be) (w 0xdb2066c6850da2 0xfcc509410587e2 0x1cfc37581050a46 0x10e2082c6570cc2)) (q (w 0x77c08283cf0796 0x1d74395806300b2 0x191446b41058c0e 0xab20efc63f025f) (w 0x1adc135824112e6 0x86c0ed818f0cae 0x5ac3a142038306 0x826468879d0fb6)))) (q (q (q (w 0x7c2c68a270432 0x8fc50485230a3a 0x235c186820303ca 0x1b4431f826110be) (w 0x33406780d90d4a 0x192c322875d0e56 0x10e2101c6070ece 0x80c1e783cb0e0e)) (q (w 0x3643b286f7020a 0x18fc04680cd019e 0x181c3b3875d0e56 0x27f2082c64b0c8a) (w 0x192c08282051412 0x181c3ae872b0c8a 0x80e288851a820b 0x87e31f8a011129))) (q (q (w 0x23427e8105086e 0x288c30387650e46 0x23631f86450c96 0x2832082c06303c9) (w 0x1cec3a28651023e 0xba635a826a823f 0xdae35087630c0d 0x3e427e805d0199)) (q (w 0x1d94342872b0e46 0x35430387670eba 0x6c04681551446 0x6e32586450c7e) (w 0x2361fa83f90a45 0x163400f89cd1435 0x27f428e85230bba 0x336503808d0d76))))) (q (q (q (q (w 0xcda03bc11d00ed 0x17b431543938b52 0xf5618683d3854a 0x162450986af0e89) (w 0x32625c80c887af 0x195c052866f00ed 0x2d433c80d9144e 0x6a03bc68501f2)) (q (w 0x12ec4f343f389f2 0x1433d80c907b2 0x3e406780d90cc2 0x32630387670d0a) (w 0x60c42f83d511ad 0x18c50b851e87eb 0x286c07c85dd051e 0xfe60468a070d0a))) (q (q (w 0x1d1416f86d905f9 0x12a41108a1307ae 0x33450780c10956 0x8fc046875f0192) (w 0x1a940f282a90556 0x1d9c3ae872b07f2 0xc3410440c98c0e 0x29403b821911ae)) (q (w 0x10c41d9811d082a 0x284c2918a1713ce 0x98414e86570e7e 0x2345038679119e) (w 0x8fc1fc80d5019e 0x12fa03bc6a503ca 0x283c0608a130e2e 0xa7406483d100ee)))) (q (q (q (w 0x2343b286f7119e 0x1d9c3ae872b10be 0x80451340778c0e 0x177415682410666) (w 0x47c36d8a130a3a 0x16402e81dd000a 0xfe406780d500ee 0x1a94503872b011a)) (q (w 0x1d9c3ae86d10d0a 0xfcc1fa8a230c0e 0x220c00d863f119e 0x11ba002c63f0fee) (w 0x143c28e401b88ba 0x2362cb862680ef 0xeca002c64b0009 0xac1ae40a580c6))) (q (q (w 0x33621b83b48193 0x22f2002c6450009 0x1444c0411d8c7e 0x7600e81e4823f) (w 0x2c008800f0e15 0x16002811c83bb 0x1d92100c63f10bd 0x18fc44a42198dee)) (q (w 0xb7e1b581e88553 0x85a17ec167022d 0x21644fa433384e6 0x806325820087a3) (w 0x235a1ebc1830a45 0xfce16f818307a6 0x18fc1f9830d11ad 0x80410f80630c8a)))))) (q (q (q (q (q (w 0xdac0f34005800a 0xdae140879c843f 0xfce2c4858d0a35 0x1d8a1fac0d50561) (w 0x2b21fcc6070e6a 0x175220bc0970886 0x4721c9c3510726 0x150a002c0050aba)) (q (w 0x1d1a218c5bb03a6 0x227c008800b001e 0x12a631f88a48873 0x19c40454005800a) (w 0x216c32188d48117 0xed2257c0050957 0x235225dc6810dea 0x18aa25fc63b000a))) (q (q (w 0xc344f844c58c2e 0x228425784bf11a6 0x16a43174005800a 0x12fe0dc81e4895f) (w 0xd42266c97b0565 0xe4a26dc28102d6 0xe4e140844f02d6 0x154c4cd84130a71)) (q (w 0x1212209c1b90a22 0x194a27ac49308ba 0x85a27cc0f911ca 0x18642a3854104b2) (w 0x18bc31585a90bd2 0x13e606a84f88a33 0x16362b583970789 0x1dca328c5af0c6d)))) (q (q (q (w 0x234a329c43f088e 0x1864314465d8c76 0x19c62dd85488cdf 0x1a04350834503cd) (w 0x117424a846a868b 0x19e632188468ceb 0x32233dc2bf1061 0x2c1bf40c9801e)) (q (w 0x19e633c88308d13 0x12359c6d10e71 0x92c34e46b78cea 0x234400889f88497) (w 0xc8e19189988d73 0x75a199c2790665 0x1b662a3854104b2 0xd8a36dc44f0789))) (q (q (w 0x15f430643638b26 0x126e24d86e38bf2 0x1c0613a80950159 0x2292383c68512bd) (w 0x1adc427870b8c86 0x27642f982a48d6f 0x1c7e2f3846a8e2f 0x1cee25087238c1a)) (q (w 0x1ada3a1c0d50f99 0x332002c0050592 0x166428d40cd80be 0x10041bf474586ce) (w 0x1d8e0c181fc8ebf 0x197c48c81bf0561 0x14d20dfc6ad0d52 0x2182207c40f0816))))) (q (q (q (q (w 0xeb61ab8355075a 0x150a41fc0d5130d 0x84044453b8a76 0x142a010c0ad015e) (w 0xe92044c4e5087a 0x1684313495f8842 0x202a4bdc61712e7 0x6aa4c0c8030aaa)) (q (w 0x273a4c3c02b0a4a 0x117c237499986ee 0x16940d1852a938f 0x15040838542939b) (w 0x273e289852a820f 0x277e2b285130a51 0x17424f6c45d0915 0xe1c23e49f1885e))) (q (q (w 0x1594289810693eb 0x36c33049f98bee 0x1bfc1ec886701a2 0x11f43a0853493f7) (w 0x28263a08538940f 0x2a24f8c5af13e1 0xdd42344a0d804e 0x244a509c49d1423)) (q (w 0x247c4ce4a178922 0x11342ea499d8e1a 0x27b607989ec9433 0x4ee09d813f0245) (w 0x4fe270843d0a05 0x11ea50dc44d0a15 0x17c3c44a1d81ba 0xd5c2178451075e)))) (q (q (q (w 0x19a43ad4a2386aa 0x28ae06187aa944f 0x1ffa516c6431091 0x28be16580f900c6) (w 0x1ffa518c49f08d5 0x15a42bf887113e6 0x1cd41ad83570a9a 0xd641ab8a1c9467)) (q (w 0x182e305846a946b 0x220a51bc63f1105 0x181a51cc87f0c72 0x21a251dc70d0eb6) (w 0x156c28d4a37946e 0xd542cb85a110da 0x19044414a3d86b6 0x29062288508947f))) (q (q (w 0x1502521c44d10c1 0x138c2834a45872a 0x440058352948f 0xec2525c4411493) (w 0x29361aa83570ac2 0x1422527c235034d 0xc4c3174a518982 0x24162fe890494a7)) (q (w 0x27ce1ad835713e5 0x292a52ac3130c55 0x288c5214a4b8892 0x290e51f88489447) (w 0x11aa40dc81b0e29 0x30c40c4a578922 0x122a52dc2c914b3 0x27fa245c4890842))))))) (q (q (q (q (q (q (w 0x1b543644a5d850e 0x29862ac89f294bf 0x292a531c1611091 0x15a43064a4b90ee) (w 0xe5c4324a658bee 0xd5c06e847e94cf 0xcc452e4a6986b2 0x29ae0ba850894bb)) (q (w 0xd6c1ac82870bc1 0x15cc30645e18c1e 0x27cc2b4887094db 0xec43788a6f923e) (w 0x29ce34686ce94e3 0x29d62fc84990c19 0x298a53bc1690a0d 0x21b2531ca2f0592))) (q (q (w 0x1eac4a183131216 0x21241668a5b0ffe 0x1784157887f064a 0x1cac5318819050e) (w 0x1c3c38986d10d0a 0x21a449b80dd0e2a 0xd641ab8861093e 0x1786432835b06aa)) (q (w 0x140a49bc2a30a55 0x3e252dc42f0982 0x15f43914a6380be 0x1ffc0dc897c94f3) (w 0xd5c16482cd1032 0x25f64418a2d06b2 0xaba516c5610c0d 0x2932539c13114e6)))) (q (q (q (w 0x8662b086070432 0x29ee0ba830b0249 0x1ffc51e827d0ba9 0x288c303854d0ac2) (w 0x1c3439586f50eb6 0x219450e870f0e22 0x20cc1ac83570922 0x28fc424849d10c2)) (q (w 0xc344854a239472 0x86603182189473 0xf04230804106c1 0xdd4509892d0046) (w 0x864430844d0ee2 0x28f60ba8a428433 0x21fc32382c71091 0x1ffc0ce852b0b42))) (q (q (w 0x292a10cca230432 0xdd42384a3f801e 0x8642f7846a9497 0x18c52642199446) (w 0x1cdc37b8a4d90c2 0x21c443087ff14c2 0x8642b185750aee 0xfe44f942199066)) (q (w 0x219451d8a3493e7 0x27cc3ff884b0732 0xe664e888710a9e 0x27461d284210a05) (w 0x148251dc27d1485 0x174c2cb853f0ec6 0x11341ad83551432 0x212c51d89d10b02))))) (q (q (q (q (w 0x1c3c39584730732 0x181a1ccc44d146a 0xe643ff85218aba 0xe6651a870d0eb6) (w 0x9bc32d82d9042d 0x65c2e7869304ee 0x165c11285af0492 0x147c28d85350a72)) (q (w 0x1d743ad872b123e 0x27cc3ff85810c0e 0x21942c688710a9e 0x1f9443b83570732) (w 0xd6c1aa800310ea 0x11aa124c44d053a 0x1a416cc35308c2 0x8644368249004a))) (q (q (w 0x24121a9c8331446 0x2874065886508ba 0x1d6c342870d01f2 0x27cc30388710ece) (w 0x13c1a987ff0aba 0x21b41ac83570492 0x1134286814b0432 0x299a124c8331446)) (q (w 0x15ac38683c1143a 0x27cc30388710eb6 0xd641ab87ff0aba 0x1ac16c4353889a) (w 0xd4c2c083c700d2 0x288c419844d0492 0x10ea035c21910da 0xf3c34a870300be)))) (q (q (q (w 0x65a124c4f10796 0xec41128249149a 0x1bdc28f851b075a 0x181c3ae87650e56) (w 0x21b403588610ab6 0xd5400183570432 0x2922001c29d06b6 0x1684337406b801e)) (q (w 0x110443b8a3e832f 0x1ae43b806a8433 0x1aa112c4e50a09 0x862124c4dd09c2) (w 0x28f44db850d11ce 0xc52c42d99446 0x20d2001c2d90f56 0x189a16cc0e51256))) (q (q (w 0xe5c2a443538bd6 0x15fc306435b8bfa 0x37440d43998bf2 0xb3a1d6c28714d2) (w 0xc941d688650732 0x21ec14e83431106 0xeb626088330006 0xeb442481751455)) (q (w 0x21821d6c5030a1a 0x11c41b883cb945e 0x1c54342850d0296 0x29ba1e7ca6901ba) (w 0x15f41e5453f8a9a 0x54c3ff853f0cfa 0x18343e482cb01aa 0xf3c43285f909c6)))))) (q (q (q (q (q (w 0x140c26082c91092 0x21ec41983ad1032 0xc9415743ad8006 0xb3442480dd0797) (w 0x220c16c87c8879f 0xd641ab84df05b3 0x139416c453f8982 0xd641ab853f00d6)) (q (w 0x1ae12488650982 0x1b4415983251105 0x6e406e8a690e2a 0xb2c16487ff1092) (w 0x924432806b1032 0x299443885030982 0x20cc001887b075a 0x21ec22f8a3080d7))) (q (q (w 0x112403582190006 0xc43d849f00d6 0x1ae17a82a08007 0x18344be85f710e1) (w 0x15f400188691066 0x866250849b10ca 0x926225807d0161 0x206414383cf1105)) (q (w 0x28d438a86d10596 0x178444142d99066 0x298443885f70c1a 0x1cd451982d90ffe) (w 0x20cc2398a350e22 0x219216cc21910c2 0x29c216cc2d90a2a 0xd5c03182d90a9a)))) (q (q (q (w 0x864430883306aa 0x1ffc2bf82d88433 0xc51b42198432 0x1732001c21910f6) (w 0xf0210cc5d5083a 0x16f42e642d986ea 0xeb60ec858486ab 0x146a1e7c4630911)) (q (w 0x1a640e2408d811a 0x126e11981a68913 0x13229fc8ed0561 0x1732026c39f011e) (w 0x18bc18c85bb04de 0x108c02083a4811f 0xe821d2c3c1078e 0x108e2a185450bfa))) (q (q (w 0x1636196832f1219 0x8c42f0c02b034d 0x189c2f4852b0a52 0xa5232dc5a11216) (w 0x1114007429588c2 0x23b4157466f887a 0x1c3433480dd0d27 0xac401e847a8d2b)) (q (w 0x1d9c3ad86d10e1a 0x1b6c3bf470381ce 0x14e4134804f0702 0x1a8439a89db03ca) (w 0x1fbc49385530d9a 0x15f430685f70fee 0x6040bd817f02fa 0xafc3f082c90fc6))))) (q (q (q (q (w 0x1b6e25082cb0fba 0x1aa3b1c6430fed 0x11f2035c17b02fe 0x1d061c385b50e82) (w 0x260a3d5c6490fd5 0x1f9a3e4c063070e 0xe1c29c47e58afa 0x4123ffc18102fa)) (q (w 0x1faa082c17b02fa 0x1fda40dc49d0c8a 0x18fc3f548338c7e 0x21b631c87f690c3) (w 0x1472438c6410fe5 0x19043fb48758b2e 0x1fcc15d87e310ef 0x147c3f6492b857e))) (q (q (w 0x27462d089ce92fb 0x15543f687ef033a 0x1fda0cec54d0ab6 0x289c1584927924e) (w 0x5fc0be89f38c0e 0x28ae228850c9447 0x6760ce85610fb9 0xe041cb85390fdd)) (q (w 0x1efc24b84e3090e 0x37406a891f0fd2 0x181c511875b0196 0x24ac3f0818102fa) (w 0x28ce16387dc945f 0x181c3b386a5020a 0x21dc3f18a2f0fce 0x28ce2ae8a32945f)))) (q (q (q (w 0x68c10b82731431 0x18a42f486190a56 0x1f8c18687f10b42 0x6743f3854d10ee) (w 0x28cc3f6419d945e 0x21dc3f18a2f033a 0x67416487f2833b 0x157c48587ec90ef)) (q (w 0x1fcc16587dd0fce 0x178c4df4a2f833a 0x128c36d860d0fda 0x6743f9854d145e) (w 0x1fb42f2896a945f 0xa8c25186db0c1a 0x6743f9854d145e 0x1fbc4e887ec9467))) (q (q (w 0x28cc3f385590abe 0xb2c3ee8a2f0546 0x27460ce87f30a9a 0x1a74517c669124d) (w 0x5fc0be8a3383ca 0xb2c3ee89d102f6 0x24ac3f088770fc6 0x1c8a43bc19d0fe6)) (q (w 0x18c3f38a358946 0x1fcc16587dd10ee 0x15f43f94877833a 0x249a43bc877033a) (w 0x79434e866902fe 0x274443b87e700c6 0x24ac3f0817b02fa 0x249e06e82b090ef))))))))) (q (q (q (q (q (q (q (q (w 0x21dc4e8c2c90fc5 0x1f7243bc19d0fe6 0x6743f988770596 0x18342f38a10833b) (w 0x1b6e36d87ed0942 0x1f9c2ac80631465 0x5fc0be87ef0db6 0x1f7416487e302f6)) (q (w 0x1b6e49587e10596 0x1fa243bc1a30b55 0x12843f34a338a2a 0x1b3c34180f900c6) (w 0x183451980dd0562 0x1f8c0b086db0bee 0x1f840bf817d0592 0x1f740ce87eb1256))) (q (q (w 0x18c3f246db8596 0x1a84519c1e50fcb 0x5f406e82b10d9a 0xb2c3ee817b02fe) (w 0x24ac3f086db0a9a 0xb242b986b6946f 0xb2c3ee86db146e 0x288a35bc19d0fd6)) (q (w 0x20cc3f546db81ba 0x67635b87f3033a 0x28ba026c0650099 0x28ca35bc17f02fa) (w 0x18342a686b70d3a 0x1f840bd817d0932 0xb2c3ee85f91256 0x1f8c3d582c90fc6)))) (q (q (q (w 0x1ade0ce87f50592 0x154c3f38a110fd9 0x19cc3f347ab8ab2 0x28843ff8381009e) (w 0x17dc3f787ab0a72 0x60424f89470bce 0x1cd435082cb0fba 0x1fa406e82b10d9a)) (q (w 0x5f449587e10d6e 0x1f94510467382fe 0x1a8433987ab8a9a 0x1f7406e82b10d9a) (w 0x1f840bf817d0596 0x19ce35b87e91256 0x1ade0bf817d124d 0x1fac0ce86490fe9))) (q (q (w 0x19c2339c9d10ce6 0x21b43fa46718396 0x67633987f3033a 0x108a339c86d0fe5) (w 0xdb2211c5450832 0x428f851d0b32 0x1f7a000c18102f6 0x2842035c19d00d6)) (q (w 0x43f2c7ed1036 0x1b5422a872b0dca 0x63f3817f0302 0x15842ae87e50fcd) (w 0x7fc00082e88dcb 0x1744ed8105040a 0x181c3b386a503ca 0x115416187f30dca))))) (q (q (q (q (w 0x5f40bf81810daa 0x1f8c16087dd02f6 0x25f2000c91b00d6 0x12842368a1106ca) (w 0x1f720ffc18102f6 0x7fc3f38105059a 0x1b3435086db0fe6 0x5fc0be80dd0562)) (q (w 0x816166867283ff 0x1efc3bf89a1066d 0x251c3f5815502be 0x9840a585f706a2) (w 0x78407c87f30fde 0x1f7403185610ab2 0x5ec3f8817d040a 0x24c43f742058a9a))) (q (q (w 0x128450887ed0aa6 0xba62a686e50fe6 0x113424e81750a19 0x1fcc32287eb0db7) (w 0x1f9c17487dd059a 0x1a8434181ff040a 0xbbc36686cf0f42 0x37415082b10186)) (q (w 0x1ac3f180010fc2 0x5fc0be86d508aa 0x6743ef818102f6 0xa82000c72b1236) (w 0x1f7c0bd817f0c42 0x648d8001033a 0x251a035c2c30ce5 0x1f7432487eb0f56)))) (q (q (q (w 0x191c3f982c50bf6 0x434f806b0fc6 0x1ac49387e080d7 0x4364817f02fa) (w 0x1ae48882a08003 0x127c0ffc71f128d 0x5fc2f1806a840b 0x1fd40ce87df02f6)) (q (w 0x196c3f6406b8002 0x12843f381050abe 0x246c350806b0c1a 0x1f7435b86c90d9a) (w 0x67416182cd0fc2 0x1faa035c0010fea 0x1ac3f182050ec6 0xba62f5846e80d7))) (q (q (w 0x15cc03546218c5a 0x41414185b48c5b 0x15f42b487e70fde 0x15340be862d0fda) (w 0xd94310410580d6 0x27f428f82ef0b2e 0x1ccc335872b0542 0x1fb43f785b50e72)) (q (w 0x160c2bd85710fce 0x6040bd817f02fa 0x43fa819d0fbe 0x1f72035c06b0a9a) (w 0x1432035c06b020a 0x1ac43841058836 0x113424e850c82fb 0x158416087dc8303)))))) (q (q (q (q (q (w 0x1d7435b86070fc2 0x1fcc35e891b0cd2 0x280c237441b80d6 0x242c48e81290bd6) (w 0x30c17787a10c56 0x6043f3841b0542 0x6743ef817b02fe 0x1e82000c0010fea)) (q (w 0x1f7c00081750186 0x5f43f18861033a 0x63fb806b0fe6 0x1ae00086750fd1) (w 0x17342ea841d0b7d 0x5f622889b282f7 0x1ae03588330fe5 0x5fe2d384490ba9))) (q (q (w 0x60008a170fd1 0x6000806b0fd5 0x17d2035c3131239 0x109405b810b0c3a) (w 0x67624e8770816f 0x41a20dc54f1395 0x18044f641078bee 0x136078804c8ae3)) (q (w 0x1da22bdc56d0ce1 0x153c5144583893a 0x4fe24b813e8c03 0x1c2047c56d011d) (w 0x1522037c06f000e 0x266a038c5450bca 0x15cc32d45458aa6 0x1876288893c8a93)))) (q (q (q (w 0x417882f71415 0x32600880c88c43 0x7bc1dd85d30b7a 0x10040d5837f03e6) (w 0x11ac23782170056 0x17ac30c8617046a 0x245c1e9862f0b2a 0x26f44c041ef862e)) (q (w 0x2d401d86c48c5b 0x78c150824105b6 0x1a94335893b0562 0x40dc82870da2) (w 0x78c10e82a08c8f 0xa1c352866b0c8e 0x92c0f146478372 0x6e42a98a25049a))) (q (q (w 0x2d432f424b8a8a 0x147c158801f0076 0x1a7c34e872b0cd2 0x14441538003050e) (w 0x40dc8553031a 0xc00b86468077 0xfdc1b640b5854e 0x147c28e80190752)) (q (w 0xec0f280b50e5e 0x154c29c86ad0dd2 0xa1c12585110372 0x42a2858b031a) (w 0x185422d86fa849b 0x1bfc373836c88b7 0x116c50a461587ee 0xfdc110824d0c2a))))) (q (q (q (q (w 0x1cbc28f851d0752 0x104c1538003016a 0xcc0f185450b16 0x6e42a9853903ca) (w 0x79205ac0010a22 0x17521d4c1bb00a2 0x217a13dc5a904f6 0x242c0f744138992)) (q (w 0x100431741ef862e 0x14518885088b7 0xeca2c5c84f08ba 0x130437b8503085e) (w 0x3742da86670e6e 0x19ec03183870372 0x37433d4615893e 0x21444bc841311b6))) (q (q (w 0x214c2a681ef0c2a 0x21542b9858b070e 0x15f442680630ad2 0x14622c5c57f0ffa) (w 0x6c403885bb060a 0x17dc334870d0a7e 0x3e442a83810cfa 0x2164031866711b6)) (q (w 0x214420981ef12f2 0x145442780dd040a 0x104e2c582bf1062 0x1856334870d0a7d) (w 0x1ff4209873b1099 0x16bc4a044138b16 0x104e16584128b17 0xe1c22c80d108f5)))) (q (q (q (w 0xb6c16e82ac8c8f 0x9044998536855b 0xe1c29a465b8486 0x22a42a288068a6b) (w 0x144429a46719076 0x47608e88a68ce7 0x18ba0eec8b703b9 0x140a33dc5a9062a)) (q (w 0x11e235bc44d093a 0x157440946c581a2 0x1ac438d84d88dab 0x16d435982b08dcb) (w 0x38414782b08dd3 0x148430a875a8df7 0xdfc237471b81ba 0x133c26588a48ec7))) (q (q (w 0x1f3426487da899f 0x252446944cf899e 0x1dc631c88b28ed3 0x3c00580110025) (w 0x41428340138f2e 0x1dfe2248508820b 0xaca3d0c49108d1 0x11e23d5c33101ca)) (q (w 0xe42269c0d709a6 0x135448646ef8dde 0x11ba3dfc00109a2 0x54c07c47dd8bde) (w 0x40da47df81ae 0x19560008654836b 0x195a330c0010cc1 0x432f46578002))))))) (q (q (q (q (q (q (w 0x1ab600086ac8cbf 0x1aa2357c0010d5d 0x443346a98002 0x1f8e000890c8fc3) (w 0x279a3f2c0011415 0x410547e78002 0x1fa600089188417 0x27ea0dfc001037d)) (q (w 0x42c647eb8002 0x163621785d48003 0x1fb632f869b0385 0x7020e6c56d0399) (w 0x1d2a34dc65f0d36 0x63440247ef8cae 0x8ac2e747f19132 0x17dc46245cf846a))) (q (q (w 0x2c00787548fe7 0xf623fac8ad0022 0x5c41a847f78cc2 0xac42ee85368fff) (w 0x1d6c368881b923e 0x17b431348338ece 0x8ec11c812890c3 0x219e4b380708473)) (q (w 0x452436c9a90a35 0xc6a05cc0b90966 0x1bfa08ac20d0426 0x16b2438c4c70986) (w 0x8ec043490d8486 0xa1c06e82ae810f 0x135c06b84789223 0x246613e880c922f)))) (q (q (q (w 0xe82493c6391199 0x6340f4492b8082 0x150c02585409267 0xe4249ec5930b22) (w 0x18a21c8c6ff0dda 0x24ea376c58f0b2a 0x155c48c49418372 0x25d60dc89749233)) (q (w 0x14a429582c90bc1 0x164c2c782110ae6 0xed40c189a68423 0x1d9435286f703d2) (w 0x164c2c78a2d0ece 0x25f64648061086e 0x223a4c0c15101f1 0xb7a4bec37512fa))) (q (q (w 0x15d40c1888f00c2 0x163c13085290a5e 0xf9c14080130b26 0xb7e46483e107d6) (w 0x12442b884650db9 0xe041c388410872 0x1bdc0f383b10372 0x181c3b387650d4a)) (q (w 0x1841f583e707c2 0xdd41be88ad111e 0x98416f836512fa 0xf9c1408013101a) (w 0x232448c83e107d6 0x1c6a108c8b70422 0x1bb449342df8372 0x1512232c34d11a2))))) (q (q (q (q (w 0x19a448f89410c66 0x6340f185718d3a 0xbc435646dd8372 0x147401d824b044e) (w 0x246c395891f0542 0x6340f1869f0d3a 0x20a40dc8287119a 0xd3416488410dda)) (q (w 0x14442c382610586 0x232440682110aa6 0x268c376403b88ca 0xea108c215119a) (w 0xb0c4a7403b84fa 0x92e0bb850c842b 0xa1c0f489290541 0x15a445f4587831a))) (q (q (w 0x24f410a46ed8076 0x164c2c886ed0a86 0xee01d88bf0bee 0x185210ac38100e1) (w 0x37423e46ed81ba 0x1bbe33086ee8e37 0x5dc07c805f0025 0xfac1f383e10296)) (q (w 0xec23288c88027 0x163c2ca86268077 0x14ac2f0852887c3 0xfae070847887cf) (w 0x374232c9e31439 0x1d6c38687670da2 0x1e8622e87a09233 0xaca493c9bb08dd)))) (q (q (q (w 0x147223ac41b08ea 0x2332111c223044e 0x2164113c63d07c2 0x1b7201dc8d10076) (w 0x11d416f43e18aa6 0x1b7603181e888eb 0x1732425c49d1095 0x24a601d858f0b22)) (q (w 0x256a49ec18d0541 0x20a442081b90ae2 0x26c446882c90586 0x15a445f857f101a) (w 0x25f64948573116e 0x234431e86271199 0x1654031897d10b2 0x15fc40689b10b1e))) (q (q (w 0x18fc46445959252 0x22b645688d10b2a 0x1f542718491090d 0x32c06e80d5113e) (w 0xc744ec8914890f 0xb4c18583510252 0x4c07c81570f6e 0x1a1436882a7090e)) (q (w 0x1bdc05283810ece 0x165446486070eca 0x15344068063085e 0x174422887970b9a) (w 0x4e01d858f0b22 0x256c41486390421 0x21042ff854b0362 0x2941c088ad0026)))))) (q (q (q (q (q (w 0x1d9c3b286a50dee 0x223c40680630c0e 0x158c2b5856d116e 0x165446488d10b26) (w 0x10bc2e6854d10b2 0xec2c785910ba2 0x84605f81be8027 0xe1c1b287a1113d)) (q (w 0x1d9437b83b3076a 0x223c3cb805f0c0e 0x22fc456844d08a2 0x17442a6842f0026) (w 0xec2c785910b9a 0x1c6a009c5951192 0xa24150403b8992 0x163e31087e5090f))) (q (q (w 0x9960c4826503d1 0x2ea21dc6ab0875 0x2ee230829901d2 0x6ee0dd838f0835) (w 0x4e009822711a1 0x195a113c0630769 0x198214cc6a9036e 0x14f220dc0d101b6)) (q (w 0xce06e80330062 0xc9e19383210d59 0x7f229ec4510ba1 0xe3c23d4591835e) (w 0x14222c9c41b0cc2 0x190440945958296 0x7a411f81c48c43 0xf40f246ab83ca)))) (q (q (q (w 0x1c6e06d805108f6 0x21123cbca410f0d 0x18e440947b78576 0x203631c885c8fab) (w 0x20a60b381750f9d 0x1ef2420c2a705a9 0x204218bc90b062e 0x11341e048598c72)) (q (w 0xa34356488f8ad6 0x122624486a8913f 0x18bc1e9859707ad 0x7600b801c87a7) (w 0x20321ebc6970d55 0x16ec2a546ab8c82 0xa1c0c28198901b 0x18e44164199831a))) (q (q (w 0xbec10e81e2915b 0x20c2155c3250556 0x121a17dc7a70626 0x137c35c448785e2) (w 0x1c26384882e916f 0x126a45fc6170d71 0xfdc2ce449b804e 0xe2402a83b08b3b)) (q (w 0x23262f4852880ab 0x14a2466c5e50a51 0x3844ee48d18ac6 0x234628988d09253) (w 0x24a10bc013042d 0x4c19b40938026 0x25860098960866f 0xbfa18cc0130631))))) (q (q (q (q (w 0x4c4d242ff8026 0x2536009894c92fb 0xc124cdc01313a5 0x4c00543058026) (w 0x8be009822e8017 0x42007c013001d 0x4c1c940118026 0x146600985188727)) (q (w 0xcca344c0130d11 0x4c04743338026 0x19be009866e811f 0x219a064c0130191) (w 0x4c4b348678026 0x1d5e00587568027 0x43f1832b0dc9 0x2c008874c8657))) (q (q (w 0x9d42dd87308dcb 0x5b452047e383a6 0x2686008872492cf 0x111421e866f0016) (w 0x440078752888b 0xaf4418466f8016 0x1c0e14387029347 0x20a43d8816f0f3d)) (q (w 0x4400787569053 0xf241e684d88eaf 0x2c00887048793 0x13661638812879b) (w 0x2682382c5110a39 0x147a4d0c00b001e 0x160450c49a58a22 0x9bc13b8216934f)))) (q (q (q (w 0x5a40ba87c684ef 0x26c60b787c49353 0xcfe1a0833f042d 0x26ee22685810ba5) (w 0xbce17981910541 0x1b921e6c00f0799 0xcd410b46e5801e 0x70e12281c2937b)) (q (w 0x26f24d8c9b11075 0x18fc41049bd8672 0x137c27287569397 0x274e2e0807093a3) (w 0x11da4edc4410a11 0x2322470c38711c2 0x23264b985770b42 0x21f24eec33306a1))) (q (q (w 0xec2074c0ef01d2 0x133c45940ef8de6 0x16ae0cd85aa93c7 0x28724f3c5bb0a85) (w 0x13943b949ed9412 0x27f627289da93f7 0x18bc30b85a70ee5 0x282e2de85d09413)) (q (w 0x2872470c4c111c1 0x1c0d74a158702 0x1dcc2de89ba943b 0x185c2d38277042e) (w 0x248c315862f0c32 0x1dca510c581089a 0x1c44604a238216 0x7ec0fc80ae944b)))))))) (q (q (q (q (q (q (q (w 0x7ee25d80f883f3 0x216a25dc1731481 0xaf44214a298c7a 0x28ce31e88d4945f) (w 0x279a51bc05f0765 0x20ba009c2170026 0xe243fb4a3b8c86 0x28fe31e88b2947b)) (q (w 0x234a521c6d11221 0xd0415c4a498c7a 0x296631e884c949b 0x286a530c4a30d8d) (w 0x42c0914a1b8946 0xe3c1c687f694cf 0x29be04b80ae94d3 0xf2a0a1ca230285))) (q (q (w 0xe842a543cb850e 0x29c62d482169447 0x9b41174a7d8c5e 0xc6413b835484db) (w 0x9dc10c4307860e 0x15dc2d08307032e 0xa5c4f382168433 0x17fc19f82b90be2)) (q (w 0x40e0818134860f 0x4d62bd83190a31 0x2d253fc2c50005 0x62c0cc4a81923e) (w 0x6dc1c489508333 0x66415582a09507 0x1a943358941065a 0x1522155c2870da2)))) (q (q (q (w 0x10dc4e14a85853a 0x15a42b988b49387 0x1ca43528a80950f 0x14440c6851d0e5e) (w 0x104c40b4a81850e 0x2a2e0af89649513 0x2a364d789d10a0d 0x2052547c2c30ff5)) (q (w 0xc22548c2c90586 0x128c41b43098af2 0x5bc3e04a939076 0x2a5e2dc85d2952b) (w 0x151a54cc25100e1 0x9b41a84047808e 0x32421f85d484db 0x14a430b833306e6))) (q (q (w 0x15744534a9b8a56 0x16ec4cd4a9d900e 0x65c2f48a9a953f 0x22f254dc5a1137e) (w 0x15743fc46d58daa 0x137c2464aa19046 0x2a6a0a3c1470282 0xcdc4ee448d8aea)) (q (w 0x2a8e0a583509537 0x44005800f0e31 0x2a9617381248e33 0x2a9e06e80d71361) (w 0x2aa645e848d1129 0xcca555c5bb1375 0x16e41e84aad832e 0x116c4df85cd0c2e))))) (q (q (q (q (w 0xf9c29482310456 0x21542d085130a56 0x7642ae855710a6 0xc1c3e3445b8a9a) (w 0x2a5a557c0cb01ae 0x169c2ea4a97887e 0x16ec21f85ca9563 0x65c30b821707a2)) (q (w 0x2a62559c5a1137e 0x16ec2e585cd076e 0x14a41b98ab3060a 0x213442a851310ee) (w 0x16842a685610aae 0xede2dd821686e7 0x16a42f48619020e 0x2ace2dc86b89533))) (q (q (w 0x17a430c843114f9 0x15ac4484a7d8c56 0x16e45224ab58ad2 0x2ade2d386b8948b) (w 0xcfc15c82590ec1 0x154c3824761842e 0xf9c115852a8e0b 0x2aee0d880709573)) (q (w 0x231255ec38111b5 0x158c4e74abf8c86 0x165c44082a0939f 0x1394281488185de) (w 0x11e221ec43d1583 0x14407c493f927e 0x29360e98a4c9587 0xa82562c6950cf9)))) (q (q (q (w 0x17fc5264ac7830a 0x45e2588116949b 0x288a541c0e71505 0x288e04e809b04ba) (w 0x21a4f4c02913d1 0x154c30e4087880a 0x10c62ff84308c3b 0x134a522c56b1489)) (q (w 0xd5c37744d388ae 0x2a662b48a988ddf 0x29a21c8c3570721 0x95c5114a6986ae) (w 0x196e0de865a84af 0x116a511c5531501 0x63405a437386e6 0x4d62b68134816b))) (q (q (w 0x29c222dc5510ce5 0x19ce315862f0c32 0x16f42e94a818632 0x185c3724ac9887e) (w 0x2d2372c62b123a 0xae2565c91f0d42 0x27ea566c5e30bda 0x15d448149fb89be)) (q (w 0x14e635985389207 0x25421c7c38f08fd 0x1ace06e89ed0bba 0x135c072893f0f55) (w 0x5a44fd8508927f 0x2b3e3428a6293db 0x2022568c76b1005 0x2b463b58ad10ab6)))))) (q (q (q (q (q (w 0x2b4e40985571189 0x2b562ad85611011 0x178c30b8a450d71 0x2b6626f850695af) (w 0x2b6e411854f1049 0x85a0e7c1cf1151 0x22324f2c30513ca 0x22d256ec55b0a9e)) (q (w 0x22d656e888b0aaa 0x2a0256ec5e90c55 0x25e43e387870fc6 0x1f8e0af81551062) (w 0x266c4bcc5bb0ba5 0x8ba56fc3930502 0xce4570c35104e2 0x113c2b58ade95c7))) (q (q (w 0x9cc1a84adf8f3a 0x2b32572c3131502 0xd44315822f03a6 0x95c24e8a8c95cf) (w 0x266c52685f1028e 0x1f0c19d8ae70626 0x17fc23980cb01ae 0x2a3654c862a828f)) (q (w 0x17ac30b89070ee5 0x9fc22889789533 0xd4c4834ae79502 0x1f8435443538b4e) (w 0x17dc2b7892e95d3 0x7f449580708adf 0x14244ed85c90b82 0x26a43d445c98ada)))) (q (q (q (w 0x172450e83a09353 0x15b428489d313b6 0x287624e8a4a93a7 0x17ac30b868908dd) (w 0x3c008835c95d7 0x11ba576c37d06f2 0x2c344801106c2 0x74c5404689801e)) (q (w 0xecc1b38a3c95df 0xe2446d4a3d876a 0x19541eb4af180a6 0x237c4de8ae087af) (w 0x237e18981290472 0xba2561c0db1585 0x5d4529862b11be 0x117c49c48df8626))) (q (q (w 0x9b2579c61715c3 0xd941d787ad0626 0x141c217846f093a 0xddc3aa426d8a12) (w 0x11ac237898f094a 0x9b43d887cf0626 0xec23e814b0982 0xc401e845501f2)) (q (w 0x7643f6802f0e06 0x1a14153800308e6 0x1d9437b875b0e1a 0xa1c06e82b1106a) (w 0x1b44488832f063a 0x1c0f640318ece 0x174c3ee841906fe 0x9bc4f385a70b42))))) (q (q (q (q (w 0x8562dd821483db 0x23c09a81cb03d9 0x299425085690bee 0x2baa047ca810b76) (w 0x18ac28c85d30832 0x1524035831304e6 0x2a042dd808f059e 0x127c2b485f70f62)) (q (w 0x294a09aca650942 0x298a0f6c313151a 0x127c532426d82ba 0x146633e80f8875f) (w 0x204c3ce856d15cd 0x262a381c06300be 0x115c23c483581ba 0x2b924c7c4d11317))) (q (q (w 0x1f82573ca81067a 0xfaa071c65701c6 0x6cc49d43eb88b2 0x39c4fb4aeb865e) (w 0x6344c6893c93ef 0x25cc31388a70b2e 0x2bd64428758931b 0x1684453818d0a39)) (q (w 0x255c3ac4af78b2e 0x18642d48a9a8eb3 0x24f24abc62b0c5e 0x247c1264a9b850e) (w 0x2be622f8468849b 0x2d257dc1b90c29 0x1b343508735018e 0x30c3dc4afd850e)))) (q (q (q (w 0x2c0606187b495ff 0xa1c2ab81b913e5 0x2c0e1898afe93e7 0x2c164ab816715fd) (w 0x2c12583c29d05a5 0x23bc3154b059606 0x28f2584cb0311df 0x13f41b483830972)) (q (w 0x18421b89c30766 0x31c32a40618abe 0x18dc12785ad0e92 0x11e420a80370bb2) (w 0x1c4c3bb813308fa 0x1b3c36880fb0d1a 0xcc407288f314e6 0x59c4ab4037850e))) (q (q (w 0x105606187bc818f 0x13f647784b98626 0x13f24e1c0e515f5 0x176c23b44fd8c7e) (w 0x12e40638414947b 0x12e627e8b08818f 0x12e4100c2010955 0x2a040b88ae28957)) (q (w 0x2a2c3de879d0626 0x270c42380d70186 0x181c3b3875b0d0a 0x133c462881315a6) (w 0x22fa25cc7db08e6 0x1ac540862b1592 0x160420a84fd8626 0x11cc25c827d094a))))))) (q (q (q (q (q (q (w 0x18fc25580c709e2 0x2a0413984fc818f 0x12942b580c30f7a 0x31c25584f108e6) (w 0xef423740c78c7e 0x17ac30b87731592 0x1ac540862b04e6 0x30c25287b90626)) (q (w 0x23ca25cc4f108e6 0x13f619880e51296 0xde264814f006d 0x249e22a85db124d) (w 0x31e25580c70971 0xa1c072894b0f15 0x31e06382008957 0x1d6a25cc3bb0ba5))) (q (q (w 0x1bba3c5c5211386 0x199c55446ef80c6 0x20323c5c0e50f16 0x19ec56e89e50bc6) (w 0x1362406c30d121e 0x203226cc30d0f16 0x185423e81b10702 0x20bc290875b0e1a)) (q (w 0x173443b83b68f17 0x144c2b18aad032e 0x204c3c588bd0b42 0x39426c88c5058e) (w 0x1f6c384882f061a 0x18fc0638473099e 0x1b443868692832f 0xede30387670eb6)))) (q (q (q (w 0x80226cc3690ca9 0x20cc3034197832e 0x1a1406e8a8a8d27 0x204c3ce85210ece) (w 0x20bc18682c709b6 0x1b4448f84748f17 0x6e429087670eb6 0x1e2c18e82c71026)) (q (w 0x242c45e4475905e 0x20bc18684750f17 0x2b7c031889488eb 0x374545815b01f2) (w 0x204c29087670d0a 0xc3423a88c50f16 0x20bc16381ef0f7a 0x65c31f80c70e12))) (q (q (w 0x160425c41978402 0x11d6237846b094a 0x4cc2d985b10115 0x1a343bb86370caa) (w 0x116402c805100ba 0x13e436786d10bb2 0xcc40dc8975127e 0x21ec4f0805181ae)) (q (w 0x2792045c80f0fae 0x113c2e9827b0b76 0x18c1408891156a 0x19f454580f90f32) (w 0x53c26583310d2a 0x278406b81ef0f72 0x132c407808b1182 0x7bc3dc87d7029e))))) (q (q (q (q (w 0xc34504890e8117 0x24e0208092829f 0x80446a82c70115 0x22e06381971056) (w 0x13c0b5828114dd 0x194c54580f90f32 0x199c30a88910cfa 0x12e61f280dd0372)) (q (w 0x19f430a81b11019 0x110c20c878d01f2 0x18220cc0dd087e 0x23a437a872708b2) (w 0x3e43cc86810d0a 0x22e419b806309b6 0x174c2d085a9156a 0x56c463887b0ba2))) (q (q (w 0xe0455d86148997 0x18a446d867d0b8e 0x1e6430c805d1516 0x106426582810666) (w 0x37425c88c10b72 0x203c0ad82bb1086 0xb1c186814f0992 0x1ee4045820111aa)) (q (w 0x31c0cb882b03de 0x31e35e893c8117 0x11bc0cbc0090ebd 0x8b42e844198536) (w 0x30c3d1422d8b52 0x132e34a85188973 0x3743d98615018d 0xa1c25c80c30372)))) (q (q (q (w 0x200c1c384fc818f 0x2c0227cc8130f82 0x133c1778313018e 0x1a9400e40c788e6) (w 0x63451187050e5e 0x18aa00ec1b90aa6 0x14662fb85e3018e 0x146431580c305f5)) (q (w 0x14661a185e30bf6 0x6c41c08a9f00e1 0x394386861508fa 0x22f401b87b28b67) (w 0x15a42d986bd127a 0x31c25c89930a66 0x11cc26782ef0626 0x31e1538003050e))) (q (q (w 0x1e7c2d9c15500a1 0x11cc26780c30f7a 0x1ed2329c2a70006 0xc46287d3006e) (w 0x18c2654037854e 0x30c3de87ad0662 0x133c4c980dd02aa 0x194c01b856f08e6)) (q (w 0x15f456440378972 0x202c1e68a8109f2 0x22f42d987d08997 0xc23984cf003a) (w 0x31437744f9854e 0x19f407c811f017e 0xcc40aa84090d2a 0x1f4c4eb866f09fa)))))) (q (q (q (q (q (w 0xccc26584f9118a 0x18ac2cb86190c2e 0xdc0f6806b14a6 0x11cc26782a7018e) (w 0x30c16187a6806f 0x24ba08fc037018f 0x1f2441b44cb8afa 0x132c161883d0f8a)) (q (w 0xdc08f81ed151e 0x195a01bc5490a32 0xcb435487e500ae 0x1bec4fb8aeb0442) (w 0x2bf400e893b03ca 0x6e42b883e10aa6 0x6341538003050e 0x1cb42cb807680af))) (q (q (w 0x16ec36085cd020e 0xbbc4cd834d0542 0x2a3431740778ad2 0x2d203bc55f00ee) (w 0x154c39a81e500b2 0x1ecc3668571031a 0x6e406182b10f7a 0x1eb2083c0dd050e)) (q (w 0x15bc0c680c300ee 0x47e06187b280ef 0x12e40838b0100ee 0x59c5734077850e) (w 0x41c0638077020f 0x207201bc549006e 0x19f42b780f900c6 0xcc40288695104a)))) (q (q (q (w 0x55454880d71032 0x14641784c90116 0xc4c4cd825d0041 0x113c13d83930ba6) (w 0x1e0c483816b0502 0x15f42658a8b0bce 0x185447c881d0cfa 0x37430281b90cce)) (q (w 0x16ec4cd84da80ef 0x6c403080710f06 0x1bd439383eb063a 0x1a1438686950c2a) (w 0x3e41c0867d0d02 0x1e94031815b11b6 0x15a42b781ed103a 0x209c06e8077104a))) (q (q (w 0x1443e18a911032 0x1fe4411882f0992 0xde0458549006e 0x214a028c9771025) (w 0x2152030c8bd0c86 0xa9c1674077957e 0x225213dc037018f 0x21321c9c7db0f92)) (q (w 0xe4c32187c70f92 0x2184440862a8973 0x13e615c8acd050a 0xa0e2da828312b5) (w 0x1ef4540834109f1 0x63446d80c30196 0xe1c0b085530a22 0x146603182830362))))) (q (q (q (w 0x187438283670d75 0x1bcc352872b03d2 0x131c26180a50df2 0xe1c031851909e6) (w 0x187c42f8883112a 0x132c25c8553031a 0x1ea2263c08b0bf6 0x1bd405245198186)) (q (w 0x236c23e84fb0e22 0x2a041a084f90196 0x18c14181b10a32 0x190c264884d070e) (w 0x17ec26584b9098e 0x154c288818d0116 0xa0c2a480608507 0x22c13d867900a2))) (q (q (w 0x2bbc10a4283806e 0x1f6c20a89831502 0x2bd433f80f8842b 0xc1c17785ef0196) (w 0x2bbc53e820d0862 0x85406187bd1502 0x22540b0855f00c6 0x2af4038421590be)) (q (w 0x2bbc10685bb155e 0x18c06187a91502 0x190c264884d0fc6 0x15a42a48061042a) (w 0x17ec265828300ee 0x144045827b0cf2 0x51806e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,1491011),(2,1026920227353051177),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,74357498236005666696560809),(13,1761476),(14,3984960646211910934569),(16,515044718053547161499015979150),(24,34439453711469193173012685608269493191914450731012),(25,12618969110134265028615),(27,9334921794992437207127),(29,12618144956902162350135),(35,74357498236005667501695111),(38,8523364128893101547655),(40,9334863241595446812725),(42,99135754523020228232028167),(43,21103644623549703239168210948208271389),(48,125357211287649),(53,139101979811997),(54,900812295524917382),(55,109962438246537),(56,1071984270166769830),(58,544992731664138248),(59,126456722931809),(63,846771848440160389),(67,130302598054029),(68,8302007724501753921695),(69,139104864706647),(70,107603733124160381808033860),(71,1139547610425925789),(73,4422080338314966267830386014953607),(82,12101532530700077023273),(90,7261835529744121302002566739337220),(91,5111776354931606614421562975297691),(92,116010960257179),(93,100615985537171),(99,105565197238327),(100,981897982156251301),(102,12101532540045925842961),(113,8052963392049551181626759591378948),(116,9150409306713055330424),(119,15348159483824466067464),(122,117658348609669),(128,10404382508832086253586),(129,389329884951174371177438964367626783047694),(130,123709555335328),(131,139101174227101),(138,864795044384989340),(139,1004404982089474194),(142,125359358943332),(143,125354795368501),(151,138546921807969),(154,76473745609605584217964572),(157,1004390138615357580),(159,123709488226505),(161,41210571074357361143712565876545994872),(163,42041521160447763117987426536090140695),(167,9335169507267272155256),(189,1062977070844739758),(190,8302007728897048961169),(191,1139538264174731440),(192,15101141152),(203,1067478469435760787),(204,421971238626495623837783361260723659489286),(206,125909182521480),(218,2150190453584585897409895756611588),(221,108203325431501441642864647),(223,421967749342159459622661963987299036446724),(224,10846928735012546469894),(225,10847144917140509089798),(226,10847144912193109417990),(230,1071983718196240553),(231,8486529217774857560160),(238,1026940575633997924),(239,16912425057),(246,9335174024610794676321),(247,16980025501),(252,8597119579990615269518),(253,31435023117832310411673608),(255,136904768757976),(256,16644571233),(257,13134568226422474448964),(258,16712007905),(260,58337607564905673344139280),(261,311992928795602618697247981598),(264,421967749342159459622661977500297076244484),(267,12483674284),(268,1139536613699035293),(271,4464580466589988864008),(273,13134550210374361653293),(274,8302007725051912388767),(275,12101532530700077006889),(276,126034501461787381667758092),(278,1139541561568633005),(279,139100838830254),(284,130303739035805),(291,1396146124410445839),(292,7563957791726800871560),(293,1013428677374386321),(294,1022569606016082725675769102377),(298,869298093920936096),(299,609136323133382041685091147919),(305,18858582120),(306,89464348029149190027550728),(310,1261048032200409105),(315,12483698857),(330,99516138307731),(332,17613609726801645310645872814238875652),(340,109959283744840),(341,2654518747654678580934955501152040213920239140843053793286),(342,1396149423549374502),(347,986391683225870493),(364,8560320693277115883718),(367,36573806527536961952342057),(372,2056388),(377,11363649248705133297709),(381,9334903781686459678748),(382,65893578449967793822720146),(383,106115557138606),(386,139100905971886),(388,1121531562515243209),(395,1139536611953852444),(396,139100905914525),(401,2398324448454615752712),(403,14905541226988472623148),(405,144295676237479092629783422816950273032236),(409,12953534641),(411,106115691282591),(415,105015642783903),(418,84930876043463644256976904),(425,139102718107849),(426,1062977069301235887),(429,8781695141207319584934),(430,108311694327940),(431,1035945575462789254),(432,116008275722372),(433,15436906723),(437,106114751381520),(438,1459208065542299652),(439,1459221259950268420),(441,76473007564168710230376489),(447,1026932878649892996),(455,103366958029716177836752903),(456,262474119257666047147497807878),(457,60452120719368935361404969),(460,136903694934185),(464,963883583378350214),(465,1135037413527748780),(466,591805464962424588981524570308),(468,10920940922624901677063),(470,9150634525732254580777),(471,16711999713),(475,36573843389496062011432982),(476,1396146124611698710),(484,12913288357932668919838),(485,11437553318590417379350),(486,981897982156013608),(487,9076798003793396162710),(488,981897982156210240),(489,107603732844979536310083652),(490,139101174407332),(491,402911604467305548626650698080924291088388),(492,15053020595190753755202),(494,112709740839044),(496,38387195256937462955900969),(497,113809252466820),(499,71335183677961894102401192),(500,120406322233476),(501,1540282755446136851),(502,107598382910851808959569961),(505,1603340298196131908),(506,1396146124410372127),(508,24093073512),(509,126035128835749417312296977),(519,13208337187768711651407),(521,1139547607808778304),(522,10470015029),(523,7637744768021773295756),(524,586852495141521617315425583283),(525,1842020080779714564),(529,589329584920792349826102902918),(530,1108009767241474203),(536,1044962122311065775),(538,100059920719903),(540,981902380337037398),(541,262472305868950137102397882384),(542,1013428677307343007),(546,9298172442926567202940),(557,13208364209366677250121),(562,103374594950228149008785430),(570,74962182475210072947818665),(578,8523395679932775022793),(579,1387177408666705956),(580,262474118076966323544475885574),(581,9076770979996205965462),(582,1139536613296578748),(589,98967322140813),(596,117655865139286),(597,28412966809700322802835487),(599,16980082861),(605,123709957578897),(606,1026930674659958889),(607,89464348038150891455676424),(610,16980336828),(613,16712122569),(614,2287643984012358369288),(615,117658348167263),(617,188022595969055),(620,118780688348240916122845190),(621,869299194304913553),(629,117658213859381),(634,127008492937417),(638,38386863152501987872251935),(650,16712007895),(652,105563585773621),(656,206716307021865),(666,108202919607636519910301769),(668,11474343244840013709350),(669,616568497283720817802066059390),(670,1071986468787191953),(671,103374594981762691779313686),(674,13208364209366676987945),(676,1139547610291798184),(695,16711999689),(696,89767428043307229095829545),(701,1108012515215138985),(705,15101141126),(707,257522055762161382530610438152),(709,127555160891473),(710,129757942775889),(711,51177813401382350662789591059287801872),(712,4706083583113257583045430704406660),(713,1012738319093439253098075930628),(714,123709957996577),(718,1639370194458026028),(719,1648386740299874350),(725,9335097462319832473769),(726,1648378493358686254),(730,13208332683068834390054),(731,12618144960200697258015),(735,131407076245678),(740,39383065168886697228160227992690524320),(743,1071984268623061157),(752,887308094182588581),(768,544994935452770340),(773,16712130770),(784,92367097438248),(790,1035937876733272169),(803,1540287703248609299),(808,14094388902452215398462),(810,1769950938648330244),(811,1787965337157812228),(812,79173293252617),(813,108210298305266000844955695),(814,1135043454063018081),(815,1823994134176776196),(816,1842008532686258180),(817,1044961022799282309),(818,1391646373409366038),(819,31133308234815862091358230),(820,3383607),(821,3547445),(822,136902150701110),(823,1035947774888738918),(824,886434589627921210525738639456),(825,16980082862),(826,2040023),(827,3514641),(828,105565330874422),(829,16980025517),(833,3514649),(834,3547417),(836,1026940575633998024),(837,3383583),(838,3514655),(839,3547423),(840,3350817),(841,36574064795469738422878230),(842,1860038328989499447),(844,3252519),(845,163424407381515613988601249796),(848,3481897),(850,3547433),(851,126035017979635242799349786),(852,1783483730447679532),(853,138551351042169),(854,1819512527466643500),(855,1842030525603495980),(856,14499618272979467206722),(857,31435871731117794966036518),(859,15101313225),(860,119860593524862),(863,2531609),(866,1540282755446358035),(867,123709555286176),(869,3137847),(872,3547447),(873,14942340130748496445506),(874,1026913082473914473),(875,3219773),(876,609136625549358428175966994566),(877,123708548587677),(878,10920940906132697063460),(880,3547457),(881,136903694934217),(882,1139523968040353846),(883,3252549),(884,255046176679795867854066466838),(886,1860038328989442086),(890,3481929),(891,3514697),(893,1396163716931960851),(894,3187055),(895,14610298737421724516418),(896,7674633752569565028492),(897,76473081499783585390469129),(898,13134568225872583925796),(899,238054401114120),(900,106111328239668),(901,117654254436417),(902,3383639),(905,3514711),(907,8412665660499171803277),(908,981897982156275784),(909,846840451219166216171825692679),(911,2023640),(912,864771401797632064),(913,16712007896),(914,1134987379439861884),(917,3416421),(920,71937838568131166416920721),(922,3481959),(925,16712007881),(926,80273342496894),(928,31133566520765789206003734),(929,963857187447693335),(930,107599010100150317097787465),(931,963850593599782998),(934,819735405523927094),(936,9076843046387409543207),(937,1035908187637710950),(938,1008886589873487968),(939,981897982156111924),(940,126038486156694824600117289),(943,1067478469435760772),(944,4990047229547544973751313935622294),(945,1026936177453236356),(948,138555109081185),(949,1026930674324283433),(951,3416445),(952,123153691910240),(953,1117012568181407864),(954,9150449855054633828516),(959,123709957972128),(966,109960826789897),(971,8302034737850428686352),(976,15101255876),(981,11437553330685045162015),(987,1135013221117165622),(991,2576128491667288936085707345477676),(1002,92367366332456),(1006,1859780),(1007,1261055728781877256),(1008,983027757818548728225922727940),(1010,32038895664264827462058000),(1011,2435204420304654876676),(1012,1787965339640979460),(1013,56826646987983072070380302455825514500),(1014,252559716987521837668862312452),(1015,1652857348336697348),(1016,8412679160296561352741),(1017,136905774579814),(1018,1008926177124515936),(1019,262470492037476332790507159556),(1023,7121298999746992775313),(1024,8560329705973257527462),(1037,1022632168259496368033604354070),(1044,869283245211238428),(1050,100066162040855),(1055,1396151622304055327),(1056,136352328122423),(1061,1013420430365892744),(1068,1134999473597915176),(1073,8486403092793753395252),(1075,71939646596761015184359593),(1077,16912425025),(1078,267426484283635815526437519368),(1079,123709958062287),(1080,119687567288493311217205314),(1081,8412616116501197168692),(1082,13135149190774271000612),(1084,9298185943824139755625),(1086,1116972980930379896),(1090,1720389),(1095,8523409190730717511876),(1103,14905446623357811671084),(1110,1135006070667681844),(1114,1035953272043544681),(1115,8302039249149591019646),(1119,1139548708260118654),(1124,139103590449321),(1126,1112518865903722692),(1128,129757876101316),(1132,12618036868861838114889),(1133,3468379737510031573000),(1134,1396146124343336982),(1135,1139534413736370333),(1136,552152693393010720400176873480),(1137,255044061059611549399232200712),(1138,2547993),(1139,1794264),(1140,28412966863747914834034705),(1141,8302039248048467902494),(1142,1540282755446104086),(1143,16980312252),(1144,16980476120),(1145,11437373172956055117855),(1146,9297884160865784561694),(1147,13208364209916567396422),(1149,977386680309317696),(1150,9150310206077084893214),(1151,136904768807137),(1152,2548021),(1153,1139536614974365892),(1154,8523368657784919367830),(1155,118761350340809),(1156,136905774579798),(1157,16980418748),(1158,1648378493358686257),(1159,139104999710901),(1160,1396163717401862197),(1161,1769687),(1162,93698687811147172499873825),(1163,1540300897388216351),(1164,1697904892972613687),(1165,3416373),(1166,16980222140),(1167,3383655),(1168,1071984268623323333),(1169,1139538263033618601),(1170,16980566204),(1171,1603338648727216164),(1172,1396163717401862163),(1173,963883583378350217),(1174,1044961022799585444),(1176,136904768807128),(1177,89464348029142593159110664),(1178,1387141674270367780),(1179,8707908163813707849909),(1180,9224371956382669463709),(1181,1396149973036736550),(1182,11363649245956354228265),(1184,11437445230550093045801),(1185,107598124629397786098835497),(1186,1044961022799618244),(1187,136905708339425),(1188,136347831435361),(1190,9298230997419579539660),(1191,100067437764742),(1192,26297162157928486757777430),(1193,138548935098421),(1194,1261048030589878294),(1195,1139516821214593183),(1196,14497276100),(1197,89464237222577360865640456),(1198,105561573007457),(1199,1035950524204638342),(1200,9298230997419579277484),(1201,12101519016052702871593),(1202,1261030437799772177),(1203,123709957595281),(1204,12101532526851584983081),(1205,1139538264443338916),(1206,2924873),(1207,180871810433032),(1208,846764701413154949),(1209,16980590821),(1210,11437445230550092947487),(1212,1044962121103048879),(1213,16980418779),(1214,106115557081245),(1215,1135012667737473121),(1216,1261024939570503688),(1217,436896997308620808),(1218,9224227824150620070042),(1219,1049447026616762533),(1220,1121513960731312182),(1221,1540282755714834454),(1222,59156893421059907065448095521958174761),(1223,1540300897656692758),(1224,10920927395334150496294),(1226,109961632350261),(1227,130857454641328),(1228,905331838540906661),(1229,139101174472878),(1230,124825649627337670324174870),(1231,1121523316177813670),(1232,1135026966690889852),(1233,864790645599371318),(1234,13134550211474074664996),(1235,1062973220607885481),(1236,8301899612812734611484),(1237,846771848775729309),(1238,8560302678878136598664),(1239,1013428677173125280),(1240,7121262956101197283358),(1241,8302007728900270194847),(1242,1013428677844263072),(1243,123709555318944),(1244,1013430327178879136),(1245,1071980419862626473),(1246,106115691372716),(1247,139105000005820),(1248,1067447680156934276),(1250,100063947726902),(1251,1794244),(1252,846767450393649285),(1253,1008905281101307956),(1254,1044961022799421613),(1255,129757876101284),(1256,8302039248048468779060),(1257,2642952764820475761153209130616583843963256992),(1258,9076870068535266418886),(1260,125355601207437),(1261,123709957988512),(1262,869299194305134752),(1263,1121526065091354820),(1265,1008923974879395935),(1266,139100369043628),(1267,9076843046387410395302),(1268,108313439338637),(1269,1261038134381240328),(1270,74961702787801061480702072),(1271,1026932878649893029),(1272,129754184147025),(1273,4464575966839457521686),(1274,12618036868861838041110),(1275,11437373169107428777991),(1276,1121527164602982497),(1277,9150598493085333971064),(1278,123708950970527),(1279,1396149973036711967),(1280,1761481),(1281,1026932878649893005),(1282,8412661163497083895965),(1283,272378244514564324466885181462),(1285,1062963875161702575),(1286,53198824209243672341971077),(1287,13134568226422339739653),(1288,125908578615497),(1289,125909182595273),(1290,1540340479806816311),(1291,1843415),(1292,1062977070509400240),(1293,1121520017173192864),(1294,15369773257),(1295,11437229051170506792998),(1296,76473708689106284932571256),(1298,74962182511230070920511590),(1299,3088695),(1300,1116998269227999352),(1301,123709554950289),(1302,206716306792489),(1303,1116992224732577846),(1304,16711950546),(1305,136347831435329),(1306,136904768757961),(1307,12101532530700077023249),(1308,139103590424757),(1309,98962556592180),(1310,1540285504695230534),(1311,123153691705409),(1312,123709957603473),(1313,1950106471568433205),(1314,1108012517094449353),(1315,1013428677843878047),(1316,1135043454063018049),(1317,15369699529),(1318,8523220018653901873302),(1319,1067452079008948356),(1320,123709018079327),(1321,139104060186781),(1322,139104999710877),(1323,15101255890),(1324,900825487114215496),(1325,123709554417745),(1326,1396185707164639263),(1327,1400686560898859058),(1328,136904298799264),(1329,1261048029985816593),(1330,16711999704),(1331,986376289995956364),(1332,262474421489161483201370275844),(1333,1013431975909269661),(1334,136905708314840),(1336,139104127238318),(1338,136904768757975),(1339,1013431976445862045),(1340,16711876809),(1341,1013416031178432666),(1342,9335160514364218769591),(1343,16711491651),(1344,16979968157),(1345,26297162171439285639913479),(1346,1139547610291699765),(1347,136904834859108),(1348,1139547607807819828),(1349,1261061224729329681),(1352,136902150111284),(1353,9187455929888497270838),(1354,8301904120267162320926),(1355,1044962121036144816),(1356,76473819473161766164832376),(1357,11363649245956488470569),(1358,8412724196295184293984),(1360,8412526037911579992116),(1361,869299194305052705),(1362,860290895471444125),(1363,7121262956101197553687),(1365,8523409182482702393513),(1366,1139536612759666865),(1368,1139538263033880752),(1369,1076487319165960318),(1371,1139541012484046974),(1372,71335183677961894102442152),(1376,1013428677374501023),(1377,1261055727171272711),(1378,1265563178176593975),(1379,11363464594523139973161),(1380,1044948926493753519),(1381,8621046651157975999391358970568708),(1382,1130507972356915350),(1383,1950098772973502481),(1384,1026930677478531177),(1385,1035920281728655465),(1386,1026913082138239049),(1387,76473819396606069923455102),(1388,1013430327178428575),(1389,8486529193585601749044),(1390,16980402364),(1392,1126021967331451037),(1394,1139516821348810909),(1395,1139516819335536797),(1396,465523892125549894528636553847863903436804),(1397,11437553313092724973609),(1398,125908712800453),(1399,1139537711600033949),(1400,3468379739159299014663),(1401,1139532766213562525),(1402,126038264795765940085497897),(1403,7221164288196992495284364654321705),(1404,14698610884),(1407,136349911810101),(1408,126454307012661),(1409,9335169500120177639477),(1410,9335169500118164373557),(1411,136351657033781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732400,get4 s2732400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14410aca3b102d 0x3743744037806e 0x1464238895050e 0x2444179831f0421) (w 0x1c5402d86d10cd6 0x584143847d11b6 0x182a108c38701ba 0x25bc1d9427b8bce)) (q (w 0x59404a8a0c8507 0x17c0fe879d035e 0x8341378283009e 0x133c06187bd1502) (w 0x6c40de821109e6 0x22540288551070e 0x18453f857f08e6 0x37442f8161119e))) (q (q (w 0xdc16282cd0cf2 0x128453c40518116 0x1460458051037b 0x281c38a86331485) (w 0x14442a883870076 0x1c8a108c0dd0992 0x144321821111f6 0x19e42bf860500c2)) (q (w 0x22c01b82c5059a 0x107445f897280a3 0x9fc2e685d50896 0x168446d805f0f3a) (w 0x2322030c0dd02c2 0x1ef410c8af315da 0x18426084cf0186 0x132a030c473070e)))) (q (q (q (w 0x2252108c375119a 0x2bb2030c85f00c2 0xbce4b988c90c2e 0x18432185190432) (w 0x15fc02885a10422 0xdc16282cd0cf2 0x23c3de40518116 0x25ec57640618186)) (q (w 0x16844fc89df0b72 0x1440308076860f 0x1860458037059a 0x184321808f0a31) (w 0xdc166805100ee 0xdc16682150116 0x176c29c40378116 0x1a6a028c9510562))) (q (q (w 0x2bc446d805b017e 0x1de279828280c3 0x3741c380630cce 0x3e41a284cc811f) (w 0x1acc2ef8050842b 0x113c1e2838100a3 0x854027805d0f3a 0x12842be82c910be)) (q (w 0x6e406e808f112a 0x22542d08210811f 0x15342a98559117a 0x1ef40ad808b011e) (w 0x2b72047c03703de 0x1c42a385bb060a 0xe0403b847c8423 0x19f40d8870d0422))))) (q (q (q (q (w 0x18c2af80f9042a 0xb2444a88bd10be 0x1fcc2b4856f060e 0x22c06e808f118a) (w 0xdc0f787bd02b6 0x211c15f803680ef 0x1de409808b00ee 0x190c047c2c90825)) (q (w 0x1de01b808b00ee 0x22c03b82cb006d 0x2bd42f5898c806f 0x1d7439587670cd6) (w 0x11bc1b283ec80ef 0x18ac31785eb0b2e 0x1cac03b808b85de 0x2a7401b86070eba))) (q (q (w 0x20844578807114e 0x237c3d14077806e 0x189a0adc2d30186 0x24f42f585dd10ea) (w 0x22c0c6872b15ea 0xc4c08f408b8e56 0xd440ba811e8423 0x16a430c89bd0666)) (q (w 0x22c108862f0c56 0x181c3b3875d0cd6 0x2bfa108c49d0ed6 0x26f4199835102ea) (w 0x18bc31585a90c32 0x56c16982111606 0x1124344415b80ee 0x604286810511ce)))) (q (q (q (w 0x56c108c8ef069e 0x162c052415b80ee 0x1614412886308b6 0x20ac55088230ff2) (w 0x1cc43c14305903a 0x3e40a681570f86 0xc142dd81d3028e 0xd3c1a6899b0f4a)) (q (w 0x207403182d30626 0x32c56641478ff2 0xc140a581d301f2 0x26f410b833306a2) (w 0x18bc31585a90c32 0xb4c40e8063028e 0x35c4b241478ff2 0x5bc0bb87c30f06))) (q (q (w 0x1bdc0a381810296 0x1d6c3b28685123e 0x1fe455086070ece 0x1de03b815b1056) (w 0x294c0a3c0c30f61 0x282a0adc8210b42 0x1104181899b0666 0x17ac30b846f15da)) (q (w 0x16840ad862f0c4e 0x1de16b803700ee 0x1612045c91b0115 0x9842e885d50b76) (w 0x203c448806303d2 0x224403187de82b7 0xb5e0dc85b485a7 0x22a4338863105bd)))))) (q (q (q (q (q (w 0x11aa16fc83b100e 0x247c16f8a45094a 0x169c3fa86070eb6 0x178c2f586170576) (w 0x11cc4878add0c5e 0x214418688a7153a 0xdc45788b30c82 0xcc41db42df80ee)) (q (w 0x39626b80e50607 0x2144182c6411165 0x22bc16f8a39060f 0x1f6a16fc077006e) (w 0x3e40a5814d12ae 0x231456b889500c6 0x1d6c342891f0a8a 0x1bf4303859f0ece))) (q (q (w 0x1de406e8409047a 0x193442386b913ca 0x204c45e86d50f7a 0xd0c0f780370c3e) (w 0xc3456e867b0576 0xc0a18fc90f0c2e 0x5bc4fe430389ae 0x174c2a683030f82)) (q (w 0xccc06e84410b7a 0x19ec1e687fb13ca 0xc0e48786170c32 0x11ba1a0c49d08d5) (w 0x243c2f583d5130e 0xc3444283d2868b 0x1d74395890f0bd6 0x169c181855d0c0e)))) (q (q (q (w 0xc0e15d830d0c5e 0x11042de83450ba5 0x7741a2c9e50666 0x186433d831f0606) (w 0x18bc2d3890f0c2e 0xc0e16f8077061a 0x18641818345029d 0x1dc16f867b121e)) (q (w 0x32c52688c4829f 0x1f7c07c83870fb6 0xd9444a806312c6 0xc0e235846f093a) (w 0x18c26086b71129 0x52218fc0f908f2 0x2adc0a4c09d09ca 0x32c06b87db067e))) (q (q (w 0x117c05c8627063e 0xc0c10985eb08aa 0x1d94342870d0dee 0x181c14887670eb6) (w 0x1ef4423815913ca 0x22f442f88130daa 0xc0e33d81ef1082 0x152c2f4850f0119)) (q (w 0x21540e985bb0bfe 0x21344b183870702 0x11ac237849d06ca 0x10b404e87c6811b) (w 0x11ec26084d70702 0xcfc0a4431f88f2 0xc7c06580d70f8e 0x169c1e884410b7a))))) (q (q (q (q (w 0x115422f80b90c4e 0xb5404682130bd6 0x1d94395870d0dee 0x2794303875d0eb6) (w 0x19043fe88530aba 0xb7c33d81ef0606 0x1aa2046c14f00ee 0x4c43f0826501fa)) (q (w 0x1a04345870d0d42 0xca406b82d30cfa 0x564463887b09ae 0x3f644880630abe) (w 0xd1c31a832115d1 0x5b4132879904d2 0x142438686a10dbe 0x10bc33e86810d06))) (q (q (w 0x231c43d81fb01f2 0x249a0fdc0630abe 0x18c41a388d903b6 0x9942da845b064e) (w 0x1a94395870d123e 0x1be437986f10dc2 0x197c460838712c6 0x32c06880db149a)) (q (w 0x3f43eb89fb03f6 0x54015877505de 0x8f4463887b06fe 0xd94148885b02b2) (w 0x224403188b90abe 0x1a840ad40d1901e 0xb4c07e8681031e 0x203c448855f047a)))) (q (q (q (w 0x16143b040db9172 0x36c3eb80e9149a 0x11241bd86270bc6 0x11bc24e80d10b4e) (w 0x84c0f787b908d6 0x216c46a867b13ca 0x53c04682d50522 0x2aa06dc07705be)) (q (w 0x10a4130804f13d2 0xd1c3ef847102f2 0x1a1424e81810d6e 0x30438a80fd0dc2) (w 0x135c19480d708f2 0x1ee442d81590fae 0xa8c01640fd8882 0x344074808700de))) (q (q (w 0x27f435b814902da 0x203c07e89fb067e 0x235411e87b91172 0x2e422a814f05aa) (w 0x18ac177821303de 0x17ac31385a70ee6 0x2344f280db08be 0xb603b82df0cf6)) (q (w 0xec456687070df1 0x2314037c38705aa 0x172c12882530ac6 0x2bb422085bd0ba2) (w 0x284c44a846f06ca 0x5642b080630bd6 0x217c409889513ca 0x185c2d0867b062e))))))) (q (q (q (q (q (q (w 0x17ac509890b061a 0x55c037408792e6 0x94c2b1878710aa 0x17442e5825104ea) (w 0xd9457684410b7a 0x284c426806308de 0xdcc4f285eb0ffa 0x21c32087fd0f52)) (q (w 0x185c2d0867b03de 0xb44b9890b061a 0x2302043c2df00ee 0x94c2a6856300de) (w 0x16f42e885cb04a2 0x11bc1b28aed0882 0x203c509889100c6 0x1ee44f281590bd6))) (q (q (w 0x185c186808710b6 0xb42d089731216 0x1dc0f782df0cf6 0x1be4cd8672805b) (w 0xef412c83770b21 0x11bc23a84a5077e 0x51a03bc20d08d6 0x11cc03b85eb14aa)) (q (w 0xb1c410806f04fa 0x21e319891080ef 0xc1c01b80770059 0x85a03bc037115e) (w 0x18642d5827706aa 0x2362bb85a10bd2 0x2e613e83551335 0xbcc04689bf060e)))) (q (q (q (w 0x22bc03b85a10aee 0x105203bc02d006e 0x1ac20a40d194aa 0x34430b86b901b7) (w 0x18bc30b8ab681d3 0x3a4417830d121e 0x3f61fc845a81d3 0x15b445e8895118a)) (q (w 0x167c4dd85d30a9a 0x3a420484410b7a 0x187c32687790dfa 0x8f413e8343006e) (w 0x72c03840e980de 0xe842fa86030ada 0x24003850f0536 0x11bc1b2837f0a36))) (q (q (w 0x185c22f86270b2e 0x17420a7c21307be 0x53c34485a70892 0x10620a7c27d1376) (w 0x17d414d800d0b06 0x3630b845f0c4e 0x4434483610681 0xc20adc00f0016)) (q (w 0x2fc061832d037e 0x11bc1b283f31222 0x17ac15081950322 0x169c317862705de) (w 0xd8c301800d02b6 0x19ac395814f0b76 0x181c3b3875d0da2 0x8f41098473050e))))) (q (q (q (q (w 0xc6153800300de 0x27420a7c15714c5 0x290404a81f902fe 0x20740a7878308a2) (w 0xcf457281810f4a 0x1d9c3e1868502de 0x9f406e860701ca 0x2b9408f415b80de)) (q (w 0xc43e8816f067a 0xc6037815b01ca 0xd0c06182fb0dc9 0xc61608031102a) (w 0x114315834904bd 0x72c03886170742 0x9f445a87190b76 0x16ec58041958a9a))) (q (q (w 0x153c0ca86db1376 0x15340bf84730ab6 0x295408f419584fa 0x5fc0ca81dd0c2e) (w 0x2b6a08fc27d0a9a 0xc408f88731556 0x1dc074806f04fa 0xc601682c7005a)) (q (w 0x176c3e585350fa5 0x6c412f8479013a 0xac418e86350c66 0x1b44386891f1222) (w 0xa1c3b3875b01ba 0x26ec0ad80e50c0e 0x11042e9856d0a9a 0x47e03785bd04fa)))) (q (q (q (w 0x16dc3e289b113f9 0x20f4303875b0e1a 0xdc160811f106e 0x174c2b6854d01d2) (w 0x1bc2de89bb0882 0xb401882c704fa 0x135c27e403180ee 0x1f5c5738afe81d3)) (q (w 0xd0c1c380e911fa 0x24ac0038590823f 0x15b40e580710742 0x9f4239811f1182) (w 0x2244415806f041a 0x112447e850882b7 0x281c3b980e90982 0x180c0068511070e))) (q (q (w 0x16bc2dd83631182 0x22e41a1889102b6 0xb0442180dd0426 0x2354415847300de) (w 0x56e36d8afe801b 0x2bfa006c82b001a 0x5fc3b9861714aa 0x20ac13e800d0a9a)) (q (w 0x15b408f88c0801b 0x26ec2e9889111aa 0x210c00684410b7a 0x1bc13e82c11056) (w 0xb401b8031058e 0x169c344400d80ee 0x140a018c8e711e2 0xd4c35c411f8892)))))) (q (q (q (q (q (w 0x1f7a0cac49d11ce 0xe1c46241db80be 0x1f7c3de847d0e06 0x7763ed80c301ae) (w 0x1d9c34284c109be 0x7e6303875b0e1a 0x12ec3ed81db0f39 0x12dc171831b0216)) (q (w 0x189c31585a903f2 0x20bc42f861708be 0x76e30387670d0a 0x15b42d7845b1189) (w 0x9dc0fcc17f0ba2 0x169c22486270c32 0x1d6c48f81db0d72 0x22f444a84bd0c0e))) (q (q (w 0x243b14195832a 0x1fb415841138226 0xd9428d85dd0a22 0x30405e803308de) (w 0x1a1436880dd01f2 0x1c343ae872b0ece 0x211a05ec6070eb6 0x189c2cb80bd057a)) (q (w 0x8f40ec861708be 0x12f40f787bd1106 0x11240fc41db917a 0x247c0ed86b90b4e) (w 0x1ef40ac86070eb6 0x22f442f8895097a 0x19ec4f2826f03de 0x7e647386b883b7)))) (q (q (q (w 0x76c24e858102fe 0x65433d89e504de 0x137c57987a8832b 0x76e07287c70186) (w 0x2a040fdc5ff0af5 0x11f43d488550702 0x35c06185b704a3 0x94e26084df0f8e)) (q (w 0x274c3e385b710a9 0xc6c0e3810b0242 0x94c25b82e3042e 0x18ac2d481db1062) (w 0x11cc30b845f0c4e 0x205c303875b0e1a 0x42e429884d0ab6 0x15b42d7845b10a9))) (q (q (w 0x186413b817f0ba2 0xf442d384490c4e 0x181c3ad891f0216 0x42e429884d0ab6) (w 0x1274473835307a1 0x3944d1410b8216 0x486429884d0ab6 0x76e0a581570f2d)) (q (w 0x137c0ed80bd1345 0x189c2cb81210f8e 0x21240ec861708be 0x279411e81ef0f52) (w 0x214c426855b0cf6 0x16bc07e8854817b 0x11240bf85d10ada 0x156c05e83d10b4e))))) (q (q (q (q (w 0x27941378853109a 0xf4205ec10b0cf6 0x12742c0817f11ce 0x19ec4f2826f017a) (w 0x2f60ca86410216 0x3f626084e503b9 0x1ef402f84bb0f39 0x1d9c34280c30fbe)) (q (w 0x5a420a410b8c0e 0x3f44ed810b0fb6 0x1d9c3ad86850e1a 0x225425e882f0c0e) (w 0x24c1af40fd90be 0x12b43f04093885a 0x1d2c358841b0b26 0xd9c2cf87490e9e))) (q (q (w 0x146c32388f706d2 0x1d6c395870d123e 0x14441c386070eba 0x233c4418895118a) (w 0x165c2a6856d117a 0x9bc2de85d10ba6 0x110420489e5047a 0xd7c216410b8cf6)) (q (w 0x3f608580fc8243 0x8bc085c31902f1 0x109c4dd826f04fe 0x12740c086b7087a) (w 0x215207ec0fd032b 0x3942db8831039a 0x139421384210f8e 0x736303875b0e1a)))) (q (q (q (w 0x30c06b82511061 0x1c3426b80e50b6e 0x26a2072c6070eb6 0x7344ed80e50186) (w 0x21342ad80fd102e 0x3ec3fb40e590a6 0xda41b3803501fe 0x18cc28d81330262)) (q (w 0x1d04503868f0e56 0x35c0a687150e1e 0xe1c28884d70b6e 0x20c448c8606806b) (w 0x72412f831d067e 0x139404e842d06be 0x21541c380350f8e 0x17442e985970ada))) (q (q (w 0x27943d4826f0b7a 0x156c07281ef0cf6 0x11042048473109a 0x1904429884910ae) (w 0x2f40ca80bd01fa 0x11bc5018122817b 0x239c25887b90a02 0x13bc06183df08be)) (q (w 0x2b3442140e588e6 0x96450380cb01ba 0x16fc288838704b6 0x16bc2a6856d1182) (w 0x186413b85d10baa 0x27ec2d384490c4e 0x224445c84c101ca 0x23040fd884281cb)))))))) (q (q (q (q (q (q (q (w 0x19f41c083870d2a 0x1e6402f87df11b6 0x30c3dc8a810976 0x54c26b832901ae) (w 0xb8c2d4831a81f7 0x117c25b86270c56 0x15b42df40fd8c2e 0x186410b8923045a)) (q (w 0x11243178627022a 0x3f607e87730b4e 0x2bcc0b4877f0ee5 0x39407d87d701fa) (w 0x2354448885b1056 0x281c2d8803481cb 0x15b44608511070e 0x1ee4463887b0a9a))) (q (q (w 0xe1c50340fd81ae 0x2304288855101ff 0x3f42e985af0b76 0x239c31384ff0b2e) (w 0x1f5c27780d70c2e 0x11cc46a88911172 0x19ec4f2826f03de 0x1dc00680bd01ca)) (q (w 0x28ba07ec4c1005a 0x14441c38a0701ba 0x15342b685af1182 0x169c224817f0ba2) (w 0x22e426080fd13f6 0x19ec4f2826f1122 0x1dc00680bd01ca 0x44c25b40fd805a)))) (q (q (q (w 0x44e3b9861708be 0x16bc460851101fd 0x5fc2e8854d0ada 0x35c08985a70892) (w 0x224445c87d709ae 0x2794137821303de 0x37414140ff8cf6 0x1e6415e805f1086)) (q (w 0x1332089c42f08a2 0x71c42180dd064a 0x1e6412f805f0362 0x4560b681370272) (w 0xe041c388671181 0x230415185c88263 0x44c26685510362 0x210c09880dd064a))) (q (q (w 0x17143cc82bd00be 0x11cc08a85091482 0x279413782131122 0x2b3c39c41138cf6) (w 0x154429a879901ba 0x23040b688430a22 0x17042dd8509057a 0x189c31581130b5e)) (q (w 0x224430b845f096e 0x1ee40ac867b13ca 0x22141d8411383de 0x14d402f87370dee) (w 0x23043cc8511070e 0x15b42f585af02da 0x189c2e885090a9a 0x1dcc2d3844902fe))))) (q (q (q (q (w 0x9bc07e80ff0226 0x2354072867b13ca 0x2f442d88b91122 0x396006802d00ee) (w 0x189c2d388e70ee5 0x2f4072849d1532 0x3960168077001a 0xe1c3a084ab00c1)) (q (w 0x9bc2e9856d1182 0x30c3dc8a81047a 0x109c3eb80d702a6 0x21ec0ec84c109ca) (w 0x2244220885b1172 0x18c447b40619056 0x3f62a8838711b2 0x3ec3eb816915fd))) (q (q (w 0x20ac46a806113b6 0x2f444880e510b6 0x1860168077001a 0x21ec27280350fad) (w 0x15343dc8409118e 0x24a01ac56d1182 0x24e1f283db0132 0x236c33e86311339)) (q (w 0xcfc42180dd01f2 0x10b41af80490292 0x5e402f809d022a 0xd44ed80930f32) (w 0x165c460838711aa 0x174c2e8854d0ada 0x1ee413785bd02b2 0x1840f7867b13ca)))) (q (q (q (w 0x216c45c84731122 0x1104006802d017a 0x42a01ac07701ca 0x109c4dd826f04fe) (w 0x60451086b7087a 0x2f40728035093a 0x3603b802d001a 0xd64b9808d05e5)) (q (w 0x142006c02d001a 0x1260dc802d81ba 0xb60dc83870059 0xaaa028c5e708dd) (w 0x1ce437480e701c2 0xa1c16b81b900ae 0x22a4061813480af 0xb0c41d805700c3))) (q (q (w 0x187c40382c91042 0xd0c45388ab10d2 0x193c3bd86d7059a 0xdc00686050c3e) (w 0xbf409340578686 0x222402b88b280ef 0x177c50a4057806e 0x15a42dd82af00e2)) (q (w 0x19f445486690e1a 0x85407c81b10372 0x19ec4f287b102b2 0x37403180c703de) (w 0x3440388b3064a 0x22ca046c03710a2 0x18c423e4093806e 0x1b3439a838708b6)))))) (q (q (q (q (q (w 0x244403086cf0e26 0x374153800d1042 0xb2c030c325006e 0x23442888a70126) (w 0xdc444800d00ae 0x24f42ef80fc80af 0x1ca4335870d123e 0x18ac57b82ef0e5e)) (q (w 0x23628880370c4e 0x29422d826113e1 0x1a7c379873303d2 0x18c177862515ea) (w 0x2662f58387031a 0x18bc2cb888510d9 0xe1c04685eb0132 0x3ba046c0630a22))) (q (q (w 0x1f741c08af506ca 0x16ec21880710bde 0xbbc3d88a8115de 0x22a42b48a7d0186) (w 0x18c2fd8821011a 0x22cc16288071112 0x3445380571076 0x15c41d82bf006e)) (q (w 0x24da02bc037001a 0x25cc48585490bd2 0x15c046c5730b42 0xb2c4104099801a) (w 0xbcc10c87b10186 0xdc0068099017b 0x15e00681bd00ae 0x20ec42880610125)))) (q (q (q (w 0x201c16282cd0596 0x15c00680370abe 0x229c05e808c80c3 0x186006803700c2) (w 0x184444854d0e75 0x15e006803700ae 0x191c1d484d912c5 0x1bcc387877b070e)) (q (w 0x22c32788550d3e 0x181401b861f14ca 0x21240068057093e 0x1ff440b884d031a) (w 0x3402b849f0422 0x1e0201bc00d011e 0xa4214805f0156 0x1d7c281886d004a))) (q (q (w 0x11042cb85c706ca 0x200c01888f108e2 0x1862888803070e 0x9a43c487950369) (w 0x7a40f282890516 0x19ac3c682a104ca 0xbbc214872f0156 0x1c1400a80250052)) (q (w 0x171c3af862b0a06 0x11c42f584410b2e 0x1834518803111e2 0x1a7c0c6849f04f6) (w 0x9ec30680610116 0x28ac3c94061893e 0x7a43e9826902d2 0x19fc34f87b50fbe))))) (q (q (q (q (w 0x18c0c6808b0186 0x2994030888d1016 0x23842814061893e 0x11c422a844106ca) (w 0x18c24f8a310062 0x1fe440e88250117 0xdc24f8a6500c2 0x2b02030c00d00ae)) (q (w 0x10a4055408f8882 0x27a42818179004a 0x41404785c70ebe 0xc447884710882) (w 0xd0c03081ef0cf6 0x127c13d860d006e 0x2a1a018c00d00ae 0x127c13d860d0116))) (q (q (w 0x15c01888091116 0x9ec306857f001a 0xc60068057093e 0x15cc4b985e3128d) (w 0xc600680570062 0x15c018854d0409 0x127c38f4031801a 0x10a40558178806f)) (q (w 0x22e01b84ca80c3 0x34018c0570062 0x15e2208224801b 0x1192049c29d059d) (w 0x1c4334870d0702 0x133407c81b10cfa 0x19ec4f2409981ba 0x31e2ac802c817b)))) (q (q (q (w 0x82070c56b152d 0xf9a010c0ad046e 0x242c2f48311061a 0x11da072c5a112e6) (w 0x38a077c35706b2 0x4a206fc7e101be 0x174a071ca050e2e 0x2fc33040fb9566)) (q (w 0xff429440fd818a 0x155444a40ff87fe 0xe1c4b4410b918a 0x45654a87fc8227) (w 0xf2a098c49d06a5 0x1164362413381ba 0x35c0a680f8826b 0x56619a89848293))) (q (q (w 0x27520b6c2130179 0x5d4283417f8b72 0x71e0d98298832b 0x28f20e4c4df0a09) (w 0x75a0e6c40f081a 0x75e2a185410096 0x207a0edc6411149 0x1df20eec7af0186)) (q (w 0x1e1a0aec15d02a6 0x5760ae87c702a2 0x1eba0fdc311095d 0x84e40f80c311be) (w 0x18c4ad823f03d1 0x285c1094215831a 0x2602109c00d0576 0x157444c421980ba))))))) (q (q (q (q (q (q (w 0x1d5a112c8051142 0x3432e422d8892 0x3cc076835c845f 0x3ce00b80f881db) (w 0x15020c9c1930a39 0x8de2fb85130aca 0x2b1a11fcaed08d1 0x1594296425185ee)) (q (w 0x9662d78a0684a7 0x99622b84d111b1 0x11f213ac00d103d 0x2b2c36042778706) (w 0x26ca144c2870d7a 0x196c0df429182de 0xa6e24a846c8533 0x8e429782311355))) (q (q (w 0xa8e00688d28473 0x1f9a155c0bf0ca9 0xa9c00189291222 0x374438847885a7) (w 0xb2c41742d78cae 0x192446b42df91aa 0xbee42f82e3801a 0x229424f88b30592)) (q (w 0xe740bf4303892a 0x11b44c3860c8623 0x2424002845d0346 0x27e218bc813114a) (w 0x10fc2e743199566 0x1e72064c0c91566 0x13c02e83c7089e 0x231401688948637)))) (q (q (q (w 0x18342a68a650996 0xafc4238813005b 0x8d40bd431f862e 0x2252190c20d0456) (w 0xc844cc8327818e 0x17dc3f9860908da 0xc5c409831f0bce 0x20bc18182bf108e)) (q (w 0x229218bc8d505be 0xb6235845d005a 0x204c15f8609108e 0x1fca181c30303fe) (w 0x22ca18fc909018e 0x20bc16f83170606 0x127c01642df91aa 0x6b2016c813063e))) (q (q (w 0x11c4181c02b0a4a 0xb442385fb128e 0x6b2016c49f053a 0x127c2388a1d0056) (w 0xb614e802d112a 0xc8218bc02b08e1 0x6b40d385731262 0xc7e46a829d062e)) (q (w 0x229401682fb1165 0x1afc07c4321892a 0x19b2194c0dd126a 0x117c18c88c5018e) (w 0x128444a881308de 0x175218cc495114a 0x1fcc1c0817f08a6 0x1f6c1c98983118a))))) (q (q (q (q (w 0x8cc094817102ce 0xc0c293822b0462 0x229445983190bc2 0x128444a8063092a) (w 0x15cc4a2422b9026 0x8ae11583790fba 0x4a423784b305f9 0x8c4004802b024e)) (q (w 0x27640d481ad041e 0xa7406187bd0456 0x235418f8321005a 0x83e27383ce805b) (w 0x22da115c2cd10bd 0x141c28681050892 0xb8c459849f02d2 0x8ac0f98515114a))) (q (q (w 0xa6a082c0c30f7a 0x2fc3f6422b88ba 0xca415880f30066 0x1cf217ec28701ba) (w 0x2352075c0eb01e2 0x3c616f802d020a 0x2292082c1f30a29 0xb446a8105001a)) (q (w 0x24d448088f283e7 0xb144528847086a 0xb3442f82f5020a 0x23540c181f311ae) (w 0xb7c07887db005a 0x191448588d6805b 0x41632288b281e3 0xbca0f9c063097d)))) (q (q (q (w 0x80407880e50172 0x1b7440940b98c0a 0x235a072c26104fe 0xb429386450172) (w 0x2e648984911166 0xe6029803901f1 0x6a05cc0b90035 0x1b6205cc0b90a4a)) (q (w 0x140d64047808e 0x3c605c881308e6 0x3c6078802b0035 0x11740788a571165) (w 0x4be09788b281e3 0x23140d8856d0a8d 0x1774287851107ea 0x1d74368872b0a3e))) (q (q (w 0x211c3ed86070ece 0x3b407584830902 0x2cc39e40ed86ca 0xe4122839f0fda) (w 0xfd44ff848f01e6 0x1f6c276815501aa 0x23142fe88b31106 0x5ac14a82d08167)) (q (w 0x39405580b1026e 0x1e741c083b1009e 0x4f4058404f819a 0x7ac2a340e58156) (w 0x123c13f80e503ea 0x2cc026873d009e 0x14443ce88c50bfa 0x147c06685dd0a1e)))))) (q (q (q (q (q (w 0x1a14352872b0dee 0x1d9c3ae87650da2 0x18140c182a70c0e 0xac1b281d908ba) (w 0xb04100404d9166 0x3b402688470c0a 0xf6c1ef840307fa 0x225425e837f1166)) (q (w 0x60c48984930922 0x2e4016802b117a 0x21ac42f404d81e2 0x136026801a809f) (w 0x2002059c49d0209 0xb040d340b98a26 0x4a40ba8104819b 0x30c3de80cd0466))) (q (q (w 0x20bc452800d11ae 0x3d40b3812881cb 0x30c3de80e5004e 0x10bc11340e5905e) (w 0x1b6c284836f112a 0x1bac32288b30792 0x145c32b86610e3a 0xb0440981a90e36)) (q (w 0xa2c47681670982 0x30c15087bd0bbe 0x1a94335870d0dee 0x181c3b3875b0eca) (w 0x3446b81831106 0xbbc41780cb114a 0xb415d80e50462 0x13407a812b002a)))) (q (q (q (w 0x15840ce8894802b 0x22cc16088130352 0x8c00a88d70c8a 0x39411888a5001a) (w 0x334016804d0576 0x13415d80e50462 0x14415c4015805a 0x79415081b1050a)) (q (w 0x28b43b386a50cd6 0x67444a80630ac2 0x6a40d385e10046 0x8c44de82c11026) (w 0x146417818305de 0x30c3de81750251 0x144160882f0936 0x3446b86451166))) (q (q (w 0xb400a82bb114a 0x1b6c0824015809a 0x3446b82f90f7a 0x22cc24e831680a3) (w 0x33600688d70c8a 0x8d432289a71165 0x12f413e80cd035e 0xe2066c00d11ae)) (q (w 0x1443f688951546 0xbbc17b82f1037e 0xc7412280bf018a 0x19ac48882b1126a) (w 0x220c46786d10d0a 0x76406e800d11ae 0x21201cc27d050e 0x16ec2e9899708a2))))) (q (q (q (q (w 0x4a409282e7042e 0xbe43de817506a2 0x108c2e9405185de 0x25f401785bb01cb) (w 0x2fc06287bd0fda 0xd440d888830186 0xc7412282fd0296 0x19a434189110562)) (q (w 0x14449a86bd0d86 0x225408585550a26 0x37400688d71106 0x672028c54d050e) (w 0x1914459805103e2 0x60c13e80390e2a 0x67c0ec800d11ae 0xe641780cd0336))) (q (q (w 0xf403a812d08f9 0x82c0df87ed0066 0x2fc06282f705e2 0x24441588935048a) (w 0x1d6c368866b0e1a 0xa1c01c86070ece 0x233c0ec82c7105e 0x3446b81831106)) (q (w 0x13445280dd0686 0xce0168015108e 0x31401cc2f1038d 0xac449a8251017e) (w 0x14614386d10cd6 0x6744688023149d 0x225436a88b306ea 0x1d9c51686070c8a)))) (q (q (q (w 0x20bc4f988c500a2 0x235c0c18883119e 0x14640980dd001a 0x168c1ca89c70d71) (w 0x12741ba8529111e 0x1b5445988950a26 0x19142a68ad30ac2 0x204c00688d70c0e)) (q (w 0x1f6c0e486b8819b 0x3e40a483950296 0x11343de831b111e 0x191445986db093a) (w 0xf0a076c00d11ae 0x3b2033c39b00ce 0xdd429480ed8b46 0x158436a88950a26))) (q (q (w 0x204c06e854d15a6 0x3c606687670d0a 0x2ce23080b308d1 0xdd4452800d11ae) (w 0x1643f7859e81eb 0x78c0f2869311ba 0x1240dc838d0df6 0x113c033404981ba)) (q (w 0x231407688d080b3 0x3d439e802f0092 0x220c0d2857506ea 0x19e45280dd0306) (w 0x2a2c459849d111d 0xe6c2b580590f3a 0x11ec208839080b3 0x166425380ed88f2))))))))) (q (q (q (q (q (q (q (q (w 0x147c29180c90bb6 0x6ac02c836506e2 0x60c4678007005e 0x14cc45e83a71026) (w 0x27dc076402f8ad6 0x17742ed8599094e 0xdc428f85230192 0xe9c0c183651332)) (q (w 0x1cf202cc56b0a66 0x3446b81a10166 0x5ac4f1847c8167 0xf1c0588381093a) (w 0x1e741b5844f0786 0x12744d640c9914a 0x8c0648a8b1166 0xbc02c80b30356))) (q (q (w 0x3446b88cf0ad6 0x276445e872b01ba 0x1d6c38680f100ce 0x1b4434286a50eba) (w 0x229402880cd0ece 0x6ec02440239026 0x19c45e8023118a 0x1b4440981831106)) (q (w 0x247c3b386a50d0a 0x3c402880cd0eb6 0xc2c0714023914a 0xbe44a814f0f7a) (w 0x112c2528af90d71 0x2a4058841f08a2 0x112c25281f88093 0xfc056844308a2)))) (q (q (q (w 0x27ba02cc9d900da 0x16405880490896 0xbe4ec802f0f3a 0xd94293858d044d) (w 0x3409740498ac6 0x114407d4059914a 0x158c3ce8059138e 0x4a202cc8d10b46)) (q (w 0x53c04287bd0616 0x23442d180590142 0xbc0d181a50092 0x231403a82610296) (w 0x225406380630dba 0x37430281830046 0x1d9c35286851026 0x14406687650dee))) (q (q (w 0x211c01988a501e2 0x56016804d002a 0x1412011c5610db9 0x54027402f893a) (w 0xb402688a5001a 0xb61f8836e802b 0x94a019c4dd079d 0x14ec11b40498a26)) (q (w 0xb62026c5130fe6 0x1d4423e40518af2 0x16606e870d0dda 0x20ba033c37908e1) (w 0x97404f406d8c7a 0x286006882c813f 0xa3c37d845914bd 0x2ce2b985148153))))) (q (q (q (q (w 0x207a064c44b1561 0x8b2050c0a10cea 0x12641cc40cd8882 0x9ec2bf894681c7) (w 0x17e424c8a6c81db 0x3d60b9850c81e3 0x141c28684dd0199 0x284036881681f7)) (q (w 0x4160a689ea80db 0xcc06682910f86 0x5f43c140cd8bf2 0x52c0a681570f86) (w 0x33606680cb01f2 0x20ba096c17501f5 0x299441289750662 0x19a407d816f0f86))) (q (q (w 0x4b43d280cd0cfa 0x2a4416687f900c6 0x18342be881d00da 0x2a42066c4990bf2) (w 0x15f43fc881d018e 0x33440f88250afe 0x179c2518a1081f7 0x2a44063881d0612)) (q (w 0x33440f88250ff2 0x5bc50d412d859a 0x1b443d587c311d6 0x25342d785450e72) (w 0x208c2f3844d120e 0x2074251812d0c1a 0x1fe454881b9018e 0x33440f80fb059a)))) (q (q (q (w 0x33641280a10c3e 0x16fa07dc2751159 0xd42096c5cb04e6 0xa340e3412f92fa) (w 0x20ac31d80a0826f 0x4b42ea413d905e 0xc3c2dd8960825b 0x12c4a7414d92fa)) (q (w 0x492025c5410a86 0x251a084c10912fa 0xebc06641258ad2 0x20ac417813d1042) (w 0x9cc4cd8aac819b 0x5ce2fe8310827b 0x5f657685a311a1 0x195a04fc42b013d))) (q (q (w 0x82029c05b00a6 0x86138816b012a 0x5ca02dc2810ffd 0xa0429e416b8ac6) (w 0x6864e5882a82e7 0x6820afc15f14c5 0x68648984950922 0x7320d1c0c50555)) (q (w 0x641b641a98816 0x6b626f89a08033 0x21420d7c6390e79 0x1320ddc63d0c76) (w 0xf4169404d8aca 0x37448c82b301e6 0x3ce3b386850da2 0xb8a026c5330099)))))) (q (q (q (q (q (w 0x127448341c78c86 0x5fe2b1817e839b 0x44a028c4a100a1 0xa1c05a41138ab2) (w 0x7ae2f48ad6816b 0x1f820f8c55903e5 0x3bc06f41f381de 0x224c2aa88c281bf)) (q (w 0x13e355804e81df 0x186c4be810d02b1 0x13c44148508821b 0xe8c10685be82b3) (w 0x7e6490894c83eb 0x3be085863901dd 0xaba085ca1f03c5 0xa220f1c2dd05b6))) (q (q (w 0x15c449a81e5002e 0x226a00bc18d0372 0x8b633a820b801a 0x19bc118c4e110dd) (w 0xc4c3208854846b 0x8b446088c5123a 0x8b610588e7046a 0x82e11684910415)) (q (w 0x1f62116c00d1021 0x4cc52e88a309c6 0x269c21381f4846b 0x212c02881f7129a) (w 0x734226849f14ca 0x1462bf89470bce 0x6742ec865103f1 0x257c020847f135a)))) (q (q (q (w 0x130422680510702 0x1b443bb86cf0e26 0x15fc24f8a6508e6 0x1444fa889280a3) (w 0xc9424f8a651186 0x1b3c38984c101ba 0xd0c35588d3059e 0x1464168235054e)) (q (w 0x29d20cec4991225 0x3c445d41f58afa 0x38c40841f7831a 0x7e602f879a81c7) (w 0x16dc3dd8a770fb1 0x1adc44942358186 0x4cc3678713046a 0x24c446b88c300a2))) (q (q (w 0x20b4166885d093e 0x211407188a30596 0x146408857f058a 0x24ca071ca651185) (w 0x31c07142358abe 0x228a129c49f00a2 0x94e24f82531226 0x145c2a285af1299)) (q (w 0x9c450988ba84e3 0x73415986cd0e6a 0x230c2f383250372 0x132c2be844d11ae) (w 0x224c24f80dd14ca 0x228a138c05104a6 0x94c449827103ea 0x1f6447a8a4683eb))))) (q (q (q (q (w 0x7c2129c4f101aa 0xac436686a103ee 0xb24416828704a6 0x217406388a30932) (w 0x7de02881b903ea 0x1cd435080c50169 0xb2405040b58d9a 0x94e05a82b08143)) (q (w 0xc2445d80a1050e 0x1440dc81f510ba 0x282138c1f71126 0x7d442e82b1050e) (w 0x22ea050c0510372 0xb2441680b51422 0x14413885e70142 0x224c25181f510ba))) (q (q (w 0x111414840a183ee 0x228c3ec85f90066 0x28406580dd01aa 0x21740fb88930946) (w 0xce24f80e303ea 0xd944a1896d0225 0x144433a84711146 0x299415f88c3105a)) (q (w 0x224c019884500a2 0x127c53688bb093e 0x14601988450bf6 0xcc42285fb0995) (w 0x974055403380a2 0x1c4022825e80a3 0x2292022c56303aa 0x10141d140a18c7a)))) (q (q (q (w 0x33403640e38476 0x1584052406d8c0a 0x75606b847c819b 0x20ba0fac23b1381) (w 0x20ac41780fb0342 0x54403a406d80da 0x186c176405f80be 0x6862a7889a81f7)) (q (w 0x6cc36886a50215 0x7de17f806c8217 0x242c11dc31309d5 0x9c61748a5484bb) (w 0x294c2cb83ed06ca 0x14843ae872b09d6 0x201412e8899044a 0x289c52e425d8c0a))) (q (q (w 0xcf42ad87cd0c0e 0x6040378899110e 0x97413e8351006a 0xd610988390476) (w 0x174c210854b0b09 0x10e412d844113b6 0x185c139825513ba 0x2f40b685a70bc6)) (q (w 0x604487890b15ba 0x1814163830d0c5e 0x225c451803500da 0x190431f8639109e) (w 0x4c0d04035914a 0x5b42f18899044a 0x243c4858add0cf6 0x4e2a68605061a))))))) (q (q (q (q (q (q (w 0x4c0b6c0c300d9 0x4e01a81750f5e 0x221c02e89bb1009 0x10e42de805f00ea) (w 0x243c31786170b4e 0x52c061806d061a 0x5dc3c781750f5e 0xd40b787cd01aa)) (q (w 0x1bc13982131072 0x12a444b40138026 0xb1c03640138026 0x99c0398228806b) (w 0x1cac2cd82230312 0x228c31c88a480e7 0x76c42741a18026 0xc3403641a18342))) (q (q (w 0x89606e807483b7 0x8a628985631399 0x1a9a11dc4911371 0x956309828d065a) (w 0x4da12dc63d10a5 0xb240364137851e 0x9d602e87e484bb 0x22f2129c1b904a5)) (q (w 0x6e449682b1016a 0x204c00a828701ba 0xa1642388a5118a 0x163a144c4a11421) (w 0x19ac54581e904a2 0x21120f4c6850d4a 0xab413a428b801a 0x7942c4822115d6)))) (q (q (q (w 0xf842b880b5002e 0x6e40c68553003a 0x8861618836802f 0xcdc19e85a502f5) (w 0xd340a6417b8696 0x9d62e18ab8829b 0xa3e0de863b1129 0xa460068515110d)) (q (w 0xa3e0de828f1126 0x15cc44680171115 0x200c14782958ad2 0xb0c41b8895059a) (w 0xa3e12e8343037a 0xa12155c2951129 0x15bc26585150bca 0xa9c44a857d059a))) (q (q (w 0x2a4c36342ad84ba 0x884163c2c31076 0xb1a156c28f055a 0x179c14442c7851e) (w 0x2d44538a6d0513 0x201c14381b90562 0x15bc45440b581ba 0x2d63718897016a)) (q (w 0xb341638a610942 0x7fa163c25d051e 0x127c1668803052a 0xa3c16382ad1112) (w 0xb1c110834304ba 0x200c1a182aa83ff 0x8861618837059a 0x18ec44481751329))))) (q (q (q (q (w 0xa42147c1ff112a 0x88614788930442 0xa3e265834f1249 0xa2611082890995) (w 0x1ed205ac0b51075 0x1ecc3d187a7002e 0x5d431d80b48523 0x5c42240b58522)) (q (w 0x5e40888bb1186 0xa1425083430169 0x15f428a856f06c6 0xa1400b80c30586) (w 0x15bc28a82c306c6 0x7fc1a1828f0512 0x97416682210afa 0x2d61438252802f))) (q (q (w 0x1b20ffc4df1271 0x18e420a42218576 0x5b2142c95304a7 0x18e43de42898576) (w 0x5b2147c6db0512 0xa9c14787bb0f6e 0x22520b6c6db0426 0x84c147c8930c72)) (q (w 0x4f42ea416d82da 0x222209ec5630b42 0x65c03b42918552 0x17ac25a82eb08de) (w 0x24412f4077824e 0x424199409183a2 0xa42084c16704e6 0x34009419782da)))) (q (q (q (w 0x74600688968027 0x4a148c63f1025 0x2262009c1971402 0x18ec42e4197801a) (w 0xaa601988b0852b 0x2552002c00500d9 0xaae44987d902aa 0xab60068a3f0551)) (q (w 0x21441568515112d 0xab641d85690586 0x1b215dc63d0551 0x20409d42bf857e) (w 0x7fc0b4800b0efe 0x4ee31e80328103 0xab62fb81250559 0xa2e14588470c76))) (q (q (w 0x299414584951071 0xb1e24a8a648517 0x3445286431311 0xb1c4bf82cf855a) (w 0x235c156828b0586 0x18ec167c2c7059e 0xb0c156895d055a 0x1b2145c2cf0516)) (q (w 0xbec45242ad8596 0x262a165c8b30cea 0xebc16542cf8986 0x16ec4fc89608597) (w 0x7a2106c569041a 0xb5a085c2870216 0x1541da89270866 0x42c37c87150e5e)))))) (q (q (q (q (q (w 0x157c0c680bf018a 0x37403182a70006 0x52c33e895480ab 0xb84260835100b2) (w 0x10942fa84b705ca 0x17dc10682170c36 0x9d414580dd0ad2 0x14ac1bc85a51566)) (q (w 0x15445e8513009a 0x235c45984671026 0x344a38931059a 0x17dc2b482c900da) (w 0x225400a88cf0516 0xb2c1a183650ade 0x13416388a4809b 0xd9c54182d6809b))) (q (q (w 0xa9c0018055124e 0x1c5406280bf050e 0x6342af810b0e5e 0x3446b80dd00c6) (w 0x251c03688a51166 0x204c2b482c90a2a 0xa2c2fb8343059a 0x22f42b78895119e)) (q (w 0x13600a804d0092 0xb2a02ac1c71165 0x9dc3f5404d809a 0x4a409c81268217) (w 0xe2423e41278106 0x18ec02640e781ce 0x144c13a804a8273 0xabc09b82b28097)))) (q (q (q (w 0x13209bc2a70006 0xbdc01c41e98c7a 0x22ea01cc2a70006 0x3743a14197832e) (w 0x9de005836084eb 0x225c00681e90551 0x299424f8851092a 0x3ea0f4c06d0592)) (q (w 0x104c14a40fb884a 0x97402681e900da 0x9de00782768597 0x7a402686430595) (w 0xb2e321884e83d3 0xb46006849f112d 0x772165c00d0595 0x3416882cb03da))) (q (q (w 0x125402681e9053a 0x19a407b82b083bb 0x18c143895b0d3a 0xb2e0b78a4683db) (w 0x21320eec1dd14c9 0x4e445142d1802e 0xb1c1d7889703ba 0xaac4728a5c8273)) (q (w 0x16e44d042ab8fb2 0x5341f78071056e 0x144c0d8810b0702 0x16437682cf0076) (w 0x37415380030e1a 0xee0b384c91196 0x49c03d84171341 0x25f426d82b7066e))))) (q (q (q (q (w 0x2a2c3cd8281041a 0xaac0b3803b0cfa 0x204406280c30f76 0x134321885d059a) (w 0x17dc15488930ad2 0x3742b781dd03d2 0x18ec01dc28b0272 0x17dc09288aa80b3)) (q (w 0x51412b897c80f7 0x119c19b80b706a2 0x144c02589cf0b4a 0x2a6c0c188a70092) (w 0xa1c14e82a70542 0x29940f481dd0516 0x4e423985f70ade 0x13402c82cd100e))) (q (q (w 0x1fd42dc81d68217 0xd4419b8127067a 0x78445382610a26 0xa7c01c82b703da) (w 0x201c03182a705de 0x502092c0c5017e 0x267c02386d90086 0x16941c080b7066e)) (q (w 0x273c289847d08ce 0x60c45384c10092 0x4941508a9b0216 0x1a84341871301f2) (w 0x1b2436686cf1236 0x17dc0ee829d054e 0x30c41487b114ca 0x374166880700c6)))) (q (q (q (w 0x1ec47f81bb050e 0xa2c0f481390076 0x10e02680590256 0x144c02589e7025d) (w 0xe41308586808f 0x157c0628351017e 0x6c402388a7029a 0x10c48882b1063a)) (q (w 0x18c06187b11052 0x23fc0dd82cd100e 0x7a4143829d054e 0x4ac14580dd03ba) (w 0xec026805900f6 0xe62b481390bee 0xe4021c01714b1 0xe6026803b0ade))) (q (q (w 0x8dc4868235114d 0x18dc0d185af0e92 0x201c350877700c6 0x1b441c083890706) (w 0x135c07482cd0d9a 0x1f3c0dd8a5d0662 0xa9c00185330c76 0x183c145813903d2)) (q (w 0x23fc01c803b009a 0x13401d856f0086 0x13741e640398ad2 0x10e185806c8077) (w 0x204400686751009 0x11e40988070c76 0x2b644db80570799 0x1261a187c1022a)))))))) (q (q (q (q (q (w 0x12e4da89b70799 0x1e8c40281751372 0x1b3c38980c30b6e 0x1b424f804914ba) (w 0x202c16182c90ff6 0x11c40980170072 0x13606a805e8093 0x204c40286390459)) (q (w 0x216202bc049101e 0x12440788130262 0x16401d86b680b3 0xee02b813f00ae) (w 0x21202bc56b06b5 0x59c15b8a67061e 0x5ac568405987be 0x18f4409407b8c5a))) (q (q (w 0x1ff4402800d1022 0x203a024c19d0092 0x234205bc0490c42 0x18b403d85a115da) (w 0x3540a7826315aa 0x5dc08a87a30f02 0x1fec025880302ea 0x204410988e70076)) (q (w 0x2dc3fe88130c72 0x20142488049101e 0x203c3ea8811001a 0xa44403403b8092) (w 0xec02340498076 0x1b201dc049101e 0xaf40364047854a 0x12e149806c8093)))) (q (q (q (w 0x69a03dc1a500d9 0xc5403640b7853a 0x45648a806c8217 0x1b2092ca7b00d9) (w 0x19ec0364127921e 0x4fe0f7806c8273 0x1b205ec0bd00d9 0x7c400b406d8452)) (q (w 0x7454288988283 0x9742758a530b2e 0xb3440283431312 0x50200ec0391136) (w 0x6620a0c6c10d42 0x5044024145865a 0x262401c889b059a 0x51445241418686))) (q (q (w 0x33c06c8141028b 0x1af4334893b0562 0x9741438865113a 0x20141a189890372) (w 0x50601c889b059a 0x904354832d1149 0xb344028251113a 0xa1c00e88a30282)) (q (w 0x6661a1898904ba 0x188c27b8947112d 0xcdc2eb835105de 0x16bc2cb85a50a6e) (w 0x6e421785d30baa 0xb3440280170ab2 0x1ebc0b380391136 0x97400e88a30186))))) (q (q (q (w 0x1dbc2b983431312 0x67636687350d92 0x184412a81010c45 0xd44354859f05de) (w 0x169429b83370486 0xe1429685310a1e 0xed405283650b3a 0x1dbc37a8735033a)) (q (w 0x6644a086c90d9a 0x1fa4343873f0e96 0x219444e81830316 0x226c2ac82510372) (w 0x201400b80630072 0x59c06780d5059a 0x50406187af04ea 0x974143801d1146))) (q (w 0x15cc28b83431312 0x247c14c410184c2 0x7c434e80c50cd2 0x219444e8101090e) (w 0x228c143814104a2 0x5c2ac825d003a 0xe444d82cd100a 0x4061a18989019e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,1491011),(2,1026874047126208553),(5,119860593524869),(6,2072663),(7,119860593524871),(8,119860593524883),(9,1139516820878729288),(10,1351806),(11,16711688264),(12,1459208065542299657),(13,1761476),(14,1139547609285271638),(16,515044718680813029445344657553),(17,10921017467326362361892),(22,1459221260285812740),(23,1013431975909335200),(24,16980582487),(25,138555177050236),(26,12953395252),(27,16712130785),(28,2040039),(29,1376296),(33,106115556941876),(34,71939609694261269792940167),(35,103366039732276),(36,12282306612),(37,12550823988),(38,4464580480334823677969),(39,16913006713),(40,72240992360238507778736264),(41,1787969188669833225),(42,123153758740545),(43,1071983719337238694),(44,8080543186434577793156),(45,869299194304897169),(47,4464580480333212991505),(48,37056449636267300702109819199862964360),(51,15369699533),(53,139101979811997),(54,127008962355252),(55,16980123822),(56,1071984270166769830),(57,8458074321168365905515481684746257),(58,544992731664138248),(59,5091471663011341831622502017900684),(61,125905155432500),(63,846771848440160389),(64,619038029468603800243601072261),(67,11437553343881332318261),(68,8302007724501753921695),(69,16711950537),(70,139104932896936),(71,123709555335327),(72,71938096854073946101915783),(73,105565331456053),(76,589329584920166268654061879304),(79,131402243891334),(80,117656133484609),(82,12101532530700077023273),(84,4501446954581060010003),(89,16711983319),(90,3800484172986658922518),(91,774711505958502453),(92,8560329707622524969126),(93,100615985537171),(94,16979968052),(99,463918595274367017),(100,1139538262832316561),(102,12101609091893742321705),(104,1139548157631250485),(109,1139523418619625525),(111,119998505593084561550729220),(112,127007486189744),(113,138554371768461),(114,589329584920792344876689965190),(115,12617996332615961337863),(116,4685864846376405737503),(117,968361341193584766),(118,16711950505),(119,1135033563357323369),(120,136904567431383),(121,13909236878833134862364),(122,1013428677374091409),(125,609134811717835086471494066354),(126,224854557499398),(127,1044961022799651021),(128,616568496951598338781884063767),(129,389329884951174371177438964367626783047694),(130,1261038134314115080),(131,139101174227101),(132,106114751651997),(133,139100905906228),(134,8080543201829485658269),(137,12101528030948740333609),(138,93698687734529903271772193),(139,1004404982089474194),(142,125359358943332),(143,123709958062285),(144,4827783005190447967763901656973446),(146,1013416029567795252),(147,139104999710772),(150,8707908164362255843521),(151,7121298993149788815517),(152,139103322087625),(153,11437553330685716389941),(154,188022797295635),(155,767554863178799545422083964932),(156,16979959860),(157,1135044010395557953),(158,1139537714687377601),(159,16979828788),(160,1391749188418019414),(161,41210571074357361143712565876545994872),(162,3456906805092346305065938137266048766300012550),(163,123155772080181),(164,1261055726500159496),(166,76170886965428710440149149),(167,1261048029784490001),(172,8302034746648736022556),(173,9150598480989967548469),(174,105563720646689),(175,1261061226876813329),(181,127008962699471),(182,1013416031312355400),(185,1071986468787331217),(189,8560325204022562119839),(190,1040457422635385037),(191,1108012517295775942),(192,15101141152),(201,107598382910851810972770309),(202,1013431976446140573),(203,125358687879268),(206,51678789265265632052726850148054515793),(208,14362288214),(212,108211478896886720404004943),(214,76170628674970787597508732),(215,657599221734547577),(218,2150190453584585897409895756611588),(221,123158188253309),(222,2040009),(223,421967749342159459622661963987299036446724),(224,10846928735012546469894),(225,10847144917140509089798),(226,10847144912193109417990),(227,6510272577),(228,8302021240248908120223),(230,123709152665801),(231,8486529217774857560160),(232,139103255052384),(234,1540282755446259743),(237,139101174472756),(239,16912425057),(241,1396149423549374486),(245,9335183031810787975294),(248,10920936402533539455012),(249,119998505593084561550655492),(250,130302598029444),(251,106115557081140),(252,1134986279256662025),(253,16980123821),(255,9224385467181551575197),(256,16644571233),(257,13134568226422474448964),(258,16712007905),(260,58337607564905673344139280),(261,1139537164662710374),(263,9076784491345179041942),(264,1139536065151566017),(265,139103321989303),(266,89464348029153588610981929),(267,12483674284),(268,1261030437732663313),(271,4464580466589988864008),(272,12953509940),(273,13134550210374361653293),(274,4464580488031405080584),(275,12101532530700077006889),(277,16711868612),(279,1116962534630105175),(280,123709555400911),(282,89464237222577361335427080),(284,8449626707038511038621),(285,123709756727456),(287,1031444175932506318),(291,1396146124410445839),(292,7563957791726800871560),(293,1013428677374386321),(294,1022569606016082725675769102377),(296,11363757328498919055401),(297,85770296565813),(299,609136323133382041685091147919),(300,591766774650192435390859231254),(301,1026926276680589412),(302,16711688244),(305,18858582120),(306,12618144960200965808201),(310,1261048032200409105),(312,139101375832221),(314,117658347823127),(315,981900731069595794),(317,2040055),(321,31435023117833409923301384),(322,138548935073845),(324,12953509917),(327,138551887863880),(330,1135012667737251904),(333,136903627784388),(337,136347764326487),(340,138555176222816),(342,16711491636),(349,1135044003818635329),(351,16711606324),(357,1013428677844148383),(360,136902620020800),(372,2056388),(381,105561572778071),(386,123153423269953),(387,123158188204128),(401,2398324448454615752712),(403,7379265139667557081129),(405,144295676237479092629783422816950273032236),(409,12953534641),(411,106115691282591),(430,108311694327940),(432,116008275722372),(437,106114751381520),(447,1026932878649892996),(455,103366958029716177836752903),(466,591805464962424588981524570308),(470,9150634525732254580777),(475,36573843389496062011432982),(476,1396146124611698710),(491,402911604467305548626650698080924291088388),(492,15053020595190753755202),(494,112709740839044),(497,113809252466820),(500,120406322233476),(501,1540282755446136851),(506,1396146124410372127),(509,126035128835749417312296977),(522,10470015029),(529,589329584920792349826102902918),(536,1044962122311065775),(540,981902380337037398),(541,262472305868950137102397882384),(578,8523395679932775022793),(579,1387177408666705956),(580,262474118076966323544475885574),(581,9076770979996205965462),(582,1139536613296578748),(605,123709957578897),(606,1026930674659958889),(610,16980336828),(613,16712122569),(614,2287643984012358369288),(617,188022595969055),(621,869299194304913553),(629,117658213859381),(634,127008492937417),(656,206716307021865),(671,103374594981762691779313686),(674,13208364209366676987945),(705,15101141126),(714,123709957996577),(726,1648378493358686254),(731,12618144960200697258015),(768,544994935452770340),(810,1769950938648330244),(811,1787965337157812228),(812,79173293252617),(813,108210298305266000844955695),(815,1823994134176776196),(816,1842008532686258180),(817,1044961022799282309),(818,1391646373409366038),(820,3383607),(821,3547445),(826,2040023),(827,3514641),(833,3514649),(834,3547417),(838,3514655),(840,3350817),(842,1860038328989499447),(844,3252519),(848,3481897),(850,3547433),(852,1783483730447679532),(854,1819512527466643500),(855,1842030525603495980),(859,15101313225),(860,119860593524862),(869,3137847),(872,3547447),(873,14942340130748496445506),(877,123708548587677),(878,10920940906132697063460),(883,3252549),(886,1860038328989442086),(890,3481929),(891,3514697),(895,14610298737421724516418),(896,7674633752569565028492),(898,13134568225872583925796),(900,106111328239668),(901,117654254436417),(902,3383639),(905,3514711),(912,864771401797632064),(913,16712007896),(914,1134987379439861884),(917,3416421),(926,80273342496894),(928,31133566520765789206003734),(930,107599010100150317097787465),(931,963850593599782998),(934,819735405523927094),(937,1035908187637710950),(938,1008886589873487968),(940,126038486156694824600117289),(943,1067478469435760772),(948,138555109081185),(952,123153691910240),(953,1117012568181407864),(959,123709957972128),(976,15101255876),(991,2576128491667288936085707345477676),(1006,1859780),(1010,32038895664264827462058000),(1013,56826646987983072070380302455825514500),(1014,252559716987521837668862312452),(1016,8412679160296561352741),(1018,1008926177124515936),(1037,1022632168259496368033604354070),(1044,869283245211238428),(1050,100066162040855),(1055,1396151622304055327),(1084,9298185943824139755625),(1086,1116972980930379896),(1103,14905446623357811671084),(1132,12618036868861838114889),(1133,3468379737510031573000),(1137,255044061059611549399232200712),(1139,1794264),(1140,28412966863747914834034705),(1142,1540282755446104086),(1143,16980312252),(1144,16980476120),(1146,9297884160865784561694),(1147,13208364209916567396422),(1150,9150310206077084893214),(1153,1139536614974365892),(1154,8523368657784919367830),(1157,16980418748),(1160,1396163717401862197),(1163,1540300897388216351),(1165,3416373),(1167,3383655),(1172,1396163717401862163),(1181,1396149973036736550),(1187,136905708339425),(1188,136347831435361),(1190,9298230997419579539660),(1193,138548935098421),(1196,14497276100),(1197,89464237222577360865640456),(1200,9298230997419579277484),(1203,123709957595281),(1205,1139538264443338916),(1208,846764701413154949),(1209,16980590821),(1212,1044962121103048879),(1214,106115557081245),(1215,1135012667737473121),(1220,1121513960731312182),(1223,1540300897656692758),(1224,10920927395334150496294),(1229,139101174472878),(1232,1135026966690889852),(1234,13134550211474074664996),(1236,8301899612812734611484),(1239,1013428677173125280),(1240,7121262956101197283358),(1242,1013428677844263072),(1243,123709555318944),(1246,106115691372716),(1250,100063947726902),(1252,846767450393649285),(1255,129757876101284),(1268,108313439338637),(1270,74961702787801061480702072),(1274,12618036868861838041110),(1277,9150598493085333971064),(1280,1761481),(1282,8412661163497083895965),(1283,272378244514564324466885181462),(1287,13134568226422339739653),(1291,1843415),(1292,1062977070509400240),(1298,74962182511230070920511590),(1300,1116998269227999352),(1301,123709554950289),(1302,206716306792489),(1305,136347831435329),(1306,136904768757961),(1307,12101532530700077023249),(1316,1135043454063018049),(1317,15369699529),(1320,123709018079327),(1321,139104060186781),(1322,139104999710877),(1323,15101255890),(1325,123709554417745),(1326,1396185707164639263),(1331,986376289995956364),(1332,262474421489161483201370275844),(1333,1013431975909269661),(1336,139104127238318),(1344,16979968157),(1348,1139547607807819828),(1357,11363649245956488470569),(1362,860290895471444125),(1363,7121262956101197553687),(1377,1261055727171272711),(1378,1265563178176593975),(1380,1044948926493753519),(1388,1013430327178428575),(1390,16980402364),(1392,1126021967331451037),(1401,1139532766213562525),(1407,136349911810101),(1408,126454307012661),(1410,9335169500118164373557),(1411,136351657033781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e3c1238437014d 0x251c26d81bf112e 0xa8417780c501ee 0x944432889d090e) (w 0x7445182870282 0x1a8c33b80cf04ea 0x1a74334893b063a 0x5c2ac806303ce)) (q (w 0x20141a189890372 0x97401c889b059a 0x1a74334893b028a 0x219444e810103ce) (w 0x226c2ac825d0372 0x201400b80630072 0x262406c80cf059a 0x29e13d85730686))) (q (q (w 0x2644243824d0d39 0x9440dc88990fe2 0xd42067c805050e 0x1f3411e897d02f6) (w 0x57c0a581550fca 0x22744a3889701f2 0x15cc06187af04a2 0x1b3435081e704c2)) (q (w 0x1b3c341855900c6 0x29c0dc82870562 0x744518141019e 0xe444d83431312) (w 0xb34402801704ba 0x19541c580a481b3 0x9ac3e686b5033a 0x3e40af80bf02aa)))) (q (q (q (w 0x251c06c8897040e 0x79c0c5826104f6 0x1a8437a868303e2 0x29c15886cd0d9e) (w 0x156403180cf0ae6 0x226c0dc8865002e 0xa1c0a082510072 0x7445183431312)) (q (w 0x7612e82cd100a 0x296248845d047d 0x2352010c02103ed 0x271442240a79492) (w 0x117424b846a819f 0x3de31e88c281b3 0xf5a080c1db1215 0x8bc46a40d381a6))) (q (q (w 0x51600e884e8283 0x760d0801d1141 0x1dc44584155909e 0x9d441c415f83be) (w 0x340d0417b906a 0x118422f82768333 0x68e2d0815e833b 0x15d41ba87dd0a52)) (q (w 0x216a0d2ca4b093a 0x50445041a78442 0x6c40dc8a248283 0x22bc2498140837f) (w 0x292c25081a5093a 0x75e00688a0834b 0xba07ecac301f9 0x3400e402f889a))))) (q (q (q (q (w 0x22444fa88a0803b 0x77e166803a83bb 0xea00eca170039 0x3b44504035806a) (w 0x3b600681a1001a 0x1434281808f00c1 0x171c2e28439004a 0x23c44f484010ebe)) (q (w 0x4fc08588e708e2 0x127c39188ef0126 0x74153800d1142 0x664030c0ed074e) (w 0x126024803a811f 0x15cc2be8061110d 0x28d4443410b8c0a 0x234302810b00c2))) (q (q (w 0x3b401d406183b2 0x17ec4a3406180c2 0x13aa046c0611072 0x9a43c7845101ea) (w 0xbbc3ac869f046a 0x18c24f82bf11de 0x15cc2be8899110e 0xec427808d0a9a)) (q (w 0x18441c82c50426 0x184385889680c3 0x236156803a80c3 0xea030c0610289) (w 0x15fc01d40ed84fa 0x42e189814681eb 0x139c3fa419983b6 0x131427641e189d2)))) (q (q (q (w 0x7b622885d283d3 0x1d520f7c00d0e8d 0x1cf4392801d0c7e 0xd7411581ee841b) (w 0xf8c1f4820d0ee6 0x21f20f7c72507ba 0x34392420d8c96 0xd8414d820c8427)) (q (w 0x7bc39087a10eaa 0x7be109874706ba 0x182106c5810075 0x18fc1174213801a) (w 0x78627181e08453 0x26ba0bec3db02f9 0x157c10a422d893a 0x1162dd8044842b))) (q (q (w 0x4a2010c0430041 0x15dc01d407780ee 0x8de2b3803a845f 0xea11ec56d0075) (w 0xb0401d4241858a 0x91e13f803a8487 0xea126c26f0075 0x1a401d406580ca)) (q (w 0x72e0e5803a80d3 0xea0cdc19b0075 0x7f401d419f833e 0x6ae0ec81aa8077) (w 0xb5205bc1d9016d 0x76458341fd83b2 0x24e0ec809284ab 0x11a0d7c1af03dd)))))) (q (q (q (q (q (w 0x6bc43e41d98306 0xfd414687e484d3 0x1d9c368804d107e 0x18e40f7426b8c0e) (w 0x8ae1ae822a84df 0x1cf4115826f10f9 0x9be1ae84708457 0x9d6130823501d9)) (q (w 0x9a6137849f04d1 0x77c06382c30e99 0x21f401c80170ea6 0x8ac3a38721035e) (w 0x9a43aa81ef0c92 0x7be07185d0835f 0x58a0d6c4e50359 0x7c133822709f6))) (q (q (w 0x1a9437b80230182 0x1d430387670eca 0x40e181870ac2 0x14c1c383250662) (w 0x14fc23e869503e6 0x1bfc34c83eb01ce 0xa9c00183d90d22 0x7e33480dd131e)) (q (w 0x3742ef8635055d 0xba200fc01f0cd2 0x16453380538052 0x1e6c0a787bb03fe) (w 0x1124228819d1342 0x217445885950882 0x1e6a0b1c14b0fb2 0x113424e805d0496)))) (q (q (q (w 0x7244db89a0830f 0x5243ec88f50112 0x14843b38685030e 0x1b6c22688bb0f76) (w 0x234c1a181a5093a 0x1d2044c8b10552 0x70e4db81878296 0x18c2b080dd030d)) (q (w 0x88442280891126 0xaa446980351146 0x61e45884410a1a 0x234c45881c31341) (w 0x98c0a741c38552 0x61c47381c28393 0x224c031856101ba 0x228c11088450112))) (q (q (w 0x22615488d3006a 0x130426b826302c5 0x228c06e82a911a6 0x22c40d68162830f) (w 0x7c1f782290fb2 0x11e419883250706 0x1d6c386869508fa 0x98c30288cb0c0e)) (q (w 0x3143f6401f9146 0x235a01ec03d070e 0x197c46586ad065a 0x224a0b1c87f018a) (w 0x70e45d81ad834a 0x21fc0c28191007a 0x58c1db403d9146 0x1c3423e8135007a))))) (q (q (q (q (w 0xf645186070eb6 0x7140c683870385 0x1a5c23e803d0382 0x31409a887f0caa) (w 0x228c303875b0e1a 0x26941fb851c807b 0x29a444981a51176 0x58e45188cb070e)) (q (w 0x87445d86dd0359 0x7140f186a90446 0x232c15081630fda 0x1d7439586a50da2) (w 0x11e422b85db08fa 0x21fc32a86970cae 0x1c3447680c5026a 0x181c3b3866b0eb6))) (q (q (w 0x215a01ec03d1146 0x23da0b1c8c7002e 0xde429841858b62 0xf7c0be41ad8b46) (w 0x3b411785d48383 0x1c342db88d48387 0x11242d181c2838b 0x9c05b82208387)) (q (w 0x9c3ee852e804f 0x20c14487b8804f 0x210c2248407004e 0x127444881c3018e) (w 0xde43d088a11182 0x29a013c5a3093e 0xde43d088a1001a 0x9e24f802710b6)))) (q (q (q (w 0xfe058803f0159 0x72a013c1c1004d 0x2b7403782ef1536 0xe5c2fe80570a82) (w 0x266c31740578ad6 0x214402b85bb0b82 0x67c33140578c82 0x2562041c2370a26)) (q (w 0x64428e40a786fa 0x340af40b18b36 0x13d40f081e88323 0x3842dd815f1336) (w 0x6440d081a3039e 0x175420085d310a2 0x214407683050a9a 0x4f40af40e1860a))) (q (q (w 0x155c2ae88a9114e 0xf020c8c30510a2 0x16840e783970926 0x1754070815f03a2) (w 0xc14428819101da 0x66424640e18a9a 0x144c4814191839e 0x16ec4cd86288333)) (q (w 0x72c037419f8b82 0xe5c30b819f00e2 0x15340af81d10322 0x111c3fa830510a2) (w 0x57a037c0e1087e 0x157445488a70332 0x15a037c06f0aae 0x49c19888a70cca))))))) (q (q (q (q (q (q (w 0x32c0f087cf12e6 0x185c4598905090a 0x111c3fa81d108c6 0x57c009883b087e) (w 0x25cc0e74057874e 0x1fd40af861700ae 0x1bc1dd843f088e 0x15e182885101c2)) (q (w 0x17343fa8617033d 0x4f42d0816b01fe 0x229c289815f03a2 0x15542ad80ed1152) (w 0x153402b88890ac2 0x49a02bc30510a2 0xac237406f8bda 0x1bc02380350356))) (q (q (w 0x11740ed85a10b52 0x1be0ed862f03a2 0x1f3c070c107028d 0x181c3b386d114ba) (w 0x1be02b88b300de 0x283c05f870501a5 0x1e44031818d0432 0xce4453805b0486)) (q (w 0x294c54085970b42 0x1a9439580c30f62 0x181c3b3875d0d0a 0x3843e7810b10d2) (w 0x15c41d80131076 0x1bc41d822100de 0x2112009c30702be 0xa403b40578486)))) (q (q (q (w 0x9c42d0875f00b7 0x1ef452a831314a6 0x23140f5806f8186 0x168408e818d0c02) (w 0x29540358a530b2e 0x18fc0af864b10be 0x4c31f84150026 0x76c485800480ef)) (q (w 0x34325885f00ee 0x1de009863f02be 0xee01d854d0c0d 0x57c03b80d10069) (w 0x4c31f864b10be 0x2b2453885d481a3 0x36c35c806f087e 0x185c03b803501da))) (q (q (w 0x192c42f80d10c32 0x346009863f02be 0xd4068820d00dd 0x57c325885f00ee) (w 0x2da009c0130c7e 0x285c0d0402b8056 0x1de009800d00df 0x10bc22881f90765)) (q (w 0x13e03b804e816f 0x34646180c71089 0x1d6c38680e70079 0x3741dc8911048a) (w 0xf630387670da2 0x952069c1750efd 0x5d409740db8c0a 0x3c00581ae81c3))))) (q (q (q (q (w 0x3e220800b8022 0xa3a008c07701dd 0x1dc4a940e780ee 0xe1c05b40ef84a6) (w 0xe1c51b40b79186 0x2dc31c88c50f3a 0x12ec248842f0342 0x1bdc077819514d6)) (q (w 0x1dc00986070eca 0x2de00880e7009e 0x137407fc9b70015 0x2112085c49109c2) (w 0x3744fa411d807a 0x47431c8847118a 0x1304386810b0342 0x3bc05b875b02ea))) (q (q (w 0x39c03b80130c0e 0xb2a05bc04f0022 0x1dc06740ef8922 0x35606a81c8819f) (w 0x1dc00980d100dd 0x9ac3ed406f81ce 0x7c4077865b0436 0x1a9448f81a1043e)) (q (w 0x1d6c06381b90da2 0x181c46788c50ece 0x4c031806f0c72 0x33c02780e70022) (w 0x1be02780b7006a 0x2de0378243009d 0x12444da823b01fd 0x3fe0ba895281df)))) (q (q (q (w 0x42e02780770026 0x8c11a818b0059 0x10ec07e86e70146 0xfc40d483d90dfe) (w 0xe1c1328113019a 0x18c08580ef0342 0x1c3448f86f70486 0x1d6c3b286850d4a)) (q (w 0x232c46186070ece 0x4c27888d710fe 0x44073804f00ee 0x3143f5402d80de) (w 0x2944051c8d908ae 0x3341f8842f0352 0x3bc0d083870226 0x231446788830026))) (q (q (w 0x247c386802d0c72 0x181c3b286f70eb6 0x4605b80e70022 0x4405bc1750829) (w 0x13c009802d0c72 0x46027806f0442 0xb656c84e50015 0x18d40c380c301e5)) (q (w 0x4c278803d0c0e 0x235c073804f0686 0x39201ec1a100ee 0x8f42dd81cb008a) (w 0x3844a9406f8a26 0x21e4076801100de 0x4c03b80ef007a 0x7b43cd40cd809e)))))) (q (q (q (q (q (w 0x3e431b81510b5e 0x135c48b83ab0bb2 0x1c4c34180dd01d2 0x244436887770d9e) (w 0x66c2d289ce81cb 0xc7407287d9066e 0x68401e8879019a 0x235c073801301de)) (q (w 0x3b4008823d00ee 0x13c00980ff009e 0x1dc027805700ee 0x10c415a80e080af) (w 0x2e62b185130172 0xa041eb818d1176 0x4d43cd83810712 0x8640ea87bb018a))) (q (q (w 0x13c06180d709ae 0x18c43f80110a66 0x1d9c35286850342 0x2114516875b0e1a) (w 0x235c08580ef007a 0x39c02b85610026 0x20415c40cd80ee 0x17a42f885ef035e)) (q (w 0x97c12b809d0136 0x2ec07085bb03a6 0x254c040c33b0bfe 0x150a04dc84501de) (w 0x158c28989cf0b86 0x79c45d81830362 0x26c13082750046 0x21142ff80cd0fb2)))) (q (q (q (w 0x3bc3b3803d0d4a 0x1584031810b145a 0x13c03b801300ae 0x53201ec0e70022) (w 0x1ef41a880e100de 0x1b4448880c3063a 0x38202bc0ed047a 0xea037c0ed00de)) (q (w 0x174c21180710082 0x4411e85bb0396 0x2a9201dc04f01da 0x1bc01d821712fa) (w 0x273c2d280c30f7a 0x1d9c30384bd0a26 0x3bc00a81a100ae 0xf431c80770026))) (q (q (w 0x2dc067804f0022 0xf431c804f0026 0x36c01dc04f0486 0x63405c88bc8083) (w 0x11f41c0838907ae 0x2fc3ce84bb0982 0x1f6c06b80c500be 0x44299804f0102)) (q (w 0x158401e86391106 0x68402082a700c6 0x1d6c38687670d4a 0x39c00980ef145a) (w 0xf431c84150076 0x17c08487da80af 0xae406180cb0f7a 0x26f414b821f0362))))) (q (q (q (q (w 0x98413c833306d6 0xf431c804f00ae 0x39c01d80630ac2 0x2dc00880410bfe) (w 0x13c009803d0c72 0xf602780350077 0x3741128187003d 0x4c1a184f10342)) (q (w 0x39c01e80630ac2 0x3bc03b88d7009e 0xec0098221019e 0xec110401f809e) (w 0x3540674041809e 0x23d43dd879b0082 0x13c400f817502ee 0x4c027834300ee))) (q (q (w 0x7e073803d0ac2 0x3ca020c0ef0025 0x1040d08015022a 0x1ef40218351063a) (w 0x181c3b386d1019e 0x158400f86390442 0x39c027803b007a 0x6b401082088083)) (q (w 0x1e743ed856300da 0xd4418e811480af 0x1c04071817280bf 0x15c02f81f70b76) (w 0x3e43ed879d08a2 0x68406e8149029e 0x1dc020801501de 0x1b4406780630022)))) (q (q (q (w 0x88430387670d0a 0xf42b0801f0c72 0x39c027803b0026 0x7dc02581d88023) (w 0x98413983330046 0x181c3b386a50022 0xec073803d0ac2 0x1343844011809e)) (q (w 0x5bc0bb87db0f3a 0x158400f86390022 0x4c073803b007a 0x6040094011809e) (w 0x5d4142401f8022 0x1dc0278013003e 0x8e0278035003f 0x52c0bb865900e9))) (q (q (w 0x22f406e855d0a1a 0x2240b68639019e 0x684011844d034a 0xe9c00f80d9093a) (w 0x13c403b804f0022 0x25c00540118026 0x7e4e480468027 0x5941248013015d)) (q (w 0x4c221800a8027 0x4e0b282470492 0x14a2011c3430401 0x25cc2f4896b0056) (w 0x22a2015c5730b42 0x8c4005403b8416 0x210a01ec11f11ce 0x1fc19b40418486)))))))) (q (q (q (q (q (q (q (w 0x1360b3814d06a2 0x1e418081170245 0x26004817112e2 0x13e26e84e10149) (w 0x6c52a805b06fd 0x1ac189890b14a6 0x15e107800a8037 0x1da442d801b15fd)) (q (w 0x28044578023115e 0x2b404f81728037 0x5d42d1807d007e 0xf2011c28108a2) (w 0x6a01ec491009e 0x2c0200dc675142e 0x9c3b9403b8076 0x9c033403f847e))) (q (q (w 0x6c15188a0809f 0x17e582885a80b7 0x19e1ed844113d9 0x164533805315c1) (w 0x14e22489fb0ee6 0xeb44b0851104b1 0x143426080271172 0xe1c095815913da)) (q (w 0x224446085590f72 0xd44187805300d7 0x19c00d88a10212 0xc3c03540538f72) (w 0x14c140845109b6 0xcec06187b90486 0x21c50340539086 0x1c5428885510da2)))) (q (q (q (w 0x13040e181dd1172 0xe1c095815913da 0x22440638229115e 0x1ae3dc801b1142) (w 0xba4228802900b1 0x27ec3b98a6715c2 0x1ee4033806b0892 0x228411488af0186)) (q (w 0x22bc47e80530036 0x4ac42d88d50452 0x6c45088c100be 0x14e00d81408053) (w 0x8f407680830099 0x12ec02c8772809b 0x4a202cc06701a6 0x11240a685d501c6))) (q (q (w 0x1644fd84df02fa 0x3406187b9009a 0x8f4076801b1142 0x424040404d84aa) (w 0x13402ccaff0036 0xa402988af11fa 0x50a014c12b10b6 0x614051404d81a6)) (q (w 0x1474394870d123e 0x14440c6812d0b2e 0x26dc01388b9075a 0x27ec46a83ef0892) (w 0x2bfc033804d0982 0x21ec46083870ab2 0x6c44888a1118e 0x22bc47e824300b2))))) (q (q (q (q (w 0xcec065812b00a6 0x228401480dd1086 0x1da2014c85b0036 0x216c06187b9020e) (w 0x22bc47e8180809b 0xa6014812b009a 0x2352026c97901c1 0xe1c01487d701d2)) (q (w 0x104448801b1142 0x40a02cc85b1182 0x1d2c2d68207049e 0x4d431b80df0d0e) (w 0x1c4c3bb80c509a6 0xe0c36786d10d1a 0x3a4061833114ba 0x17e26b860f01ae))) (q (q (w 0x16429988d50082 0xa43eb801b1142 0x14c457801d11a6 0x954020c89110b6) (w 0x109c04880e080b3 0x11840ce89bd06c2 0x5d4011846f0472 0x263ee84bb0012)) (q (w 0x1d0405884870369 0x2445c8511031a 0x1cac3cc80c5017e 0x1c3c1b281510cd6) (w 0x16dc47188db0e2a 0x18c463887b09ae 0x1ee44488559070e 0x7446980590186)))) (q (q (q (w 0x35c0208053115e 0x6c45080290fae 0x2646088d510b6 0x1e640e2867d0431) (w 0x216c46080090502 0x228401487d701ae 0x2602088910036 0x2e445c855f0e89)) (q (w 0x11e406287eb0bb6 0xe0c395870d09a6 0x236c33f867d0702 0x35c463887b01f2) (w 0x14c457801d11a6 0x2244020806310b6 0x30c3dc800900b2 0xa43eb88d509ae))) (q (q (w 0x26f2011c01b1142 0x158c02685d50b4a 0xe241288488809b 0x11f4476895b042a) (w 0x246c38686a1090e 0x18c33f867d0d02 0x176c3a24067831a 0x1c3426984790fd6)) (q (w 0xf5c34f869d0e56 0x18c06b83830712 0x1774058406b8abe 0x8d424387e504a2) (w 0x1a94335872b042a 0x1ac0ea87150e1e 0x6342af80c5017e 0x1e64228804d1172)))))) (q (q (q (q (q (w 0x235426b802302a2 0xa43eb88c710f6 0x74469801b1142 0x18c42d8053115e) (w 0x16415388910082 0x30c3dc80090a66 0x11540bf803e8047 0x19c47483811172)) (q (w 0x54410c84d711b6 0x9cc3cc88d5021a 0x1ee401182810666 0x2429985ff0186) (w 0x1040318059054e 0x1f5c06b88c71122 0x234c00d88a10052 0x216c02988af003a))) (q (q (w 0x14c0ad88ae8013 0x16a004c00910b6 0xa8a004c0091466 0x228a011c85b0c7a) (w 0xc9c462402980c2 0x2154161883c807f 0x296c46d40418072 0x18f4014404d8506)) (q (w 0x2400d814480a7 0x16e4db802c80b3 0x6c004805300b1 0x2112029c01b114a) (w 0x166004801b0426 0x2400d821310b9 0x22033c00903be 0x6c109406b83be)))) (q (q (q (w 0x1ac0dd406f8012 0x1ac42f407180ce 0x16c283407180e2 0x1d63e389a900b7) (w 0x1de1c380e90186 0x297403cc6cb0c6d 0x30c03a84d70662 0x6940e6894d0b5e)) (q (w 0x183c03b884d089a 0x179c2fd885f1062 0x1ac42a849f128e 0xe4033861f00e2) (w 0x19e00480f500a6 0x1942de84430241 0x2a04009800b012a 0xaa412380c915e6))) (q (q (w 0x1ec43e787910982 0x16dc136847d0c7a 0x6c1d383870186 0x22a434180dd01ea) (w 0x1b3c38986430072 0x2403380530266 0x4c0de88888027 0x4e03380090c86)) (q (w 0x4c033805500a5 0x20ec32480590027 0x812009c0670026 0x4e009800901ea) (w 0x4a02ac06f0575 0xaa009c0090482 0x84c068402b83f6 0x4c00480390036))))) (q (q (q (q (w 0x214a02cc63b00a6 0x20c406e80b5034a 0x16400b884d10aa 0x4c02980090072) (w 0x22a400e885480b3 0x842032c0090072 0x20c441d849f0056 0x14c0048065018e)) (q (w 0xb40ca402b8026 0x1f4c3da849f136e 0x20f402f80c31052 0xac06888a910aa) (w 0x2401c805300b2 0x26c4285402b8026 0x130426b842f093e 0x156403188db0506))) (q (q (w 0x17e063883b070e 0x5ec02dc49f00b5 0x20ec00d805f154e 0x240298013018e) (w 0x54451587848037 0x52c24f805b0f8a 0x31c418883b0036 0x2402980130056)) (q (w 0x5c049401b80b2 0x4c004801b0057 0x6c1a180928037 0xe4462401b8026) (w 0x17e00d80598012 0x14c02f80c7108d 0x24015801b0026 0xa9c020401b8026)))) (q (q (q (w 0x190c015c0090036 0x17e0b4805a8083 0xac020803b01ed 0x22015c0090072) (w 0xa5401dc01b0586 0x135c46d404180de 0x18c061807501ae 0x28ac0ae4065870e)) (q (w 0x127c032814b00b6 0x14c020803b10a2 0xae01580090026 0x2201dc44b0015) (w 0xae015864300aa 0x6c2fd84cb1099 0xae004802b002e 0x2401580550c86))) (q (q (w 0xac161885e8057 0x162020c0090036 0x71c02040558056 0x54c026405980a6) (w 0x127c02f87db01ae 0x2406188b30f7a 0x16403180410056 0x1541c380130ab2)) (q (w 0x132c44a401380a6 0x17ec01580130083 0x2600880090036 0x3a009c17d0015) (w 0x34458400f8892 0xbc116802c801b 0x2401a401b893a 0xb6004808c8057))))))) (q (q (q (q (q (q (w 0xbe00880b311a5 0x44100803d115d 0x2408040358166 0x75c017c035005e) (w 0xb401ac01111a6 0x224c15f80d0807b 0xd40148039034a 0xa6004803d005e)) (q (w 0xa401a802f0425 0x4a017c63d0053 0x198a009c4e509be 0x227a01ac00900f6) (w 0xf615982af0366 0x44014802b1451 0xa2026c01111aa 0xa2029c0111466))) (q (q (w 0x22ba02ac0111292 0x228422e805514ae 0x16e400540598022 0x114425d85d30962) (w 0x49409480850502 0x14c42d804302ea 0x144c0368563006a 0x13402c80c71182)) (q (w 0x22bc02781a51122 0x2e004801100aa 0x21f410b83330089 0x1dcc25b810f0222) (w 0x4c2898563006a 0x179c2f1806d066e 0x8426d40138012 0x26da010c79908a2)))) (q (q (q (w 0x2b140824027804e 0x6fa01ac33109ae 0x18d446d86ed0702 0x3ea022c0dd0132) (w 0x6743b980130096 0x16ec2dc81f7042e 0x2403683370a26 0x53c022867c8027)) (q (w 0x230406e806302ae 0x22bc0098021018e 0xd43eb83370c76 0x158c31e885b00da) (w 0x31c460800b0f72 0x694448806300b2 0x240088029009a 0x22bc01a88fd004e))) (q (q (w 0x18c014863d0c76 0x13402c800b0f72 0x235400881a51122 0xcac01e400b8022) (w 0x4e15380030da6 0x69a010c0090441 0x44005884300a6 0x122c02b400b8012)) (q (w 0x6b419187db01d6 0x540b080630372 0x22cc44a8847118a 0x117401c80f10ae6) (w 0x29c01681a50bf2 0x56017800b092a 0x5600a80a10051 0x540aa80b30015))))) (q (q (q (q (w 0x24046800a802b 0xe40d2803e804f 0x5401780270016 0xf6334881a805f) (w 0xbc014863d108d 0x31c12e88548053 0xe40d282d1004e 0xa400a80090016)) (q (w 0x5412e8830802b 0x56004800b0052 0x2400a82bf0015 0x5600482be8017) (w 0x11a013c00904b9 0x240fb40298012 0x160048004805f 0x4fa022c0090271))) (q (q (w 0x2454440478012 0x13600480bc8097 0x122021c0090085 0x2400f40498012) (w 0x7e00888ae8013 0x2242027c01111a9 0x20c2029c8a1018e 0xaa44694055804e)) (q (w 0x2ac221803a80af 0xac100801e8077 0x2c00888af000a 0x16202dc02d00b3) (w 0x1402d40598cea 0x1660058059112e 0xc402c405b8452 0xc631d805b12fe)))) (q (q (q (w 0xc6018802700b5 0x16202dc00b032d 0x360dd8031001a 0x340138031003d) (w 0x3450b8898801b 0x11cc02d401f8016 0x9c12d401f803e 0x2c00f80111172)) (q (w 0xc650b800c803f 0x2282025c04b10b5 0x13c402b803100c2 0x15e31e8011001a) (w 0x51202cc9670f31 0xc400888a100ae 0x5e40fa80508063 0x174c003806913f6))) (q (q (w 0x160c35b81811432 0x934226820d0262 0x23c02680471122 0x2c02488430056) (w 0x34015885b1492 0x1e008803108e6 0x63c0f280191349 0x1abc35686eb0cbe)) (q (w 0xa411981aa8033 0x2600581290012 0xa6003834303f9 0x1b6c50285f30011) (w 0x2600581750086 0xd2015c1810019 0xac0bb879900ba 0x1ee43eb88430062)))))) (q (q (q (q (q (w 0x1c014885b0012 0xd2015c011001a 0x1ee4015889100c6 0x1c018800d0012) (w 0x1f5c014885b1086 0x16bc03c402b8022 0x165c2cd8173026e 0x30408c811b0c46)) (q (w 0x19f40a780f90f32 0x37446386950eda 0x74469860f1086 0x243dc8031003e) (w 0x5bc00d889100c6 0x34014885b0056 0x64a01ac0070022 0x4c33085dd0b36))) (q (q (w 0x19a41ec8929055e 0x6cc0db872b07f6 0x53c266867f0cfa 0x18c2af80dd02ae) (w 0x130426a84d100b2 0x231c00f84f1006a 0x224400e88d310f6 0x5bc00d80090f72)) (q (w 0x34014885b0056 0x4401880071086 0xfec03980008027 0x19fc2ed84570706) (w 0x55c0a788e911b6 0x7c2af803101ba 0x7bc380400180c6 0xa0426d802f0b76)))) (q (q (q (w 0xbe005816f08a2 0xbc3cc86350001 0x1ee44608013063a 0x6c004889100a6) (w 0x21ec463800708e6 0x7446980311086 0xa442d802b02de 0x8a000c00d0022)) (q (w 0xc400880010042 0x2003c02d0003 0x5e2004c00d0116 0x139421480250076) (w 0x171c0ce837f13d2 0x23c423584710b4e 0x114007850d0a06 0x127c02388e70e46))) (q (q (w 0x4004813b0016 0x62004c343001a 0xcb42ef87bf071e 0xac40c48599065e) (w 0x1c4c4d282030566 0x1cdc34e87290da2 0x151401e83650e72 0x183c05485af074a)) (q (w 0x154c0dc80dd129a 0x20c40e680330a22 0x58c2f3804b10aa 0x11342be84cb002e) (w 0xc4239801f074e 0xc00386050072 0x34000849f0012 0x9c42a40038016))))) (q (q (w 0xb4402a8039018e 0x1c00080310006 0x600080150012 0xbea001c02d009e) (w 0x1400888d5002e 0x1600580010006 0x4446a80370081 0x1600080051166)) (q (w 0x1e008801511a9 0xe401f86751149 0xe9c423801111aa 0x1400380010006) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h106 h110 h120 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732400 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4021,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨⟨Z291,Z4100,Z291,Z291⟩,(R u120 Z1228 120),Z2205,Z3436⟩,⟨(R Z640 u5 5),Z1529,Z2468,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R u120 Z2692 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4041,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u64 Z3162 64)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2263 106),Z3512⟩,⟨Z700,Z1557,(R Z2566 u58 58),Z3756⟩,⟨Z926,Z1813,(R u120 Z2790 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R u64 Z3271 64)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4151,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u92 Z1425 92),Z2382,Z3568⟩,⟨Z771,Z1596,Z2641,Z3814⟩,⟨Z957,Z1865,(R u120 Z2888 120),Z3963⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,Z1182,(R u121 (R u106 Z2100 106) 121),Z3327⟩,⟨Z528,(R u85 Z1478 85),Z2413,Z3619⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1703 65) 101),Z2667,Z3861⟩,⟨(R Z1010 u28 28),(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),Z1958,(R u92 Z3087 92)⟩,⟨⟨(R Z298 u69 69),Z4105,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),Z2219,Z3458⟩,⟨Z647,Z1537,(R (R Z2485 u110 110) u128 128),Z3690⟩,⟨Z896,Z1774,(R u37 (R u21 Z2710 21) 37),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,(R u101 Z1999 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,Z1355,(R u37 Z2284 37),Z3521⟩,⟨(R (R Z723 u74 74) u110 110),Z1563,(R Z2588 u122 122),Z3775⟩,⟨(R Z931 u81 81),Z1822,(R u120 Z2794 120),Z3946⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4065,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u120 Z2051 120),(R u64 Z3280 64)⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z4157,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,(R u92 Z1433 92),Z2388,Z3574⟩,⟨Z776,(R u92 Z1633 92),Z2645,Z3820⟩,⟨Z968,(R u37 Z1873 37),(R u120 Z2901 120),Z3967⟩⟩,⟨⟨⟨Z177,Z4085,Z177,Z177⟩,Z1199,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3337⟩,⟨Z550,(R u85 Z1490 85),Z2426,Z3639⟩,⟨Z807,Z1728,(R u120 Z2678 120),Z3866⟩,⟨(R Z1015 u28 28),(R u101 Z1898 101),(R u121 Z2939 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u57 Z3112 57)⟩,⟨⟨Z332,Z4111,Z332,Z332⟩,(R u121 Z1265 121),(R u106 Z2250 106),Z3475⟩,⟨Z660,Z1541,(R u57 Z2490 57),Z3721⟩,⟨Z901,Z1788,(R u101 (R u85 Z2742 85) 101),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),Z2016,(R u64 Z3219 64)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2317 101),Z3528⟩,⟨Z747,Z1572,(R Z2593 u122 122),Z3784⟩,⟨Z936,(R Z1842 u44 44),Z2823,Z3952⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4070,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1156 85),(R u120 Z2057 120),Z3317⟩,⟨⟨(R u12 Z516 12),(R Z4161 u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u92 (R Z1443 u76 76) 92),Z2394,Z3579⟩,⟨(R u12 Z782 12),(R Z1656 u128 128),Z2650,Z3830⟩,⟨Z979,(R u37 Z1879 37),(R (R u120 Z2909 120) u128 128),Z3973⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4089,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1216,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3384⟩,⟨Z556,Z1507,Z2435,Z3652⟩,⟨Z817,(R u106 Z1749 106),Z2682,Z3875⟩,⟨(R u92 Z1029 92),(R u37 Z1906 37),(R u121 Z2943 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨Z336,Z4125,Z336,Z336⟩,(R u121 Z1277 121),Z2255,Z3501⟩,⟨(R u10 Z683 10),Z1546,Z2560,Z3750⟩,⟨Z906,Z1800,Z2770,Z3915⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R Z2034 u56 56),(R u64 Z3265 64)⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1393,Z2333,Z3548⟩,⟨Z753,Z1584,(R Z2618 u59 59),Z3792⟩,⟨Z945,Z1849,(R u120 Z2838 120),Z3958⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4074,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3322⟩,⟨(R u12 Z520 12),Z1447,Z2406,Z3604⟩,⟨(R u12 Z789 12),(R u37 (R u1 Z1677 1) 37),Z2657,Z3854⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3979⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,(R u120 Z1223 120),(R (R Z2193 u44 44) u59 59),Z3399⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1519,(R u64 Z2451 64),Z3660⟩,⟨(R Z824 u76 76),(R u106 Z1755 106),Z2687,Z3887⟩,⟨(R u92 Z1033 92),(R u37 Z1913 37),(R u121 Z3028 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4022,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1048 21),(R u101 Z1938 101),(R Z3050 u127 127)⟩,⟨⟨Z293,(R Z4101 u127 127),Z293,Z293⟩,Z1229,Z2206,Z3437⟩,⟨(R Z643 u5 5),Z1530,(R (R Z2482 u110 110) u128 128),Z3670⟩,⟨Z883,Z1770,Z2693,Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1996 101),(R Z3183 u58 58)⟩,⟨⟨Z373,Z4131,Z373,Z373⟩,(R u92 Z1325 92),Z2266,Z3514⟩,⟨(R (R Z719 u74 74) u110 110),Z1559,(R Z2567 u58 58),Z3762⟩,⟨Z927,Z1815,(R u120 Z2791 120),Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u64 Z3274 64)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4152,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u92 Z1427 92),Z2383,Z3569⟩,⟨Z773,Z1606,Z2642,Z3816⟩,⟨Z959,Z1867,(R u120 Z2889 120),Z3964⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4080,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1188,(R u121 Z2102 121),Z3328⟩,⟨Z530,(R u85 Z1481 85),Z2415,Z3620⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120),Z3862⟩,⟨(R Z1011 u28 28),(R u101 Z1894 101),(R u121 Z2935 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u92 Z3088 92)⟩,⟨⟨(R Z323 u5 5),Z4106,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1245 57),Z2220,Z3460⟩,⟨Z648,Z1538,(R Z2486 u128 128),Z3694⟩,⟨Z897,Z1775,(R u37 (R u21 Z2716 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4047,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,Z1358,(R u37 Z2285 37),Z3522⟩,⟨Z724,Z1565,(R Z2589 u122 122),Z3776⟩,⟨(R Z932 u81 81),Z1828,Z2797,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u120 Z2053 120),(R u64 Z3283 64)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u92 Z1435 92),Z2389,Z3575⟩,⟨Z777,(R u92 Z1637 92),Z2646,Z3821⟩,⟨Z969,(R u37 Z1874 37),(R (R u120 Z2906 120) u128 128),Z3969⟩⟩,⟨⟨⟨Z183,Z4086,Z183,Z183⟩,(R Z1206 u56 56),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3339⟩,⟨Z551,(R u85 Z1493 85),(R Z2429 u127 127),Z3641⟩,⟨Z811,Z1731,(R u120 Z2679 120),Z3868⟩,⟨Z1018,(R u101 Z1901 101),(R u121 Z2940 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4033 u127 127),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨⟨Z333,Z4112,Z333,Z333⟩,(R u121 Z1268 121),(R u106 Z2251 106),Z3488⟩,⟨(R Z665 u69 69),Z1542,(R u121 Z2516 121),Z3722⟩,⟨Z902,Z1791,(R u101 (R u85 Z2745 85) 101),Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4051,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),Z2022,(R u64 Z3220 64)⟩,⟨⟨Z406,(R Z4140 u127 127),Z406,Z406⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2320 101),Z3545⟩,⟨Z749,Z1577,Z2594,Z3786⟩,⟨Z941,(R Z1843 u44 44),Z2824,Z3953⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4071,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1157 85),Z2059,Z3318⟩,⟨⟨(R u12 Z517 12),Z4165,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u92 (R Z1444 u76 76) 92),Z2395,Z3591⟩,⟨(R u12 Z783 12),Z1659,Z2651,Z3835⟩,⟨Z980,(R u37 Z1880 37),(R (R u120 Z2910 120) u128 128),Z3974⟩⟩,⟨⟨⟨Z261,Z4090,Z261,Z261⟩,(R u120 Z1217 120),Z2170,Z3386⟩,⟨Z558,Z1511,(R u64 Z2443 64),Z3653⟩,⟨Z818,Z1750,(R u120 Z2684 120),Z3881⟩,⟨(R u92 Z1030 92),(R u37 Z1908 37),(R u121 Z2944 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4037,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨⟨Z343,Z4126,Z343,Z343⟩,(R Z1282 u81 81),Z2257,Z3505⟩,⟨(R u10 Z684 10),Z1547,(R Z2562 u58 58),Z3752⟩,⟨Z922,Z1801,Z2771,Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),(R Z2035 u56 56),(R u64 Z3267 64)⟩,⟨⟨(R Z455 u74 74),Z4146,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u92 Z1421 92),Z2344,Z3551⟩,⟨Z757,Z1585,Z2630,Z3810⟩,⟨Z946,Z1855,(R u120 Z2839 120),Z3959⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4076,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1170 85),(R u57 Z2083 57),Z3323⟩,⟨(R u12 Z521 12),(R u21 Z1449 21),Z2408,Z3610⟩,⟨(R u12 Z790 12),(R u37 (R u1 Z1678 1) 37),Z2661,Z3858⟩,⟨Z990,(R u101 Z1889 101),(R u57 Z2926 57),(R Z3980 u127 127)⟩⟩,⟨⟨⟨Z287,Z4097,Z287,Z287⟩,(R u120 Z1224 120),(R (R Z2194 u44 44) u59 59),Z3417⟩,⟨Z619,Z1524,(R u64 Z2455 64),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1756 106),Z2688,Z3888⟩,⟨(R u92 Z1035 92),Z1931,(R u121 Z3029 121),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1049 21),(R u101 Z1941 101),Z3052⟩,⟨⟨(R Z296 u69 69),(R Z4102 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,Z2217,Z3439⟩,⟨(R Z644 u5 5),Z1533,(R Z2483 u110 110),Z3672⟩,⟨Z894,Z1771,Z2697,Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z3193⟩,⟨⟨Z375,(R Z4132 u127 127),Z375,Z375⟩,(R (R Z1339 u74 74) u122 122),(R Z2274 u76 76),Z3515⟩,⟨(R (R Z720 u74 74) u110 110),Z1560,Z2583,Z3763⟩,⟨Z929,Z1817,(R u120 Z2792 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),Z2048,(R u64 Z3276 64)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R Z4153 u127 127),(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u92 Z1429 92),Z2386,Z3570⟩,⟨Z774,(R u64 Z1615 64),Z2643,Z3817⟩,⟨Z962,Z1869,(R u120 Z2897 120),Z3965⟩⟩,⟨⟨⟨Z173,Z4083,Z173,Z173⟩,Z1193,(R u121 Z2106 121),Z3331⟩,⟨Z531,(R u85 Z1484 85),Z2417,Z3633⟩,⟨Z805,Z1712,Z2675,Z3863⟩,⟨(R Z1013 u28 28),(R u101 Z1895 101),(R u121 Z2936 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z326 u5 5),Z4107,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1248 57),Z2221,Z3465⟩,⟨Z654,Z1539,(R (R Z2487 u110 110) u128 128),Z3716⟩,⟨Z898,Z1782,(R u37 (R u21 Z2719 21) 37),Z3906⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4048,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1104 85),Z2009,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2287 37),Z3524⟩,⟨Z734,Z1566,(R Z2591 u122 122),Z3780⟩,⟨(R Z933 u81 81),(R Z1839 u44 44),Z2804,Z3949⟩⟩,⟨⟨⟨Z139,Z4067,Z139,Z139⟩,(R u21 Z1144 21),(R u120 Z2054 120),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨(R u12 Z513 12),Z4159,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 Z1438 92),Z2391,Z3577⟩,⟨(R u12 Z778 12),(R u92 Z1643 92),Z2647,Z3823⟩,⟨Z971,(R u37 Z1875 37),(R (R u120 Z2907 120) u128 128),Z3971⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4087,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1213,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3341⟩,⟨Z554,Z1496,(R Z2432 u127 127),Z3645⟩,⟨Z812,(R Z1734 u42 42),(R u120 Z2680 120),Z3873⟩,⟨(R u92 Z1020 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,(R u85 Z1068 85),(R u37 Z1971 37),(R u57 Z3124 57)⟩,⟨⟨Z334,(R Z4113 u127 127),Z334,Z334⟩,(R u121 Z1271 121),(R u106 Z2252 106),Z3495⟩,⟨(R Z669 u69 69),Z1544,(R Z2537 u81 81),Z3724⟩,⟨Z903,Z1797,(R u101 (R u85 Z2746 85) 101),Z3912⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1109 85),Z2024,(R u64 Z3221 64)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4141,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u92 Z1372 92),(R u101 Z2322 101),Z3546⟩,⟨Z750,Z1580,(R Z2615 u59 59),Z3789⟩,⟨Z943,(R Z1844 u44 44),(R Z2829 u56 56),Z3954⟩⟩,⟨⟨⟨Z151,Z4072,Z151,Z151⟩,(R u85 Z1166 85),Z2064,Z3319⟩,⟨⟨(R u12 Z518 12),(R Z4166 u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 (R Z1445 u76 76) 92),Z2399,Z3593⟩,⟨(R u12 Z784 12),(R u37 (R u1 Z1666 1) 37),Z2655,Z3840⟩,⟨Z981,(R u37 Z1882 37),(R (R u120 Z2911 120) u128 128),Z3976⟩⟩,⟨⟨⟨Z262,Z4091,Z262,Z262⟩,(R u120 Z1218 120),Z2188,Z3390⟩,⟨(R Z560 u76 76),Z1513,(R u64 Z2445 64),Z3656⟩,⟨Z819,(R u106 Z1752 106),(R u120 Z2685 120),Z3883⟩,⟨Z1031,(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4038,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R Z3155 u127 127)⟩,⟨⟨Z346,Z4127,Z346,Z346⟩,Z1288,(R u106 Z2260 106),Z3508⟩,⟨(R u10 Z689 10),Z1553,(R Z2563 u58 58),Z3753⟩,⟨Z924,Z1808,(R Z2776 u56 56),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2042,(R u64 Z3268 64)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R Z4147 u127 127),(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u92 Z1422 92),Z2349,Z3563⟩,⟨Z759,Z1587,Z2636,Z3811⟩,⟨Z954,Z1858,(R u120 Z2842 120),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4077,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2093 106) 121),Z3324⟩,⟨(R u12 Z522 12),(R u21 Z1452 21),Z2409,Z3613⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1692 65) 101),Z2662,Z3859⟩,⟨Z995,(R u101 Z1890 101),(R u57 Z2927 57),Z3981⟩⟩,⟨⟨⟨Z288,Z4098,Z288,Z288⟩,(R u120 Z1226 120),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨Z621,Z1526,(R Z2457 u44 44),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1758 106),(R u120 Z2690 120),Z3897⟩,⟨Z1038,(R u101 Z1932 101),(R u121 Z3039 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R Z1957 u110 110),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z297 u69 69),Z4104,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1239 57),Z2218,Z3445⟩,⟨Z645,Z1536,(R (R Z2484 u110 110) u128 128),Z3689⟩,⟨Z895,Z1773,Z2700,Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z378,Z4133,Z378,Z378⟩,Z1341,Z2276,Z3517⟩,⟨(R (R Z722 u74 74) u110 110),Z1562,Z2586,Z3764⟩,⟨(R Z930 u81 81),Z1818,(R u120 Z2793 120),Z3945⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),(R u120 Z2049 120),(R u64 Z3277 64)⟩,⟨⟨(R u10 Z476 10),Z4156,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u92 Z1431 92),Z2387,Z3572⟩,⟨Z775,(R Z1627 u28 28),Z2644,Z3818⟩,⟨Z967,Z1870,(R u120 Z2898 120),Z3966⟩⟩,⟨⟨⟨Z174,Z4084,Z174,Z174⟩,Z1194,(R u106 Z2145 106),Z3335⟩,⟨Z532,(R u85 Z1487 85),Z2421,Z3635⟩,⟨Z806,Z1724,Z2677,Z3864⟩,⟨(R Z1014 u28 28),(R u101 Z1896 101),(R u121 Z2937 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u57 Z3106 57)⟩,⟨⟨Z331,Z4109,Z331,Z331⟩,(R u57 Z1251 57),Z2222,Z3467⟩,⟨Z657,Z1540,Z2488,Z3718⟩,⟨Z899,Z1785,(R u101 (R u85 Z2736 85) 101),Z3908⟩⟩,⟨⟨⟨Z88,(R Z4049 u127 127),Z88,Z88⟩,(R u85 Z1106 85),Z2011,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2291 37),Z3525⟩,⟨Z742,Z1571,(R Z2592 u122 122),Z3783⟩,⟨(R Z934 u81 81),(R Z1840 u44 44),Z2806,Z3951⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,(R u21 Z1145 21),(R u120 Z2056 120),(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨(R u12 Z515 12),(R Z4160 u127 127),(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 (R Z1441 u76 76) 92),Z2392,Z3578⟩,⟨Z781,(R u92 Z1644 92),Z2649,Z3825⟩,⟨Z972,(R u37 Z1878 37),(R u120 Z2908 120),Z3972⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4088,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u120 Z1215 120),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3375⟩,⟨Z555,Z1500,(R Z2434 u127 127),Z3651⟩,⟨Z813,(R Z1737 u42 42),Z2681,Z3874⟩,⟨(R u92 Z1026 92),Z1905,(R u121 Z2942 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4035,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,(R u121 Z1274 121),Z2254,Z3500⟩,⟨(R Z670 u69 69),Z1545,Z2541,Z3746⟩,⟨Z904,Z1799,Z2753,Z3913⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1110 85),Z2029,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z449 65),Z4143,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1375 92),(R Z2325 u110 110),Z3547⟩,⟨Z752,Z1582,(R Z2616 u59 59),Z3791⟩,⟨Z944,Z1845,(R Z2830 u56 56),Z3956⟩⟩,⟨⟨⟨Z153,Z4073,Z153,Z153⟩,(R u85 Z1167 85),(R u57 Z2076 57),Z3321⟩,⟨⟨(R u12 Z519 12),(R Z4167 u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 (R Z1446 u76 76) 92),Z2401,Z3599⟩,⟨(R u12 Z788 12),(R u37 (R u1 Z1672 1) 37),Z2656,Z3841⟩,⟨(R Z983 u81 81),(R u37 Z1885 37),(R u57 Z2923 57),Z3978⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4092,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1221 120),(R (R Z2191 u44 44) u59 59),Z3397⟩,⟨(R u12 (R u10 Z566 10) 12),Z1518,(R u64 Z2449 64),Z3658⟩,⟨Z823,(R u106 Z1753 106),(R u120 Z2686 120),Z3886⟩,⟨(R u92 Z1032 92),(R u37 Z1911 37),(R u121 Z3027 121),(R Z4015 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4040,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1079 21),(R u101 Z1988 101),Z3158⟩,⟨⟨(R Z352 u69 69),Z4128,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u10 Z1305 10),(R u106 Z2261 106),Z3509⟩,⟨Z695,Z1554,(R Z2565 u58 58),Z3754⟩,⟨Z925,Z1811,(R Z2777 u56 56),Z3940⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1130 21),(R u120 Z2043 120),(R u64 Z3270 64)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4149,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R u92 Z1424 92),(R Z2354 u42 42),Z3564⟩,⟨Z763,Z1591,Z2639,Z3813⟩,⟨Z956,Z1859,(R Z2858 u127 127),Z3961⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4078 u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1180,(R u121 (R u106 Z2096 106) 121),Z3325⟩,⟨Z525,Z1470,Z2412,Z3618⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1698 65) 101),Z2663,Z3860⟩,⟨Z1001,(R u101 Z1891 101),(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨Z290,Z4099,Z290,Z290⟩,(R u120 Z1227 120),(R Z2196 u59 59),Z3433⟩,⟨Z622,Z1527,Z2466,Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),Z1761,(R u120 Z2691 120),Z3898⟩,⟨(R u21 Z1045 21),(R u101 Z1934 101),(R u121 Z3040 121),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
