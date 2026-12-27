import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440943) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 15033172035) (lf 125905424130181) (lf 125905424130181)) (lf 12953575585) (lf 15504023779)) (node (node (lf 42333143965709) (lf 3408215) (lf 42333143965709) (lf 42333143965709)) (lf 4094009381) (lf 99135754491495030974873608) (lf 876643)) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 1071971074416623758) (lf 2056371)) (node (node (lf 17044242358287) (lf 15435874339) (lf 17044242358287) (lf 17044242358287)) (lf 9224227824150620029082) (lf 136903762043081) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692805) (lf 9003074083391570215076)) (node (node (lf 87420906365063) (lf 3539297) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 647245) (lf 15906480301)) (node (node (lf 14429905047) (lf 15771762704) (lf 14429905047) (lf 14429905047)) (lf 11363464594523139899412) (lf 14027432081) (lf 16712130775)) (node (node (lf 855771900802154638) (lf 15771959336) (lf 855771900802154638) (lf 855771900802154638)) (lf 106115557187765) (lf 8255168603) (lf 3211535))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 10920940892388331929636) (lf 126458199326806) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8412634141899923931268) (lf 9076870067985174806694)) (node (node (lf 82209907429036952849072136) (lf 3539303) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11745419407) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 1319049) (lf 126454307012636) (lf 1319049) (lf 1319049)) (lf 16577388711) (lf 14698569875) (lf 2072827)) (node (node (lf 88521357631633) (lf 138550545711156) (lf 88521357631633) (lf 88521357631633)) (lf 9298023808194401632412) (lf 16980385997) (lf 3490077))) (node (node (node (lf 40134925950981) (lf 3162443) (lf 40134925950981) (lf 40134925950981)) (node (lf 385059) (lf 15435915366) (lf 385059) (lf 385059)) (lf 118210990497927) (lf 16712016103)) (node (node (lf 46731190509573) (lf 3408249) (lf 46731190509573) (lf 46731190509573)) (lf 11879702697) (lf 1695823) (lf 1007667)) (node (node (lf 981886983818403986) (lf 125354929586206) (lf 981886983818403986) (lf 981886983818403986)) (lf 2040001) (lf 1540282755446358038) (lf 16779231470)) (node (node (lf 319523) (lf 109964048269376) (lf 319523) (lf 319523)) (lf 12819325111) (lf 53332690001951) (lf 3326247)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244337) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810742502202318980) (lf 15435874371) (lf 810742502202318980) (lf 810742502202318980)) (lf 565315) (lf 55531981545509)) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 114912455614661) (lf 1925347)) (node (node (lf 47830836371463) (lf 9663963152) (lf 47830836371463) (lf 47830836371463)) (lf 12550840499) (lf 44535388905489) (lf 16980582645)) (node (node (lf 52228882882575) (lf 98967321215016) (lf 52228882882575) (lf 52228882882575)) (lf 33539064504349) (lf 136904298930389) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 136352864600136) (lf 127005875364007) (lf 127005875364007)) (lf 97926090784102505085681668) (lf 56631493189671)) (node (node (lf 113811198828687) (lf 3309923) (lf 113811198828687) (lf 113811198828687)) (lf 4228243495) (lf 876623) (lf 9298226494919463764140)) (node (node (lf 100615985488007) (lf 10469269532) (lf 100615985488007) (lf 100615985488007)) (lf 9002857884217955877012) (lf 1728595) (lf 16577781975)) (node (node (lf 35736342749213) (lf 105565196386356) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 1794259) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 138552827412566) (lf 97318121824421) (lf 97318121824421)) (lf 56630151028807) (lf 57731273498665)) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 5436448781) (lf 16040927441)) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (lf 1499317) (lf 186922681647124) (lf 2056379)) (node (node (lf 12953329823) (lf 109963377180726) (lf 12953329823) (lf 12953329823)) (lf 35738356211759) (lf 14295867549) (lf 3522847))) (node (node (node (lf 11342520455) (lf 3293515) (lf 11342520455) (lf 11342520455)) (node (lf 1433773) (lf 16643981419) (lf 1433773) (lf 1433773)) (lf 127007486173319) (lf 16712016101)) (node (node (lf 10182981046450943836164) (lf 3506553) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11879686313) (lf 5436465167) (lf 1666398938913718322)) (node (node (lf 33537319477269) (lf 138549069316126) (lf 33537319477269) (lf 33537319477269)) (lf 4228358203) (lf 972895731106496662) (lf 16510730430)) (node (node (lf 29140078370853) (lf 125357211287616) (lf 29140078370853) (lf 29140078370853)) (lf 12819226783) (lf 12913153249393756454942) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 1597547) (lf 30239724216359) (lf 30239724216359)) (lf 1614019) (lf 13134550210374361710628)) (node (node (lf 918820095555379332) (lf 3277151) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685025453) (lf 119311039013061) (lf 68726792429613)) (node (node (lf 10256777031044682629126) (lf 105562780467216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482805) (lf 123709085573321) (lf 16980549861)) (node (node (lf 86441664369572614550798358) (lf 13087604776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 16711885013) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3326271) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531660455) (lf 125358553464916) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 112713432342661) (lf 13208364209916567142438)) (node (node (lf 927837191354310790) (lf 3457381) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449600047) (lf 1679555) (lf 1958119)) (node (node (lf 10805764245) (lf 105563585773596) (lf 10805764245) (lf 10805764245)) (lf 34638307581975) (lf 6107619411) (lf 25233924200)) (node (node (lf 53330676293663) (lf 116560312827956) (lf 53330676293663) (lf 53330676293663)) (lf 106115557073053) (lf 16980386011) (lf 3227925))) (node (node (node (lf 11208417415) (lf 3260743) (lf 11208417415) (lf 11208417415)) (node (lf 11879653541) (lf 15772418144) (lf 11879653541) (lf 11879653541)) (lf 56630687948871) (lf 66527500738633)) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941189333009) (lf 14027432133) (lf 130857723298000)) (node (node (lf 10404369013426501156891) (lf 100066161770526) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499305) (lf 14564368581) (lf 8389615677)) (node (node (lf 10805813393) (lf 125356540198966) (lf 10805813393) (lf 10805813393)) (lf 34638307647519) (lf 1008926177527169180) (lf 3178789))) (node (node (node (lf 13490004101) (lf 3342673) (lf 13490004101) (lf 13490004101)) (node (lf 1925295) (lf 138555109113976) (lf 1925295) (lf 1925295)) (lf 8486430125394151096454) (lf 128108474212521)) (node (node (lf 12147990677) (lf 3277179) (lf 12147990677) (lf 12147990677)) (lf 12953460905) (lf 7449862223) (lf 2007251)) (node (node (lf 10478020867438799912972) (lf 12885426211) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 8254906427) (lf 1108003719927611542) (lf 8389402689)) (node (node (lf 55528088969221) (lf 136352327729216) (lf 55528088969221) (lf 55528088969221)) (lf 4362592317) (lf 1585320401457250336) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 56627600613383) (lf 16912449603) (lf 56627600613383) (lf 56627600613383)) (lf 1613893) (lf 9003074085041039229124)) (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 8560226109437932765320) (lf 15906676941)) (node (node (lf 10671546503) (lf 117657408552976) (lf 10671546503) (lf 10671546503)) (lf 11363464594523139899412) (lf 14027448465) (lf 16443547829)) (node (node (lf 105014166282391) (lf 123156577386536) (lf 105014166282391) (lf 105014166282391)) (lf 33538661785629) (lf 16711885001) (lf 3457287))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663461) (lf 136353669906516) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 9076870068535266394310)) (node (node (lf 44533509398537) (lf 3408231) (lf 44533509398537) (lf 44533509398537)) (lf 12819243183) (lf 1794255) (lf 1958063)) (node (node (lf 1777815) (lf 116558702215196) (lf 1777815) (lf 1777815)) (lf 1396149973036613654) (lf 14698586323) (lf 8389615707)) (node (node (lf 10625612834976808796176) (lf 126455917625396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139100905971885) (lf 16980336797) (lf 3277079))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 15301697636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393167559) (lf 15638257893)) (node (node (lf 29139004465171) (lf 3391859) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605713) (lf 15906480325) (lf 130857454665904)) (node (node (lf 102815008792731) (lf 109961766567966) (lf 102815008792731) (lf 102815008792731)) (lf 16711688373) (lf 52232641470487) (lf 16980598973)) (node (node (lf 12953329809) (lf 136351656640566) (lf 12953329809) (lf 12953329809)) (lf 12953575607) (lf 1135030265628426396) (lf 3309861))) (node (node (node (lf 13490266249) (lf 3473749) (lf 13490266249) (lf 13490266249)) (lf 3288703013) (lf 44535120453701) (lf 9150634525732254580904)) (node (node (lf 14295670933) (lf 3391869) (lf 14295670933) (lf 14295670933)) (lf 1466419) (lf 14027448463) (lf 2023635)) (node (node (lf 1302559) (lf 14227767331) (lf 1302559) (lf 1302559)) (lf 12819341499) (lf 14564384981) (lf 211114554818624)) (node (node (lf 88255274414894044026257412) (lf 14227767363) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4362477601) (lf 123709555343520) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (lf 12953559217) (lf 1053968771944571074)) (node (node (lf 9887797121270329483268) (lf 3473751) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 12101532526851584983048) (lf 1007723)) (node (node (lf 47830836371475) (lf 3178881) (lf 47830836371475) (lf 47830836371475)) (lf 3691405331) (lf 1712209) (lf 1859795)) (node (node (lf 34636696870935) (lf 1925155) (lf 34636696870935) (lf 34636696870935)) (lf 1548349) (lf 14564384969) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 125357748158536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530236715013) (lf 9003074085041038983332)) (node (node (lf 96217938927759) (lf 3162467) (lf 96217938927759) (lf 96217938927759)) (lf 4228259887) (lf 745549) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 136349106503696) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136010772) (lf 15101206729) (lf 2023655)) (node (node (lf 855771350710796430) (lf 136350717116456) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115557187741) (lf 6376087579) (lf 3244303))) (node (node (node (lf 4765048839) (lf 3227973) (lf 4765048839) (lf 4765048839)) (node (lf 10920940888539839889416) (lf 14362173526) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (lf 16040452263) (lf 1679437) (lf 16040960233)) (node (node (lf 1777825) (lf 10469859356) (lf 1777825) (lf 1777825)) (lf 105015642742935) (lf 1744981) (lf 16980599003)) (node (node (lf 106113677910173) (lf 105565330604086) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 15101173917) (lf 3522845))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 40134926016521) (lf 40134926016521)) (node (lf 483375) (lf 15772467302) (lf 483375) (lf 483375)) (lf 127007083520135) (lf 15638257865)) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783057) (lf 5436465223) (lf 811091)) (node (node (lf 981886983952621714) (lf 126454441230366) (lf 981886983952621714) (lf 981886983952621714)) (lf 2039977) (lf 1540278906820018198) (lf 137455464202430)) (node (node (lf 417827) (lf 116561118134336) (lf 417827) (lf 417827)) (lf 12819325087) (lf 53332689936415) (lf 3375401)))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 1106053) (lf 1106053)) (node (lf 1026915284316102788) (lf 15436636262) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 581699) (lf 59930162274341)) (node (node (lf 112710479126669) (lf 3391835) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 128106595147973) (lf 2056427)) (node (node (lf 47832447049751) (lf 92368640737296) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 53331750363153) (lf 16712114405)) (node (node (lf 52231030431767) (lf 100066832859176) (lf 52231030431767) (lf 52231030431767)) (lf 68723570860085) (lf 15101272277) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3211583) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427527) (lf 138551887888456) (lf 127005338427527) (lf 127005338427527)) (lf 97926681079912863791333380) (lf 13208364209916567371846)) (node (node (lf 783713206245908614) (lf 3342691) (lf 783713206245908614) (lf 783713206245908614)) (lf 3154436111) (lf 876635) (lf 1957999)) (node (node (lf 118208171532423) (lf 92369446043676) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 5839167571) (lf 16577781943)) (node (node (lf 53328528793629) (lf 12080144436) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 2056411) (lf 3358995))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 11342766245) (lf 125359358771296) (lf 11342766245) (lf 11342766245)) (lf 56630687899719) (lf 66527500755017)) (node (node (lf 7674638256168252833928) (lf 3162479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 7315497029) (lf 16040927409)) (node (node (lf 17044376608787) (lf 10603487262) (lf 17044376608787) (lf 17044376608787)) (lf 16711606453) (lf 1531270608053633044) (lf 16846119099)) (node (node (lf 15100813471) (lf 116560447045686) (lf 15100813471) (lf 15100813471)) (lf 35738356211743) (lf 16980287645) (lf 3178785))) (node (node (node (lf 13490004103) (lf 3342667) (lf 13490004103) (lf 13490004103)) (node (lf 1532077) (lf 16644923512) (lf 1532077) (lf 1532077)) (lf 127008023044231) (lf 15638241481)) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (lf 106114751766673) (lf 6375989319) (lf 2023669)) (node (node (lf 33537050976269) (lf 11274616867) (lf 33537050976269) (lf 33537050976269)) (lf 4094124083) (lf 1108004270019068054) (lf 137455464202430)) (node (node (lf 55528357437477) (lf 126456722931776) (lf 55528357437477) (lf 55528357437477)) (lf 7084410014100092207262) (lf 1843297) (lf 3506473)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 1925315) (lf 56628003282983) (lf 56628003282983)) (lf 1630403) (lf 13134568226422339960868)) (node (node (lf 918828891648401540) (lf 3318163) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 114912455598217) (lf 13429720636300764741676)) (node (node (lf 10256777044238822162438) (lf 9664225296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 33538661834773) (lf 14027448521) (lf 16980549845)) (node (node (lf 86441664369572614550798350) (lf 109962437656616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311925) (lf 136904298930377) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583082487942) (lf 126458065109076) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377215173) (lf 13208364209366475784230)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 7449468943) (lf 1794253) (lf 16040911055)) (node (node (lf 1237141) (lf 10469531676) (lf 1237141) (lf 1237141)) (lf 1396149973036711974) (lf 5839151123) (lf 16712114409)) (node (node (lf 35736342732817) (lf 117659824472116) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472877) (lf 15101288605) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 11342749833) (lf 136354475212896) (lf 11342749833) (lf 11342749833)) (lf 56630687883271) (lf 66527500738601)) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 1712333) (lf 130857723297968)) (node (node (lf 10404369013426366930962) (lf 105563719991326) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 2039991) (lf 14295802005) (lf 68727732019261)) (node (node (lf 12953329821) (lf 126456051843126) (lf 12953329821) (lf 12953329821)) (lf 11732417495893935570990) (lf 1135030266031145116) (lf 3195173))) (node (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 8486466154191170060422) (lf 16712016073)) (node (node (lf 14295474325) (lf 3309947) (lf 14295474325) (lf 14295474325)) (lf 11879653521) (lf 6375989263) (lf 2007219)) (node (node (lf 103914386186381) (lf 548899) (lf 103914386186381) (lf 103914386186381)) (lf 3959840795) (lf 123709622509781) (lf 8120967233)) (node (node (lf 55528894341157) (lf 138551351017536) (lf 55528894341157) (lf 55528894341157)) (lf 4362592305) (lf 15101272273) (lf 3244331)))) (node (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (lf 46734412161093) (lf 9003074085041039229092)) (node (node (lf 25840603750407) (lf 3440993) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 8560262138234951729288) (lf 15906676909)) (node (node (lf 12282224791) (lf 123154966773776) (lf 12282224791) (lf 12282224791)) (lf 1387141674136125476) (lf 123709085556937) (lf 16443416757)) (node (node (lf 7010483411371519295630) (lf 125355600674856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570810925) (lf 9150593986187843240136) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3473729) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311429) (lf 9076870068535266394278)) (node (node (lf 82209907356971112272592904) (lf 3424615) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702671) (lf 1925327) (lf 16040714415)) (node (node (lf 1319061) (lf 117658213859356) (lf 1319061) (lf 1319061)) (lf 11437260579116744491030) (lf 14295916691) (lf 8389615675)) (node (node (lf 10625756967207516225564) (lf 12080472116) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139100905971869) (lf 15101239501) (lf 3244315))) (node (node (node (lf 22541129293831) (lf 3457353) (lf 22541129293831) (lf 22541129293831)) (node (lf 385069) (lf 15772450916) (lf 385069) (lf 385069)) (lf 127007486189767) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 3539315) (lf 46731190509587) (lf 46731190509587)) (lf 35737416572945) (lf 1941709) (lf 129757943038128)) (node (node (lf 120407194837147) (lf 116558836432926) (lf 120407194837147) (lf 120407194837147)) (lf 1482921) (lf 47834326425623) (lf 16980549869)) (node (node (lf 15100813457) (lf 138550679928886) (lf 15100813457) (lf 15100813457)) (lf 106115691307167) (lf 53332690034775) (lf 3326245))) (node (node (node (lf 7379454313395251101828) (lf 3490133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042157) (lf 40136939708425) (lf 1925227)) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 16040714439) (lf 2023603)) (node (node (lf 34636831121431) (lf 14362001443) (lf 34636831121431) (lf 34636831121431)) (lf 12685107355) (lf 123709622509769) (lf 1729450434685042752)) (node (node (lf 95119098552453) (lf 14228676692) (lf 95119098552453) (lf 95119098552453)) (lf 11806208975238779502624) (lf 1859683) (lf 3391789))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 15301640259) (lf 125906229502117) (lf 125906229502117)) (lf 869299194305052832) (lf 1876069)) (node (node (lf 9887797121271134789636) (lf 3490135) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234853) (lf 12101532530700077023240) (lf 1941739)) (node (node (lf 47832446984211) (lf 3211649) (lf 47832446984211) (lf 47832446984211)) (lf 92484965266054652776169490) (lf 53331750412361) (lf 1728691)) (node (node (lf 52228882915351) (lf 16643981347) (lf 52228882915351) (lf 52228882915351)) (lf 35738222026805) (lf 16711885015) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 1892455)) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (lf 3288719375) (lf 876621) (lf 139104127590573)) (node (node (lf 118208171532435) (lf 138548129792016) (lf 118208171532435) (lf 118208171532435)) (lf 12685058213) (lf 14027399313) (lf 2023639)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 8255135771) (lf 3293455))) (node (node (node (lf 79187223900077411688054791) (lf 3260741) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10920940892388331929608) (lf 15772336214) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1630279) (lf 66527500755045)) (node (node (lf 6493974569610265067656) (lf 3244397) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 5436448837) (lf 16040960209)) (node (node (lf 1777801) (lf 15771861020) (lf 1777801) (lf 1777801)) (lf 9076653868811560468630) (lf 186922681647172) (lf 16980598971)) (node (node (lf 123705863954589) (lf 12214362166) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 16980385949) (lf 3408159))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 876603) (lf 136354877866086) (lf 876603) (lf 876603)) (lf 127008023109831) (lf 15638257833)) (node (node (lf 46732801122309) (lf 3449251) (lf 46732801122309) (lf 46732801122309)) (lf 12953460911) (lf 6376005711) (lf 811059)) (node (node (lf 1286173) (lf 15771877406) (lf 1286173) (lf 1286173)) (lf 1116998272919437480) (lf 1540282755446259734) (lf 16779231422)) (node (node (lf 811043) (lf 117660629778496) (lf 811043) (lf 811043)) (lf 12819292335) (lf 52232909938719) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1204357) (lf 1204357)) (node (lf 1026919682362613892) (lf 876611) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 680003) (lf 13134568226422340206660)) (node (node (lf 112711552868493) (lf 3490139) (lf 112711552868493) (lf 112711552868493)) (lf 90673421238059478307602444) (lf 119311039013063) (lf 1941613)) (node (node (lf 47832446984199) (lf 98965710602256) (lf 47832446984199) (lf 47832446984199)) (lf 12550856883) (lf 12396644407632502292552) (lf 16712114389)) (node (node (lf 52231030431759) (lf 105564391079976) (lf 52231030431759) (lf 52231030431759)) (lf 68723570860061) (lf 136903762026697) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 117661971955796) (lf 127005875298439) (lf 127005875298439)) (lf 97926681115943859833552900) (lf 13208364209916567371814)) (node (node (lf 927837190414786694) (lf 3375461) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 12175328519692063703106) (lf 1648378493627318350)) (node (node (lf 118209782210711) (lf 98966515908636) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 6107603027) (lf 16577650871)) (node (node (lf 35736342749201) (lf 13087703092) (lf 35736342749201) (lf 35736342749201)) (lf 106115557138605) (lf 1794203) (lf 3522835))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 11879653543) (lf 126458870415456) (lf 11879653543) (lf 11879653543)) (lf 47833655336967) (lf 66527500754985)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 5167947789) (lf 16040730801)) (node (node (lf 32437673631771) (lf 92369580261406) (lf 32437673631771) (lf 32437673631771)) (lf 1581239) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 106113677910161) (lf 117659958689846) (lf 106113677910161) (lf 106113677910161)) (lf 35738356146207) (lf 16980222109) (lf 3211553))) (node (node (node (lf 9731907717) (lf 3391821) (lf 9731907717) (lf 9731907717)) (node (lf 1925293) (lf 16912449643) (lf 1925293) (lf 1925293)) (lf 8486466157489772093634) (lf 15638241449)) (node (node (lf 14295408787) (lf 3187075) (lf 14295408787) (lf 14295408787)) (lf 12953460909) (lf 7449731143) (lf 2056437)) (node (node (lf 10478020867438799962132) (lf 12080021539) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8254890043) (lf 9076770979996205891734) (lf 8389599329)) (node (node (lf 29139809902597) (lf 12885778496) (lf 29139809902597) (lf 29139809902597)) (lf 1581121) (lf 6510338129) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 30239321546759) (lf 16643981379) (lf 30239321546759) (lf 30239321546759)) (lf 1728707) (lf 130307766132933)) (node (node (lf 17043571204103) (lf 3342687) (lf 17043571204103) (lf 17043571204103)) (lf 12684992677) (lf 8560262142083443769540) (lf 13429788191944845393964)) (node (node (lf 10671546515) (lf 13087408144) (lf 10671546515) (lf 10671546515)) (lf 29140480991253) (lf 15101206735) (lf 16980549813)) (node (node (lf 86441664369572614550765582) (lf 116559507521576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221912093) (lf 15101272265) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981531652230) (lf 14227955796) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 117111478853765) (lf 128108608413863)) (node (node (lf 44531361882121) (lf 3539301) (lf 44531361882121) (lf 44531361882121)) (lf 91277957943850287122137102) (lf 1925325) (lf 16040911023)) (node (node (lf 1319063) (lf 13087506460) (lf 1319063) (lf 1319063)) (lf 1396149973036711958) (lf 6107586579) (lf 1121531563521933528)) (node (node (lf 53328528777233) (lf 123157382692916) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472861) (lf 16980336853) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 15637749925) (lf 138553498501216) (lf 15637749925) (lf 15637749925)) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 15906513101) (lf 1071986469257216176)) (node (node (lf 10404369013426501148690) (lf 10603749406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953493673) (lf 9002984002601856041108) (lf 8389500989)) (node (node (lf 15100813469) (lf 12214689846) (lf 15100813469) (lf 15100813469)) (lf 11732417495893935505438) (lf 1135030266031079580) (lf 3227941))) (node (node (node (lf 11342585993) (lf 3391829) (lf 11342585993) (lf 11342585993)) (lf 128655344124076) (lf 8486466157489704943750) (lf 16712016041)) (node (node (lf 12147925125) (lf 3342715) (lf 12147925125) (lf 12147925125)) (lf 12953460881) (lf 14027448519) (lf 2056439)) (node (node (lf 12684861595) (lf 1597475) (lf 12684861595) (lf 12684861595)) (lf 8254873627) (lf 119311441764553) (lf 211114555015264)) (node (node (lf 55528894275589) (lf 13422362691) (lf 55528894275589) (lf 55528894275589)) (lf 4362575921) (lf 15101272225) (lf 3260715)))) (node (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137479) (lf 116561655005256) (lf 56628540137479) (lf 56628540137479)) (lf 55530505183301) (lf 8707908163813707907236)) (node (node (lf 9961593105863934074886) (lf 3490145) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8707709976289488437388) (lf 8560262142083443769480) (lf 16980484301)) (node (node (lf 14429708439) (lf 125353990062096) (lf 14429708439) (lf 14429708439)) (lf 1387141674136125460) (lf 14027432137) (lf 2040055)) (node (node (lf 720663361889681550) (lf 126455112319016) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723570810909) (lf 1794139) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (lf 125908377182341) (lf 9076843046387410583718)) (node (node (lf 82209907429028706310520840) (lf 3457383) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040468655) (lf 1794243) (lf 16040911055)) (node (node (lf 1220745) (lf 123155772080156) (lf 1220745) (lf 1220745)) (lf 12819292327) (lf 14698602707) (lf 8255135803)) (node (node (lf 10625756967207516209168) (lf 15772057652) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 139100905906333) (lf 16980386005) (lf 3277083))) (node (node (node (lf 40133315338247) (lf 3490121) (lf 40133315338247) (lf 40133315338247)) (node (lf 368675) (lf 136354743648356) (lf 368675) (lf 368675)) (lf 113812943986823) (lf 128108608659657)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 11215841098488869093392) (lf 1679501) (lf 1007715)) (node (node (lf 120409073901723) (lf 117658348077086) (lf 120409073901723) (lf 120409073901723)) (lf 2039989) (lf 52232641372183) (lf 16980484285)) (node (node (lf 15101075617) (lf 12885450816) (lf 15101075617) (lf 15101075617)) (lf 12953575599) (lf 53332690034719) (lf 3211559))) (node (node (node (lf 15944059559941) (lf 3539285) (lf 15944059559941) (lf 15944059559941)) (lf 3288702989) (lf 44535120453641) (lf 893035)) (node (node (lf 117110136283269) (lf 3441021) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 13893165199) (lf 2056419)) (node (node (lf 52229017165847) (lf 15033172003) (lf 52229017165847) (lf 52229017165847)) (lf 12819325107) (lf 136904298930391) (lf 3162371)) (node (node (lf 125905692598437) (lf 14362001475) (lf 125905692598437) (lf 125905692598437)) (lf 12953575613) (lf 6913040483) (lf 3457325))))) (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 15302418532) (lf 125906229436549) (lf 125906229436549)) (lf 1597507) (lf 59930162520133)) (node (node (lf 95117487743109) (lf 3539287) (lf 95117487743109) (lf 95117487743109)) (lf 4094009357) (lf 12101532530700077006856) (lf 1958123)) (node (node (lf 30238650327047) (lf 3342721) (lf 30238650327047) (lf 30238650327047)) (lf 12282405043) (lf 53331750395977) (lf 9224480056518695862450)) (node (node (lf 34636696838159) (lf 16912449571) (lf 34636696838159) (lf 34636696838159)) (lf 35738222026781) (lf 123709622493385) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 15772221512) (lf 127004935774343) (lf 127004935774343)) (lf 55531042021381) (lf 57731273252903)) (node (node (lf 113810124955783) (lf 3228003) (lf 113810124955783) (lf 113810124955783)) (lf 7449485359) (lf 745551) (lf 139104127393965)) (node (node (lf 118209782145171) (lf 86871887822876) (lf 118209782145171) (lf 118209782145171)) (lf 12148056213) (lf 15101206673) (lf 2023607)) (node (node (lf 18144022470673) (lf 100067638165556) (lf 18144022470673) (lf 18144022470673)) (lf 103916399665309) (lf 12765696389844703002650) (lf 3408145))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 10920940892388331913224) (lf 136353804124246) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 47834058006599) (lf 57731273498697)) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 7315529805) (lf 16040960177)) (node (node (lf 972865490509791368) (lf 136349911810076) (lf 972865490509791368) (lf 972865490509791368)) (lf 12953510069) (lf 1531270608053633044) (lf 2056411)) (node (node (lf 10805829777) (lf 13087719478) (lf 10805829777) (lf 10805829777)) (lf 35738356244511) (lf 16980287693) (lf 3490079))) (node (node (node (lf 9731907719) (lf 3260747) (lf 9731907719) (lf 9731907719)) (node (lf 10994736881380318609442) (lf 138553901154406) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 118211393151111) (lf 136904835915977)) (node (node (lf 10182836931262867980292) (lf 3473785) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879702673) (lf 7449747535) (lf 679987)) (node (node (lf 33537051025429) (lf 136350046027806) (lf 33537051025429) (lf 33537051025429)) (lf 1531963) (lf 1108004270019068102) (lf 16779165886)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 52232641437727) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1925187) (lf 1368103) (lf 1368103)) (lf 811075) (lf 13134568226422340206628)) (node (node (lf 95118293049477) (lf 3211615) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 128107668906183) (lf 68726792429645)) (node (node (lf 10256632915856606773254) (lf 100065222246416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 837769598330101906) (lf 12396576851988690042896) (lf 16712114357)) (node (node (lf 86440483642843358226989070) (lf 11274838056) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738221977645) (lf 14564368585) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (node (lf 819750800968704134) (lf 123159530176596) (lf 819750800968704134) (lf 819750800968704134)) (lf 125907840344261) (lf 13208337187768711561254)) (node (node (lf 927837191354318991) (lf 3391845) (lf 927837191354318991) (lf 927837191354318991)) (lf 4228243471) (lf 1695949) (lf 1648378493627121710)) (node (node (lf 118209782145159) (lf 100066027552796) (lf 118209782145159) (lf 118209782145159)) (lf 30239992635415) (lf 5704933395) (lf 2039929)) (node (node (lf 53328528793617) (lf 109963242962996) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472885) (lf 15101288661) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3227975) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 15033262176) (lf 11342766217) (lf 11342766217)) (lf 56629748359175) (lf 57731273269289)) (node (node (lf 3422724115) (lf 3244399) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 12249124497688531337228) (lf 15906709681)) (node (node (lf 50029859676187) (lf 98966650126366) (lf 50029859676187) (lf 50029859676187)) (lf 16711688375) (lf 186922681532436) (lf 8389615725)) (node (node (lf 123708011454623) (lf 123157516910646) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148511) (lf 1135030266031145164) (lf 3244321))) (node (node (node (lf 11342520453) (lf 3244369) (lf 11342520453) (lf 11342520453)) (node (lf 1532079) (lf 16913358972) (lf 1532079) (lf 1532079)) (lf 7896134315035445444742) (lf 136904835899593)) (node (node (lf 10537312389) (lf 3219847) (lf 10537312389) (lf 10537312389)) (lf 11879686289) (lf 5302181903) (lf 2007267)) (node (node (lf 10478020867438799962124) (lf 12214255651) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 4228341787) (lf 1108004270018969750) (lf 8389599297)) (node (node (lf 55528894308389) (lf 15772155968) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260913) (lf 6510338081) (lf 3162411)))) (node (node (node (node (lf 106662426886276) (lf 3473717) (lf 106662426886276) (lf 106662426886276)) (node (lf 56628540153895) (lf 16644595832) (lf 56628540153895) (lf 56628540153895)) (lf 1859779) (lf 128108474179749)) (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (lf 15906218149) (lf 7969930299079227113608) (lf 16980484325)) (node (node (lf 14429642899) (lf 116557896908816) (lf 14429642899) (lf 14429642899)) (lf 33538661720085) (lf 123709085573265) (lf 16443547861)) (node (node (lf 86441664369572064459407374) (lf 117659019165736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 68723839311901) (lf 16711950553) (lf 3383707))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 15772319828) (lf 1384489) (lf 1384489)) (lf 125907571875973) (lf 131407143297191)) (node (node (lf 26940249612297) (lf 3359079) (lf 26940249612297) (lf 26940249612297)) (lf 11879702695) (lf 1695939) (lf 1958095)) (node (node (lf 14563860617) (lf 109961632350236) (lf 14563860617) (lf 14563860617)) (lf 1396146124410372118) (lf 14430150867) (lf 2056315)) (node (node (lf 53330676293661) (lf 125356405981236) (lf 53330676293661) (lf 53330676293661)) (lf 103915996946589) (lf 14698586269) (lf 3211543))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749897) (lf 126459138850916) (lf 15637749897) (lf 15637749897)) (lf 98531217821735768159698950) (lf 66527500509225)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 1679557) (lf 130857723101360)) (node (node (lf 87421711769747) (lf 13087522846) (lf 87421711769747) (lf 87421711769747)) (lf 1581237) (lf 1761367) (lf 1711436586065690684)) (node (node (lf 106113677893777) (lf 15772074038) (lf 106113677893777) (lf 106113677893777)) (lf 12953575611) (lf 1135026967093543068) (lf 3260709))) (node (node (node (lf 13490069641) (lf 3424597) (lf 13490069641) (lf 13490069641)) (lf 1417261) (lf 1646665) (lf 15638012073)) (node (node (lf 14295408773) (lf 3375485) (lf 14295408773) (lf 14295408773)) (lf 7084346957107568115856) (lf 16040730831) (lf 2023651)) (node (node (lf 6936696433977169445004) (lf 13422362659) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 211114555015232)) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362575905) (lf 15101206689) (lf 3309867)))) (node (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 117661166649416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042054213) (lf 9003056068993060733092)) (node (node (lf 9961593105864873598982) (lf 3514795) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 8560262142083443753096) (lf 16980484269)) (node (node (lf 14429642887) (lf 126453501706256) (lf 14429642887) (lf 14429642887)) (lf 1387137825643986964) (lf 15101206733) (lf 16712130791)) (node (node (lf 855771900802187414) (lf 11275165736) (lf 855771900802187414) (lf 855771900802187414)) (lf 68723570745373) (lf 6376087635) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 26940786647049) (lf 125358687682646) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 9076870068535266164902)) (node (node (lf 82209907429036952849072140) (lf 3506535) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819226791) (lf 1925339) (lf 16040911023)) (node (node (lf 1777813) (lf 125354795368476) (lf 1777813) (lf 1777813)) (lf 12819292311) (lf 14430134419) (lf 13946297033705294348346)) (node (node (lf 10805829789) (lf 136351522422836) (lf 10805829789) (lf 10805829789)) (lf 7084401006900703232156) (lf 15101239453) (lf 3440925))) (node (node (node (lf 40134925950983) (lf 3539273) (lf 40134925950983) (lf 40134925950983)) (node (lf 483373) (lf 138553766936676) (lf 483373) (lf 483373)) (lf 127008023060679) (lf 128108608659625)) (node (node (lf 29139004465157) (lf 3375481) (lf 29139004465157) (lf 29139004465157)) (lf 11215908654132681342992) (lf 15906480269) (lf 1007699)) (node (node (lf 981871590655615122) (lf 123155906297886) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581225) (lf 1540282755446358086) (lf 1139548161054703804)) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (lf 12953575583) (lf 53332690001999) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3359063) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 12101532530700077023300) (lf 909419)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 16040714383) (lf 2056403)) (node (node (lf 52231030448159) (lf 15301640227) (lf 52231030448159) (lf 52231030448159)) (lf 12819325083) (lf 15101272279) (lf 3187075)) (node (node (lf 125906229469349) (lf 14362894422) (lf 125906229469349) (lf 125906229469349)) (lf 12953575601) (lf 106993846205060452603936802) (lf 3522861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x157a39fc6830e7d 0x177c2af4a738896 0x172c4a34a7588a2 0x29e6295856094ef) (w 0xf5e1eb83dd04e9 0x159a53dc8fb115d 0x240443f4a7d8e4a 0xcda540c85514ff)) (q (w 0x22f4411862f0dca 0x220c44287910f26 0x112c32782170aca 0x2a0e480881c8f23) (w 0x188a47cc8fb11f1 0x2b230ec61d0dde 0x1bfc3b046238592 0x1b9c2b04a858df2))) (q (q (w 0x2a2617d8334950f 0x14ac2a44a8b8216 0x2a3e392856a951b 0x42c2b14a91823a) (w 0x15ba54ac52b1527 0x11642b4c5690df2 0x2a6621a8554952f 0xcf411a40fd81fa)) (q (w 0xd8c4c64a9b857e 0x1a5c4db4a9d93e2 0x1a5c5184a9f9382 0xd5c4c64aa19476) (w 0x17f43154aa386b6 0x16442cc8a1c954b 0x28a42c78a38954f 0x165c5104aa7954e)))) (q (q (q (w 0x16545144aa98b32 0x21ca555caa914a6 0x151c43fc87f1202 0x1efa556c52b0abe) (w 0xc640b8881511ca 0x2abe47d88368633 0x268a558c3611539 0x2a7654e8ab106be)) (q (w 0x2ace0ee81c912bd 0x266255ac3df0335 0x1ba255bc9950b16 0x1cd246bc79711ae) (w 0x1c3439a4ab98e12 0xd6c1ae89a29577 0x2afe1f48274957b 0x2b06510858f145d))) (q (q (w 0x2b042ca858b1439 0x205647288149583 0x2b0e51085831479 0x2b0c2bf8595143d) (w 0x2b1623080569587 0x220a563c3df0ec9 0x2042564c8bd11aa 0x2b361998acb9506)) (q (w 0x21d2567c6e30c21 0x2b4e44c8ad191f6 0x151e29585f10a8e 0x278a56ac6970c31) (w 0x270a56bc9e10b1e 0x262a56cc98d06a2 0x2b6e56c834d06be 0x204a44ec89f1139))))) (q (q (q (q (w 0x552557c3fb155e 0x15b22d2c5a506ea 0x239443b4add88be 0x5c42a687bf15bf) (w 0x2ad60e48ab495c3 0x279a569cad30be1 0x26fa571c9e10b2a 0x2b9655e898906c6)) (q (w 0x15ba573c7410ebd 0x292a2b7c72508c2 0x74c4934ae98c8a 0x2bb63db810e95d7) (w 0x66a577ca831069 0x20541914af1837e 0x26fa40ac3fb1072 0x24aa579c9af0b32))) (q (q (w 0xcca57ac93106be 0xcca57bc2af0556 0x165449e4af9903a 0xbec18f4afb926e) (w 0x1c3c38489c095fb 0x26fc07c8a3895ff 0x1bcc380875e9603 0x1e4e3c987c09607)) (q (w 0x1f0638487131471 0x26a4582c35f1311 0x1c4c4d84b079546 0x224c4344b098e2a) (w 0x2c2e13384ad0fee 0x1a1c586c6b904e9 0x1b4c1d283b3161f 0x118400b4b118ebe)))) (q (q (q (w 0x2c5635c86d29627 0x1fe6133878d0ff1 0x2b3617d8acd15f9 0x184258bc3df0341) (w 0xd6c4d94b198dca 0x2c76085894c9637 0x2c7e4c48351134d 0x2c7c1ad83491315)) (q (w 0x24ac1a8892e963f 0x2c8e14782749643 0x5a592c8fb1025 0xd444ea4a17942e) (w 0xd8c4ec4b27933e 0x227c40c4b2986a2 0x2cb618f8b2b90f6 0x2cc617d8b2f8a96))) (q (q (w 0x2cce2c18599148d 0x2ccc5148585143d 0x22c446a88789667 0x2cde308854b166b) (w 0x2ae21f0c3e104e9 0x1b9c2a64b398e3a 0x21ea59ec3211677 0x7744d44b3f913e)) (q (w 0x104c5894b41936a 0x28f40ee89e49627 0x7540e989e69687 0x7540df895e968b) (w 0x238e47288e2968f 0x22da5a4cad111c1 0x2d364568b4b9202 0x18ba5a7c6970da1)))))) (q (q (q (q (q (w 0x1fdc1334b51969a 0x2d4e0e585f88fef 0x1b6a5aac4d90da1 0x2c5a5abc69f05d2) (w 0x1bb43b241cf839e 0x255e4ab8016962f 0x26c25acc077028d 0xd744d34b5b86ba)) (q (w 0xd4c4e54b5d86a6 0x204c47d87e496bf 0x20e25b0c2411027 0x187a5b1c7e711ca) (w 0x1d2c3834b658866 0x2d9e28e849e8e97 0x1cd25b4c6e70639 0x79c1204b6b8b1a))) (q (q (w 0x2dbe38f873496db 0x1d8242cc8e510b1 0x23743c14b718e82 0x2dd600487f316e7) (w 0x1f9a5bbc3b904e9 0xea45bb47e791ca 0x245b9886496ef 0x941214b73895a)) (q (w 0x2dee17d831a96f3 0xcca5bec8dd10c9 0xef413a4b7f85f6 0x7bc3084b818756) (w 0x1e2e3c6878a9707 0x183206ac30b01a9 0x21d445785450dc6 0x106430c478d8f1e)))) (q (q (q (w 0x227c44248af8a8a 0x9025c3c823170b 0x1d0c3834b8983de 0x2e3607185489717) (w 0x2e3e0f786550c21 0x2e464f4841f13c1 0x13025c9c52b0abd 0x1b6436984f50d42)) (q (w 0xa4c3684b958826 0x15dc39a4b978db2 0x2e1c2b24b998e1a 0x1b445cb86a89737) (w 0xadc126822e973b 0x2e7e3a48274849b 0x1b625d0cb87066d 0x2e962378ba389ea))) (q (q (w 0x1fac42ec89f10b9 0x15125d3c245090a 0x2b7c47e4ba9883e 0x1e143c1800891fb) (w 0x1e163cb8af88f07 0x152256fc70b0c31 0x1aa257cc31f0dce 0x2eae36986d909aa)) (q (w 0x1d2a5d6c159033d 0x107c4db4baf8a7a 0x107c4e44bb1935e 0x1e543f64bb393a2) (w 0x20925dac2450fdb 0x89413a48258f2a 0x1e563ca881a976f 0x99a40dcb7504cd))))) (q (q (q (q (w 0x1b9419947f38fe6 0x219643284ac96eb 0x9d21d0c3a104e9 0x8221d3c3b7074e) (w 0x29ec42b4bb9852a 0x2ef626986d09777 0x217423f4bbf8d3a 0x216e46a885a9783)) (q (w 0x225e1c6a50c35 0x297a3bec77f0efa 0x1dfe3858aff03de 0x1e3e3c788750a91) (w 0x158a3f4c8d50fd1 0xf643b14bc59742 0x2e7e3458b9e978f 0xce25e4c4190a89))) (q (q (w 0x1d043b14bcb8796 0x2f3e17d8336979b 0x90a5e8c6e70ac5 0xcda5e9c1ef0caa) (w 0x1daa3cbc797103a 0x9345d1481d87c6 0x16142cc835308de 0x154209871f0e6a)) (q (w 0x184a5eac6370c6a 0x1f8a5ebc89f1166 0x161439a4bd99202 0x2f762cc873497b7) (w 0x8ba5efc2db1249 0x9a45d54be186c6 0x1541b1824d045e 0x29bc1a986370c6a)))) (q (q (q (w 0x2f565ea87090e16 0x2dfa5f1c0ff066d 0x35c2a44be58796 0x2fa629b856a97cf) (w 0x24c25f5c7491039 0x2e1c2b14bed873a 0xeb41d0433b8676 0xeb602a8be08743)) (q (w 0x2eaa5f0c5911575 0x2e925d5c7350e16 0x2eac20985850b32 0x9c415b80550e9a) (w 0x18dc1a983ad04d2 0xeb65ea871f0c6a 0x90231acacb0639 0x14dc2aa4ba58fda))) (q (q (w 0x1b6426a86d29757 0x158c371862a97ab 0x2fc605180c897df 0x2fce0a6814f1615) (w 0x15b25fac53d0acd 0x2fde39681270a7e 0x2fe653c887f0a91 0xe861d78a6f0741)) (q (w 0xe8e1d183b104e9 0x152a5fdc4190c41 0x23ec45c4bfd9722 0x30065dd848297ff) (w 0x127a601c6e30c5d 0x2a042414c058a46 0x301e43f85629503 0x3026295844b151a))))))) (q (q (q (q (q (q (w 0x1b9444f88bf0c5d 0xe7459e4885910a 0x221419d4b3d81c6 0x23f43ab433b8ac6) (w 0x23f659a860c910b 0x22f259ac68d0ebd 0x2ffc43a48bd91aa 0x15242fe862f17ff)) (q (w 0x303628a85f89817 0x287245bcbd9116d 0x25c5f94bd98ce6 0x25404b881a981f) (w 0x6440ca814d0296 0x21cc2a24c11834e 0x305622286409827 0x2cf243dcbd710f5))) (q (q (w 0x153259ec879102e 0x23544584bd79656 0x305e60185629163 0x30662b28a7f11bd) (w 0xe0260dc4450c5d 0x15cc5f44c1d82b2 0x195c3268a24983f 0x308e028822e9843)) (q (w 0x1d7a1a1c2bf0686 0x1d7c5374c258d2e 0x2c8e15c8b22984f 0x1d8a614c0f90aa9) (w 0x1c8c3208c2b8dfa 0x18043588640985b 0x1d82618c723185f 0x14dc6144c338d62)))) (q (q (q (w 0x1e2c0044c358e36 0x5c403f8bf28f17 0x188261bc1a702da 0x18c24342938526) (w 0x1bb43758bc69873 0x30f6225833a9877 0x1efc2af818502d9 0x21dc47d88e51102)) (q (w 0xf941f0418590ea 0x1efe13783c087c3 0x20f243ac5fd0c59 0x17f4317483d907e) (w 0x1b5a61fc44b10ef 0x2e7c3b14c418be6 0x148c331849c9887 0x22ee47288ba988b))) (q (q (w 0x23961d983a504e9 0x2fe2623c6010c71 0xb944724bf98a56 0x1f2641f87c89893) (w 0x311243dc87b0a89 0x1ae45cf4c4588c6 0x210a625c7690eca 0x2df621584ad16fa)) (q (w 0x1ac45f58abf1895 0x42c4ed4abf8e46 0x1bf43104c4d92d2 0x9d41f18764989f) (w 0x1bd43b44c51973e 0x42c4e947678ece 0x107c52f476992c6 0x13fc3114c539456))))) (q (q (q (q (w 0x11d620984748c47 0x11c2236c41308d9 0x105c30144718826 0x11be209846e8c07) (w 0x10fa221c4110885 0x1044220443f8822 0x2a5e2bd8a968883 0x1aa2239c41308e5)) (q (w 0x1c845cc46a98d0a 0x1dfe384877e9733 0x1a5261ac5791869 0x19f434946958cfa) (w 0x87e0f0821e8d27 0x882111c1e10445 0x78c182422183c2 0x10b6204842c860b))) (q (q (w 0x115a215c4090855 0x102c22a44578816 0x1abe33f86ae88ab 0x1ab2214c4090851) (w 0x1a042ff46ad8cfe 0x7de0ef81f68bff 0x15ba0fcc1df03f1 0x4ac2b74c558af6)) (q (w 0x2d9638b8b6498af 0x30a25e1c7111785 0x191c61f4c298e36 0x2ac63978ab0987f) (w 0x2e525e5c10b1795 0x275c1eb4b9584da 0x1e263c4800898b3 0x223c0c7810011)))) (q (q (q (w 0x1e6402240098f0e 0x1e1e3d580d0808b 0x99a068c7ad01a1 0x1fc413347998fde) (w 0x99e3fa82668f57 0xa323d6c7fb0519 0x1ffc14647ef8ffa 0x1fc640082b4851b)) (q (w 0xc1215ac8030569 0x203c18247f5901a 0x1fee4138376860b 0x12b21bbc82906ed) (w 0x218c25647fd90c2 0x200643384ac8fff 0x12b2401c8690959 0x21b426744ad90d6))) (q (q (w 0x203644485a6899f 0x169a407c88b0b4d 0x229c2ff45a7911a 0x20a645585fe904f) (w 0x17fa430c8a50bfd 0x228c2ff48639152 0x219e46c86e88bff 0x1cfa374c8db0dd1)) (q (w 0x23d439f486991e2 0x1cfe479873e90d7 0x20323c3c9010f0d 0x23ec3d6480d9202) (w 0x1fee47d87fa8f5b 0x203a267c8fb099d 0x23ec433480f91f6 0x11646a804490cf)))))) (q (q (q (q (q (w 0x1f1a3f7c8d50fdd 0x227c2d347c7913e 0x1f0e41f87c28b4f 0x3423d4c83f0f51) (w 0x20fc14640d1907e 0xad641f82b4851b 0x212a1bbc83f06ed 0x23b4465483f91da)) (q (w 0x1e6647687989097 0x17fa3fec8ed0ff9 0x23bc3e945ff91da 0x1e0647787808fa7) (w 0x1ffa3d5c8ef0f55 0x23bc43047ff91de 0x1ec646e87b090c3 0x210a3eac8dd0fa9))) (q (q (w 0x2374427484391ba 0x209e46e8826909f 0x21123ebc8d10fad 0x2344405484591a2) (w 0x214646888509017 0x99a004c8d10011 0x2344400426791a2 0x1e9644987a49003)) (q (w 0x211a3dac8930f69 0x224c3c448479126 0x200e44988028f13 0x1f6a418c8331061) (w 0x20cc3f047db9066 0x20ce50980168fc3 0x5a25bc4b7002d 0x104400b4415882a)))) (q (q (q (w 0x21b64ba80168823 0x5a444ca11002d 0x104c00b4407880e 0x105e20b80168827) (w 0x5a258c4b1002d 0x264400b44bd897a 0x223650380169117 0x5a449c9f7002d)) (q (w 0x277c00b489f93f6 0x229650d80169147 0x5a453c9ff002d 0x282c00b48a9938e) (w 0x232e50180169157 0x5a468c9ad002d 0x24d400b48d5922a 0x5600a84c0802f))) (q (q (w 0x1302007c00f0981 0x79441440138026 0x20a60f288628983 0x21822ffc1e50bfd) (w 0x794413486183ca 0x2a2c57783fa904f 0x7bc30948638796 0x7bc58c831a91b3)) (q (w 0x23760358c4491b7 0x23b61c883931291 0x23be32b86531445 0x23c63358433093d) (w 0x29ec46d48f38a46 0x5450b48db964a 0x23d6535800f0026 0x19ac2918437093d))))) (q (q (q (q (w 0xf2c085833491f7 0x245641283349203 0xe745c681851811 0x616225852b01c6) (w 0x24d634c851f0da1 0x12724bac4190aa9 0x2c2a4c8c5230cee 0x184433e827f0996)) (q (w 0x112c4dc49ad8c1e 0x1ac436949c7935e 0xb1c1f549df8cca 0x27de3a08b710eca) (w 0x1594299844d0f05 0x142426749fb8ac2 0x133e347841d0102 0x27fe2f385e51005))) (q (q (w 0x280e1c983971259 0x281e52f86511455 0x282e213807d15c1 0x1e1e17f814b0f0d) (w 0x2640c88c0f0329 0xe444314099832a 0xbec31a8a8a90c7 0x2e7a508c3cb0c6b)) (q (w 0x1d8c31d869b044a 0x180439186b113be 0x21042144a138cda 0x14bc2968b729437) (w 0x2b4459d831c95df 0x86440d4b19964a 0x1d043b24b3b8426 0xbac171827496e7)))) (q (q (q (w 0x303e37f856c85c7 0x3072622c21710e9 0x77c1204c5b8612 0x73448e4c5d83c2) (w 0x75c4974c5f92c2 0x117c3204c61921e 0x3196181833498c7 0x2dca633c7e911cd)) (q (w 0xf7c4a84c698e4a 0xf7c6344c6b87b2 0x31be10b862e98db 0x29f2638c45d092d) (w 0x16d447a4c7388b2 0x228a63acae709b6 0x31de0078013002a 0x101263cc215066d))) (q (q (w 0x183c4bf4c7b87be 0x20ba63ec1df03ca 0x20be1b483d504ce 0x3f263fc7250ed5) (w 0x10242a240fd8e36 0x1a7c5734c81881a 0xf5a642c3d71907 0x70c63d4c878d3e)) (q (w 0x1ff446186949913 0x1e644024c8b8cfa 0x1a52647c2df191b 0x1e2c4244c9184fe) (w 0x324e20480230852 0x2dca64ac6b116e1 0x1a043074c9787ce 0x1a1c1618b769933)))))))) (q (q (q (q (q (q (q (w 0x3276372862e9937 0x327e15182a10671 0x90a650c2a30665 0x1e32651c1e103be) (w 0x31ea652c68f084a 0x1ac436b41cd839a 0x32a6020862e994f 0x32ae15382a110e9)) (q (w 0x1c54656c3af0651 0x183c45888e6995f 0x2bba658c5fd0e62 0x32042a4854f084a) (w 0x32d6278862a9967 0x1cc2654c03f1951 0x32e63c68cb791c2 0x1d9265dc8eb0e61))) (q (q (w 0x32f63a083e70e4a 0x32fe4f989531386 0xcca660c7831011 0x1a146434cc38786) (w 0xf52662cae7190f 0x1ac436c4cc786e2 0x332e2fe860c9993 0xca2666c1530325)) (q (w 0x1cc2667c71516ee 0x239c39848e391c6 0xd1c4b84cd18fd2 0x32443fc88c899a7) (w 0xa940ca4cd58cfa 0x1ac43b342a58546 0x198c22f863899af 0x19f464c4cd98d62)))) (q (q (q (w 0x336e01984109933 0x223266ec0210485 0x337e00780150026 0x23a2670c6b10ed5) (w 0x1ac431f4ce390ba 0x33441234ce58e4a 0x33a6172827499cf 0x31da675c08302dd)) (q (w 0x1db44f94c7793de 0x2b1c4b44ced8ee6 0x33c637d832899df 0x33ce2aa84d70ba9) (w 0x239a67ac6b716e1 0x33de39888e7917a 0xee638a83b91905 0xd1267cc4db15cd))) (q (q (w 0x542094cfb841e 0x33fe176840499fb 0x70e1ef81c31896 0x340616782d50fed) (w 0x8a635a82290c75 0x540078013114d 0x1c0c31c4d03948a 0x198c22f86b10ae2)) (q (w 0x18e41a18c2a9a0b 0x1ca43588ce51a0a 0x1dc44f8434388be 0xee41f087649857) (w 0x14dc2b84ce58e82 0x341e0b3880c9a0b 0x23d2684c52d0a89 0x1b6a685c5cd0b72))))) (q (q (q (q (w 0xf5c6254d0d89a6 0x344645b82449a1f 0x9ec30786dd0ead 0x23e453d827f04f2) (w 0xb941eb8c429a27 0x108c2414c4385da 0xd0e33183429a2b 0x18ba68bca850acd)) (q (w 0x17f43248c4509da 0x1ac45ea4d19842e 0x1ac46218d1b8cc6 0x3fc22285689a3b) (w 0x198c22f849c9a3f 0x144c28e88f49a43 0x34963a2875e9a47 0x31a45b882c718a1))) (q (q (w 0x1dc45154d278772 0x34ae35a863e9a53 0x297a696c68d0f19 0x1a7c3af4d2f8ee2) (w 0x276a698c27516ee 0x10642414d338ee2 0x336e0098cda9a6b 0x1ac43b086fd0c75)) (q (w 0x1bf431c4d378cc2 0x1ac41d68d398ec2 0x230269bc6611a6e 0x34f61998d3b904a) (w 0x15c269fc3e91895 0x1e143f14c1b9836 0x2d8e5b183fa8f0b 0x16e463b4d41848a)))) (q (q (q (w 0x351657785449a87 0x17f410b8d110c5d 0x34b45734d118c92 0x33a61768ce89a8f) (w 0x3526343868b0ec1 0x33f26a5c3b907ad 0x183267ec45908c2 0x10c424f4d4d898a)) (q (w 0x18e4161822e9a9f 0x1a24301463d8c7a 0x127401584948c07 0x354e07f83389aa3) (w 0x105259ac3831669 0x207413a4d558a7e 0x207617782e7173e 0x1d8a6abc6b71739))) (q (q (w 0x1dc45244d598d72 0xb9c05180c69ab7 0x1ae41f48762818f 0x207640e86d89abb) (w 0x32d26afc71d0e69 0x1a3c3064cb58892 0x32044fc4d61883a 0xba417082749ac7)) (q (w 0x359635886d517d6 0x359e4598b3f0a89 0x962646cc8d05b9 0x86c1994d69846a) (w 0x87419b4d6b8792 0x139c271862a9adb 0x35963328d6489cf 0x18e26b7c8cd0d5d)))))) (q (q (q (q (q (w 0x33626b8c6b10cc6 0xeb431d4cd98e4a 0x35ce38e83ad8c72 0x174a6bac4fb08e1) (w 0x17e22e9c5d90966 0xb1405645d98a22 0x15526bbc19f033a 0x1c9c5e64d798e1a)) (q (w 0x35f659f854c9af7 0x35fe39186b11885 0x15aa6c0c41f0905 0x1b6a6c1c57f023a) (w 0x4842b54d858d32 0x66e051819a9b0f 0x26726c4c06b0829 0x10aa6c5c9930c96))) (q (q (w 0x18c26c6c77d1082 0x300c5394d8f9696 0x36460858bf89807 0x21ea6c9c6971335) (w 0x21fc5d4487b883e 0x180430d4d9594e6 0x196c3008ade9b2f 0x366e29b856c9b33)) (q (w 0x15926cec5030dad 0x18041d64d9f8896 0x2dca1d6c71f0cb6 0x2d2c5f74da18e3a) (w 0x21542424bef94fe 0x369629186da9b47 0x366a6d3c8fd0a95 0x107c2a7412f825e)))) (q (q (q (w 0x36ae29185f89b53 0x167c2a44dad8af6 0x7840f183328b3f 0x36c654188de9b5f) (w 0x15126d9c2fb0639 0x2cac18e4db595a2 0x36e60718db7971a 0x6826ddc6b90ecd)) (q (w 0x263a164c7670592 0x36fe32b8dbd86be 0x1cc26e0c355131d 0x371653f8dc391be) (w 0x1a5c50286510c19 0x371e20784090d1a 0x27f247dc07111f5 0x3726205857f152a))) (q (q (w 0x2a4e206840b1525 0x18e2670c72319c1 0x1c8c6e5c6bd08b6 0x373e32986109b9b) (w 0x2a426e8c7231865 0x28626e9c5370af2 0x1c8c6b24dd58ede 0x28644c78a091b8e)) (q (w 0x25543b786570c96 0x22c44708dc90e62 0x21cc43c8ad114fe 0x17cc4fc89f51902) (w 0x3596507858b0b2a 0x32026e3c6b70ecd 0x101a6e4ca9310fe 0x14546ebc015001e))))) (q (q (q (q (w 0xc726ecca0f09a6 0x16f44fc4bd797ae 0x17e427c81a09bb7 0x30963888c249bbb) (w 0x36fc3984ddf940a 0x3786071831c9b7f 0x102420586570905 0x3796394856c9bc7)) (q (w 0x103c20481ef1b9d 0x117c300863c9b9f 0x29ec65b4de78e52 0x37ae14b82089bd3) (w 0x2b726f6c6bd0c81 0x102c6374add8e52 0x10cc2aa4def881e 0x1d041d9875e9be3))) (q (q (w 0xf0c19a4df38e22 0x37ce3528df29beb 0x24ca48ac915110d 0x2e9445a4df78b8a) (w 0x37ee1ae89aa9bf3 0x103c206873711ad 0x37fe3a08d5c9bfb 0x15aa700c7951169)) (q (w 0x2d62701c7210aee 0x19cc6af4b59838e 0x10340718bd69c0b 0x135c2aa4e078812) (w 0x382e2328a7c9c13 0x9d26f7c64f1bdd 0xd8c4c74e0d9aba 0x7bc32486109c1f)))) (q (q (q (w 0xd8c4d58a05131e 0x357c504835d0e16 0x103c2048d370ce6 0x1aac3154e118e3a) (w 0x385642e84829c27 0x385e38f86610e69 0x15aa70cc6690e69 0x15a270dc56700a6)) (q (w 0x15dc70d446788ce 0x208a70ec7210a6e 0x1c8439a4e1f8f8e 0x173421f4e218e12) (w 0x389621f861e9c47 0x58a713c0510ad9 0x1c7c69b41638b5a 0x38a62cb8a009a6f))) (q (q (w 0x35ca715cad11ac5 0x359c5c74e2d8d62 0x38be2078409081a 0x2814718c6b10759) (w 0x27d41b1898f1c5e 0x38ce2c8859913f2 0x38d63af83250c35 0x320443c88b11c21)) (q (w 0x32066af870d13f2 0xc726f8c7171be1 0x195c3984e11873a 0x38e6231849a9c6f) (w 0x386a693c7251a4d 0xcd271dc6f50dfe 0x378a70fc1911c3e 0x378e32b873119c6))))))) (q (q (q (q (q (q (w 0x2862708c2fb1c21 0x238271ec76f0b7a 0x36fc4fa4e2b9c56 0x36fe2c58e2b0b2a) (w 0x27146df8d6513b9 0x7743b789dc9acb 0x378e0318de29b7f 0x25526ecc0131bb1)) (q (w 0x1cc2549ca930396 0x38f46b14e2b8ca6 0x38f639888e115a2 0x358c2de8dbf1431) (w 0x38fe39888e115a2 0x27f450c8dc91bb5 0x1e44aa8d210ede 0x263c1aa89dd0396))) (q (q (w 0x191432989f51412 0x17dc6b28e3f0ca2 0x2ddc5734955938a 0x1a5c36d86d1057a) (w 0x38f43218719141e 0x37542fb8955140a 0xaf40ee89dc857b 0x25560098dd6857b)) (q (w 0x27d44898de31b81 0x35942fc85230a4e 0x1a5c6924913857a 0x14545078dd89a4b) (w 0x37262d88dd49b83 0x17e26eac4d31b81 0x37246ea82bd1aca 0x1b4215ec91313ba)))) (q (q (q (w 0x37542fc49138d62 0x255650789549b93 0x119a6ebc2b90dad 0x47c2b74467823e) (w 0x376606b81468adf 0x187a29dc53b1be1 0x2d243984ddb8c02 0x377e3288dde9693)) (q (w 0x34844fe8a930bf1 0x19144c78a0900f2 0x30942918a051b9e 0x21e44588ddf13ea) (w 0x27e4204840d0a96 0x34860718df69527 0x23843988dfd1525 0x152c4398ad114fe))) (q (q (w 0xbec204840d1a42 0x359415e89f91356 0x10345eb4a93938a 0xe0c6908dcf8812) (w 0x26ac4e282fb1526 0x3722549c9f9057a 0x38c49981dd0b66 0x21cc3a888d69a43)) (q (w 0x2774690854b1b9e 0x10345498a190ede 0xbec6b2840f0812 0x27e415e89ab138a) (w 0x28646df85f8857b 0x35942de85af1baa 0x13dc3b342bd857a 0x13e40618d769527))))) (q (q (q (q (w 0x11e0ce8147008e 0x24cc061c39d1c0d 0x1ca422f863e9a43 0x35de0ee85f89acb) (w 0xd744d582fb0185 0x27e4061ca191266 0x36fe2dd85c10b86 0x19844fa8def1411)) (q (w 0x36fc4e24dc98ce6 0x34826dfc2bd142a 0xbec35989550b66 0x26ac4fc8a19173a) (w 0x1c3c38687090e16 0x283c38f86610e6a 0x34863868d5e8e1f 0x34841c88e0713f1))) (q (q (w 0xd840ea89dd1266 0x26ac17d82bd142a 0x2d345c74d21938a 0x27d4502898f1bde) (w 0x348433986690cea 0x10242fc835d1356 0x36fc3878a09081e 0x1c3e4e282bd142a)) (q (w 0x30a690c53d1c35 0x27142d789f90b66 0x37043a682bd142a 0x16c46e040c38e1e) (w 0x147c0618a190e1e 0xaf450a8e290e1e 0xe4c18d40c38bd6 0x1c3e29f8adc857b)))) (q (q (q (w 0x2b7633985991901 0x37ea640c7411849 0x372445c8a7b171e 0x103c56e89f5138a) (w 0x19a45028675131e 0x38bc5024dbf8812 0x2f8439a89f90e16 0xd8c4c7835d1356)) (q (w 0x1c7456e89f51b7e 0x37bc7198a089b7f 0x36fc56e89f51696 0x21cc6b149f5938a) (w 0x16441ae89ab13ea 0x32a4face0f1b7e 0x3092045c5210116 0x371a504c7410776))) (q (q (w 0x16d434f895507ae 0x1c4c5078ae70b8e 0x358e28986d895bb 0x36fe36d84f70da5) (w 0x25ce50689731919 0x1b4a506c1e70c39 0x8dc33c4c8d8d76 0x372623885669b83)) (q (w 0xb941ee8a930dad 0x1adc507875d11ca 0x16d42e3895515ba 0x1dcc3b689dd1432) (w 0x27d450a80c31402 0x28147158dbc95bb 0x151456888e1184a 0x10242068add13f2)))))) (q (q (q (q (q (w 0x28643a0877313ba 0x28540618a010eda 0xbec7034a0593ea 0xed41d789331356) (w 0x277450c8a050706 0x28044e287730eda 0x27e44fa8a150186 0x14f42b540c395ba)) (q (w 0x271638186189267 0x30c3b9834d13b9 0x14ee076853a93eb 0x2b52502c69b0c39) (w 0x1cb41a24add8e22 0x373e15686ae9b7b 0x325a6eac72d17d1 0x33d44aa4c978e4e))) (q (q (w 0x286439385c10b62 0x28541a689dd0ede 0x27d450080c306a6 0x25560618353142a) (w 0x27d639383e70689 0x355e25785151aad 0x1a5c6128c490da5 0x377e54383369893)) (q (w 0x4c0078015113d 0xf8c62d4de3946e 0x15ac2358d5498b7 0x206a6aac7290ad2) (w 0x35ac19b83c5019a 0x154c2214def8666 0x1c8c31c4df78062 0x112c11d84829bf7)))) (q (q (q (w 0x1c8c31f4dfd987e 0x2aea703c6b10c7f 0x135c21f4abb8b12 0x1864707c61b0066) (w 0x38be01982089c53 0x18ac31782ad043d 0x374072878a843f 0x38f61bf81609c67)) (q (w 0x38fe288851b0025 0xcd26bdc3e11af5 0x1c945fa4e41950e 0x390e71e819c97eb) (w 0x3916090857f0ad1 0x1f540868c7903ed 0x391e3fb87f30f12 0x29fc19b80430ac5))) (q (q (w 0x43447588df104a 0x392e27184549c93 0xaf60ef81e30579 0x39364118b8514f1) (w 0x25f2727ca8b0216 0x19cc4bb4e518ee2 0x784225862e9ca7 0x4842b64e5583ca)) (q (w 0x39663b789709caf 0x7940ef841f0c21 0x39763b789849cb7 0x31f272fc77312e1) (w 0x163c07e4c7d8d1a 0x149c0ed80c881fb 0x398e5a485489cc3 0x261c672c72719c9))))) (q (q (q (q (w 0xd2c4c289830ede 0x1ca431e434b99a6 0x26046f3897e8c7b 0x195c326865312ee) (w 0x31a2669c64312d6 0x370a6f3cdaf0786 0x39547294dc39506 0x36c419b4e538c86)) (q (w 0x36c60f181e10e62 0x3c009801510d9 0x76c29385f89ccb 0x317416d89091ccf) (w 0x349413a490999a2 0x1b4419282050d6a 0x148c30086970c36 0x194c4bb898112fe))) (q (q (w 0x242432186570c9a 0xd5c4c2896b12e2 0x1c544c1835d06b6 0x39a667089809213) (w 0x36bc39b8e550786 0x237c41288671696 0x195c39888eb11c2 0x7940f1835b12d6)) (q (w 0xd2c4b7859512ee 0x25e42bf897b0a56 0x24242cb89850b16 0x24265d085608697) (w 0x2f325d0c2051785 0x397a735c6b10e46 0x26141a5897d06ae 0xf0c6d7434b86ba)))) (q (q (q (w 0x39b635587669cbf 0x260226cc4d9087d 0x219a729c6611ca6 0x39be0f281e30a56) (w 0x2602738c77112e1 0x18ce35586b10c66 0xd2c4c3835d1cb9 0xd2c1ab89708697)) (q (w 0x34ae1128d2a8697 0x1cc2739c0ff0ae1 0xe744944e758c9a 0x78c06b80f30642) (w 0x39de1a5896d03be 0x1844307868f0851 0x39e60f281df0006 0x39ee32983611309))) (q (q (w 0x39ec73ec35f12d5 0x3a43d988451cf2 0xe4c1ce8971063e 0x77c003800303c6) (w 0x2c9453d834b12da 0x163c6f8897f0636 0x25b40ef81e312ee 0x25e45928e770696)) (q (w 0x317403182de908b 0x1cc447587ed1946 0xd7c4c2896b0cae 0x25c4130825d06c2) (w 0xe7407487b31016 0x211415e831f0636 0x2c940ef80070006 0xd2c4b688670a52))))))))) (q (q (q (q (q (q (q (q (w 0x358a001c1e303ca 0x1d4418d40078d6e 0x25b40ef81e304bb 0xe59280030696) (w 0x1c346af86c90ecd 0x25f44c2858b16a6 0x357a130c7710ede 0x9844b847b39ca6)) (q (w 0x252c6d783c312f2 0x207c4b783370216 0x9860f181e10006 0x51a405c52316a5) (w 0x1a6c10480f70052 0x1c5c2198b650c32 0x26044bf858f0c02 0x195c326865312ee))) (q (q (w 0x25ac4c287310c86 0x9841af83610392 0xcdc08580ff1296 0xd2c0f181e112de) (w 0xc470881f12f2 0xd3472c89848007 0x25ba001c00306a6 0x89c2374261866e)) (q (w 0x1b646fd863b0a2a 0x25c439186b11afe 0x25ac4bf86010ede 0x192c32b86511302) (w 0x190c2ab898312ee 0x39c2113c76d12fa 0x2c5c6af484586c2 0x165c5bf83c30e3a)))) (q (q (q (w 0x25b40f0884512fa 0x2d3472d48458696 0x25dc4bf8981187e 0x78433986690cc2) (w 0xc4228b178c86 0x2d362ca880a908b 0x42c4a5876d12fa 0x7844228985066e)) (q (w 0x39547344d6383c6 0x237c7378b4b0e6e 0x25dc113873111c2 0x26146d783c31ac6) (w 0x39ba113c003108a 0x89c40f8b2504ba 0xd2c4b681df03c6 0xd344b840038006))) (q (q (w 0xc4b7876f044f 0x9741a9898484bb 0x1cd2001c00312de 0x2cfc2a4425d8b26) (w 0x180445748459032 0x25fc4c087110d2e 0x22be32186530c9a 0xd342028e5f12dd)) (q (w 0x38c4b8892903a6 0xc7c166838307ea 0x1fb43ca8c5d0636 0x77c457873111d6) (w 0x78c5418003130e 0x358e295834b12da 0x25c44b783f116fd 0x25b40f0835f06a2))))) (q (q (q (q (w 0x17144944e538696 0x397e2a48e5981c6 0xd7c4b8877312fa 0xc4c38d6312d6) (w 0x358e295834b12da 0x397e1a58e5f12d9 0x25aa6b1cd631309 0x25f2457c35f115e)) (q (w 0x25c272fc7731cbe 0x237c3988e5f115e 0x14ac00189871ac6 0x30944bf48af930a) (w 0x394c4b54d638ca6 0xc6c39883831ac6 0xd2c4b681df03c6 0x235c47087371ac7))) (q (q (w 0x21cc56888250f2a 0x78c4c288af10fa 0x14ac001898703ca 0x25dc72d897e915f) (w 0x31741f7831a9ca7 0x20943f687951b5e 0x78c3278e551182 0x39561a5896d03be)) (q (w 0x77c0f18e59063d 0x396a72cc34b12da 0x25fc40f865514f6 0x1ac41e183ad1b5e) (w 0x25dc72a89811cd6 0x25ac58b8d5f0b32 0x1c241b0836312e2 0xeb60018987115e)))) (q (q (q (w 0x22bc1d6835312dd 0xe442e58928875b 0x25e438e8be0915f 0x1e544604b17875a) (w 0x51c0e489709cab 0x1641f780d71296 0xc7c18d80ff0216 0x36bc19b8ca318ba)) (q (w 0x78441287ed0f2a 0xd2c4b681df03c6 0x2c5c1a9896f0c86 0x25e42c8836312d6) (w 0x1c4c3d94b17875a 0x25e42c88003130e 0x1ece58b88c1075a 0x261258bc36112e1))) (q (q (w 0x32da72fc7b319a2 0x39a618d8cb7964a 0x78c0e484050706 0x25b43d9898503be) (w 0x25c2737c3c30696 0x39be1668e6f07e6 0x39c63d98cb71309 0xc6c1af88af12e1)) (q (w 0x39bc62e896b1ce2 0xeb44bc81df1cbe 0xd2c4b68003130e 0xcdc085894b1b5e) (w 0x25f272fc1e303c2 0x261c3b98e6f8b7a 0x26141d689790006 0x1ae44724e718f66)))))) (q (q (q (q (q (w 0x1d046248c251cef 0x397c3218c499306 0xc4c38e7112e2 0xb3473d8c5c9cbf) (w 0xe0c1af840512d6 0x78c3f687950636 0x7241a5896d03be 0x39ee73589809cf3)) (q (w 0x39e447587310c8a 0x39c44b88e5f12fe 0x1ecc4c28003130e 0x42c4a58daf0786) (w 0x252e0f181e1066e 0x39ea72fc079028d 0x25fc34f864507ae 0x25c43218c4915ce))) (q (q (w 0x16f44be87730e62 0x2c9446f831b0706 0x78c4a5881f1506 0x25e438981df1306) (w 0x26140018987075a 0x252e1a5896d0f66 0x25bc113c773044d 0x39bc3d989851296)) (q (w 0xeb44bc8003130e 0x1bbc3998e2c8007 0x1ece3308e2c875b 0xcfc1e1833912dd) (w 0x15f4547876501fe 0xc4bd872103c2 0x2a0c72886f10dda 0xd2c4b682bd1022)))) (q (q (q (w 0x396a19fc709130e 0x16144bd494b8caa 0x19cc7294e2d8006 0x38b439a86430cd2) (w 0x25ec39088171162 0x3172716c33f0006 0x20943f68b7f07de 0x25fc4bb894b116a)) (q (w 0x190c334867312de 0xc6c2c2873506a6 0x77c0f181e11c5a 0xcfc001897b0e42) (w 0xd2c4b6836312d6 0x184423d862e867f 0x2d2c3f488b10486 0x77c0f08811102e))) (q (q (w 0x22bc4c343ef83ca 0x26041f782bd0636 0x19cc330897f12ee 0x78c5cc86430cd2) (w 0x25e41a5896d03be 0xaf6001897b067e 0xaf44b586751731 0xc4bd833f12f2)) (q (w 0x35c4ba42bd962e 0x1dcc2e2897c867f 0x38c49482bd130a 0x25e40ef81e3063e) (w 0xfbe1a5896d0e26 0x334c6518c671c55 0xd3402c804b12d6 0x25ec2b6814706be))))) (q (q (q (q (w 0x22be15e89850006 0x25bc6d8835f19a5 0x22bc07f8121023e 0xaf44c2800312f6) (w 0x24a41f7897103a6 0x78c18f80d701c6 0x1bac1a5896d03be 0x25e4388897f0de2)) (q (w 0x260c73243ef8e26 0x26143288e5a915f 0x1cc44c2494b857a 0x33644c04975857a) (w 0xc4bd89750c8a 0x9824bac2bd130a 0x25da130c0ff0242 0x22c4470894b12ea))) (q (q (w 0x1bbc1f78817164a 0x1c4c4bc871112fe 0x10dc038849a92eb 0x1c3e08b870e962f) (w 0x1c3c436811f0ad1 0xc4bd845f162e 0x78c0f0826090db 0x25e2130c00312f6)) (q (w 0x25da58bc5bd1cb2 0x194c32b897f10da 0x39aa436c2bd130a 0x90c02c81470802) (w 0x77c0f088210fd2 0x319e1e18e6a8803 0x2b32200c4011b5e 0x21b420080d718ce)))) (q (q (q (w 0xd2c4b681df03c2 0x100673e834d12de 0x21b60018c6912f5 0x31f43694acd8786) (w 0x18b416686ab1892 0x29ec3f488bd18ba 0x2b345bf881f1042 0x26041af896b0c9a)) (q (w 0x7841a6896f0802 0x25b415e898503ca 0x1dcc4be44018696 0x2dfc40f8b25162e) (w 0x25b415e898503c2 0x2d2c319496b8696 0x15a440884450ec2 0x89c4be8741162e))) (q (q (w 0x7844b5896f0e5a 0x2614001897b03ca 0x2b342008971057a 0x25c4642886c844f) (w 0xaf44c289830ee6 0x100458b897c8803 0x207c592831b0706 0x78c4ba822704c2)) (q (w 0x89e1a5896d03be 0x20943ca88e11ac5 0x25fc4a588b514f6 0x1dcc4b88c490e82) (w 0x15fc4be82bd130a 0x160c4bb857912f2 0x89e001897b044e 0x2612200c033087d))))))) (q (q (q (q (q (q (w 0x1d7a319c2bd0ee6 0xe0c37f8c2518fa 0x98418d83ef0ad6 0x2384412879514f6) (w 0x25ec0ef81e311d6 0x190c1a5896d0006 0xaf44c28731044e 0x1c94130c2270c86)) (q (w 0x25ea1f7c00312f6 0x1012436c0030e4a 0x1c4469281d319d2 0x38c1c1897f1252) (w 0xc7c18d894b0786 0x20943ca8a7b1b5e 0x1cc44b888eb11c2 0x77c4c181e30c66))) (q (q (w 0xd2c4b682bd130a 0x25e44be82270c86 0xfbc2c189770af2 0x2602319c00312f6) (w 0x309432c86ff1836 0xc6c4a5838312fe 0x237c3ca8a7b1696 0x48439888eb11c2)) (q (w 0x78c0f0863312de 0xaf44c281e503be 0x89c321834b12da 0x25e42c1897710da) (w 0xfbc001897b0af2 0x25ec2bf826083c3 0x22ba0f2c1e10006 0x15fc60685c10b62)))) (q (q (q (w 0x89e001897b03c2 0x379c4b7872d03c9 0xc4bd88111506 0x25c449483910636) (w 0x78411381dd03aa 0xd2c4b681df03c6 0xaf472e41df930e 0x1ac423841e183be)) (q (w 0x1d1c5fa8d210ec2 0x17e4606851f115e 0x25f40ee857f1b5a 0x77c15e89850eda) (w 0x25ec39281e112e2 0x1e5c40840038006 0x786207882883bf 0x13020f1c40f104d))) (q (q (w 0x103c2ff41e5881e 0x9862078860844f 0x2b9a15ec4d71bed 0x14dc701434b8e12) (w 0x103e2c7853a87df 0x23ca260c5830e1d 0x165446e453b8b0e 0x18ce32288768bff)) (q (w 0x34920e6c2f50399 0x1cb4097470f8e22 0x209e2ca88fa825f 0x1e1a414c6651a55) (w 0x6a4431478781b2 0x218e3228cb090c3 0x355a2b7c5830add 0x1c4c63a486d8976))))) (q (q (q (q (w 0x22be3918d1c90ef 0x34c246ec0e11415 0x192462248f38e2a 0x22be25a88ae91f7) (w 0x295a494c7091a8d 0x35124a5c64d0ca6 0x120c283850500be 0x25ae00180e508fe)) (q (w 0x336a4b6c5fd1705 0x30846c5496f802a 0x19146f4896c92e3 0x25de5688ba892eb) (w 0x19444bcc73111c2 0x1bac35e876092f7 0x2c64470497d8dda 0x334654881a92ff))) (q (q (w 0xc7c18d82a306d2 0x1e545bf83370482 0x85c17d88250fda 0x9ec18d481b8006) (w 0x1fb43ca881b0482 0x90240dc21705f6 0x192465582b10f0a 0x1e223c2c8fb042e)) (q (w 0xcdc0118ca9019a 0x29ec541831f0c22 0xbec3f287e3164a 0x7bc2fe832b0186) (w 0x260600182170c92 0x1e5440d801b063d 0x206e19580c305f6 0x10a439c852f0dd1)))) (q (q (q (w 0x11ec2658c910f12 0x184430789ad003e 0x90401d881b116a 0x211c46189810486) (w 0xcac06187f70f32 0x85c324862f1a32 0x7bc17d87850bfa 0x260600188fb0cfe)) (q (w 0x14d639e85350dd1 0x1cec2148aef0dd1 0x132c4328c8b1086 0x14b450d44298006) (w 0x1cf429a86e90efa 0x132c13f89810852 0x22d4308860f08f6 0x346419580c31036))) (q (q (w 0xec12088fb0cfe 0x85c324862f0486 0xc7a214c0030bfa 0xc6c6453583ea) (w 0x152459583229087 0x26163af83831307 0x24c24c3cdff18a1 0x2ffc61f49ad8b8a)) (q (w 0x22c46fe86109417 0x21cc43c8b4b10b6 0x286e2fe852b1752 0x377a566c5b518ed) (w 0x184258bca8314fe 0x330258cc31f1c02 0x25ce00182dd12e6 0x2e0e1b4836b0665)))))) (q (q (q (q (q (w 0xa8c5bacb750c59 0x185c2204bff854e 0x18aa220ce090066 0x23ec4cc46178896) (w 0x185a60dc9cf149a 0x296c66f46178bfa 0x1d043938706988b 0x16c42e08c449893)) (q (w 0x15fc7334c5d99ea 0x31d61a489da98cf 0x223c2f44c7d9382 0x158a651c7ff190b) (w 0x34ec19b4cb18896 0x14f42b84cc1987e 0x210c2a24cd38e4a 0x414181833699b7))) (q (q (w 0x1df43d780e699bf 0x13942424d1d8006 0x7e2692c4471726 0x2c5c46f4d2b84f2) (w 0x35166e28a789a63 0x309e342876d184d 0x4c007801511a9 0x43468e48d59242)) (q (w 0x1c942b84921820a 0x12402585689a8f 0x12e08583388093 0x30426abc85308a9) (w 0xc5f94c118006 0x30de0018c3697e7 0x1df259dc0031675 0xc004477d8006)))) (q (q (q (w 0x1e0600187808013 0x1e2a577c00315dd 0xc3c1478b8006 0x1e2600187888f07) (w 0x2623fbc0030fed 0xc3fc40998006 0x1fce00187f28ff3 0x1eaa3ccc0030f31)) (q (w 0xc13347ab8006 0x27ee00189fa84cf 0x2c2a659c0031965 0xc6804b0b8006) (w 0x323e0018c8e9a03 0x3352649c0031925 0xc4174cd58006 0x358e0018dee905f))) (q (q (w 0x391a6c5c0031c65 0x15e452340038006 0x16145164d8d8b22 0x3ac0778a169b5f) (w 0x36c61a889da81d7 0x233a6e2c7890fed 0x2740c94ddf8f06 0x1cbc6c68dae9bcf)) (q (w 0x28fc0f789969b5f 0x28ac28589249bd3 0x37de6c584ac9bdf 0x25b430784cb0d29) (w 0x33326fec1ef0bfa 0x1e0c3fb87bb0566 0x1df43cd4ccd8f12 0x7dc3c487d89c07))))) (q (q (q (q (w 0x382638e8b7083ef 0x5400780131195 0x1e2c2564e2d94a2 0x391e1e28d009c67) (w 0x18b20ebc1d70809 0x39465a583370dca 0x23ac46f8e53904a 0x396e47388fa9cb3)) (q (w 0x14fc39681270ad5 0x1d7c3a185d0824f 0x39960f7831e9cbb 0x39dc5e64e6f85f6) (w 0x3006600860c9ce3 0x39de08f8049028d 0x7da6eac1211ba9 0x7de18d831d0042))) (q (q (w 0x1b417180870189 0x11346c581e49cf3 0x1e045764e7b8896 0x9a413783be95db) (w 0x39f60668d1c84df 0x39fe2ef85db10c9 0x38ca6f0c3911bc1 0x38406d8e818836)) (q (w 0x111c2958a8d0a8a 0x83c60a4e83889a 0x3a1e3728b8e9d0b 0x398a744c2f11341) (w 0x2b4457c4e8b8a56 0x2be647588e10f2a 0x1a1434385230da1 0x1a2c388875e9d1b)))) (q (q (q (w 0x100430d4e8f8d0a 0x1a2434284b50c32 0x3a4610786408803 0x1a1434587130ebd) (w 0x3a566e18a8a9d27 0x91a74bc6590c75 0x370c1994e9983de 0x219442784549d37)) (q (w 0x38ac5d288ea9d3b 0x1a2c38a875e974b 0x42c19d4e9f8d0a 0xbec10b8e9a9d43) (w 0x29ba751c64d1d37 0x85c5bf4e939d26 0x3a263268e889d4b 0x3a3c62281ef15f1))) (q (q (w 0x3a9e25f84bb096a 0x2b7c30d83591c5d 0x1a14136870b0cd2 0x79c5fd43598d12) (w 0x1fb442e8247090e 0x1a1471b88eb11d2 0x29ac031850b0d12 0x173a5fdc433144e)) (q (w 0x12fc25a84011d1a 0xd344eb4e8f9d1e 0x23ac3f68245042e 0x19ac51380630e62) (w 0x12ec46a89a11d1e 0x339a747c4b5097e 0x19ac0f38a2700c6 0x1a1416686190c42)))))))) (q (q (q (q (q (q (q (w 0x12ec17a88d50d12 0x339e53584b5097e 0x15cc0978bf71065 0x111422589d71a06) (w 0x21741228483042e 0x1cc447588e90fda 0x18c25f84bb096a 0x10cc21e8a51144e)) (q (w 0x3a3c673841917f6 0x23544d082cd0806 0x12d425f84bb05ea 0x4be1ac8a6b1d12) (w 0xd66343868b0ec5 0xd6225ac4190a9d 0x4be1ff812f0dd6 0x1c8470e85371b91))) (q (q (w 0x4be0978a5a86b3 0x1d8a25dc6870ecd 0xd5c4de44bf8e3a 0x85c1668ba503de) (w 0x19243b1872713ae 0xffc25f8a6b1342 0x4be097868b0d0e 0x183a25fc2170489)) (q (w 0x107c50d48339bf2 0x29bc1d08e9e97ef 0x112c23f4bfb84e2 0x4be178812e99cf) (w 0xbec12388130635 0x1c8c3b14df983de 0x355e3c58d569c3b 0xffc343868b1c39)))) (q (q (q (w 0x1862097c12f14c6 0x15821ffc61b1c5e 0x149c3684e2f820a 0x27ba744c6850d0e) (w 0x14ac5d44e8f8ee6 0x3aa63b78a6e9d3f 0x1a1c34587230ec1 0x3ab63b98a6a9d57)) (q (w 0xce2757c3170a9d 0x183a758c6330aba 0x1d82759c2810512 0x3ad6343868b0e4a) (w 0x2dc452d86eb0801 0x23a442e847f083e 0x1cc451b8a270d0e 0x3ad4522844b0b7a))) (q (q (w 0x1b4451385030c96 0x1dcc5378a511d1a 0x27bc34286870ede 0x3a367558a63025e) (w 0x3ade746836314d5 0x3ae617e82ff1675 0x300a75dc41f12d9 0x380c0324c038896)) (q (w 0x114c0868c169c07 0x296c5fb8a44982f 0x1c246af84010b0a 0x2f8451b877114de) (w 0x193c38e812f13de 0x14947558a63144e 0x29447468a6b0da2 0x3adc4d082f71d12))))) (q (q (q (q (w 0x1a14138868704da 0x1c743b04401825e 0x3a26343868b17ef 0x3a3609789ef1d5a) (w 0x1d9a756c66d0801 0x3af63438eb78786 0x2d2c64ecc9d0665 0x23ac46f8ebf904a)) (q (w 0x298c4eb82170e62 0x1d82760cebd1d56 0x1a1c3458ec10e4e 0x298c75a8a450896) (w 0x26843358a271d56 0x3ab620086431d5a 0x4bc4f785bd1d51 0x152407f8dd89d83))) (q (q (w 0x399a6ecc52b14f2 0x9b417b86790b2a 0x1cbc0978eab04e2 0x19dc74f8a26825f) (w 0x23845688ec1146e 0x1004321812f0e62 0x3a345288eb5148a 0x29aa097cead14b6)) (q (w 0x1a1c345812f17ee 0x9b608e8568825f 0x389a200cb3b0481 0x2d2c6014bf780aa) (w 0x1fe44694c0394fe 0x3a360f3831a9c4f 0x1b4a74fc64f1435 0x3aae09786850d0e)))) (q (q (q (w 0x3ab640c8b3f1519 0x14ac2a24ec1863a 0x18345dd847e9d87 0x35e407985d48c1b) (w 0x3b16565831a9777 0x11c2763c1ef0635 0x7bc7624ec9809e 0x152a765c2fb1d8b)) (q (w 0x1c9c5e34ecd883e 0x18825e3c6870d16 0xbf418d4ecf83ce 0x3b4e20f8d089da3) (w 0x18ba76ac7991185 0x1e246804ed79676 0x7ac16a82469db3 0x7c421386109db7))) (q (q (w 0x86422986329dbb 0x3b8641e83fa9dbf 0x3b8e3f982150f05 0x3b96343868b18fd) (w 0x1e2a6a4c7271a91 0x1cac3204ee78086 0x3bae3c788e09dd3 0x3bb67448e8b14d5)) (q (w 0x3102777c6f10ad5 0x310609786850d0e 0x298c22582171939 0x1a2c75e87610e46) (w 0x2d2c47588250d0e 0x3a24535873111be 0xd6c4d04c9d93ae 0x2d4c2918a27193a)))))) (q (q (q (q (q (w 0x9c425d834907d6 0xd5c5288c4104e6 0x9ce2e2894484e3 0xf0c1ef8a8b12c9) (w 0x251603c89908977 0x28dc77680e304e5 0x29444f78ea90b7a 0x3a245358271137a)) (q (w 0x1a1c25d876684e7 0x370c5e389d70977 0x26f41398e8914d6 0x3ad4522427184e2) (w 0x190c755427184e2 0x18b2138c27104e7 0x1dc06449658dba 0x42c54389008193))) (q (q (w 0x3a3c13849ef8bc2 0x2fea528ce8914d6 0x26f45288bc78eda 0x2fee1388e8914d6) (w 0x12ea620c10d0f05 0x2fec39888eb104a 0x35244eb8e8914d6 0x2fee375875e8977)) (q (w 0x305a25dc4bb14a1 0xac43164c9d843a 0xbe467d4e8f8552 0x1e543f6831b0482) (w 0x3a245e38a6a99f7 0xf0c7724bc784e2 0x2942754c4bb148a 0x196452d4bc7978e)))) (q (q (q (w 0x3a9418d8a6303de 0x32ec17d88250f2a 0x1a1c1a689d70da6 0x3aa4528812f0d0a) (w 0x3a245358bc7137a 0x4be528835f1342 0x85c531872918c5 0x1a163448687041e)) (q (w 0x1e0c631c8c50d29 0x107c222896a9977 0x1a145318a270c82 0x2dfc7528a5b041e) (w 0xf0c37587111d4e 0x1db47728c2714de 0x23a44128ad110ba 0x275c39888eb11c2))) (q (q (w 0x19ec343868b1a92 0x29141388a0f0d12 0x26f409783830976 0x12ee7448a6b178e) (w 0x7bc2fe881b0485 0x28dc3b68e928cf7 0x9c47448a6b0976 0xd7c4d0812f0706)) (q (w 0x107c567412f94a2 0x67225dcba904e3 0x83c5bf4685809e 0x3943c146878786) (w 0x4be139812e8d13 0x115401d80430489 0x157c0208e7c84e7 0x237c53f852b1a8a))))) (q (q (q (q (w 0x158a345c9550e62 0x10ac684481b89d6 0x8ca4b5c849095a 0xf9c0d0804d0582) (w 0x20320e2c1c513ea 0x10942a249a186e6 0x9943fa88d6937b 0x13b435742658d06)) (q (w 0x218c11c88750c66 0x32ac46488d31922 0x326411d887493af 0x2b445464a0f8cfe) (w 0x1ac43918b70944f 0x29163958c94946f 0x294635883e70ecd 0x1152132c68104c9))) (q (q (w 0x296e42984ad1da6 0x23ec66f867f1c65 0x26841824a63842e 0x1ce446b89a18dc2) (w 0x270c64b895294d7 0x91c150822294df 0x170c63b4acf8486 0x17144e74bc78b66)) (q (w 0x170c0074c27925e 0x4a43b388a30d6e 0x254c0e283e70246 0x16744e189e71262) (w 0x10c1214123825e 0x35261ef8e6a838b 0xc160fc825f0609 0x3a264e88a09125d)))) (q (q (q (w 0x7e4122825b0445 0x27ca749cacf1a56 0x3a9e4f389310b8a 0x3a4a754c73f11ad) (w 0x1e043c487dd0fb2 0x12fc69582429d57 0x1e246ab87d9042e 0x3af60978ce49d6b)) (q (w 0x912772c5c514d9 0xf52776c2431a56 0x11ec4214ef18562 0x1e046424ef3803e) (w 0x1db44d24ef589d6 0x355c50784ac9def 0x237c5a588e114f6 0x325c4e04a0f8816))) (q (q (w 0xc8a77cc9a7129e 0x234277dc1ef0722 0xec46254efd802a 0x4c77e41c38386) (w 0x1db44e04eff801e 0xe3c0f983229e03 0x3c161a489c29e07 0x3bf671f800f1df9)) (q (w 0x3c1e4e48c9712b1 0x1252784c349139d 0x1654785c6630a46 0x3c3e5d989d31e1b) (w 0x22a2788c06b1149 0x1f847494f13869a 0x3c5611381e50fa2 0x210a78bcf051351))))))) (q (q (q (q (q (q (w 0x3bcc225821716f2 0x10842238e3296f3 0x2d662ca8b589e33 0x337278dc35713d9) (w 0x1714497401b8036 0x1a0c34088d699bb 0x3c7e3318e069e3b 0x2b8c6ec4f219442)) (q (w 0x2b442a2805908f6 0x237c53f855f11c2 0xb443f94dd98a56 0x3c8e13f824685a3) (w 0x3c96011841f1d55 0x1874300866b138d 0x19ac24a4f278c42 0x2752794c5950a46))) (q (q (w 0x16545d94f2b869a 0x3cb60ee8147069a 0x3cbe23d844b159d 0x91c798c0bf1c05) (w 0x255413d82871e67 0x3cd61a689ce850f 0x15a79bc34d13b5 0x11ec2a240578142)) (q (w 0x1ac43008dfa8143 0x325c4b04f398cb2 0x3ca45154f3b93a2 0x112c40181e09e7b) (w 0x200c7544f3f888e 0xfea754c4471e7e 0x9141e68e03035a 0x1e243c18d010fe6)))) (q (q (q (w 0x3d064aa8b3b12aa 0xd12618cc3114cd 0xed44e14f438e4e 0x4bc6bd4f45925e) (w 0xf8609783e09af7 0xd344f44f479e86 0xb5c1684f4993a2 0x27541a689ec85a3)) (q (w 0x299c3938c2e9e97 0x30be3b789db14be 0x3d3652585c5127d 0x18843008b811281) (w 0x4bc3888697184a 0x30bc20c8f4d1e9f 0x1fcc122829f041e 0x235c39b873d1a02))) (q (q (w 0x11ec73d841b10ca 0x38c29584470896 0x1cc447587ed11be 0xc540f481e7088a) (w 0x28842e28936985f 0x1a5c335861c9ea3 0x79c7a68f511ea7 0x295479e8a5e9eab)) (q (w 0x11140718c2f1eaa 0x39406e87890f06 0x151420c89550082 0x14ac39888e115a2) (w 0x1eb47a04c2f8ede 0x1e2417e83131a02 0xe142004f3d92aa 0x3cf418d83f5071e))))) (q (q (q (q (w 0x128426584cd1aae 0x20f46178f2f1086 0x2bb447587950fda 0x39402087810fba) (w 0x2b442a2895501ba 0x1006295873111c2 0x10045278ee51285 0x203a200c76f01c6)) (q (w 0x11441fd8a0f0306 0x96c7018223035a 0x340434a82470482 0x1b9417e83130c1e) (w 0x23ac3f6883d0dc2 0x1f74464878915da 0x32644aa80410f02 0x203e4708a7b03de))) (q (q (w 0x380c72582ab017d 0x9046fe80850fe6 0xfdc1c78385048e 0x3264407831b07ea) (w 0x10040f7841f084a 0x1e543f680e30ede 0x214c53d88eb0f52 0x1e0c3cf8d8b1192)) (q (w 0x255407280dd0082 0x237c53f855f0a8a 0x1cc44708ad11a8a 0x1ce43bc43f78a56) (w 0x39ec20d886511ae 0x100618a852b088e 0x203e5258f2d13d1 0x283e4e4834d13c1)))) (q (q (q (w 0x11146ec8f291e69 0x106446f8a7f0abe 0x14ac4708ad10a8a 0x69402c880f141e) (w 0xac41538ccd048a 0x1b743f98b3b0c5a 0x3fc3bc87570e76 0x23e447587c90fda)) (q (w 0x3d2c3c18aed1696 0x12846ab84cb0946 0x238456885451086 0x157c4aa8d450082) (w 0x14ac39888df14fe 0x203e4d689e6854f 0x7a418b8401054d 0x39406e878301ae))) (q (q (w 0x25540208d8b120e 0x237c53f855f0a8a 0x1cc44708ad11a8a 0x38c1fb8f4b0a56) (w 0xa9c1c58b3a935b 0x210c2508d571e96 0x1044708ad10a8a 0x29fc2af89551a8a)) (q (w 0x1de4295873111be 0x283c1cd828c941f 0x210c26684cb0482 0x1fb43c087dd1e5e) (w 0x29fc2af804111d6 0x15144aa8d4511be 0x14ac39888e115a2 0xb44701428d8ef2)))))) (q (q (q (q (q (w 0xa9c507838b0486 0x1f747978f4b0f06 0x2b442a289550f02 0x157c6a2804111c2) (w 0x1fb429588df14fe 0xa343bc873111d6 0xf4c0de8de6854f 0x97c12d82d702a6)) (q (w 0x2bb43e4828d054e 0x1f3c3dd87a3105a 0x210c25184a10f06 0x1fb43c087dd1e5e) (w 0x29fc2af804111d6 0x2b442a28d4511be 0x2554295873111c2 0x362c48380d7135a))) (q (q (w 0x255406e80e50082 0x351446f8a7f0abe 0x38c1fb852b0e62 0x3d0c1ec8dd8837b) (w 0x273c79689c2851b 0xa345a28930854f 0xc6c67d82f907b2 0x91c3ca8d4501fe)) (q (w 0x23ac3f68241041e 0x33fa1e9c7270e62 0xc3413a8dd907b2 0xaac05f81a5051a) (w 0x1ea404287f3053e 0x4bc107879f11d6 0xe2c4318e4b0736 0xa9c1e983830eaa)))) (q (q (q (w 0x91c12080591c06 0x3743c188eb0fda 0x38c7a5885301ca 0x107c21281ef0c0a) (w 0x23845688545037a 0xfdc3bc80d701fe 0x157c0208d8b120e 0x14ac39888df14fe)) (q (w 0xa3674589551a8a 0xb441508e030485 0xa9e4aa87830fe6 0xa9c186c38b1da1) (w 0x3943bc828d1a26 0x23ac3ca87ed01ba 0x25540208d8b120e 0x107c0f783f71e96))) (q (q (w 0x29fc2af8545037a 0x2b447458d4511be 0x6f6295873111c2 0x5ba146ce03159d) (w 0xa0c1e9c3fb0306 0x6a40fc8d2b072a 0xe541c38b3a87ef 0x380c05f818707f6)) (q (w 0x6a44aa82470482 0x34040a6816e830f 0x13346ab818707ea 0x3cbc42184a1098a) (w 0x1f743ec826507ee 0x1e043c480090352 0x15140118e7d15da 0x3a2c06681bd12aa))))) (q (q (q (q (w 0x1ea43e187ed107a 0x1044708ad111d6 0x1cc446f8a7f0abe 0x1fca0c3cd450a56) (w 0x9121fbc3c7079a 0x64c04b82ab1c06 0xfec1c381670fe6 0x25543c183f70352)) (q (w 0xb6c0a68cea812f 0x109404b83f51a02 0x1e7c13285451752 0x1e0c3c480090352) (w 0x840f58e7d15da 0x3a2c06681bd12aa 0x1f0c3e487ed107a 0x1044708ad111d6))) (q (q (w 0x1cc446f8a7f0abe 0xfde0c38d450a56 0x380c1ca807f07a5 0x3344aa8247012e) (w 0x275c14640978352 0x1e043ee809705b6 0x109473e8aed0f16 0x32642a28ba90046)) (q (w 0x157c020818707ee 0x2b4453d8a7f1696 0x20f43f687c90f86 0x23ac47088df019a) (w 0x14ac3b787311a8a 0x25e0de8e8b12aa 0x279c4f48f2913c1 0x272479489d0830f)))) (q (q (q (w 0x3a0c0c3834d139e 0x11143bc87570e72 0x10644aa878b120e 0x3c92146c52b0a8a) (w 0xa321e9c44b08f6 0x9940fc8281050a 0x39f43c480090fb2 0x2b4406689550042)) (q (w 0x157c02088e111f2 0x14ac39888df14fe 0x241c3bc43f79a8a 0x151401187558f16) (w 0x255402088e115a2 0x1cc446f8a7f0abe 0x1e8e6a280cd0a56 0x5bc1cf838d0fe5))) (q (q (w 0x84c0d380bf0302 0x1e0c12382411c06 0xe343ab418192aa 0xe7c146438d8e76) (w 0xe344aa87830fe6 0xa3412d82a6851b 0x355c3d18181071a 0x128426284cb099a)) (q (w 0x2bb4004884304ca 0x151401183d31cfa 0x1fb4066895507ee 0x2b4447587a90f86) (w 0x157c02088e111f2 0x14ac39888df14fe 0x2b8c78541819a8a 0xa364f389e113d6)))))))))) (q (q (q (w 0x26d45d88f0d1371 0x3c3c4e743f78832 0xa3420c83f7068e 0x29ac25647a38832) (w 0x1de43d184510bfa 0x1e24004890704ca 0x2ea401184250f16 0x1040c086050a8a)) (q (w 0x2b4453f855f088a 0x351447088df019a 0x3a2c4aa852b0e62 0xb7a04bc097037a) (w 0x60628680bb8176 0x9020decf310489 0x1e8e4aa8b3b054e 0x64a0dec9550379))) (q (w 0x380c15882b3034e 0x355c59d824510ea 0x1e0c3f984a7029e 0x1f84111419392aa) (w 0x21d6223844b095a 0x26b612082110fe5 0xc6c1fa838f070a 0xa0f85f6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(3,127557242003632),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(13,10920940888539839766533),(34,128450951049373550557331463),(35,65289705718876147916390548),(36,118761685328007),(37,11437373172956054994975),(43,59847953106111429574983815),(69,7563957791726800871560),(75,299612925120570255235797663785),(76,3189150858733424164177580376726053472253952017),(80,12544168821175697858569),(93,413828553550469098139343003578012266496008),(97,1491011),(99,7674633752569565028492),(100,7674750854956036792462),(104,130869245464505973024653331),(106,7748447747163028619411),(117,1116979029250982008),(126,959382182841196677),(145,38219199542217664878909768051053543452),(147,118761685704851),(151,235),(177,102265185853586),(192,2059901511577200282586637656785013937809779037445275353096),(194,2535556242401824443232662807896093),(195,59849060059347148771754048),(201,9884298404289671385610543753923271444012402065545570029846290429722542084),(205,57430433512784046031290513),(222,221518342828355277054247029325927264733150741308424196),(225,1107991623957209245),(226,89464347894028006462652423),(230,106115489849489),(231,1013416029701980302),(235,7121298999746992775313),(239,1391642524783001622),(240,222108194734179),(241,218259904036963),(242,224307217989731),(251,51177306242105847302383458256748167174),(252,10773348927599370608644),(271,7261830578286269596025549368918022),(272,10847144907794660253702),(273,10847144912193109417990),(275,213861857525859),(276,9076843046387410460847),(294,100067437764742),(302,9187586568371679535305),(304,216060880781411),(306,124836348752399673659392018),(307,1806001728584532012),(310,118761685827743),(311,864795044384989340),(312,107598235323379625314820132),(313,6612798422729536300421297610293289),(323,221518342828355277054510710555201892733420410266238980),(326,59849060059348248283381824),(329,73752924623199418436657316),(338,86441664311034065799340054),(339,3300654586387531125167019565098061517612433412),(346,130870278536229392593764366),(350,15302434965),(356,855780147206545558),(360,14610298719827592028177),(369,1053948428160475281),(386,8194816467083355486296141260275716),(390,1387177408666705956),(396,148568824826192081376132628492),(413,2109625640725028670359478737354774),(415,9002984002601855000597),(417,127008023060648),(421,139104932954300),(428,75264118746180303827091656),(443,130870721258093759498174490),(454,1711436585125765149),(464,869298644079460476),(465,1053948428361777309),(467,1053946228801650845),(470,16712114407),(476,16980025517),(489,221502996871613774200054076928503370997282859030560774),(491,128655814025388),(496,12819292332),(503,136903627808918),(507,564560506383491615977841926196),(511,604186074354943536044875022504),(512,20741971894006922287534508862499740115981825983041424396165141),(515,80273342496835),(519,125908377215123),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(532,59488956659663841706005026728650768388),(533,11953940561512800755716),(534,11953940565911115702276),(543,954875284611965060),(544,4949484888639168088682494141178004),(545,1026937276964839556),(554,12027736546106405347334),(555,12027736550504854511622),(563,118761685901447),(566,1035945575865450695),(567,963883583378350214),(568,1035941177416278150),(569,1035945575462789254),(570,1035945575865442438),(598,15053020595190753755202),(600,112709740839044),(602,186930197864468),(603,113809252466820),(605,107606942200102011332534308),(606,120406322233476),(607,89464348038150891925479432),(608,127008023060627),(615,126035128835749417312296977),(620,1067469673342738564),(627,13208337187768711651407),(666,11363649242107861958661),(669,1031448024021803144),(675,240188780588241035894852943892),(692,118761685827734),(695,14430052487),(719,1531276106215890964),(722,1270082716897075218),(723,15827855906080488570906),(745,138553499222172),(748,1013428677307343008),(767,127008694149255),(769,15436906723),(774,267426484283635819374929559620),(779,108202919607636520111628361),(782,1062977070777794724),(785,131401304367238),(793,13208413748962578186278),(794,26296424243129542303277076),(798,574474002033395896488501248134),(799,1071984270166769830),(829,589428548463732511108972005697780283940902),(834,7342524804698291224711),(835,1396220899052937269),(836,119989023840511190087385094),(837,2454429081982990357641964999057412),(841,1639370194458083372),(842,1639378441399271468),(852,1135037413527748780),(854,201218077802574),(855,201218077605934),(884,1945622115810689074),(903,139103590383803),(927,1819522427433730106),(933,74357940935341590908985522),(938,37480242480188417636352004),(947,1949886),(948,8486322015906839584791),(958,1751936540138848260),(959,1121531005711491109),(960,1769950938648330244),(961,1787965337157812228),(962,886396201694677381888801579044),(963,124824616379946375282081811),(964,1823994134176776196),(965,1842008532686258180),(966,15385071003414905397316),(967,229253879316500),(968,31133308234815862091358230),(969,3514653),(970,3547445),(971,1860016886029533206),(972,1751958533056086060),(977,3300654586388159914529773949965984495220867076),(978,3318031),(980,3547409),(981,1769972931565568044),(982,126034501461787381667758092),(984,3252501),(985,16711999714),(986,3318037),(991,9298023808193663434908),(992,139104663568468),(993,3547421),(995,3514655),(996,3547423),(1001,3219749),(1002,3252517),(1003,3285285),(1005,3350821),(1008,3350823),(1011,3449129),(1012,3481897),(1014,3547433),(1015,128452353101016640017170444),(1016,126941269622481847775969294),(1017,1783483730447679532),(1018,14757656497436332810258),(1019,1819512527466643500),(1020,1842030525603495980),(1021,126035017979635242799349786),(1022,14352044320389790793794),(1023,14499618272979467206722),(1024,14794766178158820032578),(1025,14942340130748496445506),(1029,123709555286175),(1030,15237560095721782919194),(1031,1139516265283977244),(1033,2531625),(1034,160950945671151468505186172948),(1037,12618000836216192884758),(1038,74357719610448650104463505),(1042,3547447),(1043,125909182521477),(1044,1108012515215138985),(1047,32038895686789422668677150),(1048,3350847),(1049,267426484283635801780595769380),(1054,3547457),(1055,3187015),(1057,247610980104290664207699984388),(1058,169880251416596),(1059,3318085),(1061,3187055),(1063,3252551),(1064,3285319),(1068,3449161),(1069,3481929),(1070,3514697),(1072,26296534901074886576562205),(1073,544994935452770340),(1074,14610298737421724516418),(1075,1878068121400131634),(1076,1801508028924248122),(1077,1837536825943212090),(1078,1135034664748851407),(1082,144294679154188313281223648958407906746374),(1083,9335169511116435325048),(1085,32644834507272616415928356),(1087,2810197),(1090,1535796200598241340),(1092,80273342496875),(1093,756685010740740136),(1094,1026900988382969956),(1097,900800198816596040),(1102,3514721),(1103,954843394345042004),(1105,864771401797632064),(1106,1134987379439861884),(1107,963850593599782998),(1108,819735405523927094),(1109,1035908187637710950),(1111,127007351972033),(1112,3481957),(1115,2941225),(1117,3449191),(1118,3481959),(1125,1008886589873487968),(1128,810728206269186100),(1130,981897982155816976),(1131,1860053722890649650),(1132,107598382910851808959569961),(1133,126034354072493372836585513),(1134,250089580634849888059726635013),(1137,28253823080),(1138,1139539361538744494),(1139,3088743),(1142,1134992872366907445),(1143,1026930674324283433),(1144,8449581680390435315848),(1145,9335178529859219923118),(1146,1117012568181407864),(1148,3416445),(1149,13208364209366676987945),(1150,12581165904211053658180),(1152,11437373174605322534943),(1156,28412966863738020437475350),(1161,129757943226576),(1162,1544768760739938326),(1168,215421516141055859897210675204),(1172,1032518466509423057179855462468),(1177,1108005919353659542),(1178,1071984270032773325),(1186,1013428676904665257),(1189,1035953266741813289),(1194,67),(1195,711649014467035166),(1202,13208422760010325221414),(1205,67797524066769465696327101235549716484),(1206,107598235332395619655786537),(1207,8634058124478226407589),(1208,1035937876733272169),(1209,1176501089039917271056484411686916),(1210,4464575992129231691817),(1211,1878056575655624777),(1212,4464580495730000150601),(1213,544991085953957961),(1214,16443564239),(1215,13909227874932750721044),(1216,886396201694690895436865437737),(1217,3136315820688974053396),(1218,5132068673496697549942326563209236),(1219,1139545961359835295),(1224,8302007721203017785480),(1232,8377635450272996910042393765896210),(1238,65802789647070739143064573428459970596),(1246,1531279404348096589),(1250,9003074085041039106244),(1251,8486403092793753395252),(1259,67797889194714520402310277521419411497),(1263,129757875667113),(1271,103374594995273491332653087),(1274,824256599485046934),(1275,9335160492370966266014),(1277,983027757818548728225922727940),(1279,122407650373614628820762655),(1281,810733703222796349),(1282,1044961020786090148),(1283,9298185943824139755625),(1284,139103590326429),(1285,12581143384562709635110),(1286,1062977070777794597),(1287,65803033506403804051609467198177091620),(1288,26296534923593984560586772),(1289,1040457420756091049),(1291,1116972980930379896),(1293,257522661737848336671320866857),(1299,229254013558804),(1307,2072807),(1314,16980435127),(1320,15503646879),(1325,555397317154980419580430296727670120529926),(1329,32704555890997843541900107150508521062232009785348),(1335,1139516263136411678),(1337,12618036868861838114889),(1338,12618036870511105556559),(1339,1139547059461750812),(1340,1540282755446382614),(1341,3416421),(1342,118761685926086),(1343,3383639),(1344,12654934849062871531528),(1345,3383607),(1346,1949907),(1347,1540282755446104086),(1348,1396149973036736534),(1349,11437373172956055117855),(1350,186922815889428),(1351,118761685926038),(1352,118761685926047),(1353,14027448510),(1354,12617964806318856790047),(1355,1013428127551529110),(1356,73752444949314405024301189),(1357,126456656355462),(1358,8053588008),(1359,1067452076055625780),(1360,1067469668241670228),(1361,12147228712),(1362,13208364209916567396422),(1363,119305065365576),(1364,136903761068104),(1365,119305065463880),(1366,3468379745758919294996),(1367,11400380605617169367072),(1368,16710631464),(1369,106113677393950),(1370,869282149592907918),(1371,977373484559269928),(1372,1139547611433074904),(1373,1121531562716569813),(1374,12147687464),(1375,128658364006559),(1376,119303454752840),(1377,119303454769224),(1378,64987179143083960426365063),(1379,137455463833759),(1380,2941271),(1381,2548021),(1382,9335011881281052475456),(1383,6004321182859828938078344638955526),(1384,3416405),(1385,1535780805556174880),(1386,9335151507164830122180),(1387,977386677893398592),(1388,105557411676200),(1389,4295409704),(1390,1139538264443338948),(1391,9187541525778134745284),(1392,210474592166844174227206209548),(1393,977386678698704960),(1394,8053489704),(1395,139104597409980),(1396,8412724170455587283040),(1397,869283249371987996),(1398,19949268407121976427069444),(1399,262468981064678267941168398340),(1400,7010478906672380297358),(1401,977380083239551028),(1402,85766202261532),(1403,1396146124410445839),(1404,1697903792319922196),(1405,977366887489404956),(1406,1387138925356941332),(1407,136905640345652),(1408,1116974629257904180),(1409,139104060145843),(1410,106114952101928),(1411,4295393320),(1412,139104663273524),(1413,262470492037476332793191841836),(1414,131407344517292),(1415,16040542380),(1416,76473782561670217097289904),(1417,968384434159108228),(1418,129757942775983),(1419,15237433991081509568534),(1420,257522057164172478927826354196),(1421,117659086274612),(1422,6198817625339981004823),(1423,3624304680),(1424,85765531172892),(1425,1053947328648847525),(1426,3416373),(1427,7181090856),(1428,11342381110),(1429,2793781),(1430,1535756613347213332),(1431,25692699239112873404039188),(1432,25692699239113973116993556),(1433,119305065381960),(1434,1139548161053663293),(1435,257522057164249056065618214932),(1436,139104932921560),(1437,2150190453584585897409895756611588),(1438,128150748948012475185659933),(1439,3514709),(1440,810736450055700532),(1441,963858837386477632),(1442,88521222914112),(1443,88521222914078),(1444,22885113960),(1445,3383655),(1446,15101141151),(1447,1139541563179573456),(1448,13171443699621292458022),(1449,123709555343519),(1450,1071984268623323333),(1451,1139538263033618601),(1452,8301940144115641647249),(1453,136903425425460),(1454,16710549556),(1455,136903425425462),(1456,11400556238304780271652),(1457,10957658747848140128288),(1458,8560320698775009566884),(1459,8560262140434176311432),(1460,1387154318989631508),(1461,9187586568371679437001),(1462,10921215642752396894246),(1463,1121530463204991192),(1464,16980558062),(1465,16980558014),(1466,886458763938104537795170590758),(1467,1139539361270243502),(1468,27038940069584979865303311522569000223425096204294),(1469,1387141674270367780),(1470,2150183033198643116711202311913476),(1471,1396149973036736550),(1472,1139539361270186141),(1473,1396149423549374502),(1474,3514711),(1475,2810167),(1476,89464348029142593159110694),(1477,76473634987712128990462130),(1478,1531270608053510173),(1479,107598124629397786098835497),(1480,8412616123095850721344),(1481,1540282755446382662),(1482,8781695134059420057773),(1483,130857454665901),(1484,136904768676053),(1485,1400671166997774358),(1486,76171108339870595209101516),(1487,16845750444),(1488,9335097462319832539309),(1489,1071984268556165296),(1490,36573843420999817516859428),(1491,257515709381291302889053274120),(1492,1531279404348096585),(1493,9002984003701568995476),(1494,7010605009111549714582),(1495,74357940935341591244529842),(1496,8412616116498780954676),(1497,8412616117598292582454),(1498,15975348768584749072392),(1499,8634116660276118233255),(1500,851279296895164548),(1501,5111783781967674717941609830908100),(1502,130857723297997),(1503,139104194724045),(1504,15827774833589406449732),(1505,9335097462319832473764),(1506,26297162157928486757777430),(1507,1013423178742210624),(1508,186930197864530),(1509,11437373174605322436639),(1510,139104731644094),(1511,1396146124611698710),(1512,1540278906014556182),(1513,89464237222577360865640456),(1514,130857454641328),(1515,25692699239116721896177684),(1516,1121524414547656776),(1517,1121531563521933527),(1518,1121531563521933513),(1519,9297807599670038765609),(1520,136905708339413),(1521,1396198901304148006),(1522,11437274089915827929119),(1523,186926976639058),(1524,1108004270019092630),(1525,135255903658143),(1526,7084252354570109820981),(1527,124825649627337670324174870),(1528,62870636662092569238446216),(1529,2150128559605231334346751075393563),(1530,120411020517574),(1531,9076770979996205637767),(1532,423386199433068564),(1533,1139548161256030396),(1534,841868142865338988141386137620),(1535,886458763716739078921877053478),(1536,267426484283635815526437519368),(1537,124825428261900238379884582),(1538,8560302678878136598664),(1539,1535775307192647702),(1540,3800421139085892173844),(1541,257522661737839327822597111828),(1542,123709555335328),(1543,9261373529272213880982),(1544,389300641935207681905832873525591345864708),(1545,226505100247108),(1546,9076870067985174544455),(1547,886468435123296013547863326727),(1548,1697908742404227094),(1549,886434589627921210525738639456),(1550,75564874335441879278280861),(1551,1108009217821417622),(1552,1035937873579024425),(1553,819750800968704151),(1554,139105000005820),(1555,1139510767725756444),(1556,972894631594852533),(1557,1116998269093740641),(1558,1071983718196297894),(1560,9298190446327074095206),(1561,16779231463),(1562,118211795779765),(1563,386578382675346380550001040468561434411025),(1564,99135754491495030840434705),(1565,134706147893431),(1566,2109625640725028683870277619466262),(1567,13208332683068834390054),(1568,119989097627488584571437060),(1569,1108016365921902769),(1570,1026940575633997924),(1571,9076870068535266418886),(1572,9335151503865019818162),(1573,16510337196),(1574,9297978755151536250903),(1575,9261364533069014925476),(1576,1108014162871943327),(1577,9298185943824139460677),(1578,1013428127148458119),(1579,972895730502197383),(1580,869299743658180662),(1581,9224218816401206665373),(1582,1139545960957616228),(1583,8412584580857035210768),(1584,7121262956098378498064),(1585,1783493629475127340),(1586,1396149973036482579),(1587,15101255825),(1588,16980304062),(1589,106115690315806),(1590,139102650900639),(1591,108202698242201285109932073),(1592,65289669037080275546341511),(1593,972895731106570441),(1594,138550612820022),(1595,981897982156210240),(1596,11437229051169969717255),(1597,869298093987987615),(1598,138546787041332),(1599,137454927143102),(1600,16980418748),(1601,139104597016749),(1602,14462679751585358790686),(1603,139104127295679),(1604,869298093987979421),(1605,37480722203628425615786028),(1606,1062977069301235887),(1607,32038895664264827462058000),(1608,1639378441399271473),(1609,25390246441303524251942918),(1610,16980558055),(1611,16980041887),(1612,1603340298196131876),(1613,1139542110049312935),(1614,108211478896886720403791879),(1615,1396146124343336982),(1616,11437229051170506792998),(1617,262472306053458110236139733022),(1618,15385147564608570695757),(1619,129757875929264),(1620,13208337187768711176199),(1621,13208337187768912715823),(1622,76473560971027511392895124),(1623,9334921795542864658580),(1624,12618036865013211799574),(1625,841831266974903526344485814276),(1626,108202698242201286787850313),(1627,20737630312),(1628,4464598511778850840644),(1629,307042075775561167789715668996),(1630,139102650818719),(1631,7932964710997578661918),(1632,255046176679795867854066466838),(1633,1396220891536703526),(1634,1139544859096899772),(1635,11732683208822041722910),(1636,127558852673712),(1637,13134568226422474448964),(1639,76473191982101192137539732),(1640,19932323944),(1641,120410953269398),(1642,37480722140567033904218156),(1643,1892542),(1644,127008761372873),(1645,56494218272293882227500336080090087428),(1646,1139534412997115932),(1647,1396163716931960851),(1648,16779108542),(1649,3088713),(1650,139103925887157),(1651,99135754595085519656919108),(1652,128655813984433),(1654,138551350992993),(1655,9298285048309339881502),(1656,9113790554087837958292),(1657,5111771402567281864138860839272596),(1658,16980558031),(1659,24093073512),(1660,139104597156028),(1661,589409937122046760968407870430560546791460),(1662,70730204196258027646017668),(1664,14905446628855839596585),(1665,981902380337037398),(1666,1108003720128938134),(1667,1022575348155620111764062183445),(1668,186923084324932),(1669,1139547058992291960),(1670,129757943013552),(1671,135255635271852),(1672,31133566412661804285370376),(1674,99135754586070623149162501),(1675,1108016364714123462),(1676,13208332683068297371689),(1677,127007351972016),(1678,19949194611137382822494212),(1679,118761684787223),(1680,1108005919353659527),(1681,1117012568382709880),(1682,846850122625723134857041223688),(1683,1139539363015073951),(1684,1135017063770292289),(1685,10773348927599706152964),(1686,15385651967766836191300),(1687,1135032457134612545),(1688,13909268417774421852182),(1689,1135007168165584950),(1690,12101951378659562012680),(1691,2040039),(1692,1108016365787996358),(1693,2941239),(1694,1616826354777866278),(1695,135251675676831),(1696,2109531549725444853037173026586632),(1697,9334980354983343661120),(1698,4464580491881843695638),(1699,118211594469526),(1700,139103724642463),(1701,1139539361538760885),(1702,107598382910851810973065293),(1703,70125667467949770584162437),(1704,8560262142083443769477),(1705,1396198901773951014),(1706,1040450275608019076),(1707,252563344724350999821138575364),(1708,137455463809199),(1709,1135024760351801409),(1710,137455463686303),(1711,136905574121688),(1712,107599010100150317097787465),(1713,3456759802610970310560007358970267057571020804),(1714,8781695141207319584934),(1715,196268530483268),(1716,4706088535477877643381044008779910),(1717,11437445232199360462895),(1718,11437445226701466550279),(1719,215511728767022),(1720,1108012517094400198),(1721,1121527164670107874),(1722,1076486768202145926),(1723,123709555343553),(1724,9187451443338951557268),(1725,139104194322604),(1726,1932090974889607188),(1727,128658364178609),(1728,99135754586077220420763656),(1729,1108009217821393055),(1730,1044961021591658672),(1731,1108004270019068087),(1732,950370032092782724),(1733,15089819494550180372486),(1734,119311306784854),(1735,15237506058024617820198),(1736,3468379745757912358932),(1737,1139541009127735336),(1738,31133566520765790011670601),(1739,9003074085041173471396),(1740,1121526065091354820),(1741,9076770979996407218326),(1742,130857722839121),(1743,12618036868861838041110),(1744,16980582590),(1745,15200585535083281694728),(1746,1062977070509400240),(1747,267426484283635822124312592404),(1748,1531279404348022804),(1749,123709555286176),(1750,123709488177312),(1751,136903760986196),(1752,138549807513654),(1753,1387141674270367764),(1754,229253879316548),(1755,25692699203084076385017876),(1756,3136315820688974168093),(1757,1556655),(1758,7932955736241568268438),(1759,129757943029936),(1760,9150634525732254580777),(1761,20871848040),(1762,262463237744553761983627837444),(1763,1695934),(1764,609136020532996765652872659078),(1765,9076843046387410657481),(1766,1044962122311262409),(1767,201218077605927),(1768,2048231),(1769,14430150815),(1770,118761685950647),(1771,1071986467646464175),(1773,9003056070092773687460),(1774,68010047279112320812572822),(1775,1652857348336697348),(1776,11363577191111095369757),(1777,981901280825409620),(1778,8523368657784919343254),(1780,8412679160296561352741),(1781,1067452079008948356),(1782,9076838540037729075366),(1783,9298059812248247607377),(1784,8449581680390569533588),(1785,139103590424749),(1786,1396220891536703510),(1787,2150158272886700134584118252052486),(1788,257522055762161382530610438152),(1789,1071984270166999238),(1790,7383678546517717019819654160678953),(1791,139104731127967),(1792,2924853),(1793,21763099804354644795244548),(1794,136905573990601),(1795,127558852591782),(1796,16980582638),(1797,1040450275608510671),(1798,9224480051018453057695),(1799,604186074354943536047022735557),(1800,11363757329598631878676),(1801,13208945174268498165830),(1802,15827774829740914409480),(1803,136905574113496),(1804,1121531563521908952),(1805,1108004270019068039),(1806,137454927274174),(1807,232751467765222564116929134614),(1808,1139547610493419735),(1809,9335007374382420172932),(1810,4949482416688578056024804088381572),(1811,1652879341253935148),(1812,73753182904656193365115080),(1813,206716307021865),(1814,1008926177124515936),(1815,12617996332616565317651),(1816,16711999717),(1817,262470492037476332790507159556),(1818,626473226745202418463415222453),(1819,206716306792489),(1820,70126220906298579530875015),(1821,138003206561927),(1822,981889732597473426),(1823,8634089656273023344775),(1824,103374594981762692249214998),(1825,539799589239986660098893299854),(1826,123709488152759),(1827,122105418783589787157012521),(1828,13909236889828251287559),(1829,12027736547755672788998),(1830,1400671166997897238),(1831,28412966877252667945951263),(1832,1022632168259496368033604354070),(1833,1072180899670766655730818007062),(1834,2941237),(1835,9076770979996205891767),(1836,113945317250806005604073494),(1837,13909340484167639949353),(1838,626471413061271037147977580700),(1839,7969898756287098962068),(1840,1013406682913554568),(1841,544992735221399572),(1842,11363649242107862130708),(1843,15101264017),(1844,4464580473187864035364),(1845,16980435134),(1846,1556591),(1847,11363649243207575085076),(1848,9335160515461180276925),(1849,1108003719927611415),(1850,206716307038249),(1851,972895727750643847),(1852,579414275919322380636620177541),(1853,2028486098790218399601680219283477),(1854,19949194611138482535448580),(1855,119687567288493311217205314),(1856,17614096571487847391846150224063021060),(1857,6896281735733937502404431210627101),(1858,9076870067985173766183),(1859,107598124516805045628854313),(1860,9334872255941728190492),(1861,544992735355641876),(1862,1387199398966370354),(1863,13208337187768711503919),(1864,9076870067985174806567),(1865,3300910509964962717898521519793856967237222404),(1866,36573843357957120254713887),(1867,9076870067985376362662),(1868,89464348029142593159110664),(1869,36573843430014714292641833),(1870,2150187984958800258232302042628102),(1871,31133566489239492303028265),(1872,2109625640725028670359478737354783),(1873,4464575970687882534953),(1874,11437445230550093045801),(1875,864759304619032604),(1876,37726393804102581224824900597173621106602242687026),(1877,3300651863796856685990537217635618789364121604),(1878,169880385658900),(1879,12544168813478311010341),(1880,59489240657964740403864085509127462950),(1881,13134550210374361653293),(1882,221502997016559089918075834167429225614762821153767428),(1883,1949759),(1884,2150190453584401461496005454520324),(1885,881444743842984925567394422825),(1886,16980041909),(1887,1072180899449401205105204060198),(1888,3210116307782694486036),(1889,186922815889476),(1890,11474329710398611537961),(1891,11363649245956354228265),(1892,1035941177416278159),(1893,11474329710398745780265),(1894,12544240880419607224340),(1895,9003074083391570214949),(1897,1531279404750774345),(1898,1643872141999194156),(1899,3991977687542609296293890848450006720660520964),(1900,2150098845719447346883892655210500),(1901,89464348029149190027550728),(1902,107598235323386772274356229),(1903,108203325431501441642864647),(1904,15975173135897138167840),(1905,17613609726801645310645872814238875652),(1907,15089756444154457636868),(1908,8781690634857772146854),(1909,207263646760980),(1910,6004316231099598000573751083728900),(1911,1108020213004820630),(1912,11732629165626513375262),(1913,247610980067397176060280905734),(1914,1947346557761475259192859433156612),(1915,1134999473195065384),(1916,810716106271916062),(1917,93091014645392451370721300),(1918,4746640986166338136201148935602228),(1919,8634058124478226268212),(1920,1135006070264832052),(1921,11363649248705133256724),(1922,105565263495222),(1923,1139520661719793694),(1924,123157449801782),(1928,9298064316948259307644),(1929,869275001425002550),(1930,402911604467389742150217262020350516969476),(1931,105557411676212),(1932,144294679154210597108698960016868626284550),(1933,12147580992),(1934,227056332455986),(1935,127007083511974),(1936,8523404677233135845448),(1937,89464532510089730620424200),(1939,4949492320207785390285394815803444),(1940,1031448023216472260),(1941,12952887350),(1943,402943173672822258811090086770538495377414),(1945,1814678264449886429631382569212808288647756152155861467140),(1946,123158255108150),(1947,138551418126390),(1948,15504023750),(1949,1139536056761630750),(1951,2150183035919168982243682177048642),(1953,855784546461073558),(1954,9334903781686459678748),(1955,824256599887757462),(1956,125351036977206),(1957,7181172790),(1958,1139536056761974812),(1959,626473226191619920376833556508),(1960,1139520663330553884),(1961,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf241088af70569 0x3c6439e80031a02 0x39ec2a288d70836 0x111c22586ad151a) (w 0x3c744708ad1104a 0x234c3c4852b11be 0xbec39888eb0f16 0x358a223c1e903de)) (q (w 0x128466d46ad842e 0x1ab4617cd5714d7 0x7bc0f484470a92 0x1e543f68825141e) (w 0x3c744708ad111d6 0x14ac39888df05f6 0xdb443544478f06 0x9ec1b687f2941f))) (q (q (w 0x91c18d88d70422 0x11ec20081e10486 0x112c54685451752 0x2b4447587950fda) (w 0x237c17d8f1d11c2 0x1e243c1852b0e62 0x2554223878b120e 0x1c443ae86208803)) (q (w 0x33ae4aa8754999b 0x1cec31682b10005 0x3a9467587570dba 0x12842658d57042e) (w 0x7a418b85451086 0x2d2c47c882503de 0x111c46f82fb1e3a 0x238456884010a92)))) (q (q (q (w 0x414086873111d6 0x782675c52b12aa 0xe2c1cd88d70f46 0xbec78e87550ea2) (w 0x249a3a8c9550f12 0xa9c4d647558b8a 0x13bc14387790716 0x1d442148d571c96)) (q (w 0x38c0dd8ceb0636 0x1f3c22384010a92 0x1e2c3c18853120e 0x434085810512aa) (w 0x23ac3d487950fda 0x3c745a588e115a2 0x14ac39888df05f6 0x3940f68afc8803))) (q (q (w 0xe1468089ac888f 0x1d4617d831b071e 0x27a0c0c0850301 0x2e0c15349ad855e) (w 0x25547994ceb84f6 0x33fc11e80ba99ff 0x344e15187f28177 0x23ac3ca84470801)) (q (w 0x2afc4b044018e62 0x258a6ecc12f14ae 0x1bdc3008b771bfe 0x309434b8f27199a) (w 0x30c46f3c12f0e22 0x1cdc6ec8c31888a 0x914107832f11ae 0x9dc2a2841908f6))))) (q (q (q (q (w 0x14ac0f381f91a56 0x23ac3f6810b11be 0x1f6439888e115a2 0x434082878903c2) (w 0x2841234ed18896 0x5bc2d288d68143 0x106c1218083065e 0xb6c1fc854508f6)) (q (w 0x1e7c3e1810b07ea 0x1e240f087830f76 0x1a2c76880a10896 0x29fc2af84011d16) (w 0x23ac3f688e115a2 0x1cc446f8105021a 0x14ac4aa80971a8a 0x4343c589070ef2))) (q (q (w 0x255404b8d45020a 0x20c16a87788107 0x23ac3f68ed10142 0x241c20088e115a2) (w 0x4144aa810d0f16 0x237c53f855f1a8a 0x20e29580970e62 0x3c7446b87391d05)) (q (w 0x151423d8eed065e 0x23ac3f681e10106 0x3a2c34588e115a2 0x4143c487d90802) (w 0x112c6a2810d12aa 0x1cc446f8a7f0abe 0x2b445d4852b012e 0x20e295873111c2)))) (q (q (q (w 0x7e41208217185d 0x4143c487d90a56 0x6cc0b743f5821a 0x128c75a81551c06) (w 0x14ac2a288430942 0x23ac3e187ed0216 0x1eec39888e115a2 0x255408681050f06)) (q (w 0x241c14082830ef2 0x97c082810d0f16 0x29fc2af868b07ea 0x1fb44708ad10a56) (w 0x351439888df11d6 0x21ac46b415592aa 0xcbc6ab81e1094e 0x97c0aa8241042e))) (q (q (w 0x2b4447587ed07ea 0x237c53f855f11c2 0x1e243c5852b0e62 0x35140868955020a) (w 0xa0e16d877882ab 0xa0c7018a6b1d69 0x2b4447587ed02aa 0x157c2008e8b11c2)) (q (w 0x14ac39888df14fe 0x2554082878b120e 0x20c04b8d45021a 0x1d5c357896482ab) (w 0x9040fc828104b6 0xe3410b8e0305a2 0x12942658d571d6a 0x5542a288430942)))))) (q (q (q (q (q (w 0x23e456888eb0fda 0x3a2c3458b4b11c2 0x237c53f855f0802 0x234c3c1852b0e62) (w 0x4143c487d90f16 0x25c6a2810d12aa 0x59c1fd41558106 0x6cc370832d101a)) (q (w 0x7ac25687790d5a 0x2e9433f89bd1c06 0x355c10b88fb097e 0x25543c589071696) (w 0xcbc15a87f284b7 0xb2a140c301065a 0xfa435c80a305ce 0x4c1fb88f312ae))) (q (q (w 0x1704007801511aa 0x2492165c12f0b62 0x3fc6268a2b16b2 0x138422282ca865b) (w 0xcb4295855f08a2 0x3c8460d43f58c0a 0x83c0d983f507f3 0xdb41b3833307f6)) (q (w 0xcac39b886b06e2 0x4343c584450216 0x13b4253810512aa 0xfea1fac52b0abe) (w 0xcc40d987f3070e 0x91c1208e030422 0xa041fa88d70c12 0x12a43c180d71696)))) (q (q (q (w 0x55412d84ef09da 0x41408688250106 0x23ac41e87ed0a8a 0x157c2008e8b0d16) (w 0x25546a288df14fe 0x25c39888e115a2 0x6cc1fd425b8a56 0x3b6c1208e030662)) (q (w 0x255412d81eb072a 0x1fb441e810d020a 0x1004745868b11d6 0x1cc446f8a7f0abe) (w 0x20c04b8d450a56 0x1e2c483877902aa 0x35140828955021a 0x1abc47d425b812e))) (q (q (w 0xfd63c588d31aae 0x111419687410595 0x157c22884e10c0a 0x8e430983f90a56) (w 0xd9c1808333041e 0x12a42768c911a02 0xfcc16783f50942 0x23ac412810b0656)) (q (w 0x11145a588e114f6 0x157c2008e8b01ae 0x14ac39888df14fe 0x55404188c90f12) (w 0x1e2c483825b0506 0x35140828955021a 0xdc446b425b812e 0x1824165c3330507))))) (q (q (q (q (w 0x26d2196c3010472 0x1de21fcc9e706ae 0x4343c5890704b6 0x25c6a2810512aa) (w 0x182c683875684b7 0x85c5318ba50e72 0x29fc2af8b4b1aae 0xa341ab83f68d5b)) (q (w 0x209435683f788a2 0x157c22288f911d6 0x43408288df14fe 0x329430289551a8a) (w 0x2b4434585450832 0x1ab6295873111c2 0xfdc6ab8cab07e9 0x1dbc2a284190d5a))) (q (q (w 0x20c0aa860504b6 0x11145a588e115a2 0x29fc2af84011d16 0x414295873111be) (w 0x255404b8d45021a 0xccc1b7816e8107 0x2dc16883011706 0x355c75a82171c06)) (q (w 0x1e0c42184a1099a 0x8c2a2409792aa 0x23845688e8b0106 0x3aa2041c52b0e62) (w 0x3c6443a82ff04c6 0x25547a5841b0a56 0x41478e8f1882ab 0x2554295815505f6)))) (q (q (q (w 0x27a20aac41b0082 0x276a12dc9f31e9e 0x96c1a689d11e9e 0x1fcc14f821104b7) (w 0x1e0c46b87370e7a 0x15240668e7b062a 0x79c0f481550956 0x108423d8245048e)) (q (w 0x23ac3f689550832 0x1044708ad1171a 0x29fc5398d450abe 0x1dcc295873111be) (w 0x1cc44708ad10a8a 0xbec79541558a56 0x96a1fbcf1d13da 0x235c16f8737053e))) (q (q (w 0x79c0f48315035e 0x201c3ee8acf15da 0x96e4aa80cd0f02 0x235c0dc873d05a1) (w 0x1f3412d82fb0216 0x3c643c087830be2 0x106423d84790836 0x151406680e51cf6)) (q (w 0x5543b983f70a92 0x227447587ed12aa 0x23845688b8d11d2 0x29cc6a2855f0082) (w 0x14ac39888df14fe 0x3d4c4f041558eda 0x30941da893684b7 0x3d2412d83f79ea6))))))) (q (q (q (q (q (q (w 0x33b41a68c4c8803 0x235c39b84010d5b 0x91c31481e7062a 0x5e40d78e03048a) (w 0x1fb446f895515da 0x23845688b8d11d6 0x334020852b0e62 0x33a23cfc77301ca)) (q (w 0x27a41da8405175a 0x1f36097893f12c2 0x1f3412d874107ed 0x1b143b3487581fe) (w 0x297c335861d0932 0xf0c0f388751456 0x85c75280590482 0x20943cf810b097e))) (q (q (w 0x11145c688eb0fda 0x1dcc2508d570832 0x210c26285f1034a 0x29fc2af804101ca) (w 0x1524066815511be 0x2b442a289551a8a 0x23a444e852b11c2 0x3092362c0830e62)) (q (w 0xc6c17c8f471e8a 0xa8416f827704f6 0x10040f38243041e 0x380c3568f490e82) (w 0x3fc5768179035e 0x2e3447587950fda 0x14ac39888e115a2 0x1dcc4aa87831012)))) (q (q (q (w 0x1bac3768e0c84f7 0x101433583b10c3e 0x3134515894914be 0x17ec0f3887519da) (w 0x2dc31683670486 0x6e41e186af07aa 0x42c10b8ea517fe 0x1b14166827b0656)) (q (w 0x355c2f88773034a 0x20b43e784a1098a 0x10643c1884311a6 0x151406680e51b16) (w 0x1fb441289550a92 0x23a444e8b4b11d6 0x1044708ad1171a 0x1cc446f8a7f0abe))) (q (q (w 0x20c0aa8d450a56 0x2de041876d025e 0x210c0d584c50be1 0x3344aa83d315da) (w 0x27a20aac0410046 0x30c44db427b9862 0x27aa13dc27b06ae 0xd5c10442a1994e)) (q (w 0xb3415081470052 0x14ac13d81e70142 0x134c08580ff01ae 0x5942a185d109b6) (w 0x1cf42ce87f304ee 0x3c7446b8f190e6e 0x83c108832f034a 0x166c0f28eed0be2))))) (q (q (q (q (w 0x29cc23d84790836 0x155c2a1872f08ee 0x1e2c20c87730bd6 0x3343c487d90f06) (w 0x1a2c0aa804112aa 0x237c53f855f0046 0x14ac4708ad10a8a 0x23ac3f688e9113a)) (q (w 0x2dc7458d450e62 0x6d470140a18106 0x12842628eb50be2 0x28213dc9551086) (w 0x1a2c0aa827b0eda 0x15142af80230082 0x1fb45688a7f113a 0x238446f88e9019a))) (q (q (w 0x14ac3988d4511d6 0x28605b8e8b0106 0x2de12389d7159d 0x270c39383e119f5) (w 0x1bac1eb876482ab 0x1d047a38f450ebe 0xbe47a389db025e 0xa24107831b02aa)) (q (w 0x37f45c4868d04ee 0x17c472580b910c6 0x2bb405b8e03035e 0x7bc3ca87ed01fe) (w 0x1e043ee88c910a6 0x24a05bc9550082 0x2bc40bb80ad0016 0xbb4172827502b2)))) (q (q (q (w 0x25041ef8c890b9a 0x2e60978f1f12c6 0x5565128d4912b1 0x9ee5d28b8305a1) (w 0x299a05cc0b902a9 0x83c05c8c531e3e 0x6e4059836504f6 0xe0c27085f1034a)) (q (w 0x10a418d8d571c96 0x2dc19582fb0216 0x3fc18886050e5e 0x23a444e8b4b104a) (w 0x214c06b8445171a 0x25543c187cf1b16 0x152407280dd0ee6 0x29fc2af8d450082))) (q (q (w 0x23ac3f6879511be 0x2ea40f78a7b1932 0x2b440418545084a 0x284295873111c2) (w 0x5ba059c0830eda 0x1cf40c9807f1d66 0x275c4d0814f11ae 0x392c256850f0bfa)) (q (w 0x9940d585f109c6 0x243c48b4b15da 0x1043c5887110a6 0x333c4f940b792aa) (w 0x253a05cc12f1352 0x32bc0a7c9b91a92 0x1ab41d08c7a82ab 0xa7c05c81551382)))))) (q (q (q (q (q (w 0xc0414087f3059a 0x27aa0aac10b05f2 0x53a0c9cb911e3e 0x3c7c51541b986ae) (w 0x83c0c981b914ce 0x21ac19682450327 0x7ac304815511ae 0x237c302852b03ce)) (q (w 0x1cc447587ed104a 0x64c12141558216 0x6940da8e0302aa 0x12a427684ef0be2) (w 0x181422a8e4b094e 0x1e2c429844501ae 0x1dcc4aa80410f06 0x109434580b70216))) (q (q (w 0x2b445d48545084e 0x23a444e8a7f0abe 0x1f243e188e114f6 0x3a2c06688eb0fda) (w 0x284059873111be 0x5566a2852b0106 0xd5c4a783df0ecd 0xccc0f382f90172)) (q (w 0x1aac1588ba5053e 0x275c47d821707ea 0x2dc085815514ea 0x1f243f6882501ae) (w 0x2d2c53d88eb0f86 0x1dcc5d488e9113a 0x1e2c34584250106 0x23845688545084e)))) (q (q (q (w 0x29fc2af80410142 0x2554295873111be 0x2cc7458d45019a 0x8ca041c0830eda) (w 0x1ae43588f43009a 0x1c9c3b287670e02 0x293c2e289428143 0x3d440f38f528167)) (q (w 0x12b417e841b0636 0xfec3c587891a02 0x3940be818b0212 0x38c059841901ba) (w 0x3c6205bc5e50bce 0x2c3205cc41b089a 0x1bdc6258b7106f2 0x19ac7a98619052a))) (q (q (w 0x1d0461286970e22 0x2e42b14155825e 0x37429585e5016e 0x3d3a05bc0e30166) (w 0x17ec35586b90c56 0x79c28186210dae 0x9141218485059a 0x1574576803f0072)) (q (w 0x1a5c388874112aa 0x1f7418a8f2e8327 0x11342d0878111ae 0x64c2b180b91cf6) (w 0xe0c0aa8f51016e 0x29fc4aa852b184a 0x1d0406e80e51696 0x3d3407180b30832))))) (q (q (q (q (w 0x3ce453040b381c6 0x158c65884450172 0x14ac0aa8f070326 0x3cec05bc41912aa) (w 0x151405985e10bb6 0x38c5a58a7f0a56 0x362a059c0dd01ca 0x2e425685630212)) (q (w 0x64e06e852b0836 0x64a0dcc5951b55 0x682132c5e70bca 0x28608d83e70142) (w 0x2844b482650a89 0x14ac0ea81b91456 0x46e071894914da 0x276c08d877314a9))) (q (q (w 0x1fb441e89550166 0x238456888eb0f2a 0x23a442e88df14fe 0x2ce0418e8b0e62) (w 0x9ee4e78c9712bd 0x1714140c1cb124d 0x9ee783827b0372 0x158c0e2c03b0389)) (q (w 0x17942568d8b0212 0x9ec150c52b0bce 0x7bc4aa841f084a 0x32642958db501c6) (w 0x258a13dca7b03de 0x274a196c951148a 0xcb464b83a1946e 0x109473f87831dbe)))) (q (q (q (w 0x237c5a5852b1b6a 0x238453d81ef1932 0x255413d85e10e62 0x29fc47587ed11c2) (w 0x374072873111be 0xcb601c824284f7 0x18ec222820f0ac6 0x338433186fd1bf6)) (q (w 0x1e0c76f8a670d62 0x14ac2128c531cfe 0x2d2c53f88eb0fda 0x29ec64c860511be) (w 0x151452a873111c2 0x29542f0896907ce 0x9ec4ed87270236 0x7bc46f8a7f0a56))) (q (q (w 0x2b4454680dd01ca 0x2554041873111c2 0x158c01f832c8803 0x100405941c5838a) (w 0xcb60dc8f508167 0x2dcc57387271e89 0x3cec63587110d2e 0x5547a8440194de)) (q (w 0x255420082651e9a 0x100620c80e31e96 0x10044ed811b14a9 0x1006295854512aa) (w 0x14ac79d80b70a89 0x25a40e980a0816f 0x2dc4f989db1292 0x37420085e10bb6)))))))) (q (q (q (q (q (q (q (w 0x29fc54680e301ca 0x17844b440b79696 0x46c0e98a550142 0x9ec4f989db1292) (w 0x2dc53f854901c6 0x1fb4474885d0166 0x2384568808311be 0x14ac4aa873111d6)) (q (w 0x1c9c1ec8b728143 0x2de4e889e90167 0x46e0f483990645 0x355a13dc2fd0f45) (w 0x158c200c337042e 0x14ac08585e704ca 0x1aba23cc0dd05f6 0x85c75286310562))) (q (q (w 0x235c73d81e10953 0x129c25185a112d6 0x14ac17d8f1d1696 0xdc443541e191a6) (w 0x2dfc31881e511ae 0x235a276c2fb1696 0x8ec0f2831b141e 0x29ac24284ed042e)) (q (w 0x17a427584e509e2 0x362c0f0889505f6 0x3c7423c80dd0f12 0x255453f852b05f6) (w 0x238456888250a8a 0x3a2c46f88e910ba 0x23ac3ca84470106 0x14ac39882fb1c92)))) (q (q (q (w 0x157420044ed8142 0x96e12d89e88803 0x258462f83df0f99 0xfde07f825b07ee) (w 0x313453383df19c1 0x8e405e83f713e6 0xc6c5bf81e70476 0x98c1b68371013e)) (q (w 0x79446b873710d6 0x158c25482fb0656 0x131426687730802 0x39fc2a284190836) (w 0x13b42f085df0bb6 0x1e043c188d30f42 0x3a2c07180dd1b16 0x1ea4412808312aa))) (q (q (w 0x2d2c53f88e115a2 0x3c744758795088e 0x1cc417d8e4911be 0x60205ec0a10a56) (w 0xa1c0428cff047a 0x1df4402879d0a1a 0x1714526418192aa 0x1d043b287231282)) (q (w 0x84404f81808473 0x10943c087a103de 0x1df43e581bb083e 0x33ac5c4409f92aa) (w 0x21c404f418183de 0xbec78e841f0302 0x21405d409f8a56 0x27c27284f3050e))))) (q (q (q (q (w 0x11e40dd81810422 0x3c7453f841f084a 0x38c0f7852b05f6 0x20143e5879d1b16) (w 0x15144aa80dd0efa 0x26f473f40858a56 0x1e243c18751010a 0x7bc57e831b01ba)) (q (w 0x111c78e8e49017a 0x255429580a105f6 0x1fb441288df0106 0x2b4447587a90f2a) (w 0x158a042c73111c2 0xa844218aed1e5e 0x1b843ab867d0996 0x7143c087dd0626))) (q (q (w 0x374072852b062a 0x23ac3f6854512aa 0x2b4446f8a7f11f2 0x3a2c295873111c2) (w 0x39ec2d088d6813f 0x99457685630172 0x3740728a7f12aa 0x1882050c52b1e3a)) (q (w 0x316437586f70d36 0x1aac3b3876107b2 0x355c0c38b3b0c5a 0x6e205dc955088a) (w 0x279c4f080bd968a 0x1ac474b41819262 0x274a0ddc7230c02 0x83c59d81bb069a)))) (q (q (q (w 0xf643b2423d92aa 0x31840dc42638e4e 0xb4413189cf1392 0x6240c0823d037a) (w 0x1cec05d856302fa 0xc5c3ab87370dba 0x25543c181e703d2 0x5f405f40bb9e92)) (q (w 0x90403285630556 0x1e8c1538acf08aa 0xc6c1c5839b0fee 0x1e6c3c485e90176) (w 0x25543c087dd0efa 0x131426584cd0eda 0x28421584a10946 0x212442988950ede))) (q (q (w 0x1e543f689551b16 0x29fc47c88eb0f52 0x23845688b8d1696 0x27c78e80dd01ca) (w 0x1064295873111be 0x31ac09140659d16 0x1bb437986590eca 0x1a34310861d0dd6)) (q (w 0x168446b87570bf6 0x3212050c52b0bca 0x3945be87ff04ca 0x1d9439189d28177) (w 0x1cdc0c08c6b04c6 0x10ac420822711ae 0xe401f84850c62 0x139427885e70ac6)))))) (q (q (q (q (q (w 0x2d2c4aa80bb09d6 0x14ac53f8f1d01ca 0x273c05e89c88177 0x1cdc0c08263125e) (w 0x2ec20d84cb0eae 0x217447c8f490142 0x23845688b8d11d2 0xc5c3b781e70832)) (q (w 0x23ac3f68a7f038a 0x1cc446f809f00ca 0x20c0428e8b0a56 0x158a032c0850eda) (w 0x1ee427585e7021e 0x14ac6c58009095a 0x27e06e80e512aa 0x286226805f0905))) (q (q (w 0x2ee4e7826313cd 0x238456880650a89 0x9ea032c52b0e62 0x17f443188d70d22) (w 0x129c2d085631aae 0xa8404f8aed1752 0x71454680e501ba 0x1940f78ca51932)) (q (w 0x1fb404189550a56 0x238453d8ad111d6 0x21439888df14fe 0x27e10b863080cb) (w 0x1e24568882503c1 0x23ac3ca844701ba 0xbec7248e8b1b16 0x1cc4470852b11be)))) (q (q (q (w 0x22543b685e8817b 0x247c1d181cc821f 0x1d9439189410ed2 0xad414f83c3025e) (w 0x7a411f823b0006 0x1e5441289550636 0x13c427982fb0656 0x2dfc15182408247)) (q (w 0xc5c1cd87f70422 0x235c39b873b0246 0x27c03181e506ca 0x13c42158563090a) (w 0x43c25084eb09ca 0x21242a28479017a 0x3a2c06e8d8b0f12 0xc4404189550e5e))) (q (q (w 0x2d2c53f87ed104a 0x2145c688e910ba 0x111c19588e115a2 0x237c78e88eb0f2a) (w 0x14ac39882fb1c92 0xa8c5bf40bd80ca 0x1e243fb82111712 0xc6c06e838b0736)) (q (w 0x392405e81ef15fa 0x19417d84471e3a 0x20943f68795010a 0x14ac39888eb11be) (w 0x11ec749406592aa 0xc12042c5631962 0xd1c4da40bd8fb2 0x5b2087c9cf13ce))))) (q (q (q (q (w 0x2752091c37306d6 0x1f620f0c9bb0692 0x1214776842b108e 0x13942b18039007e) (w 0x158a11ec00109d6 0x113402f8eed007e 0x8f44018b7d0fb2 0xd344d440018002)) (q (w 0x33d477f427b934e 0x4bc4da85b10b82 0x269c150c727050f 0x179c0008e328557) (w 0x33944ea42b58bca 0x1f7c0424305825e 0x2df4042c0cd0fb2 0x8c15a89ff0002))) (q (q (w 0x3a22189c5e50bce 0x5544e443159d7a 0x1b421b5cebd13a2 0x106c1b5437189f6) (w 0x255429583050626 0x1fb4155841918fa 0x217446f8a7f11d6 0x2b4463e854511d2)) (q (w 0xaae295873111c2 0x14ac57683d30ac5 0x261a1b9c02312aa 0x7140f38ccd0dee) (w 0x25441dc8c2506e6 0x14ac3a0836b1d7a 0xc5406d8f3b0832 0xaac0978c7d1df2)))) (q (q (q (w 0x23ac3f6852b0a8a 0x237c53f88e115a2 0x2141b942ab8e62 0x8c20d80011006) (w 0x25545be89550a56 0x2d3449b40858046 0x1bdc30c4315924e 0xf4e1ab8f0486d7)) (q (w 0xaac041427b84f6 0x253a155ce8b00ca 0xfde2f089a7192e 0x31f41fb877307a5) (w 0xaae03280830556 0x26e44e386ab013d 0x2b1c1ef87230ece 0x6ec52c43f78e82))) (q (q (w 0x196430c440194c2 0x12a60828c6488f3 0x1e2c012801f0485 0x6ec4dc44ed99be) (w 0x2e46ab450f936e 0x10042a2868b8046 0x12a41078215042e 0x20944aa83cb1796)) (q (w 0x158c4708ad111d6 0x1cc446f8a7f0216 0x144477e44018a56 0x2e44d785950bf2) (w 0x17142d8892d01b6 0x151409789bb0b82 0x255429589b51682 0x12a41e78ea88d5b))))))) (q (q (q (q (q (q (w 0x179c15a8b7d019e 0x29fc08585630bca 0xd5c0c346c58046 0x20944aa86c50836) (w 0x42c2b186ad088a 0x29fc474885d0a56 0x1fb44708ad111be 0x1794200873111d6)) (q (w 0x151420c8e8b0bce 0x2b4420086ad1e36 0x17942f38e8b11c2 0x237c53f810b0ac6) (w 0x299a0c3c52b0e62 0x2f2c10782170376 0x1ab61ab89f28803 0x61c4e08a5f0802))) (q (q (w 0x61e39888eb104a 0x854200c03b1dd9 0x85420085628d8b 0x10063e98781021a) (w 0xd92379c6a50411 0xaac397832b07da 0x20fc10b84548ea3 0x1f6c42086c509da)) (q (w 0x128c255896b0856 0x37640f38de68f37 0x34043fb824704ee 0x235c77683010422) (w 0x1df43c481e50fa2 0x8c20c89550f16 0xf0c670479d8e82 0x1e7406d84a91282)))) (q (q (q (w 0x1fb441287410b8a 0x29fc658844d11d6 0x11ec295873111be 0x1e7e1dc8abe8f3b) (w 0x32c43ce895f149a 0x2554295855d0f36 0x2b4447587ed104a 0x1cc446f8a7f11c2)) (q (w 0x4bc2d084ab0046 0x1b9466187668f3b 0x85c04f862f0d56 0x27dc6ae8c508f97) (w 0x1d746ec86210dee 0x7e419482770752 0xcbc680824103ce 0x79446b82f90602))) (q (q (w 0x35c5a5832b0f96 0x1e2c20c871507da 0x3343be87d10f12 0x4bc3a0802312aa) (w 0x19447587ed104a 0x237c53f8563021a 0x16843ce852b0e62 0x1e7603280830956)) (q (w 0x85c651841b08a9 0x33c66f85631e3a 0x10044288005020a 0x1e742f4888f1122) (w 0x19404189550a56 0x29fc47587ed104a 0x1e76011873111be 0x54455879f12ad))))) (q (q (q (q (w 0x17042d88013001e 0x71c0a3479f825e 0x1f364af859b1236 0x349402c80630f3e) (w 0x3fc066884308ee 0x13c411e8563013e 0x1e7427084a109d6 0x155c2a1872f0046)) (q (w 0x23ac3f689550a56 0x217446f8b4b14fe 0x3a2c06b873111d2 0x20c03282ab030e) (w 0x2b4429585450ea2 0x6ea3a8c73111c2 0x1f44776879d841e 0x1e6c226847b0efa))) (q (q (w 0x14ac200888f0bd2 0x2b4447587ed104a 0x1cc446f8a7f11c2 0x1e7466f479f94be) (w 0x1cc447588250f3e 0x1e6c77a479d94be 0x85c2298cb119be 0x15743ce8a670f3f)) (q (w 0x23ac3f688250a56 0x237c53f88e115a2 0x196430f479d8e62 0xcbc680824103ce) (w 0x79430088d70602 0x297c38c8a6d14ce 0x16843e587cf9382 0x1e2c3c4888f0bd2)))) (q (q (q (w 0x158c066810d0802 0x20944aa852b0f3a 0x2d2c53f88eb0fda 0x1d440c3873111be) (w 0xaac74580230832 0x1d823cec08300ca 0x1c8c35887cf0e6e 0x334533878b0f12)) (q (w 0x13c411e8563013e 0x8c3ce84a109d6 0x1fb44aa852b0832 0x237c5a58a7f11d6) (w 0x3a2c39888e910ba 0x20c03282ab0ea2 0x2384568852b0a8a 0xd5c4f547518e62))) (q (q (w 0x143c6ec81bb0f3b 0x83c10887f304ee 0x1f4446b8eed0602 0x1e2c3c1877d03ca) (w 0x16843cd844d08f6 0x100444785e90956 0x12ae53f89550a56 0x36c25483c30471)) (q (w 0x15743cf80230956 0x8c53f89550a56 0x53e0a789a88473 0x1f2c0a78a370f39) (w 0x26a211ccb4b0472 0x31da1fbc94f07ee 0xfdc2d885c106ae 0x349402c80630f9a)))))) (q (q (q (q (q (w 0x3fc066884308ee 0x1284275823d0ac6 0x155c2a1823909c2 0x2d2c53f89550a56) (w 0x11e211cc02301ae 0x4bc1eb43f78c02 0x9d6097827487af 0xe9a23cc12f1701)) (q (w 0x4bc1d143a7825e 0x12ae0978b9c8747 0x2c8a3cec12f157d 0x4bc472479f825e) (w 0x20160978b768f9f 0x3a404c12f18a1 0x4bc171400f825e 0x4e097801285c7))) (q (q (w 0x349a00ac12f0029 0x4bc621483f825e 0x21c609788f29093 0x33a243ac12f1a1d) (w 0x4bc40e48d5825e 0x23960978d4a903b 0x33f2479c12f1afd 0x4bc71f491f825e)) (q (w 0x2596097896e9287 0x2eda4b5c12f1cf1 0x4bc738496f825e 0xb4413c8c8e825f) (w 0x9cc18087d5193e 0x2e472481c50d8a 0x14ac200884d0d16 0x29fc47587ed104a)))) (q (q (q (w 0x1512362c02311be 0x2094397852b0472 0x238456888eb0fda 0x1cc4474885d11be) (w 0xaac7458751030e 0x8dc04180650e9a 0x8e618088d6830f 0x9040f38cad04b5)) (q (w 0x96e38a82f9065e 0x26ea4c3c1b9135d 0xc0416549a19e36 0xb4412d88d68597) (w 0x3bb470182cb10d6 0x1f443c1878b0e9a 0x91a12dc9550efa 0x5bc0da8e0305be))) (q (q (w 0x169412f836d03f2 0x84419788d710d6 0x1ef43c5874d04b6 0x25543be87d10012) (w 0x12b42b1841b099a 0x34743c5868b03ca 0x177c2f087c3104a 0x35c04181870bb6)) (q (w 0x8c20088070832 0x23ac3f688df14fe 0x1943a682ab0e62 0x96e295823712aa) (w 0x96c08686c50ac5 0x29fc4aa80650a56 0x1d34155873111be 0x20c0c385db0bbe))))) (q (q (q (q (w 0x235a12dcf1b046e 0x98441882df998e 0x3aa21b6c84d10a6 0x115420d8f3f0506) (w 0x158c78e821106da 0x4140678cdf0952 0x14ac0a7825b000a 0x23ac412895500ca)) (q (w 0xaac39888df14fe 0x176c2ef85e10e9a 0x96e11b8083030e 0x1abc37282b10665) (w 0xa0e10b809f0c5e 0x25c19c89ad0379 0x380c0da82830aba 0x12b4262841b099a))) (q (q (w 0x177c2f087a90f86 0x347404181870bb6 0x10043d084ed11a6 0x1df43e88eed0a56) (w 0x237c53f8b4b182e 0x1944aa882519be 0x23ac3f68023042e 0x8dc3a682ab0e62)) (q (w 0x19fc5bc809e86db 0x337c60b836d094a 0x20944aa825b042e 0x2d2c53f88eb0fda) (w 0x1d34155873111be 0x2b442958545046e 0x14ac2a4873111c2 0x96e39888e115a2)))) (q (q (q (w 0x96a1b6ca3714c1 0x12a20c3c1870ee6 0x1e2c10880cf05be 0x96e418802309da) (w 0x1db416fc6ad1381 0x129611b818700ca 0x39c349838d0fe9 0x89c3da88c911ae)) (q (w 0x1f643ed87d704f2 0xfc77682450fa2 0x14226805f0ac6 0x235a2d2ca7f038a) (w 0x21044238227017a 0x1401185a50856 0x21205eca7f038a 0x8f405e86830b42))) (q (q (w 0xaac03280830a56 0x23e447587ed046e 0x217446f8a7f11c2 0x3c5205ec73111d2) (w 0x33c2b188d708f6 0x1942958373019a 0x29fc47587ed046e 0xdce011873111be)) (q (w 0x33c420822711ad 0x16841b98cdb0856 0x194041852b010a 0x23ac3f6823712aa) (w 0x237c53f88e115a2 0x8c39888e910ba 0x3345764085817a 0x21440d822792aa))))))))) (q (q (q (q (q (q (q (w 0x78453f8083017a 0x19439888df0046 0x3bb2042c52b046e 0x9cc2b1803f0072) (w 0x158a01cc1c51a56 0xe4113803f88aa 0x223c44887d310a2 0x1284251841b0bd2)) (q (w 0x194041852b010a 0x29fc47587ed046e 0x216011873111be 0x2f60b38169031d) (w 0xd5c4da8b41130d 0x4242b18445051a 0x380c16880be82cf 0x39f47558783071a))) (q (q (w 0x2554066817d0312 0x98c79489c8817f 0xa3446b87370176 0x33c4268f4904c2) (w 0x158c222868b08aa 0x132c2668167017e 0x179418984c50836 0x8c0f080850bce)) (q (w 0x20c4aa852b0832 0x23ac3d487ed0556 0x237c53f88e111f2 0x129439888e910ba) (w 0x2b442a2823700ca 0x216295873111c2 0x42b1844d0f35 0x194041852b021a)))) (q (q (q (w 0x1fb4412823712aa 0x29fc4708ad111d6 0x1cc4474885d11be 0x1964293881c8003) (w 0x27ac48887230d62 0xd5c05dc9e912a6 0x1cbc2a185570f9a 0x59e1ef8cd6817f)) (q (w 0x2fc0bec94f1372 0x16403187cd0176 0x150c07f832f1dda 0x1fb4032872f0aae) (w 0x8dc23b873111d6 0x1d5c1428f22817f 0x3bb410887f7073e 0xc0405f85631de6))) (q (q (w 0x12b43e885a111ae 0x1df43c4884303ca 0x23e404180010f16 0x1fb446f8a7f11c2) (w 0x2554032873111d6 0x5f205fc52b046e 0x18c3e680bb06ae 0x3fc23b8d2500b2)) (q (w 0x13ac11e85631086 0x155c2a180db017e 0x2554032872f0a56 0x129406b82370106) (w 0x237c53f88eb0fda 0x21439888e910ba 0x1a4c3ab40bb8046 0x23141ea825f06d2))))) (q (q (q (q (w 0x235c0f281e31062 0x12a41088ca30b42 0x468e80cf19be 0x2ec490856309d6) (w 0x255403280830a56 0x23ac41284a5046e 0x237c53f88e111f2 0x268401180850e62)) (q (w 0x19416f823700ca 0x96a000c187046e 0x1f4c13088510072 0x17a44478891112a) (w 0x128c20d802314fe 0x20c29580010942 0x129411b895500ca 0x23ac3f6882511be))) (q (q (w 0x27aa000c0850e62 0x143a01cc9e90376 0x337c107803906ae 0x1fb44128955056a) (w 0x8c474885d11d6 0x411b808300ca 0x21439888df14fe 0xd5c14640398a56)) (q (w 0x11144d080390836 0x29fc000810b0ac6 0x14ac042873111be 0x8dc03284a50832) (w 0x337c107850e8073 0x158c4d086c50072 0x408585e70bca 0x255403280830a56)))) (q (q (q (w 0x29fc4758825046e 0x6042873111be 0x151201cc73b0471 0x1cc44708ad10002) (w 0xb3412040018a56 0x77449e408583ce 0x19413d40bb83a6 0x13c414140bf846e)) (q (w 0x1e6c2f440cf813e 0x129406784eb0896 0x20c20088cd111e 0x25543f6801b0a8a) (w 0x29fc5a5823700ca 0x410b8cdf11be 0x2b4405f88eb104a 0x33e295873111c2))) (q (q (w 0x5fc0c680970379 0x32c42b184c5099a 0x14ac08582b50672 0x21743d487c30106) (w 0x1fb400d8d1d11d2 0x305c11b806512aa 0x337c46f8a7f1696 0x1cc44758825042e)) (q (w 0x14ac05f8545019e 0x1cc44708ad10002 0x3bac11b80651342 0x26d2000c52b0e62) (w 0x3c46840979e12 0x5f61e487f6819f 0x1d420bfc76f0001 0xfb411b817f19da)))))) (q (q (q (q (q (w 0x9ca000c1870002 0x42405e85630546 0x213c3c1809b1dbe 0x26e4328ca31616) (w 0x2f65d88b410371 0x2384568854507a6 0x1db4087852b0e62 0x8dc03280010c0a)) (q (w 0xda43ab410f8ede 0x20c412d83d50c0e 0x3a7452d85e50b42 0x337c2548211042e) (w 0x209446f8955000a 0x329447c88eb0fda 0x2b442a28ba90a92 0x40878e2b11c2))) (q (q (w 0x8dc04184eb0a56 0x7ac689824482ff 0x71401d83010672 0x34743d88e49042a) (w 0x24842b1817f01ce 0x14ac2a48545084e 0x209411b895500ca 0x238456888eb0fda)) (q (w 0x43c71588df14fe 0xf3c65140e78002 0x8445d2417f9616 0xe40c3c2a70fe6) (w 0x1fb446f86070d22 0x25543c18e2b11d6 0x23ac3f681868313 0x61e4aa87831c56)))) (q (q (q (w 0x61c36e839f0ead 0x7140c4838d0c1e 0x23e453d88eb0fda 0x38ac46f8a7f11c2) (w 0xce415781bc830f 0x27aa0c4c211193e 0xd5c37586ed1866 0x63e1fc80bd0652)) (q (w 0x14340c4855d0506 0xe0c0b4816b05f2 0x21942d0875711ae 0x1fb4412860500ca) (w 0x35c5a588eb0f52 0x21bc47c860b03ce 0x20c6528e7f119e 0xe44aa87830fe6))) (q (q (w 0x61c0f588df0c12 0x15142a480db01c2 0x38ac4708ad11752 0x4295823701ce) (w 0x33844f54189821e 0xf0c1fc80bd06ae 0x1d5c37087370666 0x63a05ec2110c0a)) (q (w 0x6f4151833305f2 0x2f41c1816902d6 0x62427284f31a32 0x1e0c73f87f30422) (w 0x1814041895500ca 0x23ac3d487ed104a 0x79c06b8b4b194a 0x237c304803903d6))))) (q (q (q (q (w 0x36c07081870c16 0x151411b8ba90a92 0x23e4073852b15a2 0x40878e2b11c2) (w 0x26c2f2882e817b 0x1d5c122876d193e 0xce437084eb0076 0x43472482150ac6)) (q (w 0x18243058039017a 0x36c070818703d6 0x39c2a48ba90a8a 0x8dc4aa80830a56) (w 0x23ac3e487ed104a 0x238465288f915a2 0x38ac46f8b4b14fe 0x1944d08001021e))) (q (q (w 0xfa01cc76f046e 0xfe002810514c6 0x7ac13982a30fed 0x3b7c2b183010672) (w 0x4347248215038a 0x200c427803f0f06 0x20942ef85db1cfe 0x2d2c53f88eb0fda)) (q (w 0x270201fce2b11be 0x3a9c05ec357029e 0x85c2758e9d0bca 0x41466f80db0ac6) (w 0x164aa852b000a 0x85c1658ef11d61 0x39e5a585fd11f6 0x17040e585d918ed)))) (q (q (q (w 0x279c4a98ae30b62 0x39c05e89f31722 0x209446f86050a56 0x219205ece2b11d6) (w 0x20b405e85e70bca 0x2f2073c42512aa 0x5fc3d585e51056 0x7ac27582730546)) (q (w 0x3b7c2b183010672 0x4347248215038a 0x1fb4073884f0f06 0x109c01f80051696) (w 0x2ea42a2842512aa 0x14ac4708ad10a92 0x23ac41288df14fe 0xe405f80011c56))) (q (q (w 0x1611b808300ca 0x3b7c4de8edd14c5 0x255429585fd1a32 0x29ec56888eb104a) (w 0x38ac46f8b4b11c2 0x1dcc002403f8002 0xe40328c7c817b 0x5445440bf846e)) (q (w 0x17644a180e7801e 0x16544a881cb16a6 0x3c1c2d885c10692 0x3b7c1d04097812e) (w 0x2d2c61380db0f06 0x109c2a480bd11be 0x151421285e710ca 0x14ac39888e115a2))))))) (q (q (q (q (q (q (w 0x255404185e50002 0x19404b8349046e 0x23845688ba9017a 0x429582370e62) (w 0xe1c04d4097817e 0xb6c06d83fb072a 0x76c0ea890d125a 0xf0c29185f9034a)) (q (w 0x179c2f2859516e6 0x269c77c89af0e4e 0x19405f8097136a 0x20f401c808312aa) (w 0x29fc47587c90fda 0x152405e88df1696 0x151421284271752 0x1439888e115a2))) (q (q (w 0x25e000852b046e 0x328c74e82151795 0x23ac4128955007e 0x10945d48097017a) (w 0x1cc44708ad10a8a 0x13ac000852b000a 0x2292002c2370106 0x250c007809b802a)) (q (w 0x2d4c05fc51b0a22 0x142ce85e512d2 0x2ea451585950106 0x14ac39888e115a2) (w 0xe452a82370002 0x2d34626410f817a 0x2ea4515810f0ac6 0x238456880010a56)))) (q (q (q (w 0xcac39888df14fe 0x2f401c8a55012e 0x53e1dc879c821f 0x29342b1810b12be) (w 0x237c53f803f000a 0x14ac398810f012e 0x2f411b8065136a 0x3b7c66f8d1c807f)) (q (w 0x2dc20b4c955042e 0x29340b5c7230d7a 0x24f42e68e2d02d2 0x3b7c1fa87ca82d3) (w 0x1e744028a4d053e 0x174426d83b915ce 0x257c0b4816501b6 0xfc253859d0bca))) (q (q (w 0x1942a189b50e2a 0x23ac412808312aa 0x25c05e88df1696 0x109c5d48549021e) (w 0x1cc44708ad10a8a 0xfe000852b046e 0x3c00a80131155 0x16c42e08a37017b)) (q (w 0x1aac75b8eb082d3 0x28920bfc8fb042e 0x61e0e58a370372 0x5fc0c38a3712c5) (w 0x2d2c47588250106 0x2ea4087809711be 0x2b44295803f0002 0xfe11b873111c2))))) (q (q (q (q (w 0x42c2f280050ac5 0x29fc041852b007e 0x25c11b873111be 0xdb447d8304800b) (w 0x439888df1696 0x8dc03289bb0cfe 0x601c800514da 0x37da002ccf71549)) (q (w 0xbec72440399c92 0x23846528038807f 0xd7c4d2403985f6 0x264a032c0010eda) (w 0x2b445d480838372 0xd7c398899911c2 0x19455980010a56 0x13ac272847e80cb))) (q (q (w 0x43e0008aa2812f 0x38c0c0852b12f1 0x33b4731810f1352 0x362a032c52b00ca) (w 0xfc4c5417f807e 0x15242568d8b069a 0x1cc44708ad1194a 0x429589a51312)) (q (w 0x21fc658418792aa 0x43c1af81868313 0x61e03285e50bce 0x63e03c86771809) (w 0x14ac56d80390e61 0x26a4731800112aa 0x17940c389f3021e 0xe629580650bce)))) (q (q (q (w 0x33a032c69b07ad 0x18620c3c0150026 0xe8c63d86c70d96 0x1d9c37586f70d72) (w 0x26620dec3df0386 0x25342f082650106 0x74c20c8955037a 0x43c4c480e31256)) (q (w 0x2b4453f85490a8a 0x266c39888e111be 0xe4041c0010a56 0x7f4502410f86be) (w 0x32d465141bd8cda 0x1d5a0f0c6dd0b42 0x78e18d81f7050a 0x5641f186fb0701))) (q (q (w 0xa7c13a8b9f1012 0xe0c1c5839b0fe6 0x1e744f581e103c6 0x1e0c132841b12a6) (w 0xbec01f89310302 0x2c1c56d80e301ba 0x151420c8023037a 0x2b4447c8a7f1696)) (q (w 0x23ac47088df0f2a 0x44c689dd0a56 0xe467689e913e6 0xf846254039821e) (w 0x1cc20f0c727021f 0x128c2f440398072 0xe473141e38942 0x362c58340398a56)))))) (q (q (q (q (q (w 0x2a942128453095a 0x1c8c3558545133a 0x2dcc3b38ad11696 0x1cc41ef88e111be) (w 0x2554000852b129a 0xd7c2ed85df0bc2 0x7962958e630072 0x89e00780151115)) (q (w 0x16c428882399286 0x264c2ca85c10bf2 0x7744708ad11752 0x429589990e62) (w 0x79601c81e506be 0x20a11ec1c915d5 0x2022041c1e506be 0xfa46dd41e59aba))) (q (q (w 0x183a12fc80504b7 0x5544f042618bfa 0x12b4212841b13d2 0x15242a28d8b0832) (w 0x1cc4470803f15a2 0x177c2ed8b0715b6 0x277401c80010a56 0xc244fb42738106)) (q (w 0x390c0d0427b8df6 0x203a142c119014e 0x2384568854901c6 0x20c1398b070e62) (w 0xe6000852b0072 0x1c041848b0f0ed5 0x5fe295817e8107 0xe210fcca9043d)))) (q (q (q (w 0x3b9c2b142738ee6 0xf2c0858bcb0952 0x376a146cca3095a 0x4c04d42a38cbe) (w 0xd6c4d2409b801e 0xa9e01c80010ede 0x882155c5951cbd 0xcd419b83c90c52)) (q (w 0x16cc04d42218aba 0x2954295828d09c2 0xad61f18274855f 0xb463b382cb87d2) (w 0xabc2ce809b0d6e 0x170c0dc8c53037a 0x24040ea896903c6 0x5fc17d8949112a))) (q (q (w 0x276c4e08a5501c6 0x1064011876f134a 0x2b4453f85490a8a 0x23ac47088df104a) (w 0x14ac06182a70e62 0xa9e13980390002 0x2512157c76f0071 0x36c44d242df8b2a)) (q (w 0x4153832b055e 0x2a946e78632854f 0x19b434b861c855f 0x2d4c2ec8238860b) (w 0xa3211cc5950396 0x2534146c5e70bca 0x29fc2d885c10472 0x1cc447588df104a))))) (q (q (q (q (w 0x14ac4cc898b1326 0x255415380390002 0x1094213835b04e6 0x16540c74313883e) (w 0xcbe2fe8610831f 0x2194651814b0f05 0x2d242a243698b46 0x2c7a189c52b0626)) (q (w 0xdce188836d8002 0x1d9a164c3e90591 0xfa458e438787d2 0x1ae44ce87671962) (w 0x5544028993146e 0xd6c4cd8741184a 0x2b4453f85450832 0xdcc39888e111be))) (q (q (w 0xa9c000852b0626 0x38c66e43138692 0x2b442a489a7139e 0x14ac189873111c2) (w 0x26d21b9c273054e 0x17144cc439f8b8a 0xaac51b8a4c8743 0x158c55283d381fe)) (q (w 0x158a1eac4eb09e2 0x219c11085fd07a6 0x24041ea8ca30b42 0x45d483a11ea2) (w 0x237c5a58a7f054e 0x22540f1816501ae 0xfc3c487df02fe 0x37406185450046)))) (q (w 0x14ac4708ad10a92 0xdcc17d8901168e 0xe439888eb104a 0x5941cf8f4d04e6) (w 0xfe13982a70626 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,28317776298909169624835092882556359134184931999748),(2,4464607518978239930438),(3,127557242003632),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,10920940888539839766533),(28,36573917221512752847822912),(31,4624840047261683744458810875109461),(34,128450951049373550557331463),(35,65289705718876147916390548),(36,118761685328007),(37,11437373172956054994975),(43,59847953106111429574983815),(50,130307497402559),(65,1107989974085951660),(66,10921269719486788083750),(69,7563957791726800871560),(75,12101532538946816909380),(76,3189150858733424164177580376726053472253952017),(77,1135026966690889852),(79,108202919607636518030991401),(80,99135754523020228232028167),(89,16980123831),(91,1139536056761712694),(92,2150158273491421285300415744196626),(93,106113677393948),(94,1035947774888738918),(95,9298172442926567202940),(97,1491011),(99,7674633752569565028492),(100,7674750854956036792462),(103,65894058146388948185825332),(104,130869245464505973024653331),(106,7748447747163028619411),(115,8043708269823003770934),(117,1116979029250982008),(126,959382182841196677),(135,16510279852),(141,11363433064927097757716),(145,10478016374284734406676),(147,118761685704851),(151,1139545958608519357),(167,139103724544159),(170,139103590490308),(177,102265185853586),(179,15503728799),(180,139103322095718),(181,16980435151),(190,122105418783589787358388268),(192,864743909845631004),(194,2535556242401824443232662807896093),(195,981897982156111924),(196,12581143376865792696342),(199,123708548612265),(201,3813571723627890767800320986483685151341797397),(205,57430433512784046031290513),(220,15101141152),(221,15504023718),(222,125907236135081),(225,1107991623957209245),(226,846840451219166216171825692679),(230,106115489849489),(231,1013416029701980302),(235,7121298999746992775313),(239,1391642524783001622),(240,1499308),(242,137455463661727),(251,51177306242105847302383458256748167174),(252,10773348927599370608644),(271,7261830578286269596025549368918039),(273,10847144912193109417990),(275,8043708269822064246824),(276,9076843046387410460847),(284,68010121052583864619491368),(286,106113676853276),(294,100067437764742),(301,1433759),(302,9187586568371679535305),(303,139100905971871),(304,13134568226422474448932),(305,16778797239),(306,465523892145832307759323987083322233970709),(307,1806001728584532012),(310,118761685827743),(311,864795044384989340),(312,107598235323379625314820132),(313,36573917221513852896338005),(314,12483674284),(317,9334917292493194551454),(320,1013398437313626140),(321,7424248373700228114256261640806441),(322,65894094841707167799722119),(323,1139545957735333940),(326,31243054257749498360662367534116340192208549568516),(329,73752924623199418436657316),(336,1139511323119058996),(337,9003051565391419875492),(338,86441664311034065799340054),(339,76166791225226217199951957),(341,8301940149613870891156),(343,906280312082334367367880622150),(346,105015038804127),(350,15302434965),(356,96218006151318),(357,12819202207),(360,15973318815),(367,123708548628649),(369,106115355779217),(386,1139536612960837796),(390,1387177408666705956),(393,54708357927066549348917333),(394,1013395682897412124),(396,148568824826192081376132628492),(406,9335065899180564742172),(407,13134550211474074664996),(413,2109625640725028670359478737354774),(415,9002984002601855000597),(417,127008023060648),(421,139104932954300),(428,75264118746180303827091656),(436,17614218290704270198243232708567285764),(437,9113790580479540109508),(438,4464580488033418526772),(440,1062977069368598727),(441,450646748217099932816129040438),(443,130870721258093759498174490),(451,15973343391),(454,1711436585125765149),(465,106115557081245),(467,103915996954781),(470,16712114407),(476,16980025517),(491,12953575596),(496,12819292332),(503,136903627808918),(507,1099008066954502340),(511,604186074354943536044875022504),(515,80273342496835),(519,125908377215123),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(532,59488956659663841706005026728650768388),(534,11953940565911115702276),(543,954875284611965060),(544,4949484888639168088682494141178004),(545,1026937276964839556),(547,11363577185613537157125),(555,12027736550504854511622),(563,118761685901447),(566,1035945575865450695),(567,963883583378350214),(568,1035941177416278150),(569,1035945575462789254),(570,1035945575865442438),(572,139100905914525),(596,1396163717401862163),(597,9298230997419579539660),(598,15053020595190753755202),(600,112709740839044),(602,186930197864468),(603,113809252466820),(605,107606942200102011332534308),(606,120406322233476),(607,89464348038150891925479432),(608,127008023060627),(615,126035128835749417312296977),(620,1067469673342738564),(627,13208337187768711651407),(630,556753465871342752221904209435695251767302),(647,810739199237718068),(666,11363649242107861958661),(669,1031448024021803144),(675,240188780588241035894852943892),(692,118761685827734),(695,14430052487),(719,1531276106215890964),(723,15827855906080488570906),(745,138553499222172),(748,1013428677307343008),(767,127008694149255),(769,15436906723),(774,267426484283635819374929559620),(779,108202919607636520111628361),(782,1062977070777794724),(785,131401304367238),(793,13208413748962578186278),(794,26296424243129542303277076),(798,574474002033395896488501248134),(799,1071984270166769830),(829,589428548463732511108972005697780283940902),(834,7342524804698291224711),(835,1396220899052937269),(836,119989023840511190087385094),(841,1639370194458083372),(842,1639378441399271468),(852,1135037413527748780),(855,201218077605934),(884,1945622115810689074),(889,76473302878739515617616004),(903,139103590383803),(927,1819522427433730106),(933,74357940935341590908985522),(938,1139534411386306588),(947,1949886),(948,8486322015906839584791),(958,1751936540138848260),(959,1121531005711491109),(960,1769950938648330244),(961,1787965337157812228),(962,886396201694677381888801579044),(963,124824616379946375282081811),(964,1823994134176776196),(965,1842008532686258180),(966,15385071003414905397316),(967,229253879316500),(968,31133308234815862091358230),(969,3514653),(970,3547445),(971,1860016886029533206),(972,1751958533056086060),(974,15503556767),(975,105015844151461),(977,3300654586388159914529773949965984495220867076),(978,3318031),(981,1769972931565568044),(982,126034501461787381667758092),(985,16711999714),(991,9298023808193663434908),(992,139104663568468),(993,3547421),(995,3514655),(996,3547423),(997,108210298305266001851637801),(999,139101174472878),(1002,3252517),(1008,3350823),(1011,3449129),(1012,3481897),(1014,3547433),(1015,128452353101016640017170444),(1016,126941269622481847775969294),(1017,1783483730447679532),(1019,1819512527466643500),(1020,1842030525603495980),(1021,126035017979635242799349786),(1022,14352044320389790793794),(1023,14499618272979467206722),(1024,14794766178158820032578),(1025,14942340130748496445506),(1026,139100905971886),(1028,135251608567967),(1029,123709555286175),(1030,15237560095721782919194),(1033,2531625),(1034,160950945671151468505186172948),(1042,3547447),(1043,125909182521477),(1044,1108012515215138985),(1047,32038895686789422668677150),(1049,267426484283635801780595769380),(1054,3547457),(1055,139102650802335),(1058,169880251416596),(1060,135255903707313),(1061,3187055),(1068,3449161),(1069,3481929),(1070,3514697),(1072,26296534901074886576562205),(1073,544994935452770340),(1074,14610298737421724516418),(1075,1878068121400131634),(1076,1801508028924248122),(1078,1135034664748851407),(1080,1139548157161939118),(1082,16510361772),(1083,9335169511116435325048),(1085,32644834507272616415928356),(1090,1535796200598241340),(1092,80273342496875),(1094,1026900988382969956),(1097,900800198816596040),(1102,3514721),(1103,954843394345042004),(1105,864771401797632064),(1106,1134987379439861884),(1107,963850593599782998),(1108,819735405523927094),(1109,1035908187637710950),(1111,127007351972033),(1112,3481957),(1115,2941225),(1117,3449191),(1118,3481959),(1125,1008886589873487968),(1130,12953534641),(1131,1860053722890649650),(1132,107598382910851808959569961),(1133,126034354072493372836585513),(1134,250089580634849888059726635013),(1137,28253823080),(1138,139101174489269),(1139,3088743),(1142,1134992872366907445),(1143,1026930674324283433),(1144,8449581680390435315848),(1145,15503728817),(1146,1117012568181407864),(1148,3416445),(1149,13208364209366676987945),(1150,12581165904211053658180),(1152,11437373174605322534943),(1156,28412966863738020437475350),(1161,129757943226576),(1162,1544768760739938326),(1167,8043748802220925706372),(1172,1032518466509423057179855462468),(1177,1108005919353659542),(1178,1071984270032773325),(1185,1013429776953188487),(1189,1035953266741813289),(1194,67),(1195,711649014467035166),(1202,981897982156251301),(1205,58337533764411983830040709),(1206,107598235332395619655786537),(1207,1040433780048076967),(1208,1035937876733272169),(1209,1176501089039917271056484411686916),(1210,4464575992129231691817),(1211,1878056575655624777),(1213,544991085953957961),(1214,16443564239),(1215,13909227874932750721044),(1216,886396201694690895436865437737),(1217,3136315820688974053396),(1218,5132068673496697549942326563209236),(1224,8302007721203017785480),(1246,1531279404348096589),(1250,9003074085041039106244),(1251,8486403092793753395252),(1263,129757875667113),(1271,103374594995273491332653087),(1274,824256599485046934),(1275,9335160492370966266014),(1277,983027757818548728225922727940),(1281,810733703222796349),(1283,9298185943824139755625),(1284,139103590326429),(1285,12581143384562709635110),(1286,1062977070777794597),(1288,26296534923593984560586772),(1289,1040457420756091049),(1291,1116972980930379896),(1293,257522661737848336671320866857),(1299,229254013558804),(1307,2072807),(1320,15503646879),(1335,1139516263136411678),(1337,12618036868861838114889),(1338,12618036870511105556559),(1339,1139547059461750812),(1340,1540282755446382614),(1341,3416421),(1342,118761685926086),(1343,3383639),(1344,12654934849062871531528),(1345,3383607),(1346,1949907),(1347,1540282755446104086),(1348,1396149973036736534),(1349,11437373172956055117855),(1350,186922815889428),(1351,118761685926038),(1352,118761685926047),(1353,14027448510),(1354,12617964806318856790047),(1355,1013428127551529110),(1356,73752444949314405024301189),(1357,126456656355462),(1358,8053588008),(1359,1067452076055625780),(1360,1067469668241670228),(1361,12147228712),(1362,13208364209916567396422),(1363,119305065365576),(1364,136903761068104),(1365,119305065463880),(1366,3468379745758919294996),(1367,11400380605617169367072),(1368,16710631464),(1370,869282149592907918),(1371,977373484559269928),(1372,1139547611433074904),(1373,1121531562716569813),(1374,12147687464),(1376,119303454752840),(1377,119303454769224),(1378,64987179143083960426365063),(1380,2941271),(1381,2548021),(1382,9335011881281052475456),(1384,3416405),(1385,1535780805556174880),(1386,9335151507164830122180),(1387,977386677893398592),(1388,105557411676200),(1389,4295409704),(1390,1139538264443338948),(1391,9187541525778134745284),(1392,210474592166844174227206209548),(1394,8053489704),(1395,139104597409980),(1396,8412724170455587283040),(1398,19949268407121976427069444),(1399,262468981064678267941168398340),(1401,977380083239551028),(1402,85766202261532),(1403,1396146124410445839),(1404,1697903792319922196),(1405,977366887489404956),(1406,1387138925356941332),(1407,136905640345652),(1408,1116974629257904180),(1409,139104060145843),(1410,106114952101928),(1411,4295393320),(1412,139104663273524),(1413,262470492037476332793191841836),(1416,76473782561670217097289904),(1417,968384434159108228),(1418,129757942775983),(1419,15237433991081509568534),(1420,257522057164172478927826354196),(1421,117659086274612),(1423,3624304680),(1424,85765531172892),(1426,3416373),(1427,7181090856),(1428,11342381110),(1429,2793781),(1430,1535756613347213332),(1431,25692699239112873404039188),(1432,25692699239113973116993556),(1433,119305065381960),(1434,1139548161053663293),(1435,257522057164249056065618214932),(1436,139104932921560),(1437,2150190453584585897409895756611588),(1438,128150748948012475185659933),(1439,3514709),(1440,810736450055700532),(1441,963858837386477632),(1442,88521222914112),(1443,88521222914078),(1444,22885113960),(1445,3383655),(1446,15101141151),(1447,1139541563179573456),(1448,13171443699621292458022),(1449,123709555343519),(1450,1071984268623323333),(1451,1139538263033618601),(1453,136903425425460),(1454,16710549556),(1455,136903425425462),(1456,11400556238304780271652),(1457,10957658747848140128288),(1458,8560320698775009566884),(1459,8560262140434176311432),(1460,1387154318989631508),(1461,9187586568371679437001),(1462,10921215642752396894246),(1463,1121530463204991192),(1464,16980558062),(1465,16980558014),(1466,886458763938104537795170590758),(1469,1387141674270367780),(1471,1396149973036736550),(1474,3514711),(1475,2810167),(1476,89464348029142593159110694),(1477,76473634987712128990462130),(1478,1531270608053510173),(1479,107598124629397786098835497),(1480,8412616123095850721344),(1481,1540282755446382662),(1482,8781695134059420057773),(1483,130857454665901),(1484,136904768676053),(1485,1400671166997774358),(1487,16845750444),(1488,9335097462319832539309),(1489,1071984268556165296),(1491,257515709381291302889053274120),(1492,1531279404348096585),(1493,9002984003701568995476),(1494,7010605009111549714582),(1495,74357940935341591244529842),(1496,8412616116498780954676),(1497,8412616117598292582454),(1498,15975348768584749072392),(1500,851279296895164548),(1501,5111783781967674717941609830908100),(1502,130857723297997),(1503,139104194724045),(1504,15827774833589406449732),(1505,9335097462319832473764),(1506,26297162157928486757777430),(1507,1013423178742210624),(1508,186930197864530),(1509,11437373174605322436639),(1510,139104731644094),(1511,1396146124611698710),(1512,1540278906014556182),(1513,89464237222577360865640456),(1514,130857454641328),(1515,25692699239116721896177684),(1516,1121524414547656776),(1517,1121531563521933527),(1518,1121531563521933513),(1519,9297807599670038765609),(1520,136905708339413),(1521,1396198901304148006),(1522,11437274089915827929119),(1523,186926976639058),(1524,1108004270019092630),(1525,135255903658143),(1526,7084252354570109820981),(1527,124825649627337670324174870),(1528,62870636662092569238446216),(1529,2150128559605231334346751075393563),(1530,120411020517574),(1531,9076770979996205637767),(1532,423386199433068564),(1533,1139548161256030396),(1534,841868142865338988141386137620),(1535,886458763716739078921877053478),(1536,267426484283635815526437519368),(1537,124825428261900238379884582),(1538,8560302678878136598664),(1539,1535775307192647702),(1540,3800421139085892173844),(1541,257522661737839327822597111828),(1542,123709555335328),(1543,9261373529272213880982),(1544,389300641935207681905832873525591345864708),(1545,226505100247108),(1546,9076870067985174544455),(1548,1697908742404227094),(1550,75564874335441879278280861),(1551,1108009217821417622),(1552,1035937873579024425),(1553,819750800968704151),(1554,139105000005820),(1556,972894631594852533),(1557,1116998269093740641),(1558,1071983718196297894),(1562,118211795779765),(1563,386578382675346380550001040468561434411025),(1564,99135754491495030840434705),(1565,134706147893431),(1566,2109625640725028683870277619466262),(1567,13208332683068834390054),(1568,119989097627488584571437060),(1570,1026940575633997924),(1571,9076870068535266418886),(1572,9335151503865019818162),(1573,16510337196),(1574,9297978755151536250903),(1575,9261364533069014925476),(1577,9298185943824139460677),(1578,1013428127148458119),(1579,972895730502197383),(1581,9224218816401206665373),(1582,1139545960957616228),(1585,1783493629475127340),(1587,15101255825),(1588,16980304062),(1590,139102650900639),(1591,108202698242201285109932073),(1592,65289669037080275546341511),(1593,972895731106570441),(1594,138550612820022),(1595,981897982156210240),(1596,11437229051169969717255),(1597,869298093987987615),(1599,137454927143102),(1600,16980418748),(1601,139104597016749),(1603,139104127295679),(1604,869298093987979421),(1605,37480722203628425615786028),(1606,1062977069301235887),(1607,32038895664264827462058000),(1609,25390246441303524251942918),(1610,16980558055),(1611,16980041887),(1612,1603340298196131876),(1613,1139542110049312935),(1614,108211478896886720403791879),(1616,11437229051170506792998),(1620,13208337187768711176199),(1621,13208337187768912715823),(1624,12618036865013211799574),(1625,841831266974903526344485814276),(1626,108202698242201286787850313),(1627,20737630312),(1628,4464598511778850840644),(1629,307042075775561167789715668996),(1630,139102650818719),(1631,7932964710997578661918),(1632,255046176679795867854066466838),(1633,1396220891536703526),(1634,1139544859096899772),(1636,127558852673712),(1637,13134568226422474448964),(1640,19932323944),(1641,120410953269398),(1642,37480722140567033904218156),(1643,1892542),(1644,127008761372873),(1646,1139534412997115932),(1647,1396163716931960851),(1648,16779108542),(1649,3088713),(1651,99135754595085519656919108),(1654,138551350992993),(1655,9298285048309339881502),(1656,9113790554087837958292),(1657,5111771402567281864138860839272596),(1658,16980558031),(1660,139104597156028),(1664,14905446628855839596585),(1665,981902380337037398),(1666,1108003720128938134),(1668,186923084324932),(1669,1139547058992291960),(1670,129757943013552),(1672,31133566412661804285370376),(1674,99135754586070623149162501),(1675,1108016364714123462),(1677,127007351972016),(1679,118761684787223),(1680,1108005919353659527),(1681,1117012568382709880),(1684,1135017063770292289),(1686,15385651967766836191300),(1687,1135032457134612545),(1688,13909268417774421852182),(1689,1135007168165584950),(1690,12101951378659562012680),(1691,2040039),(1692,1108016365787996358),(1693,2941239),(1694,1616826354777866278),(1695,135251675676831),(1696,2109531549725444853037173026586632),(1697,9334980354983343661120),(1698,4464580491881843695638),(1699,118211594469526),(1702,107598382910851810973065293),(1703,70125667467949770584162437),(1704,8560262142083443769477),(1705,1396198901773951014),(1706,1040450275608019076),(1707,252563344724350999821138575364),(1708,137455463809199),(1709,1135024760351801409),(1710,137455463686303),(1711,136905574121688),(1712,107599010100150317097787465),(1713,3456759802610970310560007358970267057571020804),(1714,8781695141207319584934),(1715,196268530483268),(1716,4706088535477877643381044008779910),(1717,11437445232199360462895),(1718,11437445226701466550279),(1719,215511728767022),(1720,1108012517094400198),(1721,1121527164670107874),(1722,1076486768202145926),(1723,123709555343553),(1724,9187451443338951557268),(1725,139104194322604),(1726,1932090974889607188),(1728,99135754586077220420763656),(1729,1108009217821393055),(1730,1044961021591658672),(1731,1108004270019068087),(1732,950370032092782724),(1733,15089819494550180372486),(1734,119311306784854),(1735,15237506058024617820198),(1736,3468379745757912358932),(1737,1139541009127735336),(1738,31133566520765790011670601),(1739,9003074085041173471396),(1740,1121526065091354820),(1741,9076770979996407218326),(1742,130857722839121),(1743,12618036868861838041110),(1744,16980582590),(1745,15200585535083281694728),(1746,1062977070509400240),(1747,267426484283635822124312592404),(1748,1531279404348022804),(1749,123709555286176),(1750,123709488177312),(1751,136903760986196),(1753,1387141674270367764),(1754,229253879316548),(1755,25692699203084076385017876),(1756,3136315820688974168093),(1757,1556655),(1758,7932955736241568268438),(1759,129757943029936),(1760,9150634525732254580777),(1761,20871848040),(1762,262463237744553761983627837444),(1763,1695934),(1764,609136020532996765652872659078),(1765,9076843046387410657481),(1766,1044962122311262409),(1768,2048231),(1769,14430150815),(1770,118761685950647),(1771,1071986467646464175),(1774,68010047279112320812572822),(1775,1652857348336697348),(1776,11363577191111095369757),(1777,981901280825409620),(1778,8523368657784919343254),(1780,8412679160296561352741),(1781,1067452079008948356),(1782,9076838540037729075366),(1783,9298059812248247607377),(1784,8449581680390569533588),(1785,139103590424749),(1786,1396220891536703510),(1787,2150158272886700134584118252052486),(1788,257522055762161382530610438152),(1789,1071984270166999238),(1790,7383678546517717019819654160678953),(1791,139104731127967),(1792,2924853),(1793,21763099804354644795244548),(1794,136905573990601),(1795,127558852591782),(1796,16980582638),(1797,1040450275608510671),(1799,604186074354943536047022735557),(1800,11363757329598631878676),(1801,13208945174268498165830),(1802,15827774829740914409480),(1803,136905574113496),(1804,1121531563521908952),(1805,1108004270019068039),(1806,137454927274174),(1807,232751467765222564116929134614),(1808,1139547610493419735),(1809,9335007374382420172932),(1810,4949482416688578056024804088381572),(1811,1652879341253935148),(1812,73753182904656193365115080),(1813,206716307021865),(1814,1008926177124515936),(1815,12617996332616565317651),(1816,16711999717),(1817,262470492037476332790507159556),(1818,626473226745202418463415222453),(1819,206716306792489),(1820,70126220906298579530875015),(1821,138003206561927),(1822,981889732597473426),(1824,103374594981762692249214998),(1825,539799589239986660098893299854),(1826,123709488152759),(1827,122105418783589787157012521),(1830,1400671166997897238),(1831,28412966877252667945951263),(1832,1022632168259496368033604354070),(1833,1072180899670766655730818007062),(1834,2941237),(1835,9076770979996205891767),(1836,113945317250806005604073494),(1837,13909340484167639949353),(1838,626471413061271037147977580700),(1840,1013406682913554568),(1842,11363649242107862130708),(1843,15101264017),(1844,4464580473187864035364),(1845,16980435134),(1846,1556591),(1847,11363649243207575085076),(1849,1108003719927611415),(1850,206716307038249),(1851,972895727750643847),(1853,2028486098790218399601680219283477),(1855,119687567288493311217205314),(1856,17614096571487847391846150224063021060),(1858,9076870067985173766183),(1859,107598124516805045628854313),(1861,544992735355641876),(1862,1387199398966370354),(1863,13208337187768711503919),(1864,9076870067985174806567),(1866,36573843357957120254713887),(1868,89464348029142593159110664),(1869,36573843430014714292641833),(1871,31133566489239492303028265),(1872,2109625640725028670359478737354783),(1873,4464575970687882534953),(1874,11437445230550093045801),(1875,864759304619032604),(1878,169880385658900),(1879,12544168813478311010341),(1881,13134550210374361653293),(1884,2150190453584401461496005454520324),(1885,881444743842984925567394422825),(1886,16980041909),(1887,1072180899449401205105204060198),(1888,3210116307782694486036),(1889,186922815889476),(1890,11474329710398611537961),(1891,11363649245956354228265),(1892,1035941177416278159),(1893,11474329710398745780265),(1894,12544240880419607224340),(1895,9003074083391570214949),(1897,1531279404750774345),(1898,1643872141999194156),(1899,3991977687542609296293890848450006720660520964),(1900,2150098845719447346883892655210500),(1902,107598235323386772274356229),(1903,108203325431501441642864647),(1904,15975173135897138167840),(1905,17613609726801645310645872814238875652),(1908,8781690634857772146854),(1910,6004316231099598000573751083728900),(1911,1108020213004820630),(1915,1134999473195065384),(1917,93091014645392451370721300),(1920,1135006070264832052),(1921,11363649248705133256724),(1928,9298064316948259307644),(1929,869275001425002550),(1931,105557411676212),(1934,227056332455986),(1935,127007083511974),(1946,123158255108150),(1947,138551418126390),(1948,15504023750),(1953,855784546461073558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c408a8119019d 0x72c2ec82ab0b82 0x1654212828d129e 0x26244da8bb1136e) (w 0x2ea418a40cf8a56 0x38c480893f127a 0x401f80cf05f6 0x23ac41280c3054e)) (q (w 0x8c06b88df14fe 0x238456885490a8a 0x14ac01c83130e62 0x186201fc37304e6) (w 0xa1c54f86f70cda 0x262438886050e9a 0x151420c82a70002 0xc4c39888e115a2))) (q (q (w 0x33e01f82730a56 0x5965a382811279 0x26640bfc5c51255 0xdac0f241e38002) (w 0x1d0434b866d037a 0x3a32110c95f0e22 0x78c61283050706 0xfc06782fb01c6)) (q (w 0xa9c3a0827306e6 0x151420c88eb0f2a 0x1cc44708ad10a92 0x754590403f8a56) (w 0x33c1a88998819f 0x38b2067c0e30656 0x24f435b85cd0b72 0x1d54132832c83c7)))) (q (q (q (w 0x151407180cf03c6 0x237c5688a7f0a92 0x2dc4150873111c2 0x1c9c000852b192e) (w 0xc4c01f877312aa 0x266201cc039054e 0x1dbc4f3403f86b6 0xfe000803e819f)) (q (w 0x9d2132c76f12a5 0x964139c2e105d2 0x6fc4a942818cee 0xd7c4f3423d847a) (w 0x7740ea8930851b 0xa9e0008ada8543 0x2782189cdd11281 0xb341fd431586be))) (q (q (w 0xdae27d8760865b 0xed42028bad11a9 0x2a8c4c48b8d1256 0xf7c295876d134a) (w 0x2b444c6894d0392 0x351447080ff0216 0xe415380010e62 0x15431b847486e7)) (q (w 0xe861af8372873f 0x201413986b90dad 0x1a743af84d30752 0xe021e9c7150e82) (w 0x14746a143d587c6 0x1e433b84990a26 0x51c129830487eb 0x8f41fa859b1722))))) (q (q (q (q (w 0x35c20c8931088a 0x15242a28b8d0abe 0x238446f8ad114fe 0x3fc0858b070e62) (w 0x155c2a18ced1a8a 0x17ac000872f0a56 0xe841b98039054e 0x3c7c3438e6a847b)) (q (w 0x8f63b9823c84a7 0xdce39186bf1799 0x364a1d0c001160d 0x2b9c11c89931752) (w 0xb2440285b10b82 0x26944a687150396 0x1cc44708ad106b6 0x351407f836d0216))) (q (q (w 0x1dbc000852b007e 0xfe01c823d0742 0x271c39182871381 0x157c0e580d70556) (w 0x2b4453f894f0a92 0x238446f80ff0216 0x26d41b687311a8a 0x4295803f1312)) (q (w 0xe411e83a10ede 0x148c33b86d8807f 0x414689988473 0x26641a889ce850f) (w 0x1fda146c23d0002 0x35ac25688670e7a 0xc6a1b6c4510bfa 0x29321d0c38f03e6)))) (q (q (q (w 0x10941d0836d04a6 0x1e5441288e10a56 0xbec222873111d6 0x280407287891b16) (w 0x94c1108a4a84a7 0x295400089990832 0x94e1c287f68443 0x2b4429582210a89)) (q (w 0x2932110c73111c2 0x112c12b824f1c0e 0x8842cd8a21028e 0x1cbc2ab854301ae) (w 0x59422280011332 0x23ac3ca82fb1bc2 0x42c08285490e62 0x157c020876f051a))) (q (q (w 0x237c07f8ad114fe 0xa1c3988d4511c2 0xfc11e80390a56 0x2b42e180128443) (w 0x5640ad840505c6 0x67c3b384ff0746 0x24ac1ef81cf0592 0x219a056c98d129a)) (q (w 0x2ea405c8e7b0e72 0x2b415583150a8a 0x3fc0858a7f0abe 0x1cc46a288e111be) (w 0x429582a705f6 0x37406b89550072 0x88401f80e30542 0xd7c75340b99692)))))) (q (q (q (q (q (w 0x351407f810b015a 0x38c15080b915b6 0xfc11e80390002 0x2692056ce8b0442) (w 0x33744ed40b982fe 0x405c835101c6 0x1b4a0bfc0e30ede 0x73e33286b105d2)) (q (w 0x314c4be81fd0545 0x170c2a2809b0832 0xaac16488090b66 0x28ac2258a670e46) (w 0x2384568852b189a 0x3fc155832b0e62 0x43b780b90b8a 0x5fc085816501ae))) (q (q (w 0x1cc446f8a7f0abe 0x2b46a282210a56 0x8f401f80e30072 0x1d042258312849f) (w 0xaac1278949126e 0x5fc08581650172 0x3fc00080d701c6 0x237c53f855f0ede)) (q (w 0xe46a2852b0e62 0x8f401f8221015a 0xfe00982268073 0x1522056c01301cd) (w 0x1cc44708ad10072 0x108474040398a56 0x39e56889bc8173 0x5fe2258a810abd)))) (q (q (q (w 0x26ec000835b133d 0x3fc4fa42218072 0x1cc478e88de844f 0xe74442423d85f6) (w 0x8f4593424f971a 0x14ac00080390442 0xe65648cb08003 0x2f0a110c5fd1801)) (q (w 0x46450b423d83fa 0x1ad431d4115822a 0x95e2d988f48233 0xa1e2fc85c30a2a) (w 0xa3613a8b9f18b5 0x2ea2151cb97173d 0x186a0c4c52b0312 0x2f22153c6970cda))) (q (q (w 0x32743c542ab95a2 0x39fa171ca75095a 0x359c30843138f06 0xdb60218d56862b) (w 0x32ea1fac81f0669 0xc426c43f9898e 0xcea018c61f0c36 0xb8a200c453043a)) (q (w 0x1512171ca7f1696 0x14c342442b91fa 0x128e0ad88f488ab 0xd2a252cd3f1011) (w 0x37fc23c44c78d3e 0x1396603854489b3 0x2992279cb3f1751 0x170c12b44ff9ba2))))) (q (q (q (q (w 0x1a64217861c84af 0x144611b8ae48a1b 0x62427f451b8002 0x157e1f182728313) (w 0x253a2d0c41f0855 0x4a2d1c5e103ca 0x17040c3445d88ba 0x7d459845a58b62)) (q (w 0x1bac37b861e8bd3 0xcdc275836c8c0f 0xbec295856314f2 0x18262958d9486db) (w 0x182e5c68b2b1bc1 0xf2c727463785f6 0x1a4a341c5e10cbf 0x64c2a246859daa))) (q (q (w 0x179c2f28ad1170a 0x2a2c727881f1046 0xe4c2958a110796 0x75409c82868327) (w 0x27c44ec8637128e 0x4529852b0a36 0x2aac6d58a288d0f 0x1a1e1a886868d17)) (q (w 0x23d2356c3e31759 0x332c53246c58a2a 0x21b443c86651162 0x1cf6302841f1752) (w 0x1a3439e869b14b9 0x95c2f986b70dae 0x9d4295828704e6 0x294c0ea82c90d5a)))) (q (q (q (w 0x28540c9800112ce 0xd444ec8637128e 0x14ac28d8a7113e2 0x75434586870002) (w 0xd444ec8637128e 0x146c4f8852b14a6 0x1dc453841938002 0x27c40c980010d0f)) (q (w 0x142c56941938002 0x7644a38923171a 0x2a72345c1a503a6 0x41f6873d846e) (w 0x2cfc5c641938326 0x147436d47519032 0x64e1b181928eab 0x1eca3cdc5931b55))) (q (q (w 0xf0c1fd47a18bf6 0x1ec63c7881e8f53 0x24023dac2fb1201 0x38ca3e6ca95170e) (w 0xc723e9c45308a2 0xf141c284011b16 0x219c256880110d2 0x1d342958b2501ce)) (q (w 0x17f428d82fb0326 0x1784726890081cf 0xbec07383f48803 0x42c20040e78a36) (w 0x14ac3d8833487eb 0x109c2f4440185f6 0x1f5e6c5878b0bd3 0x37123edc91514f1))))))) (q (q (q (q (q (q (w 0x2f5c598838f03ea 0x128c0cf47df85f6 0x2cdc37283208947 0x38c2e289468643) (w 0x294c0c9851b0feb 0x170447a48098002 0x21146f0480f8b62 0x276417d85c5128e)) (q (w 0x146c295880906a2 0x206e0008a530326 0xc862a58b2b0641 0x17042ec85b111e9) (w 0x20ae5148aab103b 0x206e000881b0e79 0x40c987410311 0x8742298bc4905b))) (q (q (w 0x3712421c4ff1063 0xdb464e83c50792 0x29fc5a583350742 0x21f443988250f2a) (w 0x276417d8a150a8a 0x42958193192e 0xdb628d80e501ba 0x109473f88430f05)) (q (w 0x374072882d06da 0x276417d8741142a 0x17844b38193192e 0xdb6000852b0a36) (w 0xe02416c0010311 0x1bec06882810292 0x83c0218b730fbe 0xcdc2b183c30792)))) (q (q (q (w 0xe144128a7f066a 0x21f443981e70706 0x14ac2a58b3117ae 0x20b451482fb142a) (w 0x17844b38c9713b2 0x428d81930e82 0x54406886e88fbf 0x20c41e287830e7e)) (q (w 0x1d3429585fd01ce 0x13fc28d82fb0326 0x39fc40188010f7a 0x1e43ef8425084e) (w 0x18dc1b6882d1452 0x176c2ef8a150a56 0x64c64b89d90e82 0x146c00085e112ce))) (q (q (w 0x2a946b586ae81a3 0x5466e88a6501cf 0x21f443988251696 0x234c25684250a8a) (w 0x4143eb82fb142a 0x1cf4068855d021a 0x259c3a08c9713b2 0x206c2f085df0bb6)) (q (w 0x28540c9851b0a56 0x63c51440d18002 0x2ca21b6c419083e 0x294a39ec9670216) (w 0xdb45eb473f8b8a 0xbec39f89470722 0x146c295835113b2 0x20240008a530326))))) (q (q (q (q (w 0x170467a88f486db 0xdb454e47bd8b62 0x29921b6c001046e 0x3943c488311cd6) (w 0xbec50a852b01ba 0x1e541d087f717f2 0x221c1e183c50792 0x276417d8a790fb6)) (q (w 0x64c28d800106a2 0x3440008237153a 0x5f61e2817c8faf 0x1c8c35f83e91799) (w 0x1640bf84fe8fb7 0x28a42cd841f028e 0x155c2a180010a56 0x83c1b3828082ff))) (q (q (w 0x20946b58d630fee 0xc5443e81e703e6 0x3743c482fb0a8a 0xa022cdc5fd01ca) (w 0x183c107836703ce 0x219c34a8d6310d2 0x221c44083a1104a 0xb8c53a8811115a)) (q (w 0x232400482fb095a 0x22f407347df8bfa 0x2e4c4438883104a 0x16746918499088a) (w 0x106421287df094e 0x19dc51b8a650b36 0x362c469817f00f2 0x14ac59482fb021a)))) (q (q (q (w 0x17ac0008a150e9a 0x35c0c9874101fe 0x39e28d80e501ba 0x251c07381bf0e79) (w 0x39e000851b01c6 0x94a0bfc0011651 0x21f43ca831d1e06 0x289c40f8d6b0a92)) (q (w 0x17a43c48a3714ca 0x5fc17d810d020a 0x28540c9851b0a56 0x1f5c54e80e70002) (w 0x411b80d106da 0x39e1e5840081a3 0x94e52981cb1055 0xdb62e2860b128d))) (q (q (w 0xeac23c82731919 0x1c3c1398dbe8803 0x23d433686970802 0x251c24cc5cd0b72) (w 0x146c295817f0c6e 0x40688a5d0326 0x3460008237153a 0x29720aec15d04e9)) (q (w 0x325c4b3417f8932 0x274a28dc5e10327 0x165c2fc459b86a6 0x16c42e080ac8bd3) (w 0x1aac5b8473d99ea 0x36d445c86170faf 0x1f7e38e852b083e 0x2ac2400c5cd1a85)))))) (q (q (q (q (q (w 0x2c21f4803846e 0x206e5a584289013 0x2cba415c10d1061 0x1522416c1ef083e) (w 0x1a3446c4831965a 0x8542268bc49087 0x1c7c3338bdc908f 0x21362858c388ccf)) (q (w 0xd84427c3531385 0x22b43f6881a90a3 0x17f40f7860f116a 0xf5c5b9481b85f6) (w 0x21ae6f983d690cf 0x2122437c3fd025d 0x1a3440d487f8d96 0x7bc59b8985084e))) (q (q (w 0x7bc19048858bfa 0x1c7467a4321883e 0x38c49888011117 0x1afe35f8b70911f) (w 0x19bc4e1888513d1 0x199c39a89eb06a6 0x1c743a087090b32 0x22161be87068ccf)) (q (w 0x31dc13a85a90eca 0x1c245738cf90d4a 0x24c2448c71d0e82 0xe0c23c831d0ea2) (w 0x18046b986bd1122 0x1afc41689e90cb6 0x14ac1a989c305f6 0x210c573465b8e3a)))) (q (q (q (w 0xc8443c83831162 0x27844f48b9117fa 0xf8404f89c28643 0x2d2c3b087650d56) (w 0x2b9c352854910e6 0x1f2a352c7410a56 0xc744088a831696 0xe0c1a989c305f6)) (q (w 0x196c4f5844b0d4a 0x223c33389e10642 0x14ac1b0898d0e3a 0x286a190c8030e12) (w 0x196e23b89b71762 0x199e1b0835d1351 0x2cb45c643218642 0x1b9459b46a581c6))) (q (q (w 0x7bc20f882d0d7f 0x1f2e2d8803e8ea3 0xc8a05cc4090171 0x35ea204c1ef1d5a) (w 0xef623c83bd0d72 0x27b212ec66f04b9 0x1acc31f480386c2 0x27ac71889e8905b)) (q (w 0x16644f0864f0caa 0x1c243978735153a 0x210e1b083210c86 0x2a72447c5991325) (w 0x2ee2448c72f0c92 0x309456f861b086e 0xd7432789e10d2e 0x1c243978a9d06c6))))) (q (q (q (q (w 0x27a437b86f50c86 0xc8438f89eb1122 0x39aa190c84306c2 0x1acc36c4843998a) (w 0x39442285349123 0x451b8a64912b 0x196471448d18642 0x23f630087110d2e)) (q (w 0x39421386bf1129 0x245615b863e912b 0x1c4430c86f30c3d 0x39ac64386d28de7) (w 0x190c490c8f30d62 0xc8453288d1128b 0x25f647e8a5c92f3 0x1b4a4c3c357137d))) (q (q (w 0x144c36d49a18d56 0x1d0c46a842f12ca 0x292a4b2c61b0c32 0x1f3a4d6c9990ca6) (w 0x1bf44b249bd8d6a 0x1a5c3888c250e1e 0x1f3c46a8b1492cb 0x252c34b8c25074a)) (q (w 0x26724ebc7410c86 0x23444a289d706be 0x194c4c448d192f2 0x275c4ce4945936e) (w 0x31ec35688d492f3 0x275e07f810b12ce 0x1fa445e8edd0851 0x17f440f882114f6)))) (q (q (q (w 0x251a4ffc2fb03de 0x259c0e486a513ae 0x85c4ff83370216 0x26fc4ec81ef05f6) (w 0x268c2958357069a 0x259452e8a6901a2 0x1bac3b146a59452 0x31ec36786cb15ce)) (q (w 0xf0c08589670392 0x85c3a08ea5066e 0x26fc4ec82fb13fe 0x3444d18357069a) (w 0x1a943358a5d14d2 0x259452e46a59452 0x1a9454e86430c92 0x1a961908a2911a2))) (q (q (w 0x1b2e4c989651335 0x1c4434b8d0d1cb9 0x190c1af86ca8d9f 0x432686450002) (w 0x259a352c8d10d4a 0xbec6db46cb84a6 0x38c295834d13b2 0x26fc1da89470706)) (q (w 0x275e19086a5075e 0x2b6c17d8db915e9 0x1a941da852b0706 0x23444eb80010c9a) (w 0x5c40408c36876b 0x19341da8b068103 0xed646889d70002 0x297449180631a21)))))))) (q (q (q (q (q (q (q (w 0xb343a08c25039a 0x259c0e483df080a 0x85c17d8bc50216 0x112c295834d13b2) (w 0x259c2f0868a8d4b 0x14ac0ee81c914a6 0x23443528a9c8d17 0xc844c38321076a)) (q (w 0x42c16489668d4b 0x85c17d8bc501fe 0x112c295834d13b2 0x1f3c54e89bf0d16) (w 0xed446886a5075e 0x192c000468b8642 0xed646883b50d16 0xdca345c6631241))) (q (q (w 0xdce3e783b307ae 0x2972352c1ef14b9 0x19ac4b248d18e22 0x21f4729887292cb) (w 0x4c44949878a92 0x1d424ebc015001e 0x26f43694a058caa 0x283e38788d4937b)) (q (w 0x1b4c3a186b318ed 0xa5414784d7184a 0x180430d83ff0c32 0x27a44f587110d2e) (w 0x190c11b86530c9a 0x20b622d882c9437 0x2b6a200c4011001 0x152443e87951b66)))) (q (q (q (w 0xe0c200893101c6 0x19144f48697184a 0x190c2958a3713d6 0x1d0450d898d1352) (w 0xed419089f10002 0x73e34f81ce8803 0x1c8c13a896f0231 0x2246289889092df)) (q (w 0x420086531545 0x289e1da832113e2 0x291628181ab0be1 0x31dc35a85130da1) (w 0x3094387874304ea 0x122448a47438d2e 0x201435a86d10da6 0x2e8430c842f0e86))) (q (q (w 0x19344f089eb0c02 0x1a5c38a86430cae 0x326c24982808e87 0xb844f086d30db6) (w 0x27ac40283a90c96 0x186c37e8601184a 0x1d0c4c681ff060a 0x190c51389e90d2e)) (q (w 0xc841da89f10002 0xad2140c4010e2a 0x39ac3ed82b58d3e 0x198c51443058696) (w 0xa4436943218cc2 0xb9c5f843a98d3e 0x192444a881a876b 0x288c51289c903de))))) (q (q (q (q (w 0x357c1a5868d0b32 0x1006384852b06a6 0x35ec44a881b1391 0xd2c346869f0d86) (w 0x19cc5118a2503de 0x28dc29584010c86 0x124e5798d5e8803 0x1c2420089af0ce6)) (q (w 0x1d0e4ff8ea48803 0x3a9244acaa90e69 0x192413049159596 0x1aee35d86d084c3) (w 0x2894513c5991abd 0x13644ac4a5b8e12 0x27fc31b8901126e 0x298e4e4871d05f6))) (q (q (w 0x14ac3248b390b32 0x289c5114a6b8502 0x296e3848a5b14d6 0x19cc5118a631449) (w 0xa042958a5b0c86 0x10062008a3706a6 0x2d72229c4530c5d 0x1c242494a5b8656)) (q (w 0x100620089af0ce6 0x2b9c34f83e10ec9 0x64a249c7270e82 0xe3c1c287a30206) (w 0x29e44c1810394d2 0x1f944408427038a 0xa04295878f166e 0x64e2fe864903de)))) (q (q (q (w 0x23243f28a7b1bf9 0x1d340848d8b0206 0x39432481ef142a 0x40e1c78c9712ce) (w 0x1fb445e84530f45 0x40c53c88871106 0x29a41c783851676 0x19240f78281142a)) (q (w 0x64c06e80e50bfa 0x22d41668ee08207 0x9dc34f8dfd0dae 0x2dcc35b83c307c2) (w 0x1c9c324874d11ea 0x362c46485b91a46 0x325c4b38a150212 0x114e07189470b9a))) (q (q (w 0x1adc1e1832d0dad 0x140c2dc88f516e6 0x225c13085f10d1a 0x220453f883d14f6) (w 0x40c2298a79110e 0x173464b89670362 0x28a40c980e3128e 0x29944df81ef0502)) (q (w 0x146c3938a5d146e 0xda40b641038802 0x179c40c81c50f26 0x1f944408427084a) (w 0x1e3c59b81930646 0x251c07183910352 0x2854534852b0b8a 0x17f432481ef0502)))))) (q (q (q (q (q (w 0x40c5298c9712ce 0x297451b8a65137e 0x14ac41841038802 0x2d841d0419385f6) (w 0x64c0728d6305aa 0xbec10b89ff1056 0x7bc324810313b2 0x28544df8a5d14ca)) (q (w 0x14ac51b840114d2 0xa3c36d41038502 0xffc30d8491065b 0x383c33486011b32) (w 0x19a43008d9916de 0xffc14a861a86d3 0x1c4437a86f7184a 0xa200c6690d2e))) (q (q (w 0x3a946b58cdf078a 0x21f40f481ed104a 0xbec29585491062 0x357423c4453842e) (w 0x1a5c388874115ce 0xfd449b89591063 0x16644e482fb0c6e 0xa042958353112a)) (q (w 0x19a438884010e6a 0x100439a8af30206 0x220e08187110cd2 0x167417f84c90fa5) (w 0x2f5c5708aad0a8e 0x187428684190ba2 0x79c0f68a65036e 0x26141c18a37128e)))) (q (q (q (w 0x150c3a08ae7077a 0x29a434b87110a56 0x17ac3358281142a 0xcb430d44c98a36) (w 0x16e437e8d2307fe 0x19ac34b87110ebe 0x132626489be865b 0x186a2a3c7270f79)) (q (w 0x294a3dec3ff051e 0xef419645478a8e 0x151c26480e3128e 0x40c4418a29137e) (w 0x348c35d88f48993 0xcb423c85cd0b72 0x251a196c66b0d2e 0x13244ec832d0c6e))) (q (q (w 0x28a408182810a56 0x357a081c883137e 0x264c3398709111e 0x3b5a081c1031346) (w 0xcb637282ff05fa 0x26e2264c1ef10f5 0x114c52b45478cb6 0x25846ae8479060a)) (q (w 0x1c7431b8683127e 0x281452c89d10e82 0x196e14080c30a56 0x1a3435dc6550991) (w 0x1aee29586ba90f7 0x1a0c5b982cb12c1 0x1a7c35d89d10e3a 0x1c2457382810d1a))))) (q (q (q (q (w 0x11e46ff89608d77 0x220e4e8893f0d06 0x1e5418a86e50635 0x7bc20f8ba910fa) (w 0x220a18ac52b0caa 0xa041c183150e3a 0xc5635d865b01c6 0x29cc21587a11371)) (q (w 0x1a3434f88810b46 0x1d0438e834b1252 0x11dc5d889b70a56 0x1a34222860c8b47) (w 0x1b4c703860d8a06 0x9d415c82bf0db2 0x39ac2fd83a906f2 0x196e33087b30d62))) (q (q (w 0x196c4db86550a8d 0x26dc5d886550b46 0x40c23b8353062a 0x14ac43d834a862b) (w 0x241c3a687748b47 0x236c42b80a11b16 0x30c20f85a30706 0x19543a8831506a6)) (q (w 0x31722d1c52b0206 0xc542d18a4b0e3a 0x19842cb8b6e8b47 0x26d432a85470cb7) (w 0x40c18a85a3136e 0x383c56f43158e12 0x1a5c3848c250dfa 0x20c44b145478cd2)))) (q (q (q (w 0x274c31b86831282 0x2bb22d1c2810a56 0xbfc17d85e10142 0x187418e8a730832) (w 0x7b43ca8a7f10b6 0x21f4439887903ce 0x14ac2a489851812 0xeac4fb40a18c9e)) (q (w 0xc6a1d5c92f1062 0x17ec0f3862f1caa 0xa0a35dc6190c3a 0x209453f8b4b14ea) (w 0x10642a2887d10e6 0x20ac6c588d30d76 0x14ac1d582fb042e 0x19a434b828107da))) (q (q (w 0x38c06183830e12 0x168c327844b0142 0x19a434b83530186 0x151c3ac83830e12) (w 0x24f2050c54308ee 0x1f34071895f1062 0x273c22582fb08a6 0x30c2cb8a4f149a)) (q (w 0x181414080a106a6 0x19a439a869706d2 0x2862a184010e12 0x140c20c8bc1117d) (w 0x1aac36d861d013e 0xefc1d48291052a 0xcec085894f1062 0x85c5b983c306f2))))))) (q (q (q (q (q (q (w 0x271c3278a5b134e 0xda42a380a11372 0xc5434b86690802 0xa041f6852b0a86) (w 0x286384810308ee 0xa0434183051299 0x1c7c26c83531316 0x253429586371256)) (q (w 0xd4c4c582810d06 0xc5632387de8507 0xa0e18a82831339 0x11fc0e585030bd1) (w 0x25dc3e68857129a 0x196c4ce86470896 0x262c17d82831332 0xa04295841f06a6))) (q (q (w 0x672141c9890e12 0x16e423c803f0152 0x253449581750b9a 0xbec22587cd0c6e) (w 0x262c4ce81430272 0x151c1a983690e6a 0x266c34b86690802 0x1c2405089890506)) (q (w 0x11dc140852b0a86 0x14ac27940a18206 0x27642228ee88153 0x141c107821108fe) (w 0x1fcc68086951712 0x362c3c187891192 0x29fc42d86b3038a 0x16e4439887911ea)))) (q (q (q (w 0x3943a685cd1752 0x2814071894701ba 0x29942fd87eb0a56 0xe8432a86131d76) (w 0x2e3c372831b070a 0x2a440c841f1166 0xa040f78a69142a 0x281407189470e7e)) (q (w 0x388c36740a98a56 0x186c3de82950066 0x196430083ff0c32 0x29720e2c6970e22) (w 0x251a141c0a91902 0x22045688b8d077a 0x294c295851b14e6 0x29740e2828314ca))) (q (q (w 0x268c2a184770152 0xd9408180a1137e 0x716050828107da 0x19646cb43158b8a) (w 0x193c2258ed68677 0x7b45a5833b14ca 0x261443981e703d2 0x152437282ff05fa)) (q (w 0x29a4295836d0eb2 0x1a5c3888281142a 0x38c14180a914ba 0x71418a89bf128e) (w 0x28608180a11346 0x1a8c26b8a0d1309 0x40e1e187648153 0x37820e2c379077d))))) (q (q (q (q (w 0x20f43d4428385f6 0xda60f4831a862b 0x285a1b6c05f0489 0x43442343ab80ce) (w 0x114e3848cf8877f 0x143226cc5791ba9 0x198c416450d8cd6 0x168e324896c8a37)) (q (w 0xa9a12ec70b04b9 0x1cac11442a78e22 0x184e3318dca8453 0x3352206c40d15dd) (w 0x193425f427f84fe 0xd662bb8358897f 0x380a341c6551d75 0x102c6ab46a392aa))) (q (q (w 0xa361d3828c8d77 0x20a13dc30704f5 0x4414240838df6 0xe9e20587d2850b) (w 0x70a205c21b17fd 0x192440d41c387be 0x10a60f784288d9f 0x185a04cc1a70131)) (q (w 0x107c74f46178c8e 0x1cfe0ec896a8e3f 0x27fa142c4b90509 0xd7405047518c92) (w 0x14ac5058ecc8eb3 0x1ea61e58ea08f43 0x1d623dec6971c69 0x1fa421447d386c6)))) (q (q (q (w 0x34ec04f47df9696 0x1c041a247eb8672 0xd44050481b8dea 0x9d423c8c82905b) (w 0x1d9a423c6ad0592 0x21ee35b80070abe 0x29a406886431a16 0x191c441ca290fa6)) (q (w 0x2840688a3714ca 0x276431b894714d2 0x14ac4df8281105a 0x18dc4a3817f0fa6) (w 0xa0405089bf0a56 0x5fe3e9882d13b2 0x259c594810b01cd 0x1f4c4df80a102fe))) (q (q (w 0x19ac56a417f8502 0x21f475f8872905b 0x225669d862e911f 0x1bdc32487bd14b9) (w 0x1c5451b81e514ca 0x1ef63a086430772 0x5fc75e8d9113b1 0x2b4425a48c98fa6)) (q (w 0x2f2c52e881f02aa 0x374453282170c92 0x1d0414087bd12ce 0x28a40bf8ebd13b2) (w 0x211c4a344b58fa6 0x1ef638a81a5036e 0x52440283d510e1 0x12b4357880d053e)))))) (q (q (q (q (q (w 0x1d0426284ed11a6 0x3b740f583f887ab 0x2d3a1fccb371b4e 0xf541fc8a5d0cd6) (w 0x1b84372862d0d56 0x2854534874d05f2 0x4340828217096a 0x1fb44128ebd13b2)) (q (w 0x21e44588b4b10fa 0x14ac4398a7f14ea 0x140c5148a3714ca 0x1ef456888990be2) (w 0x5fc464896701fe 0x251a1eac7d30502 0x7ac0b88a5d1412 0x1e0c35187f3016a))) (q (q (w 0xfcc1208245003a 0xccc6b583f1078a 0x1f0c44c85f107aa 0x21f456888250fda) (w 0x2854534852b0a92 0x28dc5328217096a 0x3af44ec810d020a 0x23244b380ff0f7a)) (q (w 0x763e9828102fe 0x1d0405ac25f1849 0x7600e8bf884bf 0x2fe41eac10b0d95) (w 0x1f4c0bf8ebd13b2 0x302c52e401d803a 0x42c2ae896704be 0x5fc75e89d90a56)))) (q (q (q (w 0x1f4c3a08dd114ca 0x259c35582d084bf 0xee429585e1130e 0x29940bf8ebd13b2) (w 0xb463e987411ba2 0x94c4b387b11795 0x299410b825f05a2 0x14ac25a801d1ba2)) (q (w 0x3af44ec87410502 0x259a00ec7d302fe 0x1e843d48a5d016a 0x2994225864f042e) (w 0xa04295801d1ba2 0x5fc75e89d90e82 0x760bf8abd0fa6 0x8ba05ac15b033d))) (q (q (w 0x198c28d8891056e 0x5fe733892282b7 0x17fc0ad425f85b6 0xaf615e849685a3) (w 0xfe6529881d1451 0x20cc0f3813b0651 0x12d610b85fd0c92 0x1a34407816b14ca)) (q (w 0x248c16d8ae704f6 0x1c540ee89f103b6 0x1a5c1b884748a37 0xdc633889910a46) (w 0x56e005815b001d 0x282338c8db0fc9 0xe1c14646a38692 0x56c1308a648d97))))) (q (q (q (q (w 0x28a40f3820b14f6 0x2a1c0c483291102 0xfd42f0810b05f2 0x1a3435b86cb12ce) (w 0x17342dc8ae71a16 0x1d0400e80d70772 0x268c4ec8a5d0e2a 0x1a8c05083bb0502)) (q (w 0x79c678415b8eb2 0x22b44b3860f03ca 0x10941d382e30f52 0x85c32485fd0856) (w 0x17442ce8dd114ca 0x150c573868d09b6 0xa043a080d70a56 0x38450a8a690e2a))) (q (q (w 0xee44a3801d01b6 0x10942748bf283cb 0x6542a285f105aa 0x2b4444b83fb0322) (w 0x220453f883d0f92 0xf2c0858a87110e 0x96c4b383f50bc2 0x7941c18805053e)) (q (w 0x6dc50a8a690a56 0x27640ad89470502 0x268c0508a5d0d46 0xafc0dd415b8eb2) (w 0x1d9a1d3ce6b03cb 0x109636983bb8572 0x1092215c6b90c86 0x201435c86970cd6)))) (q (q (q (w 0x259a212c741184a 0x28a422587a9070e 0x299410b842b084a 0x276440286b9074e) (w 0x14ac75e8697184a 0x51a1c3c2810e82 0xe1c0ad442b80da 0x56e05087591346)) (q (w 0x2840ad835d14a5 0x85c3278c3c82b7 0x13a6071892e870f 0x167649b80e3135d) (w 0x26e42e8c0e31281 0x26dc071893e8d47 0x1e861bc83ea8d97 0x29923d4c5c502b5))) (q (q (w 0x29744d1814f0e3e 0x6220a7c0a10eb2 0x29740a789670216 0x2841a489d90e82) (w 0x179c35d414f8eb2 0x15842b18215042e 0x20d45418a7f1796 0x146c1e5838307f6)) (q (w 0x97c1fc8967034a 0x53c555825307aa 0x268c0ad85eb0a56 0x251c06d80e114ba) (w 0x2841a489d90502 0x36e3ac801d0f52 0x145435b83bb0dad 0x1c44573880f100a))))))))) (q (q (q (q (q (q (q (q (w 0x1d6406d815b0d2e 0x220c4b340a18142 0x2ca414082fb07ea 0x7407189470142) (w 0x1f4c4df8a530fa6 0x53e1ad80a081b7 0x191c27f40db81b6 0x3443a0849914ba)) (q (w 0x251c06d8a690142 0x14443e9801d01c6 0x1f4c00e87f50142 0x760a787d3137e) (w 0x2672050c8ef1325 0x3464a5899b0c8a 0x36e4cc864d1499 0x23bc05086511335))) (q (q (w 0x18ec377875e8143 0xf8419e869f0752 0x1cac3a08e6b0d62 0x28dc068414f8c86) (w 0x20adc01d0002 0x10fa0a7c01d029e 0x93436a848909a2 0x1ad408c86390456)) (q (w 0x309437a874504ea 0x53c1b28ba1064a 0x180419d86190066 0xfb4321872f0a86) (w 0x1c4400e80010502 0x2f2019c15b0d2e 0x1dcc06d8cf50b62 0x14ac4dc86a30152)))) (q (q (q (w 0x438882810c86 0x1f2a0a7c741003a 0x2a43b9899919ea 0x193458f8b2101c6) (w 0x1c9c61283bd029e 0xa04321852b0e82 0x4019815b0e22 0x2a61a4832b003a)) (q (w 0x25c4054842506c9 0xfb4397815b0066 0xce00e80010502 0x2a600e87730501) (w 0x180419d829507fd 0x39ac0e783e0829f 0x9cc5ca896e82b7 0x26dc32289b88313))) (q (q (w 0x8ae5748a4c839f 0x7414080010ee6 0x21ec0b4424d946e 0x190c3288645144a) (w 0x5a6019801d0002 0x295c3258b4d1445 0x740008a3702d2 0x2d5c0874169849a)) (q (w 0x191451282538a46 0xc9639386430ca2 0x295c32582531445 0xcc3218727064a) (w 0x93400e8001146e 0x2c946f0894084a7 0xbec545881f0b8a 0x19144e989630796))))) (q (q (q (q (w 0xc9600e82810002 0x42c07385c50d95 0x94c192896113a2 0x28dc0e7824d02d2) (w 0x39e00e82810002 0xcec0dd824913bd 0x39c0b4c6970e22 0xd4401941cf8066)) (q (w 0xc6c5958544849b 0xa9c30c81e70832 0x24f2129c6970e22 0x94c37b88310c16) (w 0x273c57382fb0706 0x190c295824d0152 0x39c34b87110002 0xc9600e82810066))) (q (q (w 0x1bdc4fb837916e5 0x2b9c17d838304a6 0xc9412680a9139e 0xfb400086430a56) (w 0x1c44019801d0502 0x26d2054c0e70d2e 0x7414080a90ee6 0x2f437b8cf48153)) (q (w 0x16c42e0838304a6 0x1c444e98ae705f6 0x36cc39e42538d2e 0x21f415387950dee) (w 0x1d044c2854903ce 0x1a5c3888ae70706 0x1e422e83708503 0x38c2ce8afb05be)))) (q (q (q (w 0x16c42e085c50502 0x155c12682530c96 0xcc00086430a56 0x2a42f581cf01ce) (w 0x1adc2d2424d803a 0x192c4d785230da2 0x73c054824d1372 0x432180e70d2e)) (q (w 0xd6c01940a9803a 0x191451240338152 0x192c52b40a98ca2 0x26da054c0a91446) (w 0x2882073c9890caa 0x171449c41cf9576 0x94e2228d34849b 0xa062da85c7007d))) (q (q (w 0x682153c3851a01 0x17046f14325814a 0x19745b2433b8b62 0x171c47a433d8c02) (w 0xae413a43718b6a 0x9362de824c8777 0xef61c483990fed 0x91a1b9c3731085)) (q (w 0x5420843d585b6 0xfd621e84390026 0x378a001c1e90005 0x1af470443f98b72) (w 0x11e422983f88873 0x61a1fcc7db0872 0x3a221cc5b50b8e 0x11764aa877d0f5e)))))) (q (q (q (q (q (w 0x4263c1810913f5 0xc6a24cc5331c5d 0x43463c44d18dce 0x268c7638a5c8a37) (w 0x36406f87888c17 0x1aee40983228d47 0x3b1a1dec6a30779 0x3b1454546a385f6)) (q (w 0xdc2377ca5d0d97 0x1cf61fd82cd000e 0x1cf23acc39114ed 0xf2c5458a83106a) (w 0xdc239ec9d90cee 0x259a3d4c67710f6 0x1cf63ac87a90e7a 0x31c23c2c7850d5d))) (q (q (w 0x37c407b8a1700d6 0x10cc5498b730df2 0x1ea64358371081e 0x10cc33589c51be1) (w 0xca23d8c7130d2e 0x1be437d80fd0416 0x82e06f853481fb 0x1ef619182ff1925)) (q (w 0x132c57383830636 0x7bc4318edf0d1a 0x23ac3ca803312ea 0x193439888df1696) (w 0x1f2e736809e8f93 0x23ea3e9c217162d 0x297422881ef0f0a 0x22f45c287a90aca)))) (q (q (q (w 0x1e4441088231452 0xd7c4d18217066e 0x178453282fb0216 0x37c214478592ce) (w 0x2c943f488bd1cca 0x1e4617d881f1042 0x2c6440b87e909d9 0x337c3c080df0a6a)) (q (w 0x19242fe87910a36 0x13b610b82fb03de 0xf7c29acdc706e1 0x212c1a689d90f0a) (w 0x1d341f687771206 0x29723bbc71306e6 0x844d187b10852 0xc7418d873d01ae))) (q (q (w 0x2e142b2844b1452 0x208c59287e9117a 0x42c480881f1042 0xcac3ac85e10362) (w 0xcfc23f478585f6 0x226c3ca8859063a 0x190c28185f11142 0x9d434f86d30dae)) (q (w 0x2a141f483e304e6 0x23d422586b70ece 0x1c4c39e85b51452 0x259c17d832b0eb2) (w 0x1b4a19fc5c70f0a 0xdc435b87670abe 0x21a22afc6970cda 0x9f446b837504ce))))) (q (q (q (q (w 0xf0c19a83fb0ab2 0x35ac0b8816d0a6a 0x2c945418793106e 0x1d3418e88111032) (w 0xbec532875914d2 0x32746ef815084cf 0x20941baca7f1696 0x112c23f885f10aa)) (q (w 0x15543218a290832 0x1b5c54286d31a46 0x16d41b8869f0d6e 0xfa41f1827304ea) (w 0x35c06c80df0a6a 0x157c52e85fd04ce 0xcfc2f685df0bb6 0xbec50a87410e26))) (q (q (w 0x6dc532878512ce 0x248a19fc77713e2 0xa4416d86d70a32 0x1a7c41a8ae707f6) (w 0xf8c75282751506 0x1adc3b383c307d2 0x6dc19f89a306e2 0x1e144b387590e26)) (q (w 0x29dc3bb89f114ca 0x1c9c67a8370867f 0xcfc29ac9d907d3 0x189c398433f946e) (w 0x29fc58b88e10aca 0x1cc22afc811164a 0x189e32682171a62 0x267c4cd8d4d1615)))) (q (q (q (w 0x17c422886290a62 0x15942b082170436 0x29ec53f8b17113a 0x1cc447088df11d2) (w 0x309457380d10d1a 0x1d041c183990712 0x266a298c32b0186 0x1fdc4c981f30f62)) (q (w 0xf3c3c4844b133e 0x32742b282170436 0x29fc5a58b171516 0x1cc447588df104a) (w 0x18a6085832b0186 0x18a44b887b101a1 0xc6c06b80d901be 0x157c1af85311b66))) (q (q (w 0x1c4c2f081ab0216 0x26044b0453185f6 0xe0c1cc8389184a 0x30946dd87ce8c53) (w 0x18a476389610e7b 0x1e545a58ea50786 0x1cc447588df104a 0x14c41af894d0c9a)) (q (w 0x295a298c2fb0e82 0xe0c1de8c251cca 0x37c001462994c2 0x18a47638db30636) (w 0x146c24c8211079e 0x1e5453f8b171516 0x1cc447588df104a 0x17841af899d12f2))))))) (q (q (q (q (q (q (w 0x14c4530876912c6 0xcac06182fb0e82 0xd7c313892a8007 0x250449385e10216) (w 0xa02001c5cb0006 0x3112298c3df1b8e 0x171c3a08c250b6a 0x189c16487ce8c4f)) (q (w 0xf7c6e387130f92 0x23ac412833701fe 0xbec10b864d0e62 0xb2422587ca8593) (w 0x193439888df1696 0x16d405e42c987be 0x171c1af85310592 0xc1ef8dc70392))) (q (q (w 0x24c4522849c8007 0x27842e580790cee 0x22742b284450896 0x1cc446f88e914fe) (w 0x36ca164c10b0bc2 0x30943d8838301ae 0x191432589e913c2 0x237c3e9898c8c53)) (q (w 0x157c31487310592 0x2b32164c5e10216 0x27822afc5c71b8e 0x1064281851319ce) (w 0x35c2aa82910dae 0x23a43ca885d1b66 0xe0c321873111d6 0x1adc5738a850752)))) (q (q (q (w 0x16d413a8c770d3e 0x254c12d855f07c6 0x1c4c00189eb0592 0x17c2001c5c70e82) (w 0x2274164c75d1b3a 0x235435c873111d2 0x218a1d2c3a50f9e 0x2b9c4e8868d03de)) (q (w 0x262c32683a5184a 0x24bc2f081ab06be 0x1d04389834d12a2 0x2cc4e943a58b96) (w 0x1f3a059c003074a 0xd3405643a584b6 0xf7c6e385c70b6a 0x31da056c0030166))) (q (q (w 0x2ce2da872719ea 0xc05689c30b8e 0x1d0419f87731ba2 0x2b6655827e8007) (w 0x53a13fc34d13b1 0x1f4a0a7c6970cb2 0xfb454e433f8216 0x1f3c1eb8dba8c53)) (q (w 0x50c20243b38766 0x1da6573869f07ae 0x159419f844b1325 0x1d9a3bbca7f0216) (w 0x1a7c1eb87690d8e 0x1da638983b315ce 0xa3c2c2171805 0x306439847698ed2))))) (q (q (q (q (w 0x2cc4e147a98216 0x17842e387770167 0x9dc631477792a6 0x108c1f0860f0212) (w 0x270c37282ff083a 0x3a5476381ef11b6 0x39ac0a783c313d2 0x163c56b877713d6)) (q (w 0x277438980330e9a 0x1e541c189530bc2 0x29fc4708a7b11d6 0x263450d873111be) (w 0x1ea405941098622 0x171c4f5844b0c96 0x194474a40b392a6 0x56c1e189e91386))) (q (q (w 0x254c0598e6b02d2 0x1784019810915ae 0x39ac4f540b392a6 0x3a543d483c30896) (w 0x35ec4e18ad70ca2 0x16d44f48c770d6e 0x2cc5738c250d3e 0x1c4c01989530bc2)) (q (w 0xb8a059c5c70e82 0x1564010841d0bb6 0xc6c6d9847f0be2 0x217444e83350952) (w 0x27a40da88250f2a 0x244447588df11d2 0x140c28c87310c42 0x1b5c225864b0dee)))) (q (q (q (w 0xa4414a8ad716e2 0x31dc57386b70706 0x24c42da85510d3e 0x27ac17d85cb04ea) (w 0x29bc12d83c307c6 0x2cc0bc855f1ba2 0x1dcc4f689dd0b8e 0x1d0400187130066)) (q (w 0x2e6c48040b38ed2 0x14d4084c2fb0216 0x259c4f88a650896 0x20a4592860a82d3) (w 0xfac222881f074e 0xcac17d81091516 0xf0c391896713e2 0x39ac1bc85351cd6))) (q (q (w 0x2a9a0dac9f10eb2 0x5a601981b502d2 0x3b1c608844d12e5 0x2a9c15280df0742) (w 0x5345088b250f8e 0x207c41188610296 0x4245458e1f128e 0x297417d810b0796)) (q (w 0x124c61289d90b96 0x259c2f081b102d2 0x29a450a87130066 0x4263a089f10eb2) (w 0x12a464e84231bbd 0x2d2c42c847f02a2 0x225c44d882514fe 0x5462258a151142)))))) (q (q (q (q (q (w 0x5a650a8a8306e9 0x11fc02e841d0625 0x37c0b48855090a 0xb242ed826701b2) (w 0x297449185fd02a2 0x188432185030a32 0xa4414a83a90dae 0xf0c1f186f704ea)) (q (w 0x138435b8dc716e2 0x1c4c1b885510eba 0x112c17d8a69142a 0x6dc64b89d9154e) (w 0xcc12d85cb128e 0x5463a08dd114ca 0x21dc57382b51b8d 0x27c4084825b02a2))) (q (q (w 0x1c4c00187690166 0x38ac19f88de8007 0x253c54f8b050167 0x1c4c1d98ae70e9a) (w 0xd5c4dc410986ae 0x42638983730212 0x1d9c71586ab1cb5 0xd54472894d02a3)) (q (w 0x17844a7896312c2 0x309438983730212 0x269a084c7410766 0x424433872706ae) (w 0x1c4c1d98ae70d3e 0x36ec40241098006 0x209453f8e4082d3 0x6c639888eb11be)))) (q (q (q (w 0x6c20dac4230f01 0x178432281690786 0x5a64d489530216 0x19ac53f8d9f13c1) (w 0xae416486d3112e 0x5a44f486971b76 0x172c49881ab0bc2 0x201435c89530216)) (q (w 0x194c0d841699352 0x26343ae89de8363 0xf0c15c89e90362 0x5a44f58e6b074e) (w 0x42c4d485e1100a 0x2cc551416992a6 0x26a43a08c2513d2 0x2cc6e889ea8167))) (q (q (w 0x254c2f0874102d2 0x1c9c1f08b728167 0xee405989c302d3 0x1dcc00181091352) (w 0x5441a388a88167 0x5400783550a62 0x16d400980bd030e 0xdcc6e383a50c4e)) (q (w 0x4261ef87130b8e 0x4220a8ce590e61 0x371a084c0b30006 0x21c463b826787c6) (w 0x1d042e3825b0b6a 0x1dcc05981091352 0x1e9468040b38006 0x534277803d013a))))) (q (q (q (q (w 0xb6c0c881950aca 0x208c1fd87c7170a 0x85c19f8bcb106a 0x27ba01ec3cb0216) (w 0xb2204eca8314fe 0xf45328e6b0572 0xe0c402829f0d72 0x251c0d585e114d2)) (q (w 0x268c04e88970b96 0x259c75e89d913e2 0x1abc1ca8e268213 0x6540a682b3007a) (w 0x22f43e388fb0322 0x85c5e588211046 0x297427f83cb0216 0x42443b8c2509c2))) (q (q (w 0x6ac2f08a691346 0x1d042e5894712ce 0x27c44df8ebd13b2 0xc4df83570a22) (w 0x99c13a403d8166 0x26fc1dc825b06e2 0xe01e80030166 0x21bc1a5869f10e9)) (q (w 0x131c1eb403d8e3a 0xa059c71d10de 0x10544424109807a 0x54007801313ee) (w 0x222c5b987410e26 0xd4c33485b50c06 0x1c4c2c88be11c2e 0x1b5a0c8c5c70e3a)))) (q (q (q (w 0xa0cac69f0522 0xfaa084c1090322 0xc3a0c8c26904d6 0x1c1c6d083e307ce) (w 0x4c20b871d082a 0x543a08713001e 0xc2e385b51116 0x6c73241098212)) (q (w 0x98445a87ed0f2a 0xbec32481ef0d9e 0x19cc5b5429f842e 0xa7c59a8ec6854b) (w 0xfc476342b385f6 0xbec41287951d4a 0x30fc45b8bd2856b 0xcdc37188948593))) (q (q (w 0xd7408442e3978a 0x34ec47d40038006 0x380419141098672 0x1adc3938b7085ff) (w 0x273c17d8e68861f 0xe0c2da8e2d061e 0xc4da81ef0b8e 0xdd66e88a4c8627)) (q (w 0x1a7c0b489cf053e 0x26b41898ae70d1a 0x26d44cc87131496 0x2dfa0b4c0030e82) (w 0x371c1e183139b86 0x36c18789cf042e 0x16d40a78e2d149a 0x1d042e38169184a)))))))) (q (q (q (q (q (w 0x1c4c4da8a531332 0x30fa06dc5bd0006 0x2d2c1ba8169842e 0xdd63a0873111be) (w 0x144c36b82b91b8d 0x1d7471683751442 0x1ae46bd89cf0b6a 0x294c1dc85c7100a)) (q (w 0x3e407e8b70872b 0x273c1ba8a210e26 0x26b41dc86b71af6 0x16d471689991496) (w 0x26b44cc83950b8e 0xc06d8a531496 0x1b5c28c891a81fb 0x20d41fd82cd05b6))) (q (q (w 0x6a41e58bcb1506 0x273c10b825b12be 0x1ae41d3830f149a 0x16d41c188051c5a) (w 0xd5c4f385c715ce 0x266449e80fd0d2e 0x36c2e580030e26 0x7c4211861081b7)) (q (w 0x16f406d40fd8caa 0xdd61ef8dc681b7 0x28821cac35f01b5 0x233433b86af0c2e) (w 0x86c34f87810da6 0x9cc13a8a4d043a 0xf0c1f18dd116fe 0x3644af825b1b8e)))) (q (q (q (w 0xbec6d9890101be 0x1adc27087411402 0x23ac3ca88250722 0x12721d2c8df1696) (w 0x2b0422d80790a26 0x190c328822b1442 0xe9439843a79496 0x279c4da830f139e)) (q (w 0x24f471683a706b6 0x292c01985cb0b6a 0x294c06d83950b8e 0x171c716430f8006) (w 0x323413a43958b6a 0x1bf43a2823d04e6 0x9ca11ec66d0d2e 0x1b443698a9306f2))) (q (q (w 0xe5411e8c250d6e 0xc18786970cda 0xf743b340db81b6 0x36e2de80da847b) (w 0x5a211ec6c10479 0x2934187c2b51182 0x16441ae8e17136a 0xc4cc80db0e26)) (q (w 0x26d42768a4c874b 0xd8c1ae8e171332 0x241450087130b22 0x273a1d3ca4b120e) (w 0x279c3bd83a7069e 0xc06d872f0e9a 0x36c1b183a4869f 0xe9e1a989ce874b))))) (q (q (q (q (w 0x292c06d834f074a 0x288400185cb127a 0x10045f040038006 0x36c001835d0cd2) (w 0x3812001c0db06c6 0x36c001858d0e26 0x1c9c4e540038b7a 0x1e543af82b310de)) (q (w 0x38dc43188eb0d1a 0x36e4ca874103de 0x272c0b488e71c55 0x28cc06d89b1068e) (w 0xc019899506e6 0x272c3558c3a81b7 0x256a1a3c1690c2e 0xf0c1ef89cb1516))) (q (q (w 0x28cc3588e6b1876 0x237c4128b4b068e 0x36c5848e3711d6 0xd7c0018033132a) (w 0xc019877313c6 0x28cc332892081b7 0xf601e8a38868f 0xd3e46087950565)) (q (w 0x28c406d83611471 0x287451780030066 0x2d6a1b9c0330006 0x26540b488c1056a) (w 0xc51880db1472 0x28e45198b5f0066 0x278c50e8a3101b6 0xc0198a2f06e6)))) (q (q (w 0xfe404e895a856b 0xea476381c51022 0x39ac35886610706 0xbec001803313c6) (w 0x183c04e88ac874b 0xd2c182868d12b6 0xd745ad81ef074a 0x1ecc1a985fb1396)) (w 0x19541b989e3056a 0x28bc06d8a39132a 0xcc0018a1d1462 0x13b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16980287575),(2,4464607518978239930438),(3,127557242003632),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,10920940888539839766533),(14,139096274690133),(24,604184865318429938479321612437),(25,16979255381),(28,13245226163519336554518),(30,1139527266910273620),(31,981897982156013608),(34,128450951049373550557331463),(35,65289705718876147916390548),(36,118761685328007),(37,11437373172956054994975),(43,59847953106111429574983815),(50,130307497402559),(64,386578382675321619935310031556661039235089),(65,104465752809644),(66,10921269719486788083750),(69,7563957791726800871560),(75,12101532538946816909380),(76,389300641935232441916208542080267184160785),(77,1135026966690889852),(78,9335079445170799050839),(79,108202919607636518030991401),(80,1026930677478531177),(84,1035953272043544681),(86,7261409680184106757273559597793329),(89,139104932602047),(90,8080529676185585819798),(91,1139536056761712694),(92,262470492295739760873408970758),(93,106113677393948),(94,1035947774888738918),(95,9298172442926567202940),(97,1491011),(99,7674633752569565028492),(100,7674750854956036792462),(103,1008911878036856928),(104,1035953269896061033),(106,7748447747163028619411),(109,9334597492383792422985),(115,8412526037910505988148),(117,1116979029250982008),(126,13134536697924534214661),(129,16779231295),(132,272377942209160293484603949078),(135,16510279852),(138,1116980128896811128),(140,9076843046387410395302),(141,11363433064927097757716),(145,10478016374284734406676),(147,118761685704851),(151,1139545958608519357),(167,76473561142190686250369192),(168,36574064795469738422878230),(170,139103590490308),(173,139103724560553),(174,986383987449782427),(177,102265185853586),(178,88517128732700),(179,15503728799),(180,108202661339699891323461673),(181,16980435151),(190,14905446628856175190060),(191,1117016417142505488),(192,864743909845631004),(194,2535556242401824443232662807896093),(195,981897982156111924),(196,589329584920792354773838282921),(199,123708548612265),(200,864796144030818462),(201,3210116305033915301908),(202,1139541561568633005),(205,57430433512784046031290513),(216,299612018352387029025778114582),(218,118780688348240916122845190),(220,15101141152),(221,15504023718),(222,125907236135081),(225,135252883529885),(226,7084410015749225414812),(230,106115489849489),(231,75264709114047156185727048),(235,7121298999746992775313),(239,1391642524783001622),(240,1499308),(241,1139542112397426716),(242,127008962502831),(251,51177306242105847302383458256748167174),(252,10773348927599370608644),(261,11363649242107862032389),(271,7261830578286269596025549368918039),(272,267426484357436302620157837320),(273,10847144912193109417990),(275,824256599485046807),(276,1044962122311065775),(277,8486529217774857560160),(284,1071980419862626473),(286,13893116079),(294,139103321096220),(295,37783433354946641343717405),(297,12101960436988187844616),(299,1117016416471720056),(301,1433759),(302,1121531562515243209),(303,74961702823783672702181417),(304,13134568225872583925796),(305,16778797239),(306,864777998263328798),(307,13893066911),(310,118761685827743),(311,864795044384989340),(312,107598235323379625314820132),(313,12483698857),(314,12483674284),(317,1139516270989172894),(319,136352394838070),(320,1139527817538895912),(321,11363577191111229612061),(322,932333094467502215),(323,9150598489234090467448),(326,815247201609703581),(329,73752924623199418436657316),(335,3984960646211910934569),(336,123705863176220),(337,1130534363924660398),(338,1121531563521777865),(339,122105418783588687511167017),(341,229261395533906),(343,906280312082334367367880622150),(345,6247608631151459093943436681060393),(350,68916741648332942184980616),(356,255046176679795866753950859272),(357,12819202207),(360,8523409185782915055784),(367,123708548628649),(369,257522661221262924919569956886),(383,1607818055877165076),(390,1387177408666705956),(391,255046176679795873351960272937),(393,4464580474287509905446),(394,15975740591099454292000),(396,148568824826192081376132628492),(400,128108607766600),(402,7637807818416556523665),(406,487301963811353665401371977905545115148292),(407,13134550211474074664996),(413,1139534415011627092),(414,1040457422299799716),(415,124825391327875843876003871),(417,127008023060648),(419,9335007370532249976916),(423,7282011520937694285564746496647209),(428,9187514494833447780552),(436,11363464594523139973161),(437,137455463948487),(438,89464347903039054343880711),(440,1139547059462455416),(442,13893116063),(443,130870721258093759498174490),(451,255041945254959779763485745174),(454,1711436585125765149),(458,1139533865322922080),(463,1076477972511776935),(464,11363649248705133297709),(465,106115557081245),(467,136904230830134),(469,9150242665829321703544),(470,16712114407),(474,7674633752569565028488),(476,16980025517),(477,105015844151468),(478,262463237855265752723526688774),(479,26297162171439285639913479),(489,139101979713705),(490,89464347867006408698503176),(491,12953575596),(496,12819292332),(500,1139547059462267000),(503,136903627808918),(506,1031444175731146949),(507,1099008066954502340),(511,604186074354943536044875022504),(515,80273342496835),(516,30528587061577169355743252),(517,108210298305266000844955695),(518,32039670540121858879045636),(519,125908377215123),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(530,139103590490293),(532,7261835529744121302002566739337220),(533,7969714098256210960517),(534,11953940565911115702276),(540,1139527817538994228),(543,954875284611965060),(544,4949484888639168088682494141178004),(545,1026937276964839556),(547,11363577185613537157125),(553,139104932700348),(554,896304297448521863),(555,12027736550504854511622),(558,3099179116718851145732),(563,118761685901447),(566,1035945575865450695),(567,963883583378350214),(568,1035941177416278150),(569,1035945575462789254),(570,1035945575865442438),(572,139100905914525),(588,1540282755446136851),(593,5030547674664027125569636388749432),(594,16510189727),(597,9298230997419579539660),(598,15053020595190753755202),(600,112709740839044),(602,332146830644293779441453998566675126288425),(603,113809252466820),(605,107606942200102011332534308),(606,120406322233476),(607,89464975227449398050234376),(608,127008023060627),(612,267426484283577273679285231657),(615,126035128835749417312296977),(616,1387154318989631524),(620,14430150839),(626,3210116319878463389718),(627,13208337187768711651407),(628,6715317451105015078933),(633,1932099771184070729),(646,125907840344228),(647,810739199237718068),(653,11437373169107428777991),(669,1031448024021803144),(675,9335174023512558469308),(692,118761685827734),(695,14430052487),(717,136904633532470),(718,7379508363184359145493),(719,1531276106215890964),(720,32644834507279763442909257),(721,13134545706772720951337),(722,1139534414608760884),(723,15827855906080488570906),(744,8486204891529061244949),(745,138553499222172),(748,1013428677307343008),(756,136904298856608),(767,127008694149255),(769,15436906723),(771,1112516666678870180),(772,3800484194429417726025),(774,586846752337617685906125824068),(777,1108012517094449353),(779,13208364209366677250121),(782,1062977070777794724),(785,131401304367238),(788,12952993832),(793,13208413748962578186278),(794,26296424243129542303277076),(795,3136315823437887479837),(798,574474002033395896488501248134),(799,1071984270166769830),(813,136905574113505),(815,28412966877254317213392927),(819,16710631476),(824,89766579484054497595400233),(829,589428548463732511108972005697780283940902),(833,107598198429891477224464425),(834,32947139744644019507281964),(835,1135043453593067585),(836,119989023840511190087385094),(837,139103724708033),(841,1639370194458083372),(842,1639378441399271468),(849,11363649245956488470569),(850,9150611947249232846885),(852,1135037413527748780),(854,842261101920100502),(855,201218077605934),(861,1337602078234935316),(863,257522056684620191652565516308),(866,9150598490336890814584),(869,2048738790276218430029222100934687),(884,1945622115810689074),(887,337597993417555398603645537157751930953759),(889,626467786025566774630070681732),(903,139103590383803),(911,3800484190580992712745),(926,1139548160047718590),(927,7121280977100065587333),(929,257522661737839316826474324009),(933,74357940935341590908985522),(936,93997782959226897801060393),(938,1062977069167222960),(947,1949886),(958,1751936540138848260),(959,1121531005711491109),(960,1769950938648330244),(961,1787965337157812228),(962,1022569908321486752808014635049),(963,124824616379946375282081811),(964,1823994134176776196),(965,1842008532686258180),(966,15385071003414905397316),(967,229253879316500),(968,93997782959210404992327709),(969,3514653),(970,3547445),(971,1860016886029533206),(972,1751958533056086060),(973,136904298799264),(974,15503556767),(975,105015844151461),(976,7084410015749359648926),(977,3300654586388159914529773949965984495220867076),(980,36573843389496062548303903),(981,1769972931565568044),(982,126034501461787381667758092),(986,11437373174605322559519),(990,51176981748314617029163975789754220550),(991,9298023808193663434908),(992,139104663568468),(993,3547421),(995,3514655),(997,108205871086688311559249961),(998,26297272838398426908868639),(999,139101174472878),(1002,3252517),(1003,16980557935),(1007,8621046651157975999391358970568708),(1008,3350823),(1011,3449129),(1012,3481897),(1013,2231322579062277784231813463719958),(1014,3547433),(1015,128452353101016640017170444),(1016,126941269622481847775969294),(1017,1783483730447679532),(1019,1819512527466643500),(1020,1842030525603495980),(1021,126035017979635242799349786),(1022,14352044320389790793794),(1023,14499618272979467206722),(1024,1139523968308584512),(1025,16710983744),(1026,139100905971886),(1028,954875284611965063),(1029,123709555286175),(1031,1139547060267761784),(1034,160950945671151468505186172948),(1037,1130507972356915350),(1042,3547447),(1043,125909182521477),(1045,3800421137435417001991),(1046,9335151505515361149124),(1047,32038895686789422668677150),(1054,3547457),(1055,139102650802335),(1058,169880251416596),(1060,135255903707313),(1061,3187055),(1062,99135754568056224505733137),(1063,136902083084342),(1064,16710631478),(1068,3449161),(1069,3481929),(1070,3514697),(1072,26296534901074886576562205),(1073,544994935452770340),(1074,14610298737421724516418),(1077,139103590424767),(1078,1135034664748851407),(1079,139104731275453),(1080,1139548157161939118),(1082,16510361772),(1085,1044948926493696159),(1087,135255568162993),(1092,80273342496875),(1093,16980582607),(1094,1026900988382969956),(1095,103064763508823717417771046),(1096,1044962121036144816),(1097,900800198816596040),(1102,3514721),(1103,954843394345042004),(1105,864771401797632064),(1106,1134987379439861884),(1107,963850593599782998),(1108,819735405523927094),(1109,1035908187637710950),(1111,127007351972033),(1112,3481957),(1117,3449191),(1118,3481959),(1125,1008886589873487968),(1128,1139547061609234532),(1130,12953534641),(1131,1860053722890649650),(1132,107598382910851808959569961),(1133,126034354072493372836585513),(1134,250089580634849888059726635013),(1137,28253823080),(1138,139101174489269),(1142,1134992872366907445),(1144,8449581680390435315848),(1145,15503728817),(1146,1117012568181407864),(1148,3416445),(1149,13208364209366676987945),(1150,1139537714687410376),(1152,11437373174605322534943),(1156,28412966863738020437475350),(1161,129757943226576),(1162,11400551742402673942569),(1167,8043748802220925706372),(1168,139103792062657),(1177,1108005919353659542),(1178,1071984270032773325),(1185,1013429776953188487),(1186,8412526037911579992116),(1189,1035953266741813289),(1194,67),(1195,711649014467035166),(1202,1139536613296578748),(1208,1035937876733272169),(1211,1878056575655624777),(1213,544991085953957961),(1214,76473708716133930815651940),(1215,13909227874932750721044),(1216,886396201694690895436865437737),(1232,129757942775919),(1246,76473265998790206305050800),(1251,8486403092793753395252),(1259,981897982156275784),(1263,129757875667113),(1274,824256599485046934),(1275,9335160492370966266014),(1281,810733703222796349),(1283,9298185943824139755625),(1287,1139536612759666865),(1288,26296534923593984560586772),(1289,1040457420756091049),(1291,1116972980930379896),(1299,136905574121673),(1307,2072807),(1320,15503646879),(1325,16711606324),(1337,12618036868861838114889),(1341,3416421),(1342,118761685926086),(1343,3383639),(1345,3383607),(1346,1949907),(1348,1396149973036736534),(1349,11437373172956055117855),(1350,186922815889428),(1351,118761685926038),(1352,118761685926047),(1353,14027448510),(1355,1013428127551529110),(1356,73752444949314405024301189),(1357,126456656355462),(1358,8053588008),(1360,1067469668241670228),(1362,13208364209916567396422),(1363,119305065365576),(1365,119305065463880),(1367,11400380605617169367072),(1368,16710631464),(1370,869282149592907918),(1371,977373484559269928),(1372,1139547611433074904),(1373,1121531562716569813),(1376,119303454752840),(1377,119303454769224),(1378,64987179143083960426365063),(1381,2548021),(1384,3416405),(1388,105557411676200),(1389,4295409704),(1390,1139538264443338948),(1391,9187541525778134745284),(1394,8053489704),(1395,139104597409980),(1403,1396146124410445839),(1404,1697903792319922196),(1406,1387138925356941332),(1407,136905640345652),(1408,1116974629257904180),(1409,139104060145843),(1411,4295393320),(1413,262470492037476332793191841836),(1416,76473782561670217097289904),(1417,968384434159108228),(1419,15237433991081509568534),(1420,257522057164172478927826354196),(1421,117659086274612),(1426,3416373),(1427,7181090856),(1431,25692699239112873404039188),(1433,119305065381960),(1435,257522057164249056065618214932),(1436,139104932921560),(1437,2150190453584585897409895756611588),(1438,128150748948012475185659933),(1439,3514709),(1440,810736450055700532),(1441,963858837386477632),(1442,88521222914112),(1445,3383655),(1446,15101141151),(1448,13171443699621292458022),(1449,123709555343519),(1450,1071984268623323333),(1453,136903425425460),(1454,16710549556),(1455,136903425425462),(1457,10957658747848140128288),(1459,8560262140434176311432),(1460,1387154318989631508),(1462,10921215642752396894246),(1464,16980558062),(1465,16980558014),(1466,886458763938104537795170590758),(1469,1387141674270367780),(1471,1396149973036736550),(1474,3514711),(1476,89464348029142593159110694),(1477,76473634987712128990462130),(1478,1531270608053510173),(1479,107598124629397786098835497),(1480,8412616123095850721344),(1481,1540282755446382662),(1482,8781695134059420057773),(1483,130857454665901),(1484,136904768676053),(1487,16845750444),(1489,1071984268556165296),(1491,257515709381291302889053274120),(1492,1531279404348096585),(1493,9002984003701568995476),(1495,74357940935341591244529842),(1496,8412616116498780954676),(1497,8412616117598292582454),(1498,15975348768584749072392),(1501,5111783781967674717941609830908100),(1502,130857723297997),(1503,139104194724045),(1507,1013423178742210624),(1509,11437373174605322436639),(1510,139104731644094),(1511,1396146124611698710),(1512,1540278906014556182),(1513,89464237222577360865640456),(1514,130857454641328),(1516,1121524414547656776),(1517,1121531563521933527),(1518,1121531563521933513),(1519,9297807599670038765609),(1521,1396198901304148006),(1522,11437274089915827929119),(1523,186926976639058),(1524,1108004270019092630),(1525,135255903658143),(1526,7084252354570109820981),(1527,124825649627337670324174870),(1529,2150128559605231334346751075393563),(1530,120411020517574),(1531,9076770979996205637767),(1532,423386199433068564),(1533,1139548161256030396),(1538,8560302678878136598664),(1540,3800421139085892173844),(1542,123709555335328),(1543,9261373529272213880982),(1544,389300641935207681905832873525591345864708),(1545,226505100247108),(1546,9076870067985174544455),(1550,75564874335441879278280861),(1551,1108009217821417622),(1552,1035937873579024425),(1553,819750800968704151),(1554,139105000005820),(1556,972894631594852533),(1557,1116998269093740641),(1558,1071983718196297894),(1562,118211795779765),(1564,99135754491495030840434705),(1567,13208332683068834390054),(1568,119989097627488584571437060),(1570,1026940575633997924),(1571,9076870068535266418886),(1572,9335151503865019818162),(1573,16510337196),(1574,9297978755151536250903),(1575,9261364533069014925476),(1577,9298185943824139460677),(1578,1013428127148458119),(1579,972895730502197383),(1587,15101255825),(1588,16980304062),(1590,139102650900639),(1591,108202698242201285109932073),(1593,972895731106570441),(1594,138550612820022),(1595,981897982156210240),(1597,869298093987987615),(1599,137454927143102),(1600,16980418748),(1601,139104597016749),(1604,869298093987979421),(1605,37480722203628425615786028),(1607,32038895664264827462058000),(1610,16980558055),(1612,1603340298196131876),(1614,108211478896886720403791879),(1616,11437229051170506792998),(1620,13208337187768711176199),(1621,13208337187768912715823),(1624,12618036865013211799574),(1625,841831266974903526344485814276),(1626,108202698242201286787850313),(1627,20737630312),(1628,4464598511778850840644),(1630,139102650818719),(1631,7932964710997578661918),(1632,255046176679795867854066466838),(1633,1396220891536703526),(1636,127558852673712),(1637,13134568226422474448964),(1640,19932323944),(1641,120410953269398),(1643,1892542),(1644,127008761372873),(1647,1396163716931960851),(1648,16779108542),(1649,3088713),(1654,138551350992993),(1655,9298285048309339881502),(1657,5111771402567281864138860839272596),(1658,16980558031),(1660,139104597156028),(1664,14905446628855839596585),(1665,981902380337037398),(1666,1108003720128938134),(1668,186923084324932),(1669,1139547058992291960),(1672,31133566412661804285370376),(1674,99135754586070623149162501),(1675,1108016364714123462),(1677,127007351972016),(1679,118761684787223),(1680,1108005919353659527),(1681,1117012568382709880),(1684,1135017063770292289),(1686,15385651967766836191300),(1687,1135032457134612545),(1689,1135007168165584950),(1691,2040039),(1692,1108016365787996358),(1693,2941239),(1694,1616826354777866278),(1696,2109531549725444853037173026586632),(1699,118211594469526),(1703,70125667467949770584162437),(1704,8560262142083443769477),(1705,1396198901773951014),(1706,1040450275608019076),(1708,137455463809199),(1709,1135024760351801409),(1711,136905574121688),(1712,107599010100150317097787465),(1713,3456759802610970310560007358970267057571020804),(1714,8781695141207319584934),(1716,4706088535477877643381044008779910),(1717,11437445232199360462895),(1718,11437445226701466550279),(1719,215511728767022),(1720,1108012517094400198),(1722,1076486768202145926),(1723,123709555343553),(1724,9187451443338951557268),(1726,1932090974889607188),(1728,99135754586077220420763656),(1729,1108009217821393055),(1730,1044961021591658672),(1731,1108004270019068087),(1732,950370032092782724),(1733,15089819494550180372486),(1734,119311306784854),(1735,15237506058024617820198),(1741,9076770979996407218326),(1744,16980582590),(1745,15200585535083281694728),(1746,1062977070509400240),(1748,1531279404348022804),(1749,123709555286176),(1750,123709488177312),(1751,136903760986196),(1753,1387141674270367764),(1754,229253879316548),(1756,3136315820688974168093),(1758,7932955736241568268438),(1760,9150634525732254580777),(1761,20871848040),(1762,262463237744553761983627837444),(1763,1695934),(1764,609136020532996765652872659078),(1766,1044962122311262409),(1768,2048231),(1769,14430150815),(1771,1071986467646464175),(1774,68010047279112320812572822),(1776,11363577191111095369757),(1777,981901280825409620),(1778,8523368657784919343254),(1780,8412679160296561352741),(1781,1067452079008948356),(1782,9076838540037729075366),(1783,9298059812248247607377),(1784,8449581680390569533588),(1785,139103590424749),(1786,1396220891536703510),(1787,2150158272886700134584118252052486),(1788,257522055762161382530610438152),(1789,1071984270166999238),(1794,136905573990601),(1796,16980582638),(1797,1040450275608510671),(1800,11363757329598631878676),(1801,13208945174268498165830),(1802,15827774829740914409480),(1803,136905574113496),(1804,1121531563521908952),(1805,1108004270019068039),(1806,137454927274174),(1808,1139547610493419735),(1810,4949482416688578056024804088381572),(1813,206716307021865),(1814,1008926177124515936),(1816,16711999717),(1819,206716306792489),(1820,70126220906298579530875015),(1821,138003206561927),(1822,981889732597473426),(1825,539799589239986660098893299854),(1826,123709488152759),(1827,122105418783589787157012521),(1831,28412966877252667945951263),(1832,1022632168259496368033604354070),(1835,9076770979996205891767),(1840,1013406682913554568),(1842,11363649242107862130708),(1843,15101264017),(1845,16980435134),(1846,1556591),(1847,11363649243207575085076),(1849,1108003719927611415),(1850,206716307038249),(1851,972895727750643847),(1855,119687567288493311217205314),(1858,9076870067985173766183),(1859,107598124516805045628854313),(1863,13208337187768711503919),(1864,9076870067985174806567),(1866,36573843357957120254713887),(1868,89464348029142593159110664),(1869,36573843430014714292641833),(1873,4464575970687882534953),(1874,11437445230550093045801),(1879,12544168813478311010341),(1881,13134550210374361653293),(1884,2150190453584401461496005454520324),(1886,16980041909),(1888,3210116307782694486036),(1889,186922815889476),(1891,11363649245956354228265),(1892,1035941177416278159),(1893,11474329710398745780265),(1894,12544240880419607224340),(1895,9003074083391570214949),(1897,1531279404750774345),(1900,2150098845719447346883892655210500),(1902,107598235323386772274356229),(1903,108203325431501441642864647),(1905,17613609726801645310645872814238875652),(1910,6004316231099598000573751083728900),(1911,1108020213004820630),(1915,1134999473195065384),(1917,93091014645392451370721300),(1920,1135006070264832052),(1928,9298064316948259307644),(1929,869275001425002550),(1931,105557411676212),(1935,127007083511974),(1946,123158255108150),(1947,138551418126390),(1948,15504023750),(1953,855784546461073558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c15ac3631471 0xc50e8a31145e 0x26c204ec09d0066 0xd344e540db86ae) (w 0xd2e6e88a32860b 0xc019899502d2 0x194439888df1696 0x33d419d43738e82)) (q (w 0xea64e58727074b 0x2745188a1d06e6 0xdce00180331472 0x139c24c81b508fd) (w 0x327415686af196a 0x112c2fe8617187e 0x29fc5a5885d068e 0x1cc442588df11d2))) (q (q (w 0xfb43bc89051206 0xcc00189f90e9a 0x1a7c36b41b58ca2 0xcec13982750a2a) (w 0xd1e12d876707c6 0x42c48086e71961 0x1aac1a3895b0767 0xd2c00180330c2e)) (q (w 0x237c4128a7f1696 0x6d44f1873111d6 0x17ac00180330e82 0x1f5c30b41b58ca2) (w 0x28cc39888df1696 0x272c328872702b6 0xdcc0018033036a 0xc5188a1d1472)))) (q (q (q (w 0x1b2a0adc09d0066 0x196c51941b585f6 0x278c4ca8709061e 0xd845ad80030066) (w 0xcc0ad8a31143a 0xc5af809d0006 0xe9204ec15b0066 0xd8c04e43478e3a)) (q (w 0x21ac39e409d82b6 0x2743b989e30e82 0x3a920adc0330006 0x1aac1e1809f1a76) (w 0x112c3278e0916e6 0xd745ad814f1466 0x151c1a989cb0e3a 0x28e450e809d0e22))) (q (q (w 0xc517899502b6 0x19b4588414f8066 0x278c55082f10e82 0x1c44302874d0ee6) (w 0xcc517814f056a 0x1f3a0a7c09d0006 0x1c44573833b047a 0xcc04e814f0d2e)) (q (w 0x21c40e2415b8006 0x1b5c0ca83790572 0xcec28a86b70ece 0x2a843a08ae70b8a) (w 0xcc001874d02b6 0x53c04e87110c0a 0x1fb410b867a813b 0x237c5a580db029f))))) (q (q (q (q (w 0x194c51a8e2b11d6 0x1a2c51989951462 0xc140018033013a 0xc01e80330006) (w 0x1bdc097403d8066 0x19ac212896507fe 0x1d345508df310d6 0x27401e87110c0a)) (q (w 0x2ce201ec0030066 0x1dcc51c8bd9154e 0x27423b803d13c6 0x36e0018033145e) (w 0x1dcc15a412f86be 0x28bc06d812f13c6 0x6d206dc0030066 0x256c1c8812f8796))) (q (q (w 0x2b042e28b531272 0x148c4ca85eb08ee 0xc019803d13c6 0x2f2a0adc0db013a) (w 0x6d632982171b86 0x96c19d826710e1 0x28dc51981b512b6 0x26543a0815b1362)) (q (w 0x28c401e89e301b6 0x36a01ec0330006 0x56e0018033068e 0x28e20dac9150565) (w 0xcc001803d02b6 0xcc00180db0752 0x56e5cb83e0807b 0x19ac36886b70675)))) (q (q (q (w 0x18143a68aa10a46 0x2740018033007a 0x1c19d403d81b6 0x256a11ec67705e2) (w 0x1c43d82cd10c2 0x278c33b833b049a 0x27406d803d047a 0xcc1d480030066)) (q (w 0x26c204ec0db0006 0xcc01e809d06b6 0x7740dc40038006 0x7bc64c814e807b) (w 0x36e03183d4813b 0x9d211ec6631121 0x724202424d85ce 0x163c6f8426787be))) (q (q (w 0x3b1c3de88da856b 0x132c43142e783de 0xd2e0828c40860b 0xdce33f861714c1) (w 0x30fc3ff82ad1add 0x27a21b9c3730c2e 0x26ba1d2c9eb0c8a 0xd121d4c9b90c96)) (q (w 0xd2c6b641298252 0xf140be87f30f12 0x144c28e800e87ab 0x2fbc198863087c7) (w 0xe431743319696 0x4a611681288073 0x3b1a1f8c0cd08b9 0x173a1fcce65077a)))))) (q (q (q (q (q (w 0x5dc26985f30b5a 0x15ec2b343ff8196 0x18e45ca82748803 0x1bf43a387490452) (w 0xf6435888f31c3a 0x10761ec8cd68453 0x29b2212ca6113aa 0x10944f6876f192a)) (q (w 0x29844ea8a430e5a 0x116e3b98a4e884b 0x385a249c35313a9 0x1b9c59b43ad875a) (w 0x7bc32a841f1632 0x124c2128a688953 0xa9638682a4884b 0x124e29b85730acd))) (q (q (w 0x18ac2228e4508b5 0x193439888df1696 0xd345938a6913da 0x2754340867f06a6) (w 0x311a212ca43084a 0x1bc42b3445b8d66 0x132e6a88410898f 0x3b8a276cb690a91)) (q (w 0x14ec51544ff8422 0x144652a8a3b14be 0x39841bf82ef04e9 0xed419280a5033a) (w 0x8ba052c1db0a2a 0xed631d863900aa 0x146637a86fb1839 0x14c60f68421165d)))) (q (q (q (w 0x24ca29ace1b08e1 0x1541a2453b826a 0x26c401989b2868b 0x291c00e87c08aa3) (w 0x156620f8cca803b 0x1cc22afc4fb0dad 0x15ec2ec458d95f2 0x18462e0803e8c17)) (q (w 0x265c5238653147d 0x196e3968e568c4f 0x19ee68180331bc5 0x1ca42b387030c81) (w 0x1a0638185668cff 0x11c2345c72516e1 0x320a360c4f50026 0x159c1eb83fd0de2))) (q (q (w 0x17e4360872518d2 0x16c42e0857f03ba 0x104c20a856687fb 0x4c00a800f0d97) (w 0x1ca42d885c10afe 0x15fc0ee8c0d07fa 0x1b3e28f818687fb 0x131a3a2c57f1aed)) (q (w 0x1c9420044c78dd6 0x4c20a891f0803 0x1704305800f002a 0xff60ee85b107fa) (w 0x173a305c6f5181d 0x37ea37ac7470e82 0x9623acc6bd08ca 0x806100861f0056))))) (q (q (q (q (w 0x6ea3aec667137d 0xda202acf3900aa 0x16fc71e43698736 0xdec1e047698b5a) (w 0x1dcc451417582ea 0x18c5b182468eef 0x2fdc265424785b6 0x1ca42608583092a)) (q (w 0xc4d944cb88be 0x187c6f58ade8ef3 0x357a3bdc6690e16 0x5a2337c70b0cde) (w 0x17e23d2cea51a76 0x1dbc45147b18afe 0x1ef6224847e8f67 0x37434447c189ce))) (q (q (w 0x87422786308d13 0x1f4e29785488f93 0x205a3ebc4f508e1 0x1f6e17d88110fbe) (w 0x1f7e390857d0acd 0x31223fac57f04d9 0x35e2183c3070e2a 0xa3c14945778aee)) (q (w 0x1ffe2c88bba8527 0x37ea142c1cb0509 0x1bf43a387490312 0x6266e886b10cca) (w 0x29c2406c6df0ac5 0x1b742d048138006 0x3dc2aa45a18dbe 0x18b445d87f08dbf)))) (q (q (q (w 0x20761ce8db88fe3 0x2b4453d82710a89 0x116e232845a84e3 0x2f3a220c4410aa9) (w 0x112c1714829842e 0x14dc2bb4831842e 0x20ce65b8afc8aef 0x3a421c4fb0ad1)) (q (w 0x2c62423c5c90b6e 0x13c4357484b8bfa 0x1abe1c584fe89e3 0x212a262c4c50859) (w 0x10d436f484b83de 0x168c10b8b50886b 0x1f6a36fc6490bfa 0xbec76386df0846))) (q (q (w 0x1b84373824e90bf 0x16043398e20849f 0x1b8638488d08b03 0x15b23aac6a10ea9) (w 0x11640074867822e 0x363c41a4869923e 0x1aac225864f042e 0x1d844d989b907f6)) (q (w 0x1c745488dd10206 0x2d740d982db1406 0x16a42d9892d0cce 0x24344d789c10b56) (w 0x149c29185a5030e 0xd8c4c4851f0a2a 0x40e2cb8b530b2e 0x21de38586691abd))))))) (q (q (q (q (q (q (w 0x3bc0a3487b8b2e 0x18c6888b5c9107 0x19cc4dc89c7135e 0x262443d89b70cc2) (w 0x4d42b5488586c6 0x1aac10b81089123 0x1bb46e887611372 0x26dc38e88851abe)) (q (w 0x399c48682db10f6 0xf2c1b189890b2e 0x40c4a7810b0cce 0xc4e0410996ba) (w 0x15a45418d52910b 0x344412284450fc6 0x26bc10b8063112b 0x38842c089b90c86))) (q (q (w 0x225e4e08aff1c2e 0x38143cd86f11121 0x11c244dc7210b2e 0x131c6e88e1b10da) (w 0x1c8437686f10e66 0x26e410b88948e67 0x39c03187331c2e 0x225c3a6889b135e)) (q (w 0xb6c1e581091366 0x253c486866716ba 0xd8c0818e671312 0x39e43d89b70b2e) (w 0x71457386c31c11 0xd4c6e985cb0322 0x2cc4e08b9915fe 0x2ce4e08da11382)))) (q (q (q (w 0x2ce05988851365 0x1c74081c66917b5 0x2704059855115fe 0x199e16382748213) (w 0x2b4419986e71751 0x23ec46088b9104a 0x38244dc86ab042e 0x1c744d38bdb0cc2)) (q (w 0xf0c08489b71362 0x26bc57f83631312 0x2cc4e085510b02 0x2ce4e08da114b6) (w 0x1692063c521018d 0x14543674109981a 0x198607389b48aa3 0x1b0e390870b1c31))) (q (q (w 0xa6c33346cf8afa 0xa6e1bc86db0db2 0x3562333c063097d 0xc0427f473387ba) (w 0x1d761f6875c910b 0x101244ac68d1341 0x1a343ab48979bea 0x22de3b689b49137)) (q (w 0x190c114c72b0451 0x1d74000864d1372 0xf743a387629177 0x1ac411781871193) (w 0x23cc02a8dcd1a36 0x180445d850f0e46 0x195c32689af1372 0x43218653128a))))) (q (q (q (q (w 0x2702287c2370eba 0x2d043d848bb916e 0x345a3d8c3ed136a 0x23ec31986ab088a) (w 0x3c02319c2170e4a 0x2d2c31989b71be6 0x19344d3873111be 0x1d7411b83431372)) (q (w 0x143c4d9872510ea 0x26d429187b08687 0x143c4d985830686 0x26e4333890c8687) (w 0x1d7416688f305ea 0x32c04688748c67 0x18c48681d90a42 0x143c4d9872500b2))) (q (q (w 0x2a4437f8764811b 0xccc1e183cf129e 0x3bb2333c7250602 0x1f54426841f0842) (w 0x9e433387f3191e 0x85c25f82430816 0x1fb441283ed1376 0x217446f8b4b11d6)) (q (w 0x1d7432b873111d2 0x140c69686d68ccf 0x19644db8bb1090e 0x199c4dc86b117aa) (w 0x2174470850f1366 0x1fb4319808d11d2 0x1d7432b873111d6 0x147c3d8408d935e)))) (q (q (q (w 0x3342cf4667936a 0x1ff43be836f0b4e 0x1f4420582790f32 0x11ec77684bf0486) (w 0x23a44dd89ab0842 0x2b4447587ed104a 0x1cc446f8b4b11c2 0xdbe22482170cae)) (q (w 0x219400d80cd0f05 0xccc1b78d090a96 0x1b9436e86e30892 0x18b40a886310f92) (w 0x1aac35889b9042e 0x26ac4db86990dae 0x23ac3f688251376 0x237c5a588e115a2))) (q (q (w 0x33626186570e62 0x1b5c36d86b10cf1 0x7640a280cb09be 0x181420f884d121a) (w 0x199c04684d3019a 0x217428789b3046e 0x23ac3f6863311d2 0x1d7439786570e62)) (q (w 0x2364d38343135e 0x19e447d88950ab1 0x18144d782371372 0x1ac45b88f00819b) (w 0x26bc32b872f019a 0x1ac432c86d286df 0x1b0473983388817 0x2a1436b83c30e8e)))))) (q (q (q (q (q (w 0x11ee39287670ec2 0x61c07f844519a5 0x1aac35b81510c62 0x102c4dc821708f6) (w 0x61e4d786570d36 0x26d43d887470aa1 0x26dc066836f1ba2 0x18cc0468875030e)) (q (w 0x20943f68a7b1696 0x1cc447588e111be 0x269c1a189af0cae 0x26cc392875d0e5e) (w 0x17c2046c34d0a1e 0x14746c240cd89ce 0xb943e78a0e830f 0x355406987068687))) (q (q (w 0x1ca438b85370b56 0x1ca422d40d38c02 0x102e34c83f686df 0x3406943f587ea) (w 0x2fd4690847081a7 0x4b4396857088b7 0x1db434589c0825b 0x17cc2fb810888f7)) (q (w 0x1de427b847a8213 0x11ec08489b488f7 0x26a40468b068213 0x26d421c89b10ee6) (w 0x426084808d8b4a 0x160c21cc72d1b0d 0x3ce402a846e88f7 0x137e08488ba897f)))) (q (q (q (w 0x139e084876f1381 0x139c4d78657160d 0x154226fc4df0a46 0x16ac6e844e78b5e) (w 0x270445b85510a1f 0x148c45b459f8212 0x1f5a2d3c1091382 0x16a65fa85a91c36)) (q (w 0x26d42f985510e4a 0x167c08489c10eda 0x2a1453e45518b4e 0x270427388b68b3f) (w 0x26cc00089b10212 0x26fa084c4df0aa2 0x167a26fc1090cc2 0x24ca273c4f709ea))) (q (q (w 0x15463908585023a 0x26fc059877109bd 0x426084875d1352 0x15a226fcca91ad9) (w 0x1c46c445a790d2 0x75e17a81d68c67 0x1512330c6b70d15 0x19641b746678836)) (q (w 0x2cc04689be86df 0xec22b408d8e9a 0x3c0201dc47f090e 0x4242fc44578ef2) (w 0x115e2ab84568213 0x21d2046c6610119 0x21bc64146798e4a 0x3792394c7250cf2))))) (q (q (q (q (w 0x1c940e147b188d6 0x38c5b48b8c8f93 0x226456888a10f2a 0xdfe1bf83ba8fa3) (w 0xc51686610675 0x1dbc3b98a3b145e 0x1f561b189a48677 0x1b643b0874904e5)) (q (w 0xde414883ba84e7 0xdce31283728faf 0x2e2a2a0c5410e95 0x10ec310474b8a7a) (w 0x259a21dc719040e 0x1cac09447fd93ea 0x265401989968253 0x23b45f689f2912b))) (q (q (w 0x14ac40e48998636 0x28e40198a46916f 0x1cac2348dec9177 0x3dc25b422d845a) (w 0x16ec01f40ed81da 0x6244c648cd8b5e 0x239e3928c1e91a3 0x23be2d785bb11e9)) (q (w 0xe5200ec7090039 0x9ac39f43958b7a 0x24063a382628e7f 0x219a0c3c66b030d) (w 0x19446c048678a7e 0xa6e3eb829a920b 0x9c2214c2fb0851 0x19244254271883e)))) (q (q (q (w 0x20c632788309097 0x53a04ec6490139 0x394298414f8c92 0x2060d380808a63) (w 0x299a173cb2505cd 0x297a483ca2b0c96 0x3322486ca670c8a 0x192c4e949158a46)) (q (w 0x10bc205491b9392 0x3c2098f388817 0xb4448fc0150026 0xadc1da42d18312) (w 0x207236ac6d50c76 0x1ac436a492985f6 0xb4434c840b0dd6 0x180429180010c86))) (q (q (w 0x1a6448942d18312 0xb443958613123e 0x180429180010c86 0x93e127881c85a3) (w 0x299a168c50f05a1 0x26a2309c9a50c9a 0x19344c6835b1252 0x1dbc36ac9eb0302)) (q (w 0x14ac00085eb007a 0x1392395c2d108ee 0x2d342228419189a 0x14ac01982df031e) (w 0x299c32689a505bf 0xb4400080330e56 0x1a3412789a689cb 0xbc449786db06aa)))))))) (q (q (q (q (q (q (q (w 0x14ac3b789c30b66 0x276c29180010c86 0x274c326898b0066 0x1396272800105a2) (w 0x1cae4f5864d1319 0xba4395876f0c25 0x1d941f0869b1b4a 0x139439389010e8e)) (q (w 0xb4400086430066 0x10bc0de810e87c3 0x1c9c13986b70136 0x26941f086430a46) (w 0x41688a670c9a 0x19344d282df0066 0xb44000803314ce 0xa3c286803e821f))) (q (q (w 0x2e5c6d286b705d2 0x190c0f085230d36 0xf436a89c30c9a 0x14ac3b784770bd6) (w 0x43c1f082d10002 0x43e3b7810e851f 0xa3c087803d13d5 0x1dbc1d2410f85a2)) (q (w 0xcc000890d007a 0x194c4d2403d821e 0x194c4f4428f94be 0x1dbc66488f3131a) (w 0x12aa168c643051e 0x63c35882df96aa 0xcc291864305a2 0xf601e810f0002)))) (q (q (q (w 0x1bf45cf82b70c75 0x1944622410f8e46 0x145428f89d7123e 0x190c358850f172e) (w 0x2a6c1a08764831f 0xac3a38259046a 0x147c21f800b001e 0x6f40fe86db0a2a)) (q (w 0x25c405482e90d36 0x63e3218269031e 0x150c000803d03c2 0x2840f28b9e837b) (w 0x1ac40c48dd10ece 0x62628a85008143 0x1b6434c82491c49 0x92c30f41e58da2))) (q (q (w 0x1bdc0f2851f087e 0x2e7c00587610dd6 0x1d9c2a182bf046a 0x1524071892683cb) (w 0x20645418b3f1516 0xcc2d988991022 0xea4124c2fb0a56 0x181c125c1e703fe)) (q (w 0x4c21f87470ec2 0x25c432185150a3e 0x6f4050891b0152 0x1d9c16583d70786) (w 0x150c000803d031e 0x211457e42b78016 0x35c0ea817685a3 0xd062a185d705a2))))) (q (q (q (q (w 0xcd454582651899 0xea4124834084cb 0x24c30f81e703fe 0xdfc37586f7087e) (w 0x9cc14d869905e6 0x2c15b86d10db2 0x25c4321852b0066 0x6f4050891b0152)) (q (w 0x1d9c16583d70786 0x150c000803d031e 0x2f432589d68127 0xb1417980aa8493) (w 0x9ce28a85010db2 0x246c054824b12e1 0x92e000803d0492 0x151443e882504c9))) (q (q (w 0x1f5c19483a905f6 0xc420c843f0402 0x1bdc12586fb0c3e 0x9243a387610dd6) (w 0x24c239893504e6 0xf0c1eb82cb03ca 0x14ac01985570ece 0x246c05489710c86)) (q (w 0x6f42a1818f0142 0x2502018c001007a 0x25a2049c9370c96 0xcc476876f1422) (w 0x20744f941e581c6 0xcc000809303ca 0xea20f2c2fb0a56 0x25c42d981e506b6)))) (q (q (q (w 0x1adc12481bd1236 0xc416583d70142 0x401e8543031e 0xb44071809283cb) (w 0x79c0ff83a90b66 0x246c05489710a56 0xc435b8249037a 0xf42a1818f0142)) (q (w 0x2c6b442018002 0x186c21f802b0d8e 0x1bac37b82010c0e 0x6f432181e51896) (w 0x63c05080a912e2 0x1ae401e80010a86 0x38c168402b8062 0x18740f381ff0752))) (q (q (w 0x1a642e184d70126 0x25c4054891b0056 0x150c0c781bd0142 0xf400086430a56) (w 0x28ac32b89a48057 0xf613487be8063 0x104c20a865b1151 0x147c28a8c448127)) (q (w 0x278c01589e48143 0x328412041bd93e2 0x8061ae89ae83cb 0x3782124c7251c35) (w 0xc520424b8f2a 0x9ce001894884cb 0x120a15bc0031349 0x2d2162c485098a)))))) (q (q (q (q (q (w 0xac52440b5837e 0x6fe2c5857f1476 0xb461b08de113e5 0x1d943a384d30135) (w 0xf0c6ee871d16a6 0x299a179c1cb0b2e 0x13dc27a8ea50c82 0x1bf43a3809b0faa)) (q (w 0x35c76043418e3a 0x16bc02388ed1476 0x13dc04d85ad0b66 0x2d4c26983410ec2) (w 0x72c2cb82fb0e3a 0x11e1798b7f041e 0x28ea179c35d0165 0x378440c8b3f151a))) (q (q (w 0x252417d8a3b01c6 0xdfe28f809a8683 0x51c3b4800d00f5 0x377414280ed033a) (w 0x134c04d84f90a2e 0x165c0e585af017e 0x145404d400d86c6 0x17a426985af050b)) (q (w 0xfbc1f0c1350753 0x52c13e84fe87df 0x5b418c88150672 0x6a41b38a830f26) (w 0xfac408881911da 0xd8416881ef13e6 0xcac50c8a6d0faa 0x2524071896905f6)))) (q (q (q (w 0xb1c52f80190786 0x1d843b28877097a 0x34843a380ff022e 0x26c2a885b31266) (w 0x1c742f484d309ce 0x661f78a3b0afa 0x20dc1fd82db0fa9 0x23b41e58de1164a)) (q (w 0x25244f98969124a 0x7540ee81cb03b6 0xfbc51d8019034a 0xd4c4ed401985f6) (w 0x66179801905a3 0x131a18cc4d30bf1 0x2f7c43043ef8a6a 0x3a6221fc94903b6))) (q (q (w 0x170c4a444738caa 0x25dc40f44ab8136 0xf0c54944c58a56 0x16cc2e183350136) (w 0x2d4c023894901fe 0x1ed4597896901c6 0x165c17982fb03de 0x131420f852b0faa)) (q (w 0x11c43d8a5e808f 0x2d4c2df800c808f 0x2fc515400d8b2e 0x28ec1a080470b66) (w 0x165c5a982f3001a 0xd062dd809a817f 0x27cc023879b1455 0xd4c1b0813513b6))))) (q (q (q (q (w 0x28ea262c0191492 0x10fa1f0c4c507c2 0x25a44f983a903aa 0xd4c00689db06c2) (w 0x6452482f30faa 0xeb4533400d87c2 0x28ac12e8a5f0ea2 0x276c4f987b5008e)) (q (w 0xbcc3ea835306c2 0x6452485970e3a 0x27ca006c00d1476 0xd4c1b089db017e) (w 0x29241f0800d12d2 0x1b8c6be400d8032 0x11e03f87ee8033 0x2cba05fc0711105))) (q (q (w 0x1c043b0425d8d7e 0xac53842f38df6 0xd7c67643a9801a 0xf8653883a914aa) (w 0xbc44ef80651425 0x8bc464809a80cb 0x1ac43918229115e 0x1540dd8dcd19da)) (q (w 0xc43268a670c02 0x190c1f089a5051e 0xea452a8a710002 0xeb21d4ce310453) (w 0x297c32a8a2b0b32 0xea64d282290752 0x297c515870b144d 0xea453386490c9e)))) (q (q (q (w 0xea632189a50452 0x1f6a1f0c36113e5 0x289c515443f884e 0xf52262c2291062) (w 0x207c4f98ea51ad6 0x7b4295878f06c2 0x2864262810503d2 0x7bc52f866914da)) (q (w 0xf5617d82290efe 0x29b4752817d07c1 0x28640f6878903d2 0x131673f8a7287c3) (w 0x18bc2258bdd1455 0x106430f86070bf6 0x208456888bd0a8a 0xf5406e83e1103e))) (q (q (w 0x1dfc0f78a5f0cd2 0x85c1d4822903ce 0x270417d882b134a 0xa9c4f943d58a56) (w 0x904072878906c2 0x2c943f4831b063e 0x2864536881f1042 0x269410b83a90452)) (q (w 0x14ac4e082fb1056 0xe3c0be42a787aa 0xc7e536836113e6 0x9041b08e4713e5) (w 0xc7c5bd88170fd2 0x286453680e50f12 0x8a41538ea50326 0x20ac4d282170752))))))) (q (q (q (q (q (q (w 0xf5429589c105f6 0xa9c06e8192854f 0x8a20c9c9c107aa 0x64e0c98a671a6e) (w 0x8a2038c0711e21 0x1d920c9c19306ba 0x64c16842a78e8e 0x64e11483630452)) (q (w 0x8a65bd83bd15f9 0xb4603680671149 0x37c218fccd91491 0x26c4528539005e) (w 0x127c24d851308c6 0xcf42c7840f00e2 0x28ec38b840b0866 0x26943268a670326))) (q (q (w 0xc7c321828f0062 0xc43268a670c02 0x2292018c9a5051e 0x2d4a038c11f022e) (w 0x6fc2dd85af050a 0xbda0dfc35d14e2 0x185435442858572 0x155414286d70db2)) (q (w 0x399c3b38a850322 0x3e428a858b0d6e 0x16bc2dd809b0e36 0xd5c0df835b0692) (w 0x1dcc53841bf94aa 0xd5c147c35d13e6 0xcf61ab8cec863f 0x2e20dfc31f037d)))) (q (q (q (w 0x153c2a4852d0a5e 0xcf619e8a54863f 0x15fc08b853f151d 0x29246d6833c877b) (w 0xf560df8a3b0326 0x17e4606850f06fd 0xf2c19c821714ce 0x29242bf89a513e6)) (q (w 0x23ac41283570326 0x4844b489db0e62 0xd6c01880ff023a 0x28ec0c98a49067a) (w 0x210c3b0437f837e 0x15fc1bf8a8f0dfe 0x64c524833d0e4a 0x297a1f0c1bf1476))) (q (q (w 0xb4403d89050876 0xd6c0a38e7700b2 0x1c0c1ea8a2b077a 0x136c2b48445151e) (w 0xdfc49983e10136 0x64c524857f0e4a 0x1ee19e81bf1476 0x297c20c83270c41)) (q (w 0x1ec06b8ecd0a96 0x23844748ad110ba 0x14a437883d51456 0x26c26d8a8f0e06) (w 0x1c941bf893307c2 0x28ec0c98a490afe 0x299a03dc33d037e 0x1bfc03d8e751ba2))))) (q (q (q (q (w 0xcf42bf837f151e 0x6fc51d81931492 0x29c203dc35b134a 0x1ee03d82d186ba) (w 0x230419487ed16d9 0xfac10b809f06f2 0x1d9453386ab0d72 0x111416d8dd1150a)) (q (w 0x15a449286ff0e0a 0xc439281db151e 0x29241ad89a500f6 0xb440df8a3b0326) (w 0x4d403d42d193e6 0xcac09d82d0864f 0x15fc1938a8f0de2 0x29540e581931492))) (q (q (w 0x6fc51d807b051e 0x292203dc35718ea 0x1b8c5d441bf8b8a 0x1b8c07e428f9ac2) (w 0x17ec748824285a3 0xc9e32a80fd03e2 0x2a0c53f8bd10669 0x936177824c867b)) (q (w 0xfba1bfc6ed0ec1 0x1cc24f43d58de2 0x11c45fa43e1886e 0x2ca1d6c4b9075a) (w 0x26a407389b50ee2 0x173a059c72f0eba 0x3912073c4af0972 0x206c3b543ef88ca)))) (q (q (q (w 0x10de0308d148817 0x10dc0308445064d 0x1de433085a4864f 0x1dbc3b989c1136a) (w 0x10ae077842a886f 0x102a21dc58b0211 0x18ac31786ab041e 0x115c4df440b8e4e)) (q (w 0x270222bc9b50166 0x2cc4df876d011a 0x23622b89b3136a 0x115e17886651991) (w 0x42221dc43b0119 0x26c401589b30afe 0x23405989bf0876 0x26fc21b89a88213))) (q (q (w 0x2d0408440b38166 0x2342f580b307da 0x2ce27e8ec8811b 0x84441287ed03c9) (w 0x16ec6068d028213 0x16c42ec867a83cb 0x16c42e0867a8423 0x10ee0718db2886f)) (q (w 0x29042de816b086d 0x1b4435b8d0282d7 0x1a5c29185b10b82 0x19143258a3f143e) (w 0x165410844378c86 0x1d7a108c5bd0b82 0x1d9c36b86eb0fae 0x1adc28a8cf50d1a)))))) (q (q (q (q (q (w 0x17045168d030ab2 0x238453d85bd0b62 0x10dc3a08a3f0e62 0x1b5a108c211143e) (w 0x1adc28a87670fae 0x30942d885c11a06 0x340a231c7410d2e 0x8440b544e58b82)) (q (w 0xd5c046416b88c6 0x39d46718c388423 0xe744bf44f7932e 0xd54046873101c6) (w 0x290449d841f09ee 0x16bc28785b3145a 0x287c68189190ca2 0x148c28a84d30a4e))) (q (q (w 0x162c2fc43558a06 0x13f60718e1089ef 0x38ac47082711585 0x145e4cb85eb0bf2) (w 0x145a296c0e30b19 0x13dc516451786aa 0x189c1aa8de90a2e 0x1dbc4f28a3f06be)) (q (w 0x844397816b1492 0x5ac524876f13ca 0x1434042818686ab 0x2d42e18d02810b) (w 0x111c3c144f786ea 0xf4408081070fe6 0x24ec27b895d079e 0xcdc27e836901fe)))) (q (q (q (w 0x23ac41287951d4a 0x27f45218e75042e 0x111e1ab808d05f6 0x111e2238cd71481) (w 0x1ac430086590769 0x3a8c52043b58e46 0x111c1e183dd076a 0xd5c046832b046e)) (q (w 0x111c1af8996888f 0x13de1a689cc888f 0x16bc0f24447888e 0xd542238a2d0b16) (w 0x5ac524876f13ca 0x24843318a1e82d7 0x1d0c4708a4104e2 0x265c3138de91c56))) (q (q (w 0x1d7c3898a2d06be 0x27340468a3f0d3e 0x239443583d70f9e 0x1cbc1e183dd07b2) (w 0x1cf451f41e58e82 0x237c53d8b4b013a 0x23439888eb11c2 0x2904326874106ae)) (q (w 0x7944cb84f71cd6 0x2794524809d86be 0x5ac51e87730eda 0x7962d88d0282d7) (w 0x36a21aac5bd1459 0x1db45a1435781c6 0x274524816b07da 0xb5c03f87ac813b))))) (q (q (q (q (w 0x29ec3488eb303d6 0x1dbc2e08a4885af 0x2744f28773147a 0x7966e381e4888f) (w 0xbec1c88aaf0639 0x399c14244f781c6 0x17d449d84f71636 0x1c9c2e28c83139a)) (q (w 0x16c46818cf50dd6 0xf0c3eb85bd145a 0x694166844703ca 0x29243b98a3d02d6) (w 0x79604e89e50ede 0x2b9c346827b0969 0x28dc5208463147e 0x1392142c9970e2a))) (q (q (w 0xb2c6e384478b62 0x238c41c44b58772 0x694142838307f6 0x5ac51b8a41086e) (w 0x28f425a895d0796 0x27943b78a490ee6 0x16f451e4285813a 0x27943b78a490ee6)) (q (w 0x107c65c44b5813a 0x8e436b8a1f0d1a 0x16c42fb8d030d6e 0xf4c25a8a2d0473) (w 0x10dc2318a3f050a 0x7940b58a371482 0x1dbc5248773147a 0x28fa142c09d13ca)))) (q (q (q (w 0x290421b84630472 0x1dbc524816b146e 0x2744f28773147a 0x1dbc52483d303ca) (w 0x28f41aa809d13ca 0x27943b78a490ee6 0x24620f2c08d013a 0x7944cb82db03b6)) (q (w 0x28f4046816b050a 0x79604e89e50ee6 0xee40f281e11399 0x27943b78a49011a) (w 0x33d422341e5813a 0x28f43b78a490e4e 0x8e604e89e50ee6 0x290421b8cb71bc1))) (q (q (w 0x28f43b78a49146e 0xbec04e89e50ee6 0x75449d41e583ca 0x27943b98a3d03ca) (w 0x27341aa816b013a 0x29243b98a3d0472 0x27604e89e50ede 0x5420b5c3af0119)) (q (w 0x66c1d14151842e 0xe8a0b9c1c102e6 0x47c3d8419b87b6 0x79618188848383) (w 0x8e652481931475 0xbec732843f1095 0x1d4c08486e8850b 0x1f6c0858ec7105e))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c34880e5066e 0x192414f82850ea2 0x14ac0f782170bfa 0xafc11a430385f6) (w 0xebe392893286ab 0x9d41eb8b9f0701 0xf4e26d86a88703 0xf6e331845f1aa1)) (q (w 0x1d5221bc4db0dad 0xac49c443f85da 0xac6f144479276 0xac51944639a06) (w 0x21c404644b59482 0x145e434857089cb 0x28f2013c027096d 0x150400a452f8006))) (q (q (w 0x360068a548a6b 0x150635e84650b3d 0x12ea279c4f31031 0x206459f88171162) (w 0x12a4371825c8977 0x58e0b1817684bb 0x22c440c8019171d 0xe740718b3d0646)) (q (w 0x2f1c498401983de 0x19540f7825c8953 0xa94511425d883e 0x152e1ae808c8a93) (w 0x51c21580670829 0x10ae1c98db280cf 0x1546086844d0ac9 0x5f408680210f11)))) (q (q (q (w 0x337c18d831d0742 0x20943ca8b7f066e 0xe8617d832b0186 0x17942f3844d1bed) (w 0x30c32f87cd1422 0x36822c6c2fb0656 0x1696384874b06fa 0x30c19a81e50671)) (q (w 0x134c2f441e58656 0x173e35e87668b8b 0x163440f841b1b69 0xfe22c6c52b0f6a) (w 0x20943ca81090a36 0x7bc17d832b0186 0x30c1cd86ae87f3 0x17d618d85d98656))) (q (q (w 0x17de426827110ad 0x176606e80e50bb1 0x1052300c7e91711 0x11041944613801e) (w 0x11063b08a850e02 0x30b230aca8303c9 0x1dc44d24627888a 0x184e00986128c57)) (q (w 0x17d419b45358a6a 0x17d617d88250f2a 0xf5231dc36113c1 0xdae37684c706d6) (w 0x12bc2fc81d50bad 0x4942b543d58972 0x145401f41258a7e 0x16cc0ea8b530b8a))))) (q (q (q (q (w 0x1f34558465b8b2e 0x2674225865b129a 0x262a32dc2fb1a6e 0x2b9432d865f86a6) (w 0xbec32f465b8e5e 0xd74495808d103a 0xcc006852b0cb6 0x1cbc314465b8bd6)) (q (w 0x1c8477787348c53 0x1abe5688da88cbf 0x2c6222ac45508e9 0x1af6213847583ea) (w 0x1c9453e84fb16e1 0xc4cb85370502 0x1afe31489a31dee 0xcc1d4c76d0751))) (q (q (w 0x1b1e31489a30002 0x1b56314876d1345 0x267406884450009 0x1ca46e886ab098e) (w 0x266c31489a316e2 0x1c944378741184a 0x34649080d0800b 0x265c36a80051349)) (q (w 0x1635f89950d8e 0x265c44a83a90001 0xea62a186291346 0xee44cd83570119) (w 0x19e43b689a51be6 0x2b441d486291346 0x160c4c9435791c2 0x3421abc3a906ae)))) (q (q (q (w 0x190c3b689a51be6 0xea433c83570e62 0xa02068c6291346 0x268c3b689a50cc2) (w 0x1db415b42818c52 0x18a44d18281132e 0x1600280d1132a 0x17342dc8661007d)) (q (w 0xc7a068c5cb112a 0x34477b42819bee 0x1431489a31256 0x34646a8c88800b) (w 0xade37686ff0aa9 0xc7e2a18005156d 0xd5e2fc85151199 0x144cc831f03ba))) (q (q (w 0xfc28785a8863f 0x7743a28c0d0a3e 0xac4cb87250afe 0x18a44d1831f132a) (w 0x265218fc0051332 0x1d141ab89970056 0x18a44d181dd0b2a 0x144cc831f0a46)) (q (w 0xc7e22c826c800b 0x24521d4c6631ac9 0x171436045a98cc6 0x75462a85690bd2) (w 0x161408f83af1a6e 0x1244a182bc8bd3 0x384a15ecd2108c2 0x197c2228a850c86)))))) (q (q (q (q (q (w 0x17f407f8569151e 0x2a0c5a5899b066a 0x36cc4cb88110d9e 0xd7404682fb1422) (w 0x268c69b8597133a 0xf2c3b8876f1332 0xeb42e2803e8d7f 0x196c4cb811f181a)) (q (w 0x4d41ab89951326 0x165c09a8dab0b2e 0x17166068610875b 0x1e2c2f285e70959) (w 0x133c3e3821d0132 0x207c4118cc105b2 0x42c43080df01b2 0x24ac50887b50796))) (q (q (w 0x7544cd894d1216 0x19a44c981cb03b6 0x263c55d82a506ae 0x1c7469b899d133e) (w 0xbec314898d0726 0xd4c4c5872f15ca 0xd5e0ea81b88133 0x253450880e31256)) (q (w 0x265432d89931016 0x2b944c583930132 0xc4d2872f06a6 0x165c314898d132e) (w 0x24ac07186be8133 0x11c45a985e9129a 0x262c4ca86730d92 0x239c32f8a8509f6)))) (q (q (q (w 0xeb4547856906a6 0x18a44c68d370726 0x2642be835d011a 0x1df44818774875b) (w 0x2d2c19a84df0202 0x378435e88111506 0x253449583cb01c6 0x266c0e581d50bfa)) (q (w 0x17ac4c786cf0b8a 0x16c4314898d0e5e 0x34dc4ce8ab90c86 0x26941a9898b05f6) (w 0x1c841ae808d075a 0x265204cc0990afa 0xeb44d280990b7a 0x16c433086108133))) (q (q (w 0x2644d1876f134a 0x16002898c86bb 0x1dbc002435d86ba 0xc1ae8996875b) (w 0x2644d183ad134a 0x26643b980048133 0x375c3b140058132 0x6540e2435d8d72)) (q (w 0x2b20cac7410ec6 0xfec6f085590246 0x1e543e18b4b1162 0x21f44398879107a) (w 0x190c334899b1b52 0x34dc4ce83c30536 0x130c2c089930e9a 0x23407181b70706))))) (q (q (q (q (w 0x1d04269835d100a 0x114c00189970e42 0x173449585c7132a 0x2664314898d0d3a) (w 0x368400289a30132 0x92a056c0051346 0x36a43a5887d05f2 0x38c4c9899b0c06)) (q (w 0x16043308359132a 0x26342dc892b1a6e 0xc4cb87210c52 0x40c00289a30e12) (w 0x36841638805011a 0xfc384872116e2 0x268c00189970cc2 0x169413a4103800a))) (q (q (w 0x40c2a38c830c06 0x36845b88359058e 0x1c843848d37007e 0x144d185810cc2) (w 0x18ac0568003132e 0x144d18629131a 0x232002c0991332 0x12e422d403f81e2)) (q (w 0x2b6185808c8133 0xfd2078c6ed189d 0x42c41841038e2e 0x92e27387448247) (w 0x232163c3b70119 0x3e404642038406 0xc2e194808c81f3 0x23207dc0fb0119)))) (q (q (q (w 0x1c5404640f581ea 0xd6638d808c8653 0x2321d6c7190119 0xd24046435b86b6) (w 0xc26184808c8693 0x2320ffc1ff0119 0x81c0464205840a 0xd961888364840f)) (q (w 0x832104c3110411 0x30a4046420d8622 0xfd661a808c876f 0x232229c8050119) (w 0xee4046445b9d7a 0x151e41f808c8773 0x2322acc8e50119 0xc4413740d581aa))) (q (q (w 0x9ee13d808c84df 0x232041c0830119 0xc44379428d851a 0x1676188859c8afb) (w 0x1dea0e2c3110389 0xc1c04645a58622 0x1ee03d808c860f 0x652046c4410119)) (q (w 0x27452341958622 0x11062bf80988623 0x4441e783d10fed 0x2600487890f72) (w 0x44610b8d3d11f5 0xc263a483090e0d 0xf46071839d0c69 0x1e222e2c7251a09))))))) (q (q (q (q (q (q (w 0x31ca1b6c4ff06da 0x1a1a2bac5370aea 0x45c54b45e98006 0x18462dd85af002a) (w 0x154c24b8049004d 0x9c54c84b6804f 0x119c22c84c70a6e 0x9e29186110af6)) (q (w 0x4c00784130801 0x16bc2dd8611004e 0xf8401840278a6e 0x28e2024c643121a) (w 0x1b946374347868e 0x20941f0cb4b0666 0x2a12200c8eb11be 0x15a454784451c26))) (q (q (w 0x2e5c1dd44598af6 0x145c247848d17aa 0x2a143a387490ad6 0xeee39287670ec2) (w 0x123e39287470ec1 0x31da0c9c0330325 0x15a224bc5bb0b5e 0x85c20044c7826a)) (q (w 0x2d2c1e187ca8803 0x251a200c8df0802 0xec40b14447888e 0x2b44276416384d6) (w 0x60c5bf426b964a 0x85408383368307 0xbec0c18336842b 0x13b626987448307)))) (q (q (q (w 0x1ac2c1811f028d 0xbc14b82088a2f 0x1be43038adf1af2 0x2792017c7350dee) (w 0x107c00c455386c2 0xe4c0df893a8033 0xd4c4e641bf8722 0x90c00f85a28c23)) (q (w 0x1f6c3f488b1003f 0x85c0df86a3102e 0x265c6f486110c92 0xd8c51f8d371482) (w 0x154c523854b148e 0xd8452341bf948e 0x291c43d81be8c53 0x18ae1b18a46837f))) (q (q (w 0x291c50f8b331c09 0x2f343eb86d28c6b 0x168c01184288cb7 0x2e32011c2fb1cca) (w 0x22e459f862d0dc6 0x38c6f0826b1032 0x85c17d84791276 0x27346d786ab0d72)) (q (w 0xd4c59c83830cb6 0x29043348697184a 0x1c7431589971a6e 0x205a23cc741148e) (w 0x6d415983f30c02 0x11e451f8611042e 0x34dc520801d0e82 0xace3158997148e))))) (q (q (q (q (w 0x2d2c5bf83c51301 0x1a8c34888111506 0x356a1f9c217053e 0xace0df8a3d0566) (w 0x192451f870b0c69 0x34dc52082b30c9e 0xace3158997148e 0x291c2a98a470a96)) (q (w 0xc4a2a9c09d08f3 0x18a2158c2ad0562 0x18464f28601813a 0x295215ac0f30569) (w 0x18a61c988ed0b7e 0x18ae1a68db313b1 0x103c319858f11e1 0x134c28986128c6b))) (q (q (w 0x14e620785390c6a 0x104a31ac65d1c71 0x125624f849500d6 0x105c24d80790b49) (w 0xedc2078413142e 0x163c29c84350866 0xba32dc66b0e2e 0x14e438b83b706c6)) (q (w 0xbe219866b0b1e 0xbec10b810b0f2d 0xd3431589d91022 0x11544b3877113e2) (w 0x299452980d70276 0x251c538839d08f2 0x42c0ef8db288ab 0x268a0efc2fb042e)))) (q (q (q (w 0xd7c615445588aa 0xbc5298a7108aa 0x126c2d685b508c2 0x196c03580130c6a) (w 0x134c6f882b5076e 0x19ac24a85130a46 0x163c38b8539086a 0x1442017c433081e)) (q (w 0x18141af8ced019e 0x16d4291854308ee 0x125428984d30026 0x14e42078717086a) (w 0x10cc2c7806b0cd6 0x100479b4455805e 0x299c018865b9cea 0x1114002876d19da))) (q (q (w 0x273c0ef895e8063 0x1dbc4f3834d156a 0x1444526893d073a 0x11540188a3d1332) (w 0x16d42308053009e 0x4c31a849b0b5a 0x150c23b860500d6 0x134c6f880d7056a)) (q (w 0x19ac24a85130a46 0xbc2078717086a 0x10cc2c78539076e 0x175403c857c805f) (w 0x104c25e84170936 0x12542698523005e 0xedc15a84350cd6 0x1c5c207858f0a72)))))) (q (q (q (q (q (w 0xc04e402f8866 0x1c42489e68063 0xd120efc6b70ede 0x80c185405380a6) (w 0x81418542b5858e 0x103e2bf8438868b 0x10ce20d850708fd 0x78221ac0e304d5)) (q (w 0x1adc2cf4205840a 0x3abc138445590d2 0x170429a446195a2 0x27dc3018309175e) (w 0x151c194827b0d62 0x1c9467a868b08b6 0x126e2de88ba892b 0x18c2288c35f0009))) (q (q (w 0x1abc47045139a3e 0x34dc05e45358e62 0xc300453991ea 0xdb43fb458f87fa) (w 0x6fa1b6c32b0186 0xf141b641bf8006 0xc40df436d8792 0x3260ec80c88063)) (q (w 0x6fe2b381390ae1 0x273c4e5802b1399 0x167e3ed8b7a8793 0x120a2eac72f08f1) (w 0x180602f80438086 0xc9231ac26b11c1 0x5ac67c465d838e 0xbc4002416b8652)))) (q (q (q (w 0x7fe0ff800485e3 0x31ba263c583098d 0x47c50b465f9a76 0x107c2fb46af822e) (w 0x29ec19745f78caa 0x1afe0178a5c865f 0x2a340318bb510f9 0x1a603480048d83)) (q (w 0x12363c76d1195 0xd8c00246758cea 0x1b3e10b8ba68d93 0x1b563c9818302d9) (w 0x2c22fbc1ef0bed 0xbac39f80cb09f2 0x76603681d904d2 0x24fa134cb4b029d))) (q (q (w 0x2232175c92f10be 0x11ca27cc8a910be 0x1b5a35dc1ef0d76 0x2a0c36a46e98d36) (w 0x4a36ac8111032 0x2932379c5c70b6a 0x292c222844b1e72 0x100452646f783de)) (q (w 0x8ec18983c319ae 0x4143be8841058a 0x7b40f786f70ac6 0x29fc32b832b0186) (w 0x146c474885d11be 0xbec71b88eb104a 0x20c400d834a8df3 0x1bee19580c3042e))))) (q (q (q (q (w 0x1ac425f88f31745 0x257a38ac6591e72 0x101464483c31d2a 0x2d1437d8a4d11e6) (w 0x8a41c187f3127a 0x4245bd830d13ce 0xcac061876f15fa 0x146c3f68657149e)) (q (w 0x23ac3ca8369104a 0x279a37dc2fb1c6e 0x8fc189836d0e2a 0x31bc1628a4d0476) (w 0x14cc3be86f71082 0x7bc37c8a4b0dc6 0x146c1b486fb03da 0x1fb43ca8b4b10ba))) (q (q (w 0x23ac46f88e9104a 0x30c2ab80011c6e 0x11dc17d8a4f0656 0x2f54716423b8cae) (w 0x225a11fc36f0cb2 0x3a44af80bb0202 0x1e6449e87af1912 0x293c1868271073a)) (q (w 0xe0c17d8e6503de 0x134c36b40bb8d46 0xf5c71686a701d3 0x23cc3928bcd0cc2) (w 0x2ea162c6b1091e 0x2174193810906d2 0x20943f6879514f6 0x38dc47588e111d2)))) (q (q (q (w 0x34dc529865705f6 0x1a8407440bb83de 0xc9e37e8dd0861b 0x1354716836d8eb2) (w 0x23cc4ef84570cca 0x190222bc6b1091e 0xf6437e85711846 0x335c6e88a8507ba)) (q (w 0x135639186b108ca 0xf644e780bb0421 0x2954002872319ae 0x23cc11f8a4b058a) (w 0x135471688af1442 0x2ee358848f08ae 0x294c3288e950421 0xf7c4af83c31a6e))) (q (q (w 0xf644e780bb147a 0x8f42878e2c847f 0x8fc51088af11e6 0x292c03283b4847f) (w 0x1961ee83d9047e 0x2f546648a931c59 0x1943b1874711e6 0x842032c6b10e46)) (q (w 0x141a689cf0476 0x198c510852f14aa 0x294c05d8a3d00ca 0x19603286651a6e) (w 0x1c8c66c845f0d01 0x238423088da847f 0xb163298731083e 0xbb414e43b5800a)))))))) (q (q (q (q (q (q (w 0x115e1eb8404853b 0xfc2125c57f0495 0xac48b40218042 0x6cc1f8c9191246) (w 0xd9e1b3827488c3 0x18f226ac66d15b9 0xed4449451b8cc6 0x223400188a70b06)) (q (w 0x182c1c18bfa8a67 0x39407f859f0ada 0xa7c1428bcf0d1a 0x146c05e82170ea2) (w 0x24c19583b513ae 0xc45384170a66 0x12f425b84150826 0x1444681ef0962))) (q (q (w 0x155406b8832817b 0x227c38985790126 0xc45381ef017a 0x22343298411082a) (w 0x1c4441640bd800a 0x146e00188a6876b 0x229405ec35f0179 0xd7e1088361142e)) (q (w 0x15f40f386431065 0xd7c26a86970c42 0x15e40498bab01ae 0xd8450b8003114e) (w 0x1c4c20884170422 0x4cc2b6435f914a 0x1dcc50b41338e42 0x15e44658bab0266)))) (q (q (q (w 0x105420984110b7a 0xd7c45188a50e26 0x12099c8a50a36 0x320405e435f8cee) (w 0x1dcc451872510de 0x229425e81330cf6 0x1b2a05ec4b70962 0x19ec26ac7250afe)) (q (w 0x4cc25b84b1097a 0x2f645280bd1196 0x223417d875117c5 0x1694049856d042e) (w 0x105c1b18585000a 0x227c20a84130822 0x2f447a87210a72 0x229425e81330cf6))) (q (q (w 0x152c05ec4b70962 0x146e00a861286c7 0xc7a299c0030ba9 0x12bc081431f8b06) (w 0x26639280988207 0x1292220c7250881 0x19f434244a58e4a 0x76600581d88a73)) (q (w 0x1e120c2c1850325 0x66c0b9456d8c9e 0x66e392836a82e7 0x64a1b5c0e50d79) (w 0x2f9c58043d187a2 0xabe32282ae8afb 0xaf2033c1d100cd 0xd8431542bd8af6))))) (q (q (q (q (w 0x264aa80088b3f 0x12174c2e90009 0x19b400241fb83f6 0x182e33280048b4b) (w 0x12170c2e10009 0x1e4002407580ea 0x1be037800480f3 0x121a8c3510009)) (q (w 0x894002425584aa 0x7f60fe8004844b 0x12039c0730009 0xd6c002425184a2) (w 0x1612c800486b7 0x8ba118c2370461 0x8dc119422f846e 0x82611b82088467))) (q (q (w 0xbda106c2370419 0x8dc1b24259846e 0x2361ac808c846f 0xc2427287330eed) (w 0xca420b87250e82 0x12f433d8415017a 0x22942588133096e 0x125217bc363142e)) (q (w 0x2f417b88cb0b1e 0x12c425b84bd0cf6 0x22a217bc133114a 0x2f41084307860e) (w 0x4041808ed88613 0xc061e583390666 0x17c180854712ad 0x85c120824300c2)))) (q (q (q (w 0x12f433d84071112 0xed444984b1096e 0x1fb4412862103ce 0xc24451873111d6) (w 0x4cc1fb88ab0b4a 0x18643218669142e 0xca420b84110d2e 0xc1c17b80bd114a)) (q (w 0x229420a80bd082e 0x822099c76d017b 0x2b7c30f8297852e 0xa5c30c42f78e16) (w 0x8443d942978c3e 0xc1e3918d708603 0x2f43b785111145 0x1c942bc86ca8613))) (q (q (w 0xbc4494333914e 0xd663298657111a 0xcb21b1c7b30179 0xc8c18e811b03da) (w 0x5c2aa839d01ae 0x4cc46585bf0b16 0x105422587951696 0x1cc445588eb11be)) (q (w 0x1c5c44982970cb2 0x10444448407005e 0xc241ac80bd082e 0xfe4789411b8666) (w 0xd64444873111d6 0x46c44683330612 0x5e2df801706c6 0x1b1a08dc2bf045d)))))) (q (q (q (q (q (w 0x3b6200bc0bd002e 0x5c180430980be 0x13542314017817a 0x12f425b81331196) (w 0xdca00bc0170962 0x1b2450b41338866 0xa5c2a54301802e 0x1c7c446870b0cd2)) (q (w 0x16444538893113e 0x105c20885850b32 0x5c50b8d371156 0xfcc44642978602) (w 0x152c45482f70726 0x105c20880bd06a6 0xd844518d371156 0xbde1808017142e))) (q (q (w 0xc7600b854b142d 0x22ac225835309f1 0xe4c33988931a6e 0xc741b088a3017a) (w 0x285c17b86690602 0xdac3ed432d802e 0x1ffc17d86a3113e 0xcb415987df0126)) (q (w 0x22342fe831d0726 0xa5c17b86430cd2 0x104c25884bd0602 0xd8445588a3082a) (w 0x104400b8a171a6e 0x1200bc0bd0e9a 0x182a049c2e903fa 0x1bf431c8641045e)))) (q (q (q (w 0xad205ecdd10d62 0x3ee38086ed01f6 0x27cc4f2858113c1 0xd844f5429786c2) (w 0xb8413a42b39a6e 0xc245c442b585d2 0x342a17bc65517a6 0x38c4a3886509c2)) (q (w 0x974534839314e2 0x22c434a88d88603 0x107c1808d0910f2 0x23141c783930caa) (w 0xea180c25d0d12 0x214c18084a10a0e 0x215c32a841f1b16 0xe3c3f282f71676))) (q (q (w 0x39453480dd070a 0xe1417b860104ba 0x37432a841f14d2 0x215c3f2825d01ca) (w 0x17c02182428603 0xc6a021c8570fca 0x138c17e840d09e6 0x121c2418d010a0e)) (q (w 0x19540f7841f08e6 0x97406e80e50f12 0xbf425d831a8613 0x12ea18ec65503de) (w 0x1ff2196c65503de 0xbe409082a9032e 0xc6c4ec81130446 0x13bc0a9832d0d46))))) (q (q (q (q (w 0x11e42538449012e 0x1eec42b87c501c6 0x83c3c087dd0f6e 0x10c344831d05ee) (w 0xc0420f81ef0caa 0x97406e80e50fca 0x2ea204bc95514d2 0x22c443c881709a2)) (q (w 0x11f404b803b0b46 0xc2412e8d8b10a6 0x107c0f786550086 0x29a43f288570602) (w 0x3a1c18d403b92aa 0x21f443c87951162 0x10cc282840d0a8a 0xc04021803b08fe))) (q (q (w 0x107c534895510ae 0x974072865503de 0x28a459985a68077 0x25e25c84af0aae) (w 0x39603c835f0939 0x54009800f002d 0x1dbc03289e68227 0x23e047816282a7)) (q (w 0x1d9435583c30fd5 0x1c942b583bb0dfe 0x8a0b1c217088a 0x2c9453d87e9117a) (w 0x292a0cbc81f1042 0x330c63f422390ee 0x27c63786ab0dca 0xaa610b8a831696)))) (q (q (w 0x3a9217bc43d1755 0x19ac5b343018cbe 0x10f41fa4309885e 0x7bc17f8682863b) (w 0x6160d48184865b 0x28ba199c59910ed 0x1f6c45a870d1dba 0xe4c35183a11c0a)) (w 0x19242fe8217149e 0x1accd37149a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,2072663),(2,8560081975006121230376),(3,127557242003632),(4,2150148362716445149295238034014212),(6,138555176222816),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,9798992004),(12,37782658488106155097006109),(13,10920940888539839766533),(14,139104664338552),(15,59156649663194098976360092661241380869),(16,3099219652964123844614),(17,7261984144513478249273217291558953),(19,123709488275657),(21,123703179010133),(23,15369674953),(24,16980386006),(25,16979255381),(28,2109625644049759195789689912344598),(29,566271067058450181240875810956071164878889),(30,1135012671898640540),(31,10537312308),(33,125732122491488924701327367),(34,128450951049373550557331463),(35,1052281676603528315020660416529),(36,5111736737827961231782450476032105),(37,11437373172956054994975),(41,9076694405056833142919),(42,15504023687),(43,59847953106111429574983815),(50,127008626974816),(51,65289779492336695667474577),(52,9195020328),(55,9195003944),(56,1135025313731870844),(57,110510113595432),(58,9731907624),(60,13490004008),(61,16912449588),(64,47189743978921096183509524786616369169),(65,104465618534452),(66,89468960183616749412098086),(69,7563957791726800871560),(70,4990062092384909710670552162795572),(71,477897147109524877472645136517),(73,8560320669634796781608),(75,9150553448289343045704),(76,1035948325315731656),(77,1135026966690889852),(78,14362288214),(79,108202919607636518030991401),(80,1026944424730042468),(82,8301967165713405845640),(84,1035953272043544681),(86,12013690932),(89,126457260597391),(90,986392782670373014),(91,1139536056761712694),(92,262470492295739760873408970758),(93,1040454673654882400),(94,9076838524642888368262),(95,7969898751339095310469),(97,1491011),(99,7563953288127307718796),(100,7674750864302959370382),(102,7261974179330826700152283758977056),(103,1008911878036856928),(104,869298094659068061),(105,69823915677937673894011027),(106,7748326147773932134452),(109,89464347903048400192700433),(114,972891882211819560),(115,138553499222223),(116,130857723076784),(117,1116979029250982008),(118,117111881113734),(120,1130533264211607716),(122,10000310324),(124,14295408692),(125,1130498624762978356),(126,13134536697924534214661),(129,1040457422635442381),(132,130870057143776410199203876),(135,9261337509272361509036),(136,33249260523579137388331049),(137,14631420108),(138,1116980128896811128),(140,9076843046387410395302),(141,860287595594170409),(145,31133049917338539434254367),(146,1108004270018650259),(147,118761685704851),(148,8523251546600273862791),(150,968389381894627487),(151,250090184470570409514183761951),(153,32704756599066092315322349122932154342444039192642),(167,1072164276793168497290850508841),(168,36574064795469738422902806),(169,1040454667614494816),(170,139103590490308),(173,1071984268623208631),(174,986383987449782427),(177,35893517101969559064284290700137537558),(178,88517128732700),(179,15503728799),(180,108202661339699891323461673),(181,139101979811892),(185,58337644381824382372290701),(186,1135012671898615963),(190,14905446628856175190060),(191,1117016417142505488),(192,864743909845631004),(193,11437229052819035906075),(194,255041945365640245854876196893),(195,125907840344240),(196,1071980420265459854),(199,8301989706253074374761),(200,864796144030818462),(201,8322211925),(202,626472017597895752167242039349),(203,11474338740137988890665),(205,1103508367040241864),(216,299612018352387029025778114582),(218,5132068673491790788065318878486569),(220,15101141152),(221,15504023718),(222,9150598488138068787264),(223,135254360342726),(224,1040450275608510599),(225,135252883529885),(226,7084410015748688412725),(230,106115489849489),(231,75264709114047156185727048),(235,869299194304897169),(236,7121222422058572546181),(239,609136625291018444396555083872),(240,1499308),(241,1139542112397426716),(242,767554863178799545422083964932),(251,51177306242105847302383458256748167174),(252,10773348927599370608644),(253,95118829854760),(254,125905692565544),(255,125905154768936),(256,136902620020788),(257,95118829854772),(258,125906363654196),(259,125905155432500),(260,774709854475821097),(261,11363649242107862032389),(262,1026911433608568873),(264,1581108),(266,11437229051169969790983),(271,7261830578286269596025549368918039),(272,267426484357436302620157837320),(273,1121519467013898336),(274,127005338427432),(275,824256599485046807),(276,6247244621162348395399592877989894),(277,8486529217774857560160),(278,1040455772629557383),(279,819750800901324841),(280,1035927981531652137),(281,1035923583015108649),(283,1116998272918396969),(284,138552828133500),(285,4543569272801343730090897284964393),(286,127007486189744),(287,127008090284233),(291,2109551357672841624852033526038545),(292,118761685926023),(293,123709488226497),(294,12483698833),(295,4612172453921891459101),(296,11879620648),(297,12101960436988187844616),(298,15637717032),(299,1117016416471720056),(300,7084346957107567919145),(301,1433759),(302,3726625148993387438100),(303,74961702823783672702181417),(304,13134568225872583925796),(305,16778797239),(306,139103657705574),(307,106115489988767),(308,1072180899523188198442002718761),(309,1878047777884643348),(310,118761685827743),(311,864795044049289269),(312,15385052987366054633508),(313,85770229178396),(314,12483674284),(317,1139516270854783028),(319,136352394838070),(320,56494339979131811298546388029330071558),(321,11363577191111229612061),(322,31133566480215799031472148),(323,9150598489234090467448),(326,783720903834050612),(327,881516071278012447527702995017),(329,9003042556542897758381),(331,1121464482708127808),(333,127557309030589),(334,8707732500884695056524),(335,3984960646211910934569),(336,123705863176220),(337,1130534363924660398),(338,136905708183753),(339,16510574782),(340,1022614038246018404075996373033),(341,229261395533906),(343,110629920908487532063866950),(344,4464612022574645682223),(345,16710942784),(346,12483698728),(347,1130522268021588116),(350,74357350635025432948416647),(354,4464566976134219472937),(355,103915459944500),(356,255046176679795866753950859272),(357,12819202207),(360,13134536689678197006341),(363,8458074321168365905515481684746257),(367,9298230997419579539653),(368,11879702568),(369,257522661221262924919569956886),(371,69288118900976797830923147639467089926),(372,11879686184),(373,37886689664686391772209301811915726876),(376,12953460776),(377,1949875),(379,73752924578173869939130501),(383,1607818055877165076),(384,257522661627091298389806456873),(385,20771337624603474271036839723249606697),(386,4464575992129835802660),(387,127008761258182),(388,1031443075682607240),(389,9002857882567748780084),(390,130855642464429),(391,255046176679795873351960272937),(392,16644751446),(393,4464580474287509905446),(394,15975740591099454292000),(396,123709555318944),(398,1031442526463107124),(399,118211393167519),(400,128108607766600),(402,7637807818416556523665),(403,1892579),(404,16980549684),(406,255046176606008894308208680980),(407,15385052988466639962148),(408,1022571721747150195295640870967),(409,16711983305),(413,116556353404993),(414,15237402456538739040278),(415,124825391327875843876003871),(416,9298172442926835679356),(417,139103590424753),(418,73752924452052736723288116),(419,1139534415010922580),(420,1499188),(421,14647106643980540108804),(423,7282011520937694285564746496647209),(424,1499176),(426,1035932929870848134),(427,15101141149),(428,2776747706111056702023061403208033065966673961),(429,426024),(430,1126035162612236463),(431,15638011944),(435,11678351419),(436,11363757328498919055401),(437,31435797993682744155455493),(438,127558852731087),(439,127008962699471),(440,1139547059462455416),(442,13893116063),(443,130870721258093759498174490),(447,16510787822),(448,7121289987050045800602),(451,255041945254959779763485745174),(454,1711436585125765149),(458,139102516789344),(463,1076477972511776935),(464,8782545832198088765692615363829798),(465,106115557081245),(466,8486529200182671515712),(467,136904230830134),(468,1071983719337238694),(469,9150242665829321703544),(470,16443547700),(471,120411020517526),(473,846844682422641374280326504479),(475,972894631594852404),(476,16979959860),(477,1071974922304675990),(478,15101255827),(479,26297162171439285639913479),(484,7896161326732369723446),(488,26297272802364132197392413),(489,138554371768492),(490,9298172441827256959183),(491,12953575596),(493,8523368657784785150085),(496,8377402720568368475406257415856166),(497,119860794826885),(500,1139547059462267000),(503,1040455223410811063),(504,9150598488138068394000),(507,1099008066954502340),(508,8782545833105299738314094001070109),(510,139103322169537),(511,343040685466027991641699281211697637982344),(512,13909313462567795351593),(516,30528587061577169355743252),(517,886422498856947899816890613830),(518,32039670540121858879045636),(519,123709488251063),(526,15503728823),(530,7181353014),(532,886454532439467932373360123908),(533,11363757335096324431892),(534,11953940565911115702276),(537,99135754568062822179741766),(538,1878047777884643357),(539,130855844028592),(540,118761685926071),(541,11363577188362450542621),(543,1044947826982265005),(544,1035951624051941576),(545,1026937276964839556),(547,9150598488138068492316),(553,139100905914420),(554,8043753311868269723849),(555,869298093988085920),(556,886433078138690857409411080290),(557,16980041780),(558,3099179116718851145732),(560,614086269459063245078933020701),(563,118761685901447),(566,1035945575865450695),(567,963883583378350214),(568,1035941177416278150),(569,89464237222577361335427080),(570,257522057164172478927826223109),(572,14362280022),(573,118211594494135),(583,15973703895),(585,1108009217821417670),(587,1013427027972718656),(588,1540282755446136851),(589,1139547060267827320),(593,5030547674664027125569636388749432),(594,14429814943),(596,1013423178741448732),(597,9298172442926365245468),(598,15053020595190753755202),(602,8486515701484524347494),(605,11400556267444791484452),(607,1040457422366949576),(608,127008023060627),(610,65803722637912206327439342975991750722),(611,118210990489761),(612,267426484283577273679285231657),(613,70126220901799928511668391),(615,126035128835749417312296977),(620,14430150839),(623,886458763716739102561779728391),(627,118761685917903),(628,6715317451105015078933),(630,123709488210113),(632,201218077745198),(635,210469454010727376716709494813),(638,11363757346091440709661),(639,2150098843603716459575852614696964),(646,125907840344228),(647,1892571),(648,1581096),(649,886430358055186871638842195991),(651,968384431541878919),(652,9113547359708362563741),(653,119860929085644),(662,4464580486931759267869),(663,139103255052384),(664,25692699261630871540932613),(665,16980582614),(666,4464580495730000076820),(668,4021840609816753848364),(669,1108005919353659553),(672,127008090284239),(675,139102650622004),(676,9187586559574310420552),(677,2039860),(680,12617996332615961337863),(681,1753174),(684,139101174489140),(687,1062963875161890992),(692,118761685827734),(694,124825391327875845084078121),(695,14430052487),(698,118211795869897),(699,1121514519011033236),(702,12544902944751752986676),(704,139104932782281),(710,2150150845246279905318837460312095),(711,16980385985),(717,136904633532470),(718,7379400237759766896661),(719,11364063610107890933780),(720,4538385488073689047113),(721,13134545706772720951337),(722,15638241320),(724,127008694149296),(738,118211795796118),(743,15503843518),(744,8486204891529061244949),(745,138553499222172),(746,16711860310),(748,2535563669436711720926666868187157),(756,1116958684795822145),(762,71947000835518941093781409164471451652),(763,30528955996465790372356113),(767,127008694149255),(769,15436906723),(771,1112516666678870180),(772,3800484194429417726025),(773,15638257704),(774,586846752337617685906125824068),(776,14362001472),(778,1022570511271587882051303555076),(779,13208364209366677250121),(782,1062977070777794724),(785,131401304367238),(787,1071983717659230279),(788,9298118332651164639285),(793,116011966808201),(794,1697903792789823508),(795,3136315823437887479837),(797,136902620020800),(799,1071984270166769830),(813,623980115045965587423236243497),(814,932349587141869713),(815,93997819861729392307134505),(816,16980304079),(819,1531270608053706825),(823,136904567357641),(824,89766579484054497595400233),(826,16712015912),(828,14429986988),(831,8781690629361354981542),(833,107598198429891477224464425),(835,1135043453593067585),(836,14647097636781151133702),(837,16980492503),(841,1639370194458083372),(842,1639378441399271468),(849,11363649245956488470569),(850,9150611947249232846885),(852,1135037413527748780),(854,842261101920100502),(855,1117010915222388856),(861,250085953045702788528489005064),(863,1117009819066105956),(864,2109586026038976487899302790856721),(865,136904567357655),(866,9150598490336890814584),(868,2039848),(871,2109625638609076444636702149255176),(874,6267413136957765952360033013702676),(879,31133566412668951580811305),(880,139104663568484),(884,1071982619355644077),(887,337597993417555398603645537157751930953759),(889,139102516789383),(890,138003743408332),(903,139103590383803),(906,1040457422366900417),(911,3800484190580992712745),(921,137455463833775),(929,257522661737839316826474324009),(930,123709488234689),(933,76473634987712128990503090),(936,93997782959226897801060393),(940,1044962122311327951),(947,1949886),(958,1751936540138848260),(961,1787965337157812228),(963,124824616379946375282081811),(964,1823994134176776196),(965,1842008532686258180),(966,15385071003414905397316),(968,93997782959210404992327709),(969,3514653),(970,3547445),(972,1751958533056086060),(974,15503556767),(975,105015844151461),(976,7084410015749359648926),(977,3300654586388159914529773949965984495220867076),(978,255046176679795871702692831273),(980,36573843389496062548303903),(981,1769972931565568044),(986,11437373174605322559519),(990,99135754595081671299113028),(992,886464203882927368394676707396),(993,3547421),(995,3514655),(996,118210453299357),(1000,1589817401732931613),(1001,186922681139219),(1003,12819341489),(1005,93393320049403090404974596),(1008,3350823),(1011,3449129),(1012,3481897),(1014,3547433),(1016,2231322579063310801896093310566414),(1017,1783483730447679532),(1018,123709488152735),(1020,1842030525603495980),(1021,126035017979635242799349786),(1024,1139523968308584512),(1025,16710983744),(1028,954875284611965063),(1030,1540298698364862486),(1031,1139547060267761784),(1033,136347764326487),(1034,160950945671151468505186172948),(1042,3547447),(1043,125909182521477),(1044,11437445226701668032534),(1047,32038895686789422668677150),(1048,31133049917338539434254358),(1049,4464580470439084851220),(1054,3547457),(1057,1076479072627450006),(1059,117111814070405),(1062,99135754568056224505733137),(1063,136902083084342),(1064,16710631478),(1068,3449161),(1069,3481929),(1070,3514697),(1071,255046176163273525740431646761),(1072,26296534901074886576562205),(1073,544994935452770340),(1074,14610298737421724516418),(1075,1108004270018969747),(1078,1135034664748851407),(1079,139104731275453),(1082,16510361772),(1083,16711983320),(1085,16711983329),(1087,135255568162993),(1093,16980582607),(1095,103064763508823717417771046),(1096,1108004270019068065),(1101,1711498158918287420),(1102,3514721),(1105,864771401797632064),(1111,127007351972033),(1112,3481957),(1115,4612077878327770497053),(1117,1139547059529613432),(1128,127006478434344),(1130,12953534641),(1131,1860053722890649650),(1134,250089580634849888059726635013),(1139,123709488275606),(1142,1134992872366907445),(1143,1117016416941883512),(1145,15503728817),(1146,1117012568181407864),(1148,3416445),(1149,13208364209366676987945),(1150,1139537714687410376),(1154,99136381775375726545518600),(1155,9298194951023394496617),(1156,28412966863738020437475350),(1158,9298194966416557285481),(1177,1108005919353659542),(1178,1071984270032773325),(1189,1035953266741813289),(1194,67),(1202,1139536613296578748),(1213,544991085953957961),(1214,76473708716133930815651940),(1216,886396201694690895436865437737),(1246,76473265998790206305050800),(1275,9335160492370966266014),(1283,9298185943824139755625),(1291,1116972980930379896),(1307,2072807),(1320,15503646879),(1337,12618036868861838114889),(1341,3416421),(1342,118761685926086),(1343,3383639),(1345,3383607),(1346,1949907),(1348,1396149973036736534),(1349,11437373172956055117855),(1350,186922815889428),(1351,118761685926038),(1352,118761685926047),(1358,8053588008),(1362,13208364209916567396422),(1363,119305065365576),(1365,119305065463880),(1376,119303454752840),(1378,64987179143083960426365063),(1381,2548021),(1384,3416405),(1388,105557411676200),(1389,4295409704),(1395,139104597409980),(1403,1396146124410445839),(1404,1697903792319922196),(1409,139104060145843),(1411,4295393320),(1413,262470492037476332793191841836),(1417,968384434159108228),(1419,15237433991081509568534),(1426,3416373),(1436,139104932921560),(1437,2150190453584585897409895756611588),(1439,3514709),(1445,3383655),(1446,15101141151),(1449,123709555343519),(1453,136903425425460),(1455,136903425425462),(1465,16980558014),(1466,886458763938104537795170590758),(1469,1387141674270367780),(1474,3514711),(1476,89464348029142593159110694),(1478,1531270608053510173),(1480,8412616123095850721344),(1481,1540282755446382662),(1482,8781695134059420057773),(1483,130857454665901),(1484,136904768676053),(1487,16845750444),(1492,1531279404348096585),(1493,9002984003701568995476),(1497,8412616117598292582454),(1502,130857723297997),(1503,139104194724045),(1507,1013423178742210624),(1509,11437373174605322436639),(1513,89464237222577360865640456),(1514,130857454641328),(1516,1121524414547656776),(1522,11437274089915827929119),(1524,1108004270019092630),(1525,135255903658143),(1526,7084252354570109820981),(1529,2150128559605231334346751075393563),(1530,120411020517574),(1531,9076770979996205637767),(1532,423386199433068564),(1538,8560302678878136598664),(1540,3800421139085892173844),(1542,123709555335328),(1544,389300641935207681905832873525591345864708),(1545,226505100247108),(1546,9076870067985174544455),(1552,1035937873579024425),(1557,1116998269093740641),(1567,13208332683068834390054),(1574,9297978755151536250903),(1577,9298185943824139460677),(1578,1013428127148458119),(1579,972895730502197383),(1587,15101255825),(1588,16980304062),(1590,139102650900639),(1591,108202698242201285109932073),(1595,981897982156210240),(1597,869298093987987615),(1600,16980418748),(1605,37480722203628425615786028),(1607,32038895664264827462058000),(1621,13208337187768912715823),(1625,841831266974903526344485814276),(1630,139102650818719),(1631,7932964710997578661918),(1636,127558852673712),(1640,19932323944),(1641,120410953269398),(1643,1892542),(1648,16779108542),(1654,138551350992993),(1655,9298285048309339881502),(1657,5111771402567281864138860839272596),(1658,16980558031),(1660,139104597156028),(1664,14905446628855839596585),(1668,186923084324932),(1669,1139547058992291960),(1680,1108005919353659527),(1681,1117012568382709880),(1684,1135017063770292289),(1687,1135032457134612545),(1689,1135007168165584950),(1691,2040039),(1692,1108016365787996358),(1693,2941239),(1696,2109531549725444853037173026586632),(1699,118211594469526),(1703,70125667467949770584162437),(1706,1040450275608019076),(1711,136905574121688),(1713,3456759802610970310560007358970267057571020804),(1717,11437445232199360462895),(1722,1076486768202145926),(1723,123709555343553),(1729,1108009217821393055),(1730,1044961021591658672),(1733,15089819494550180372486),(1734,119311306784854),(1741,9076770979996407218326),(1745,15200585535083281694728),(1748,1531279404348022804),(1749,123709555286176),(1750,123709488177312),(1753,1387141674270367764),(1758,7932955736241568268438),(1760,9150634525732254580777),(1762,262463237744553761983627837444),(1763,1695934),(1764,609136020532996765652872659078),(1768,2048231),(1769,14430150815),(1783,9298059812248247607377),(1788,257522055762161382530610438152),(1794,136905573990601),(1797,1040450275608510671),(1802,15827774829740914409480),(1805,1108004270019068039),(1806,137454927274174),(1813,206716307021865),(1814,1008926177124515936),(1819,206716306792489),(1821,138003206561927),(1825,539799589239986660098893299854),(1826,123709488152759),(1831,28412966877252667945951263),(1832,1022632168259496368033604354070),(1842,11363649242107862130708),(1843,15101264017),(1846,1556591),(1847,11363649243207575085076),(1850,206716307038249),(1855,119687567288493311217205314),(1858,9076870067985173766183),(1863,13208337187768711503919),(1866,36573843357957120254713887),(1869,36573843430014714292641833),(1874,11437445230550093045801),(1884,2150190453584401461496005454520324),(1889,186922815889476),(1891,11363649245956354228265),(1893,11474329710398745780265),(1895,9003074083391570214949),(1897,1531279404750774345),(1902,107598235323386772274356229),(1903,108203325431501441642864647),(1910,6004316231099598000573751083728900),(1917,93091014645392451370721300),(1931,105557411676212),(1935,127007083511974),(1946,123158255108150),(1947,138551418126390),(1948,15504023750),(1953,855784546461073558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6452a801d1c09 0x152c4e783331496 0x1cbc2ab859906a6 0x76364836113ce) (w 0xd844f3830f074d 0x2934364801d1442 0x21da1acc54b1a6e 0xd8e1ac8a4b0b22)) (q (w 0x1b742fd889b0c35 0x79c40f830111f2 0xda45bd8d6302fa 0xe4c17d82170856) (w 0x13c404f43658326 0x29fc5a58d6b1726 0xdce17d88111506 0x1e241b9866906c9))) (q (q (w 0xefc1a58105119e 0x280417d85311062 0x1c2c225864f149e 0x152c2958d37149a) (w 0xd844f38363145e 0x292c364801d1442 0x76200ec3a706b2 0x13ac2b041d9810e)) (q (w 0x8ec51043598ac6 0x273c0118a4b005e 0x19340008a2f069a 0x29ec47587950fda) (w 0x39d446f8b4b11c2 0x29540328a4d0422 0x7452985570a5e 0x14bc52a80cf0a22)))) (q (q (q (w 0x62ab801d14a6 0x764f380bb1499 0x8e0a98a3714a9 0x2ee24484910acd) (w 0x14f463481550536 0x320439286611c5a 0x33c2178154819f 0x187405d86da819f)) (q (w 0x14f433c81fd0d36 0x279c17881871c5a 0x33c52a876f03be 0x193411586430e4a) (w 0x8c526864b1442 0x2ee0008a3c8047 0x13d42af40238046 0x54e3308394819f))) (q (q (w 0x323a0aac6350e61 0x13fc5c4824300b6 0xe641c4822901b2 0x1a8c0f78e650212) (w 0xbec3ca820b0fda 0x2d2c214851080b7 0xdac47588df0fda 0xd344e782fb0e62)) (q (w 0x54c5258a2f0bfa 0xfb4011801d1902 0x21ba00ec2110a5e 0x14bc00e81df8e4a) (w 0x82e4148510803b 0x240f6801b1065 0xbec10b8ea506d2 0x23ac3ca87ed104a))))) (q (q (q (q (w 0x144408081070e62 0x293c3e4822992be 0x8ae2ab8065149a 0x13f45178dd30451) (w 0x2934527822b127a 0x23ac3ca855700ca 0x23ac412820b0e62 0x8440328a4d0e62)) (q (w 0x8c05d8a551e6a 0x134c1ae401d803a 0x1d0434e8cf908a6 0x1c3c30140658652) (w 0x78c247420b86f2 0x24f433085cd1c5a 0x10d20f1ca550a5e 0x54c51781e30722))) (q (q (w 0x2954297873111c2 0x82c383415393ce 0x31a422d827b13ee 0xca40328e2d0a7a) (w 0x1c9451b81530a8e 0x295429787410cc2 0x8c00e89e70ede 0x31dc35c848e803b)) (q (w 0x1984392806508a6 0x36cc56c402383be 0x10642a7887d0f2a 0x39d20a9c5a50c3a) (w 0xa540a981e38c6a 0x278c0e289eb01c6 0x1d042da8c691ba2 0x200449883830d2e)))) (q (q (q (w 0x320401181df0cc2 0x54c12886da8417 0x38c4f581e30b4a 0x135c26989e307ee) (w 0x1a5c1058c770b8e 0x200449883830e22 0x320401181df0cc2 0x31dc2da844282a7)) (q (w 0x45c669420b89ae 0x45c547422988e2 0x8ae29f82290b06 0x1e424f423b8c4a) (w 0x15c2128c86708e2 0x45c128858308e2 0x94631287250a7e 0x9441af853513c1))) (q (q (w 0x19426989e301c6 0x191411d8c770b8e 0x24c40a989e90e4a 0x31da11dc6611002) (w 0x1ac4305848f177e 0x1984105823b13d6 0x8aa105c01702a6 0x8ae33087411ba2)) (q (w 0x8ee0f786530a59 0x278c11d85cd1261 0x8ac63b85c700ca 0x198439289e90416) (w 0x322a105c01702a6 0x217468481f30f82 0x2b44138878d1696 0x17f447088df11d2)))))) (q (q (q (q (q (w 0xa7433c422b883e 0x5ac26e8511041a 0x82c0ef81530d3a 0x24429280c882d7) (w 0x246176820d053a 0x45c1d7848d19a5 0x8a4048835f0db6 0x1564176869f0b72)) (q (w 0x546348dd10cf2 0x1ccc0ef80b102d6 0x1d0400b820b18da 0x560a986610e4a) (w 0x1cc44a585110749 0xf0c5448a8311be 0x2782048c0ff18d2 0x27a44f589e30456))) (q (q (w 0x2743b980908163 0x7ec00240918006 0xbc403986790193 0x190c4a580a9074a) (w 0x19e417880c882d7 0x27aa039c07306be 0x33e40ef89e9036a 0x24cc2b5800f0de2)) (q (w 0xf0c33087250e82 0x14a44bd40c998d2 0x15c45198a2514ae 0x160c1898471042e) (w 0x198439280c90af2 0x2c2064cc690786 0x1cc42618cf903be 0x334c2b8800f0de2)))) (q (q (q (w 0x198439284710b8a 0x3c1f18d4e8163 0x2c42c1835f1266 0xd540b580c900de) (w 0x30c330872518d2 0x7a408080088163 0x27c0a882410082 0x1b4436d86ab059a)) (q (w 0x85c46f8b4b0fda 0x1cc447588251d4a 0x54c04880b08083 0x1db4001809d002a) (w 0x24ba048c01d0ee6 0x173428889cb0476 0x11c40df40b18b8e 0x272a064c53d0e4a))) (q (q (w 0x16d449780730476 0x2c400785b90192 0x270c4e88733046a 0x198439287410122) (w 0xc04e801502a6 0x334a039c01d0ee6 0x14f423d812108e2 0xcac56d40918cc2)) (q (w 0x27a44f189310476 0x24400785cd0b8e 0x54c039834d0cc2 0x1dcc001809d002a) (w 0x19e413d4073803a 0xee4032800f0e96 0x180c03985470652 0x540a986610e4a))))) (q (q (q (q (w 0x743b98003013a 0x8ec3058bbc80e7 0x278c2e6869d1262 0x1942e386b113d2) (w 0x23cc07440918e4a 0x3c048c69d0122 0x5403986b1091e 0xc04e81530cc2)) (q (w 0x4a00ac01d0ee6 0x1984358848f0122 0x83412a86da80e7 0x13741c0829d05da) (w 0x1734581815f09a6 0x54c259869d00ca 0x1c943a0873318da 0x17446d4409183be))) (q (q (w 0x11145898aa5144a 0x2d2c19a80ff19a6 0x238446f882515a2 0x2c617d873111d6) (w 0x2a605885830151 0x7d465985e30199 0x2be45688b4b113a 0x1cc447088df11d2)) (q (w 0x2da058c1ab0bfa 0x2de4a58a571d36 0x2a611d80a9125d 0x272c51982fb0221) (w 0x16d428880b70152 0x1aac1e185590b72 0x123c63482631a42 0x1c943a080910026)))) (q (q (q (w 0x1cc00580110cc2 0xc04e8153002a 0x237a005c01d0ee6 0x27da048c8eb04d2) (w 0x1d2c63481e106fa 0x1a743ad84a50026 0x2a633087250d3e 0x32ac10d8e8f0fe1)) (q (w 0x1e0c3f98af70562 0x9ac5a587d30712 0x237c0f9882515a2 0x20cc1b588eb11c2) (w 0x38c2fe82fb0e62 0x2dc0588cbe816f 0xdc400893101c6 0x27ac1d289ed13ba))) (q (q (w 0x19840a989e900e6 0x2c633086f2806f 0xca401180a915cd 0x2c05889e3006e) (w 0x54c00a80730c06 0x1db43b98003013a 0x1ac562400b803a 0xb940578def0462)) (q (w 0x62c20281d70be2 0x20a475283c302f6 0xd3408f81d313b6 0x23ac4748825113a) (w 0x8e43e489691cea 0x562888a670a86 0x1bd4011c4db01d1 0xde17286b90e66))))))) (q (q (q (q (q (q (w 0x23cc24780230025 0xdc1d180150d62 0x1c942e980e700f6 0x2c67685430472) (w 0x33b2009c01d0eda 0x13c0d140158a22 0x4ac3a485c502c2 0x33bc1ef87c9054e)) (q (w 0x46392801112d2 0xf644ed8c4d0361 0x178466b80238786 0x5e402a8a5f0c22) (w 0x14dc2bc8bf6806f 0x13c1938640809f 0x1c8c358803708d6 0x99c1c186a2806f))) (q (q (w 0x23ac3ca804f8422 0x1c0409489db1c56 0xdc4b483df1c3a 0x1ac402a88f314be) (w 0x24403d40379476 0x1ae79b8a6d1c56 0xbc515844b0cb5 0x1844039c06b14be)) (q (w 0x28ec67687730022 0x4600a864d0eda 0x178432687a91e6d 0x386a054c6110896) (w 0x2a439285370af2 0x28ec52f802f1456 0x39d2054c03714ce 0x8441a689db0122)))) (q (q (q (w 0x4403580a8815f 0x4c00a803714ce 0x2c676876d0ee6 0x19340394011803a) (w 0x22bc287809a8027 0x101200ac8f3047a 0xe0c0e985e10046 0x13c763894912d2)) (q (w 0x84453682fb07f2 0x297c4758f370f2a 0x28ac38a86571c6e 0x4c53388f3002a) (w 0x33b43b986111476 0x4e00e876d0016 0x1ac4457848f0135 0x540578a66802b))) (q (q (w 0x28ac017857514be 0x20a200aca3b14da 0x276c5f4882501fe 0x38dc26c857911d6) (w 0x8e3928a670422 0x40c4a4805b14bd 0x23ac705800f108e 0x844398857900e2)) (q (w 0x195c29b8a6d1432 0x14dc2bc856a801f 0x123c20e89db001e 0x28ec00a80230d62) (w 0x1db43b980130e4a 0x3e00e800b19da 0xea452f82c51455 0x335c1ee822f0376))))) (q (q (q (q (w 0x8e41a682110d62 0x14c402040138a86 0x1014515887f0d9a 0xe8c042869912d2) (w 0x252404d87c903a6 0x1b8c2228b8d19a6 0x1ae435b862d0c62 0x20a407f87670d56)) (q (w 0x2b445a58a5f0786 0x24418988250fda 0x85c47588e111be 0x4c533864d1cea) (w 0x8441a689db05f6 0x8e4392819314da 0x33b43b6800f0a86 0x3e008801d0016))) (q (q (w 0x4635b84e70db1 0x4e486802f120d 0x2c676800f0a21 0x259447e400b803a) (w 0xd0c32c8697137a 0x182c1128118801f 0x209410b8b74802b 0x7646f8b4b11d6)) (q (w 0x1704011c5b10225 0x27400580378cc2 0x183436c40418006 0xb8431f85fb0da6) (w 0x182c11286b5002a 0x19fc16080aa802b 0x15fc73384670fea 0xad2027c4650312)))) (q (q (q (w 0x1ae36886d71b82 0x169434d82e90db5 0x2524476843480e3 0x170c606809a80e7) (w 0x1cc4470807303aa 0x2c2bf807b0882 0xcec020876f120e 0xe740718154810b)) (q (w 0x192c02089f30952 0x24600589e113d6 0x1872054c51507a9 0x3722057c5a503fe) (w 0x270a058c7250492 0x2bc3108205003a 0x151435583c31722 0x14a43818a850eca))) (q (q (w 0x238456880b10dfe 0x24426b84db0e62 0x11040cd80a918ee 0x104392800b0afe) (w 0x27844f5864b13c6 0x124589401d810a 0x78c47080e50e62 0x38c4768a6700e6)) (q (w 0x5a024c07b1292 0x175a039c8270ade 0x2c4c60284310a76 0x1c941af80e500f2) (w 0x7541de85230af6 0x2d2c0908458810b 0x1dbc024833a8123 0x15ec1de81d50a46)))))) (q (q (q (q (q (w 0x2c020801d1b5a 0x204404889c28093 0xe740718323050a 0x1cc4f485fd03de) (w 0x11142634091877a 0xaf400b40af98de 0x1e8418540b781ea 0x1bfc37887050eca)) (q (w 0x1c941dd8a8f0d72 0xd9c3d140c98af6 0x41c10186b903ce 0x228c54280c90202) (w 0x3154547856902c6 0x29ec16b8edd026a 0x2bc46088b90fda 0x27b42bd84771386))) (q (q (w 0x2d344a98c671222 0x24405b89e90bfa 0xef40398dad0542 0xa8404883490e4a) (w 0xe944f189f313d6 0xef403980850092 0x2c020801d1b5a 0x8e43b781bc803b)) (q (w 0x104005872f003a 0x10f41e980ce803b 0x6441f58bab0572 0xef426c8131002e) (w 0x371c0cc85370492 0x1d242b98c0d11ce 0x1c9424984fb0ec2 0x9c024c0b10336)))) (q (q (q (w 0x10400585370ae6 0x1ba40f04091803a 0x3a541fd89db059a 0x6cc5a983c312d2) (w 0x9cc28a8dc70d6e 0x16ec2df86290136 0x17ac73389250b5e 0x23ac41e800b0b16)) (q (w 0x1dbc03d809d0e62 0x2be00e80410122 0xdda05bc6eb06fd 0x87c17e814d101a) (w 0xb643f087f90766 0x37041fd88d312d2 0x21b40d982af16a6 0x26c13984e10a2a))) (q (q (w 0x16bc2dd85bf0c52 0x399c3b389250786 0x2c2c5872f0bd6 0x20f42258a6d003a) (w 0x17f453f88eb104a 0x185c3558c3f055a 0x237c5a580af14be 0x27403d89070e62)) (q (w 0x1dbc5338a2b0122 0x106470a40af8082 0x38dc031829311d2 0x1d8403886e90dfa) (w 0x3a544e1872703c2 0x100478b40c9816e 0x112c0648b071cea 0x27ac3258091013a))))) (q (q (q (q (w 0x254c1e18e671222 0x74005858b16a6 0x192c74a8ada8193 0x2c1c4f583c313c2) (w 0x254c064886d1b82 0x14546e386b716a6 0x2c2c5872f092e 0x24404e8041003a)) (q (w 0xb9a057c0af13c2 0x18a40f785a3060a 0x2c2a180410bd6 0x2d2c76f807b14f6) (w 0x27473a88e111be 0x4c53384770122 0x26c436835f14be 0xbc2dd876f0b5e))) (q (q (w 0x2c02080af003a 0xb9c34788628027 0x12a064c39d03de 0x254c1a489c3042e) (w 0x371c1e189eb169a 0xbc24b886d06be 0x20945a58edf0192 0x39d447588e111be)) (q (w 0x11dc048809d0a86 0x27ac4f483a513e6 0x21b41af85bf1262 0x740178013092e) (w 0x4e0058041015e 0x26a00ec2bb04b1 0x12e32c836f126a 0xad431c8b95173d)))) (q (q (q (w 0x1c8c358860b002a 0x12aa00ac7490dfa 0x28ec071857f0152 0x1ec51d825d0472) (w 0x314c52f8a07002a 0x8e46e886b10096 0x143c3b78a2b1476 0x5602080130016)) (q (w 0x11bc27a82bf0545 0x15479c81bb0096 0x1d9c6e8850f0cb2 0x143c1a0404b8d62) (w 0x2c009876f002a 0x15cc2a040918082 0x1b943148ec68137 0x93436b868d0c1e))) (q (q (w 0x17ac0f780db124a 0x297c6e887490d62 0x23ac3ca87ed0a2a 0x182c39888e114f6) (w 0x54048804b10da 0x104515800b0026 0x1043b7807b0ede 0x104005804b140e)) (q (w 0x1d8200ac76f0026 0x198c2d48b97021e 0x2c00a804b8a46 0x5600987230d62) (w 0x2412048c6591269 0x91442d820f182a 0x18c2a78cd110f2 0x934185891101ae)))))))) (q (q (q (q (q (q (q (w 0x6416687d70f3e 0x2f1c26d89310dae 0x147c0488b9113d2 0x27cc391850f18ee) (w 0x1ac405b876713c6 0x1bf44f088d10cae 0x546e887490e02 0x13c02080130016)) (q (w 0x1cbc358800b037a 0x125c027c0150026 0x43a057c0150016 0x1ac466480c9972e) (w 0xf407c808c819b 0x1c8c4e183eb00b6 0x1ac43b389ed13ba 0x195c39888eb0e92))) (q (q (w 0x278446885bf1262 0x3744066865913d2 0x14545a980150026 0x2c2c58041015e) (w 0x94c0c4403d809e 0xf9407680ab0aaa 0x2444031803d045a 0x2a142c58b531cce)) (q (w 0x1bf435880b70ece 0x23a442e85151ba2 0x2bc46886570e62 0x27840058013009e) (w 0x1ac4391804b002a 0x2c2009c00b0026 0x15cc249876709f6 0x144400940158a6e)))) (q (q (q (w 0x92c2208112807b 0x13b400580130083 0xac74a895a8097 0x2c2f5809d0792) (w 0x1062768040809f 0x12e009804b0015 0x1cc450e844b0801 0x27425a83c90056)) (q (w 0x17ac01e8c210096 0x1ba46e0402b8016 0x12e28a86b70db2 0x371c02dc5af0225) (w 0x2c01585bb0016 0x27628a805a811b 0x12c02dc5bb00b5 0x1cbc04683d705da))) (q (q (w 0xf401580130016 0xf628a81128057 0x351a046ccd70055 0x1c8c05e864100a2) (w 0x374437e86b1150a 0x147c35086d680a3 0x14423281130157 0xf740c782ed009e)) (q (w 0x2341e183d707be 0x1ac4005850f0026 0x13e00982110056 0x143c2e785bb0225) (w 0x2362c58d7680a3 0x13c28781130a2a 0x2ac009800b0056 0x13c02883d705da))))) (q (q (q (q (w 0x4c005802b0d62 0x272015c013069a 0x16a027c08d0b76 0x16e2b98051981a) (w 0x2362d985c30225 0xae00581b90055 0xaa04ec5871b55 0x2e009800b03ba)) (q (w 0x4e034806f002d 0x1bfc71d8d750acd 0xae39287650ece 0x2a40ea83190225) (w 0x44a037c57f0882 0xcc2055cdc7054e 0x44a057c3c31cda 0xebc08940bd8b9a))) (q (q (w 0x3a62c1831f023a 0x15ec29180850bf1 0xc940894085806e 0x44a076c1c7016a) (w 0x15ec2e185b308aa 0x1d6428f811281f3 0x143c6e886fd019a 0x123c1b68112820f)) (q (w 0x123c089410f8d62 0x34e2088c66100ca 0xad45ca41198e46 0x1c8c5f5879d0232) (w 0x466287860b0d62 0xaa2094c5dd0501 0x15ac2b486ff088a 0xb0c119412b8e4a)))) (q (q (q (w 0x14e029876b1e86 0x4ae41480ff0255 0x14a098c2c10465 0xb1c1a241518e0a) (w 0x1bfc0294153875a 0x14e3928a8f0ad2 0x1c9423d81510ad1 0x13409841518242)) (q (w 0x4c639c8864809b 0x33842d486630191 0x2e2064c5230d62 0x15408d405f80be) (w 0xbec1b440558376 0x1ce1de80728173 0x320408886b908a5 0x2241ff411b8e4a))) (q (q (w 0x143c04881128113 0x16d408940918d62 0x6420aac5c70cc2 0x33c2d283d30a22) (w 0x1d843a482b50022 0x2c400a86b70332 0x239c01381550a6e 0x16c39284930ae6)) (q (w 0x5630581068023 0x4600a84d90021 0x44a067c71705ed 0x74404541558b8e) (w 0x57e1c98bec8117 0x12120b0c5a51b09 0x9c202fc47f00be 0x40c47a416383de)))))) (q (q (q (q (q (w 0xbfc2d1410386de 0x1614361416b83de 0x63e1a889d882f7 0x1ac408788f317a9) (w 0x5860b08a5c821f 0x6662e485b70225 0x66e1c5839b0fe5 0x306060818d0be1)) (q (w 0xdc20c6c5750331 0x198468541a38cc2 0x1c140268dbc8363 0x5a026c0b3025a) (w 0x1340d040d381a6 0x33e07b80ce809b 0xf9c54886ff02a1 0x390c02640f78b06))) (q (q (w 0x1cb409089330396 0x3914059857f024e 0x18bc224840c809b 0x108420d86e309be) (w 0x206459f854f171a 0x9ac21d881f1172 0x167a093c0e305f6 0x1c5c67980d70daa)) (q (w 0x155c6c680990a6e 0x6ac0d18a71073a 0x251c5298dd312ce 0x20a407f8d9a825b) (w 0x297442f8791088a 0xe7454e8217025a 0x155c6c681a314e2 0x29944f88a29128e)))) (q (q (q (w 0x29c2096c72513b2 0x49c1c1839d1902 0xa1410b864f14ba 0x4b451c80e3153a) (w 0x28a44a38a6914ca 0x68c51c412d93b2 0x3c12e8a5c82a3 0x251c0a8854301c6)) (q (w 0x34a007c9f11452 0x36340e08103019e 0x13fa067c5370aae 0x10da03fc07f00fa) (w 0x1fc5e940d38a42 0x34c491410380c6 0x5b40a5814d0206 0x1fa450a8a6902e2))) (q (q (w 0x1a8c40c8793102e 0xf5a069c1ab073a 0x33cc3768ce1061a 0x259c08980d301ae) (w 0x23cc6e98e0b091e 0x36340678a5d0d62 0x294c4a385570a6e 0x196408740cf94e2)) (q (w 0x33c51c801914ba 0x4b454e800f14e2 0x27c4514894713b2 0x104007c9f1069a) (w 0x24452e404193e2 0x28e40208a9d0032 0x7745388c0d00b6 0x27c4007857f07fa))))) (q (q (q (q (w 0x29c2007ca29128e 0x31a2020c7710346 0x1a5c30e81fd038a 0x153c20c83ed1902) (w 0x2cfc6d48a5d0b4a 0x38c51482831032 0x251c00780411472 0x85c3278126819f)) (q (w 0x10451c8687019e 0x251c1c88a2914d2 0x2044b340cf801e 0x303473381cb1246) (w 0x2854534880f09c2 0x34e2bf89470722 0x1534166841f02c1 0x6cc28f852909ee))) (q (q (w 0x248c2eb80b10786 0x319c22080a90056 0x1e4c59f8d6b01a6 0xa0c40888191506) (w 0x251c0088a3901c6 0x15fc00782fb1452 0x4653280cf14a6 0xfb429b85bd0091)) (q (w 0x33c529857f001e 0x2a0c095404994ca 0x12451c82831022 0x294c2bf80110c9e) (w 0x3c5148947019e 0x104007401194ca 0x14143de404994a6 0x33e008818e8163)))) (q (q (q (w 0x2cc2698cd311e9 0xfea059c0c50196 0xb6c28580630182 0x50c0a280b28183) (w 0x188438184388167 0x198404c811309ae 0x30449180b30d2e 0x7841488299052a)) (q (w 0x32f43708c8112ce 0x276409081b70cc2 0xcb452e87d10022 0x9ac3d3883714ca) (w 0xe445298a29019e 0x12451c80e3001e 0x3c5298687128e 0x2ce358868a8093))) (q (q (w 0x294c00786870092 0x12400a80ce8093 0x48447380488183 0xa441378258818b) (w 0x399c36b86ff0ebe 0x203c42185150ad6 0x15fc1f686e10d2e 0x297439681210092)) (q (w 0x3c1c880e3065a 0x31451c80c1128e 0x2994514801113b2 0x135c76782468197) (w 0x175c1e18967034e 0x1a6c015804d1246 0x78463386f10e06 0xcb452e80cb151e))))))) (q (q (q (q (q (q (w 0x24cc0628a3901c6 0x193c4ec81210e5a 0xe445148a650022 0x304024857f128e) (w 0x37e44ec4011801e 0x103c03182db14ba 0x2a1449186430cb2 0x443588c67020e)) (q (w 0x3c1c880490182 0x2602007c9471452 0x85417383cf1172 0xe7434786911d4a) (w 0x29c414f87910c92 0x374c0d18a5d12ce 0x11dc4a38543005e 0x2592008c2fb001e))) (q (q (w 0xa4104404983be 0x23d421f850d0612 0xf0c07f8dc7075e 0x20445418ea51052) (w 0x19ac0248a7109fa 0x28e4071828514ba 0x2a741a689d90022 0x3c2c1894713e2)) (q (w 0x1f416e401194ca 0x1eac3f988070f06 0x52c10e83fb04fa 0xe440c183cb029a) (w 0x285a014c2fb1ad6 0x3a4092851d1a9e 0xd7c392858318ae 0xa40b8404980f2)))) (q (q (q (w 0x2a0c3c9883702da 0xa0c4088819164a 0x28540208a3901c6 0x251c0db839114d2) (w 0x3c0248967031e 0xa6529801114ca 0x3a409286330611 0x2a0c5f289671522)) (q (w 0xa0c142881114ba 0x85c0208a3901c6 0x1c940078583128e 0x1dc14a82588093) (w 0xc242868c81030e 0x1e641678b88809b 0x5340a588c31676 0x5b40b8828b0d2a))) (q (q (w 0x1fa4458879304c2 0x5ac40b8819084e 0x29740f786491df6 0x1d0434e835d009a) (w 0xfb45348a150e9a 0x1a1c07184c30722 0x348c47a80411472 0x3dc04b83af12ce)) (q (w 0xa402489d90242 0x299400881b70e4a 0x3c2c18477128e 0x348c265401194a6) (w 0xc1c78f8bf50e06 0x44331845f0053 0x14a008c00f0b06 0x48423d83c30e0a))))) (q (q (q (q (w 0xa140f789d9102a 0x29741c981a505b6 0x29c46d6892313e2 0x319c042874500e6) (w 0x148c2c18a65006e 0x440138a3901c6 0x285a013c947001e 0x9c26085ff07b6)) (q (w 0x3c2c180110a46 0x21d41d88088801f 0x6c439281d305ea 0x460a2813f0af2) (w 0x106c22784490251 0x227442684850be2 0x20844118ad110b6 0x142c031864f103e))) (q (q (w 0x7b40044027835e 0x1fb43ca82430172 0x62c08085f11142 0x9c7528829042a) (w 0x193c031850b035e 0x248a013c2fb042e 0x15e451c80270022 0x259c5348a150aae)) (q (w 0x29c41a689d90f92 0x21d2020c00f0362 0x45c3578049811e 0x74c07985370ad6) (w 0x19a026c7c90e4a 0x23d2029c56b0a7e 0x3ac09e808b08ce 0x1abc0ec887480cf)))) (q (q (q (w 0x248c17a806700a6 0x2640268a39004e 0x27640d88a710082 0x1c943e48967069a) (w 0x28542ab89f1153a 0x28a4532800f14d2 0x3c0d88686804f 0x1362e586868083)) (q (w 0x9e5298041004d 0x4f4142830914b9 0x160c1a689d901ae 0x285c29f856a80a7) (w 0x2fc47a80530a2e 0x11dc5328097075e 0x1c940e98583153a 0x3c0c68a3913e2))) (q (q (w 0x3ac0244027804e 0x9c08b811f0d5e 0x27c40e987250f92 0x1045294027801e) (w 0x15fc1434027804e 0x9e007802703aa 0x294c54e80b30d0d 0x1f240074041804e)) (q (w 0x19540b1803a8093 0x294c51480410aae 0x172c51c897d0077 0x1244f88027001e) (w 0x294c02489f10d0e 0x14e0d8800e8093 0x382c2e4848f11e9 0x9c29b85790d62)))))) (q (q (q (q (q (w 0x1abc0a34067801e 0x115c5e981d900b2 0x248c1c185d90022 0x12ec5bd87e501ae) (w 0x7bc0b1825d0bee 0x43c321865914ba 0x19c51c827f11e6 0x3c0e9802714d2)) (q (w 0x1244f8805314e2 0x465148a530082 0x44529804d001d 0x1dc447e8a708083) (w 0x10451c803b14ba 0x460088a53004e 0x560088015004d 0x62433f82c1045d))) (q (q (w 0xfbc359846508ce 0x442bf801504ae 0xa2007c027001e 0x3c331845f0b06) (w 0xd4c4e8400f804e 0x5621184748023 0x1f6a013c66102a9 0x1dc45334015802a)) (q (w 0x1c84448805a8053 0x1b7a01dc5370b0a 0x15dc53e8419088a 0x27ac29b858501e6) (w 0xd844e189e91a6e 0x5418d404186a6 0x104679815f01ae 0x27cc0f785fd05f6)))) (q (q (q (w 0x27844f589e91386 0x34dc2c2809906c2 0x561a9870d0a6e 0x25a452f819717c9) (w 0x34cc020c771042e 0x19d400a80498052 0xd4c5cc80270c86 0x161404c88771ba6)) (q (w 0x213a00ac5eb1a6e 0x58c45a88b9029e 0x278c4f486470d06 0x34dc4f089eb13da) (w 0x198405e404d86c2 0x295c12e85d10052 0x34dc04c8a251466 0x1b2443b8015009a))) (q (q (w 0x49c49f40298b0a 0x14e5118a591462 0x1aac029834f11f5 0x173467c8383032a) (w 0x2ce408984d30c86 0x1c8438486610e82 0x85c69b809910ee 0x11141e1830080a7)) (q (w 0x1924020826d0056 0x34dc0298d2f0bfa 0x21dc00a804d06c2 0x10601485850d92) (w 0x130c089866101cd 0x362c0588d09095a 0x22cc0218857167e 0x193c34181ef02c6))))) (q (q (q (q (w 0x27244e8825d1766 0x17ac69b809912aa 0xa42c286c910ee 0x1045af8557084a) (w 0x3b2c7524015802a 0x279c4e783cb0726 0x257c0068a4d0446 0xd846e980270076)) (q (w 0x16143648d370132 0x4ac456402786a6 0x270c32786830ea2 0x27844f589e313d2) (w 0x3400c89408053 0x28cc52b803700de 0x21dc0138a25149a 0xee2c286c91a6e))) (q (q (w 0x173412e80e31279 0x44c5108223145e 0x9c04c8661006e 0x10669b85850d92) (w 0x6cc16d83c309ed 0x1bc48e802b127e 0x28c4525801118ce 0x1b241a980270052)) (q (w 0x34dc2c2836110ee 0x3f450e40438082 0x205c3ed88b106d6 0x19242fe82fb0d46) (w 0x64037892e809b 0x1345af89cf1392 0x10400683930086 0x5401380290076)))) (q (q (q (w 0x34dc43b86c906a6 0x2200ac3610b0a 0xdac348882901ba 0xa1417d82150e86) (w 0x19242fe829f0ea2 0x27a44f189c312a6 0x34dc14b89eb13da 0x36b409a8a8e8013)) (q (w 0x85c3a88be4804f 0x28bc4af89cf0053 0x1240138a4d0446 0xd4c3788a910012) (w 0x381443b86c91732 0x5423b85810ce6 0x3c69b858506c2 0x204c52340098aae))) (q (q (w 0x16fc4a3400f8012 0x9e1ba8198802b 0x66201dc5c30945 0x170c0554041800e) (w 0xb8a021c72707ce 0x2992024c2fb042e 0x276417d883102ce 0x245238a29069a)) (q (w 0x83c1e18626809b 0x29fc58b8a8b0aca 0x297476388111506 0x20c453287150d62) (w 0x28a40048a4705f6 0x276402689670bc2 0x1360048a47069a 0x112c327804904fd))))))))) (q (q (q (q (q (q (q (q (w 0x1260048a471452 0x181a029c6bf1471 0x14ac2a282a70832 0x19ac2868a3911ea) (w 0x2dec52e81e7005e 0x207c5928ad10d46 0x291c1a689d91052 0x16e1ef83750012)) (q (w 0x17844b3816714ca 0x19e0268009148e 0x2424351852b00a5 0x291c19f82171022) (w 0x132029c2fb0012 0x16e0b38a6500b6 0x33841e180550ddd 0x22bc00388f50e8e))) (q (q (w 0x14c532832111e6 0x291c1a689d905f6 0x16c4b384770012 0x27c454e804d00ce) (w 0x193c2b68da2800f 0x13628580630896 0x1e2c0b784cd0959 0x11fc02f801b0042)) (q (w 0x1f0c42e859f16f6 0x230445f87ed0f2a 0x1aac3278217013e 0x67c3b38a650292) (w 0x59c2ae85ed0bde 0x29a450a85db0bbe 0x724086810501fe 0x2764085896707be)))) (q (q (q (w 0x860048a47069a 0x1a4c05881310ead 0x16b40cf4053885a 0x150c02984c311ea) (w 0x31a029ca69142a 0x251c1d180ed02e6 0x230c0298a3901c6 0x6c3be87831082)) (q (w 0x248c2cf80b9039a 0x23dc3f1881110aa 0x85c2b6804d10be 0x59c532844b0c9e) (w 0x28a41ba83df0042 0x41454e80ff142a 0x42c4b381c9021a 0x291c003834d13b2))) (q (q (w 0x6e00789f10012 0x2d2c46b855b18dd 0x17f432488110e9e 0x8617d86a3053e) (w 0xb40ac80ef02ed 0x10fc46a84030412 0x2d447a81870a1a 0x19ac51c88b7128e)) (q (w 0x29940108a5d005e 0x6c0b3837507be 0x42c4b381c9001e 0x291c1a689d905f6) (w 0x1c07f89f10012 0x14640e14007953a 0x259c00dc3df01a2 0x13453240218bc2))))) (q (q (q (q (w 0x31ec0e688f31246 0x1584168845c805b 0x2e1473784990aa2 0x207c4118b2514f6) (w 0x29741e183351c9e 0x29944798715080a 0xb44b3810b0092 0xd344ec82fb0042)) (q (w 0xe744a381d30a22 0x245238a29001e 0xb6003838313e2 0x1265fc85d91211) (w 0x14e4c08d3b1051 0x299419088f30081 0x9c4b3810b00a6 0x11dc523802f14ba))) (q (q (w 0x241a689d90a22 0x6e00d89f0804f 0x6c4b3810b0091 0xbec0138a390a56) (w 0x1444010834d13b2 0xe741c5839b128e 0x1c1c1802d001e 0x245238a6913e2)) (q (w 0x3e03683aa800f 0x67c47a80a302b9 0x6e0e3865d0342 0x2452385e9000d) (w 0x16ec2d786c4800f 0x294c010c58b16a6 0x83c0224027800e 0x14226809500ba)))) (q (q (q (w 0xb630285a503ee 0x2c2c5f9873b0ff5 0x179c0168a5d099e 0x248c60882d30bca) (w 0x29a450a814703b6 0xf2c17d800714a6 0x1f1c16688210216 0x37c06c80d71046)) (q (w 0x2dec13c81e70856 0x29c43da881f164a 0x2a7443083910006 0xb60048a4713b2) (w 0x504020cc0d11dd 0x1160038a530b16 0x11401681350081 0x162c514802712ce))) (q (q (w 0x294c00a800714a6 0x202430e4027800e 0x24c0fe869b046a 0x168446b402d8b4a) (w 0x1adc03588730d1a 0x191c12b85f31752 0x9d40168a5d0bfa 0x29940b2852b0d5a)) (q (w 0x259c2e1825b0232 0x294c1c98a690b1a 0x28a445b8947000e 0x64c4ec82fb153a) (w 0x2452380271472 0x107c110402d8272 0x1b6452e868d0c86 0x9d4311807100d6)))))) (q (q (q (q (q (w 0x1ab40ce85f3056a 0x1a403a813702ae 0x59401680590026 0x96c17d88b7128e) (w 0x259c08c8a650896 0x64c1c98a690b1a 0x9c51c89d9153a 0x24523800714a6)) (q (w 0x2a412b40139452 0x64c45b89470026 0x291c0138a391176 0xbec004800714a6) (w 0x294c5a6801393b2 0x13ec1cf4027800e 0xb340f382df000a 0xe444308b7b0006))) (q (q (w 0x543da881f164a 0x148c24f80e5005e 0x4c2ca835f00f2 0x9c4b3800714a6) (w 0x2452389d9153a 0x251c0ea8daa800b 0xf2c0028a3907a2 0x4c2ca802712ce)) (q (w 0x2452389d9153a 0x161a8800714a6 0x2182009c44b0d9d 0x140048a4704be) (w 0x27c401089670b16 0x540038a53009e 0x564ec800714a6 0x190c32c84c914b9)))) (q (q (q (w 0x1acc36b86d90d1a 0x24523852b000a 0xf7c1ba803a804f 0xd641478864805b) (w 0x21f444388b51da6 0x97406e86890bea 0x1c5452e81ef0caa 0x29a450a883114ca)) (q (w 0x28a41df85310326 0x28e429589d905f6 0x140048a47002a 0x42c01689668077) (w 0x251c0ea803b01fe 0x64c4ec82fb116e 0x2452380151472 0x4a00ac00714a6))) (q (q (w 0x9c02540138c9e 0x1400a8236804f 0x89a016c34d002b 0x302417c8967041e) (w 0xee45b81850d82 0x3ae429c8bf30ff5 0x120412285090426 0x23e442c87e70eae)) (q (w 0x20e40f781ed0832 0x1cdc6e08293106e 0x12c1fd82470dfa 0x1d8405b8b9704ee) (w 0x371c35b81e10786 0x23bc4b384e10a2a 0x1c9c5348a150042 0x291c2258391002a))))) (q (q (q (q (w 0xb6c51480630c9e 0xb44f881b3000a 0x299424d8a71128e 0x106004800714a6) (w 0x10451c80e30075 0x291c16d849b14e2 0x540038a530012 0x193c01689f1128e)) (q (w 0xee514800514ca 0x399a020c3e91175 0xf9c20540458b16 0x1b944b388b901fe) (w 0x22dc0c2826b1812 0x248c0228a3901c6 0x2994225864f0076 0x1c5298005148e))) (q (q (w 0xb44f883911452 0x540208a71128e 0x1a94123403b8012 0xf0c06686430cb2) (w 0x1428a8dc71ba2 0x259c0d483911452 0x294c00a803b14a2 0x251c01689f1000e)) (q (w 0x644778a38805b 0x14016809114ba 0x251c514800714a6 0x2400a804114e2) (w 0x1964368402d8076 0x641278a5d0d1a 0x149c0228a390a56 0xec358802d1246)))) (q (q (q (w 0x291c4a3804114e2 0x1c52980050012 0x19c200cc0151452 0xb632a8473083e) (w 0x79c34d82ab01e1 0xfec1238a5d106e 0x18c16d81ad005a 0x126c5388393000a)) (q (w 0x10c4b3834d13e2 0x28a42df8a390a56 0x371c1e18009148e 0x2e5c32187270ec2) (w 0x145400a81e10d6e 0x1c529801904ae 0x248c1778026805b 0x28e428a81e1005a))) (q (q (w 0x5400c85bf04ae 0x140038a531452 0xcdc03f8170802b 0xf3c54187870f26) (w 0x13f41e888111032 0xe7451c852b01c6 0x7742c78a71013a 0xbec085886113e2)) (q (w 0x291c5348a1513b2 0x1c52980050012 0x21f200cc1a7002a 0x16ac2a68765062a) (w 0x175c29580e30832 0x19ac1848a39180a 0xe440048a47005e 0x294c00a8595128e))))))) (q (q (q (q (q (q (w 0x10641974027800e 0xfec15b8a65106e 0xf0c3b086430cc6 0x23bc6e386b710da) (w 0x1924552402d94ba 0x20453286ab08a2 0x2d2c3c980c90ece 0x204440c83c3079a)) (q (w 0x28e40718efb102a 0x9c52e81ef005a 0x291c5348a150276 0x1043938391034e) (w 0x7744f882db0032 0x251c5a68967000a 0x294c00a85950012 0x540dc8141000e))) (q (q (w 0x16540bf800714a6 0xd5c0038a53002a 0x160038a53002a 0x278a003c36113d1) (w 0xbec091401586c2 0x641b089528033 0x164c3378a30804f 0x241328a66805b)) (q (w 0x276a01dc0051a6e 0xf0c5b940418a66 0x1262c480508087 0x289201dc7710075) (w 0x19a40e7404b854a 0x56a027c549005e 0x28ca029cdc70d6e 0x8e2025cd370096)))) (q (q (q (w 0x1b2400240598ee2 0x2304084882e80b7 0xa7c0b487a50512 0xbec00c81ef10be) (w 0xd4c43b89c3000e 0x193c22583610b22 0x11e400a88030566 0x17602d80050012)) (q (w 0x222c089403b8076 0x21dc69785c70b6a 0x17e002805d0b22 0x17c18787710081) (w 0x14004847906a6 0xee01d805b00ba 0x17401d853300b1 0x6d201dc009000a))) (q (q (w 0x34a44e487410086 0x12c4f08a2306a6 0x1c3438e88771c0a 0xec553800506c2) (w 0x1fa400f404180b6 0xe8440b87db116a 0x7bc324839316f6 0x21dc59c8a310472)) (q (w 0x28d45ec8b5f042e 0x16c02089e31466 0x34dc01d8361154e 0x7e0048479000a) (w 0x9c01dc1cb0091 0x1400484790566 0x10e56587b48083 0x34dc52b812f12c5))))) (q (q (q (q (w 0x1260048479000a 0x12400c830f12c1 0x10400683930076 0x2ec23c80050062) (w 0x8a018c05b0012 0x3712011c5c719ea 0x86406c80df05ae 0x1aec3f283cd078e)) (q (w 0xb6c06d82470592 0x76c175890f00c6 0xe4c4aa81a503aa 0x2423c844b13aa) (w 0x274c4e885fd03de 0x254402880051a6e 0x8c00683530076 0x190c0188361109e))) (q (q (w 0x16c38e88771abe 0x7c05d85890e1a 0x2562018c0050012 0xe4c01d8b7b0086) (w 0x19d44f0800d03de 0x357c7028023009e 0x162438684790e3a 0xd84004801f0176)) (q (w 0x2722011c0050062 0xc401183531c0a 0x7c05d870d0b12 0x28c2011c0050012) (w 0x2d7c00a830f10ee 0x2423c8d371466 0xc600286c90b2e 0x2d34351804312b5)))) (q (q (q (w 0xe4c0188a1d005a 0x2d7c3648347001a 0x7c05d8023002a 0x360048479000a) (w 0x177c5a5885b0265 0x182443988790bb6 0x1c22586471752 0x5629589550566)) (q (w 0x1a6448882cb01d9 0x39fc30e804d0d36 0x3b0c33381e70832 0x200c5928ad116f6) (w 0x64c45b8931004e 0x3fc00a866906c2 0x1415988310696 0x16c17d852b0a62))) (q (q (w 0x25540048479001a 0x220421984c4802b 0x7e225852b10ae 0x39fc084888714e5) (w 0x2a34333819b062e 0xd2c00f8ad1002a 0x200c159864f1062 0x14c40c98955000a)) (q (w 0xbec00484790a56 0x64c3b8800d00b6 0x56006800908f2 0x1dc400a88510009) (w 0x2423c800d0326 0x24c40548bc6802b 0xbec45b83610b2e 0x340c980330a86)))))) (q (q (q (q (q (w 0x2400a80bb08f2 0x7e0028851000a 0x1469b887714ad 0x2ec43d80048047) (w 0x282013c009002a 0x25841758b530b66 0x8c2258019004e 0x64c31b832b0726)) (q (w 0x7c2cb84790a56 0x2ec002800d00b6 0x23200cc009002a 0x17440e58023981a) (w 0x181412e830f0092 0x1469b85970032 0xe4c00a80bb00b6 0x11e40068193003e))) (q (q (w 0x34dc2cd40198012 0x8a00fc0050032 0x21dc008402383aa 0x2ec00285970032) (w 0x7c38f8009002a 0x2423c800d00b6 0x563b880ba8023 0x4431d8333000d)) (q (w 0xccc4e84007800a 0x1a00cc3531392 0x11e40c980010ee2 0x213a003c00d0012) (w 0x200c159805b0606 0x141b0800d0326 0x1dc4003800908f2 0x11e400681930002)))) (q (q (q (w 0x22dc0c040018012 0x64c1a989c305f6 0xd840048479001a 0x400285eb0022) (w 0xd4c02489d2800f 0x4469b8a25169a 0x64c00383930d92 0x21dc0048479001a)) (q (w 0x7e00280010b2e 0x1022013c5970045 0x1b240088a230b3a 0x340c980070726) (w 0x165c43b800908f2 0xb60028001004e 0x18dc4938029127d 0x6427484088053))) (q (q (w 0xb45a683530052 0xe4c43b801f004e 0x42cb86c9000e 0x340c9852b0022) (w 0x2c0048479000a 0x1628f803c8003 0x14542e7805300a9 0x3742003c4bf0cb2)) (q (w 0x260488515019a 0x362c581cb00a1 0x46a008c0010a95 0x403d80198002) (w 0x1ec0018552803f 0x27c200fc001003e 0x41ad40278016 0xcf474283388053))))) (q (q (q (q (w 0xc743578a8e805b 0x423c8d8d0a6e 0x562ab80148063 0xb6c10b864f1a81) (w 0x694532839700c6 0x303400389471246 0x16ec47a85bf1cce 0xf2c00a858b0b5e)) (q (w 0x27c40178a29003e 0x1e00085570422 0x4e03182db0025 0x30aa00aca8307c1) (w 0x2ec00f80010422 0x1c4b380210aae 0x1e014800b0062 0x2c003834913b1))) (q (q (w 0x1b9c01c40078002 0x112c10b88310dca 0xbe5418e508043 0x18412180250905) (w 0x1a012c8550fc6 0x1ea003c0010a96 0x42a980190ee2 0x2c10889f08033)) (q (w 0x17a400080190063 0x6600080310016 0x2d6a018c00116b5 0x62019c001000e) (w 0x64c2ea40198022 0xee0058a388073 0xc2a019c0070066 0x407a403d8002)))) (q (q (q (w 0x10e00080ac8083 0xeb2024c0010651 0x40fc404b8002 0x13e0008206809b) (w 0x15f2029c001076d 0x42a340558002 0x16e00080d480b3 0x3bb202ec0010691)) (q (w 0x413d405f8002 0x19e000808280c3 0x802034c0010519 0x403d406b8002) (w 0xfe000803e80db 0x192038c0010421 0x407d40658002 0x1de000811080eb))) (q (q (w 0x294a000c00102a5 0x5ec52940798016 0x1ee00c80bb0016 0x6cc03183971a81) (w 0x248c4a383c305b6 0x193c633806f0056 0x1cc00589f11452 0x189400380110afe)) (q (w 0xae03882170e9a 0xe5c0d4825f07f5 0x2a0c41a8357088e 0x2d344b383cb1796) (w 0x1be00385950022 0x1ce0ea8011050d 0x95c00086b705e5 0x42c4b3825b00d2)))))))) (q (q (q (w 0x165c555864f0042 0xfc2000c03f00e6 0x2d4c73385030026 0x193c010810b12ce) (w 0x4e00380111452 0x137404382cb0035 0x15c00b804f006a 0x3e00780a508da)) (q (w 0xe3200ac2170029 0x231c16a8d010d26 0x5d4165819e8037 0x79c026803d04ee) (w 0x3c021801b0482 0x1f8c02f80631246 0x1e243ec801511ee 0x15407084190836))) (q (w 0x18144478a8d0a8a 0x85c3a686250096 0x112c534852b00e2 0x72c082810d01fe) (w 0x193c010810b12ce 0x1f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,4645228919708677050583054566219817),(1,2072663),(2,15101280465),(3,1876181),(4,127558852845793),(5,121),(6,15101239455),(7,835852563117671562232529551582180167723114699285676160270326730924061),(8,249),(9,311736037018491456467670177539076934524969),(11,9798992004),(12,1876065),(14,7084346956006177234985),(15,1876092),(16,31435871731112846156963862),(17,15101264029),(18,124523196671875395038265349),(19,16644571200),(20,40),(21,69219305176113335824212009),(22,68627683438511852894578252223651176470),(23,124825649627337668176429078),(24,16711843924),(25,1876052),(27,16980386007),(28,136903559970901),(29,16644735060),(30,1098981675118133396),(31,1286293),(32,1220741),(34,15101239441),(35,1052281676603528315020660416529),(36,2072821),(37,2007269),(40,123709555384480),(41,118761551708356),(42,1531360222748016722),(44,16980304031),(45,945840594210685075),(46,183),(48,139101107282078),(50,16980558029),(51,12752150700),(52,95669055643805),(53,16711745608),(54,2064508),(55,311736036977894428151986226960048691945510),(56,193),(58,138000320405637),(59,139104731644119),(60,16644833376),(61,1876192),(77,1040455223410860239),(84,1135030815652741327),(87,124825428261896388948254775),(91,2007278),(97,1491011),(124,123709488177309),(137,14631420108),(138,1116980128896811128),(190,14905446628856175190060),(196,1071980420265459854),(200,864796144030818462),(209,1139547059596730488),(222,9150598488138068787264),(242,767554863178799545422083964932),(280,1035927981531652137),(284,138552828133500),(287,127008090284233),(291,2109551357672841624852033526038545),(294,12483698833),(299,1117016416471720056),(301,1433759),(314,12483674284),(392,16644751446),(427,15101141149),(451,255041945254959779763485745174),(504,9150598488138068394000),(547,9150598488138068492316),(560,614086269459063245078933020701),(572,14362280022),(647,1892571),(649,886430358055186871638842195991),(653,119860929085644),(756,1116958684795822145),(769,15436906723),(778,1022570511271587882051303555076),(815,93997819861729392307134505),(816,16980304079),(852,1135037413527748780),(855,1117010915222388856),(911,3800484190580992712745),(933,76473634987712128990503090),(947,1949886),(964,1823994134176776196),(1011,3449129),(1054,3547457),(1078,1135034664748851407),(1117,1139547059529613432),(1134,250089580634849888059726635013),(1177,1108005919353659542),(1345,3383607),(1346,1949907),(1365,119305065463880),(1376,119303454752840),(1439,3514709),(1445,3383655),(1446,15101141151),(1449,123709555343519),(1545,226505100247108),(1587,15101255825),(1664,14905446628855839596585),(1691,2040039),(1706,1040450275608019076),(1729,1108009217821393055),(1750,123709488177312),(1760,9150634525732254580777),(1763,1695934),(1768,2048231),(1843,15101264017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753348 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x19c0f3837b0079 0x340413b824104ea 0x9402a878902fa 0x2bc0cf87e310e6) (w 0x8c400783c3078a 0x4144b381cb04b6 0x8407f810d0216 0x29a4223864f0896)) (q (w 0x400985971556 0x189400c804b00de 0x2c23c852b042e 0x1ec01580070186) (w 0x6019801f0052 0xac00080110379 0x7c003807100f6 0x34dc03c40018052))) (q (q (w 0x1e0008019149a 0x1acc05384690311 0x299432c8008801f 0x2c00380110002) (w 0x1e12d80688003 0x4005801113b1 0x260358a288003 0x4e5a58513005d)) (q (w 0x5611c80391175 0xce2000c05d0001 0x159c07f84450cbe 0x27c200cc2170ad6) (w 0x6e00580710022 0x11e200fc6af1aa9 0x1b4001800b0346 0x44c030874a8007)))) (q (q (q (w 0x1c94024866100ca 0x1dc403c402180b2 0xe0088002804b 0x9a015c0310075) (w 0x1c40158003004a 0x7428040038022 0x14c354848b0dae 0x1adc4368a850322)) (q (w 0x1c40228b4d1b8e 0x16bc2dd81130a46 0x1742de80010052 0x17ac560800b0012) (w 0x3702004c02b0006 0x44c04d886d0022 0x11e401b85bb0b5e 0x7600080290016))) (q (q (w 0x20d40f581f10c29 0x251c1cb83fb048e 0x195416d810b0796 0x248c4b381a503aa) (w 0x29a452e89d914e2 0x11400685bd00a2 0x4014858b0022 0x11dc015801d0016)) (q (w 0x6c02e80030012 0x26541802c8007 0x180a006c5430005 0x1b401080770d62) (w 0x27c452387250ee2 0x17a4000800b14a6 0x6e0058a5313e2 0x29c200ec57f0045))))) (q (q (q (q (w 0x6a010c00b006e 0x1aac009402381f2 0xfec00c8835150a 0x248c4b382db0796) (w 0x6943928c67169a 0x29742fe86491b5a 0x15ec11f8a65042e 0xe5c00080290016)) (q (w 0x27c402e802113b2 0x2c01189470036 0x6441e0803c8027 0x2dc38087490082) (w 0x1ac46e8801f0ece 0x1f9c122821714ca 0xfec123883903ce 0x297432a81790796))) (q (q (w 0x18c2bf89d90e9a 0x6cc16d80131452 0x251c1cb8c671246 0x8400589f1003a) (w 0x4e00080290036 0x2d4c499851f0a35 0x4c4b3811d1b06 0x1c94005857f0152)) (q (w 0x3400d80210e9a 0x7ac023401380ba 0x20ec54181e50d22 0xb6c46e83fb106a) (w 0x660018029072e 0x6a400c8e6707e1 0x259c22383cb0216 0x29a45558b4d06ae)))) (q (q (q (w 0x14ac00a85eb14ba 0x2c51489d90622 0x660008003001a 0x374437e80091825) (w 0xe1c53287230d62 0x107c29583cb0216 0xa4001800b14ba 0x55c02d40098002)) (q (w 0x3c03a8017022a 0x1adc5328a851ba2 0x259c00382570e3e 0xfc0058a5d0012) (w 0x1e00080290006 0xb34126846107f5 0xf0c3ab868d0dae 0x143b387370e92))) (q (q (w 0x1ac46e8883d11fe 0x299443e8b3f0a1e 0x541cb871f0a8a 0x2c52e841f0a56) (w 0xa4001800d0622 0x1c22340018002 0x27c44ec80190002 0x2c00983110036)) (w 0x1c4008805d001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h12 h28 h44 h58 h59 h64 h76 h81 h92 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3539,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z4085,Z925,Z925⟩,(R u92 Z1638 92),(R u121 Z2516 121)⟩,⟨⟨Z262,Z3718,Z262,Z262⟩,(R u21 Z1081 21),Z1841,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z524,Z3881,Z524,Z524⟩,(R u57 Z1248 57),(R Z2009 u111 111),(R u121 Z2941 121)⟩,⟨⟨Z735,Z4003,Z735,Z735⟩,Z1496,Z2257,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z959,Z4105,Z959,Z959⟩,Z1727,Z2592⟩,⟨⟨Z331,Z3764,Z331,Z331⟩,(R u21 Z1130 21),(R u37 Z1873 37),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z548 76),Z3913,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1313 u58 58),(R u120 Z2053 120),(R u121 Z3028 121)⟩,⟨⟨(R Z775 u111 111),Z4029,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1527,(R u37 Z2290 37),Z3384⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1011 u28 28),Z4126,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1761,Z2646⟩,⟨⟨Z378,Z3792,Z378,Z378⟩,(R u85 Z1167 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2852 127)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z3954,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u92 Z1376 92),(R u121 Z2109 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z805,Z4048,Z805,Z805⟩,Z1550,(R u110 Z2369 110),Z3456⟩⟩,⟨⟨⟨Z157,Z3661,Z157,Z157⟩,⟨(R u21 Z1049 21),Z4148,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1800,(R u120 Z2678 120)⟩,⟨⟨Z477,Z3859,Z477,Z477⟩,(R u120 Z1215 120),Z1958,(R u57 Z2925 57)⟩,⟨⟨(R Z669 u69 69),Z3973,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 (R u76 Z1439 76) 92),(R (R Z2193 u44 44) u59 59),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4067,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u127 Z1592 127),Z2389,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3547,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z930 u81 81),Z4089,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u37 (R u1 Z1666 1) 37),Z2551⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,(R u21 Z1085 21),Z1845,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z530,Z3898,Z530,Z530⟩,(R u121 Z1268 121),Z2024,(R u121 Z2973 121)⟩,⟨⟨Z742,Z4017,Z742,Z742⟩,Z1506,Z2261,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z4111,Z980,Z980⟩,Z1734,Z2610⟩,⟨⟨Z346,Z3773,Z346,Z346⟩,(R u21 Z1140 21),(R u37 Z1880 37),Z2804⟩,⟨⟨Z555,Z3941,Z555,Z555⟩,Z1339,Z2064,(R u121 Z3039 121)⟩,⟨⟨Z780,Z4035,Z780,Z780⟩,Z1533,(R u110 (R u101 Z2307 101) 110),Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,Z4131,Z1016,Z1016⟩,Z1771,Z2651⟩,⟨⟨Z404,Z3817,Z404,Z404⟩,(R u85 Z1171 85),(R u37 Z1909 37),(R u120 Z2891 120)⟩,⟨⟨Z618,Z3959,Z618,Z618⟩,(R u92 (R u76 Z1423 76) 92),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u76 Z809 76),Z4053,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1558,(R u110 Z2373 110),Z3467⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3668,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u85 Z1060 85),Z4156,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1810,(R u120 Z2684 120)⟩,⟨⟨(R Z481 u12 12),Z3863,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u120 Z1221 120),(R u37 Z1962 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z683,Z3979,Z683,Z683⟩,(R u21 Z1449 21),(R Z2218 u111 111),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z894,Z4071,Z894,Z894⟩,(R u127 Z1599 127),(R Z2406 u63 63),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z4093,Z941,Z941⟩,(R u101 (R u65 Z1692 65) 101),(R Z2565 u58 58)⟩,⟨⟨(R Z295 u69 69),Z3754,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1104 85),Z1855,Z2771⟩,⟨⟨(R Z534 u12 12),Z3903,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1288,Z2042,(R u121 Z2977 121)⟩,⟨⟨Z747,Z4021,Z747,Z747⟩,Z1512,(R u76 Z2265 76),Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3612,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u81 81),Z4116,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1751,(R Z2619 u59 59)⟩,⟨⟨(R Z352 u69 69),Z3780,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1890 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u76 Z592 76),Z3946,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1358,(R u57 Z2076 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z787,Z4039,Z787,Z787⟩,Z1540,(R u110 Z2358 110),Z3415⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1026 92),Z4136,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1782,Z2661⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,Z1188,(R u101 Z1932 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z642 u5 5),Z3965,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 (R u76 Z1428 76) 92),(R u110 Z2154 110),(R u64 Z3162 64)⟩,⟨⟨(R u76 Z814 76),Z4057,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1570,(R u110 Z2377 110),Z3488⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3696,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u85 Z1068 85),Z4165,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1814,Z2689⟩,⟨⟨(R u76 Z497 76),Z3870,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u120 Z1226 120),(R u37 Z1972 37),(R u121 Z2933 121)⟩,⟨⟨(R Z697 u46 46),Z3987,(R Z697 u46 46),(R Z697 u46 46)⟩,(R u21 Z1462 21),(R Z2222 u111 111),(R u64 Z3280 64)⟩,⟨⟨Z899,Z4076,Z899,Z899⟩,(R u64 Z1610 64),(R (R Z2457 u44 44) u46 46),Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨Z946,Z4099,Z946,Z946⟩,Z1712,Z2588⟩,⟨⟨Z309,Z3759,Z309,Z309⟩,(R u85 Z1110 85),Z1867,(R u120 Z2791 120)⟩,⟨⟨(R u76 Z543 76),Z3908,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1309 u28 28),(R u120 Z2047 120),(R u121 Z2981 121)⟩,⟨⟨Z756,Z4025,Z756,Z756⟩,Z1517,(R u76 Z2269 76),Z3345⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,Z4121,Z990,Z990⟩,Z1755,Z2641⟩,⟨⟨Z372,Z3786,Z372,Z372⟩,(R u85 Z1157 85),(R u101 Z1895 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z3950,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨(R Z798 u12 12),Z4043,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1544,(R u110 Z2365 110),Z3427⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨Z1038,Z4142,Z1038,Z1038⟩,Z1796,(R u120 Z2674 120)⟩,⟨⟨Z465,Z3835,Z465,Z465⟩,Z1196,(R u101 Z1937 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z647,Z3969,Z647,Z647⟩,(R u92 Z1433 92),Z2183,(R u110 Z3194 110)⟩,⟨⟨(R u76 Z820 76),Z4062,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u127 Z1586 127),(R u110 Z2381 110),Z3495⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3712,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1077 21),Z1819,Z2697⟩,⟨⟨(R u76 Z501 76),Z3874,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1235,(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨⟨Z724,Z3995,Z724,Z724⟩,(R u85 Z1475 85),(R u76 Z2253 76),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨Z908,Z4081,Z908,Z908⟩,(R u64 Z1626 64),(R (R Z2486 u111 111) u128 128),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z4086,Z926,Z926⟩,(R u92 Z1643 92),(R Z2537 u81 81)⟩,⟨⟨(R Z270 u5 5),Z3721,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),(R Z1842 u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z525,Z3887,Z525,Z525⟩,(R u57 Z1251 57),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z736,Z4006,Z736,Z736⟩,Z1500,(R u76 Z2258 76),Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,Z4106,Z962,Z962⟩,Z1728,Z2593⟩,⟨⟨Z334,Z3765,Z334,Z334⟩,(R u21 Z1131 21),(R u37 Z1875 37),Z2796⟩,⟨⟨Z550,Z3915,Z550,Z550⟩,(R (R Z1314 u28 28) u58 58),(R u120 Z2054 120),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z776 u111 111),Z4031,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1529,(R u37 Z2291 37),Z3385⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1013 u28 28),Z4127,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1763,Z2647⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,(R u85 Z1168 85),Z1905,(R u120 Z2886 120)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z3955,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1384,Z2117,(R u121 Z3137 121)⟩,⟨⟨Z806,Z4050,Z806,Z806⟩,Z1553,(R u110 Z2370 110),Z3458⟩⟩,⟨⟨⟨Z160,Z3663,Z160,Z160⟩,⟨(R u21 Z1050 21),Z4149,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1801,(R u120 Z2679 120)⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,Z1216,(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨(R Z670 u69 69),Z3974,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u92 (R u76 Z1440 76) 92),(R (R Z2194 u44 44) u59 59),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4068,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u127 Z1595 127),Z2391,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z932 u81 81),Z4090,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u37 (R u1 Z1672 1) 37),Z2560⟩,⟨⟨Z288,Z3735,Z288,Z288⟩,(R u21 Z1086 21),Z1847,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z531,Z3900,Z531,Z531⟩,(R u121 Z1271 121),Z2029,(R u121 Z2974 121)⟩,⟨⟨Z743,Z4018,Z743,Z743⟩,Z1507,(R u76 Z2262 76),Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3608,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,Z4112,Z981,Z981⟩,Z1735,(R Z2615 u59 59)⟩,⟨⟨(R Z347 u69 69),Z3774,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1141 21),(R u37 Z1885 37),Z2806⟩,⟨⟨Z556,Z3943,Z556,Z556⟩,Z1341,(R u57 Z2067 57),(R u121 Z3040 121)⟩,⟨⟨Z781,Z4036,Z781,Z781⟩,Z1536,(R u110 (R u101 Z2310 101) 110),Z3401⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1017 92),Z4133,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1773,Z2655⟩,⟨⟨Z405,Z3818,Z405,Z405⟩,Z1180,(R u37 Z1911 37),(R u120 Z2892 120)⟩,⟨⟨Z619,Z3961,Z619,Z619⟩,(R u92 Z1424 92),(R (R Z2141 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z810 76),Z4054,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1559,(R u110 Z2374 110),Z3469⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3670,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u85 Z1062 85),Z4157,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1811,(R u120 Z2685 120)⟩,⟨⟨(R u76 Z486 76),Z3864,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1222,(R u37 Z1969 37),(R u121 Z2930 121)⟩,⟨⟨Z688,Z3981,Z688,Z688⟩,(R u21 Z1452 21),(R Z2219 u111 111),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z896,Z4072,Z896,Z896⟩,Z1600,Z2435,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z4094,Z943,Z943⟩,(R u101 (R u65 Z1698 65) 101),(R Z2567 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3756,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),Z1857,(R Z2776 u56 56)⟩,⟨⟨(R Z536 u12 12),Z3904,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1294,(R u120 Z2043 120),(R u121 Z2978 121)⟩,⟨⟨Z748,Z4022,Z748,Z748⟩,Z1513,Z2266,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u81 81),Z4117,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1752,(R Z2620 u59 59)⟩,⟨⟨Z353,Z3782,Z353,Z353⟩,(R u21 Z1145 21),(R u101 Z1891 101),(R u120 Z2838 120)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z3947,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R (R Z1363 u28 28) u59 59),(R u57 Z2080 57),(R u92 Z3093 92)⟩,⟨⟨Z791,Z4040,Z791,Z791⟩,Z1541,(R u110 Z2359 110),Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1029 92),Z4138,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1785,Z2662⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,(R u110 (R u101 Z1933 101) 110),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z3966,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 (R u76 Z1430 76) 92),(R u110 Z2161 110),Z3167⟩,⟨⟨(R u76 Z815 76),Z4058,(R u76 Z815 76),(R u76 Z815 76)⟩,(R Z1575 u63 63),(R u110 Z2378 110),Z3489⟩⟩,⟨⟨⟨Z183,Z3707,Z183,Z183⟩,(R u85 Z1073 85),Z1815,(R u120 Z2690 120)⟩,⟨⟨(R u76 Z498 76),Z3871,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u120 Z1227 120),(R u37 Z1973 37),(R u121 Z2934 121)⟩,⟨⟨Z705,Z3989,Z705,Z705⟩,(R u21 Z1464 21),Z2250,(R u64 Z3283 64)⟩,⟨⟨Z901,Z4077,Z901,Z901⟩,(R u64 Z1615 64),(R u110 Z2472 110),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z4100,Z954,Z954⟩,Z1723,Z2589⟩,⟨⟨Z317,Z3760,Z317,Z317⟩,(R u85 Z1111 85),Z1868,(R u120 Z2792 120)⟩,⟨⟨(R u76 Z544 76),Z3909,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1310 u28 28) u58 58),Z2048,(R u121 Z2982 121)⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,Z1518,Z2270,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z4122,Z992,Z992⟩,Z1757,Z2642⟩,⟨⟨Z375,Z3787,Z375,Z375⟩,(R u85 Z1158 85),(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z3951,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R Z1367 u59 59),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨(R Z800 u12 12),Z4044,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1545,(R u110 Z2366 110),Z3445⟩⟩,⟨⟨⟨Z147,Z3656,Z147,Z147⟩,⟨(R u21 Z1044 21),Z4143,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1797,Z2675⟩,⟨⟨Z466,Z3841,Z466,Z466⟩,Z1199,(R u110 (R u101 Z1939 101) 110),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z648,Z3970,Z648,Z648⟩,(R u92 (R u76 Z1434 76) 92),Z2185,(R u110 Z3201 110)⟩,⟨⟨(R u76 Z821 76),Z4063,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1587,Z2383,Z3496⟩⟩,⟨⟨⟨Z190,Z3713,Z190,Z190⟩,(R u21 Z1078 21),Z1822,Z2700⟩,⟨⟨Z502,Z3875,Z502,Z502⟩,(R u57 Z1239 57),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨⟨Z730,Z3997,Z730,Z730⟩,(R u85 Z1481 85),Z2254,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z921,Z4082,Z921,Z921⟩,(R Z1627 u28 28),Z2488,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z4087,Z927,Z927⟩,(R Z1656 u128 128),Z2541⟩,⟨⟨(R Z272 u5 5),Z3722,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1083 21),(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z528,Z3888,Z528,Z528⟩,Z1256,Z2016,(R u121 Z2944 121)⟩,⟨⟨Z737,Z4011,Z737,Z737⟩,Z1501,(R u76 Z2259 76),Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z4107,Z969,Z969⟩,Z1729,Z2594⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,(R u21 Z1132 21),(R u37 Z1876 37),Z2797⟩,⟨⟨Z551,Z3916,Z551,Z551⟩,(R u92 Z1325 92),(R u120 Z2056 120),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z777,Z4032,Z777,Z777⟩,Z1530,(R u37 Z2296 37),Z3388⟩⟩,⟨⟨⟨Z113,Z3637,Z113,Z113⟩,⟨(R Z1014 u28 28),Z4128,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1765,Z2649⟩,⟨⟨Z400,Z3813,Z400,Z400⟩,(R u85 Z1169 85),(R u37 Z1906 37),(R u120 Z2888 120)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z3956,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1393,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z807,Z4051,Z807,Z807⟩,Z1554,(R u110 Z2371 110),Z3462⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3665,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1057 21),Z4151,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1808,(R u120 Z2680 120)⟩,⟨⟨Z479,Z3861,Z479,Z479⟩,(R u120 Z1217 120),(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨Z671,Z3976,Z671,Z671⟩,(R u92 Z1442 92),(R (R Z2195 u44 44) u59 59),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4069,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u127 Z1597 127),Z2395,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u81 81),Z4091,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58)⟩,⟨⟨Z289,Z3739,Z289,Z289⟩,Z1102,Z1849,Z2753⟩,⟨⟨Z532,Z3901,Z532,Z532⟩,(R u121 Z1274 121),(R Z2032 u56 56),(R u121 Z2975 121)⟩,⟨⟨Z744,Z4019,Z744,Z744⟩,Z1510,Z2263,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z4114,Z982,Z982⟩,Z1737,(R Z2616 u59 59)⟩,⟨⟨(R Z349 u69 69),Z3775,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),(R u37 (R Z1888 u5 5) 37),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z557,Z3944,Z557,Z557⟩,Z1353,(R u57 Z2070 57),(R u121 Z3041 121)⟩,⟨⟨Z785,Z4037,Z785,Z785⟩,Z1537,(R u110 (R u101 Z2311 101) 110),Z3410⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1020 92),Z4134,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1774,Z2656⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u37 Z1912 37),(R u120 Z2895 120)⟩,⟨⟨Z621,Z3963,Z621,Z621⟩,(R u92 (R u76 Z1426 76) 92),(R (R Z2142 u46 46) u58 58),Z3158⟩,⟨⟨Z811,Z4055,Z811,Z811⟩,Z1561,(R u110 Z2375 110),Z3470⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3672,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1064 85),Z4158,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1812,(R u120 Z2686 120)⟩,⟨⟨(R u76 Z489 76),Z3866,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u120 Z1223 120),(R u37 Z1970 37),(R u121 Z2931 121)⟩,⟨⟨(R Z694 u46 46),Z3983,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u21 Z1456 21),Z2220,(R u64 Z3276 64)⟩,⟨⟨Z897,Z4073,Z897,Z897⟩,Z1606,(R u64 Z2443 64),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z944,Z4097,Z944,Z944⟩,(R u101 (R u65 Z1703 65) 101),Z2579⟩,⟨⟨Z305,Z3757,Z305,Z305⟩,(R u85 Z1107 85),Z1865,(R Z2777 u56 56)⟩,⟨⟨(R u76 Z539 76),Z3905,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1296,(R u120 Z2045 120),(R u121 Z2979 121)⟩,⟨⟨Z749,Z4023,Z749,Z749⟩,Z1514,(R u76 Z2267 76),Z3339⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,⟨(R Z988 u81 81),Z4118,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1753,Z2630⟩,⟨⟨Z366,Z3783,Z366,Z366⟩,Z1154,(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z3948,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R (R Z1364 u28 28) u59 59),(R u57 Z2083 57),(R Z3099 u128 128)⟩,⟨⟨Z792,Z4041,Z792,Z792⟩,Z1542,(R u110 Z2361 110),Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1030 92),Z4139,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1788,Z2663⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,Z1193,(R u101 Z1934 101),(R u120 Z2908 120)⟩,⟨⟨(R Z644 u5 5),Z3967,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1431 92),Z2167,(R u64 Z3173 64)⟩,⟨⟨(R u76 Z816 76),Z4059,(R u76 Z816 76),(R u76 Z816 76)⟩,(R Z1577 u63 63),(R u110 Z2379 110),Z3491⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3708,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1817,(R u120 Z2691 120)⟩,⟨⟨(R u76 Z499 76),Z3872,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u120 Z1228 120),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨(R u110 Z707 110),Z3990,(R u110 Z707 110),(R u110 Z707 110)⟩,(R u21 Z1467 21),Z2251,(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z903,Z4079,Z903,Z903⟩,(R u64 Z1621 64),(R u110 Z2474 110),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z956,Z4103,Z956,Z956⟩,Z1724,Z2590⟩,⟨⟨(R Z323 u5 5),Z3762,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1128,Z1869,(R u120 Z2793 120)⟩,⟨⟨(R u76 Z545 76),Z3910,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2049 120),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R Z772 u111 111),Z4027,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1519,Z2276,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z995,Z4124,Z995,Z995⟩,Z1758,Z2644⟩,⟨⟨Z376,Z3789,Z376,Z376⟩,(R u85 Z1159 85),(R u101 Z1898 101),(R u127 Z2849 127)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z3952,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 Z1372 92),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨⟨(R Z803 u12 12),Z4045,(R Z803 u12 12),(R Z803 u12 12)⟩,Z1546,(R u110 Z2367 110),Z3446⟩⟩,⟨⟨⟨Z148,Z3658,Z148,Z148⟩,⟨(R u21 Z1045 21),Z4145,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1798,Z2676⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,(R Z1205 u56 56),(R u110 (R u101 Z1940 101) 110),(R u57 Z2923 57)⟩,⟨⟨Z660,Z3971,Z660,Z660⟩,(R u92 (R u76 Z1436 76) 92),Z2188,(R u110 Z3204 110)⟩,⟨⟨(R u76 Z822 76),Z4065,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u127 Z1588 127),Z2386,Z3500⟩⟩,⟨⟨⟨Z258,Z3715,Z258,Z258⟩,(R u21 Z1079 21),Z1825,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z505,Z3876,Z505,Z505⟩,(R u57 Z1242 57),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z731,Z3999,Z731,Z731⟩,(R u85 Z1484 85),Z2255,Z3317⟩,⟨⟨Z922,Z4083,Z922,Z922⟩,(R u92 Z1633 92),(R u57 Z2490 57),Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z4088,Z929,Z929⟩,Z1659,Z2547⟩,⟨⟨Z285,Z3724,Z285,Z285⟩,(R u21 Z1084 21),(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z529,Z3892,Z529,Z529⟩,(R u121 Z1265 121),Z2022,(R u121 Z2945 121)⟩,⟨⟨Z741,Z4013,Z741,Z741⟩,Z1503,Z2260,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z4109,Z972,Z972⟩,Z1732,Z2604⟩,⟨⟨Z344,Z3769,Z344,Z344⟩,(R u21 Z1133 21),(R u37 Z1879 37),Z2799⟩,⟨⟨Z554,Z3940,Z554,Z554⟩,(R u92 Z1328 92),(R u120 Z2057 120),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z779,Z4034,Z779,Z779⟩,Z1532,(R Z2299 u46 46),Z3393⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1015 u28 28),Z4130,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1770,Z2650⟩,⟨⟨Z403,Z3816,Z403,Z403⟩,(R u85 Z1170 85),(R u37 Z1908 37),(R u120 Z2889 120)⟩,⟨⟨(R u76 Z613 76),Z3958,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u92 Z1421 92),(R (R Z2139 u44 44) u46 46),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u76 Z808 76),Z4052,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1556,(R u110 Z2372 110),Z3465⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3666,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4152,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1809,Z2681⟩,⟨⟨(R Z480 u12 12),Z3862,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u120 Z1218 120),(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨Z677,Z3978,Z677,Z677⟩,Z1447,(R Z2217 u111 111),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z883,Z4070,Z883,Z883⟩,(R u127 Z1598 127),Z2400,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4092,Z936,Z936⟩,(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58)⟩,⟨⟨Z290,Z3752,Z290,Z290⟩,(R u85 Z1103 85),Z1852,Z2770⟩,⟨⟨(R Z533 u12 12),Z3902,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1282 u81 81),(R Z2034 u56 56),(R u121 Z2976 121)⟩,⟨⟨Z745,Z4020,Z745,Z745⟩,Z1511,(R u76 Z2264 76),Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u81 81),Z4115,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1750,(R Z2618 u59 59)⟩,⟨⟨(R Z350 u69 69),Z3776,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1889 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z558,Z3945,Z558,Z558⟩,Z1355,(R u57 Z2074 57),Z3052⟩,⟨⟨Z786,Z4038,Z786,Z786⟩,Z1539,(R u110 Z2356 110),Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1023 92),Z4135,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1775,Z2657⟩,⟨⟨(R u1 Z414 1),Z3821,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1187,(R Z1931 u46 46),(R u120 Z2898 120)⟩,⟨⟨Z622,Z3964,Z622,Z622⟩,(R u92 Z1427 92),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u64 Z3160 64)⟩,⟨⟨Z813,Z4056,Z813,Z813⟩,Z1565,(R u110 Z2376 110),Z3471⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3691,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1066 85),Z4159,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1813,Z2687⟩,⟨⟨(R u76 Z496 76),Z3868,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u120 Z1224 120),(R u37 Z1971 37),(R u121 Z2932 121)⟩,⟨⟨(R Z695 u46 46),Z3985,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u21 Z1461 21),(R Z2221 u111 111),(R u64 Z3277 64)⟩,⟨⟨Z898,Z4074,Z898,Z898⟩,Z1608,(R u64 Z2445 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3568,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z945,Z4098,Z945,Z945⟩,(R u101 (R u65 Z1704 65) 101),Z2583⟩,⟨⟨Z308,Z3758,Z308,Z308⟩,(R u85 Z1109 85),Z1866,(R u120 Z2790 120)⟩,⟨⟨(R u76 Z542 76),Z3907,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1305,Z2046,(R u121 Z2980 121)⟩,⟨⟨Z750,Z4024,Z750,Z750⟩,Z1516,(R u76 Z2268 76),Z3341⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z989,Z4119,Z989,Z989⟩,Z1754,Z2639⟩,⟨⟨Z370,Z3784,Z370,Z370⟩,(R u85 Z1156 85),(R u101 Z1894 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u76 Z600 76),Z3949,(R u76 Z600 76),(R u76 Z600 76)⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2093 121),Z3105⟩,⟨⟨Z793,Z4042,Z793,Z793⟩,Z1543,(R u110 Z2362 110),Z3424⟩⟩,⟨⟨⟨Z139,Z3653,Z139,Z139⟩,⟨(R u92 Z1035 92),Z4141,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1791,Z2667⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,Z1194,(R u110 (R u101 Z1936 101) 110),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z645,Z3968,Z645,Z645⟩,(R u92 (R u76 Z1432 76) 92),Z2170,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z817,Z4060,Z817,Z817⟩,(R u127 Z1583 127),(R u110 Z2380 110),Z3493⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3710,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1076,Z1818,(R u120 Z2692 120)⟩,⟨⟨(R u76 Z500 76),Z3873,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1229,(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨Z718,Z3993,Z718,Z718⟩,Z1470,Z2252,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z906,Z4080,Z906,Z906⟩,(R u64 Z1622 64),(R u110 Z2476 110),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z957,Z4104,Z957,Z957⟩,Z1726,Z2591⟩,⟨⟨(R Z326 u5 5),Z3763,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,Z1870,(R u120 Z2794 120)⟩,⟨⟨(R u76 Z547 76),Z3911,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2051 120),(R u121 Z3027 121)⟩,⟨⟨(R Z773 u111 111),Z4028,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1520,(R u37 Z2287 37),Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1001,Z4125,Z1001,Z1001⟩,Z1760,Z2645⟩,⟨⟨Z377,Z3791,Z377,Z377⟩,(R u85 Z1166 85),(R u101 Z1901 101),(R u127 Z2850 127)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z3953,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u92 Z1373 92),(R u121 Z2106 121),(R Z3129 u63 63)⟩,⟨⟨(R u76 Z804 76),Z4047,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1547,(R u110 Z2368 110),Z3454⟩⟩,⟨⟨⟨Z151,Z3660,Z151,Z151⟩,⟨(R u21 Z1046 21),Z4146,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1799,Z2677⟩,⟨⟨Z476,Z3858,Z476,Z476⟩,(R Z1206 u56 56),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨(R Z666 u69 69),Z3972,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 (R u76 Z1437 76) 92),(R (R Z2191 u44 44) u59 59),(R Z3206 u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4066,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u127 Z1589 127),Z2387,Z3505⟩⟩,⟨⟨⟨Z261,Z3716,Z261,Z261⟩,(R u21 Z1080 21),(R Z1839 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,(R u57 Z1245 57),(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨Z734,Z4001,Z734,Z734⟩,(R u85 Z1487 85),(R u76 Z2256 76),Z3318⟩,⟨⟨Z924,Z4084,Z924,Z924⟩,(R u92 Z1637 92),Z2511,Z3534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
