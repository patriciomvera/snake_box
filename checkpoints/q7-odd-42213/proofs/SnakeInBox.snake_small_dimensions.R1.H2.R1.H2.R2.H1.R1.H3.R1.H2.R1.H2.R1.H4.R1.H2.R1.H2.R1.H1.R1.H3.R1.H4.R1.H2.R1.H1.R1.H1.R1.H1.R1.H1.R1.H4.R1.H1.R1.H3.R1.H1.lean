import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2678442 : Store4 := (node (node (node (node (node (lf 155653) (lf 68723570810925) (lf 17181884660) (lf 155653)) (node (lf 46732801155093) (lf 13960249480) (lf 3408193) (lf 46732801155093)) (node (lf 999903581619536014) (lf 6376104027) (lf 117657945423896) (lf 999903581619536014)) (node (lf 4228259887) (lf 7315693637) (lf 4228259887) (lf 4228259887))) (node (node (lf 1543577607) (lf 4228341815) (lf 210014908956734) (lf 1543577607)) (node (lf 99516339626117) (lf 7449747535) (lf 3391829) (lf 99516339626117)) (node (lf 12953329817) (lf 68725718556749) (lf 123157382692916) (lf 12953329817)) (node (lf 106114751783081) (lf 1108016365720617126) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 11342520455) (lf 141300197630113) (lf 3514795) (lf 11342520455)) (node (lf 100615582834823) (lf 14027432081) (lf 3514795) (lf 100615582834823)) (node (lf 125906229436549) (lf 53332690034775) (lf 123159664394326) (lf 125906229436549)) (node (lf 1387141674136125460) (lf 679987) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 7674566190327676371080) (lf 1026937276964839556) (lf 3244331) (lf 7674566190327676371080)) (node (lf 87971199107208) (lf 1531274456545656852) (lf 3391869) (lf 87971199107208)) (node (lf 26940786663461) (lf 1585320401457348640) (lf 26940786663461) (lf 26940786663461)) (node (lf 1107989974220161174) (lf 2072821) (lf 1107989974220161174) (lf 1107989974220161174)))) (node (node (node (lf 9798992004) (lf 139100906021045) (lf 2097396) (lf 9798992004)) (node (lf 83418980732527781374738436) (lf 14631420108) (lf 3178821) (lf 83418980732527781374738436)) (node (lf 53328528777241) (lf 14967070875) (lf 1245208) (lf 53328528777241)) (node (lf 7449600047) (lf 1099008066820260004) (lf 7449600047) (lf 7449600047))) (node (node (lf 4765048839) (lf 12953575599) (lf 17248821441) (lf 4765048839)) (node (lf 6641530511650192507012) (lf 14027448519) (lf 3359063) (lf 6641530511650192507012)) (node (lf 106113677893785) (lf 123709890978005) (lf 123157516910646) (lf 106113677893785)) (node (lf 106114751733905) (lf 68726792429613) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 11342520453) (lf 1153027620096835744) (lf 3178773) (lf 11342520453)) (node (lf 118209782145171) (lf 6107603027) (lf 3309933) (lf 118209782145171)) (node (lf 1368103) (lf 6376087639) (lf 126458870415456) (lf 1368103)) (node (lf 846776247694688404) (lf 2007267) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 10403094675) (lf 1468229558850871302) (lf 3375413) (lf 10403094675)) (node (lf 10537361555) (lf 1098995421161226388) (lf 3359103) (lf 10537361555)) (node (lf 96768366002312) (lf 141302345474209) (lf 96768366002312) (lf 96768366002312)) (node (lf 94905178124558541550665754) (lf 16980549861) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 4630683653) (lf 106115557073053) (lf 1007675) (lf 4630683653)) (node (lf 117108525670547) (lf 7315497029) (lf 3227975) (lf 117108525670547)) (node (lf 53328528744465) (lf 68725987057755) (lf 116558702215196) (lf 53328528744465)) (node (lf 11745419407) (lf 7449927719) (lf 11745419407) (lf 11745419407))) (node (node (lf 11208417415) (lf 1581121) (lf 3195139) (lf 11208417415)) (node (lf 47832447000599) (lf 16040714439) (lf 3539287) (lf 47832447000599)) (node (lf 1351717) (lf 123709890928845) (lf 117660629778496) (lf 1351717)) (node (lf 3959873587) (lf 1957999) (lf 3959873587) (lf 3959873587))) (node (node (lf 11342651529) (lf 1459221259950268420) (lf 3490073) (lf 11342651529)) (node (lf 1253401) (lf 14698586323) (lf 3359091) (lf 1253401)) (node (lf 56628540137479) (lf 15101321435) (lf 1884262) (lf 56628540137479)) (node (lf 1098981675319459988) (lf 2023651) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 1220629) (lf 15503909063) (lf 3522869) (lf 1220629)) (node (lf 103914386186381) (lf 1540282755446358038) (lf 3506559) (lf 103914386186381)) (node (lf 1433773) (lf 1153045214430625952) (lf 1433773) (lf 1433773)) (node (lf 35738222026805) (lf 16443547829) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 13221568645) (lf 35738356244535) (lf 1711436586065690684) (lf 13221568645)) (node (lf 117108525703317) (lf 15906513101) (lf 3293515) (lf 117108525703317)) (node (lf 10805813393) (lf 68725987057749) (lf 1277980) (lf 10805813393)) (node (lf 8781505959783715618958) (lf 1108016365720846534) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 84122371432583) (lf 1441187619047604256) (lf 3326211) (lf 84122371432583)) (node (lf 100615582834835) (lf 1513254010252525584) (lf 3375457) (lf 100615582834835)) (node (lf 10773348923201055662084) (lf 139103322218653) (lf 117661971955796) (lf 10773348923201055662084)) (node (lf 12550856883) (lf 131407143362735) (lf 12550856883) (lf 12550856883))) (node (node (lf 96216999387271) (lf 14295801989) (lf 3178789) (lf 96216999387271)) (node (lf 1261025489527668744) (lf 1744981) (lf 3449251) (lf 1261025489527668744)) (node (lf 127005875364007) (lf 14967070935) (lf 127005875364007) (lf 127005875364007)) (node (lf 1396146124410372118) (lf 1859795) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 46732801122323) (lf 13960265924) (lf 3506487) (lf 46732801122323)) (node (lf 14966841505) (lf 999917328870719638) (lf 85772107743256) (lf 14966841505)) (node (lf 11879686309) (lf 15436906723) (lf 11879686309) (lf 11879686309)) (node (lf 35738221977629) (lf 2023607) (lf 35738221977629) (lf 35738221977629))))) (node (node (node (node (lf 141838207991812) (lf 68723570810909) (lf 17181884660) (lf 141838207991812)) (node (lf 46732801187861) (lf 647245) (lf 3440961) (lf 46732801187861)) (node (lf 1318945) (lf 6376087635) (lf 123155503644696) (lf 1318945)) (node (lf 7449485359) (lf 6778560549) (lf 7449485359) (lf 7449485359))) (node (node (lf 2617319431) (lf 4228309039) (lf 210014103650366) (lf 2617319431)) (node (lf 117108525670533) (lf 6375989319) (lf 3424597) (lf 117108525670533)) (node (lf 15100813465) (lf 68725718556701) (lf 126455917625396) (lf 15100813465)) (node (lf 106114751783057) (lf 6913040425) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 84122371432581) (lf 869299194305052832) (lf 3547567) (lf 84122371432581)) (node (lf 118207768879239) (lf 15101206673) (lf 3195235) (lf 118207768879239)) (node (lf 810742502202318980) (lf 6510338139) (lf 1753174) (lf 810742502202318980)) (node (lf 1387137825643986964) (lf 1666398938913718322) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 7674638256168252850312) (lf 1630279) (lf 3309867) (lf 7674638256168252850312)) (node (lf 87971199090824) (lf 1098999269653364932) (lf 3416479) (lf 87971199090824)) (node (lf 97318121824393) (lf 1585320401323032608) (lf 97318121824393) (lf 97318121824393)) (node (lf 1107986125593821334) (lf 2007269) (lf 1107986125593821334) (lf 1107986125593821334)))) (node (node (node (lf 1089541) (lf 106115557138605) (lf 1024123) (lf 1089541)) (node (lf 86321931657363) (lf 1679437) (lf 3227973) (lf 86321931657363)) (node (lf 35736342732817) (lf 9224371956933029675162) (lf 98966515908636) (lf 35736342732817)) (node (lf 11879702695) (lf 1099004218327990436) (lf 11879702695) (lf 11879702695))) (node (node (lf 10134560903) (lf 12819325111) (lf 141304157438144) (lf 10134560903)) (node (lf 1237015) (lf 14966989007) (lf 3408215) (lf 1237015)) (node (lf 123705863938201) (lf 139103322218715) (lf 1490998) (lf 123705863938201)) (node (lf 1466419) (lf 1639370194458083372) (lf 1466419) (lf 1466419))) (node (node (lf 92919001391241) (lf 1613893) (lf 3375385) (lf 92919001391241)) (node (lf 14429642887) (lf 5704933395) (lf 3211631) (lf 14429642887)) (node (lf 30239321546759) (lf 6376054863) (lf 1835104) (lf 30239321546759)) (node (lf 1098981675319574692) (lf 2007251) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 12013707411) (lf 14430101703) (lf 3391797) (lf 12013707411)) (node (lf 12550643867) (lf 1098999269653250196) (lf 3383707) (lf 12550643867)) (node (lf 96768365985928) (lf 1013431976714698912) (lf 96768365985928) (lf 96768365985928)) (node (lf 12819325083) (lf 16980549845) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 4630814725) (lf 139100905971885) (lf 8255135803) (lf 4630814725)) (node (lf 117110136283283) (lf 7315628109) (lf 3195211) (lf 117110136283283)) (node (lf 53330676293657) (lf 68725718605909) (lf 117658213859356) (lf 53330676293657)) (node (lf 16040452263) (lf 6912794663) (lf 16040452263) (lf 16040452263))) (node (node (lf 13355901063) (lf 35738356260897) (lf 3227907) (lf 13355901063)) (node (lf 47832446984211) (lf 13893165199) (lf 3277149) (lf 47832446984211)) (node (lf 55528894308389) (lf 123709890928797) (lf 123158187999296) (lf 55528894308389)) (node (lf 3691405331) (lf 7449927759) (lf 3691405331) (lf 3691405331))) (node (node (lf 112710479126669) (lf 14295867589) (lf 3522841) (lf 112710479126669)) (node (lf 1261025489527685140) (lf 14295916691) (lf 3391859) (lf 1261025489527685140)) (node (lf 10847144907794660253702) (lf 123710025162959) (lf 2064508) (lf 10847144907794660253702)) (node (lf 1499191) (lf 2023635) (lf 1499191) (lf 1499191))) (node (node (lf 29138736029715) (lf 14430036103) (lf 3359031) (lf 29138736029715)) (node (lf 103914386137229) (lf 1540278906820018198) (lf 3539327) (lf 103914386137229)) (node (lf 12483674284) (lf 6913040483) (lf 12483674284) (lf 12483674284)) (node (lf 68723839311931) (lf 16443416757) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 11074183301) (lf 4362592315) (lf 1711436586065559612) (lf 11074183301)) (node (lf 99516071190661) (lf 14832738445) (lf 3342667) (lf 99516071190661)) (node (lf 12953329821) (lf 53332555767837) (lf 138548935098396) (lf 12953329821)) (node (lf 35737416622121) (lf 1108016365720846502) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 9731907719) (lf 1441187618913386528) (lf 3350935) (lf 9731907719)) (node (lf 10268893319) (lf 15101206735) (lf 3408225) (lf 10268893319)) (node (lf 99517413531813) (lf 121510330736797) (lf 123159530176596) (lf 99517413531813)) (node (lf 12282388627) (lf 16040706222) (lf 12282388627) (lf 12282388627))) (node (node (lf 11745239183) (lf 15369543813) (lf 3211559) (lf 11745239183)) (node (lf 720660063086346376) (lf 1531274456545771588) (lf 3187075) (lf 720660063086346376)) (node (lf 819750800968704134) (lf 1008928926708973774) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1396149973036613654) (lf 1859763) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 29139004497941) (lf 114362498449544) (lf 3522871) (lf 29139004497941)) (node (lf 855771900466610318) (lf 1108007568553951382) (lf 98966247473176) (lf 855771900466610318)) (node (lf 12684992677) (lf 1876069) (lf 12684992677) (lf 12684992677)) (node (lf 68723839311925) (lf 16577781975) (lf 68723839311925) (lf 68723839311925))))) (node (node (node (node (lf 1106053) (lf 106115557187765) (lf 2015476) (lf 1106053)) (node (lf 46732801122309) (lf 181425459019852) (lf 3522881) (lf 46732801122309)) (node (lf 18143888220177) (lf 14967070931) (lf 125354526933016) (lf 18143888220177)) (node (lf 4228243495) (lf 59930162274341) (lf 4228243495) (lf 4228243495))) (node (node (lf 4764803079) (lf 12953575611) (lf 17249050849) (lf 4764803079)) (node (lf 117110136348821) (lf 7449731143) (lf 3490133) (lf 117110136348821)) (node (lf 12953329809) (lf 68725718491165) (lf 1474612) (lf 12953329809)) (node (lf 106114751766697) (lf 197918938923048) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 92919001325701) (lf 1153027620231151776) (lf 3383707) (lf 92919001325701)) (node (lf 118209782161559) (lf 1008921229322190992) (lf 3211625) (lf 118209782161559)) (node (lf 1026919682362613892) (lf 6510338135) (lf 138552827412566) (lf 1026919682362613892)) (node (lf 11363464594523139899412) (lf 2023669) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 82814444134824463330082835) (lf 56630687948871) (lf 3326251) (lf 82814444134824463330082835)) (node (lf 1270064574820999186) (lf 990909030104334484) (lf 3441021) (lf 1270064574820999186)) (node (lf 96768366002340) (lf 141302345490653) (lf 96768366002340) (lf 96768366002340)) (node (lf 1107989974220062870) (lf 2007253) (lf 1107989974220062870) (lf 1107989974220062870)))) (node (node (node (lf 4630585349) (lf 106115557138589) (lf 8389615675) (lf 4630585349)) (node (lf 99516071190675) (lf 7315529805) (lf 3260741) (lf 99516071190675)) (node (lf 53330676293661) (lf 1810525) (lf 100066027552796) (lf 53330676293661)) (node (lf 16040468655) (lf 1892455) (lf 16040468655) (lf 16040468655))) (node (node (lf 11208302727) (lf 12819292335) (lf 3162371) (lf 11208302727)) (node (lf 30238247673875) (lf 16040730831) (lf 3424599) (lf 30238247673875)) (node (lf 123705863938193) (lf 123709890977949) (lf 138550679928886) (lf 123705863938193)) (node (lf 3691421747) (lf 139104127590573) (lf 3691421747) (lf 3691421747))) (node (node (lf 10268844169) (lf 55531042086981) (lf 3408153) (lf 10268844169)) (node (lf 14429905047) (lf 6107619411) (lf 3285391) (lf 14429905047)) (node (lf 56628540153895) (lf 12913153249393756520526) (lf 126459138850916) (lf 56628540153895)) (node (lf 1098981675319574676) (lf 2007219) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 14161191059) (lf 15503843527) (lf 3424565) (lf 14161191059)) (node (lf 14698127515) (lf 1761367) (lf 3408255) (lf 14698127515)) (node (lf 385069) (lf 1153045214564941984) (lf 385069) (lf 385069)) (node (lf 9224227824150620029082) (lf 16980549813) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 10000343173) (lf 139100905971869) (lf 2072701) (lf 10000343173)) (node (lf 86321931657349) (lf 14027432133) (lf 3244363) (lf 86321931657349)) (node (lf 53330676293649) (lf 68725718605853) (lf 123155772080156) (lf 53330676293649)) (node (lf 16040583343) (lf 61029808136231) (lf 16040583343) (lf 16040583343))) (node (node (lf 13356032135) (lf 1441187619047702576) (lf 3252619) (lf 13356032135)) (node (lf 47832446984199) (lf 16040845519) (lf 3211615) (lf 47832446984199)) (node (lf 55528894341157) (lf 139103322218701) (lf 1572928) (lf 55528894341157)) (node (lf 12282405043) (lf 7449927727) (lf 12282405043) (lf 12282405043))) (node (node (lf 918828891648401540) (lf 15369609413) (lf 3162395) (lf 918828891648401540)) (node (lf 1261021641035644936) (lf 14698602707) (lf 3539315) (lf 1261021641035644936)) (node (lf 100617059377319) (lf 15101321431) (lf 100617059377319) (lf 100617059377319)) (node (lf 1396149973036711974) (lf 2023603) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 46730922074131) (lf 127008023109831) (lf 3408183) (lf 46730922074131)) (node (lf 6936696433977169445004) (lf 1540282755446259734) (lf 85771570872336) (lf 6936696433977169445004)) (node (lf 7315234853) (lf 194620404039779) (lf 7315234853) (lf 7315234853)) (node (lf 68723570860085) (lf 2023655) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13221666949) (lf 4362592311) (lf 210014909087838) (lf 13221666949)) (node (lf 117108257235077) (lf 5436465223) (lf 3293521) (lf 117108257235077)) (node (lf 15100813469) (lf 68725987057741) (lf 123156577386536) (lf 15100813469)) (node (lf 35737416572945) (lf 1071983720075411622) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 92919001325703) (lf 141300197744829) (lf 3416479) (lf 92919001325703)) (node (lf 12282175639) (lf 14027448465) (lf 3440993) (lf 12282175639)) (node (lf 99517145063557) (lf 139103053717661) (lf 1736788) (lf 99517145063557)) (node (lf 1482805) (lf 1007699) (lf 1482805) (lf 1482805))) (node (node (lf 13892722831) (lf 125908377247941) (lf 3309863) (lf 13892722831)) (node (lf 87971199107220) (lf 1531274456545771540) (lf 3219847) (lf 87971199107220)) (node (lf 1035927981531652230) (lf 1843297) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 855784546461073558) (lf 1728691) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 46731190542357) (lf 13289160840) (lf 3391803) (lf 46731190542357)) (node (lf 999887088542466190) (lf 1108003719927611542) (lf 105563317338136) (lf 999887088542466190)) (node (lf 15906218149) (lf 7315693667) (lf 15906218149) (lf 15906218149)) (node (lf 68723839311917) (lf 16577781943) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 1204359) (lf 106115557187741) (lf 2097398) (lf 1204359)) (node (lf 83417800140907063963435012) (lf 1695949) (lf 3547567) (lf 83417800140907063963435012)) (node (lf 35736342732825) (lf 16846151899) (lf 126454038577176) (lf 35736342732825)) (node (lf 7449468967) (lf 1099008066820260036) (lf 7449468967) (lf 7449468967))) (node (node (lf 2617434119) (lf 12953575607) (lf 17249050817) (lf 2617434119)) (node (lf 117110136283269) (lf 7449862223) (lf 3539285) (lf 117110136283269)) (node (lf 15101075617) (lf 105181121531399715726917660) (lf 138550545711156) (lf 15101075617)) (node (lf 106114751766673) (lf 68726792429645) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10268778629) (lf 1153027620231053472) (lf 3391763) (lf 10268778629)) (node (lf 14429642899) (lf 5839167571) (lf 3228009) (lf 14429642899)) (node (lf 1026919682631049348) (lf 6510338127) (lf 125359358771296) (lf 1026919682631049348)) (node (lf 1387141674136010772) (lf 2056437) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 10134659219) (lf 56630687883271) (lf 3211569) (lf 10134659219)) (node (lf 1270064576834273307) (lf 1098999269653364884) (lf 3539325) (lf 1270064576834273307)) (node (lf 92919873962120) (lf 141302345490593) (lf 92919873962120) (lf 92919873962120)) (node (lf 1531963) (lf 2007221) (lf 1531963) (lf 1531963)))) (node (node (node (lf 2483200005) (lf 139101174472885) (lf 1007707) (lf 2483200005)) (node (lf 117108257235091) (lf 6241755205) (lf 3211591) (lf 117108257235091)) (node (lf 35736342700049) (lf 53332555817045) (lf 105563585773596) (lf 35736342700049)) (node (lf 12819226791) (lf 7449927751) (lf 12819226791) (lf 12819226791))) (node (node (lf 13355786375) (lf 864796144299327662) (lf 3187075) (lf 13355786375)) (node (lf 30238247673863) (lf 14966972615) (lf 3490135) (lf 30238247673863)) (node (lf 123705863905425) (lf 121510733455517) (lf 116561118134336) (lf 123705863905425)) (node (lf 3959857203) (lf 138554371571884) (lf 3959857203) (lf 3959857203))) (node (node (lf 11342585993) (lf 55531042021381) (lf 3424537) (lf 11342585993)) (node (lf 118209782145159) (lf 14430150867) (lf 3342703) (lf 118209782145159)) (node (lf 56628540203047) (lf 123710025195735) (lf 1867876) (lf 56628540203047)) (node (lf 1098977826827436180) (lf 2056439) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 7748434236364146507923) (lf 13893165191) (lf 3506485) (lf 7748434236364146507923)) (node (lf 1286173) (lf 1540282755446358086) (lf 3441023) (lf 1286173)) (node (lf 163831125229612) (lf 1153045214564843680) (lf 163831125229612) (lf 163831125229612)) (node (lf 1548349) (lf 16443547861) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 1711436586065690716) (lf 11074084997)) (node (lf 99516339658901) (lf 14832771277) (lf 3260747) (lf 99516339658901)) (node (lf 10805813401) (lf 53332555767885) (lf 126454307012636) (lf 10805813401)) (node (lf 16040452239) (lf 131407143297191) (lf 16040452239) (lf 16040452239))) (node (node (lf 22541666230281) (lf 1441187619047702560) (lf 3293443) (lf 22541666230281)) (node (lf 10268893331) (lf 16040714383) (lf 3318163) (lf 10268893331)) (node (lf 55528894275589) (lf 123709890863261) (lf 138551351017536) (lf 55528894275589)) (node (lf 12550840499) (lf 1648378493358686254) (lf 12550840499) (lf 12550840499))) (node (node (lf 9731956871) (lf 15369674949) (lf 3195163) (lf 9731956871)) (node (lf 1261025489527685128) (lf 14430134419) (lf 3252619) (lf 1261025489527685128)) (node (lf 127005875314855) (lf 15101321423) (lf 127005875314855) (lf 127005875314855)) (node (lf 1396149973036711958) (lf 2056403) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 29139004465171) (lf 1035945575865442438) (lf 3424567) (lf 29139004465171)) (node (lf 8117414157133615939732) (lf 1108007568553951430) (lf 1179664) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 15504023779) (lf 7315365933) (lf 7315365933)) (node (lf 35738221977645) (lf 2023639) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 13221798021) (lf 4362592303) (lf 210014909087806) (lf 13221798021)) (node (lf 117110136316053) (lf 6376005711) (lf 3375445) (lf 117110136316053)) (node (lf 10805780625) (lf 68725987057693) (lf 1376296) (lf 10805780625)) (node (lf 11215841098488869093392) (lf 1108012517094375590) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 10268778631) (lf 141300197728433) (lf 3449251) (lf 10268778631)) (node (lf 14429659287) (lf 15101206733) (lf 3490145) (lf 14429659287)) (node (lf 125906229469349) (lf 1826911) (lf 138552693194836) (lf 125906229469349)) (node (lf 1387141674136125476) (lf 1007667) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 6493974569610265067656) (lf 125908377182341) (lf 3195179) (lf 6493974569610265067656)) (node (lf 84122707067016) (lf 1531270608053633044) (lf 3375485) (lf 84122707067016)) (node (lf 1384489) (lf 1585320401457348688) (lf 1384489) (lf 1384489)) (node (lf 1107989974220161190) (lf 9224480056518695862450) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 46730922074117) (lf 13960265864) (lf 3375425) (lf 46730922074117)) (node (lf 999903581619568782) (lf 1108007568553853078) (lf 116558433779736) (lf 999903581619568782)) (node (lf 15906349229) (lf 6778806309) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311901) (lf 16577650871) (lf 68723839311901) (lf 68723839311901))))))
set_option maxRecDepth 65536 in
private def p2678442 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7760ee83d503c9 0xd8422784d90979 0x796040831901a6 0x7260e483cd03a1) (w 0x7220e8c1b503c1 0x1082050c0a1027a 0xb1c17844bd8816 0x155e1de84208aab)) (q (w 0x156601f80470011 0x156e0d680810381 0x11ca2aec4eb0951 0x75c225855f89d6) (w 0x158604081ad01a6 0x12ec2b1c4e309c1 0xc741b084170acb 0x2c40694567874e))) (q (q (w 0x15ae2ae844a8ad3 0x11e421083bf03ad 0x12bc21f844109de 0xd44144456d895a) (w 0xf04178456f86ae 0xbac1e582e48ae3 0xbae1eb82e685cb 0xb721ebc1ad03ad)) (q (w 0x13ac2744573858e 0x222bbc4df0aeb 0xbfa2bcc0b70176 0x9ac17cc2f907a6) (w 0x96417442ff86a6 0x48c070457b814e 0x89411481728afb 0x8a609080e0844b)))) (q (q (q (w 0x10222bfc09f05cd 0x127a2c0c42507c2 0x12022c1c4a909d6 0xf14203458589c6) (w 0x137424944078812 0x124e27584b88813 0x13441e1458789d2 0xf8420044d1888a)) (q (w 0x162e1f284008b13 0x11fc22284e90841 0x163e26c846c8b1b 0x12822c8c55f08d1) (w 0x164e25d84a189c6 0x124e17784930951 0x11aa25fc4c1097d 0x9c417e45958b0a))) (q (q (w 0x1666205841c8b2f 0x70a2cdc4d90945 0x1676252844108de 0x10722cfc35505f5) (w 0x110427845a1877a 0x168e12982e289e3 0x15fa2d2c40b083d 0xfdc202457f87e6)) (q (w 0x16a613982f88b4f 0x102c2d5c21d0841 0x16be275847e8b5b 0x8e222bc4dd08ad) (w 0x16c6274844508fe 0x71a2d9c55f08fd 0x7322dac4830b1e 0x6940b945b787aa))))) (q (q (q (q (w 0x16ee12982e48b73 0x149a2dec1ad0385 0x1012293c3e707c2 0x170629385bf87f2) (w 0x27e292809f0a79 0xa1423184b70931 0xfdc20145c382de 0x4ee09d81c88b8b)) (q (w 0x11920e4c427080d 0xbf2232c16f0876 0xb3c17345c78796 0x172e2ab82ee8b93) (w 0x173619e83eb05cd 0xa5613e829504fd 0x11ba2e7c4e308d5 0xb7a2e8c4a50982))) (q (q (w 0xbf22cec1ad0b3a 0x8540e645d384e6 0x13a62d784e88bab 0x12922d7c5b10845) (w 0xd5417c45b18982 0x17661df84208baf 0x5ba2edc3c105bd 0xec4211446388c6)) (q (w 0x6d41f685d48bbb 0x30405c80088bab 0x17862d982368bbf 0x7042c7c58f09c9) (w 0x1ec18f82030836 0x17962c7841a8bc7 0x12042f3c21d046d 0x6b40e0846b087a)))) (q (q (q (w 0x17a618f841a88d7 0xfd42f5c3e50809 0x17be19d85ba8bdb 0x106a06dc04d01b5) (w 0x11b421f840b09ca 0x17ce205841a8be3 0x106c0ea855f09bd 0x14f22fac40b043a)) (q (w 0x17e620d85f78632 0x17ee0c7818b0485 0x17f604a808b0011 0x178610e85e103a9) (w 0x8dc2c2c58509c1 0x17ec09485108bff 0x38a2fdc1ef0406 0x177c2ac8095812a))) (q (q (w 0x22c2ac40b98172 0x2e605c80e101ba 0x3ec157830906b5 0x95c1c540fb8202) (w 0xd6e1a282ee8613 0x1012300c4450952 0x1024265460387ea 0x172a265c3b7050a)) (q (w 0x10fc22084ef095e 0xd140ea847708f2 0x136425645cb843a 0xf042d582ef09de) (w 0x172e1a285cb077e 0x11de27784d908ed 0x10ca302c42103aa 0x5f41d7460789ae)))))) (q (q (q (q (q (w 0x5ca304c3870716 0x1252104c2090426 0x84e14280030c0e 0xd8c2b2c5650835) (w 0x181e0d681be86c7 0x127a305c4d70929 0x6b40ea46018c02 0x183e2c384208c1b)) (q (w 0x40407e81eb045d 0x7ae21d84388203 0x734115817b02e5 0x5ee0da81d1039e) (w 0x12ba117c35d0855 0x10ee23c84398982 0x12f2308c1b902e5 0x13bc1b0841b0466))) (q (q (w 0x111421f84b909be 0xb1c17784a9095a 0x1832222c3190816 0xf842024613843a) (w 0xc6c04182dc8c2b 0x18661fa84008c2f 0x1002249c49306c1 0x17fc20d440187c6)) (q (w 0x186e2ca82368bff 0x15941b0461d8382 0x16162c284188acb 0x114a30fc43b03b1) (w 0x1f428544538886 0x106c1de82dc8a17 0x10fc22084e5094a 0xa220c46d08de)))) (q (q (q (w 0xb72219c4350866 0x13941e0843f0946 0x10d6220841b0382 0x10fe163860105b9) (w 0x35a1c0c381082d 0x7ec21a40d7806e 0x1194267446d8102 0xa46148841688cb)) (q (w 0x16f223dc44308f5 0x110c23844a58102 0x11c622081c08887 0x7ec04084cf877e) (w 0x11840b7446d88da 0x125624a828488c3 0x1462102c20502e5 0x20428545bd80fa))) (q (q (w 0xeb61d683888a17 0xa226c4a10899 0x10fa216c42f085a 0x1574234442f8636) (w 0x15a42b582f28c03 0x1072310c2c70162 0xd6a278c4af09e2 0xc6c1b04623858e)) (q (w 0x189e08483608c4b 0x10fa314c61f05e5 0x1112315c3190102 0x18ac2924445868a) (w 0x18ae13183e70a86 0x18b616e844d01a5 0x9c42a9862b0c05 0x13842f9462b8a12))))) (q (q (q (q (w 0x10f62f38481087a 0x113a317c1250485 0x124a227c48309b2 0xfd430a4483868a) (w 0x180a315c62b0927 0xf040ec463187ce 0x97c1c5463385e6 0x18d61e082f284bf)) (q (w 0x11ce23984a90c65 0x1012319c3e70809 0x18e61fa863787c6 0x14f231dc3cd03c1) (w 0x2ac07d462b8c56 0x18f60ea81d9042e 0x70431fc3bf0835 0x115626d84548c83))) (q (q (w 0x1ba26dc5ed0c55 0x7fc21e406f81d2 0x149e293860281d3 0x185c28d81170171) (w 0x188c25484eb093e 0xf8429f8545058e 0x149c1318271080a 0x2e61fa84db0bd6)) (q (w 0x14da315c33d05cd 0x185c309851b0252 0x13ac260849f08f2 0xb1c31184a9095e) (w 0x14de08f80e08253 0x17f406e80ab03b1 0x127c23c86170a36 0x12a425784eb0982)))) (q (q (q (w 0x151416386230252 0x14b429f81ad04e2 0x2e430183e107ca 0xd413181490a4e) (w 0x45c06e40b989b6 0x20c23841298bfa 0x40c06e44718406 0x2ac21f848300e2)) (q (w 0x6b413181490c52 0x15e221fc2c70632 0x45c09480e3008e 0x10fc23885130bfa) (w 0x2e426d80350632 0x1440ad443f835a 0x18f405581910452 0x138c275847508e6))) (q (q (w 0x98c0a484e109be 0x38a0c8c121006a 0x14440ad85fd02c6 0x7bc10185fb0486) (w 0x85c09081910bf2 0x5242e586050a5e 0x6b41ae803504c6 0xf9429c83450816)) (q (w 0x1a603480fc82c7 0x2e426d843f02c5 0xb7207ec52b04e2 0x3e42ab80dd00e2) (w 0x10d207cc217067e 0x3e417d85130106 0x138c26c84ed0946 0x111420d84e109ca))))))) (q (q (q (q (q (q (w 0x17fa07cc1fb0632 0x7ec288831f021a 0x3e610b812901f2 0x20c138842f0a61) (w 0xfd407c852f0a1e 0x4a41f283cb04c6 0x2f431d82270816 0x186c0df40f987ea)) (q (w 0x12dc24e82b88253 0xd407c80fc82c7 0x2e630180b909b6 0xa840c48465076d) (w 0x107425e817703ea 0x13bc20b841b06be 0x13ac26c84df0972 0x102c31184a9095a))) (q (q (w 0x12d207cc3450632 0x38a07ec2850812 0x67411d417780a2 0x8a621d82f28323) (w 0x81205cc0b90a49 0x18cc05c42058416 0x16440e040b987ea 0xae619184708543)) (q (w 0x7821dbc11702ed 0x68c1024409817a 0xb72217c247048a 0xddc1cf443b8646) (w 0x10a42e2443f87ea 0xd3c17b444587ce 0x160c16e446585aa 0x8440b944718aaa)))) (q (q (q (w 0xac41dd4207840e 0xecc1da85c28563 0xcd415f8370876b 0x11ce023809486e3) (w 0x120e070801501b9 0x814112818b048d 0x69c11242478416 0x662122c2450492)) (q (w 0x91c11281a300b6 0x16e122820b040a 0x7b20acc15903bd 0xf6c0e5419981d6) (w 0x7ac00141df8792 0x7440c781e283d7 0x67427b418f836a 0x7462438484836b))) (q (q (w 0x10ea0bdc18f02f5 0xb1c238418f8106 0xa14305848a83db 0x10ec2a9420b84a2) (w 0xfdc2f542478a32 0xc261f783088493 0x10221d6c3e90759 0xfbc12f43db87f2)) (q (w 0x916092824484bf 0xa02dc12500b5 0x10c400143e9886e 0x19622380648007) (w 0x7a20b7c45f02dd 0x125c14241e988fa 0x10c624c82848813 0xdd2142c49b0509))))) (q (q (q (q (w 0x134c1e143758986 0xf0e26a83c2886f 0x7a2032c4e300c9 0x138c21b41e989c6) (w 0x10ee2608450886f 0x5ba001c4dd0005 0x13741ba416f89ba 0x111e26b849086eb)) (q (w 0x1232228c4d7098d 0x1334204445f899a 0xfa625b83e88813 0xa02218c4b70861) (w 0xff41cf447184ae 0x11ec0eb447d82ae 0x22243c4f3090b 0x15b42aa448b85a6))) (q (q (w 0xb2c1648212891b 0x12842ed81c08427 0x133c21a42c98b9e 0x69c0d181728597) (w 0x69e05684328347 0x7820d9c1b303ad 0x12460668435844e 0x12842ba855705b9)) (q (w 0x125e1b084bb0972 0x69a137c26f04f5 0x32c2d441a7815e 0x32e06585d28933) (w 0x107a24dc3f30af5 0x84a0c0c1810306 0x127616e82e1049a 0x83e107820d0a35)))) (q (q (q (w 0x8da251c411083d 0x163411b44a983a2 0x12be2058564895b 0x125225ac585046d) (w 0x8121a1c3470686 0x91402d842f032a 0xa2202dc4f7024a 0x157c0eb420584d6)) (q (w 0x24c004424588fe 0x10be167849a868f 0x9f224dc3a30aa1 0x56a25bc29504c2) (w 0x56e1cf83990326 0x130613f801904f1 0x76a261c26104f1 0x24c17444c78abe))) (q (q (w 0x133e2c982dc899b 0xfdc31944d386c2 0x9cc06782f889ab 0xd842c3841c89af) (w 0x566116815889b3 0x136e127807f05c1 0x189226ec1fb0831 0xaec1b744e1821a)) (q (w 0x10dc27644e386ae 0x13be212858889d7 0x38a287c2af04ed 0xbba04dc0470136) (w 0x2fc2cf4513867e 0x12e42ae82f08a37 0x14b61de82f08a4f 0x100a293c52706c1)))))) (q (q (q (q (q (w 0x382201c3e1084e 0xe408f85458176 0x155e06180e08073 0x15ee06e802b01c5) (w 0x1226216848904a1 0xe6a108c2110485 0xbf22c1c3990172 0x183c1b04585859e)) (q (w 0xfd41bb858286c3 0x162616782e28b0f 0x49609281a30485 0x149a2c6c25705c5) (w 0xb361888341059a 0xc0e180830305b9 0x7021a0c0b105e5 0x8740eb4593835a))) (q (q (w 0xb8c00e82e68b53 0x2522e9c3e50b8b 0x1f43104095808a 0xd1410e856c8bb7) (w 0x17ee1d885868bf3 0x702270c34509c1 0x96417245fd8ba2 0x4342f345ff8146)) (q (w 0xb0c1b545e783f2 0x183e12b82e88c17 0x50a30dc0830381 0xfec2cb462582fa) (w 0x130e26084c28b2f 0xbf2242c4850961 0xbea157c2fb055e 0x47c06d463b87ee)))) (q (q (q (w 0x134423481c081b7 0x190e1e985ea8c7b 0x8da322c4e70be5 0x67411c4647848a) (w 0x19261f381cc8473 0x10da325c429080d 0xcc17d4437835a 0xf842d3464d85ee)) (q (w 0xfdc167864c8c9f 0xaac16a82888c9b 0x9fc14a82fd05f2 0xa56016803107ee) (w 0xdb2018c03105f9 0x5342e542ab823a 0x172e1a285ac85fb 0x183a328c0710381))) (q (q (w 0x264315460f87de 0xfc2a243eb87d6 0x18ae15f836a8a8b 0xb9a329c25705c9) (w 0xb4c307465585a6 0xd5e1ab836a8caf 0x2c42d4c1ad0b51 0x5fe0bf83ae8cb3)) (q (w 0xfdc0ad8295073d 0x95c13c415b84e2 0xebe12b8588852b 0x196e16a835905f5) (w 0xe1a16ac2d505f5 0xf2c1ec838b0c4a 0x195e04786568c4b 0x30432ec03f01c1))))) (q (q (q (q (w 0x197e1fc86368183 0x17aa330c12b01b9 0x144070466387f2 0x199e2b881d88ccb) (w 0x72a0c6c18d0775 0x16e2334c13f036e 0xc0414241a18342 0x2140f545b98526)) (q (w 0x19c034407980f2 0xaec15f828880d3 0x146419e853c810b 0xa22335c07b0102) (w 0xeba197c33b065e 0x80c2f443af87de 0x80420d45e98816 0x168e19885a28cdb))) (q (q (w 0x37214ec29d04d1 0xfe4319466f8246 0x16862d082f08ce3 0xbc201bc03701b1) (w 0xb3c307461f8c3e 0xc261ec83088ce7 0x11de10e8477083d 0x19d620583450839)) (q (w 0xe1a2b9c3190ae5 0xd141af46778532 0x17261f285c88cf3 0x160a31dc2cf0c75) (w 0xff40ac458387ea 0xff61f7858c82b3 0x19a22c6c3f70b3d 0xf441d0459f87e2)))) (q (q (q (w 0x7425b439d873a 0xc5c142401d84fa 0x4dc0e14317861e 0x19a62e881c68743) (w 0x199e2af855d0ccd 0x15ae069856b0aa9 0xb6a053c0a7068d 0x7ac24482850626)) (q (w 0xc8414882da868f 0x21a148c5630942 0x22043c42d0892 0x2d4043467b816e) (w 0x8d2043c0b10166 0x91610e81ad048a 0x19f6015802f05f1 0x11961fd827108c9))) (q (q (w 0x19fe20783490839 0x1a061a4834b0b85 0x15422c6c0cd0b19 0x11740a946838766) (w 0x1440b5445d87d2 0x12a625484f28d0b 0xbea343c0b10ad5 0x1a2616b83ff0192)) (q (w 0x592345c1330385 0x184200bc169002e 0xfe40ee81e102aa 0xc8c041864082ab) (w 0x186a0f0c5630b9e 0x5413d461183f2 0x75a13dc25905ca 0x9a230dc1ad0162)))))))) (q (q (q (q (q (q (q (w 0x38a134c495088e 0x1832223c0e100ce 0xfdc31b4641829a 0x1a3e05886668d1b) (w 0xd02348c0b105e9 0x21a0ecc1d90782 0xbd2008c2db0022 0x14da043c3450bf2)) (q (w 0x15f216dc04d017a 0xcc13b42f5817a 0x14de2ca82348783 0x5441d980790b71) (w 0x16ac0e084190be6 0x173c2b1860d083e 0x11fc240855f0aea 0x102c10e81ad046a))) (q (q (w 0xc64236407983f6 0xd0e219834282a3 0x72e1e283d50395 0x108a018c0350061) (w 0x8742fc8571090e 0x101a2cac3450162 0xe54302422f845e 0xd142fc80870ae2)) (q (w 0x21e058821d0b2a 0x121a2d5c1ad0251 0x16b4243c56d0ae2 0x6fa2b6c21d0162) (w 0xd1434845718266 0x1a4619084168b73 0x762313c31f0c4d 0x9605880250046)))) (q (q (q (w 0x7660a9816f08b5 0x1a4e10f821b08c5 0x6fa148c2c70521 0x110c11a860d02c2) (w 0x8e20b0c1d108f6 0x12cc1934115822a 0xa7417741d18812 0xa761d484188473)) (q (w 0x82a204c21d083d 0xbcc06a82a3001a 0xb7c14785550606 0x71a006c2c705ba) (w 0xa72105c1f7026a 0x103c14241fd83fa 0xa762118421054a 0x942111c22308c1))) (q (q (w 0xa3c19384b308be 0xc84189849484a3 0x118420984d0854b 0xb7c14784888607) (w 0x2cc0d9428f85ba 0x14d408d85188367 0x8940d08242864f 0x104e1e285b6881f)) (q (w 0x14921b7c2c306dd 0x13ea22fc5090102 0x118628584f90106 0x122608b81230a29) (w 0x8ae116822b02e5 0x6fa0d2c1a50421 0x103a108c1f7026a 0x3de07b80eb81d6))))) (q (q (q (q (w 0x90c14d81a900a9 0x3ac11280f701ea 0x3ae0c3815280ab 0x8d207ac175037d) (w 0x51c0b240f78302 0x3ac2114017802e 0x2f433740eb8c1a 0x5d6158839a82cb)) (q (w 0x60628a807d0a05 0xb1c270831b099d 0x28409d8054844b 0x11342b44055841a) (w 0x742050c2c705be 0x17e42aa413b849a 0x8b605881d1868a 0x128421d84390019))) (q (q (w 0x5ca006c47508f2 0x8242cf81df075a 0x1440b3816b0316 0x2ec2be4173827e) (w 0x98414041df807a 0x7401a815c8413 0x1a140b381cf0316 0x10141fa83d500a2)) (q (w 0xaa4104403587ce 0x75a0e7c4b7050e 0x41c050420988ea 0x13ac25140a180fa) (w 0x35211ac4110362 0xa40ed4025804a 0x98619c82aa8053 0xa6e19583350511)))) (q (q (q (w 0x3da155c1370b39 0x5640ba40f7843e 0xaa413b415988fa 0xe720bac27d0502) (w 0x8ac0aa421f8762 0x8ae1db850c82ab 0x184213bc0830449 0xcae0d686170ba2)) (q (w 0x5ac0b3818b02b9 0x89c0d2815482bb 0x15dc2e541558236 0x8e41af418b8be6) (w 0x8e61318512834b 0x7b219ac0b10c59 0xe760588339868a 0xb7a10fc263043d))) (q (q (w 0x12840e1828f0026 0x115422c428f8b9e 0x7c409c830f01ce 0x4059806503ee) (w 0xa3c0e081c305ba 0xcac0d685cf0942 0x1740314001858e 0xb7c09d82dc80bb)) (q (w 0x1962e784a10c22 0xb7c16e801304a1 0x173c25086110386 0x6b416381d708ea) (w 0x39e12782aa8027 0xc0a09cc4850aa9 0x8440d28373029e 0x110c2ae84bb03aa)))))) (q (q (q (q (q (w 0x129c24f84a108f6 0xe54075413b835a 0x15742ba86230846 0x11ec001861308b6) (w 0x1674253849f026e 0x2d410e82c705be 0xb72075c1d10166 0x194104413b8276)) (q (w 0xb1c1a58349043a 0x8740094065835a 0x110c2ad40138692 0x155409c82330962) (w 0x2c40d680810d0e 0x5ae027816a8273 0x1772009c0650025 0x1414147858709da))) (q (q (w 0x6961f085be80cb 0x123c18b813b0509 0xc0f58433049a 0xd1416380e701d6) (w 0x74405980b5043a 0x52413186288007 0x40209dc39b0732 0x4061dc82b5056e)) (q (w 0x6540cb80fb087d 0x3ee08083bb0326 0xda06bc11101ad 0x72429a41018222) (w 0x2d40a5861e832b 0x15d414e835a8297 0x70c0f584690aba 0x2cc0d682c701ce)))) (q (q (q (w 0x39e1a2821d091a 0x65e2a383a30a91 0x87430885910c81 0x13a42ec41c3835a) (w 0x75610e85e1046e 0x87a0f5c1070a29 0x86c1da41f78292 0x153a104c421083a)) (q (w 0x87e249821b8936 0x39e141838301cd 0x154210fc21f0a3d 0x13b432084230bf6) (w 0x52c059828f08ea 0x14ac0d6821d03a2 0xdec0ca82c70cbe 0x3ec2c3414b868a))) (q (q (w 0x152c0a5851e81f7 0x16cc320414b884a 0x3ec27b8551022a 0x8740e880ab01b6) (w 0x146432f852b022e 0x8c4176851f08be 0x10940ca808300e2 0x101c212854b0296)) (q (w 0xdc42b740db843e 0x3ee271829b06da 0x184206dc0db0a49 0x14dc0e34115835a) (w 0x87e1fb84ee8297 0x8d2097c12f0c15 0x84c1a342338442 0x7341ee82e68427))))) (q (q (q (q (w 0x85405283ed067a 0x78610181e0839b 0x186202ac11b00a9 0x104a08dc3e1084a) (w 0x9a204bc215012e 0x112c1a4855f0052 0x15a434382a3049a 0x87408385db0142)) (q (w 0x46c2a540298162 0x14ac0ca80b103a2 0x2c40e881968143 0x15340148516832f) (w 0x98419f848c8053 0x8560588195043a 0x41c19f836f09e9 0x15a42aa8103021e))) (q (q (w 0x76c23c843b0872 0x109410a8029029a 0x2c40ca821d032e 0x53400681da8053) (w 0x2c40e8821d0a92 0xa42c0837b032a 0x1462014c52b0142 0x18cc04b854b044a)) (q (w 0x65420384250a12 0x36c0d28029012f 0x69429540298a3e 0x74400981388143) (w 0xe4c26340138162 0x40c2b486210896 0x109408d852301f6 0x2c40e880130a42)))) (q (q (q (w 0x4e0ca821d082a 0xd1400180e701d5 0x141a001c1d1016a 0x194306835b0726) (w 0xc00084750956 0x6b410e815f058e 0x74405980b5068a 0x199408b85188003)) (q (w 0x74413b80ab0002 0xe41624001832a 0x101c212854a8007 0xa405080130002) (w 0x7442a540018a4a 0x25c2c080b1032a 0x16f2000c0010142 0xa603880138baa))) (q (q (w 0x13e41a2831b0a4d 0x1c42ea82c70052 0x43408984f88053 0x2ac0c0802900cb) (w 0x1c41fc817b0baa 0x36c0ca83e10002 0x654116852a8053 0xa6014854b0a12)) (q (w 0x40c0da838f0b5d 0x37c06e82fd009a 0xd140e880ab0aa2 0x1c4295851f043a) (w 0x42a581950926 0xa62c081a50052 0x122204bc45f0001 0x654041822b03a2))))))) (q (q (q (q (q (q (w 0x5dc1f0840507f2 0xa402880df0156 0x149404b800100e2 0x14ac0098508812f) (w 0x4e04b800100e2 0x654284822d0a95 0xf0425b40138026 0x37c01a813d039e)) (q (w 0x124c02881730b82 0xb6417681bd082a 0x25c00080710052 0xd5a000c5810026) (w 0x14428440138576 0x24416985cc8053 0x25e00d82e4806b 0x1682050c4f105dd))) (q (q (w 0x15d42dc866703ee 0x2ce1a280b10aba 0x22206dc25d0511 0x182044c42d0892) (w 0x14dc2b8405780ae 0x39e0d6857080c3 0x35a075c08f0011 0x19c05440d78162)) (q (w 0x4e6150861a81f7 0x49209ec1b90249 0x5ce10b8125836e 0x172075c09d01d5) (w 0x29402a405d857a 0x104024800880ab 0x126096860a8083 0x4a20bdc1a90c5d)))) (q (q (q (w 0x14b20c0c1f9021a 0xd1405880870bf2 0x65610e85aa810f 0x38c06e80430cf5) (w 0x10e08f803901d6 0x4dc0b781f1037d 0x8440a9845d08b6 0x18340d981d7016a)) (q (w 0x2d60d6847b0886 0x47e1ff85c70b7d 0x5520a9c3cb05ed 0x80c2b24197819a) (w 0xc5404441a5863e 0x2262198495054a 0x6661e783d50331 0x20e04185fd031d))) (q (q (w 0x63e1e283d10c11 0x6ce1a9826b05ed 0x135c34484c10011 0x6de1a982bb04d6) (w 0x9fa0a9c3c502a5 0x32400441b98cfa 0x8424e40c9819e 0x8626d80d301b2)) (q (w 0x3742bd80470cf5 0x43c0c840cf81c6 0x3660d6813881a7 0x18aa07ec0fd0699) (w 0x10ac30c4139866e 0x6fe30083408323 0xda0e7c33305c9 0x2fc2eb4037821e))))) (q (q (q (q (w 0x6b40fd864683e3 0xe640c983ba83ef 0xf8c3044193873e 0x8561fa81928423) (w 0xba2112c6770c11 0xec02b409d813a 0xb1c0df855a80af 0x8ae13684c2837f)) (q (w 0x173c2b1863f0ae1 0x20e1018082845b 0xb8c2e282570289 0x7e00f8096846b) (w 0xf9411a82570c49 0x4a200fc01f028a 0xad417b409783f6 0x1332094c3fb0732))) (q (q (w 0x9a20a2c2d307e6 0x42c11d42358546 0xd3c16a423b83fe 0x59c018815c849b) (w 0x27612c809c8063 0x95c30783d90715 0x73e04c81ce849f 0x6b4083807b0c39)) (q (w 0x16b4153841e84a3 0x1dc01385750112 0x191c192847f001e 0x10f411b80970c3a) (w 0x94420581ad0bc2 0x122a007c1ff043a 0x15ec07182e70032 0x660958333039e)))) (q (q (q (w 0x8aa044c345095d 0xe640c98287055a 0x168c12b8210812f 0x73e1e983d107c6) (w 0x12da115c08b0cc1 0x1405442378132 0x9461e48602800b 0x96618c82c709a5)) (q (w 0x160c12ec3c90809 0xfe4248426187ea 0x5e0b8801684d3 0x56a0b8c4870979) (w 0xf7a136c6190792 0x19c03582fb060e 0x5d612d817480d7 0x2fe1fb80bf05a9))) (q (q (w 0x183c12b83d90421 0x18ec03380088423 0x61c231425b8c9a 0x160038004830f) (w 0x1722003c3e505c5 0x96e16785d304b6 0x10c20d2c40b0349 0x106c1a586930526)) (q (w 0x19fc2cc841f0832 0x11a4221857509ce 0xb0402b42778816 0x97e12f800880af) (w 0x50612f81410011 0x14642a182c70105 0x91a12fc53d0aa6 0x8ea123c53d08c2)))))) (q (q (q (q (q (w 0x6242cc419d833a 0x19a416f4189897a 0x2c411481da8477 0xd6405f4229858e) (w 0x9fe1fc8434817f 0xe62062c0c5023d 0xf94127411f87ea 0x4a613a8128849f)) (q (w 0x15a04bc3f5012d 0x12a4204405380a6 0x195202bc107043a 0x8d417840918122) (w 0x5aa11ac0b10682 0xec4204416b8352 0x73c31b42758736 0xa1609c82048507))) (q (q (w 0x3b6076832d0615 0xa3e168832907f9 0x15e214dc22707b5 0x10ac203429d88e6) (w 0x30e061865c8543 0x220c4c3450311 0x38423984470066 0x7cc0d886468067)) (q (w 0x157431a81d683e7 0xf340ac41d78abe 0xfe40ab85bf0792 0x4a6094819282af) (w 0x7e003801f0611 0x59c0bc801b028d 0x6e00e80b902d2 0x105a00ec4150541)))) (q (q (q (w 0x51e18e835f051a 0x56628c807d0a11 0x59e2888319041d 0x59c18f831b0a7d) (w 0x14e08c805282cf 0x25c2a1826301f1 0x180c29e83c902b6 0x57c1d185510bda)) (q (w 0x109c2a984290a96 0x5a207cc37b080e 0x38c04b82410172 0x17b4301801b0792) (w 0x4c405d815c8037 0x17a42738443038a 0x2e629581ad0406 0x14642398033046d))) (q (q (w 0x5dc33280710172 0x3e428f80290036 0x152c0de80d106f6 0x101c21385530852) (w 0x2dc037401b8242 0x11cc2a280090116 0x6b432880dc8053 0x2402381748067)) (q (w 0x110c2a28033016e 0x146410185e909ce 0x1a341e983d50052 0x6c2a786370c72) (w 0x109c2a585530242 0x6e29584070852 0x152a014c5450cf5 0x372019c4070852))))) (q (q (q (q (w 0x1514004808d0052 0x6e00d85250136 0x6a014c4d50a85 0x6ec14d401b8242) (w 0x48406084830012 0x6e00d80bd0036 0x9fa023c6710a49 0x56419c406f8156)) (q (w 0x154c18c85090162 0x5cc32440b98002 0x44403884f702e2 0xc641a2852703da) (w 0xa405dc2c70162 0x3e60e485530066 0xb1c316810500b5 0x111421485430162))) (q (q (w 0x166c010854e80b7 0x1394346829f08a6 0x150c1b1856509ce 0x152c05c81090836) (w 0x14640ac832300b6 0x102c07c81ef041a 0x142429281c90aa6 0x83409286488043)) (q (w 0x13dc3138519014a 0x1a3c22584b901ae 0xe542dc405b829a 0x136425c855d0d1e) (w 0x1464084831f0c4e 0x85c02d851f00aa 0xd14058840b02e2 0x17b42a884d50a86)))) (q (q (q (w 0xcc02ac1c90aa6 0x142429580210a7a 0x8600d85250ce2 0x126a02dc3a30a9d) (w 0xf241e6826902b6 0x147c346854f0b4e 0x19e40b184628173 0x11a42ba81890cda)) (q (w 0x12fc2058345028e 0x35e22184e708de 0x106431b83a90a9d 0xc442e182010332) (w 0x14f42f6868301ae 0x90c0d181e70ae6 0x19d42108147042e 0x2e42a183450312))) (q (q (w 0x16c423485750816 0x139c2f48519097e 0x101c21385530886 0x152c28f810109ee) (w 0x8400d85090c96 0x3fa05cc46f0876 0x3c414482e7060a 0x17c16082bd01e6)) (q (w 0x2401d805900c6 0x14f41f285ff0122 0x8f420d830d0632 0x2e40f78207047e) (w 0x139c2f485190816 0x101c21385530886 0x152c28f810109ee 0x8400d85090c96))))))))) (q (q (q (q (q (q (q (q (w 0x14f201dc46f0876 0x84402d40598bd6 0x14f42f685ef0aa2 0x146401d80710102) (w 0x154c22184e70bd2 0x152c203851f084e 0x8400d85090c96 0x17e331853c8077)) (q (w 0x95c00f833b031d 0x6f41d1854f0c6e 0x17b42a884270a3e 0x7e01084070a7a) (w 0x6ac29582690a85 0xc7c2f185930112 0x102c03d81090406 0x1a2c0d5826880c7))) (q (q (w 0x246040868d0a9e 0x1bc113813d09ed 0xd1412c81ed0222 0xb2c0f780910a86) (w 0x150a037c0810632 0x1a2c2a7868d073a 0xc64037852b035a 0x18c28c801f0102)) (q (w 0x152c284851f0076 0x192c20384270aa6 0x16200fc0210036 0x68408881990ad6) (w 0x7bc0bd824309ee 0xed201dc0b10b26 0xb342b384d90402 0x1661a2840b0aca)))) (q (q (q (w 0x13dc02781a900b9 0xc3419780590222 0xf4c10882e70a9e 0x17ac2f685510bde) (w 0x1c4040853d07ca 0x5c410b82210076 0x109c2a983450162 0x125c0d382228077)) (q (w 0x13e18c808103ca 0x9c406380410061 0x13c19f815305f6 0x7d40b584f70222) (w 0x156c1d08131026a 0x14f41e58081094a 0x1a3412484050a9e 0x6b401d854307ee))) (q (q (w 0xc621385530a56 0xee1a281970a85 0x2ac06681ed0a85 0x20418c803b02aa) (w 0xee1fc85eb0a7a 0x20418c838105c1 0x1a34124854f0a7a 0xe542a840418816)) (q (w 0x150c059868f0b72 0x15d42ae85990082 0xd140208542809f 0x110c2d884e7009e) (w 0x14ac018846908de 0xc621385530076 0x14ac01dc3cd04d1 0x110c1fb8593080a))))) (q (q (q (q (w 0xc7c04484e70a86 0x1ec08482030bd2 0x154c00f80310a32 0x192c2a58407084e) (w 0x7e010801b0a12 0x8604083190739 0x222018c34504b1 0x154c0f7820d02ce)) (q (w 0x149c1de83608083 0x10405d404f868a 0x15429e80010aa6 0x1424081864b0a96) (w 0xa6014801b003e 0xa601486710a55 0x20400080310aa5 0x142400f805f0206))) (q (q (w 0xc601485250036 0x7c01881270a95 0x150c01d85be8063 0xae419340318062) (w 0x924201853d0aa6 0xee0d6823107ee 0x154c1a281a5064d 0x101c0818231084e)) (q (w 0x192c2a5803b0a86 0xa429280310a56 0x9740ad401f803e 0xd44076402987ee) (w 0xee19885ba8063 0x106016802b03b9 0x15cc24f85750ce9 0x154c0a8853c80ab)))) (q (q (q (w 0xefc26e40598a12 0x18e2c784dc80bb 0x1492037c1570a55 0x1740e0407b8c66) (w 0x246318852480bb 0x1c410b81b50295 0xbd40b283db009a 0x153c0998603079a)) (q (w 0x1494325853503f6 0x9e2026c11b0aa6 0x4b4161836b0472 0x91c16e84f7061a) (w 0x157421d85b1006e 0x8ec234846f0496 0x134284845f038e 0x14f42a78133058e))) (q (q (w 0x1494325853503f6 0x322026c11b0aa6 0xf6415f85970982 0x11940db80970512) (w 0x147c026854304e2 0x1bc31c86310cc6 0x17b429e404d8a56 0x16205cc0010167)) (q (w 0x14d205dc0d10bda 0x152c05d80c9803e 0x2e402686310a4a 0xc6411684ec8177) (w 0x85c1a2853d097a 0x7ec2a583db0bda 0x142400f85530a6a 0x149428f854f0176)))))) (q (q (q (q (q (w 0x2e4295804d0c62 0x180a037c63900de 0x162037c06f079a 0x152c2f68271018a) (w 0x14ac02686310a4a 0x124c29a806f0a86 0xcf42e4404d803e 0xf24138809680b3)) (q (w 0x34a037c5ed0c06 0x14c204bc0810b6a 0x1560a8808100aa 0x157421d80250469) (w 0x11bc19083130abe 0x2042ad846d08d2 0x154c0fd82c70162 0xf942c440258002))) (q (q (w 0x2ee10c81f28173 0x9d2062c5ed09fd 0x17d426f81490aea 0x1ba068c40b0be6) (w 0x6b4041406f8c72 0x2dc1154083809a 0x4ac04a81df0012 0x3dc05a40958a32)) (q (w 0x10dc1e1848109da 0x102c0fd82c7035a 0x18c30340b5843a 0x102c05a837f06fa) (w 0x13b42d6406383f6 0xdd415284370696 0xddc262845101a2 0x18c28280b5874a)))) (q (q (q (w 0x25427e81fb0816 0x57c1fa838d0106 0x1343188525035a 0x7c2a180b3058e) (w 0x18c05a85468107 0xfd41c681ad03f6 0x102c163804d02be 0x20c2a0853300f6)) (q (w 0x18e00f80b307ea 0x18c041c4930aa5 0x180c1f0822e80c7 0x15ca031c063003e) (w 0x7ec25081d10022 0xb1c2e5818b09da 0xe5c00b40118632 0x9840c982b1031a))) (q (q (w 0x18e0378062802f 0xcc026821d0a69 0x2560d6816080df 0x5b40cd80610755) (w 0xa9c21884cb0992 0x16b420f83010526 0x139c27985f30832 0x14940d68061812a)) (q (w 0x1bc1fa838d0c66 0x102c02680630a3a 0x1ea059c0330a66 0x14cc1fa80b303f6) (w 0x182041c0830066 0xe340fd81ad0816 0x20c08d8553009a 0x1ec031851f00de))))) (q (q (q (q (w 0xce019853507ea 0x18602681d304d9 0x4342f6801109fd 0x1be0648033009a) (w 0x13406480110065 0x324019831901d2 0x140403780c5009a 0x153c1f181908023)) (q (w 0x324118803306ba 0x1c4067406f882a 0x39c18c81170882 0x105428f853d04be) (w 0xf9429281fb035a 0x18c026860307ce 0x1bc00880c90066 0x18c21580608023))) (q (q (w 0x324118803306ba 0x18542a98011082a 0x1fc109401187ea 0x94299403380ea) (w 0x14ba012c53b0a82 0x13402a85390b2a 0x24424985530022 0x130c156821480ab)) (q (w 0x18e430183e5023e 0x2c4163813a80c3 0xfd42c185410a76 0x440268091035a) (w 0x61401181d880c7 0x110c1eb80d50d16 0x7d4258847b08a6 0x6fc17986290402)))) (q (q (q (w 0x14ec0588081058e 0x8e0d685410a8e 0x18c1d8823100a9 0x18c00f852e80c7) (w 0x124c2a980230042 0x24431c826304e2 0x861c6804d0022 0x14e40a8801f0a61)) (q (w 0x9c42a980230042 0x180c1f2806104c6 0x440268091071a 0x8e12886390926) (w 0xfd430183c9002d 0xa1c31c8091037a 0x11dc2d440178046 0xf9401040618816))) (q (q (w 0xa1c2a08603042a 0x85200bc0170046 0x8c143801704e2 0x17ac012401784a2) (w 0x74c1fa838d0052 0x5c0488011009a 0xec402a4021803e 0x7c01485eb04c2)) (q (w 0x74c1fa80170042 0x20429e4017809a 0x8740fd801101b2 0x13404884930aa6) (w 0x462f685350a86 0x180c1e483cb0251 0x192c1fa801104e2 0x3d420c4011802e))))))) (q (q (q (q (q (q (w 0x31c17d40178402 0x8740fb402185ae 0xa3c04282808047 0xb3c0d9402584ae) (w 0x53c0ed402987ee 0x1560528524809b 0x10f2031c4d50a49 0x6f4054406f83f6)) (q (w 0x1ee046852480eb 0x149203fc0930a49 0xfc4292408387e6 0x24609f8524811b) (w 0x1492049c1bd0285 0x26c29240a58afe 0x2a621785248137 0x1492053c0a70a49))) (q (q (w 0x6f423040b38396 0x2de0de845e816b 0x3ea062c1cd0a49 0x51429240c7837a) (w 0x3460a08524819f 0x3f2002c1bd0009 0x102c20f84bd054e 0x3441ec860e81ab)) (q (w 0x9e4140802f014e 0x158c02e402f819e 0x54004405d8b9e 0x9432982d3000a) (w 0xd3c12d400587fa 0x19c0dc8008804b 0x9ac13d83c505ce 0xbfc15d83530366)))) (q (q (q (w 0x941444067859e 0x94c003402580ce 0xa22012c2cf004a 0x9419883290052) (w 0xa60008552804b 0x19e0d681f90c8d 0x29e32b855908e1 0x9f414c82a90511)) (q (w 0xf6412b83ef070e 0x29c32b855905a2 0x2141378288814f 0xff412b828f0662) (w 0x27432b8009007e 0xa067c3ef014e 0x195c00480cf0552 0xff414b83ef013a))) (q (q (w 0x2401f827d014e 0x29c1f7809d0cae 0x2401f828104ae 0xfbc04e82570cae) (w 0x80c0444003814e 0x2261688288807f 0x2201fc31f007d 0x1fe33980a900fe)) (q (w 0xcd204ec1f908d5 0xc8c163807d020e 0x24428f407d8052 0xf601e851e8123) (w 0x35200cc0990031 0x7ac28140998aea 0xa44014406580ca 0x1ae036806a814f))))) (q (q (q (q (w 0x147a02ec1fb00b9 0x14428f404b8096 0x116022851e80a3 0xe1c0be815f0125) (w 0xac2c2406d8716 0xf44112402b84e6 0x20c12b8637005e 0xc541d483b4805f)) (q (w 0xf640364083864a 0xd4051800880db 0x1b4003403580b2 0x22003c3e504ae) (w 0x7a201ec03d008a 0x5bc072840d0362 0x1160cf846708ae 0x185202cc1fb0129))) (q (q (w 0xde4035406d87fe 0x11ac295406b8512 0x25611882a08127 0x152a051c64f06ba) (w 0xc3429e825b06aa 0x113c06940a98146 0x2642344037806e 0x33e051854a8133)) (q (w 0xfdc066824d0109 0x13da066c35506d6 0x4cc28480970092 0x1a342a7409783f6) (w 0x154c1868355012e 0x25e06780a90c9e 0xd540f880bf0509 0x25e06780970256)))) (q (q (q (w 0x14ac10e80990ab5 0x33417681fb0a12 0x111c0044099823a 0x4ac02884730186) (w 0xc8406780970132 0x2a432785530626 0x1aa04bc0a3061a 0x1d415783af04a6)) (q (w 0x17242e983e5018e 0xfdc00882cf0172 0x1b4294406b8a7a 0xc8c0fc855308d6) (w 0x19605a851500ca 0x196032821f0aa5 0x19404cc3230a31 0x25c051830d00d6))) (q (q (w 0x1ae124853a80cb 0xd4c1a780db00b5 0x154429e825b0172 0x155a054c06b0022) (w 0x23c0758367007a 0x14f412d85c90b16 0x1ae03580a907ee 0x145419186150aa5)) (q (w 0x2642a9408f87ee 0x194035808f043e 0x196051830d012e 0x9242a585f70aa5) (w 0x19429a864b0c9e 0x1ae2f2859280cb 0x38406e808b0079 0x1c433585c8807b)))))) (q (q (q (q (q (w 0x7ec02c86448117 0x32c01a4059843a 0x22c04981f90a32 0x154c0e983f7059e) (w 0x194064811300de 0x2c1458342806b 0x8417c8009040a 0x2b419f865b0932)) (q (w 0x158424b80ab015e 0x87401a853d016e 0x152c08983f700ca 0xa82005c5090192) (w 0x7c005852b00da 0x10141e5858c8017 0x102c05b806b0a56 0x13bc2a9853d03f6))) (q (q (w 0x194064800b004a 0x146c215400b87ee 0xf841e584070036 0x2e00583f7080a) (w 0x112010c3c705d5 0x173c2b18073002e 0x18423a80d90306 0x2c432c821d048a)) (q (w 0x5e20581fb035a 0x15d41f481870845 0x4d403b80270822 0x19c256847f026e) (w 0x179c0c0809d03aa 0x8740d6810d03f2 0xe407580e2804b 0xd602882f4804f)))) (q (q (q (w 0x9a01cc10b001d 0x2c2a140278096 0x1c4127854e808b 0x65404e80250262) (w 0x324295853d03f2 0x960228029068a 0x94025c10d0191 0x94014805e804b)) (q (w 0x12c022803f008a 0x1422012c54b0a32 0x187200dc5350036 0xb410b81e30356) (w 0x1c4075810b0082 0x2f4021816509ee 0xb61fc81f905ea 0x9401fc5810aa5))) (q (q (w 0x10e0e784008083 0x40c08380270a11 0x3e01c800f09ee 0x14f419185f10229) (w 0x104101852b001e 0xd4284400f8192 0x198c29e832308da 0x3240208025001e)) (q (w 0x44141821a801f 0x3c0208415004a 0x14ac0e1853c804f 0x32400880270aa2) (w 0x1a403a4027801e 0x84414482b3002a 0xda419882950502 0x10c002808506ca))))) (q (q (q (q (w 0x105402d828f04ae 0x1601680110aa2 0x14240ce82db09ed 0xc8c0f0846d0902) (w 0x3c01380050a7a 0x146401280410192 0x17ac1e983ea800b 0x1e2ff8006801f)) (q (w 0x5600880870aa1 0x54012c6630a55 0x3242a580290a7a 0x16a00ac00b0a86) (w 0x3c2844007800e 0x142a9853d002a 0xfc00585430052 0x324043852a801f))) (q (q (w 0x150c2a580158cc6 0x9e008800b0aa2 0x105401380950035 0xf9400c4027801e) (w 0xd2408780168033 0x5e058856d0046 0x198c00c852b0a12 0x150c00380c901de)) (q (w 0x2c01383330aa2 0x1e00780050022 0x105400cc0950191 0x143c13c4023801e) (w 0xd44144825500a6 0x71a013c2c30092 0x9dc02e82c9070a 0xc8410483b509da)))) (q (q (q (w 0x18f40d782cb0626 0xb1c20581fb06e6 0x82c2c781fc805b 0x2141b5833f005a) (w 0xf1c1e5854f0062 0x14ac1fc84050c6e 0x442a880ef002e 0x204165830d0816)) (q (w 0x14f406481fb023a 0x3c0058543000e 0x9a00bc023000a 0xdc2a784f70026) (w 0xc3408e80170746 0x20400885510596 0x1c29e80c903f6 0x1400780230016))) (q (q (w 0x142414e803c8017 0x8aa00bc5090256 0x30423980090bbe 0xcfc09740278256) (w 0x1e41868605036a 0x6b402c814d043a 0x154420580270a56 0x6c00b85090022)) (q (w 0x3c003853d0016 0x282002c023000a 0x1e1a583b304ca 0x8404480310511) (w 0x474199803b0026 0x9cc015827c8017 0x141fb825700fe 0x4e002802e801f)))))))) (q (q (q (q (q (w 0x1542001c0030a11 0x16042a58011002a 0x4c00785430006 0x3e0bf83888007) (w 0x14f401480630a85 0x62009c0050006 0x4e009841506ba 0x150a00ac00500c5)) (q (w 0x1402a40178052 0x6e002807a8033 0x292010c0050119 0x1404f4023800a) (w 0xae002809a804f 0x11a016c0050165 0x14062402f800a 0x1600280908063))) (q (q (w 0x15e4004801b01b9 0x2609185450056 0x4c2a5801b8a12 0x4e009854a8057) (w 0x3425080a70065 0x8a40ed826708ea 0xb2006c14d0162 0x18dc09c83d1001e)) (q (w 0xcfc006811d000a 0x1f42b68519000e 0x4010837b043a 0x102c0088551058e) (w 0x324001853d0052 0xac009868d0a86 0x150a000c65f0a56 0x190c0114003802a)))) (q (q (q (w 0x2ac02880de800b 0x434002830d009e 0x14240138519043a 0x5c2a980310a6a) (w 0x14d2002c00305da 0xc0028551010e 0xbb400b853d0022 0x5c29e80250006)) (q (w 0x1600e800305da 0x126a000c0010a9d 0x7c00280010022 0x6400540058a96) (w 0x2e1d38690800f 0x1692004c0090009 0x15d40eb81db072a 0xe3c114400d8abe))) (q (q (w 0x11ec026400f8722 0x102411984f30d02 0x137c0fe800b001e 0x8740588373001a) (w 0x15b416380010816 0x1604002400b8006 0x10f40418056801b 0x41c0ff80bb096a)) (q (w 0x420580110aa2 0x610e80030162 0x142400080070a31 0x1400685530012) (w 0x12000c0c9004a 0x442a8800b0036 0xc000853d0052 0x4017852a8003))))) (w 0x192 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2678442 : (runProg 5 (evenMask 217) (s2678442,get4 s2678442 0) p2678442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h60 h63 h64 h79 h92 h100 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2678442 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1518,(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u1 Z5 1)⟩,⟨Z475,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3615,Z475⟩,⟨(R u79 Z775 79),(R u37 Z2278 37),Z3930,(R u79 Z775 79)⟩,⟨(R u21 Z1131 21),(R u52 Z2553 52),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u63 Z1566 63),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u1 Z90 1)⟩,⟨Z502,(R u37 Z1961 37),Z3708,Z502⟩,⟨(R u79 Z809 79),Z2346,Z4041,(R u79 Z809 79)⟩,⟨Z1213,(R Z2645 u116 116),Z1213,Z1213⟩⟩,⟨⟨(R u100 Z177 100),Z1652,Z3337,(R u100 Z177 100)⟩,⟨Z546,(R u100 Z2050 100),Z3763,Z546⟩,⟨Z929,Z2383,Z4124,Z929⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z2928 57),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z401,(R Z1763 u97 97),Z3521,Z401⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z2143 u44 44) u58 58),Z3874,(R (R Z616 u92 92) u108 108)⟩,⟨Z990,(R (R Z2458 u44 44) u64 64),Z990,Z990⟩,⟨(R Z1390 u92 92),(R u124 (R u121 Z2973 121) 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1533,(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z481,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3632,Z481⟩,⟨Z790,(R u101 Z2317 101),(R (R Z3936 u56 56) u120 120),Z790⟩,⟨(R u21 Z1144 21),(R Z2589 u116 116),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1587 79),(R u124 Z3309 124),(R u1 Z104 1)⟩,⟨Z506,(R u101 Z1985 101),Z3716,Z506⟩,⟨Z815,Z2356,Z4056,Z815⟩,⟨Z1225,Z2771,Z1225,Z1225⟩⟩,⟨⟨(R u100 Z183 100),(R Z1658 u92 92),Z3412,(R u100 Z183 100)⟩,⟨Z554,(R u57 Z2070 57),Z3816,Z554⟩,⟨Z936,(R u63 Z2394 63),Z4134,Z936⟩,⟨(R Z1335 u92 92),(R u121 Z2932 121),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1788 u33 33) u36 36),Z3563,(R u65 Z437 65)⟩,⟨(R u79 Z645 79),(R Z2167 u108 108),Z3880,(R u79 Z645 79)⟩,⟨(R (R Z1040 u92 92) u116 116),Z2477,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1470,(R u121 Z2977 121),Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1540,(R u63 (R u57 Z3118 57) 63),(R u1 Z44 1)⟩,⟨Z492,(R u37 Z1911 37),Z3645,Z492⟩,⟨Z795,Z2332,Z3950,Z795⟩,⟨(R u85 Z1167 85),(R u52 Z2601 52),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1606,Z3319,(R u65 Z128 65)⟩,⟨Z522,(R u101 Z1996 101),Z3724,Z522⟩,⟨Z883,Z2366,Z4069,Z883⟩,⟨(R u57 Z1248 57),Z2806,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1735 u33 33) u36 36),Z3437,(R u100 Z187 100)⟩,⟨Z565,(R u121 Z2096 121),Z3833,Z565⟩,⟨Z956,(R u79 Z2412 79),(R (R Z4150 u56 56) u120 120),Z956⟩,⟨(R Z1340 u92 92),(R u121 Z2936 121),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨Z459,(R u100 Z1799 100),Z3570,Z459⟩,⟨Z705,(R (R Z2193 u44 44) u59 59),Z3885,Z705⟩,⟨(R u85 Z1060 85),(R Z2487 u108 108),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1501,(R u121 Z2981 121),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1554,(R (R Z3180 u58 58) u64 64),(R u65 Z65 65)⟩,⟨Z498,(R u101 Z1934 101),Z3668,Z498⟩,⟨(R u79 Z805 79),Z2341,(R (R Z3957 u56 56) u120 120),(R u79 Z805 79)⟩,⟨Z1180,(R Z2641 u116 116),Z1180,Z1180⟩⟩,⟨⟨Z172,(R (R Z1631 u28 28) u64 64),Z3327,Z172⟩,⟨Z541,(R (R Z2034 u36 36) u56 56),Z3758,Z541⟩,⟨(R Z906 u17 17),Z2371,Z4114,(R Z906 u17 17)⟩,⟨(R u121 Z1274 121),Z2851,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z332,(R u100 Z1753 100),Z3488,Z332⟩,⟨(R (R Z591 u28 28) u44 44),Z2117,Z3861,(R (R Z591 u28 28) u44 44)⟩,⟨Z980,(R u79 Z2421 79),Z980,Z980⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z2942 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z469,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3578,Z469⟩,⟨(R u79 Z760 79),(R Z2218 u108 108),Z3918,(R u79 Z760 79)⟩,⟨(R u85 Z1103 85),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1512,(R u124 (R u121 Z3029 121) 124),Z1512,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1519,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z478,(R u37 Z1873 37),Z3616,Z478⟩,⟨Z777,(R u37 Z2287 37),Z3931,Z777⟩,⟨(R u21 Z1133 21),(R u52 Z2557 52),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u63 Z1571 63),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u1 Z91 1)⟩,⟨Z503,(R u37 Z1969 37),Z3710,Z503⟩,⟨(R u79 Z810 79),Z2348,Z4043,(R u79 Z810 79)⟩,⟨Z1216,(R u52 Z2651 52),Z1216,Z1216⟩⟩,⟨⟨Z178,(R Z1653 u92 92),Z3339,Z178⟩,⟨Z547,(R u100 Z2055 100),Z3767,Z547⟩,⟨(R Z930 u81 81),(R u63 Z2385 63),(R (R Z4129 u56 56) u120 120),(R Z930 u81 81)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z404,Z1765,Z3524,Z404⟩,⟨(R (R Z617 u92 92) u108 108),(R Z2164 u108 108),Z3875,(R (R Z617 u92 92) u108 108)⟩,⟨Z1021,(R (R Z2461 u44 44) u64 64),Z1021,Z1021⟩,⟨(R Z1391 u92 92),(R u124 (R u121 Z2974 121) 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1537,(R u63 (R u57 Z3106 57) 63),Z35⟩,⟨Z486,Z1905,Z3635,Z486⟩,⟨Z791,Z2325,Z3944,Z791⟩,⟨(R u85 Z1156 85),(R Z2591 u116 116),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u79 Z1591 79),(R (R Z3314 u120 120) u127 127),(R u65 Z116 65)⟩,⟨Z512,(R u101 Z1986 101),Z3718,Z512⟩,⟨Z816,Z2358,(R (R Z4061 u56 56) u120 120),Z816⟩,⟨Z1235,(R (R Z2776 u53 53) u56 56),Z1235,Z1235⟩⟩,⟨⟨Z184,Z1712,Z3432,Z184⟩,⟨(R u79 Z556 79),(R u57 Z2074 57),Z3820,(R u79 Z556 79)⟩,⟨Z944,(R u63 Z2399 63),(R (R Z4137 u56 56) u120 120),Z944⟩,⟨(R Z1336 u92 92),(R u121 Z2933 121),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),(R u100 Z1796 100),Z3564,(R u65 Z440 65)⟩,⟨(R u79 Z647 79),(R Z2169 u108 108),Z3881,(R u79 Z647 79)⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z2483 u108 108),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u85 Z1487 85),(R u121 Z2978 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1544,(R u57 Z3124 57),(R u1 Z45 1)⟩,⟨Z495,(R u37 Z1913 37),Z3663,Z495⟩,⟨Z796,Z2335,Z3951,Z796⟩,⟨(R u85 Z1168 85),(R u52 Z2604 52),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1609,Z3321,(R u65 Z129 65)⟩,⟨Z528,(R u101 Z1997 101),Z3746,Z528⟩,⟨Z898,Z2368,Z4070,Z898⟩,⟨(R u57 Z1251 57),(R u63 Z2823 63),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z288,(R u100 Z1749 100),Z3439,Z288⟩,⟨(R (R Z588 u28 28) u44 44),(R u121 Z2100 121),Z3835,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z959 u17 17),Z2413,(R (R Z4163 u56 56) u120 120),(R Z959 u17 17)⟩,⟨Z1341,(R u121 Z2937 121),Z1341,Z1341⟩⟩,⟨⟨Z462,(R u100 Z1800 100),Z3572,Z462⟩,⟨Z714,(R (R Z2194 u44 44) u59 59),Z3886,Z714⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2490 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1504,(R u121 Z2982 121),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z1557 63),(R (R Z3181 u58 58) u64 64),(R u65 Z69 65)⟩,⟨Z499,(R u101 Z1940 101),Z3670,Z499⟩,⟨(R u79 Z806 79),Z2342,Z3959,(R u79 Z806 79)⟩,⟨Z1187,(R Z2642 u116 116),Z1187,Z1187⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1632 u28 28) u64 64),Z3328,(R u100 Z174 100)⟩,⟨(R u79 Z543 79),(R u100 Z2042 100),Z3759,(R u79 Z543 79)⟩,⟨Z920,Z2373,Z4115,Z920⟩,⟨(R u121 Z1277 121),(R (R (R Z2856 u117 117) u120 120) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1754 100),Z3500,(R u79 Z334 79)⟩,⟨(R Z613 u108 108),(R (R Z2138 u44 44) u58 58),Z3866,(R Z613 u108 108)⟩,⟨(R Z983 u81 81),(R Z2429 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z2943 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z471,(R (R u100 Z1866 100) u108 108),Z3579,Z471⟩,⟨(R u79 Z771 79),(R Z2219 u108 108),Z3923,(R u79 Z771 79)⟩,⟨(R u85 Z1107 85),Z2541,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1513,(R u121 Z3039 121),Z1513,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1527,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R u65 Z19 65)⟩,⟨Z479,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3619,Z479⟩,⟨Z788,(R u101 Z2313 101),Z3932,Z788⟩,⟨(R u21 Z1140 21),Z2560,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u79 Z1582 79),(R u124 Z3302 124),(R u1 Z92 1)⟩,⟨Z504,(R u37 Z1970 37),Z3713,Z504⟩,⟨(R u79 Z811 79),Z2349,(R (R Z4046 u56 56) u120 120),(R u79 Z811 79)⟩,⟨Z1219,(R (R (R u52 Z2669 52) u56 56) u60 60),Z1219,Z1219⟩⟩,⟨⟨Z181,(R Z1655 u92 92),Z3341,Z181⟩,⟨Z548,(R Z2061 u120 120),Z3794,Z548⟩,⟨(R Z933 u81 81),(R u63 Z2388 63),Z4131,(R Z933 u81 81)⟩,⟨(R Z1313 u58 58),(R u121 Z2930 121),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z429,Z1782,Z3525,Z429⟩,⟨(R (R Z640 u5 5) u15 15),(R Z2165 u108 108),Z3876,(R (R Z640 u5 5) u15 15)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2464,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R Z1392 u92 92),(R u124 (R u121 Z2975 121) 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1538,(R u57 Z3112 57),(R u1 Z39 1)⟩,⟨Z488,(R u37 Z1908 37),Z3637,Z488⟩,⟨Z793,Z2329,Z3945,Z793⟩,⟨(R u85 Z1159 85),Z2594,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1596 79),Z3317,(R u65 Z117 65)⟩,⟨Z515,(R u101 Z1987 101),Z3719,Z515⟩,⟨Z818,Z2359,Z4063,Z818⟩,⟨(R u57 Z1239 57),Z2797,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 Z185 100),Z1729,Z3433,(R u100 Z185 100)⟩,⟨(R u79 Z557 79),(R u57 Z2076 57),Z3823,(R u79 Z557 79)⟩,⟨Z945,(R Z2404 u15 15),Z4141,Z945⟩,⟨(R Z1337 u92 92),(R u121 Z2934 121),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R u100 Z1797 100),Z3566,(R u65 Z441 65)⟩,⟨(R u79 Z648 79),Z2170,Z3882,(R u79 Z648 79)⟩,⟨(R u21 Z1044 21),(R Z2484 u108 108),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1496,(R u121 Z2979 121),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1545,Z3158,(R u65 Z63 65)⟩,⟨Z496,(R u101 Z1932 101),Z3665,Z496⟩,⟨Z797,Z2339,Z3952,Z797⟩,⟨(R u85 Z1170 85),Z2613,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1628 u28 28) u64 64),Z3322,(R u65 Z130 65)⟩,⟨Z532,(R u101 Z1998 101),Z3752,Z532⟩,⟨Z901,Z2369,(R (R Z4075 u56 56) u120 120),Z901⟩,⟨(R u121 Z1265 121),(R u63 Z2824 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1750 100),Z3441,(R Z296 u69 69)⟩,⟨(R (R Z589 u28 28) u44 44),(R u121 Z2102 121),Z3841,(R (R Z589 u28 28) u44 44)⟩,⟨Z967,(R u79 Z2415 79),Z967,Z967⟩,⟨(R (R Z1363 u28 28) u59 59),(R u121 Z2938 121),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z463,Z1808,Z3574,Z463⟩,⟨Z718,(R (R Z2195 u44 44) u59 59),Z3896,Z718⟩,⟨(R u21 Z1083 21),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1507,(R u124 (R u121 Z3027 121) 124),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z1560 63),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z70 65)⟩,⟨Z500,(R u37 Z1959 37),Z3694,Z500⟩,⟨(R u79 Z807 79),Z2343,Z4025,(R u79 Z807 79)⟩,⟨Z1199,(R Z2643 u116 116),Z1199,Z1199⟩⟩,⟨⟨Z175,Z1636,Z3331,Z175⟩,⟨(R u79 Z544 79),(R u100 Z2044 100),Z3760,(R u79 Z544 79)⟩,⟨Z923,Z2374,(R (R Z4120 u56 56) u120 120),Z923⟩,⟨Z1288,(R u57 Z2924 57),Z1288,Z1288⟩⟩,⟨⟨(R u79 Z335 79),Z1755,Z3505,(R u79 Z335 79)⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z2140 u44 44) u58 58),Z3868,(R (R Z614 u92 92) u108 108)⟩,⟨(R Z988 u81 81),Z2435,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1388 u92 92),(R u121 Z2944 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z472,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3591,Z472⟩,⟨(R u79 Z772 79),(R Z2220 u108 108),Z3925,(R u79 Z772 79)⟩,⟨(R u85 Z1109 85),(R u52 Z2542 52),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1515,(R u121 Z3040 121),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1529,(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),(R u65 Z25 65)⟩,⟨Z480,(R u101 Z1889 101),Z3620,Z480⟩,⟨Z789,(R u101 Z2316 101),Z3933,Z789⟩,⟨(R u21 Z1142 21),(R Z2588 u116 116),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u79 Z1585 79),(R u124 Z3303 124),(R u1 Z102 1)⟩,⟨Z505,(R u37 Z1972 37),Z3715,Z505⟩,⟨(R u79 Z813 79),Z2353,Z4048,(R u79 Z813 79)⟩,⟨Z1222,Z2770,Z1222,Z1222⟩⟩,⟨⟨(R u100 Z182 100),(R Z1657 u92 92),Z3403,(R u100 Z182 100)⟩,⟨(R u79 Z551 79),(R u57 Z2067 57),Z3795,(R u79 Z551 79)⟩,⟨(R Z934 u81 81),(R u63 Z2390 63),Z4133,(R Z934 u81 81)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2931 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z1785,Z3546,(R u65 Z434 65)⟩,⟨(R (R Z642 u5 5) u15 15),(R Z2166 u108 108),Z3879,(R (R Z642 u5 5) u15 15)⟩,⟨(R (R Z1039 u92 92) u116 116),Z2471,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1447,(R u124 (R u121 Z2976 121) 124),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1539,(R u63 (R u57 Z3117 57) 63),(R u1 Z43 1)⟩,⟨Z489,(R u37 Z1910 37),Z3644,Z489⟩,⟨Z794,Z2330,Z3946,Z794⟩,⟨(R u85 Z1166 85),(R u52 Z2600 52),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1601 u127 127),Z3318,(R u65 Z118 65)⟩,⟨Z520,(R u101 Z1995 101),Z3722,Z520⟩,⟨Z821,Z2362,Z4068,Z821⟩,⟨(R u57 Z1242 57),(R (R Z2803 u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z186 100),Z1732,Z3434,(R u100 Z186 100)⟩,⟨Z558,(R u121 Z2093 121),Z3825,Z558⟩,⟨Z954,Z2409,(R (R Z4144 u56 56) u120 120),Z954⟩,⟨(R Z1338 u92 92),(R u121 Z2935 121),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨Z455,(R u100 Z1798 100),Z3569,Z455⟩,⟨Z671,(R (R Z2191 u44 44) u59 59),Z3883,Z671⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2486 u108 108),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1500,(R u121 Z2980 121),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,(R (R Z3179 u58 58) u64 64),(R u65 Z64 65)⟩,⟨Z497,(R u101 Z1933 101),Z3666,Z497⟩,⟨(R u79 Z804 79),Z2340,Z3954,(R u79 Z804 79)⟩,⟨(R u85 Z1171 85),Z2639,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z158,(R (R Z1629 u28 28) u64 64),Z3325,Z158⟩,⟨(R u79 Z539 79),(R u101 Z2000 101),Z3756,(R u79 Z539 79)⟩,⟨Z903,Z2370,Z4077,Z903⟩,⟨(R u121 Z1268 121),(R (R Z2829 u53 53) u56 56),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1752 100),Z3443,(R u79 Z331 79)⟩,⟨(R (R Z590 u28 28) u44 44),(R u121 Z2106 121),Z3854,(R (R Z590 u28 28) u44 44)⟩,⟨Z971,(R u79 Z2417 79),Z971,Z971⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z2940 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z465,(R Z1817 u97 97),Z3575,Z465⟩,⟨Z720,(R Z2217 u108 108),(R (R Z3914 u56 56) u120 120),Z720⟩,⟨(R u21 Z1085 21),(R u121 Z2516 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1511,(R u124 (R u121 Z3028 121) 124),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z1562 63),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u65 Z71 65)⟩,⟨Z501,(R u37 Z1960 37),Z3707,Z501⟩,⟨(R u79 Z808 79),Z2345,(R (R Z4030 u56 56) u120 120),(R u79 Z808 79)⟩,⟨(R Z1205 u56 56),(R Z2644 u116 116),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u100 Z176 100),Z1647,Z3333,(R u100 Z176 100)⟩,⟨(R u79 Z545 79),(R u100 Z2048 100),Z3762,(R u79 Z545 79)⟩,⟨Z924,Z2382,Z4122,Z924⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2925 57),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z400,Z1758,Z3519,Z400⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z2141 u44 44) u58 58),Z3873,(R (R Z615 u92 92) u108 108)⟩,⟨Z989,(R (R Z2456 u44 44) u64 64),Z989,Z989⟩,⟨(R Z1389 u92 92),(R u121 Z2945 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z474,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3614,Z474⟩,⟨(R u79 Z774 79),(R Z2221 u108 108),Z3929,(R u79 Z774 79)⟩,⟨(R u85 Z1111 85),(R u52 Z2545 52),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1516,(R u121 Z3041 121),Z1516,Z1516⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2678442 ok2678442)
