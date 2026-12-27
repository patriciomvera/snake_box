import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (lf 155653) (lf 8707709976289488437388) (lf 14698602707) (lf 1121531562716496056)) (node (lf 113811198713999) (lf 105015777091735) (lf 53332555767837) (lf 3195139)) (node (lf 14698373275) (lf 140200551866551) (lf 123710025113761) (lf 3342667)) (node (lf 56628540153895) (lf 745549) (lf 15638257833) (lf 1474612))) (node (node (lf 13221601413) (lf 16040583343) (lf 52232641470535) (lf 2072701)) (node (lf 679955) (lf 136351858458792) (lf 139103053766813) (lf 3227927)) (node (lf 10403111055) (lf 4026925088) (lf 59930162520133) (lf 3244383)) (node (lf 127005875298439) (lf 15906513101) (lf 130307430383788) (lf 126458065109076))) (node (node (lf 11208417415) (lf 1466419) (lf 14564384981) (lf 1139548160517701820)) (node (lf 434181) (lf 8389107771) (lf 69825498701915) (lf 3244331)) (node (lf 6509830161) (lf 1026937276964839556) (lf 1062977070777794724) (lf 3187075)) (node (lf 101716168335497) (lf 4058707078566841466894) (lf 1007667) (lf 138553498501216))) (node (node (lf 11342585993) (lf 4094074917) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 12282159239) (lf 139100905971869) (lf 15101321423) (lf 3277119)) (node (lf 95119098552453) (lf 14027382981) (lf 9076870068535266394310) (lf 123155772080156)) (node (lf 1417261) (lf 123709085573265) (lf 17114800375) (lf 1417261)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 1744981) (lf 8389615707)) (node (lf 44533509398537) (lf 9076653869361651925158) (lf 68725718556749) (lf 3293443)) (node (lf 103914654638235) (lf 17114325175) (lf 141302345375905) (lf 3260753)) (node (lf 10846928735012546469894) (lf 1794253) (lf 16712016041) (lf 116560447045686))) (node (node (lf 1543577607) (lf 3288719401) (lf 51682885648406) (lf 68726792364093)) (node (lf 10403111059) (lf 4228341811) (lf 139103322218701) (lf 3326235)) (node (lf 999903581619568790) (lf 1459212463857246212) (lf 486445941139456068) (lf 3342687)) (node (lf 1035927981531652230) (lf 15906611405) (lf 69826438291503) (lf 139652204838996))) (node (node (lf 1122313) (lf 3959873587) (lf 16711885015) (lf 69827243663423)) (node (lf 1237015) (lf 4094074909) (lf 69825364451415) (lf 3178801)) (node (lf 123705863938193) (lf 1468220762757849094) (lf 61029808365639) (lf 100065222246416)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 67076786634802) (lf 138553766936676))) (node (node (lf 112709673787525) (lf 103366442524850) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 963870385950048390) (lf 1135011022429847708) (lf 17114587355) (lf 3227973)) (node (lf 125905424130181) (lf 15638077639) (lf 9076870068535266164902) (lf 136349911810076)) (node (lf 4094009381) (lf 15101206673) (lf 17114783975) (lf 4094009381)))) (node (node (node (lf 73733) (lf 7449600047) (lf 121510599237843) (lf 13946306041455445753914)) (node (lf 6493974569610265067656) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 846764701413228684) (lf 4228358177) (lf 9445746397716005126304) (lf 3277139)) (node (lf 96218610196615) (lf 5436448837) (lf 68726792429613) (lf 126456051843126))) (node (node (lf 4764917767) (lf 3288670225) (lf 119311441748119) (lf 68726725247036)) (node (lf 14161240211) (lf 16845873339) (lf 121510330736797) (lf 3326245)) (node (lf 1318945) (lf 13758931077) (lf 128108474425509) (lf 3309933)) (node (lf 26940786663433) (lf 5436465223) (lf 140203773452463) (lf 1753174))) (node (node (lf 2751537157) (lf 12550840499) (lf 16711950553) (lf 69827176546366)) (node (lf 5838659591) (lf 8389107741) (lf 12913288357382577635406) (lf 3227955)) (node (lf 55528357437477) (lf 13893165191) (lf 495453140528414790) (lf 125353990062096)) (node (lf 385069) (lf 16040714383) (lf 2023603) (lf 138553901154406))) (node (node (lf 918820095555379332) (lf 1499191) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 2147663880) (lf 8523341883) (lf 17114587343) (lf 3227975)) (node (lf 125906229436549) (lf 14564237449) (lf 57731273498665) (lf 116559507521576)) (node (lf 12685025453) (lf 6107603027) (lf 16577781943) (lf 12685025453)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 118761551708356) (lf 17114816731)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 139103322218715) (lf 3326223)) (node (lf 990895282853224588) (lf 4161241136) (lf 6913040483) (lf 3277149)) (node (lf 127004935774343) (lf 7315497029) (lf 139104127590573) (lf 139650191573046))) (node (node (lf 11208302727) (lf 97318457409704) (lf 9076770979996205891734) (lf 139104127525053)) (node (lf 696339) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3309863)) (node (lf 6509830173) (lf 125908377247941) (lf 1062977070778040516) (lf 3285391)) (node (lf 468400752277372936) (lf 7449731143) (lf 131407076245678) (lf 125359358771296))) (node (node (lf 9731907719) (lf 12550824083) (lf 8255152219) (lf 141304358953199)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 123710025162959) (lf 3244349)) (node (lf 10773132750418941878276) (lf 127008023109831) (lf 128108608413863) (lf 98966515908636)) (node (lf 1433773) (lf 53331750395921) (lf 1859795) (lf 2080894))) (node (node (lf 9731956871) (lf 30239925518358) (lf 53332555816989) (lf 141304291852512)) (node (lf 12550643867) (lf 69823216705591) (lf 53332622835744) (lf 3195211)) (node (lf 1026919682631049348) (lf 1044953874094915720) (lf 15638257893) (lf 138549740404776)) (node (lf 11611185293) (lf 12470404365078758055954) (lf 141303956054201) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 14430134419) (lf 1153058409375531192)) (node (lf 11745222791) (lf 101717107859607) (lf 68725987057741) (lf 3227907)) (node (lf 981886983818403986) (lf 17114325179) (lf 141302345490593) (lf 3178833)) (node (lf 56627600613383) (lf 745551) (lf 16712016101) (lf 136351522422836))) (node (node (lf 13221798021) (lf 16040452239) (lf 47834326425623) (lf 68727732019293)) (node (lf 1812127763) (lf 4228358203) (lf 123709890928845) (lf 3277079)) (node (lf 14966546583) (lf 1613893) (lf 59930162520101) (lf 3277151)) (node (lf 819750800968704134) (lf 14832738501) (lf 138554371571884) (lf 1736788))) (node (node (lf 13355901063) (lf 3691421747) (lf 136903762043093) (lf 1153060608667254972)) (node (lf 696325) (lf 68723570860085) (lf 53332690001999) (lf 3260715)) (node (lf 10805813393) (lf 1630279) (lf 1892455) (lf 3219847)) (node (lf 101716168319113) (lf 14027448519) (lf 811091) (lf 139653010145376))) (node (node (lf 756683911430455428) (lf 32988906012708) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 14429642887) (lf 139100905906333) (lf 17114603743) (lf 3350935)) (node (lf 125905692598437) (lf 14564253893) (lf 9076870068535266394278) (lf 125354795368476)) (node (lf 3288703013) (lf 15101206733) (lf 16712130791) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 3154436111) (lf 5704933445) (lf 8389615675)) (node (lf 2951623176328392572936) (lf 9076653869361651925142) (lf 51132995575837) (lf 3318163)) (node (lf 121506840682651) (lf 17114325167) (lf 9445746397716005191888) (lf 3293521)) (node (lf 10847144907794660253702) (lf 1794255) (lf 1117020816129425576) (lf 117659958689846))) (node (node (lf 2617319431) (lf 3288719377) (lf 47834259308566) (lf 68727664902236)) (node (lf 12013723795) (lf 8254906427) (lf 123709890863261) (lf 3178789)) (node (lf 999903581619568782) (lf 1459221259950268420) (lf 486445941139456036) (lf 3178861)) (node (lf 1384489) (lf 15906480269) (lf 1648378493358686254) (lf 123159664394326))) (node (node (lf 1140924423) (lf 3691405331) (lf 15101272277) (lf 69827243532351)) (node (lf 3691175955) (lf 8389107765) (lf 69825364418639) (lf 3211569)) (node (lf 123156108116112) (lf 1468229558850871302) (lf 61029808365607) (lf 116557896908816)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 2056439) (lf 139653278580836))) (node (node (lf 95118293082253) (lf 101167217918116) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 270359) (lf 1135011022027194524) (lf 140202699579599) (lf 3260741)) (node (lf 99517413499013) (lf 14564253833) (lf 9076870067985174806694) (lf 138548935098396)) (node (lf 7315234853) (lf 1008921229322190992) (lf 17114783959) (lf 7315234853)))) (node (node (node (lf 106501) (lf 4058562945784431820814) (lf 121510330785989) (lf 17114833147)) (node (lf 7674566190327676371080) (lf 101717107974313) (lf 105181121531399715726917660) (lf 3211529)) (node (lf 990879889489084556) (lf 4228259873) (lf 9445746397715736690848) (lf 3342675)) (node (lf 127005338443943) (lf 6241787981) (lf 1639370194458083372) (lf 1490998))) (node (node (lf 4765048839) (lf 11215841098488869093392) (lf 9076798002144061571270) (lf 141304224653533)) (node (lf 945853788618670227) (lf 12819325083) (lf 139103053717661) (lf 3211559)) (node (lf 270365) (lf 15369674949) (lf 130307766132933) (lf 3342701)) (node (lf 26940786647049) (lf 6376005711) (lf 131407143362735) (lf 136353804124246))) (node (node (lf 2751602697) (lf 12148170899) (lf 1794139) (lf 69827176415294)) (node (lf 5838921751) (lf 68723570810925) (lf 123710025195735) (lf 3309875)) (node (lf 55528894308389) (lf 15503909063) (lf 495453140528414758) (lf 1179664)) (node (lf 483373) (lf 8781650092566125265038) (lf 2056419) (lf 139653412798566))) (node (node (lf 918828891648401540) (lf 34638307581975) (lf 1810525) (lf 141304224751841)) (node (lf 1270046982634954770) (lf 4228309039) (lf 1843297) (lf 3293511)) (node (lf 810742502202318980) (lf 1044953874766020804) (lf 66527500754985) (lf 117659019165736)) (node (lf 11879686285) (lf 5704933395) (lf 16577650871) (lf 11879686285)))) (node (node (node (lf 11074084997) (lf 12819226791) (lf 120960574963908) (lf 17114816699)) (node (lf 1204243) (lf 101717040857256) (lf 123709890977949) (lf 3178773)) (node (lf 10805797015) (lf 4161241120) (lf 15504023779) (lf 3293533)) (node (lf 100617059360903) (lf 7315628109) (lf 130307497500845) (lf 117661971955796))) (node (node (lf 13355786375) (lf 97318457409680) (lf 9076798002144061472918) (lf 1153060609606910172)) (node (lf 237573) (lf 1548349) (lf 9298167940976408625308) (lf 3326247)) (node (lf 270353) (lf 117111747289221) (lf 1062977070778040484) (lf 3309935)) (node (lf 468400752277356552) (lf 5302181903) (lf 139654017433774) (lf 126458870415456))) (node (node (lf 11342520455) (lf 837769598330101906) (lf 6376087635) (lf 141304358887647)) (node (lf 12282159251) (lf 139100906021021) (lf 140202833862871) (lf 3277117)) (node (lf 10773348923201055662084) (lf 127007486173319) (lf 131407143526599) (lf 100066027552796)) (node (lf 1532077) (lf 1513254010252525584) (lf 1859763) (lf 138555109113976))) (node (node (lf 113809185431687) (lf 34088551759894) (lf 68725718605909) (lf 141304157634784)) (node (lf 14698127515) (lf 69823216672815) (lf 53332488618016) (lf 3244363)) (node (lf 1368103) (lf 1044953874766020744) (lf 128108608659625) (lf 100067638165556)) (node (lf 15906218149) (lf 14430150867) (lf 1153058410315186392) (lf 15906218149))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 14698569875) (lf 2056315)) (node (lf 13892968591) (lf 105015642742935) (lf 53332555702301) (lf 3252619)) (node (lf 1286173) (lf 12819292335) (lf 141302345474257) (lf 3211601)) (node (lf 56628540203047) (lf 181425459019852) (lf 136904835899561) (lf 138550545711156))) (node (node (lf 882795696314450053) (lf 8781505959783715618958) (lf 52232641372183) (lf 68727732019261)) (node (lf 3422740499) (lf 4094124083) (lf 139103322218709) (lf 3293463)) (node (lf 14966546575) (lf 55531042086981) (lf 59930430971973) (lf 3293535)) (node (lf 1035923583082487942) (lf 15906480325) (lf 1957999) (lf 136353669906516))) (node (node (lf 13356032135) (lf 3959857203) (lf 15101272279) (lf 2089087)) (node (lf 696373) (lf 68723570860061) (lf 69825498701911) (lf 3309867)) (node (lf 15100813469) (lf 56630687948871) (lf 61029942616135) (lf 3309947)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 811059) (lf 126459138850916))) (node (node (lf 1155085) (lf 103916265447589) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 14429905047) (lf 851282596235411612) (lf 140202699612375) (lf 3178821)) (node (lf 99517145063557) (lf 13356277897) (lf 8781695141208057757862) (lf 126454307012636)) (node (lf 4094042157) (lf 14027432081) (lf 16712130775) (lf 4094042157)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 6241820741) (lf 8523833435)) (node (lf 114908697059469) (lf 9076626847213796245654) (lf 68725718556701) (lf 3326211)) (node (lf 121506572230797) (lf 1144019321196298414) (lf 8302034753247350751392) (lf 3342673)) (node (lf 10847144912193109417990) (lf 14631420108) (lf 1941613) (lf 123157516910646))) (node (node (lf 4764803079) (lf 3288703017) (lf 51682885550102) (lf 68727664902204)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 139103322218653) (lf 3227941)) (node (lf 999903581619536014) (lf 14295867589) (lf 468429893160960036) (lf 3195245)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 1648386740299874350) (lf 125358687682646))) (node (node (lf 2751537159) (lf 11289668611578937106450) (lf 136904298930389) (lf 69826438225983)) (node (lf 5838659603) (lf 4094009373) (lf 12913153249393756520526) (lf 3309873)) (node (lf 1351717) (lf 14430101703) (lf 56631493189671) (lf 117657408552976)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 2023651) (lf 1884262))) (node (node (lf 112710479126669) (lf 103366241173668) (lf 14698569883) (lf 141304359002361)) (node (lf 188425) (lf 1564735) (lf 14967038159) (lf 3293509)) (node (lf 125906229502117) (lf 15637995657) (lf 1908841) (lf 139648446742556)) (node (lf 7315365933) (lf 1728595) (lf 17114783927) (lf 7315365933)))) (node (node (node (lf 303109) (lf 11879702695) (lf 990910679573217476) (lf 16980599003)) (node (lf 7674638256168252850316) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3227913)) (node (lf 990895282853224602) (lf 4094042145) (lf 9445746396616225063072) (lf 3178845)) (node (lf 100616656707719) (lf 7315529805) (lf 1639378441399271468) (lf 136351656640566))) (node (node (lf 9597689991) (lf 97318524493969) (lf 8191327264458147414166) (lf 141304224653501)) (node (lf 237587) (lf 12550824091) (lf 139103053652125) (lf 3227943)) (node (lf 6509830173) (lf 14295801989) (lf 130307766132901) (lf 3211631)) (node (lf 468400752277372964) (lf 7449747535) (lf 140203773255855) (lf 138552827412566))) (node (node (lf 9740061023700435124228) (lf 12550856883) (lf 6376104027) (lf 69826371108926)) (node (lf 47832446984211) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3326259)) (node (lf 55528088969221) (lf 14430036103) (lf 468430992672604198) (lf 136349106503696)) (node (lf 483375) (lf 1712209) (lf 2056403) (lf 2031736))) (node (node (lf 918828892453707908) (lf 34088551858214) (lf 53332555817045) (lf 141304291885304)) (node (lf 1270064574820999186) (lf 8523341879) (lf 53332622934096) (lf 3342663)) (node (lf 1026915284316102788) (lf 972891882010476680) (lf 66527500738601) (lf 123156577386536)) (node (lf 15906250925) (lf 6107619411) (lf 2039929) (lf 15906250925)))) (node (node (node (lf 13221568645) (lf 11745419407) (lf 120960776315076) (lf 16846119099)) (node (lf 188435) (lf 136351858475188) (lf 139103053766869) (lf 3195157)) (node (lf 12819112087) (lf 34088887386144) (lf 15436906723) (lf 3162463)) (node (lf 127005875364007) (lf 14027432133) (lf 139104127393965) (lf 123159530176596))) (node (node (lf 10134610055) (lf 97318457376912) (lf 9076798001593970114710) (lf 1153060609606910140)) (node (lf 434205) (lf 4094124085) (lf 1826911) (lf 3162411)) (node (lf 6509830161) (lf 125907840311429) (lf 1044961022799544484) (lf 3342703)) (node (lf 101716168335525) (lf 7449862223) (lf 1007715) (lf 1835104))) (node (node (lf 9731907717) (lf 1482805) (lf 8255168603) (lf 141304358887615)) (node (lf 14429642899) (lf 103915996946589) (lf 15101321431) (lf 3309885)) (node (lf 10773348927599370608644) (lf 127008023044231) (lf 127008828350631) (lf 116558702215196)) (node (lf 1532079) (lf 15101206735) (lf 1728691) (lf 139654620758136))) (node (node (lf 11745239183) (lf 101717107957927) (lf 53332555767885) (lf 3162371)) (node (lf 120407060603027) (lf 11732696719070832541742) (lf 141302345490653) (lf 3260747)) (node (lf 30239724216359) (lf 1044953874766004360) (lf 16712016103) (lf 123157382692916)) (node (lf 15906349229) (lf 14698586323) (lf 1153058410315186360) (lf 15906349229))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 981902380739747986) (lf 8523849851)) (node (lf 927837190414786694) (lf 7010591510958326464662) (lf 68725987057693) (lf 3260675)) (node (lf 6241624093) (lf 140200551833775) (lf 141302345474209) (lf 3244369)) (node (lf 56628540137479) (lf 1695949) (lf 15638241449) (lf 139650057355316))) (node (node (lf 1105927) (lf 1450033) (lf 51682885648454) (lf 68727731888189)) (node (lf 5570224147) (lf 8254890043) (lf 123709890928797) (lf 3244315)) (node (lf 999887088542466190) (lf 55531042021381) (lf 59930162274341) (lf 3318163)) (node (lf 1035927981128999046) (lf 13758931085) (lf 69826438291535) (lf 138552693194836))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 136904298930391) (lf 69827243663455)) (node (lf 10182981059645553131524) (lf 4094074925) (lf 69825498701903) (lf 3326251)) (node (lf 15100813457) (lf 56630687883271) (lf 57731273252903) (lf 85771570872336)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 679987) (lf 1867876))) (node (node (lf 86321394720901) (lf 846777897163571364) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 118209782145159) (lf 1135011022429913244) (lf 14967070935) (lf 3195205)) (node (lf 125906229469349) (lf 14564335815) (lf 9076843046387410583718) (lf 1277980)) (node (lf 7315267629) (lf 123709085556881) (lf 16712130743) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 50583239802948) (lf 8523833403)) (node (lf 114909770817677) (lf 9076653869361651826838) (lf 68725718491165) (lf 3350935)) (node (lf 121508719730843) (lf 4228358193) (lf 9445746397716005191840) (lf 3162451)) (node (lf 100617059377319) (lf 1679437) (lf 68726792429645) (lf 125356540198966))) (node (node (lf 2617434119) (lf 3288702993) (lf 122610110882003) (lf 68727664771132)) (node (lf 12013756563) (lf 12819341499) (lf 139103053717709) (lf 3309861)) (node (lf 999903581216882830) (lf 15369609413) (lf 486445941139210276) (lf 3244397)) (node (lf 22542605918217) (lf 1695823) (lf 140203773452495) (lf 126458199326806))) (node (node (lf 1140924421) (lf 12282405043) (lf 16711885013) (lf 69827176546398)) (node (lf 3691175943) (lf 8389107757) (lf 12913288357932669026382) (lf 3195187)) (node (lf 29140078370853) (lf 15503843527) (lf 61029808136231) (lf 123154966773776)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 2023635) (lf 136354877866086))) (node (node (lf 112710479093893) (lf 103366442524836) (lf 16846119067) (lf 141304359002337)) (node (lf 270345) (lf 4228341815) (lf 17114587351) (lf 3342661)) (node (lf 125905692565637) (lf 14027366537) (lf 66527500755045) (lf 100066832859176)) (node (lf 11879686309) (lf 5839167571) (lf 16577781975) (lf 11879686309)))) (node (node (node (lf 565253) (lf 12819243183) (lf 120960776315090) (lf 16980598971)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 123709890978005) (lf 3326217)) (node (lf 990895282651873420) (lf 34088887386144) (lf 1859683) (lf 3244381)) (node (lf 127005875314855) (lf 6241755205) (lf 139104127590605) (lf 138550679928886))) (node (node (lf 10134560903) (lf 97318390276241) (lf 9076798002144061571222) (lf 141304224522429)) (node (lf 434195) (lf 16845856923) (lf 9298167940976811344028) (lf 3260711)) (node (lf 2214830097) (lf 15369543813) (lf 130307497435301) (lf 3244399)) (node (lf 468396903785332744) (lf 6375989319) (lf 139654017630414) (lf 139652339056726))) (node (node (lf 92918464454791) (lf 12282388627) (lf 6241869907) (lf 141304358985967)) (node (lf 47832446984199) (lf 103916399665309) (lf 15101321435) (lf 3178813)) (node (lf 55528894341157) (lf 15503777927) (lf 495453140528185382) (lf 92369446043676)) (node (lf 163831125229612) (lf 53331750412305) (lf 2056371) (lf 2064508))) (node (node (lf 1216014783430647814) (lf 34088551858198) (lf 68725987057755) (lf 141304291885280)) (node (lf 10537361555) (lf 8523341871) (lf 53332622934048) (lf 3162443)) (node (lf 1026919682362613892) (lf 1044949476048404616) (lf 136904835916005) (lf 1376296)) (node (lf 12684992677) (lf 5839151123) (lf 141303956185273) (lf 12684992677)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 1761367) (lf 1144052860663316666)) (node (lf 417811) (lf 136351858475176) (lf 121510733455517) (lf 3277077)) (node (lf 14966595735) (lf 4161142816) (lf 1876069) (lf 3211615)) (node (lf 127005338427527) (lf 14832771277) (lf 138554371768524) (lf 125358553464916))) (node (node (lf 11208351879) (lf 97318323159184) (lf 123709622509781) (lf 1153060609606779068)) (node (lf 696349) (lf 4094124061) (lf 53332690034775) (lf 3195179)) (node (lf 794657) (lf 125908377182341) (lf 1062975421309026468) (lf 3252619)) (node (lf 101716705222823) (lf 7449731087) (lf 1007699) (lf 136354475212896))) (node (node (lf 11342520453) (lf 3557187621) (lf 4501428942933745877018) (lf 140203773386943)) (node (lf 118209782145171) (lf 139100905971885) (lf 140202833862863) (lf 3211583)) (node (lf 99517413531813) (lf 1035945575865442438) (lf 131407143297191) (lf 117658213859356)) (node (lf 12483674284) (lf 14027448465) (lf 1126035161941164210) (lf 139654889193596))) (node (node (lf 13892722831) (lf 105015777091751) (lf 68725987057749) (lf 3187075)) (node (lf 14698111123) (lf 12819325111) (lf 141302345490641) (lf 3293515)) (node (lf 30239321546759) (lf 647245) (lf 136904835915945) (lf 126455917625396)) (node (lf 15906218125) (lf 14295916691) (lf 1153058410315055288) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f861a284c3084d 0xa1e14385d1051d 0xa3e0b582dd04dd 0x9ba3f1c24f0515) (w 0x181c32947e582ca 0x1fa61f784288fcf 0x1fae0fb81f90221 0x1fb631585bf081d)) (q (w 0xdda3f7c5bf0ca5 0x13ac21947f18b02 0x171413c47f38bd6 0x120c27b47f58aaa) (w 0x13402880048fef 0x1fee11180868ff3 0x1ff62e885db0ac5 0x1ffe2e785d50cc1))) (q (q (w 0xe32400c5c104ed 0x171c214480389ae 0x201e2ea8416900b 0x90c13b48098c76) (w 0x2036309863a9017 0x10ea407c0f70221 0xd3421ac4350b9e 0xcd420c481189b2)) (q (w 0x95c12a81029027 0x1ade39c86b6902b 0x1be240bc5190aa1 0x184c31f48198e86) (w 0x207633685fa9037 0x180a40fc309050d 0xc2414546038b12 0xd4c2b348218bda)))) (q (q (q (w 0x20961a984389047 0x109c413c5bf0c9d 0x20ae19684149053 0x208231ec6130c79) (w 0xd5421d482d849e 0x77a21dc5eb09de 0xd5421a482f82be 0x20ce17a86529063)) (q (w 0x206a41ac2990c05 0x1744134481b8cde 0x83c1058274906f 0x83e196841c8417) (w 0x1eda41cc3ab0c81 0x180241dc5e10bca 0x1a9241ec5890bce 0x1c9c37f468b8d16))) (q (q (w 0x1a960eb83850d8a 0x9a241fc5e70bfd 0xefc414484184a6 0x162430043bb8776) (w 0x20a61aa800c877f 0x1b1e0eb868f0d8d 0xa2a421c3fb082d 0x171429648458bda)) (q (w 0x2126170863e908f 0x105a350c73f0d41 0x12c41c6484b8966 0xe741bd484d893e) (w 0xd5421c484f86f2 0xcb4258841c90a3 0x12cc309884890a7 0x215e170826890ab))))) (q (q (q (q (w 0x77a42cc18f050d 0x177420d43018602 0x59c199885b84da 0x217e14c85fc90bb) (w 0xa32430c60d0ca5 0x11c2431c5cf0bba 0x1b140eb48658c2a 0x219e2f085fe8d8b)) (q (w 0x21a62c081990399 0x11c2435c4ad1091 0x10a207ec40501fa 0x17cc146486d8fde) (w 0x215e127885690df 0x9b2438c84d082d 0xe7c174837d0036 0x34196841d095e))) (q (q (w 0x17741fe83ff071a 0x21d623185de90e7 0xcb4006838d04a6 0x21cc20c8417066a) (w 0xff4429838c90e7 0x181c317487190e2 0x21e617a827490ef 0x14f243dc3a50b45)) (q (w 0xff41c6487d8666 0x187630e85de90ff 0x7640ee887110e5 0x180414c82950346) (w 0x206439a4873889e 0x220e2d58881870a 0x1982442c14d0369 0x1cfc34148878c26)))) (q (q (q (w 0x222e00286c11113 0x14e429e81fb0b45 0xb6416f81de911b 0x1444486fa911f) (w 0x20bc1354889870a 0x224e19f888c9123 0x1bea44ac24304c5 0x93c13548978e7e)) (q (w 0x226e26284269133 0x227607d84a108e1 0xc7a44fc5970a71 0x185c2ef48a185ea) (w 0x171413a48a384b2 0x229e1218274914b 0xb6e16d82e303bd 0xc32171c1530a59))) (q (q (w 0xace09681270566 0x2ca186c68f0d19 0x7d443d468d84a6 0x59c29d81cf0a7a) (w 0x170c294468f8532 0x7dc0ef48a9881e 0x1f8c135826905fe 0x9542ef48ab849e)) (q (w 0x22be0a981b4915b 0x18aa458c25503bd 0x4fc27b48b38c0e 0x22de165862e916b) (w 0x1e8a45cc44f0bf5 0x6fc0d148bb889e 0x186c0ef48bd842a 0x2306069842c917f)))))) (q (q (q (q (q (w 0x1e02461c4e7086d 0x181c45b48c58532 0x1a143418004916f 0x232607c8128918f) (w 0x3c2465c3ef1135 0x1b1c39e48cd80a6 0x23461cc862a919f 0x234e0ce88b10515)) (q (w 0x77a46ac24f04cd 0x222c0eb48d78326 0x236614a88989117 0x14a2360c6c103ad) (w 0x1bec1c248db8b7a 0xb7416b81de8df7 0x175c158889085af 0x103c2df862e9123))) (q (q (w 0x237e33687d691bb 0x3ec23848e18fb2 0x239630c84e911c7 0x9a2473c0bf0ecd) (w 0x2bc12d48e983ee 0x96e0358200815f 0xae2475c24104d9 0x1a0c3fc48ed81f2)) (q (w 0xa543f146838d0a 0x1fe62cc853a8d0b 0x21e4477c5c10ca5 0x19fc33e800491e3) (w 0x19fe16b82688cfb 0x13da479c24f052a 0x34c21548f58902 0x23e6064842c91ef)))) (q (q (q (w 0x23da47dc3090cd5 0xd0c3c988fd87de 0x93c14a826891ff 0x93c14a88209203) (w 0x2b423384069207 0xa1445f85df0cd6 0x240446c81f71206 0x6743c08409049e)) (q (w 0x15742af85e311fe 0x23fe05f876c88cf 0x1e1c3cc819d11e6 0x232c1a188fd08ce) (w 0x13a433544678686 0x31423348cb8c32 0x23ce279867688cf 0x119e1a984670f61))) (q (q (w 0xe32481c0cf01e1 0x184c331490581f6 0x24260698792920f 0x10aa485c2ed04f5) (w 0xbc4467490d87de 0x193c32982110b56 0x244605e8766921f 0x3c2489c4670f45)) (q (w 0x20ac1c649158092 0x178c1a78872922f 0x1576022855d0ab2 0x9e2439c44f0c01) (w 0x14f248cc42b0b8e 0x15743d1491b867e 0xb2c316446788ce 0x247607b81148abb))))) (q (q (q (q (w 0x18ba438c44f10e1 0x34c48c491f8b82 0x248e19f841c9243 0x24961ff82570bbd) (w 0x95c493c0f70165 0xc0c335492987fe 0x2f423387809257 0x244c1a788710ece)) (q (w 0x21c646785aa88cf 0xade15b82b50bbd 0x20661c288190e3d 0x186c495491389a2) (w 0x21e10e80869257 0xc82496c0c90855 0x7dc174492f8462 0xb9c0ed82ea9263))) (q (q (w 0xbae303883285cf 0x11443de4933898a 0x15642f185fb126b 0xa542fe455988ce) (w 0x24e622885fa926f 0x107249dc4dd0a19 0xb2c190493d8646 0x250633887bc927f)) (q (w 0x156623385590fb2 0x250e16881330641 0x15424a2c48d0c5d 0x1d6a4a3c42b0b86) (w 0x2140954949817e 0x253603e80969297 0x15dc4a7c51b0acd 0x136421949518bc6)))) (q (q (q (w 0x1004269843292a7 0x255e06f800c92ab 0x1b9a4acc4e30cc9 0x256e38286e78e86) (w 0x257622885830c01 0x257e02180450519 0x1a924b0c3cb0b75 0x158a4b1c5a70b52)) (q (w 0x15f430049658a36 0x40a4b4c45112cf 0xf8c28a496b88ca 0x1374289496d8952) (w 0x16941a1856a92df 0x178c2bb860092e3 0x9a4157893092e7 0x1f4112493184d6))) (q (q (w 0x25de0ce828892eb 0x9ba4bcc3230a59 0x1040d1497b8036 0x25fe10d828512fb) (w 0x99a4c0c03b0acd 0x17a42b349838bb6 0x261e2ed826a930b 0x10d2186c30d0009)) (q (w 0x15d43e3498989b6 0x26361f480969317 0x25a4c7c07d0259 0xc1c180499180f2) (w 0x264e0ee82e88603 0xa224cac17104d5 0xc1c3318997843e 0xa324ccc5ed0c26))))))) (q (q (q (q (q (q (w 0x86e12787e30436 0x266e2e5861703be 0x25da4cec5190aa5 0x17c43f1499f8be2) (w 0x268e1ab837a9343 0x1d4a474c8e904d5 0x87409649a58462 0x15524d3c305050e)) (q (w 0x86c45549a98a32 0x26ae03f83d29157 0x26661278999111d 0xa224d6c33302e9) (w 0x129420b49af8082 0x26ce0fa853a9363 0x19924dac6070ca1 0x1704302827705da))) (q (q (w 0xe1444b86e8936f 0xc0c33248978656 0x19a24dcc8bf03be 0x5d2333c6670b96) (w 0x1fea0fcc01f03f2 0xfc043466987a2 0x1fee2228810810f 0x2ba342c5e70d09)) (q (w 0x179c49b40af856a 0x10ee071843a856b 0x25a2408c05b10d1 0xa5c41e48698bc6) (w 0x234e2f888d2907b 0x121ddc4cb0775 0x1a0400246898d12 0x1634380048d03)))) (q (q (q (w 0x75a343c6bd03ad 0x1b0c0eb46bd8d7e 0x1afe368824c83af 0x932361c6cf0499) (w 0x1b5412646cf8da6 0x1b4637b8384849b 0xe12369c6f90709 0x1bfc1c246d58dfa)) (q (w 0xe1638083848def 0xfe237cc71107f1 0x1c3c1fc46fd8e26 0x18463a2861087f3) (w 0x1a1a37fc7410e39 0x1d0436846878e82 0xfe63a083f88da3 0x1cb234ec7430d39))) (q (q (w 0x1d0c34047018e86 0x1af63a186bc8d03 0x1b4a361c7430d85 0x1cfc34a46d38e86) (w 0x1ab639f86ac8d2b 0x1ba235ac73f0d69 0x1cfc37846e98e7e 0x1afe39f86be8de3)) (q (w 0x1c22375c7390dd5 0x1ce400247098e72 0x75e39c81d6800b 0x1bb236ac7390da9) (w 0x1c9c37946ed8e4e 0x1c2e393870a8de7 0x1c92387c7270e35 0x1c9c34447118e4e))))) (q (q (q (q (w 0x1bde39386f68d13 0x1ac234cc6e30d31 0x1b8c35446b18dc6 0x1aee37186ba8d53) (w 0x93234bc6e30d2d 0x234c143424d8dc6 0x1a3e2c2868e8dc7 0x98a389c1530a5d)) (q (w 0x3238dc153108e 0x1c961ff871d866a 0x1c9e2528417083a 0x9ac474801b02e9) (w 0x1ce62f885668e5b 0x7f431f473f832e 0xe942ea87418b42 0x202420b841d0e87))) (q (q (w 0x7bc0bc4745894a 0x6642c088110396 0x23a4174826882f3 0x9aa174c5d70c36) (w 0x234e0b3884784a6 0xc8249bc3011089 0xe6435249698592 0x26ee295852d03ce)) (q (w 0x93c4dec16504d5 0x27062b787cc937f 0x1d6616582d10eb1 0x106a3a0c7410c75) (w 0x183c41949c38646 0x271e0fc8118938b 0xfce1f983f11111 0x19924e4c1fb0b41)))) (q (q (q (w 0x5ec0da49cb8c26 0x273e06588c6939b 0x3d2430c4c110c1 0x175c32040a38146) (w 0x1ac036826d0b42 0x10e24e8c11903f2 0x6044ce49d38baa 0x1435180d893ab)) (q (w 0x275e12888ec8d47 0x276607882730371 0x22724edc2491115 0x227630a84e70802) (w 0x277620180dd0165 0x1a8a4efc0f704a6 0x6e406180b9005e 0x33c18649e181e2))) (q (q (w 0x278e07880c30172 0x32c4f2c24b04ed 0x27a623a840e93cf 0x11d44f5c4c109ed) (w 0x27be2f589ca93db 0x9da4f8c4e50719 0x14842e449f38b8e 0x27de30b863e93eb)) (q (w 0x27e616a81d70db5 0x1a7a4fdc0dd0019 0x11e44f549fd800a 0x14ac0aa832893d7) (w 0x28062de89ff8a52 0x10ca501c441082d 0x1a0c3604a0589de 0xc7c17782f313b2)))))) (q (q (q (q (q (w 0x1a0e05a8321059a 0x1552503c1ed13f1 0xea431f4a098302 0x28361a687f29417) (w 0xe32507c4af1055 0x2d43444a1189ce 0x28562e082749427 0x285e033805d0131)) (q (w 0x2424c8c0591321 0x26250cc07900d6 0x1741c683e500d2 0x10f42018401001a) (w 0x1fc10e81a50abe 0xa44096866b00f2 0x17ac07284ef0612 0x273e06789ce80d3))) (q (q (w 0x3c2418c0e31061 0x11fc27d4a1b8362 0x21460718850943b 0x6ec29780510651) (w 0x2886305862e943f 0x17ac33542c5858a 0x285c4c8800c9447 0x374071800c9323)) (q (w 0x255e0738956944b 0x1942501c3fb1405 0x1952513c205040e 0x19f2514c205040e) (w 0x149c07881b7005e 0x103c02980c30172 0x1b4438583f107b6 0xecc2ca872b0e62)))) (q (q (q (w 0x4fc27d84f7072a 0x1b4c3824a2b83ce 0x28be11883da945b 0x9bc136824f053d) (w 0x3c401781b69463 0x1c345174a33809a 0x28c40a68a33061a 0xc940d582e10172)) (q (w 0xecc51588a9064e 0xc9e09f84fb09ee 0x239a386ca2d07b5 0x1652193c7d7064e) (w 0xe54515c6d10e56 0x1440db4a2d83ce 0x28ae0f38a2a945f 0x8141018a15144d))) (q (q (w 0x28d600b852e942b 0x14bc2e281ad04e9 0xd4c2194a378a52 0x79c2ca4a398bde) (w 0x28f61a6838c9477 0x283c20b8435093a 0x28fe3c483fb0882 0x2906194830d0ddd)) (q (w 0x110421b4a43802e 0xc144ba4a4587f6 0x291e52287a292eb 0x21e451f4a498be6) (w 0x6b407880c91492 0x14a429785c50366 0x8c43868391072a 0x28fe1d984bd0982))))) (q (q (q (q (w 0x291a525c3091395 0x1e4c523c5f301ca 0x6c413c4a4d897a 0x55451a4a4f81e2) (w 0x32c0678681146b 0x28ec4ff85c5149e 0xf6c38286e70e02 0x1a0438f84d094a3)) (q (w 0x55452780cb019e 0xe54294852f0b8a 0x293452883810722 0xc9c51f82310766) (w 0x28fe09f84f709f6 0x293615486bf0d81 0x2912529c5ab0ca1 0x1e5c2f98a5581ca))) (q (q (w 0x28dc1c88a5094af 0x28b41188a5705ea 0x1e9c1d984bd0982 0x28de2e28554945b) (w 0x3c452787d10362 0x10cc064834306a6 0x295e1fd8441148a 0x1f7c2f58a550f2d)) (q (w 0x1f7c2f58a57097a 0x12f451f87a7145a 0xc9c09f84fb09ee 0x814101827a864f) (w 0x28b628c85c88f4f 0x164451fc1e50c61 0x163c19288a894ab 0x296638583da94af)))) (q (q (q (w 0xb045104a5b8d8a 0x297e522878894bb 0x163c1c888db0c55 0x29841d98a5a94c3) (w 0xf6a52dca5d09f6 0x8a452d495b92b6 0x31a52ac13f14aa 0x17bc52249fd93fa)) (q (w 0x8c452a4a5b8fa6 0x5345184327864e 0xc9e19388b494ab 0x2672531c0310aa9) (w 0x14aa532c2070406 0xef42a84a678a32 0x2741864a69876e 0x29ae0d9815501e2))) (q (q (w 0x298a52dca5b0f51 0xe441944a63805e 0x29be176827494db 0x28ba538c5190a51) (w 0x1cac399867d14d6 0xe0c1c083da945f 0xe5c1cd852e94d7 0x2e405a849494e7)) (q (w 0x1b54463871914eb 0x10342944a778df6 0x175c31f49ff93fe 0xe6c5154a7984da) (w 0x121434f80c694f7 0xbc435281d708fa 0x27451882bb0636 0x5340d9815501e2)))))))) (q (q (q (q (q (q (q (w 0x8a409f81ab04ba 0x29f62638455045a 0x1b4c178873514a5 0x14ac53385bd0d4a) (w 0x29ec53e8a5394e6 0x8a41938455098e 0x1b1c3994a7d845a 0x11e40634a7f9476)) (q (w 0x16f43274a8188ea 0x2a0435283b513fe 0x75c363869f0dde 0xaec18d82f114fe) (w 0x554078809d1462 0x6ac12e814d0366 0x13e41c9822d0452 0xbc443049ff827e))) (q (q (w 0x243a541ca7f14f6 0x2a0c2958a670b7a 0x16f453f852a921f 0xed432a864f05e2) (w 0x13e44ff8393121e 0x8a409f832714fa 0x183c329490f845a 0x115448949ff85e2)) (q (w 0x2a0e2068a4294fb 0x1252542c39b0a51 0xca405a86e90e2e 0x14b238bc40d1506) (w 0x293c2e2824b1506 0x1582527ca731466 0x14645314a8386a6 0x1a7454086d2950f)))) (q (q (q (w 0x29f234ec3db0e0a 0x28ec2974a7d94e6 0x1c1437387010652 0x13e434e83db0172) (w 0x3c40288a7314fa 0x28bc3878a748d3b 0x1c5c2978a3b0e62 0x1440d8869d0706)) (q (w 0x6c65398a3301e2 0x1d9a34eca670319 0x291c24080690286 0x89c3ec86130ea6) (w 0x1a63c987d7049e 0x18fc17682bb0635 0x28be27787d88e03 0xc9c11881ab00d2))) (q (q (w 0xbbc3604069921e 0x231c13782bb0636 0x55407880cb019e 0x8b4114814d0366) (w 0x14bc2068a4094eb 0x29cc18687331476 0x115452884f89483 0x1cc438784950706)) (q (w 0x5c29780bb1476 0x6c40658a410186 0xa7c53a8a3314e6 0x6ac12e806904e2) (w 0x8c409f890f064e 0x13e41da864e80d3 0x79431641b1898e 0x1b4434d490f8b22))))) (q (q (q (q (w 0x554078809d018e 0xbc418d4a418366 0x294c352862914a3 0x97409f81b11482) (w 0x121c23b848308fe 0x243e303890f144e 0x188e31185230b91 0x297a46dc8db0c59)) (q (w 0xaa43114a419492 0x1a1c160831b11b6 0x1bac23f84830652 0x31c34d869f07f2) (w 0x4fc11480f1013a 0x9740f181b302aa 0x31e23f848708ee 0x29020d9c09d13f9))) (q (q (w 0x3234dca5b0bd6 0x18a4297469f8046 0x1b9417e83290636 0xca635e86870dbe) (w 0x28b434dca2f0d35 0x29c05283290c16 0x28cc23f84830d46 0x362052c0c9027e)) (q (w 0x14640c686b90d16 0x14400b81b70a5a 0x4fc51980a50002 0x29650187888003) (w 0x29e23f80e50d35 0xca4053860b1459 0x27f4050809f014a 0x97400080f100a2)))) (q (q (q (w 0x11cc23f84870906 0xc6a000c13f1466 0x6dc29782730c52 0x293c0d98051002e) (w 0x8a41168a330002 0x121c487825d027e 0xc9c03480c708fe 0x1a602689028003)) (q (w 0x6da000c0010f8d 0x79c51f40a5802a 0x31e0d882fc814f 0xa8c35286bd0dbe) (w 0x1992139c321063e 0x29540da43278cf6 0x6ac13983298412 0xc84167831f0576))) (q (q (w 0xc8424184770c4e 0x6d4519869c84e7 0x1af435b815103da 0x6c2313c6df0dc2) (w 0x121437b85951402 0x1b9439582d508f2 0xbf434386c50dae 0xc7c19082a30c4e)) (q (w 0x63435d86ee8d17 0x29cc5198a67143e 0x1a2c0a881ed036a 0x1440dd468b8642) (w 0x29ac27c405182aa 0x134427c469b88aa 0x1a6c24a837f0726 0x1b7437f87090e1e)))))) (q (q (q (q (q (w 0x1a7616a86d70db6 0x1a8e1fd84411049 0x1e4c3ec84ef148d 0x9cc345831f05ee) (w 0x6bc13c427384ba 0x1a2450f824b0196 0x14434386c50dca 0x6be2418629059e)) (q (w 0x1b9c382869b0e2d 0x7b42978a73143e 0x18a6034805102a2 0x6bc31486830d39) (w 0x276417982f500a6 0xa8c12e827300d2 0x1b4a0d7c321063e 0x28cc0c686b3018e))) (q (q (w 0x6d4533852b0b7a 0x189c4fc815103da 0x120423e847f0546 0x19f2063c25d08ea) (w 0x278436b804d0172 0x97406381d105aa 0x144190831f0546 0x40d7848108fe)) (q (w 0x7b4206852e818f 0x1436d82d502a2 0x120406380b900d2 0xa8c02881af08fe) (w 0x412e8321063e 0x31e52a81ba800b 0x28c2002c13f0009 0xbb432941af938e)))) (q (q (q (w 0x189e072829084e7 0x1c1a063c1ab018d 0x14c1ed80b9118e 0xe544544629809a) (w 0x149c315468b8722 0xfcc37d840f08ba 0x6e405c802f118e 0x30c31480f10376)) (q (w 0x5444fc469b8766 0x6ec0dc82a30412 0x18a405f8321063e 0x13dc34583b30d36) (w 0x194a314c0c309f6 0xca435e469b898e 0xc7c52e82bb059e 0x1c1400081ab0642))) (q (q (w 0x13dc1d98a6107b6 0xca6029800509f6 0x82436086a101b1 0xbc18f8a5d13b2) (w 0x544078809d0372 0x1400083290376 0x29b41c8895a81b3 0x14bc1048a068653)) (q (w 0x27e234ec2a3036a 0x1c2453584d105ee 0xb5436b86db0dfe 0xa8c1d9869d02a2) (w 0x1ad4341818c89a3 0x14b410486c10a32 0xb3452a831f036a 0x134029832909a2))))) (q (q (q (q (w 0xc7c15d82a3018e 0x1440d5825d0642 0x427d84f70766 0x1942063c0d9000a) (w 0xe8c25c40d98c1e 0x97431443298832 0x4fc06380050002 0xe543f640018f8e)) (q (w 0x1cc42c940058722 0xb3c44540c78dee 0x18a61ca86a489a3 0x2942000c98b0001) (w 0x8b436246838582 0xb84518469d8452 0x1ade17b831e8d43 0x2642000c0010f61))) (q (q (w 0x163c31846d78286 0x1b8637082fc8db7 0x10e2373c5d30cd5 0x1bae2f9835501ce) (w 0x103a37fc9ff0d49 0x43ea470587e2 0x11041fd8a388003 0x1c5e2d2864e8e13)) (q (w 0x22a606483430869 0x158a46dc35306f5 0x130437b49038ba6 0x130437d490f898e) (w 0xfc44f444c7898e 0xfec221841692b7 0x15c428c8a089323 0x27660728820938f)))) (q (q (q (w 0x27624f0c66d0c79 0x11fc27b49d9849e 0x28061ec84fa93d3 0x10f2503c48709ed) (w 0x159a50fc0c90686 0x442516c43d0bb2 0x15a2517c26d03f2 0x28ce1a987090cb6)) (q (w 0xdf251cc3fb1025 0x27ea51fc3e50662 0x1f32520ca451472 0x271e1a18353138e) (w 0x1004523c3df0719 0x271c219837b109e 0x1d4c4ef800d00ba 0x13bc2f287c70ece))) (q (q (w 0x1e4c00084490876 0x292600082950bee 0x2924527c0bf0f45 0x1794277843b1482) (w 0x10ca520c0010892 0x28f2524c34d09da 0x291421c846b065a 0x94c06e80b30832)) (q (w 0x1641bd446b87f6 0xd341ef837a94a3 0x1744e884b5071a 0xd041bc4a5385c2) (w 0xa543c94a5b909e 0x32530c00114bf 0x1794224846b1472 0x179422483fb10a2))))))) (q (q (q (q (q (q (w 0x158410f81a288d7 0x227452948518ace 0x10041c64a538286 0x28fe02e8a3e94eb) (w 0x1d4c0d58a530ecd 0x277c3b34a53801a 0x17dc22488f314a6 0x296c02c875291e7)) (q (w 0x294e224800706aa 0x23ca53ec9c70f8d 0x29042358a53149e 0xfaa479c0010bee) (w 0xdca1f5c37b109e 0xdca520c37b003a 0x3240784a4f8682 0x29f40298449086a))) (q (q (w 0x22843ec4a5389de 0x23cc5308a530462 0x11ac00048f38002 0x294e15d863088d7) (w 0x1c46c88e902e9 0x39410d828d034a 0x18042be81ab049e 0x422485e511e6)) (q (w 0x1d9c0a18a168437 0xc8411389a5017e 0x237c23f84fb07aa 0x3413482bb0f46) (w 0x179421985dd0806 0x4224843b09de 0x1f1c4e3879291bf 0x23cc235821b11be)))) (q (q (q (w 0x237e25e88f088d7 0xaec530c24104d1 0x60417a831b10f2 0x15f43c987d90f9a) (w 0x23cc300821b08d6 0x86e00084490bca 0x221c235c2210b71 0x282c4f048f393de)) (q (w 0x179452f85fe93df 0x282e000821b0892 0x1f1c27789c70865 0x282c00084490bca) (w 0x1ffc2d289d494bf 0x297c3e387cd09de 0x17942fd857d0ada 0x282c000821b0892))) (q (q (w 0x3244e3843494bf 0x237c17a818104f6 0x1f643e682f50302 0x15f452f8a0b0f8e) (w 0x1794224821b0bf6 0x39c21a40018002 0x100c006421b86aa 0x271e303864e86ab)) (q (w 0x2402000c13f0001 0x297e14a8a0b9332 0x1ec24bbc30512ed 0x19b452f40018002) (w 0x21cc2e7841694bf 0x2a061e385ba94fb 0x13e2544ca65063d 0x1bb43984a6994d2))))) (q (q (q (q (w 0x5c376c5930656 0xc943f64a8b83da 0x61413a4a8d8b1e 0x61c13c4a8f85e6) (w 0x1b143608689139e 0xed41d885509523 0x252534ca691527 0xc8200cc0970032)) (q (w 0x63c1444a95845e 0x2a662c68630952f 0x56254dc4e50865 0x15642b14a9d83d6) (w 0x17843228a9f8ac2 0x2a8e05684069543 0x12de25d8389096d 0x12ee343872b0b25))) (q (q (w 0x1384395c3dd0a25 0x17fe33985fe954b 0x1072433c67110cd 0x14cc3a04aa7894a) (w 0x260601c89809553 0x13da555c19b050d 0xcd44d64aad88e6 0x2abe4c3853c935b)) (q (w 0x1b9633e86e50655 0x119e2b084670ac5 0x2ac62bb851b0a71 0x2ace03e82150121) (w 0x324cbc221132d 0x2ade06d8ab581c2 0x107255cc3fb0871 0x6844a84abb935a)))) (q (q (q (w 0x179c4d78684957b 0x1040d249af849e 0x15dc28d8466957f 0xeec1e04ac18bc6) (w 0x11241a983728783 0x160c22486009587 0x259e2248966958b 0x2b1e22583330829)) (q (w 0x210a55dc44b1575 0x2aec135443f887e 0x2b2e10a81a49593 0x47e08f81230225) (w 0x48e23b84bf09ed 0x29e16780a70641 0x9dc4f3818513b5 0x146c2ef49db84f6))) (q (q (w 0x9a4129869e959b 0xcd420e4acf84de 0x2b4e0a3850c95a3 0x158256ac3e90a19) (w 0x2b5e2f485af069e 0x2a0a56cc3dd0a19 0xccc20c4adb8bde 0x2b7e0fd817295bb)) (q (w 0x106a412c5ef1049 0x138c3334ae18a6e 0x2b961a9837895c7 0x293a573c4b30c81) (w 0xccc2a04a4f9482 0x2bae339886a95d3 0x15f4576c5e30bf5 0x2bc622689b095df)))))) (q (q (q (q (q (w 0x2bce20b83a30831 0xc6a194c329082d 0x8c418f4af58596 0xd4c2be884e95ef) (w 0x2bee2c185fa95f3 0x2bb257ec2f50ca1 0x178449c4aed8aee 0x51c2894aff8ce2)) (q (w 0x10cc02184369603 0x2c161d285a09607 0x29d2583c3cf0b75 0x213c21c8435078a) (w 0x1042f2844906f6 0x38c21e4a758072 0x29d653a85669613 0xdea585c0410871))) (q (q (w 0x5142874b0d9502 0x2c4617a8276961f 0x14cc2fd4b138486 0x14ce4048aa70b9e) (w 0x11ae330846b0cc9 0x19861fd8441141d 0x2c562368465082d 0x261258bc4ed1061)) (q (w 0x26161ab851b0332 0x20c258cc58d15cd 0x143258dc4dd088a 0xccc20e4b1d87c6) (w 0x2c861ff8416963f 0x14f2591c3ff15b9 0x13842864b258a36 0x21962698864964f)))) (q (q (q (w 0x18ea594c2f50631 0xe741d084150baa 0x2cb60698b129657 0x168a580c4e31601) (w 0x15fc3004b2f83fa 0x2cce16586309663 0xd4c2f28a7510a1 0x2cd628d8a758afa)) (q (w 0x230a59bc1990395 0x100421b48c38802 0x14f456f85389673 0xb2418d4adf8bb2) (w 0x2cf60cb81ca9677 0x16b259fc3090521 0x17b447d4b41841a 0x2d0e0cb828c91f7))) (q (q (w 0x2cfa5a2c6b50319 0xa4c1344b3f8bda 0xa4c0b38898968f 0x160402f81ca9693) (w 0x2d3602e83749697 0xdcc52083a50681 0x2d464028278969f 0xd524ebc30313ad)) (q (w 0x17bc21a843706ba 0x2d4e10c85ba86ab 0x2d560b3825104cd 0x15825abc5f10511) (w 0x11541c24b598bd2 0x17bc3514b5b8736 0x22b62f888ac8d47 0x5ca5aec44d0bf5))))) (q (q (q (q (w 0x8340c44b5f8046 0x1cfa5b0c5510aaa 0xf7c4d54b638a36 0x2d961ff868c9357) (w 0x219624c840110c9 0x2d9e1ee83e30719 0x2da6069880504ed 0x18ec0fe82af03bd)) (q (w 0x24443c04b6b8c7e 0x1e8a5b6c88f05b6 0x2f406287670966 0x17ac2008a9a96df) (w 0x1f341a9894e9537 0x253e2b6898b0ae6 0x20aa5b1c57b16c5 0xf442dc482b8946))) (q (q (w 0xec41a54b718446 0xbd4262886c96e7 0x17fe22885fe96eb 0x28e25bbc47310ed) (w 0x17c44bb4a398882 0x2de6168831a92ef 0x85c0e34b7b8266 0x2dfe182828696fb)) (q (w 0x6744b24b81831e 0x209e413842892cb 0x1fe25c1c5dd04d5 0x6ac14f4b8582da) (w 0xfec2208adc970f 0x2a0e28d8a829713 0x10f25c5c6d50df1 0x17f25c6c66b0baa)))) (q (q (q (w 0x193a5c7c5e10ce2 0x18b25c8c607098a 0x111421a4b938b26 0x2e5e199841a972b) (w 0xdf25ccc3431259 0xe8429c4b9b8742 0x179c14b8600973b 0x2e860ff85a0973f)) (q (w 0x175420d4ba38756 0x2e9e271850e974b 0x14524a6c2351299 0x18342e44ba9878a) (w 0x2eb61c984949757 0x226a5d7c4c51169 0x2ec60d883b10b7e 0x23b24b2c5f112c9))) (q (q (w 0x25c441348ed84aa 0xa2406485db085a 0x2ece26285f1050e 0x26ba5dac4b31405) (w 0xa4c4df49af852a 0x26a62b789a8976f 0x2a1a5dcc56f1339 0x178c2334a878ade)) (q (w 0x259e2f1896688cf 0x2caa57cc44915f1 0x178c5664b2b873e 0x1c9e2258726959b) (w 0x299a174c61305d1 0x12245464bbb8ade 0x27be30989ee951b 0x23ca0bcc00702f1))))))))) (q (q (q (q (q (q (q (q (w 0x17bc51948f38bd6 0x2ef609d8af69467 0x23d2193c5e9064d 0x23a45644135826a) (w 0x8f40ec823e9593 0x15942e68568847b 0x15962b889d4847f 0x5e22b4c66d13dd)) (q (w 0x122452b417980b6 0x1a2e1c9868a93ab 0xe12002c4890009 0xb8a4f7c47508fa) (w 0x2ec5094a578a32 0x29e42ea8ae09427 0xb84259863f0c86 0x7ec582841a95c3))) (q (q (w 0x212453c86430baa 0x295a5dfc4b305c2 0x2e8c08c4bc18ade 0x222a5e1c6431747) (w 0x814151809d14c6 0x229c13c81b504c6 0x98a531c1810486 0x90c53181b503ca)) (q (w 0x15c40db80110302 0x298e0a985190302 0x6da5e2c7370b59 0x221a5e3c183009a) (w 0xa5c2fe4bc98cde 0x51408c45fd8bce 0x128442441f983f2 0x1c2c3984bcb8c2a)))) (q (q (q (w 0x20fe14a883e8e17 0x2f361fb80cd0855 0x9d2525c5ed1495 0x154a5e7c2a3054a) (w 0x22961038205114a 0x2f4630985ed0bbd 0x22225e9c0cd0851 0x109c0668bd5868a)) (q (w 0x1c7c2674bd78fd2 0xd8c20b4bd98da6 0x11ec2074bdb8836 0x2f7618686e5070a) (w 0x2f7e06a824b04f1 0x2f8624488d1081d 0x103c317801709a1 0x2f8e0f1815c89a3))) (q (q (w 0x8fa5f2c0d316a1 0x195c2ef4be78b62 0x16c433546598cb2 0x14a40f5859497d3) (w 0x2fae2e185958a5a 0x221a5d4cba90a1d 0x116c37c4bed8cda 0x1be61278b4688b7)) (q (w 0x2a525a3c2cf0c5d 0xc2c4a54bef8276 0x137406e83549297 0xd4c4aa43558012) (w 0xcd45a649558bde 0x1834264864e969b 0x2fce400865097e3 0x1a925fac6f50695))))) (q (q (q (q (w 0xe325fbc4c90996 0x292a5fcc3e707c2 0x166431d4bfb8cde 0x176420d4bfd8e82) (w 0x13e41c984f697ff 0x30062c28b9e8727 0x62a601c33506f1 0x1c62602c6890d72)) (q (w 0x301e5d687198daa 0x622541c5791505 0x1a92604c6890d72 0x158a117c70d045e) (w 0x302e28d81970af6 0x1a8c1a98283047d 0x1a424b3c57d12ce 0x1aba348c0550cfa))) (q (q (w 0x622606c15b0d12 0x2fb235ac6c10d6a 0x131427b4bed8bc2 0x17842f187d2981f) (w 0xc84177869c9823 0x4e45034c138636 0x9e42e28552940f 0x17cc06f8436982b)) (q (w 0x17c0064c178806 0x73400d81c69833 0x7fc0fe81189837 0x1b4438a8490983b) (w 0x98c00a8c0c983f 0x75e0eb86e0981b 0x1bea370c29311a9 0x16aa610c4c3097e)))) (q (q (q (w 0x63c4584c23840e 0x179c143828b1163 0x22c449b4c25852e 0xc0433548b1850e) (w 0x2d0e2f88b42926f 0x309e12180d304ed 0xd2a614c5f11815 0x2b12615c6fb0de2)) (q (w 0x6045f24ac58bca 0xa2455f828a97cb 0x30b61a1823e957f 0x23e25fac30d17e9) (w 0x15ac47cc2910686 0x2d7c29c4c2f8be2 0x3542144b5f8a76 0x30ce262842c9863))) (q (q (w 0x34c4f9c9f311ed 0x25e64bc841a986b 0x9ea61bc24f0511 0x30ee4d48c39884a) (w 0x30f60f481ed0a55 0x21e60c08a3710f1 0xc7a51bc1e90641 0x11ec3154c3f827e)) (q (w 0xc244ac4c418c12 0x60461d8be49887 0x30ee2e8826697cb 0xbd443c8c3911e1) (w 0x1145854c398302 0x3116303862c9617 0x103a623c47712c5 0x54c1314c4987de)))))) (q (q (q (q (q (w 0x30405b8a909897 0x230626288c0989b 0x2a762968a9d0a51 0x9d2627c24504c5) (w 0x1abc0ac4c518492 0x315623d870498a7 0x5460a8822d0375 0x2a1c21280d316c1)) (q (w 0x36c4934b618a32 0x26a2493c3ff04ae 0x36262bc183068e 0x8343634c5985e2) (w 0x24ee222893a98b7 0x2b52541c5ef1505 0x5fc4634c5d8896 0x3ac3f44c5f8d82))) (q (q (w 0x334068830c98c3 0x182c161862c98c7 0x319e14987e298cb 0x2bd2634c67b0cc5) (w 0x34c3f44af5827e 0x31b6225850c98d7 0x34c016802b1231 0x31be1f485109233)) (q (w 0x1b12638c67b0ccd 0x2f82639c2f705e2 0xd942a04be187de 0x5ec13d436d86da) (w 0x31de0f1826298eb 0x280263cc4bf0d49 0x6b44534a018906 0x8442a94c7b8632)))) (q (q (q (w 0x6b413142118412 0x2bde0a08af698fb 0x31fe01680330371 0xb346394c818696) (w 0x2fea642c3211907 0xb444a24c8789c6 0x1fa41db842a928b 0x322e06b830c9913)) (q (w 0x1b12646c66f1395 0x1a2410482a303d2 0xc7c19081b90376 0x323e07580ed01a2) (w 0x6d40778a3702b9 0xd1c2154a378372 0x324e631830d1923 0xe1419584550e09))) (q (q (w 0xa44864c958dde 0xa60c183470372 0x4b401f821d0349 0x325e0a28b3f0612) (w 0x1b3c15482a50631 0x103c5ad85289933 0xedc22e86fb064a 0xfbc64787e90856)) (q (w 0x32642e480b90186 0xfbc6498689118e 0x146401480b90186 0x17243128bba8053) (w 0x1b7464c82d502b2 0x1a241518c3d0d5e 0x3ac543831f0642 0x2a1420742a38a32))))) (q (q (q (q (w 0x2cfc3b64625864a 0xee42d646dd8eb6 0x2eec0d6899d1352 0x2994399873d1476) (w 0xe1426489fe950b 0x6b44ce85a70d8a 0x1ccc5428a3b1776 0x8a41168c930d12)) (q (w 0x3ac6444a3b98ae 0x11ec15486fb0636 0x182c52e82c10b92 0xfbc34488c70d8a) (w 0x1722154c0b90186 0x138c64b4a8588b2 0x109c1dc89c696b7 0xaa451d4c898996))) (q (q (w 0x1894014822d0452 0xa61f7851918ae 0x28ee05c80c304ba 0x318c1868c7f0855) (w 0x82416a831698ff 0x5440dc818d03aa 0x32020eac0eb01da 0xfbc3f4842b076e)) (q (w 0xfbc63f86f5191e 0x36216ac0b90186 0x31cc2658c979846 0x1cdc64b86c09937) (w 0x18942de86508e6f 0x325e39e83851846 0x1cd42e286250da5 0x36430785ab055a)))) (q (q (q (w 0x325c35486c701ea 0x148c160862c81eb 0xaa436081b70b7a 0x231c34086b3031a) (w 0x2e406180ed01a2 0x2972154c229045a 0x148e37d86c108f6 0x16ae23d86090c5d)) (q (w 0xaa207ac0f517b1 0x138c5fd87d713aa 0x27fc3de87930fb2 0x3443448c8f0d3a) (w 0x325e05c80c30fd2 0x1e4c3eb8bfb0fb1 0x75434e8c9b0f7a 0x1a2439e86d90d66))) (q (q (w 0x318c0a888c70d02 0x54625e80ed01a2 0x1f5c0db82e114a9 0x2fd402680330ece) (w 0x17d40a8842b076e 0x325c05c80c307de 0x54612e8a3b017e 0x2e406182a9191d)) (q (w 0x16ac07a41d593aa 0x1340788313062a 0x8b41148523118e 0x75421583b705aa) (w 0x30c1f7815113aa 0x28ec05f8c970172 0x2e4061802881eb 0xec423a86fa8053))))))) (q (q (q (q (q (q (w 0x13e4213839309ee 0x1a2c27d415187de 0x5442618c2113de 0x4fc0688c63118e) (w 0x130c0268bf482a3 0x5443f4842b01e2 0x3d4014813f07de 0xa605c80c304ba)) (q (w 0x3d617084ad035d 0x3d2014c0290eed 0x164431640f5828a 0xbcc17a8bc482a3) (w 0x315c5f28565118e 0x7561db8bf4835f 0x6e2154c0b90186 0x5fc026827b0626))) (q (q (w 0x2e40d782a900d2 0xfbc47b83b70186 0x276a0d7c0d30fd2 0x6bc3bb42a985e6) (w 0x80c0c640298052 0x6da0d7c1b70376 0x344026842b0066 0x34406686e485ab)) (q (w 0x93c59f87d8862b 0x182c5c945238f26 0x1b661278b3e8d17 0x5740dc81d10319) (w 0x323a0c6c1af17c6 0x34434489ff0d3a 0xbf418b41af819a 0x5740e981d103d2)))) (q (q (q (w 0x5ec29142fd97c6 0x1abc0d782fd036e 0x3b434086890dbe 0xa412e80c301d6) (w 0x34406680d30192 0x152c2e441af8fd2 0x1a2a17ec2a501b2 0x323c34e822d0582)) (q (w 0x231c05f8c210926 0x1a2433e87150e62 0x115406880c30172 0x183c17e831a862f) (w 0x2f8c34e81b705e2 0x11f417ec4cf191e 0x6bc22a831706fe 0x6341f7871f01d6))) (q (q (w 0x1a0435986890d5e 0x34406180ed0172 0xc5e12e802901a6 0x63438f80eb05f9) (w 0x1a0435986890d5e 0x97406980d101da 0xdfc1c0839109f6 0xfbc18b840f062a)) (q (w 0x2e406181af0052 0x2f8c16a418d81d6 0xbf63588c7f061a 0x6dc307854f0ca1) (w 0x1abc5f1869d0626 0x7a43258318862b 0x32642a6815d0b92 0x1abc18a81b90376))))) (q (q (q (q (w 0xc561db868917ea 0x2f8c18986ad0e6d 0xb5464081e30452 0xedc0788315068e) (w 0xc5617e86f50856 0xc6c2a482a50b91 0x1a74639860f01b2 0x15342e44317845a)) (q (w 0x28dc64c864b0927 0x2fd43578317063e 0xc5402680ef0d12 0xbf439484cf01df) (w 0x97401480c30172 0xfbc0c6842b076e 0xedc4f781af08aa 0x63417e81af0856))) (q (q (w 0x97401480c30172 0x5fc5fa431587de 0x5fe17a8c3904f6 0xedc22a84cf062a) (w 0xbf439481af0856 0xa406180b9031a 0xbf44f783ef04ba 0x97401480c30172)) (q (w 0xfbc0c6842b076e 0xe0464a4315835e 0xedc0774317899e 0xfbc06180b90856) (w 0x1ca421583b7062e 0xfbc06180b905fa 0x10ac1db817e81df 0xedc077831707de)))) (q (q (q (w 0xbf439481af0856 0xa406180b9031a 0xcaa077c3ef04ba 0x3bc09f84fb0722) (w 0x30c05c82fd0dde 0xc54207825d0052 0x2f8c0dc402987de 0x1b41c640ef836e)) (q (w 0xa6014877682ff 0x6365f9854f04f5 0x6be1f486750a21 0xc7a0dbc8210f0d) (w 0x1e1a17ec69d190a 0x1dec3c2877d190e 0xc5e0628780862b 0xe12291c6890d9d))) (q (q (w 0x1324265860717c2 0xa601483168a97 0x542345c13f09f5 0xc2c4834151859e) (w 0x19aa357c5e90b62 0xc2436fc12d16e2 0xd2c2a485c88df7 0x1c7e1c1845917e2)) (q (w 0x172239bcb450d81 0x6842b349d5854e 0x1814139828a946f 0x440524a3b8b96) (w 0x4400a81ba814b 0xee4306838494ab 0xa425a2c6550ca6 0xb0c6274b938bda)))))) (q (q (q (q (q (w 0x2f8e2e0862a978b 0x6925f2c66f0f79 0x6042ab4bfb807e 0x313e00b88969873) (w 0x31fe2f485b11791 0xd2a4f2c0d513c9 0x9242e44c818302 0x275612489d4990b)) (q (w 0x3212647c1ab0051 0x3841434c858c16 0x325e17986c4992b 0x27d2627cc4f081d) (w 0x1682126c8b3049a 0x46432083ab183a 0x18fa1d5c61305c2 0xf741c649f58cf2))) (q (q (w 0x21ae4358766983b 0xe3264ccb670a19 0x1d02254c4990952 0x324c1c24c9b8742) (w 0x30c20780b9064a 0xef440b4c9d87de 0x103c1928bd9076e 0xd0c2154c9f87de)) (q (w 0x1634529826c9943 0x294e29e85410bb6 0x77a458c3091161 0x35c3d34ca38616) (w 0xbcc4f2831f118e 0x297405386c4994b 0x19c0124ca5994a 0x1dec5998796994f)))) (q (q (q (w 0x18c418888009953 0xb4215480197c2 0x2e463180f1061a 0x2002655c3ef027e) (w 0x20061f7840f0732 0x2abe0b38587155d 0xa2656c5c104c5 0xe441c24caf8526)) (q (w 0x103c00b868b1956 0x1a2e26184bf07de 0x2f641db88f70f25 0x32ce1f7868b1963) (w 0x246426882a917e9 0xfbc2158b4714ba 0xcc4ed8bf48553 0xaa4078831104f6))) (q (q (w 0x34c21580b90553 0x5c3178b470f26 0x11741c183ef081e 0x1c4465243119966) (w 0x34c26788010e42 0x103c1c0837f002e 0x2d1c154437f87de 0xaa65ec845d0b56)) (q (w 0xe0e1f783b711ed 0x1c4613685db0a79 0x1dbc0b385870576 0xe641bf878f0c62) (w 0x1a2c6478311064a 0xc461f7840f0646 0x1f5a390c57b1649 0x15ec3c843118622))))) (q (q (q (q (w 0xedc1de85410aa2 0x5342938bd90f1e 0x16ac2e085bd04c6 0x32a4165858d0c5e) (w 0x1a2c647876f0ef6 0xfbc188840f0646 0x23dc06982a88a4f 0x103c00b83830172)) (q (w 0xaa6345852707de 0xaa41cc837f1951 0xfbc188840f0d16 0xaf416386c48553) (w 0x149e062878486ff 0x1f4a154c3110552 0x1bbc1958c9f1042 0x10ac0648c631686))) (q (q (w 0x5c3458bd9076e 0x32bc12783ef081e 0xc943e343118552 0x103c0148b490622) (w 0x32188c2a907de 0xaec134476f81b6 0x93c657862f0f0b 0xc5c154831108ba)) (q (w 0x3416b87e48623 0xa2407080db031e 0x93c2f683091042 0x1de405f876b08bb) (w 0x32bc18887df191e 0xaa618885270552 0xc4640b8b411351 0xcc293c90b12b1)))) (q (q (q (w 0x1de63b28bf50bd2 0x184c3de866f10d5 0x1f6434580bf0552 0x1a2e09d87468553) (w 0x1de2388c5870e21 0x146429647479926 0x20060a285108ef3 0x1682154c2a9062d)) (q (w 0x464320806b00da 0x17a41858be890d7 0x2566472838c9217 0x27bc4edc0c31955) (w 0x1d22592c2a90986 0x3ec032808b02fe 0x32c2032c1150232 0xaa4244845507de))) (q (q (w 0x2f94424417f8fae 0x184c59282a908e6 0x30c05c87469093 0x19bc1db84cf0e52) (w 0xfbc3b088fd01a6 0x1ca630982a908aa 0x1ca4245838317b1 0xaa422a87931092)) (q (w 0xc6a0bfcb2502fe 0x155c3dd43838582 0xef4144817b032e 0x17b45ec8309076e) (w 0xaa422a84890e53 0x1dd40bf8caf049e 0x1ca23a3cb25191e 0x1f0442b87610916)))))))) (q (q (q (q (q (q (q (w 0x93c15484550e8e 0x323c3ba817f195e 0xedc486448b964a 0x115441080c917b2) (w 0x93c65782a90912 0x1d1e064890c8e53 0x1ca2424c301152d 0x206a394c17f164a)) (q (w 0x2fc3b5866f1332 0x1ca40148caf08ba 0x5fc15484730916 0x12c078417f8f02) (w 0x5fe062817e8097 0x45403580f903bd 0x1b8207cc2db0232 0xbfc0ef42a982ce))) (q (q (w 0x5fc3ec42ff860a 0x175c0b3886a82ff 0x1176170826904de 0x27ba245cc6109ed) (w 0x4fc4ed84f90762 0x5fc1f7848b084e 0x64404180468917 0x1df45a487b88107)) (q (w 0x32441687928323 0x299418e47298fd2 0x1ca60bf8728863b 0x154c5ee85bd17c1) (w 0x169400783451772 0x65c335800d0efe 0x207c184817b032a 0x109c2eb825709c6)))) (q (q (q (w 0x3440668315036e 0x1dec2f687e90192 0x5fc1f787290efa 0x1e4a007c0290916) (w 0x31ac0078781195e 0x13c41c6400f82fe 0x55c131417f89d2 0x31400741b7858e)) (q (w 0xc5626a838c801f 0x1cfa245c24f1685 0x154e2c08b430bb6 0x62a007c00f0fb1) (w 0x2f7c4f285bd8412 0x318c1d883848e53 0x30c27c89ed0726 0x20e23b5c4c501d6))) (q (q (w 0x11740af80730bae 0x1f94137811904d2 0x11762c0873e80e7 0x152a3bdc19716ad) (w 0x65464a477d98c6 0x223c17f88589037 0x153c106818a903f 0x20b617a8bf304f6)) (q (w 0x20e635c86f30695 0x834019886b8316 0x10ac5f9827b0a9e 0x3c17a84cb07de) (w 0x8344354999991e 0x195447883b90a9e 0x109c0188c8f05ea 0x21ae00787e907de))))) (q (q (q (q (w 0x14b4061859102b1 0x327428c840d0a52 0x26fc55b848b0f76 0x1324647854b0d62) (w 0xa40c88caf0996 0x207a0acc00f098a 0x2edc37c88e9156e 0x5643e04191849e)) (q (w 0x13140148caf0322 0x1acc4164159801e 0x9ec06180330d02 0xbd406988fd13ce) (w 0x131464781590f1a 0x30c1864159801e 0x297412641918172 0x2e4061840d112e))) (q (q (w 0xfbc2a584cb0992 0x936007860717c2 0x18403e82351319 0x4ec08a874905ae) (w 0xb407480f10152 0x103c0c88473004e 0x152c014841f049a 0x1d6c0a283ef0856)) (q (w 0x2a60ac800f017e 0x14842e4809f0d9d 0x103444b8a5d1166 0x27e37b8607002e) (w 0x1d92290c9bf0019 0x1484014445d88ba 0x32bc05480e101b6 0x6bc3a440a98152)))) (q (q (q (w 0x11cc01680f10276 0x17d4126840f0322 0x152c31084bd0c8a 0x1d6c0a283ef0856) (w 0x6be0ac800f017e 0x51408a89a705ad 0xd1c290876501ee 0x11cc2468191004e)) (q (w 0x12f41f7809f081e 0x2f840ac84cb0992 0x122c007854b0c0e 0xfbc2158029195e) (w 0x1c4204fc1af0152 0xc8c192878f02ce 0x1f4442b87648153 0x36c0acc48b022b))) (q (q (w 0x6446498027001a 0x2fc4df80b907de 0x1f2442b8762835f 0x1f4406d8552849b) (w 0xd2c42b8027001a 0x189428b851908ba 0x30c0d786f5070a 0xfbc05f89bf049a)) (q (w 0xd0c00784cb0992 0x1e4c0148b49195e 0x27e1f7842b013e 0x27c00780c30ef9) (w 0xc6c15286c2835f 0x1acc32686470b92 0x4545b088170a32 0xfbc07580bf049a)))))) (q (q (q (q (q (w 0x3346578425191e 0x32bc5a4848b035e 0xa404f80c90f26 0x34c4cc409f801e) (w 0x57c17f409f813e 0x19240c4899c835f 0x30c63142a585ee 0x181c5f0847b070a)) (q (w 0x3c3f483ef081e 0xfbc21389c70772 0x29ec294445d801e 0xd1415185190e3e) (w 0x454291824d0dea 0x122c06180bf0322 0x3244ff8c8f1692 0x27420784270062))) (q (q (w 0x1e4c65787e907de 0x27c22e800f0052 0x27420684d0822b 0x27fc30387e705ee) (w 0x1fa41f784270062 0x2eac64e42a3801e 0x56412683450a32 0x1ca0acc3ef1692)) (q (w 0x25240a282e1095a 0x2fc0ac878d0f2e 0xeec03240738192 0x1961a58b73075e) (w 0x1945eb82a508bd 0x12b405486e5168a 0x1e5c4a4814505c2 0x323c0398caf0f1a)))) (q (q (q (w 0x1acc18686f5081a 0x3cc07680eb0d02 0x5c46386a7017e 0x2741f784270062) (w 0x2ebc00789ff0fd2 0x27400b840d0a46 0x109c01889ff0052 0xa8c00787e907de)) (q (w 0x223a007c09f022a 0x3a014c2ed10b2 0x3e3c0809f10d6 0x17c45b189611815) (w 0x1944611831880cb 0x3e062800e80e7 0x27617f88c903bd 0x180204fca270631))) (q (q (w 0x158a054c58908a2 0x114430140ed92c2 0xdda08ac67101e7 0x2fc3b041598646) (w 0xa8e1108960849b 0xfbc3f4876b084d 0xf8c1988374854b 0x177c056800c8777)) (q (w 0x181c4a2440d8a3a 0x117e00787d488bb 0x4fc268c47f181d 0x93c47482fe8a2f) (w 0x65c448840c8a43 0x14844d78289031e 0x2d2446c826902ca 0x103622f85e7049e))))) (q (q (q (q (w 0x22aa22ec45d0ecd 0x1e0422f85e7081a 0x14865b8812a881b 0x15fc3fe82a30e7d) (w 0x179c14685db050e 0xa5c14987828547 0x275a206c00f081a 0x240a291c1df117e)) (q (w 0x17a42c0890b0b62 0x13143f4454b8326 0x15e02b8a188aa7 0x77a267c2f5099d) (w 0x1fe40ef45918b32 0x18962c08b368c07 0x223c5aa89830c05 0x180e0e581cf042a))) (q (q (w 0x1d9a291c2d70a45 0x21ec29d464785a2 0x16844f046a78a7a 0x59c30146b18ad2) (w 0x1b0e0198bf48c07 0x14b2367c27b11ee 0x6441c28711864a 0x1c7e2f18b308323)) (q (w 0x6423a4c40d0f25 0xbac26584c91922 0x146406983ef0fae 0x2a42e8826b029a) (w 0x4543ec80f30ce6 0x21a43e687490f8e 0x16c31240a988be 0x1784336885e822b)))) (q (q (q (w 0x1dae17b87e68c4b 0x145e3cb85170f19 0x9a41378251105d 0x154c3de477d85ae) (w 0x2a4206851701a6 0x15e11b80568a2f 0x163c6108c91118d 0x1f2623f86308f07)) (q (w 0x9bc352814d0e21 0x1f2415d82c1059e 0x13dc26181230f06 0x1c4628c83ef08fe) (w 0x32443448c530321 0x2e428c871103a2 0x13dc26181230186 0x34c09f83ef08fe))) (q (q (w 0x217c2a586768323 0x1df43b341d18b12 0x64460887cd03a2 0x13dc25e80bf0356) (w 0x1ef43a4813f08fe 0x1f1c22f80a90a2e 0x90413b41918fae 0x34c17a82e104d2)) (q (w 0x154a0e8c78d049a 0x7460e8879301a6 0xb8441b88e110bd 0x189431080bf0eda) (w 0x2a40c881d10b12 0x2cba054c45f081a 0x1a3a0c8c53b065e 0x59c557898706e2))))))) (q (q (q (q (q (q (w 0x9ac2e885890c02 0x746054845f02ce 0x32079c67301e5 0x180c02d805f11a6) (w 0x117c2c480a903a2 0x126c255838c8153 0x2a6054878083a3 0x3c05482990fa9)) (q (w 0x103c1918a528153 0x10362da866a849b 0x17ea054c0a90f01 0x2c3a22fc5e10ce2) (w 0x97c2964517895a 0x27e17b809e8c07 0xd7a347c343084d 0xd7e1bc837d0786))) (q (q (w 0x19d2388c5a5047d 0x26cc0e447498c8a 0x173429e478382c6 0x9e41db86c28f93) (w 0x1b0e1f7842b0fd2 0x2d0c143865d0ff9 0x257c006481f832e 0x207e2bf881e905b)) (q (w 0x9e2417c02b0aa9 0x15ec59e485f82f6 0x21ee2c2860090d7 0x732448c3050521) (w 0x23260cb873f06d6 0x1c42469c34717a9 0x161c4c247118686 0x23f63448c7291e3)))) (q (q (q (w 0x240e28b8aa51005 0x18f24a2c2ef192d 0x314054495f8b32 0x261616d863e9307) (w 0x158206bc0d71921 0xf3c4e5498d9942 0x2332331c6130cc6 0x15f449c48cd827a)) (q (w 0x24e62c189389333 0xc2c447895f1371 0x5c429e495f9396 0x1042b349b3866e) (w 0x275e4c58776937f 0x1c824edc5b10ac5 0x276a390c33702d2 0x276e2f481df11ae))) (q (q (w 0x18fa44fc32f113d 0x23b40ef44a18942 0x28662b88a6691db 0x1d82529c2f50635) (w 0x5ec3884a678266 0x193c17889628e23 0xc0c65149638ca6 0x7fe0ff81108607)) (q (w 0x14524ccc5e31331 0x25b44014a7b828a 0x200e0a28517154a 0x292a483c5b9120d) (w 0xf5c27c496d897a 0x2a96344837e952f 0x16420bfc17f1495 0xbfc47645918c2e))))) (q (q (q (q (w 0x18ea476c6410b32 0x1a22525c597096a 0x1340784aaf8186 0x18fc2c88642961f) (w 0x198c483459185b6 0x241e64d863a8cc7 0x2592448c19d1121 0x1b41d64b258b62)) (q (w 0x165c19784b507ca 0xc5618a850e9663 0x22420a7c14f04c5 0x11b420342638be2) (w 0x22b415c80b18162 0x11144aa42b984aa 0x122e149848a88db 0x252a448c57114ad))) (q (q (w 0x79c53f494b89e2 0x24de2f6893692ab 0x207a516c5ef1459 0x1604464481f852e) (w 0x22960c288a49193 0x1ca251dc5d71475 0xfcc5ee40038006 0x1ca6170884087e7)) (q (w 0x106c29b81fb1609 0x9a42eb86410bba 0x14de170826f0966 0x15a52bcae1177d) (w 0xb6c47640578286 0x2666339899891db 0x272e4e58c7f16d5 0xad253fc4e312bd)))) (q (q (q (w 0x60413d42b58afa 0x2c162b6898295c3 0x2cde2e585d70521 0xdec11f83c90b75) (w 0xd5c0cc80470106 0x77c30b82b8808f 0x2e14041c88f05fe 0x15e4127851b04c6)) (q (w 0xbfc4c7809c8793 0x263e56c838c8c2f 0xc5256cc0fb0251 0x137c39543159752) (w 0x2d0e42b88e68e57 0x25425a2c317052a 0x1f625a3c357033e 0x1ef43c980d30aa6))) (q (q (w 0x4ec0784553968a 0x26944504b4580a6 0x274617089d096ab 0xdda2a9c5530fa9) (w 0x1e4a5b0c0f10092 0x2b5c1c64b7394be 0xbb413b4ba98afa 0x19b42f08ba90cc6)) (q (w 0x9b412085db01a6 0x15a435881d903f6 0x19b41708bcb0c7a 0x257a331c8e716e6) (w 0x2f2c525838d09e2 0x239c33685e10c26 0x154e2a983170cc6 0xc2c20646638faa)))))) (q (q (q (q (q (w 0x16bc550440d89e2 0x17fa358c51b0aee 0xc5c33185e7052a 0xb840fc8a788bff) (w 0x25220fcc673095a 0x198c18b81f90bfe 0x29e605f87568bff 0x2fc0698ae10ec9)) (q (w 0x23fc17a8a791332 0xc5c33181f90bfe 0x2bac2e5893883f3 0x16cc54f45ff8ce6) (w 0xf8428848ff871a 0x198c2ff88e687c3 0x149a0fcc1f9062e 0x2fc06987650302))) (q (q (w 0x26642f086130ce6 0x297c4a4861315d6 0x7e43098aeb14f2 0x7e63ea8663062e) (w 0xfbc06180d30d9d 0x178440e452793ca 0x198e5a187928bff 0xc5c14c80f30aa5)) (q (w 0x1eea079c7d503f2 0x1dda0fcc7750ae6 0x131415245538ae6 0x26cc55b83c8854b) (w 0x275c2a987cd0a36 0x102420f82a1053e 0x3cc007856d0bea 0x1a3e34785668793)))) (q (q (q (w 0xecc1c884bf112d 0x103c27d88f5002e 0x12063b384810272 0x1b3e3de866f14fd) (w 0x1b8a40ec3dd164d 0x159c11083430e8e 0x15b42f8819d12ca 0x32371c51b001e)) (q (w 0x16c45ac874786ae 0xfbc24087290a46 0x26cc5c2851f0792 0x1f642b689d70a36) (w 0x3c18b85530f9a 0x1f642f486cf01e6 0x3c4eb85530f9a 0x20a240c31701e6))) (q (q (w 0xf24204841f0dc6 0x1f3428d8317170a 0x3c2b689d70aa6 0x132c293408381e6) (w 0x20c3c982f518d6 0x3cc00785530902 0xf2608084708107 0x12063e5856f0fa5)) (q (w 0x169414882ed0ca9 0x3242b3823f0bb6 0x17c444d84290686 0x151421346cf898a) (w 0x130c48c8bf48a8b 0x31ac06988f701e2 0xfbc05c80c3027e 0xe442b786e48dc7))))) (q (q (q (q (w 0x3c427d802d0dc6 0x2e409f80d311ee 0xfbc2078017001e 0x223c4fb81de8e53) (w 0x198e14986629137 0x1b8c06287930f02 0x1f1a371c0830a86 0x9c433148f59382)) (q (w 0x3232331c0c50f02 0xbb417a87d90bd2 0x23dc25e83b70a4e 0x1ef4331879318d6) (w 0x150c04183ef0dc6 0x3cc00788f50a4f 0x176c12a89da8cc7 0x9560cb830116ae))) (q (q (w 0x3032032c22100c9 0xa22371c1d3057a 0x18e444d818f16fa 0x59c2a087c90c6a) (w 0xaa416f8293049e 0x30c64989ee8c73 0x1f343f087290172 0x9e2394c3ef0f7a)) (q (w 0x1d9c2a382e111d6 0x1f3406980bf11ee 0x2d243c9816707de 0x3c0418663062e) (w 0x2552041c0f30a4e 0x20c3d14527857a 0x1f8606884288cc7 0x226e199844b154d)))) (q (q (q (w 0x23ae24e84af0719 0x1f624a4c3ff1095 0x131451d496d92da 0x28ee11486b693ef) (w 0x297e3a9814518b9 0x3ec0908bf90125 0x4b253cc1130243 0x15e443e4a7f80fe)) (q (w 0x207c1514a9f8a36 0x21ca151c197052e 0x207e2f8857f052e 0x105a570c21703bd) (w 0x845d24aeb8bba 0x5145d181190c82 0x7d40e44b27894a 0x1ff447c4b4383f6))) (q (q (w 0x193c17685a5047e 0x131436785bf0fde 0x12b43ae45bf8be2 0xb45fa46cf894a) (w 0x1960328c288ffb 0x48603381450241 0x23e615f82cd0d89 0x17a433784e31395)) (q (w 0x16c02349cb8c26 0x2d5a023c58101c2 0x1694176856b0bb6 0x10b441387ef0686) (w 0x30d25b9c5f10852 0x34c5f985a5185a 0x272a5bec0d318ea 0x1c4441349cb8d9e)))))))))) (q (q (q (q (q (w 0x131406988c116a2 0x23062be88728e23 0x15f445c4b858bc6 0x12cc4c24ba98bc6) (w 0x2eae3368ba8930b 0x2c7a5dfc44b0e89 0x12945df8b1f8896 0x10743a188089797)) (q (w 0x106a3a1c4b31096 0x30ba5eac73f06c6 0x174c2eb86050e2e 0x1a3a139c60504e6) (w 0x106c5ff858107da 0x12cc31d8741074a 0xce619c838c8baf 0x20c3d18bcb0f79))) (q (q (w 0x16fc2bd85d68d1f 0x13142f8819704e6 0x1a3c05e87670f26 0x2ecc18289848baf) (w 0x2f0a139c4c504e6 0x22bc5b689a50286 0x9cc3e3817b033a 0x9ce25989d70eee)) (q (w 0x15e42df819d0b21 0x2f43b384b304e6 0xc6a139c7d50f26 0xa841394717827e) (w 0x20c3d1868f0bae 0x112c023872684e7 0x5e439340478c8a 0x1b3c023829d163e)))) (q (q (q (w 0x2f413986450cf2 0x24b443140478106 0x150c01381a117ea 0x1c9c1c683af07da) (w 0x10744d8832d07fa 0x1b3c05b80c10896 0x20c05e86450cf2 0x11c13987930542)) (q (w 0x9e3c080830f46 0x1c32023c0d1161d 0x10a441383b907ea 0x9ce262842d119a) (w 0x12cc30a83fd11c5 0x175e0698b748773 0x9e0138b2d0f01 0xa8e2bf82a30bf9))) (q (q (w 0x10722fec81f004d 0x1e4a347c9490e3a 0x17f604187a30bfa 0x19cc2268aed0e89) (w 0x1a3a367c0270f7a 0x68405e876716de 0x16fe2be844f0b7e 0xdf420b83570e49)) (q (w 0x1a3e2be844f06f6 0x17641ff89810019 0x1a3c20b841d003a 0x1a3e2f1857d089e) (w 0x16fc392c29b1181 0x1b3c2fe80270bc6 0xf1c1c640278cc6 0x9e59680268b7f))))) (w 0x32250c4a10719 0x17641ff8361146e 0x107420b868f066a 0x2fec57d0bc6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(1,10847144930335655264275),(2,68725181653069),(7,66527433515093),(12,7674638256168252850309),(19,9335092931775525740597),(20,626454788412605287701530460223),(35,47831507533831),(37,17593662578695),(40,468429889805295621),(43,779215654804922503),(50,9371986446865275478185),(52,30239321489415),(57,110621398517228526578942012),(65,16979255381),(67,113260906021007),(78,67102135280663800793243798),(79,69827176136751),(81,1270064574820999191),(82,57177356419077),(83,68725651120160),(84,761165517469425716),(87,100067639189659),(88,117661972979867),(99,4021840617514677665836),(107,463918595878346759),(108,69826370846779),(118,628947897455209185316324098214),(119,722988418703555085364703068164),(121,139096274690133),(122,76473708702630277484445853),(124,9335043388883304947857),(126,9224371956933029240979),(138,1040432680335081607),(143,1004423673720004748),(144,68007870329103000978653317),(145,563003285842878496),(154,53332622876701),(167,270245118056177705),(168,68727664844845),(172,1044949476047913029),(188,8523422683936004055175),(191,1153061709319602359),(198,4685936904520669257750),(200,76170886956420411942215844),(215,860288146289795237),(216,572024229395554336),(217,3099287206958534279172),(219,55528894382125),(232,123709890871453),(234,3763563672035219521540),(235,4648863265240792809516),(252,8486511172590022500448),(255,8744603462786767626394),(261,30239925592079),(263,120960776315085),(264,468430992672546863),(269,999917878961954951),(279,27203819665191653647720494),(286,11879645328),(287,1071984270166769830),(294,574473395910049398820843462738),(298,77077581330115492394139817),(301,71333560125763489279221905),(305,1040432131183337622),(313,38386973832972478852702230),(323,855785096552431766),(327,828761848849604741),(337,1121523313090568342),(338,69825498636373),(340,1031427681043259561),(345,76774980719648480066453646),(346,1153058409308151989),(347,1108009767241474203),(348,5071174397523272421231499501068471),(354,68725651234845),(362,3837314625581896466439),(363,103915996954781),(365,139100905914525),(369,3837377684774584754217),(371,138551150149788),(372,1148555906038276252),(373,69827377741879),(382,14905541200598582689821),(383,12819292332),(384,140200551833772),(385,17114325164),(390,224851335888900),(392,906210194384796718875747663942),(394,77380661308244735987122336),(395,1474645),(398,31435871794157193961791520),(403,631425591586668718407550746814),(404,76170591758970140204089500),(412,1031444175731146949),(426,1040455223477985427),(431,70126184012817578937352326),(438,1062975419496824969),(447,222105442885678),(449,68723637968928),(450,224306412503116),(457,53332622811168),(469,77078356079875580388180125),(476,1139532766214004893),(477,8302007723402040770693),(479,1121531561642492073),(480,38387453479846891496267846),(484,9224371956933029675195),(496,77379554490089513927573649),(501,70125962651884296510505096),(505,309515236103133249538357248004),(508,14351972260597132320786),(518,1148555360443424943),(538,999917878962077846),(541,140202229817479),(543,123709823836373),(557,14757823148216879308818),(558,85770430816341),(559,1148554809748234456),(563,9187550532977523703905),(565,77380661420849021262217422),(566,127008694296791),(576,9371981942711529709673),(581,1040432131384615062),(585,4501469469831491633191),(592,77380587633850734446346397),(596,139103322218702),(603,1135030266232471708),(605,4021840609816753848364),(611,1783495277937418316),(615,105784551419033652879155255),(616,4686035998007800537120),(651,9445872500154973225117),(656,8818579617206003564698),(657,1148517422460141725),(659,37480722140568683440119854),(665,5192923331458787924176897320853715),(667,1139527816062607517),(674,4095650118955552137298),(677,1148544913472086185),(681,92367097765991),(684,1121523314164293758),(686,68727664902197),(690,495452590638030889),(692,1148557009912176828),(712,9445872502353861918877),(714,110016824845891428028088388),(725,68725584339004),(734,10847144917140509089798),(735,131406270963916),(747,69825498636343),(766,9187519001182055604407),(767,1148557009912398040),(769,3837377684774584754227),(776,14905536733288342437946),(779,67102135271650004267352209),(782,9076816018191502762162),(785,37782953708079925550268453),(786,9408979025202364457129),(787,9076766462650871070886),(788,32946549363266367393218604),(796,76473118411307575621886121),(798,1153061709319864508),(803,10470006845),(812,9482775003198496850098),(816,139102651064525),(817,16980279383),(819,1153061708313116862),(820,131401304367238),(830,213856219611140),(831,828761849185288349),(832,216055242866692),(833,69827377455136),(834,1121500773102297238),(835,213858904293420),(836,222652312633348),(837,85771570913308),(838,945855437886111891),(839,1121523315573956816),(840,1475820599486753849348),(842,3252489),(843,3350793),(844,3350799),(845,572024229395554366),(846,222105241526313),(847,108312969494662),(848,9335169493521698947229),(849,127008023158934),(850,3320765255823988736044),(851,9298203974172413362340),(852,3350811),(854,3252517),(855,1153061709319823535),(856,1148554809681158351),(858,17531416839961858464342022),(859,69822209974304),(861,3350823),(862,216057927548972),(863,14646976032994075500562),(864,217707194990636),(865,252566065286988412263367589892),(866,222105241501740),(867,224854020571180),(872,213861052039244),(873,216060075294796),(874,220458121805900),(875,936845490053595281),(876,1148518522441482390),(877,563005484933161020),(878,53803323994527483543601180),(879,631424986976103888759909777558),(880,846777347407683748),(881,30225322444884697820577798),(882,3689691126247949647876),(883,9408947493957323702462),(884,3252549),(885,972895731106373767),(886,4021840609817492029444),(888,3252551),(889,3318087),(891,222657145061452),(892,103366375415977),(893,631424986976103888759440015510),(894,15052948535398095282194),(895,38386863166017186210103340),(896,9445872513898734149664),(898,50583642480708),(900,127008492937429),(901,2990417),(902,405368501919383568),(903,3318109),(904,8560329651540653170743),(905,3984965149812410720297),(907,6510067772),(908,191870819483724),(909,3837377668281373466665),(910,117111210000518),(911,1121523315305283753),(912,127008962322565),(914,75264709109543555351085224),(915,139103322153094),(916,8486511146749217382455),(917,9445881507353825239200),(918,8412544059460740776073),(923,30829748465705265861550086),(924,8560329705973257527462),(927,8560329705973257527465),(928,9445872513899271258316),(929,9445872501803837989021),(930,9445872501804441993429),(931,127006948868228),(932,141304157634687),(940,98966516506685),(949,69827377741871),(951,100615448477828),(956,468430992873914404),(957,8523251547150365376681),(958,828761848916811933),(961,70126147164342885991891080),(962,101167217918013),(979,30239858483222),(996,1112516666678870180),(1008,51682885648391),(1009,9076653869361651949718),(1010,846777897163497605),(1011,69827377741886),(1012,51682885672982),(1013,779213455983091866),(1014,563009333223923780),(1015,69825297276990),(1016,8523332619641111781512),(1017,9408812373322977894598),(1018,3837386676579804168214),(1019,563003286044123168),(1020,9335097462319832473764),(1021,123709488226454),(1022,3763487110841554247684),(1023,1153061708313116883),(1024,9445746397716005126301),(1025,1153060607929024669),(1026,51682885394454),(1027,138003475005653),(1028,9445872506202152960213),(1029,34088551882774),(1030,1153061709319864540),(1031,846764701413171340),(1032,1040432680804884615),(1033,118761551708293),(1034,981885336094474395),(1035,495453140528439366),(1036,192970331111500),(1037,855785096552456327),(1038,1013430876934627488),(1040,1148519072331612310),(1041,9076843046387410722982),(1042,1040450275608510614),(1044,118210855846020),(1045,1013428677710069965),(1046,74356280539203979342659716),(1047,3837386691973973352455),(1048,122060287959175),(1049,69827176415287),(1050,1153058408301502633),(1051,135802304004277),(1052,1328617970402385926),(1053,136905774579798),(1054,136903694672041),(1055,1153058408301519029),(1056,103366442524819),(1057,120960776331477),(1058,9408695262688423854230),(1059,101167217803411),(1060,631423775762676315618001911977),(1061,1139529467276443805),(1062,121510330744989),(1063,1044953874564694152),(1064,609136625549358428175966994566),(1065,118761551667357),(1066,9445881522746786488477),(1067,1139511873076895901),(1068,7010591510958125162646),(1069,8117526766917590098084),(1070,8449599694787602456745),(1071,91812912316438),(1072,69825498669118),(1074,1139534415481462938),(1075,1148554809278398648),(1076,136904701649080),(1077,69823915520293541906776200),(1078,572008835561537558),(1079,7932928714643804045462),(1080,4095636594410358423596),(1081,1121531562716471480),(1082,9076816019291618558130),(1083,69827377725500),(1084,4685941425713019543593),(1085,9187586560124268249257),(1086,1044961022799683748),(1087,117112150016204),(1088,201766424133708),(1089,4095636601008770613294),(1090,743151116342337574),(1091,9445881522749001547998),(1092,3320765255821304053764),(1093,2140029502323630850052),(1094,9298203974172413624516),(1095,139100905971886),(1096,463926291520200745),(1097,76170886956420413016080517),(1098,32989040255012),(1099,3689754181594427990020),(1100,101167352160420),(1101,139103590686933),(1102,139102919516317),(1103,1139538264443338957),(1104,69822679744544),(1105,9335160511064274591891),(1106,468430989786751023),(1107,34088551882790),(1108,999917878961037335),(1109,1107986675685302422),(1110,9224412492627606724791),(1112,9408668240540165546134),(1113,69827377856604),(1114,6510329948),(1115,69827377725493),(1116,1153058410315186389),(1117,16711884884),(1118,833265998501306502),(1119,140204578291884),(1121,1108005919353659542),(1122,136901614182452),(1123,218254266122244),(1124,69823804988448438048129193),(1125,1148553160883396798),(1126,53329065590801),(1127,201764276387884),(1128,563017029805252677),(1129,31133160660864922755940356),(1130,846777897297813668),(1131,1040433780048076967),(1132,136901480063140),(1133,8560329700476840444040),(1134,563000536661000252),(1135,1004372540053184550),(1136,141303955308668),(1138,1148538865957093533),(1139,1278037),(1140,101167217918125),(1141,139103053717710),(1142,76473782494107423305220253),(1143,69825297104947),(1144,1148544913941799047),(1145,77380661434351023514378446),(1146,126459139006569),(1147,47834259308599),(1148,222105442828317),(1149,1148555359906676919),(1150,4685756745689214271492),(1151,5050929127934815294002038129942654),(1152,136901815623861),(1153,77380587521266241319993501),(1154,113263389155483),(1155,9445872513899271258321),(1156,12214525975),(1157,1148555359436914863),(1158,47834460635158),(1159,1824027674583752780),(1160,1278005),(1161,4649007398023202455628),(1162,9194176534),(1163,8117549295912521187534),(1164,47832446869511),(1165,8560320698775009263749),(1166,990895282853224595),(1167,68725651243059),(1168,47833453879334),(1169,1031445275444158597),(1170,9224480046622218576019),(1171,117110270566547),(1172,959367336481177747),(1173,1148553160883421371),(1175,32988100558865),(1176,9298019301845659697308),(1177,572025878663061559),(1178,16711884896),(1179,9408965508355497320620),(1180,1153058410315161825),(1181,1013430876867526816),(1182,120960776314949),(1183,68723033899040),(1184,141304358969440),(1185,8389001245),(1186,222105577119788),(1187,4058752127208035762198),(1189,1148531716178313370),(1190,7674633757517434462344),(1191,9076766449452570189865),(1192,1121523316177813670),(1193,74357239914028594649227462),(1194,4575283464424686755886),(1195,118209782145156),(1196,9408830384972439847069),(1197,53332421550148),(1198,1121531562515243192),(1199,77380661434359820077220021),(1200,139654017376430),(1201,38387896242240906133602348),(1202,8781695141208258961583),(1203,9187550532426694041783),(1204,29140279623709),(1205,995397782700515474),(1206,1153060605109715039),(1207,9445746394417134698656),(1208,9076838540034976899143),(1209,1121523316177961144),(1210,8781474434586324025489),(1211,1040432681274720431),(1212,66498779337593108009074724),(1213,846777897163235461),(1214,819750800968704151),(1215,105014636109975),(1216,9076843046387410083975),(1217,92915712581717),(1218,9445872513898264248477),(1219,124806919266468),(1220,9408852906269715513494),(1221,125352446599209),(1222,609138438975003871652071751702),(1223,68010268698603397404262560),(1224,136903963369685),(1225,1135011021691650204),(1226,1031425481885761669),(1227,9076874545743393079471),(1228,139104932913377),(1229,76473819184913246393303190),(1230,495453140528439334),(1231,8523251547150365376687),(1232,8523251547150365401238),(1233,8560329700476370092167),(1234,9664077865),(1235,8191183131675536392342),(1236,544992186539229222),(1237,1071978770998018193),(1238,959375034069352613),(1239,1121500773102297223),(1240,1139534415280120018),(1241,1044961022799421573),(1242,69827377872958),(1243,77380661402821421431185430),(1244,9445881518899099713708),(1245,2109620692289712716710386317246500),(1246,828761849185247365),(1247,74357498236005667501695111),(1248,126451958227045),(1249,120960574963781),(1250,69825297080375),(1251,69827377872990),(1252,130307430383781),(1253,9408979015306289250332),(1254,752158315597078564),(1255,218256749289476),(1256,626466576767503089296387317905),(1257,9261373529272213880982),(1258,441397847553171511),(1259,125355600846953),(1260,1148536114828992693),(1261,77077581330138582339649705),(1262,118209446625427),(1263,118209647976595),(1264,1148557009912430780),(1265,1842018980529963016),(1266,47832917008403),(1267,4161200147),(1268,563003286044188704),(1269,572010485097168925),(1270,572010485097603104),(1271,1837521980522930254),(1272,1148540514956067020),(1273,391851654649405462),(1274,76776124724066510945616060),(1275,75866884406878309532311639),(1276,37478951172067865758367772),(1277,118207634522244),(1278,3099287206958198734852),(1279,8523595835),(1280,563003284902903825),(1281,14765711573),(1282,9408947481861890392262),(1283,68725987065885),(1284,3837386691973973729321),(1285,77380661434361466324443317),(1286,1148536666665402575),(1287,1139529467276443853),(1288,122609976590540),(1289,27179327494),(1290,69822679752751),(1291,7674638256169058181253),(1292,486445391383175204),(1293,220698924347031574),(1294,563003285440167968),(1295,9076798001593969074199),(1296,68725651243067),(1297,9408965508355497582782),(1298,14429642884),(1299,69827176046639),(1300,69825296998447),(1301,4575283472122610548785),(1302,70126220933327874010955926),(1303,564557484106178380711456907418),(1304,1116996073828974756),(1305,77682892794679637919309990),(1306,486445941138989061),(1307,74357498236005667501957255),(1308,14430150789),(1309,69822142816288),(1310,119861197504711),(1311,1044953874564259973),(1312,1044953874766020741),(1313,378344154771636230),(1314,1108007568553975958),(1315,119860794851473),(1316,1108004270019068111),(1317,9445872513899338244253),(1318,19042574141505591390339090),(1319,70126110225840185393381574),(1320,8560262142083242008711),(1321,69823015346208),(1322,57177826205701),(1323,1153060607123431581),(1324,1824002384541089808),(1325,70126110225840184721735812),(1326,8389361723),(1327,8302034753247149006864),(1328,103366442524723),(1329,463926290647785513),(1330,468430992873758767),(1331,123155772080161),(1332,3837386691975785865248),(1333,184724061036560),(1334,1459212464192790532),(1335,105007051849766),(1336,486445941273698372),(1337,468429892825489444),(1338,9187519004480523124904),(1339,37480131907818066909642756),(1340,557139514502165180060628254856),(1341,9445746396616225063069),(1342,9187523504781682974904),(1343,8191286718314249896081),(1344,139654017458350),(1345,130857387729111),(1346,441403896880578610),(1347,544992186538844167),(1348,3837386693622704234528),(1349,490947340065611837),(1350,68726255427661),(1351,56628540227631),(1352,255033179546539802133392408580),(1353,468430992672694351),(1354,32988368994321),(1355,436900846203306001),(1356,130300517253180),(1357,1148538315999994054),(1358,722988418740655753939327975428),(1359,127008962683044),(1360,9408961004756541432034),(1361,981902380739747991),(1362,2250741493062791380996),(1363,1139534415280120004),(1364,633901773896644844117984641221),(1365,7010591510958125006983),(1366,121502545199136),(1367,222656809025542),(1368,1121526065091354820),(1369,6457112614906776092808),(1370,100615448576132),(1371,12282159236),(1372,9076770979996407218326),(1373,8302025742196852195493),(1374,9187519006128649724039),(1375,609136019573626447386241253544),(1376,1121527164602982497),(1377,9187523510828929777860),(1378,136904567349432),(1379,1031448024491663570),(1380,68010194880083211127767208),(1381,1035925232349929606),(1382,9224493560170953719986),(1383,887312493034512518),(1384,120960776315013),(1385,8302034753247350751377),(1386,8302034753247350358161),(1387,1148545463832297679),(1388,8191340761509778399382),(1389,1071984270166999255),(1390,125908578640082),(1391,70126147096801536703266948),(1392,105015844151468),(1393,1153061708313141438),(1394,8560329700476840345736),(1395,9335178530960543547549),(1396,1062977070777933988),(1397,120960776315059),(1398,1153058409308528856),(1399,140754200355032),(1400,1139547610023633106),(1401,118761551708365),(1402,68725986803765),(1403,53330475032593),(1404,1121523315238346888),(1405,1153058410315161816),(1406,69827176546359),(1407,140204444549345),(1408,9445881507353825247377),(1409,9076798002144061571207),(1410,128104446746709),(1411,139654017573038),(1412,9076798001593970114695),(1413,9076770979996205637767),(1414,76775608134150059854250120),(1416,69822679760918),(1417,69822679785494),(1418,120411020501147),(1419,118761685901447),(1420,9335178518314481852525),(1421,15101255815),(1422,8302034753247350726816),(1423,125909182677205),(1424,120960776315027),(1425,125908578640019),(1426,9408884439714383716527),(1427,76472970819349933620174981),(1428,69823015346224),(1429,9445872495206566863053),(1430,69824827285557),(1431,138554371571901),(1432,1139536613564719249),(1433,68726725247029),(1434,9187519006129790566568),(1435,1130507972356915350),(1436,9076798003793396162710),(1437,34088417493021),(1438,70126220762173494038659208),(1439,1148518522240155798),(1440,1648386740299874343),(1441,8744801621170975981704),(1442,2751643665),(1443,1121523316177625223),(1444,125906363785385),(1445,8523224517305122979973),(1446,7969952820925654245509),(1447,71637415128356456358346950),(1448,423386197419933718),(1449,139654017433777),(1450,648588169021038624),(1451,8523251547150365376678),(1452,9408911461862038323398),(1453,631418941572030871145016434838),(1454,9445854497302006997205),(1455,71335183677961894102401192),(1456,8560226107788529762326),(1457,1040457421293019305),(1458,959366236768223379),(1459,15101280465),(1460,51682885484599),(1461,9445872513898734149806),(1462,16980091054),(1463,16980353077),(1464,16040902799),(1465,571983915489803958286568579094),(1467,121504558719036),(1468,68723637747741),(1469,8389115933),(1470,8560329651539981877303),(1471,828762948495523990),(1472,828762948495548566),(1473,116010826244260),(1474,136904701550776),(1475,136351858475049),(1476,15369691349),(1477,27204004159657838140555282),(1478,631423777755100336306609701014),(1479,1148554809748234424),(1480,572025879535558743),(1481,9408695262138332397718),(1482,1013431976379072662),(1483,125908847075538),(1484,109411541114962),(1485,8744801644812892143752),(1486,8560320698774741164228),(1487,1121523865061089449),(1488,130307430383757),(1489,8744783632612264771741),(1490,138003474981060),(1491,9445881507354093748384),(1492,140754200355029),(1493,1148557009912389845),(1494,105181121517887267174752284),(1495,69825498677335),(1496,4685909891720273322016),(1498,139102651064477),(1499,100617462030469),(1500,544996034964398118),(1501,544994935452770340),(1502,4161085457),(1503,1153060608130425045),(1504,4464575992129231691817),(1505,77380587534779238151618717),(1506,68723436593188),(1507,468430988847120391),(1508,9408979023553500029150),(1509,140754468741333),(1510,5839044627),(1511,33539064520742),(1512,9408979012556504359090),(1513,51682885648403),(1514,4706091024657763737059977489473705),(1516,4649011904371877331020),(1517,120960574963911),(1519,47832447107091),(1520,563017029469773901),(1521,68726725247027),(1522,141304359002208),(1523,9408884439712303276198),(1525,110016824845891427021455428),(1526,1148557009912447198),(1527,4026900497),(1528,69826371084375),(1529,572017629976780822),(1530,3763487110841554223108),(1531,38386900045993434027507756),(1532,123709689569425),(1533,1035923583082487951),(1534,9445872513898734256301),(1535,124809335447748),(1536,1121522215793647785),(1537,8560262144832021004421),(1538,30829305680793252013326340),(1539,307037240588872628475169177628),(1540,16322195845417701916852228),(1543,572010485164728352),(1545,1819487238497837088),(1546,4058752127205888016406),(1547,999917878961954963),(1548,92918531563654),(1549,8560118009301034123397),(1550,123709689569484),(1551,29017651170518961356374044),(1552,1783478785128718412),(1553,1648378493358686257),(1554,9187334333253415149718),(1555,47832917008437),(1557,3763541157889266212870),(1560,423386199232012307),(1561,572010484829044758),(1562,47833453936695),(1563,9076653869361651949734),(1564,4058752127206894788649),(1565,1112492474403037348),(1566,468429893160902701),(1567,6510067760),(1568,68726725238869),(1569,9445881521099733999799),(1570,69827377856572),(1571,2576175538225075449395465706487852),(1572,50583374045252),(1573,454896551270432809),(1574,31131979925116371476004908),(1575,30226540096645993136242764),(1576,34088820334630),(1578,68725584339012),(1579,4464575992130506661895),(1580,8523726907),(1581,1842033274382549031),(1583,143617668984422448746939432964),(1585,224855966539780),(1586,68726724976693),(1587,9076653868811761819798),(1588,631425591586668726654827495614),(1589,51682885673015),(1590,8302034753247149424800),(1591,9445746397716004733073),(1592,77078319276469324007325886),(1593,222109872152620),(1595,270245118056210477),(1596,240189082819664412155060797484),(1597,2287666511357753499685),(1598,2213848007116476194855),(1600,98530332310453589293457414),(1601,1819524072674402333),(1602,563003834994483255),(1603,140204712927415),(1604,572025877991931983),(1605,15089828495700107870212),(1606,9408979023552627589310),(1609,15089900570890291265540),(1612,8302034753247485034656),(1619,7231862353554427674757),(1622,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8418d82f10d39 0x9e01387808d9f 0x1db43b0866f1795 0x112c58f8742903f) (w 0x1abc4c247438966 0x2f5457548278c26 0x160459f85db0bba 0x2f943a14863832e)) (q (w 0x9c40f87d90f7a 0x272c3ce4743817a 0x9c04187430f52 0x9c3ec4743817a) (w 0x22be48c8c04903f 0x2ffc1f68b990e7d 0x38400683350836 0x12cc2c0886301b6))) (q (q (w 0x50c4bb80f890c7 0x130c3fe48c18bba 0x106a3fec4290856 0xa1c2ee81a10e3a) (w 0xc242598929108a 0x106c46087528e3b 0x1ddc0068335119a 0x1c7406480db01c2)) (q (w 0x244425988630542 0x168238ec81f0e86 0x2f9c16d8ae71686 0x212c5cb8363065a) (w 0x160425986130836 0x12cc20d884b06e2 0x2b9c5d0811686e3 0x64c00682db01ee)))) (q (q (q (w 0xdc419a832d02f2 0x12cc309841b172e 0x4fc07887fd07da 0x304484829d0a86) (w 0xb8c3e34117816e 0xc8c5cb89d70eee 0x1ff41f685c30836 0x242409f84b301e2)) (q (w 0x106a0bcc0b70182 0x45c0bc429d865a 0x207c3a189110a86 0x20c3d187d50e3a) (w 0x12cc22785fc822f 0x9c08b80bd0eda 0x263447f8a8082f3 0xfb42ec83fd065a))) (q (q (w 0x113c347884b083a 0x34c25985e30afe 0x1db408b85e30e4a 0x9c0bc8799017a) (w 0x16bc2788bec82f3 0x45c5d5817885c7 0xb6c2b484a082f3 0x19b430986af05c6)) (q (w 0x20c0bc87a90eba 0x9e08b80bd004e 0x7404941178f02 0xfd421440218042) (w 0xfdc61841798992 0x3e60a180f885c7 0x128617d817d114d 0x1fbc32a8971084d))))) (q (q (q (q (w 0x17f603c80928ad3 0x1c6a1cec39d0b7d 0x12cc5e145bf927a 0x1c961238a428e3b) (w 0x1d0e24e83fd0829 0x1fbe121818104f1 0x207e2e785dd0511 0x1c4a422c0d30fdd)) (q (w 0x165c1c6484b9386 0x217e42f856690c7 0x2dc06089190d11 0x3c417982ef0d8a) (w 0x90c0698c27036e 0x238e0c089209183 0x16cc0cf835b0ad5 0x112c1ee850a86b7))) (q (q (w 0x112c1f1850a91ff 0x24b625987609213 0x1134252853315e1 0x24f626f85128a67) (w 0x5c34e82d50d11 0x1c6c2e38245048e 0xb562ba81531896 0x171c35ac1b70d69)) (q (w 0xb2416a89689293 0x23e460949718272 0x261624284fa92ef 0x25dc1798229063d) (w 0x27ac37b82fc92ef 0x28640d68bb885fb 0xc8410888f8835b 0x1bdc386823115ee)))) (q (q (q (w 0xe54294498d8272 0x15d428c898d0722 0x255412f8bba931b 0xb345f7425f8642) (w 0x2ec438686a5059b 0x27fc27c839313d6 0x16d43334955898a 0x30843748a6c9387)) (q (w 0x1ba63898a350722 0xb563e382d50f01 0x29da389c3210eee 0x315c50c83b502aa) (w 0x163435787cd035a 0x1d9c447880d08f2 0xe4c3bb87c70fb2 0xc8431084f709f2))) (q (q (w 0x55615d871314ae 0x16342d281ad0f99 0x223c40686670d5e 0x12f43bb87c70fb2) (w 0xc6c176871302aa 0x55609f82bb0642 0x1f641c689c3111d 0xbb425e877705aa)) (q (w 0xaec190831b09ee 0x6b409c8766835b 0x11cc259849d095e 0x295c3b3415582aa) (w 0x1ddc16a82fd035b 0xc8427c83931762 0x55409f84c513fe 0x28c43c041558576)))))) (q (q (q (q (q (w 0x13ec0fd86e90e27 0xea423985a109ee 0x184c31e863f0b1a 0x17d404187c70fb2) (w 0x1d9a2d0c77713ae 0x168409881390e3a 0xbf40d687808b43 0x17544eb87c71096)) (q (w 0x2ec4321863f0b1a 0x13dc27c839308e6 0x168426289ff0eee 0x4aa0aac155027e) (w 0x7c411c41ad80fe 0xd6e1ad838c85fb 0x1f322d0c17f0f25 0x21143c9463d8aa6))) (q (q (w 0x292c3c087cd02fe 0x4e43b38855104e 0xc820bfc6130eee 0x16840698b511436) (w 0x5fc3bb880d0b2e 0x2ab40aa82bb0fb2 0x5fe0aa87d902fe 0x1e0408b88450f99)) (q (w 0x1ba60c08c148b43 0x199c3e685a50aa6 0x1684447830b0d5e 0x12f44b6879301a6) (w 0x5fe3bb87d902fe 0xe4c6398bb114b1 0x8b4118831b09f2 0x1ddc15d84c50642)))) (q (q (q (w 0x257a0bfc17f027e 0x1e4c14f85a1106e 0x17d427b84bd12da 0x1d9c09c84730eee) (w 0x1f64309863f0966 0x295c15089f68b43 0x255413987670192 0x18fc30288330f26)) (q (w 0x13dc1c984f908e6 0x13143bb85f51476 0x4fc0aa817f0b42 0x320c61f41558f7a) (w 0xeaa0bfc1390642 0x1c6424a42738966 0x2eea1d5ca730543 0x1c9438d44959632))) (q (q (w 0x2e8c57345a19896 0xb8c64546058966 0x3c40268a768d5f 0x4f4386471998c6) (w 0x1c6e15084f709ea 0x274238ecbb109f1 0x1c641c247258966 0x1ccc5368bea8e33)) (q (w 0x109c2168c630dde 0x23341ed480d8762 0x1c643818c6309f6 0x203438cc6d1070a) (w 0x11e41c985750176 0x20c31084f709f2 0x2ec38c480d8272 0x130c09c8621104f))))) (q (q (q (q (w 0x28c2419c80d097e 0x14bc485814d111e 0x1e041ca83910f9a 0x12144b884fb131a) (w 0x12f426184bf1066 0x4e433c8613101a 0x15d427981550bea 0x28ac51a480d8eee)) (q (w 0x1462ba871900a2 0x13ec1ca83910a5d 0xaec24a87cc8723 0x9740a985a1022e) (w 0x273224ac5750106 0x50c5c9814d134a 0xb84139824f1462 0x1e4c18484950f02))) (q (q (w 0x10a4064803101a6 0x1d9c38d83f5084e 0x20342ba80830c42 0x17d433c86130eee) (w 0x45a018c4f302aa 0x1d4c3e681430e4a 0xec41da83d7102e 0x9ce3b3813f09f2)) (q (w 0x9cc018813f0725 0xc640687770aea 0x1ddc310813f00a1 0xc601884bf0986) (w 0x5340a986a10f01 0x144539839080a3 0x20340188767027e 0xc63bb85f50aea)))) (q (q (q (w 0x1f1a028c4c50e39 0xfb45cb40318062 0x25c10c89aa84e7 0x10ac024834301f2) (w 0xe461ef807f01e2 0x155a24ac3e5148d 0x1a742d6824518fa 0x1cec16489690452)) (q (w 0x12fc23c84f68593 0x1c3463188cc8a5f 0x9cc21345a1870a 0x1ddc05d85a10762) (w 0x11cc1c984f90a5e 0x2d82350c03109ee 0x28c238cc343084a 0x103444786410a6a))) (q (q (w 0x1e042e783fd071a 0x41438c8911172e 0x19e430980310666 0x14d627981550bea) (w 0x155c3c0817b0db1 0x23ec34485a50592 0x1e4c06480d1019a 0x9cc29a88f70856)) (q (w 0x19e430984c5097a 0xf541c780bb0bea 0x1ddc413848509f6 0x130c27981550062) (w 0x2ee310852f0d42 0x1044298824f17a1 0x25dc1ba8a310f26 0x244450980490f02))))))) (q (q (q (q (q (q (w 0x10941a3871901e2 0xc419981050686 0x18dc3bb85f50cf2 0x2cfa164c4f302aa) (w 0x3240bd812f102a 0x23ec2d289470aae 0xb2447187930612 0x2ec24e838d00fe)) (q (w 0x19e430984bd020a 0x1d4c1ea838f0bea 0x209c24284fb07b2 0x188429784c30eee) (w 0x2ee27981550d42 0x77c31983fd0791 0x2b5c0b68539071a 0x2a7c2bc81171216))) (q (q (w 0xe3c05d87cd0a36 0x19e43bb8613104e 0x1a8425e84c30666 0x13cc0aa85f50c42) (w 0x256205dc52f0062 0x109c3a983ed1662 0xb261d783b107ae 0xf2615d89a50641)) (q (w 0x165c1d68ae700da 0x23b4206838d0672 0x10a406987930bda 0xb24603845307ea) (w 0x1ddc33c87670c26 0x5542fa80830c42 0xe4c05d803109e6 0x13e41ea84f708e6)))) (q (q (q (w 0x16841188a548593 0xa8438184fb07b6 0x50c1c843398da2 0x23b21c8c8cd0ea6) (w 0x34c3c985ed081a 0xce41c7838d0722 0x184c25983b904e6 0x20c31086790ece)) (q (w 0x130c25e84f30bea 0x2ec1648777097e 0x4fc01884f302aa 0x18cc43f8b968177) (w 0x146c44f853915ae 0x154c33c87cd0666 0xc427981550bea 0x217a018c0bb0ada))) (q (q (w 0xc3205dc343084a 0x3e20aac0c1016e 0x11e453b40f9929a 0x13dc1c9842d0762) (w 0xf644c2427389f2 0x1a4c02a82731842 0x4405a88c70d02 0x10a41fa8bac84e7)) (q (w 0x124a164c4f909ee 0x18442d689470842 0x1c5416484c3097e 0x1a0433e86890e6a) (w 0xbcc1778919180a 0x3c413c80c1016e 0x20c31080d3184e 0x90c32280310356))))) (q (q (q (q (w 0xc82164c13f017a 0x27f434881070112 0x4417184f909ee 0x6ac3108272820f) (w 0x1f32171c0f10062 0x9b42a685dd06e2 0xeac1cb814d0a52 0x16340bd86210542)) (q (w 0x21743e3861315ce 0xce63b382e10966 0x1a94190854d1879 0x13ec1ec822f1856) (w 0x18140a187530672 0x12cc170885d0f8e 0x82417787810ece 0xfdc5ef89e70856))) (q (q (w 0x4430982e313fa 0x246408384bf0986 0x6ac16480d301e2 0x41e09f80830062) (w 0xc82117c6f30d71 0x3014548837f18ee 0x9e437182f30d12 0x90c4608c27016e)) (q (w 0x295a164c0d3027e 0x1db416487870cf2 0x3c448c801104e6 0x41c09f80d30bae) (w 0x6ac27985f50c42 0xccc1bb41078062 0x212444742c98b0e 0x17b4127829305be)))) (q (q (q (w 0x170c210855085c7 0xdc614985368673 0x3c41fb80c10d21 0xe4621683470852) (w 0x10a41fa80c114ed 0x1e4a1d5c39309ee 0xb41d54411820e 0xe44078842d07ae)) (q (w 0x16c60c439189f2 0x2f45348c068757 0x27f2212c5c307ea 0x44016827307ee) (w 0x114e0788429085a 0x1bbc3998a6d0b29 0x11e628c80c1061a 0x1f1c49483ab0591))) (q (q (w 0xf541a180bd0ece 0x33423c87930192 0x6ac083839101a2 0x20c27c83930062) (w 0x188421284270c42 0x13dc27c83930106 0x1bdc514817e8593 0x1441c9852f12aa)) (q (w 0x30f45f78a6a82ff 0x172435f8a4d0e0e 0x1f3416487808723 0x2f415042c9822e) (w 0x324a150c4bf0986 0x1f1a1d5c0c1016e 0xe342da88ed14e2 0x1e4c3b388fb0772)))))) (q (q (q (q (q (w 0xe3c24283970736 0x20c31084730542 0x184c16484bd020e 0xce45a085548543) (w 0x1cd41d585c30842 0x3e21d5c6d3070a 0x1d4c25980610286 0x2f41d583d90ece)) (q (w 0xc415084fb07aa 0xb2425f84c3098a 0x1e0416484c50fb2 0x319a07cc1170f9a) (w 0x3243c983090bda 0x6ac041862108a6 0xc408380f904ba 0x15241c8878e8543))) (q (q (w 0x2fc442e842705ee 0xb841fa845910c2 0x27fc0bf875b180e 0x13e4083879900a2) (w 0x33427b84730726 0x3e412e82a108a6 0x188404180310356 0xaec014871682ff)) (q (w 0x266c4fa40298526 0xa4c01488d502be 0x3240bf84f30bea 0xa8427b845308e6) (w 0xc40d580830c42 0x216a0bfc0f904ba 0x2eec294814d0646 0xa8628c86410b1a)))) (q (q (q (w 0x1be2164c58710f9 0x3e420882e385c6 0xa437c43918062 0xe443cc8bb7156e) (w 0x41c018817f098a 0x27dc31f410781f2 0x32424580290fa6 0x11cc171867908a6)) (q (w 0x17d4041862109ee 0x41c12e81ab09e6 0xc407c84110526 0x1f4c55b848a8053) (w 0x2edc01484c505c6 0x41c07c80310822 0x22bc0784029827e 0x30405b82f304f2))) (q (q (w 0x1dfc06982431016 0xfb447b40f98f22 0x9e42598547172e 0x34c12180bd0ece) (w 0x15bc3c087930f8e 0xc40d5811701f2 0x20e447b40f98052 0x9cc4fe83f70006)) (q (w 0x114c00889190986 0x23d42a180d301e2 0xc40d580830c42 0x10b2001c25d0052) (w 0x41e0698b510a8e 0x1f644af863504d9 0x150408384bd098a 0x176c2b683330f92))))) (q (q (q (q (w 0xa401881670592 0x59c54f80030f9a 0x3e43c980310006 0x12cc5ff4003827e) (w 0x5a416480bd0ece 0x23d419986390f02 0xc4014856d0006 0x41e2ee8b9681f3)) (q (w 0xc044928ab51725 0xa420bfc6130bda 0x2e5c2e785d50e02 0x2ad2139c107027e) (w 0x9cc171cb9707fe 0x6f4083817f0cf2 0x3e427985f50592 0x1e0405e87670966))) (q (q (w 0x15b400183330c72 0xa447a85990062 0x16440c78272820f 0x13cc2fa88b10cf2) (w 0x12cc5ff81070b32 0x18e43c080bd0ece 0x23d42b680030666 0x3e417180310052)) (q (w 0x1e0405e87670966 0xc47a83330c72 0x3e601480310ada 0x12cc07c8bff0a71) (w 0x18e43c080bd0ece 0x15b401888f50666 0x223a07cc0030052 0xa4c37081c7042e)))) (q (q (q (w 0xa4c1278b57035e 0x65c014856d022e 0xe018800301f2 0xa654f8167022d) (w 0xc841788a130d39 0x25e2018c1330636 0x28c4150814d0baa 0x23e207cc5190bea)) (q (w 0xff447241079426 0x6be00187bc82ff 0x1243a18b6706f9 0x54c44881bb0646) (w 0xe6429340498896 0x12450c822905aa 0x188412e81531782 0x6bc2fa858b0eee))) (q (q (w 0x1d9a024c7c70aa6 0x3e407a82bb0062 0x1f1c62b84a50bea 0x1f6402487810aa6) (w 0x6bc3bb8bbf0cde 0x3d607082908093 0x6bc2528b1f0091 0x91c34040498f9a)) (q (w 0x192c0c485c90d66 0x63461a40f98422 0x63606982f50313 0x193c1a385c10d69) (w 0xbdc178899d102e 0x109c5438948842f 0x3e2123c54f085a 0x205c19c83470182)))))))) (q (q (q (q (q (q (q (w 0x3e628c864d133a 0x6dc54380cd1115 0x27fc477886d0b52 0x4cc59d42738caa) (w 0x9ce06082728543 0x20141fb81b711f9 0xe6412f42c98852 0x55c075852d1776)) (q (w 0x1a242e48c7306fe 0xd1c16480cd0846 0x85c32482470aaa 0xbdc1788519031a) (w 0x205c1a38c0882af 0xfdc5e94217933a 0x1f645f28bbe848f 0x85a12fc1af0006))) (q (q (w 0x2dc06089750b4a 0x6ac16d818f046a 0xb260a48ad4842f 0x4cc18d82bb0df1) (w 0x3e4060815685ab 0x4ec3a940f9831a 0xaec10b831b02af 0x85e15087670f26)) (q (w 0xb6e15087670c0a 0x299418f813b14bd 0xaf413089ba85c7 0x1d4c09d831f0636) (w 0x38459b82ff00ae 0x2c9c48e800d032a 0x1e4c2528519042e 0xa843b3814505b6)))) (q (q (q (w 0x12940c6876705c6 0x132c25e82a1035e 0x6ac07c82730992 0x206c39340578c42) (w 0x1e4c3de87810526 0xe0c6800305da 0x1e041b882d50ecd 0x63402b80030f26)) (q (w 0x23d412f80490f8e 0xc44d81ae8007 0x1e4c5a487808007 0xe00187cc8093) (w 0x2df202bcc3d13f1 0x45c00140f985ea 0x19044e4826c831b 0x1c9c1ad888e842f))) (q (q (w 0x17641fe832d042e 0x2a9c2e785d50bba 0x85e22584a51362 0xa07ac1a101e9) (w 0x6360d7818d042e 0x65c14985f1186d 0x6bc2528aba842f 0x15e429c80290b32)) (q (w 0x63428d8a9f0666 0x1a1c36440038006 0xf2c2dc40298466 0x2cdc21e821f0abe) (w 0x17b433286670baa 0x136c2228432831b 0xd4c2c08566835f 0x28b432f823e84bf))))) (q (q (q (q (w 0x9ce223845e84c3 0x317a150c57d0ac1 0x125c286417d82fa 0x170c21342d589ae) (w 0x9e216dca930766 0x2dc060817d139e 0x1140d1417d8486 0x23ca022c5630ac2)) (q (w 0x26cc00642e38cde 0xbde58d8369120e 0x126430a8ac7120d 0x2ff417b82e48673) (w 0x2ce421a85cd0c7e 0x219408d80ff0202 0x143c0a286150712 0xce217bc4990a16))) (q (q (w 0x1eca1adc7a507fa 0x142c1ad808305ee 0x17943d842f78932 0x185424c89071272) (w 0x173c19c87a286b7 0xd6c07989071272 0x1264285861505ee 0x20c00187a281e7)) (q (w 0x1f240b8800c85ef 0x10d41b083691672 0xbdc48387b11636 0x46c07f850b01e6) (w 0x143c0a2810105ca 0x126431f863b03fa 0x21943d840ff8c2a 0x3ce07982f701fe)))) (q (q (q (w 0x1364222834d0865 0x406520800c81ff 0x17bc21985d90ad5 0xb962f58bc88237) (w 0x274a0d7c5eb035d 0x127c0bf43398b96 0x4600880f082ff 0xd1e0c383471241)) (q (w 0x2da42618a010709 0xb3c160822b0d8e 0xd6e091831b063e 0xd860538a5d0d81) (w 0xda62f584db1919 0x190c32086130cf1 0x146c2bb856086e3 0xb4c0a743918bc6))) (q (q (w 0xb4e23b8384829f 0x3c4015802d0aa9 0x1e9c18f4399950e 0x924015888a8757) (w 0x9dc13d801101e2 0x10ca1dcc9e70756 0x1e22208c5d10bba 0x14f2210c78b0106)) (q (w 0x179c62144238aee 0x15fc59e44258ce2 0xc3ce4427852e 0x43b9442d8106) (w 0x116627589f088a7 0x307a23cc75910ed 0x206426644858736 0xb9626d82e48927)))))) (q (q (q (q (q (w 0x2c7224cc2f517e5 0xf445c644ab8956 0x12fe09685eb079a 0x258206cc2f901b1) (w 0x15dc4a8856308be 0x17bc12f44cd8bc6 0x142e253843e84bf 0x1a241fa84c90fc1)) (q (w 0x31405e80b70922 0x24ea248c70f0182 0x39430b44c987d2 0x149e16789448a1f) (w 0x16ea294c0b9155d 0x14b62b38561043e 0x21421dfc449077d 0x1ac08845318afa))) (q (q (w 0x14de2c1888c8a6b 0x1052298c5e30a61 0x11344334549889e 0x15462c2888c8a9f) (w 0xdcc2a9cb9d1119 0x157e05b86808aaf 0xc7628c82110639 0x15ae4f28c2713f9)) (q (w 0x84628c82111511 0x16162288671174d 0x293a2c5c0590bf9 0x312a2c8c57d069e) (w 0x5044974595923e 0x113429987448b43 0xe9455485fa8b5b 0x107440485cf0baa)))) (q (q (q (w 0x8c20e4605882e 0xf2c1e784348047 0x18ce4df88508c23 0x18d62f7835912a5) (w 0xc8231cc4970719 0x10620f6c1ed03ce 0x12c119463b87fe 0x1af434486cb01a2)) (q (w 0xc8418d82050d8a 0x190e2538b1e8c7f 0x4de16881370641 0x108a324c4d31671) (w 0x127c20b44238a36 0x19362538c6c8c97 0x13ea327c2d114a5 0x1642002c47f000a))) (q (q (w 0xa842968387078e 0x19e60708b928cbf 0x476308811d0a25 0x29142738a3d0871) (w 0x10e607283fb0cc2 0x144e5078ac70e81 0x1072234c4690bbd 0x1484335436f86de)) (q (w 0xf0c3ff87f28a43 0x4fc1ad43c3878e 0x13c009808a86b7 0x110c1fd84328027) (w 0x7bc12a408b8bca 0xccc2ec85368d03 0x159a348c44f15ba 0xd4c28d8579043e))))) (q (q (q (q (w 0x16de2db85bb0bde 0xb8a349c3e91601 0x18444d542e389b6 0x143e0a1850e8d43) (w 0x17cc12b80df0519 0x1ace17a871681bf 0xee435981e5063d 0x25235ac13f05ea)) (q (w 0x186423546b980f2 0x1af60f283b888d7 0x19945b58221110d 0x8842dd46d18c26) (w 0xcd44ab86a28da7 0x159c1b284228db3 0x146c2c181c10386 0x3042af46e18bc6))) (q (q (w 0xb6e1d882da8abf 0xec615781f115c1 0x1d7a371c3e50b15 0xd5c51b46f9817a) (w 0x101443a47018be2 0x1876202861c8e07 0x9fc18086d30ac5 0x93c2f882b904d2)) (q (w 0x9a4141868c8da7 0x8841484707849e 0x6762f8819d12ca 0xa441e582af0da5) (w 0x93c28d85f10e72 0x100c1ff85d503b6 0x9fc1344221815a 0x1a9a148c24f055e)))) (q (q (q (w 0xae44d082d904ca 0xffc2ea81db0a36 0x158a157c0ad0806 0x17c415782910442) (w 0x3b439c42218a36 0x93c11085df117e 0x76c0ee85f10a36 0x177c15b82b10e0e)) (q (w 0x93c28d85f10442 0x14ec0fe826c81db 0x36c0ce422182da 0x146c076822103be) (w 0x146c38040ed849e 0x146c4d980ed001a 0x5c448d800c81db 0xd7451b419d801a))) (q (q (w 0xcf429f42218be2 0x15e4076429182e2 0x187c1c585ba81db 0x3d62f880f4855f) (w 0xac63b880830ee5 0xade3d280830f65 0x220a15cc671107d 0x194410383bd08aa)) (q (w 0x15741cd83190ca6 0x81e16588770c0e 0x223209bc231026d 0x81431442d98752) (w 0x2974190831b0c62 0x8bc2de433d814e 0xe6c440422f8696 0x181c43b862d00e6))))))) (q (q (q (q (q (q (w 0xef4303862f08aa 0x15aa039c9b50fce 0x30d413d80110066 0x3ac18d435d81a6) (w 0x308c50a88ce8a7f 0xc640f3862c8ad7 0x34c13d4319859e 0x187e25189088b7b)) (q (w 0x20aa299c6730a65 0x178c15046298896 0x13260a384c88543 0xf0a2d6c6730b59) (w 0x17cc31343c389d6 0x18c63368a0a8c4f 0x8ba25fc4f1097d 0x50c30b422f8066))) (q (q (w 0x133628d84cc8c2f 0xeaa1c3c3870b21 0x178c32f43ab85e6 0xe662b783988b23) (w 0x23c432fc7210019 0x2ec16b8a608d4f 0x1f645ac85e90b62 0x31ac47b80f90686)) (q (w 0x1e04076829f0f26 0xfbc05f8767018a 0x18f428d85f50ada 0x1f5a05dc00f13ae) (w 0x122c3c940f98106 0xa7e47a80c901a6 0x11ec637874917b1 0xc8c20784730917)))) (q (q (q (w 0x1d4c03083e90fe2 0x12f42fa84f3151a 0x11cc244848a8c7b 0xfa43f88323081e) (w 0x4ec31e875100c2 0x2fd401680f10262 0x12f41db80c30172 0xa7c48687e90686)) (q (w 0x13cc47a87810a86 0x17d404183ef001e 0xb606280bb01f2 0xcc39184cf04f5) (w 0x122423d83f30daa 0x2d243c9824d076e 0x15b41f780c30172 0x1fa4486851f001e))) (q (q (w 0x3e4279878102ce 0xce01680c50176 0x197a024c0d30091 0x124019424d84ae) (w 0xb601680c50176 0x16ac6208a8b0e09 0x2002019c38108f6 0x271a024c49b09ae)) (q (w 0x149438240bb8a8a 0x3c23d8c410066 0xa7e0ec89928067 0xefe2f28299077d) (w 0xfce30484550c5d 0x122e26d866f0da1 0x133e3d680830f3d 0x24da295c1e30a55))))) (q (q (q (q (w 0x15160ed81dd0b72 0x16ae2bc83370a79 0x17bc28d85791045 0x146c16c841c8b73) (w 0x182603686e285b3 0x1b0a31ec4ab0719 0xa6438f465f8a8e 0x1b462a388f68d87)) (q (w 0x1a746098527063d 0x1e82293c0470a52 0x240a369c0830006 0x1b4c3e78673089a) (w 0x1b8e3d780830f42 0x1b8c28080f31839 0x1f3c22686731656 0x1ebc04187a10da6))) (q (q (w 0x1134256867314f6 0x20c3d086d30f9e 0x1b8e26e85018f5e 0x12b40a2889d131d) (w 0x134c1c647058a02 0x134e280870509b2 0x134c37181450955 0x134c222850089a7)) (q (w 0xed41d989c689a7 0x14e02981b8876b 0x140622886710d25 0x14dc0048389080d) (w 0xe262c185d915be 0x21a2203c4a715a1 0x6043fa4537852a 0xaac2e446938ae6)))) (q (q (q (w 0x19f412480a113ce 0x7ac54e86ab0d0e 0x14643bc8a71002a 0x2862558a3c802b) (w 0x7ae07d849b08e1 0xaae1fe8497158d 0x27944868547045d 0x35600780d517be)) (q (w 0x126e30c80fb0a41 0x148630c84e90cc9 0x151e4de85dd1025 0x21ba33ecb671481) (w 0x13c1194687849e 0x228450a8106809f 0x4fc35986b5019e 0x1b8e0608aa48d57))) (q (q (w 0x62c35d873d1845 0x2f3c62c869b0317 0x15aa35dc9f9054e 0x181c4da82c10d36) (w 0x79435d81e505ea 0x285435a80cf0dc6 0x1acc17a89e71142 0xc822b5c6ab027e)) (q (w 0x1cf2355c22d059e 0xd5c52846b398b6 0x1aee2be8ac28d6b 0x1072371c13f1439) (w 0x19c449c433b8676 0xfbc368827a8e0b 0x1b12368c2f501a6 0x17c1be47078a52)))))) (q (q (q (q (q (w 0x70c1d085408e1f 0x70e197884f06e6 0x31221d0c4590ced 0x2bc2ef471588fe) (w 0x164c62047198162 0x2d2a38dc733070a 0x7b4622471d82c2 0x21ac0fa836c8e43)) (q (w 0x15ec12a8163038e 0x9820fac19716c6 0x22fc456425586a6 0x184c33d426183be) (w 0x1434239847886db 0x291223cc44b0c9a 0x1c8e2f680e509de 0x18aa19ec33d09f5))) (q (q (w 0x13d624184f5072a 0x170c13c8a1f0aa9 0x9ea2aac5c707da 0x6042b988791152) (w 0x514326472585ea 0xe2c235464d89c6 0x28622280a088d7 0x2a421cbc39711a1)) (q (w 0x2944fe47278196 0x92417c82ac814b 0x4fc19042ad8c1e 0x1cd663d889485f3) (w 0x19239ec1430c11 0x1960cb8b5703ea 0xd220fac2e90f01 0x139423542e98de6)))) (q (q (q (w 0x1bce58d800c8693 0x27720f5c4d703d5 0x37407b8a450ba2 0x135c409800c89af) (w 0x135e22083fb1062 0x16a40c288a50425 0x20a2105c2fb0416 0x3f630c84e501fa)) (q (w 0x83a109c2c31441 0x174653420f8946 0xbee22084388587 0x2a5a21cc2f70fad) (w 0xf4a272c3851842 0x1ea21a6c34d09b2 0x1d722d4c7b7005a 0x83a3a0c75f005a))) (q (q (w 0xb43d0420f8896 0x1c2c2c947438f5e 0x10f21edc39507b6 0x1b4c3d7470b947a) (w 0x10b621687aa8da7 0x311a17dc5f305f5 0x7f40ff47458906 0x1b920fec7eb0a76)) (q (w 0xb6455841ff8172 0x1b3a16cc5770666 0xe321bfca3b06fe 0xea4558461d8c3a) (w 0x146c4918893067e 0x3143d1433f8aee 0x249419f800c8753 0x155a19fc51b0bc6))))) (q (q (q (q (w 0x155e28d8353066e 0x155c1c4816f04c1 0x3b428d83370b56 0x5be2bb8b251802) (w 0x10141c4832f0719 0x3412b8c170cb2 0x196c076833f02de 0x1ac428d84670cae)) (q (w 0x15dc2798aed0cee 0x15dc28d87011802 0xe262028acc82df 0x2b461245578c32) (w 0x166c180826102e6 0xe341978ab10846 0x146c3588b250aae 0x2b612b80ed0aee))) (q (q (w 0x19922cdc5a316bd 0x10c4217828b0bf2 0x98445f83010bba 0x15dc28d85e3164a) (w 0x5bc22783a884c3 0x2b920b7c0ed0f02 0x7dc4f0442f8892 0x17fc13087f90b32)) (q (w 0x1842130c5770a36 0x2b142dc85b70506 0x45c3d882610892 0x15dc28d846701da) (w 0x2b320b7c79302de 0x88434f82570806 0x19da110c5770a36 0x113c5d4833f0cae)))) (q (q (q (w 0x9862bb851b0e02 0x10ba218c4e915b1 0x108c0fd81730036 0x119e2bb80ed1562) (w 0x2b6a2d1c1d90b35 0x25822fcc5770a36 0x8840ec83390cae 0x15dc28d853b16be)) (q (w 0xe32110caed01da 0x184411083a51186 0x119c07285f90892 0x4ba110c7930bc6) (w 0xf4419f85df0162 0x2af413e827f079e 0x258426685bb055e 0x166c058c1d903b6))) (q (q (w 0x25cc28d85e30ce6 0x9fe57680ed0aee 0xabe3d581170ced 0x2d7a13fc3a504fd) (w 0xabc339827f0162 0x25cc576851b0bc6 0x1e72058c0ed0aee 0x17fc33880c504c2)) (q (w 0x3b43c085770162 0x19cc2d140b195da 0x3405682af12c2 0x2544021832f066e) (w 0x3b428d80b10506 0x10e4b98aed0aee 0x15dc28d8b9b1119 0x2ac40fd81730036))))))))) (q (q (q (q (q (q (q (q (w 0x1eaa056c42301da 0x2ca058c1170ce6 0xe342028acd08de 0xcbc19b834f001a) (w 0x15840d0828304fa 0x2c405680430ac6 0x146c2f18aed12e6 0x88449a80ed0aee)) (q (w 0x1eaa021c79302de 0x932056c7a30106 0x10c14b80650e02 0x10e28d85770f26) (w 0xdac5a98681084d 0x1cfc2b188c90796 0x65c14b857f0bc6 0x7bc08a876e80cb))) (q (q (w 0x1dec17f81970e3a 0x20443b740b18bb6 0xa8c0cb80b11836 0xa5c2bf8b9f00ca) (w 0xf9c28a40658f26 0x10d42ec86328163 0x2ce1ac84d90c6a 0x1b1a08ac25d0535)) (q (w 0x20c3af416f859e 0xc5c3d141a18eba 0x8861658b7683df 0x1c0400684071221) (w 0x88420b85d907fe 0x11342be845f0fb2 0x16fc23985948443 0x1f5c11081ee849b)))) (q (q (q (w 0x1e4c29b87811332 0x986183899e8443 0x2fc13ecb850f45 0x9fc33f876684ff) (w 0x98614a824f04c2 0x1ddc13fc0010f79 0xabe33b82b48547 0xa8c157808304f9)) (q (w 0xe32130c29504c2 0x259c5798461079e 0xfec22184170e12 0x342ec870084fb) (w 0x16542398b21082e 0x2132151c2cb0eee 0x204c56885d915ae 0x19dc15180bd0ece))) (q (q (w 0x113c3eb857d1752 0x7bc13e87b1004e 0x10c3e382610f02 0x10e110879300ca) (w 0x2092032c0010f01 0xb5c08c41ef8bb2 0x986503875a8443 0x14c410f80391619)) (q (w 0x146c021827112a2 0xf545a7864084fb 0x94c13642a388e6 0xad602c800c855f) (w 0x110c20a431780ba 0x213419d433987f6 0xac078433b871a 0x309c1798279180a))))) (q (q (q (q (w 0x2dc121813f01a6 0x150c02181ab0182 0xcfe0bf838c8057 0x1df21acc2ef0705) (w 0x27a447384bd0a96 0x1b0c09f844f0f46 0x18943eb87810532 0x1f642bf802b0f02)) (q (w 0xe0e1ce837a86d7 0x1f621d2c379047e 0x12f432a43d190ee 0x8fc2d282f50866) (w 0x10c2f183530892 0x258413e43e78bb2 0x10c13885e3008a 0x1cd2022c5770a36))) (q (q (w 0x113c16c44078596 0x108e1fe864a85b3 0x19da213c9811345 0x29d2221c5d9140a) (w 0x10c138844903de 0x2bbc339827e83df 0x10c1388b35083e 0xa8c27c44678d86)) (q (w 0x119c3ba813f09ee 0x15f4577867305c2 0x10cc25e85d3166a 0x10c1388a750bb2) (w 0xa8e2f183530d86 0x1dd43b881350ead 0x10cc25e82a304fe 0x2cd453a83530bb2)))) (q (q (q (w 0x1b0c0218271083e 0x4d657786730bc6 0x3430a82530711 0x227c5a385b3071a) (w 0x146c56089b3008a 0x2b42be85ff0d86 0x1165778673026a 0x2b402286630001)) (q (w 0x1b0c33981350562 0xc2c095404595de 0xb5c29a40ad80fa 0x3dc05681358a46) (w 0x3ec485813484ff 0x1ac29141358c32 0x3c2151c0ad0222 0x4fc06180b90ffa))) (q (q (w 0x10c069854307de 0x119e3d887a30713 0x9f62be827d0721 0x239a1c3c34f070e) (w 0xfa4286838703a2 0x2d1425e8753028e 0x34c36187a30fd2 0x2bbc33b80430f62)) (q (w 0x1b0c3bb8781008a 0x9f452743878f02 0x250457743918afa 0x29d21c3c467070e) (w 0xd4c02182710886 0x88c04a44438bc6 0x252111cb530b76 0x8fc4be88bd043a)))))) (q (q (q (q (q (w 0xe9c01b80630446 0x19f435d837b0722 0x11b405984ff0a06 0x1764219844304e6) (w 0xe1c53a835303de 0x1b0c0218271008a 0x178c2be860115de 0xb541c640458f02)) (q (w 0x25631484ff0a06 0xfc1bd85090565 0xd5c0208039033e 0x16943038afc807f) (w 0xfc0cfc23f0167 0x1f6404a827106ae 0x1144cc87d708be 0xfe021857d15de))) (q (q (w 0xfc00686391641 0xfe02288130c52 0x8fc1e980810345 0x18c59084fd0166) (w 0x1b0c0218271001a 0x1f644cc87d715de 0x15f41ee837b08be 0xe40cf4063869e)) (q (w 0xf741a7837b00c6 0x26643eb8813007e 0x10c2be845f0fb2 0xe3201fc781008a) (w 0x1a3c29884a3069e 0x17641fe8b67084e 0x10c13885e3007e 0x1142be87810d86)))) (q (q (q (w 0x196c334812c807f 0x19dc0a58aa10cba 0xcec1c684af147e 0x3429880e9069e) (w 0x2bbc361804304e2 0xfec1fe85d90afa 0x26041bc406387fe 0x1764209806306ae)) (q (w 0x27ca031c5e30afa 0x30cc3ec866b05da 0x114c06480430bc6 0x156c5b287bd0d86) (w 0x1c0c230846308ca 0xccc0068253071a 0xd4c1ab8419065a 0x204c2f18343069e))) (q (q (w 0x3740f7408180c6 0xccc36180010ee6 0x25f411f40958c76 0x2ce2d784f11216) (w 0xc6c074c6470fad 0x1a74190419f827e 0x4fc00842238eee 0x11a159c04301a6)) (q (w 0x4fc1118689027e 0x10c17782b30eee 0xe3424f819f01d2 0x303c3ec866d0166) (w 0x11cc2be8aef027e 0x174c31d832d0136 0x9c4361800b0a62 0x7644d6409b8086))))) (q (q (q (q (w 0x8fc08781a3055e 0x1f6433685af0652 0x1a3458a838d0e22 0xcb43de80950136) (w 0x10c138800b0c76 0x18c2be8aef0d86 0xf5427d40958102 0x8fc01c809b86f6)) (q (w 0xd409340398b5e 0xf5435a837b0296 0x127c230846509f6 0x1f6401c8af3071a) (w 0x10c2be84730e22 0xd401b809a806b 0x18c4098473001a 0xfc04a857d0102))) (q (q (w 0x28ca01ac781008a 0xb6400087731616 0x2bbc361866d001a 0xe640985e30afa) (w 0x118411f8383085d 0x7bc3848b0b006e 0x9f40008773001a 0x178c40986c30072)) (q (w 0x4fc01a40018afa 0x25404080630002 0x1ef43c08045007e 0x1041d24001807e) (w 0xe742b04035806e 0x105c20e85d907fa 0x1d1c347857d0bc6 0x1140008b2115a2)))) (q (q (q (w 0xe610089b88003 0x8e20b80231705 0x25c04981f300e9 0x1060a480b0807f) (w 0x222a022c3bd0925 0x28ec4f380690186 0x2031c2f50d06 0x22ec0004075926a)) (q (w 0x422487b08103 0x1d41c480808003 0x11243cd40018002 0x3140004075889e) (w 0x97401380750103 0x9c3d888430002 0x1e8c259800104ba 0x9e04080011222))) (q (q (w 0xf1c5408a9b0719 0x70c370819306f6 0xd4c59a8a830b72 0x25cc2be804304e2) (w 0x15640a183ea80eb 0x276c25b878303fa 0x101438c825908e2 0x15441c683330aae)) (q (w 0x191403a80270bc6 0x2a8432d865715ae 0x1b84353857d0a36 0x10c1388aed0536) (w 0x2564b9800104ba 0x2541978b9b1561 0x10c138829b0dc2 0x25cc2be800104ba))))))) (q (q (q (q (q (q (w 0x25657680270cee 0x49a04dc2590c39 0xb9c100808f011a 0xfac05780ab0846) (w 0x6fc46b865906f6 0x214432d81bd0382 0x9c415085670a5a 0x9c021800104ba)) (q (w 0x2bbc2be85e30c02 0x1ef2005c4050016 0x19dc32287b106d6 0x412e82710536) (w 0x178c30080270086 0x167c0058353011b 0x15f404a80270682 0x178c04d800915de))) (q (q (w 0x101420c400b871a 0x26e062879c811f 0xac055c0c50f35 0x70421740af8002) (w 0x26a058c57d04be 0xa6c05880af815e 0x412e804304e2 0x18041c6800b011e)) (q (w 0x2005c57d0bc6 0xd4c54d408f815e 0x9c1c68677011e 0x10c138829b15de) (w 0x178c300800104ba 0xff420c408f8afa 0xd5c006838d066a 0x32057c08f0016)))) (q (q (q (w 0x159c0cc81c11806 0x2c14d808f015e 0x412e804304e2 0x2e2be85e30c02) (w 0x2bbc0058ad70ced 0x2005c57d004e 0x24cc1b5408f8156 0x974138809b0536)) (q (w 0x178c30080430002 0x23c01387d70afa 0x293c1e28a10804f 0x178c01383530866) (w 0x2c2ec80950afa 0xdec0e0829a811f 0x9c41e783c5047e 0x1804021800104ba))) (q (q (w 0x178c1a984330afa 0xe342308990812b 0x178c1a98433012a 0x15f404640af8bb2) (w 0x2c04780af15de 0xce41cf86ba8017 0x70457c408d865a 0xac3d8408f84be)) (q (w 0x1c7c0058001011e 0x23e579800a8057 0x209402f805b13f5 0x1764047802715f2) (w 0x2e3de802b0016 0x9c414d88730751 0x2c000825d0086 0x1ec2005c57d0bc6))))) (q (q (q (q (w 0x1f64013c2f5184e 0x2c2be804308be 0x2541c6402b8002 0x2c236808d07f6) (w 0x1f640e083e6811b 0x180422f829b0b22 0x97402182710bc6 0x1d40468a5b0002)) (q (w 0xd4c005846d0cfa 0x22ea000c57d0056 0x10a2000c0010102 0x10418a400b83aa) (w 0x53c0be86c08057 0x1cac0e840418486 0x10e22886710b0a 0xb8c17283c30239))) (q (q (w 0x162457f407589b6 0x23625e82ea8103 0x1ec41f780bb1305 0xa5c43987a309ba) (w 0x162404687930bce 0x20400087cd0fb2 0x144a046c7d7097a 0x1ec404187a3094a)) (q (w 0x17ec2e585cf0bca 0x234339858908a2 0x20604087d8811b 0x28f2047c67301e5) (w 0x211a04ac991092e 0x37421b40af8532 0x1b4405440b18806 0x20f43d887cd0f26)))) (q (q (q (w 0x40628781077e 0x145a054c08108a2 0x2a43d140b38ce6 0x22c31480948153) (w 0xf7423c409587f6 0x2342518497071a 0x73205dc0a90102 0x7dc01f81a90476)) (q (w 0x2b3c0578365053e 0xa642a3800d0832 0x20f42c480010176 0xf74253862108a2) (w 0x125c1c683cd06a2 0x1e0201fc0a90946 0xfc2838835116e 0xfe239808108a2))) (q (q (w 0x21da057c1330d15 0x1e0414c88410576 0x290402d800d116e 0x2ee239858906f6) (w 0xffc209870f0019 0xf7405d8351007e 0x11442518497071a 0xfe2c480a90102)) (q (w 0x2ee0988ad5015d 0x3a62c4829914f9 0x3a43c080270f25 0x114441e8081007e) (w 0x9e04680a9012a 0x23c30f88ff0719 0x9c3eb8673094a 0x9e228808d0152)))))) (q (q (q (q (q (w 0xe3451e84ed0d41 0xbf40e88118807f 0x8404c807d00fe 0x760338143003a) (w 0x11aa010c49d082d 0x20600085e109aa 0x2f843158525189d 0x197c13c408d87de)) (q (w 0x243400b808d0b82 0x11fc007871501aa 0x23e1348780811b 0x106204ac4f114fd) (w 0x284c36240a98baa 0xf74155838c81ab 0x61c38340e987c6 0x27ec21a40f3830a))) (q (q (w 0xaac2258c98821f 0x52e3908c72823b 0x1e020bec4950dad 0x175420641858d0a) (w 0x94c3c04187941a 0x68e23b84f6833f 0x14820d4c9010f01 0x78c65641bd8612)) (q (w 0xb1c0f683210aba 0x7062ce83ac837f 0x1e020e1c2dd0f01 0x57c3c0416b82d6) (w 0x736133878082bf 0x1e020eac26b0f01 0x1f8c3c041ed851e 0x7ce14a878083df)))) (q (q (q (w 0x1e020fbc26d0f01 0x1f943c041fd84de 0x5960b287808403 0x1e02111c2930f01) (w 0x9443c0423b849e 0x59e0b38780849f 0x1e020b6c16d0f01 0x9740b9417182e2)) (q (w 0x5de12e817682e7 0x1e02128c25d05cd 0xb843c0425384ca 0x97e16f878084b3) (w 0x1e02132c8570f01 0x22ac3c0426791aa 0x9ae16b878084d3 0x1e02136c8d90f01))) (q (q (w 0x23a43c0426f92f6 0xa3e498878084fb 0x1e02149c9950f01 0x277c3c04295930e) (w 0xa6e39687808533 0x1e02150c67f0f01 0x28bc3c042af935e 0xb564ec87808567)) (q (w 0x1e0216bcac90f01 0x2edc3c042d99132 0xb7e61d878085bb 0x1e02170cc670f01) (w 0xaa43c042e38a46 0xb9e41b87808553 0x1e0217ec8410f01 0x85c3c043159366))))) (q (q (q (q (w 0xcbe3c28780842f 0x1e0219cc6310f01 0x97408b433b907e 0x97615c8780822f) (w 0x1e02148c2910f01 0x3b43c0419d833a 0xae6343878081db 0x1e0213fc27f0f01)) (q (w 0xa8c3c04135826a 0x8e01187808547 0x1e82110c2210f01 0x16aa1a0c7a50002) (w 0x1143f3434f8a36 0x199a022c6070ca2 0xd5e2f4866b06da 0x10841b2c07506d1))) (q (q (w 0xdb6309842486d7 0xdee1a080830f5d 0x138c5f685a50aca 0x9c00082b1099e) (w 0xdac1b287d70b5a 0x24e43eb85ad06da 0x433884510bc2 0x16bc254848a8563)) (q (w 0x111403a82e50bd6 0x2f2c33782b706d2 0x1d615887db0cde 0x1d431086910fa9) (w 0x93c2ef42b1841e 0xad41ba424f8c36 0xad63ff83cb169a 0x1d4c118818100a5)))) (q (q (q (w 0x14043bb87cd0f26 0x2d742b680270002 0xe215bc6710bc2 0xcd42da807102ee) (w 0x109418480a90cce 0x129c2f08027047a 0x2041c684df11fe 0x19c4225833b041e)) (q (w 0x1f1c44887cc8073 0xad2038c3230eee 0xe4038841907fe 0x129c15b833b04a2) (w 0xe3426f83dd11fe 0x433880270102 0x83c158859f0faa 0x9e03a86210896))) (q (q (w 0xe601388e70f45 0xe601c81450085 0x236a021c05d0125 0xa643794071888a) (w 0x6742ec8adc80eb 0x18ec1b9837d0076 0x5de14a853c8077 0x19aa0b7c2c102dd)) (q (w 0x16bc2c0811b12fe 0x17642ea843515ae 0x46e1a985ef0866 0x67615180ad04d5) (w 0x9461fd84411419 0x1fea151c3930dfd 0x128c24b838d01ba 0x12643ec40dd887e)))))))) (q (q (q (q (q (q (q (w 0xd342d282510f26 0x106419a800d007a 0x1fec07f80c90be6 0xfec222838d16ce) (w 0x37421f84a3092e 0x3760f3852a807b 0x75207fc0ed00c9 0x1d043b442b18ba2)) (q (w 0x1dc1ec8012856b 0xe6c2c940138466 0xb2c317855d00ef 0xb960d886a4856f) (w 0x31020ddc04d0375 0x1da1a6c3810dda 0x74c5e28c6502a6 0xd961cf84b880ef))) (q (q (w 0x1b9a1b4c0030f61 0x15021b5c4f10b9a 0x2dc4097436d9532 0xe060238154825f) (w 0xa7219cc1f30671 0x2eba14ec4b10baa 0x52c18d43838e8a 0xe1e0b581f68297)) (q (w 0xb921c4c16d03ed 0x120c23b81e70d06 0x157409f809f0642 0x79e30382cb10ee) (w 0x24e2172c4c10345 0x1c121c8c5e50ce6 0x10040f5439d8bc2 0x19c08c43a58c32)))) (q (q (q (w 0xefe0f18894874f 0xbe453802f1015 0x2321e1c58304e5 0x3e406987e90986) (w 0xf1627083e0811b 0xf2e060868906fd 0x88c11d8b810541 0xf3416e8ab6879b)) (q (w 0x1f5c09f893e879b 0x132c1e043cf8f7a 0x31ca1dac3b50b4e 0xaa43bb43c182a2) (w 0xf4e1a981ae8553 0x1ada1e5cbc70795 0xe140a5816f144e 0x50450082e50dee))) (q (q (w 0x73c3bb414b8c0e 0x59e0b38776839f 0x3a172c87b0eed 0x72c3bb43dd8ae6) (w 0x19840108a3c8397 0xef4438402187f6 0x17044778afd07c3 0xa240c7826a87cf)) (q (w 0x6921f5c2230476 0x143c09681d900f2 0x31a20ecc30909de 0x12c414e8221043e) (w 0x24602e8090843f 0x47a14ec07d00ce 0x48208fc4f1109a 0xffe0ce83fd80ba))))) (q (q (q (q (w 0x2afa202c1f30a9d 0x104e11d808f053e 0x4b4170807d17f5 0x2bc36e84e30612) (w 0x1914098823b04e2 0x2d6a20bc1330bda 0x208220bc4170476 0x105e11d84170446)) (q (w 0x1b4007821f0f39 0xe343d5842d03f2 0x25417081d90f7e 0xc2459f8431030a) (w 0x8ec20b87610e9e 0x4fc09d85ed0262 0x1f404841858266 0x19c0708acb034a))) (q (q (w 0x8646384091956e 0x8ec14481f3053a 0xe1a0ecc3090bda 0x76410fc2e304d6) (w 0x7e4007879d023e 0xa240f987bf085a 0xc242f6823b0122 0x3943d58ab700ce)) (q (w 0x88c1f582008123 0x1d3c55b83090122 0x32048c5ed0ec2 0x17b411183eb0402) (w 0xf8c288411f8612 0x87a0ecc38d03a2 0x138c57181d90b6a 0x894090823c83b3)))) (q (q (q (w 0x5c417182b3010a 0x7e60fb816b0036 0x8944a583fd0479 0x195c0fc826b010a) (w 0x9ac0b58712810b 0x764042840d05c6 0x21609884e30936 0xcc4012805d0ea5)) (q (w 0x744037811904a6 0x7cc1418085071a 0x3424d811f0476 0x138c2f680e101b6) (w 0x4fc09981850122 0x9618481310276 0x4ac14d81210ea5 0xa2455f8293043a))) (q (q (w 0x36c08f800d004a 0x8ec271830901c2 0x4cc0c280910bda 0x96098813b027e) (w 0x2dc400c82dd0471 0x77c4dc892b0a0a 0x6b2037c4e30bda 0x128c24b838d0206)) (q (w 0x76c0b5826d056a 0x7744b580ac810b 0x2b4042806e815b 0x1be006830909c6) (w 0x7cc5c78b050825 0x1d7c2f6875d056a 0x21422580ba810b 0x39407080db00de)))))) (q (q (q (q (q (w 0x2bc2718309190e 0x4cc0c28091004a 0x96098813b027e 0x242a037c1330ecd) (w 0x1e8c2538221174a 0x4d40338bf9003a 0x43ea8753005a 0x76184821709c6)) (q (w 0x4ec00e83ff0e99 0x39406d800d00de 0x8ec271830901ea 0x1ef200ec0250262) (w 0x7600e8085827e 0x32048c13f14cd 0x27413580f7070e 0x3d413184e30252))) (q (q (w 0x74098823b0612 0xb0a04ec06f004a 0x341d3816b0746 0x254035838d101e) (w 0x9ac09d813f0e9e 0x3d4131843105c6 0x8ec037809d0612 0x76012801d0262)) (q (w 0x1d343aa802d0e95 0x2562f38268804b 0xc1434f80e11555 0xa84493841b0562) (w 0x2762e7823b094e 0x6c00f8a790049 0x38406d800d0276 0x6d200fc5f50262)))) (q (q (q (w 0x5ec2b987e70626 0x269c1438777097a 0x7a012c13110b2 0x53417f802516ee) (w 0x9f43eb82bb04d6 0x8ec13282e70562 0x2742d485f10e86 0x44200fc5f3003a)) (q (w 0x96033826f0242 0x2763d1802d0f61 0x23c18283eb05ad 0x8ec04e84a70542) (w 0x20b45ca409d803e 0xa640f782ff03da 0x7c04e80e509ba 0x4fc3a7401f8476))) (q (q (w 0x7e00f8084813b 0x7c09f80950f7d 0x6c5598288810b 0x75403382ff04d6) (w 0x2adc2f3827d011e 0x274042813f0f7e 0x7c098823b0276 0x1f41f480188037)) (q (w 0x36c0708215001a 0x19c14d80928033 0x2adc5fc83cd0526 0xa2440f85cb03d6) (w 0x8ec182807d0032 0x9ac012800c8033 0x4c400c80db01c2 0x1f5404a81570036))))) (q (q (q (q (w 0x1d4a00cc06f003e 0x1f5417b87b10992 0x12b409d801903e6 0xa04093401b80de) (w 0x174006401f8256 0x3dc08680930b16 0x138403f83c5003e 0x10c006401f87d2)) (q (w 0x182408980f7024a 0x7441c6851100da 0x4c41f48049003e 0x640f9867500de) (w 0x4ec3a9801d0036 0x108200cc13f0f7a 0x68a00dc78b0006 0x19c4040401d87e6))) (q (q (w 0x96369837a803f 0xd22021c5ed0379 0x134407c40498bd6 0x1be275811a80cf) (w 0xc9a03fc5eb030d 0xb2c19740818002 0xce01980f8810b 0xd5a015c1490055)) (q (w 0x15bc18840938002 0x276303809e812b 0xe204fc1430339 0xd141da40398bea) (w 0x2be0168728815b 0x1dda05dc5190731 0x5843bb40e1846e 0x3de0af877681eb)))) (q (q (q (w 0x1dda081c5890eed 0x161c3bb410d8af6 0x44e2c087768223 0x1dda08cc2970eed) (w 0x1843bb411b846a 0x16e02d877680c3 0x1dda08fc1650eed 0x63c3bb41218446)) (q (w 0x49e0c98776824b 0x1dda094c1990eed 0x58c3bb4131832e 0x4ee0b48776826b) (w 0x1dda02fc05f0eed 0x23143bb4157832a 0x5860e3877682bf 0x1dda0b1c1c50eed))) (q (q (w 0x6ac0d341658392 0x5ae0d581a482d3 0x5ca0bac1ab02e9 0x6ac08a41738356) (w 0x562b78014822b 0x61618f86bd0635 0x5ca0c3c1670a79 0x5ce29e853903f6)) (q (w 0x231c34e807706c1 0x30439980b70d12 0x13920c7c381008e 0x1b2c1b082330906) (w 0x2dc2af88c7061a 0x4fc165801d0182 0x149a00ecaf5040a 0xa20c9c13f06b2))))))) (q (q (w 0x8341f34029944e 0x65613b827b0492 0x13ec1d983f30679 0x8444638360832f) (w 0x5440ca41998176 0x65630382f515fa 0xc0414080f50395 0x24a07ac05f04aa)) (q (w 0x10da049c30b0b62 0x5aa0cec43d06c6 0xc012407980f2 0x15a2012c41f022e) (w 0xa1c14682ed0bb6 0x17c40988b730192 0x347 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,139102516093015),(2,563003285440143392),(5,252566065176379990021716885508),(7,66527433515093),(8,2147663877),(9,3390080791251400998552736499807782449195302917),(10,2454426608217830859824227680583686),(12,12281348129),(13,1139528365683712054),(14,309514329482442910028968296454),(15,140204444491995),(16,1139529467410686151),(17,8117540287062052216884),(18,1139477233024032821),(19,140202833780856),(20,38387896039554180803002384),(21,77380661308244735986737297),(22,123703179010133),(23,34088551882759),(24,571990140776587270),(25,66526561099861),(26,70126220915314025257164935),(28,17114800353),(29,70126147119328882568233012),(30,15101255893),(31,8043753311868067954833),(32,4611947257445902303273),(33,140754602909879),(34,38388006891177951707627582),(35,47831507533831),(36,1153061707776221399),(37,17593662578695),(39,91880170278820815613009925),(40,572010484829118496),(41,468400752277372945),(43,2515276312909971273525938507595804),(45,9195020328),(47,9195003944),(48,9731907624),(49,38388006841619111534207008),(50,1026874047126208553),(51,572010484829167648),(52,30239321489415),(55,1148544913069760719),(56,8560329705424642769032),(57,572025878998401084),(58,1013428124195520564),(59,13429792686745225437225),(60,8486285992060509085737),(63,1148536666665377967),(64,77078319285472674971369662),(65,16979255381),(66,101167016157245),(67,113260906021007),(69,1121518367436087494),(70,36573585117064633111732264),(71,103366442500148),(72,15033663521),(73,1148544913606688943),(74,110621361619237330831917126),(77,123159530176565),(78,69827377463343),(79,9408839363031146307636),(80,68010268689594547740868765),(81,1270064574820999191),(82,257516917532217056534802350086),(83,68725651120160),(84,138003206545604),(85,117661971955765),(86,572025879065714767),(87,1035894440587862071),(88,1108007568621101203),(89,9335174021314206433437),(93,544992186538917895),(99,4021840617514677665836),(106,261234070107955206),(107,463918595878346759),(108,69826370822199),(110,468429893160804397),(111,968375087236694163),(112,97318390079528),(116,125909182619857),(118,127008962437172),(119,722988418703555085364703068164),(121,3800412117042022678567),(122,5172588922932803417538777500917800),(123,95118829191208),(124,8322211925),(126,77077138554231571340304516),(127,8523219974117707382825),(128,8560262142083242016902),(129,16712015912),(131,33538191892486),(134,128108608659496),(135,8191327264457341583492),(136,15638241320),(137,15638257704),(138,101717039816745),(139,139103723774005),(140,136901614297128),(141,97318524297256),(142,8449622217735689380000),(143,90718635196456),(144,101717106917416),(145,563003285842878496),(146,100617059360808),(147,127005338427432),(148,127004801294376),(151,8818579617206003515542),(152,127005875298344),(154,125905692565544),(155,68722228437009),(157,125905155432488),(165,572025878662987793),(167,562979093835259945),(168,68727664844845),(170,27447959558),(171,100616522227752),(172,1044949476047913029),(175,136901613223976),(176,8560118009300832780328),(177,6789194543930004275240),(178,8560081975006121230376),(179,125905154768936),(180,1035927981061619753),(181,1035923583015108649),(182,125905692565556),(183,224858516987950),(184,125905155432500),(185,70126147164355527891656745),(186,1026915284114505769),(187,8560320682280388689972),(188,69825095983126),(190,981881486327300241),(191,140202431127709),(194,34088551710742),(195,8560320698773867495464),(196,4685936913316762279958),(197,274853519207667371243443904518),(198,77380661294731186580938902),(199,37782141835143708544409632),(200,76170886956420411942215844),(201,4612122915425703354409),(202,4686036000757518884886),(203,4612122919824219668512),(204,2535600813381837659193616755736580),(206,9076798001593970106518),(207,12013690932),(208,1139528367697264668),(209,69822255308792517060386856),(212,136901815623732),(215,1148541614467727558),(216,572024229395554336),(217,3099287206958534279172),(219,55528894382125),(221,468400752277356551),(223,68723033874464),(224,76472675594879163092541580),(225,103915459944500),(230,846777896962129972),(231,8560118009300698333224),(232,123709890871453),(234,101167016476724),(235,4648863265240792809516),(243,69827377766453),(245,1126023616599310493),(246,828757449729155124),(249,136901614297140),(250,1148555906038071348),(251,103366039732276),(254,103366442385460),(255,3689731662496309231620),(259,572025878998401077),(261,4685941425712012869679),(263,15101239501),(264,468430992873742368),(265,68725651234869),(269,999917878961954951),(279,3763487110844574400551),(285,12282388532),(287,1071984270166769830),(291,6308945939),(294,534854476883333206077973372969),(295,9408947487359112798260),(296,140202162692303),(300,139100905775156),(301,71333560125763489279221905),(302,9408960997608641716276),(303,139100905906228),(304,6715317473098133651510),(305,1040432131183337622),(306,1139511873076699188),(307,846777897297674292),(308,1107986675685048372),(309,103915527053364),(310,136901479923764),(313,1148554809748234455),(318,101167016550452),(319,77077212075463598836686900),(323,855785096552431766),(327,9298019301845458190388),(328,8707894651364148551732),(329,1031425481684066356),(330,124806919127092),(332,118208037281844),(335,138551150108828),(336,828760199649271860),(337,314466089898005497289764077600),(338,69825498636373),(340,1031427681042202664),(341,125909182669013),(342,571990141984759834),(343,1121500773101920308),(347,13429792702690895503404),(348,7932928714642998607924),(354,68725651234845),(356,8302034753247350333585),(358,3020136465),(361,15053106167432971141196),(362,1148536114828992564),(364,101167352021044),(365,468430991934496847),(367,1112492474402897972),(369,1148513574035103796),(370,9187586560124268249128),(372,1824005133320118278),(373,69827377741879),(379,16979533911),(380,6510051376),(381,139102651064503),(382,103366442246196),(383,12819292332),(384,140200551833772),(385,17114325164),(390,224851335888900),(394,1044961022799028276),(395,9799082121),(396,68727664525357),(398,3837386693622570016800),(404,76170591758970140204089500),(412,1148557009911996468),(413,1153058408301518900),(415,1148535016793931933),(416,116556286443604),(419,56630687752199),(422,37782621621646203585658884),(423,127008962281605),(426,1040455223477985427),(428,68723436609568),(429,4612122915424159850513),(430,3210111805282712813596),(431,70126184012817578937352326),(432,1783494178089844768),(434,9298167940976811319452),(436,139102583955577),(437,1148548762098589886),(438,70126147029229946415054908),(439,990910679573209225),(440,9335169523762027266236),(447,1819524072003149856),(449,314474553005990655443379634220),(450,224306412503116),(452,1031427680707649588),(456,1139547610292166871),(457,53332622811168),(459,68727664648261),(462,140204444524769),(464,9482761484153076244684),(466,1148541614736203933),(468,1736757),(469,30239724142614),(472,12819341489),(476,279253416419786774),(477,8302007723402040770693),(479,270246217769164845),(480,14905541237437658603583),(481,1148554809546907863),(484,103913512837152),(485,314468205850064562689742733330),(487,138553497919536),(488,139646366089276),(489,1148544913673740498),(493,4021840612566875078672),(494,544992185599828009),(496,4095636603756207259692),(508,14351972260597132320786),(514,9408960997608440389684),(515,562984041973194793),(518,1148555360443424943),(520,999917878962077875),(529,120411020501149),(531,74357498236005668710121607),(538,999917878962077846),(540,8322490455),(541,140202229817479),(556,140202699579596),(557,14757823148216879308818),(558,85770430816341),(559,1148554809748234456),(564,9076816020391130185906),(566,127008694296791),(576,9371981942711529709673),(578,32946770778245046251143196),(584,122408425141372623522463797),(586,14631444625),(592,571987392802971689),(597,8302034751047588905117),(605,4021840609816753848364),(607,9408807865323961450646),(611,1783495277937418316),(615,1139536064413335652),(617,1139537164662710374),(619,122060220833949),(634,563017030140936269),(645,123709488275613),(660,27179786246),(663,436899197472735261),(665,1139547610292166869),(671,4161241111),(674,77078245408419438575182007),(676,1121517267790217412),(681,9298203974172413665476),(682,609133602643964089856338354214),(686,68727664902197),(693,572013234279079976),(720,53330340814865),(726,139104932864213),(731,1144045712361316558),(732,127008962699430),(734,47832917008422),(735,544758907138607916221928480809),(747,69825498636343),(766,7674566190327542120583),(767,1148557009912398040),(769,3837377684774584754227),(770,9445872513348978540757),(779,8191178622027387027601),(785,37782953708079925550268453),(787,968378385771675814),(797,118761551593619),(798,68010268689595097966444701),(799,215419702862970880196360683524),(801,125909182619805),(804,9076811514592278274198),(806,1148541614333493405),(807,572025875844038685),(816,139102651064525),(828,9408695262138332397703),(830,8560302679978654875781),(833,69827377455136),(836,222652312633348),(840,1135044010664698060),(841,4464575975085928947734),(842,3252489),(843,3350793),(844,3350799),(845,572024229395554366),(846,222105241526313),(849,127008023158934),(850,3320765255823988736044),(852,3350811),(853,68722496970784),(854,3252517),(855,15089860038491833032708),(857,1652882090032988199),(860,7674638256168252833927),(863,14646976032994075500562),(864,217707194990636),(866,222105241501740),(867,224854020571180),(873,1139537163924217958),(874,220458121805900),(875,936845490053595281),(876,1040449725718372535),(877,563005484933161020),(879,631424986976103888759909777558),(881,68725986992208),(884,4058752127205888040982),(885,972895731106373767),(888,3252551),(891,222657145061452),(892,117658213859381),(893,631424986976103888759440015510),(894,15052948535398095282194),(897,9076816019291618295955),(900,127008492937429),(901,74357129242571351646634134),(902,405368501919383568),(907,6510067772),(909,123315045737117300424278060),(913,140202162692279),(914,549710667369640007405794680873),(915,255033179546539802133392449540),(922,279256165937225769),(923,30829748465705265861550086),(924,8560329705973257527462),(926,112710479126663),(949,69827377741871),(996,1112516666678870180),(1011,69827377741886),(1014,563009333223923780),(1015,463901001746030614),(1019,563003286044123168),(1021,123709488226454),(1025,1153060607929024669),(1027,138003475005653),(1033,118761551708293),(1035,495453140528439366),(1038,1013430876934627488),(1040,1148519072331612310),(1044,118210855846020),(1047,3837386691973973352455),(1053,136905774579798),(1062,121510330744989),(1065,118761551667357),(1072,69825498669118),(1073,1139541013222342862),(1081,1121531562716471480),(1083,69827377725500),(1087,117112150016204),(1090,743151116342337574),(1092,3320765255821304053764),(1094,9298203974172413624516),(1098,32989040255012),(1099,3689754181594427990020),(1102,139102919516317),(1103,1139538264443338957),(1104,69822679744544),(1105,9335160511064274591891),(1113,69827377856604),(1114,6510329948),(1115,69827377725493),(1116,1153058410315186389),(1119,140204578291884),(1123,218254266122244),(1125,1148553160883396798),(1126,53329065590801),(1129,31133160660864922755940356),(1134,563000536661000252),(1135,1004372540053184550),(1136,141303955308668),(1137,463918595073040425),(1139,1278037),(1141,139103053717710),(1142,76473782494107423305220253),(1146,126459139006569),(1147,47834259308599),(1149,1148555359906676919),(1154,113263389155483),(1159,1824027674583752780),(1160,1278005),(1161,4649007398023202455628),(1162,9194176534),(1163,8117549295912521187534),(1164,47832446869511),(1170,9224480046622218576019),(1171,117110270566547),(1174,9335061429123893952540),(1177,572025878663061559),(1182,77380661308242536427020448),(1185,8389001245),(1186,222105577119788),(1191,9076766449452570189865),(1195,118209782145156),(1197,53332421550148),(1198,1121531562515243192),(1201,38387896242240906133602348),(1207,9445746394417134698656),(1211,1819484488779169821),(1220,9408852906269715513494),(1221,125352446599209),(1224,136903963369685),(1227,9076874545743393079471),(1234,9664077865),(1236,544992186539229222),(1237,1071978770998018193),(1242,69827377872958),(1243,77380661402821421431185430),(1248,126451958227045),(1250,69825297080375),(1258,441397847553171511),(1265,1842018980529963016),(1267,4161200147),(1268,563003286044188704),(1270,572010485097603104),(1271,1837521980522930254),(1276,37478951172067865758367772),(1278,3099287206958198734852),(1279,8523595835),(1280,563003284902903825),(1281,14765711573),(1283,68725987065885),(1284,3837386691973973729321),(1289,27179327494),(1290,69822679752751),(1291,7674638256169058181253),(1297,9408965508355497582782),(1298,14429642884),(1302,70126220933327874010955926),(1308,14430150789),(1309,69822142816288),(1310,119861197504711),(1312,1044953874766020741),(1316,1108004270019068111),(1322,57177826205701),(1326,8389361723),(1329,463926290647785513),(1332,3837386691975785865248),(1335,105007051849766),(1336,486445941273698372),(1345,130857387729111),(1346,441403896880578610),(1350,68726255427661),(1351,56628540227631),(1354,32988368994321),(1357,1148538315999994054),(1361,981902380739747991),(1362,2250741493062791380996),(1367,222656809025542),(1370,100615448576132),(1371,12282159236),(1372,9076770979996407218326),(1378,136904567349432),(1384,120960776315013),(1385,8302034753247350751377),(1387,1148545463832297679),(1396,1062977070777933988),(1402,68725986803765),(1403,53330475032593),(1405,1153058410315161816),(1406,69827176546359),(1409,9076798002144061571207),(1411,139654017573038),(1412,9076798001593970114695),(1416,69822679760918),(1417,69822679785494),(1419,118761685901447),(1423,125909182677205),(1425,125908578640019),(1428,69823015346224),(1430,69824827285557),(1431,138554371571901),(1432,1139536613564719249),(1433,68726725247029),(1435,1130507972356915350),(1446,7969952820925654245509),(1450,648588169021038624),(1451,8523251547150365376678),(1459,15101280465),(1462,16980091054),(1463,16980353077),(1464,16040902799),(1467,121504558719036),(1468,68723637747741),(1469,8389115933),(1471,828762948495523990),(1475,136351858475049),(1476,15369691349),(1477,27204004159657838140555282),(1479,1148554809748234424),(1480,572025879535558743),(1490,138003474981060),(1495,69825498677335),(1498,139102651064477),(1502,4161085457),(1506,68723436593188),(1507,468430988847120391),(1510,5839044627),(1511,33539064520742),(1517,120960574963911),(1519,47832447107091),(1521,68726725247027),(1527,4026900497),(1531,38386900045993434027507756),(1532,123709689569425),(1538,30829305680793252013326340),(1547,999917878961954963),(1553,1648378493358686257),(1555,47832917008437),(1564,4058752127206894788649),(1567,6510067760),(1570,69827377856572),(1573,454896551270432809),(1574,31131979925116371476004908),(1576,34088820334630),(1578,68725584339012),(1585,224855966539780),(1586,68726724976693),(1593,222109872152620),(1596,240189082819664412155060797484),(1600,98530332310453589293457414),(1602,563003834994483255),(1604,572025877991931983),(1609,15089900570890291265540),(1612,8302034753247485034656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc1e384270201 0x17bc54185790a36 0x18ec006410186a6 0x11a451e41a59472) (w 0x3455c851d04ae 0xcb44ab86d9033a 0xfec37585f3066a 0x6ae4268ad0834f)) (q (w 0x6ac54d849f01f9 0x2e243ce40fd84a2 0x29bc51141ad818a 0x30e450485a50b8a) (w 0x57c30041bd8302 0x69c0d241c58206 0x69e0818600834b 0xfec3758b890349))) (q (q (w 0x46608c81a6834b 0xb620b9c5d902e5 0xedc21441a782ce 0x251462841c78856) (w 0x21ca0e4c22d0d3a 0xec40b041cb8206 0x113c08c41618512 0x5cc2a441198bce)) (q (w 0x2520b9c5830666 0x2564d488170d66 0x1e20ecc0bd0ec9 0x4d429d407980fa) (w 0x3dc133407d8b32 0x17b427786fa826b 0x55c07382b883b7 0x97c09a40e78242)))) (q (q (q (w 0x3940c641358242 0xb520c6c4ef0612 0x47c0fb41dd8242 0x38c13b800d0482) (w 0x1cba0f7c2990192 0x2f8a0adc15b0d5a 0x8ac101827507b6 0x1c6c36382f3063e)) (q (w 0x1405384fb0766 0x7e623f8a5d09ee 0xe320fdc4571509 0x1ae404b806d00f6) (w 0x7760ee879280f7 0x3ce07580f304f5 0xada0d3c121034d 0x1694511415b82b6))) (q (q (w 0xdc42da88628403 0x2274085810911da 0x42630984ef11f6 0x2f12085c67b0319) (w 0x3040eb860b02b6 0x6fc17c831b040a 0x2cca0adc2cb027e 0xf94482418d8b1e)) (q (w 0x2dc404b812b07be 0xc8417682271446 0x77204bc1430636 0x38c0ce412b8752) (w 0x67c0c38315001a 0x38e08885db0bba 0x7020c3c59d0719 0xc0c1b384b500da))))) (q (q (q (q (w 0x10f421b819d0e16 0x27540f783ed0dbe 0x50c04b805705de 0x17ac0828259113a) (w 0x25e03084ef0c26 0x13bc12c80e303ed 0x59c05f876701c7 0x4163eb85eb0f8e)) (q (w 0xbbc4a282e90129 0x5204ac71717de 0x25402b89d50816 0x29a43b380970ea6) (w 0x4fc05f82110176 0x3c32287cd0a32 0xd3200ac7d7020a 0xecc4898c55002e))) (q (q (w 0x1b8c4f48005014e 0x11fc0078645027e 0x2e40cc87cc80af 0x11fc02b813f0186) (w 0x4ac1d487bd002a 0x7da00ac00f0f62 0x15e2c6853b0bb6 0x104403f826b03ed)) (q (w 0x1d4050838d023e 0x1d9c0a284ab074a 0xea422284db017e 0x9aa00ac01500ff) (w 0x59c1548161024a 0x256090823b0222 0x5600780150f61 0x1e4c0fc80e30fad)))) (q (q (q (w 0x4fc4e085eb034e 0x1ef447388f502ce 0x1fe03f83a9002a 0x1ec204bc0830f61) (w 0x252057c793015e 0x25647a80af0bda 0xb4446e832306d9 0x1f5c04a8767091a)) (q (w 0xea447a8167012e 0x5603f80150ada 0x1e8a03fc0330119 0x4e42974015802a) (w 0xa141d88162811b 0x15e15d8056812b 0x228c006813b069d 0x1f41c681df0802))) (q (q (w 0x4a428d8113113e 0x1ec203ec5b9024e 0xd4006409781f2 0xf4c4c4867d0806) (w 0x1ec4222846d06a6 0xd601680150226 0x17a428d8ad700f9 0xc8c3f6407d8226)) (q (w 0x59c29d853d0b1a 0x3d400640af8a36 0x4c406f80e716ae 0x44c3c9823b0242) (w 0x3206fc0c5002a 0xc7a071c05b00be 0x1bdc4f189450112 0x22609f83d7070a)))))) (q (q (q (q (q (w 0x244c1b883af030d 0x13e4239847501eb 0xc941bb83d509f6 0x3d2082c5f50646) (w 0x13ec27c847308fa 0x38404c40f58bea 0x22204cc14300d6 0x2643a9808987b2)) (q (w 0x4144ad80f507aa 0x24c07182e303c2 0x9642778299113a 0x1f1c05f813f0ece) (w 0x44c06f841f0c8a 0x5403e80c506a6 0x2ba03ec7d70f7a 0x56462a40af821a))) (q (q (w 0xecc14c891301c6 0x1b8c4f4876707aa 0x1f1c54680bf027e 0x1914057811306a6) (w 0x11fc20f80c5002a 0x2d5a03ec7bd00fa 0x484057c1310612 0x1fc3d840df8476)) (q (w 0x31400a80df0f26 0x1e8c01a87bd00fa 0x2cdc03c8086802b 0x3940ed84bf025a) (w 0x17541a181bc806b 0x1e62f58437086a 0x51401ac3090069 0x1fbc064807880fb)))) (q (q (q (w 0x1ba4176820080ff 0x2c22043c18104f6 0x42a06fc00d1052 0x3d631080e18bea) (w 0x21c1a185d5035d 0x1e406484db0d26 0x70c1c4407989b6 0xd601a8014820b)) (q (w 0x9640b6859904b5 0x23ec084812e8217 0x17d4309830901ca 0x107c03284ef006a) (w 0x239c00a80c50f7a 0x1e4c07f879301c2 0x543de841f018a 0x1a240e481b4806b))) (q (q (w 0x21c0fe80cb029a 0x15cc277861304b2 0x7fc20740878302 0x21c3eb847f000a) (w 0x17ac2b981810aaa 0x30c2fa8271170e 0x19428f813f00d2 0x2fc3b380c5083e)) (q (w 0x5401a84ef0f7a 0x7342ee80de800b 0xb8c135816d03da 0xa6400287cd0126) (w 0x19405f876709de 0x17d401a8271170e 0x17ac20f80c5002a 0x136c03e40058f7a))))) (q (q (q (q (w 0x24541dd403591ce 0x2624006838d0192 0x11b4037821b182e 0x6401a844506a6) (w 0x31400284db002a 0x15cc2228078806b 0x1bc31e40798f9a 0x1d9c1d28145088a)) (q (w 0x136c00a8079017e 0x1601a8793000a 0x130c0e386af0ddd 0x5c1c788970656) (w 0xcc2078323111a 0x1f3428d80ed0f26 0x15cc2ba898b08fe 0xfbc04187bd0ada))) (q (q (w 0x1ec4016800f01f2 0x1600a80c5000a 0x5627480fb013d 0x1ee2002c0050f45) (w 0x15cc2ba87bb01da 0x18b424484ba802f 0xbbc02040338c5e 0x8a40c7403585e6)) (q (w 0x116401084328083 0x11041fd85eb0cc2 0x3402d83748043 0x18ec42683651052) (w 0x11041fd8a39082a 0x19ec024838d065a 0x142fa82510042 0x281c24381968093)))) (q (q (q (w 0x2f43ad405b85a2 0x1401e804880df 0x16e09c805a8093 0x12600287090091) (w 0x110407e88531479 0x1f6381832880f3 0x21e0e980c718c9 0x253c037807f03b1)) (q (w 0x2c0c219816900f2 0x141fd85eb0882 0xd420340498092 0x143848048806b) (w 0x1401087d68093 0x1f2024c04901ea 0x1e45ed819f0a3a 0x28e421988291712))) (q (q (w 0xfec2f584410e12 0x86010800480df 0x84002804900dd 0x12622081a48043) (w 0x13bc002803d0041 0xdcc1cf836e8043 0xcb4220835306f2 0x1a0c0a5802880df)) (q (w 0x1cd40178aa48053 0x12ea03ec4a105ea 0xe8203fc14f1896 0x179408188b9065a) (w 0x27e23f87a28127 0xfa06fc9910f45 0x37a01fc89d1662 0xfa06fc7d508e6))))))) (q (q (q (q (q (q (w 0x31406f403f8892 0x38626987ba81bf 0x3d62f2844915f5 0x1ef407dc03d0f45) (w 0x51444e8c9881fb 0x172c0f540ff89ba 0x1f5a084c4010c92 0x6ac006409f813e)) (q (w 0x17cc49386eb1492 0xe32086c44107f6 0x42622287fb0212 0x11143fd86490719) (w 0x4a60f5838c824f 0x3fe22284ad01fd 0x42626e84ab0211 0x1f5c3ea8b6f1321))) (q (q (w 0x1f641d480df116e 0x22c049841481bf 0x17fc1398079109a 0xfec12884490206) (w 0x1f5406f83a91222 0x22e39183a880f3 0x1f1a049cac5022a 0x43e6879314c6)) (q (w 0x1e406f808b0126 0x2d9c32640798faa 0x4f4025408b82fe 0x21dc242862c8097) (w 0x4cc32740938c0e 0x15242ec855281bf 0x456227833306fa 0x1812095cad102e5)))) (q (q (q (w 0x175c096c8e1089e 0x4be3eb80f90f46 0x4bc09cc1190f25 0x244407c87a30966) (w 0x1e43d887bd0fae 0x2dc1e5412f8faa 0x4ac3e381530ae2 0x12cc00087cd089e)) (q (w 0x4fc07c87a30fae 0x1e8c3eb84b3025a 0x1f543d8891101f2 0x4b609787bd00f2) (w 0x1f5c339844d1005 0x1ec407c812d0f46 0x4b648887d500f2 0xde41af83511099))) (q (q (w 0xccc59180e3022a 0x45622781030002 0x4be12181b70d49 0xebc09784830319) (w 0xbcc0bf8853071a 0x309c3ec812306b2 0x1e4c3e3813f0bae 0x1ef408c844f022a)) (q (w 0x24443ea80790f62 0x1a4208ac12d0c42 0x4be227812b0962 0x4bc3e385710499) (w 0x43e686211222 0x4b416587d5089e 0x2cb43ec4115822a 0x40c08c845f0f26))))) (q (q (q (q (w 0x15c42df4119889a 0xb2c08c812b0f8e 0x113425387cd0f62 0x1f540008079022a) (w 0x1e61d4812d1222 0xac5fc893d03a1 0x1b4c3e8402b8292 0x2c4c065807c822b)) (q (w 0x32e092828880fb 0x1dc1cd84910e61 0x843d7407798ca 0x843da41198fa6) (w 0x30403e412b8fbe 0x4b65c5862280fb 0x1f0a097c1e70f19 0x313209dc7ab0042))) (q (q (w 0x4b4043413d8486 0x2f14632821308ee 0x2a9429f4087848a 0x82c17a8b11005e) (w 0xbe05b80c10486 0x4b61218a8f0e4d 0x2ca200dc01b0f2d 0x1d920a4c2c7077e)) (q (w 0x180a070c7d101c2 0x2ed43d4414f8b8a 0x1eb20a9c7b70eda 0x2c1a0acc7cb0042) (w 0x8fc51685db04c6 0xd4c098873901ca 0x1f343d887930226 0x13dc2398a0282c3)))) (q (q (q (w 0x19142b5816082c7 0x1c41aa80e282c3 0x44c222846d16ce 0x3843d887bd00e3) (w 0x1f62070c0bd02c2 0x5a63d881618042 0xe32070c07901c2 0x1c2427684e700de)) (q (w 0x1c2425e816280df 0x2b5c2d7836a82c7 0x38401287d682db 0x2ed43b2402580f2) (w 0x38606280bd0f42 0x920b9c11300dd 0x204c512402580fa 0x1f61fd86a30882))) (q (q (w 0x9403e80c50f51 0x9603c802101c2 0x58a03ec92d0829 0x1b6403e4163827e) (w 0x11040b1878d017a 0x3841d483fb007a 0x1ec2012c7d7004a 0x1e40128115022e)) (q (w 0xbec3ad40258fae 0xc6c15e812c80fb 0x38617a8b130292 0x30407080c502a5) (w 0x8420f813f017a 0x2ed403e40e180f2 0xea401280bd01c2 0x1f61b48078804b)))))) (q (q (q (q (q (w 0x1e403e82f70155 0xaf409e4025804a 0x1f61218a8f058e 0x22540f182ef0279) (w 0x4fc03e83210636 0x1ee203ec243151e 0x9407e40ab835a 0xbdc3d84025818a)) (q (w 0x963eb8079004a 0x285c006805900f5 0x1ee0f3802480b3 0x3863b680210ebd) (w 0x1e4010806f0f51 0x46406287b10226 0x1ea2010c07900f6 0x2dc31f406f800a))) (q (q (w 0x2bd416580c105de 0x59207ec13f037e 0x1e64098892701c6 0x1d4a071c1130eda) (w 0x34402583ad00da 0x12f427c801d07aa 0x18841968ba50102 0x6fc062806f09e6)) (q (w 0xbe457a82ed027e 0xcfa00ec0790596 0x38c488801d02da 0x5342c687cd0226) (w 0x84c5e28c6508e6 0x81411380fd03ae 0x2bd417c81bf05da 0x31403782cb027e)))) (q (q (q (w 0x9405e807b0042 0x444574401d80f2 0x146453480868043 0x163401081590ade) (w 0x319405b8483029a 0x1e40378213178a 0x1f410281e703ae 0x31457a82f9037e)) (q (w 0x7401282cb027e 0x12e24182d28043 0x1b626182db09f1 0x318c2e1882f01e1) (w 0x12c46981551926 0x2dc060848308ee 0x15bc0ad407b80da 0x1e403e813f00f6))) (q (q (w 0x1f410281d70426 0x4fc57a82f9037e 0x7401081e70596 0xd54080401d804a) (w 0x1eac0b9879c8043 0x21fc094407b8f76 0x112c107881d100e 0x163c538407d894e)) (q (w 0x51403e4081872e 0x81c24883c080fb 0x181c58f807d0ec6 0x21dc622839b08e6) (w 0x1e401687a30596 0x1d9a043c7bd017a 0x22c3ec40b780fa 0x1bc05e87670117))))) (q (q (q (q (w 0x1ef4060c079005a 0x9400e808701c7 0x15bc0a781fa810f 0x1f43b180930a32) (w 0x112c58f841d0646 0x1e8c23980790596 0xb41658877015a 0x38c3de80bd00f2)) (q (w 0x21e012801d010e 0xf601e807d0df1 0x1e8a071c4ab024d 0x21c01ec0c5007a) (w 0x15bc017878c81fb 0x1e743b0807b021a 0x3f43d5813b0156 0x7403c80c5017a))) (q (q (w 0x17cc071401d810e 0x4343b0402f81ca 0x4bc0f387ab017a 0x740f3809b006a) (w 0x24a01ac03d004a 0x3ac2e381791912 0xe6c248837f00fe 0x21dc2ae809d00ee)) (q (w 0x79c05e86070596 0x740128035018a 0xf603c8169006b 0x10201ac0350182) (w 0x18843de83cf027e 0xd401e801d004a 0x9624a8058803b 0x28f42768b17021d)))) (q (q (q (w 0x106424e88eb066a 0xd61fd84411406 0xf607285f3024d 0x13b4273884d122d) (w 0x10622083fb09ae 0xd2010c4450041 0x143ec40358cc2 0x1de00187d680b3)) (q (w 0x11203cc0f90f45 0x1f3203dc48908f6 0xda43eb407f8ae6 0x57c17240879712) (w 0x21c3ea4093803a 0x179c0f98872810f 0x160c00e85d70f26 0x2e243d885330f7a))) (q (q (w 0x1f6204dc7d7010e 0x26c22785830bfe 0x1ec2043c0870fae 0x2d9c01d409b9712) (w 0xccc08882ab0896 0xa461f40ab803a 0xbd409f83190d36 0x24cc3de40298c0e)) (q (w 0x1f244db40bd810e 0x1f6433d83330222 0x12f4117854d0b92 0x2f7c1238bcd038e) (w 0x24644fe824b07ee 0x16c078801106ba 0x59c3108409027e 0x26c05e80d3010e)))))))) (q (q (q (q (q (q (q (w 0x1ec205ec7bd003a 0x2ac05e40c181f6 0x2f602087608157 0x2f7c5e681c71901) (w 0x34c37888c707ee 0x11c35586c1018b 0x38e1d583590022 0x1ef207ec08701a6)) (q (w 0x4fc080c76700fa 0x2ac04d80fd0266 0x2ae1ca80c68137 0x292063c48f1165) (w 0x26c3c940a5803a 0x43600e81a681fb 0x43e07e80490f61 0x44e5c886830705))) (q (q (w 0x7411d819b0cf1 0x89c0be89a4822f 0x5c40fb82bb05f2 0xb8c0218117001a) (w 0x44c49382ff0fb2 0x8ec08280ed0f9a 0x7404380190d56 0x21c31084f30cf6)) (q (w 0x10e07e810d021e 0x10e02186430f79 0x21c082c05b0ecd 0x2974239811c8227) (w 0x1f640eb84e3028e 0xb444d282290062 0x1d9c3de8b7b1286 0x21c08986ab008e)))) (q (q (q (w 0x10c00e810d0032 0x10e087809b01fa 0xea04dcb2f0a75 0x10c199858301d2) (w 0x13ea074c7bd003a 0x154c2ec854908e6 0xccc2c1803b07aa 0x7402180870c42)) (q (w 0x10c22780e9027e 0x36c157800c8077 0x7cc11d83091042 0x15c4594043803a) (w 0x1c9202bc01d10ee 0x21e17a818111be 0x3640c081b11845 0xc6c34e81c9054e))) (q (q (w 0x1cec09f82f51142 0x3a601d87a281b7 0x231c366804f13c5 0x6c4263890f13de) (w 0x11f44fc82a7138a 0x13e00e81e508fe 0x22429486cd0465 0x794067804f09f6)) (q (w 0xc6c4f380bf142a 0xbd445089ed030a 0x143ec804f827e 0x1f62044c03b01d2) (w 0x224034852901b6 0x4fc01d800501d2 0x130405540898f26 0x2ae0d884f709f6))))) (q (q (q (q (w 0x4fc43b82cf00c5 0x22604487d480c7 0x2d52031c47f00c5 0x57c13d80c9007e) (w 0x239c00e82f5158a 0x3d40af88e10302 0x1f5c07c87b1158a 0x43e6803b0f46)) (q (w 0x5da01fc01d027e 0x57c0fe82950322 0x36e00e858302ce 0x176c02e83c903ed) (w 0x5c419b831506fa 0x12f421d80b1001a 0x1b8c4f4844907aa 0x64c3ec87b11076))) (q (q (w 0xfc31080db00c6 0xec3d18583027e 0xfe0448793003a 0xd444d5821905c5) (w 0x1cf42fe838d00d6 0x740a1827f062e 0x18e00e81d480bb 0x23a035c01d03d9)) (q (w 0x740fb4089803a 0x2c600e81fc811f 0x57206dc01d0475 0x740b840f5803a) (w 0x43e00e826681fb 0x992089c01d04d1 0x741364117803a 0x47600e81a88233)))) (q (q (q (w 0xa3a093c01d04f9 0x7414c4129803a 0x4be00e81f4825b 0x27e209dc01d0d7d) (w 0x744fe413d803a 0x52600e81b2828f 0xa82032c01d00c9 0x74157414d803a)) (q (w 0x54e00e8292829f 0x3ba0aac01d05bd 0x7417140ef803a 0x56e00e82fc82b3) (w 0xce20aec01d0629 0x7419d4163803a 0x5b600e825c82cb 0x3b20b8c01d0521))) (q (q (w 0x740f940ed803a 0x8e00e802282e7 0x93a0bbc01d04fd 0x7403a4179803a) (w 0x57e00e815e80eb 0x47a0b3c01d02cd 0x7400c411f803a 0x5f600e84048033)) (q (w 0x3da090c01d0241 0x7409a40f7803a 0x61e00e81c4826b 0x5a073c01d01cd) (w 0x740854017803a 0x5600e80148217 0xf8200ec03f0f79 0x1f9c4da82c1059e)))))) (q (q (q (q (q (w 0xbd4022407380e6 0x194a022c48908f6 0x15a0c6c60d08aa 0xfc01d87a300f6) (w 0x3ac13d403f85ea 0x1ee0c085bc80af 0x3ae3eb80ff11cd 0x21c0b38111007e)) (q (w 0x111420f803b0f46 0x2cbc047403f803a 0xcdc0ae85410bb6 0x51403a84ab01fa) (w 0xf42043c44509ba 0x21c3b3848d05a2 0x1f541c885830fae 0xec3d1801d007e))) (q (q (w 0x843e6403f8c8a 0x86322801d007e 0x5a43ec83c30fa9 0x8600e841f0042) (w 0x12ac2e6809b02a9 0x160c0b3809302be 0x12f403d814508a2 0xbd405f82eb0ece)) (q (w 0x1f5400087cd0106 0xec3d180f9005a 0xfc1ce87d8807f 0x843d8802d0faa) (w 0x1e4c01d801d0f46 0x1aa40518b10803b 0xe1412482c1055a 0x1bc3d240218d4a)))) (q (q (q (w 0x1be086801c807f 0x185a03dc1731589 0x3ba041c10b097a 0x1b0429486ad009a) (w 0x1bc28f822d0d3a 0x14a4639408781d2 0x6e40da804d03d2 0x189c0bd80870642)) (q (w 0x28ec06d82ed05e2 0x7400c80e90186 0x14a2049c06f0ae6 0x1bc34e80870306) (w 0x20c3b3408781d2 0x269404382bf13fe 0x24c61f831b044e 0x6407480c31476))) (q (q (w 0x1bc2b9801d01ca 0x3b43e687bd0fae 0x107c0b487d5003a 0x5c441440838faa) (w 0x10d460b85970bb2 0x17cc222803d086e 0x1f5c26e801d01ca 0x2ac459403d8106)) (q (w 0x1ca041c60708fe 0x14a45e381bb061e 0x1b0435680f50d8a 0x181c28f80330186) (w 0x3a451d86830d56 0x1fc037801d0032 0x58400e806f01da 0x7403d87d5007a))))) (q (q (q (q (w 0x1f4c1ee87dc8067 0xfc037801d01da 0xcc3d8403d8076 0x14404682a28067) (w 0x20c00b4051898a 0x6428f800f0d56 0x3a407c806f003a 0xa943df40178066)) (q (w 0x5e01980e9002e 0x3a400b802d0fa9 0x143ea40178066 0xec00b803d00df) (w 0x25743de40178066 0x5cc2f3801900ce 0xcc074801d002e 0xee14f816a8067))) (q (q (w 0xcc3ec81530085 0x7406d801702e6 0x19401487d6802f 0x41a00ec035002e) (w 0x28540f283b9019e 0xce17a88a10636 0xd43ad805b0f2d 0x1b5200ec01d0082)) (q (w 0x1b2434c830d0026 0x1941fc86fd08b6 0x1e8a009c017027e 0x14640c5401d803a) (w 0x27140d8801313aa 0x4f43078bcf01b2 0x285443080cf03ca 0xcc0c2831b13ce)))) (q (q (q (w 0x1eb417a8029187e 0x19409f801d0f16 0xd43e04013802e 0xb4405e401d8f3a) (w 0xbd43ce831b003a 0x740208090803b 0x4c3c6879d0f56 0x7609081128027)) (q (w 0xa607285f300ca 0x47c0314033802e 0xd44ab8112806b 0xcc009403d8242) (w 0x4945b680888067 0x36c09a82ff050e 0xcc3d840418242 0x17cc06d803c8067))) (q (q (w 0x1e7402487aa807b 0x1e4a009c0130066 0x1ef400b8065009e 0x1ac17f40138026) (w 0x394096828b001a 0x39c09085f301b6 0x5c01480128067 0x2c2009c7b10f7a)) (q (w 0xa60ad800d023e 0x1262f28449030d 0x60421b80c904f5 0x1ae00b8064809f) (w 0x2dfa03dc5d70025 0x1c3203fc121024a 0x6840468051059a 0x8441c984f9022e))))))) (q (q (q (q (q (q (w 0x133c2b7813f00da 0x131420f80770fae 0x452028c0170242 0x6c09080510346) (w 0xa200dc4c5083e 0x484092815716da 0xd455b80408053 0x1f6c3ca812101b6)) (q (w 0x6e009807b0036 0x13e40a584770e19 0x4fc27a81b1175e 0x1063038013098a) (w 0xbfc144401b8036 0x36c2f38029026a 0x1ec0af87d70f26 0x24cc00940518036))) (q (q (w 0x4e400d405180a2 0xa943cf401b80a2 0xa943d14051802e 0x1f5200dc0130036) (w 0x1e8c3eb80130006 0x106020801301f2 0x5d2036c0170f8d 0x18dc011407b824e)) (q (w 0x464093808902ea 0x5c0b2817301b6 0x113c3eb85d70f26 0x6e020801b0026) (w 0xbc4363804b09ed 0x5441c683af0fce 0x9843c788530846 0x4fc3b589330c0e)))) (q (q (q (w 0x592011c017098a 0x191422780230cee 0x6c02080130c42 0x13dc23b89628037) (w 0x1fdc0a880670682 0x4c262813f00a2 0x4c03c86070bea 0x1f52009c01b0082)) (q (w 0x4c3de401b8872 0x2f340e3834a8027 0x8e02380cd07ee 0x34c03480110189) (w 0x83402b831e8083 0x181c57e82f5142a 0x249c55a807e80a3 0x15e06d8035029a))) (q (q (w 0x2dda033c56f0101 0x3cc0cc4069810a 0x63428c80c3190a 0x2a34010807307e2) (w 0x1f9c1de8b7b00a2 0x279c3038319136a 0x4c07d82f500da 0x30407587b08043)) (q (w 0x51408440518026 0x2fc3c9876701ca 0x1ec422280510042 0x23d2010c0130182) (w 0x4c010857500e2 0x8600b87b100da 0x51426e8445005d 0x8402487d4805f))))) (q (q (q (q (w 0x17dc52040518f62 0x1d4050896f0112 0x51426e844716ce 0xf4415d84010bba) (w 0x111c05987d70c8a 0x13c022801309ba 0x1f34279879305ea 0x142c3d185e50002)) (q (w 0x137422380b30fae 0x1ec400980210faa 0x4c3d8802f00a2 0x1d9c05f80c08043) (w 0x652010c0130042 0x8406982f50312 0x1f4009402f80da 0x13e06e80d4808b))) (q (q (w 0x1b418d832105e2 0x84405d8519020e 0x146036856f0032 0xfd4123813b0b91) (w 0x1c63528bf70d82 0xc602382d10061 0x146403380ad00e1 0x19e010860700da)) (q (w 0x1cdc37a80230149 0xc403380470d8e 0xb400c8a3b0d06 0x15d430381510026) (w 0x8e017802100da 0x1d6a018c1330061 0xbc0188023008a 0x163c06340238042)))) (q (q (q (w 0x5c03d80628063 0x19e3f380f8808b 0x1c606880cd155d 0x1c4078804d0a51) (w 0x3e4303815118e6 0x68a026c06d0042 0xc43e6809d17ee 0x5443b3805105a2)) (q (w 0x6409080570d06 0x1b4011802f0f26 0xb43d1801b0c0e 0x8e01080130faa) (w 0x2da016c0130b5a 0x4c01687d701be 0x14601181390063 0x53c144803b0111))) (q (q (w 0x179c0b980db0002 0xec1768b788077 0xb43eb807d0ece 0x1e4c00c80230026) (w 0x3e2016c0510062 0x8401687a3005e 0x12f403482c8805f 0x1345de80670ea6)) (q (w 0x5cc06d8451030e 0xbc3c985e70032 0x1e8c07c80130046 0x3e422e8021005a) (w 0x4e010802d0f46 0x16403b802182d2 0x46c0ac40238026 0x8c3ea402d8132)))))) (q (q (q (q (q (w 0xbe01087d48047 0x1f62016c02d0dad 0x5bc54a40318026 0x13623b804b0d4a) (w 0x13427b80a718f1 0xd641088a691402 0x1360a0856f0a32 0x1a5c34a804b06c1)) (q (w 0x3c4008804d00aa 0x146409f8a690422 0x12e2b7834701a6 0x250c18e8359009d) (w 0x15bc28c82d10266 0x1e4c1a3804b0202 0x8c2b7800f007e 0x8e009802f00da))) (q (q (w 0x1a92017c3ef01ad 0xbcc09f82cf1402 0x8e01187d48097 0x12c01786db1111) (w 0x30c1ac812306b6 0x22d4261813f0172 0x1254016402f88fe 0x249200ac01502ee)) (q (w 0xa22016c00d025e 0x4d401485ed0602 0x48406d812b0f6e 0x17b400e40298026) (w 0xc55b80130fbe 0x48401a803d0052 0x32a001c02301b6 0x17b409080db060e)))) (q (q (q (w 0xa62f6802c803b 0xa40ab81290511 0xc42f6801d029a 0x147401a80030c42) (w 0x8c09080db0a86 0xcc0704003802e 0x120400787b7017e 0x150c001803f000a)) (q (w 0xe00b80130046 0xc0407b8095021d 0x55c1468289006e 0x36c01a814d0052) (w 0x3e00e85ed0242 0x8ba001c0030fa9 0xfdc5e68bdf038e 0x441ae8919028e))) (q (q (w 0x404069813f01e2 0x23da011c0050812 0x301413c85c70016 0xeac00880b51232) (w 0x34c011813301e2 0xc401080030f26 0x3c002400b8faa 0x5c009851d0fa6)) (q (w 0xc0407b8062800b 0x140988b570062 0x2c09080db0006 0x1f7405787ce800b) (w 0x2c06d8121000a 0x2132001c0130006 0x16054841d081a 0x25a005c5e10395))))) (q (q (q (q (w 0x2c018400f8092 0x2e3d1800302be 0x52007c003001e 0x1d4c25e814300c2) (w 0x2fc01788b50ece 0x1f1c3e680490f62 0x2c007847f0002 0x1e4c00b80030062)) (q (w 0xc45c787bc801f 0x3c008c15f0206 0xe2c551400f8006 0x77c45f854502f2) (w 0x13dc0e784bd03e2 0x10c08e811f00be 0x27c02481031042 0x10240188163003a))) (q (q (w 0x428e815f0016 0x3c2f3801901b6 0xa005c0170006 0x2212001c00b0022) (w 0x2e0eb808f0412 0x194069813f01c5 0x14a007c0170006 0x522008c0030462)) (q (w 0xc466823114aa 0x5a4007801a802b 0x4c2fa87bd0f26 0x860358002803b) (w 0x5dc012805d0019 0xe345a6814309e2 0x113c2118853092a 0x284c4bb8002801b)))) (q (q (q (w 0xd0c3a9800d0ece 0x60447183470022 0x409f87cd0ae2 0x843ea87c70f26) (w 0x5c001801d0062 0xb04005400d8f7a 0x89c61f83210576 0x5fc3a98143004a)) (q (w 0x4140238015124e 0x6c09f86ab00b6 0x9c401880651316 0xc2fa800d01b6) (w 0x2e3de80170026 0x563ea81630fad 0x53402283350009 0x1600185ed01b6))) (q (q (w 0x113c00283090075 0x5431087d502e6 0xc018800d0016 0xd6402086c0800b) (w 0x250c099822d0452 0x17d400d808b0ece 0x30401380130006 0x2e00280310f26)) (q (w 0x75c162847315a5 0x250c3a9822907d2 0x1d9c2718b79026e 0x30400d86ab0116) (w 0x5f4138844b0032 0x4c00280310016 0x1024002c7a30006 0x2c03780308017))))))))) (q (q (q (w 0xb0410881d68017 0xc35585a115ee 0x107c032400d8026 0xe43de80170006) (w 0x3200ac00b0062 0x25a006c0030ae2 0x1ef40028015001e 0x50c4658024801f)) (q (w 0x5ac14f8997042a 0x1c08e82890ea6 0x10c184800d0012 0x36c2f381730fb2) (w 0x1884000813f0f26 0xc0058015012e 0x1b43de80050026 0x2c00087cd001e))) (q (q (w 0xac0088750800f 0x114422f801f0ada 0x19c40c080bf0ec6 0x2c00087cb0f8a) (w 0xc0028017000e 0xac3a940098026 0x2fc00884510ece 0x15c40188671003e)) (q (w 0x24003800b0302 0x43e680050006 0x5b43c940018016 0x1c00584510062) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h32 h44 h56 h58 h59 h64 h76 h79 h100 h120 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1128,(R u121 Z2102 121),(R Z3102 u122 122)⟩,⟨Z336,Z1373,Z2342,Z3319⟩,⟨(R u79 Z660 79),Z1592,Z2470,Z3670⟩,⟨Z945,(R u37 Z1875 37),(R u100 Z2683 100),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),Z2181,Z3158⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R Z1446 u76 76) u96 96),Z2365,Z3425⟩,⟨(R u79 Z761 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2547,Z3753⟩,⟨Z982,(R u101 Z1934 101),(R (R Z2802 u117 117) u120 120),Z4117⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R u100 Z2251 100),(R Z3209 u122 122)⟩,⟨(R u12 (R u10 Z473 10) 12),(R u32 Z1504 32),Z2385,Z3521⟩,⟨(R u32 Z797 32),(R Z1763 u97 97),(R Z2593 u122 122),Z3866⟩,⟨Z1023,(R Z1983 u167 167),(R u57 Z2925 57),Z4139⟩⟩,⟨⟨(R u100 Z186 100),(R u10 Z1305 10),(R u101 Z2304 101),Z3258⟩,⟨(R u79 Z555 79),Z1545,(R u79 Z2417 79),Z3610⟩,⟨Z921,(R u100 Z1845 100),Z2641,Z3952⟩,⟨Z1076,Z2046,(R u121 Z3026 121),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),Z2117,(R u57 Z3111 57)⟩,⟨Z372,Z1389,Z2346,Z3325⟩,⟨Z700,(R u79 Z1598 79),Z2481,Z3692⟩,⟨(R Z957 u17 17),(R u101 Z1891 101),(R u100 Z2693 100),Z4054⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1187 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u65 Z443 65),(R u21 Z1458 21),Z2369,Z3449⟩,⟨(R u79 Z773 79),(R (R Z1734 u33 33) u36 36),(R (R Z2562 u58 58) u178 178),Z3757⟩,⟨(R Z988 u81 81),(R u101 Z1939 101),Z2824,Z4123⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R u100 Z2257 100),Z3226⟩,⟨Z512,(R u32 Z1512 32),Z2394,Z3545⟩,⟨Z818,(R (R Z1787 u33 33) u36 36),Z2606,Z3902⟩,⟨Z1038,(R u101 Z1988 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4146⟩⟩,⟨⟨Z286,(R (R Z1337 u74 74) u122 122),(R u101 Z2316 101),Z3262⟩,⟨(R Z562 u76 76),(R Z1550 u96 96),(R u79 Z2424 79),Z3635⟩,⟨Z925,(R u100 Z1850 100),Z2645,Z3958⟩,⟨(R u21 Z1081 21),(R u100 Z2055 100),(R u121 Z3036 121),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1144 21),Z2144,(R Z3129 u53 53)⟩,⟨Z400,Z1393,Z2351,Z3351⟩,⟨(R Z718 u74 74),(R u32 Z1609 32),Z2485,Z3703⟩,⟨Z968,(R u37 Z1906 37),Z2771,Z4058⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1199 32),Z2200,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),Z2373,Z3496⟩,⟨Z777,(R u100 Z1751 100),Z2571,Z3816⟩,⟨Z995,(R u37 Z1959 37),Z2850,(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1268 121),(R u100 Z2266 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z521 12),(R u32 Z1516 32),(R Z2408 u15 15),Z3557⟩,⟨Z896,(R u100 Z1798 100),(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),(R u121 Z2938 121),Z4152⟩⟩,⟨⟨(R Z295 u69 69),Z1341,Z2325,Z3296⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1557 32),(R u79 Z2428 79),Z3645⟩,⟨Z929,(R u100 Z1859 100),Z2651,Z4023⟩,⟨(R u85 Z1104 85),(R u57 Z2070 57),(R u121 Z3040 121),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1159 85),(R (R Z2167 u74 74) u122 122),(R u121 Z3143 121)⟩,⟨Z405,Z1435,Z2358,Z3390⟩,⟨(R Z723 u74 74),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3746⟩,⟨Z972,(R u37 Z1911 37),Z2797,Z4064⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1230 u96 96) u120 120),Z2220,Z3204⟩,⟨(R u12 (R u10 Z463 10) 12),Z1496,Z2379,Z3505⟩,⟨(R u32 Z793 32),Z1755,(R Z2588 u122 122),Z3823⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),(R (R Z2855 u117 117) u120 120),Z4133⟩⟩,⟨⟨(R u100 Z174 100),(R u121 Z1280 121),(R u37 Z2284 37),Z3242⟩,⟨(R Z538 u15 15),Z1533,Z2413,Z3601⟩,⟨(R Z904 u17 17),Z1808,Z2630,Z3944⟩,⟨(R u85 Z1060 85),Z2026,(R u121 Z2942 121),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2333,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u79 Z647 79),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨(R Z934 u81 81),(R u100 Z1868 100),(R u100 Z2676 100),Z4032⟩,⟨(R u85 Z1108 85),(R Z2086 u33 33),Z3097,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),(R u121 Z2106 121),(R Z3104 u122 122)⟩,⟨(R u79 Z343 79),Z1375,Z2343,Z3321⟩,⟨(R Z669 u69 69),(R u79 Z1595 79),Z2471,Z3689⟩,⟨Z946,(R u37 Z1879 37),(R u100 Z2687 100),Z4047⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1171 85),Z2185,Z3166⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2366,Z3427⟩,⟨(R u79 Z763 79),Z1712,Z2548,Z3754⟩,⟨(R Z983 u81 81),(R u101 Z1936 101),(R (R Z2803 u117 117) u120 120),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),Z2252,(R Z3210 u122 122)⟩,⟨(R u12 (R u10 Z474 10) 12),Z1507,Z2387,Z3522⟩,⟨(R u79 Z805 79),Z1765,Z2594,Z3868⟩,⟨Z1029,(R u101 Z1985 101),(R u57 Z2926 57),Z4140⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3259⟩,⟨(R u79 Z556 79),Z1546,(R u79 Z2418 79),Z3613⟩,⟨Z922,(R u100 Z1846 100),Z2642,Z3953⟩,⟨(R u21 Z1077 21),(R u100 Z2048 100),(R u121 Z3027 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1141 21),(R u10 Z2126 10),(R u57 Z3112 57)⟩,⟨(R Z375 u136 136),Z1390,Z2347,Z3326⟩,⟨Z701,(R u79 Z1599 79),Z2482,Z3694⟩,⟨(R Z959 u17 17),(R u101 Z1895 101),(R Z2695 u120 120),Z4055⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1190 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u21 Z1462 21),Z2370,Z3488⟩,⟨(R u79 Z774 79),(R (R Z1735 u33 33) u36 36),(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨Z989,(R u101 Z1941 101),(R (R Z2829 u53 53) u56 56),Z4124⟩⟩,⟨⟨(R u12 Z146 12),(R u57 Z1251 57),(R u100 Z2260 100),Z3227⟩,⟨(R u12 Z515 12),(R u32 Z1513 32),Z2399,Z3546⟩,⟨(R (R Z829 u76 76) u96 96),(R (R Z1788 u33 33) u36 36),Z2607,Z3907⟩,⟨Z1039,(R u101 Z1996 101),(R u121 Z2935 121),Z4147⟩⟩,⟨⟨Z287,(R (R Z1338 u74 74) u122 122),(R u101 Z2317 101),Z3263⟩,⟨(R u12 (R u10 Z566 10) 12),(R Z1552 u96 96),Z2425,Z3637⟩,⟨Z926,(R u100 Z1853 100),Z2646,Z3959⟩,⟨(R u21 Z1083 21),(R Z2061 u120 120),(R u121 Z3037 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z1154 u151 151),Z2148,(R u121 Z3132 121)⟩,⟨Z401,Z1422,Z2353,Z3352⟩,⟨(R Z719 u74 74),(R u32 Z1614 32),Z2486,Z3706⟩,⟨Z969,(R u37 Z1907 37),(R (R Z2776 u53 53) u56 56),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1205 u56 56),Z2217,Z3198⟩,⟨(R Z455 u74 74),(R u85 Z1487 85),Z2374,Z3500⟩,⟨(R u32 (R u12 Z789 12) 32),(R u100 Z1752 100),Z2579,Z3817⟩,⟨Z1001,(R u37 Z1960 37),Z2851,Z4130⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1271 121),Z2276,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z522 12),Z1518,Z2409,Z3560⟩,⟨Z898,(R u100 Z1799 100),(R (R Z2616 u59 59) u179 179),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u21 Z1046 21),Z2009,(R u121 Z2939 121),Z4153⟩⟩,⟨⟨(R Z296 u69 69),Z1358,Z2329,Z3302⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1558 32),Z2435,Z3649⟩,⟨(R Z930 u81 81),(R u100 Z1865 100),Z2656,Z4024⟩,⟨(R u85 Z1105 85),(R u57 Z2074 57),(R u121 Z3041 121),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R (R Z2168 u74 74) u122 122),(R u121 Z3144 121)⟩,⟨Z406,(R (R Z1441 u76 76) u96 96),Z2359,Z3412⟩,⟨(R u79 Z751 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3747⟩,⟨Z979,(R u37 Z1913 37),Z2798,Z4114⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1232 u96 96) u120 120),Z2221,(R Z3205 u122 122)⟩,⟨(R u12 (R u10 Z470 10) 12),Z1500,Z2381,Z3506⟩,⟨(R u32 (R u12 Z794 12) 32),Z1756,(R Z2589 u122 122),Z3824⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1971 37),(R (R Z2856 u117 117) u120 120),Z4134⟩⟩,⟨⟨(R u100 Z177 100),(R Z1282 u81 81),(R u37 Z2287 37),Z3245⟩,⟨(R u79 Z550 79),Z1536,Z2414,Z3602⟩,⟨(R Z906 u17 17),Z1810,Z2632,Z3945⟩,⟨(R u85 Z1062 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2943 121),Z4165⟩⟩,⟨⟨Z333,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2335,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u79 Z648 79),Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z936,(R u100 Z1869 100),Z2677,Z4034⟩,⟨(R u85 Z1109 85),(R u121 Z2093 121),(R Z3099 u122 122),(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R u121 Z2109 121),Z3105⟩,⟨(R u79 Z346 79),Z1384,Z2344,Z3322⟩,⟨Z671,(R u79 Z1596 79),Z2475,Z3690⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2688,Z4048⟩⟩,⟨⟨(R Z87 u74 74),Z1180,Z2188,Z3167⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),Z2367,Z3428⟩,⟨(R u79 Z765 79),Z1729,Z2553,Z3755⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),Z2806,Z4121⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R u100 Z2254 100),Z3211⟩,⟨(R u12 (R u10 Z475 10) 12),Z1510,Z2388,Z3524⟩,⟨(R u79 Z807 79),Z1782,Z2600,Z3871⟩,⟨Z1036,(R u101 Z1986 101),(R u57 Z2927 57),Z4141⟩⟩,⟨⟨Z247,Z1325,(R u101 Z2311 101),Z3260⟩,⟨(R u79 Z557 79),(R Z1547 u96 96),Z2420,Z3632⟩,⟨Z923,(R u100 Z1848 100),Z2643,Z3954⟩,⟨(R u21 Z1078 21),(R u100 Z2050 100),(R u121 Z3028 121),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),(R u10 Z2135 10),(R u57 Z3117 57)⟩,⟨Z383,Z1391,Z2348,Z3327⟩,⟨Z706,(R Z1601 u96 96),Z2483,Z3696⟩,⟨(R Z962 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2753,Z4056⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1193 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),Z2371,Z3491⟩,⟨(R u79 Z775 79),(R u100 Z1749 100),(R (R Z2565 u58 58) u178 178),Z3811⟩,⟨Z990,Z1957,(R (R Z2830 u53 53) u56 56),Z4125⟩⟩,⟨⟨(R u12 Z149 12),(R Z1256 u17 17),Z2261,Z3231⟩,⟨(R u12 Z516 12),(R u32 Z1514 32),(R Z2404 u15 15),Z3550⟩,⟨Z883,(R u100 Z1796 100),Z2610,Z3908⟩,⟨Z1040,(R u101 Z1997 101),(R u121 Z2936 121),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨Z288,(R (R Z1339 u74 74) u122 122),(R u101 Z2320 101),Z3291⟩,⟨(R u12 (R u10 Z567 10) 12),Z1553,(R u79 Z2426 79),Z3639⟩,⟨Z927,(R u100 Z1854 100),Z2647,Z3960⟩,⟨(R u21 Z1085 21),Z2064,(R u121 Z3038 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1156 85),(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨Z403,Z1424,Z2354,Z3353⟩,⟨(R Z720 u74 74),(R u32 Z1620 32),Z2487,Z3742⟩,⟨Z970,(R u37 Z1908 37),(R (R Z2777 u53 53) u56 56),Z4062⟩⟩,⟨⟨(R u65 Z115 65),Z1214,Z2218,Z3199⟩,⟨(R u12 (R u10 Z460 10) 12),(R u85 Z1490 85),Z2375,Z3501⟩,⟨(R u12 Z790 12),(R u100 Z1753 100),Z2580,Z3820⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1961 37),Z2852,Z4131⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1274 121),(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1525,Z2411,Z3561⟩,⟨Z899,(R u100 Z1800 100),(R (R Z2618 u59 59) u179 179),Z3915⟩,⟨(R u21 Z1050 21),Z2011,(R u121 Z2940 121),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,(R (R Z3312 u96 96) u120 120)⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1560 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z932 u81 81),(R u100 Z1866 100),Z2662,Z4025⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),Z3052,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R (R Z2169 u74 74) u122 122),(R u121 Z3150 121)⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R Z1443 u76 76) u96 96),Z2361,Z3413⟩,⟨(R u79 Z756 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3750⟩,⟨Z980,(R u101 Z1932 101),Z2799,Z4115⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1233 u96 96) u120 120),Z2222,(R Z3206 u122 122)⟩,⟨(R u12 (R u10 Z471 10) 12),(R u32 Z1501 32),Z2382,Z3517⟩,⟨(R u12 Z795 12),Z1757,(R Z2591 u122 122),Z3825⟩,⟨Z1017,(R u37 Z1972 37),(R u57 Z2923 57),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R u100 Z180 100),Z1288,(R u37 Z2290 37),Z3246⟩,⟨(R u79 Z551 79),Z1543,(R u79 Z2415 79),Z3603⟩,⟨(R Z908 u17 17),Z1811,Z2636,Z3950⟩,⟨(R u85 Z1066 85),(R u100 Z2042 100),(R u121 Z2944 121),Z4166⟩⟩,⟨⟨(R u79 Z334 79),Z1369,Z2340,Z3317⟩,⟨Z651,(R Z1579 u15 15),Z2464,Z3666⟩,⟨Z941,(R u100 Z1870 100),(R u100 Z2681 100),Z4041⟩,⟨(R u85 Z1111 85),(R u121 Z2096 121),(R Z3100 u122 122),(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R Z2112 u97 97),(R u57 Z3106 57)⟩,⟨(R Z349 u69 69),Z1388,Z2345,Z3323⟩,⟨(R u10 Z690 10),Z1597,Z2477,Z3691⟩,⟨Z956,(R u101 Z1889 101),(R u100 Z2689 100),Z4049⟩⟩,⟨⟨Z88,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3168⟩,⟨(R u1 Z421 1),(R u21 Z1456 21),Z2368,Z3445⟩,⟨(R u79 Z772 79),Z1732,Z2560,Z3756⟩,⟨(R Z986 u81 81),(R u101 Z1938 101),Z2823,Z4122⟩⟩,⟨⟨Z139,(R u57 Z1245 57),Z2255,Z3225⟩,⟨(R u10 Z484 10),(R u32 Z1511 32),Z2390,Z3525⟩,⟨(R u79 Z812 79),Z1785,Z2604,Z3896⟩,⟨Z1037,(R u101 Z1987 101),(R u57 Z2928 57),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨Z284,(R Z1336 u122 122),(R u101 Z2313 101),Z3261⟩,⟨Z558,(R Z1549 u96 96),(R u79 Z2421 79),Z3633⟩,⟨Z924,(R u100 Z1849 100),Z2644,(R (R Z3957 u56 56) u120 120)⟩,⟨(R u21 Z1080 21),Z2052,(R u121 Z3029 121),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z394,Z1392,Z2349,Z3328⟩,⟨Z707,(R u32 Z1608 32),Z2484,Z3697⟩,⟨Z967,Z1905,Z2770,Z4057⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1196 32),Z2197,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),Z2372,Z3495⟩,⟨(R u79 Z776 79),(R u100 Z1750 100),(R (R Z2567 u58 58) u178 178),Z3813⟩,⟨Z992,Z1958,Z2849,Z4126⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1265 121),(R u100 Z2263 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z520 12),(R u32 Z1515 32),(R Z2406 u15 15),Z3555⟩,⟨Z894,(R u100 Z1797 100),Z2613,Z3909⟩,⟨Z1041,(R u101 Z1998 101),(R u121 Z2937 121),Z4151⟩⟩,⟨⟨Z291,(R (R Z1340 u74 74) u122 122),(R u101 Z2322 101),Z3293⟩,⟨(R u12 (R u10 Z576 10) 12),(R u32 Z1554 32),(R u79 Z2427 79),Z3641⟩,⟨Z928,(R u100 Z1857 100),Z2649,Z4018⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),(R u121 Z3039 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1157 85),(R (R Z2166 u74 74) u122 122),(R u121 Z3138 121)⟩,⟨Z404,Z1429,Z2356,Z3359⟩,⟨(R Z722 u74 74),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2488,Z3745⟩,⟨Z971,(R u37 Z1910 37),Z2796,Z4063⟩⟩,⟨⟨(R u65 Z116 65),Z1220,Z2219,Z3200⟩,⟨(R u12 (R u10 Z462 10) 12),(R u85 Z1493 85),Z2378,Z3503⟩,⟨(R u32 Z791 32),(R u100 Z1754 100),Z2586,Z3821⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1969 37),(R (R Z2853 u117 117) u120 120),Z4132⟩⟩,⟨⟨Z173,(R u121 Z1277 121),(R u37 Z2281 37),Z3239⟩,⟨Z532,Z1532,(R u79 Z2412 79),Z3598⟩,⟨Z901,(R u100 Z1801 100),(R (R Z2619 u59 59) u179 179),Z3943⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2020,(R u121 Z2941 121),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u79 Z645 79),(R u32 Z1562 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R Z933 u81 81),(R u100 Z1867 100),Z2675,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),Z3096,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1168 85),Z2170,(R Z3155 u117 117)⟩,⟨(R u10 (R u1 Z414 1) 10),(R (R Z1445 u76 76) u96 96),Z2362,Z3417⟩,⟨(R u79 Z757 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2541,Z3752⟩,⟨Z981,(R u101 Z1933 101),(R (R Z2800 u117 117) u120 120),Z4116⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1234 u96 96) u120 120),Z2250,(R Z3207 u122 122)⟩,⟨(R u12 (R u10 Z472 10) 12),(R u32 Z1503 32),Z2383,Z3519⟩,⟨(R u32 (R u12 Z796 12) 32),Z1758,(R Z2592 u122 122),Z3854⟩,⟨Z1020,(R u37 Z1974 37),(R u57 Z2924 57),Z4138⟩⟩,⟨⟨(R u100 Z183 100),(R u10 Z1296 10),(R Z2299 u173 173),Z3257⟩,⟨Z554,Z1544,Z2416,Z3608⟩,⟨Z920,(R Z1817 u97 97),Z2639,Z3951⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2044 100),(R (R u121 Z2945 121) u122 122),Z4167⟩⟩,⟨⟨(R u79 Z335 79),Z1372,Z2341,Z3318⟩,⟨(R u79 Z657 79),(R u79 Z1591 79),Z2469,Z3668⟩,⟨Z944,(R u37 Z1873 37),Z2682,Z4043⟩,⟨(R u85 Z1112 85),(R u121 Z2100 121),(R Z3101 u122 122),(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
