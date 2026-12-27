import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2716915 : Store4 := (node (node (node (node (node (lf 57349) (lf 12483674284) (lf 6107603027) (lf 69826438225983)) (node (lf 1216014783430647814) (lf 3959873587) (lf 139103322218709) (lf 3244321)) (node (lf 10268893331) (lf 16980091053) (lf 129757943210148) (lf 3277151)) (node (lf 53330676293649) (lf 745549) (lf 132507192058031) (lf 131953610063926))) (node (node (lf 4630814725) (lf 15906349229) (lf 1761367) (lf 141304224751857)) (node (lf 7674638256168252850312) (lf 1499191) (lf 12913153249393756520526) (lf 3260715)) (node (lf 1253401) (lf 106115691372719) (lf 1071984270166769830) (lf 3342703)) (node (lf 15100813465) (lf 3984911095072614285324) (lf 8892402629997261095088) (lf 1835104))) (node (node (lf 2617434119) (lf 16040468655) (lf 136904298930329) (lf 3187075)) (node (lf 46730922074117) (lf 8254906427) (lf 53332690051105) (lf 3326271)) (node (lf 155037179535378) (lf 35738221944865) (lf 62129722662957) (lf 136349106503696)) (node (lf 15369281669) (lf 5302181903) (lf 2089143) (lf 125358687682646))) (node (node (lf 1188963496369373188) (lf 16174686383) (lf 53332555767885) (lf 3326223)) (node (lf 117110136316053) (lf 11658900734477227950124) (lf 1876069) (lf 3178833)) (node (lf 990895282450497676) (lf 1459212463857246212) (lf 139104127590573) (lf 100067638165556)) (node (lf 1035927981531652230) (lf 53331750395921) (lf 68727731888189) (lf 131956831289446)))) (node (node (node (lf 1106053) (lf 7315267629) (lf 12470404365078758055954) (lf 69826371108926)) (node (lf 13892722831) (lf 1482805) (lf 16980386013) (lf 3260709)) (node (lf 12282175639) (lf 69823350956091) (lf 1892455) (lf 3228003)) (node (lf 1319065) (lf 1794253) (lf 131407143362735) (lf 1572928))) (node (node (lf 13221568645) (lf 3288719399) (lf 51682885648454) (lf 141304224686273)) (node (lf 3422724115) (lf 34088551858214) (lf 15101321435) (lf 3211569)) (node (lf 13745371906056) (lf 140200686117039) (lf 66528037642343) (lf 3277179)) (node (lf 123708011454617) (lf 14832738501) (lf 1007699) (lf 2031736))) (node (node (lf 10134560903) (lf 16040452239) (lf 6376104027) (lf 3260675)) (node (lf 10182981044251920580612) (lf 12819325083) (lf 53332622934048) (lf 3293509)) (node (lf 1794203) (lf 35738154827808) (lf 68726792429645) (lf 100065759117336)) (node (lf 1368103) (lf 4058707078566841466894) (lf 2039929) (lf 139652339056726))) (node (node (lf 84122371432581) (lf 12953460909) (lf 12839366271999406669900) (lf 3293461)) (node (lf 117110136283269) (lf 12685107381) (lf 55531981545509) (lf 3342673)) (node (lf 12819112091) (lf 125358017388676) (lf 1957999) (lf 125356405981236)) (node (lf 96768164659336) (lf 12396716465226540220432) (lf 68727664771132) (lf 136355548954736)))) (node (node (node (lf 1409359877) (lf 4094009357) (lf 50583239802900) (lf 141304359002337)) (node (lf 927837190414786694) (lf 32988906012692) (lf 1826911) (lf 3211559)) (node (lf 118209782161559) (lf 69823216705591) (lf 61029808365639) (lf 3244397)) (node (lf 10805780625) (lf 5436448837) (lf 62129722499121) (lf 125357211287616))) (node (node (lf 13221666949) (lf 3154436111) (lf 999917878962077846) (lf 141303956119745)) (node (lf 10134659219) (lf 12819292327) (lf 15101321423) (lf 3309875)) (node (lf 119307817394313) (lf 12819292335) (lf 16175145191) (lf 100065222246416)) (node (lf 55528894275589) (lf 14832738445) (lf 679987) (lf 123159530176596))) (node (node (lf 11208351879) (lf 62126769446959) (lf 8255168603) (lf 3350935)) (node (lf 12147925139) (lf 68723839311931) (lf 9445746397716005191888) (lf 3293511)) (node (lf 12684845205) (lf 1153027620231151776) (lf 13429734148748914294828) (lf 117657945423896)) (node (lf 1324114368627269638) (lf 14027448463) (lf 8389615675) (lf 136354475212896))) (node (node (lf 1155085) (lf 132504104607917) (lf 12839492374438441812044) (lf 3277079)) (node (lf 30238247673863) (lf 12953559221) (lf 486445941139456068) (lf 3342675)) (node (lf 999887088542466190) (lf 56630687883271) (lf 69826572574799) (lf 139650057355316)) (node (lf 127555161342088) (lf 132505178595473) (lf 140754468831420) (lf 139654889193596)))) (node (node (node (lf 2483134469) (lf 15906250925) (lf 120960776315028) (lf 141304358969537)) (node (lf 2951695233922430500872) (lf 12617949332) (lf 69825498701911) (lf 3326247)) (node (lf 12282159239) (lf 11732696719070832541742) (lf 495453140528414790) (lf 3244399)) (node (lf 15100813457) (lf 7315497029) (lf 508966138500743216) (lf 138551351017536))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 123709622509721) (lf 9482770506747171569856)) (node (lf 29138736029715) (lf 4094124059) (lf 17114587343) (lf 3211583)) (node (lf 972861642219094152) (lf 1581121) (lf 16712081641) (lf 123154966773776)) (node (lf 12148121765) (lf 6376005711) (lf 2040023) (lf 136353669906516))) (node (node (lf 7305658333200028598407) (lf 11215908654132681342992) (lf 1810525) (lf 3326217)) (node (lf 12147957909) (lf 68723839311917) (lf 9445746397715736690848) (lf 3244363)) (node (lf 14832607381) (lf 1613893) (lf 132507057823917) (lf 131951596797976)) (node (lf 12282290311) (lf 1712209) (lf 13946306041455445753914) (lf 131956697071716))) (node (node (lf 11611021453) (lf 132504104607889) (lf 139103053766869) (lf 3244315)) (node (lf 47832446984199) (lf 16980123837) (lf 486445941139210276) (lf 3293533)) (node (lf 1318945) (lf 117661570228358) (lf 69826438094895) (lf 117659958689846)) (node (lf 483375) (lf 132506252353681) (lf 2089087) (lf 483375))))) (node (node (node (node (lf 155653) (lf 1417261) (lf 5704933395) (lf 69827176546398)) (node (lf 9731956871) (lf 3691405331) (lf 15101305045) (lf 3178789)) (node (lf 100615582834835) (lf 9298023808194401697964) (lf 127558718357668) (lf 3293535)) (node (lf 1297071879269580816) (lf 745551) (lf 140203907735759) (lf 136351656640566))) (node (node (lf 9463472261) (lf 15906218125) (lf 52232641470535) (lf 141304224751841)) (node (lf 7674638256168252833928) (lf 34638307680295) (lf 12913288357932669026382) (lf 3309867)) (node (lf 18143619768341) (lf 12953575607) (lf 1908841) (lf 3252619)) (node (lf 12953329809) (lf 14027432133) (lf 9445818464106941382832) (lf 1867876))) (node (node (lf 4764917767) (lf 12819226791) (lf 1117015867454570708) (lf 3195139)) (node (lf 46732801155093) (lf 4501284810151336230938) (lf 53332689952801) (lf 3350935)) (node (lf 155037179789339) (lf 35738289143856) (lf 68727060930637) (lf 138548129792016)) (node (lf 99517413499013) (lf 7449862223) (lf 1892567) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 68725987057749) (lf 3178773)) (node (lf 12147925125) (lf 106115557187765) (lf 57731139264581) (lf 3211601)) (node (lf 990895282853150860) (lf 1459221259950268420) (lf 1080994217999302828) (lf 105565196386356)) (node (lf 11879637129) (lf 62128917192721) (lf 68726792364093) (lf 136354877866086)))) (node (node (node (lf 1204357) (lf 4094009381) (lf 1744981) (lf 1153061708313116862)) (node (lf 113811198713999) (lf 29140480991253) (lf 139103053717709) (lf 3309861)) (node (lf 14429659287) (lf 35738356211759) (lf 61029942616135) (lf 3309923)) (node (lf 1319057) (lf 1794255) (lf 140203773255855) (lf 116561118134336))) (node (node (lf 11074117765) (lf 4228259887) (lf 51682885648406) (lf 141304224555201)) (node (lf 1812127763) (lf 34088551858198) (lf 123710025162959) (lf 3309873)) (node (lf 17593863946248) (lf 17114341567) (lf 66528037642341) (lf 3309947)) (node (lf 1351717) (lf 15906480325) (lf 1007667) (lf 2064508))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 6241869907) (lf 3293443)) (node (lf 10268876947) (lf 104466222637210) (lf 53332622835744) (lf 3342661)) (node (lf 12550627475) (lf 141300197744817) (lf 68726792429613) (lf 105563317338136)) (node (lf 56628540203047) (lf 14027448519) (lf 140754200363224) (lf 125359358771296))) (node (node (lf 9731907717) (lf 11879686289) (lf 12839492374438441861204) (lf 3326229)) (node (lf 1237015) (lf 139100906021045) (lf 59930430971973) (lf 3162451)) (node (lf 14966595739) (lf 1630279) (lf 69826572574823) (lf 126455917625396)) (node (lf 127555161342116) (lf 12396716473473078771728) (lf 68726725247036) (lf 138554572243056)))) (node (node (node (lf 2483101701) (lf 7315365933) (lf 46734747664404) (lf 141304359002305)) (node (lf 44533509398537) (lf 29140413874196) (lf 53332690034775) (lf 3227943)) (node (lf 12282159251) (lf 69823216672815) (lf 61029808365607) (lf 3309933)) (node (lf 12953329817) (lf 6241787981) (lf 508967238281003088) (lf 126456722931776))) (node (node (lf 13221798021) (lf 7449468967) (lf 123709622509781) (lf 141303419248833)) (node (lf 10403094675) (lf 104465886920854) (lf 17114603743) (lf 3178813)) (node (lf 720660063086346376) (lf 17114325175) (lf 16712016103) (lf 1179664)) (node (lf 1315079681447600132) (lf 15906480269) (lf 67076786634802) (lf 125358553464916))) (node (node (lf 13355835527) (lf 35737416605713) (lf 4501428942933745877018) (lf 3178761)) (node (lf 14295408787) (lf 68723570860085) (lf 8302034753247350751392) (lf 3342663)) (node (lf 12684845197) (lf 9445602264933595480224) (lf 13429788193594314162220) (lf 123155503644696)) (node (lf 12282355879) (lf 13893165199) (lf 8523833435) (lf 138553498501216))) (node (node (lf 1207006482650996740) (lf 12953460881) (lf 123709890978005) (lf 3293463)) (node (lf 47830433718279) (lf 139101174472885) (lf 486445941139456036) (lf 3178845)) (node (lf 999903581619568790) (lf 1468220762757849094) (lf 69826572574767) (lf 105565330604086)) (node (lf 127555161325704) (lf 132506252353741) (lf 140754468700348) (lf 127555161325704)))) (node (node (node (lf 4630618117) (lf 12684992677) (lf 118761551593620) (lf 141304358904033)) (node (lf 6493974569610265067656) (lf 12148048020) (lf 69825498701903) (lf 3162411)) (node (lf 14429642887) (lf 106115691405495) (lf 495453140528414758) (lf 3260783)) (node (lf 15101075617) (lf 5167947789) (lf 132507192107217) (lf 139650862661696))) (node (node (lf 2617319431) (lf 11879702695) (lf 136904298930389) (lf 9482770506746634698944)) (node (lf 46730922074131) (lf 8254890043) (lf 9371954918371161194702) (lf 3244351)) (node (lf 972865490711134344) (lf 35738356260913) (lf 1941613) (lf 125353990062096)) (node (lf 15369347237) (lf 7449747535) (lf 2039991) (lf 138552693194836))) (node (node (lf 1122313) (lf 11216124826914795126800) (lf 53332555817045) (lf 3178765)) (node (lf 14295441557) (lf 68723570810925) (lf 9445746396616225063072) (lf 3260747)) (node (lf 846764701211852940) (lf 55531042086981) (lf 139104396091597) (lf 136349643374616)) (node (lf 15503646887) (lf 62128917192783) (lf 2072701) (lf 136354743648356))) (node (node (lf 13758505101) (lf 3691421747) (lf 14832853205) (lf 3293467)) (node (lf 10256632912558071889926) (lf 12685058221) (lf 130307766132933) (lf 3342685)) (node (lf 35736342700049) (lf 126457663250566) (lf 13503521126143398363182) (lf 123157516910646)) (node (lf 163831125229612) (lf 1080987069898670284) (lf 69827243663455) (lf 163831125229612))))) (node (node (node (node (lf 155655) (lf 3288703013) (lf 6107619411) (lf 69827176546366)) (node (lf 113809185431687) (lf 3959840787) (lf 139103322218701) (lf 3195173)) (node (lf 118207768879251) (lf 1564735) (lf 129757741613220) (lf 3318163)) (node (lf 1297089471455625232) (lf 181425459019852) (lf 140203907735727) (lf 138550679928886))) (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 47834326425623) (lf 141304224751809)) (node (lf 1204243) (lf 34638307680279) (lf 123710025195735) (lf 3326251)) (node (lf 13745439023113) (lf 140200686117047) (lf 62129454243941) (lf 3187075)) (node (lf 15100813457) (lf 14832771277) (lf 9445818463007429755056) (lf 1884262))) (node (node (lf 4765048839) (lf 11745419407) (lf 1117012018962530456) (lf 3227907)) (node (lf 46732801122309) (lf 12819341499) (lf 53332555735073) (lf 3178821)) (node (lf 1269907) (lf 35738289143840) (lf 68727060930605) (lf 139647641436176)) (node (lf 125906229502117) (lf 6375989263) (lf 1892535) (lf 136353804124246))) (node (node (lf 9731907719) (lf 132504104607919) (lf 68725987057741) (lf 3227925)) (node (lf 14295408773) (lf 12953559227) (lf 59930162520133) (lf 3260753)) (node (lf 10805797015) (lf 125908377182341) (lf 1135039063399170220) (lf 1474612)) (node (lf 11879620745) (lf 12396716473473078771788) (lf 68727664902236) (lf 138553901154406)))) (node (node (node (lf 9798992004) (lf 3020201997) (lf 51132995510293) (lf 141304359002361)) (node (lf 13892706439) (lf 33538661720085) (lf 16980353237) (lf 3326245)) (node (lf 100615582834823) (lf 69823350956087) (lf 61029942616103) (lf 3342691)) (node (lf 1581217) (lf 14631420108) (lf 1974385) (lf 117660629778496))) (node (node (lf 13221601413) (lf 7449485359) (lf 47834259308566) (lf 141303956250849)) (node (lf 3422740499) (lf 30239925518358) (lf 15101321431) (lf 3162419)) (node (lf 17593863929864) (lf 12819325111) (lf 132506789404901) (lf 3342715)) (node (lf 29140078338053) (lf 13758931085) (lf 811091) (lf 2080894))) (node (node (lf 13355786375) (lf 1450033) (lf 8255152219) (lf 3318163)) (node (lf 99516071190675) (lf 1548349) (lf 53332488618016) (lf 3211591)) (node (lf 14698373275) (lf 869299194305052832) (lf 13429788193594314358860) (lf 1245208)) (node (lf 56628540137479) (lf 14966989007) (lf 8523849851) (lf 126458870415456))) (node (node (lf 10268778629) (lf 16174686381) (lf 12839492374438441861196) (lf 3211543)) (node (lf 30238247673875) (lf 16980091067) (lf 57731139018789) (lf 3227987)) (node (lf 10403111055) (lf 56630687948871) (lf 62129856897103) (lf 131953475846196)) (node (lf 1044931881714614408) (lf 132506252353743) (lf 141304224653501) (lf 139654083887216)))) (node (node (node (lf 4630585349) (lf 3984766962290204639244) (lf 50583239688212) (lf 141304358969585)) (node (lf 1771031555610981269512) (lf 32988905898004) (lf 69825498701915) (lf 3260711)) (node (lf 14429642899) (lf 11732417495893935570990) (lf 56631493189671) (lf 3342701)) (node (lf 15100813465) (lf 7315529805) (lf 508967238281003056) (lf 131954281152576))) (node (node (lf 7231862348606289805445) (lf 4228243471) (lf 119311441764505) (lf 9482770506747171700960)) (node (lf 84672462880915) (lf 4228358203) (lf 14967070935) (lf 3277117)) (node (lf 7969714099905612644488) (lf 17114325167) (lf 16175145189) (lf 116557896908816)) (node (lf 1315106069726666756) (lf 1695823) (lf 2089209) (lf 126458065109076))) (node (node (lf 13355901063) (lf 62126769446957) (lf 14967070875) (lf 3211529)) (node (lf 117110136283283) (lf 35738221977645) (lf 9445746397716005191840) (lf 3162443)) (node (lf 12684894357) (lf 1153027620231053472) (lf 13429788191944442740780) (lf 125354526933016)) (node (lf 11745419399) (lf 14966972559) (lf 8523833403) (lf 139653010145376))) (node (node (lf 1207006484530044932) (lf 16174817457) (lf 139103322218715) (lf 3326231)) (node (lf 47832447000599) (lf 12953559213) (lf 468429893160960036) (lf 3244381)) (node (lf 999903581619568782) (lf 1468229558850871302) (lf 69826438291535) (lf 1490998)) (node (lf 385069) (lf 123709085556881) (lf 139104060407996) (lf 385069)))) (node (node (node (lf 2483200005) (lf 15906218149) (lf 120960574849172) (lf 141304358904001)) (node (lf 7674566190327676371080) (lf 103366241058964) (lf 69825364451415) (lf 3195179)) (node (lf 14429905047) (lf 12953575611) (lf 468430992672604198) (lf 3285391)) (node (lf 10805780625) (lf 7315628109) (lf 132507057660081) (lf 1736788))) (node (node (lf 4764803079) (lf 12819243183) (lf 123709622493337) (lf 9482770504547611443392)) (node (lf 46732801122323) (lf 4228341811) (lf 1843297) (lf 3277119)) (node (lf 972865490711117960) (lf 35738356260897) (lf 68727060930661) (lf 126453501706256)) (node (lf 12148056197) (lf 6375989319) (lf 2089191) (lf 139652204838996))) (node (node (lf 13745036271621) (lf 12953460911) (lf 68725987057755) (lf 3244301)) (node (lf 99516071190661) (lf 11658630518499585720364) (lf 6913040483) (lf 3293515)) (node (lf 990879889287708812) (lf 46734412128261) (lf 139104396091565) (lf 138548666662936)) (node (lf 15503515783) (lf 53331750412305) (lf 68727732019293) (lf 138553766936676))) (node (node (lf 11610988677) (lf 3959857203) (lf 16980353243) (lf 3326235)) (node (lf 10256777027746147745798) (lf 139100905971885) (lf 130307497435301) (lf 3211615)) (node (lf 53328528744465) (lf 126458200121478) (lf 13503584177088541343790) (lf 125356540198966)) (node (lf 1433773) (lf 1080978823360118928) (lf 69827243663423) (lf 1433773))))) (node (node (node (node (lf 141838207991812) (lf 4094042157) (lf 5839151123) (lf 69827176415294)) (node (lf 11745239183) (lf 11289668611578937106450) (lf 15101305037) (lf 3227941)) (node (lf 10268893319) (lf 35738356244535) (lf 1062977070777794724) (lf 3342687)) (node (lf 1297089473536073752) (lf 1695949) (lf 140203773452463) (lf 139650191573046))) (node (node (lf 11074084997) (lf 1433647) (lf 52232641372183) (lf 141304224686305)) (node (lf 1543675923) (lf 34638307581975) (lf 140202833862875) (lf 3178801)) (node (lf 17593863946260) (lf 12953575599) (lf 66527500755045) (lf 3219847)) (node (lf 15101075617) (lf 15906513101) (lf 1007715) (lf 1966192))) (node (node (lf 9597689991) (lf 12819226767) (lf 1117015867454570648) (lf 3252619)) (node (lf 10182836929063844724740) (lf 12685107355) (lf 53332622934096) (lf 3227973)) (node (lf 1532059) (lf 35738289045536) (lf 62129722466349) (lf 98966247473176)) (node (lf 125906229436549) (lf 7449731087) (lf 1761463) (lf 138552827412566))) (node (node (lf 10268778631) (lf 132503030849681) (lf 68725718556749) (lf 3277077)) (node (lf 14295670933) (lf 139101174472891) (lf 59930162520101) (lf 3293521)) (node (lf 10805797007) (lf 116561924366468) (lf 1135037413527748780) (lf 123157382692916)) (node (lf 15637717129) (lf 12396644407632502292496) (lf 68727664902204) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 50583239802948) (lf 141304359002353)) (node (lf 13892968591) (lf 32988906012708) (lf 16980353229) (lf 3162407)) (node (lf 118207768879239) (lf 69823350956079) (lf 57731273252903) (lf 3178861)) (node (lf 1843361) (lf 1679437) (lf 62129856946225) (lf 123158187999296))) (node (node (lf 11074183301) (lf 4228243495) (lf 51682885550102) (lf 141303956250817)) (node (lf 3025491222364862709779) (lf 34088551759894) (lf 140202833862863) (lf 3227955)) (node (lf 119307280507017) (lf 17114325179) (lf 15638257893) (lf 83572547584016)) (node (lf 55528894341157) (lf 15906611405) (lf 811059) (lf 117661971955796))) (node (node (lf 10134610055) (lf 35737416622097) (lf 6376087635) (lf 3326211)) (node (lf 117108257235091) (lf 35738222026805) (lf 141302345490649) (lf 3227975)) (node (lf 10403094669) (lf 1153027620231151792) (lf 13429788193594314358828) (lf 116558433779736)) (node (lf 1324087980348203014) (lf 16040730831) (lf 8389615707) (lf 131956428636256))) (node (node (lf 10268844169) (lf 106114751766673) (lf 12839492372788973043788) (lf 3227927)) (node (lf 47830433718291) (lf 106115557138605) (lf 59930162274341) (lf 3277139)) (node (lf 855771900466610318) (lf 47834057990151) (lf 62129856897071) (lf 138550545711156)) (node (lf 127554490237064) (lf 123709085573265) (lf 140754468831452) (lf 138555109113976)))) (node (node (node (lf 1409392645) (lf 11879686309) (lf 120960776315076) (lf 141304358969569)) (node (lf 2951623176328392572936) (lf 12617949348) (lf 53332690001999) (lf 3309863)) (node (lf 118209782145171) (lf 11732696719620923932718) (lf 61029808136231) (lf 3211631)) (node (lf 12953329809) (lf 6241755205) (lf 508967238012370992) (lf 136352327729216))) (node (node (lf 1105927) (lf 7449600047) (lf 136904298930391) (lf 9482770506747171700928)) (node (lf 1220629) (lf 4094124083) (lf 17114587355) (lf 3309885)) (node (lf 972865490711134356) (lf 9371810785588751548590) (lf 16712016101) (lf 117657408552976)) (node (lf 1315106070263537668) (lf 5436465223) (lf 2040039) (lf 131955623329876))) (node (node (lf 13356032135) (lf 62126769446929) (lf 122060556427418) (lf 3227913)) (node (lf 10268876933) (lf 68723839311925) (lf 9445746397716005126304) (lf 3195211)) (node (lf 12684796045) (lf 1153027620096835744) (lf 139104396091621) (lf 126454038577176)) (node (lf 15503581351) (lf 8781650092566125265038) (lf 8255135803) (lf 126459138850916))) (node (node (lf 9731940485) (lf 16174686353) (lf 15101305051) (lf 3162395)) (node (lf 47832446984211) (lf 139101174472877) (lf 486444291670442020) (lf 3277149)) (node (lf 999903581619536014) (lf 118211393151111) (lf 69826438291503) (lf 116560447045686)) (node (lf 483373) (lf 132505178579089) (lf 1153060608667254972) (lf 483373)))) (node (node (node (lf 4630683653) (lf 12684992653) (lf 990910679573102740) (lf 141304358772929)) (node (lf 7674638256168252850316) (lf 103366241058964) (lf 69825364418639) (lf 3244331)) (node (lf 118209782145159) (lf 140200686117051) (lf 495453140528185382) (lf 3309935)) (node (lf 12953329817) (lf 6241755149) (lf 9445818464107210014896) (lf 1753174))) (node (node (lf 4764852231) (lf 11879702671) (lf 136903762026649) (lf 3162371)) (node (lf 29138736029701) (lf 4228341787) (lf 53332690051153) (lf 3309887)) (node (lf 155035032051730) (lf 35738356162593) (lf 62129722662989) (lf 131951059927056)) (node (lf 15369412773) (lf 7449731143) (lf 2089175) (lf 123159664394326))) (node (node (lf 1188959098322862084) (lf 11879702673) (lf 68725718605909) (lf 3293455)) (node (lf 117108257235077) (lf 11658900736126696767532) (lf 194620404039779) (lf 3342667)) (node (lf 990895282853200020) (lf 55531042021381) (lf 139104127590605) (lf 139648178307096)) (node (lf 100617059360903) (lf 62128917192781) (lf 68727732019261) (lf 139653278580836))) (node (node (lf 918828891648401540) (lf 3557187603) (lf 123709890928845) (lf 3211553)) (node (lf 10256777044238822162438) (lf 16980091061) (lf 129757943210180) (lf 3244383)) (node (lf 53330676293657) (lf 647245) (lf 13503584176538181550126) (lf 126456051843126)) (node (lf 1532079) (lf 5839167571) (lf 69827243532351) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fce1b684970851 0x1fd63bf85290f01 0x38c0e182fb053d 0x38c0de829e8387) (w 0x1fe62e686068fef 0x103a3fdc3ff0855 0x8023fec5e50b52 0x181a18fc31f0652)) (q (w 0x30c14847ff8b52 0x49a401c27b1003 0x1a0c0da48058186 0x1c31f8641100f) (w 0x202e07a81269013 0xda2406c56b0c09 0x105c20c85570062 0x16ac155480f8bde))) (q (q (w 0x12c4254838c9023 0x20562d8842a9027 0xaaa40bc0d30019 0xffc208481984f6) (w 0x2076083800c9037 0x208603b881f8202 0x1da234ac71d0d29 0x208e3b6876f0aae)) (q (w 0x20963e9819b0f31 0x802413c1950275 0x146218ec31d064e 0x10fc3ce432789ba) (w 0x1e82414c74d0f52 0x20ae3a687a90882 0x17ba416c6130be5 0x1c9c36b482f8aae)))) (q (q (q (w 0x20ce179882c9063 0x1e7241ac3350401 0x1e7a41bc7a1087a 0x10a241cc7a10872) (w 0xc8c3c3483b8b5a 0xccc159483d8656 0x21062e08772907f 0x180a421c5cd0c05)) (q (w 0x211e21488458b52 0x1812424c3ff0825 0x6e4100484b8b9a 0x213e1868606909b) (w 0x18442f948518b9a 0x215629387ca90a7 0x4ca42bc18902dd 0x9a410048598312))) (q (q (w 0x217613d829290b7 0x8c611a82310551 0x5c211ac27506ad 0x14ec2fa485f8312) (w 0x18343d6486188b2 0x2196070876490c7 0x19ca433c5570bed 0x1c1436e464d8c9a)) (q (w 0x19ce0fd83850d46 0xa62434c5b90f3d 0xf1c423486b81aa 0x9d41a743c78782) (w 0x21b617985f2908f 0x21be0c9832b06a9 0x1a960fd86510d49 0xc8c438c1d90565))))) (q (q (q (q (w 0x21d617f85f290e7 0x19ba43bc1890269 0x15ac304466f8e46 0x21ee246841890f3) (w 0x17da33ac6510ce9 0x1d5243ec48f0ab6 0x2d243fc7590a56 0x220e0698881828a)) (q (w 0xaca442c2ff0531 0x118c3ae488783a6 0x9d431483569113 0x223625684309117) (w 0x4ca447c5d30c0d 0x121426848918326 0x22562d884129127 0x1362351c6a303f5))) (q (q (w 0x21d244bc1950966 0x6e40f948998912 0x1ffc215489b84d2 0x43c082800c913b) (w 0x434081800c913f 0x228617c83568207 0x33c00648a3833e 0x17a2453c0df114b)) (q (w 0xc3415448a98b9a 0x22b6065800c9157 0x35c09e48af81ae 0x22ce1d585649163) (w 0xa4222ac4550975 0x20c438b44bb8b62 0x22de2bd88b5870a 0x191245cc5ab109d)))) (q (q (q (w 0xbf410048bb8e46 0x22ec36c48bd85d6 0xa3a45dc385000e 0x1c8c36c48bf84f6) (w 0x230e2d384f29183 0x115a462c4990851 0xd1a463c14908fa 0x16bc15448c9861a)) (q (w 0x233613d82a89197 0x233e17683010401 0x5dc0b882c9066d 0xcde328864e8593) (w 0x193e20785ad09e1 0x194607180d10019 0x2212468c0d10531 0xffc21448d381c6))) (q (q (w 0x235e2e685e491ab 0xd4246cc30d1199 0x5fc26448db8636 0x1df429e878091bb) (w 0x126407a842e91bf 0x238e2a285e691c3 0xc72472c58f0bcd 0x6341ab835505ea)) (q (w 0x23a61f184ca91cf 0x7ea475c3d90999 0x1914323869f8d3e 0x6341a848ed800e) (w 0x191c322800691df 0x168c1d385668c8b 0x51c0b945678b3e 0x1e8c29e87a68c8f)))))) (q (q (q (q (q (w 0x23ce16b85e891e3 0x49a47ac6a50e41 0xe642f248f781d6 0x23ee0eb820091f3) (w 0x163c1a683050c09 0x30c42e48fd849a 0x24061af87a291ff 0xd32481c53d0bc9)) (q (w 0xeac1b3490584e6 0x24262d58290920f 0x242e47982d70186 0xb5c486c27b0521) (w 0x10442d485e4921f 0x13c2489c4631223 0x1b641c249158b4e 0x245e17182008db3))) (q (q (w 0xbee17d82e90401 0x103c48cc5a90bd1 0x24760a484569237 0x86c14c491f896e) (w 0x248606182928437 0x17a491c6210f4d 0x1c31f86410ca6 0x249e1f18732924b)) (q (w 0xb2a494c07702c5 0x1584280492b828e 0x24be1ac8412925b 0x1a498c5ab0c0d) (w 0xd3231fc6410c7e 0x3d421646418646 0x24d624c88d49267 0x206a49bc5cd1205)))) (q (q (q (w 0x132249cc4630186 0xc2447a493b88c6 0x180c30382370af6 0x24fe13d82ac927b) (w 0x250624584790719 0x250e21685b10559 0x10b21b2c3650a05 0x2fc09649458b62)) (q (w 0x25260c6834c928f 0x17a24a5c14502bd 0x19da4a6c2910b56 0x3d44a146778e4a) (w 0x253e0ed87729287 0x26c050807b07f5 0x1b440f4951833a 0x15ea4a9c137027a))) (q (q (w 0xb6c2f3495591ea 0x20c437e49578a8a 0xb1c1814831870a 0x2566036800c8607) (w 0x914048495b828a 0x257e0c084cc92bb 0x22a248bc2ef122d 0x258e3d6896188c6)) (q (w 0x14624b2c4410b95 0x17c24b3c42d0b5a 0x23c0ba42198432 0x25a604380a0811f) (w 0x58a4b5c56b0c05 0x45c006496d80f2 0xd5c10b829e822f 0xb9417a8200842f))))) (q (q (q (q (w 0x25c61ac850492df 0xa7a4b9c4dd0a35 0x15dc33949758356 0x16b428e49778aea) (w 0xd5c190896e92f3 0x25bc46d497b86aa 0x25ec13882650402 0x25f62d3851891b7)) (q (w 0x13624bfc3ed09b1 0x12ac26c4981895a 0x14f42f3498387da 0x4ec0128136930b) (w 0x262606c829e930f 0xd441ab826f0639 0x263622c85f29317 0xc6c19082710401))) (q (q (w 0x10b24c7c35106ae 0x51c0af497992f2 0x264e2ab85f09323 0x13e24cac0e10835) (w 0xe9c26d499792ea 0xcde19b80069333 0x245a4cdc265122d 0x26761ab83550642)) (q (w 0xa6a4cfc08702ed 0xf6426c41c7838e 0x86e10d829a89b3 0x26860e483050565) (w 0x15ac2ca49a38c12 0x269e1668974934b 0xcc4159824502ed 0x26ae11d82b29353)))) (q (q (q (w 0xd524d6c4dd0a39 0x10624d7c19b063a 0xb9c10049b18902 0x26ac1aa49b385ee) (w 0xc8c15949ab8642 0xe1446086c6936b 0x14f42a188c186c6 0x26744cd898e936f)) (q (w 0xbbc1388356931f 0x146028895c84e3 0x21ca4aec4351329 0xbf410c48738232) (w 0x262e0cb898a8433 0x1a1e3c49f078d 0x190c003464b8c96 0x1e32480068c87))) (q (q (w 0x7ea324c69b03f5 0x1a840fd469b8d3a 0x1a76357828683f7 0xa1a350c6b1050d) (w 0x1b541c242878d5a 0x1abe36b83848d5b 0xe12358c6db0709 0x1b7c1c246d58dba)) (q (w 0x1b5e3768408870b 0x102236dc6ef0811 0x1bac20446dd8de2 0x1b7e38484de8813) (w 0x137a375c70d09bd 0x1ca42ec44df8e16 0x1bbe39685d88ddb 0x1a3a2ecc72b0bb1))))))) (q (q (q (q (q (q (w 0x1c94324468f8e4a 0xa1e39282868c93 0x1022356c7250d59 0x1c9c34244098e4a) (w 0x190e39386428d0b 0x1aba34dc7270d35 0x1c8c32b46af8e4e 0x199639186648caf)) (q (w 0x1a4a343c7230d0d 0x1c8c36346938e46 0x1b3e39186ce8d8f 0x1b5a34ec7230d39) (w 0x1c8c36f46d78e46 0x1a2638e86888dbf 0x1b92378c71d0e35 0x1c7400346e58e3a))) (q (q (w 0x7ee38e81fa800f 0x197a358c71d0d61 0x1c14334465f8e0a 0x19ee382867a8cd3) (w 0x1b42364c7050d91 0x1c1437346d18e0a 0x1be638286f88dcf 0x192a381c7050e05)) (q (w 0x1c1436a464b8e0a 0x1b0636186c08dab 0x1a32330c6c30cc1 0x1b0c33e468d8d86) (w 0x1a6636186988cfb 0x19aa32cc6c30cb1 0xe24407466b8d86 0x1c1629d85048d87)))) (q (q (q (w 0x9f447647098bd6 0x268c4b9470b84fe 0x8842f9470d8ad6 0xa6a38ec5630e37) (w 0x95c1a34723837e 0x1c9e0de829a8e4b 0x1ca63be852b0f01 0x1f82395c52b0f45)) (q (w 0x17ba396c5270a56 0xfb4268471d8e3a 0x26561908354901f 0x266e27985a70bc9) (w 0x267620184011175 0xa5c1d7821d0ac5 0xa4210ec5f10be6 0x15a42ca49a3912a))) (q (q (w 0x98c10049b98a76 0x3b4322426384de 0x26ee182834c84df 0xe12447c495111d) (w 0x5024dec3db07be 0x21842cc40ab8156 0xa044764861899a 0x12d625a88c6937f)) (q (w 0x4560a281150169 0x1c33848c781a2 0x15524e1c0ff1383 0x10524e2c6d50e26) (w 0xa0c15549c78732 0x13224e5c0ed1393 0x158a4e6c45b092a 0x16c415543af875e))))) (q (q (q (q (w 0x274627285b2939f 0xb8435ac1fb0d69 0x1234073841893a7 0x13742b5851893ab) (w 0x27662d582a893af 0xc524edc32b06a5 0x26a4eec6c10baa 0x13324efc08300f2)) (q (w 0xf0c2c949e187be 0x9be078826e93c7 0x26124f2c56b0b25 0x1acc16e49e78b9a) (w 0x27a615d86b38c92 0xd5c1a683250c69 0x14f4231899a93d7 0xc5c0fd86bc93db))) (q (q (w 0x17924f8c2b513df 0x17a24f4c5eb13d2 0x47c08b49f38ba2 0x8ac1168604822f) (w 0x8ac116860893eb 0x1ab4387855293ef 0x27ee104839513f3 0x27d24fcc20913f1)) (q (w 0x2766115822913b2 0x1b824edc61d13b5 0x154a370c3e90d5a 0x1a7434f45538412) (w 0x8a415749fd857a 0xadc2d949ff8456 0x280e26e85b29403 0x27ca502c2070bd5)))) (q (q (q (w 0x6344ed4a0785a2 0x2826021851c93b7 0x282e116822912e5 0x2672506c4dd09e5) (w 0x283e208841506b6 0x28461de83c30a31 0x2822509c2f30531 0x13742784a098082)) (q (w 0x285e1798296942b 0x28661c1838107d1 0x1e143b986290f01 0xe5c1ce84f89437) (w 0x1bdc05d846e943b 0x287e36c86b10c8a 0x1c524fcc39d13f1 0x154e2a987158d4a))) (q (q (w 0x288618485d50c0d 0x288e30786130f29 0x288c3cd86290fd9 0x1e6430e87f09447) (w 0x13c2511ca230fd6 0x13745044a25873a 0x28a629d85ee944f 0x126c26583bb0c05)) (q (w 0x28b618483449457 0x28be2ee84e70b65 0x32518c9150bcd 0xe641c24a338066) (w 0x28161048a04946b 0x10c251bc0e70839 0xe543274a398922 0xdac51c464f8722)))))) (q (q (q (q (q (w 0x25604080949473 0x181251dc49b0c0d 0x15742f84a3d8baa 0x29062468742947f) (w 0x1ff2521c60f0be5 0x1542522c391072a 0x892523c6d50e26 0x23b2112c0790aba)) (q (w 0xb445164a4985b2 0x292e1878346945b 0x19ca526c6bd0631 0x10042074a4f9442) (w 0x22e645c82aa94a3 0x9e613c819706a5 0x106420d83a906d1 0x2e00580d50753))) (q (q (w 0x35620784eb0bc9 0x106e10088bd147d 0x28fe24d84950da9 0x294e24d84950db1) (w 0x133252ac3cb07f5 0x118c3c24a5787c2 0x296e178829e94b3 0x22e252ec5cf0bc9)) (q (w 0x122c2f748b9861a 0xbec14c455b8ab6 0xd1a530c0e714bf 0x113c2d94a639416) (w 0x9b4130820094cb 0x284650884ca94cf 0x1c4a534c04506e5 0x1b262a883630d92)))) (q (q (q (w 0x1c4e2088213003e 0x29ae2a4835b0ff9 0x29b618581cb0551 0x192c13781cd0559) (w 0x1462537c6a30d3e 0x2844538c3bb076e 0x194035800c9423 0x29ce129834880d7)) (q (w 0x29d61af80c10829 0xe3253bc2d70bcd 0x3ea23fc47f08e6 0x742003c0070ce2) (w 0x91c0484a7981f2 0x210a53dc17302e2 0x14f42ca4a7d8ad6 0xc7c177821694ff))) (q (q (w 0x14f42f542178c3e 0x77c1594a8185ae 0x2a0e034813c83bf 0x644542c1070275) (w 0x173406a406380c6 0x18fc362836281ab 0x2a262b085f4950f 0x7162ac81c50a01)) (q (w 0x1a606b80690265 0x98e172826311cd 0x2a2e17c848d1059 0xf22546c5710c05) (w 0x98c4c543c9878e 0x182c120896e84c7 0x239c0c6832b06a2 0x2a3e21984189317))))) (q (q (q (q (w 0x13ca0e3c0e3038d 0xd22548c4dd0a4a 0x26fa549c2d9140a 0xabc15589cb0396) (w 0x11242278410937f 0x105c0188418952b 0x2a6603688b0952f 0x181254dc17f024d)) (q (w 0x161430548e591ca 0x182c1248176953b 0x1bb60fd86ec8493 0xa7a54fc3f909ad) (w 0xf642694aa1837e 0xf461e881769547 0x228a552c2f90bed 0x9d443748a384ea))) (q (q (w 0x64c09b4aa78c3a 0x2aae17c85f29553 0x2ab62c184b90c15 0x17c2557c48d0be9) (w 0x6d2558c56105ee 0x188c44c4ab38d0e 0x2ade0c98350956b 0x2ae60c8806f0265)) (q (w 0xd1255dc43b1361 0x18c42e54abd85ae 0xc141aa4abf8882 0xb5c4014ac1849a) (w 0x2b162ab85009587 0x2142563c18f09a9 0x36c43d4ac98932 0xd32566c4351597)))) (q (q (q (w 0x26642fb4acf863a 0x2b4613d85b29333 0x212a569c1070265 0xbc45504ad58ad6) (w 0x2b6613a85a495af 0x21b256dc4a508ad 0xc341a1486d8c56 0x2b7e253845695bb)) (q (w 0xaaa471c2d911c5 0x2b8e13d8ae1861a 0x17342d94ae581ea 0x1596110856495cf) (w 0xfde1fb807b0145 0x167a433c2ff10cd 0x6ac2834ae9879e 0x2bb6231840e95d7))) (q (q (w 0x17ba577c53b0b31 0x17ba578c5570c1e 0xa6a579c4810c22 0x65409b4af581c2) (w 0xa4018813895ef 0x6fc066829a8273 0x1a5634a81ce95f3 0x24aa57dc8150559)) (q (w 0x6fc14b4afd865e 0x216e12e885a95ff 0x233c2c082610b3d 0x9840f84b018bee) (w 0xffc2164b0383ae 0xe742248384960b 0xc441898672960f 0x147411981ce9613)))))))) (q (q (q (q (q (q (q (w 0x233c2fa4b0b8a32 0x2f40628336961b 0x2c46231891a961f 0x80256dc47515b5) (w 0xcc419688bd1512 0x3d440a82aa9513 0xb1616282009627 0x2c562f985ef0442)) (q (w 0x179c00e8337160d 0x2c5e14785e90522 0x7a258cc1090565 0x7a2011c02b0046) (w 0xa42012c02f004a 0x41c43b402f8e16 0x21de16d85e88e17 0x1a58dc443026d))) (q (q (w 0xa5413d827f0042 0x1a7a58ec40d0522 0x11443774b1f9566 0x16cc14887fb161e) (w 0x17aa590c3ff0a2a 0x1a8c2338b23841e 0x2f4587864b070a 0x2c84148828f018a)) (q (w 0x14542d98451077a 0x2c863fd83ff160a 0x2c8416a82d70dd9 0xffc28a85b308a2) (w 0xa3a376c7fb160a 0x10b2590c2db1646 0x2c8e07c82ad008a 0x2272592c3b706e9)))) (q (q (q (w 0x1762593c30d0932 0x3a43934b298daa 0x74c19882b29657 0x2cbe3678718965b) (w 0x17c2422c8450855 0x17d2598c4850ac6 0xd2422c853b059a 0xf8c0c084cd0b32)) (q (w 0x241b44b3384ae 0x173424c8602966b 0x2ce6231881a966f 0x2b3a59dc5510bcd) (w 0xb8c57f4b3d8326 0x4340338132967f 0x2d0e29881f09683 0x158a5a2c123085d))) (q (q (w 0x27825a3c3b30446 0x19644de49e188c2 0x97c4b44b4980be 0x136a5a5c06f12d3) (w 0x174c2d94b4d879a 0x2d461c9846e969f 0x5da46ec49911b9 0x16a44624b538232)) (q (w 0x4f25aaca2b076e 0x12144cc4b5780da 0x2d6621989b09333 0x26b2558c6131561) (w 0x149c51349ad8a4e 0x2c0e2988b0296b7 0x275a361c4790d85 0x149c50649d78a4a))))) (q (q (q (q (w 0x16462c889fa941b 0x2c024fdc46714d5 0xe4c3274a6b8a62 0x29162338a448c9f) (w 0x2c0639d85270e79 0x2d7622d84610709 0x17ca433c48910cd 0x2d8617f8b5f891a)) (q (w 0x17dc5a3cb4702c5 0x2d960d8829296c7 0x104254fc61b153d 0x11f443a4b6788b2) (w 0x2da622284d488fb 0x2dae15a82b70551 0x8b411588cb0a35 0x2db6033800c9197))) (q (q (w 0x17da5b7c0f50251 0xe325b8c55d05fa 0x10aa242c475090a 0xdb445d4b7381de) (w 0x1fec21480ef16eb 0x1abc37e84a296ef 0x3dc14182ac8dfb 0x119c47c840e96f3)) (q (w 0x17a400f8a4896f7 0x15fa524c411081e 0x198c0634b7d8466 0x3745414b7f8c7e) (w 0x41406681369507 0x10f40d4813c9703 0x2e1642d83549707 0x12de25c84b70719)))) (q (q (q (w 0x325c3c72b0f4d 0xbc414c4b898202 0x2612070c0e11717 0xf8c3d348c39186) (w 0x2d365a684d4971b 0x3d407b80f916fd 0xfcc24384d6971f 0x8a411985969723)) (q (w 0x2a362d48a8c9727 0x164c2cb82091389 0x113e22786da972b 0x23a36dc2d90bd1) (w 0x87c162408f866a 0x217c0ae815f048e 0x10407e421f82e6 0x180a162c2ab0552))) (q (q (w 0x5c242fc5d3093a 0x20443024b978332 0x2e6e36983749733 0x2e7624e849f0ce5) (w 0xe32400c27d1001 0x13221f7c3f507de 0x22a25cfc4cb0726 0x7640f84ba185ae)) (q (w 0x1a5c0e84ba380ce 0x149c3bf4ba58c96 0x1ac437b4ba78efa 0x19ca5d5cb511753) (w 0x1d22129c6e104a6 0x2c3c1c24bad8b76 0x674037813a975f 0x1a7c34981ce9763)))))) (q (q (q (q (q (w 0x2ed624f86089767 0x16cc507844d1651 0x2ca624c8608941f 0x345dbc0670275) (w 0x2eee59f82009773 0x2ef60e583131199 0x5860b0816b02c5 0x5ae111822102c5)) (q (w 0x11a2111c8fb0a41 0x10c25dfc6ad0de6 0x20225e0c5c306f6 0x20261478291003a) (w 0x19cc42582331199 0xb4c233845f1612 0xee42c94bc385b6 0x2dfa5e2c5710c06))) (q (q (w 0x124c36c4bc7814e 0x8b42bd4bc9892e 0x9ec07a82aa9797 0xde60268378979b) (w 0x2f3e36c86cf06e9 0x29fa5e8c23303a1 0x30c0944a7f8ad6 0x2f562a2867297a7)) (q (w 0x14825c1c0df1705 0x3d457d4bd786d6 0x2e6e19b8b9a97b3 0x2f6e15685b11265) (w 0x4ca5eec4070b65 0x3dc2154bdf81ae 0x126407a88b897c3 0x2f9649882a897c7)))) (q (q (q (w 0x273e07a89cf1265 0x13ce105821309e5 0x1a925f3c10b0265 0x29fa5f4c2cf05aa) (w 0x6f40f74a7f8a4a 0x118c4854beb80da 0xdc407c897897db 0x2fbe0bf834692f3)) (q (w 0x2fc62e7845f0bc9 0x179a02bc05706f5 0xc3456a4bf38b9a 0x2fde22e897697eb) (w 0x2fe62a0853f0ce5 0x29ba029c05306f5 0x2ff605f8bfb8172 0x22ea5ffc0bf16c9))) (q (q (w 0x9f41474c018172 0x126c2ba86029807 0xa4c05f8360980b 0x44c4414c079242) (w 0x30261b889ac9107 0x28f2605c0c31345 0x11242f24c0d8612 0x48c40d4c0f8b9e)) (q (w 0x11744de4c118ff6 0xcda609c4c90996 0x179a60ac0ef01e6 0x155260bc5d105a6) (w 0x81c3394555872a 0xb6412a83429833 0x30761ac88489837 0x2f6a55ec17f1579))))) (q (q (q (q (w 0x2f6e07a803d0076 0x2da260fc44710f5 0xafc0a14c2188b2 0x308e34d8690857f) (w 0x164a612c3930b31 0x309e2a185e50726 0x1a8a611cc2303a1 0x2032614c30f0612)) (q (w 0x2c124bec56b12fa 0xffc5bd4c2b96b6 0x30be1df8384985b 0x30c631584891549) (w 0x2c6a619c1c9055d 0x169c28d4c3581b2 0x30e62b5896b186f 0x2f7a61dc45d0ce5))) (q (q (w 0x124c3394bdf80da 0x295e2328a56987b 0x25e261fc3070d3d 0x8dc28d4979839a) (w 0x27041624c41845e 0x310e03681329383 0x1c2a622c2130b31 0xee42cb470b8886)) (q (w 0x5ec3924c478786 0x312e0218bc69893 0x31363fd83bd0859 0x305419b83710859) (w 0x29142a18598989f 0x314e6148bb498a3 0x1a8415e82b70685 0x16cc2ef8a0c98ab)))) (q (q (q (w 0x1adc62a82e10366 0x192c15a84f30d16 0x48c5ad83470692 0x289420742e189ba) (w 0x48c62645df86b6 0x117c15e86d9068a 0x174450382d10b66 0xffc32586450d46)) (q (w 0x16ca512c0bb0182 0xefc4214c4d889a 0x315e24f842918ab 0x17a615c3711855) (w 0x1bdc2364c5982f6 0x1bec23646f78d62 0x10b42148c15152a 0xffc2088413072e))) (q (q (w 0x31761c1846c98b7 0x2a7a62fcb250851 0x173c2f44a9f8966 0x116c36c4c6188be) (w 0x10a45cf84c9076e 0x1332631c3ff0996 0x125c5e48b5d0c9e 0x3cc60a864518c6)) (q (w 0x152c2f3464f82fe 0x319e18589be98cb 0x1e12634c2bd0d41 0x1ab2635c7e50b8a) (w 0x11b462d86f3077a 0x10442098397152a 0x30545ae4c5b87fe 0x130424b812718db))))))) (q (q (q (q (q (q (w 0x2ba637c3ff0822 0xcdc4e58283057e 0xd7c5ed83850cfa 0x104c5b78a95072e) (w 0xffc49983bd0822 0x2da2638c0f50ff6 0x31ce0d3862b0912 0x127458484f318c9)) (q (w 0x31de379846c98eb 0x2cee38785d11675 0x31e622f86ad0ce6 0x190263dc5d10bcd) (w 0x26d43c24c7d85e6 0x320628985b298ff 0x31de3568c7918ed 0x181263cc5150b65))) (q (q (w 0x545434c83861a 0xef400a88c0990b 0x4b2643c42d0252 0x31bc2608c89802a) (w 0x31be1ff84130822 0xe5c3fd8a95190d 0x322e1ff84110826 0x32365cc8517055d)) (q (w 0xc5235ac6b505bd 0x210c3fc82b5046e 0x192c3504c8f9152 0x173461683849923) (w 0x1332649c49d093e 0x6bc14a4c9582fe 0x11346174c9785aa 0x192c61486070c12)))) (q (q (q (w 0x30c1af8c97182a 0x30be07980ef072e 0x4a4093803d18b1 0x316632c8c15085a) (w 0x9fc26e8ae718b5 0x4a401e833706ea 0x1b6460a86cf085a 0x10441cb849f070a)) (q (w 0x30c209835f152a 0x1b0418a4c5b87fe 0x319264cc237070a 0x280c1ba4c6585b2) (w 0xcdc36780ad1407 0x17341df83850db2 0x226264dc0431086 0x1d7c3ae88998c22))) (q (q (w 0x1d2264ec7470ea6 0x186c5b44c9f8b82 0x328e2e087ac9943 0x17043ba4ca58eea) (w 0x32a628885b2994f 0xe0c226885f06ea 0x32b606c88849957 0x117c33982d118ed)) (q (w 0x32be1688c7a98ef 0x32c6179862b06ad 0x3ea659c2bb0b65 0x2d7446086750006) (w 0x2f3a65ac45b072e 0x268443c4cb7877e 0x22643bd49a19872 0x1e9c54f87329973))))) (q (q (q (q (w 0xcd44cf4a9f8342 0x32f630788749977 0x174c1c24cbf8eb2 0x182430383bf1983) (w 0x174c1df86f69987 0xd42662c6070c12 0xc4c34f4cc78646 0x162664c7f905b6)) (q (w 0xefc36a4ccb8106 0x16ac498860318d2 0x175415a860698d3 0x333e1db84ca999b) (w 0x33463be85c10fbd 0x16ca669c6d509bd 0x117c36c4cd589be 0x12243d04cd788ce))) (q (q (w 0x300e1698c0299b3 0x2a1a62ec37f18b9 0x336e2088413072e 0x337622682bb0ddd) (w 0x337e15482c10b65 0x103c214801f1895 0x1e02625c3ff0ff6 0x338e4178ce18b82)) (q (w 0x3396308860f0f9d 0x3382673c5c10ef9 0x33866738ce30c1e 0x2da2671c5c10ef5) (w 0xe642cc4ce7831e 0x1bdc1ce8c2499d3 0x33ae67187d4984b 0x309662384491849)))) (q (q (q (w 0x33a64de8ce90709 0x1d4a676c0f7015d 0x285c3b34cef96d2 0x33aa50bc7d30f1e) (w 0x3352678c497093e 0x1e022fdc5fb0ad6 0x272266ac77b0c4e 0x7c5cd49c981ee)) (q (w 0x6a410b835099e7 0x33d614085b2842f 0x2dfa66fc28119bd 0xa046594cf7803e) (w 0xa8e15185b29967 0x4da67cc0a7000d 0x90448b4cfb9712 0x187c0d4821706aa))) (q (q (w 0x9062e88cf4842f 0x1d4a67ac01f1181 0x182a67ec1930336 0x18cc4c74217842e) (w 0x33fe126834c931f 0xaca680c61f1315 0x6141a44d038232 0x341e18586a29a0b)) (q (w 0x266e4cd89a70bd5 0xd422eec5dd13a1 0x186c67749a785e2 0x158a4e8c75f0eb2) (w 0x290c2fa83b302d6 0x624684c2ff02c6 0x313c1c24d0b81b2 0x104420780bb06b6)))))) (q (q (q (q (q (w 0x6ca686c3ff14ea 0x14f44f685eb0416 0x269e19589a69a1f 0x344e0c78d118c3e) (w 0x324434b81f9039d 0xc9c28d83710c96 0x30246484d1589ba 0x34542be81f90466)) (q (w 0x10440548c4f0e42 0x13741ff85b314ea 0x1d4c67e8d1094eb 0x1f4a604c74b0ebe) (w 0x18743e74d159a26 0xa342f54d178c3e 0xd6c5918bae9a33 0x1d1c5768b3904f6))) (q (q (w 0x10425d7c3ff0eba 0x1dc43af8d1b8186 0x347e12e896e9a3b 0xc9430f835506a2) (w 0x1d843b38325834e 0xcac10b4d218186 0x266e29e899a842f 0x1e9a691c27b1645)) (q (w 0x3496248898b0c3a 0x14f44f68d191a1d 0xd6c5e486870f56 0xffc692840f06be) (w 0x345c4c549ed9036 0x1bf41dc89e29a1f 0x1eac4f1c53d181e 0xffc687840f06b6)))) (q (q (q (w 0x27b63c489ed0922 0x26ba68bcd23161d 0x9c6319827504e2 0x1f624f6c9ed0f59) (w 0x230268cc0b715ae 0x8b44f44d2593c2 0x26dc6288593140a 0x130c4f4c01f1182)) (q (w 0x125c1448a059a4a 0xffc576801f0926 0x6fc29a850298a3 0x18740c689a69a4f) (w 0x1f724d3cc511a32 0x104405b89a715ae 0x349c3f649a787fe 0x2bb459c8c5106b2))) (q (q (w 0xffc4d387f10fbe 0x2b5c3e549a793da 0x2dc0c68d1118a3 0x314605b8c509a23) (w 0x344405b8ad70fbd 0x269e40d89a713da 0x182c4ed858512dd 0x276e195861d04ea)) (q (w 0x27ac56bc92b10b5 0x2f524f5c18d0656 0x17ac11385d10732 0x3446166896f0bd2) (w 0x9343a48d1719d1 0x12f42e4834d13d6 0x63419583ff15da 0x1d6468887590eba))))) (q (q (q (q (w 0x1d743a38aed13b6 0x28143b649eb87fe 0x30c3b78aed13b6 0x125c24989eb0182) (w 0x1d4a4f5c49107fe 0x12441ff8d1d1a02 0x269c1ff8d1d13d6 0x12444ed4a0593da)) (q (w 0xb346308d1093b7 0xd5c134831e9a23 0x1db46888d1986a2 0x103c49983bd13b6) (w 0x1dbc3b3861f034e 0x27ac5028d210186 0xffc4d38d1d13da 0x1c8c3ec49a79036))) (q (q (w 0x103c4f487dc93b7 0x3494261872307fe 0x125c249840f003e 0x27a605b828907fe) (w 0x1c2210bc61f042d 0x2a84166840f06b2 0x27a43e587d3037e 0x124405b821707fe)) (q (w 0x85c55389da842f 0x2b5c1a64217816e 0x23024edc32b033e 0x276c16685eb0732) (w 0xffc24b849315da 0x1db40628d0f0fd6 0x2c8440449e98922 0x85c55389e893d7)))) (q (q (q (w 0x254a10bc9ed134e 0x5e405b840b0886 0x20241028ce893d3 0x9ec691828f161e) (w 0x3492502c0bd07fe 0x124c207801f13d2 0xffc21084bd092e 0x85c4f689a70b92)) (q (w 0x4dc6808442842f 0x1bf41de842d01d6 0x17a42f584510732 0x1724210840b081e) (w 0xffc24889db059a 0x276c68087d293b7 0x2dc10b819f0922 0x15642834217934e))) (q (q (w 0x1c224d3c5350376 0x85c3d64709859a 0x1c2414f42179036 0x85e10b87888e13) (w 0x128a384c1bf0e11 0x262a4edc37f0702 0x31cc3b349e98c26 0x12444f449ed8816)) (q (w 0x216c1a64217842e 0x3464173885a93d3 0x2b5e309819310de 0xb9c18fc31f1709) (w 0x2bb63098d1905ee 0x340659e81bb03e5 0x216c2f98b3f1661 0xbcc65882350432))))))))) (q (q (q (q (q (q (q (q (w 0x26cc42d89948433 0x1eb24caccc705ce 0x2a7210bc789042e 0x2cc645e8a9d866a) (w 0x1dfa658c5131965 0x30c3a44d0f8b7a 0xffc68b4d118ec2 0x4ac5ed86449a2f)) (q (w 0x345c3a380bb04de 0x3e44ff4d219a22 0xc2c4e483470c8a 0x34a654986a29a4b) (w 0x130c5e48d210709 0x7c24984970722 0x2f413d89ea9a43 0x2ebc3a382d71a46))) (q (q (w 0x34446908c950eba 0x103c40d8493092e 0x281c6944baf87fe 0x1eaa694cd251a43) (w 0x1dd4695cd251a42 0x152c2f54d2d803e 0x1a8c67a85b30bb2 0xc1c19e81d10a2a)) (q (w 0xa0c4e48b790616 0x199434980c7000a 0x124c24b8bc90daa 0xd6c3d14d2f803e) (w 0x6f403b80349a63 0x34d627781b49a67 0x34841a4822b0689 0x34de3b0878505ae)))) (q (q (q (w 0x345c6928d210edd 0xffc207801f1a6e 0xe1436a85c11036 0x125c1c884c31792) (w 0x34861ff840f0926 0x1cc403784430279 0x10b209ec0b70816 0x345c692cb8f1a5e)) (q (w 0x17242108385027a 0x7c2498497097a 0x5e409083ff081e 0xb5c2f5413d8302) (w 0x34de3b087851a5f 0x30b42f5833d1021 0x7c3b78b8f1a73 0x34ee1ff840f0732))) (q (q (w 0x4ac19b803d0859 0xffc0bf80bb182a 0x34fe6928d289a7b 0x1b5469e875d0e92) (w 0x124c24b8bc9070a 0x35061ff840f003e 0x32543ae87090ea9 0x350e1ac835b0722)) (q (w 0x2dc6a185c11a81 0x85c40d83ff081e 0x34b42074d418512 0x32696c81b07fe) (w 0x404083806f1a66 0x5e40c08b1b0e62 0x1724210840b1a5a 0xd6440d80b7097a))))) (q (q (q (q (w 0x34aa696c3ff081e 0x206c1ff840f003e 0x2f2436a8d2d1a4a 0x103c00f8493092e) (w 0xa2410b881b07fe 0x1df2692cd410242 0x34e2695c7850e12 0x34b61ff840f0732)) (q (w 0x2c6c0758d2b0f56 0xd6c1c884cd02f2 0x1724210840b1a4a 0xd6440d80b7097a) (w 0x35041ff8217081e 0x16ac1474d258b82 0xc2c18386ec9a67 0x10b440c82ad19e6))) (q (q (w 0x1d0c55c80eb0ddb 0x2f4691827b1a5e 0x4f41cc8d371a76 0x2ebc69084cd0302) (w 0x206c69280b7092e 0x170410b83ff081e 0x2f41ff86ec827b 0xd0450246ed84f6)) (q (w 0x1d1a3a1cd1719d2 0xe12479c75d11e6 0x7c64a8d3d0722 0x281640d83ff081e) (w 0x125c5e486d51a7d 0x1f7a5d7c01f0926 0xa245d7835b0e12 0xffc2078359016e)))) (q (q (q (w 0x28d469747098fe2 0x1e1c38487711a2e 0x103c40d813d0fe2 0x125c2498a0507fe) (w 0x62458d4709842e 0x1d7c5d7c109146b 0x1724210840b027a 0x281440d80b7097a)) (q (w 0x1c2410b84970926 0x1c26499874c827b 0x4f437e83bd0eea 0x29d46874c9587fe) (w 0xa243a48d2b1336 0x2dc1ff840f06b2 0x319c5cd499b9036 0x1b6c5038bdb1492))) (q (q (w 0x2e6a53ac3ff085a 0xcf41578045137e 0x2ec4dfca750256 0x266c5c7842d0e9a) (w 0xa2410b85e90db6 0x206c1ff840f003e 0x1eac64a84510706 0x4cc03787329337)) (q (w 0xef45c7842c94eb 0xffc207801f0512 0xc2c1574c679036 0x2dfc33180450c92) (w 0x1a943754b7f818e 0x16cc18584e50a2a 0x2dfc05489c916f2 0x303c36d8b8f085a)))))) (q (q (q (q (q (w 0x1dd463386fd08a2 0xa2409e8217140e 0x206c1ff840f003e 0x266c3d58c678242) (w 0x1bfc3818d289337 0x7c5c784a31a5a 0xffc207838106fe 0xa2469587ab192b)) (q (w 0x103c1ad8359016e 0x1b6c4df4cf387fe 0xef437e845118c2 0x1d7c05d893301ea) (w 0x266c3f8878718ce 0x7c09e821719e6 0x266e40d83ff081e 0x1dfa4dfc52f0a05))) (q (q (w 0xf0c28385190a5e 0x13bc37e877d077a 0x16ac2d3828f0356 0xb5c29d85e918c2) (w 0xd6409e87611a6e 0xffc10b899b081e 0xa3c277880898cf 0x9ec69782d71642)) (q (w 0x103c20880bd1a46 0x319c3b28cf387fe 0x3252633c2171336 0x319c1cc8d371a5e) (w 0x266c2078411027a 0xd0a09ec3ff042e 0x266e1478809040a 0xc2c633c51503a1)))) (q (q (q (w 0x325621382ab055a 0x348616782d50d45 0x1eb42e0813d0f55 0x3496089800c827b) (w 0x30c3b34d298232 0x30c3b24d2b8ea6 0x34de69985e89a5b 0x124c5024d3989de)) (q (w 0x22643d04a05892e 0x1d34502813d1133 0x141a69dc7ad042e 0x16ca69fc5350aae) (w 0x10b464a83070bb2 0x2e3c00280a91392 0xa242ed8c95818e 0x1b5440d801f027a))) (q (q (w 0x1a4c3328493092e 0x85c207835b1792 0x350669d812107fe 0x35066a08ca70f0d) (w 0x1df46a1c2ff1541 0x350e6a187d89a8b 0x16646a18d271a61 0xe441cc84cd067e)) (q (w 0xd6405b89c91182 0xffc40d840f003e 0xb3419f82149a87 0x6dc14c8b7f099a) (w 0xabc1c883990736 0x11446086890502 0x31c67b86671646 0xa245c7842d1a86))))) (q (q (q (q (w 0x103c00f80b70242 0x35046a2881b07fe 0x125c249881b016e 0x6de69d813d042e) (w 0x6dc09e88990f59 0x199e26e84f4836f 0x2c62124c3350491 0xa6445e81d30662)) (q (w 0x6dc40d80b70d13 0x1d320dbc13d1a76 0x30c3b64899940a 0x18446734a058eb2) (w 0x1724210840b0912 0x347444c8d2b0922 0xffc10b81b70822 0x1ec2b14899827a))) (q (q (w 0x2dfe0b185f500f2 0x80403ec07d0019 0x58c0af8147028a 0x514385800c99cf) (w 0x6240b1815f00ee 0x1a4c68b8c948e17 0x2f2436a83850cca 0x33de249849707fe)) (q (w 0x103c00f85db1a62 0x1dd409083ff0822 0x34c610b813d1132 0x269c12482ed0401) (w 0x3ac3d3860f1326 0x1d9469187430dda 0x33dc1c884cd02f2 0x7c1ac85db0922)))) (q (q (q (w 0x4841ff8411081e 0x22643ba8493092e 0x138410b813d036e 0x337c34f46ed9a62) (w 0x94412a84e503a2 0xf0c6238593064e 0x16523a1c3bd0772 0xc2c12888cd0466)) (q (w 0xa3c16782d50d3e 0x11442d984e509d2 0x1d0e13d87430dfa 0xef41e1832703a1) (w 0x176437e81f919be 0x114634b85b308a2 0x1d0c6728cd90be5 0x1144274828f059a))) (q (q (w 0x276c322813d0bb6 0x192c34b8d170e0e 0x2f4207801f1a46 0x1dd413d83ff0822) (w 0x276c1b186ed042e 0x1d9468b86cb0e0e 0x6dc208840f003e 0x85e3ba86ed07fe)) (q (w 0x11462c982510afd 0x2c6a10bc2170f59 0x42405b84210816 0x17ca376c189097a) (w 0x22662448743919e 0x2eba4edc5c1042d 0x5140064baf897a 0x4cc4ad821e99bf))))))) (q (q (q (q (q (q (w 0x12244adcb410212 0x2dc5d787d50342 0x85c4ed8d1d0822 0x1084205813d036e) (w 0x4f624885c907fe 0x3040958bdb143d 0x1e143ae81b781ea 0x1dcc0db874a842f)) (q (w 0x276e0608d3c836f 0x85c41981b70e9a 0x1304231844908b2 0x4f424b8b5d08c2) (w 0xbc464a8798836f 0x41c006800f0fee 0x1e140c48b1b0202 0x48405b85c90842))) (q (q (w 0xbfc5508d0a842f 0xbfc5508d08975f 0x33de007800c992b 0x2dc0db8baf042d) (w 0x12f422c83ff0816 0x118422486d508c6 0x4f45ae866b0d32 0x31bc3ae41b7892e)) (q (w 0x2ebe637874a842f 0x15fc1a28cb10551 0x1a942c98281060e 0x17d412882550a76) (w 0x1d2465f82ff10c2 0x85c4198baf18de 0x12fc231845907fe 0x1b5438f8b5d0982)))) (q (q (q (w 0x4f42308449092e 0x8fc0288022842f 0x1dc19a808f02ea 0x1fdc01a82fb02a6) (w 0x41c006806d037a 0x3640c48b1b0202 0x183c5988a428047 0xd640118216806b)) (q (w 0x108420581b70826 0x12f424885c907fe 0x344c3b940238b82 0xffc499408f8ef6) (w 0x23e604808f02a7 0x25c398807b0719 0x57c0b1814900e2 0x25c4f1825a836f))) (q (q (w 0x7dc512807509be 0x8ac0e783190a3e 0x6dc16683450692 0x196c35386970d7e) (w 0x3cc0c7863f0c96 0x1dec0608123024a 0xee41da84590e92 0x29c05b83c3078a)) (q (w 0x112437e83bd160a 0xffc384813d08ce 0x112437e83bd011e 0x141203ac13d08ce) (w 0x164c3be853b037e 0x63c650878113c6 0xee424885c90ef6 0x104c1ac87090786))))) (q (q (q (q (w 0x102c37e83bd00ea 0x112422c83ff0842 0x309203ac13d08ce 0x1bc462787eb08a2) (w 0x1e6438087071942 0x108468a84a3031e 0x1d7422c84910b92 0x1bdc1c9839d0fa6)) (q (w 0x104c06080bb0892 0x54c1de86f7072e 0x102c03a87850eba 0x1d609e844907fe) (w 0x313c2bf408f9972 0x1bc411680c10176 0x1c1c2c98c250826 0x128c1c983970e02))) (q (q (w 0x54c29d83bd0dee 0x21d464e85f519ca 0x112422c83ff05fe 0x23c2ed8023027a) (w 0x1eaa03ac02300ea 0xe5c20980b7192a 0x11641ff86fd08ce 0x8c0c4813d0892)) (q (w 0x51453d402380ea 0x1b40378067001a 0xed40c480d90266 0x12441de8b0501d6) (w 0xd12011c0750046 0x14f427c407585a2 0x4960df89be811f 0x1bf2011c5c10045)))) (q (q (q (w 0x4f4224846308ce 0xc7a0dbc153077a 0x187c68c82e505ea 0x35c065881c842f) (w 0x8e0118764847f 0x1d0a172c25f0135 0x43443842f58c22 0xc7e621800c821b)) (q (w 0x114609e84630f41 0xa246888c6f0e91 0x272415f8cec8a0b 0xa4c20980210c8a) (w 0xffc691827b1a2e 0x170428242bf8cfa 0x2f2424b8b5d057e 0x8c09e844908c2))) (q (q (w 0x31c407a8c8a8a0b 0x112467886f68cb7 0x196c1ff8413072e 0x4f428287531a56) (w 0x141622880230512 0x1bc66708c2b1a1d 0x1cc2380c8cf19cd 0x10b40758b331976)) (q (w 0x1c042de877f06e2 0x62456b87730de2 0x1bc601b83ff0f0a 0x165c15a82370631) (w 0x1c2612b87250692 0x2c3c37885c90dd9 0x118436c82bf016e 0x1414224849716ba)))))) (q (q (q (q (q (w 0x4f422c802308a2 0xb3c50746ed8922 0x1dfc14884dd0e4b 0xd7c32285bd04fe) (w 0x21863c2841319c2 0x191413f87250521 0x1c96209835f09ba 0xd14148827d0631)) (q (w 0x2e542b7870b059a 0xffc210840b0e4a 0x112436c84590b92 0x80218cc06f027a) (w 0x57c03c870b828e 0x343a438c8cf02c6 0x218438487310632 0x1dcc1ff84590dda))) (q (q (w 0x1b04228878515ae 0x1b6415f84bf0982 0x141424b8b5d08c2 0xc6609e84490046) (w 0xcd4100826b0135 0x5c40bb8147029e 0x35c00681070106 0x1cc403783190196)) (q (w 0x12441ff88610e12 0x1b0426084bf08b2 0x2b5c3b981890dda 0x1b6415f84510f0a) (w 0x141424b8b5d08c2 0x5c6011813d0892 0x5c401b88af0de1 0xafc22884590922)))) (q (q (q (w 0x125c5ae84610db2 0x4f422480230a0a 0xc66439800c82e3 0x17040b845058f32) (w 0x104a376cce302e3 0x128c1cb8707161e 0x1bd2251c4490dfa 0x128c62e86fb057e)) (q (w 0xafe1ff8d230892 0x4f422881710dda 0x63c10b41718046 0x13bc107880688a3) (w 0x16ac01085e70c7e 0x3bc6058291052a 0x1e12251c0c301e6 0x33ba376c77315da))) (q (q (w 0x102c3a5861f034e 0x12f422c85c90842 0x68410b87888c3f 0x329c0db861f042f) (w 0x187e0b88491027a 0x278c62382551011 0x63c4e846f185ae 0x12442e484210816)) (q (w 0x3dc37881b708b2 0x1bf430f83bd085a 0x9ec09e84670892 0x12f465383ff1a46) (w 0x28c237ac02302e2 0x81404c4709945e 0x1c244048861841a 0x18437886f5153e))))) (q (q (q (q (w 0x3dc062863f0ca6 0x10b4486828f163a 0xef41dc83c505ae 0x119c0db86fd0c3e) (w 0x12f409e844908b2 0x9ec1ff8d2302e2 0x16ca0dbc023194e 0x6dc15f43c598ce)) (q (w 0x329c0b884bd027a 0xcb410040238046 0x8c3d6413d8662 0x5c60d389948047) (w 0x1e120dbc14713d1 0x3ac3fd42bf8b82 0x10c60880068c3f 0x103c21484c9003e))) (q (q (w 0xffc3fd881b014e 0xafc41988408de3 0x20b215fc46308b2 0xafc3b1876f05f2) (w 0xafe378846308b2 0x276c60a8c890825 0xedc5ae46f587fe 0x5fc37ec6f50996)) (q (w 0xafc3fd8429193e 0xafe01183ff0de2 0x1bc61ff8d1b193d 0x2ddc3698b250995) (w 0x5e40968015182a 0x21061ff842901e6 0x104c42085c10dd9 0xffc64f80c30ff6)))) (q (q (q (w 0x1bc4230846308b6 0x33e2376c023057e 0x10c40d86f1818a 0x21063fd83ff0852) (w 0x1d340bf86fd1a35 0xafc37687fb0852 0x1fea15fc02307fe 0x1bf63a686ed81ea)) (q (w 0xffc4cacc4b0821 0x8c37e82be93a3 0x13240bc8b1a857f 0x1084205881b016e) (w 0x1fec07584bd0b92 0x13a466e85b293b7 0x278e0108cdb066e 0x276c2318ad70f55))) (q (q (w 0x30d24edc023057e 0x276c3c449e98312 0x104c4f1885c93b7 0x8524f1c27b121a) (w 0xb542a081af04aa 0x1cc2d985d70d3e 0x19741f48a6d09ba 0x1ba45cd838504f6)) (q (w 0xedc4208645150e 0x29c00f8b0f0722 0x131c20789d10302 0x10a402184c91036) (w 0xa5a039c7fb07fe 0x17244f445d78372 0x1fec0758765097a 0x102c21082bf0046)))))))) (q (q (q (q (q (q (q (w 0x210625b80348cbb 0x276c03984630f55 0x274615f81210046 0x2c6a507c18111d1) (w 0x10c3784a25816e 0x29ee1ff8a2f8852 0x318c1db8725179d 0x1ccc3d181810996)) (q (w 0x1e9c5d8860f105e 0x10842058a7b0886 0x3ac09084bd0b92 0x1c961ff84290086) (w 0x110c399806f0269 0x191463181790302 0x3dc4f180b7018a 0x1724210840b0e4a))) (q (q (w 0x116c22c80eb097a 0x1fec021846108c6 0x1cc32e83ff0852 0xafc090802313b6) (w 0x2ec4399407393a2 0x1724210840b0886 0xafc3fd80eb097a 0x8c4ed8073141e)) (q (w 0x1d9c39187ca80e7 0x87e0a2821e857f 0x329a32ec8bd0be5 0x2652392c0230dfa) (w 0x27a24cac3ff0242 0x27462e484210816 0x3ac00684b3043d 0x3ac099806700da)))) (q (q (q (w 0x27440c480d908b2 0x1d944ca87fb01d6 0x32f24cac0230e4a 0xb5c25149d188b2) (w 0x278e0108cda93b7 0x1e824f4c5c50f99 0x22bc58d4a7b80e6 0x2bb609086f0953f)) (q (w 0x842f384ef19b5 0xa5420985ab04fe 0x3412598c3ff0522 0x18410682050132) (w 0x1c241db83c11012 0x33cc1478b1d19ae 0x195433f8aed04f6 0x29c06286430c8a))) (q (q (w 0x4841ff82d71662 0x6bc147420d8086 0xb3c35143c185aa 0x30c37846559012) (w 0x10a4384c0430de3 0x122412482f495db 0x29ec10b87248493 0x61604c818485eb)) (q (w 0x92630884b30491 0x15fc5be830b1199 0x83412487aa8aff 0xffc214818901d6) (w 0x8c17a87fb14f6 0x1eb43928073132a 0x331c4d589b28047 0x132437a8b5c80e7))))) (q (q (q (q (w 0x21c04e420d82fe 0xc2c12883468493 0x233c4c8820085eb 0x742392c2270deb) (w 0x2de44e48991845e 0x30541db8384932b 0x30426589cd173e 0x312a4d5c4990246)) (q (w 0x1d7253dc49908c6 0x1d1c3a58a7b1426 0x12643fd80b71356 0x29ee1ff8023118a) (w 0x1eaa5bbc8850f31 0x34418c4b7d910a 0x1e243d5877511a6 0x1d9453d8b3916fa))) (q (q (w 0x1bf601184990dfa 0x240c166840d132d 0x1d543ac853d130a 0x1d4c67e872304e2) (w 0x280416e4997816e 0x22a41b1854b09ca 0xb762e6840f11ae 0xbc43fb8cdf02bd)) (q (w 0x191401b82dd08b2 0x1ab436c86b70d8a 0x127c24e83ff0daa 0x30405d80b7185a) (w 0x1bf42e68997031a 0x17143c942dd8046 0x2ec0608c4f1403 0xb743a587731926)))) (q (q (q (w 0x265a53dc02307fe 0x6dc0af49978b9a 0x31d4391879096fb 0x2c8c02285af055e) (w 0x24cc05d80c1066e 0x324c16e874b01ea 0x127c1ff80b714f6 0xb7601185cd185a)) (q (w 0x6e453dc31d036d 0x1164178829f02be 0x2e560c683ff0822 0xc740ba804f02e5) (w 0x124400685d714f6 0x63406880e305e2 0x313a027c2dd172a 0x152c5ce8793050a))) (q (q (w 0x179c11385c50bba 0xd7c14c82cd05f6 0x17341ff87230f22 0xbec2eb8200850b) (w 0xacc198832d865a 0x38c00681d90232 0x196c3b9828501a2 0x1044649804f0e96)) (q (w 0x30b41ff82dd0826 0x57a027c0230b9a 0x13c3b2428594f6 0xec4139807e809f) (w 0xc74142815b069a 0xa7c0dc81bd14f6 0x2ddc05b8b8a850b 0x284c41242dd816e)))))) (q (q (q (q (q (w 0x86631582188763 0x14122ebc7530eba 0x74c63f81130e4e 0xa6417989170f0a) (w 0xec42eb865b104b 0x216c05982ca8763 0x31f417981bd001a 0x1f4c50b88730646)) (q (w 0x8643c24a138ef6 0x206c1268c24942f 0x8644c787eb0c82 0x940588504972b) (w 0x245c42d81d318fe 0x285c10c8b9505c6 0xb741d8818d1426 0x175c32d86fd009e))) (q (q (w 0x1bf402782dd031a 0x2c669482b2804b 0x1e2216ec1d91a05 0x27b43b74025804a) (w 0x172421080250ec6 0x9602784910dfa 0xab42ff83130789 0x335c647404f8556)) (q (w 0x265c06086450d76 0xefc3fd8043014e 0x8c21485cd0c06 0x1bb44cb42e387fe) (w 0x2092171c02305c6 0x33f42eb43c5816e 0xb8c1e285058dda 0x137a171c0250dfa)))) (q (q (q (w 0xaf42ee85b30a22 0x17343018ccd18f6 0x16cc2888bce857b 0x180c1df8c98878b) (w 0xf122ebc3ff0852 0x1b5415e85d7054a 0x10a43018043077e 0x1fec233845f0826)) (q (w 0xffc2e687f91036 0x72461c42a58046 0x1fec0758c6b136a 0x285c4c782190fd6) (w 0x8c1d8818d1426 0x9417182a50dfa 0x1bf417182a50a0a 0x74c52f4219804a))) (q (q (w 0x1fec18280eb0566 0x1dcc05b8b770ff2 0xb2c10042e38dda 0xacc00681d30166) (w 0x1fdc0dc813d05ba 0x221a059c885052e 0xbf4165c8bd027a 0x1e643fd80eb0166)) (q (w 0x1bb43b982e3054a 0x9401182190e96 0x2ce3158170804b 0x2242012c0250ec9) (w 0x6e459e81e5103e 0x364178829f037a 0x19c5694025804a 0x866080821e82e3))))) (q (q (q (q (w 0x4ca012c0250f11 0x42458c834d03c6 0x943b241e38646 0x87e134831c804b) (w 0x26ba152cab706ae 0xb8e17b82e710b6 0x167a1d8c62b054a 0x1db43b488230a6a)) (q (w 0xabc28b8bd0878b 0xdd2282c30d1732 0x74434b85d78da2 0x145c11980450bbb) (w 0xffc2168b99055e 0x145c11985dc8dfb 0xc343048be5077e 0x1fec1ff84290086))) (q (q (w 0x464006476f8046 0x10341af8c589047 0x152c0d9482587fe 0x104c27884f50182) (w 0x1f3468684dd104a 0xffc649868d0b8a 0xafc24f849d004a 0xb2a448c0230932)) (q (w 0x1c9c14c821b1a52 0x221444887d28597 0x1412448c0230932 0x30402286430d22) (w 0x196c0a989cb055e 0x22443bd830d01ea 0x8c24c80250ea6 0x2ec06083368a0b)))) (q (q (q (w 0x206c4128c869123 0x30b41ff8c93093a 0x1a82412c0230b9a 0x235c27285b30152) (w 0x7c20688c1140e 0x32272c6d50b9a 0x1dd408c81130e4e 0x63c4d48a5e8d43)) (q (w 0x1dd435085050922 0xb7469288868a0b 0xb2e165875c8d43 0x171448bc8850fc9) (w 0x265e44287dc931f 0x21324f6c3970ded 0xbec0af829f028e 0x1bf2426c18f1352))) (q (q (w 0x1bf6011830d093e 0x284e56a857718ed 0x1d3250bc2fb0539 0x141401286fd01ea) (w 0x63c4d4832c8a0b 0x1d2432882dd0232 0x2094209432d8ea6 0x1c142f3482587fe)) (q (w 0x24040df8aff059a 0x17341968825182a 0xe141ac84990922 0x127c24e881b072e) (w 0x8c1ff80b70826 0x206c1cb84990dee 0x2dc209849f093a 0x1d32196c02307fe))))))) (q (q (q (q (q (q (w 0x141405b832d0cb6 0x15cc302432d804a 0x30b41ff84e48a0b 0x2a450144e58b9a) (w 0x199c1ba40a9800a 0x2a40638001003a 0x10b409087230f46 0x127c35786cd0b9a)) (q (w 0x406340a9893a 0x139405480a701f6 0x30b424f849d07fe 0x324c33a866b0b9a) (w 0x8c012832d0242 0xafc084884c8153 0x13962e287a4857f 0xcdc0528109063d))) (q (q (w 0xafc1af84e506e2 0xffc21687751682 0x86400640a58312 0x4cc03682bf80ce) (w 0x11640c480a501d6 0x324c054881b0826 0x8c24c849107fe 0x4f458c40a5865a)) (q (w 0x1dd2333c1d30153 0x294344c7ab0d12 0x22f457f40a5865a 0x20963eb87e50e0b) (w 0x29619680d90149 0x62422c82bf0265 0x3c1ff801f081e 0xc7e0b8831e857f)))) (q (q (q (w 0xafe07582bf171d 0xd140bc81710019 0x1e8c57c8aa1059a 0xe1419b800f06be) (w 0xafc40d8413072e 0xc344e4849107fe 0x29401286fd01f2 0x8c24e849f065a)) (q (w 0x2922052c32d01b2 0x3ec187866f19ae 0x10c51085cd0ff2 0x8c3fd83ff0852) (w 0x13943d5836d057f 0xffc2148775110a 0xcb63fd80a70242 0xcb237ec7230f45))) (q (q (w 0x326a196c025014a 0x1bf41af868908be 0x104c1cb83ff0852 0x1fec1ff832d1036) (w 0xcb606c8023014a 0x117c1c280c11829 0x103c2e68c2d057e 0x1fec1ff8413014e)) (q (w 0x10a442183bf0046 0x13c215fc02307fe 0x1c3426e8cab13f2 0x265c369836d05c2) (w 0x30444889171922 0x288439182cb0b8a 0x103c214804301d6 0xffc20980a7016e))))) (q (q (q (q (w 0x13742ef42e18ff6 0x11b45cd8d450bbf 0x1b4c37d8cab18ba 0x1e1406088911922) (w 0xb8405b83ff0e92 0xcb421480431442 0xffc20980a7081e 0x29415f80230ff6)) (q (w 0xb2c3a442e1804a 0x2dc15f82e11356 0x29421487fb0826 0xcb4011802507fe) (w 0x29c2068a48857f 0x16cc0568c688597 0x206c22f8bcf0a22 0x30b418783bf0596))) (q (q (w 0x28842e687f91086 0x1fec1ff84290086 0x3432165c023004a 0x265c1b684dd169e) (w 0xb861ff8723131e 0x33e417088850f09 0x7c20680b70086 0x8c3fd83ff0852)) (q (w 0x2884053801f1922 0x1fec1ff84290086 0xafc1658023004a 0x2a2444342e1814a) (w 0x17143eb87e5104a 0x1d5417f8afe8d13 0x85237ec35f0eba 0xa1c4fe870f0a9a)))) (q (q (q (w 0x217c4b585110b66 0xc3c19e833f0ba6 0x1bf40968cc50dee 0x8400d868906da) (w 0x28841ff801506be 0x11b210ac39708b2 0x324436986fb1956 0x10a40218a21066e)) (q (w 0x8543ba428787fe 0xcb407583ff0852 0xb8440d8397050e 0x9405287fb0596) (w 0x1bda10ac2bf0046 0xa1e1b6896b0ba6 0x1fec10a80ef0e99 0x1a10ac0a5065a))) (q (q (w 0xb2e1ff8cdb0c9e 0x543a6817f0259 0x8543a680ef0596 0x10c19682bf05c2) (w 0x2943fd83ff0852 0x94052876f004a 0x5fc66740258eca 0x2961ff8429041a)) (q (w 0x8360eb81dd0e01 0x256a10ac1950761 0x104c15fc0b70312 0xb2e22c849107fe) (w 0x103a170c0b710b1 0xa3a165c3ff0596 0x163c1a1432d841e 0x179c4ab8c290c0a)))))) (q (q (q (q (q (w 0x212a19fc5cd05ae 0x2f2c1a1454d9852 0x30c3a6464f8c0a 0xb2c01283ff0826) (w 0xfb426b42cb8eea 0x236a37ec6270d13 0x17143c987018c66 0x4f432382008e1b)) (q (w 0x25bc0db81728c8f 0x6da426c323104b 0x189c3cc41b792de 0x13bc50948598c66) (w 0x181432785e7052a 0xc1410182d7067e 0x4340ec80a90f12 0x35c065800d10e6))) (q (q (w 0x103422c85cd12b6 0x9437b8195072e 0x1c5c36a84990922 0xb2c24f83970d5e) (w 0xd0a054c023093a 0x78c3c4491793ea 0x206c16682d7016e 0x78e01280231152)) (q (w 0x1eac40d8cd9057d 0x1264248819503c6 0x2cc2054c0a90046 0xdc439878f05ae) (w 0x62458d80b7115e 0x942e484210816 0x8c24c80a90212 0x127c24e89ec83c7)))) (q (q (q (w 0x28d215fc0230932 0x78c15f881b016e 0x108420580a90212 0x239a054c2cb0b92) (w 0x21ce31981e384ea 0x2092054c0a90ee9 0x316c01248259352 0x256e3a680230932)) (q (w 0x44c4ad8cf706c5 0x30b435686c50232 0x8c24e849f0b9a 0x83c0108d3492b7) (w 0x263e16b85e7052a 0x21364d4884d0e95 0x1f844cbc5730b29 0x171458589f50e1a))) (q (q (w 0xb4c2f185af173a 0x109c2518c0705b6 0xd8c64580010042 0x12444ad884d18b6) (w 0x1ab436286990932 0x263c24e849f185a 0x1734649868d081a 0x8c01282cb0152)) (q (w 0x3ac41246c5831e 0xc8c0c68c5b1916 0x263c362878f0ea6 0x2a424c8491081a) (w 0x324c34680250b9a 0x1d62362c2cb0046 0x3140c78701136e 0x235c47987530e96))))) (q (q (q (w 0xa243628d1b1036 0xb2c24f849d0932 0x8c2e685db0152 0xb2a362c3ff004a) (w 0x1d32362c6c5057e 0x2a436283ff1a36 0x18cc5b446c5804a 0x1a8c4fa89970f02)) (q (w 0x1dcc16d82d30bc6 0x173464589db0946 0xe5c37b86d5031e 0x344468d8c5b08b2) (w 0x2a4362877b0e92 0x17241ff84210816 0x126424880250512 0xb2c011849f093a))) (q (q (w 0x3143228cd68153 0xb2e209840f017a 0x1ae415e898f0629 0x335c35786d50d0e) (w 0x1734616840d08be 0x210c1df82cb046e 0xaf61ff84290086 0x333405e80c511d9)) (q (w 0xaf4454841110ee 0x10a44218043046e 0xffc2e687f90ff6 0xaf605480250046) (w 0x76c3c980b30fc9 0x1eac03987888947 0xe7 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1992356458997280194564),(5,1026939476591943827),(17,567520080482197589),(18,544992735355641908),(23,18135842856281024290144260),(26,9408979020803647176885),(39,5963342888958583392891660990070790),(40,113260906021007),(41,126457663250575),(43,126457663250599),(49,118757524643975),(52,720660063086321797),(53,9799082121),(57,9445557212442096795712),(58,562985691710447648),(62,95117554851974),(71,4612194982366663966756),(74,5476443726140886613743508215889926),(82,29319919505400516070023191),(84,4464580492431599509558),(85,155037179535383),(88,104465886920836),(89,139103321989303),(106,38388006931716396070641746),(112,117110941851801),(129,100615582834820),(134,104465886814343),(138,14429618323),(139,118209782145156),(146,127008962543797),(156,972885831676248197),(158,12819292332),(169,391859901523484697),(176,1004423675800354956),(181,1067474069577007252),(184,87971199090823),(194,5841571674519511303465231395684360),(219,869299193365397659),(225,12148121733),(226,1085495068914524333),(227,15369412741),(239,855784546259615879),(241,17181843649),(253,220455974060076),(262,9335092953768443248788),(266,139103321989273),(267,140202833289280),(268,8191345248616261517459),(269,12148121748),(270,9445872508401712857269),(271,12953575601),(273,8781695141206178611372),(274,76473450268042321884119185),(280,30239925592079),(282,1153054008711544992),(287,10268893333),(288,563003834994483255),(292,7674633752568625463432),(297,2271852729299684337512623165022254),(305,17181450385),(311,1787959290313760772),(312,1085491218207908000),(316,9445818439365111021713),(322,869298094323531924),(323,21104009731681974550029777019897217095),(337,4501446951832817950759),(338,1153027620096704665),(350,4612231011162743545910),(351,307045703586168311136834461765),(354,84023517582450822507331602),(356,628940642424331266672850813070),(357,37782068178787747295043590),(366,12752183431),(368,84122706968597),(369,1153060607928836285),(370,6457081081462845964424),(378,508942495712141344),(381,12685058222),(385,9298023808193998979227),(396,106115154198660),(398,12953575596),(399,720660063086346386),(402,140202833617079),(403,495453140528439366),(406,490925348289396781),(411,224851335888900),(415,14905541237437054328885),(434,1044961021926867077),(444,117661570228361),(450,224306412503116),(468,1026939476591673476),(471,1080994217999442092),(472,1139534413736181913),(480,454899300049502253),(482,633897237842002339431340343348),(483,69824827482127),(484,38387453479846891496267846),(488,8191295734861366821014),(503,123709689569425),(507,8892253978219376681096),(516,14351972260597132320786),(525,9445872508948650041518),(551,14757823148216879308818),(552,17114603713),(554,9371954918370892693659),(574,140754468692149),(575,123709890928846),(578,139103322218702),(593,8301859083718650282048),(602,16980336855),(603,17114587340),(605,45633759518740),(620,9445746397715736297553),(623,222108194734179),(626,1499238),(633,468429893160902701),(642,572024230469156911),(678,14905541237436853002284),(681,307042983687456031321362907180),(682,13429788191944442781740),(685,1153060609002741965),(690,1135039063399170237),(691,633901471333153050184327233708),(703,906210194015852816455990435893),(712,4575283472122811891761),(747,1824013929413140486),(748,14905536733288342437946),(750,3763487110843433541638),(751,3837386693624248025165),(765,1000293939306824141793743487026),(783,83019436843093),(799,213856219611140),(800,869298094457880736),(801,216055242866692),(802,218254266122244),(803,8191178623127905370262),(804,213858904293420),(805,222652312633348),(806,3318039),(807,7423676388582859890083266424193084),(808,12147925126),(810,8194341087530132076144479734743046),(811,3252489),(812,3350793),(813,391859900516605972),(814,1153060607593193646),(815,3318031),(816,3350799),(818,3252501),(819,100617059401881),(820,3318037),(821,3350805),(823,3252503),(825,3320765255823988736044),(826,3350807),(827,3186971),(829,3318043),(830,3350811),(834,3219749),(835,3252517),(836,77380144799411771899764896),(838,3350821),(839,3186983),(841,3252519),(842,1805973140476846086),(844,3350823),(845,216057927548972),(846,14646976032994075500562),(847,217707194990636),(848,104465886994564),(849,222105241501740),(850,224854020571180),(854,213861052039244),(855,216060075294796),(856,220458121805900),(857,2361457992901419450412),(858,4575080794195117850668),(864,3350847),(865,9445872508950864920789),(867,3252549),(868,33853944789819434383802372),(871,3252551),(872,3318087),(874,222657145061452),(875,14647120165776485146642),(876,217709342736460),(877,563017029805154349),(878,15052948535398095282194),(879,218259904036963),(880,4132476041012858945552),(882,3285329),(883,3318097),(885,224307217989731),(886,423386199433338905),(887,15053110685878018850874),(888,3136189716049103593478),(890,9335043388884110278804),(891,4575224926977527496780),(892,3318109),(894,76473450434700800018735264),(896,1085491218207924384),(897,3318111),(898,139103590326446),(900,3136266277794537988117),(901,11678351515),(905,2271899776764091374508365482336317),(906,200664764760108),(909,1153060608734363821),(910,9445872508401713119436),(913,15369412756),(914,9335043387783793246255),(915,12147916933),(916,8855464076159304409142),(917,125352446664809),(918,1080990362527146085),(929,140754468700334),(951,36573843389496063555018807),(1017,463924093772251215),(1018,8855473083358559150134),(1019,12617949317),(1020,69827377741886),(1021,51682885672982),(1022,563009333223923780),(1023,69825297276990),(1024,382838957635182617),(1025,382838957366747161),(1026,382835107532316694),(1027,1747451633954234372),(1028,30225359338372845508116486),(1029,391843406298685460),(1030,572024230469492798),(1031,77380144799411771899838671),(1032,67624126308374),(1033,15101321420),(1034,51682885394454),(1035,117107988676740),(1036,34088551882774),(1038,84122774159492),(1039,10268893316),(1040,84122774151309),(1041,100615448576132),(1043,1013428673683046536),(1044,119305065365528),(1045,119305065463832),(1046,1148557007965921468),(1047,1153060609002873052),(1048,192970331111500),(1049,1148557007965921461),(1050,140200551858348),(1051,119307280056404),(1052,119307280056406),(1053,54432134520902),(1054,106115690905654),(1055,140200014823574),(1056,9408979020803512828085),(1057,69827377872990),(1058,572017632124526614),(1059,1153054008711561404),(1060,47834460618772),(1061,69827377872958),(1063,572024229194113079),(1064,572025878461554743),(1065,1148557008301686972),(1066,8412724170455587283040),(1067,855768601864618126),(1068,1157557610485874752),(1069,12953534641),(1070,30240126828564),(1071,69826371084375),(1072,2951681734118866010120),(1073,141304224751742),(1074,117108257234996),(1075,9445872508951536083125),(1076,2039894),(1077,117110606307475),(1078,1139534415548391605),(1079,1153061705292841113),(1080,9335043388883304874129),(1081,16175079617),(1082,140754468700341),(1084,572019281996005438),(1085,139102718173332),(1086,1153060609002676412),(1087,8855464059666629992472),(1088,10067542163),(1089,14295687315),(1090,16980025492),(1091,104465886994582),(1092,9297843613625530097688),(1093,1139543209829433504),(1094,1013428677844189334),(1095,69825498669118),(1096,1842018978516606982),(1097,77380587521269540660576461),(1098,46733808001044),(1099,9445881507353825247385),(1100,140754468741294),(1101,1044941228570157192),(1102,572008835561537558),(1103,118207768879236),(1104,1153060605781213344),(1105,1153060609002578073),(1106,959350843269759108),(1107,117108257235078),(1108,69827377725500),(1109,571992890495352870),(1110,84122639843460),(1111,10268876934),(1112,972865490711019653),(1113,1135039063399112876),(1114,201766424133708),(1115,33854018585810625662386222),(1116,572008834085085206),(1117,3320765255821304053764),(1118,139100905971886),(1119,32989040255012),(1120,3689754181594427990020),(1121,37783101313563761207377956),(1122,572010484829143110),(1123,14429888659),(1124,571992890495336480),(1125,3837386668333064380454),(1126,34088551882790),(1127,16980091054),(1128,12617949331),(1129,16980025477),(1130,51682885673030),(1131,69827377856604),(1132,571992890495377446),(1133,1153054008711504032),(1134,4685909894469454929945),(1135,8855464076159572877366),(1136,4685909891719534927897),(1137,563017031214440493),(1138,38388007008284184792236081),(1139,17181450416),(1140,508960090515308561),(1141,114905475416096),(1142,2140029502323630850052),(1143,140750441922748),(1144,131956697178221),(1146,201764276387884),(1147,83015275585556),(1148,563017029805252677),(1149,127006076666023),(1150,477901680581208801499799199793),(1151,382836208453320729),(1152,125350030385157),(1153,563017031214735452),(1154,869299194304921745),(1155,130306356584580),(1156,67623992074260),(1157,4612100396326712680473),(1158,32989040254996),(1159,562985691240636436),(1160,563009333223923732),(1161,563009333559468052),(1162,554002134774620228),(1163,4686022469615054454831),(1164,68725651431484),(1165,563000536661000252),(1166,14899970267),(1167,17114562779),(1168,382835108740366361),(1169,141304224751728),(1170,81073589989720068),(1171,79172421296209),(1172,8117414157133011886213),(1173,12752224443),(1174,1139538264442904740),(1175,108307600261140),(1176,69825297104947),(1177,391858252256043033),(1178,572010484829167686),(1179,572025879736918108),(1180,4612122915425703338009),(1181,563003286044188704),(1182,314473646348514927369418973228),(1183,30240126844950),(1184,139103053717710),(1185,391851654179504153),(1186,47833453846550),(1187,238708374114467845),(1188,106115624304816),(1189,990895282853150867),(1190,563000534983155732),(1191,1040437078246555702),(1192,594278926303732227210487120008),(1193,118757994471572),(1194,33854018585804027250196524),(1195,563017031214342189),(1196,84122438541446),(1198,968391031027835033),(1199,436899746759057425),(1200,572025878663045180),(1201,1143983031339098172),(1202,1153058409375604889),(1203,4058752127208035762198),(1204,936844940499099784),(1205,572024230469492830),(1206,8117414164280642797713),(1207,12953559214),(1208,129757741350981),(1209,495453140528439334),(1210,103366240927781),(1211,38387490413869084560539692),(1212,468430991934283783),(1213,1153027619761291424),(1214,4685981958661636407358),(1215,77380144799411771631329440),(1216,9445746394417134698656),(1217,77380144799408473029337248),(1218,563017031214735420),(1219,972865490711134341),(1220,103366241058969),(1221,140754602934465),(1222,140754468438109),(1224,1324114369768120326),(1225,1153060609002873020),(1226,10847144930335655092230),(1227,4685981960860726591535),(1228,77380587521266241387331744),(1229,247607655189311302961954177030),(1230,3136320334185749331972),(1231,8191210148874247389329),(1232,55313890842610679671480414),(1233,382843355748802580),(1234,4685981960860727042096),(1235,132506520682669),(1236,999899734335553686),(1238,544992186539229222),(1239,1153045212618424492),(1240,1139534415280119956),(1241,139101174472878),(1242,106115154362518),(1244,1076490610653593648),(1245,869298093987987519),(1246,1837530776884428881),(1247,127008962543780),(1248,212944427136656475319624056836),(1249,3173083187703512612868),(1250,37480722248671019093557292),(1251,490942942623146004),(1252,47832917008403),(1253,34088551653395),(1254,572010485097603104),(1255,391851654649405465),(1256,1148557009375109213),(1257,4575067281746565644332),(1258,139102718173365),(1259,572019281996062790),(1260,69822679752751),(1262,123617351082568498106777646),(1263,6494033124651959386247),(1264,508960089911697440),(1265,247613700556319662654749818886),(1266,4685981960860727042128),(1267,572025879736918076),(1268,123157584068704),(1269,309515236361306589134762164230),(1270,4575224926977527496773),(1271,4648867771589467684908),(1272,4648867771589669011500),(1273,68725651243067),(1274,69827176046639),(1275,69825296998447),(1276,37480832969669508069965873),(1277,68726255427661),(1279,30239858483222),(1280,105565398024256),(1282,8855247886883912065045),(1283,68725651284027),(1284,468430992672219143),(1285,468430992873758767),(1286,544994935452770340),(1287,508960090515578897),(1288,3837386691975785865248),(1290,486445941273698372),(1291,99517480599700),(1292,1513271053555212304),(1293,9482446177196128600118),(1294,468429892825489444),(1295,2515249074903823188992562502352900),(1296,69825297129531),(1297,1157494381789184064),(1298,614085967227608350223638904853),(1299,468430992873545735),(1300,140754468700269),(1301,572024229395554336),(1302,572025876515348512),(1303,1906761930002791852081350944415765),(1304,4612172464368527114300),(1305,108312969494662),(1306,74961665921338909469622420),(1307,120960574849205),(1308,972895727079120967),(1309,572024229395554366),(1310,69826370846779),(1311,1824027674583752780),(1312,995412625301930000),(1313,1148557009375428796),(1314,68725181653069),(1315,33853944789827131569438764),(1317,571992890025566240),(1318,14757962747159199006766),(1319,314465183056012789434441646124),(1320,50583642480708),(1321,1783495277937418316),(1322,1080987069898653895),(1323,563003284902903825),(1324,9297978721614351212598),(1325,106115020128404),(1326,68726725247067),(1328,14295670958),(1329,31435871794158843363450912),(1330,549493036985049138),(1331,16174760113),(1332,1468220762757849127),(1333,9445872508952005894364),(1334,463906499438460975),(1335,2089231806845254059076751080964100),(1336,468430992672694351),(1337,292766964148076561),(1338,720660063086346256),(1339,563017030878896181),(1340,88859811269309688327757847),(1341,869298093719552155),(1342,572025879736934494),(1343,4686036006804967432240),(1344,4612194980716792520757),(1345,7969808679346279424133),(1346,972865490711019655),(1347,3689691126247949647876),(1349,140204712829121),(1350,572019281391935567),(1351,1013430876867567764),(1352,508966138433806372),(1353,563000535318634528),(1354,52232909922324),(1355,120960776315013),(1356,118757994471557),(1357,436884899660742676),(1358,1153061708514443439),(1359,614085967227608350223638904966),(1361,8302034753247350358097),(1362,1153060608667254977),(1363,140203907358873),(1364,972883632652992660),(1365,140754468700353),(1366,1153061708514320574),(1367,139104060350652),(1368,1148557008569901229),(1369,1787984030600568836),(1370,139104932864181),(1372,84122707067025),(1373,1139547610023633044),(1374,4612122903329531928601),(1375,1121523865665151129),(1376,1153027618216861745),(1377,4612068860133533720601),(1378,1139543212447015076),(1379,1153045214564942040),(1380,4686035998007800373303),(1381,139102718173337),(1382,139102651064473),(1383,869298093988085920),(1384,549493036112338997),(1386,572025879736934462),(1387,140204712665241),(1388,9445818463007429755073),(1389,1139534415481462938),(1390,571992890830938160),(1391,1148541614803345562),(1392,571992890495352854),(1393,571992890495377430),(1394,4685864843627626668057),(1395,572025878730129458),(1396,77380144848956864620781744),(1397,1062977070777794597),(1398,232759024658543927256024277013),(1399,1067415241073754160),(1400,1148557009375502556),(1401,1148557009039925461),(1402,117110136406169),(1403,1013428673683046548),(1404,125906229338259),(1405,423386197419933718),(1406,17114300603),(1407,15369470133),(1408,8486529173794392449040),(1409,132506654728328),(1410,47834460635158),(1411,1837528577726980174),(1412,38386715538020300621275180),(1413,88859885128367218314625030),(1414,139104060407982),(1415,1842018980395655174),(1416,563003285440069692),(1417,423386197889835033),(1418,1153060607593275566),(1419,2535603286540910613948541442342918),(1420,104465886920857),(1421,614085967227608350223638904980),(1422,230282539526668469289428901894),(1423,3689610048812018343940),(1424,563000534513369133),(1425,391858251249369095),(1426,1468229559052197894),(1427,4685909891719199383574),(1428,572017632325853246),(1429,14295670917),(1430,12282355862),(1431,3006791),(1433,9334561465236040720401),(1434,125358017388679),(1435,572025879535558743),(1436,563003285574426644),(1437,960679253549839124742575448108),(1439,125907034923189),(1441,1085494515601817736),(1442,3468379737510098706453),(1443,72544293960510362747142292),(1444,279803768650400330518922051588),(1445,936844940499165329),(1446,9445746396616225054880),(1447,572011034853392434),(1448,12839492372788973043793),(1449,8191210153272293834887),(1450,4685909891720273322016),(1451,972865490711117957),(1452,1139534415213011092),(1453,544992186538844167),(1454,1837521980522930254),(1455,140754468643004),(1456,140754468642997),(1457,633901773527669423098173849748),(1458,454892702778163205),(1459,121501739794452),(1460,5192910944804581875748044407046296),(1461,33539064520742),(1462,84122438541444),(1463,391843405828882440),(1464,9445872508950931742893),(1465,423386199231766547),(1466,255042852133805447216663412740),(1468,47832447107091),(1469,563017029335531597),(1470,8117436691626507632788),(1471,626470203840285489743847915665),(1472,7969961813278951940243),(1473,8301994206003068993669),(1474,1153027620231135392),(1475,131956697145449),(1476,84122774061188),(1477,12953493652),(1478,131947905556497),(1480,9445818456959444689056),(1481,508963937866604583),(1483,8302034716959037333646),(1484,572017629976780822),(1485,3763487110841554223108),(1486,38386900045993434027507756),(1487,53332622811168),(1488,572025878327337013),(1489,1044935730676310151),(1490,3763342978061292322820),(1491,8486529194685113376822),(1492,191870819483724),(1493,37480131907821365780660300),(1494,136899398647832),(1497,2140065532221906542598),(1498,572017631654699070),(1499,972865490711134343),(1500,7969714099905612628100),(1501,1031430429688053932),(1502,572013781216305199),(1503,3542193746401240399948),(1504,8191327264457878585478),(1505,314474552341826793549437788213),(1506,4686022496006420889679),(1507,1918569482702643314692),(1508,1783478785128718412),(1509,13503521126143398363185),(1510,391847256133115929),(1511,3763541157889266212870),(1512,1324119320187691014),(1513,382835107062530056),(1514,309519165997544756920166334510),(1515,1071984270166507591),(1516,423386197419933721),(1517,391843405828792327),(1518,549493036447842323),(1519,87971199107205),(1520,423386199232012307),(1521,4685909891719199383577),(1522,572008833883758630),(1523,968361891083747464),(1524,1842007985816510510),(1525,1044934630493593733),(1526,4612122914324849532953),(1527,436884902143983641),(1528,68726725238869),(1529,69827377856572),(1530,4686036006804967137335),(1531,2576175538225075449395465706487852),(1532,34156176249234388490338350),(1533,17114986961677228093904426061900455940),(1534,2089231806845364757556692634509333),(1535,454892702778204165),(1536,222852783928994738480156295172),(1537,68723436593188),(1538,572024229798355023),(1542,69826370871355),(1543,68726725271643),(1545,15053106176229332729888),(1546,1842020078028251140),(1547,68726724976693),(1548,27203708975711765798461486),(1549,563012080190865453),(1550,108307734503444),(1551,76473708684609833808363668),(1552,5192910944804581848725343641469021),(1553,3763397025106856566790),(1555,4612235519711716900941),(1556,1819524072808636460),(1558,563017029469773901),(1559,1416234809803246058619917554695154723790725143),(1560,139104060448961),(1561,91813382119446),(1563,554003234286264358),(1564,4685981958661636603942),(1565,309514329703916443748513726508),(1566,240189082819664412155060797484),(1567,14610114074992051601452),(1568,468430992672546863),(1570,4169432579004164341805),(1571,508963938873499696),(1572,508942496181723153),(1574,441403896880578610),(1575,123616465476733266517180420),(1576,8265010639262475616277),(1577,122106193749516061940129836),(1578,572025878461669447),(1579,572025877991931983),(1582,1567320846489067599),(1583,98531217857769513719308294),(1584,68725584339004),(1586,563017030409134125),(1590,240188478356786131135161884676),(1593,626472621581253276056335949976),(1596,4501469469831491633191),(1600,4501505510174120886311),(1601,572024230267854903),(1602,3689691126247949672454),(1605,3689740674640413638676),(1606,4685936904520669257750),(1609,15053115190025522962517),(1611,454899300049461268),(1617,1499262),(1618,1032246),(1619,2089014),(1620,4501505510174121058354),(1621,6612379995671306050116424070217734),(1622,16980025497),(1623,68726725025851),(1625,441397847553171511),(1626,16617317571325542482079106699482030086),(1627,4095636601008636354566),(1632,1837538475210555468),(1633,15053115172981817532478),(1634,314474250221092894978391728190),(1635,1153027620096893088),(1636,980486899120903332527761449013),(1637,7305658333200229924999),(1638,69825297096763),(1640,125352782102582),(1641,3763586205431351590988),(1642,9482765964655509372982),(1643,1783494178157273166),(1644,16980353120),(1645,30226281806164425760096260),(1646,15053110685878018875453),(1649,140202765713462),(1652,1010193228048634083570570797104),(1653,123153758814262),(1655,42540326452410889806135926146932146200),(1658,3689754181594427990037),(1659,9798991877),(1660,1992356458997481521156),(1661,7969714099905478312068),(1663,869299194304921649),(1664,70126147015732345095528584),(1667,14905261980171605827628),(1672,6715425574331791884309),(1675,15089828512194930057237),(1676,1153061705292939424),(1677,414377900465627161),(1679,12953559217),(1680,1819489987679658030),(1681,391858251249393671),(1683,132506520682677),(1684,12282159236),(1685,8264952076524132671509),(1686,98961750958101),(1687,563009333223759925),(1689,67623992074276),(1691,563000534983155748),(1692,37782953708079374922121269),(1695,1139543212245418148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716915,get4 s2716915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104a003c043000d 0x941ff87fb15da 0x9fc65545e38152 0x193436886d501f6) (w 0xb543d28c2906da 0xc141598b1d03b6 0x48425e8397198a 0xffc214804301d6)) (q (w 0x1cc31587888d8b 0x6a43c440738f56 0x1fec07586c500e6 0xaf405480250046) (w 0xcf414a40738bc6 0x321466d812d0042 0x10341ff8c2f01de 0x204a362c043072e))) (q (q (w 0x63c1668cef10fa 0x1d743ac8b1d0c4e 0x10842058cc50d8a 0x12f41cb84590b92) (w 0x31741ba470d8086 0x2ecc36886f91872 0x1b1458e82d51852 0x2884662870d061e)) (q (w 0x12f41cb80250046 0x1fec1ff84290086 0x216446d470d8152 0x1e2405987eb031e) (w 0x175410186a48fc3 0x181c66182010ae6 0xc1418d83210c12 0xa1c2518a010566)))) (q (q (q (w 0x12f41cb80230fc2 0xffc21487fb01d6 0xe1411789dc850f 0x21e41b68c3912d6) (w 0x178c1cb80231402 0xc6e05483ff0852 0x1a6c251c6b90629 0x2a438682868fc3)) (q (w 0x1ce03985e3057a 0x1f32143c1b50525 0x25dc304470d8996 0xb5458e481b9852) (w 0x206e1cb86d51036 0xc140c4810d153d 0x1084205845b198a 0xdb440d48258b92))) (q (q (w 0x76c386481b8086 0xc1414882b3067a 0xefc30186090b56 0x209440d8bcf076e) (w 0x4841cb840d1442 0x228a386c04301d6 0x1eac3d388258c52 0x2684272484d8f12)) (q (w 0x3ac214870d109a 0x9401183ff0ff6 0x1cc2f182bd0152 0x1d4c3628cc48e1b) (w 0xcf458e46c5872e 0xedc1df84cb0c12 0x116c052881b179e 0x10c1cb8a210d8a))))) (q (q (q (q (w 0x2963fd83ff0852 0x1b1613a862911cd 0x2943d587a70f12 0x1cc38680250bc6) (w 0x206e01180a9057a 0xd541a689b30c69 0x5e4182824d110e 0xefc26586090b2e)) (q (w 0xc6c4d08bcf076e 0x1e8422d881b0b1a 0xaf42fc85c9014a 0x10a402180eb072e) (w 0x1c3401287fb07fe 0x8c05485e300e6 0x73c34986d880e7 0x1ce0398774814b))) (q (q (w 0xefc2cb8ac10c11 0x28bc3fd42bd876e 0xffc2088d1b0152 0x6d2039c02500e6) (w 0x14541ba40a98416 0x1a5c2ff86d10b66 0x109c02782ad0556 0x6141a3404f893e)) (q (w 0x61618689d90462 0xc6e4cd82d50ca9 0x1840c281d10bbe 0xe7c34086530d22) (w 0x18fc321864b0726 0xb2c06286f70c8a 0x9ec18688d90826 0xafc5e18b1c873f)))) (q (q (q (w 0x3dc24f849d073e 0x9ec691804f085a 0x1cc1ff80250046 0x17345e18b16857f) (w 0x1b403f439f84f6 0x5ac0b182e11572 0x1eac3c48c3105f2 0x2dc0c486f7071e)) (q (w 0x22ea0b5c4bd08b2 0x104c14983970042 0x3dc15f839f02d6 0x127c027842d01d6) (w 0xffc691827b093a 0x12f403980250046 0x2f44304416b8242 0xaf416545df919a))) (q (q (w 0x21cc26787ab0f4e 0x1b400682190762 0x1e2455482e102e2 0xaf620980b70312) (w 0x191434f83131985 0x3334010820b066e 0xe5c58e8293099f 0x3dc15e85e3881a)) (q (w 0x23543b787fb01d6 0x348c13d812102d6 0x1cc012802307fe 0x102c639416b88b2) (w 0xe7c32ac75d057b 0x10b415f80f70e96 0x124424f804f02a6 0x9ec01185c90842)))))) (q (q (q (q (q (w 0x9403983ff1a46 0xefc165404f897a 0xe3c40941539086 0x31743ae86f7057a) (w 0x1b4c37d8cab02a6 0x172421084131a2e 0x12f41ff8d2304f6 0x1d2c07b85e311aa)) (q (w 0x1bb446a876f0ff6 0x348c13d816b009e 0x1cc012802307fe 0x54e24c87a0809f) (w 0x133a0b5c04f0046 0x104c1498291072e 0x81c04c42bf84f6 0x218414742118422))) (q (q (w 0x132c34f81830422 0xedc1e383130622 0x9ec2308b5d1986 0x34aa108c68111aa) (w 0x194c0308211146a 0x31468b86450c7e 0x3ac07b82bf016e 0x1bb446a876f0ff6)) (q (w 0x1084205804f02d6 0xffc69182890b92 0x13e03980250046 0x9ec18681850635) (w 0x6162fd859282d7 0x21343a986550e95 0xe441cc816b030a 0xe14030835b0736)))) (q (q (q (w 0x126424e849f1926 0x9ec2e484210922 0x345c2078d1b0046 0x194c32286810c96) (w 0x2f469180c50c7e 0x1cc1ff804f0822 0xc446644061804a 0x1eaa0b5c7f91152)) (q (w 0x62451a87890762 0x5841d9838c830b 0x30c417c84b10952 0x1d2c3ae82bd0912) (w 0x2dc20581850ea6 0xe1426e8b4e82c3 0xedc1c88b2506c6 0x3ac0b58161098e))) (q (q (w 0x18446a876f0ff6 0x345c32286cb0da6 0x103c20880bd018a 0x1724210804f1a36) (w 0x8c1ff8d2304f6 0x25ea011c073004a 0x2bda012ccc71a3e 0x110409b404f8212)) (q (w 0x8c3d440618342 0x634318802480e7 0x5ae10986b282c3 0x24b20c2c5bb00e5) (w 0x12643fd42118376 0xa161788284857b 0x7ca165cafd0401 0xd6c37b431b84c2))))) (q (q (q (q (w 0xe3425886fc8737 0x17bc1d384d6873f 0xec630884b30e3a 0xa121d9c17d0e81) (w 0x1944ef428581b2 0x133e313882e878f 0x178e2ab85350a01 0x5da2fdc2ff1311)) (q (w 0x8ec382423d847a 0xd32329c1ef03e6 0x5c45c446558346 0x65406c868180c2) (w 0x1bde22081951532 0x1c1629c862d0b95 0x240a37bc6f700e5 0x14e418d470d922a))) (q (q (w 0x1ccc0c084c88637 0xa1407587891572 0x6242318499057a 0xa1606c86f70f42) (w 0x1eb2165c2fb0595 0x1cc14286f78b6a 0x1dbe0368b6c850b 0x1402142c2850f55)) (q (w 0x241c28048139166 0x213623184109037 0x21e242cc0d9142d 0x22141424861861a) (w 0x17b4280428581b2 0x6fc329429f853e 0x320a329c76f0bdb 0x2fd43c448778ad6)))) (q (q (q (w 0x1e94451c7ab0f4e 0x1e8407a82bc9167 0x135c1fc87329177 0x5e40bd849102b2) (w 0x3d405b812710a2 0x9d417789ae82b3 0x1eac3d681590f12 0x16d431687750e9a)) (q (w 0x22ca0acc29b052e 0x5643ba87ad05e2 0x16dc2da8285030a 0x1eb20acc073052e) (w 0x5643ba874d1176 0xa1403981850b6a 0xbbe4fa899682b3 0x24cc1fcc0451735))) (q (q (w 0xa0c2d948b3855e 0xdb424e8385189e 0x3d41ff89330ff6 0x13d41ad835f0b9a) (w 0x1eac3d687a509ba 0xa140c287750e9a 0x16dc2da81590356 0x1bda0acc7a300e6)) (q (w 0x1e8407a88bb857a 0x18842e548db8e9a 0x6ac54848f38a72 0x24b615e87ac922b) (w 0x3d455a88bb0f41 0x1cc0c287750e9a 0x241a0acc159050a 0xc628185010062))))))) (q (q (q (q (q (q (w 0x22ee0df82858536 0x102c0ac89078a6e 0x9ac1e3415980e6 0x15bc0e5851a878f) (w 0x256e2a18bd48adf 0x1d8a0acc1590ec9 0x8cc302498985f2 0x26ae2448ac6931f)) (q (w 0x26be1b6849f0851 0x194a4dbc4410e09 0x182a329caf90a6a 0x299c2c281f10486) (w 0x90e14c82eb117a 0xd3c2f8855d0639 0x299c2c283c485d7 0x16342ed82ed119e))) (q (q (w 0xf16187891685db 0x26142d3853d09e1 0x1034148491785ae 0x14f416b89171a5e) (w 0x242453b491784f6 0x19c54249db85ae 0x2a6434080cb001a 0x265a340c4410312)) (q (w 0xb5c4f3499784a2 0x32c3b749dd82b2 0x684220813b00c2 0x11062b4852080c3) (w 0x1dd2413cb6d104d 0x3ac0ac85bb15c6 0x844d149df8f5a 0x1e9c5fa87a493fb)))) (q (q (q (w 0x266a500c5b70eea 0x344413d830d01f2 0x280e16b8289017a 0x284e06b80cb1771) (w 0x1e1c03088030ebd 0xb5c4ef85bb1402 0x1cc316861702b2 0x13bc69740618f56)) (q (w 0x118c16b8b11051e 0x6041f4462d84f6 0xab41de83f887d3 0xfe61ff842d0ff6) (w 0x277e3bd8ae30fa9 0x25843ef862d0f0d 0x185408489df05ae 0x1e92316c0eb02b2))) (q (q (w 0x245c3e745338a66 0xfe248bc77b0f96 0x2a043d3496184f6 0x1e8c4efc15908c6) (w 0x1843168109122e 0x2e82316c15900e6 0xb5c4b1491788c6 0x258e03087a102b2)) (q (w 0x1cec4afcb8d12bd 0x277c4a680b71572 0x1e84231815905ae 0x18431689630c2a) (w 0x1843d0462d80e6 0x5645f6874c8e77 0x18b63d5862d0e76 0x328a4b1c03b0a39))))) (q (q (q (q (w 0x16dc0f049df922e 0x1b40e081ef0636 0x18ec0838101001a 0x78218dc5370672) (w 0x7860f981ef0476 0x18b403085b50635 0x27aa030c18500e6 0x2f413d846306e2)) (q (w 0x2f44b0431b82b2 0x118c16b894d018a 0x1d244a6842d0636 0x18b427083ff00c2) (w 0x2fb4231818505ae 0x18607581590e76 0x1eb218dc9170f0d 0x1cca316c31b1592))) (q (q (w 0x253405b8ab912be 0x18ee231815905ae 0x18ea4afc1c90559 0x1d340ac862d0c2a) (w 0x61439d8bed00c2 0x1863d5807302b2 0x1856233845f0ce5 0x18403986310f11)) (q (w 0x12c4028462d8f42 0xd340b9816f04e6 0x26d4443896f036e 0x104a028c1a70646) (w 0xffc2d988ff09d2 0x6de2e6827b0186 0x26ea274c0610f11 0x8bc4f8463b859a)))) (q (q (q (w 0x25865e6873b855a 0x1eb24ddc7150aa1 0x280630c89eb8932 0x28be2e6896b0ead) (w 0x1864496c0eb1259 0x28d6316807309d2 0x2dc53a8b8d098d 0x292659c819308c6)) (q (w 0x1cc274862f1402 0x60c49d4a018c5a 0x19fc263849907c6 0x31415e80f90c86) (w 0x1d7c24c8b39017a 0x1e9c51a8a010e92 0x1840ac8463030a 0x13a431786190c5a))) (q (q (w 0x1eaa030c7ab00e6 0x18b40ac80611272 0x60e62f84c680c3 0x25ea1bcc3ed06f1) (w 0x26dc3a644e98326 0x200c3ba462d80e6 0x5642dd893985ae 0x1eac316878900e6)) (q (w 0x25ee34080728c5b 0x1d2457189dd1405 0x243c0ac87590ebe 0x1d660ac897b0e92) (w 0x1e243ac85b500e5 0x18b63d5862d030a 0x5623acc4b3158d 0x61431687891272)))))) (q (q (q (q (q (w 0x277c3d0462d8f56 0x24e6316878902b2 0x1bda18dc5b50635 0x1cc3d0831b1592) (w 0x1e2449c862d02b2 0x25bc68c431b8f56 0x14ce29985ca8c5b 0x2b9a49cc0231056)) (q (w 0x9ec26e86f707fe 0x24e43ba815900e6 0x24e603980610b76 0x1e92316c19f0c59) (w 0x9d4274497b8b6e 0x2b9c43787ac89d3 0x9d4274877504f6 0x13a64bd84dd07fe))) (q (q (w 0xd52437c56b166d 0x1eb4316832904ba 0x13a43d3819f10de 0x56449c874d12f6) (w 0xca6039831b00c2 0x1dd40db84510f59 0xc6c0ac87a102c2 0x30c426832900e6)) (q (w 0x5860ac83ff0652 0x6de18d806103c5 0x1e8c0f1c5370b95 0x18401183299056) (w 0x29220b0c16100e6 0x28bc24c85f9125a 0xc6c24c85b70f4e 0x1bdc0b081b700e6)))) (q (q (q (w 0xc14477416180e6 0x1dd440182cd179a 0x1cc18d80610b76 0x1863d5815902c2) (w 0x11020b0c37116e9 0x8420941b786d6 0x2e8a18dc29319b6 0x1a0a1a5c10d0696)) (q (w 0x116c0a1c1430cee 0x2bc16a82cf036a 0xa4c208800301ee 0xffc13d831b0522) (w 0xa4c16a81b486d7 0xe6c20844418522 0xd7c209439b8826 0x182428b85de89d3))) (q (q (w 0x10422efc8d9126a 0x30a2316c41313da 0xd7c63646778c96 0x23be1ff84130822) (w 0x11b42b886f918a5 0x9cc320446d93da 0x24e61838d06925b 0xbdc173831d1709)) (q (w 0x251a152c193054a 0xfcc1c642e780ba 0x268c4f1829485ef 0x277610586b49347) (w 0x1cc4efc6230f41 0x126443149e380c2 0x218e03989e300c2 0x248e030892300e5))))) (q (q (q (q (w 0x1e220c2c1850ee9 0x21844bd49e395c6 0x218c039892310c3 0x1843128789030a) (w 0x18430687ad00e6 0xd644df460d80e6 0x26ac69548638356 0x26ae47987a69247)) (q (w 0x6243d08cd909a9 0x124424c882b1246 0x183403082890046 0x32491c1590186) (w 0x1b403389ed9102 0x3ac3a680b705c2 0x248c0ac80c30ff6 0x48441589aa85c3))) (q (q (w 0x1d3403080730046 0x26ae2dd87749247 0x1cc0ac892315ca 0xcdc5ae84109247) (w 0x3dc07c83ff09d2 0xffc4d7836b057a 0x248c15e80f905c2 0x1cc4bd818502b2)) (q (w 0x248e12a8bb289d3 0x2b8c07a839b0651 0x8c1ff849f093a 0x183403080730bb6) (w 0x1860c2815905c2 0x1bb441588790a65 0x1834039802300c2 0x1860c2830d09d2)))) (q (q (q (w 0x614030849910c1 0x1ca030c07309d2 0xd42030c0610dee 0x634039c8e7043e) (w 0x1e2410fc2f9030b 0x66c171807285c3 0xca630682e085c7 0x2682039c19b00e5)) (q (w 0xb821cdc42b01d6 0x1ea4170c7890c4a 0x60c58786d289d3 0x1d320c1c3ff0822) (w 0x23ec0f542a5854a 0x2cfc0df821110b6 0x3dc51282be8a67 0x23143fd818301d6))) (q (q (w 0x1084205827b1646 0x2c6a15fc49907fe 0x108420580cb0c3e 0x1dd41a5800c8c3f) (w 0x67c54c82bf0c3e 0x102c22187a10932 0x18ac29182e10842 0xafe30987ad0eca)) (q (w 0x1d3415f8533170d 0x148c152862909d2 0x24ba15fc7a50652 0x18a43d342e1816e) (w 0x13a40118529054a 0x169c4b542a5857e 0x116c65b8602857f 0x10442d588c506ba)))))))) (q (q (q (q (q (q (q (w 0xffc424831b19b6 0x1fd429987288653 0x2a4401434b8a46 0x13b442440a991fe) (w 0x13b6011835d90ba 0x281432d85c51435 0x8c090852b0e5a 0x1bb424c8d2a8c3f)) (q (w 0x1dea430c1210cb6 0x180c285832913d2 0x3cc077831b0b56 0x8c1ff87fb0852) (w 0x2184696876502a6 0x13a415285db0c3e 0x54e10f862b0c52 0x171424c86ed1435))) (q (q (w 0x176c295872d0f9e 0x18a42748023054a 0x196a18dc21f0c56 0xca6376849918a2) (w 0x187e3ec85290fad 0xca41a58aff0b8a 0x8c15281530636 0x87c315862909d2)) (q (w 0x87c30987ac854b 0x54c17982a4843f 0x218c42e4153843e 0x30c276421f9092) (w 0x54e0a98788854b 0x6da18dc92b0401 0xcbc41a43298392 0x13a629685008697)))) (q (q (q (w 0x3482296c0ef1345 0x4f418d46138c96 0x17ba18dc5f50ac2 0x2712247c55f091e) (w 0x9f43394561872a 0x17bc1d3871c906b 0x21861288d20874f 0x3372431c0d71251)) (q (w 0x8242a945e18bc2 0x24a629489a48aa7 0x232a299c52f0a65 0x63453d48cb8396) (w 0x24be00289949257 0xbb24cac3111479 0x6345be42ed8c1e 0x268e17f88d09343))) (q (q (w 0x269617f80e70531 0x172c27d8a9706d1 0x17bc21d84170756 0x321227dc6230902) (w 0x62c1e349af807a 0x9c60cd8270878f 0xb8a10cc0cb0431 0xbfc17642e38c56)) (q (w 0xc6e467831a85db 0x165a43ac45910e9 0x149430645618ac2 0x27a62918060938b) (w 0x28060a98ae50ec9 0x3e4030835d06d5 0x172a1aec153057a 0x27a41ae882b13be))))) (q (q (q (q (w 0x1bdc4d58a0102a6 0x32b43a6435d8eca 0xaf455a87a093bf 0x26ac37b89df01ea) (w 0x17d21aec7a906ba 0x84c2ca49df88b2 0x4f44cf86469403 0x280e597857a933f)) (q (w 0x22ca11ec23d0591 0x27241ff80c101ea 0xd74696874c8593 0x2f7c0b889ec9167) (w 0x1e8415e818901d6 0x1bdc459835d016e 0x188c4f48964857b 0xaf64598153057a))) (q (q (w 0xaf21aec8db1355 0xaf21aec35d195a 0xa6215ec35d156a 0xaf43d4435d917a) (w 0x22ce5d288d8857b 0x236e1ff89df0821 0x1bc4484c33d1211 0xefc26586030c12)) (q (w 0x10ac4628043076e 0x2f3a4b2c3ff0932 0x10c0c1846108b6 0x23144b283ff0856) (w 0x18220c1c3ff0932 0x12644628be50652 0x60c4f4c30d13bf 0x60e011852307fe)))) (q (q (q (w 0x3d4645849f0591 0x16f43d642c98dda 0x1f7c29387e6940b 0x289629387a49437) (w 0x1e8c517c2bd0046 0x21543e64a35940a 0x103c58384f690ab 0xa341c285a706b6)) (q (w 0x217c3048bb50c0a 0x2e944ec823315ba 0x348c4e480c5161e 0x1dec18688d909da) (w 0x60e28483ff0306 0xa363b089e90ecd 0x60c3e589e90ef9 0x8c29183ff051a))) (q (q (w 0xaf40a98a350b8a 0x13de0c787248307 0x29ac113855d0de9 0x3145d2819519b2) (w 0x348c4e4874d016e 0xc3415288d909da 0x12f428483ff0eea 0x28d42e281830c4e)) (q (w 0x1e8c3b282bd02a6 0x2b420c1c7a3145e 0x103c14786eb0bc2 0x17143c3827b1a2e) (w 0xa9628483ff1092 0x27a446280070855 0x89c45940078932 0x1dec5868d230abb)))))) (q (q (q (q (q (w 0x30c2078459000e 0x21242e280bd018a 0x13840a983ff054a 0xd6427481ab0a12) (w 0x148c2de855709fe 0xa32003c2bd0046 0x16f400387710b8a 0x148c0c1815307fe)) (q (w 0x29aa003c2bd0046 0x1c31385570912 0x199c18d40078306 0x30c22c8af10ebe) (w 0x13fc1ac8849081e 0x8c29183ff0422 0x14b2146c2bd0aae 0x4b409382cd0072))) (q (q (w 0xffc061817f11b6 0x60a152c15309c2 0x345c5ae428d851a 0x2bc43f387870fe6) (w 0xffc424840f08b2 0x13fa296c0070306 0x8c291852d06b2 0x13fe15e81830aae)) (q (w 0xb342f181ab051d 0x1dec30785f104f6 0x155c14684ff0faa 0x23ac2d2428d8306) (w 0x17c227fc349049a 0xa343b8860f05da 0xa360c1855709c2 0x1bc42088cb50825)))) (q (q (q (w 0x23144b2842b0086 0x13841ff8499054a 0x6ac69f42a582a6 0x104c1668359052a) (w 0xbb62ab83ff11b6 0x1e82285c50b0851 0x2e92296c2a1054a 0x2364304850f0466)) (q (w 0xa9445c8043061a 0x8c1ff8499118a 0x266a152c2bd02a6 0x9ec69181cb0c26) (w 0x1f343bd830d11b2 0x2f4062852d054a 0x155c27083ff05da 0x54c14680070306))) (q (q (w 0x122426740078eca 0x1e0038183051b 0x60e50285c11435 0x4ac24b8bdb1735) (w 0x5fc37680f51266 0xa961ff80bb0182 0xa941c88527150d 0x24cc09584cd007a)) (q (w 0x8c05d817f01ea 0xffc208840f003e 0x1d542938756854b 0x2c04037824285db) (w 0x133426381810922 0x9842c285a307b2 0x2dc15282ed06ba 0x21545d389d10822))))) (q (q (q (q (w 0x60c5028a1b0c1e 0x54c011852307fe 0x1dd20c1c007057a 0x8c29183ff13d2) (w 0x17143d082bd02a6 0xedc47742438306 0x4b446284cb135e 0x49c26480ef08c2)) (q (w 0x12641ff817f1092 0xa9465682ec854b 0xaf4011885502a6 0xa9405b8884854b) (w 0x60e1218183000e 0x1c0c181bf0bc5 0x90e51287a28307 0x2c0c11183790b45))) (q (q (w 0x7fe0ff82610b02 0x2d9c5b882238cba 0x189c29183ff0842 0xaf401180070306) (w 0xd740fe81fe854b 0x108412182a5016e 0x1c15e80230a46 0x189c43381830c4e)) (q (w 0x187a003c0070306 0x348c1b541838e5a 0x8a0ffc3ff09da 0xa9600382bd170e) (w 0xd763b685290ed5 0x1e921b5c0070f4d 0xdae1b583798a52 0x13b615e80230b8a)))) (q (q (q (w 0x14b63e685290f9d 0x26fc0d5885d0ee9 0x1d94152884906b2 0xb3c404458189da) (w 0xd8c52845e183ee 0x116e377838108b6 0x1b2c3758ad10bc2 0x27a413d8d231a2e)) (q (w 0x176c05e80c50eea 0x1384011852307fe 0xaf40a984ed054a 0x1d943d085810a12) (w 0xd640d585028b03 0x2d74690840f051e 0x148c1ff87f314da 0x314325827b0046))) (q (q (w 0x177a2f1c1ff017a 0x2b4422d830d0932 0x1b2c34885e30dd6 0x31468b85e10c86) (w 0x348c27081ff017a 0x1fd429683ff04f6 0x176c276858106ba 0x1c15e81530046)) (q (w 0xde43d341ff854a 0x10c2eb8c2886f3 0x12743fd84291262 0x214c3c3846d0706) (w 0xa5414982cd05aa 0x11641cb89bf0356 0x87c20883590f02 0x1c1ff85db1092))))))) (q (q (q (q (q (q (w 0x13b428481ff097a 0x22ca10fc153054a 0x1d7c691848909ee 0x13b40ff83ff1a22) (w 0xa94108850902a6 0x2dc15e80230a46 0x87c06280bd0186 0x6242ae86f488b7)) (q (w 0x1dd46918cd90f5a 0x7fc25e83ff08b6 0x13b429182110a12 0x2f405b8153054a) (w 0xaf4011821f018a 0x2b8a0a9c7650b7a 0x14a43d341ff81d6 0x8c0a98378843f))) (q (q (w 0x492003c2bd000e 0xdac1528007183a 0x21d20a9c2bd0046 0x2dc1ff840f053e) (w 0xaf4011852302a6 0x1c0928359037e 0xaf4011836b054a 0xa540d8802e800f)) (q (w 0x3cc2154153992e 0xa961668b5e853f 0x2a921b5c0d310f5 0x1c6c2f7445b891a) (w 0x1d0c132835288db 0x2d5426544ed85f2 0xd14430834689ef 0x3940b1452d9852)))) (q (q (q (w 0xfbc04e455d80ee 0x5b60ae814902da 0x12c42c0c08902ed 0x5dc1e680a08baf) (w 0x8142cc45df8112 0x7ec52645e3841e 0x199e2e287748c3f 0xd92377c2551851)) (q (w 0x2241c641c18382 0x1bc6690815286cb 0x1bd6187833d02a5 0x1bbe1a286ef0691) (w 0x127420285d308a5 0xda61d1836888a7 0x13d238dc2cd0c81 0x7d46904725802a))) (q (q (w 0x332a296c52d0dde 0x9f414846ef80ca 0x15a45eb89ce8e5b 0x3d461980f51732) (w 0x219e2038ba490c3 0x2f6c10582b51845 0xab45b7890d045e 0x3d413d885d179a)) (q (w 0x2bec194884490eb 0x21d43b2432991c2 0x252a43dc5090cce 0xc4c43348b381a6) (w 0x3d45898afb0856 0xa54102834890cf 0x3d419448b985aa 0x1c2c0ba43298932))))) (q (q (q (q (w 0xf3e1e783cd0496 0x17cc03d862907f6 0x1d32385c09b0142 0x1ffc4ef487b90f6) (w 0x11421748db8932 0x23be07c82ad11d7 0x252e5718a7911b1 0x278a4b2c48d0e85)) (q (w 0x123448e499b81ea 0x199c4cd8764923b 0x18ae3158aaa9337 0x23841718c1f0f61) (w 0x1c2108ba5008a 0xc4c13d80f5055a 0x2e405f80b7179a 0x18ae246862a935f))) (q (q (w 0x199c4cd8509135d 0x23ac433487b90f6 0x1d92433c0f515f6 0x1cca43dc5b710f6) (w 0x12345bf48eb91d2 0x21ee43d8a049337 0x97c04383350495 0x21c42c3c58703ae)) (q (w 0xedc50f49bf8316 0x3e41288ba493a3 0x277e5718add11b2 0x10aa1d1c3a30839) (w 0x27a624e89e3880a 0x252e34f86931295 0x322517c87b0e99 0xa3a51ac63f0cc6)))) (q (q (q (w 0x2f82524ca35003a 0x62c4384a4d880e 0x33e4203842a94bf 0x6dc4624a6b946a) (w 0x22ac3ff86090392 0x26fa53ac30d0932 0x36c51749bf891a 0x29e40278a2e94f3)) (q (w 0x1e845178007106e 0x4240ed89b494f3 0x276041809c936b 0x10f406780df104d) (w 0x209e517843d15ee 0x26c406780df1039 0x37e4138a2f087a 0x2434147801d13bd))) (q (q (w 0x3de57180f704f6 0x3dc40ec2cd0be5 0x142419c863d091a 0x2eda413c7d50f9e) (w 0x64c4538107106e 0x277e00388369363 0x277c00389b11551 0x4045ab800c94f7)) (q (w 0x26c40c989df14f6 0x26c40b880070f1e 0x1dec413878f0326 0x28bc00380df0ece) (w 0x1b0c17b482794f2 0x10f424084db169a 0x209c17bc1950c4e 0x76c58c4827945e)))))) (q (q (q (q (q (w 0x277e524890c9363 0x14ec4b84a7984f6 0x12245a6838c92e3 0x2d8a4ccc2cd1332) (w 0x25a253dc0db091a 0x1cc40378a5f074e 0x283c06d848d0b8a 0xce431e850901ee)) (q (w 0x252a540c499097a 0x89c3c0827b0782 0x142453d88cf0b8a 0x126454087d91442) (w 0x252e25e83390c7a 0xfec52a85890a41 0x1bc52f89690746 0x1714398852f041a))) (q (q (w 0x3dc50780db091a 0x3de24c84bd0a12 0x1e04106c30d11b5 0x252c07b852f0b8a) (w 0xe8e084883e81ef 0x167a1fdca8b0f29 0x155c29a89410b06 0x11e4416452195e2)) (q (w 0x16142c189b3071a 0x162425b860a8b13 0x25922c4c55b0656 0x156c25b859f953a) (w 0x20b62c487888e63 0x5da41fc2f916bd 0x21c2ef816f08aa 0xbcc270821c88ab)))) (q (q (q (w 0x1f645588bba843b 0x12e4305858b043a 0x20cc23c848b071a 0x87619585890eda) (w 0xbae179827505d5 0x2ab210ec21d0ee2 0xcbe20d838d065e 0x107a20dc3351629)) (q (w 0x122e2f7871d0756 0x80225cc941105d 0x129c56f82c7153a 0x2fc5ed864a858f) (w 0xb1c42944a78172 0x156c1c6848108da 0x1a4c38c42c78f5a 0x106e20d860a88db))) (q (q (w 0x5541be8b350839 0x1bf458a824707ae 0x160c25785bd0c16 0xfb41c3848110a6) (w 0xc1c25386a2848f 0xf04093812b0616 0xdf613d80f5179a 0x91e21082470f59)) (q (w 0x225a1c3c43d1595 0xf5e24083a7087a 0xfb648680b70839 0xe9a253c43f0b95) (w 0x12042f945898902 0x12040aa88528b17 0x1c6618886a28bbf 0xd454e8479065d))))) (q (q (q (q (w 0x156c3b58035896e 0x12de1e08bb2865f 0x163410e471d8b62 0xd62ad8034843b) (w 0x8cc1df8a0306e9 0x24c415488c50a2e 0xc3407c87ff0c12 0x2832417c499164e)) (q (w 0xd240a985530516 0x154e17f898882a7 0x1dc2419ca4d1469 0xb0418a489796c2) (w 0xe6a160c87912d6 0x165a1cdc96b0b52 0x15562b589290aaa 0x2aba4a0ca291251))) (q (q (w 0x36c0cf894b968e 0x24e24b2c2f9091a 0x26261a4834504aa 0x192c173c2e71431) (w 0xc3c0bf8d210dce 0x101421580ef111e 0x11be5d4846e9407 0x12344a54a29943a)) (q (w 0x15b41b683269297 0x29ee0418b5294ab 0x13da1f8c3f10719 0x8bc1604a818932) (w 0x15ea160cc3910f2 0x1ffc2bdc603046e 0x10c5e74a858b52 0x16ca543c4290856)))) (q (q (q (w 0x18a410e4a89815a 0x2a662b5885e843b 0x1d924b2c82512c9 0x183c3d648419082) (w 0x17cc16689de953b 0x484246827b000e 0x277e13d88ef149a 0x1eb42ad848d1081)) (q (w 0x21c2420ca9d13be 0x1e224efc0db1696 0x16344b28841105e 0x286254fcca51083) (w 0x1a6c3728d2114e6 0x19c633686710c9a 0x22e42d985111279 0x19c407d80a7015a))) (q (q (w 0x10ac214830f0086 0x10142e9888f10be 0x4843c48a2108de 0x132426584f70b1a) (w 0x26943b240fb973e 0x1c2ed80fb0ce3 0x3ee54f884112ca 0x42439980db1571)) (q (w 0x1e2449ec1810eea 0x259442080fb1433 0x21064ef873281f7 0x277e3d383e30312) (w 0x116426583d901f6 0x20d41484a9f8992 0x24344778a48906b 0xb3417f876504f6))))))))) (q (q (q (q (q (q (q (q (w 0x293400387331336 0x1e240c080db0242 0x2a7c0bc80fb12ca 0x3ee4b28a9f1432) (w 0x26ca4b2c62915b1 0x7c668081f103ae 0x14d42ab89650f11 0x2bc441787ac9337)) (q (w 0x266e4cd858d1367 0x13241ec845913be 0x9dc29049df8996 0x1eb454e8af11482) (w 0x20943c48181105e 0x3ec4ef85db0b1a 0x22cc03e892a8a43 0xbe40b8816302be))) (q (q (w 0x754377407d81b6 0x1dc10c800d020e 0x254404d83cd0796 0x1bc52f808704be) (w 0x60406d88410e66 0x1484246807d0f12 0x3ec25e89df02f2 0x424596831a8137)) (q (w 0x132422c8775020f 0x1f207dc09b01f6 0x24f40bc8789091a 0x7c203ec09b01f6) (w 0x26e297806f04e6 0x3863b280e10f11 0x2ab407dc91d0719 0x290c1668345060a)))) (q (q (q (w 0x308a0f8c60f0ab6 0x2064156830b060e 0x288c416879a8637 0xf362c684990bb6) (w 0x264c22c82cd09fd 0x13fe2ab8af10c1e 0x183c2cf45218a6a 0x20b6075895e8b3f)) (q (w 0x2b5c3c4492b8496 0x190c34c892e92bf 0x348c2bf87170e42 0x13c40d885ad09ba) (w 0x11bc1cb839d1452 0x11bc1ce85930f46 0x1c2ed81f10f4e 0x124c24b84990922))) (q (q (w 0x133422c895f00fa 0xcd449581768aff 0x1ccc1c688710112 0x36c48e8569049a) (w 0xe740c485930b32 0x1e9c2378b33071e 0x133422c857f0a42 0x125c24880070bb6)) (q (w 0x9ec4af807d0926 0xc14556838c8113 0xa94307855b068a 0x124430781f108f2) (w 0x26220f8c95f00fa 0xf7c17a86d51a42 0x125c04481f10f4e 0x2264af807d0926))))) (q (q (q (q (w 0x7c603e84910b3d 0x25440bb882d079d 0x7f419a808704be 0x1ccc420887100de) (w 0x6040f8848d01b6 0x12f413d808902f2 0x19c44af807d0922 0x329c03e84990f5a)) (q (w 0x1f603e84990f5a 0x176c511873107f5 0xe7423740898bf2 0x2e419b41f18b26) (w 0xad448682a5817e 0x1e221e7c6c1062e 0x111c4ea43fb9516 0x148603e874c88f3))) (q (q (w 0x1324215840516a1 0x108c63c455b8996 0x2494599857d12ce 0x156c24b84930bb2) (w 0x18fc32587170de6 0xc1c5ed8ba50c86 0xab405f80b90616 0x3d454d8bcd0256)) (q (w 0x17e400385db0a42 0x1d322adc3fb04f6 0xfec2ad857d82fe 0x7c4266455b80fa) (w 0x108423c876483e3 0x156c03e84bd0b92 0x217c654842888f3 0x1d5c2378405089a)))) (q (q (q (w 0x176c144827b145e 0x2e7c26484f7000e 0x1f423c875f0932 0xbae31482ea8ab7) (w 0x1f42ad89a50e8d 0x2e7c20289d08ab7 0x10bc21584cb0992 0x2c1c28984f08aff)) (q (w 0x13340f88809072e 0xc5c1ef81f7056a 0x8bc35c86d91446 0x190c322833706a6) (w 0x2e442d82ad060a 0x51c3f3827b179a 0x6340af8a2f0ee2 0x1e6c24682f91716))) (q (q (w 0x15fc24c84970926 0x4ac05b8bdb0022 0x176c2ad80f5024e 0x7c623c807d000e) (w 0x7de3cd8a23107d 0x2fc43a43df8bb6 0x1141df85171736 0x156c42281f68ab7)) (q (w 0x3d42178a4d0bb6 0x176c511889683ef 0x2a1423681d08aff 0x15fc42283bf0a2e) (w 0x10bc022842b03ee 0xe741c2457f81ea 0x26f41b684c70b26 0x28bc42283cf0fce)))))) (q (q (q (q (q (w 0x101402282890ab6 0x2c4c117842f0856 0xf3e52680f515f6 0x1e6c3b880e71715) (w 0x167e36886968ab7 0x156c546896b0bb9 0x1142d4857f079e 0x2bec217842b045e)) (q (w 0x3d423c807d1626 0x72438543cf8a42 0xc1403283c70106 0x9ec5e6800d055a) (w 0x123445982730aba 0x1e6c3a2855b05f2 0x3d40be83cf0932 0x12f40f881790a42))) (q (q (w 0x2f8c3d6406588f2 0x11e4032852103e3 0x16b4211851880cb 0x101c05f8924879f) (w 0xdc421581270256 0x2fc50f4479885e 0x13242158127080a 0x1b94173457f973e)) (q (w 0xc5435c86bd0c86 0x3cc07785b304fa 0x10ac21482370a22 0x1014226888f10be) (w 0x2e7c1ef84f71756 0x176c00384cb0992 0xb9e032852107f6 0x15ac35c885f0d5d)))) (q (q (q (w 0xbe41a645d98582 0x20f43a28273032e 0xf6c1f185d90f36 0x1942658b9f05ce) (w 0x1e920cbc76507f6 0x65e0cb807d145e 0x15fa173c0650ee9 0x4ac21783dd007a)) (q (w 0x2eaa1f1c4cb08f2 0x11e62d684051422 0x16822bfc5c105cd 0x54c3d185350aae) (w 0x14441a485b3049a 0x217c501830f0ad2 0xf643d68a21111e 0x2eac226842501e6))) (q (q (w 0xdb42658b9f07c6 0xf8e26485db000e 0x14464a381b10e49 0xf8e3d383e30a41) (w 0x2eac226896b0f59 0x11e43f9842907c6 0x132c5cf80070bb6 0x65c2bf87650992)) (q (w 0x27ac03e8a2f0f4a 0x28320cbc9a50afe 0xf8e2fa853b12ea 0xbe4445892d0e7d) (w 0x5f40bf878902f2 0x11361738521032e 0x11e63a2883d1209 0x1a522d0c2f90736))))) (q (q (q (q (w 0x21144fb86bd0082 0x15ac4a082c11872 0x16843cd863d091a 0x17242bf844d0b1a) (w 0x5fc0bc8065097a 0xb9c290819702fa 0x1e6c17c84788583 0x11360bc84990b82)) (q (w 0x1e4c39e82f91259 0x1f4517844d0582 0x5f40bf817900ca 0x26941738521032e) (w 0x1e24412874c80cb 0x1d5a03ec065043e 0x1f456b8197945e 0xb9e41281968583))) (q (q (w 0x23aa226c07d0f4e 0xde40328b870136 0xb9c0cb8065089a 0x1e2416089eb00fa) (w 0x19429483de80fb 0x14a40fb8afa8137 0x217a0cbc0f500ca 0xf6423785a30ad2)) (q (w 0x13dc26584c9173e 0x9d4314809b0932 0x19429180070bb6 0x1fd424c81968137) (w 0x14a404d87ed06ba 0x1f4090887b00ca 0x26bc3f3409b9516 0x26c3bf876b10ea)))) (q (q (q (w 0x48443d85c91516 0x2240cb409b80fa 0x1dcc2948795079a 0x21ec04d87630f26) (w 0x1f6032807d0242 0x19429184ff0485 0x192044c5bd00fa 0x2e1c032409b86f2)) (q (w 0x2242de809a832f 0x286c4178ba68113 0x1dd20fbc5290a12 0x13241ec84591336) (w 0x1f40fb89eb0996 0x224032821f00ca 0x9ec53a87ac83ef 0x87e3ba80650a46))) (q (q (w 0x1f404480650486 0x1dfc41787e68583 0xa3c1668aae85cf 0x13a40d5877504f6) (w 0x1f4160855705ce 0xb062c681f70112 0x1d843b8820d0ed5 0x1f403285230582)) (q (w 0x1f20fbc1f70112 0x7dc04d8089043e 0x183c01a407d8eca 0x90c329874c806b) (w 0x1e22044c0650a12 0xd404481f105d6 0x1d32044c77500fa 0x1f4070c28901c2))))))) (q (q (q (q (q (q (w 0x7de175879283e3 0x87e03285230651 0x7dc10f821d0f35 0xbac3b941f78512) (w 0xd40f881f7043b 0xcba0f8c08900fa 0x7de14485bd0c1e 0x1eb210fc58d05cd)) (q (w 0x87c0328523041a 0x7c4044807d03ee 0x14cc3c440898eea 0x2db42f641f186f2) (w 0x7de291874d15f2 0x7040fb83291409 0x19429181970136 0x1f603e80890eea))) (q (q (w 0x2263c985270f21 0x116a0cbc24300c9 0x65c2ab87890c52 0x28bc4128788841b) (w 0x872070c0e1041a 0xa2401a855b0652 0x834070812110f6 0x26ca01ac0650a46)) (q (w 0x194121858d091a 0x24f43a440e1806a 0x1f401a80e102fe 0x9ec53a8a0481c3) (w 0x1dd403285230eca 0xd64d280e1006a 0xd45c340e18136 0x9cc680421d80ca)))) (q (q (q (w 0x2abc2af807f00de 0x123406d82f902c6 0x70451782110f12 0x148c070821d03e2) (w 0xd403e817900ca 0x3864df873280ff 0x17cc16680f70ec9 0x36c07087ad0c7a)) (q (w 0x2e1c0e081f7091a 0x5e429184bd0b92 0x5fc1bc81810672 0x19401a807d00fe) (w 0x21fc0e081f681c3 0x5fc1bc80e1145e 0x148c03e803500fe 0x142c42f403580ca))) (q (q (w 0x1714106407d880a 0x1234083407f806a 0x1e92070c035032e 0x132c5cf8bab00fa) (w 0x15f424c8a810992 0x176c07085c10f5a 0x1fc01a8065000e 0x171404d80350b8a)) (q (w 0xc341a24035806a 0xe9c2ef84da80cb 0x1f624086110916 0x30a43718c4907cd) (w 0x150429f86d50d5e 0x310203fc5950b2e 0xd43d0409b8b5e 0x38417b874c81c3))))) (q (q (q (q (w 0x2ce059877481ef 0x382083c86d0ec9 0x17fc15141978c56 0x9fc32141f19732) (w 0x17fc0e785b30d22 0x14fc05241f79882 0x1e22052c5931726 0x109c5cc4197832e)) (q (w 0x84618687ac841b 0x15ac4eb820d10f1 0x1f410887ad0f4e 0x38421e819705ee) (w 0x169c2138518841b 0xc345cc86050c12 0x1f43ec87df0ad6 0x38421e820d05ee))) (q (q (w 0x63c1d8420d832e 0x8343a642118902 0x4ec0678b6c841b 0x654084804f130e) (w 0x1e1c10ec43d009f 0x834070843d00fa 0x4da03ec74d01ee 0x4240868987114a)) (q (w 0x43621e8775032a 0x43210fc2051251 0x2a8c052410d860a 0x25cc42f83710922) (w 0x275c43c8a55032a 0x43410e87810ad6 0x1df2052c481087a 0x13e21e80a5009e)))) (q (q (q (w 0x2ecc5fc82551251 0x29544b9885f06e2 0xc3c184856b13ae 0x1f4027874c814b) (w 0x13e070820d01ee 0x13c0c182f705d9 0x32344e7404f81c2 0x3de07a830d00fb)) (q (w 0x180c1b885ab096d 0xc3c1848973064e 0x10a45ad871c821b 0x325a106c517085e) (w 0xdc40fb8bb3017e 0x18044b98327079e 0x7de187830909ba 0xf045ad80ef11d9))) (q (q (w 0x2884498889d0aee 0x8764988bff0c12 0x3843138247058d 0x101c1e08676848f) (w 0x54a151c42b102a 0x48c27a8a0d0732 0x30a469086f1035e 0x3bc212864b0b66)) (q (w 0x83428e83710546 0x137407b810d0bfa 0x1bd2086c30f0612 0x4340008511017e) (w 0x43626e80f703ee 0x20741a241538b1a 0x135c1f980fa83ef 0x12440fb81790dfa)))))) (q (q (q (q (q (w 0x54c3138481043a 0x1a8432e40fb8bb6 0x1dd409e87751656 0x1204313876516e2) (w 0x38412380f701f6 0x90c3d1804f032e 0x2e405f864a81f7 0xcf41e082911272)) (q (w 0x54e4bc837d04f6 0x7de0798371085d 0x338a106c40716e5 0xf8a0a9c7d502a6) (w 0x1d9c24682ff01ce 0x54e01a8153048f 0x33ac01a8bcd048d 0x8420a9c153006a))) (q (q (w 0x60c0a987ad01f6 0x54e027819701f6 0x214c16683ed19a1 0xd43e584810fbe) (w 0x8445b087688423 0x214c11085630756 0x1f7c2408af30c22 0x3ec01a81530f96)) (q (w 0x3dc052810c82a7 0x1fc5058bb2821b 0x28f41b885ab0782 0x15ac4eb880d12e6) (w 0x87424f849d0f4e 0x3dc01a85db021a 0x3dc05287a6821b 0x8464d2876c814b)))) (q (q (q (w 0xdc403f8a0b1245 0x275c42f8973147a 0x294108856b14aa 0x1e8c07b8035021a) (w 0x13c07d818302a6 0xdc44b3404f832e 0x1204267407f81e6 0x3841c3874c814b)) (q (w 0x259c153851e81ef 0x1abc2a3892881f7 0x73c5d9869104aa 0x54e57484b8821b) (w 0x2f34486833d1015 0x73e1fd87ac832f 0x7c2108c0a50f4d 0x3ec4228515079e))) (q (q (w 0x2f3415682110ad6 0x3840e780f504f6 0x3ec059878881f7 0x41c3c440b381c2) (w 0x3dc07084810166 0x3840528379009e 0x9f42f040b3809e 0x106c12a89b881f7)) (q (w 0x1a7c57986110966 0x2fc32287a70f5a 0x25e453683070172 0x120413d8bcd032e) (w 0x38405280b3194a 0x1552083c04f01ee 0x1924404870f0676 0xcb4494419781f6))))) (q (q (q (q (w 0x20340cb825505aa 0x43428d85af0b4e 0x50a0cbc56b01f6 0x2bc14884410572) (w 0x2be001827f0172 0x7d41288561132d 0x108c0578143832e 0x13844b3884506da)) (q (w 0x15ac42f807f15ca 0x217c1b68142815f 0xc3c08641438ad6 0x169c15f880d093e) (w 0x3ec0a1851f0a32 0x1fc42f80af01de 0x41c57287a70ad6 0x38405284e10bb6))) (q (q (w 0x2be07b80b3009e 0x1d92059c7230ec9 0x3de05980ef81ce 0x2941bc804f015e) (w 0xf5a027c04f01c2 0x13c3d240a58c22 0x2be0c7894a809f 0x209a07dc30d10c1)) (q (w 0xd42e482f7014a 0xd6070804f145e 0x12045b885310445 0x38402784210c4e) (w 0xbfc05740a5806a 0x39c052803501c2 0x29c51a4035806a 0x38406f804e814b)))) (q (q (q (w 0xd601a8723009f 0xd2057c0fb0ee9 0x1a9a01ac04f01ce 0x181a027c25b0c92) (w 0xd3a06fc5d50622 0x12ec20840e192de 0x74c13a80e081f7 0x41e29d8a7681c3)) (q (w 0x43625883d109a5 0x50e53883b91075 0x2420cbc1cb12e5 0x5cc42b83d5008e) (w 0x1b0c1fe4047825e 0xaf43ce83890716 0x66426887a910d2 0x1e72048c47509aa))) (q (q (w 0x73e003812f806a 0x170c02b824b0401 0x166c3cf838b0862 0x5a40b383fd0b3a) (w 0xe241c5814d02ca 0x13540cc8091039e 0x17bc2f9822109a2 0x2b6c3cf405788ea)) (q (w 0x15e04881cf00ae 0x15a048c3cb0719 0x15c43044057894a 0x11ec48f41658936) (w 0x5a60858aa882cf 0x2aa20e7c79f1072 0x7c60b88b571712 0x14ac68b86eb15a1)))))))) (q (q (q (q (q (q (w 0x1dd40fac5cd0a52 0x21cc02887ad0f4e 0x8543d58339042e 0x2e1a028c3ff0046) (w 0x1443b28af904e2 0x23ea028c0230202 0x2fac5c38379167e 0x1b4291889b04e2)) (q (w 0x1e9c0fa87ac8203 0x4043b2887308a2 0x1b409981090eea 0x8c1ff8051001a) (w 0x1eac0f888371056 0x2dc10a8171039e 0x1463a687a1032a 0x40642181b70851))) (q (q (w 0x460958011024d 0x6de0e683711285 0x73e16c82d11739 0x7c65498a070d3d) (w 0xe120fac83314d5 0x544ce421188ba 0x4b420a84110072 0xf428e4215824e)) (q (w 0x85e5ad812b0076 0x87612782510dc1 0xd1a110c0e7151d 0xec476422393fe) (w 0xabc008812b0502 0x88e4e582230556 0x91e3bc80070eed 0x1c02151c0230f19)))) (q (q (q (w 0x10dc38242b98336 0x16ac0838506857b 0xb5c14a82910356 0x1c01a87b0820f) (w 0xb0616b828e857f 0x2efa163c2d70685 0x20c425042e7873a 0x107c22c85ea85d7)) (q (w 0x2702176c35909de 0xbde13d80bd018a 0x2f605e84030821 0x96634d86a904b1) (w 0xc9e28d8a690a31 0x1352194c45d14b9 0x11cc26a432d874a 0x95c0bd8348865f))) (q (q (w 0x8862418220867b 0x173418688e515b9 0x101424e829e869f 0x30c05c84690c96) (w 0x4a214fc6f9017e 0x42c446435d8076 0x30432543718872 0x1b3c193437d8176)) (q (w 0x56a1c4c6d9070f 0x120c20b415b80f2 0xb6c0d78d32874b 0x15c442143a792ae) (w 0x2e432143b1988e 0x13746208a62879b 0xf4630b8758879f 0xf5600384630fe1))))) (q (q (q (q (w 0x6121ebc4650999 0xd221efc8e71a3e 0xb021f1c2130412 0x62410c43ed84f6) (w 0x57418181628433 0xc0e39d82aa82bb 0x15921fdc02903c1 0x12b45e042f385e6)) (q (w 0x4dc067876e882f 0x120c20c40cf8276 0xd5c16685e68837 0x173429e8a7f049a) (w 0x2784508838886af 0xe1e1c3869e8713 0x2a421abc19b06ad 0x107e2a08929040a))) (q (q (w 0x108e18883130d65 0x8d611a826512dd 0x108a212c4990ff1 0x5c0964423861a) (w 0x320a00bc05d012e 0x1145d9444d9022 0xe264e6838888a3 0xd2222dc57b0c0d)) (q (w 0x5fc032446f82fe 0x396072881680cb 0xc52239c20b09f1 0x8dc666867305b2) (w 0x1afc2e686071086 0x81c1a344758daa 0x5fc186822300ca 0x27e041809e88f3)))) (q (q (q (w 0xd9a111c2070445 0x1d32016c02d075a 0xf321d6c76501b2 0xedc0a143cd817e) (w 0x2fc009885c8287 0x541b043b7928e 0x1924387854e88f7 0x11c41c0846a8917)) (q (w 0x5242548b9688d7 0x1ee400387c488e3 0xf0c22488b6894b 0x181c302822d0b1e) (w 0x173453b839d0686 0x19ca258c2d71152 0xd142f5822b072a 0x12de5498a070692))) (q (q (w 0x26420b5c2b502d5 0x22d225cc3750b3e 0x22a42f3864f073a 0x17342f484490b9a) (w 0x12ee42587f90786 0x3d44e7850f055d 0x13a60918344899f 0x13d615589910559)) (q (w 0x13de5e589d911e9 0xb641a182090bcd 0x1fe411b884289f3 0x144629781c089ff) (w 0x218a190c321110d 0x6642eb4521833a 0x14fe311858a8a67 0x20fa1d2c43b0749)))))) (q (q (q (q (q (w 0x11425c45418c52 0x12e60c5899e808b 0x94a276c62909d9 0x149c10b421d843a) (w 0x30c60e8106842f 0x2baa083c0230a46 0x10346978d370a76 0xd8a129c2d706b2)) (q (w 0x33d4208440d8042 0x1c4c528440f881e 0xe0422f8c6117e2 0x133c164438187fe) (w 0x2cea164c023061a 0x15dc3568977039e 0x141a267c6d50a9a 0xb860df872305c2))) (q (q (w 0xb84166853b17e5 0x142c42142e195fe 0xe042758a508a17 0x151e011845f17e2) (w 0x12c453b854b1851 0x354207454d8b9a 0x22441af884881ab 0x7ca207c0f3182a)) (q (w 0x16941f983670052 0x9b42ac89a70376 0x186c29185bd0486 0x186c1a5860a8377) (w 0x8c20581bb0966 0x53423b8ade8697 0x160c1c685850402 0x8c20581bb0696)))) (q (q (q (w 0x13440ca8444829b 0xfcc21085c909ae 0x102c259814d0c36 0x285a0a6c14d090e) (w 0x9ec3b281bf0ca2 0x16f41bc41bb970e 0x114a0a6c023029a 0x19ec36a8cd7027e)) (q (w 0x16cc18884df0dbe 0x75c5bc81bb0552 0x142427083ff0392 0x2e1c2e287750b9a) (w 0x8c00387ab06f2 0xd2e66985b2827f 0x7f409281bf1025 0xd2c13d81bb0eca))) (q (q (w 0x1dd409f8101093a 0x2e1c27085230b8a 0x173461683790a12 0x8c00387ab18ae) (w 0x6fc40d413f87fe 0x9ec3334125824a 0x127409287650696 0x4fc00481dd0202)) (q (w 0x14242e68c2d18ae 0xde43d587ad09c2 0xffc003840b170e 0x1b5209fc0230a46) (w 0x137c0808c57093a 0xffc2e68c2d0b66 0x6ee28480230a46 0x6ec0fec0070f55))))) (q (q (q (q (w 0x199c13d81dd09c2 0x4943b2814d0f5a 0x2401185230816 0x49605b81708013) (w 0x24042718a890c89 0x1d340c781251092 0x1b641c28b05081e 0x315c24e87a3179e)) (q (w 0x7742e68c2d0202 0xdc00487ab0f5a 0x8c29183ff000e 0x2c12004c509029a) (w 0x1b645e78645015a 0x40607c8666815b 0x26404b8341030d 0x14840b1873300e2))) (q (q (w 0x1d3410c800d01ae 0x2c1401f803d0252 0x16cc16680ad0202 0x240427584e317e6) (w 0x11643d185091092 0x1b8c1f280d50cfe 0x173461685470d5e 0x8c3d58c570b1a)) (q (w 0x1e2201fc3ff000e 0x1402880c70a9a 0x2bc3c440518002 0x4845b486330b8a) (w 0x148c205842100a2 0x198c22c86d50f46 0x3540c7803f0d5a 0x142454384910b92)))) (q (q (q (w 0x16342a385cd185a 0xffc00387ab18ae 0x4fc00480230f5a 0x33da028c4bd029a) (w 0x1d345e380718432 0x2f3c5878891160a 0x12440c7803f00a2 0x354543838508b2)) (q (w 0x4fc2c684bd0a8e 0x173461680090a12 0x1eac0a687ad18ae 0xfe1ff80070046) (w 0x1c841c2849d08b5 0x25e101864680a3 0x16bc0638ad10ccd 0x23041a5866b1092))) (q (q (w 0x173462b8c2d00a2 0x16341ff87ad0702 0x1384284814d027e 0x2660008005007e) (w 0x1e2406a86331841 0x17341648491185a 0xe0433387fb02f2 0xf41b7812b0f5a)) (w 0x26409080f3160a 0x1724011840b0842 0x53409f858d07fe 0x4cc03f09c2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,16979255381),(4,8523409146195126968405),(5,1026939476591943827),(8,17593863946245),(11,2951623180726640427013),(17,66527433515093),(18,140750441865376),(22,14228693133),(23,18135842856281024290144260),(24,1044961021859758229),(26,139102516093015),(31,8523422706472032329813),(34,459410047710519335),(35,537323407446474332455985873033),(39,4132331908230449299472),(40,1010197459953153082018310504524),(41,126457663250575),(43,9445872500154771898583),(48,57180443811905),(49,118757524643975),(50,4685909879624235933721),(52,720660063086321797),(53,9799082121),(56,999920073824059397),(57,140752589430972),(58,562985691710447648),(62,38387195193890916597440534),(63,4058752127208035393543),(68,8486529200182671515712),(71,4612194982366663966756),(72,119860794851527),(74,5476443726140886613743508215889926),(75,8191178623127099981869),(76,69823767680594483851468807),(77,468430990323638319),(78,7674566190327542120583),(79,7674638256168252833927),(82,3099161103420054618116),(84,88255274563518880117104644),(85,155037179535383),(86,2069028635076814626125372446523396),(88,104465886920836),(89,15369142324),(94,50583239565331),(103,972894628239057046),(106,2576175536411280860074305299005516),(111,69825297080375),(112,9445818439365110980775),(114,14295408774),(119,14295408692),(123,15369674804),(125,414377898989232148),(129,100615582834820),(131,567014321389071048804407877657),(134,68010194893606654997430422),(138,14429618323),(139,118209782145156),(151,139096341798996),(156,972885831676248197),(158,12819292332),(159,1144046254868324437),(161,468430991934496847),(166,1148541608158486613),(169,5192923329041194570894815897723056),(172,57180443811892),(173,6936754982421592703121),(174,623988277804270929959900577932),(176,31133160660864922755940356),(178,572019281593229374),(179,17114554581),(180,972895729965277332),(181,4021678473083544305710),(182,557139514502138156813596590216),(184,87971199090823),(193,1080990369707925609),(194,17181450428),(203,4058752127208975163439),(219,463918594066161671),(224,127558718496901),(225,12148121733),(226,1085495068914524333),(227,15369412741),(231,314474552415622775944287592494),(239,855784546259615879),(240,8560325178182092259462),(241,140754200338648),(248,14610384306913283522592),(250,28412966872728175315566596),(251,463922444504342535),(253,220455974060076),(254,8322211925),(255,680113367083835445),(262,51682885181459),(264,15053106167432971141196),(266,27808430148951556166459412),(267,36573806527539157284364295),(268,122060555886739),(269,12148121748),(270,277325772619590373231521382449),(271,38387859393796452441759781),(272,123709488275637),(273,160950945708053964401347338262),(274,76473450268042321884119185),(280,30239925592079),(282,1153054008711454880),(286,628940642424331268322118254734),(287,10268893333),(288,563003834994483255),(289,126459139006569),(291,1139528367697477686),(292,7674633752568625463432),(297,574473393843658247406673633301),(300,2361444477154332344336),(305,17181450385),(311,1787959290313760772),(312,132506252222645),(316,9445818439365111021713),(322,1044961021859897508),(323,88255274419400942658158596),(326,139104396026081),(335,8214690355266556165292223898001429),(337,7896071221203576725568),(338,1842001386330562566),(348,132506252222647),(350,136905372737751),(351,1139533859148005463),(352,562985691106394148),(354,84023517582450822507331602),(355,562985691710398512),(357,140199880671404),(366,12752183431),(368,70126146961655611039326290),(369,16980385985),(370,6457081081462845964424),(371,4021822604766240997454),(373,3542202753600629358668),(374,534854477731978009061391564837),(375,4686022496006420889647),(377,8855504620655411175605),(378,508942495712141344),(379,212951378718396210410770571270),(381,12685058222),(385,38083524775852071021019158),(396,106115154198660),(397,252559415088166880182555295750),(398,12953575596),(399,720660063086346386),(400,106115154436246),(402,140202833617079),(403,98531513050719486512644174),(404,68726725288027),(406,77379554490087315038904480),(407,77379554490088964776173728),(411,224851335888900),(414,508942496047505425),(415,14905541237437054328885),(421,302088200883787143912926838834),(423,4686036006802416959543),(427,633893309312483261971052683365),(430,175654130839355399),(434,119860458823823),(436,125358352932996),(437,139102718173331),(440,123709488152729),(444,131956831363177),(446,1824004580007124998),(448,4612190476567342407765),(450,224306412503116),(451,2231322579063310909998977780138028),(452,21103786617748996635670169237431427104),(461,55313042229327946379411543),(463,76473450434699700372865184),(465,140200014823577),(466,136904298897604),(467,563012082606710829),(468,1026939476591673476),(470,9999646744),(471,1080994217999442092),(472,4686036006805034360880),(473,9150233644883486449689),(475,247727118711201797),(480,454899300049502253),(482,572024227247915055),(483,11611021447),(484,38387453479846891496267846),(486,1769943792292634630),(487,3837386693622905561120),(488,1148554809278431448),(490,9371513496330056687701),(491,563003285104599072),(495,2097345),(497,59927746158624),(500,831929559901757939104627564577),(502,562985691240636452),(503,123709689569425),(504,1085487370991141009),(507,8892253978219376681096),(508,252566065286988412263367589892),(509,70126183927231591683768453),(516,14351972260597132320786),(518,1459221259950268453),(523,8302007728900135895174),(525,123709555384468),(527,4686017992406457950253),(529,4685756755037546512428),(530,572025878663061566),(544,88255274473445787856699396),(550,4685968426419525967894),(551,14757823148216879308818),(552,2619698896935045136423),(554,42207532655818064223487422742362464392),(565,1567320846489067604),(566,3006759),(567,436884902009765913),(568,1013430322749120654),(569,3984965149812410785837),(570,314474552378742799696000426038),(572,4685909879623900143638),(573,1459212463857246217),(574,140754468692149),(575,123709890928846),(578,139103322218702),(581,37480832969673354212917292),(583,140754468774093),(593,14462535618802949210158),(594,1139547059529613432),(595,1153058409375506585),(600,4686036000755103023157),(602,16980336855),(603,309512818435974972918651650080),(604,999899734134145169),(605,38388006963242141405921340),(615,1416267479901436315513971306421543994621698092),(620,9445746397715736297553),(626,1499238),(628,2398355985746165424149),(630,9335137989766462029984),(633,468429893160902701),(634,10847144912743133528070),(635,2576143351784017050432535127269420),(636,563017027993190445),(637,139104932864213),(639,69827377741871),(642,572024230469156911),(645,38388006931717495716503634),(648,127008962683013),(656,990895282383364229),(662,14905541230836763238432),(665,1013423728363749521),(671,1139547610023633084),(672,139104395894977),(681,139100905013300),(686,8117526762517664243845),(691,633901471333153050184327233708),(695,4169432591651031146543),(704,8191286718314249896081),(707,140203236122769),(708,77380587588826834210037969),(709,1153060607929000124),(712,4575283472122811891761),(753,508963937866588197),(765,139100368961689),(774,141294224203861),(777,19647295310230786880356356),(778,37782363340203724858834988),(783,4648863265240792809516),(790,37480242588286357860892692),(797,869291495843684413),(799,213856219611140),(800,869298094457880736),(801,216055242866692),(802,218254266122244),(803,8191178623127905370262),(804,213858904293420),(805,222652312633348),(806,3318039),(808,12147925126),(810,869299194305052817),(811,3252489),(812,3350793),(813,391859900516605972),(815,3318031),(816,3350799),(818,3252501),(819,1892406),(820,3318037),(823,3252503),(824,16980287540),(825,3320765255823988736044),(826,3350807),(830,3350811),(832,16711950489),(834,3219749),(835,3252517),(836,77380144799411771899764896),(838,3350821),(839,3186983),(841,3252519),(844,3350823),(845,216057927548972),(846,14646976032994075500562),(847,217707194990636),(849,222105241501740),(850,224854020571180),(854,213861052039244),(855,216060075294796),(856,220458121805900),(857,2361457992901419450412),(858,4575080794195117850668),(864,3350847),(866,16980517057),(867,3252549),(868,33853944789819434383802372),(871,3252551),(872,3318087),(874,222657145061452),(875,14647120165776485146642),(876,217709342736460),(877,563017029805154349),(878,15052948535398095282194),(880,4132476041012858945552),(883,3318097),(886,423386199433338905),(887,891803995751981191),(888,122105234316143551899140102),(891,2039934),(892,3318109),(894,76473450434700800018735264),(897,3318111),(898,136905372737752),(900,3136266277794537988117),(902,37783101313563761207640132),(906,200664764760108),(908,14905541203348301398060),(909,869295345208918077),(915,12147916933),(916,8855464076159304409142),(917,125352446664809),(918,32989308690452),(929,140754468700334),(951,10268852361),(1008,2361467000100808409132),(1019,12617949317),(1020,69827377741886),(1021,51682885672982),(1022,563009333223923780),(1023,69825297276990),(1024,382838957635182617),(1025,382838957366747161),(1026,382835107532316694),(1027,1747451633954234372),(1028,30225359338372845508116486),(1029,391843406298685460),(1030,572024230469492798),(1031,77380144799411771899838671),(1036,34088551882774),(1039,10268893316),(1040,84122774151309),(1041,100615448576132),(1042,139104395731097),(1044,119305065365528),(1045,119305065463832),(1050,222852783929026279072388710420),(1052,119307280056406),(1057,69827377872990),(1058,572017632124526614),(1059,1153054008711561404),(1060,47834460618772),(1061,69827377872958),(1062,563003285440184340),(1063,572024229194113079),(1064,572025878461554743),(1066,8486529217774857560160),(1068,99517480599705),(1070,30240126828564),(1071,69826371084375),(1074,117108257234996),(1075,38387158331941710465277956),(1076,2039894),(1077,117110606307475),(1079,4686036006804967399511),(1081,16175079617),(1082,3763527634444456501268),(1083,4686022496006085025847),(1084,572019281996005438),(1086,1153060609002676412),(1088,10067542163),(1089,14295687315),(1090,16980025492),(1091,104465886994582),(1092,9297843613625530097688),(1095,69825498669118),(1096,1842018978516606982),(1097,77380587521269540660576461),(1098,46733808001044),(1100,140754468741294),(1103,118207768879236),(1104,1153060605781213344),(1105,9298239982621822869559),(1107,117108257235078),(1108,69827377725500),(1109,571992890495352870),(1110,84122639843460),(1111,10268876934),(1112,972865490711019653),(1113,990909028627644563),(1115,33854018585810625662386222),(1116,292763115857379348),(1117,127558718488757),(1118,139100905971886),(1119,32989040255012),(1121,37783101313563761207377956),(1122,572010484829143110),(1123,14429888659),(1124,571992890495336480),(1125,468430989786751023),(1126,34088551882790),(1127,16980091054),(1128,12617949331),(1129,16980025477),(1130,51682885673030),(1131,69827377856604),(1132,571992890495377446),(1133,70126220505421030774784055),(1134,4685909894469454929945),(1135,8855464076159572877366),(1136,4685909891719534927897),(1137,563017031214440493),(1139,17181450416),(1140,508960090515308561),(1143,423386197420032007),(1144,131956697178221),(1145,139104932995288),(1147,83015275585556),(1148,563017029805252677),(1150,477901680581208801499799199793),(1151,382836208453320729),(1153,563017031214735452),(1155,136904567324853),(1156,4538191810746502094868),(1157,4612100396326712680473),(1158,32989040254996),(1159,562985691240636436),(1160,563009333223923732),(1161,563009333559468052),(1162,743156068171702373),(1163,4686035998007666155573),(1164,68725651431484),(1165,563000536661000252),(1168,382835108740366361),(1170,81073589989720068),(1171,79172421296209),(1175,1324114371378864147),(1176,69825297104947),(1177,391858252256043033),(1178,572010484829167686),(1179,572025879736918108),(1180,1819489987813892140),(1181,563003286044188704),(1183,30240126844950),(1186,47833453846550),(1188,106115624304816),(1190,563000534983155732),(1191,1040437078246555702),(1193,118757994471572),(1194,33854018585804027250196524),(1195,563017031214342189),(1196,84122438541446),(1197,37783101318059662709833774),(1198,968391031027835033),(1200,20937105661722705870220209271324483606),(1201,3837386691973973352455),(1202,9335137998565172445377),(1204,936844940499099784),(1206,8117414164280642797713),(1207,12953559214),(1208,125905088127045),(1211,38387490413869084560539692),(1212,468430991934283783),(1213,2039910),(1214,4685981958661636407358),(1215,77380144799411771631329440),(1216,9445746394417134698656),(1217,77380144799408473029337248),(1218,563017031214735420),(1220,14905478154053365456928),(1221,140754602934465),(1222,140754468438109),(1223,572024227046481959),(1226,69826370822199),(1228,77380587521267341636927549),(1230,3136320334185749331972),(1232,990898033645813908),(1233,16980025491),(1236,999899734335553686),(1237,2039862),(1238,544992186539229222),(1240,127006345191577),(1242,127006546518169),(1243,136905372737689),(1245,33853944789819433645621292),(1246,1837530776884428881),(1249,3173083187703512612868),(1250,9482135417276229935189),(1251,490942942623146004),(1252,47832917008403),(1253,34088551653395),(1254,572010485097603104),(1257,4575067281746565644332),(1260,69822679752751),(1261,563009331411722260),(1262,4575080794195117850661),(1264,508960089911697440),(1265,51683154124822),(1266,4685981960860727042128),(1267,572025879736918076),(1268,69825095983126),(1270,82473305292932),(1271,4648867771589467684908),(1272,4648867771589669011500),(1273,68725651243067),(1274,69827176046639),(1275,69825296998447),(1276,37480832969669508069965873),(1277,68726255427661),(1278,3136216737647807332357),(1280,4169459613796068098093),(1282,1892478),(1283,68725651284027),(1284,468430992672219143),(1287,508960090515578897),(1288,3837386691975785865248),(1289,972865490711134357),(1290,486445941273698372),(1293,9371981942711529709673),(1294,468429892825489444),(1296,69825297129531),(1298,126451958227045),(1299,468430992873545735),(1301,572024229395554336),(1302,572025876515348512),(1303,1139537711398584407),(1304,4612172464368527114300),(1305,108312969494662),(1307,120960574849205),(1308,972895727079120967),(1309,572024229395554366),(1310,69826370846779),(1311,1824027674583752780),(1314,68725181653069),(1315,33853944789827131569438764),(1317,571992890025566240),(1319,314465183056012789434441646124),(1321,1783495277937418316),(1323,563003284902903825),(1324,9297978721614351212598),(1325,106115020128404),(1327,1139531663681945745),(1328,14295670958),(1330,549493036985049138),(1331,16174760113),(1334,463906499438460975),(1335,2089231806845254059076751080964100),(1336,468430992672694351),(1337,292766964148076561),(1339,563017030878896181),(1340,25389656068923175989297158),(1341,8191210153272293859463),(1342,572025879736934494),(1344,572010484829118496),(1345,7969808679346279424133),(1346,110621398472192531379150926),(1347,30831076793430702073430092),(1352,508966138433806372),(1353,563000535318634528),(1354,52232909922324),(1355,120960776315013),(1356,572019281995980887),(1357,436884899660742676),(1363,140203907358873),(1369,1787984030600568836),(1373,1139547610023633044),(1374,4612122903329531928601),(1375,1121523865665151129),(1377,4612068860133533720601),(1378,1139543212447015076),(1380,4686035998007800373303),(1381,139102718173337),(1382,139102651064473),(1383,869298093988085920),(1386,572025879736934462),(1390,571992890830938160),(1392,571992890495352854),(1393,571992890495377430),(1394,4685864843627626668057),(1399,1067415241073754160),(1402,117110136406169),(1405,423386197419933718),(1407,15369470133),(1410,47834460635158),(1412,38386715538020300621275180),(1413,88859885128367218314625030),(1416,563003285440069692),(1418,1153060607593275566),(1423,3689610048812018343940),(1424,563000534513369133),(1425,391858251249369095),(1428,572017632325853246),(1430,12282355862),(1435,572025879535558743),(1436,563003285574426644),(1441,1085494515601817736),(1442,3468379737510098706453),(1444,279803768650400330518922051588),(1446,9445746396616225054880),(1452,1139534415213011092),(1453,544992186538844167),(1454,1837521980522930254),(1458,454892702778163205),(1460,5192910944804581875748044407046296),(1461,33539064520742),(1462,84122438541444),(1468,47832447107091),(1469,563017029335531597),(1472,7969961813278951940243),(1473,8301994206003068993669),(1475,131956697145449),(1477,12953493652),(1478,131947905556497),(1480,9445818456959444689056),(1486,38386900045993434027507756),(1487,53332622811168),(1490,3763342978061292322820),(1494,136899398647832),(1499,972865490711134343),(1502,572013781216305199),(1503,3542193746401240399948),(1505,314474552341826793549437788213),(1506,4686022496006420889679),(1508,1783478785128718412),(1509,13503521126143398363185),(1510,391847256133115929),(1511,3763541157889266212870),(1513,382835107062530056),(1516,423386197419933721),(1518,549493036447842323),(1521,4685909891719199383577),(1522,572008833883758630),(1523,968361891083747464),(1524,1842007985816510510),(1527,436884902143983641),(1528,68726725238869),(1529,69827377856572),(1530,4686036006804967137335),(1531,2576175538225075449395465706487852),(1533,17114986961677228093904426061900455940),(1534,2089231806845364757556692634509333),(1536,222852783928994738480156295172),(1537,68723436593188),(1538,572024229798355023),(1542,69826370871355),(1543,68726725271643),(1545,15053106176229332729888),(1546,1842020078028251140),(1547,68726724976693),(1548,27203708975711765798461486),(1549,563012080190865453),(1553,3763397025106856566790),(1555,4612235519711716900941),(1556,1819524072808636460),(1558,563017029469773901),(1563,554003234286264358),(1565,309514329703916443748513726508),(1566,240189082819664412155060797484),(1567,14610114074992051601452),(1568,468430992672546863),(1570,4169432579004164341805),(1574,441403896880578610),(1575,123616465476733266517180420),(1578,572025878461669447),(1579,572025877991931983),(1582,1567320846489067599),(1584,68725584339004),(1586,563017030409134125),(1600,4501505510174120886311),(1601,572024230267854903),(1611,454899300049461268),(1617,1499262),(1618,1032246),(1619,2089014),(1623,68726725025851),(1625,441397847553171511),(1632,1837538475210555468),(1642,9482765964655509372982),(1652,1010193228048634083570570797104),(1661,7969714099905478312068),(1663,869299194304921649),(1675,15089828512194930057237),(1679,12953559217),(1680,1819489987679658030),(1681,391858251249393671),(1683,132506520682677),(1684,12282159236),(1687,563009333223759925),(1689,67623992074276),(1692,37782953708079374922121269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30b45e789330ccd 0x1eb41c085cd18ae 0x53409f858d07fe 0x26401f84e10a12) (w 0x124403880ac815f 0x354543834b08b2 0x1d342e68c57185a 0x26405787ad0702)) (q (w 0x4fc2c683ff0046 0x13840048509029a 0x33040284009807e 0x1c00487aa807f) (w 0x1d9408387888013 0x4845b4863305c2 0x90c291840b0842 0x142c0c7849108b2))) (q (q (w 0x173461680d50f4a 0x1634512838118ae 0xffc0a687ad027e 0x2400387ab0b92) (w 0x25c26740518046 0xae40848789165a 0x1e94285818f0922 0xe0462b85cd185a)) (q (w 0x1eb409f858d144a 0x1c3d583ff029a 0x1443a680230012 0x345c5e1829080e3) (w 0x25e1ff8c5704f6 0x349c0b883fb0019 0x25c3b283ad037e 0x1d3410c80710eea)))) (q (q (q (w 0x1164248818f00a2 0xe0406a850b070a 0x17346168c570f4a 0x90c3d68a250f56) (w 0x53409f858d0012 0x8c00383ff0a46 0x2fcc10788be8013 0x11a446b405185b6)) (q (w 0x1c635686f312b6 0x25e2e784490bd1 0x224204cc0070f65 0x2b6096812b01e2) (w 0x1e5c3c580090f19 0xadc15a82aa815f 0x34e0698418818f 0x30405d850f07f1))) (q (q (w 0xab4011865b160a 0x125c02240bb81ea 0xffc07a89330856 0x262c3c440458f42) (w 0x126430680610f5a 0x24cc215850f0922 0xab402287a107fe 0x1bda022c0f50556)) (q (w 0x347c1aa40d5861a 0x1e2431880730336 0x2ec3d4804501aa 0x11607a82ab060a) (w 0x1e8c29282710f4d 0x102c2db89070f4a 0x24ca039c0090f52 0xc34157897b0a1e))))) (q (q (q (q (w 0x16d43d680730f12 0x1d9407a83ff02b2 0x11413d80090f52 0x12b41968980808b) (w 0x4ec026841680e7 0x42c1b88439032a 0x1c01a87b4809b 0x35654a82ea8177)) (q (w 0x210a080c3bd18a9 0x54a083c3bb0772 0x148c2ab89650c52 0x4961bc82750486) (w 0x4fe11782370a3d 0x23220a6c4a9065d 0x115a0a9c17b04ae 0x21120a4c14908ee))) (q (q (w 0xedc30941598a2e 0x1f1c2e187e482e3 0x2634266418797c6 0x2f2c2c689bd0c7a) (w 0x28ec0e886990e42 0x274c15d8b6b181a 0xce42e484bd030e 0x81c44782cd0bf2)) (q (w 0x276423c80f102e2 0x19418689cb1192 0x17920ddc50902fe 0x13dc339895b08ca) (w 0x173442582d11476 0x276428481bb03bb 0x2324103830d111e 0x7720ddc06502fe)))) (q (q (q (w 0x81c186888f13b2 0xddc377873c83bb 0xe3c5e5838d04ae 0x1a6400686af0e42) (w 0x2e940e8800f0d22 0x2dac6068a3b0392 0x61c4e984b50576 0x1f0c3b588c703ba)) (q (w 0x3ac103888f17c6 0x276423c80f102e2 0x19418689cb1192 0x28da007c1bb02fe) (w 0x19d41624065891a 0x100420183851612 0x26f41eb41718b62 0x304c24b8493070a))) (q (q (w 0x152c2798bf2830f 0x77624c84fe8377 0x1a8a101c9450555 0xf8c5f9425786fa) (w 0x235c0b585e884e3 0x12dc266416b8b9a 0x131c1ca85e4856f 0xc2c32442c988ca)) (q (w 0x28403d836485c3 0x62413b806f0146 0x165c1048258865b 0xf4c02942598b26) (w 0xcbe257897e80a7 0x14621a5c4af0d11 0xe5c47c4355877a 0xe0601a87aa86df)))))) (q (q (q (q (q (w 0xb0a1cac0ed14dd 0xe5e2ea82810622 0x30fa1d6c6271125 0x19a406489c90616) (w 0x740da868b0d0e 0x7d647781f48777 0x1f7204cc0350131 0x239a1e9c0991592)) (q (w 0x145c4704235846a 0xf9613a88a087af 0x6343d3862f0469 0xfe624c893a846b) (w 0x8e20a4c4a90291 0x8c42bb81cb1196 0xedc13743fb8626 0x72c4ec8238881f))) (q (q (w 0x8c618982310aee 0x8e601a80070f6d 0x2fc18b82d31219 0xb2436a81610d7e) (w 0x10bc2d4840506da 0x72c5e6842b041a 0x105e13d80f5055a 0xaac063822f13b9)) (q (w 0x13bc364442f855a 0x217448884150042 0x60e2e28182888b 0x1ef2229c27f17b9) (w 0xaca22bc7c90012 0x1ed2024c04b0092 0x1e9a22dc7c30012 0x4044aa42b98572)))) (q (q (q (w 0xc844b7864088ef 0x424190896e88f3 0x64c1918275069a 0xbe413c44878f4e) (w 0x18a40be873304f3 0x12642e3879e8953 0x1d3419184a90992 0x13b2254cca30f42)) (q (w 0xc8c2548459031a 0x12be19188468953 0x5f44b788f70641 0x12de3a687a10e66) (w 0x45c014803303d1 0xc8420c841d088e 0x12dc05b826501c2 0x118c3ce84590646))) (q (q (w 0x12a43d584af12de 0x68c01240338f42 0x1e9c2438033004b 0x1c52019c2b9046a) (w 0x2fcc148855104fa 0x1a6c2518a3a81c3 0x173407082d30ce6 0x126c2bc884281c3)) (q (w 0x68e1078294822f 0x1b620f4c2db17e6 0x6c40178645022e 0x996148829504fe) (w 0x1e9c13a818d0e35 0x38408b8a468643 0x130430140e183d2 0x17143d2821712ee))))) (q (q (q (q (w 0x16bc13e80e104ca 0x7a41908bf30522 0x117423282a10672 0xcc30e87ad0b9a) (w 0x1e843d384a90f56 0x386243874d0572 0x21c2b481d30495 0xd34399884312de)) (q (w 0x45e0bc817d0982 0x1b5c10b84991509 0x2e4273828b0b66 0x171410b87a48497) (w 0x92e125828f0b5e 0x3406985c7088d 0x92c3d185350382 0x118c3ce845917e6))) (q (q (w 0xdc36a871f0db2 0x45c5158385066e 0x1eb42e6832304ea 0x119422e80330c3a) (w 0xae425487ab0f42 0x2e405f82350f4e 0xce243874d01c2 0xc8c01982cd1341)) (q (w 0xce07080b708b2 0x17342f482cd1291 0xcc13a85c10f5a 0x121c25487ab0646) (w 0x2522019c2b90f4e 0xc8c17880d384ea 0xce3d380330eca 0x3863fc863b1151)))) (q (q (q (w 0x1efa05dc0bb0f85 0x2643e04117857e 0x7062328bf68133 0x300202ac05502ed) (w 0xb3c400424b817e 0xa4405c880884cb 0xb5c06182948517 0x212215fc7890f3a)) (q (w 0x63c0ae43218186 0x121e517879e8833 0x128e2ae88b30019 0x1a92254ca3f0a59) (w 0x14f446144af85b2 0x121e24387aa896f 0x133e0038ac30f55 0x13460038b390f55))) (q (q (w 0x1c3226bc49313c5 0x39c52d44df8a7a 0xc1c03a40e78eca 0x138e49780c880eb) (w 0x24e407c801d0c95 0x2de414782910782 0xab613d88cd055a 0x1e8a273c18912a5)) (q (w 0xb5c4a6891b04a6 0x10417b44eb88c6 0x2b8c46c829305ef 0x1eb2276c27b061a) (w 0xbdc15444ef87a2 0x136a17bc27b0556 0x24da240c4810b12 0xbb425b44f388c6))))))) (q (q (q (q (q (q (w 0x33ea176c53d1462 0x18e0c880631506 0x5d225bc2cd1621 0x56a0bac087066a) (w 0x5140ba82cb05f6 0x1c3c6415b81a2 0x119c48141758f16 0x13de5c6873e866b)) (q (w 0x1e7a287c57112b5 0x152e3d58547800e 0x1e7a2a6cc231155 0x8d43c4454f8b86) (w 0x155e13788188aab 0x1eb22acc2db0d3d 0x2b243c4455b8b7e 0x1e9c53e87ac8abb))) (q (q (w 0x12442da85b70f4a 0x151c3ce455f8f56 0x157c2a3c4fb0b72 0x157c21d87048abf) (w 0x158e382855e8ac3 0xffc030850b0f55 0x158c21b879f000e 0x1eb43c485610f3a)) (q (w 0x157c2c682350f4a 0x157e2da85b70922 0x1b1c190840d057d 0x119c53e849f0db2) (w 0x149419c890b08be 0x1d943d6879d00c2 0x148c29287a31176 0x1e742db87a500c2)))) (q (q (q (w 0x16ec022877480c3 0x20ac21b879f0f3a 0x11621d84bd0b92 0x1e9c03083570f11) (w 0x1142db87a50e0a 0x1eb43ce80070f56 0x27143d342bf8b6a 0x16dc3d28705057e)) (q (w 0xafe434879d008a 0x65430684d913c9 0x1eac29288f110d2 0x1d344db85470f4e) (w 0x1e942af84e1057e 0x1142da87ad0b6e 0x151c45142bf8f3a 0x16dc3d289b7157e))) (q (q (w 0x1dd429b85b50f5a 0x1843c443218b76 0x1eac2dc86310f3e 0x1c142a385cb0f4e) (w 0x1d3429b80450b6a 0x18615f87a30642 0x11438288770f4d 0x1eac2e685b70f4a)) (q (w 0x16d43d6806109f6 0x171c3ba42bf9356 0x1e8a206c79f0643 0x1e2431881e306ae) (w 0x13ec3d387ab057e 0x1eb42db87a50e0a 0x184022c0450b6a 0xafe18382e080c3))))) (q (q (q (q (w 0x902170c2f10ec9 0x1fdc3b242f18a2a 0x72c0e6825686af 0x1fe4584847484af) (w 0x127c1898070886f 0x210c4258995184e 0x30a226cc5cd10be 0xc34226427184e2)) (q (w 0x8861108764889b 0x1d921d6c3f30759 0xb5c4a640d981b2 0x151e2a185ea87e7) (w 0xd2411588b91069 0x1174264455f868a 0x15cc4fa85968ac3 0x9f44f3828a8ac7))) (q (q (w 0xa2e2e6895705a6 0x2ca43ff85171189 0x29dc1028d328acb 0xf8e16a83e30692) (w 0x1d920dcc1b90ec9 0xa6c3b24297852e 0x70e0e187648537 0x1d9214cc2990ec9)) (q (w 0x38c3b2429d853a 0x346068876481c7 0x1d92066c0cd0ec9 0x3a43b240dd81ba) (w 0x6f60de876481d3 0x1d92174c2e90ec9 0xbfc3b241bf837e 0xbf617e876485ff)))) (q (q (q (w 0x1d922bcc8850ec9 0xbec3b2457b91a6 0x15f64ae876485f7 0x1d9210dc21b0ec9) (w 0x231c3b2457f917a 0x2e00587648b07 0x1d922c2ca610ec9 0x11f43b241c7838e)) (q (w 0x162657a876488fb 0x1d922cdcb810ec9 0xb2c3b2459d8ca2 0x167e46887648597) (w 0x1d922d0caff0ec9 0x21643b245a39716 0xa1614287648b4b 0x1d922e5c5fb0ec9))) (q (q (w 0xa240ae45cf9346 0xbce179876482bb 0x1d922ebc86b0ec9 0x1943b241c5838a) (w 0x1766393876480cb 0x121a20cc2890831 0x18c3b242898512 0x56e0ad876480c7)) (q (w 0xd7e1af889516c9 0x4c20985b11241 0xf0c1754015802a 0xbae2e686050ff2) (w 0x121e06289fd0529 0x30622eec99514dd 0x165460782b513ea 0x210c4258bf3178a)))))) (q (q (q (q (q (w 0x137a2efc5cd184e 0x2fc430a867306b6 0x25b4165435b8a7a 0xba414e44df85f6) (w 0x8ec12280a085d3 0x106a11dc2fb034a 0xb442574245887a 0x151e2328546895f)) (q (w 0x2e422f0c53d0bbd 0x2cdc26c45ed831e 0x10541b7844489b3 0x11122fdc5cd08c6) (w 0x2602222c911138e 0xe640b843cb8796 0x5a0b8c411082a 0x5e12d808107c2))) (q (q (w 0x17a453b839d0aa1 0x28ac339408185ae 0xf9631483e48733 0x2c422a8c2bf100d) (w 0x118c1f982d704a6 0x8cc11b88cc84a7 0x174429e8b1e846f 0xfce2f48b210bd6)) (q (w 0x219a2f4c5ab0bcd 0x3d45ec88e102b2 0x11d20acc0bf0932 0x126442244758592) (w 0x9c613883448bd7 0x1b0421580f50629 0xfe45b803f080a 0x11741048a2d0731)))) (q (q (q (w 0x5fc1e2834908ca 0x173416b88a914ee 0xc5624a85608413 0x16521ccc53b13c9) (w 0xb5412a828f041e 0x1586167872c8857 0x9542ca82130685 0x1dc07181628687)) (q (w 0x165610288be82c7 0xbda2fec9710829 0x1b3419342f78186 0x28f4302869b0b4e) (w 0x27d41148c368bff 0x183602981768c17 0x10646680411031 0x85620a83910429))) (q (q (w 0xb5c6978d391621 0x93c5f7439188c6 0xe402f8c2917d2 0x4b464b835f0abe) (w 0x5fc4e680c3100a 0xd7e2b58388849f 0x1e7a109c21308e5 0x1843d44389806a)) (q (w 0x11ce0de829c80c3 0xc6a2afc0411845 0x1613d8005014e 0x29e2f883af0be5) (w 0xc6e189898f1199 0xbec2cf83570019 0x17621d7c2dd165a 0x17c669485d981c6))))) (q (q (q (q (w 0x30a456a43af875e 0x127424f86d511c6 0x15ac2e6839b184e 0x30341878b9c8c1f) (w 0x15ac56a8a7d184e 0xf22308c5cd11c6 0x41e0838575093e 0xf262b58c371019)) (q (w 0x18fa30bc30d0961 0x13d230ec0ed01e2 0x187449f8bd30076 0x13d605486830d1e) (w 0x18ae18980510e31 0x1f22317ca590eed 0x1de231fc7bd000e 0x193e3bd87770012))) (q (q (w 0xb9227ac27b09e9 0x6442c04087810e 0x12bc4fa8a4a8323 0xc5436a838504e2) (w 0x9c62e6818114ae 0x2eda172c0d90b45 0xa6a087c193021e 0x249c27b40cd819a)) (q (w 0x13de0c98be6862b 0x1e822c0c5290045 0x21a22d1c1fd1672 0x36c122465183fa) (w 0x7260e488cc848b 0x249215ac2b51479 0x49c09680ed01e2 0x196e1e189548ca7)))) (q (q (q (w 0x16ae2d589311906 0x29232ec54313c9 0x206402080a5803a 0x1d0400487348cd3) (w 0x86c09e466b8e6e 0x9c14d46778092 0x4240bc80dd0266 0x4cc33b89ec8cf7)) (q (w 0x19ec084817901b2 0x28cc08c81de8cef 0x220c20e829b0662 0x77e24180ef0b0a) (w 0xfbc03b80270491 0x240bd800d0e6a 0x46433b81790e9a 0x5b433542498226))) (q (q (w 0x340bd80270056 0x46408982490ea2 0x9e2e4867702f2 0x221c01384591151) (w 0x1eac16682fb027a 0x15e414c829b0436 0x17040ef84570292 0xfd404e40278b8e)) (q (w 0x14cc0b7838d029e 0x20c0a482b10096 0x4661e3813c8057 0x5ec335802b0566) (w 0x344694800d0e9a 0x171c0ef802701c6 0x9e2e4867702f2 0x346397817f0e71)))))))) (q (q (q (q (q (q (q (w 0x38e0bd81810ea5 0xcc4006804908a9 0x1f3c2c2888304ce 0x1f34011860f0f62) (w 0x1f4c2f885d90b8a 0x5fc3df87d5022e 0x38c06885c70e9a 0x5e42e080270cee)) (q (w 0x2cb417d85a081a3 0x17142f880d110aa 0x19dc013874d02fe 0x3462dd87d0804f) (w 0x5fc071c5bb0eb5 0x34633b802701a2 0x9c0bd85bb0e81 0x9e013867701c6))) (q (q (w 0xbec0e1859f0019 0x38e1d78331027a 0x124015823b0531 0x11c41f781190566) (w 0x17c401380e30106 0xa5a013c17901a2 0xd4123402b8372 0xe4c5df40498ef2)) (q (w 0x1a60ce806881a3 0x2202071c61b0695 0xfe40fe41138226 0x52618082248233) (w 0x65a0a7c4f303f9 0x62c251416d8aee 0x3160628b6482df 0x143a0cbc22d0c15)))) (q (q (q (w 0x4c402341c38ae6 0x4c62e683c4808f 0x41a0efc18b09bd 0x14a41cd410786da) (w 0x5606080148437 0x136210bc4dd042d 0x88c1a242258046 0x6fc2814223868e)) (q (w 0x47608e8478845b 0x13a11dc1e90fc1 0x8cc2d5404f93ea 0x91e15582af0502) (w 0x13341dc8097056d 0xf3c32281f0812f 0xefc01f4217842e 0x2cdc47082c901be))) (q (q (w 0x1264564842503ba 0x319412342498b9a 0x91e2e6830d1906 0x2fc09480130525) (w 0x2d6c01d8bd28027 0xac64bd87a884cf 0x1334265849b16b9 0x12fc2b18672856f)) (q (w 0xc062e684650936 0x3f434180030369 0xb3c16a864d0c92 0x73414882931a42) (w 0x9ec15482f70556 0xaae2318d2e81fb 0x2c21a5c2730145 0x145449f40b183b2))))) (q (q (q (q (w 0xdb62d680f51266 0x1d3a1c9c06d1705 0x6d21d7c75d006a 0x300c14883b9803a) (w 0x1a1434d82d304fa 0x76408f82b284fb 0xf40218128823f 0x10e0a580b4807b)) (q (w 0xbb205ac1bd0b11 0x10c20a5c90d016e 0x28e44be42ed8c1a 0x37423943bf90f2) (w 0x4de509813681bb 0xf16186834f0975 0x21720edc1db1685 0x1cb200fc021003e))) (q (q (w 0x15dc42543c785a6 0x12640fb43f5861e 0x8040dc81f287f3 0x203a20ec1d50096) (w 0x6fc28344258956 0xc140e444558a6a 0x107620e81ea8393 0x1cc0a689830719)) (q (w 0xbf4015414d8866 0x1e74011879e8057 0xa8c3c542fd86f2 0x1ddc01187788547) (w 0x11c61038c4488af 0x169217ec5bf05f9 0x16fc3cf44738372 0xde4251c02308f3)))) (q (q (q (w 0x118c04b84c88957 0x1a1c388409785ae 0x2db409944d9836a 0xa741ac84b689bf) (w 0x12de29a81bf0a06 0x115629d835908a9 0x1052003c00708f1 0x12dc05b891308aa)) (q (w 0x1c3d5846304a6 0xbf425185230486 0xbf645c8394800f 0x7ca225c44b1899) (w 0xba4130841d12b2 0x33429a80d90b4a 0x1c3ce4261837e 0x11e2003c7a10f12))) (q (q (w 0xe32003c0070012 0x27c050807b010a 0x48c12b82ae810b 0x1e003879c813f) (w 0xa72040c4d90101 0x11cc16542578b3a 0x9a412e82ca85d3 0xb84195818d069a)) (q (w 0x10760cf88b08597 0x2a9c3a680c30b45 0x16fc00384ab0f3e 0x243ce40078f3a) (w 0x1c239c79f08ab 0x6fc14240078b7e 0x1e7c01185230486 0x1e3ce80070b7e)))))) (q (q (q (q (q (w 0x111613d8b210889 0x276a093c40f024d 0x300a207c3c71376 0x2fc30f85d10102) (w 0x1aa412d8a57081e 0x11bc1a2822b04fa 0x20616b817f07c6 0x9f61f184c11641)) (q (w 0x187a207c5491a5d 0x26e1e382910136 0x9ec1dd827d03e9 0x9f648783ed003a) (w 0x213223cc53b0a01 0x1952251c4631232 0xb6c58f44ab84e6 0x12de486885d078e))) (q (q (w 0x4ea26cc5bd000d 0xd643fe413b8ede 0x6fc28085030a76 0x141e2bf829689e7) (w 0x2b449c8093068d 0x5fc1ee83850daa 0x1e413580a28127 0xf84049426b8316)) (q (w 0x13ce29784f28127 0xc41d582f30539 0x14bc0df85010a06 0x19a415f866285e7) (w 0xee2064c01d0192 0x32bc60183c70a7a 0xf8c128868d0d4a 0xb5c0bf846f030e)))) (q (q (q (w 0x6bc00280c8830f 0x161f6890f04fa 0x305c2d48d231845 0x14f41d38985055a) (w 0x9ec160855105ae 0x118c2fe89128193 0xa0c20185b2835f 0xab617287548507)) (q (w 0x1e4215fc2d313e5 0x19a41f642ad855a 0x29b417e8a9a8583 0x243a17ec17f04f6) (w 0xb3c17e42c18582 0xbf60bf83b7121a 0xdea1d3c44f1901 0x24fa029c05300aa))) (q (q (w 0x6741fb405584de 0xd1c0cb8be886f7 0x65e45c8c29068a 0x80408280cb0085) (w 0x14840458079001a 0xbe404280a10146 0x12d43d5404384e6 0x22e266807988c6)) (q (w 0x1e2425a863504c5 0x1eb425e85c90952 0x1322131c7a70b7e 0x22c18a826300f2) (w 0x1e63d389e1071a 0x5dc02c81c90ee9 0x341bb808d0b8e 0x8643b784f701ae))))) (q (q (q (q (w 0x12a43c481890216 0x133426584590922 0x1662df87ad13c2 0x42c135831d0321) (w 0x1eb424884a90f12 0x1e22045c06f0b7e 0x118c3d5852d0086 0x67404584c908b2)) (q (w 0x1641ec831500de 0x1e41c583b50daa 0x1eb44e687a713c2 0x10e3ce874d0b7e) (w 0x1eb4529826f0641 0x2d2426540598b7e 0x5401c805911d2 0x20144f089cd025a))) (q (q (w 0x1e743d687a70186 0x10e02180598b7e 0x74203cc323023d 0x7e45b589950ad6) (w 0x1dd4486847105be 0x2dc457803700f2 0x118c10c876f09ee 0x1a4c24884cd08b2)) (q (w 0x1e2451f86b714a6 0x16fc3d6838f0952 0x1bc03d834a80f3 0x62403c83d9062a) (w 0x1e9c1c784a90f12 0x1e2203cc5bf0f5a 0x1b5405182730a5a 0xf6c037807b033a)))) (q (q (q (w 0x1e426583d9062a 0x1e9c02c874d139a 0xe3c2df879d0f5a 0x44409940438086) (w 0x30a44fb834680b3 0x243203cc6d5149e 0x13a03dc85d13ba 0x282027ca2d04e2)) (q (w 0x22e0c583f706ca 0x1e92046c62904f1 0x191c0cb826d03b6 0x124402c89a9016e) (w 0x16fc3d6810b0312 0xd144ec8d208147 0x28c3ba830d068e 0x28fc3b788250f12))) (q (q (w 0x118c23082190f56 0x124426682b708b2 0x44a06bc5bf0f5a 0x28e051876f0196) (w 0x1dd413d830d0589 0x28fc1c2866f0146 0x126c3a6842114a6 0x22a051c5bf0f5a)) (q (w 0xcb439940cb84ee 0x1eac25a80a307c2 0x2f41ec89cd012e 0x1eb43a680d7097e) (w 0xc6c33940978b7e 0x17340288a45057e 0x209408e87ab0eea 0x12fc04b878904ea))))))) (q (q (q (q (q (q (w 0x273424d818901ae 0x25e3a685bf0f5a 0x1e410e82d50691 0x1e651084cb173e) (w 0x1ccc037827706f5 0x1e41da83dd071a 0x1eac4128789096a 0x25c26584c908c6)) (q (w 0x1eb44e6858d0e9a 0x93c3c440978b7e 0x104c3ba83630066 0x28fc4ce80ed0d8e) (w 0x118432c833714a6 0x126c06184cd056e 0x12fc10a40a38f5a 0x30c3d6849b0146))) (q (q (w 0x32c39940a3900a 0x163403c83dd096a 0x16fc3d684cb07b2 0x194c1ee86d880f3) (w 0x1e240198775024e 0x2e7c26587ab00f2 0x5401c80a31276 0x30c402812d00b6)) (q (w 0x1e743d689cd012e 0x56021858d0b7e 0x9dc1fb83f10115 0xd0457785f68073) (w 0xcc458a4043859a 0x22b402c4079823e 0x1dba02cc06f00d2 0x13dc0af8069828a)))) (q (q (q (w 0x25e67f85968117 0x28e18982370c11 0x1a40b940cb80f6 0x42c03c805880d3) (w 0xc3417b890c80b3 0x131402180590eea 0x18f43d3842108b2 0x245c3d584b50072)) (q (w 0x604399806f0f5a 0x17242df833902f2 0xd046744043897a 0xb1420a80fb0cea) (w 0xc3444782f702ca 0x2f42e3877504f6 0x12d401c87a70086 0x245c39987ab00de))) (q (q (w 0x1d340bc84210302 0x22a01cc5bf0f5a 0x1eac03d82f9016e 0x130423180df0146) (w 0x16fc3d6817908b2 0x180404b40438f12 0x7c3214059860a 0xb1417b866d082a)) (q (w 0x1e605e827b0082 0x164c17c895b0f55 0xd3202cc60100b2 0x1e9c53384f702a2) (w 0x51402c81470ede 0xc14189831102e6 0x126c24a810b00f2 0x5e421084910986))))) (q (q (q (q (w 0x10c3c485bf0f5a 0x13da02cc74d0072 0x9cc0508083115e 0xf643c4831500de) (w 0x209407087aa8117 0x164263808b04ea 0x1e242e387750086 0x16fc3d6874d0072)) (q (w 0x32a01cc01502f2 0x10e260846301be 0x2dac4ca856b1749 0x9ec217807b01e2) (w 0x52418e808c80b3 0x1ee3d385fb0f56 0x1ec02c8903096d 0x10542d4801f0636))) (q (q (w 0x6ac02180bd0822 0x1dd440188ff0416 0x1e243998273023a 0x5fc0be80c30f5a) (w 0x540bc85bf0072 0x242430440158f3a 0x170c1bc40398c06 0x90c56287aa8087)) (q (w 0x130401c40598a46 0x308c4ec8233068e 0xb3c02180590a12 0x13b448681ab0416) (w 0x2364020807905ee 0x10842ad830d122e 0x1eb201cc321002a 0x16c0f9824d1192)))) (q (q (q (w 0x5fc490812d0356 0x148c2df80390186 0xe6190827b002a 0x18ec03c40598f12) (w 0x20943d584631152 0x10c13a874d033e 0x54210855b00b2 0xc6c35a40438642)) (q (w 0x130423185a901be 0x7c1db84150826 0x9ec490820b0186 0x138427a40599006) (w 0x16e1bc8b870a12 0x1a0c2fd861d085d 0x248410580c30152 0x16c2c6880304f6))) (q (q (w 0x16c2e18a2480b7 0xe402187ad00b2 0x1e7419080150b7e 0xe615a86b4802b) (w 0x1ea2021c6f70f51 0x745fd40598b72 0x22fc487830704aa 0xb5c55e834914da)) (q (w 0x14c218405b84f6 0x7fc1df4053821a 0x1bf41c6407b861a 0x189c256818f0bda) (w 0x186c2f6838c8117 0xe32046c18f01c6 0x189c1d68057084a 0x28621c84ad012f)))))) (q (q (q (q (q (w 0x28e3c784630f31 0x1e2a054c58d0aa9 0x118c3db40bd8146 0x22243a740cb8fd6) (w 0x386288800c81af 0x1562071c56f070d 0x229c0b440ed85a6 0x6544c140fb821e)) (q (w 0x28631380a1090a 0x41444f876f0839 0x18940c24105826e 0x994537410d85f2) (w 0x242087c27b1396 0x6541b8898100e6 0x28fc4de865c80e7 0x13fc3f04091892a))) (q (q (w 0x2582088c49d0ff2 0x29ba089c0f504f6 0x59c046411d88a6 0xb9c2f3408d8906) (w 0xc7a08fc5cd1152 0x36c08481891106 0x4b62468a5e8213 0x1e7a034c0690269)) (q (w 0x18942f9414980b2 0x1e243d582f9091a 0x4343c541518f52 0x1e7c0fe81510f76) (w 0xe6a086c0590f52 0x26aa0a8c4990a4a 0x7b20afc7a117c6 0x59629b874304be)))) (q (q (q (w 0x1ea43cf815f0ded 0x1d32086c10d00b2 0x1e7c0fe88291596 0x139a0b4c059021a) (w 0x5a43ae80db087e 0x1e72086c7a9021a 0x5ce3cf816983fa 0x139a086c10d00b2)) (q (w 0x554240417781b6 0x1ac0b2418b8b16 0x123c1d283fd09fa 0x7542f78b4d09b6) (w 0x62c29f889902aa 0x10ec1b586230912 0x1ea43d58abb01ca 0x1e7c0fe879d021a))) (q (q (w 0x18641ef410d80b2 0x59622e82be82ab 0x238400984d702c1 0x1264106827b01ea) (w 0xac443787a08317 0x1eb20c8c10d0292 0x1ea40c8878902aa 0x329c16b898882ab)) (q (w 0x124c0bf810d0daa 0x52424c87ad092e 0x4340aa82d70a8e 0x329c0bf805a8323) (w 0x6441588a7d0f5a 0x1e9c3d08155021a 0x16c205882880b7 0x65e0bb874c8323))))) (q (q (q (q (w 0x30ea02dc05b0322 0x2a5c1b4419188ca 0x69c31884db074a 0x18c40f184830876) (w 0x1ea402d87890876 0x2fd42da87c8833b 0x1ea42db80590f86 0x2b943f341a7821a)) (q (w 0x13ba0e4c5b707a2 0x120c21d81c917ea 0x6743d4805b034e 0x6763d489ab021a) (w 0x16c0ce82450e99 0x14dc129405b8f4e 0x16c3d4879d0f46 0x6763d0810d02aa))) (q (q (w 0x67429e82ab0f39 0x1e84086815500b6 0x2bea02dc0610f4e 0x18624c85eb07ae) (w 0x2a63d480a900b5 0x1dd4021814915ca 0x1e82021c7a90b76 0x7f43d5879d09f6)) (q (w 0x526021874c821b 0x1e740218829032d 0x13241f484c68087 0x16c29c84ea82ab) (w 0x1643cf81fd0f52 0x65e3d080a90086 0x1e84054839103f9 0x1643cf8043032e)))) (q (q (q (w 0x16c3d48149136e 0x16e0ac88748087 0x15634f8c2300a9 0x19e2054c4e90521) (w 0x125440c814104de 0x175406f83110586 0xa4405c88bf003a 0x83c10f414184f6)) (q (w 0xa4400e80b914de 0x526021827b117e 0x29f20acc2071401 0x126c30140918122) (w 0x2ec3f241978ae2 0x1a7c4f785568177 0x67613d82bf1642 0xa5204ec09d01c9))) (q (q (w 0x146a072c801163e 0x163c0d3c51908a2 0x16bc04d82c704a2 0x7a409f87e08137) (w 0xa2a09fc3c715aa 0x255c4f4811101e6 0x17a414841118b9a 0xccc53d816e8393)) (q (w 0x5be0d284830966 0x191c03bc0771045 0x1ac1f7826b02ba 0x576259818f0b0e) (w 0x1e1a045c4b50115 0x5320d2c7790b7e 0x5363c48633031a 0x76e60b82e7057d))))))))) (q (q (q (q (q (q (q (q (w 0x78e4f88c230551 0x7a63cd85bf0f19 0x7b63df85bf0fa9 0x2ff20a0c2d30281) (w 0x184c05441f984f6 0xfec1868ae10082 0x2a605c80bf04f6 0x7fe13d8a6d0729)) (q (w 0x722024c0490f09 0xbda0d1c2db0346 0x165456e41c9861a 0x724052420b85aa) (w 0x2b8c48788bf0082 0x1dd20e4c2d7061a 0x3fc009420f89ca 0xc342af88d88433))) (q (q (w 0x87e2a787a4843b 0x1eb210cc0030431 0x1e8211bc40b09b2 0x1eac126c78905c6) (w 0x9462ad879e849f 0x2ea129c5c30f49 0x10c10f84210512 0x5240ac803884bf)) (q (w 0x9ec1fd856b132a 0xe42a087a68073 0x10c2848789024a 0x542df87ad0642) (w 0xe612f80430f3e 0xe4092c1fd025d 0xb3c0ff40398086 0xc34571820b068a)))) (q (q (q (w 0x16fc0bf83b70f5a 0xe612f80390642 0xe40b983890085 0xb5416781f88073) (w 0x7e20a4c27b14da 0xd1445f8205060e 0x5fc17e81490692 0x18fa0a4c27b14da)) (q (w 0x99c4d6415989b2 0x7fe02180c3007a 0xe142e98a65109d 0x15d428983eb0742) (w 0xd52102c8d904f6 0x320c2ff86090b4e 0x5ec1db4263861a 0x98c2b5848b040a))) (q (q (w 0x7c5b2801908d6 0x2fa432586e70df2 0x272c02085611a42 0x2a442e890d07f6) (w 0x108413d830d0416 0x15d41b94019849a 0x16bc00fc1a71616 0xc00080ff0026)) (q (w 0x1a4435186d10c9a 0x1472001c5610d36 0x2a601e8a0906ba 0x11042d7827f0c96) (w 0x1a8c32486830006 0x249409440038ac2 0x9fc0d680a91386 0x5ec14882950b5e))))) (q (q (q (q (w 0xe00188b905aa 0x1a4435186d1003d 0x64001401f8d36 0x1e72054c24d0842) (w 0x3fe05b87a116b2 0xec4d640a98152 0x7c513803d0252 0x9342108561192e)) (q (w 0x2a407f84dd0086 0x6612f80390032 0xc9c25086cf0dfd 0x169c2e98519077a) (w 0x15dc18786050c12 0x100425087fe8153 0x842ba87030826 0x23fc08782630d46))) (q (q (w 0x30c054830d0416 0x325c00f402184ca 0xc26e81ff003f 0x6406182650042) (w 0xe412684210152 0x158400f401984be 0x4bc3cf401f89ba 0x7a087c04301ff)) (q (w 0x84054800303fe 0x45c08780090186 0xe412680430032 0xa343d3400384be) (w 0x149c01c87a10f46 0x97c02180030a52 0x10c2ad80fe8007 0x6411b80428033)))) (q (q (q (w 0x235a001c7ab0006 0x1fe444781c30602 0xf1c11d40199096 0x279c5598c02803f) (w 0x44421b87e10db2 0x17341648957032e 0x12643fc801f017e 0x2d14540402183ba)) (q (w 0xfa01cc4990202 0x8401c88b702ca 0x2cdc3fc82c9003e 0x87c02d849903ba) (w 0xc10480030b9a 0xe650287a48043 0x13643de40218042 0x10c2948090807f))) (q (q (w 0x272c1d388cc80b7 0x34c182884b0ff2 0x2434166805b0f4e 0x7ec35286a30816) (w 0x1e7c3c4801503f2 0x14413d82310b9a 0x103412880430282 0x94202dc0030042)) (q (w 0x16e001805b0412 0xe14076845d1151 0x7c05f82a50c8a 0x8343fc82c90316) (w 0x30140ee84990412 0x202a048c5cd07f2 0x125c26084650496 0x4c26b8417033a)))))) (q (q (q (q (q (w 0x24fc0e581cd04f6 0x3292054c09101ea 0x8402d80a90122 0x119410840a98006) (w 0x125c0a184ca81a7 0x16b44b1812a81db 0x5841528c4f182a 0x2fc232845d01a6)) (q (w 0x202076c0ed0172 0x5fc0c380ed0a4e 0xf1c15f80430292 0xf8c0a4822b0c3e) (w 0xb5c0bf8abd08de 0x8402d80910152 0x5343ce40218006 0x106a040c79f00b7))) (q (q (w 0x2043d040918866 0x4041b940818f4e 0x4c36882a70a3e 0x8c425b862b0002) (w 0x8640da40a984f6 0x1b4c14986850cea 0x31041b985af0d9a 0x4fc00f8101007a)) (q (w 0x14f456a81a30152 0x10c294856b0bbe 0x16c3d0401f84a2 0x9d43198352807b) (w 0x5e418287a10f12 0x117c233812705d6 0x200c222869f059a 0xf1c0d1827b0462)))) (q (q (q (w 0x7c3d3879f007a 0x177200fc251081a 0x255c206827b177a 0x2e405f85cd0ad6) (w 0x87c0018021003e 0x7c06182510102 0x7e0108003043e 0x1dd201ec875041d)) (q (w 0x16e3d087890572 0x1e9439588b301c1 0x5e422c82cd0086 0x256c09588d717e6) (w 0x127c112803b006e 0x18044f4893f00aa 0xc6c188879d10ce 0x17344ab8bcd01ea))) (q (q (w 0x2fc061820f0086 0xe4001801f007a 0xee4398788806f 0x8401b87a70f42) (w 0xc44009811c806f 0x3d41b68bbd00a2 0xf62e6827b179a 0x109c2d78013050d)) (q (w 0xa94352813f1882 0x1b641c2828b0d0e 0x177c613807f0a7a 0x2a642b58a7d12ae) (w 0x41c2e6852915aa 0x285202ac03d0086 0x16a03fc36f0a92 0x243201ec055007a))))) (q (q (q (q (w 0x76a02ac1a30226 0x1bec18b846906fe 0x30c1e682a50d72 0x72c0ce844b00aa) (w 0xdb4009893f039a 0x15613d8bcd01ea 0x1e243d683250ee9 0xdc01e80550f42)) (q (w 0x7e0108003003e 0x27a421480f306e9 0xde1c1849d080a 0x11a4061848701c9) (w 0x150c36886f9006e 0x279c5f9833f12ae 0xb5c2e681311152 0x5740ab809c806f))) (q (q (w 0x120c0b7806b07de 0x1ccc0b3818f1106 0x176c3d287ad0eea 0xfc16b833d0672) (w 0xdc3d080430012 0x10c2948610806f 0x68c04d8290807b 0x14a416b89db0ac2)) (q (w 0x1dc25c40558086 0x1ac1f7826b0832 0x12cc0b388830906 0x176c3d687750e66) (w 0xfc02a87a1016e 0xce401b8581007a 0xde16b8043067a 0x2e944ab85a91645)))) (q (q (q (w 0xf6185827b0192 0x178c225856d01a1 0x14a41b681f90856 0x4c1f980b9007a) (w 0x243c183830b127e 0xfb45e680f5099e 0x10c16b803704f6 0xe4572820e8027)) (q (w 0xf8c6144037803e 0x12744f487f90246 0xe74083811f053e 0x2416b88a917e6) (w 0x7dc017403d8086 0x26ec0d88673093a 0xfd42b081a3052a 0x22a45f9839d020e))) (q (q (w 0xf43d0402f85ae 0x232017c013005e 0x1eb43d3803d8966 0x1e840218009007e) (w 0x840098037005e 0x1e72009c003003e 0x30c05b879f0122 0x8601087a10026)) (q (w 0x1e7c2e3890d0ee9 0x7c010801305ae 0xeba001c74d0006 0x15c039401383fa) (w 0x1de418289b0803f 0x1f0c00186170962 0xbe08280028043 0x1e743d082450005))))))) (q (q (q (q (q (q (w 0x10c10f87a10012 0x15606d8002806f 0x207c02dc0cf0005 0x42400140738726) (w 0x12040c77500ef 0x1601b80030242 0x102c28480350f56 0x23612880810086)) (q (w 0x48414780a50521 0x36c09640918006 0x170c3e380030e6e 0x89c11483470302) (w 0x10404882cf043a 0xdc40c820b1156 0xc3413d840b0a12 0x1424258808d0102))) (q (q (w 0x26e040808d061a 0x26c01a8ac90f55 0x10c2848037011a 0x14ac0a5408d8102) (w 0x10c1c082508137 0x199434984e2813b 0x9ec07c8090814b 0xc09081f48153)) (q (w 0x9ec148828f003a 0xc5c23282be8173 0x24fc11780b91792 0x29435d80a91032) (w 0x4841478291003a 0x7601b827b0006 0x11a052c08d0f11 0x4cc255876f028a)))) (q (q (q (w 0x89c3d680db0656 0x3ac07c805b03c6 0xb3413d81930606 0x94400e82d305b6) (w 0x274284840b011a 0x1dca00ec003014a 0x743cd894f0746 0x1dd202dc003011a)) (q (w 0xc00e805b136a 0xd4413a8634803b 0x64c18282cd069a 0x12f42e487f90172) (w 0xc02184990bf2 0x102c3c487ab00b7 0x142401b801d011a 0x17143ba8043006a))) (q (q (w 0x23631a83de803b 0xba04ec43501f5 0x743cf402f833e 0x7600180a5013a) (w 0x10c26c855d0f59 0x1f24010878c814b 0x142401b84d9014a 0x740b98043003a)) (q (w 0x742848037002a 0x11dc46a40218086 0x126459b805b01be 0xc6c02885db006e) (w 0x8fc27340518b9a 0xc0108193026e 0x12f402185c90886 0x5400e8509006e))))) (q (q (q (q (w 0x10c00e8509006e 0x8648b8776803b 0x1fea00ec01d0ccd 0x24d424c84d10e12) (w 0x740028792806f 0x1b54069840e800b 0x24e424b84930d4a 0xb5c16080b9060e)) (q (w 0x484536827d0782 0x143c4827b0006 0x10c01a87ab0816 0x26c2f183ba800b) (w 0x13541ec861b0f4e 0x10c205812109a6 0x65448782d7087a 0xfb424184b30006))) (q (q (w 0xcbc23f84d48137 0x12cc04d83790c36 0x743c487ad032a 0x1eac0218003087a) (w 0x143d08043006a 0x26e00e87a4800b 0x4cc1008147008d 0x12ac075825d04d2)) (q (w 0xce41668303069a 0xbc44f74047833e 0x24fc203822f085a 0x11c0548a791032) (w 0x102c090832b02ee 0x25e406d833904f6 0xc3d68aa706f2 0x11e04d8043003a)))) (q (q (q (w 0x2e445f84bf0bc5 0x1e9c0238b2105b6 0xc3d68aa706f2 0x10c13d840b003a) (w 0x1402180350f56 0x6a421e8072808f 0x1402380738f42 0x1604082510006)) (q (w 0x1e24023cac90ee9 0x12745df4081800a 0x22a43fc839d093e 0x102c18682d717e6) (w 0x1404087750f12 0x20602180350f56 0x1cc02dc05b0ee9 0x10c01a80050816))) (q (q (w 0xd43d580030102 0x163cf80770086 0x863c48ac90041 0x2457182d70151) (w 0x843d0864f0f12 0x7400280070f5a 0x142c02840218086 0x8c1bc87750b1a)) (q (w 0x10c24c805b07fe 0x1e82028c5db003a 0x84028805b88aa 0x1400387ad02e6) (w 0x1e4a010c043003a 0x2f92028c77f0c2e 0x1c3d640738aca 0x1e021801d000a)))))) (q (q (q (q (q (w 0xa8400280370f39 0x10c02d80070042 0x156c002c79f000a 0x4d408a876e800f) (w 0xc21a80550312 0x1c0028ae301d6 0x12003c7750f12 0x860038043002a)) (q (w 0x1edc31380571331 0x10e40d0807b0122 0xde13d80030f62 0x174c03c8c5d0c59) (w 0x192c37c84030506 0x3f426e80c50de2 0x1043d5803705ee 0x9ec1868ae307f6))) (q (q (w 0x87c00380030242 0xde00284210042 0xc141df8cd5003d 0x42c0ca84ad05da) (w 0xdc3c2877b0872 0x8410f801d0006 0x17d200fc0050842 0x25c1ec87950732)) (q (w 0x243422c82cd09a6 0xbb418282f700f2 0x10e40858195095a 0x1e2c3b9878f0f32) (w 0x740018121003e 0x1084010821f000e 0x142108251000a 0x12b41828052803f)))) (q (q (q (w 0x11640c482eb0216 0x22a4630839d0872 0xb5c53b87770ef6 0x7400181210392) (w 0x1e242e680050842 0xde00f8021000e 0x42c256830500d1 0x10e405b81a105ee)) (q (w 0x6940f481ed121e 0x8400f80370f7a 0x16fc2108003000e 0x2b343d54007800a) (w 0x140018043002a 0xde405087a0803f 0x10c00f88390f56 0x14210801d0006))) (q (q (w 0x1434425401f800e 0x7446c8051061a 0xbaa003c01f000e 0x1dd200ec46708be) (w 0x16fc3d68789000e 0x27400a4007800a 0x10c0018007000a 0x140178002802b)) (q (w 0x7c21c87a0803f 0x1c00a80050006 0xefa001c0050b8e 0x15ac186844d01d6) (w 0x1e845f18774800b 0x77c0358968800f 0x12cc077848302b6 0x2fba00ac0030332))))) (q (q (q (q (w 0x5fc27c8a3b009e 0x39a00fc5cd061a 0x18412440218006 0xfbc00a402f81ea) (w 0xb3414e401582ce 0x3bc00a8733067a 0x3da00ac0030f5a 0x11e446b40378006)) (q (w 0x14d40df8ac48083 0xc13040438006 0x3403681e0809f 0x1d7c06b804080a3) (w 0x14d40df8037009e 0x14e00180430f56 0xdc02984d90f51 0x7bc0ea850680a7))) (q (q (w 0x15fa02ac00300ce 0x1b406e81ef03ae 0x33402a800d00a2 0x172c3d540518006) (w 0x32a02ac003037e 0x176c454862f069e 0x36414e82cd04a2 0x6fc02a8003006e)) (q (w 0x14e3a6800300a6 0x235c4258a070385 0x2f4020405588c6 0x1e2202bc4bd006e) (w 0x1d34029800305ca 0x1d6c172879680a7 0x11c01b816880b7 0x160427987e6808f)))) (q (q (q (w 0x1ef43f683d50f56 0x1364210804702b2 0x14c0278003006e 0x1d7c5648012808f) (w 0xdc26c80470e92 0x15a023c7a900a6 0xa8c2918175037e 0x7f426c879b0842)) (q (w 0xc01b82e50f16 0x16c02380530e9a 0x1e72023c003008e 0x15ac12d404f806e) (w 0x1aac05681d100ba 0x28fc5ae86930c8a 0x26545b58a2b14a6 0x11844e982bb01be))) (q (q (w 0x14e001820708c6 0xdf44de86ab04b5 0x126c10a80931122 0x3c402984c9099a) (w 0xd144e589d9040e 0xc3446489cd0446 0x13643d6805382fe 0x11c3ba8037009e)) (q (w 0xc1708256808f 0x9d40f581f30096 0x1e2c00181bf0a6a 0x71418e404b806e) (w 0x9d4170818d069a 0x10c00185350f32 0x11c025846300af 0x16c020805680b7)))))))) (q (q (q (q (q (q (q (w 0xc02381bf0a6a 0xa7405b81ae80af 0xb843f88003037e 0x10c001803709b2) (w 0x136402580570f36 0x1e4a021c047006e 0x15142118ad509e6 0x1e643ca88a911ae)) (q (w 0x136425e879b0146 0x232025c003006e 0x10c027804b097a 0x10e01b84d9008e) (w 0xc0df8553052d 0x10e3ba80470086 0x1ea2023c0310539 0xdc02340438086))) (q (q (w 0x194402740478006 0x2dc251404b8086 0xb3400181bf0536 0x10c0df8537008e) (w 0x10e027804b0006 0xa6a023c003052d 0xc14c404b8006 0x16e001829c80af)) (q (w 0x3a202ec00301dd 0xc0d940618006 0x1a600182fe80cf 0xbea036c0030af5) (w 0xc2be40778006 0x1ee001858280f3 0x2a040c0030d39 0xc4e9400b8006)))) (q (q (q (w 0x24600182e0811b 0xd5a049c0030b09 0xc0e340978006 0x276001847c8137) (w 0x1aca050c0030b35 0xc14240a38006 0x2a600185ca814b 0x882056c0030b9d)) (q (w 0xc2eb40b98006 0x2fe001816a817b 0x1672032c00300c9 0xc33840c38006) (w 0x18e0018062818b 0x2192064c00301b1 0xc0b140cb8006 0x33e001822c819b))) (q (q (w 0xb92068c003037d 0xc0de40d98006 0x9e001802681b7 0x168206ec0030371) (w 0xc05940e18006 0x39600182ca8167 0xaa073c00305d1 0xc05a402b8006)) (q (w 0x3a600182f2816b 0x1e82001c0030559 0xb6432d40eb8086 0x12ec3fc884b05a2) (w 0x344297805081db 0x174c224860680a3 0x1e7400e804081df 0x761868043006e))))) (q (q (q (q (w 0x106075803708e5 0x14d406880370149 0x24402b40f38f4e 0x1e2441c800481ef) (w 0x3ac17184210e9a 0x3cc2c687ab06f2 0x1d32002c7a50086 0x1643d5800500a2)) (q (w 0x6541e5804c800b 0x36421c863706e2 0x17242ed80eb0bf2 0x143a680f30b1a) (w 0x72c131400580b2 0x15ac18683c90686 0x10c127404d81e6 0x3cc2c68379009a))) (q (q (w 0xec430a40518842 0x173404880bf11fa 0x177c3c4819b0a8a 0x2b54189856b132a) (w 0x3ac0268051009e 0x3cc2c683790842 0x20c11e404d8f4a 0x19f40558ae0809f)) (q (w 0xe1414082d1072e 0x1343d440518ce6 0x233c02d404d8b72 0x54c3998199010e) (w 0x3ac07987890f56 0xd9c014802d0062 0x33c06885010756 0xdc0748005006e)))) (q (q (q (w 0x13429780f30b1a 0x1400e8788800b 0x344026852f01d2 0x1084079858d006e) (w 0x1d3434087a8800b 0x1ea40028040803b 0x1429b80a4800b 0x1ee2002c03701a2)) (q (w 0x141284029807e 0x136400487d4805b 0xa4021802d0f52 0x1437b8037000a) (w 0x46c0278084800b 0x12241f780cd001a 0x1ec03584b500d2 0x1dd2016c199095a))) (q (q (w 0xcc40584005800a 0x2cc04d80770186 0x1d3a002c00501c2 0xea2018c78b01b2) (w 0x1e421a810b0272 0xde3a680050196 0x3240c480db09bd 0xfe08580a900f6)) (q (w 0x1063cf80370f39 0x1e8a021c01f0f55 0x1644266404d800a 0x144c02684f113f2) (w 0x90a027c17f001e 0x265451d804f0b86 0x81c04685d516d6 0x23241a289d9111e)))))) (q (q (q (q (q (w 0x141ac830d02fe 0x1dd402185db00ca 0x1ac2021c0410f52 0x1a9c3308337002e) (w 0x5fc20486dd089e 0x10e021879c802f 0x13740e8846d1795 0x37c51580171966)) (q (w 0x2342ea8b6b132a 0x276444780f1040e 0x2fbc11183451396 0x1de43e0830d003e) (w 0x14020817f0086 0x3200bc7a10f12 0x12a00fc0bd012e 0x5a020c06101b6))) (q (q (w 0x233c00f40178b8e 0x4f415981d303b2 0x5c3cf401f8056 0x306c6578018802f) (w 0x95413140198a7a 0x3c17a8bef0ad6 0x5fc2c6830d170e 0x5c01b8775000a)) (q (w 0x1e843cf879d0f52 0xde2e3800f8f12 0x642021c103003d 0x238c5168197061e) (w 0x1f1c2e68019126e 0x14ac0208d29003e 0x1f143e087bf004e 0x3c01b878d0f5e)))) (q (q (q (w 0x1eaa007c005002e 0x79c2b34017807e 0x16c09980dd03ca 0xb342b480b70312) (w 0x212c31c8a3b02e2 0x118c36d85e51152 0x17e400b85db0b9a 0x14007810b061a)) (q (w 0x1e843ba874d0f4e 0x223c02a80168033 0x1d340078019061a 0x1dd200bc7a10eea) (w 0x3c00b87a100a6 0x2a406e80a6801f 0x1e2200bc00500d2 0x32007c5c7001e))) (q (q (w 0x1e7a006c0ad00da 0x634567400f801e 0x3643a640198122 0x18d413a8018806f) (w 0x244010818501ba 0x1e7400785f9018a 0xfe02e80f68043 0x12e0718a7104b1)) (q (w 0x12a027c037001d 0x15bc20f899502fa 0x12e26e856b06be 0x9d400c80dd008d) (w 0x17e404883df0c6a 0x1e9c02587a48033 0xf945c38339009a 0x642e18005031a))))) (q (q (q (q (w 0xc840078021009e 0x16e43d4879f0f42 0xf4c3c8400f8f3e 0x1ea200cc0050fb6) (w 0x12e0078021806a 0x10840ba830d00e5 0x1eac025800f0932 0x14e564800e809f)) (q (w 0xc440dd81c1017d 0x2243fc884302da 0x142400784990f2e 0x13c029800509ba) (w 0x236a00cc00f0032 0x5d43da830d0a62 0x64025800f0842 0x6600781fd0f56))) (q (q (w 0x1eac00c82390fd1 0x15740074019801e 0x1eaa00cc0190097 0x2d4021404f824a) (w 0x13c3ad87b90f06 0x6400787ab03fa 0x70437381548087 0x15d40dd82c91852)) (q (w 0x13743fc88430612 0x1342e684990a4e 0x1fe2027c789041e 0x12640e982b3060a) (w 0x14e05a81030126 0x1d6c02981190f71 0x13c3cb8783004e 0x10e00c800f0086)))) (q (q (q (w 0xac09e82dd0019 0x171405d400d8f56 0x108400680488057 0x108400f84a4801b) (w 0x12940208d29001e 0x7e3c1800f0842 0x1fba027c5c50fc5 0x3c00c800d003e)) (q (w 0x9c422e86e0801b 0xb2451588dd0996 0x1734007849902fe 0x3600680430f12) (w 0x1e9c2e4882911e5 0x1084006854b0f56 0x1c3c44019801e 0x1e00c800f0542))) (q (q (w 0x14e431084a71759 0x16ec3c040198f56 0x1e2200cc79d0032 0x1c00c800f02be) (w 0x3c00684210a96 0x26ac00640078096 0x1243c14007800e 0xd436287e8801b)) (q (w 0x6600780070f56 0x64007802f006d 0x10418c4019800e 0x111c00580070eea) (w 0x1c06c84210032 0x3a005c005001e 0x2e005801982d2 0x190200fc0330ee9))))))) (w 0x1e0c048818d04ea 0xdc017801f0fd2 0x8d4003800f0016 0x7800e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,125351036977176),(2,229),(3,123153826054241),(4,123703179010133),(6,1117010367546884150),(7,15033426006),(8,17593863946245),(9,684615321202122776),(10,68009936404957907051356185),(11,140754468864153),(12,123159530430588),(14,15100477464),(16,139104865656919),(17,66527433515093),(18,140750441865361),(19,12281454625),(20,136353669955668),(21,963870933893718118),(22,76776124611458376171700369),(24,116553870213144),(26,139102516093015),(28,1032294),(29,16175079488),(30,140203907621077),(31,1745089),(32,1745029),(34,16711950549),(35,1540260),(37,8265006105977712025655),(38,100),(39,136351723749478),(40,2576175531877292464623990314745900),(43,1540244),(44,1761400),(46,1745045),(49,118757524668561),(51,160531650748420),(52,2072765),(56,21104030014089462360109902238228889646),(58,562985691509088288),(62,38387195193890916597440534),(63,4612235514763444789325),(64,1787960941527588882),(67,788217905451991176),(69,1139543211977179351),(71,4612194982366663966756),(73,1745070),(74,5476443726140886613743508215889926),(76,1139536064412590180),(78,17181941979),(79,2089298657723290842374773225496597),(80,972895727750684819),(81,288263915149049900),(87,9150598488138068787264),(92,15101255893),(99,33539064520726),(101,14295441557),(105,1837537373954220110),(106,29017724939481407440912404),(107,9298113859840010592280),(108,1581209),(114,2089153),(115,17114185881),(118,38388006963242141405921326),(119,69825230233662),(131,572025879065714767),(134,136897519943767),(151,139096341798996),(157,972865490711134354),(167,4685981957011966451797),(168,55313042229327396489404503),(169,4685981937217938071569),(180,14228095063),(193,1080989267176398953),(219,463918594066161671),(231,314474552415622775944287592494),(248,14610384306913283522592),(254,8322211925),(257,391851654649405462),(262,51682885181459),(265,468429891147636781),(267,170161290143531123540902925155333061099524),(269,55313042265361691200700503),(288,563003834994483255),(290,15101239449),(291,314474553042879642188718202902),(295,8322285632),(296,1032278),(297,1761382),(350,136905372737751),(373,38388006891177951707627582),(375,4686022496006420889647),(400,1761334),(404,68726725288027),(410,4612235519711112765517),(429,2535581006341135234067634657280044),(439,68727664648261),(448,117106310848599),(463,76473450434699700372865184),(473,9150233644883486449689),(482,4686036000755103006775),(487,3837386693622905561120),(506,572025879065534511),(555,7896161326732369788982),(557,8486515701484524347494),(570,2576175541549400078894363406999606),(573,1459212463857246217),(599,1842040971433844782),(620,17114497145),(636,563017027993190445),(642,572024230469156911),(678,2576118579078961000193125115068422),(682,16711024704),(751,4686036006805437251688),(752,4686036006805437218917),(804,213858904293420),(811,3252489),(812,3350793),(815,3318031),(825,3320765255823988736044),(847,217707194990636),(849,222105241501740),(886,423386199433338905),(916,8855464076159304409142),(1020,69827377741886),(1040,84122774151309),(1041,100615448576132),(1044,119305065365528),(1061,69827377872958),(1064,572025878461554743),(1079,4686036006804967399511),(1086,1153060609002676412),(1089,14295687315),(1109,571992890495352870),(1131,69827377856604),(1135,8855464076159572877366),(1144,131956697178221),(1162,743156068171702373),(1179,572025879736918108),(1181,563003286044188704),(1194,33854018585804027250196524),(1237,2039862),(1253,34088551653395),(1260,69822679752751),(1267,572025879736918076),(1268,69825095983126),(1277,68726255427661),(1287,508960090515578897),(1288,3837386691975785865248),(1293,9371981942711529709673),(1294,468429892825489444),(1302,572025876515348512),(1323,563003284902903825),(1337,292766964148076561),(1342,572025879736934494),(1352,508966138433806372),(1353,563000535318634528),(1386,572025879736934462),(1430,12282355862),(1469,563017029335531597),(1486,38386900045993434027507756),(1506,4686022496006420889679),(1521,4685909891719199383577),(1529,69827377856572),(1530,4686036006804967137335),(1543,68726725271643),(1566,240189082819664412155060797484),(1584,68725584339004),(1586,563017030409134125),(1601,572024230267854903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2e00780210f55 0x4a00fcbe3001d 0x1ee43d5801f002e 0x163431e800b0f16) (w 0x3c0fe85f9000e 0x1f6c04c87dc8017 0x86c0154013800a 0x8621087ef002f)) (q (w 0x8401a8151009d 0x3400980070932 0x4e00784210016 0x4c3dc8421002d) (w 0x10840fe800b001a 0x2e003800f0932 0xca423a400d8096 0x4e2958bc513ce))) (q (q (w 0x1df410d85c50fad 0x5e00284990fb6 0x14f42e684990025 0x1e0c53e804e8027) (w 0x126400680170026 0x2e0058007001e 0x1d3406580630e65 0x3c24c8829141e)) (q (w 0x1e24003840b0b92 0x7c3c4400d8016 0x6400589ab001a 0x2e00589ab0096) (w 0x5e00c800d807e 0xce400180d7126d 0xe00285db01b2 0x6600286ed0f65)))) (q (q (q (w 0x126400c814f0f39 0x1df40c180228033 0x7e00287db0f66 0x1e0c49d80250765) (w 0x6400f80130f72 0x163424c85f90c6a 0x3400b80030bb6 0xe00780070016)) (q (w 0x2e002886f0fad 0x12640a78a7d0f69 0x5c00185b70016 0x1e840078007001a) (w 0x16c45bd80d48007 0xd1c45582af0246 0xc25e89d90466 0x320c42883c3061a))) (q (q (w 0x208c59640078b9a 0x2e02080931106 0x1fa006c0050efa 0x28409d400f8a4e) (w 0xc21c81950216 0x122404540138e9a 0x4e009879e802f 0x5e00180170f55)) (q (w 0x304120809f042d 0x35420080ef09ba 0x1c4fd805101da 0x1fe41e18003097a) (w 0x272c2e684f91096 0x661868013009a 0x6400fc0b90f39 0xb444aa40198006))))) (q (q (q (q (w 0x13e4175838318c2 0x12f442589fb000e 0xc3402680130006 0x64293801f0b9a) (w 0xc840268003002e 0x5e25e824e800f 0xec00140198006 0x1e3cf8007003f)) (q (w 0x189c244809d073d 0x1ea400387a68043 0x1e9c3cf8003057a 0x36412280ae800f) (w 0x1e72012c4210006 0x1d340018009048a 0x91a015c7a9000e 0x1c07a830d00fa))) (q (q (w 0xce3ba802f809a 0x189c034887d0041 0x86001818f0f56 0x101410680810b65) (w 0x41c3398b9d0d3e 0xbc26e800f07ea 0x1c51685cd18ca 0x9c2e287a5009a)) (q (w 0xac00f80210066 0x145c425400f8f52 0xc3407a8203055e 0x172400e401f800e) (w 0x43200ec00f0006 0x7c3d24021897a 0x742dd85b70eea 0xc003800f0042)))) (q (q (q (w 0x1e3d3800f0aaa 0xc2fc802d0e65 0x1eac00381530672 0x303a007c7750026) (w 0x12bc38384a111e2 0x212c2b98571078a 0x12f41868bf50ff2 0x3c003858d0006)) (q (w 0xd6c3bb4013800a 0x15cc16882d90172 0x237c2ef8bf3178a 0x1634001877d0e52) (w 0x4c00285cd000e 0x3e2e387a9001e 0x4e1868ad5000d 0x5c3cf85b9001d))) (q (q (w 0x1a0c033400f8006 0x178402640178c92 0x3c003856b0a52 0x3e3cf805904a6) (w 0xc004812f0f55 0x42a6401d801e 0x287427880170b5e 0xb642b98b9d06de)) (q (w 0x2fcc42587f905a2 0x3c29e852b11ae 0x740038bf50b9a 0x1dd400287a3061a) (w 0x2400687b2802f 0x36150800f0006 0x25200fc005002e 0xd8423d80010036)))))) (q (q (q (q (q (w 0x1fe419d859907ce 0x73c36586e90cbe 0x23c50e84af0d46 0xb440018009097a) (w 0x14f42e682ef05b2 0x1c295800f003a 0x40d580468003 0x235c5f98bc5059a)) (q (w 0x1c00f853d0a56 0x5c013801d0b9a 0x9401f874a8003 0xc00485c90062) (w 0xdbc1094017801e 0x2425e80710146 0x17341778bc50006 0x14ac007801d0a7a))) (q (q (w 0x3d44f480c7000e 0x1c29e8bf30002 0x115a004c00f003a 0x5c0048773007e) (w 0x1084003804d0a56 0x34000c001001e 0x17402b4009800a 0x342e2845a801b)) (q (w 0x2fcc16685df0ad6 0x1c004853d0a56 0x7400780030842 0xa000c7a90002) (w 0x3a001c001008a 0x14140e7400982d2 0x214418685cd000e 0x1ed419a89e7001e)))) (q (q (q (w 0x16dc003804d0026 0x400487750b9a 0x279c00340038006 0xb3448a80468013) (w 0x1c026853d0012 0x16dc3d280030032 0x16ec00040038002 0xe12880018006)) (q (w 0x7f412840078702 0x1ea400080070052 0x19cc2578a72800f 0x30f2004c45d01a6) (w 0x295c00484c91526 0x137403a83cf1422 0x4ca004c1810a4e 0x1ccc03780871042))) (q (q (w 0x1e840c480e70012 0x1c3a687ad048a 0x149c011802900ba 0x1dd40008003009a) (w 0x195c06981f0801b 0x44004805f0cb2 0x5fc50883cf0256 0x149c0db80f509ba)) (q (w 0x2a440d580148013 0x1e8401e87a711e2 0x1400080090f5a 0x8c014800d0eea) (w 0xc02680070a4e 0x1eb2001c7a90002 0x2c00140078002 0x8c2e387c88013))))) (q (w 0x2401484d91436 0x1400080030a12 0x401c40038f52 0x1e2400385b50006) (w 0x701ca 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3949 u14 14) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716915 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2070 57),Z3231⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1248 57),Z2367,Z3471⟩,⟨(R u79 Z539 79),(R u78 Z1546 78),(R (R Z2589 u113 113) u122 122),Z3754⟩,⟨Z797,(R u37 Z1875 37),Z2839,Z4061⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),Z2170,Z3301⟩,⟨Z404,Z1341,(R Z2404 u15 15),Z3522⟩,⟨Z565,Z1584,(R Z2643 u113 113),Z3825⟩,⟨(R u78 Z816 78),(R Z1931 u166 166),Z2908,(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),Z2268,Z3318⟩,⟨Z474,(R u21 Z1462 21),Z2439,Z3612⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1620,Z2766,Z3915⟩,⟨(R u84 Z925 84),(R u37 Z1971 37),(R u123 (R u121 Z3038 121) 123),Z4125⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u84 Z1215 84),Z2340,Z3390⟩,⟨Z501,(R Z1525 u14 14),Z2541,Z3689⟩,⟨(R u78 Z722 78),(R (R Z1734 u33 33) u36 36),Z2797,Z4034⟩,⟨(R Z988 u81 81),Z2026,Z3168,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1080 21),(R Z2086 u33 33),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),Z1288,(R u78 Z2371 78),Z3493⟩,⟨(R u79 Z544 79),Z1557,Z2594,Z3769⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1891 101),Z2851,(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3305⟩,⟨(R u1 Z414 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3546⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1588,Z2652,Z3870⟩,⟨Z822,(R u101 Z1936 101),(R u57 Z2924 57),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R u37 Z2278 37),Z3323⟩,⟨(R Z481 u14 14),(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2770,Z3924⟩,⟨Z936,(R Z1983 u167 167),Z3052,Z4132⟩⟩,⟨⟨Z178,(R u84 Z1219 84),(R Z2351 u14 14),Z3418⟩,⟨Z505,(R u78 Z1532 78),Z2551,Z3696⟩,⟨(R u79 Z753 79),(R (R Z1761 u97 97) u100 100),Z2806,Z4042⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z2034 u36 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1084 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3293⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3500⟩,⟨Z548,Z1566,Z2606,Z3813⟩,⟨(R u79 Z808 79),(R u37 Z1906 37),Z2875,Z4071⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),(R Z2218 u105 105),Z3309⟩,⟨(R u65 Z434 65),(R u123 Z1385 123),(R u79 Z2417 79),Z3560⟩,⟨Z609,(R u79 Z1596 79),(R u84 Z2680 84),Z3902⟩,⟨Z903,(R u101 Z1940 101),(R u57 Z2928 57),Z4115⟩⟩,⟨⟨(R u65 Z126 65),Z1191,(R u37 Z2290 37),Z3328⟩,⟨(R u78 Z491 78),Z1504,Z2482,Z3649⟩,⟨(R u78 Z703 78),(R Z1655 u92 92),(R Z2776 u53 53),Z3930⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1988 101),(R u57 Z3112 57),Z4138⟩⟩,⟨⟨Z247,Z1223,(R Z2355 u14 14),Z3427⟩,⟨Z520,(R u78 Z1538 78),(R (R Z2562 u58 58) u178 178),Z3706⟩,⟨(R u79 Z772 79),Z1785,Z2814,Z4049⟩,⟨(R (R u84 Z1040 84) u92 92),Z2047,(R (R Z3206 u122 122) u125 125),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1106 85),(R (R Z2166 u105 105) u122 122),Z3297⟩,⟨(R Z376 u136 136),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2388,Z3506⟩,⟨(R u79 Z555 79),(R Z1579 u15 15),(R (R Z2615 u59 59) u179 179),Z3821⟩,⟨(R u79 Z812 79),(R u37 Z1911 37),(R (R Z2885 u64 64) u184 184),Z4077⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),Z2256,Z3313⟩,⟨Z462,(R u21 Z1455 21),(R u79 Z2428 79),Z3608⟩,⟨(R Z615 u92 92),Z1606,(R u84 Z2691 84),Z3909⟩,⟨(R u84 Z920 84),(R u37 Z1960 37),(R u123 (R u121 Z3028 121) 123),Z4121⟩⟩,⟨⟨Z139,(R Z1203 u20 20),Z2329,Z3359⟩,⟨(R u78 Z497 78),Z1515,Z2486,Z3665⟩,⟨(R u78 Z716 78),Z1712,Z2792,Z3936⟩,⟨(R u84 Z970 84),Z2011,(R Z3129 u53 53),Z4144⟩⟩,⟨⟨(R u78 Z287 78),Z1228,Z2361,Z3445⟩,⟨Z532,(R u78 Z1542 78),(R (R Z2567 u58 58) u178 178),Z3747⟩,⟨Z777,(R (R Z1813 u97 97) u100 100),Z2826,Z4055⟩,⟨(R u21 Z1050 21),Z2057,Z3211,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1076,(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z331 79),(R u57 Z1251 57),(R u78 Z2368 78),Z3488⟩,⟨Z541,Z1548,(R (R Z2591 u113 113) u122 122),Z3755⟩,⟨(R (R Z798 u14 14) u15 15),(R u37 Z1879 37),Z2840,Z4062⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1112 85),Z2181,Z3302⟩,⟨Z405,Z1352,(R Z2406 u15 15),Z3524⟩,⟨Z566,(R u79 Z1585 79),Z2647,Z3854⟩,⟨(R u78 Z817 78),(R u101 Z1932 101),Z2910,(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R Z2270 u100 100),Z3319⟩,⟨Z475,(R Z1470 u157 157),Z2444,Z3613⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2767,Z3916⟩,⟨Z926,(R u37 Z1972 37),(R u123 (R u121 Z3039 121) 123),Z4126⟩⟩,⟨⟨Z172,Z1216,Z2341,Z3412⟩,⟨(R u78 Z502 78),Z1527,Z2544,Z3690⟩,⟨(R u78 Z723 78),(R (R Z1735 u33 33) u36 36),(R Z2802 u117 117),Z4035⟩,⟨(R u84 Z1021 84),Z2031,Z3178,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1081 21),Z2117,(R Z3261 u125 125)⟩,⟨Z336,Z1296,Z2372,Z3495⟩,⟨(R u79 Z545 79),Z1558,Z2600,Z3773⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1895 101),Z2852,Z4068⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3306⟩,⟨(R u1 Z417 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2413,Z3550⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1589 79),Z2658,Z3871⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z2925 57),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R u37 Z2281 37),Z3325⟩,⟨(R u78 Z486 78),(R (R Z1496 u89 89) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u78 Z650 78),Z1641,Z2771,Z3925⟩,⟨Z954,(R u101 Z1985 101),(R (R Z3104 u92 92) u122 122),Z4133⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1220 84),(R Z2352 u14 14),Z3420⟩,⟨Z512,Z1533,Z2553,Z3697⟩,⟨(R u79 Z754 79),Z1765,Z2811,Z4043⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z2036 u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3294⟩,⟨Z372,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3501⟩,⟨(R u79 Z550 79),Z1571,Z2607,Z3816⟩,⟨(R u79 Z809 79),(R u37 Z1907 37),(R (R Z2880 u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),Z2250,Z3310⟩,⟨(R u65 Z437 65),(R (R Z1388 u89 89) u92 92),(R u79 Z2418 79),Z3598⟩,⟨(R Z612 u92 92),(R u79 Z1598 79),(R u84 Z2682 84),(R (R Z3906 u36 36) u100 100)⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4116⟩⟩,⟨⟨(R u65 Z127 65),Z1196,(R Z2299 u173 173),Z3351⟩,⟨(R u78 Z492 78),Z1507,Z2483,Z3651⟩,⟨(R u78 Z705 78),Z1656,(R Z2777 u53 53),Z3931⟩,⟨(R u84 Z967 84),(R u101 Z1997 101),(R u57 Z3117 57),Z4139⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u84 Z1225 84),Z2356,Z3428⟩,⟨Z521,Z1539,(R (R Z2563 u58 58) u178 178),Z3742⟩,⟨(R u79 Z773 79),(R (R Z1787 u33 33) u36 36),Z2815,Z4050⟩,⟨(R (R u84 Z1041 84) u92 92),Z2051,(R (R Z3207 u122 122) u125 125),(R (R u84 Z1041 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1107 85),(R (R Z2167 u105 105) u122 122),Z3298⟩,⟨Z400,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2390,Z3517⟩,⟨(R u79 Z556 79),Z1580,(R (R Z2616 u59 59) u179 179),Z3822⟩,⟨(R u79 Z813 79),(R u37 Z1912 37),Z2888,Z4078⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),Z2261,Z3314⟩,⟨Z463,(R u21 Z1456 21),Z2429,Z3609⟩,⟨(R Z616 u92 92),Z1608,Z2753,Z3910⟩,⟨(R u84 Z922 84),(R u37 Z1961 37),(R u123 (R u121 Z3029 121) 123),Z4122⟩⟩,⟨⟨Z141,(R Z1205 u20 20),Z2330,Z3372⟩,⟨(R u78 Z498 78),Z1518,Z2487,Z3666⟩,⟨(R u78 Z718 78),Z1729,Z2793,Z3937⟩,⟨(R u84 Z971 84),Z2019,Z3158,Z4145⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1239 57),(R u78 Z2362 78),Z3447⟩,⟨(R Z533 u15 15),(R u78 Z1543 78),Z2579,Z3749⟩,⟨Z794,(R (R Z1814 u97 97) u100 100),(R Z2829 u53 53),Z4056⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2058 u100 100),Z3225,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1077 21),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z333,(R u57 Z1254 57),Z2369,Z3489⟩,⟨Z542,Z1553,(R (R Z2592 u113 113) u122 122),Z3756⟩,⟨(R (R Z799 u14 14) u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2841,Z4063⟩⟩,⟨⟨(R u65 Z63 65),Z1128,Z2185,Z3303⟩,⟨Z406,Z1353,Z2409,Z3525⟩,⟨Z567,Z1586,Z2648,Z3866⟩,⟨(R u78 Z818 78),(R u101 Z1933 101),Z2911,(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R Z2273 u100 100),Z3321⟩,⟨Z479,(R u85 Z1475 85),Z2450,Z3632⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2768,Z3917⟩,⟨Z927,(R u37 Z1973 37),(R u123 (R u121 Z3040 121) 123),Z4130⟩⟩,⟨⟨(R u84 Z173 84),Z1217,Z2343,Z3415⟩,⟨(R u78 Z503 78),(R u78 Z1529 78),Z2547,Z3692⟩,⟨(R u79 Z751 79),Z1758,(R Z2803 u117 117),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u84 Z1027 84),(R Z2032 u36 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4152⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1082 21),Z2135,Z3291⟩,⟨(R u79 Z344 79),Z1305,(R u78 Z2374 78),Z3496⟩,⟨Z546,Z1560,Z2601,Z3774⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z4069⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3307⟩,⟨(R u1 Z420 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3553⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1591 79),Z2674,Z3872⟩,⟨Z900,(R u101 Z1938 101),(R u57 Z2926 57),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R u37 Z2284 37),Z3326⟩,⟨Z488,Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u79 Z660 79),(R Z1653 u92 92),(R Z2774 u53 53),(R (R Z3928 u36 36) u100 100)⟩,⟨Z956,(R u101 Z1986 101),(R u57 Z3106 57),Z4134⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1221 84),(R Z2353 u14 14),Z3424⟩,⟨Z515,(R u78 Z1536 78),Z2557,Z3701⟩,⟨(R u79 Z761 79),Z1782,Z2812,Z4046⟩,⟨(R u84 Z1038 84),Z2045,Z3199,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1102 u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3295⟩,⟨(R Z374 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3503⟩,⟨(R u79 Z551 79),(R Z1574 u15 15),Z2610,Z3817⟩,⟨(R u79 Z810 79),(R u37 Z1908 37),(R (R Z2881 u64 64) u184 184),Z4075⟩⟩,⟨⟨Z87,(R u21 Z1143 21),Z2253,Z3311⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1449 21),(R u79 Z2421 79),Z3602⟩,⟨Z613,(R u79 Z1599 79),(R u84 Z2686 84),Z3907⟩,⟨(R (R Z906 u17 17) u20 20),Z1958,(R u123 (R u121 Z3026 121) 123),Z4117⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R u101 Z2317 101),Z3352⟩,⟨Z495,Z1511,Z2484,Z3661⟩,⟨(R u78 Z709 78),(R Z1657 u92 92),(R Z2778 u53 53),Z3932⟩,⟨(R u84 Z968 84),(R u101 Z1999 101),(R u57 Z3118 57),Z4140⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u84 Z1226 84),Z2358,Z3430⟩,⟨Z522,(R u78 Z1540 78),(R (R Z2565 u58 58) u178 178),Z3745⟩,⟨(R u79 Z774 79),(R (R Z1788 u33 33) u36 36),Z2823,(R (R Z4053 u36 36) u100 100)⟩,⟨(R u21 Z1044 21),Z2052,(R (R Z3209 u122 122) u125 125),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R (R Z2168 u105 105) u122 122),Z3299⟩,⟨Z401,(R (R Z1339 u89 89) u122 122),Z2394,Z3519⟩,⟨(R u79 Z557 79),(R u79 Z1582 79),(R (R Z2618 u59 59) u179 179),Z3823⟩,⟨(R u78 Z814 78),(R u37 Z1913 37),Z2901,(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),Z2262,Z3315⟩,⟨Z469,(R u21 Z1458 21),Z2435,Z3610⟩,⟨(R Z617 u92 92),Z1609,Z2764,Z3911⟩,⟨(R u84 Z923 84),(R u37 Z1969 37),(R u123 (R u121 Z3036 121) 123),Z4123⟩⟩,⟨⟨Z152,(R u84 Z1213 84),Z2332,Z3375⟩,⟨Z499,(R Z1521 u14 14),(R u57 Z2490 57),Z3668⟩,⟨(R u78 Z719 78),Z1730,Z2794,Z3938⟩,⟨(R u84 Z972 84),Z2020,Z3166,Z4146⟩⟩,⟨⟨(R u78 Z290 78),(R u57 Z1242 57),(R u78 Z2365 78),Z3449⟩,⟨(R Z534 u15 15),Z1544,Z2586,Z3752⟩,⟨Z795,(R (R Z1815 u97 97) u100 100),(R Z2830 u53 53),Z4057⟩,⟨(R u85 Z1060 85),(R Z2060 u100 100),Z3226,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1078 21),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z334 79),(R Z1256 u17 17),(R u78 Z2370 78),Z3491⟩,⟨(R u79 Z543 79),Z1554,(R Z2593 u122 122),Z3757⟩,⟨(R (R Z800 u14 14) u15 15),(R u101 Z1889 101),Z2850,Z4064⟩⟩,⟨⟨(R u65 Z64 65),Z1129,Z2188,Z3304⟩,⟨(R u1 Z408 1),Z1358,Z2411,Z3545⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1587 79),Z2649,Z3868⟩,⟨(R u78 Z819 78),(R u101 Z1934 101),(R u57 Z2923 57),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1169 85),(R Z2274 u100 100),Z3322⟩,⟨(R Z480 u14 14),(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2769,Z3923⟩,⟨Z929,(R u37 Z1974 37),(R u123 (R u121 Z3041 121) 123),Z4131⟩⟩,⟨⟨(R u84 Z175 84),Z1218,Z2346,Z3417⟩,⟨(R u78 Z504 78),Z1530,Z2548,Z3694⟩,⟨(R u79 Z752 79),(R (R Z1760 u97 97) u100 100),(R Z2804 u117 117),Z4041⟩,⟨(R u84 Z1031 84),(R Z2033 u36 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4153⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3292⟩,⟨(R u79 Z346 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3498⟩,⟨Z547,Z1562,Z2604,Z3810⟩,⟨(R u79 (R u78 Z807 78) 79),Z1905,Z2863,Z4070⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3308⟩,⟨(R Z429 u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2416,Z3557⟩,⟨Z600,(R u79 Z1595 79),(R u84 Z2677 84),Z3895⟩,⟨Z901,(R u101 Z1939 101),(R u57 Z2927 57),Z4114⟩⟩,⟨⟨(R u65 Z125 65),Z1190,(R u37 Z2287 37),Z3327⟩,⟨Z489,Z1501,Z2467,Z3645⟩,⟨(R u78 Z702 78),(R Z1654 u92 92),(R Z2775 u53 53),Z3929⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1987 101),(R u57 Z3111 57),Z4137⟩⟩,⟨⟨(R u84 Z184 84),Z1222,(R Z2354 u14 14),Z3425⟩,⟨Z516,Z1537,Z2560,Z3703⟩,⟨(R u79 Z771 79),Z1783,Z2813,Z4048⟩,⟨(R (R u84 Z1039 84) u92 92),Z2046,(R (R Z3205 u122 122) u125 125),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1103 85),(R (R Z2164 u105 105) u122 122),Z3296⟩,⟨(R Z375 u136 136),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2387,Z3505⟩,⟨Z554,(R Z1577 u15 15),Z2613,Z3820⟩,⟨(R u79 Z811 79),(R u37 Z1910 37),(R (R Z2884 u64 64) u184 184),Z4076⟩⟩,⟨⟨Z88,(R u21 Z1144 21),Z2255,Z3312⟩,⟨Z459,(R u21 Z1452 21),(R u79 Z2424 79),Z3603⟩,⟨(R Z614 u92 92),Z1601,(R u84 Z2688 84),Z3908⟩,⟨(R (R Z907 u17 17) u20 20),(R u37 Z1959 37),(R u123 (R u121 Z3027 121) 123),Z4120⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨(R u78 Z496 78),Z1513,Z2485,Z3663⟩,⟨(R u78 Z714 78),(R Z1658 u92 92),Z2790,Z3933⟩,⟨(R u84 Z969 84),Z2009,(R u57 Z3124 57),Z4141⟩⟩,⟨⟨(R u78 Z284 78),(R u84 Z1227 84),(R u78 Z2359 78),Z3441⟩,⟨Z528,Z1541,(R (R Z2566 u58 58) u178 178),Z3746⟩,⟨(R u79 Z775 79),Z1809,Z2824,Z4054⟩,⟨(R u21 Z1046 21),Z2053,(R Z3210 u122 122),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1110 85),(R Z2169 u122 122),Z3300⟩,⟨Z403,(R (R Z1340 u92 92) u122 122),Z2399,Z3521⟩,⟨Z558,Z1583,(R (R Z2619 u59 59) u179 179),Z3824⟩,⟨(R u78 Z815 78),(R u37 Z1914 37),Z2907,(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1158 85),Z2265,Z3317⟩,⟨Z473,(R u21 Z1461 21),Z2437,Z3611⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1614,Z2765,Z3914⟩,⟨(R u84 Z924 84),(R u37 Z1970 37),(R u123 (R u121 Z3037 121) 123),Z4124⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u84 Z1214 84),Z2335,Z3388⟩,⟨Z500,(R Z1524 u14 14),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3670⟩,⟨(R u78 Z720 78),Z1732,Z2796,Z3939⟩,⟨Z979,Z2025,Z3167,Z4147⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1245 57),Z2366,Z3470⟩,⟨(R Z538 u15 15),(R u78 Z1545 78),(R (R Z2588 u113 113) u122 122),Z3753⟩,⟨Z796,(R u37 Z1873 37),(R Z2832 u53 53),Z4058⟩,⟨(R u85 Z1066 85),(R u57 Z2067 57),Z3227,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
