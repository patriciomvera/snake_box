import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2716816 : Store4 := (node (node (node (node (node (lf 155653) (lf 1548349) (lf 9371954918371161194702) (lf 3506485)) (node (lf 14161240211) (lf 1468229558850871302) (lf 139104127590573) (lf 3342701)) (node (lf 15100813465) (lf 12396644407632502292496) (lf 2056419) (lf 126456722931776)) (node (lf 11879702695) (lf 15101272217) (lf 1720444884831944766) (lf 11879702695))) (node (node (lf 13221798021) (lf 12953559213) (lf 1859683) (lf 3293511)) (node (lf 14295441557) (lf 972891882010476680) (lf 132507192058063) (lf 3449251)) (node (lf 15369412773) (lf 6107619411) (lf 16443416757) (lf 125359358771296)) (node (lf 106114751783057) (lf 68725987057749) (lf 141304224686305) (lf 106114751783057))) (node (node (lf 1188959098322862084) (lf 1581121) (lf 1099008066820014244) (lf 3539285)) (node (lf 10330320810210796666888) (lf 6241755205) (lf 62129856716849) (lf 3506559)) (node (lf 101166882275492) (lf 9003002018649834406084) (lf 2056315) (lf 101166882275492)) (node (lf 102266662445202) (lf 15101305045) (lf 3449251) (lf 102266662445202))) (node (node (lf 11745239183) (lf 1459212463857246212) (lf 68727060930661) (lf 3490145)) (node (lf 990895282853200020) (lf 7449731143) (lf 1007715) (lf 1474612)) (node (lf 12685025453) (lf 9076798002144061571222) (lf 1711436586065690684) (lf 12685025453)) (node (lf 12953526453) (lf 123710025195735) (lf 3227941) (lf 12953526453)))) (node (node (node (lf 1089541) (lf 35738221977645) (lf 1585320401457348640) (lf 3375425)) (node (lf 46730922074131) (lf 15503909063) (lf 1135037413527748780) (lf 3375473)) (node (lf 12953329817) (lf 132506252353743) (lf 1859763) (lf 117661971955796)) (node (lf 16040452263) (lf 6241869907) (lf 9445881521099734106302) (lf 16040452263))) (node (node (lf 4764917767) (lf 16980091061) (lf 59930162520133) (lf 3244363)) (node (lf 1237015) (lf 118761216049288) (lf 140203773452495) (lf 3375485)) (node (lf 161631296610310) (lf 14295916691) (lf 17114783975) (lf 138553766936676)) (node (lf 106114751766673) (lf 12839492374438441861204) (lf 9482770506746634698944) (lf 106114751766673))) (node (node (lf 1122439) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 3473751)) (node (lf 1261025489527668744) (lf 14832771277) (lf 13577312605488510795824) (lf 123154966773776)) (node (lf 101166882259080) (lf 9003002017000365523092) (lf 8523833435) (lf 101166882259080)) (node (lf 29140480991253) (lf 14832804045) (lf 3178761) (lf 29140480991253))) (node (node (lf 6493974569610265067656) (lf 13758931077) (lf 68727060930605) (lf 3391845)) (node (lf 999903581619536014) (lf 14027448519) (lf 811059) (lf 1736788)) (node (lf 15906218149) (lf 14564384981) (lf 141304224768237) (lf 15906218149)) (node (lf 1515701) (lf 140202833862871) (lf 3326247) (lf 1515701)))) (node (node (node (lf 4630683653) (lf 11658630518499585720364) (lf 123710025212065) (lf 3506497)) (node (lf 46732801155093) (lf 127008023044231) (lf 62129856897071) (lf 3482023)) (node (lf 55528894341157) (lf 132506252353741) (lf 2007269) (lf 131955623329876)) (node (lf 35737416622097) (lf 16846151899) (lf 9408965512754617893054) (lf 35737416622097))) (node (node (lf 13355786375) (lf 69823350956079) (lf 13134568226422340206660) (lf 3211601)) (node (lf 10268893331) (lf 181425459019852) (lf 1080995317645164718) (lf 3473789)) (node (lf 15503515783) (lf 981902380739747986) (lf 17248985273) (lf 15503515783)) (node (lf 8855301943827497320592) (lf 123709890978005) (lf 3227907) (lf 8855301943827497320592))) (node (node (lf 1122437) (lf 7121298999747529801888) (lf 131407143297191) (lf 3277149)) (node (lf 7969822190145161576584) (lf 13758931085) (lf 141303419363537) (lf 116558433779736)) (node (lf 1433773) (lf 1540282755446358086) (lf 16980599003) (lf 1433773)) (node (lf 1387141674136010772) (lf 53332690034775) (lf 3277079) (lf 1387141674136010772))) (node (node (lf 7674638256168252833928) (lf 125908377247941) (lf 13429788193594314162220) (lf 3539301)) (node (lf 53328528744465) (lf 14966972615) (lf 2056437) (lf 1884262)) (node (lf 1433647) (lf 1777879) (lf 9445872513900345131196) (lf 1433647)) (node (lf 12953526425) (lf 17114603743) (lf 3326251) (lf 12953526425)))) (node (node (node (lf 13221568645) (lf 139100906021045) (lf 8302034753247350751392) (lf 3227973)) (node (lf 12147925139) (lf 14564335813) (lf 69826438291535) (lf 3391859)) (node (lf 1315106069726666756) (lf 1728595) (lf 16980549845) (lf 125358687682646)) (node (lf 62126769446929) (lf 53332555817045) (lf 17249067201) (lf 62126769446929))) (node (node (lf 7305658333200028598407) (lf 140200686117039) (lf 1099008066820260036) (lf 3391829)) (node (lf 14429642887) (lf 1679437) (lf 62129856946257) (lf 3383707)) (node (lf 12416508041) (lf 1531270608053633044) (lf 1153056760913395896) (lf 12416508041)) (node (lf 1378133375302656018) (lf 14832853205) (lf 3318163) (lf 1378133375302656018))) (node (node (lf 9731940485) (lf 9445602263833815416992) (lf 1108012517094375590) (lf 3318163)) (node (lf 1794203) (lf 5436465223) (lf 1085498367919390896) (lf 126454038577176)) (node (lf 4094009381) (lf 122610110881991) (lf 16846119099) (lf 4094009381)) (node (lf 9002857885867424759956) (lf 69825498701903) (lf 3424537) (lf 9002857885867424759956))) (node (node (lf 10134659219) (lf 56630687948871) (lf 132507057823917) (lf 3457383)) (node (lf 1319057) (lf 62128917192783) (lf 2056439) (lf 116561118134336)) (node (lf 4228243495) (lf 1777877) (lf 9445872510601273245884) (lf 4228243495)) (node (lf 12819341499) (lf 140202699579599) (lf 3375413) (lf 12819341499))))) (node (node (node (node (lf 141838207991812) (lf 35738222026805) (lf 1843297) (lf 3522869)) (node (lf 7748434236364146507923) (lf 14430101703) (lf 139104127393965) (lf 3162479)) (node (lf 12953329809) (lf 15101206735) (lf 2056403) (lf 131954281152576)) (node (lf 12819243183) (lf 1777817) (lf 1720444884026638398) (lf 12819243183))) (node (node (lf 7231862348606289805445) (lf 16980123837) (lf 6913040483) (lf 3342663)) (node (lf 12147925125) (lf 114362498449544) (lf 132507192058031) (lf 3187075)) (node (lf 15369281669) (lf 5839151123) (lf 2089207) (lf 126458870415456)) (node (lf 12953460909) (lf 68725987057741) (lf 17248952545) (lf 12953460909))) (node (node (lf 9731907719) (lf 35738356260913) (lf 1892455) (lf 3359063)) (node (lf 1261025489527685140) (lf 7315497029) (lf 62129454063665) (lf 3539327)) (node (lf 96768164659336) (lf 8117540287063797563540) (lf 8523849851) (lf 96768164659336)) (node (lf 1482805) (lf 15101305037) (lf 3514795) (lf 1482805))) (node (node (lf 11745222791) (lf 1459221259950268420) (lf 62129722662989) (lf 3514795)) (node (lf 990895282853150860) (lf 5302181903) (lf 1007699) (lf 105565196386356)) (node (lf 15906250925) (lf 9076770979996205891734) (lf 1711436586065559612) (lf 15906250925)) (node (lf 106115288703129) (lf 140202833862875) (lf 3211559) (lf 106115288703129)))) (node (node (node (lf 1409359877) (lf 68723839311925) (lf 12986944728738600452128) (lf 3408193)) (node (lf 46732801122323) (lf 14430036103) (lf 1957999) (lf 3408241)) (node (lf 15100813465) (lf 15101206733) (lf 1728691) (lf 123159530176596)) (node (lf 16040583343) (lf 8255152219) (lf 9445881521099733975230) (lf 16040583343))) (node (node (lf 4765048839) (lf 16980091053) (lf 55531981545509) (lf 3260747)) (node (lf 47830433718291) (lf 647245) (lf 140203773452463) (lf 3391869)) (node (lf 161635054706694) (lf 14698602707) (lf 17114783959) (lf 139653278580836)) (node (lf 12953460881) (lf 12839492374438441861196) (lf 3162371) (lf 12953460881))) (node (node (lf 9731907717) (lf 1441187619047702560) (lf 13208337187768711561254) (lf 3490135)) (node (lf 6789122479188201341064) (lf 15906513101) (lf 13577312605488242360368) (lf 126453501706256)) (node (lf 385069) (lf 9003002018649834291348) (lf 8523833403) (lf 385069)) (node (lf 1387141674136125476) (lf 16980353237) (lf 3293449) (lf 1387141674136125476))) (node (node (lf 7674566190327676371080) (lf 15369674949) (lf 68726792429645) (lf 3424613)) (node (lf 999903581216882830) (lf 14966989007) (lf 679987) (lf 1753174)) (node (lf 15906349229) (lf 14564384981) (lf 141304224653533) (lf 15906349229)) (node (lf 12416622745) (lf 15101321431) (lf 3162411) (lf 12416622745)))) (node (node (node (lf 4630814725) (lf 106115557187765) (lf 141302345490641) (lf 3522881)) (node (lf 46732801122309) (lf 1035945575865442438) (lf 69826572574799) (lf 3506545)) (node (lf 55528357404677) (lf 16175079633) (lf 2007253) (lf 138552693194836)) (node (lf 62126769446959) (lf 14698569883) (lf 17249067261) (lf 62126769446959))) (node (node (lf 13355835527) (lf 12953575611) (lf 13134568226422340206628) (lf 3293521)) (node (lf 10268893319) (lf 1695949) (lf 1144046262788145326) (lf 3506557)) (node (lf 126455515504774) (lf 1744981) (lf 17248755897) (lf 126455515504774)) (node (lf 1466419) (lf 139103322218715) (lf 3252619) (lf 1466419))) (node (node (lf 10268844169) (lf 9445602264933595545776) (lf 1108016365720846534) (lf 3293533)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 141303419347121) (lf 117657945423896)) (node (lf 1532079) (lf 1540282755446358038) (lf 16980598971) (lf 1532079)) (node (lf 101716973740181) (lf 69825498701915) (lf 3293463) (lf 101716973740181))) (node (node (lf 1204243) (lf 125908377182341) (lf 13429788191944442740780) (lf 3359079)) (node (lf 53330676293657) (lf 16040714439) (lf 2007267) (lf 1966192)) (node (lf 3288719399) (lf 14564384921) (lf 9445872513900345000124) (lf 3288719399)) (node (lf 1515673) (lf 140202699612375) (lf 3522863) (lf 1515673)))) (node (node (node (lf 13221601413) (lf 16980091067) (lf 9445746397716005191840) (lf 3342661)) (node (lf 14295408787) (lf 14564237449) (lf 69826438291503) (lf 3424627)) (node (lf 12148121765) (lf 5839167571) (lf 16980549813) (lf 126458199326806)) (node (lf 12953460911) (lf 68725987057755) (lf 17249050865) (lf 12953460911))) (node (node (lf 1122313) (lf 17114341567) (lf 1099008066820260004) (lf 3424597)) (node (lf 963853893275631750) (lf 5436448837) (lf 62129856946225) (lf 3408255)) (node (lf 12416589989) (lf 12544200348022960848916) (lf 135256306548920) (lf 12416589989)) (node (lf 12550840499) (lf 16980353243) (lf 3326211) (lf 12550840499))) (node (node (lf 11611021453) (lf 1613893) (lf 1108016365720617126) (lf 3375457)) (node (lf 14698111123) (lf 6376005711) (lf 9445818464107209818288) (lf 131951596797976)) (node (lf 7315234853) (lf 119311441649815) (lf 1144052860663316666) (lf 7315234853)) (node (lf 9002839869819446395028) (lf 69825364451415) (lf 3490073) (lf 9002839869819446395028))) (node (node (lf 10403094675) (lf 47834057990151) (lf 139104396091597) (lf 3506535)) (node (lf 1581217) (lf 53331750412305) (lf 2023651) (lf 117660629778496)) (node (lf 7449468967) (lf 14564368537) (lf 2089087) (lf 7449468967)) (node (lf 12550824091) (lf 14967038159) (lf 3391797) (lf 12550824091))))) (node (node (node (node (lf 1106053) (lf 68723839311931) (lf 53332690051153) (lf 3178813)) (node (lf 1220629) (lf 15503843527) (lf 1080994217999302828) (lf 3285391)) (node (lf 15100813457) (lf 16174948559) (lf 2056371) (lf 138551351017536)) (node (lf 16040468655) (lf 1794139) (lf 141304358985951) (lf 16040468655))) (node (node (lf 1105927) (lf 12685058221) (lf 15504023779) (lf 3162443)) (node (lf 14295408773) (lf 118760544960648) (lf 140203907735727) (lf 3219847)) (node (lf 1026919682631049348) (lf 14430150867) (lf 2023655) (lf 138553498501216)) (node (lf 11879686289) (lf 68725718556749) (lf 17248952513) (lf 11879686289))) (node (node (lf 10268778631) (lf 35738356260897) (lf 61029808365639) (lf 3408215)) (node (lf 1261021641035644936) (lf 7315628109) (lf 13577312605488510992464) (lf 83572547584016)) (node (lf 101166211170440) (lf 9003002018649834406036) (lf 8389615707) (lf 101166211170440)) (node (lf 33538661834789) (lf 16980386013) (lf 3547567) (lf 33538661834789))) (node (node (lf 82209907429036952849072136) (lf 14295867589) (lf 62129722662957) (lf 3539297)) (node (lf 10403111055) (lf 7449862223) (lf 1007667) (lf 117659824472116)) (node (lf 12684992677) (lf 9076798002144061472918) (lf 14020088513050138345532) (lf 12684992677)) (node (lf 12953526453) (lf 15101321435) (lf 3227943) (lf 12953526453)))) (node (node (node (lf 2483101701) (lf 68723839311917) (lf 1585320401457250336) (lf 3440961)) (node (lf 29138736029701) (lf 15503777927) (lf 69826572574823) (lf 3441009)) (node (lf 15100813457) (lf 16174948557) (lf 9224480056518695862450) (lf 125358553464916)) (node (lf 16040452239) (lf 6376087635) (lf 9445881521099197104318) (lf 16040452239))) (node (node (lf 10134560903) (lf 1564735) (lf 57731139018789) (lf 3293515)) (node (lf 47830433718279) (lf 745549) (lf 140203773255855) (lf 3416479)) (node (lf 11745419399) (lf 14430134419) (lf 16577781975) (lf 139653412798566)) (node (lf 16174817457) (lf 12839492372788973043788) (lf 3187075) (lf 16174817457))) (node (node (lf 10268778629) (lf 1441187619047604256) (lf 131407143526599) (lf 3539287)) (node (lf 7969822190145161576596) (lf 14832738501) (lf 13577312604388730732592) (lf 1245208)) (node (lf 483375) (lf 1761367) (lf 13946306041455445753914) (lf 483375)) (node (lf 1387141674136125460) (lf 16980353229) (lf 3457297) (lf 1387141674136125460))) (node (node (lf 7674638247921714299016) (lf 14295801989) (lf 68726792429613) (lf 3457381)) (node (lf 1318945) (lf 16040730831) (lf 1666398938913718322) (lf 1835104)) (node (lf 15906218125) (lf 15101272279) (lf 141304224653501) (lf 15906218125)) (node (lf 12953526425) (lf 140202833862863) (lf 3244331) (lf 12953526425)))) (node (node (node (lf 10000343173) (lf 12953559227) (lf 141302345490593) (lf 3547567)) (node (lf 10182836929063844724740) (lf 13356277897) (lf 69826572574767) (lf 3539313)) (node (lf 55528894275589) (lf 15101206673) (lf 2007221) (lf 139652204838996)) (node (lf 35737416605713) (lf 9224371956933029675162) (lf 17249067249) (lf 35737416605713))) (node (node (lf 13355901063) (lf 140200686117051) (lf 13134550210374361710628) (lf 3342673)) (node (lf 14429659287) (lf 1794253) (lf 1144045712428351662) (lf 3539325)) (node (lf 12416508069) (lf 1531274456545771588) (lf 140753999134936) (lf 12416508069)) (node (lf 3959857203) (lf 15101305051) (lf 3260675) (lf 3959857203))) (node (node (lf 1187977) (lf 9445602264933595545760) (lf 1108016365720846502) (lf 3342685)) (node (lf 1269907) (lf 15906480269) (lf 1153054011731837136) (lf 123155503644696)) (node (lf 12483674284) (lf 1540278906820018198) (lf 17114816731) (lf 12483674284)) (node (lf 6936804533563976614036) (lf 53332690001999) (lf 3375385) (lf 6936804533563976614036))) (node (node (lf 1543675923) (lf 1026937276964839556) (lf 139104396091621) (lf 3408231)) (node (lf 53330676293649) (lf 16040845519) (lf 2007251) (lf 2064508)) (node (lf 4228259887) (lf 15101272277) (lf 9445872513899808129212) (lf 4228259887)) (node (lf 4228358203) (lf 14967070935) (lf 3227955) (lf 4228358203)))) (node (node (node (lf 11074183301) (lf 12953559221) (lf 9445746397715736690848) (lf 3211591)) (node (lf 10268876933) (lf 14564335753) (lf 13503521126143398363182) (lf 3506547)) (node (lf 15369347237) (lf 6107603027) (lf 16443547861) (lf 131955757547606)) (node (lf 11879702673) (lf 68725718605909) (lf 17249050849) (lf 11879702673))) (node (node (lf 13745036271623) (lf 17114325179) (lf 1062975421309026468) (lf 3473749)) (node (lf 1253401) (lf 6241787981) (lf 62129856913489) (lf 3441023)) (node (lf 12416491657) (lf 1531274456545656852) (lf 140753998905528) (lf 12416491657)) (node (lf 12148170899) (lf 123709890928845) (lf 3350935) (lf 12148170899))) (node (node (lf 13758505101) (lf 55531042086981) (lf 62129454243941) (lf 3408225)) (node (lf 12684894357) (lf 7449747535) (lf 1153054011731607728) (lf 138548666662936)) (node (lf 7315365933) (lf 9076798002144061571270) (lf 2072701) (lf 7315365933)) (node (lf 9002857884217955877012) (lf 69825364418639) (lf 3522841) (lf 9002857884217955877012))) (node (node (lf 12013707411) (lf 56630687883271) (lf 139104396091565) (lf 3178861)) (node (lf 1843361) (lf 62128917192781) (lf 2023635) (lf 123158187999296)) (node (lf 7449600047) (lf 1843417) (lf 1720444884832075870) (lf 7449600047)) (node (lf 16845856923) (lf 17114587351) (lf 3424565) (lf 16845856923))))) (node (node (node (node (lf 9798992004) (lf 68723570860085) (lf 1585320401457348688) (lf 3350935)) (node (lf 29138736029715) (lf 13893165191) (lf 1135039063399170220) (lf 3342703)) (node (lf 15101075617) (lf 14027448465) (lf 1859795) (lf 139650862661696)) (node (lf 12819226791) (lf 6376104027) (lf 9445881521099734106334) (lf 12819226791))) (node (node (lf 1543577607) (lf 139100905971885) (lf 1876069) (lf 3195211)) (node (lf 14295670933) (lf 118761216065672) (lf 132507191861423) (lf 3309947)) (node (lf 1368103) (lf 14698586323) (lf 2023639) (lf 139653010145376)) (node (lf 16174686381) (lf 105181121531399715726983244) (lf 17248821441) (lf 16174686381))) (node (node (lf 10268778631) (lf 35738356162593) (lf 13208364209916567371846) (lf 3424599)) (node (lf 1261025489527685128) (lf 14027432133) (lf 13577312605488510992432) (lf 1179664)) (node (lf 101166882275464) (lf 9002984002601856041108) (lf 8389615675) (lf 101166882275464)) (node (lf 33538661834773) (lf 139103053717709) (lf 3383707) (lf 33538661834773))) (node (node (lf 97317584773263) (lf 15369609413) (lf 68727060930637) (lf 3375461)) (node (lf 999903581619568790) (lf 6375989263) (lf 811091) (lf 1572928)) (node (lf 11611185293) (lf 123709622509781) (lf 1711436585126035516) (lf 11611185293)) (node (lf 12416622745) (lf 123710025162959) (lf 3309863) (lf 12416622745)))) (node (node (node (lf 4630585349) (lf 68723570810925) (lf 1585320401323032608) (lf 3473729)) (node (lf 46730922074117) (lf 127008023109831) (lf 62129856897103) (lf 3457393)) (node (lf 1351717) (lf 14027432081) (lf 2072821) (lf 126458065109076)) (node (lf 1450033) (lf 14967087323) (lf 9445881518900173848766) (lf 1450033))) (node (node (lf 11208302727) (lf 69823350956091) (lf 59930162274341) (lf 3342667)) (node (lf 1252047976952643590) (lf 745551) (lf 1144046262788341966) (lf 3441021)) (node (lf 15503581351) (lf 14698569875) (lf 16577667257) (lf 139654889193596)) (node (lf 16174686353) (lf 12839492374438441812044) (lf 3195139) (lf 16174686353))) (node (node (lf 10268778629) (lf 1441187618913386528) (lf 127008828350631) (lf 3195229)) (node (lf 7969822186296669536392) (lf 15906480325) (lf 141303419363565) (lf 105563317338136)) (node (lf 163831125229612) (lf 52232641372183) (lf 17114833147) (lf 163831125229612)) (node (lf 1387137825643986964) (lf 1826911) (lf 3178773) (lf 1387137825643986964))) (node (node (lf 7674638256168252850312) (lf 15369543813) (lf 13429734148748914294828) (lf 3506533)) (node (lf 35736342700049) (lf 14027448463) (lf 2023669) (lf 1867876)) (node (lf 8707709976289488437388) (lf 15101272279) (lf 9445872513900345131228) (lf 8707709976289488437388)) (node (lf 1581241) (lf 15101321423) (lf 3309867) (lf 1581241)))) (node (node (node (lf 11074084997) (lf 12685107381) (lf 9445746397716005191888) (lf 3178821)) (node (lf 10268876947) (lf 14564253833) (lf 62129856700463) (lf 3359091)) (node (lf 1315079681447600132) (lf 16174948497) (lf 16980549861) (lf 123159664394326)) (node (lf 62126769446957) (lf 1810525) (lf 17249067233) (lf 62126769446957))) (node (node (lf 13356032135) (lf 12953575599) (lf 130307497435301) (lf 3375445)) (node (lf 14429642899) (lf 14631420108) (lf 1974385) (lf 3359103)) (node (lf 12416589991) (lf 1531274456545771540) (lf 140753999134904) (lf 12416589991)) (node (lf 3557187603) (lf 139103053766869) (lf 3293443) (lf 3557187603))) (node (node (lf 1253513) (lf 9445602264933327044768) (lf 1071983720075411622) (lf 3211615)) (node (lf 1532059) (lf 1695823) (lf 1153054011731837104) (lf 125354526933016)) (node (lf 3288703013) (lf 1540282755446259734) (lf 17114816699) (lf 3288703013)) (node (lf 9002857885867424759972) (lf 69825498701911) (lf 3408153) (lf 9002857885867424759972))) (node (node (lf 5570224147) (lf 1630279) (lf 132507057823949) (lf 3424615)) (node (lf 1319065) (lf 1712209) (lf 2007219) (lf 2080894)) (node (lf 7449485359) (lf 15101272277) (lf 9335178535360133824700) (lf 7449485359)) (node (lf 4228341811) (lf 17114587355) (lf 3309875) (lf 4228341811)))) (node (node (node (lf 13221666949) (lf 139101174472885) (lf 9445746396616225063072) (lf 3227975)) (node (lf 12147957909) (lf 118761216065732) (lf 140203907735783) (lf 3252619)) (node (lf 12148056197) (lf 5704933395) (lf 16443547829) (lf 139652339056726)) (node (lf 16174686383) (lf 53332555767885) (lf 17249050817) (lf 16174686383))) (node (node (lf 13745036271621) (lf 17114325167) (lf 1099004218327990436) (lf 3490133)) (node (lf 18143619768341) (lf 7315529805) (lf 62129856913457) (lf 3473791)) (node (lf 12416589961) (lf 121510330671253) (lf 140753864687800) (lf 12416589961)) (node (lf 12550824083) (lf 139103322218709) (lf 3416479) (lf 12550824083))) (node (node (lf 9731956871) (lf 55531042021381) (lf 1941613) (lf 3473761)) (node (lf 990879889287708812) (lf 6375989319) (lf 1153054011597390000) (lf 139648178307096)) (node (lf 11879686309) (lf 8191327264458147414166) (lf 1711436586065690716) (lf 11879686309)) (node (lf 9002857885867424645268) (lf 12913288357932669026382) (lf 3178789) (lf 9002857885867424645268))) (node (node (lf 14161207443) (lf 1468220762757849094) (lf 139104127590605) (lf 3309933)) (node (lf 12953329817) (lf 62128917192721) (lf 2023603) (lf 125357211287616)) (node (lf 91277957943850287122137102) (lf 15101272217) (lf 1720444884832075838) (lf 91277957943850287122137102)) (node (lf 9224227824150620029082) (lf 17114587343) (lf 3473717) (lf 9224227824150620029082))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc613c83d506a1 0x102417e83d10561 0xf2c2bb4733881e 0x75427b81de8e6b) (w 0x77e051811f03ab 0xd4a27bc5430b01 0x138c19a47378636 0x8e40aa47398abe)) (q (w 0x138c2c04235846a 0x19a635686688473 0x13c42ba473b8d16 0x2440e645758af2) (w 0x14ac1fc835c8af3 0x1cfe35c86428e7b 0x19743a0c6ad0d55 0x1d16204855f0e87))) (q (q (w 0x10f621e84f30881 0x16ac2d685df0231 0x142422a44418006 0x12342bf45df89fe) (w 0xd4c39f85d48e8f 0x1d2e1f282b68e93 0x1a3a6c4eb06a5 0xd1400f874f8136)) (q (w 0x13d41a147518682 0x140c1a243438696 0x1d4e18d83368697 0x1d5605a852b06c1) (w 0x1aa43abc6b90d6d 0x1d6e05980068eb3 0x13f41b2475d8162 0xf9c141835f86be)))) (q (q (q (w 0x1d7e136834686cb 0x157c3b0c7410d15 0x167437e4763898a 0x169c38247658b3e) (w 0x342392c7650e4a 0x8dc0aa47678202 0x3fc06842338466 0x1da62118446846f)) (q (w 0x1dae1c183790da1 0x1db61c1837d0da9 0x1dbe32186b90c6d 0x1a5e2e3869709d9) (w 0x1c123b8c6ad0c15 0x1c1a3b9c5990b26 0x1dce3b9872f0b3e 0x14f629f84ef0a79))) (q (q (w 0x1ae432d453f83de 0x10343bbc6b70eeb 0x1dee28785348ef3 0x14d23bec5130a69) (w 0x1a842fe477f8b26 0x16fc32e840a8f03 0x1e160f4853c8f07 0x10323c3c65b0819)) (q (w 0x1e2630885c30cc2 0x1e2e33c86910c91 0x19743c6c6ad0c71 0x1b340f686e68f1f) (w 0x1dd63ba86428f23 0x1adc2c1479386a2 0x19823cac65b0b8e 0x1dc42fd46618cc6))))) (q (q (q (q (w 0x1e0e3c186388f2f 0x15f23ccc28906c5 0x1a8431d479b8a86 0x1e7e271857c8f3b) (w 0x18123d0c2eb054d 0x1ab432e47a38d46 0x1e9e13283408f4b 0x93a3d4c54f0ae1)) (q (w 0xa2c1af47898f12 0x1eb618d83388f57 0x9323d7c6b90c11 0x1ec635b85c70c12) (w 0x1aa23d9c0f701a1 0x13fc0ec47b58d72 0x1ee60d181548f6f 0x9623ddc2650685))) (q (q (w 0xc4c20f47bd835a 0x1f0635c86888f7f 0x16e42e947c38ce6 0x174e0d684d68b73) (w 0xac42f786590c59 0x6f40ec47c5829e 0x1f2614580068f8f 0x17c23e5c21f0ae5)) (q (w 0x15ca2f8c14f0b7a 0x1d523e6c2290a36 0x12342c1475587fa 0xf2c28c83448f9f) (w 0xee41e482b68fa3 0xa9416382a68fa7 0x1f5e35685fa8fab 0x1f661e6847b0ae9)))) (q (q (q (w 0x1f6e31f86630c01 0x1f7633686910c79 0xd8a3efc4350672 0x26c1a1428b8516) (w 0x1ada3f0c2650792 0x1ec42c147af8f5e 0x1f8e331863e8f63 0x1f9629185930a6d)) (q (w 0x14da3f3c3a10db9 0x6b40a447e983d2 0x1ae635c86728fd7 0xada3f6c097000d) (w 0x13ac19c47ef8776 0x17be2f7814e8fe3 0x1ada3f9c5230a71 0x1f062bf86b78f82))) (q (q (w 0x12d23fac131028d 0xb3c26a47f785e6 0x1fee05381d88ff3 0xbc41c782cd056d) (w 0xe521c7c41d083e 0x111a06dc32f01b6 0x137a197c5c70ce6 0x34a3fec47d034e)) (q (w 0x135a084c109013e 0x51a3ffc14902d2 0x1e043574801835a 0x1d463e987508f03) (w 0xd0a401c6a10d5d 0x1c1e48265014a 0x1d441938329056e 0x20161e487ba8ea3)))))) (q (q (q (q (q (w 0x201e0c780ed049d 0x54c1c885850ab5 0x1b340f586e08723 0x161604e87ec8ab7) (w 0x1fb637c85990e29 0x92c3b8c7710d55 0x202e04e80d29013 0x10fa406c2cf090d)) (q (w 0xde43a8480f84d6 0x1d462898037050a 0x1af4408c6a10c8d 0x153c2c3481386a2) (w 0x205e34f85b0902b 0x121a40cc0030bda 0x206e21c843f02d2 0x20760b181690291))) (q (q (w 0x89c0aa481f890e 0x205c31442198432 0x158a113c2b10006 0x1a7c31448178e86) (w 0x208e1eb83509043 0x209606c83bb0729 0x8ae10d822b02a9 0x16021e6c3cd0fdd)) (q (w 0x16f42dd47ef8eee 0x58c269880c8b77 0x48421d8149087e 0x26400345bd83d2) (w 0x209e3308406901b 0x198c32548298d82 0x1f1e04c87c68c97 0x13da415c1df000e)))) (q (q (q (w 0x1af42048563048a 0x171c2e0865b0d52 0xc6c1a886430c8e 0x552416c3a10a86) (w 0x15442a982b70906 0xf3411585750ae6 0x150c2b143cd825e 0x1e963d285fa8907)) (q (w 0x10223a1c743081d 0x3cc18d87938f26 0x7a40f786e30dca 0x9dc29a853706b2) (w 0x1b82371c3cf0742 0x1494371882f8a2a 0x1b9c07984089063 0x18e42df865d0476))) (q (q (w 0xc6c37546398742 0xf3c1d08639066e 0x18e641883fd0122 0x171c32183510dd5) (w 0x20c604883370c6e 0x82c20487a50399 0x1e9604883a101e6 0xc6c3d281ef0df5)) (q (w 0x1e961d0883109d6 0x20c637784610de5 0x14dc1ac87a50dc5 0x18e42c484f10a6a) (w 0x11442928277079e 0x20242b143598d9a 0x92a31cc0f30416 0x1b9a371c1cd0f2e))))) (q (q (q (q (w 0x7bc1d086e10c72 0x1504116853703d2 0xd642c3858f09e2 0xd6636684510a4a) (w 0x135231cc8170811 0x10223cbc4dd02c6 0xdac29a47a58eea 0xde429a48098a26)) (q (w 0x1ba2419c513102f 0x20de29a883586f2 0x144c37448398a4a 0x1e5c24448399072) (w 0xd6441c483b89aa 0x20f62ab815486b3 0x82c12787710ac1 0x20fe23485608ee3))) (q (q (w 0x8ca2eec5c50bb9 0x3ec12c82570442 0x210e17f840c9083 0xcdc18d82890dd5) (w 0x174e2e98830908b 0x14dc423c1e90dc1 0x14543f44849905e 0x212e3ce86ae8fd3)) (q (w 0x117c12d855f067a 0xcda426c43b087e 0x1abc31f856309c6 0x17f430085c10b86) (w 0x1acc3f188448b87 0x18fe10585630bfb 0x7bc37b86e70a86 0x1b8404883a10a6e)))) (q (q (q (w 0x18fa422c5250fd2 0x18fe2a180910742 0xa2fec0910bf9 0x1b9a427c5b30b62) (w 0x17f42af845f0ba6 0xe8422885430c7e 0x1b8442285110dee 0xcda2e9c5250fd2)) (q (w 0x1abc27585c10c76 0x18fe2e18563039a 0x208a422c5110871 0x214618d83370ede) (w 0x135c26e82cb0911 0xd642e9883890a7 0x82c31f43598d9a 0x17c434345d38122))) (q (q (w 0x20e6161855e8d0f 0x1a42ac1210dc1 0x215e0ec81df037a 0x180a42cc12f02a9) (w 0x17f42af485b8b8a 0x20640a745fd88c2 0x13942e181cc9033 0x174c10580910b87)) (q (w 0x17b62f6814e8ba7 0x21762af884b066d 0x1aa419b84e30abd 0x18a4158485f8c6e) (w 0x89410b815490c3 0x1a3a42bc857044b 0x218e32f868f8d22 0xe52432c40f099a))))))) (q (q (q (q (q (q (w 0x219e2aa83f701b2 0x1a52434c1a502a9 0x171630984cd0b8a 0x73a435c16503b1) (w 0x7bc29b486d8122 0x39a437c50f0b3e 0x7fa033c0eb00ce 0x120421d40e781ae)) (q (w 0x7fe272858081d7 0xa438c78d0bad 0x20aa439c5ad0b56 0x1cfc2fc482b83d2) (w 0x20b61eb882c90eb 0x1c7c38e85430bf9 0x174c37d85990b4a 0x14541d086e50e32))) (q (q (w 0x166437b45fd8a22 0x174c42886e58dce 0x1b8438ec3a10122 0x17f613b85150bfa) (w 0x117c41881210875 0x14cc09788568e3f 0x2b4063803b0552 0x18a42d985b10006)) (q (w 0x214044808f0e66 0xbdc12d833705f2 0x197431d840f066a 0x1abc2df85c10bae) (w 0x20aa31dc31b0d56 0x1c7c31d85670402 0x113c01b86e10de6 0x17f42ca80f30742)))) (q (q (q (w 0x21c4061444f8dee 0x113c37245fd866e 0x8443d18682889f 0x5f416e84b9093a) (w 0x13dc2be815d03ea 0x1af420385630abe 0x171c2e0865b0d52 0x20b441186430c8e)) (q (w 0x9dc227854307ae 0x1c7418d83a10886 0x1bd41ac86eb04ee 0x9421acc6cd0512) (w 0x190c1aa444f8206 0x8a441545c18b8e 0x191e2cf86e68c77 0x2144375468386b2))) (q (q (w 0x164c37b809104ee 0x1c762c986f68dcb 0x18a402082fb0561 0x16c42d685b30b92) (w 0x2b400780030b56 0x32419c840d0156 0x175431b865b0186 0xf5c41186430b8e)) (q (w 0x3cc13b831b0e3a 0x1b941cc839f0122 0x183435085d885f7 0xbec37545ab8186) (w 0x1b8401b863a85f7 0xd64287868305f6 0x208a17dc6cd0512 0x16222d6c3d70f4a))))) (q (q (q (q (w 0xc6c41145b18a9e 0x171e272857c8b67 0x143c17d82850799 0x8bc34342fb86b2) (w 0x15f42c0817d093a 0xbee17d86e886b3 0x7321e6c2f70551 0x14ea24ec5bf0bf6)) (q (w 0x9cc21f45d986f2 0x18a604680c88c1b 0x158a17dc75105f5 0x17ec35581cd09ca) (w 0x182c12545bf8b7e 0xd5c3ba840c8bf7 0x9ce13983428c77 0x14ea321c4e50399))) (q (q (w 0x144c29d46838706 0x166c26e468786f6 0x1b961e583448d57 0xe0c38fc1f30a75) (w 0x1d460f9853c8e67 0x3dc06647a38706 0x10cc3ee83369057 0x215e230855e90a3)) (q (w 0x1432438c1f30d0d 0x15820fdc1fd03f6 0x34a0fec469041e 0xe0c0f9887780ae) (w 0x161443dc0f710f3 0x14ea17dc2fb006e 0x131a2c2c1eb0a2a 0x1d4243ec57d0d6e)))) (q (q (q (w 0xdf4376487f8702 0x13c4441c5351103 0x22141f88586910b 0x1bb4228852505f6) (w 0x93a228c6f705f6 0x21443d45ab8b56 0x1bdc2cb86ec910b 0x10ca228c2fb08a2)) (q (w 0x19ac0e7888789d2 0x1abc30a86a10c06 0x144c2ec46038d6a 0x150c41885608bb3) (w 0x2226100821f0dea 0x111a3e0c7c1098d 0x222e1aa84e789ce 0x15f2030c06100dd))) (q (q (w 0x1adc265406f891a 0x223e35086bc911b 0x2246292842508b1 0xd8a401c8030cd5) (w 0x1dbc19b4893865a 0x8840aa476f8e6e 0x1ed43394221842a 0x108c23084490ac2)) (q (w 0x1ed61be853a8ce7 0x1a3244ac2f30965 0x112433b84c70d42 0x150c24686728d1b) (w 0x1234230868c8ce7 0x1cec263468d8846 0x22662708446912f 0x11ac19d884b0ac9)))))) (q (q (q (q (q (w 0x1a84335456584ba 0x1f763ee84308cd7 0x19e2447c88f0ced 0xf0c20f46798d22) (w 0x13e027880a9137 0x19b2405c4610ac1 0x144429d466d8d22 0x14f244fc525113b)) (q (w 0x27c0ea48a18b46 0x9640d482329147 0x123438748a584aa 0xc422c48a78e22) (w 0x3a61e780e89153 0x75a455c5010b11 0x76a456c4f30a12 0x1372284c4f30a12))) (q (q (w 0x16ec00148af8626 0x22c629684588b77 0x22ce100822d04a9 0x112245ac31309bd) (w 0x21ac0ed48b78846 0x184e30a861290d7 0x19da45cc313054d 0x99c21c46778d42)) (q (w 0xc6c3b748bb88ee 0x22f61be853c8edf 0x98c15888210c31 0x55411e858a9043) (w 0x13e42c748bf907a 0xdb41b2458d8b1a 0x163e293880886cb 0x422404c5a31179)))) (q (q (q (w 0x1243fa410983c6 0x203e28e880e8feb 0x1832075c51701d5 0x14943da460d8a3a) (w 0x1ffe0d387fe9183 0x1a32081c1031149 0x1174339468d88ba 0x15961d285648ce7)) (q (w 0xa2dec5150b79 0x16bc00145b78b6e 0xe2da80028b5f 0x5fa0a7c5eb029d) (w 0x17d40dc417f8be6 0x6e62fb81b88b6b 0xac22f5c6250561 0x18ac15845f38c4e))) (q (q (w 0x17de31682b08beb 0x13b2158c62f0561 0x1a6c27646258d32 0x13b634e84ec8c4f) (w 0x18922a6c6a70a99 0x1a442e646258d5a 0x189e35086268b9b 0x5fa2edc6630bb5)) (q (w 0x1a8c0a7417f8c2a 0x17ae35185ea829f 0x16ba30ac6a50c9d 0x1a942f945af8d4a) (w 0x178634f85e08be7 0x18622f2c69f0bc9 0x1a7c30f46198d3e 0x16d634f85b48c3f))))) (q (q (q (q (w 0x17d2001c6850005 0x19642e545f58d0a 0x188632c86208b97 0x194a315c6590c65) (w 0x19642db462d8cb2 0x17de32c85f68b6f 0x1a2f4c6070bd1 0x6d440c460784da)) (q (w 0x9ac154462f836e 0x5ac2b946338626 0x6f40ed464f890a 0x193c2b746538242) (w 0x196633684328c9f 0x185c13045ff8bfe 0x10cc270855e8cc7 0x89a342c6690e82))) (q (q (w 0x121218ec31f063a 0x75c169831f82d2 0x13e427f85710ae6 0x1e343f881cc8d23) (w 0x170c31f46998fae 0x18fe2a7858a8b87 0x6860d481a102a9 0x6a617c82fd0561)) (q (w 0x39a34dc4630989 0xcac41240e78376 0x20a34ec55107ea 0x3540de832d016e) (w 0xc2e840838132 0x1ddc2044003815e 0xe641e984088ba3 0x1d5c11c83368d3f)))) (q (q (q (w 0x102432e865b0f1a 0x1a8e1f982b68d43 0xa82352c3690689 0x29c1a246a7850e) (w 0x209628d83cb0d5b 0x1cf2452c2d30ae5 0xf1c3d3473d8506 0x230e1fa82b6878f)) (q (w 0x2316211848d088d 0x1c2463c42f0999 0x103a464c0590096 0x2e43d548cb85fa) (w 0x23362a1880a8f57 0x8460a786050421 0x181623083a10d09 0x1a145c0b90515))) (q (q (w 0x15fa05cc0b70172 0x11c2342c17502ee 0xd72238c5eb0cfa 0x17b2467c52d0512) (w 0x1c1a0fbc1f70b6a 0x5cc45b45b587fa 0x97418e417782ee 0x111a19ec337067a)) (q (w 0x982172c2df05ca 0xff439742bb8576 0x22c614488b091a3 0x1a92469c4230861) (w 0x14142b946a5864a 0x17c434048d583ba 0x235e16284308d03 0x15f246ac51b11a9)))))))) (q (q (q (q (q (q (q (w 0x23661ec840d05ba 0x1a46dc22f0495 0x1dc19b40218042 0xda43cc40778112) (w 0x83440c48dd864a 0x236e10288da91bf 0x233a470c8030861 0x552467c369064a)) (q (w 0x154c22c84530312 0x15d42b9847d0a02 0x239614482a691c7 0x239e182830d056d) (w 0x13da474c5530ae1 0x128c22d45d18ba2 0x23b62a1863891d7 0x161c477c50108a9))) (q (q (w 0x114a478c595093e 0x127c17d85870a02 0x17da478c59511e2 0x2182479c3d907a6) (w 0x1c521e9c3d907a6 0x164c3d443fd87fa 0x23d61d084088f53 0xada47bc3a10de9)) (q (w 0x9a415448f98506 0x157a47dc30f04d3 0xfec1ae48fd8a8a 0x10c15343fb8506) (w 0x1f5413a82a491ff 0x12e02588fa8fab 0x23ee0218317054d 0x661538019053d)))) (q (q (q (w 0xcda480c275053d 0x12c2481c4090f1e 0x22943d449058316 0x241e1cb87cc914b) (w 0x15f2484c32d000d 0x16223bbc4090eee 0x762252c4a5047e 0xd12485c0a7044a)) (q (w 0x24362ec80a709fa 0x932487c2ed0965 0x178408b491182ee 0xb96172840c822f) (w 0x1ce2015c02b04fd 0x1d043c6846b04ba 0xb7416c844684ff 0x65412742dd85ca))) (q (q (w 0x11ae1f9835c85cb 0x115239cc0b7000d 0x148c2bd845308a2 0x244e105856088a3) (w 0x14f248ac5a50a79 0x27c0ec491786f2 0x246e181841c9233 0x150c43e491d87de)) (q (w 0x165c3f9487d891a 0x247e17882928fe7 0x1f0623085430f81 0x15ba490c5a10add) (w 0x1a3c265492388ea 0xbe01788a8924b 0x22a632d873f06a5 0x82c23088e10acd))))) (q (q (q (q (w 0x22a6454840891c3 0x1a493c73f0e6d 0xbfc4324047808e 0x2cc06848658332) (w 0x200e40185669253 0x24ae066802d01a5 0x98a496c509087d 0x159a30bc8730c2e)) (q (w 0x24be17f87438e86 0xb8424a854b0f89 0x1d5c1a885830b02 0x149429b454b8e7e) (w 0x114c17d84549263 0x24d613b85b29267 0x14da49bc5950a6d 0xbd425849398b36))) (q (q (w 0x117c17b84da8963 0x8540d0884089b7 0x8563f784088343 0x1fbe29284251265) (w 0x111a49dc4930af9 0x24f61ab878b8f16 0x1bc35bc6b70989 0xdc429d493f891a)) (q (w 0x40e0d081029283 0x9542c681850441 0x68642080fb0476 0xd022c6c5990b15) (w 0x25161ba894384d6 0x222e39f86b91115 0xce2493c9270ba9 0x117421947dd8fba)))) (q (q (q (w 0xe3419b49478846 0x7843de438d870e 0x2526212850c8f7b 0x252e1a0801f0689) (w 0x6f4010494d8a26 0x861a481d503b2 0x7323e5c59f0f95 0xdb420b494f8fb6)) (q (w 0x9b41a149518626 0xc5420c4953814a 0x255e135834692ab 0x1e62329c51f0ca5) (w 0x10dc1a447998a5a 0x1cd628c873492b3 0xd82480c0191201 0x1dfa4adc52706d6))) (q (q (w 0x149429a477f8a46 0x257e1cb833a92bb 0x50a4b0c6990c89 0x49c4b1c10f031e) (w 0x259e288893692cb 0xd824b4c3bd0685 0xa2a4b5c35d006a 0x25b61b583250a4e)) (q (w 0x25aa4b7c1e91281 0x25c6293832506d6 0x14d24b7c51512dd 0x25ce293836f0b46) (w 0x13124bac4750875 0x106a218c4310e76 0xfbc20b473b81fa 0x161c482858a92ef)))))) (q (q (q (q (q (w 0x255a482c5230b0f 0x14641e349578a3a 0x25e61928369078f 0x1b924bdc0f11085) (w 0xaa24bec5190142 0x260613a897f860a 0x1eaa491c5171245 0x32a3d5c3eb06da)) (q (w 0xca41a249838166 0x23a623a88e8930b 0x255a0b6c16d090d 0x109421f49878652) (w 0x262e1f784189313 0x107a4a7c94f0671 0x83441f498d81fa 0x263e0b58486907f))) (q (q (w 0x14e24c8c3b50729 0x132229cc52706e2 0x1de42c149938d1e 0x265e09e82a4932b) (w 0x14be27f852f03b1 0x79628a81e50a6d 0x2666253830509b9 0x266e26f82ed09ad)) (q (w 0x10f24cec26b053d 0x129c26b499f821e 0x268e09881449343 0x14ea4d2c3130551) (w 0x143c49c49a78a1e 0x26a602b80d09273 0x9d24d5c20b0495 0x26b614f8019059e)))) (q (q (q (w 0x20f4112823d01cd 0xa4448440e782aa 0x20f6296835f06c2 0x24261e1805d01bd) (w 0x75a4d7c1850965 0x16ca4d8c1210376 0x66c3dc49b384f2 0x128c0cf84d68f73)) (q (w 0x269a26bc5750456 0xa4a4d3c5250706 0xa7c15482f30062 0x7c19f8274936b) (w 0x237629688dc936f 0x1d123bec3770ef9 0x4a24dcc3a10a86 0x112e223844b02f6))) (q (q (w 0x26ee1d085430eed 0x26f604580930b75 0xc0c4dfc30b056d 0x5ac0fc81549383) (w 0x7024e1c5730ade 0x7320e0c07d03a6 0xcac23541d38c5e 0xef43d3446b8a56)) (q (w 0x18be28384f30a57 0x15323d3c2d90501 0x1af42c0454d8bee 0xde41a246278c4e) (w 0x1fce1be87f2938b 0xd4a4e3c0570291 0xe0c29e479f8f3e 0x272e29389409393))))) (q (q (q (q (w 0x1ba4e6c0851099 0x15f24e7c54307ae 0x274e2a189d187ae 0x1d4a4eac59903c9) (w 0x4bc47547538742 0x10fc167881e91d7 0x84c4d8481f8876 0x1162109c1e10a3e)) (q (w 0x14d24ebc131051a 0x144c1bc85230b32 0x276e16582a893b3 0x1142165c2cb0871) (w 0xdf429a49dd893e 0x27861bf887693bf 0x232a065c0570195 0xbdc14f48cb873e))) (q (q (w 0x1824f1c25b04ee 0xbac20f4061833a 0x279e15e83ac93cb 0x27a61898375083d) (w 0x127c29b84f308a1 0x201c20f49eb8b2a 0x2143724807916a 0x27b61b8853c8dcb)) (q (w 0xe842e149ef83de 0x14444a049f18416 0x11ec18884de9283 0x223e447806e93e7) (w 0x5b2372c5190dc9 0xb344db416d85aa 0x1ea628787a885ab 0x256a4dbc5130d49)))) (q (q (q (w 0xdd4317495b864a 0x275629189d48c5f 0x18ca4f5c52913d5 0x14a4478463386ea) (w 0x24ce292893291e3 0x16324a2c51d1289 0x145c474458d8a46 0x1f2e28a87ca91d3)) (q (w 0x26c2484c10d1211 0x13bc29749b18a3e 0x231622e88c48a5f 0x229213fc3a504fd) (w 0x13bc34848a58a9e 0x242e290890a8d23 0x116a010c5210041 0x259a22bc45709f6))) (q (q (w 0x164c452445b8a46 0xa9400f87d4914b 0x27d6024800692cf 0xac2449c0791125) (w 0x25624fbc399073e 0x15cc2ba88d50a06 0x256605382290796 0xa6426e84a7056d)) (q (w 0x55416784850276 0x5a41a2834903b2 0x140c28285530aa2 0x8a43e688d50aea) (w 0x4ee28c83cb014e 0x74214cc115039d 0xe5c10083370fb6 0x27223e6c56f0ae2))))))) (q (q (q (q (q (q (w 0x249c06141eb83d6 0x5240c088688fb7 0x21a609089b1028a 0x23561898375082d) (w 0x89a48cc1e71231 0xd44055892784f2 0x195c1ef49f98e6e 0xe7419a43df8be6)) (q (w 0x195e2dd86170562 0x1e341d288390669 0x4446f48398e82 0x1e3419b83350ac6) (w 0x173c04a48df8e82 0x12ac22b409590e6 0x27ee25585908b9f 0x1a3bac77506ad))) (q (q (w 0x200c4a349fd8162 0x27964f2841a9007 0x132a4ffc5931029 0x24ea0b9c17302f6) (w 0x3bc172417b89c6 0xb4018835e85cb 0x2236446858286bf 0x10cc16184650f89)) (q (w 0xf6c2be42c3886a 0x188c140493b8a92 0xf6c1ee87c49403 0x103415e840887b7) (w 0x149c2cd877a9407 0x14ec29286f08ef7 0x1c4c2cd8710940b 0x1b6c1bd8710940f)))) (q (q (q (w 0x28262fa86508e23 0x179c09449e793ce 0x10443985c89417 0x3422045c98532) (w 0x1106048886d0b92 0x172629b85230ded 0x21ce2f685e50251 0x160a506c52313fd)) (q (w 0xf5c350458387ba 0xcf41c5854c8d43 0x240a19ec78d0c4a 0x1cb22a6c3d10732) (w 0x1352396c5230a4a 0x25226ac47b061a 0x1d40148625038e 0xd4439b80110852))) (q (q (w 0xcdc19a85630abe 0x1af43c687411022 0xc6c2a189d30d76 0xffc15b407587ae) (w 0x51c00b8140812b 0x4c41488458802f 0xf4443041c78a5a 0x187c140442987aa)) (q (w 0x1e40694a0f90c2 0x150c3a34a1181a2 0x1f0624687c09427 0x1a4a4a0c5271281) (w 0x148c2c44693904e 0x171c0e645898b32 0x209e2dd8a008b8f 0x7e00f807b000d))))) (q (q (q (q (w 0x17c203dc0ef0601 0x1f02500c2030412 0x47c0a247c188ba 0xe842e94a15809a) (w 0x2866079824c942f 0x286e27784ff03ad 0x4ca50ec3751171 0x12443e24a1f806e)) (q (w 0x25f627e897c9443 0x288e19c825f13f1 0x1762512c4e500dd 0xf5c2034a278a46) (w 0x131c12187469453 0x1d0434486bf1016 0x118433a86b90cf2 0x1ba344c543091a))) (q (q (w 0x1a2446247479026 0x284c3d782489027 0xf6424c857c9457 0xfac1b384188933) (w 0x146435243678782 0xb640bd83508d4b 0xe03b800282f7 0x1024206839b0351)) (q (w 0x2ac05685ba945b 0x151c1038560945f 0x28ce18a80709463 0x103251ac54300dd) (w 0x3cc4d54a378352 0x17d432883aa9357 0x19461ba84188beb 0x17ba51cc2c10be9)))) (q (q (q (w 0x20e251dc231045e 0x29413948398636 0x1bc270844884e7 0xf441584a3d891a) (w 0x5e40be8448947f 0x16ec13e83549483 0x28ec2c14a43945e 0x97446b8334948b)) (q (w 0xd44170879a91af 0x19541d54a4787ba 0x127c29488148cab 0x11b623685609493) (w 0xed41e1c3c3056d 0x292e51789f6876b 0x29362bb85410af9 0x185a527c2c10c2d))) (q (q (w 0x3c4104a51801e 0xe341aa80c505be 0xcdc19c82c10e6e 0x16dc0dc42df8636) (w 0x82408881d08373 0x11b6106846c871b 0x24ec14084450d2d 0xa063ab82af0716)) (q (w 0xe2e16c82e10989 0x2182529c2c508e5 0xce252ac3a5073a 0x752527c337149e) (w 0x154415b41e383c6 0x29660e2869694af 0x4a252dc5010871 0x16dc0dc85e7029a)))))) (q (q (q (q (q (w 0x108c3b4844904fa 0x53621186b90d2e 0x8d20dcc127116d 0x179e12a82590346) (w 0x11e608e84790875 0x22fa34bc0910d99 0x13bc3db4a5d894a 0x297e34b86e08f6f)) (q (w 0x17ba530c2770545 0x24b2531c2030412 0x8fc4fd492d8242 0x8f40aa49fb8a52) (w 0x27c4f04a65847e 0x1d9e1bf876693c3 0x1a2533c1211311 0x38c072822b033a))) (q (q (w 0x55202cc05901be 0xcf2034c19f034e 0x213c0db81cd0406 0x1e3419c825f0846) (w 0x16c06b815481cb 0x38611580e301c2 0x1eca071c10b13c1 0xfdc04a41a780ae)) (q (w 0x4b40318038812b 0xcf607a884280c7 0x28e04c80a3000d 0x293a1fbc64b06a1) (w 0x97c11347b38026 0x28bc16c82b0844f 0x23c206869f1406 0x1bb216cc3d7017e)))) (q (q (q (w 0x117c4284107820e 0x1ee40a44851872e 0x260a109c1210426 0x68c11947b9808a) (w 0x1d9e02b87669307 0x19a43c6842311ad 0x15fc25d824891af 0x82c2b081fd1476)) (q (w 0x1a1412444bb8a86 0x1a160d688408493 0xada4f0c495098d 0x5e40944a6987de) (w 0x3dc0f680ca82f3 0x4c21586168197 0x10ae19c81cf0582 0x22f230bc19b0441))) (q (q (w 0xe040664a6b8b2e 0x5b401140cd8216 0x8e1378123087a 0x198439b82d906a1) (w 0x84216cc31b0c96 0x157c0fa817d02ba 0xe8427b879b0ac6 0xe0c4d4415d8a86)) (q (w 0x1384210884c8423 0x1d5c359815c94db 0xe8419b86370fc6 0x29be08e80ea82bb) (w 0x11523b0c7611015 0x12ac47744a38946 0x23be097852913f6 0x27ee0cf812d028d))))) (q (q (q (q (w 0x22622fac25d0be9 0x8a44514899891a 0x3ac0aa48a38242 0x60410c89b1115a) (w 0x22a2075c1450292 0x114210cc0a901da 0x6740a344518956 0x11e02680469363)) (q (w 0x284e35487571425 0xaa2538c84f0851 0xacc4c04a7384ea 0x1f540a380370526) (w 0x16a4112811f033e 0x27c084891903b6 0x259a071c05701c6 0x5140ed8181143e))) (q (q (w 0x13fc1c18057138e 0x42628a87330a4a 0x1f5415982e914e5 0x14f42de80e29233) (w 0x13ec27f85230a4a 0xccc39980570706 0x1a52071c515069a 0x48407546958c26)) (q (w 0xd404f882a81d7 0x47c3ea89190526 0xe0c4d380eb0212 0xd3419980e300ae) (w 0x1b9c40986f281c7 0x14f2084c6f50de2 0x149429d47d58b36 0x43c33389469027)))) (q (q (q (w 0x22404781db029a 0x1a0a6c31b010a 0x213c024805100e6 0x295412d825f054a) (w 0x9e40a6885d0fba 0x150c246827704fa 0x1bcc41881090846 0x1bc437a86ef0dee)) (q (w 0x167418d80e30d9a 0x1ed427f88bd0b4e 0x29ac460880906fa 0x1244d140738a2a) (w 0xacc13a82a28213 0x115c0c289af121e 0x12409887f5051a 0x148c2c987e8829b))) (q (q (w 0x20ae07186cc8feb 0x215c42e82d90d65 0x1bbc18d86f31062 0x243e1eb85430742) (w 0x1d5c46f823109ed 0x196c05680ab040a 0x23d445486390cba 0x150c1d0831b01e6)) (q (w 0x8743db48df87ae 0x16940f2815d010a 0xf5c48788df0dce 0x57618d86f50dda) (w 0x7540dd811b02a9 0x5720f2c22503b2 0x28fa0aec82b00e6 0x1cc452188f51196))))))))) (q (q (q (q (q (q (q (q (w 0x181437886450cba 0x5240a3810f025e 0x22404781e5033a 0x45a112c31b010a) (w 0x159c12f8429041a 0x1f7421988f51196 0x1384336865d0d66 0x217431e878d0fc6)) (q (w 0x1b1c02a8225066e 0x20c437380f310ca 0xe842ca85990de6 0x1bd437785c90dee) (w 0x57437685150636 0x18ea08bc0731056 0x5761ea82f904f2 0x16dc3788a0b1479))) (q (q (w 0x24e4012814d0de6 0x7943db800702e2 0xccc11481df0f8e 0x19ec28a80850af6) (w 0xf5c0b8c2d90d82 0x896044808f0dda 0x10ce29289390299 0xa8c2f482770895)) (q (w 0xb7412d82f713ee 0x19e432d8339081a 0x1914324873f0f1a 0x11c451d854a85bb) (w 0x1f7c3ee86370226 0x27e42fb825f0672 0xf5c1cf82dd1366 0x108c079831b0a9a)))) (q (q (q (w 0x10cc37889030227 0x1f1c00380250092 0xccc377822903be 0x15ec2ae85150636) (w 0x89437680f307ae 0x2142112c7f50dee 0x15c43e5810f010a 0x13e450d87b70846)) (q (w 0x24c429b821f0e46 0x145439087650dfa 0x224047817085bb 0x8b4350417187ae) (w 0x1ef41cb825301da 0x13e43488573035a 0x1b9c10f859f0a6e 0x94a0b8c1710a2a))) (q (q (w 0x286c0d6811b0466 0x1dcc10f85370d22 0x89416e81710e0e 0x20ac08b855d0fea) (w 0x1ce28a831b00e6 0x45e21d8267131d 0x202427d8a1b087e 0x5c609085150f6a)) (q (w 0x1424112c29b0b79 0x145429d8121125a 0x89453342538fd2 0x94a112c515084a) (w 0x48428a81db09fe 0x159c25c844884a7 0x21a40a28201024e 0x1bc417f86c700aa))))) (q (q (q (q (w 0x19743598225081e 0x1f8c29d86f30d72 0x148c22d86370f1a 0x1bdc2e48a6d066e) (w 0xc6c37a88df0742 0x94c37680f3010a 0x1b3428a812102e2 0x124028880c85bb)) (q (w 0x94c36784338426 0x10ce21986fc8897 0x84c0ef87c713e9 0x116e1d08705043a) (w 0xf5c32e80f111e9 0x15437b878d0d8e 0x1b9c10989d5066e 0x116c042831b0dea))) (q (q (w 0x14540b882530866 0x1cc07182dd0896 0x84e2ce88bc81c7 0x14400380a30ca5) (w 0x38c129c0eb0092 0x8ec2c6407380e6 0x1f9216ec3cf01c7 0x1cc37044338a1e)) (q (w 0x165c29a407383d2 0xf1439d444b8a46 0x1b82238c59d08b7 0xe04450407380e6) (w 0x11dc133843c8ae3 0x11de2918936887b 0x128a2dec0850edd 0x10d2251c15510b2)))) (q (q (q (w 0x19a431283390392 0x1444fa41c98f1a 0x74c1188248886b 0x216c0e8838d022a) (w 0x1a6430586bb0c82 0x1d7406842498672 0x1cdc1c583de8c0b 0x1ac439f868f06aa)) (q (w 0x131a1aac31b0d52 0x28bc0c982b1092e 0x1a3c08a811103a6 0x1ad4358860310b6) (w 0x24ac4fe43df815a 0x24a2066c381019a 0x33404b8007008a 0x1161c080f7009e))) (q (q (w 0xd42066c19313c1 0x74c1ed87c504f6 0x9ee0e681b5019a 0x1bca1edc5430ded) (w 0x1a5c03944978b46 0x1b7c1ef83548c77 0xe341ce825f04f6 0x18ec42e85650672)) (q (w 0x216c39f879d0d1e 0x1ad435486af0d62 0x1184105831b1016 0x11424b83db00e6) (w 0x9ea1aac5970806 0x180c1c6839d022a 0x1a3c31d85c30aca 0x1aa4358885b0e7e)))))) (q (q (q (q (q (w 0xc6c2a1880b0d6a 0x9ee23080730416 0xd540f986f30dee 0xa4a1aac5a30b2e) (w 0xba615282a905d2 0xce43ef8a590c6d 0xf7413c893c87b7 0x125e51782b087bf)) (q (w 0xd5637783550de9 0xb7a2b2c035000d 0x180439f85db0fc6 0x13c00342df8bf2) (w 0xe04300c0b30162 0x244a1c0c0fd03e6 0x96c22f83391096 0x312301c43f0876))) (q (q (w 0x4c00686990bae 0x290c4108960818b 0x12341ef82b1018a 0x43c30184250de2) (w 0x7340e884e9036e 0x174c16f83a5073a 0xe04062c6cd14be 0x70c18d85430de6)) (q (w 0x1cc1058511084e 0x1d9a1c0c6f70152 0xc6c06243df83e6 0x150c10584270386) (w 0x6340748350818b 0x225413b873f0316 0x74422a84590bf2 0x2304301810f026a)))) (q (q (q (w 0x144418d8525084a 0xf742fb40e98416 0x182c35a8a350976 0x17e43eb885b0eae) (w 0x213c0098698831b 0x111c52a86750977 0x2952301c34f07ba 0x28d413c86bb0976)) (q (w 0x74427486030e8e 0x1bc4246818d039a 0xe941ce80fd01d2 0x1b342e980ab015a) (w 0xf7c37980c50d2e 0x82c288831b0a86 0x3161c086f700e6 0x1bd42d1859706aa))) (q (q (w 0x13bc27d843e81d3 0xd56091826f031b 0x1cc10588850b85 0xe0607486ed0742) (w 0x69e0f98383034d 0x1bb21cec0f510c9 0x285c36640e981d2 0xe040748073074b)) (q (w 0x259c04e856481d3 0x15c1c1887b00f2 0x1e3439f8a228703 0xec06485d70baa) (w 0xc6c2a6839f0226 0x2441eb87db015a 0x44e48180f300e6 0x4ca074c0e90de9))))) (q (q (q (q (w 0x4ce0a481450302 0x1f121efc425103d 0x169c37344bb8926 0x11ba301c6ed01d2) (w 0x3b443c446f8d02 0x18ee3b788a9010a 0x4ca074c0e90dcd 0xf7e288812307be)) (q (w 0x150c4e984b910b9 0x8da329c3a10636 0x21e404e80970eb6 0x25e07f838300ae) (w 0x217a33cc1ef0db6 0x259c04282770b82 0x1cac230838310f2 0x2c4003804d07be))) (q (q (w 0xccc1eb80ff0166 0x2a41d081ef0636 0x2a41d0831b0c76 0x169433c86cd009b) (w 0x170630180e90b32 0x7bc31dc0ff0421 0x197432984068d03 0xcdc31b878d0eae)) (q (w 0x3a2329c3a10636 0x17062e086cd0d02 0x2c402383df000d 0x7bc19983810166) (w 0x170436e80e90b4a 0x7bc2e086dd0c76 0xf5c329404781d2 0x3c417f840e8163)))) (q (q (q (w 0x1bcc05886f68167 0x11c37a80f18122 0x1cc07485990b4a 0x1e3c20340478c06) (w 0xc4420f40e9866e 0x101c24584da8703 0x150c1eb89d30abe 0x136e0f9857087bf)) (q (w 0x107420f83e50785 0x100c3b68313123a 0xe5c1be87be8787 0x1cc1e186e70ba6) (w 0x22d21e1c0fd008e 0xf0c37a441d935a 0x1b34023887e8787 0xfc61f8873a8ae3))) (q (q (w 0x174c1cb86f706fa 0x2f402386f304f6 0x112c062427b80e6 0x9ec377851106fa) (w 0x1bd42b883c30dce 0x9ee3d186cc818b 0x144429b43c3808e 0x170628889308ae3)) (q (w 0xf0c301ca170dd9 0x31637380c500e6 0x24418d83d70225 0x1bd2089c0f300e6) (w 0x1db429e40c5818a 0xf0e062804703de 0x18ee37889eb0ded 0x179a03ac3a100e9))))))) (q (q (q (q (q (q (w 0x1b7c228822101f6 0x13cc499848b00ea 0x7bc3d186d91262 0x1d624680748443) (w 0x1374429829d0ffd 0x3140f7868488a3 0x12c42c645e7808e 0x68c0cd82350b12)) (q (w 0x148c29b84f11082 0x179c36d80750dbe 0xf0c11084430f46 0x1d606281ef008e) (w 0x11c110c8bd0dd9 0x137a11ac0c503de 0x51c092829d02d2 0x11240938141002e))) (q (q (w 0x1144245863b0846 0x70c0d683df0a7a 0x109c06281ef008e 0x197431b87570d72) (w 0xcdc3f186b30f1a 0x1d404882350742 0x3c200bc0730636 0x40c36340f18af6)) (q (w 0x197400b86f30166 0x8d41d083370f1a 0x1cc18d80750122 0x5e06281ef008e) (w 0x1b7a03ac7a30dad 0x13434041038f46 0x31433c86cd0af6 0x40a026c3c30bce)))) (q (q (q (w 0x1d428885370a46 0x3140f78047009a 0x6b41ef404d802e 0x197431b875701e2) (w 0xcdc3f186b30f1a 0x1d618d80910742 0x1d42e485110ddd 0x1cc00b804d046a)) (q (w 0x1bd406281ef008e 0x11e0f788bc802f 0xce2026c27d124d 0x1e340e78a4f0026) (w 0x39421440758fae 0x1cc18d87d711ae 0x3161ea80170aba 0x1e3419c85f5066d))) (q (q (w 0x3c612e822681cb 0x40e0d2819d02a9 0x9142f8854d146d 0x9220a0c31b0412) (w 0x67627484e507b6 0x3320d2c1b701e2 0x213c15885ed08c6 0x80c42d82990b76)) (q (w 0xce44a786410412 0x16dc51d40cd81e2 0xa644658a7081e3 0x19043c6885b0cba) (w 0xcdc12f8a4a836f 0x1332113c31b0672 0x18b452242358326 0xeae51c83ab0926))))) (q (q (q (q (w 0x18ac0e88301118d 0x160451d8245048e 0x9741d582af0a92 0x1a3c360838d0672) (w 0x192c077885b0f1a 0x1f6c32686450c92 0x157418d87370ede 0x91e0398091002e)) (q (w 0x694072868b0199 0x97c5178654819b 0x24418d8339066e 0x160c12184ca81cb) (w 0x1d5c34781cd02f6 0x18dc31e885b0e7e 0x124c15580e50c82 0x91c05580ad019a))) (q (q (w 0x1cc00b855d0122 0x64c0bf40e58636 0x17bc51d82e30256 0x178c1c6835113f2) (w 0x16bc2db885b1022 0x15f412f86c30d7a 0x39427281b5033a 0xc6c06682ab0926)) (q (w 0x1cc04880170aba 0x33612380ad0156 0xe342158a3b0c4d 0xce412f85b7066e) (w 0x1cfc140835081cb 0x28bc31180e50bf2 0xc6c19c833704be 0x152405680ab0122)))) (q (q (q (w 0xa64078858081cb 0x18dc42d8757071a 0x2ac04880e50c82 0x2232072c549015a) (w 0x64c24a87b100f6 0x17fa03dc5ef1476 0x1ec1c6811108ca 0x97c51785b70c6a)) (q (w 0x39427481b5033a 0x2b406682af055a 0x24418d82470156 0x8242e3407b80e6) (w 0xb0451c83ab0926 0x192c3c686c10672 0x1cdc3b782df0c8a 0x1022066c0910636))) (q (q (w 0x216c32e82991496 0x24411386410f1a 0x6443d840e581e6 0x10bc11a85ee81e3) (w 0x21b419c85b70406 0x1a3c1c68299039a 0x197432f885b0f1a 0x39417c840d0cca)) (q (w 0x2ac07980910636 0x118c4fc412b815a 0x1f7c3ee8645022a 0x5ee048831b0392) (w 0x5fe05680ab14a1 0x1cc20c8c4d50129 0x27dc026848f0f16 0x13618d839f0732)))))) (q (q (q (q (q (w 0x14a4255823f0b61 0x8ac03489a0833b 0x1a44cd41c98436 0x1a623a81c911d2) (w 0x124c17c87790af9 0x153409584e5034a 0xf5c3ed80ad0636 0x7420d2c09101e6)) (q (w 0x1f5c3c686990f66 0x86e127860b0393 0x11fc1338a5b0add 0x167437642358a2e) (w 0xf5c38e4247802e 0x297a140c017048e 0xaae03981c3110a 0xabe00b859b0de5))) (q (q (w 0x14c3ae809d00b1 0x1b1c0f980f70422 0x5c157833d0d9a 0x196c123876f072e) (w 0xaac14087370e7e 0x14e00b859f0dce 0x14c05481a70d99 0x28f40bc87ce80a7)) (q (w 0x6a417c85e9141e 0x19742d9840d1406 0x1e3439f86b90eae 0x8c40a040598c6e) (w 0x199410181ff013b 0x17740e480750eae 0x3c06485d70baa 0x69402c8339149e)))) (q (q (q (w 0x2b4157831b0a9a 0x24407987db0156 0x1cc123828100a6 0x14e00b85930dee) (w 0x14e0298647002d 0x5e6475822b11c5 0x9d20d3c05304f5 0x4f409f897513e6)) (q (w 0xc4c45c8019053e 0x1bc429288828423 0xdf41e7845a848f 0x26d409f86aa8503) (w 0x1e3419c825b0552 0x9dc14083510c8a 0xdf429a84fb0422 0x1bcc37682210626))) (q (q (w 0xd3419982470886 0x14c140c50f0636 0x190a157c0170556 0x15cc11388d90402) (w 0x216c3c6865b0d82 0x191439f864b0aa2 0xa1441182b70c9a 0x11ec377817904ee)) (q (w 0x143c29284d708ea 0xf5c48183970fb6 0x295c49141798636 0x1bbc0348227846a) (w 0x15740bc86f10226 0x9ec0798903072e 0xabc1eb801700a6 0x1bcc18d80730556))))) (q (q (q (q (w 0x44e1be895c80d3 0x9f444585d50185 0xdf422d42af815a 0x5c02983cf0dda) (w 0x192c360893a85bf 0x632066c737019a 0x8244a742e3932e 0x8bc11884e510e6)) (q (w 0x1d5c51e87cf00de 0xeae19c86370d72 0xd4427280750c89 0x96c17182770e8e) (w 0x33405580ad0756 0x1ec1be86ef0a6a 0x123416f86ed0442 0x1cc18d827b048e))) (q (q (w 0x14c00b850f0aba 0x24d203dc0690556 0x4d42ea88910e7e 0x96c0bf843f0192) (w 0x24c43778339084a 0x143c37881a500b2 0x2b42a68053002e 0x3cc481839f0fb6)) (q (w 0xaac1eb8069034e 0x16603d831b00e6 0x175403a87571449 0x6940bf80c90bae) (w 0x2b41cf80590756 0x3cc3ed89030156 0xc6c03d83d7034e 0x16603482ab00e6)))) (q (q (q (w 0x1bc437b8a490de5 0x1bb429189de80d3 0x64203ac50f0dee 0x1bdc03486f3093e) (w 0x71416140698de2 0x92c27481b50326 0x184c33681b71432 0x190431e80ab015a)) (q (w 0x270c1cb83370bfa 0xf3c1ea863f045a 0x153437b854f0e5a 0x3cc18d850f00d2) (w 0x1640d3809100ea 0x1ee039801700a6 0xe5c066c22b0ae5 0x3cc18d807b1206))) (q (q (w 0x1d428786f70a9e 0x14c02c81a70122 0x1bdc0ce8073002e 0x5c02980590de2) (w 0x240c1cb823480f7 0x29bc45f83cf012a 0x1bbc3f784250956 0x1cb437b86f100f6)) (q (w 0x24403a80f30636 0x1cc00b805300b2 0x19d43b4407b834e 0xabc2fe80c5069e) (w 0x27fc4e1848b072e 0x143c18d83cf0c7e 0x153c291807501e6 0x69c048807b0dee)))))))) (q (q (q (q (q (q (q (w 0x5c02c807300a6 0xbdc3c18336818b 0x29744e187fd072e 0x6462a784a50c7e) (w 0x64404a822b1149 0x3cc18d84a5018a 0x1bdc2a7852300ea 0x14c03981a70122)) (q (w 0x69602c80170a1e 0x31431f818b13fd 0x14c37b8523079e 0x132062c059002e) (w 0x13940bd825f145e 0x240c05580ad0256 0x1bcc2a680c50fb6 0x3cc18d8423034a))) (q (q (w 0x69c048807b00ea 0x1cc00b805300b2 0x18dc1a7832e809b 0xe5c21083370bfa) (w 0x122c0aa89c314de 0x18fc4ff823d047e 0x148c287831b079e 0x43c21e40c58a9e)) (q (w 0x11d40c887cd012a 0x12b4482412b8a9e 0x15cc04a822b13fe 0x4ac4818397046a) (w 0x153c02686ef018a 0x1ec22186f70a46 0x69c048807501e6 0x5c28780730636)))) (q (q (q (w 0x103200bc05900a6 0x952026c4c510c6 0x16607d88411306 0x316373807b8446) (w 0x115a095c9310de1 0x154030417b8942 0x7bc2cf80c4834b 0x7bc2cf807a818b)) (q (w 0x31606286e680f7 0x1b0420384bd0af9 0x69e39f864b0cb6 0x26220dbc4ab08a9) (w 0x101a0e2c26f0246 0xa140bd42218cba 0x88e21681d082f7 0x1934322885b0d32))) (q (q (w 0x55442c81b6847b 0xeec2b941b78a52 0xaae23e815484ab 0xabe04880f31205) (w 0x1cc2161c7af03fd 0xc6c07281cd10ea 0x29841a840e58122 0xb8e44b894685bf)) (q (w 0xe32197c30312ed 0x125425d434f90b6 0x19941a78a3a8757 0x6a4249840d0f62) (w 0xabc51785b713ee 0x2ac056831b0a9a 0x2721a7c0f30fb6 0x197450c824f045e))))) (q (q (q (q (w 0xce4320878d0c26 0x3cc18d834f04be 0xb344cf87cc813b 0x86a11ac23508fe) (w 0xc6c2d580ad0156 0x197c52989928437 0x1534481867d0352 0x9140a785f10282)) (q (w 0xf5c2ae831b0462 0x50606282030412 0x18dc064817f0671 0x53e3ed831b0baa) (w 0x152c0ff82090dc5 0x12ec0a0417f8eae 0x8c411782090486 0x17c451b4141818a))) (q (q (w 0x86c0e481970cba 0x5fc11782310282 0xe7c05680ab029e 0x3cc157854d0fb6) (w 0x5061eb80c50636 0x122c24687ef0de1 0x15cc0ce822a829f 0x64c531417f872e)) (q (w 0x7fe2478a208393 0x1b8a10dc0f50f11 0xe4c19842438586 0x143c45240818102) (w 0xb0e288895c848b 0x271a198c51f12b1 0x79c50a434f83e6 0xd9e07e83668727)))) (q (q (q (w 0x1a221ddc51113bd 0x79c45143c388ba 0x5c6109817083cf 0x1532011c0510045) (w 0x117417143218642 0x8462d0821085c7 0x1f1a18ec31d0cad 0x12121edc51b0452)) (q (w 0xd14167829b13f6 0x840b481bb02aa 0x15dc2858349086e 0x146c1e581d90a0a) (w 0x8611480a703aa 0x5c209dc3310275 0xc6c4fc416983d2 0x143c2ce811282e3))) (q (q (w 0xd262cd81ea8663 0x143c18d817f055d 0x5fe2c9854f018a 0x197450c84c3081d) (w 0xcdc320878d0c26 0x12ac11689c3072e 0x5fc1e78a0d0c7e 0x164c00b80f300d2)) (q (w 0x1bdc36686ed0a9e 0x143c18d81f30dc2 0x1a62928443018a 0x1a40bfc4330ded) (w 0x4fc16682de80d3 0x80426f856f047a 0x254122830d08f6 0x148c287831b0322)))))) (q (q (q (q (q (w 0x3cc00b85930a9e 0x64606281f30d9a 0x11f416fc22b0f51 0x12940c883cf117e) (w 0x153c291845d0de6 0x31437680170b26 0x22fc24082de8323 0x8d404a863f047e)) (q (w 0x153c2c981910dde 0x1b8437b86f10a46 0x5fc034850f0636 0x1674201807480d3) (w 0x1394220406980d2 0x216c3ab80c90afa 0x1034332865b0bba 0x6640cb84c3097e))) (q (q (w 0x2b40558141013a 0xf5c06280f30fb6 0x15d42a982aa80eb 0x295a04ec22b0ae6) (w 0x9220a0c5730fb2 0x3940b884e504be 0xabc1cf8321047a 0x3cc3ed80ad0636)) (q (w 0x89c37740e587ae 0x26640a0820101ca 0x5e4378809d033e 0xe5c03a86f30b36) (w 0xc6c1eb80f3055e 0x1d606280170a1e 0xf1422d832f0e95 0x13e422e86ef046a)))) (q (q (q (w 0x167429a82470502 0x5c03a86ed1102 0xc6c0f986cd0dc2 0x1bb204ec0c50a1e) (w 0x27410986e100ea 0xd5407b860480eb 0x1bc4379845d0dde 0x1ccc1c180570b36)) (q (w 0x1b3413d8017134e 0x1d404e80c50a1e 0x1fd437b406980d2 0x13e4483890280eb) (w 0x7a418d859b1272 0x396379809d87ae 0x1c02480eb0299 0x3ae11483db03be))) (q (q (w 0x2740f487f50666 0x117412986ee813b 0x39404e86f100e6 0x31407981e90386) (w 0x7a410980750dda 0x1ce22e807280eb 0x281404ec6ef0de6 0x1b341a4838303ce)) (q (w 0x1d428781e90386 0x7cc366406980d2 0x31612d895e80eb 0xa9c22b82ef0965) (w 0xa34098803900c6 0x18e1f6891a8073 0x1ec2072c2430495 0x297c0344141892a))))) (q (q (q (q (w 0x5c62cd895c829b 0x1a20bcc50f0efd 0x14ba0a6c14d110a 0x2143ea89390452) (w 0x1cc377417f83d2 0x3ac0ea86f10242 0xccc0bf86f30452 0x7a40e18069010a)) (q (w 0x17c2034c14d0fea 0xb62075c1970326 0xc0c4c5414d87ae 0x646111833882ff) (w 0x17ba0f3c7490185 0x79a0a0ca3b0282 0x5020f3c3230156 0x74a111c2030412))) (q (q (w 0x74e1c681d1022a 0x17dc3d3838906a1 0x72411142278c42 0xe2405683528447) (w 0x92a113c5f7044e 0x16743be42359476 0x26c19487d0847b 0x90e2cf8930847f)) (q (w 0x932123c2e1104d 0x72651d824b0392 0x20da124c18302a9 0x1a126c52500d2) (w 0x9ee1368253847e 0x4c417d8139054a 0xa0629285d906f2 0x15401c827b0551)))) (q (q (q (w 0x103442182f70d8e 0x24003427b8de6 0x2611185b7047e 0x24127896303a1) (w 0x216c064803b0072 0x9ec33286130bba 0x2a405683790502 0x79c37980690dd2)) (q (w 0x2637b83d701e6 0x7340fa81590281 0x8e40e784c1044e 0x280c206840905c2) (w 0x1e7c1a9874d06ae 0x1f5c39f87570cca 0x30c2eb85d50bba 0x1bdc37983d70012))) (q (q (w 0x3cc12685930b36 0x110c37086ed0dce 0x149411e40098a1e 0x1a400486e90073) (w 0x5060f782428013 0x28ea004c50f0012 0x48c3064159832e 0x5940aa41cf884a)) (q (w 0x92c0ac824e82cb 0x5640a58a6282b3 0x7262db81598392 0xaa2004c0090d99) (w 0x55c12741f5862a 0x24c20abc20903a2 0x149440b422783de 0x14641e580cc8473))))))) (q (q (q (q (q (q (w 0x14642c98238819b 0x8f613882b68473 0x23405680bf0391 0xe437641c9810e) (w 0xd4c18c89c48487 0x1cfc287824307ae 0x3e40d280e08497 0xcf420686c705ee)) (q (w 0x7241eb86110cc2 0x2fc37386ed0de6 0x143c0a080850496 0x181c1a140398072) (w 0x16dc0128379047e 0x1b9c37980f302b2 0x21401c86090486 0x5040048087011a))) (q (q (w 0xde40b840098a1e 0x1ba428783cb0012 0x95415b400980d2 0x2600486e08073) (w 0x36c15b40e18dee 0x12a41ff8a0c834b 0x38611c80e08393 0x72411582450071)) (q (w 0x164c2a7850f033a 0x2403480e10e2a 0xe617c85f68013 0x1aa004c0090d99) (w 0xbb415b405f80be 0x7b43dc406b858e 0x6760f9881281c3 0xedc0e4c3270681)))) (q (q (q (w 0xc643e841ed8a32 0x7bc2b8422b810a 0xdd418184168473 0xdd418584168487) (w 0x92e50483ac848b 0xd441a98029141d 0x956246893a849b 0x23604680870b75)) (q (w 0x16da13dc26b0545 0xc9c43342818c52 0x2b413e83568547 0x43608689548557) (w 0xabe056827d1115 0x113a163c9c10551 0x13f44eb42d98356 0xc7c0ee42df8a0e))) (q (q (w 0x142c39a82cf0aee 0x14cc41283430a06 0xf2c05380210452 0xdbc22540218a32) (w 0xb8627a835c83bb 0x1322177c0910185 0xecc39d43038d2a 0xdb4141835c8633)) (q (w 0x13bc170431f87ce 0xc861f5845a85c3 0x30a151c3b90545 0x1ba2005c0c70016) (w 0x1a6a063c6eb00d2 0xfe4351432385fa 0x11240158446865f 0xcf61cd88fc8057))))) (q (q (q (q (w 0xa621a4c4e10cb1 0x4543eb8669110e 0x11e2d380468533 0x224422a844b1129) (w 0xfc21aac5250a22 0x24410585c3072e 0x150c3b084c6875b 0xece230845d091a)) (q (w 0x93a1dbc3b10835 0x5e21edc19901de 0x62425943df86e2 0x18f21f6c45908a6) (w 0xd2619b885d0692 0x25aa1f8c3790681 0xf844b543f987ce 0xb2e165881a87ff))) (q (q (w 0x10862118a411221 0x279420f83e3137d 0xf8e1be85970836 0x240202fc04300bd) (w 0xe84397441f850a 0x10b629285d88857 0x162207c3a3081d 0x202a02cc8410c2e)) (q (w 0x216c35881cb09ca 0x11844a386710cda 0xa2e14580068867 0xb261a082c90551) (w 0x14b422982f506b9 0xe061de8380887b 0xc2618485a3082d 0x1612220c5111311)))) (q (q (q (w 0xee41a2444786e6 0x11461e08650889f 0x23b222dc3710ef5 0xbb420f446387ae) (w 0xbb622983ed0566 0x114e4ca84c30f61 0x1f0223ac27112d1 0x158223ec3b31166)) (q (w 0x95c100822d1426 0x118423e818f04b2 0x144c0e4422d8a86 0xf0e1e188c48393) (w 0x1ba23ec18b02a9 0x187c2f983d30a92 0x167429a43d38c3a 0x2e605c883c8903))) (q (q (w 0x12164ae84f313b9 0x13c414182890b0d 0x165c1f481dd05c2 0x11f20eec52706da) (w 0x7e426f84dd02d6 0xa0e1eb876e82d7 0x11841f4c45d11a5 0xe8418d890288fb)) (q (w 0x148c45589328927 0x20604081fa892b 0x240a0fdc59913d9 0xaa252c74509c6) (w 0x1ae43ab802b87a6 0x4de09b845487a7 0xd72175c2eb1185 0x12a6293836b064a)))))) (q (q (q (q (q (w 0x1162255c7310f89 0x14b414484250312 0x9ea0c4c4af0966 0x131213dc049050e) (w 0x1e400344ad8f86 0xe52257c97112b6 0xfc200fc341003e 0x62c40a43958a26)) (q (w 0x62e2a7858b1386 0xdac4a684af136d 0x7cc36e43f1864a 0x116414a8440895f) (w 0x14942128139027a 0x28ec16285f688b3 0x15fc2b0856307ba 0x1d5c35a893b0f36))) (q (q (w 0x12c62a185f910b6 0x92211bc0b5046d 0x17a124c1f902c2 0x3c130405f861e) (w 0xebc15683a884c3 0x1b4403486d2855b 0x147411e8438861f 0x99418682a8847b)) (q (w 0x14042ab81b6861b 0xea628e8948836f 0x5c20a0c50f0281 0x149c22341718a1e) (w 0x10e62ca8484875f 0x912070c0ff01c1 0xdd429540ff877a 0x111e0f787ea848b)))) (q (q (q (w 0x26721ffc32b07fd 0xa3c21e448586f2 0x5ae124816a851f 0x107a124c42506a9) (w 0xaf44f342b38566 0xbb629282ec86ab 0xdfe02b837f054d 0x1bd220fc2670551)) (q (w 0x834172443d80d2 0x12ce3fc883a85cb 0x158a25dc52712dd 0xd4a25fc545070e) (w 0x1ddc35e80bf1022 0x13061eb848d00de 0x10fa261c54310ad 0x17402f426f84de))) (q (q (w 0x17e04d898480bb 0x1bdc37383c30ddd 0x167419044c98dea 0xf8415b432186de) (w 0xede1f283b68997 0xbd424481510969 0x121409f883b116a 0xc4c1bb895d143a)) (q (w 0x1df427e8513048a 0x2d605a80d0890b 0x2402266c3c111a9 0x254a26ac29f059a) (w 0x3644c844d78782 0xc9c1d8894481b3 0x13a6292868289c3 0x12562ca849f0929))))) (q (q (q (q (w 0x422281c0e70dc1 0x79407380a30236 0x245c29185a88213 0xfac05c41e58bb2) (w 0x141614382a68173 0x76c100810f1005 0x103a0edc46103b2 0xf541e882b10352)) (q (w 0x215c13141a9945a 0x103e2a2824c84c7 0x23fa285c5eb0cc5 0x28442b24517851a) (w 0x22d2027c0d1009e 0x3f444d40d1827e 0xb4c06889a48a33 0x14413440d1859a))) (q (q (w 0x21e410c80ce84d3 0x7409240cf83e6 0xbec0a3814502be 0xd6200ec87b12ce) (w 0xafc2af421988da 0x37a15fc3a3080e 0x11e425140d581aa 0x37e21284f10ab2)) (q (w 0xada10fc21f0dc1 0x142a166c3ff07f2 0x12e411040118022 0xe8419b885d0f1a) (w 0xcde44c806e8443 0x1d7a126ca470499 0x61c0b24359814a 0x5ac14e8801088e)))) (q (q (q (w 0x14f412b825903f2 0x1bcc2d281ef035a 0x247c01889a482cb 0x5920b5c313071e) (w 0xf5c249416581f6 0x5f40148818830f 0x24c10a820f040e 0x118c4dd88a90116)) (q (w 0xf5c0c385ad0a86 0x1a014c3a10636 0xf9406c417d8f56 0xfcc06d87c881b3) (w 0xef43dd40db8aaa 0x7e605b8364835b 0x47c06580e113f9 0xb4c24440cb83c6))) (q (q (w 0x66144801881c3 0x6b20f1c3e112a1 0x28c43e241ad86ea 0x56e0ad81d0840f) (w 0x1a10ac14d0ea5 0x4145194257802a 0x1ad430983db0d8e 0x150c12489130272)) (q (w 0x1d416186f70b52 0x11e40b686f302a2 0x47421d816308be 0x29bc37a820b0a22) (w 0x1b9c0f486e1084a 0x1ba20b1c89f03de 0x112c3768a17101e 0x47453786f502c6)))))))))) (q (q (q (w 0x1b8403a84250a22 0x227c0f786e703d2 0x10ec138848682c7 0x5b621285110882) (w 0x92621b89db090d 0x4f4124826b1089 0x1bd450b86e902da 0x144422581790dda)) (q (w 0x7a43708075084a 0x58c44f81ef0dce 0x20fc25886ea827b 0x216c1c886b507e2) (w 0x2140e081d10752 0x14441d88327068a 0x54c245810f0de6 0x10942928455112a))) (q (q (w 0xb0c2d481351122 0x1b9c0f486e10416 0x1bd42a1889f03de 0x7420a9c13d0dee) (w 0x117c04289130f02 0x54c15b823d08ea 0x1bd42d4820b0a86 0x1b9c0f486e10586)) (w 0x43c09e86f703de 0x4d422a889105e6 0x54e2128525113e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,841827035181132523794230984708),(4,1139537711398584407),(5,1261025489527685125),(8,3320792278522472734741),(11,57180443811905),(12,1040450275608494213),(14,4685801184391266508775695083176033),(15,41543324325933788479261859339272626310),(16,9482765996549132165301),(17,1135039062861840517),(20,38388006895679902000259104),(21,4259929638372566421661998378183848577152434252),(23,1108012517093875847),(28,14942371659794984083532),(34,15101001881),(35,1843393),(37,118761014304901),(38,279807698323500492044639010848),(39,7969889757334181453960),(41,141294224203861),(44,17181450424),(46,112710680453255),(47,1098999269854716051),(48,936844940499099784),(49,9445881507353825239200),(51,8191210149973356363921),(52,16979255381),(53,131406270963909),(55,14093884496544566927454),(57,4169428086951154196532),(58,1515544),(59,12544200348019135275027),(61,2072769),(64,74357940935338842264133787),(65,14429888659),(70,1842001386330562566),(74,17114587340),(75,12953518233),(78,8855464032726313246772),(81,12147925126),(88,38388006967742993730805780),(89,12987016787981905371153),(90,7969961814928219381896),(92,1040455223477985412),(98,12544781373947744239636),(99,16980295892),(101,869298094323474580),(102,1153060609606721710),(103,4381379328776055414966900948131922),(104,77380144799411221875499193),(106,990879888885047436),(108,137454054760658),(109,9408830389920846110852),(111,9261373543017183224027),(112,1135037413527888044),(113,140204511576257),(114,314465182133603519358027694100),(115,140199880671404),(116,29319919527918515348176916),(117,1842034374364053553),(120,314470018906806646047871598609),(127,1153045214564884685),(129,12483698833),(131,12953329760),(132,9408938482906892247214),(134,1013431976714764433),(137,140753864810721),(139,623995533130296754882104238244),(149,140753864425574),(153,1035929080371937414),(155,9076870067985174700209),(157,140754468642997),(158,1148549861878833368),(160,16980435137),(166,129661980063560699528552469),(167,1031394141240418401),(169,76171182113334441092489381),(171,96725429056282854917668884),(172,122113314269304000203890720),(173,11363685274753373151252),(174,34155954870289456265691158),(177,127008962707629),(178,1581168),(180,15369773237),(181,5192893615155299848918823073276064),(182,76171182113334440890826916),(184,139104396042456),(185,13577312602188096593959),(187,13208337187768912715823),(188,17114833112),(189,132506654990502),(190,123709487726724),(191,1013430876934627488),(195,38388006895679902000087060),(196,9372026984762030350542),(197,77380661434359821083853020),(198,135805055565988),(200,6896781868043797128429360793427988),(206,134155922505881),(208,1153061707239137464),(210,9224371956932157210771),(211,849265254846058151530990387292),(212,123323420671532149682921504),(214,123709353992340),(219,140204578758828),(220,13208620918393929523301),(226,134155922612357),(227,127008761372807),(228,990912329042010308),(231,127008962683013),(233,762601591975086493424551100422),(234,846777897163456660),(237,40545186282995102912003890045313130588),(238,140203840512215),(239,103366442524805),(241,9445818456959310586071),(242,9298240000219781005496),(243,3468379716618840866835),(245,17181352089),(246,1139531116745236676),(250,1013428676568686728),(251,2324523968508660645906),(252,123709488226451),(253,140202162528440),(254,14020088513050473570349),(255,34156250045217882449068076),(259,7707625167041774001019491640000556),(264,5132053817309163456364207484223673),(265,16980385976),(266,1062255317087559517351099146265),(268,520014597561169297225952848242525243818049),(269,29319919473864323226796049),(271,139101174472756),(272,2535603291982294453978966109339668),(273,1000293939306747561356342763552),(274,9482761488001769611445),(275,140753864810689),(277,1139529467275403285),(278,5192774759006483017719016221106277),(281,12953575596),(282,122113314269277611589206048),(283,7969961819877632319624),(284,140753999012033),(286,8707894651365021622478),(287,139102718173331),(289,9445746397716005167311),(290,1099002018432434381),(291,4095636590559383044100),(293,4575211414528975290444),(294,63477573697288734476350502959997141068),(297,1139529467275821188),(298,14093884491596093415511),(299,81923415285894),(304,1459212463857246217),(305,7708117872316525064986577489928196),(308,118761216123013),(311,1099004218327728261),(313,1031445275444158597),(317,1031441426616541319),(319,1878069770868924493),(320,1002816058584030047456911753222),(321,38386973855493776128262164),(325,9076770979996205465732),(327,8523413694331284504783),(332,126034501659974902866935813),(337,17114554581),(341,12618036868861837647879),(342,1567320846489067604),(343,124825649627337670323806215),(344,224306412503116),(345,8523422701530337902799),(349,1459212464192790532),(351,114860939934234693262360653),(353,140752992379096),(355,1013429777422909576),(356,73752444949314405293129864),(357,76171329727819428086292676),(358,74357239914028594649202823),(362,125359158239381),(364,869299194305118353),(366,140204511338591),(367,15503876231),(368,1103503968993730758),(369,34156213174254881670037540),(370,11806479192864682352657),(372,8486475169086804394118),(373,122609976615116),(374,628946084029572764427401986246),(375,10330559516384881221654),(381,127006949040225),(385,11843318662559812943920),(388,8892344075504718643407),(390,1085486271747956872),(391,1139528367697231896),(396,9445872500154973249752),(398,6896328780477671077391603794493444),(399,1108009217821393103),(400,16980386007),(401,111225344864159682825822285),(407,140202699579596),(408,16980435169),(411,945894393560867997995703713862),(414,1711436585126076507),(417,990910679573102740),(420,2535568626940742411793932958859284),(421,9261364524272049627284),(423,11812503705),(426,4575211414528975315022),(428,1098997070630109317),(431,999917878961578119),(435,123709488275664),(447,123709018390681),(448,77380144799408472895103136),(453,13577312604388730724423),(454,11363649248705133256724),(455,77379554463061318557016224),(457,99516943638661),(458,120960574963908),(462,34156139369260889183625233),(466,5608373201693143736373),(469,38387564236874176417710124),(470,5192928275964910082230115514097689),(471,14429888665),(473,38388006967746293205008432),(474,15101305038),(475,9445746396066469290144),(477,140753999012065),(481,38388006967746293205090369),(483,1139529467276443853),(486,118760410251345),(489,562167573940008090638130521646518516695116),(493,11806425149670160539665),(495,17114833111),(497,140202833838240),(500,13134590746619634556996),(502,76775866424604137023455430),(504,122060556394709),(507,1932095923027591238),(509,1108004270019068111),(510,1004420928631717972),(519,6936893606636925142385767823818828),(526,5192893614550836907584111668412592),(527,1031443075883966600),(528,886461786031288140784654999584),(532,1783478785128718412),(533,9372080965826292457557),(534,15503892664),(536,279807698323500494243930701892),(537,37783101291044111051563044),(538,1196169),(540,140203907670232),(542,8322211925),(544,127008962543780),(549,140204108947672),(551,9002997515050207035540),(552,1013431976244936864),(553,2576145827361974932342054689685536),(555,130857387475110),(556,127008962453641),(557,16980517079),(561,38388006895682650913603616),(565,1148538315999994054),(567,33853944789819433645621292),(568,139103322226904),(571,140204109078712),(574,13134644792563942072388),(576,1139545962031358168),(577,1711437685778513980),(578,5192925808246003581507837095362745),(586,1148550411634327649),(587,27204041026120535947534340),(588,14093884496543895789647),(590,1878034033519509524),(593,9076883578784056819884),(594,309517654397566402960363356180),(596,122060220833990),(597,56826586148181901351099326660969087020),(598,13245271212161739063376),(599,138550881255448),(600,765085332285319236583472726060),(601,77380550699847784177729733),(605,1761461),(607,1711436584253612092),(608,21103969166862767283573406774688161813),(609,14020097521898996146268),(612,76776087731468377948741702),(613,1013432526134952140),(614,1153054010859307221),(618,8412710711890688999622),(619,123709555384453),(621,16175079577),(624,125909182669013),(627,13208364209916567248966),(628,134155922243737),(630,1927607717301207090),(635,1720444885033271358),(641,140199410892852),(642,972891882613964935),(644,1022418282630906004),(645,3320792278522472734724),(651,1040450275138216071),(652,1153045214162190541),(668,140753864679608),(670,17181638840),(671,17181638849),(685,12415565848),(700,11363577188362316300313),(706,135254427213977),(711,17181630677),(730,1004420927289540672),(731,222652312633348),(732,3318039),(733,224851335888900),(734,5497553122913793253398),(735,15385147558008749203476),(736,140752992379064),(737,4612100396326377136148),(738,11843318661460032880688),(741,3318025),(742,3481873),(743,1148544911861473446),(744,38388006895683750760792096),(745,4612100396326712680473),(748,16510525624),(749,3514649),(750,3547417),(751,130857387319462),(752,3252517),(754,3252519),(758,217707194990636),(760,224854020571180),(763,222657145061452),(765,1873533183275270176),(768,972878685320454295),(769,8264704341708907126809),(777,3547457),(778,3219805),(780,3252549),(786,1878068121400131634),(788,10330415389651463372805),(791,124809670992077),(793,1085493419378909320),(796,37783433305411993916112928),(805,3514711),(807,633901773896676373164203933900),(816,3514721),(820,3416421),(821,3449189),(822,3481957),(825,38388006967746293205008422),(827,3449191),(835,135254225911961),(838,38388006967746293204910118),(839,3481969),(840,633901773785977887723682726069),(841,1661881595122647120),(843,83568588398613),(844,15384967400829514850324),(846,16980336855),(847,12987079838376621940768),(850,1139531666433941652),(851,7969930302377627287687),(854,9003002018649834406069),(859,14130714927699797540944),(860,3383655),(881,19647332235247982129446932),(882,1139529467276443669),(904,1080983215097413656),(911,135256306548889),(914,141295566454848),(921,16510779545),(923,1540282755446382614),(924,118207634522244),(926,1148536666665402575),(927,3383639),(928,3416445),(929,37782916796576829731733536),(930,37783433354953239219109920),(931,314473646385412919117069566022),(933,123710025089228),(935,117107988676740),(936,17181638809),(937,12544348973408069525524),(938,1148536666665402521),(939,3383679),(940,3137917),(942,10268893316),(945,309521886228302930912586989648),(949,14563311640),(951,3468402264857574031380),(952,37783433354935644281241632),(953,141295700901952),(954,1589822351347335190),(955,38387896273767753061204000),(957,139104395919575),(958,140753998979285),(960,3121461),(962,17181638837),(963,1855536379099480096),(966,3416405),(968,12415664152),(969,29319919527919614859722784),(970,1589840494832894014),(971,1153054011731607725),(972,1040450275608510614),(973,1720444885033402462),(974,3449173),(975,115465033918161135642271766),(976,1004421478052577416),(977,2097305),(978,1544788004811014176),(981,15101255815),(982,1531271707766587412),(983,3137857),(984,38387453479834795660148768),(991,9445818456959310561440),(994,3320765255823988736044),(995,1098981675520925843),(996,118210855846020),(1001,14832804046),(1003,3416373),(1008,118761551667347),(1009,3514709),(1011,9297843613625530097688),(1012,17181884597),(1014,1157541660923166784),(1016,1531270607113969684),(1017,140204108947640),(1019,1144045712428294318),(1021,9002970478057333629106),(1026,118761551667348),(1027,53174312725013603604717112378763255868),(1028,16175079608),(1029,14020088513050473963580),(1033,134155922505912),(1038,130304477339784),(1040,3689754181594427990020),(1044,1724931989905834064),(1046,38388006895679902000398401),(1047,2007092),(1048,131956697178221),(1049,17181884629),(1050,1777748),(1052,15385147574503235821645),(1053,77380550699847784177729740),(1055,14020088513050473668653),(1059,1515572),(1060,17181884468),(1062,4949474988139360190908788021829652),(1063,218254266122244),(1066,15369281588),(1067,14020088513050473963612),(1069,3547445),(1070,37783433354950489835978772),(1071,15200680126069894455316),(1072,217709342736460),(1077,9002839869819446468756),(1078,11363577184513824161817),(1079,16980558017),(1080,16510525593),(1081,261234070108037126),(1083,972878685320454292),(1085,1253524),(1086,314474553079800153585719427120),(1088,1777760),(1092,114856808327471982779474047),(1095,13245334269153927553118),(1096,127008962560166),(1097,9076770979995400183955),(1098,1144046262788087982),(1102,135255299915960),(1103,127008962707640),(1104,132506252411064),(1107,8855473099851636269140),(1108,29319919527919614859411478),(1110,1022420481855627428),(1111,1153054011731746992),(1112,127008761372838),(1114,1153054011597529264),(1115,13208364209916567396390),(1116,1085491219751551112),(1117,1099010815599329485),(1118,17181712568),(1122,13208440776058035019846),(1124,936845490254913669),(1125,12987016787981436035104),(1126,14020097521898996146236),(1127,127008492937429),(1128,1135029716073300092),(1129,13134568226422474448964),(1133,11806488233050628382752),(1134,127008023158934),(1136,2535581006341135292622127065735221),(1138,1040450275608494216),(1139,16175022289),(1143,140203236507823),(1144,1148550411634589793),(1145,1824027674583752780),(1146,12987070831177568526368),(1147,138544975421525),(1148,119861197504711),(1149,1085486270740832391),(1152,8412688191693260423366),(1156,1013422626436186257),(1157,959367887847833774),(1158,9003002018649834193077),(1161,14020088513050138124341),(1162,132505648242872),(1163,17181614264),(1167,1035950524204638342),(1168,76473782561672966145056988),(1169,9445872513900143747292),(1170,15680241429891131244592),(1175,309519165960682801665646264337),(1177,130857387704417),(1181,1720444884026613847),(1183,314473646385435442613838397520),(1184,15369691320),(1185,9003042553245705347282),(1186,1031448024491663570),(1187,13134590746619634556964),(1189,9003002018649834406021),(1190,990910679573217413),(1193,120960776315013),(1195,1031443076219551892),(1197,122060220833942),(1198,140753864810712),(1202,74770079342629),(1203,8412688191692588884104),(1206,14430150791),(1209,134156593668311),(1212,139102651064525),(1213,12987016787982039588881),(1214,1139546509908025497),(1215,1085486271345229960),(1219,1031443076219043987),(1222,1153045214430691536),(1223,1135039063399170237),(1225,15680241429891399680048),(1226,38387453493361538668937248),(1234,1085491219751534728),(1236,972878685320454294),(1237,96718677692073663508422681),(1240,828758549844861064),(1242,8818579613909079687364),(1243,120960709206164),(1244,38388006945224996063715360),(1245,38388006954232195318456352),(1246,1842018980395655174),(1248,15101280465),(1252,17181376665),(1253,16376324280),(1254,4949474988139360298996830359486549),(1255,115457101809203891151839319),(1256,14093884496544365551703),(1257,14093884498193632993367),(1258,17114341557),(1260,17114505409),(1265,118752692199493),(1268,9445818456959310536864),(1270,17181630648),(1271,17181630657),(1272,4612122914324849532948),(1275,1837521980522930254),(1280,1842007985816510510),(1281,1585320401457225760),(1282,134154915610726),(1283,1157541660789178452),(1284,191870819483724),(1291,4612122914324849532953),(1292,11806353092076257017881),(1293,1112492474403037348),(1299,17114505400),(1300,12987079838376689066064),(1301,314474553079777614144354091056),(1306,14093884498193834369118),(1309,1819524072808636460),(1315,115465033918169381509677135),(1318,7748506940007999354957400151801950),(1327,98966247743509),(1330,17114325164),(1332,123710025187532),(1333,17114603704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716816,get4 s2716816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2437581c704a5 0x7a40f9842502a6 0x14320a9c1cf113e 0xc944db800700fa) (w 0x15ac00486eb038e 0x54c21d816d0ad2 0x10942888525039e 0x227c0f481f30586)) (q (w 0x1e841ae407d82c6 0x11641448189065a 0x71c44f8525000e 0x1bb449981c5084a) (w 0xb3c243859d018e 0x109428884410876 0x1f409e81630586 0x1f445880c682a7))) (q (q (w 0x109444f8153026a 0x12c405c86ea82db 0x74442d86b5107e 0x1bd42d4820b0a86) (w 0x4d422a848b02da 0x297c0a9810f0246 0x4f437b807d0dd2 0xb0c21285250de6)) (q (w 0x1b9c0f486e103e6 0x1baa03ec89f03de 0x17e4148875713a6 0x6cc0df81cb000e) (w 0x37c19388910a1a 0x8f40e7810f026a 0x133c25086e90876 0x82c4998a170916)))) (q (q (q (w 0x128c37b86f50dda 0x1f42ca859b0b46 0x1d437086e702c6 0x144429281e903de) (w 0x1f644f82c3084a 0x2e61bc8371018d 0x220403e40df80fa 0x1b8450b86e6826b)) (q (w 0x17043f4823900ea 0x4d406f86f50a4a 0x1d5c4e986f6827b 0x1d4c37386370b32) (w 0x1b3452f86eb142e 0x894370838306e2 0x1bd403e86e9027a 0x4d4499848b01be))) (q (q (w 0xc0c12740df884a 0x1f41bc80de826b 0x37e048875280fb 0x127209ec75713a5) (w 0x54e3b8860b09ca 0x244a0b1c4e51225 0xe4c3ae416d8f02 0xf3c3ba88f48313)) (q (w 0x11342ec85910dd2 0x21ac0db8a650a1a 0x3cc0de807f00f2 0x1bac0c486cd0176) (w 0x7a428a803506b6 0x166437382fb04ee 0xd5a01ac5250fd2 0x20403340798f4a))))) (q (q (q (q (w 0x23bc22681550362 0x299403c83cf0b22 0x51c0a2815f036e 0x9dc37483a1052e) (w 0x1bb436680f30dd6 0x7a428a81e50dce 0x14943f4859905f6 0xd637686f5006a)) (q (w 0xd40f4851509d1 0x177c3fd40358976 0x27441d0848b0dd2 0x1d04360888910ae) (w 0xf5c1ab86450c96 0xd437b85a90a86 0x9dc17d84bb0dd6 0x1bb437a807d0dde))) (q (q (w 0x1fa40f485150de6 0x4bc2e740358a4a 0x19e0f485150212 0x14c1d081a70e6d) (w 0x20d403cc3d70a86 0x19c37b84bb0dd6 0x1bd429287e9006a 0x297a01ac6f30dda)) (q (w 0xe8414180790f46 0x1bb437983790dd2 0x1e637b80350dea 0x1e603c83710dd5) (w 0x1b9c3b7854105b9 0x1b3452f8a1710ba 0xdc4375831b0706 0x89a03fc6e108c2)))) (q (q (q (w 0x1fc41a40818b32 0x20d203fc07d0dde 0xd403c807f0742 0xd637986ed0dea) (w 0x1e4c1e788ef0211 0x14540f4806704ee 0x285c18d80f30dc2 0x1ba437586cd0742)) (q (w 0x1bd41bc83710706 0x1baa033c6e70dda 0x65c1b585f10352 0x1dc446d86e90462) (w 0x184c0798a171356 0x244c35986610d6a 0x1e637385430dc2 0x1fa403c83830d99))) (q (q (w 0x149403386f70b52 0x1bcc37a84610dda 0x38a033c07d0dde 0x1bdc03cc08109e2) (w 0x217203fc3cf07ae 0xe842a189b9017e 0x1cfc17c840e8103 0x217c074885d0572)) (q (w 0x275403c8a5f012a 0xc6c03f80810dee 0xdc437486eb0742 0x19c1c186cd06f2) (w 0x110c37a8461006a 0x1bb4379807d0dde 0x19e4798158806b 0x220201ac0b90069)))))) (q (q (q (q (q (w 0xfb201ac0350806 0x274c375828f0512 0x122c26186a90eae 0x1bb449986e90742) (w 0x13cc27a85130dee 0x281437a85990b4e 0x110c0f781410a7e 0x1bcc03e86ef0a4a)) (q (w 0x15c00e4079806a 0x14543708a170d9a 0x1f41998443140a 0x1d450b86e0803b) (w 0xd437a801d03d2 0x7603c86ed0dce 0x232c34f80390819 0x1774308866502b2))) (q (q (w 0x2a41e780c30bb6 0x3cc283879906ba 0x1d452f86e105da 0x1ccc37b84bb0512) (w 0x143c0bc80c71026 0x1bcc03e8525003a 0x1e437686e7006a 0x154363401d8666)) (q (w 0xe617b82ff054e 0x1a944a588930515 0x1774332840b072e 0xe446783cf064a) (w 0xbac153407f8512 0x1b9403f80c10076 0xc944bc88cf0152 0x2437588dd0512)))) (q (q (q (w 0x21c436680f30de6 0x1e437386ed0a4a 0x1ba4289881303d2 0x1aa004c035003a) (w 0x115c15382a50546 0x17c00381310092 0xe43a1839712a6 0xb541e687428073)) (q (w 0xad404a801f072e 0x1184079844f0aaa 0xb2200fc20b0dde 0x7e00f82b704ca) (w 0xd043638397125d 0x3cc00f829500aa 0x7e10586ef08c2 0xbdc36381990269))) (q (q (w 0xadc134804b0916 0xca419380071266 0xa34142801f0a0e 0x16a4230820b0072) (w 0x3cc37080090dea 0x204c4ae86cd03d2 0x74374851310e2 0x1f437785250dda)) (q (w 0x1e437380350de6 0x1c19482748013 0xaa4038801b05a2 0x6e16f8055062a) (w 0x1841538895026d 0x41402a83150036 0x1ad430983db0d8e 0x150c230820b1226))))) (q (q (q (q (w 0x167437b86e10dea 0x257422581e900ea 0x149427a85071026 0xd4379807d0dde) (w 0x6e00480790dce 0xb441da805f04e9 0xc544648071000e 0x1ba404287ac803b)) (q (w 0x36415b862f1212 0x40c09b80d70a02 0xa1428b8105003a 0xa2437582a904b6) (w 0x14c402a8315054e 0xa9c1548895071e 0x41402a831500c2 0x184c3ce83db0d8e))) (q (q (w 0x15ec46686b50d5e 0x1bbc00d80350a4a 0x1b8410586f300fa 0x1bd403c86e703d2) (w 0x1ba200dc0090662 0x112c2cb8513075a 0x7a4370801b0dee 0x2419886f5006a)) (q (w 0x64200dc0790dce 0x1ad4357885b0f3a 0x1bac48980170636 0x297c14485430416) (w 0x1ba417686f70dc2 0x10b453584f30a2a 0x110c05e801b140a 0x1f43778461006a)))) (q (q (q (w 0x1bcc00483310dea 0x13a00bc0790dce 0x29ac27982ed0202 0x1d40ce887100ae) (w 0x1f429280170d9a 0x1a004c009006a 0x1d1200bc95300be 0x1bda00dc54507a2)) (q (w 0x761e783d701c6 0x17c200fc6b713a5 0x5b40e64035841a 0xe610584eb09c6) (w 0x1acc01dc1630399 0x82c32087e310b6 0x1862dd81a88097 0x4f2035c3cb136d))) (q (q (w 0x37c04886370442 0x1c62a183d70636 0x201a03cc3971319 0x120c489839708be) (w 0x1f5c42d860b0d6a 0x1fe10585430626 0x1b9c37080790ba5 0x44c0b286f50a2a)) (q (w 0x12dc189833106fa 0x242d1877d0dd2 0x1b3203cc5250dda 0x24376807909b6) (w 0xb6016873880f3 0x141c196802f000d 0x239400c802d06c6 0xa2429283f511ce))))))) (q (q (q (q (q (q (w 0x6600486eb06e2 0x22c4473813911c9 0xd7429d85070656 0xdc4144801905c2) (w 0x6600485250dd6 0x20b415b82650dd1 0xaa41538277050a 0x1acc5238218805b)) (q (w 0x18dc3f1873f0eae 0x150c1d0831b066a 0x4e40bd402f87ae 0x1ba42ec8265056e) (w 0x110c14f825b005e 0xb403e86ef0a4a 0x6447886f711ce 0x1e425b81650dce))) (q (q (w 0x543a740818012 0x20b415b86e9100a 0x20413b8031050a 0x12dc0b286e7005a) (w 0x1e400c88f10dee 0x91a00ac00911ce 0x97c4dd80ab015a 0x20b401780f31152)) (q (w 0x1ba436683a10636 0x59437383790706 0x1d5c126403187ae 0xbdc514865b0e7e) (w 0xbc13b825d1202 0x1ba41d0831b105a 0x115a017c3d70dde 0x12409882a709a2)))) (q (q (q (w 0xd6402f8007051a 0x149441985130772 0xbc040c3270012 0xc400a8385056a) (w 0x1bbc22188f10dee 0x12dc0b286e700fa 0x5600c80790012 0xb2040c3790101)) (q (w 0x1004473817b0272 0xde42ca86f70102 0x100c29285d91066 0x12dc0b286e700f2) (w 0x5400c834d0012 0x10e41598400805b 0x1e4201800900fa 0x1e5c0c180e68103))) (q (q (w 0x127c24a86e109ba 0x1b3437b8a170b2a 0x239c04083830062 0x1b9c03e86ef0886) (w 0x1e400484b702ca 0x1ba400a8019069a 0x16544244015805a 0xc436686f7142e)) (q (w 0x1bbc29284430706 0x12dc0b286e700fa 0x1ba400c80790012 0xbc37b4031805a) (w 0xe1415a80310872 0x1b9c00c802d002a 0x12dc03e844302ca 0x5c200ac0790012))))) (q (q (q (q (w 0x2400a86f50172 0x26ac3d784f68013 0x662d3853e802b 0xb603487530de9) (w 0xd0200cc36f0031 0xbe289832506d6 0x1a018c1990435 0x1ae035823f014a)) (q (w 0x11203cc1fd040d 0x8241d5404583e6 0x2062c9818a80fb 0x2561c18371061d) (w 0x1b8a052c7950811 0xf3c4ad40ad8406 0xf8c03183b48177 0x18e07e837d0b2e))) (q (q (w 0x1b2a05fc0130a15 0x15c02a86d907b6 0x28d43ac88cc8183 0x15420f82b681af) (w 0x1bbc1f783e5062a 0x1d041ed88cd0d8e 0x28d436186bb0c26 0x241be86f10dee)) (q (w 0x1bd403186f3079e 0x15c027837e81bf 0x22f420984150d9a 0x13e1be80df00ea) (w 0x104c15382770991 0x1e140b48049140a 0x90403181e90a2a 0x77c28a87c7000e)))) (q (q (q (w 0x82c37081e90402 0xdf437986f5009e 0x1d602386e6809f 0xf1c327404f809e) (w 0x1a437483bf128a 0x13e427e85270dd6 0x143c2ce837d0a6a 0x3744f4404f809e)) (q (w 0x3761df83450ae6 0x248c4d2847b04e9 0x104400280491242 0x844178816b0526) (w 0x13e427d84fd01ba 0x24287877b0a6a 0x3762d1837d1012 0x1fda06fc5430ee1))) (q (q (w 0xb3c25984df030a 0x269445c874b04ce 0xdf42d180090092 0x18c02780dd0626) (w 0x22d4167874a81c7 0x247c45c829f027e 0x2024189800901c6 0xdf402785a312e6)) (q (w 0x22e409f88ae81c7 0x38c073c2f105ea 0x13c2d1837d1012 0x54424488b481c7) (w 0x20ec3fb80e9830a 0x26d2080c3131202 0x61445a82cf07d6 0x38c28881010fee)))))) (q (q (q (q (q (w 0x2403185a301ba 0x40e027831306fa 0x1374259813f1349 0x40c20e41098626) (w 0x144408484b5030a 0x168c00480e701c6 0x374189880906fa 0x12d2071c063009e)) (q (w 0x124319810901d2 0x13f448f82f1048a 0x144c419858f090a 0xdf440480dd01c6) (w 0x13c2d180630012 0x3fc12182b6809f 0x1bd42ce83bf0632 0x11602286cc81bb))) (q (q (w 0x38e0f980570169 0x39e211845d11c1 0x1bda074c3b10391 0x31415440ff80c6) (w 0x1b2c08283150832 0x278c26240c18182 0x12341e1845d07d2 0x12c357866b0182)) (q (w 0x118440583db0072 0x182c34585430122 0xdf437980398416 0x34420b404b8012) (w 0x168c45083130202 0x1fc2060c37d0012 0x7440e68561085e 0x12c3eb878d0e82)))) (q (q (q (w 0x1bbc10585430122 0x12e37a85110182 0x2de19680b706c1 0x41420c83970ba5) (w 0x192062c37d062a 0xb6c1738119001a 0x74425f82b10bc2 0x17342f885ed0f36)) (q (w 0x8c43ab87d70e82 0x183c2348467045e 0x37c51586090c16 0x1b1c077819907b6) (w 0x82c048848d018a 0x19637980090de2 0x1bcc40587410071 0xdf4027800900ca))) (q (q (w 0x82c07f8543008a 0xe5c087884c8073 0xeec20b81d109f6 0x168c189807f0182) (w 0x150c105804b0072 0xdf402780630dea 0x11c4022809101fe 0xe603a837d009e)) (q (w 0x2284375809d0de1 0x1b840f481690976 0xe61be80090072 0x1ba2025c50f0901) (w 0x18e1e080398072 0x19613584e1058d 0x1d628981e91219 0x2704218825b01d1))))) (q (q (q (q (w 0x117407e845105ee 0x1bfc24684610846 0xdf400487010e06 0xecc4b2843280ff) (w 0x1bbc37986f10ce6 0x1d4370807f0416 0x17c003804900ca 0x11c004806309ae)) (q (w 0xe41be851301fe 0x168c2664047809e 0x3740278039008e 0xe61be804f0072) (w 0x22c3c688390639 0x1aec13e82790126 0xc6c4e987470162 0x2814375814f003a))) (q (q (w 0x25040b28511084e 0x150c0f7889d09f2 0x167c37a86e90dda 0x1b9c37080390a7e) (w 0x263c48a86e6803b 0x13ec133843b0ada 0x48444e818d1436 0x144400e81e90f0a)) (q (w 0x1aa417e83d2803b 0x118422e88570ec6 0x11e2a18423091a 0x11a027c0090de1) (w 0x1d5c02780638932 0xe84230807110be 0x1bd404881650a86 0x14f401c86ed0b3e)))) (q (q (q (w 0x1c5a032c6e703de 0x1c6a039c72300e6 0x1d5c3ce821500c6 0x215c35486af0d66) (w 0x1bd42a180730742 0x2403286e10976 0x14f42cf81650072 0xaa031c6e703de)) (q (w 0x11c1d18405095a 0x11742118a350932 0x1e2015c4610a86 0xc8c263838b02ee) (w 0x19dc347833d118a 0x1aec35e86bf0e82 0x1c2425d86e10056 0x1c3c22e80390e16))) (q (q (w 0x11e23085430012 0xfa44a3833d017d 0xbf417c86690e82 0x11c4e9801f0d76) (w 0x1c2c389845d08c2 0x24031870f114e 0x167c48a81650072 0x7e37381ef0a7a)) (q (w 0xe8418d84c10161 0x7c37740638a86 0x15c11b401f803a 0x214067406583de) (w 0x1c6418d83d70162 0x1ca41d0805700ca 0x1b5c0f7853d0b3e 0xae246802a80e7)))))))) (q (q (q (q (q (q (q (w 0xac38d40758db2 0x1d5c004807500ca 0x594230855f0d52 0x12f402940658a86) (w 0x198403289d31452 0x157c35486b30eae 0x5942a184610742 0x1cc37a81ef0a7a)) (q (w 0x14f42cf8165003a 0x14e00f86e703de 0x19a4154825b07d1 0x28d449f86bb05ee) (w 0x196230854308ba 0x5140c781270d19 0x51a039c057069e 0x199c0c786b90372))) (q (q (w 0x1cc087894705c6 0x123422e846100ae 0x1c8c39287210daa 0xf5c03240738012) (w 0x1c4c3688057008e 0x14c38788a70e1a 0x14f42cf801f00e6 0x1b9c0b281ef122a)) (q (w 0x7601c8009003a 0x65c232811105c5 0xc6c1d08334803f 0x14e1e58952808f) (w 0x1b82032c4b702c9 0x20a451a4073843a 0xac3ac84c280eb 0x1fe4a1864e8057)))) (q (q (q (w 0xc22045c0a70dc1 0x76c370409d87ce 0x6d40ba84aa814f 0xe6c4d5824f09d6) (w 0x1cfc30881cd02ae 0x17542ed87d70b7e 0x2fe079820b0bae 0x170a04fc09f0dc1)) (q (w 0x119c3a140c18416 0x6f437040c585fa 0x3cc05f80c8819f 0x15141cd8638817f) (w 0x37608d86e081a3 0x1b82074c1d70dc1 0x75437040ff83b2 0x26604c86e08203))) (q (q (w 0x1b82081c5210dc1 0x78437041058a3e 0x44e08f86e08213 0x1b8208cc1bb0dc1) (w 0x70c092411b842e 0x48611486e0823f 0x1b82092c5850dc1 0x22b4370412790d6)) (q (w 0x4c628486e0825f 0x1b82041c0830dc1 0x242c37041358d22 0x4e609d86e0826f) (w 0x1b8209dca1b0dc1 0x7ac37040a38146 0x8601086e0827b 0x1b8209fc3af0dc1))))) (q (q (q (q (w 0x1ab437040cb8196 0xce4275886c8283 0xf6a006c00f001a 0x82c077819902a6) (w 0x20e041817c801f 0xd2098c131087d 0x4442194035840a 0xe8c0624111841e)) (q (w 0xc941b4873c818b 0x1f5c3a0803a828f 0x53e18583668077 0x26c1b6895302f9) (w 0x1c26581a482a7 0xc7c278834304da 0x54c1a284ef059a 0x53e1b6814f064a))) (q (q (w 0xef41d881f9056d 0xd7c12b4153829e 0x5f20afc33f0542 0xb840af834704da) (w 0xadc4e088f907ce 0xef41d8832506da 0xaa20a7c153029e 0xc1c353415391ce)) (q (w 0x1244bf82b682bf 0xc9c00388bb02c7 0xd04139805f0a0e 0x9ea0b4c26b0a3a) (w 0xca415b8007060a 0x5ac3a7895682d7 0x5a41e483b902c6 0x1440a9416384d6)))) (q (q (q (w 0x9ac0b483b902c6 0x54e19382b680a3 0x1362028c37900a1 0x26c4c34163894e) (w 0x10e021815e82d3 0x57e39f87570f3d 0x1cfc35c84e706a1 0x5ae1ea848f04f2)) (q (w 0x176c330800b00c1 0x92a005c64b0556 0x192c50186c11276 0x57c1a988a90cb6) (w 0x1860ae83d7091a 0x57e1eb848d02bd 0x482040c5230101 0x293427282010af2))) (q (q (w 0x223c46241218afa 0x47608e816e82db 0x32a0b7c8f70dd1 0x11a04fc09f00e6) (w 0x1e343a0861b04c6 0x9f435d82fd137a 0xc6c3a3806f00ea 0x24c1eb85430742)) (q (w 0x7c404b40478162 0x761c1801c80df 0x1d62d385990e4d 0x763d1801d0fd9) (w 0x24e36280f30d91 0x25e07780f50da9 0x24a04ac3790129 0x20b421e4093812e)))))) (q (q (q (q (q (w 0x17607c805c812f 0x502058c1870879 0x143c04040cb8206 0x8601081388103) (w 0x4c2038c0710879 0x82c01d40f5820a 0xa6014843c8077 0xc200dc39b0035)) (q (w 0x23c006403185fe 0x18621e8060801b 0x23e07782e50469 0x167c07cc1ef0a71) (w 0x116c37d41318a1e 0x4e637981650e0a 0x2436c806f0e01 0x1b0433d83368283))) (q (q (w 0x2761b7809c82e3 0x36a0bac7d312a5 0x51c0ba846b0772 0x5ee2ca875081b7) (w 0x5f629181f31139 0x14ea0c1c8470a75 0x134c21d418583de 0x20bc0c141878292)) (q (w 0x1b40b3811e8307 0x6bc01980370286 0x16002831711f6 0x29a2019c2c508dd) (w 0xac2036c381076e 0x66c28140eb81d6 0x3ec03982510346 0x4ca07dc23b0212)))) (q (q (q (w 0x1bb201bc145006e 0x10f43754109874a 0x3a608c80e882cf 0x27e373809f0d99) (w 0x36c3e487e111f1 0x36e0a3836902ea 0x3aa056c1b50159 0x5d64ca87b105f2)) (q (w 0x19c07589250c1d 0x5d20c4c3d9080a 0x1f605680e500fa 0x1bda05ac0f70169) (w 0x62403e40e587be 0x1f61cf8399015a 0x48642d87570241 0x134332865b08be))) (q (q (w 0x12341ec82f9081a 0x4e0098820809b 0x182c3eb869903a2 0x1f145008159003e) (w 0x8c402689f70bee 0x1bc4246807d045e 0x2441cf8399072e 0x136287800901e6)) (q (w 0x143c36680b90e3d 0x394026852700fb 0x4a026c45b0de6 0x1f5c34c81d1071a) (w 0x1f1450085fb0027 0x2b41cf839913ee 0x52c23989928173 0x2e4075867f0c1e))))) (q (q (q (q (w 0xf6420288f300ce 0xe7c1cc80ad08a6 0x564009860a80cf 0x27dc2fb87c51402) (w 0x196a009c39f0732 0x103423f86650242 0xb5c1ec82f9056e 0x8bc118869d0026)) (q (w 0x117424686ef00ce 0x1bdc378807d0d2e 0x5e429d81f30de6 0x149c004855d06e2) (w 0xe5c026845b0a1e 0x4c079807c8027 0x1aa009c6e90a4e 0x4c026c36b12da))) (q (q (w 0x99419785a88027 0x2d2033c5271066 0x26c145406b80ae 0x253419283710a4e) (w 0xdc404dc325136e 0x1ae0f9806a815b 0xe5c1d080ad0dd1 0x1b62009c0130dea)) (q (w 0x28436b40ad8142 0x2e605086de816b 0x12a090c14f0dd9 0x149c090870b06de) (w 0x168c0f141218026 0x144c4b986ec8297 0xadc188851882eb 0xdbc04e85a30296)))) (q (q (q (w 0x52e0ba870b013b 0xbc1f5824100cd 0x4840a586e907e2 0x1bb2017c013072e) (w 0x48619080138026 0x9ba035c37300d5 0x140441885110246 0x1c19580d9001e)) (q (w 0x4343d589c10d8e 0x27437986cd0d2e 0xfac20c8527016e 0x38a007c0fd06de) (w 0x4c1b7800f0216 0xe5c01781210dea 0x4e1cb809a801f 0x3c00980650df1))) (q (q (w 0x1bf41d087048027 0xbc2d2853e805f 0x4e007877b0026 0x12dc1a6855d0271) (w 0xbc37c409b801e 0xdac04d8065005f 0x1b9a009c00f0026 0x26e00780658262)) (q (w 0x3c01785a90b1d 0x144c0c2409d8af6 0x27405bc52706d6 0x1b42009c0130136) (w 0x5bc376409d8fce 0x202009c09b0026 0xe5c07c87070b6a 0x3c2ae87730a1e))))))) (q (q (q (q (q (q (w 0xbc2da83f08103 0x10ac38a402f872e 0x26c1fe81a08137 0xe8446881a081c7) (w 0x2dc04d859901c6 0x3c040802f03de 0x1d44f7402f8026 0x3c009802f0dfa)) (q (w 0x3e00786e70032 0x56446588f30811 0x176c2ee86110cca 0x1e3432e80b28027) (w 0x2bc00080770082 0x601385cb0b72 0x1f5c3c6800d0005 0x9c00081590c16))) (q (q (w 0x3cc00980c905de 0x16c08e40018122 0x3606c82b68007 0x8ca009c25b01cd) (w 0x7bc0d582d90006 0x117c37388310d8e 0x2a405d84088007 0x9e2df80c30cba)) (q (w 0x144c2c781850b51 0x1bba017c3710a4e 0x1bd437b834d0056 0x1940f78941009e) (w 0x1b9a015c6e70dda 0x1ba200cc02b0032 0x1bb402680018002 0x149c007807d01ca)))) (q (q (q (w 0x4376402b869a 0xac01786cd0dee 0x60078019069a 0x96c363805503e9) (w 0x2440e684eb0676 0x1ad442d861307b6 0x82c24186af0f3a 0x1bdc374804b0dea)) (q (w 0x64000814f008a 0x1bcc1b88527001e 0x12a403383408003 0x7ea00cc0db0fa6) (w 0x77400c402b83de 0x51c015837102f2 0x1b9a00cc513064a 0x5e437a402b8056))) (q (q (w 0x64374402f86e2 0x774376802f142e 0x6000802b0d9a 0x1bc05e80450b51) (w 0xdc429d850f13da 0x13d43aa852703e6 0xdc429381f30a76 0x42437a40018002)) (q (w 0x59437340198dd2 0xbe000802b896e 0x9a020c45b0de9 0x82c07985bf0bae) (w 0x1f4c4db40278082 0x149c1fd8027010a 0x100c00c832506e2 0x174c374402788b6))))) (q (q (q (q (w 0x116c01386f502ea 0x1b34000800f005e 0xb04218400180d6 0x3e1258355058a) (w 0x1ae415781290891 0x21842f280790d52 0xb0415e8430804f 0x9e41ee816c805f)) (q (w 0x19dc0bb40418a86 0x274c013887d0d7a 0x1184246854307ae 0x9e020842308ba) (w 0xba020ca09074d 0xf5c020402f858a 0x18c2020c43d070e 0x3bc18082ad0c2a))) (q (q (w 0x64c21081731432 0x6d445b88730462 0x184c31286770d1e 0x1aec35e86bf04fa) (w 0xe2412a816d0d86 0x10f4020800f0a92 0x1234211802f003e 0x5c427183f6801f)) (q (w 0xbe13c83dd02da 0x10617e86930645 0x11f2022c4f10695 0x175c33482990a16) (w 0x1e2025c4610186 0x12440ff86b10a8e 0x118446984310cda 0x175c314404d8846)))) (q (q (q (w 0x4428582610532 0x1362308111009a 0x234a025c15d0095 0x21c008800b0cde) (w 0x2e0ae84610096 0x460b582f90f0d 0xca025c5c5049d 0xec308815703a6)) (q (w 0x175c2ed87d70b7e 0x3c2019c20b0192 0x16dc2f68a3b0936 0x56a01dc03f109e) (w 0x65430580df0fae 0x213c2db85ed011e 0xea01fc20b007e 0x57c2ea403b807a))) (q (q (w 0xf1c03f403d8186 0x143c41984f909fa 0x1c1c03786de80b7 0x1b5c03786fe80cb) (w 0x1ae03786cc80cf 0x8b200ec01d0da1 0x167c37a4075820e 0xada03bc3790a7e)) (q (w 0x1b9a021c1ed0086 0x1ec37c407780ee 0x1bac21e80770e26 0x8ac03040778002) (w 0xec140403d807a 0x82410182230bba 0x3cc4bd80310cca 0x28ec2a485f68063)))))) (q (q (q (q (q (w 0x10400f80a50eee 0x1bbc22e802f001e 0x1b1c02e804304d6 0xf5c01e80ab0062) (w 0x1bdc0798025091a 0x144c1e5801702f2 0x437586ed06f2 0xe5428382ca801f)) (q (w 0xde4289826b0552 0x13c00786f4803f 0x25f403e400f80ee 0x1bac21e876b0d9a) (w 0x21da017c001001e 0x2841bd803181ee 0x3c01786dd095e 0x10f40638712801f))) (q (q (w 0x3e00780010dd6 0x1bca017c43d0dd1 0x7cc018400f801e 0x16a01ec0a10077) (w 0x1bd41bb859d078a 0x1bac21e86e9001e 0x166402c400f8002 0x10e00086ea8083)) (q (w 0xe6c00f80270ddd 0x1d0415f855d072e 0x1b1c02a85430d76 0x274c360866112f6) (w 0xa013c3d7091a 0x9c2af85630402 0x1b043a0866112f6 0x150c1eb89d30d76)))) (q (q (q (w 0x3c02786ed091a 0x276437b40038086 0xa1c3e940278dce 0x10d400f82a505d2) (w 0xde4004826b02d2 0xadc1838504803f 0xc013405980ba 0x101415d88e08007)) (q (w 0x1174219804d022a 0x10a430c86ef0846 0xf4410580f3018a 0x45424b402787aa) (w 0x117421980110016 0x1bc401380d10dde 0x3cc00f8043018a 0xccc2ae80090002))) (q (q (w 0x1bb400780030416 0xdec01d40038de6 0x2e00486d9015a 0x4636f80b90061) (w 0x9e36b80b50061 0x9e01381f30dad 0x7cc34385230021 0x1bb41eb86cd0023)) (q (w 0x400186eb06f2 0x148c03585a8809b 0xc3c885d90a7a 0x16e007855d06f2) (w 0x5c17483970025 0x24000805500b2 0x4e1bc8513001e 0x1b1417f81990095))))) (q (q (q (q (w 0x1b7c15180130126 0x35c230845d0022 0xde42ae801f004e 0x16c005804d0416) (w 0x3c00180010dda 0xccc388803a8017 0xc00586db0142 0x10437b40038072)) (q (w 0x1ba403886e703de 0x2e37680430006 0x259c1a4810f006d 0x118422e8031010a) (w 0x15c1c1817d00ce 0x243c880410d9e 0x11c03283a10636 0x1bac001801d0282))) (q (q (w 0x2c376800f0002 0x285c00186e88017 0x46376800f0016 0x7cc009c6011351) (w 0x1b443b5801781ee 0x214018401d8006 0x2c4f8801c803f 0x4600780110dda)) (q (w 0x3c001855d0031 0x44042887b0016 0x7c06040038de6 0xe01c80028017) (w 0x148c419400f8056 0xf04036841a8023 0x50a00cc37701fa 0x5440cf812d023e)))) (q (q (q (w 0x8fc0668435000e 0x20cc27c805100a6 0x1ba437a800306f2 0x7e0f3803e803b) (w 0x1404286c70066 0x10d40038345004a 0x20cc4a9805f09fa 0x8c4117837900a2)) (q (w 0xf5c2318015072e 0x3cc0218003096e 0x9e007820b0a26 0x7401380110ded) (w 0x1ba2008c6ed0dd2 0x4600180110032 0x10c00786030879 0x3f444087be8033))) (q (q (w 0x285c00185d3072e 0x640078043087a 0x7c05f40118022 0x8c410584630746) (w 0x561eb8015045e 0xd1415882d702a5 0x1b1c00a8085011a 0x1c1868025000a)) (q (w 0x1444a9805f086a 0x3441cb83a306f2 0x1bb428983d708c6 0x1bd410580190dd2) (w 0xc008859b0b46 0x16027800f0086 0x3c00280f30dd9 0x1bdc00180110b46))))))))) (q (q (q (q (q (q (w 0x1600180110b2a 0x1b32007c59b122d 0x46002876b007a 0x1dac00880170da1) (w 0x143664011800a 0x34c05485bc802b 0xf5c01480ed1352 0x7cc02b817b00ca)) (q (w 0x1bac21e83a10006 0x141c180110002 0x2a002c6ed002a 0x7cc1c1843d0742) (w 0x1bac00880150dda 0x5426d80050002 0x54c00640018006 0xdd40d6817f008a))) (q (q (w 0x2272001c0fd0782 0x1762002c001108e 0x211c42a826b031a 0x4bc21d400b8002) (w 0x5240828161103a 0x2732006c00110aa 0x40828101025e 0x14f40348a068023)) (q (w 0x2c4a080950dd6 0x5600088470dea 0x41442a8057030d 0xe0c44e84fb0002) (w 0x1b340008847027a 0x16a42918124802f 0x5c36d813d0706 0x542ae840302ca)))) (q (q (q (w 0x116c06340158002 0x3a200bc00b0dea 0x4200cc0010236 0x1bac2a184630402) (w 0x211c23b89410dee 0x15740b7810510aa 0x46000800b0dd2 0x111411881f709d9)) (q (w 0x26ec044814d041a 0x2c423180970ba2 0xc6c079854307ae 0x3cc008401d8002) (w 0x5c00a81650dce 0x5f42d440118de6 0x3d200ac9c90706 0x2154024829b0146))) (q (q (w 0x31c00a40178002 0x12dc201800b027e 0x904366855b0022 0x55200ac001013e) (w 0x52400681450302 0x21540828019002e 0x4423889d0002 0x59c03186f70a46)) (q (w 0x4442389410dd6 0x2c37480090de2 0x3fa006c001002a 0x408040118002) (w 0x5e000808a802b 0x20ba00cc001019d 0x4081401f8002 0x9e0008104804b))))) (q (q (q (q (w 0x87a014c0010231 0x4093402b8002 0xce00081348063 0x4da01bc00100e5) (w 0x409d40398002 0x8600080208077 0x32a01ec001014d 0x404c403f8002)) (q (w 0x10e00080a28083 0x211a022c0010105 0x442a40478002 0x12e00081128093) (w 0x3ea026c00101b9 0x40c1404f8002 0x168c02388bc8003 0xec08b818c80a3))) (q (q (w 0xdc008403b89f6 0x1bb402886f28023 0xec0024037801a 0xdf40248027008e) (w 0x10c1908022800b 0xdc25b87ab008a 0x12011c00d0dda 0x31c3768037096e)) (q (w 0x16006800b0046 0x42005c0f70025 0x272a006c025002e 0x1bac008c047003e) (w 0x11c00786f48027 0xd340b386e90de6 0xc140b1400f8026 0xc40cf87d301c2)))) (q (q (q (w 0x1400b8039007e 0xde42ec84fd09fe 0x1bcc2ae8047003e 0xe0c0054023801e) (w 0x5bc00e400b8d9a 0x242ae86e90de2 0x1b9c00980470016 0x4a007c00f0046)) (q (w 0x594007401d805e 0x12dc01086f4801f 0x14f2010c005001e 0x15742d48379008e) (w 0x15ec00784b70042 0x2a00ec01d0043 0x18c374400b808e 0x11c005812b0047))) (q (q (w 0x16a4010801f0026 0x3c25b801d0aba 0x13fc006401d8af6 0x3600e81ef0bb2) (w 0x7bc2cf803310dd 0x3c25b86f50056 0x502010c005003a 0x130c3548757139e)) (q (w 0x1bc1208067013a 0x8401180050aba 0x4c007801d001a 0x3637680090de2) (w 0xe00680170005 0x3e37980510019 0x11c00682130de9 0xb4402080d48027)))))) (q (q (q (q (w 0xa9c26a8901086a 0x13f406c89c1053e 0x3f4440800109f2 0x1bbc37883c304ee) (w 0x24007800d0806 0x600280030026 0x1bbc37885a700e9 0x4c00480470dce)) (q (w 0x4007800d0806 0xe37b8001800a 0x36465827f0cb9 0x26c2007c01102cd) (w 0x12c0aa8007025a 0x1e0148019009a 0x524096816102a9 0x1c00a8133028a))) (q (q (w 0x7c004803d0052 0x289c0014007808e 0x3c009c6e9008e 0x131c2488034801f) (w 0x1acc07582b10ace 0x1f8c1ea85470d1e 0xb4252885d0c7a 0x6c02a8007010a)) (q (w 0xe7437586c70636 0x20c4006845d0022 0x2437786f10de6 0x4c1d0800b01e6) (w 0x11c0018477001e 0x1bb2002c005003e 0x11c00f86f70fe6 0x63738001000a)))) (w 0x804f0005 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have good : Claims4 f s2716816 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1500,Z2429,Z3569⟩,⟨(R u65 Z450 65),(R (R Z1788 u33 33) u36 36),Z2797,Z3817⟩,⟨(R u79 Z810 79),(R Z2033 u36 36),(R u121 Z2939 121),Z4072⟩,⟨(R u85 Z1156 85),(R u124 Z2268 124),(R (R Z3234 u59 59) u64 64),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u78 Z1540 78),Z2488,Z3649⟩,⟨(R u78 Z498 78),(R u100 Z1866 100),Z2838,Z3861⟩,⟨(R u84 Z924 84),(R u57 Z2076 57),(R u121 Z2982 121),Z4133⟩,⟨Z1216,Z2341,Z3304,Z1216⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1606,(R Z2593 u116 116),Z3715⟩,⟨(R Z586 u28 28),(R u37 Z1910 37),Z2869,Z3885⟩,⟨(R (R u84 Z1037 84) u116 116),Z2164,Z3105,(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u78 Z2368 78),Z3333,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1734 u33 33) u36 36),Z2764,Z3762⟩,⟨(R u78 Z720 78),(R u37 Z1970 37),(R u57 Z2923 57),(R (R Z4034 u27 27) u91 91)⟩,⟨(R u85 Z1104 85),Z2219,(R (R Z3180 u58 58) u64 64),(R u85 Z1104 85)⟩,⟨(R u84 Z1431 84),Z2409,Z3491,(R u84 Z1431 84)⟩⟩⟩,⟨⟨⟨Z35,Z1511,(R (R Z2458 u44 44) u64 64),Z3614⟩,⟨Z463,(R u100 Z1799 100),(R Z2804 u117 117),Z3826⟩,⟨(R u78 Z815 78),Z2045,(R u121 Z2943 121),Z4114⟩,⟨(R u85 Z1168 85),(R u37 Z2281 37),Z3259,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u78 Z1545 78),Z2547,Z3665⟩,⟨Z512,(R (R u100 Z1870 100) u116 116),Z2849,Z3873⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R u121 Z2100 121),(R u121 Z3036 121),Z4146⟩,⟨Z1222,(R Z2352 u14 14),Z3314,Z1222⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z1628 u28 28) u64 64),(R Z2616 u59 59),Z3721⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1933 101),(R Z2883 u64 64),Z3909⟩,⟨(R (R u84 Z1041 84) u116 116),Z2168,(R u57 Z3117 57),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1296,(R u78 Z2373 78),Z3351,Z1296⟩⟩,⟨⟨Z400,(R u100 Z1751 100),Z2768,Z3776⟩,⟨(R u79 Z775 79),(R u101 Z1985 101),(R u57 Z2927 57),(R (R Z4054 u27 27) u91 91)⟩,⟨(R u85 Z1109 85),(R u100 Z2251 100),Z3186,(R u85 Z1109 85)⟩,⟨(R u124 (R u84 Z1435 84) 124),Z2414,Z3506,(R u124 (R u84 Z1435 84) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1521 u14 14),Z2465,Z3618⟩,⟨Z475,Z1811,Z2813,Z3830⟩,⟨Z901,Z2051,(R u124 (R u121 Z2974 121) 124),Z4120⟩,⟨Z1190,(R u101 Z2316 101),Z3263,Z1190⟩⟩,⟨⟨(R u65 Z118 65),Z1562,(R Z2562 u58 58),Z3690⟩,⟨(R u79 Z539 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2855 u117 117),Z3877⟩,⟨(R u84 Z972 84),(R Z2112 u97 97),(R u124 Z3091 124),(R u84 Z972 84)⟩,⟨Z1232,Z2356,Z3321,Z1232⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1653,Z2639,Z3746⟩,⟨Z616,(R u101 Z1938 101),Z2893,Z3929⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),(R u121 Z3137 121),(R u85 Z1060 85)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2383,Z3427,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z405,Z1755,(R Z2777 u53 53),Z3783⟩,⟨Z795,(R u101 Z1995 101),(R u121 Z2931 121),(R (R Z4058 u27 27) u91 91)⟩,⟨Z1129,(R u124 (R u100 Z2257 100) 124),Z3206,Z1129⟩,⟨(R u124 Z1439 124),(R u79 Z2418 79),Z3525,(R u124 Z1439 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1533,Z2483,Z3635⟩,⟨(R u78 Z491 78),(R u100 Z1855 100),Z2823,Z3835⟩,⟨(R (R Z906 u17 17) u20 20),Z2064,(R u121 Z2978 121),Z4125⟩,⟨Z1202,Z2330,(R u124 Z3297 124),Z1202⟩⟩,⟨⟨Z139,Z1588,(R Z2588 u116 116),Z3708⟩,⟨(R u79 Z556 79),Z1905,Z2862,Z3881⟩,⟨(R u84 Z1023 84),(R (R Z2141 u44 44) u58 58),(R u124 Z3101 124),(R u84 Z1023 84)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u78 Z2362 78),Z3326,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u78 Z284 78),Z1658,(R Z2644 u116 116),Z3756⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1959 37),(R Z2908 u116 116),Z3933⟩,⟨(R u21 Z1081 21),Z2201,(R u121 Z3150 121),(R u21 Z1081 21)⟩,⟨Z1337,Z2390,Z3434,Z1337⟩⟩,⟨⟨(R u65 Z434 65),Z1782,Z2792,Z3789⟩,⟨(R u79 (R u78 Z805 78) 79),Z2019,(R u121 Z2935 121),Z4068⟩,⟨(R u21 Z1140 21),(R u124 (R u100 Z2263 100) 124),Z3210,(R u21 Z1140 21)⟩,⟨(R u85 Z1475 85),Z2425,Z3563,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1501,Z2435,Z3570⟩,⟨Z455,(R u100 Z1796 100),Z2799,Z3818⟩,⟨(R u79 Z811 79),(R u100 Z2042 100),(R u121 Z2940 121),Z4075⟩,⟨(R u85 Z1157 85),(R u124 (R u100 Z2269 100) 124),(R (R Z3236 u59 59) u64 64),(R u85 Z1157 85)⟩⟩,⟨⟨Z87,(R u78 Z1542 78),(R u57 Z2490 57),Z3651⟩,⟨(R u78 Z502 78),(R (R u100 Z1867 100) u116 116),Z2839,Z3866⟩,⟨(R u84 Z925 84),(R u57 Z2080 57),(R u124 (R u121 Z3026 121) 124),Z4134⟩,⟨(R u84 Z1219 84),Z2343,(R u124 Z3307 124),(R u84 Z1219 84)⟩⟩,⟨⟨(R u100 Z174 100),Z1608,Z2594,Z3716⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1911 37),Z2878,Z3886⟩,⟨(R (R u84 Z1038 84) u116 116),Z2165,(R u57 Z3106 57),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1288,(R u78 Z2370 78),Z3337,Z1288⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1735 u33 33) u36 36),Z2765,Z3763⟩,⟨(R u78 Z723 78),(R u37 Z1971 37),(R u57 Z2924 57),Z4035⟩,⟨(R u85 Z1106 85),Z2220,(R (R Z3181 u58 58) u64 64),(R u85 Z1106 85)⟩,⟨Z1432,Z2411,Z3500,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1513,(R Z2459 u64 64),Z3615⟩,⟨Z469,(R u100 Z1800 100),Z2806,Z3827⟩,⟨(R u78 Z816 78),(R u100 Z2048 100),(R u121 Z2944 121),Z4115⟩,⟨(R u85 Z1170 85),(R u37 Z2284 37),Z3260,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1546 78),Z2551,Z3666⟩,⟨Z516,(R u37 Z1873 37),Z2850,Z3874⟩,⟨(R (R (R Z960 u17 17) u20 20) u27 27),(R u121 Z2102 121),(R u121 Z3037 121),Z4147⟩,⟨(R u84 Z1225 84),(R Z2353 u14 14),Z3317,(R u84 Z1225 84)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1629 u28 28) u64 64),(R Z2618 u59 59),Z3722⟩,⟨Z612,(R u101 Z1934 101),(R Z2884 u64 64),Z3911⟩,⟨(R u21 Z1044 21),Z2169,(R u57 Z3118 57),(R u21 Z1044 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u78 Z2374 78),Z3357,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z401,(R u100 Z1752 100),Z2770,Z3778⟩,⟨(R u79 Z776 79),(R u101 Z1986 101),(R u57 Z2928 57),(R (R Z4055 u27 27) u91 91)⟩,⟨(R u85 Z1111 85),(R u124 Z2252 124),Z3198,(R u85 Z1111 85)⟩,⟨(R u124 Z1436 124),(R u79 Z2415 79),Z3517,(R u124 Z1436 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1527,Z2469,Z3619⟩,⟨Z479,(R Z1817 u97 97),Z2814,Z3831⟩,⟨Z902,(R u100 Z2054 100),(R u124 (R u121 Z2975 121) 124),Z4122⟩,⟨Z1191,(R u101 Z2320 101),(R u124 Z3291 124),Z1191⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1582 79),(R Z2563 u58 58),Z3694⟩,⟨(R u79 Z543 79),(R u101 Z1889 101),(R Z2856 u117 117),Z3878⟩,⟨(R (R Z988 u81 81) u91 91),Z2117,(R u124 Z3097 124),(R (R Z988 u81 81) u91 91)⟩,⟨Z1235,Z2358,Z3322,Z1235⟩⟩,⟨⟨(R u84 Z184 84),Z1654,(R Z2641 u116 116),Z3747⟩,⟨Z617,(R u101 Z1939 101),Z2900,Z3930⟩,⟨(R u85 Z1066 85),(R (R Z2193 u44 44) u59 59),(R u121 Z3138 121),(R u85 Z1066 85)⟩,⟨Z1317,Z2385,Z3428,Z1317⟩⟩,⟨⟨Z406,Z1758,(R Z2778 u53 53),Z3784⟩,⟨Z796,(R u101 Z1996 101),(R u121 Z2932 121),(R (R Z4061 u27 27) u91 91)⟩,⟨(R u21 Z1130 21),(R u124 Z2259 124),Z3207,(R u21 Z1130 21)⟩,⟨(R u124 (R u84 Z1440 84) 124),Z2420,Z3543,(R u124 (R u84 Z1440 84) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u78 Z1536 78),Z2484,Z3641⟩,⟨(R u78 Z492 78),(R u100 Z1859 100),Z2824,Z3837⟩,⟨(R u84 Z920 84),(R u57 Z2067 57),(R u121 Z2979 121),Z4126⟩,⟨(R u84 Z1213 84),Z2332,(R u124 Z3301 124),(R u84 Z1213 84)⟩⟩,⟨⟨Z141,(R u79 Z1589 79),(R Z2589 u116 116),Z3710⟩,⟨(R Z562 u91 91),(R u37 Z1906 37),Z2863,Z3882⟩,⟨(R u84 Z1026 84),(R Z2142 u58 58),(R u124 (R Z3102 u116 116) 124),(R u84 Z1026 84)⟩,⟨(R u121 Z1268 121),(R u78 Z2365 78),Z3327,(R u121 Z1268 121)⟩⟩,⟨⟨(R u78 Z287 78),Z1712,(R Z2645 u116 116),Z3758⟩,⟨(R u78 Z651 78),(R u37 Z1960 37),Z2909,Z3936⟩,⟨(R u21 Z1083 21),Z2205,(R Z3155 u117 117),(R u21 Z1083 21)⟩,⟨Z1338,Z2394,Z3437,Z1338⟩⟩,⟨⟨(R u65 Z437 65),Z1783,Z2793,Z3791⟩,⟨(R u79 (R u78 Z806 78) 79),Z2020,(R u121 Z2936 121),Z4069⟩,⟨(R u21 Z1142 21),(R u124 Z2265 124),Z3211,(R u21 Z1142 21)⟩,⟨(R u85 Z1490 85),(R u79 Z2426 79),Z3564,(R u85 Z1490 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1504,Z2437,Z3598⟩,⟨Z459,(R u100 Z1797 100),(R Z2802 u117 117),Z3823⟩,⟨(R u79 Z812 79),(R u100 Z2043 100),(R u121 Z2941 121),Z4077⟩,⟨(R u85 Z1159 85),Z2276,Z3240,(R u85 Z1159 85)⟩⟩,⟨⟨Z88,(R u78 Z1543 78),(R u121 Z2516 121),Z3661⟩,⟨(R u78 Z503 78),(R (R u100 Z1868 100) u116 116),Z2841,Z3868⟩,⟨(R Z934 u81 81),(R u121 Z2093 121),(R u124 (R u121 Z3027 121) 124),Z4139⟩,⟨(R u84 Z1220 84),Z2346,(R u124 Z3308 124),(R u84 Z1220 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1609,Z2606,Z3718⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1913 37),(R Z2880 u64 64),Z3895⟩,⟨(R (R u84 Z1039 84) u116 116),Z2166,(R u57 Z3111 57),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1293,(R u78 Z2371 78),Z3339,Z1293⟩⟩,⟨⟨Z378,(R u100 Z1749 100),Z2766,Z3764⟩,⟨(R u79 Z761 79),(R u37 Z1972 37),(R u57 Z2925 57),Z4040⟩,⟨(R u85 Z1107 85),Z2221,(R Z3183 u58 58),(R u85 Z1107 85)⟩,⟨(R u124 Z1433 124),(R u79 Z2412 79),Z3501,(R u124 Z1433 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1515,(R (R Z2460 u44 44) u64 64),Z3616⟩,⟨Z473,(R u100 Z1801 100),Z2811,Z3828⟩,⟨(R u78 Z818 78),(R u100 Z2049 100),(R u121 Z2945 121),Z4116⟩,⟨(R u85 Z1171 85),(R u37 Z2287 37),Z3261,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1553,Z2557,Z3668⟩,⟨Z521,(R u37 Z1875 37),Z2852,Z3875⟩,⟨(R u84 Z968 84),(R u121 Z2106 121),(R u121 Z3039 121),Z4153⟩,⟨(R u84 Z1226 84),(R Z2354 u14 14),Z3318,(R u84 Z1226 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1631 u28 28) u64 64),Z2632,Z3724⟩,⟨Z614,(R u101 Z1936 101),(R Z2885 u64 64),(R (R Z3924 u27 27) u91 91)⟩,⟨(R u21 Z1050 21),Z2170,(R Z3129 u53 53),(R u21 Z1050 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u78 Z2375 78),Z3395,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z402,(R u100 Z1753 100),Z2771,Z3780⟩,⟨Z777,(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4056 u27 27) u91 91)⟩,⟨(R u85 Z1112 85),(R u100 Z2254 100),Z3199,(R u85 Z1112 85)⟩,⟨(R u84 Z1437 84),Z2416,Z3521,(R u84 Z1437 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u78 Z1529 78),Z2471,Z3620⟩,⟨(R Z480 u14 14),(R u100 Z1848 100),Z2815,Z3832⟩,⟨Z903,(R u100 Z2055 100),(R u124 (R u121 Z2976 121) 124),Z4123⟩,⟨Z1196,Z2325,(R u124 Z3295 124),Z1196⟩⟩,⟨⟨(R u65 Z129 65),Z1583,(R Z2565 u58 58),Z3696⟩,⟨(R u79 Z545 79),(R u101 Z1891 101),(R Z2858 u117 117),Z3879⟩,⟨(R u84 Z1017 84),(R (R Z2138 u44 44) u58 58),(R u124 (R Z3099 u116 116) 124),(R u84 Z1017 84)⟩,⟨(R u57 Z1242 57),(R u78 Z2359 78),Z3323,(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1655,(R Z2642 u116 116),Z3749⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1941 101),(R Z2906 u116 116),Z3931⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2194 u44 44) u59 59),(R u121 Z3143 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1335,Z2387,Z3432,Z1335⟩⟩,⟨⟨(R u1 Z408 1),(R Z1763 u97 97),Z2790,Z3786⟩,⟨Z797,(R u101 Z1998 101),(R u121 Z2933 121),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u21 Z1131 21),(R u100 Z2260 100),Z3208,(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),(R u79 Z2421 79),Z3557,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u78 Z1538 78),Z2486,Z3644⟩,⟨(R u78 Z496 78),(R u100 Z1862 100),(R Z2829 u53 53),Z3840⟩,⟨(R u84 Z922 84),(R u57 Z2070 57),(R u121 Z2980 121),Z4129⟩,⟨(R u84 Z1214 84),Z2335,(R u124 Z3302 124),(R u84 Z1214 84)⟩⟩,⟨⟨Z146,(R u79 Z1595 79),(R Z2590 u116 116),Z3712⟩,⟨Z565,(R u37 Z1907 37),Z2865,Z3883⟩,⟨(R u84 Z1029 84),(R (R Z2143 u44 44) u58 58),(R u124 (R Z3103 u116 116) 124),(R u84 Z1029 84)⟩,⟨(R u121 Z1271 121),Z2366,Z3328,(R u121 Z1271 121)⟩⟩,⟨⟨(R u78 Z288 78),Z1729,Z2648,Z3759⟩,⟨(R u78 Z709 78),(R u37 Z1961 37),(R Z2910 u116 116),Z3938⟩,⟨(R u21 Z1085 21),Z2217,Z3158,(R u21 Z1085 21)⟩,⟨Z1339,Z2399,Z3439,Z1339⟩⟩,⟨⟨(R u65 Z440 65),Z1785,Z2794,Z3810⟩,⟨(R u79 (R u78 Z807 78) 79),Z2025,(R u121 Z2937 121),Z4070⟩,⟨(R u21 Z1144 21),(R u124 (R u100 Z2266 100) 124),(R (R Z3232 u59 59) u64 64),(R u21 Z1144 21)⟩,⟨(R u85 Z1493 85),(R u79 Z2427 79),Z3566,(R u85 Z1493 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1507,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z462,(R u100 Z1798 100),(R Z2803 u117 117),Z3825⟩,⟨(R u79 Z813 79),(R u100 Z2044 100),(R u121 Z2942 121),Z4078⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),Z3258,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1544,Z2541,Z3663⟩,⟨(R u78 Z504 78),(R (R u100 Z1869 100) u116 116),Z2842,Z3871⟩,⟨Z936,(R u121 Z2096 121),(R u124 (R u121 Z3028 121) 124),Z4140⟩,⟨(R u84 Z1221 84),Z2350,(R u124 Z3309 124),(R u84 Z1221 84)⟩⟩,⟨⟨(R u100 Z176 100),Z1614,(R Z2615 u59 59),Z3719⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1932 101),(R Z2881 u64 64),(R (R Z3902 u27 27) u91 91)⟩,⟨(R (R u84 Z1040 84) u116 116),Z2167,(R u57 Z3112 57),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1294,Z2372,Z3341,Z1294⟩⟩,⟨⟨Z387,(R u100 Z1750 100),Z2767,Z3775⟩,⟨(R u79 Z773 79),(R u37 Z1973 37),(R u57 Z2926 57),(R (R Z4050 u27 27) u91 91)⟩,⟨(R u85 Z1108 85),Z2250,(R (R Z3184 u58 58) u64 64),(R u85 Z1108 85)⟩,⟨(R u84 Z1434 84),Z2413,Z3505,(R u84 Z1434 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1518,(R (R Z2461 u44 44) u64 64),Z3617⟩,⟨Z474,Z1808,Z2812,Z3829⟩,⟨Z883,(R u100 Z2050 100),(R u124 (R u121 Z2973 121) 124),Z4117⟩,⟨Z1182,(R u101 Z2304 101),Z3262,Z1182⟩⟩,⟨⟨(R u65 Z117 65),Z1557,Z2560,Z3670⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1879 37),(R Z2853 u117 117),Z3876⟩,⟨(R u84 Z969 84),(R u121 Z2109 121),(R u124 Z3088 124),Z4167⟩,⟨(R u84 Z1227 84),(R Z2355 u14 14),Z3319,(R u84 Z1227 84)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1632 u28 28) u64 64),Z2636,Z3743⟩,⟨Z615,(R u101 Z1937 101),Z2887,Z3925⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2188,(R u121 Z3132 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2382,Z3412,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z404,(R u100 Z1754 100),(R Z2776 u53 53),Z3782⟩,⟨Z794,(R u101 Z1988 101),(R u121 Z2930 121),(R (R Z4057 u27 27) u91 91)⟩,⟨Z1128,(R u124 Z2255 124),Z3205,Z1128⟩,⟨(R u124 (R u84 Z1438 84) 124),(R u79 Z2417 79),Z3524,(R u124 (R u84 Z1438 84) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u78 Z1532 78),Z2482,Z3632⟩,⟨(R u78 Z486 78),(R u100 Z1853 100),Z2816,Z3833⟩,⟨(R (R Z904 u17 17) u20 20),(R u100 Z2056 100),(R u121 Z2977 121),Z4124⟩,⟨Z1197,Z2329,(R u124 Z3296 124),Z1197⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1587 79),Z2586,Z3707⟩,⟨(R u79 Z551 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z3880⟩,⟨(R u84 Z1020 84),(R (R Z2140 u44 44) u58 58),(R u124 (R Z3100 u116 116) 124),(R u84 Z1020 84)⟩,⟨(R u57 Z1245 57),Z2361,Z3325,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1657,(R Z2643 u116 116),Z3752⟩,⟨(R u79 (R u78 Z647 78) 79),Z1958,(R Z2907 u116 116),Z3932⟩,⟨(R u21 Z1077 21),(R (R Z2195 u44 44) u59 59),(R u121 Z3144 121),(R u21 Z1077 21)⟩,⟨Z1336,Z2388,Z3433,Z1336⟩⟩,⟨⟨(R u1 Z421 1),Z1765,Z2791,Z3787⟩,⟨(R u79 (R u78 Z804 78) 79),Z2011,(R u121 Z2934 121),(R (R Z4064 u27 27) u91 91)⟩,⟨(R u21 Z1133 21),(R u124 Z2261 124),Z3209,(R u21 Z1133 21)⟩,⟨(R u21 Z1458 21),(R u79 Z2424 79),Z3560,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1539,Z2487,Z3645⟩,⟨(R u78 Z497 78),(R (R u100 Z1865 100) u116 116),Z2837,Z3854⟩,⟨(R u84 Z923 84),(R u57 Z2074 57),(R u121 Z2981 121),Z4132⟩,⟨(R u84 Z1215 84),Z2340,(R u124 Z3303 124),(R u84 Z1215 84)⟩⟩,⟨⟨Z152,(R u79 Z1599 79),(R Z2591 u116 116),Z3713⟩,⟨Z566,(R u37 Z1908 37),Z2866,Z3884⟩,⟨(R u84 Z1032 84),Z2161,(R u124 (R Z3104 u116 116) 124),(R u84 Z1032 84)⟩,⟨(R u121 Z1280 121),Z2367,Z3331,(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z331 79),Z1732,Z2753,Z3761⟩,⟨(R u78 Z719 78),(R u37 Z1969 37),(R Z2911 u116 116),Z3939⟩,⟨(R u85 Z1103 85),Z2218,(R (R Z3179 u58 58) u64 64),(R u85 Z1103 85)⟩,⟨Z1340,(R Z2406 u15 15),Z3488,Z1340⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1787 u33 33) u36 36),Z2796,Z3816⟩,⟨(R u79 Z809 79),Z2031,(R u121 Z2938 121),Z4071⟩,⟨Z1154,(R u100 Z2267 100),(R (R Z3233 u59 59) u64 64),Z1154⟩,⟨Z1496,(R u79 Z2428 79),Z3568,Z1496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
