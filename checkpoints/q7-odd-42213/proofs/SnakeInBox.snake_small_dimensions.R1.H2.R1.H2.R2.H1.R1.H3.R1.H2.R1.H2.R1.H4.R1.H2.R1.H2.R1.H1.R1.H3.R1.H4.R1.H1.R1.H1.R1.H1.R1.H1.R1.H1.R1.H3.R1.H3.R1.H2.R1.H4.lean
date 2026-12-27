import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2518951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033204832) (lf 57349) (lf 57349)) (lf 6912598055) (lf 6376005711) (lf 3244315)) (node (lf 92919001325703) (lf 3154436111) (lf 14967087323) (lf 3424599)) (node (lf 1677910023) (lf 1548349) (lf 59930162274341) (lf 13087408144)) (node (lf 6375858191) (lf 1630403) (lf 1007699) (lf 17046683683))) (node (node (node (lf 1089541) (lf 15436054630) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 16040714383) (lf 3244331)) (node (lf 1171471) (lf 35737416605713) (lf 15101305037) (lf 3391845)) (node (lf 117657878806662) (lf 68723570745373) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 6510092321) (lf 56630687883271) (lf 68727732019293) (lf 548916))) (node (node (lf 2617319431) (lf 10994736881380318609442) (lf 6107619411) (lf 3506487)) (node (lf 7674638256168252833928) (lf 11879653521) (lf 8523604059) (lf 3482023)) (node (lf 7969822190145161576584) (lf 516155) (lf 15638249640) (lf 117658213859356)) (node (lf 106113677861009) (lf 1477237857751433224) (lf 17114710206) (lf 126456722931776))) (node (node (lf 1122313) (lf 7315234853) (lf 122060287959238) (lf 3342661)) (node (lf 29138736029701) (lf 170428463464486) (lf 1585320401457348688) (lf 3441021)) (node (lf 85837127663781805736230924) (lf 1441187618913386528) (lf 69826438291503) (lf 1335363)) (node (lf 29140078338053) (lf 6241787981) (lf 3547567) (lf 1597547)))) (node (node (node (node (lf 548883) (lf 15033368672) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 5302181903) (lf 3490079)) (node (lf 756683911430455428) (lf 7449468943) (lf 1810525) (lf 3359067)) (node (lf 47830433718279) (lf 33539064504349) (lf 13134568226422339960868) (lf 15771762704)) (node (lf 10551960982613844508686) (lf 6778560517) (lf 679987) (lf 11274838056))) (node (node (node (lf 2483200005) (lf 1015915) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 53331750412305) (lf 3178801)) (node (lf 113261375774854) (lf 11215908654132681342992) (lf 1826911) (lf 3359079)) (node (lf 1261025489527685140) (lf 105565801365676) (lf 1908841) (lf 10201423896)) (node (lf 35736342732817) (lf 963883583311200390) (lf 1711436586065690684) (lf 819252))) (node (node (lf 4764917767) (lf 1925293) (lf 1810649) (lf 3522875)) (node (lf 5570224147) (lf 3959857203) (lf 8523604047) (lf 3375481)) (node (lf 3959660571) (lf 8523341871) (lf 876643) (lf 10469859356)) (node (lf 1335331) (lf 1695949) (lf 3162371) (lf 12885917760))) (node (node (lf 1677795335) (lf 12684992677) (lf 122060220711062) (lf 3162443)) (node (lf 86321931657363) (lf 1396149972701069334) (lf 1585320401457250336) (lf 3383707)) (node (lf 8117288054694580748428) (lf 7121298999747529801888) (lf 16040911055) (lf 15033172003)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 3457297) (lf 1015875)))) (node (node (node (node (lf 1335429) (lf 876644) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 14027448519) (lf 3309861)) (node (lf 24740957921293) (lf 12819226767) (lf 68725987057741) (lf 3178845)) (node (lf 5838659603) (lf 35738221977629) (lf 61029808136231) (lf 85772107743256)) (node (lf 2214830105) (lf 1630279) (lf 3080313) (lf 11275108392))) (node (node (node (lf 11074084997) (lf 1015928) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 12396644407632502292496) (lf 3391797)) (node (lf 44533509398543) (lf 12953460911) (lf 53332690001999) (lf 3178861)) (node (lf 84122774184073) (lf 4362592315) (lf 8121032807) (lf 139648178307096)) (node (lf 53328528744465) (lf 5436399625) (lf 2089087) (lf 983092))) (node (node (lf 11208302727) (lf 1532067) (lf 1761367) (lf 3408193)) (node (lf 10403111059) (lf 33538661720085) (lf 140202833862871) (lf 3473785)) (node (lf 120409073885339) (lf 140200686117039) (lf 1941613) (lf 139648446742556)) (node (lf 1351843) (lf 1695939) (lf 3252619) (lf 15033172035))) (node (node (lf 2751537157) (lf 15906349229) (lf 15101272217) (lf 3293515)) (node (lf 10537345173) (lf 12416516248) (lf 8302034753247350751392) (lf 3539327)) (node (lf 4228128795) (lf 869299194036617376) (lf 140203773452495) (lf 15436374118)) (node (lf 92370051022980) (lf 14832738501) (lf 3227925) (lf 123159664394326)))) (node (node (node (node (lf 1597575) (lf 17046683748) (lf 1597575) (lf 1597575)) (lf 10920940892388331929636) (lf 16040714439) (lf 3457321)) (node (lf 112710479126669) (lf 26941189333009) (lf 12839366271999406604316) (lf 3440993)) (node (lf 5838659591) (lf 68723839311901) (lf 13208364209916567142438) (lf 10200973336)) (node (lf 4362346521) (lf 5839052807) (lf 8389615707) (lf 11275272232))) (node (node (lf 11074183301) (lf 876589) (lf 15101206733) (lf 3522869)) (node (lf 7674566190327676371080) (lf 12953460909) (lf 6510338127) (lf 3244399)) (node (lf 6789122479188201341064) (lf 8523358271) (lf 66527500738601) (lf 10469408796)) (node (lf 123705863938201) (lf 1477224662940811272) (lf 1720444884831944766) (lf 13087801408))) (node (node (lf 13355835527) (lf 3288703013) (lf 1540278906820018198) (lf 3547567)) (node (lf 29138736029715) (lf 11363464594523139899412) (lf 1144037465621479630) (lf 3219847)) (node (lf 1286173) (lf 11806208975238779502624) (lf 15906480301) (lf 1335348)) (node (lf 55528357437477) (lf 1925339) (lf 3350935) (lf 15435874371))) (node (node (lf 2751668233) (lf 4228259887) (lf 6241869907) (lf 3277139)) (node (lf 1237015) (lf 94905178124558541550665754) (lf 1013430876934635680) (lf 92368640737296)) (node (lf 6375858209) (lf 581699) (lf 130857723101360) (lf 983075)) (node (lf 56628003282983) (lf 15906480269) (lf 3424537) (lf 15772336214))))) (node (node (node (node (node (lf 548869) (lf 126458870415456) (lf 548869) (lf 548869)) (lf 6912532487) (lf 7449747535) (lf 3293467)) (node (lf 84122371432581) (lf 7449468967) (lf 14832853147) (lf 3473751)) (node (lf 204823) (lf 35738222026805) (lf 13134568226422340206660) (lf 117657408552976)) (node (lf 10551816850932691550222) (lf 1613893) (lf 1007667) (lf 17046986878))) (node (node (node (lf 1409359877) (lf 139653412798566) (lf 1409359877) (lf 1409359877)) (lf 128105521160357) (lf 1712209) (lf 3309867)) (node (lf 1140973575) (lf 35737416572945) (lf 15101304989) (lf 3424613)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 127558852591782) (lf 123155503644696)) (node (lf 18143888220177) (lf 127008023109831) (lf 68727732019261) (lf 1597492))) (node (node (lf 4764803079) (lf 1433773) (lf 5839151123) (lf 3522871)) (node (lf 1204243) (lf 12953460881) (lf 69825364418639) (lf 3359091)) (node (lf 7969822190145161560200) (lf 8523341883) (lf 1925227) (lf 123155772080156)) (node (lf 123705863905425) (lf 647235) (lf 17114579134) (lf 12885778496))) (node (node (lf 22541129293831) (lf 7315365933) (lf 999917878962077846) (lf 3424585)) (node (lf 29139004465157) (lf 170428463464470) (lf 12986944728738600452128) (lf 3506557)) (node (lf 88521223397517) (lf 106115691421873) (lf 13503516619794991923246) (lf 1597603)) (node (lf 55528894341157) (lf 7315529805) (lf 3383707) (lf 1925315)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033401440) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 7449862223) (lf 3522847)) (node (lf 756688309476966532) (lf 91277957943850287122137102) (lf 68725987057755) (lf 3391835)) (node (lf 5838675991) (lf 68723570860085) (lf 1892455) (lf 9664659472)) (node (lf 10551960982613844475918) (lf 11953940561512599404548) (lf 1666398938913718322) (lf 13087604776))) (node (node (node (lf 4630683653) (lf 1925244) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 6510223437) (lf 3211569)) (node (lf 1187857) (lf 106114751783081) (lf 53332690034775) (lf 3424615)) (node (lf 1261021641035644936) (lf 103916332482716) (lf 66527500755045) (lf 15771828248)) (node (lf 53328528777233) (lf 1035941177349128326) (lf 1711436586065559612) (lf 15435874356))) (node (node (lf 4765048839) (lf 1433763) (lf 14564237461) (lf 3178813)) (node (lf 82814444134824463330082835) (lf 3557187603) (lf 123710025195735) (lf 3408249)) (node (lf 6107144219) (lf 1040447) (lf 1007723) (lf 15771861020)) (node (lf 303139) (lf 1679555) (lf 3187075) (lf 139650862661696))) (node (node (lf 1140924421) (lf 11611185293) (lf 15101272279) (lf 3195211)) (node (lf 10268876947) (lf 106115288604825) (lf 1585320401323032608) (lf 3408255)) (node (lf 8117414157133615939732) (lf 869299194305118384) (lf 16040911023) (lf 15033720928)) (node (lf 774711505958748292) (lf 14027432133) (lf 3522833) (lf 1597564)))) (node (node (node (node (lf 1597573) (lf 1925220) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 14966989007) (lf 3211559)) (node (lf 86321394720901) (lf 16040452239) (lf 53332555702301) (lf 3318163)) (node (lf 188423) (lf 68723839311925) (lf 13208364209916567371846) (lf 10200834072)) (node (lf 4362346525) (lf 5839118407) (lf 25233924200) (lf 126455112319016))) (node (node (node (lf 13221568645) (lf 17046683768) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 15101206735) (lf 3424565)) (node (lf 82209907356971112272592904) (lf 106114751766697) (lf 69825498701911) (lf 3244397)) (node (lf 88520954929289) (lf 69823350956091) (lf 66527500754985) (lf 10469269532)) (node (lf 53330676293657) (lf 5436383241) (lf 69826438225983) (lf 1015860))) (node (node (lf 13355786375) (lf 1925307) (lf 52232641470487) (lf 3440961)) (node (lf 84672462880915) (lf 1387141674136125476) (lf 140202833862863) (lf 3506553)) (node (lf 119857237680274) (lf 105565935583406) (lf 68726792429645) (lf 11274616867)) (node (lf 1368227) (lf 1794255) (lf 3260675) (lf 15033983072))) (node (node (lf 22541666230281) (lf 15906218125) (lf 123159866687640) (lf 3342667)) (node (lf 10268876933) (lf 1531963) (lf 1013431976714764448) (lf 83572547584016)) (node (lf 6375612443) (lf 869298094524989600) (lf 130857723298000) (lf 1925155)) (node (lf 94569074278532) (lf 15906480325) (lf 3277077) (lf 14362116182)))) (node (node (node (node (lf 1335443) (lf 15435915366) (lf 1335443) (lf 1335443)) (lf 10920940888539839889416) (lf 13893165199) (lf 3522857)) (node (lf 95118293049477) (lf 35737416622097) (lf 15101305051) (lf 3490145)) (node (lf 118207768879251) (lf 33538661785629) (lf 131407277777095) (lf 105563317338136)) (node (lf 6509830169) (lf 6912794631) (lf 8389615675) (lf 11275305000))) (node (node (lf 13221798021) (lf 483375) (lf 14027432081) (lf 3359031)) (node (lf 7674638247921714299016) (lf 11879686289) (lf 8523620447) (lf 3285391)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 7047258153) (lf 105563585773596)) (node (lf 106113677893777) (lf 12101532530699875680264) (lf 1720444884026638398) (lf 117660629778496))) (node (node (lf 11208417415) (lf 4094042157) (lf 1540282755446259734) (lf 3178821)) (node (lf 29139004465171) (lf 1387141674136010772) (lf 1843297) (lf 3375485)) (node (lf 33537319477275) (lf 1441187619047702576) (lf 130307833036972) (lf 12885426211)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 3416479) (lf 15436636262))) (node (node (lf 79790579942186610048679940) (lf 3288719375) (lf 6376087635) (lf 3293523)) (node (lf 1677910035) (lf 12819341499) (lf 6913040483) (lf 9664102416)) (node (lf 6375563287) (lf 680003) (lf 130857454665904) (lf 1335416)) (node (lf 2751782919) (lf 8707854109071898083468) (lf 3473689) (lf 14362280022))))) (node (node (node (node (node (lf 155655) (lf 15033262176) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 6375989319) (lf 3490077)) (node (lf 92919001325701) (lf 4228243471) (lf 14967070875) (lf 3490135)) (node (lf 5838675991) (lf 35738222026781) (lf 13134568226422340206628) (lf 123154966773776)) (node (lf 10551960966120767406094) (lf 6778626117) (lf 811091) (lf 11274715176))) (node (node (node (lf 2483101701) (lf 983147) (lf 2483101701) (lf 2483101701)) (lf 128104447385737) (lf 6510223439) (lf 3326251)) (node (lf 5301739535) (lf 11215908654132681343016) (lf 123709890863261) (lf 3457381)) (node (lf 18143619768341) (lf 106115557187741) (lf 1071984270166769830) (lf 10201366552)) (node (lf 35736342732825) (lf 118211393151111) (lf 68726792364093) (lf 14362001460))) (node (node (lf 1543626759) (lf 1417379) (lf 6107586579) (lf 3391803)) (node (lf 1543675923) (lf 7084346957107568115856) (lf 6376054863) (lf 3391859)) (node (lf 1269787) (lf 8523341883) (lf 893035) (lf 10469802012)) (node (lf 123708011454617) (lf 745551) (lf 140203706269886) (lf 15772155968))) (node (node (lf 1140924423) (lf 11879686309) (lf 122060287959190) (lf 3457353)) (node (lf 10182728842672787832836) (lf 170427658059798) (lf 1585320401457348640) (lf 3539325)) (node (lf 121508719730829) (lf 106115691389105) (lf 13503584176538449985582) (lf 14362001443)) (node (lf 55528894275589) (lf 6241755205) (lf 3211529) (lf 983107)))) (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 783718705347707014) (lf 7449731087) (lf 3178789)) (node (lf 1155085) (lf 12819243183) (lf 53332555816989) (lf 3440987)) (node (lf 188435) (lf 68723570860061) (lf 61029808365607) (lf 9664692240)) (node (lf 10551960982613441822734) (lf 13758931077) (lf 25233924200) (lf 117659019165736))) (node (node (node (lf 4630814725) (lf 17046683755) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 5436448785) (lf 3244337)) (node (lf 26939175854089) (lf 11879702697) (lf 69825498701915) (lf 3457383)) (node (lf 1261025489527685128) (lf 1564735) (lf 7047274597) (lf 10201530392)) (node (lf 53330676293661) (lf 5436399685) (lf 14020088513050138345532) (lf 876596))) (node (node (lf 9597689991) (lf 1532079) (lf 1810629) (lf 3244349)) (node (lf 10134659219) (lf 483379) (lf 140202833862875) (lf 3424633)) (node (lf 10404369013426366930962) (lf 8523341871) (lf 1941739) (lf 10469965852)) (node (lf 319523) (lf 1794253) (lf 3195139) (lf 14362001475))) (node (node (lf 22541666164741) (lf 15906218149) (lf 14564384921) (lf 3244363)) (node (lf 10537312403) (lf 12886417576) (lf 123709890896033) (lf 3441023)) (node (lf 8117414155484147122316) (lf 869299194305118368) (lf 17114718415) (lf 1335396)) (node (lf 94569275629730) (lf 14832771277) (lf 3358995) (lf 17046683715)))) (node (node (node (node (lf 1204359) (lf 983140) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 14027448463) (lf 3227943)) (node (lf 112709673787525) (lf 1450033) (lf 68725987057693) (lf 3375457)) (node (lf 5838659591) (lf 35738221912093) (lf 13208364209916567371814) (lf 10939990040)) (node (lf 6509830173) (lf 6912860231) (lf 25233924200) (lf 11275165736))) (node (node (node (lf 11074117765) (lf 17046683772) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 123709085573265) (lf 3473717)) (node (lf 82209907429036952849072136) (lf 11879686313) (lf 6510338135) (lf 3309933)) (node (lf 101715094446217) (lf 4362592303) (lf 7047274537) (lf 10940022812)) (node (lf 88521223381137) (lf 7047094281) (lf 1720444884832075870) (lf 17046683700))) (node (node (lf 10134610055) (lf 1053944579064430754) (lf 1540282755446358086) (lf 3506497)) (node (lf 1220629) (lf 1387141674136125460) (lf 140202699612375) (lf 3539321)) (node (lf 119859250954395) (lf 139650796044462) (lf 68726792429613) (lf 11275624488)) (node (lf 1351717) (lf 1925327) (lf 3293443) (lf 819267))) (node (node (lf 1677860873) (lf 1433647) (lf 1794139) (lf 3359055)) (node (lf 10537312389) (lf 4228358203) (lf 1013431976714698912) (lf 85771570872336)) (node (lf 4228128791) (lf 1597507) (lf 130857723297968) (lf 1335403)) (node (lf 1368103) (lf 13758931085) (lf 3375385) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 15772467302) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 16040845519) (lf 3162411)) (node (lf 112710479093893) (lf 35737416605737) (lf 123709890977949) (lf 3514795)) (node (lf 118207768879239) (lf 68723570810925) (lf 130857454854342) (lf 10201096216)) (node (lf 4362346513) (lf 56630687948871) (lf 8523833435) (lf 139649252048936))) (node (node (lf 1105927) (lf 876591) (lf 15101206673) (lf 3408183)) (node (lf 7674638256168252850316) (lf 106114751733905) (lf 69825364451415) (lf 3309935)) (node (lf 7969822190145161576596) (lf 69823350956079) (lf 8121032745) (lf 10469531676)) (node (lf 123705863938193) (lf 1477237857080344584) (lf 14093884496544365527102) (lf 123158187999296))) (node (node (lf 13355901063) (lf 7315267629) (lf 119311441649815) (lf 3227973)) (node (lf 15944596496389) (lf 4228276263) (lf 53332690051153) (lf 3391869)) (node (lf 51129237069845) (lf 1441187619047702560) (lf 1957999) (lf 12886237248)) (node (lf 55528894308389) (lf 1679437) (lf 3449251) (lf 876611))) (node (node (lf 84122371432583) (lf 7449485359) (lf 6376087579) (lf 3359063)) (node (lf 1677910035) (lf 12685107355) (lf 59930162520101) (lf 105562780467216)) (node (lf 6375858203) (lf 811075) (lf 129757943038128) (lf 1015843)) (node (lf 6912548903) (lf 1695823) (lf 3490073) (lf 14362312790))))) (node (node (node (node (node (lf 548871) (lf 15772418144) (lf 548871) (lf 548871)) (lf 96218610196615) (lf 7449731143) (lf 3359007)) (node (lf 92919001391241) (lf 7449600047) (lf 122060556427418) (lf 3539287)) (node (lf 1677910023) (lf 68723839311931) (lf 13134550210374361710628) (lf 126453501706256)) (node (lf 10551960982613844508694) (lf 5167947781) (lf 811059) (lf 105564391079976))) (node (node (node (lf 4630585349) (lf 1925240) (lf 4630585349) (lf 4630585349)) (lf 128105521160329) (lf 5436465169) (lf 3440943)) (node (lf 9961593105863934074886) (lf 11215841098488869093392) (lf 14832738461) (lf 3539301)) (node (lf 13745439023113) (lf 106115557073053) (lf 130857387475110) (lf 126454038577176)) (node (lf 53328528777241) (lf 127008023044231) (lf 1711436586065690716) (lf 15033172020))) (node (node (lf 2617434119) (lf 1532077) (lf 12470404365078690807826) (lf 3440955)) (node (lf 5570207763) (lf 434227) (lf 8523604055) (lf 3252619)) (node (lf 1946378259) (lf 516143) (lf 909419) (lf 126454307012636)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 140203706269886) (lf 12885884992))) (node (node (lf 22541666164743) (lf 15906250925) (lf 118761685827734) (lf 3490121)) (node (lf 10182836931262867980292) (lf 170428463366166) (lf 12986944728738600452128) (lf 3359103)) (node (lf 6936696433977169445004) (lf 106115557171377) (lf 17114718439) (lf 14362632278)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 3211535) (lf 1597560)))) (node (node (node (node (lf 1204357) (lf 15435874404) (lf 1204357) (lf 1204357)) (lf 1035923583015338118) (lf 100949364644900102929432590) (lf 3227941)) (node (lf 15944059559941) (lf 12819226791) (lf 68725718605853) (lf 3490139)) (node (lf 5838659603) (lf 35738221977645) (lf 56631493189671) (lf 139647641436176)) (node (lf 1318945) (lf 112163408068740) (lf 25233924200) (lf 123156577386536))) (node (node (node (lf 10000343173) (lf 17047576702) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 6510223377) (lf 3375413)) (node (lf 44531361898505) (lf 106114751783057) (lf 6510338139) (lf 3539303)) (node (lf 1261025489527668744) (lf 4362592315) (lf 57731273498665) (lf 10201563160)) (node (lf 35736342700049) (lf 4765294601) (lf 1711436585126035516) (lf 1925172))) (node (node (lf 10134560903) (lf 1925295) (lf 120960776175764) (lf 3375425)) (node (lf 10403094675) (lf 417811) (lf 123710025162959) (lf 3449251)) (node (lf 102814874558611) (lf 140200686117051) (lf 1958123) (lf 10469998620)) (node (lf 417827) (lf 1925325) (lf 3227907) (lf 14362894422))) (node (node (lf 1677795333) (lf 12684992653) (lf 123709622509721) (lf 3260747)) (node (lf 86321931657349) (lf 12886417560) (lf 1013431976714764496) (lf 3506559)) (node (lf 8117414157133615890572) (lf 869299194305052832) (lf 17114718383) (lf 15435874339)) (node (lf 774711505958748292) (lf 15906513101) (lf 3178773) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 1015908) (lf 1335431) (lf 1335431)) (lf 57727649128487) (lf 14966972615) (lf 3309863)) (node (lf 95118293082253) (lf 35737416622121) (lf 68725718491165) (lf 3408225)) (node (lf 712727) (lf 68723839311917) (lf 13208337187768711561254) (lf 92369177608216)) (node (lf 2214797329) (lf 6912925767) (lf 8523849851) (lf 15771959336))) (node (node (lf 13221601413) (lf 483373) (lf 14027448465) (lf 3506485)) (node (lf 6493974569610265067656) (lf 106114751766673) (lf 69825498701903) (lf 3211631)) (node (lf 119309428007049) (lf 532543) (lf 8121032805) (lf 92369446043676)) (node (lf 106113677893785) (lf 1477237857751449668) (lf 1720444884832075838) (lf 12885450816))) (node (node (lf 11208351879) (lf 1417261) (lf 1540282755446358038) (lf 3522881)) (node (lf 15944596496403) (lf 1387137825643986964) (lf 140202699579599) (lf 3187075)) (node (lf 119859250946194) (lf 1581121) (lf 13429720636300764741676) (lf 426019)) (node (lf 29140078370853) (lf 1794243) (lf 3326211) (lf 1597540))) (node (node (lf 2751602697) (lf 3288719399) (lf 6376104027) (lf 3178833)) (node (lf 702645114753925252) (lf 8254890043) (lf 1013431976446263456) (lf 10939924496)) (node (lf 6375612439) (lf 565315) (lf 1071986469257216176) (lf 1925283)) (node (lf 3154452519) (lf 15906611405) (lf 3408153) (lf 14362173526)))) (node (node (node (node (lf 873787397950718084) (lf 15436021862) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331913224) (lf 14966972559) (lf 3195179)) (node (lf 112711552966797) (lf 26941055115281) (lf 14832853149) (lf 3539297)) (node (lf 83573018345606) (lf 68723570810909) (lf 130857454854310) (lf 13087473688)) (node (lf 6509830161) (lf 56630151012359) (lf 8523833403) (lf 12885426228))) (node (node (lf 1543577607) (lf 876603) (lf 1008921229322190992) (lf 3424567)) (node (lf 7674638256168252850312) (lf 12953460905) (lf 6376087639) (lf 3342703)) (node (lf 7969822186296669536392) (lf 8523358271) (lf 15638257833) (lf 13087506460)) (node (lf 123708011454621) (lf 1477237857751449608) (lf 17114710238) (lf 12885721152))) (node (node (lf 13356032135) (lf 4094009381) (lf 122609976533143) (lf 3293509)) (node (lf 29139004497941) (lf 4228177943) (lf 53332690051105) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 1441187619047604256) (lf 69826438291535) (lf 548899)) (node (lf 55528088969221) (lf 5436448837) (lf 3514795) (lf 1925187))) (node (node (lf 92918464454791) (lf 4228243495) (lf 104576584825608357357961242) (lf 3408215)) (node (lf 47830433718291) (lf 104466222637210) (lf 59930430971941) (lf 9664225296)) (node (lf 6375858199) (lf 1614019) (lf 1007715) (lf 1335420)) (node (lf 56627600613383) (lf 5436465223) (lf 3522841) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x64c41bc33706b9 0x20ee1cb84549073 0x20f62fc86cf0d31 0x165c2dc483f89ca) (w 0x952421c34b1083 0x16e2422c34f06a2 0x1b7c35048478b02 0x178c33e845a8d43)) (q (w 0x116a424c12d0bea 0x135c230484b896a 0x213e374867c909b 0x214628b858705c9) (w 0x17d4429c6e90c75 0xb1c09482e310ab 0x216625d884290af 0x1a5c42dc6df0db9))) (q (q (w 0x217e27285a710bb 0x9041a481f705c1 0x1744306862103ce 0x2c2e485cf0b96) (w 0x5bc17e815690c3 0x213c2fa486382d2 0x160c171486588ae 0x1bb432088678b72)) (q (w 0x1a0434285dd0bbe 0x1a062c484568bbb 0x45c434c2c705c5 0x21b637486e690d7) (w 0x131c2d585b90db6 0x45c22c486f8b2e 0x21ce06f82d490e3 0x144a425c1051095)))) (q (q (q (w 0x1ba4364487589f6 0x21e62c888778dce 0x19aa43dc6df0ca1 0xbac3cc487d8db2) (w 0x11c43c7487f8f8e 0x220e37486949103 0x1b0e2f186c30b15 0x1a0a319c6cf0c65)) (q (w 0x19f2341c6ad0d82 0x1a7434d467d9106 0x221643d86309107 0x1cb2273c88309cd) (w 0x16042da488790fe 0x16e2445c4551113 0x1ba4327488d8672 0x2246429864e911f))) (q (q (w 0xb82449c2b304a9 0xb5a140c2850502 0x177c3024285858e 0x1e7c17587848c0b) (w 0x16442ef86d2912b 0x1a4c33845df8d36 0x1a6e12083c70c46 0x1026204840d1115)) (q (w 0x189612085d90c49 0x1e7a445c0f10275 0x1b7c3654897836e 0x226e2c888998c62) (w 0x161c283489d850a 0x22860788738913f 0x7a451c6df0c61 0x1b9a3f3c77b0fce))))) (q (q (q (q (w 0x7143cf488f911e 0x7143dd48a58f4e 0x6dc3de48a78fe2 0x74c11748a98372) (w 0x1b3c366422f83a2 0x163c456c6531157 0x4ea458c35f115f 0x1ba435448b38372)) (q (w 0x22d62ce85b88d53 0xd52311c6230481 0x115a45bc2fb051e 0x176c31e48b9908e) (w 0xa14163863105c6 0x58624a81609177 0x8c245ec26d0ae9 0x22441ae48bf857e))) (q (q (w 0x178c31d82e49183 0x18ce31986e08c77 0x16aa461c6cf0dc1 0x12542d546338c66) (w 0x231e19c82e0918b 0x230619c88c105c1 0xd7443dc87b0db9 0x232e07781429193)) (q (w 0xc7c24a863305a5 0x233e0d084e4919b 0x21f61e3887d0d6d 0x1b3c33148d18ac6) (w 0x198e27483bf0d32 0x18fe37686cf0c7d 0x173a376c5b905c2 0x234e00586210d8e)))) (q (q (q (w 0x16aa46ac33f1081 0x236627588d790ba 0x141246dc2c705a5 0x12cc22a48dd8afe) (w 0x238616382e091bf 0x141a471c0990171 0x17642eb48e583ba 0x178c37388588baf)) (q (w 0x8360e9820c8bb3 0x12ec377888309c1 0x1a7434245e390b2 0x862373c6410d0b) (w 0xce447048e783ba 0x23ae2a8857491d3 0x1bb2476c5970b55 0x1bb62cb84bb0696))) (q (q (w 0x141a42ec85d09d5 0xea2477c1dd0a76 0x23c620b83a98702 0x16aa479c30106dd) (w 0x22141ae48c99192 0xf6a47ac2d5110b 0x15ec2ba84110ab2 0x235c27248f78702)) (q (w 0x15ec133857291f3 0x23f6373845a91f7 0x23ee2b988fb0ab5 0xb9243dc87b0b51) (w 0xb1c22d86e78dce 0x1a7433348ff8216 0x17fe2f085fe8ccf 0x2a480c0f90259)))))) (q (q (q (q (q (w 0x4ba2e7c5d10b9e 0xfbc2ad45d1907e 0xef241fc5750af6 0x12ec27249038a76) (w 0x241e039812c920b 0x1afa481c0791205 0x178430d49098c4a 0x190e2f086428c37)) (q (w 0x9022f0c5e10c71 0x1884120463991a6 0x234e2c382e08c43 0xef2485c57f0a05) (w 0x19b41e3490d80f2 0x243e217870e8cdb 0x244631886df0bed 0x19962fd86c10cc9))) (q (q (w 0x1be2489c5831119 0x13aa48ac07900ea 0xb9a41ec12f107a 0x160c2dc49178206) (w 0x215642a812c9233 0x17262e585c90015 0x17ec2e5c6c10c31 0x246e0d384e48c33)) (q (w 0x1c0a373c6e708b1 0x41c096491d80e6 0x17e636785f8923f 0xb5a490c33705cd) (w 0x1bc09749239222 0x249e16382e4924b 0x24a622c858905c9 0x4b2495c58908b1)))) (q (q (q (w 0xce4464492d80f2 0x40c096492f8b2e 0x24ce070812e9263 0x24d60ee853b0435) (w 0x24de07c84a908c9 0x16aa49cc0970179 0x1b7416a893b8b06 0x13a22edc5db0c62)) (q (w 0x4b2318c45b0cfa 0xaec05e46658cca 0x24f603c89348dbb 0x238205cc0830171) (w 0x2214169493f866e 0xc7c0ca88f8910b 0x250e21584e09283 0xca205cc0930171))) (q (q (w 0x160422a42fd85fa 0x25161c1844e8653 0x251e18c81a506c1 0x14124a4c4c71119) (w 0x15d24a5c2d70b0e 0x245a4a6c57b07de 0x1614289485590aa 0xadc422491788b2)) (q (w 0x1a6a4a7c36d06e6 0x1a8a0a5c1490296 0x1182351c5a91186 0x6fc1954951899e) (w 0x132c230495386e2 0xc94193825492ab 0x255e0df8372864b 0x25662af85610d35))))) (q (q (q (q (w 0x5024adc5850a2d 0x131c421405180a2 0x257e25484f692bb 0x13da356c6c10d59) (w 0x133c27b49618866 0x129427c49638866 0x127427949658872 0x1b0435249678996)) (q (w 0x25a6244844e8d4b 0x16ac366c8c30d99 0x165c4b5c58d1187 0x25be4ad845892db) (w 0x116c4b8c84f0d91 0x25d61cb89738b1a 0x115a4bbc8770b19 0x21024bcc58d12e2))) (q (q (w 0x11ac232497b92ee 0x25fe1aa836892fb 0x2a4c0c5670b7d 0x1dc1e045d78bae) (w 0xc04196836c9307 0x261e1cb8518930b 0x14524c4c5510af1 0x1344232498b89f6)) (q (w 0x3c0068120931b 0x195e32c8656931f 0xe5c4c8c4fb0a2d 0x1aae36786aa9327) (w 0x1b3e121824d0655 0x16da305c6590c15 0x165c4a449958b2e 0x1644456835e932f)))) (q (q (q (w 0x266e19685c29333 0x7ba4cec58305c6 0xd60e8803504d6 0xe3a0f7c3810755) (w 0x74c107438f86fe 0xeae2a6855a841f 0x7c20f5c1d103d5 0x7440f941f183a2)) (q (w 0x7b60e881ec83e7 0x8122abc5450aad 0xdec2234205839a 0xe2e1bb838a888f) (w 0x158a2adc5470ac9 0x72c0f345638a8e 0x7a60e581e883cf 0x264a05cc1b50171))) (q (q (w 0x45c49045658a5a 0x23de12488f69243 0x2502204c4c30811 0x151c4ac4941892a) (w 0x21860e5886092b3 0x2a2eac5d50015 0x174c00545cd8b9a 0x32e2f680ca8017)) (q (w 0x9022e9c61d0481 0x189c14542418c3e 0x17b632282f88517 0xbe230ec64705f1) (w 0x19a41e342f98c92 0x189e33583c68c3f 0xf1a322c66f078d 0x19cc1e346478ce2))))))) (q (q (q (q (q (q (w 0x103e33a840e878f 0x111a324c67b088d 0x1a2423f44478cf2 0x19ae345847e8cd3) (w 0x11fa337c68f08fd 0x1b142c5447f8d1a 0x181e37486068b17 0x103a065c6e90195)) (q (w 0x1ba4334440f8dd2 0x17b636f85ec8cd3 0x162a335c6df0cd5 0x1b042f4458b8dbe) (w 0x17f634e85fc8bd3 0x19ba304c69d0c11 0x19642f5466f8d3a 0xbe632c82f88bd7))) (q (q (w 0x187a2e9c6d70ba5 0x1b642e6461f8dae 0x90636c82408b9b 0x17c2313c6d90c4d) (w 0x1b1c30745f18d8e 0x185636386148c1f 0x2a32cc6c70cb9 0x1aec322400b8d76)) (q (w 0x180e34986028c8b 0x175232ec6930cbd 0x1a4c32345d58d26 0x192634986488c8f) (w 0x7a32fc7e3003d 0xdfc00f43d187a2 0x19c63f0801e86ff 0x7a1bac375003d)))) (q (q (q (w 0xf2c00f43818702 0xf5e1eb801e8797 0x7a339c78b003d 0x1ee400f46758fae) (w 0x19ee3f5801e8cf3 0x7a344c7ef003d 0x1f6c00f468b8f9e 0x1a3e38f801e8d1b)) (q (w 0x7a349c7d3003d 0x1c0400f469d8f46 0x7e39f801e8d77 0xf6a00ec01d07b5) (w 0x4c1ed46c18ec6 0x6600c83da8027 0x197a1edc7770d81 0x1dd4338465f8eee))) (q (q (w 0xdd63b083748ce3 0x19d2339c7550ce5 0x1d7433c46758eda 0x19ee3bf867a8cf3) (w 0x1a2a344c7830d11 0x1dc4346468b8ece 0x1a3e38a868e8d1b 0x1a72349c76b0d25)) (q (w 0x1bdc35d469d8eb2 0x7e39a801e8d77 0x252a360c53112e9 0x22bc1b046c583ba) (w 0x21ac44883588d8f 0x7742844359866e 0x77444f82d28daf 0x1b7e19f88b08db3))))) (q (q (q (q (w 0x1ba618883130e9d 0x1bde16582c90c71 0x1c0616d82d503b6 0x1b6645186a10db1) (w 0x4c00c801d0fcd 0x45c171471f904e 0x190c1714735866e 0xd2c4ae873f8de2)) (q (w 0x623b1c117058e 0x21aa3bbc4cd09a6 0x226416a478b8696 0xd723d1c2c70b1e) (w 0xcfc3dcc58f115a 0x1f4e1cb87aa8f9f 0x1f5e29f85670ae9 0x116c22183990b9d))) (q (q (w 0x22bc41c47db88ae 0x1f8e29b88188fc3 0x1fae18983190e71 0x134c3f7c43309dd) (w 0x252e29b87a89163 0xd624c9c537102d 0x22b42c843598622 0x267e18c8839115b)) (q (w 0xb8a4d0c3111071 0xd441b849a38206 0x14142bf85a6934b 0x20ca4d3c6a110b6) (w 0x7fc31c49a990b2 0xabc12a41ff83f2 0x3f42e742af856e 0x26ae1968368856f)))) (q (q (q (w 0x262a45ac4ad1169 0x12bc27249ad83fa 0x7340e58218935f 0x209c157870a9363) (w 0xb3c17149b38ef6 0x1b424dbc0fd136b 0x26ee2ca89b98b96 0xb8a4dec4d50e3d)) (q (w 0x2c2f949bf8b12 0x270625d85ba8be7 0x35c2ea49c38696 0x271e2c182e0938b) (w 0x1a224e4c1fb05c9 0x272e41780130032 0x16e24e6c097016d 0x19c48f49cf868a))) (q (q (w 0xade08382b693a3 0x274e2dc886d0be9 0x15142a585a91051 0x192e325832293ab) (w 0xfd44ebc037071d 0x276e2a585a693b3 0x16aa4eec2cd0b15 0x278618689df8b36)) (q (w 0x278e13c827d0b6d 0x279613c827d0b75 0x9e413b89c713c5 0x279e2e98628938f) (w 0xac28442a98552 0x19de30f867693d3 0x1b542ff80791261 0x14124f6c59513d7)))))) (q (q (q (q (q (w 0x66c4f549ef8a92 0x145a4f8c59513d7 0x9dc17349f38b0e 0x9e417049f584f2) (w 0x276e2a289da93ef 0x277a4fcc25b0b5d 0x13f436149fb860e 0x17ce2f980e693fb)) (q (w 0x145a4ffc19b09c9 0x9dc4c54a018092 0x1a94368498b84fa 0x13ec2c985050d4b) (w 0x101420585129407 0x28060238a00940b 0x4b4503c5ff0da9 0x173c3164a098b26))) (q (q (w 0x28362b3857a9417 0x27a2507c4fb0a05 0x151c2da49e983be 0x167c2dc4a118a96) (w 0x281c2ca4a138666 0x285e2b385c4942b 0x280250cc5ff1259 0x286436a4a1b89f6)) (q (w 0x1e41df4a198b2a 0x27be2a289ee943b 0x287e2aa825b0b51 0xf02510c33306b9) (w 0x16844fe4a238a02 0x242e48585a88b43 0x17ca4fec425077d 0xec1bf4a25818a)))) (q (q (q (w 0xc1c198835c944f 0x28ae21783c09453 0x23762aa88dd143d 0x19d250fc0290435) (w 0x28b6009801d0032 0xd7a4fcc25d13f1 0xcdc1af4a2f8676 0x28ce25d897a9463)) (q (w 0x87a51aca150251 0x1b4a4dcc5951372 0x16541e08a378cce 0x28ee08181289473) (w 0x19b2513c1d1144d 0x40c1724a3d895e 0x1ab635686d0947f 0x1b4632386b50aad))) (q (q (w 0x1702520c6bf0ac5 0x14f44f84a43908a 0x28861838a2093e3 0x291614b829d0c45) (w 0x7400980190d15 0x17643644a478ff2 0x16e2524c5950bb3 0x29363278a4b90da)) (q (w 0xcdc081864305cd 0x2936526835c949f 0xd72509ca130d35 0x29a528c5f90ca6) (w 0x244c1714a538bce 0x170a489c85310da 0xae45214a55908a 0x295e1c483bc9487))))) (q (q (q (q (w 0x216252cc0150151 0x165c47c4a5b8c7e 0x1abe32186ae94bb 0x232624a83191191) (w 0x191a43dc87b06b9 0x272a52fc4b7095a 0x4b24e5c82f003a 0x125427246198c32)) (q (w 0xae4158825494c3 0x153c2df882e94c7 0x299e35f855a94cb 0x29a607c839108d1) (w 0x29ae327885305c5 0x16d2489c3391225 0x15b447d4a6d8b2e 0x29c604c816e94df))) (q (q (w 0x171a539c56f0b81 0x1d45154a7586a6 0x29de20284e89457 0x139214dc29b145d) (w 0x177c2754a2f8bbe 0x7340e782e48bbf 0x24242ad4a798206 0x262c1af49098402)) (q (w 0x154c281498b866a 0xcdc1714385870a 0xe442304a7b8206 0x29fe1f9838e94fb) (w 0x13a2540c4fb1409 0x13a2541c4250972 0x279c1534a85940a 0xcd410082e093cf)))) (q (q (q (w 0x2a2610182e4950f 0x188c31085d5056e 0x100c1ff85129517 0x156a542ca85151b) (w 0x80c28b4a8f8d6e 0x1354230439f873e 0x2a4e36585909523 0x16324b5c58112d5)) (q (w 0x1a6634c8a959156 0xc4c2d44a9789ca 0x2a6e20c81ee9533 0x3440ab451b8a36) (w 0x2a7e44186d2953b 0x2a860d8842f09d1 0x2a8e20f80550151 0x1152552c5310b19))) (q (q (w 0x1b2c2c64aa78952 0x2aae2b38a429553 0x115a556c05303dd 0x2a5a33ec4e50cfa) (w 0x165c4a04aaf892a 0x105c0f749418976 0x1e6a558c46708ca 0x14c43c94ab39082)) (q (w 0x4f40278142956b 0x23e42c0867c809f 0x217642e85ae956f 0x138255cc41b0151) (w 0x2aee25a858d153e 0x13a24adc95b1075 0x1b242c64abd896a 0x2b062118578957f)))))))) (q (q (q (q (q (q (q (w 0x175a561c39708b5 0xf1c3ed80ff0212 0x10242074ac58cda 0x103e34185168813) (w 0x245a341c2b106d5 0xd8248bc84f0d52 0x16da4fcc31713f2 0xb82563c59710f2)) (q (w 0x1162564c1cd039e 0x1d437f4acb8216 0xde4211843d0772 0x25c42c843b986ee) (w 0xdec1bc8acb159b 0x2b46352858c959f 0x1644569c8530d91 0xb1c56bc2e315ab))) (q (q (w 0x2b6e16382d495b3 0x47a56ec1c509e5 0x17fc0944adf81a2 0x2b8e163873495c3) (w 0xdd2572c0df0251 0xde443840cf819e 0x15bc2e2487186f6 0x33e07980ce95cf)) (q (w 0x159c3ec852b0a25 0x165c3f685bf0aba 0x1b2c364858b0d52 0xdf41bd83790b22) (w 0x1e841638ae98faa 0x19f2575c4850fd2 0x164233ec4b5032a 0x2bbe3618aed8d92)))) (q (q (q (w 0x1f32575caeb0fc9 0x2672578c46b159e 0x2bce2cb87ed0206 0x164436a8657106d) (w 0x2bde21e84f495eb 0x1f3407c846f08c9 0x1c7419b873505c6 0x2b45294af994f6)) (q (w 0x4b40c183170482 0x182c1ae8a2913ea 0x1b5432b86430bfe 0x1d7c1e185911332) (w 0x66419b80070fba 0x294e0a280ad8206 0x213c4384afb8e3a 0x1f3457ec5910d92))) (q (q (w 0xfee21d83fa95ff 0x1cf2580c5390a0d 0x2fc1208163060a 0x29c04385e70176) (w 0x13a421180b10dfe 0xf0c2c886d31106 0xa5400387dd0ebe 0x9ec050835d04b6)) (q (w 0xd7c0a2860b0312 0x2c60d083370cae 0x58e2ca858b0d95 0xbdc16682e1042e) (w 0xa8c05385e70482 0x96c13d80b10f12 0x182c1ae835f0312 0xdec1e186570c86))))) (q (q (q (q (w 0xdf400387dd0ebe 0x1e0d08337028a 0x1e82053c6d50b21 0x195c1ae87e90626) (w 0x1f440d083370daa 0x2772058c5910f6e 0x85e1be837b05ee 0x2be42cb84d10fd9)) (q (w 0x1b5436586430b16 0x1fa43ea85370b1e 0xdf41bd87a1058e 0x27604e886284f7) (w 0x164217bc1b902a5 0x21ac3d04305946e 0x11622f3c3370c86 0xef24eec37b06f2))) (q (q (w 0x2c0e2c88af9946e 0x9ec438c8710f99 0x2c656687b70162 0x9ee2b684d30b89) (w 0x2c1600e801306e9 0x14e42c74b078866 0x164c35285069613 0x2c2e36985908d4b)) (q (w 0x164a586c1b702a5 0x14f41de4b0f946e 0x2c02588c37706f2 0x2c061be837703ba) (w 0x21c20b1c59702c5 0x1b24427887188da 0x50c0688b0c9627 0x1e2403082eb027e)))) (q (q (q (w 0x1f5429b8b01077a 0x1b2c350837706f2 0x1e8406786d30cce 0x134427940cf9626) (w 0x2c457580ce962b 0x10e458340b18b22 0x14f45878b10819f 0x216c57985aa95d7)) (q (w 0x1b5436584a90c86 0x12540d38591145e 0x66c5174b078fa2 0x2bcc25484d10fa2) (w 0x1fa42cb85a10fda 0x190c3648acf0f9a 0x1a8428185070daa 0x1b2c2c587d506ee))) (q (q (w 0x14dc1bd837d0b1e 0x1e8416380b10e3a 0xcb417140b18faa 0x2fa58cc103162f) (w 0x1e2437f82bf0376 0x28405780610846 0x61409684e903fa 0x12a4081819b147e)) (q (w 0x190c53d40a195e6 0x1e8416385910daa 0x6163218734815f 0x1a9a579c43509ed) (w 0x105c2334b1b8bc2 0x105c26c4b1d88ca 0x2c8616389a2963f 0x4e2591c64310d5)))))) (q (q (q (q (q (w 0xb040604b25810e 0x2ca61d1884c964f 0xd7a595ca6b06b9 0x1f7c0674b2d8546) (w 0x2cbe1a58b20819f 0x4b2598c5670fb1 0x2c43f24b338332 0x118402e84648163)) (q (w 0xcdc0d0835e80bb 0x184160822c966b 0x2ce602d8466966f 0x13ba59dc43909f1) (w 0x1d40964b3d8952 0x2d0618882d4967f 0x2b5a2ecc5d90b21 0xb1c5774ad78b06))) (q (q (w 0xb52577c37d06f6 0x222c0a94b43863e 0x11940298485161a 0x47400a846d08ce) (w 0x2c362cb87e89117 0x1b5423284a9000d 0x1edc236811d0b22 0x1e3f280b11116)) (q (w 0x2bfa445c53d0b25 0x218a003c7e5000e 0x170257fc1bb0132 0x54c19680a11662) (w 0x17fc30588831642 0x1b5436987ed0c86 0x2bbc2c884850b2e 0x1e843f482c715d2)))) (q (q (q (w 0x28638e8015028a 0x2843db80ad0fd1 0x1f94003871d0162 0x2a9c2794007828a) (w 0xde43648b13109e 0x1ab428940a186f6 0x11bc02e40ad8b1e 0x1f942f380a6828b)) (q (w 0x2bec24281450f9a 0x27720a2c7e50fd2 0x4743e6859112e2 0x1fac56d45e781f2) (w 0x4ec06a80f10f42 0x2a9e2c886d50bc2 0x1840408b110f11 0x16443698667154e))) (q (q (w 0x1c7400a82f70bce 0x294c38e847114a6 0x2c43f287e9028a 0x1e220a2c0070fa2) (w 0xbde030808115d6 0x3c42f3c31f0e79 0x294e3d082c705aa 0x1f32553c13b01aa)) (q (w 0x2bae07c811d13ba 0x213c5758471154d 0x164c36a86c90bc2 0x2d0a553c1c50a7a) (w 0x17845294afb858e 0x50c57580d50d0e 0x1e2417584710282 0xbde0e282f7154e))))) (q (q (q (q (w 0x121427883050771 0x17f458543058906 0x1d4553c12d14a7 0xc140e386ff15d7) (w 0x54e39e81530322 0x199c1dc84a309f1 0x54c0df85910da6 0xbdc38e80150206)) (q (w 0x1f443f481450f6e 0x54e3f280b1000e 0x54c3f28af10e39 0x1fa40a287b705ee) (w 0x2c43f280070fa2 0x2c60cc835c800f 0x61436a4145866e 0x2bc4238871c82a7))) (q (q (w 0xbde4cf873c830b 0xc162cb88791119 0x2b82067c019019d 0xee62c986d50206) (w 0x1eda570c4d109dd 0x267c3db42f785ee 0x645824af1838a 0x22b64568360960b)) (q (w 0x33e21987df019d 0x1f7c5824b0b87da 0xa361468578960b 0x2c0a588c0610275) (w 0xd6a589c37706f2 0x2b5c2c54b318672 0xcdc53d81030c7a 0x6e40df871d0f6e)))) (q (q (q (w 0x1f325a1c37d06f6 0x213c25484cb08aa 0xde42c886c9090e 0x13e4067800706f6) (w 0xb1c5a189650946 0x1f32067c1850f42 0x1c740e280a1162a 0x1fa418f82d501be)) (q (w 0x28636a85e1058e 0x2860508b0d0fd9 0x2bbc05089a10f6d 0x6142c886d50cae) (w 0x2863d080cf0e7a 0x1c745788b0b09ed 0xb543f680df09a6 0x1fa4582831f0b2e))) (q (q (w 0x1784050849b0942 0x1cf457785910daa 0x1e841638185019e 0xdf41bd81628143) (w 0x58e1a582e2819f 0xb8a0c2c1c509ed 0x2843f249658672 0x268618982d28143)) (q (w 0x10ec578c0990181 0x29ce1a88a729617 0xb1c4394b0d8fda 0xc943d0873d162b) (w 0x1f7c3b08301161a 0x164436a85e10f6e 0x2845834b0d8fca 0x211417f4b078fca))))))) (q (q (q (q (q (q (w 0x3540b6809f04aa 0x40c5828129094e 0x1d8426a84d70336 0x2843e880070fbe) (w 0x2bbc3d0409f8fda 0x1cf404f8103133a 0x17fc32187b7160e 0x1f343f685910daa)) (q (w 0x2c343f287e9159e 0xc8c2f8864c85ff 0x4a44ce8aef01ce 0x295412b819b0206) (w 0x1f7c3b0873d013e 0x190c3db80090006 0x1f343f686d50bfe 0xbfc10b8b0d159e))) (q (q (w 0x2843e885910d96 0xc7c3d040038fca 0xe3f4800305fe 0x15e406a83f902d9) (w 0x125421181290e7a 0x13a40818b050912 0x135426b818f09ca 0x15bc52a836f0952)) (q (w 0xc12182b106a2 0x1f7c3b087ed161a 0x2b3c3e687b7000e 0x1b4c44186d50bfe) (w 0x1fa405087d10b22 0x1f443f485d90fca 0x279a001c7e50142 0xa003c7dd0ebe)))) (q (q (q (w 0x1502001c7e5015e 0x6b41ae40098422 0x47408d8374813f 0x144c0f18908815f) (w 0x1aa4283859b1322 0x1b2c36486a10b16 0xde4295858f019e 0x1f743af837b0786)) (q (w 0xb1c3f2837d06ee 0xb1c2548ae8819f 0x129c47d40e78fca 0x138421181950e7a) (w 0x14fc2b380e709ca 0x33c58087d90f12 0x122405087d10fbe 0x1b4c44186cb0d42))) (q (q (w 0x2bbc2cb87ed0b22 0x33e3ea87e90fca 0x1c740da81c105ed 0x1e82073c7e50006) (w 0x12d427240cf819e 0x1182158c195042f 0x179c3d142f783de 0xc38e80d501e2)) (q (w 0xbfe3f287e90f42 0xcdc06082c30f6d 0x27743e680af006e 0x39c09d80f905c6) (w 0x184211842f0dfe 0xde42278b13076e 0x33c001871d06ee 0x213c36a8643058e))))) (q (q (q (q (w 0x163c36986670d92 0x1fa43d080a10fa2 0x213c43882ff0fca 0xc38e858f0d92) (w 0x14dc3ea40038fca 0x1632001c0030fca 0xa0c2ad40378a6e 0x2be18887ce8143)) (q (w 0x2522067c3cd09b1 0xbfe36480e790da 0x16fa073c59701cd 0x14c4289432389a2) (w 0xf0e189835c86ef 0x15061e4843314dd 0x224a2f3c68105c9 0x159c29245f18556))) (q (q (w 0xd0c1a4869a8a4b 0x1bfe34082e28c9b 0x1c7642788530216 0xb5239ec19115c9) (w 0xc7c46246f78dee 0x67c274475f8b2e 0x27240f347d5885e 0x18842ea860f0232)) (q (w 0x9842d747dd8c46 0x216c451831d05a6 0xb94025845890e3 0x1b543648643109e) (w 0x73c4d048938232 0x73437648c58396 0x21e442348fb839e 0x131c19f8acd08ae)))) (q (q (q (w 0x2426528812890f3 0x14524a4c33f06b9 0x4ba356c58f0d5a 0x4a24cec591140e) (w 0x41443c49a194a6 0x27760c9835c90f3 0x115a4f3c1990f9d 0x1cc09748899112)) (q (w 0x29464298abe940f 0x294e2c98ad305c9 0x29e2537c11705c9 0x16443bc4a7995aa) (w 0x2b3e1968ac8959b 0x1dba572c3e7076d 0x12a42e2476f8a66 0x16da577c55d15d3))) (q (q (w 0x7141b84b018c7e 0x165c25985b4960b 0x2c362368460960f 0x164436a864314dd) (w 0x7363bc81cf039a 0x4ba537c567107d 0x14cc2c64b138346 0x231646287569687)) (q (w 0xb5a10bc19b042d 0x72c0e785911132 0x3544a24b458eae 0x2aa64518aa8928b) (w 0x13e25a3c89b05a5 0x66c2744b498826 0x2b3e567836e9697 0x2d3617580850285)))))) (q (q (q (q (q (w 0x13da5a7ca5111c1 0x2d4e0e18b51887a 0x1df43bc889b1189 0x113c21c89d69137) (w 0x128c23584f902de 0x1d6c0e68765037e 0xc7c39983011136 0x1df40e781cb05a6)) (q (w 0x276422741cd8eae 0xafc567476582de 0x1da2462c89b0eb6 0x2d1406a81cd11f6) (w 0x1de456686d50bc2 0x1dbc4d841cd8efa 0x231414a8aab0ea6 0xb4c196830106de))) (q (q (w 0x190c30d85e11592 0x7240e785910daa 0x1d5c3bc81cb0ee6 0x7343c0889b0eb6) (w 0x1ccc18f8b468393 0x72c0e781c9036e 0x1d6c3be87570ef2 0x29e43bc41c99136)) (q (w 0x1d920e4c1c90e26 0x14ac4c841cb8602 0x73e2958a1a839b 0x280a1acc19306b1) (w 0x67414d47138a56 0x15061ea85408537 0x2372399c1ad1191 0x14bc4d6475384b2)))) (q (q (q (w 0x1d6e0ee889c8eaf 0xaa23b4c4fb11c9 0x1dbe0e4830b063a 0x3760e480dd1389) (w 0x18e23b9c53d1569 0x9e417a80c51402 0xb9410c82d705a6 0x190c30d85e111c2)) (q (w 0x18e60e481fd058e 0x18e410c825b05a5 0x7f4163861b0bc2 0x18e401182d68c73) (w 0x18e600182c70bc2 0x18e435383af0a0d 0x145c10d87570a8e 0xebe27d81fd0a5e))) (q (q (w 0x179a353c1e505ad 0x11623abc853109e 0x1de61cb844301fe 0x1df616b8b1b0a0d) (w 0x72415380071415 0x9e44698514800f 0xe5c289478184fa 0x42c095451389f6)) (q (w 0x23164098a2c9137 0x1a22464c0ff08ad 0x1e72469c11d0236 0x2a7c27548dd8a72) (w 0x2b4c17148e58b1a 0x264608188fb8b26 0xb924d6c39708b1 0x7a24d8c111059e))))) (q (q (q (q (w 0x7140a141e984b2 0x6ac47249c588e2 0x8a20d5c495085e 0x12d43ff49d7857e) (w 0x125438649d98976 0xd2c45c4a038dea 0x25ea505c117098e 0x28b62638a1b8696)) (q (w 0x29e60ca819f0de9 0x64009801d0d75 0x2d242794a9f8e12 0x1b1635086c4956b) (w 0x1642564c47b088d 0x29ac1ad48c39186 0x118a535c339058e 0x16d2566c05b00be))) (q (q (w 0x115a567c59d097a 0x16da25fc105097e 0x4145994b1b95ae 0x13a41f084e4968b) (w 0x52e0e4814a9693 0x1c024acc1c912b1 0x7240ff47018392 0x17260e485c883ff)) (q (w 0x1732005c1c90015 0x7242eb45cd8392 0x173e0e485ce8baf 0x188a2eac1c90ba9) (w 0x72431246238392 0x18860e486208c4b 0x9022e9c1c90ba5 0x7243ed42418392)))) (q (q (q (w 0x284e0e48a128fb7 0x291234dc1c90d35 0x7241544a458392 0x17ce0e485f28553) (w 0xada512c1c91449 0x72454542b78392 0x2b160e48ac49517 0x1bda326c1c90c99)) (q (w 0x7243ee46f78392 0x1f76212869a8393 0x1fea058c33f0161 0x1f9a5aac72d08da) (w 0x8125abc0e901de 0x62230bc5d50c2e 0x1362022c187008a 0x175431141878902))) (q (q (w 0x1fcc0ee878c96b3 0x79c2ea861096b7 0x4c00c86928c23 0xf1a5aec807003a) (w 0xe4c1db4b5f8bae 0x6b45304b61884a 0x255e192895694c3 0x14525b1c1bb06dd)) (q (w 0x190c35482e50b0e 0x21aa5b2c6d50d92 0x2c044704b67865a 0x2c0610085610692) (w 0xb1c5b4c1dd05ad 0x71423784f896d7 0x187c348849896db 0xb5401486108933))))))))) (q (q (q (q (q (q (q (q (w 0x99c1b7461185a6 0xb543da426784e2 0x1a462d585830b2e 0x2dbe261839308a9) (w 0x158a5b8c1010b9d 0x224441c4b7384fa 0x4a448c33705c6 0x42c1714b7594ca)) (q (w 0x41422b4b77858e 0x23be2c388ee96f3 0x149a5bdc2bf0f2d 0x14f45bd4b7d83ea) (w 0x163459186d496f7 0x26e25bfc32d1647 0x3541424b8180ee 0x186c0ee821e9707))) (q (q (w 0x1dc2ca86d5118a 0xafc3cb82c3153e 0xf541e7829516f6 0x23163d7882707b2) (w 0x50a286c50d05c1 0x23825bdc141019a 0x12ec5ae4b8583fa 0x21042608958970f)) (q (w 0x65c0964b898b6e 0x2e360fe821c9717 0x2dec0a0811d0cbd 0x27125bdc14301e6) (w 0x17f439e4b8f81e6 0x71c27c4b918c6e 0x2e56085845a9727 0x29025cbc5970b4d)))) (q (q (q (w 0xe442934a418c4a 0xb942c48aca9733 0x2e760fa851e9737 0x1425cfc11108ad) (w 0x3ac09f405180b6 0x10f42b9405b8236 0x26622b9c54d0a9e 0x3a41c04ba18342)) (q (w 0x2e8e0da813b01de 0x20aa36fc1990dbd 0x7741698ba58626 0x128c27a4ba7858e) (w 0x17845d387ae9753 0x209c4098b090daa 0x2e9e46287c50f2e 0x24641704bab8a7e))) (q (q (w 0x1b54364864310da 0x2b2a5d7c591175b 0x1b54321810b137e 0xd6a5d8c6c9109e) (w 0x23143e28295174a 0x171c4174bb38cae 0x2ed62a7832d0672 0x164436a8bb30f5d)) (q (w 0x209c46287c5176a 0x17c5d5851e9767 0xcdc5d04bb58a9e 0x2ecc14a84d1100e) (w 0x2eba5d0c8c50f8a 0x1f145d0882f0672 0x7d45d984a9118a 0x2eac413854f0a3e))))) (q (q (q (q (w 0x2e861ea8bb50752 0x2eae2a78bab0a41 0x153c5d582210a39 0x1a6a110cba1174e) (w 0x6644cc4ba1866a 0x97c1318504974f 0xb040ce87089757 0x1f1414a83371332)) (q (w 0x153c1914baf918a 0x2ebe5d788268647 0x256a5d9c3170d35 0x195c59a495b872e) (w 0x14cc14a85950daa 0x201c110881d0f2e 0x9245d782c50ae6 0x88646287c5049e))) (q (q (w 0x93e1d0811912dd 0xd7a110c221104d 0x27cc17042c58366 0x1b5436486430d52) (w 0x1eba2b9c1fd0b26 0xcdc14a835b174a 0x1b5432b88c50f8a 0x88611085290b26)) (q (w 0x209a462c1051091 0x1e410f42218442 0x119c556813a92df 0x2ab602f8b3893e7) (w 0x256e42786a912b5 0x156c59cc6250d7d 0x193c429893e975f 0x2ede2cb85a8976b)))) (q (q (q (w 0x8842a6854f0ae9 0x2eee24589589773 0x94c124895306d5 0x12cc27042498442) (w 0x254e54e816c84a7 0x1cfa5dec0f10279 0x1f40a0473f8d02 0x25a61c18968977f)) (q (w 0x7ba5e0c1dd05a5 0xac2f94bc380b2 0x4ac1e081fb0322 0x26dc59082e7025a) (w 0x1b4c32185ff0cce 0x1e458481030daa 0x17043cb8813065a 0x14a441387df0fae))) (q (q (w 0x153c2bc84230aea 0xefa584c2210a9a 0xe5c3fc4b0f961e 0x10fc03a8323077e) (w 0x108c1ea83cf0e12 0xcb457484e8978b 0x10f440389a30336 0x199c44182c7178a)) (q (w 0x164c36a86d30c86 0x108c2ba85290f5e 0x8842a6854f0af2 0x2ba64138b09103a) (w 0x87c0fb876f1055 0x774163893505a6 0x186c03c85430f5e 0x14a42c986d50bc2)))))) (q (q (q (q (q (w 0x204c29f8797104e 0x15e41ea843f0156 0x153c1108575079e 0xcb45bb40ab8a9a) (w 0x1ebc17882490ff2 0x1d2c251844f08d6 0x4ac09680d50346 0x1b542ff86430206)) (q (w 0x1b4c33383c10706 0x1e421188270b26 0x15d429487970e56 0x153c2bc843d0e12) (w 0x14fc05582210a9a 0x153c2ba87c50e56 0x20aa055c2210a9a 0x1634364886d10b2))) (q (q (w 0x209c574882f0a52 0x15342a78575100e 0x2b242da42498442 0x36428886c30016) (w 0x20ac09582e50b2e 0x1f7c27d83890206 0xb1c1cb839b10da 0xefc1e087af1026)) (q (w 0x1b4c32185ff0cce 0x20bc2c986d50d92 0x108c2ba852915d2 0x1c2403a8827103a) (w 0x15342a78579087a 0x1cac05582490442 0x9262598b948157 0xb2c09580c90b15)))) (q (q (q (w 0xf041c485cf01b2 0x10fe06c8b5e8193 0x16d23b7c2c905a5 0x2892564c4b70abe) (w 0x293c36a4ae98056 0x4b40e780c8949f 0x90431582a700ea 0x28841b089e30c42)) (q (w 0x17fc32b87df0a86 0x1b2443686a90daa 0x155427d86d30cce 0x1b2c42d83130b52) (w 0x3262cb88270b22 0x1b5432b83130161 0x15843a98b589613 0xce45638999136e))) (q (q (w 0x1a8432187df0a86 0x195c51086cb10b6 0x1a441385910daa 0x1b542ff893100de) (w 0x1152498c8270b22 0x2f1e1cb8441097a 0x10c25e4c5d30d61 0x10f438444318cee)) (q (w 0x19de0d981af100e 0x10f438482a31461 0x15342a785790cee 0x2f2e36a86570442) (w 0x122c24884050cd9 0x2f2c40384eb09d2 0x124062802b0b9e 0x1e41e0812d025e))))) (q (q (q (q (w 0x17fc3338883143a 0x150c2ca86d50da6 0x15d429488270fbe 0x153c2bc86770846) (w 0x20ba024c2210a9a 0x19dc21e8bc51262 0x209c2ca86d30cce 0x204c29f881d0a52)) (q (w 0x15d42bc80490f2e 0x150e2a6854f0442 0x12a453280c90f5d 0x204c2a1880709d2) (w 0x1e5c441853f103a 0x19dc2ca80490da6 0x15d42bc85290846 0x2ac110854d0a9e))) (q (q (w 0x13aa024c8270e56 0x2ae21583c107ca 0x1bc03485cd0c55 0x12441540c9854e) (w 0x18840fd85ce8093 0x3fc08485d68a87 0x166c18585a88cef 0x1f7e01185f28e57)) (q (w 0x246a40ec1b30785 0xe642e7491b892a 0x10c0208b9a9263 0x9043094a658216) (w 0xccc3114bc5840a 0x155434d4333867a 0x2f3625488429797 0x1b22019c033089d)))) (q (q (q (w 0x1d8c41540e781ce 0x3e40b14bcf8f5e 0x2f461a58b8482c7 0x25f25e9c1dd1025) (w 0x1b5432182c702c6 0x2f3441387af0b1e 0x1b244368bcf0ff2 0x209c403882b0b1e)) (q (w 0x2f3e0fe8920979b 0x2f5636a864315c5 0x164a5ebc43d0af1 0x2d9c2e0415382a6) (w 0x209c5288bd98a9e 0x2f6e5e6882f0f5e 0x20bc5ed83230ff1 0x2ee2191c807179a))) (q (q (w 0xc8e19188078a52 0x1b24436884f1415 0x209c4178a0b8b2a 0x2ee62bf8514905f) (w 0x1cd25e6c4030d35 0x2f6e25a81170d02 0x1b243218bdd909e 0x4642e74bdf8daa)) (q (w 0xd6c10988e097c3 0x190c5ec882e97c7 0x209c3d7858d0daa 0x93e101824e905f) (w 0x2f6613f82870a29 0x2f963dc81a10645 0x2f925f3c1a10f71 0x2f963e28827066e))))))) (q (q (q (q (q (q (w 0x1b542f08bd305a5 0x209c3d782c70b1e 0x1f543844bd38f2e 0x1240c78139010e) (w 0x2c925f4c0d50646 0x13a421787090382 0x124175832317d2 0x214114470981aa)) (q (w 0x46c172865f03ea 0x12411080f9023a 0x220c16981d50e12 0x1b5436986430bc2) (w 0x1fe416387a30b1e 0x1245e982eb105e 0x1c2641387af17ca 0x1f163e287af174a))) (q (q (w 0x77427d86390435 0x3543ad88128c73 0x1e5e3cb87af104e 0x1d942448ac109c1) (w 0x20ac18f874b036e 0x165436988830f2e 0xc8c110854d0a9e 0x1ebc3e287090602)) (q (w 0x20bc3fc846d104e 0x6dc5de42218092 0x1d2c18f882a8a9b 0x1fe4236854d0a9f) (w 0xbac3d78709105e 0x1d2e3e280490442 0x11b45bd81b70a9d 0x47408d865f010a)))) (q (q (q (w 0x1ebc11082eb0e96 0x1fe402487090f8a 0x11b42324221905e 0x20bc3fc80490a9f) (w 0x2dd2384c2210952 0x47408d865f0952 0x12ec1ec83cf07aa 0x12438483230442)) (q (w 0x126403882f0ff2 0x19dc2eb83a108b1 0xc8e43c879c8443 0x86a1e7c5550b51) (w 0x166c2d443d58096 0x41403c812a87b3 0x1c2619c85b68cbf 0x7a610d81e90439))) (q (q (w 0x1f0a3a5c51105cd 0x1e5e2a2854b1532 0xb6a3d7c1b311c9 0xf3a3e2c30f03c6) (w 0x8c50f43cf862e 0x8c014821e8ff3 0x152c2a486c2900f 0xa6614c86209027)) (q (w 0x209e0eb830f05b5 0x87a415c59f139d 0x75c430482f84ba 0x16e2430c1dd058e) (w 0xa624e7c59f05ea 0xc2c3b74299853e 0xcc419d86208edf 0x116402183d4943f))))) (q (q (q (q (w 0x18410e43d5822a 0x2c9616486c29583 0x17025bac11108b1 0x6a43634b7b8ace) (w 0x26d608889b4974b 0x952422c0491089 0x12441f42558092 0xc960248324907f)) (q (w 0x253a009c0490025 0x124157494f8092 0x660248018855f 0x1dda00ec0490039) (w 0x12452147778092 0x29560248a549487 0x2aaa531c04914c5 0x1242f84aab8092))) (q (q (w 0x29be0248a6e8be3 0x1b0a024c04912ad 0x1d0a361c59b059a 0x1a724abc1b7038a) (w 0xcd43114bbd8026 0x2f962b3851c97a7 0x16a2325c5d30c95 0x7433d4be98b06)) (q (w 0x2d460e38b5097d7 0xeda292c53f0a49 0x1f5a5f6c4050802 0x15bc1924bef8aa2) (w 0x7400c8bbc97e3 0xdcc159884497e7 0x2041074bf586da 0x2fde119822b0fae)))) (q (q (q (w 0x2fe6009801d0ce5 0xb4a5fdc3130b5d 0x645f54bfd8b06 0xc3c3114beb8026) (w 0xc6439b4bff8606 0x300e5fe85aa9803 0x28643a80a10399 0x2c9a602c4fb0a0d)) (q (w 0x1712593c1c3087a 0xc1c3dc4c078aba 0x302e068816a9813 0xdc2606c19d0de5) (w 0xcc434d4c0f908a 0x3a407786929823 0x3056082873c9827 0x1cea306c60d03cd))) (q (q (w 0x16fa60bc1c50372 0x6400f4c198832 0xb4a60dc013003a 0x1bd260ec30f03c6) (w 0x2fe260fc1b90386 0x9fc1024bf98032 0x308e14385629843 0xd6a612c26105a5)) (q (w 0xd6a5b9c5b716e6 0x18543364c2793c6 0xf861f083b69853 0x30ae14382630c95) (w 0x2b2a616c49d0e3d 0xf8c1db440f881e 0x30c603a870a985f 0x185a619c2830b6d)))))) (q (q (q (q (q (w 0x6f457b4c358082 0x30b62528c2c986f 0x30e626684d30e3d 0x309a61dc0750df5) (w 0x15742904c27867a 0x30f62b883a88a43 0x2e82467c4b5119d 0xc044d54ba1865e)) (q (w 0x2f265e485569357 0x4a250fc5cf143d 0x214c5714c3f8332 0xc945fa4c418bea) (w 0x6dc192837297eb 0x2fd60db8bf49887 0x2fd41a882ab06e1 0x7440e9822a97eb))) (q (q (w 0x2fd60db8bf4988b 0x2d7a623c5ff1829 0x2d621d0c3a1073a 0xe442904c498406) (w 0x259616389648a43 0x23ca5e9c32f17a5 0x5340c648f3865a 0x312e2fa8128831b)) (q (w 0x218261fc105187d 0x10bc4c1486183b6 0x241e0d889069307 0x4aa503c1b1140d) (w 0x17c41184c4d9222 0x237440c422f845e 0x237610882f08be3 0x1f02627c18f06dd)))) (q (q (q (w 0x15a44e54c518a62 0x54424345698ace 0x31562ff8c3e98a7 0x148262bc88f1231) (w 0x178446d452183ea 0x7741d7882298b3 0x317621484e898b7 0xcca62fc5d517fd)) (q (w 0x19c0964c618c8e 0x318e0eb82d280cf 0xb5262bcc5711e9 0x194443688a31232) (w 0x11a248cc35b0c9e 0x14bc3b44c6589aa 0x16e236805a8ed3 0x12fa593c087164d))) (q (q (w 0x14cc5c644bf8882 0x2fd61758bf4971b 0x1e021d0c3790741 0x7741d747818402) (w 0x144e2968512875f 0x319e35485cb075d 0x145a634c1990e59 0x69409446af8d5e)) (q (w 0x18ee31d85f498d7 0x4f2636c1db05ad 0x315c1ae4b5796ae 0x103c2c386e698af) (w 0x745de440f8216 0x2ef626984cd0eee 0x1e42637c3390b75 0x16ea638c53d0a6e))))) (q (q (q (q (w 0x12cc46f8bad0a42 0x2eb6364886d109e 0x31ce40c852b1045 0x1eaa5eacbd50b21) (w 0x2f7c2c84c758a62 0x14dc298880e97bf 0x1e0c2b3851e901f 0x14dc3924c7783a6)) (q (w 0x31ee29b876c98f3 0x13a263ec33f18ad 0x21940944c7f8762 0x1bda07fc44301fe) (w 0x21963e282db03ca 0x113a362c8a30d89 0x315436a4c818072 0x28540974c558b22))) (q (q (w 0x320e03c853d142b 0x11fa642c5ff1265 0x11fe25e84410b3a 0x1676184831b0c45) (w 0x7943538389113d 0x321e1f5838e913f 0x902644c2c905a9 0x185c30984431026)) (q (w 0x299412f82f5040a 0x226c56d827f004a 0x17844278b7705ca 0x1b5436486430bfe) (w 0xc163889d0b22 0x148444448138216 0x1a72124c2490eae 0x9641b0452181da)))) (q (q (q (w 0x92244dc30f05b6 0x12cc085884f10da 0x21b44238bac8493 0x116a423c4b30d92) (w 0x299608c82e50096 0x1ee25d6c3830db1 0xdec22a4c8b8366 0xe64424437986f2)) (q (w 0x63c0964c8d80d2 0x196e32d838a991f 0x19a648c3df0779 0x42464640678212) (w 0x32360fd85f28213 0x7260ee81d70391 0x7220d7c1af167d 0x185a0e4c003058e))) (q (q (w 0x110422b4c9384fe 0x39264bc4bd192b 0x172600185c90bde 0x4562e781150fb5) (w 0x2bb25cfc443173d 0x244e26381171226 0x21aa4e4c1191391 0xc441ae864f10a6)) (q (w 0x32660ee850495db 0x251636c894505b5 0x167406d80e30ba9 0x326e1638bc08b3b) (w 0x2b6a64ec0e30d4d 0x2a2a64fc1291222 0xd1c5e24ca183c6 0x14cc0fe8a529947)))))))) (q (q (q (q (q (q (q (w 0x25d2652c2c714a7 0x25d62988117096a 0x5c0e988f10a4d 0x329e29b87be91e3) (w 0x32a615f82eb06d5 0x228c427868105a9 0x32ae09485f70bea 0x2b0a656c58508a9)) (q (w 0x25ca657c84f022e 0x23f44354973822e 0x1bfa47ec34b022e 0x1b543648643109e) (w 0x32c629c86ff8b26 0x2f725b2cb650b25 0xa3c1a94bdd90a6 0x90c123835486a7))) (q (q (w 0x32ce13b82a886ab 0xefa625c7571895 0x161435746658cca 0x1624357c6e705ca) (w 0xfcc227440f881e 0x1b5e1c186d68dcf 0x159265ac4cd1301 0x45c6584cb783fa)) (q (w 0x77c1c485069973 0x14dc40043898a76 0x37c0858c9e9977 0x32fe0d18b3e997b) (w 0x2d1247ec4c711f9 0x42c2074cc180ea 0x330e5778916881f 0x331623881c509f1)))) (q (q (q (w 0x103e0fe8397081d 0x2ec448b832d180d 0x197a603c10b0d92 0xa54560465f9246) (w 0x2b0615183589247 0x26b2663c4a908b5 0x45c39ac7350b12 0x103e29a840e9993)) (q (w 0x1b24603884f198d 0x7f431c4c078216 0xd0c31146398c36 0x7744f78638998f) (w 0x42c0c8812c93df 0x10ac24984ea9997 0x177439f88b8999b 0x233a2eec34b022e))) (q (q (w 0x28ba39fcbdd0d2a 0x65427248b9832a 0x2f765cf85c8919f 0x43e3ed810f0229) (w 0x20b208ac06d0ced 0xa741b046779422 0x308c2da4315862a 0x308e0cd871a9423)) (q (w 0x2f82667c0290b91 0x144c40d4be18222 0xa0c5474cd18a8e 0x334428985650c4e) (w 0xedc013838a951f 0xcbc1204cd1877e 0x2dd62218b7499a7 0x213c1cb824f0b92))))) (q (q (q (q (w 0x2dd42e64cd58d52 0xefc013807b0bca 0xc1cb824f076e 0x179606d87a280f7) (w 0x175a5bac397180d 0x140a66bc0e101b2 0x211c2c84503805a 0x336629b8744908f)) (q (w 0x301a486c3971219 0x131c2ee47d38fa6 0x336e06f8a348bbb 0x27724dfc9bf1359) (w 0x2f8454449dd8622 0xcbc5e986210baa 0x337e0378a5699bb 0x25ca464c4431191))) (q (q (w 0x157428885c50952 0x245c16f85188a23 0x12a441d4ce18d52 0x213c085873499c7) (w 0x147c02f83a88e6b 0x63c278405f8a3a 0x37449285d499cb 0x249652586c881bb)) (q (w 0x50a525c0c50b91 0x17744194ce79142 0x326664c881099d3 0x163a43dc31310f5) (w 0x14cc05646cd8d9a 0x33ae2358460815b 0x15242a385330d59 0x66419f887a8d5b)))) (q (q (q (w 0x15242a3837690f7 0x150e0fb854286ef 0x173c336848f0b91 0x5242f64ced8006) (w 0x2a342008cac99df 0x150c15b82e4995b 0x33c616380d901c2 0x7ba2d6c8eb0b59)) (q (w 0x2b4450748eb80ba 0x4b453483be99e7 0x1b5436985ff0cce 0x3ec08085d694d3) (w 0xcdc3dc4cf5878e 0x24d413b821e99ef 0x2e2a67cc1dd00f2 0x14e43f94cfb80e6))) (q (q (w 0x7ba67ec78d0ff6 0x2fca67fc4110032 0x133c5794d018872 0x340e21c8b6c95e7) (w 0x15c62b883a30a39 0x4a258ac31f1629 0x2fa682c12d0046 0xc746314d07838e)) (q (w 0x342624583c698c7 0x4b402080430a2d 0x2b4c4fa41cf839e 0x2d62685c9990b22) (w 0x341409682cd0082 0x17fc68582e305ce 0x164436a8643136e 0x34361c084609a17)))))) (q (q (q (q (q (w 0x2a543708ad11215 0x26b423d8a8e8dc3 0x1a8442786a9070a 0x19942fb85f50802) (w 0x13ec2858849025a 0xdb223dc3970a5a 0x2d1a424c1bf064a 0x13545f9490b8626)) (q (w 0xafc6224a9589ae 0x2d1e0e9852695a3 0x31da622ca051075 0x2b1c63b4d0f8672) (w 0x343c0e9851f0aba 0x165c4bb85b69a1f 0x1dc4687877e9a23 0x6c00b80110cf2))) (q (q (w 0x344e18987589a1f 0x171c196817706b9 0x195c4b5845508b2 0x1634364884f0daa) (w 0x1a2429383910efe 0x1dc400880170036 0x11dc22a4d1583a6 0xf941f044558882)) (q (w 0x291429f875487c3 0xf963ba87610c8e 0xa541f2898907b1 0x216c36a865706b6) (w 0x199c1f08d130d96 0x149c1c884550da6 0x1b2442781d30ee2 0x345e3bf85290b1a)))) (q (q (q (w 0xd840bc817508b5 0xf8468b833107ca 0x105c2088d1508aa 0x1dc40e985270722) (w 0x1b2442786d50cae 0x344c2c686d30cce 0x265c1fe85290efe 0x14a42c686c910da)) (q (w 0x6c33c877f1a1e 0x149a1f2c0170022 0x74c3b383e50752 0x12621f2c0170ee2) (w 0x21642608d1587d2 0x21b447685a91072 0x1b2c364865710b6 0x25ec2c7840b0daa))) (q (q (w 0x1d8468985971a22 0x29d268bc77f0eea 0x344c5f3876b09a2 0x92c68b86890efe) (w 0x6c008867904a2 0x6c33c8337002e 0x14a41f280170022 0x12a463742519a1e)) (q (w 0x3e419c8b1a87cb 0xf9623783e508c6 0x21b41f289c10ed5 0x1e0c29485950d92) (w 0x9442ae8d0f0a36 0x5c008801b0cf2 0x4433c87830672 0x9442b3801b002e))))) (q (q (q (q (w 0x265c3c143e58ee2 0x164c364886d0ace 0x9441f287670efe 0x6c33c8d0f0a52) (w 0x9463b880170022 0xf9622784890b5d 0x1b0228dc4a302dd 0x339460449c185be)) (q (w 0x1dac4ac833308e2 0x13742aa8647151e 0x230c2d4848908aa 0x344c28587750ec2) (w 0x13ec1c2851310b6 0x32b421186cb0d42 0x1634364884f0d52 0x12a41cb877f0a62))) (q (q (w 0x165c2cc8a8e8667 0x284c54744dd8a16 0x16a419984550aaa 0x1d8465684dd1186) (w 0x344c1cb850b0eea 0xe14436884f10b6 0xa0c36586a109f6 0x1b2435485130aca)) (q (w 0xcce3bf85310b1a 0x78c2ea83d90c45 0x335446d80db0a02 0xedc01386cb10b6) (w 0xefc020869d10ca 0x1b4c33383970666 0xa0c3b08d130eea 0x1aa43b685130aca)))) (q (q (q (w 0x163436a85e10d92 0x1dfc38a82510a62 0x5c008801b0cf2 0x14041f243338ef6) (w 0xe7c32243d98706 0x11e406384470016 0x13ec3ba87610b42 0xe541db400b8d52)) (q (w 0x166434d839f951a 0x283c00589fb0b56 0x78c06a83d903ca 0x344c1c288db15b6) (w 0x13ec23687750ec2 0x1b2c42d86a10bc2 0x1b4c33386c90d52 0x164c36a8643150e))) (q (q (w 0x4434582c70a56 0x19e43bf801b002e 0x94400b801b0022 0x1f82005c7590eda) (w 0x135c1ed43e58632 0x2a405e444789aa 0x1016202869a88ab 0x1c543bd83330015)) (q (w 0xcce2988b0e8017 0xbac3f38a530ce5 0x1c5400b80110036 0xe5c48b44798016) (w 0x1a24172832d0a22 0x1d9c50581171646 0x1b5432186c9058e 0x6c00885310b26))))))) (q (q (q (q (q (q (w 0x7444eb44dd802e 0x33aa288c00b03a6 0x13444b1856583de 0x29f22d0c46d038a) (w 0x10bc3ea83330952 0x21c35d85a10ed6 0x4400d851100c2 0x220c285800b002e)) (q (w 0x11b429885930da6 0x27bc3b643338e2a 0x4400d83330ce6 0x1b2435486a1002e) (w 0x14c42c986d50d96 0x119c26b81ee8667 0xccc23c80f908ca 0x137423682c70a16))) (q (q (w 0x1dfa199c0170e2a 0x10440c244799436 0x12ec231876b03de 0x1c5400b84790952) (w 0xd2c17180f90016 0x137423683330f06 0x190c163850b0e2a 0x1f9c29885930daa)) (q (w 0xcce00b801b0022 0x1d62231c41103dd 0x12e427043338666 0x13764bb8a6c88f3) (w 0x14463178c670c69 0xc2c07080d916b1 0x236c5b48c6303f6 0x186c2f08cf9126a)))) (q (q (q (w 0x1e40ee87750ec2 0x128c22745a1858e 0x19ce268897c8c8b 0x1d86265849b09e5) (w 0x15961e984cb0ac9 0x1b543bac6570289 0x128424d83da90cb 0xb1c1a588fa87b7)) (q (w 0x12a450d48fb81f2 0xb1c1898b2a92ef 0x34342378b869417 0x294e1e583d107ae) (w 0x81253ac5831185 0x113a53ec3931852 0x2d7460d847101e2 0x2a36244848b091e))) (q (q (w 0x1162322c4710c89 0x2ba409744598b02 0x10f45c94a8f825a 0x204042868a95d3) (w 0x2c6e06c85cc961f 0x145628a86ab0515 0x2f02355c85b1805 0x24ee451885b1276)) (q (w 0x19b2355c8a30d55 0x154c44985cf16c2 0x1fb441684ff0a02 0x36c40c86d30cce) (w 0x160c2c0859901c6 0x16ac35585af0d22 0x1b542f08495063e 0x13fe2c886cb10b6))))) (q (q (q (q (w 0x1a46215849109d5 0x197a5b0c1fd124d 0xec640465f858e 0x30420a80b6970f) (w 0xc4c44244158376 0x7f41cb86ae910b 0xcdc16388849727 0x91c134897e9807)) (q (w 0x1094318497f8486 0x18ec0964c098962 0x2e4231dc0690406 0x2e4606f82850206) (w 0x2e1c24486ab1525 0xa12549c47103aa 0x1a448f4c1b9552 0x4b248fc66d0b9e))) (q (q (w 0x29a2614c069008e 0x186449a4c6780f2 0x127c009461980f2 0x66c5044c81894e) (w 0x3e42f8879d00f2 0x6dc54e816699ab 0xc4c3a887cb093e 0x163c36586ab063e)) (q (w 0x7b41238269106a 0x2e1c01c84890f6a 0x3354398846d11a6 0x2a762f8803503aa) (w 0x4a4a8c3a312a1 0x33565c384a10936 0x2034235895103e2 0x1aa462d4a9d953a)))) (q (q (q (w 0x163c36a86c90c36 0x336e0d38cda98b7 0x1e7440c8c5b0f69 0x1a9254eca9d0be2) (w 0x316e41186a589f6 0x119c2328481163d 0x1aaa58fc46d170e 0x129c3658751063e)) (q (w 0x120420b89cb0b2a 0x12242338465106a 0x272a20bc1d5170e 0x66c55743fb87f6) (w 0x12a4242816d0ea2 0x107c20980ba82db 0x2a84387816d07f6 0x2ae405d416d8952))) (q (q (w 0x2874211842f0e1e 0x220c0b684690722 0x20d42ca86d30cce 0x2c7c39884170892) (w 0x90c132826d04d2 0xec01c87b503da 0x136c0f8800d0062 0x2a742f880350f3a)) (q (w 0x133c232400d9066 0x20340f8846b19aa 0x364198a9d001a 0x1f2a018c4cb08c9) (w 0x5bc0c781bf1806 0x55634480d302aa 0x1f8c0aa83a718b5 0x7cc123826904d6)))))) (q (q (q (q (q (w 0x75422684670f6a 0x20d401d83831032 0x136423241558062 0x5541c783c9079a) (w 0x254c3a841558076 0x7cc5c8824704d2 0x11341e683f50f6a 0x5b601d81d5071e)) (q (w 0x1a920f6cb910ea1 0x1cc20f8c82318e6 0xec0aa88d302da 0x7d429f852282ab) (w 0x161c27d8a3f1046 0x1b2c32186a10a0e 0xe0c22e85930daa 0x185c061868882db))) (q (q (w 0x3414614827f074e 0x40c51f89a308d2 0x20343f684d90336 0x141c2c384fb1046) (w 0x1b2c32185ff0d42 0x8440ea85930daa 0x5b4398803b0706 0x1f8c1c783c9079a)) (q (w 0x554236846b0e62 0x55601d881903aa 0x3b43da81ed0e61 0x119c1d3868901d6) (w 0x554225803b03aa 0xe0c40c81d503e2 0x1df2076c833001a 0x28fc102852b09f6)))) (q (q (q (w 0x95c31088530c2a 0x7cc1a083470c5e 0x75445d8285058e 0x1cc4344803d0f6a) (w 0x3b407c88d3019a 0xe0c01d815501aa 0x84440c8833105a 0x2e0c3da403b801a)) (q (w 0x163c36a85e103aa 0x2392076c8330fc6 0x5560c781bb121e 0x66c11281430e61) (w 0x104c20e84e50aee 0xa0c5d7416d8952 0x208c27d851710ea 0xff441683910746))) (q (q (w 0x5b4111857683db 0x7b42308413083a 0xafc40689cb02aa 0x1f2c25184a7093e) (w 0xc7c189830b0ea2 0x1ed42a885550d56 0x3b42278489134e 0x1b2436986a91106)) (q (w 0x1f8c0ea858f0d96 0x20cc40c800d0076 0x3b62508b3a8077 0x22b201dc03b1069) (w 0x28220aac26304ba 0x236a0b6c069020e 0x23943da88350b4a 0x178428285070766))))) (q (q (q (q (w 0x164c36586a10daa 0x184c1a0824083db 0x13ec172827f1842 0x20b450481ed0b0e) (w 0x164c36a86430422 0x20643f1810302da 0x1cc4235880d03aa 0x20cc006803b08da)) (q (w 0x11b4081873083e3 0x161c0f642058076 0x7c410282e31412 0x2034236873103aa) (w 0x164c36a864308d6 0x20cc3f188190076 0x185c06c87b483e3 0x7b42c384fb05ca))) (q (q (w 0x1fb46828a351412 0x1b542ff86430422 0x8d4081816d0b26 0x11b439881d503e2) (w 0x206401d846b101a 0x66c419800d0fc6 0x11ac406846d0e62 0xcb4434400d8076)) (q (w 0x33406881668077 0x5bc2418156819b 0x185c6278c2883db 0xc0418e830b1516) (w 0xcb413f80d901c2 0x2ddc172828511b6 0x20b432185ff0bc2 0x84408588350fda)))) (q (q (q (w 0x75405382bf058e 0x20cc00687ff0f6a 0x816185854283e3 0x236c63180d901c2) (w 0x190c2f082e5050a 0x20b43da80a7058e 0x42c41a81d50fda 0x340f887ff0f3a)) (q (w 0xb1c48540a79066 0x1f2c111c7b503e3 0x7544198835014e 0x89629e896e814f) (w 0x75406a82db0f69 0x20d40ea8222846b 0xbf40b742239066 0xe45a6416982d2))) (q (q (w 0x7cc132897e8073 0xbac23881c50072 0x29c39882230f96 0x27643ea870e8073) (w 0xc2c6514265810e 0x1b043ab8a65063a 0x276416388db10d6 0x17843218211105a)) (q (w 0x1644364884f0daa 0x1ed40ea80f90ffe 0x4e2135c80d106a 0x3c40db826b04ca) (w 0x1b4c27f88830ea2 0xe440685910f6a 0x343ff883505d6 0x1f2c05387311066)))))))))) (q (q (q (q (q (w 0x67c15440398446 0x9dc35584e50616 0x5bc4dc821b0912 0x1d4412b82690be2) (w 0x20b427f803503d6 0x186c365879d03aa 0x164436988830daa 0x12544674265906a)) (q (w 0x272403885c884d7 0x99444e82c7173e 0x190c42787b509fe 0x27642c886d50d92) (w 0x1e7411180a703aa 0x1ffc41988350072 0x2e7a132c80d001a 0x213c4e485c9096a))) (q (q (w 0x13fc44e82c70c86 0x16443da86d50d92 0x29c0ea82650042 0x203441a80390f3a) (w 0x99600687ff1066 0x1ed407884ff0ea1 0x20cc00687ff106a 0x203413280a70e62)) (q (w 0x9b624a8a2e84cb 0x63c0db875113b2 0x3441a880d04ca 0x1f2c05387311066) (w 0x146c3a8400d8446 0x1b542f088db063e 0x7ac13485f10b26 0xd40e2883503aa)))) (q (q (q (w 0x1d4418f8a92806b 0x20d401a8b870946 0x2aa411a403588e2 0x3c43a8831f0be2) (w 0xe400687b5006a 0x29c39882230f96 0xe2a006c833106a 0x6a41b0403587be)) (q (w 0xc4c41a40398632 0xb1c2888bc0814f 0x88e078864483d7 0xb1c0d280df11e9) (w 0x235420585b6846b 0x36c023886d19da 0x2cac24b864f0052 0x24bc1ae888511ea))) (q (q (w 0x8d42cb82c71182 0x2cb211ac3190672 0x16443d84265833a 0x1b4c44182b085fb) (w 0xac624a894b0b1a 0x2fca1fdc4b314b9 0x129404e44138936 0xa4c054409d879a)) (q (w 0x105e2508bf28527 0x107e08e811b0d39 0x3402224c5dd0f49 0x13e4265844b8866) (w 0x414360444d89e6 0x3b4209445d898e 0x104e235844d12c6 0x113637d80771719))))) (q (q (q (q (w 0x71438c80731719 0x1ce14a87850f56 0x150a240c8d709c1 0x26946214483859a) (w 0x65439c4485836e 0xc9c2b5883e89b3 0x2c5c1b744ff864a 0xb0c22687aa8a23)) (q (w 0x1ec43ac82951556 0x1e9c4528412889b 0x15ae45081388a37 0x274a2efc4890bbd) (w 0xd2c081812d15ae 0x185654a84648be3 0x2e5a322c8eb1521 0x6ac37d46a58d9a))) (q (q (w 0xa4e21082928efb 0x108603780690b9d 0x1c6245dcc87089d 0x165c46148c18336) (w 0x68e0d18aea919f 0x1e7a46ac49b0895 0x1fac3f047af8f5e 0x10dc24f8bf291af)) (q (w 0x252c47284d907da 0x1bea21bc4890846 0x108c4728437033e 0x104a21bc94b0912) (w 0x10de21b87a709da 0x108c46a8abb0f4d 0x252c21b87a50912 0x13b6208884c886f)))) (w 0x249221bc4370f61 0xd2c081859115ae 0x11ab 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1176501089039917271056484411686916),(4,15638249513),(5,12886237208),(6,17047003262),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,1013430327178879126),(25,990910675210543237),(26,1459221260285812740),(27,25233924197),(28,11806479192864883712017),(29,170437120532502),(34,10551960982613844508679),(36,68009198625294443101831325),(39,7969822190145161560199),(40,7969822193993922060423),(45,968375085223272584),(46,122060287959175),(47,1071984270166900942),(51,10330568516987066195975),(57,49186101355382082061759994009840156689),(61,59489890207579535826670932934751617040),(78,68009641239055373968752773),(79,11806353092076257116189),(80,7424248318090267605799171332358214),(83,1143983578947231797),(85,106397573658627413568126984),(86,4464607518428148318249),(87,38387859353240412939878429),(88,1441221704109490201),(92,7674552683927042113669),(100,1338760365869130634451910846971913),(101,124824616366432827151122451),(102,6936696433976968110220),(103,1144037465621381325),(110,1002816059063645395572853194758),(115,1697926886896361537),(118,123709555318944),(127,3468379716618840866835),(132,423386195876323335),(135,14648255077280830210052),(138,123615875086324775648419849),(162,175926223011865),(165,262466865186185465618499870747),(169,544992735355478066),(170,544995482657988640),(176,703187724824897537175839735820),(177,170434436784178),(180,66498004403236016451911820),(182,544992731664162823),(194,8302034751047790502041),(195,1144037465621504206),(198,47525620721578902731620965680362438670),(209,544951499508334609),(213,4612231011163414175761),(215,1261043631469543441),(228,51509734987502575367690101888523583492),(229,8117540257923182264381),(230,13208413748962578186278),(231,59488632185676933159020274686785429511),(243,10773348923201055662084),(244,6004316231099598000573751083728900),(245,463926290983329833),(246,465521675725580317569332691084),(247,126457663250566),(248,563016478237302820),(249,11544076420),(255,2150190453584585897409895756611588),(258,20771337532983820851159295846537904132),(262,95668787273862),(263,126455515504774),(267,1585320401323089945),(272,8296352310013454361379438493581316),(273,123708212748441),(274,10921017453581997211673),(279,70124818818631641123307656),(282,38388006936200201871032349),(288,1769972931565568044),(292,124830151204862002941583385),(295,13209409045030117236743),(296,864780748921446502),(297,12987079838376689066064),(298,102266259734690),(306,1441187619047546897),(307,1067459227310989472),(309,1585335794821480477),(310,4612231007314922176541),(317,140202833731774),(320,170427658133519),(322,169328347742228),(325,126941269622481847775969294),(326,1071986467646464175),(329,16040190086),(332,14610298719827592028177),(333,175926222905361),(340,32038895664264827462058000),(343,869296994543485073),(344,4612231007314452578333),(347,1787965337627713540),(354,11806353092076257017881),(379,8486502191785355886726),(380,130870721258093759498174490),(382,3080244),(383,1697926886695034945),(386,572025880273731649),(394,11806208965891655467037),(401,76772988196521107033227289),(402,869298643609600157),(404,1540298698834763846),(409,10939588632),(425,105565935583399),(426,17047216301),(428,391848905266298909),(442,80273342496835),(443,1612355194233610310),(444,188022797295683),(447,887298196832829572),(448,896305396087570564),(450,13134644787616005505101),(452,1603336999258103813),(453,1459221259950268420),(455,13691822212),(463,108210962388052657274740804),(464,262474421489161483201370275844),(468,117661570228358),(469,15906472108),(471,13209201878897367883817),(476,544992731664162836),(481,11806479192865823432736),(483,15053020595190753755202),(485,923326993851793540),(487,14020088513049668362285),(488,932334193106534532),(490,846840451219166216171825692679),(491,986377388634980484),(492,940899717311947450200185339941),(493,123709890871459),(496,1477237858623922246),(498,563016480854646813),(509,38388006895682650913603616),(514,2150170653798176453410861072367660),(516,68629144009654251201440942259461283910),(519,56630687637529),(521,123709487841332),(522,62569032400989367489888392),(523,1013431426824650804),(527,968358042658701364),(528,1787965337627672585),(536,262472305868950137102397882384),(539,14832771124),(543,17614096554156082120614521895129235460),(547,1148540514956050595),(548,14362337332),(549,123709689569332),(550,10921621015655784808489),(554,515045322516465976012119834758),(556,1540298698364862486),(558,572023680042459161),(561,126457864577158),(572,1585320401323032655),(573,20937876489859058136802284616439480328),(575,15495837029652341907482),(576,37783433305411993916276796),(577,262463237486290336104581316612),(578,77076142272404161106780313),(588,262472305979671133941301526556),(607,188022595969049),(620,85768416952353),(622,4686036011203483730014),(627,15827743316089871400992),(630,1148536666665394383),(639,70126220802709189689622685),(641,107598382910851810972704773),(646,11437481281890053242930),(648,93698872310119710633377814),(649,1612349146651205719),(650,2231322579063310801896093310566414),(653,968358038967156788),(656,707147064107106356),(658,1148544911861424294),(672,140203303641295),(673,262463237744544753136515039236),(678,7969862735736215904406),(679,122060220342422),(683,1639370194458083372),(685,1648386740299874350),(689,1648378493358686254),(690,1035951624051941510),(692,1076487319165960318),(693,55616491349509744580001820),(696,1148545463832207567),(697,4464580496828504981545),(709,1878068121400131634),(718,262463237855265752723526688774),(720,1072105342360443062519039598617),(726,940906369503238031822543355964),(740,1033125766064871882756),(741,3481897),(742,1769950938648330244),(743,1787965337157812228),(744,29319919527889374464344072),(745,1751958533056086060),(746,1823994134176776196),(747,1842008532686258180),(748,69827377963105),(749,15385147558008749203476),(750,1040471),(751,995362044612575264),(752,3547445),(753,572025878663102544),(754,4464580473187863863315),(755,12618969113984703447062),(756,3481873),(757,3547409),(758,126035017979635242799349786),(760,4686017981956332134408),(761,19949194611137382822494212),(764,3449113),(766,3514649),(767,3547417),(769,3318043),(770,3514653),(771,3383583),(772,3514655),(773,3547423),(774,14315123785353289572356),(775,3252517),(776,51177306242105847302383458256748167174),(778,9408812373322574774324),(779,252559716987521837668862312452),(780,30527332484809677464608790),(781,3547433),(782,126941712344346214680379418),(783,14352044320389790793794),(784,1783483730447679532),(785,1819512527466643500),(786,1842030525603495980),(787,14499618272979467206722),(792,29319919505397767626555414),(793,1391681012522254396),(796,1072164276793173001993076514857),(797,3800254476759400103943),(799,3137847),(801,3547447),(802,77077507502626044578029774),(803,14942340130748496445506),(804,1824007332880343058),(805,262462633392378466706752110620),(806,314468809833471633322033012780),(811,3547457),(812,3252549),(813,1747451636101980164),(814,3318085),(815,3209972182148117110804),(817,31435650401713008331194376),(818,31435023104301719850500104),(819,3514697),(820,124826092304153396034289690),(821,126035018123768025208995866),(822,14610298737421724516418),(823,129661795582611912733114394),(824,80273342496875),(825,140202833797270),(826,80273342496868),(827,210023767433310),(828,864771401797632064),(829,80273342496892),(830,3579082729299630071830),(832,1540282755446104086),(833,869299194305118383),(834,3514711),(836,1143994578694602878),(837,963850593599782998),(838,1035908187637710950),(839,684627416702812184),(840,1585335794821341216),(841,1008886589873487968),(844,23690420328),(845,262470492037476332793191841836),(846,80273342496820),(848,3416421),(849,1607853794636169276),(850,4686036011203349512284),(851,11363649242107861958661),(852,3383655),(853,15385147558008749203492),(854,544994385696464934),(855,31435871731111196553953302),(861,657604719426961424),(864,544992186069606422),(865,1860055372158091323),(866,126034501659974902867107860),(867,4464580475937112850464),(870,25569468520),(871,12685009052),(872,269902968788186869195566759980),(875,107601666449312979251273769),(876,126034354072493372836585513),(878,7674624745369370738828),(879,4686017987456105054233),(880,37783396461468940560269372),(883,1067474072463057044),(884,85766269542453),(886,572025878662758438),(891,51177427936563469212387987540404125700),(895,4464580491881843507222),(896,51177427936563469212387987541813526534),(900,1720444884832075841),(905,544994935452770340),(910,1860038328989499417),(911,119860593524856),(917,1711436585125765173),(921,4612235510912603635741),(922,15238406777399262322713),(926,1261037034668236822),(927,53332488675393),(933,11437481281888174194710),(937,114861087508177387602190381),(939,1860038328989302806),(941,544991083806138388),(943,14020097521897922011165),(944,1013430327178879136),(945,69827377684533),(946,8117540273316546453652),(948,13134545706772720951337),(951,1387177408666705956),(953,126455112474729),(954,238048629981209),(955,1148541615004549255),(956,1540287703248216083),(958,43525941737137813703786525),(960,13209264929842041069615),(965,170432825843765),(971,1711473419906539573),(977,544992733543440404),(983,475405548928989035172144250905),(988,4464580475937247166496),(994,11363649248705133256724),(999,4686017987456105152544),(1001,933483867128147864782155186201),(1002,193520556818449),(1003,1148547662855143593),(1005,119998505593084561080893444),(1006,2150175605558518084890695901233196),(1007,19949194611137382822518790),(1008,544992733879042077),(1009,139646433435753),(1011,80273342496888),(1013,85770296107069),(1015,1013431976714764495),(1020,10920940888539839766533),(1027,10920940892388331790341),(1031,15436030057),(1033,36573769570975876607320084),(1038,96718677692073663508422681),(1043,11363487112520941248532),(1045,210015244501051),(1047,89464532510089730620424200),(1051,175926223011872),(1052,175926223011869),(1053,1540287703718486098),(1054,29319845686869884097691656),(1055,130857454403756),(1056,1720444885033271358),(1057,210015244755038),(1058,1148524020670759074),(1059,70126220505434225585610814),(1060,68009198652320438912565405),(1061,1540284404713701401),(1062,1148536666665377990),(1063,3383639),(1064,108210298305266001851498518),(1065,3383607),(1066,2287567419519688425480),(1067,2287634973514098982932),(1068,210015244755041),(1069,3416445),(1070,37782916796576829731733536),(1071,37783433354953239219109920),(1072,51510160965148391581751650419803832326),(1073,66498963579883003948712076),(1074,207262304403481),(1075,14094708658023879393302),(1076,170428463489046),(1077,170430141284405),(1078,3383679),(1079,4686035995259021279292),(1080,15385147558008279416877),(1081,11363464594523139842073),(1082,13208364209916567396422),(1083,3137913),(1084,572023678968537113),(1085,38388007008281436214435865),(1086,13540387581146570522690),(1087,833250051756654632),(1088,977373488384573480),(1089,3514721),(1090,37781330218939061262123040),(1091,833231906056503320),(1092,115465033918161135642271766),(1093,25233924137),(1094,1720444884831944769),(1095,3137857),(1096,292766964483596310),(1097,1697904893777821703),(1098,833250047998459944),(1099,725165861937610804),(1100,3088693),(1101,96725429056282854917668884),(1102,66524010545172),(1103,107605761608481291773313029),(1104,84122639171612),(1105,3416373),(1106,725163659089150004),(1107,7895931627206777421888),(1108,725165861937872960),(1109,3449209),(1110,544971293066657824),(1111,21542936680),(1112,1148541614803321039),(1113,68010047053911997807755400),(1114,1720444883154198590),(1115,139650796069031),(1116,544988887534764061),(1117,990910679304274052),(1118,1071984266475577509),(1119,8560158546095726968968),(1120,83569393696801),(1121,563017031751532604),(1122,3468379737510031597576),(1123,1396185707835703334),(1124,1540282755445891091),(1125,65288783381671362859958405),(1126,37783433305389451108974621),(1127,572025880273715260),(1128,274854729019115366590001463342),(1129,9371914347487110922366),(1130,69827109306393),(1131,5755947167478234751005),(1132,37783433305410893599178784),(1133,169328817643556),(1134,12416385065),(1135,12618144956902162448454),(1136,170428463489062),(1137,62871706505693199774892168),(1138,4464580493531446640672),(1139,89464348029142593159110694),(1140,1396185707835727910),(1141,8486502191785355886791),(1142,1711437685778513980),(1143,13134536681430517702697),(1144,1071983719874216099),(1145,869291495843684413),(1146,19647332235247982129446932),(1147,8781695134059420057773),(1148,37783433305411993916112928),(1149,680113370842333237),(1150,69824827408437),(1151,3468379737511440990233),(1152,1261090910939324424),(1153,12101519014403300991001),(1154,1585336894333091872),(1155,10330613552982870114321),(1156,19647332235236435579551764),(1157,4612230989719984816164),(1158,99135754595085518851350553),(1160,2531609),(1161,69827109249089),(1162,92368640614409),(1163,124825649627337670324174870),(1164,314465182133603519358027825172),(1165,12987070831177568067609),(1166,7895855029175781105673),(1167,46525130010742826557751474642319720452),(1168,170430141308966),(1169,10921269704093625294886),(1171,170427859386390),(1172,12618969110135271899158),(1173,1540278906014556182),(1174,1261030437799796758),(1176,14647106646730057334788),(1177,10330415389651463372805),(1178,10920927384338228887560),(1179,118761684983831),(1180,62870636653085369849487502),(1181,126035128835757662777286697),(1182,10920927384338228887577),(1183,170428664815654),(1184,572025878662783005),(1185,1585320401457348685),(1186,69292256807205567706805693584414941220),(1187,11806479192864883712025),(1188,1441221704109490208),(1189,8121032756),(1190,130857454641328),(1191,77076142290422957662797969),(1192,1040455223477985487),(1194,1013430327178879174),(1195,869283249036984348),(1196,314470321470415540720478142508),(1197,15237479035876493942822),(1198,210015244755031),(1199,1013428677374115935),(1200,1013431976446255264),(1201,1013428677844263072),(1202,1396185707835727894),(1203,8302021240249377882269),(1204,118757188673605),(1205,4612231011163079073852),(1206,4686036011203080978492),(1207,10920940892388331913241),(1208,3088727),(1209,544992735825420358),(1210,66527366488151),(1211,1004372544281583720),(1212,4464580491881843671062),(1213,4686036011203080994878),(1214,123709958054038),(1216,17114652894),(1217,12101532540045590077457),(1218,869295893890195517),(1219,13208364209916567281702),(1220,130855843790957),(1221,886461786031288140784654999584),(1222,1148541614534877334),(1223,14362534021),(1224,544992733677633561),(1225,8322490473),(1226,1720444885033402430),(1227,1720444885033214017),(1228,544971293200875552),(1229,17114579007),(1230,544953148775759880),(1231,68727597441053),(1232,544953148775776276),(1233,170428463464473),(1235,126035128867289459990429732),(1236,1720514704021848161),(1237,7121271971551084273725),(1238,1540287703248683030),(1239,1585320401323122720),(1240,170430141087763),(1241,869296994543140880),(1242,170430141284371),(1243,170428463259667),(1244,4464580466589988847624),(1245,19932323944),(1246,9408843898520101027960),(1247,12618969118932505968662),(1248,4464575988282216144935),(1249,210015244632161),(1250,8301904129062719357064),(1251,1720545490481061935),(1252,1396163716596441095),(1254,53199119357155448965939336),(1255,1720444882952626235),(1256,1261030437799796743),(1258,25502244924),(1259,7121271967703197057160),(1260,139652338819167),(1261,208915598762076),(1262,1441187619047645213),(1263,1711436584052031547),(1264,1711436584052023325),(1265,1720444884831576111),(1266,1720444882952527919),(1267,4686017987456105152537),(1268,107598382910851807147368453),(1269,207264451731481),(1270,544992732268199961),(1271,1072164286016545038847852322857),(1272,66526963376153),(1273,569517707998561897618575900820),(1274,170427591024662),(1275,1396143375564267558),(1276,114859759342597481028755488),(1277,1711436584052072507),(1278,12101532540046328512520),(1279,1585320401457348633),(1280,13208337187768711176199),(1281,702640713217318928),(1282,13208337187768711766095),(1283,10330613552982870097937),(1284,4464580457792821968904),(1285,4611978786491584479254),(1286,1148545463832150192),(1287,13134568226422474448964),(1288,945896811412547758550583722047),(1289,519972560299795235629690440237428496515116),(1290,4464580457792821952520),(1291,140203236507838),(1292,4464580462741094080534),(1293,572025880273813598),(1294,12101532530699875459097),(1295,262463238002884740209226858500),(1296,11806488233050628382752),(1297,99135939067037552960905224),(1298,19949194611138482535448580),(1299,108312969494662),(1300,1441220604597854240),(1301,12101532540045589946385),(1302,572025880273813591),(1303,544988887534764064),(1304,175926222913568),(1305,4686036011203081019454),(1306,4464580457792821968916),(1307,3088713),(1308,544992734885740552),(1309,153933775577108),(1310,119687567288493310613225538),(1311,170427658059801),(1312,33551602663459632861003820),(1313,1148548759816642722),(1314,14905446628855839596585),(1315,981902380337037398),(1316,572025880273813601),(1317,1033125767164584837124),(1318,38387896201692564689485856),(1319,207262304223257),(1320,20871848040),(1321,4503227295194704603312754841870431),(1322,1148539963723579554),(1323,12101532542244747280389),(1324,113261375807631),(1325,170982581968993),(1327,122408425186410819356295234),(1328,12987070831177568362525),(1329,106115355779234),(1330,12618969113984703545351),(1331,1837537924649435182),(1332,933473892936733709232102383624),(1333,4685765761686911189014),(1334,1720444885033402462),(1335,1148545463831888044),(1336,66498484090639526938181777),(1337,17114341551),(1338,563016480049299507),(1339,12986944721041146568736),(1340,85771571437601),(1341,170428664791065),(1342,144296673057056455053546659013461293719558),(1343,15906414724),(1344,13208337187768913092687),(1345,193520556695584),(1346,886471457437845056170932953120),(1347,1396172513696170031),(1348,1396172512689307655),(1349,421967749342159459622477478531062644752388),(1350,539804124335290324980006101083),(1351,5679245544697083730338796531679238),(1354,1148540514956050484),(1355,4464580493531580956704),(1356,14020088513050138124341),(1357,131407076188294),(1359,981897982155816976),(1360,1585320401456799761),(1361,122607224676495),(1362,25233924199),(1363,544953148775776264),(1365,1148544911525945506),(1366,118761685573767),(1367,37783396443450693290033181),(1368,1035946675980648582),(1369,14094069146876792782888),(1370,1013430876934627488),(1371,309514329740872988338164072470),(1374,1585320400987488288),(1375,27649843304),(1376,3210026231941050900497),(1377,1540287703718486038),(1378,56826646987983072070380302455355416580),(1379,572025880273862718),(1380,14093884496543895789647),(1381,1540278906820018201),(1382,999917878961823879),(1383,1720444884026613847),(1384,1044941228771451043),(1385,3088695),(1386,2547833),(1387,67628085788694),(1388,66524614664214),(1389,169328817643540),(1390,8302034753247350628505),(1391,85222352937094),(1392,9408852908468806017232),(1393,170430141308981),(1394,12101555061892823228486),(1395,140202632265903),(1396,1013430876934512785),(1398,3210026236889658556445),(1399,140200484135007),(1400,62871706577752443885592712),(1401,8302007728900203085969),(1402,66524816048160),(1403,1013431976714305681),(1404,1697914238821498888),(1405,1387177408263856148),(1406,8120885315),(1407,544759511306770669516230901905),(1408,572024229797994543),(1409,544992734214651912),(1410,8301904132363334844569),(1411,14093884498193632993367),(1412,13909417057453517217817),(1413,7563957791726800871560),(1414,122060220711065),(1415,7895967656007152246870),(1416,7969714099905612644361),(1417,10330307299411780313096),(1418,1387177408263856153),(1420,170437120507929),(1421,118779396986059571631013892),(1422,118761685901462),(1424,170428463489049),(1425,544992735355453493),(1426,15237560097920202006581),(1427,1013402835159752844),(1428,1148544913069760719),(1429,2398355985747843219478),(1431,170432825565209),(1432,1441221704109490224),(1433,1261043631469543432),(1434,175928370536496),(1435,8560050449808729710601),(1436,1652879341253935148),(1438,1013430876934635615),(1439,1261025489527685137),(1440,11363487112521276694548),(1441,206716307038249),(1442,1261055728781828104),(1443,130857387475107),(1444,1585320401457225760),(1445,1585320401457250329),(1447,544992733677658150),(1448,1013431976446140561),(1449,1013431976445812881),(1450,119305065381912),(1451,534845713462651804549718786168),(1452,262463237744553761983627837444),(1453,963862685005815845),(1454,1008926177124515936),(1455,262470492037476332790507159556),(1456,1396172512890789910),(1457,7121298999746992775313),(1458,4464607518978239414294),(1459,170437120811061),(1460,11363649242107862130708),(1461,1387164214124421140),(1462,8302025743298779947161),(1463,1540300897388216399),(1464,14647012045846229434372),(1465,63478060952964682481413056266532012092),(1466,13909993506663498965017),(1467,1396163717401845785),(1468,1540282755446358041),(1469,17114652862),(1470,130857387474983),(1471,860254056261279797),(1472,4464580466589988847633),(1473,169334790332452),(1474,1396172513494868009),(1476,63473212974271282552515532387802103852),(1477,1261021641035620360),(1478,10921017483819036778504),(1479,8301904129062719258757),(1481,3837386685925317484566),(1482,1540282755446259737),(1483,1711437685778645084),(1484,130857387212871),(1485,103374594950228147397926934),(1486,130857454854183),(1487,188022797295635),(1488,262470492037476332793661743148),(1489,4381493223491685054086858595696774),(1490,36573843258876828470976529),(1491,544971293200875545),(1492,1013431975908999325),(1493,13134550210374361653293),(1494,126037785180420023637155881),(1496,1697904892972613657),(1497,20771337592410081520240230993746149422),(1498,176475978768422),(1499,1711437685778645052),(1500,13208422760010325221414),(1501,21104030009139818081447655068085469228),(1502,1148541615004549172),(1503,65288783381669163635449991),(1504,11363649245956354228265),(1505,126457663250575),(1506,262474118076930293647676858374),(1507,1540300898462031959),(1508,32947139744644019507281964),(1509,20771398479259925572409339057071931438),(1510,2251609936497483573855380341899308),(1511,1396172515172687913),(1512,1396185710385864745),(1513,1819512527936544812),(1514,66526292484149),(1515,1071986468787191953),(1516,13208337187768711503919),(1517,1540401503373287489),(1518,846779399837820634627183788036),(1519,66526963753025),(1520,1787976885251268612),(1521,792375319292019495444523851813),(1522,140203303690438),(1523,4464580493529634553916),(1524,1711436585125773363),(1525,119860593524860),(1526,1477237858758156356),(1527,1148544910385029229),(1528,9408915944018369855645),(1529,119860593524788),(1530,9408708765239559299225),(1531,5172598826754205389793121984086169),(1532,981897982156013608),(1533,14020088505352482988085),(1534,1387176309222187044),(1535,14905446628856040955950),(1536,6198808639032118452264),(1538,13134550211474074664996),(1539,113950666806587383521787929),(1540,3579060206902641426454),(1541,66497856775238581576958099),(1542,684626312559861784),(1543,77076142272404161777909920),(1544,2150158270771006118245676999884844),(1545,8264848494286016135264),(1546,1261055727976554521),(1547,1013398437112578076),(1548,140202632405191),(1549,544992733073539092),(1550,11363649248705133297709),(1551,1013398437112283152),(1552,10847144917140509089798),(1553,864774697848930337),(1554,11363685274753373192237),(1555,115464222261428487545389103),(1556,1261029338288168967),(1557,2251617368972795316747496375877660),(1558,1013431426018943096),(1559,12101555061892621844548),(1560,79172890468361),(1561,14093884496541143916583),(1562,252559716987521837668862337028),(1563,1013431976714281105),(1564,1148541615004549240),(1565,79168327065609),(1566,9408915964910768808070),(1567,1261055728781828116),(1568,154487222706229),(1569,58337459990954185596313753),(1570,886468435123296019597325123663),(1571,1950106470964240409),(1572,2150190453584585906418744278794244),(1573,28412966665566990771601428),(1574,1391626030229389320),(1576,1035933475532513344),(1577,999920078253678749),(1578,544983388029919252),(1579,314465182133603519358027694100),(1580,238048294379556),(1582,12986944728737727643665),(1583,2150098845719558045365482201071620),(1584,2576128490155799620174094575067180),(1585,11363757328498919055401),(1586,1148538315932745878),(1587,933473892936733709232706420761),(1588,83570937307169),(1589,10330469431197724491796),(1590,11363433067675876753413),(1591,1720444884026638401),(1592,11275280489),(1593,1144040757646008425),(1594,126451958226996),(1595,127558852305022),(1596,83571004743704),(1597,10939736169),(1598,38386863053417298377572372),(1599,12986944728737190772745),(1600,121509860581509),(1601,544958097047887892),(1602,15975119076206586167301),(1603,14027366532),(1604,1387141674538803220),(1605,36573843402994766265679897),(1606,163423802734133856290178482180),(1607,1261096408027676680),(1608,12101532531250101272584),(1609,252559717614711136174987067396),(1610,1540282755714834454),(1611,1540300897656692758),(1612,107598382924364259122389033),(1613,1387164214594281513),(1614,11363649242107862032389),(1615,2213847997219260776468),(1616,28317776302994884176878977442431526274557957783556),(1617,262474118261451777580300820486),(1618,544992183317766166),(1619,105561237299264),(1620,869299194304995481),(1621,232759023736076107084845989908),(1622,886468435123296013549608493126),(1623,227056064118871),(1624,36573732709031619754008598),(1625,32038895664264827327799312),(1626,140203236532443),(1627,1612345298226176041),(1628,4464566981082961395753),(1629,123153423343712),(1630,3210003713942310068249),(1631,1261023840260243473),(1632,1261055728781828113),(1633,8377266573155989247415624980283414),(1634,1013430876397641881),(1635,14905541226988338266156),(1636,1540401503775940673),(1637,1261055726365909000),(1638,1585320400316006429),(1639,1365185175439622160390),(1640,99143871166988698312605766),(1641,14499618259234564980780),(1643,15089733919008555704326),(1644,85770027999260),(1645,36573843402988166981034006),(1646,3456759802611396243640586916811338986385719300),(1647,12101532542244747419653),(1648,124825649627337670324174911),(1649,1540353675020132434),(1651,65288783381669162695163932),(1652,17046634583),(1653,123709958054086),(1654,20771337599837721755763337266649415684),(1655,126035017979635242799349789),(1656,65969227100266819955268136196873854997),(1657,4464598511778985189444),(1658,262470492037476332790977060868),(1659,544992733879042080),(1660,89464348029142593092001817),(1661,1261030437330010129),(1662,117659019321430),(1663,1035947775090065607),(1665,8302025743298578620569),(1666,1261025489527685125),(1667,68009752068149049088393352),(1668,1010196854899879905402200621122),(1669,2454434025279855001534227944775702),(1670,67103352950414751847989380),(1672,4686036011203483729982),(1673,89618586804285),(1674,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518951,get4 s2518951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2602487ca011511 0x12ec6374925952a 0x235625d88d4925f 0x33a26cc4d909c9) (w 0xb0c5b140cf8792 0x25fe46a87b492a7 0xeda4d2ca110b71 0x12dc21285b5080e)) (q (w 0x274e22584ee9397 0x1382500c33717cd 0x29b2508c4b7084a 0x216c43685a71856) (w 0x25b436586c905ea 0xbd62cb858d12f6 0x1e9c452847100a1 0x310a52ec2eb06ae))) (q (q (w 0x2a261758759057e 0x1aa4333842300f5 0x1b4c15e80bf109e 0x6ac2c686fb0d92) (w 0x11b43d28c750f66 0x1eac02b81230422 0x20452e87b10416 0x1a62028c2eb00a2)) (q (w 0x11b4566405798ea 0x1ec402b87d50952 0x82c02881c10df6 0xcb4654405194ba) (w 0x23e4321830105d2 0x13942c485810d3e 0x45c3d984950cfa 0x65402887a5096a)))) (q (q (q (w 0x1ce2028ca5d03ea 0x14610380511512 0x14a41968a330f65 0x934155822f06e2) (w 0x1d645fa8a890f6a 0x14404082eb0f62 0x339a02bc739036e 0x14a445f407b88e2)) (q (w 0x15c03d87a6840f 0x2041758739036e 0x204175820680af 0x6ac3d9407b80a2) (w 0x1ecc15887a4845f 0x502126c0570f62 0x13ca158c11d08da 0x1dda174c4f7086e))) (q (q (w 0x28b43da82e901da 0x9343d987a708e2 0x1ec403d82b10f4a 0x1ec203dc08105d6) (w 0x2041758207045e 0xd5c452805700a2 0x14603d81c10df6 0x11ca02bc94b0f61)) (q (w 0x11a203dc4db00a2 0x2d7a103c05900aa 0x6ec39c80d7095e 0x109437d8207017e) (w 0x1e84211842f0856 0x8be254803d0f5a 0x2dc04b8a5512fd 0x1d437d82070376))))) (q (q (q (q (w 0x125439c8a251412 0x1d643d0822f11ca 0x8be25487b1007a 0x3412126c3b90f61) (w 0x17fc126822f0206 0x8be3d885950daa 0x81c04c8a9512fd 0x1ce40dd80bf0182)) (q (w 0x139437d8423092a 0xafc1178aa109d2 0x1654369888300f6 0x14438c87b100ae) (w 0x2a3c515407b80fe 0xf43d085fd0cce 0x1b4c0d5807f80ea 0x1ec37d822f8b1a))) (q (q (w 0x15c02887190f62 0xe9c23340518f66 0x9361618bd680f7 0x286a158c8d50e31) (w 0x252c4bd44739296 0x4ce09982e88eef 0xca45fc46d0a9e 0x4c6236841f0262)) (q (w 0x1eca019c0f30065 0x252c45f84a91436 0x26342688132917f 0x4ce23688bf0f6a) (w 0x10bc0cf853d11c9 0x12243c286fb0f62 0x107c09880850106 0x12a425384d88263)))) (q (q (q (w 0x21643da84650c2a 0x1b24369886d1106 0x1ecc244894b0b1a 0x2c0a26cc13108da) (w 0x113c1c184670722 0x11b434e80eb09b2 0x119a26cc94b00c2 0x198a34ec46d00a6)) (q (w 0x119c23283910952 0x20c37d842f033e 0x184236869d09b2 0x4cc3d340839296) (w 0x1ec2041c7b10106 0x20c09887a70266 0x30421b816e8107 0x1fac14a8093036a))) (q (q (w 0x6845f389990602 0x4ce46b87388263 0x50c1768093164d 0x3cc09887a70386) (w 0x4c6099833706ae 0x62c0c1847d0299 0x188c30185d50146 0x67414d87b9062e)) (q (w 0x4cc0ac81310df6 0x182c17182cd059e 0x22bc2c786d50c86 0x843d687a1066e) (w 0x26e40ec87a88147 0xb341678543053e 0x1eb43d082e305ce 0x252c2c786d50c86)))))) (q (q (q (q (q (w 0x14044c1851a8263 0x192c30785a903d2 0x87410d829f0532 0x5643d6858305ba) (w 0x1b2c42d86d50c36 0xd042c786d30cce 0x225403b8131068e 0x28c3cf81b70286)) (q (w 0x11b404180f31296 0x3e420f80210f62 0x149c22f85c4829b 0x7d40fe87ab0ace) (w 0x1ed40a682e50307 0x1dc098832d0696 0x1b5432188950042 0x1e7c0db81430b1e))) (q (q (w 0x107c07980f90146 0x1ec44a5846d0106 0x28c0c188948263 0x107c079814301f2) (w 0x1ec44a5846d0106 0x5361a587b5065a 0x30421d8a950b85 0xcb41a587b5089a)) (q (w 0x163c36a861b112a 0x28c3cf81b70286 0x11b404180f301f2 0x1bec04987b11296) (w 0x1412049c41f0262 0x150c3d481d90aaa 0xb9c2c382cd059e 0x190c350809305c6)))) (q (q (q (w 0x22542c786d50d96 0x1eb43d081b70286 0x28c3cf80f30042 0x3e420f87b11296) (w 0x1ea2049c46d0106 0x150c19085a90aaa 0xb9c2c182cd059e 0x1b2c321885b05c6)) (q (w 0x1eb43d0858f0daa 0x1df445241319296 0xba20c1c79f0382 0x12bc34d418b89a2) (w 0x1394190842503b3 0x125466685ab11ca 0x160c0c587a7032a 0x216c44187b505ca))) (q (q (w 0xd041a3814d0c86 0x1b5436586d30696 0x50c44a858f0262 0x1e8404987390306) (w 0x28c07980210f5a 0x3e420f87b11296 0x302049c46d0106 0x1eca051c1c10586)) (q (w 0x225c39c40938126 0x98c12089e113f6 0x166424585ab0b4e 0x1e842ad86b70c4e) (w 0x4ec0c78a850f5a 0x1aa4365885b07ba 0x4c636988830d92 0x1ecc098826b1141))))) (q (q (q (q (w 0x13ec43a81cd0506 0x16c430a894b0106 0x1194254898d0f4e 0x24c23684670722) (w 0x1b4c44186c90d52 0x53624a87b28263 0x2e8c39c819509ca 0x1eac1d387d50df6)) (q (w 0x119c04187590262 0x1194254898d0f4e 0x1b4c441809308da 0x252c2ca40838f52) (w 0x21043d940838106 0x1ed41a586c910da 0x252c2c784a90106 0x4c607888b28107))) (q (q (w 0x24c236808308c9 0x3d429040838f62 0x1ce40d38a968127 0x11ca0c1c489094e) (w 0x7363d887b30952 0x1ec20f4c2c10f09 0x9ae041871911aa 0x1e9a14cc0830561)) (q (w 0x2f642db429b84d6 0x154c4ac869b053f 0x1eb43d087a909f6 0x1b2443686a90b2e) (w 0x1ec44a587b30b1a 0x15e415f80728563 0x157412684130df6 0x154415884c114da)))) (q (q (q (w 0x216c436879f172e 0x1fac18683210c36 0x25b436a86cb0d92 0x1ec43d9894b0b1a) (w 0x25443d583fd0e72 0x10dc251849b17e6 0x2522039c29b0912 0x6f40c7879f0fd6)) (q (w 0x108c37d84f1038e 0x199c1de83b700ea 0x163436a86d30cae 0x113c23083830722) (w 0x1c6414d87b300e6 0x7343d8894b0106 0x34140b685d680e7 0x13042ff818f078e))) (q (q (w 0x1ddc36a84f10992 0x9ac1a5858d0f4e 0xfac1c68d0d0186 0x1d643d687a1089e) (w 0xf744a580830e32 0x73423280f900ba 0x7363d880730f66 0x12843d384bb0305)) (q (w 0x20c38c8073039a 0x1192039c7b11296 0x1ec44a587b312ee 0x3b40c78a348307) (w 0x1ec44a580830e32 0x1cc0c180f901aa 0x28d404188c0839b 0x60c07c81cd0f4e))))))) (q (q (q (q (q (q (w 0x1ec44a580830e32 0x2fca0c1c07301aa 0x1c620e6c4cb099e 0x64451a80830206) (w 0x3543d8894b0e32 0x24a14dc0730106 0x73414d873900ba 0x1cc0c1826b0f4e)) (q (w 0x24e12d835e80e7 0x32320c1c1b1167d 0x1e9a0d8c2e7136e 0x1cc3d8846b0532) (w 0x104c0cd87a680e7 0x7360418719031e 0x19920a6c14d0e71 0x108c1c8871900ea))) (q (q (w 0x3e427781c70df6 0x26342688ceb05d2 0x1cc3da808308d6 0x9ae0e687b11296) (w 0x5b451a87df1411 0x1c643d0811f0186 0x7344a580f90f62 0xa663d881590106)) (q (w 0xf4c14dc98103dd 0x282158c0730f6a 0x1af42c686c90d52 0xff41d186470f56) (w 0xe443d482b117e6 0x1eb43d0829908d2 0xa663d880731296 0x3e40288a190f09)))) (q (q (q (w 0x1ec404187191296 0x6ec15780be8563 0x54453486fb0846 0x121c03c8595045e) (w 0x14c0288bf30f0a 0xac42348059074a 0x252c3ac829900ba 0x1ecc0418719039a)) (q (w 0x54613587a70f62 0x1bec21181bb11c5 0x1e42ca822f14d2 0x16402980510f0a) (w 0x252c02e82b108d2 0x1ec43d980830e32 0x1cc4c087b480a3 0x47a117c3c903de))) (q (q (w 0x341408fc5f30186 0x5643d0816d146a 0x163436a85ff01f2 0x14411784690e32) (w 0x7344a5808302a2 0x14613587a70f62 0x17cc37d80c315fd 0x282406a802300ea)) (q (w 0x1354081816d146a 0x12442458051152a 0x1e9c0a681590f66 0x1ec44a581cd04d6) (w 0x1ed404187190f42 0x342a028c48900e6 0x22bc162814d84b6 0x1eb43d0894b1916))))) (q (q (q (q (w 0x54604187190366 0x40c26887a70f62 0x1ed419b80830e32 0x8be028879f00e6) (w 0xb141b0833b1765 0x274a135c1b31452 0xa66117848908d6 0x16448181e90175)) (q (w 0x54202cc39100a6 0x11a407c8151866e 0x1bec028879f00b2 0x252c04187191456) (w 0x11a202cc22f0f62 0xf2403987b50536 0x1a408f41e9845e 0x3e40948d05025a))) (q (q (w 0x17fc0ac87a103d2 0x1ec44a585950daa 0xf3414c87a70366 0x1443cf80830e32) (w 0x7a60de84f0823f 0x1ce424a82990f4d 0x2ea157c7b3079a 0x1e43c282c1040e)) (q (w 0x10ec02c8a8f00c2 0x6cc03f86fb0132 0x1b4c3d385ff0cce 0x1742ca846b0daa) (w 0xabc0ac811f007a 0x252c3cf87a10f52 0x1c64028822f0f62 0x2a0c33640598106)))) (q (q (q (w 0x1e9c081815080ff 0x1c643d880510f3e 0x24942b2411f8106 0x47c235829900ba) (w 0x8bc02c80730f6a 0x47e14880a880b3 0x35e06b84210cd9 0x2dc20a8c49b082d)) (q (w 0x3bc04e42078f42 0x2c6a04ec1b9001e 0xffc656422f81c2 0x384012889c8523) (w 0x245409540259266 0x1c8406f87408533 0x1bea158c7a5055f 0x2ce2162c0df197e))) (q (q (w 0x21044d289cf050e 0xb762cb84bd159e 0xc3607d8101143d 0x17fc1b0812d053a) (w 0x222c3dc86d50cae 0x222a14ec53d0332 0xc8603c853d15f2 0x2c921d1c19d0e09)) (q (w 0x189c120837b06fa 0xfa412e85630d6e 0x2754205847704fa 0x16dc1ad88ed1532) (w 0x21b432886e50b72 0x165c31788a30bc2 0x11dc46842418626 0x16e42db827d0816)))))) (q (q (q (q (q (w 0x21b436a865706b6 0x2a641f489d50d92 0x216c18988ed0b2e 0x12845fc437b8d96) (w 0xf8c34d437d8936 0xd841ae85af04f2 0x24a21d2c9f913f6 0x1b5432180430082)) (q (w 0x2bca020c6c9109e 0x37c5894043838e 0x2dcc1f4887c8827 0x11dc2cb896d0b52) (w 0x1b5432b85970b56 0x1b2443686cb10b6 0x34444bd840b0b1e 0x1a845d585a88817))) (q (q (w 0x1b2c42d85850a6e 0x1d6220bc5810aaa 0x164c36a864310d2 0x6c220fc1030a62) (w 0x4b40958cdf0322 0x1e432185ff0cce 0x1d5436a86d30b42 0x14dc29f83910b26)) (q (w 0x1db463b8567168e 0x16c43bf841f0ee2 0x129c3b241b18206 0x7c223841f836e) (w 0x3e4180831f08ca 0xb8c46d877f01aa 0x190c2f0846d050a 0x1d5436a868b03ba)))) (q (q (q (w 0x14a429f85931646 0x1db43ac8c77058e 0x6c434783330ee2 0x6c001832d0b62) (w 0x6c642280170022 0x1394274848b0fb9 0x308417244379692 0xe1c617444785c6)) (q (w 0x188c1f085d5172e 0x16a2226c56112b2 0x117e18b835b04ba 0x114c166850d0d85) (w 0x26d44df84bd089a 0x190c001854712f6 0x199c365885b0daa 0x213c12783970da6))) (q (q (w 0x114e2c786c90d52 0x2e7c41d84410899 0x93c22983430b66 0x216c0018547072e) (w 0x1b24354884f0d96 0x11362c786d30cce 0xf845cb83e315c9 0x1b4c33386cb10b6)) (q (w 0xa1c53644538b1a 0x9443bd44739082 0x4c6238813084a3 0x290223ec5351219) (w 0xe4c60444bd8a8e 0x14061bc87da89b3 0x312a087c379021d 0x14d45c943798216))))) (q (q (q (q (w 0x146e2548a528a1b 0x27ba290cb1d13e5 0x14bc31c45658a5e 0x160e083863a8a5f) (w 0x73a14ec0790539 0x276c1d241cf8a56 0x16ce2988820874b 0x16e60cc83171a15)) (q (w 0xc745db826111b5 0x1b2c42d86d50bc2 0x166423b85aa8c07 0x265c44780b088ef) (w 0x3c00a808a8c17 0x564fb8218801f 0x1a4a10cc31f10e5 0x17230ac11b023a))) (q (q (w 0x133c3f7463989a2 0x100c2008a6c8c77 0x192e30185908807 0x17ca331c3131159) (w 0x1046828129173e 0x1b5436485ff109e 0x12d40cd8591154e 0xa1c28c45f3892a)) (q (w 0xd41de469d84fe 0x261416a46fb877e 0x11823b6c2c705c6 0xb1c47a477791d6) (w 0x1f6e25184f28efb 0x1b2432186a910a1 0x195c5f147dd8daa 0xbac1b847df8c86)))) (q (q (q (w 0x2a1c66e47eb857e 0x214608b850c8fdf 0xa1201fc03f0081 0x19ea020c8db0b3a) (w 0x9922cec11d0236 0xd2c4334873915e 0x21ce19b887290cf 0xdca43ec52b19e5)) (q (w 0x81c51e488f94c6 0x1ebc20087a10f5a 0x199c03c80ab06ae 0x11a41c883210056) (w 0x13942548c83018a 0x252c2ca86d31106 0x6cc3d880f900b2 0x174603c85d0840f))) (q (q (w 0x4560948115025d 0x9ce13983f90755 0x1a842aa8bab176d 0x56c17a43f990b6) (w 0x122c23f84e512da 0x12cc36988831156 0xbd6259847282b7 0x27fa23fc6990f61)) (q (w 0x1bc2eb46998952 0x26440b68aa7059e 0x1c643d0832d0206 0x12bc1e385c30f62) (w 0x252c21587a10f5a 0x1c6403987b50d32 0x13ac27284010106 0x11fc3d88051039a)))))))) (q (q (q (q (q (q (q (w 0xefa028c7b11296 0x1ae431384211922 0xba20b6c55b0d6e 0x4ca0e6c0ed177a) (w 0x1e9c3d887b30372 0x4ce3d8894b114a 0x26340e680f9191d 0xba6039846b0f6a)) (q (w 0x15742b385130f55 0x144e2c2838888ff 0x86a2adc39313f9 0x77e29d81df16fa) (w 0x214c427892b05c5 0xe361c6844e8d33 0x27a243cadf090d 0x14f450e409f8672))) (q (q (w 0x1b7604b86dc8d6f 0x10c244bc43d09e1 0xbfc2c848a18806 0x22960388a5685ff) (w 0x2294038839103bd 0x6cc103892c80e3 0xba43d380510f3e 0x77e041871900f2)) (q (w 0x1ecc3d280e705f9 0xe9427540e780e6 0x73623881cc840f 0x266413b827d0a31) (w 0x165436486a90d3a 0x2a944b889ac85d3 0x13841f185a68a33 0x17643d848a58922)))) (q (q (q (w 0x22ce19a85d2915f 0x2e7c1a084170a85 0x12d4658875712f2 0x32dc3d58071022e) (w 0x1443d287a908fe 0x1b5430d87a10f5a 0x199c36486a9109e 0x1e9c3d885910da6)) (q (w 0x1e9220bc7b50f0a 0x190c2ff81df17b6 0x1644364884f0daa 0x1ec43d384170f3e) (w 0x14f43d388af0f0a 0x77e3d887850f66 0xc12124c2490e31 0x27044ad43058966))) (q (q (w 0x63c24a856a882f 0x156c03084e904a6 0x14fc12488950cce 0x3e40ef82110f56) (w 0x105c468839308b6 0x216c452830502b6 0x165c36988830d96 0x25ec1a4886d160e)) (q (w 0x1b2442787ad0f42 0x1e9425987b30b1a 0x10943d887a700e6 0x2294583841711a2) (w 0xd2442d886d1106 0x1b2c36486d302b6 0x1e843d6858d12f6 0x1ecc18285970966))))) (q (q (q (q (w 0x1e9c03987a50f62 0x31d4294884682b7 0x1cc3d287b102b6 0x1c620adc34b0f4e) (w 0x16443698883042e 0x42c2f987b10f4e 0x1ec43d987a10e32 0x2f7c3cf42498f4e)) (q (w 0x1ed40ef875917ea 0x125439c824902b6 0x94e3d887b30f4e 0x16043d58bef10bd) (w 0x12d433e81950d82 0xafc5fa8739022e 0x56c3da81df0eb2 0x9243d387b10f66))) (q (q (w 0x1cfc3cf415b84a6 0x56e12987a702b6 0x77e0ad80830f49 0x1e9c0ad80510f49) (w 0x252c02c8a9680a3 0x1c64028879f0366 0x1e943d887a703be 0x27d413541df82b6)) (q (w 0x1e9a124c69b0206 0x10ac12481df095e 0x1ebc20087a10f5a 0x27e44fd864303be) (w 0x16438c81b30f66 0x1b5432b86cb10b6 0x56c3d2894b0b2a 0x1443d887a70f3e)))) (q (q (q (w 0x1460ad87a50106 0x16615f853f1419 0x136c09981cd00a1 0x20c224413380a2) (w 0x1e7a041c1330f6a 0x1c743d240e781ce 0x4ce02884a909a2 0x1ec42c886c91302)) (q (w 0x39c3da80830e32 0x293a0adc79f066e 0x14cc38c858f03fa 0x1e140ad87ab0f62) (w 0x16e20adc0830f3e 0xcb40a2c1450206 0x1c643d087ad0b86 0x1e7c02884d10106))) (q (q (w 0x1ecc36a86570f62 0x1cd43d541cd85fa 0x164436a86430d92 0x1e7c0e687b10f4a) (w 0x1d2a0e6c0830e32 0x2b1c36a8bb10c86 0x1e9408587b30b22 0x1ed419c80730f62)) (q (w 0x1c643cf87ab039a 0xa545d341cd8106 0x159c22583370af6 0x14fc07387b5196a) (w 0x20c38c815b039a 0x39e02887b10f3e 0x1eac3d88c750fa5 0x1ce42ff82c482b7)))))) (q (q (q (q (q (w 0x6fc0e386d5146a 0x62c2c98103031e 0x1ec4028894b08d6 0x134c2df418b8f6a) (w 0x54602881510ada 0x71c2948c3b1411 0x13d4521857b031e 0x1d64219856d09a6)) (q (w 0x7363d8805101ce 0x30820efc98102b5 0xf7430983a100f2 0x115c5f985cd0882) (w 0x4cc5cf875708b6 0xfc0ef84a9099a 0x1e843d68a091a0a 0x42c0a881cd00a2))) (q (q (w 0x17fc073818b0f4a 0x164c364884f0daa 0x303a01fc7b10f6a 0x15e402c855905e2) (w 0x32d42b3844b17e6 0xfc0c7815b1556 0x48c02887590b26 0x42c3d88151039a)) (q (w 0x1ed4073818b0f4a 0x1cc224403f80ae 0x20c38c403f807e 0xfac227403f807e) (w 0x1d40cb8a0880a3 0x1ce25181e880af 0x2f32041c41b1785 0x20ac5a484e904b6)))) (q (q (q (w 0x252449789e5116a 0x1b4c32b886d1106 0x6844cc86d50d92 0x165c46640e7867e) (w 0x190c30d80148267 0x134c4b0401583ee 0xb0c48e8b8c82a3 0x133456e415b852a)) (q (w 0x1fca0e6c49b0317 0x2b4c59741df8a6e 0x1b5432b814483d3 0xac456d41458b22) (w 0x48c3b38325007e 0x134c52342498602 0x10cc5234253899a 0x3b427984f70936))) (q (q (w 0xac6235876084d7 0x167c16683430bd9 0x43408985c8858b 0x221447a8b2b0052) (w 0xc1619b82c705fb 0xe862f087df11b5 0x30d220bc4d71379 0x12841c6442b868e)) (q (w 0x1ee08e807a8893 0x13fa167c2cf0905 0x296c597444b86ce 0xa14093821a88ff) (w 0x190c30d85e110c2 0x1b541a180fd020e 0x7f42c98b4f194a 0x41e18f87a281fb))))) (q (q (q (q (w 0x210a093c1bf0fb5 0x113a241cb2f0c7e 0x13d624485a50dae 0x21a4172827f1891) (w 0x125453a427f858e 0x164444c8219063e 0x156e3668bb689ff 0x156a2b5c31f0e21)) (q (w 0xb0c68345b9863e 0xc9c0f681668b9b 0x26e123809b03db 0xc745db826105b5) (w 0x25ec4d5896c8bdb 0x18fe2488bba8be7 0x13d233ec59710f5 0x1a844d386c501aa))) (q (q (w 0xc5c31244f583ba 0x1b1619f8918862f 0x1b360ee88a31289 0x1b5e36684891275) (w 0x31f238cc18f1579 0x22f441f47358332 0xa1c20384bc8e73 0xc4c4778bc08e7f)) (q (w 0x12ae2558c948e97 0xe360098c810719 0x116a3b0c31315b5 0x12021ccc1190732) (w 0xc12240c48b0b32 0x17523c2c3130342 0x30745e981190052 0xb944d882d305aa)))) (q (q (q (w 0xc32185e111c2 0xcdc5954119858e 0xb8c16782e68f3f 0xe441dd42cf8006) (w 0xc18e82048777 0x1e1c600879a840b 0x1e9e0818b328f43 0x1a9a3d4c3031789)) (q (w 0x1a9e03789331222 0x1eae32085fd0255 0x2da2353c0e10d4d 0x38403687ad989a) (w 0x18dc2fe8a3a80db 0x36421047af8432 0x1e43d647b1825a 0x186406c82048f5b))) (q (q (w 0xb1c081819b0f5a 0x8144518c9a840b 0x63c51d42058bee 0x1b4102892c8f5b) (w 0x1b616381030336 0x282a102c4a90905 0x5f40654483866e 0x76c0e485010886)) (q (w 0xc3108cf10cbe 0xb940fb8b77109e 0x32e163810b10a6 0x327a0bec61f0cb5) (w 0x30942d441918322 0x318c065465b863a 0x30643bb40cb858e 0x1ece268865f88c2))))))) (q (q (q (q (q (q (w 0x22ca3dac6570161 0x6643c347d3865e 0x1f7e2ee878c8fb7 0x1e6c24a84a91171) (w 0x118402e829a907f 0xa6e3ce8799107e 0x190c2e3803b007d 0x3e420c858f0daa)) (q (w 0x135c58e884d0ee6 0x1e643ce829b1652 0x18442a9866c8537 0x36c07188930b9e) (w 0x2b6c2d785810b32 0xb1c18f88711186 0x1b2c42d86d50bc2 0x65425a8a2e8833))) (q (q (w 0x1e643cd85af892a 0x230c1ff8328907f 0x1b24427831f0832 0xffe41f878c8653) (w 0x16443cc429b8536 0x4a406b8aa6907f 0x13ac2008103095e 0x1e543c484951236)) (q (w 0x1e6c0d38ccd0f32 0x220c1ff846d0e2e 0x20fc36a86d30bfe 0x3e42a740d78536) (w 0x190c59088690e2e 0xcb401f85910daa 0x21a214dc7990b86 0x31c41de43ff81f2)))) (q (q (q (w 0x4ec1c8838300c2 0x11b40788467089e 0x16443698667094e 0x3e40db8bf90f32) (w 0x1d945f885c0907f 0x6dc253846d01e2 0x1b543218869065a 0x1d5401f8591107e)) (q (w 0x2bc241fcbf90f32 0x2454423c1bb0586 0x18444184e90846 0x40c2c88aa70da6) (w 0x2fe441f87170336 0xa6c25484d709aa 0x1e7406b87990e6e 0x1e246578a7c81af))) (q (q (w 0x16041a388a50f2a 0x12ac22d85e705c6 0x45c3408a6508ae 0x216c36a8643096a) (w 0x220c364884f0d96 0x1e643cd85910da6 0x4aa06bc0d70f1a 0xdc214dc06f01c2)) (q (w 0x134c1be45e785e2 0x20fe27b84f90d03 0x1e3442fc10500ad 0x1be43cc878f08d6) (w 0x21ee06b88810e2e 0x55c0b38ccb0e6d 0x1d54422834f04e2 0x134045802f0b82))))) (q (q (q (q (w 0x30405e8061001e 0x32d42b3824d04e6 0x71c21e88810e2e 0x1b542ff887b0586) (w 0x1e343ce8c710b26 0x1e6406b878f08d6 0x3c5ba8792801f 0x1e3438b8c710b26)) (q (w 0x1e3c3cc846b1102 0x13da007c79d01ae 0x10f40e38ae90d02 0xbe3ce80d70f1e) (w 0xdf45fc84cd09e5 0x22e076883f0866 0x1dcc0abc10300ad 0x1c5c01786f9196a))) (q (q (w 0x1e74007808b038a 0x59e3cc80d70f1e 0x1be43c68c7110bd 0x22c0e28717005e) (w 0x35c3c7879d001e 0x159c47b42738f32 0xae402b85290ee6 0x19cc2308a5501f2)) (q (w 0x1c5c0b3827309a2 0xbc37c808b038a 0x1e3c3cc8755001e 0x1f7c007c79d01ae) (w 0x3e41a58868805f 0x2dc029846281af 0x14e04180971272 0x2fe2041c4bb01cd)))) (q (q (q (w 0x11dc1d240b79616 0x59e638858e81cf 0x3e423284a91565 0xb1c321886d05c6) (w 0xd2c01f86d50d92 0x1f820b3c46d02ce 0x9ce39b87870f42 0x2b621d2c1930469)) (q (w 0xcdc0a244618206 0x118e189803e828b 0xa342e044f78f0e 0x1084499428d8ade) (w 0xf4c26a86448d03 0x166424588f88c8b 0x1f7e2c4865a8eab 0x20fe23880f30891))) (q (q (w 0xd8454c825917f9 0xfa0aac30f02aa 0x40c4d0485f863e 0x29ec3dd487b8ff6) (w 0x45c24148858376 0xdc449181388907 0xd041a386229127 0x75c16d48958baa)) (q (w 0xd9c4c48bb69133 0x40c0d143678602 0x71c0df87030e82 0xfa45e587f28347) (w 0x16ac26484c1059a 0x165c5db88431346 0x92413a83510ffe 0x190c2f0885b10da)))))) (q (q (q (q (q (w 0x164436a86cb0d92 0xdcc19683010ffa 0x1f343fb81a306e2 0x21043ff41a3857e) (w 0x1b24254825310da 0x3b413587fd065a 0x71423887eb0b22 0x22be1968b2084d7)) (q (w 0xfc2c886d50c86 0xfa459c26b0e42 0x1e34135872108c2 0xd0465087f488c3) (w 0x94c21c80590fe6 0xb1c3e687f715ce 0x14fc22548b984ea 0x192c1a18a8b0fea))) (q (q (w 0x9d423088b90ffe 0xa415780d90492 0xc0446d8adb0ffa 0x1d9c3fb88b306de) (w 0x190c16382bf0f9a 0xfc2c886d50bc2 0x1e3413587210346 0x6fc157887a8347)) (q (w 0x1c8401f81a3031e 0xb920d1c78d04d6 0x384636426b8f56 0x125420c859084eb) (w 0x12c419484e08833 0x1b4c2a588830832 0xc24a85911186 0xc1c18b4329863e)))) (q (q (q (w 0x133424e8c36860f 0x10662cb8b88862f 0x11860cd8079154d 0x19b224ec4d50b7d) (w 0x38409285cf1692 0x133656a8b2e824b 0x2732270c1951209 0x16fe123870b1366)) (q (w 0xb920f6c24703d9 0x20ba0fdc1fb0226 0xfa42ab424783ae 0xc4c2d58a990aaf) (w 0x229c0d587408f57 0x20e2417c7bb036e 0x1f4c306487b976a 0xd3c3b3888e8c1b))) (q (q (w 0x7dc5ad8040869f 0x190c2f088e103f6 0x1fdc3c685910daa 0x1fec163832d0f9a) (w 0xd3c01f83270e82 0x8ca447c7fb0362 0x3ac3d18b0f0a52 0x2fda459c7fb01aa)) (q (w 0x6ac3f848b98a52 0x4f404384710e06 0x21a40fa80f90452 0x163c36a864311c2) (w 0x1ff444788b31172 0xd8c13882690e82 0xd3c180803f064e 0x1fec19681b106a2))))) (q (q (q (q (w 0xa0c1438b4e869f 0x1ffc1a787ea850f 0x249c07c889286c7 0x35436a86430c36) (w 0x1fd43d1858f03fa 0xdb4555830119fa 0x1e341a7876706e2 0xfc1b187ff0ff6)) (q (w 0xd8e0418590869f 0x1dbc39581dd0aad 0x216c36a85e1046e 0xebc3f945578d96) (w 0x1b54364861b0d52 0x1fd2299c5330b1e 0x14ce3c6853316f6 0x15e421183bb0a4d))) (q (q (w 0x8c4f4802b0aa2 0x2d6c5b480410b92 0x7d40fb85670fe6 0xb8c17087f5021a) (w 0x1a843338b8503f6 0x1b2c36986430bc2 0xd9467e858f0daa 0xbac3c68533065a)) (q (w 0x1fdc01f834f058e 0x1fec09185b10f9a 0xb8641787fc8047 0x8c0e087030ff6) (w 0x1fec3c6853d0f76 0xc7c24a885c86cb 0x1f5c21185510ffa 0xeee01f82bf00b2)))) (q (q (q (w 0xb82299c1b10b89 0x70438187f30a56 0x1d041dd87f50ff6 0x1eec0c788a7036e) (w 0x8e3dd802306ca 0x221438181030305 0xb1c39087ad055e 0xabc124836e855f)) (q (w 0x17fc32182c71632 0x1c842c786d50bc2 0x8440d187f1007e 0x1eec011852b057e) (w 0xabe2b387f50ade 0x1fca124c2490e41 0x108c5a542af855e 0x1714254857b05c3))) (q (q (w 0xb8625482e086cb 0x1ae21ddc19b0e41 0xecc0508aa7056e 0x1c4c0168a85075a) (w 0x1f3429b84fb10fa 0xb842bc85510b62 0x1fcc2e284a909d2 0xd9429f87f50776)) (q (w 0x190c35488831632 0x164436a86c90da6 0x68c3f8803f058e 0x1eec10882bf055e) (w 0x9220d1c0230e42 0xdc41b581bb0d9e 0x122c092424985e2 0x241c21487fd01b2))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc1248703140e 0xfc3c687210f9a 0x171425484e909ca 0x274436988830bc2) (w 0x165436a85ff0f1a 0x1e92092c5290e42 0x179a124cb19058e 0x190c1248125031e)) (q (w 0x14a439085950daa 0x71c2f341258af6 0x1e340818cfb0e06 0x1c842ca86d50bfe) (w 0x4943f8857b0a52 0x1fcc2818504824b 0x95c2c38103059e 0x49419681b11632))) (q (q (w 0x1b5436586430d42 0x1e3439087f70b2a 0x15e42a8857b0a52 0x1b4c44182e0824b) (w 0x10e412942499116 0x9262e282490fe2 0x1b543218b21007d 0x9241968cfd0b2a)) (q (w 0x56a124c78d0e42 0x2aac67e87f51376 0x4920adc78d0ece 0x496390815b0492) (w 0x33f40fe810316c9 0x4942ae85670fea 0x1c843dd81a30f1a 0x202a011c7fb0046)))) (q (q (q (w 0x49618986e90946 0x56e18f84950bb5 0x335a0d1c1f51241 0x2222033c11500ce) (w 0x456436884f0966 0x9742d4858116f1 0x92451486228493 0xd74084827901ba)) (q (w 0x1e540d289470632 0x1b542ff86570f12 0x213c46486cb10b6 0x3763cd85910d92) (w 0xdba124c9151995 0x71c21e837106ce 0x157419682490586 0x1e1c0078a6d1082))) (q (q (w 0x17fc48d878f01ba 0x21b4365885b0daa 0x164436988830d92 0x257400740dd8f36) (w 0x1644364886d0f0e 0x109c05941c78f36 0x32d43b940a5814a 0xe1c2168bf90782)) (q (w 0x19ba059c06b07ba 0x52c2208599091e 0x23c05280b30d36 0x188413d810f00d6) (w 0x9e4150832d1452 0x70c456835d0df2 0x244c3ce808b031e 0xc64530878f1102))))) (q (q (q (q (w 0x220c06e8717038e 0x195c2f5884f0cce 0x164436a86c90da6 0x1cdc3c487950f36) (w 0x296007827280d7 0x132424c40b382ce 0x16ac42180dd8982 0x1b2c364885b10da)) (q (w 0x1e243ca85970b1e 0x1b842a9815909b6 0x6e43b283010f22 0x88c1c180f10946) (w 0x52e23580b30f36 0x6e40a5808b0f39 0x2ce638846b0166 0x4a414c818f112d))) (q (q (w 0xedc03a88a08297 0x3542278383077a 0xe443cd84530296 0x32d426589550f3a) (w 0x136c3c4879508ea 0x1b2443686d50bfe 0x31c42ca86d30cce 0x25441be80b30e2e)) (q (w 0x11ac277416788d6 0x219c3ce41c78872 0x71c12ec4a909a2 0x25441be816717f2) (w 0x21b436a864308d6 0x3e463885950d92 0x1b54321825c82cf 0x31c42ca86c910da)))) (q (q (q (w 0x31ac3c3425d81f2 0x1cc1be87370086 0x11ac14c814b087a 0x1c5c06f803e8087) (w 0x15c37c414b8166 0x10cc0a5873700e6 0x1b542ff80f90086 0x2cc38b8c710b2a)) (q (w 0x71c5fc404388d6 0x10e12e804306fa 0x10c1e984cb0eed 0x25f4021c46b02ce) (w 0x21b4421879a8167 0x1e7463885950d92 0x2cc25480430ce6 0x21b44ae80a48087))) (q (q (w 0x1e343cd858f0d92 0x25743ce40a58086 0x21b4052807309a6 0x1e343cd858f0d92) (w 0x1e72039c4350086 0x17fc12440a59162 0x10c3c6858f0daa 0x123c63040b38e6e)) (q (w 0x9ec3ce896d092e 0xe41ae82a1065a 0x1e543c387a10352 0xe639b83fd0f12) (w 0x1e34219895f00d5 0x1c5c01c81c50086 0x163c36a86570166 0xe603986f90f36)))))) (q (q (q (q (q (w 0x128c039c1bf1569 0x265c3c340b38072 0x128c05980a5814a 0x163c364886d0072) (w 0xe6021878d0f36 0x1644364886d0149 0x128c021878d0f36 0x1aa039c4a300e6)) (q (w 0x10cc021878d167a 0x26043ce40a580e6 0x1b2c42d87a111da 0x131c00740b38b22) (w 0x1dcc03584a90166 0xe403980a50912 0xe6021878d0f36 0x1e1a017c043005d))) (q (q (w 0x1e6c2cb802f05fe 0x1bda039c0430f1a 0xfc06a84f702aa 0xe0c0138065089e) (w 0xe5c1db83bf05d2 0x1be465a87930ee6 0x108c21c843d17f2 0xe41be87890f2a)) (q (w 0x22c0c7802f0f0e 0x178432b80730f3a 0x199c365885b0daa 0x1e343cd85910da6) (w 0x330437c40278086 0x1ac0dc81bd0e2e 0x17fc01384ef0952 0x10c3c685910daa)))) (q (q (q (w 0xbc3c3803906fa 0x9e039879d0116 0x1e4c3b9839719c1 0x1e742e2855d0ace) (w 0xcb403584a910f2 0x1cdc3d081a506ba 0x1b5432b84710e2e 0x1e3401385910d92)) (q (w 0x2da01cc7870086 0x18448a8317037a 0xa54191827b168a 0x1b542ff84710e2e) (w 0x10c3c680270b22 0xe619680390f0e 0x1c5c01c87db0d8d 0xe63c3802708e2))) (q (q (w 0x1c5c01c87db0f71 0x31c43c3802708e2 0xbc3cd878708c6 0xbe0d08836804f) (w 0x1b5432b80270f1e 0x3c3c383130b22 0xfc013878f0bb2 0x9e2538a70801f)) (q (w 0xe62ca8a371455 0x2bb2007c00f0f35 0x3c3cc4043866e 0x19612c88da801f) (w 0x3e4035c33710d1 0x22e04987b880e7 0x24e26084c9078d 0x2964f182771771))))) (q (q (q (q (w 0x11e470804710d1 0x2ce200831301cd 0x1fea05bcce90ff5 0xbac00740e79586) (w 0x59e265871e8297 0x334a0e3c0470c2d 0x111c4348613066a 0x161638005018a)) (q (w 0x1fbc16f84431359 0x6a415342498006 0x26d45f085c90c5a 0x92434c835d06b6) (w 0xc543824f072e 0x10a124c6a9109e 0xd0443540438326 0x21b461988e084bb))) (q (q (w 0x3342139c34910a6 0x9ee33684310cb2 0x100c2af84c30811 0x76214cc86d109e) (w 0xdea0ecc4371506 0x192c66342a18672 0x7d449342af8692 0x147c61e852285bf)) (q (w 0xba629d86d685c3 0x216c36a8657040d 0x81e36988830d96 0x3a178c0230ffd) (w 0xafc00742338466 0x1c3c0d5875085ff 0xc8e1998770862f 0xd2608d811d0fcd)))) (q (q (q (w 0x2efa1b2ca9b0b8d 0xeac2bc43678382 0x206040800e86f7 0x14ba1bec4a51a05) (w 0x275c00743878d52 0x205c60d81d503ba 0x220c3ea86f48757 0x163c3d186d3063e)) (q (w 0x255a1d5c03f0756 0x203c1d5880b020e 0x18da1d5c1c5007e 0x75416c83ad89ce) (w 0x7ac00782bf0452 0x20c418f8495085e 0x207c3858809102a 0x2ab425483ab0e9a))) (q (q (w 0x1ec01f82c700ba 0x7140c783670a9a 0x47409f80d50282 0x41e083880a85b3) (w 0x14421b3c5e10509 0x1c8c0728957021a 0x174c31085ef19e2 0x1f44402876f063e)) (q (w 0xc041638b6903ba 0x1c400a8c631936 0x190c30d85e10cce 0xb1c44586d50da6) (w 0x1c60ee88090a7a 0x15642bc83ed00a1 0xfbc2b88b5c8757 0x2aac3eb80590a7e))))))) (q (q (q (q (q (q (w 0xece2b3849d0ed6 0x202c0078071007d 0x159c1d98aab1002 0x12a44c040718ed6) (w 0xcb440485370dfe 0x200403887f1022e 0x1d5a1d9c5670b82 0x9dc30b43b7822e)) (q (w 0xe440fa8b9a8777 0xf06085851d0a3e 0x11c1e9c0291495 0x66439143ed95b2) (w 0x6841d143ef8342 0x1d340d2872c8747 0x100e5288b20834b 0x126c238818b06a9))) (q (q (w 0x19d42d0803e8317 0x1f9c29e85930daa 0xf6a204c37f001e 0x9345a88ae9083a) (w 0x1d42f88688849b 0x63c35d84a909a2 0x3b412684ef0d1e 0x936250846b16da)) (q (w 0x2c3ae8d1313cd 0xdfc3f38537049a 0x2b843448a7f0cea 0x321c235838f0942) (w 0x28b2126c37f0efe 0x1a2c33d87e70a6e 0x1dea1edc675049a 0x14b41cb8c070b26)))) (q (q (q (w 0x2c20485250d1a 0x19ec1e483a903a6 0x1e0c33a824d0d16 0x2afa1d4c37f07b6) (w 0xe5c2ae87e7122e 0xafc34685790a5a 0x1a2c204810b00b2 0xea4662868f049a)) (q (w 0x19d433d83db0f06 0xdfc1f883eb07e6 0x1da401f4059871e 0xafe3bf837e849b) (w 0x199c0078b370779 0xe4436986bb0642 0xe0c29185950072 0x1a4c1bf81d3144e))) (q (q (w 0x98c154432180b2 0x14243b78cf90e96 0x178435086d9044a 0x1b5436581dd0c36) (w 0x3c445803f0072 0xe0c33883210a7e 0x16434982bf0cea 0x115201cc37f18f6)) (q (w 0xfc27f801f0376 0x164349837f0496 0x89616083c907ea 0x189c125c4770ea9) (w 0x344c36382a70c56 0x1b5432b81b31316 0x1b2435486cb10b6 0x89433c42638b1a))))) (q (q (q (q (w 0xdfc1ba867104c6 0x283c2a98c0504c2 0xe7c64386cb0d42 0xe3c27d86c90d52) (w 0x199c1c18a2b0d76 0x19d4346858d0da6 0x93400780590d26 0x1a342c686cb0d42)) (q (w 0xe0c15f8c7b0072 0xdfc3bd867506fe 0x14fc1758ad08073 0x896191800b0e2a) (w 0x19ec0b7885f003d 0xc0406a86bb0382 0x3c5e08b691306 0x1b4c2f08667044a))) (q (q (w 0xfc41fa85930daa 0xb1c3f3838f18f6 0xe438a800b0eb2 0x164349837f0706) (w 0x341456240398cea 0x66c08284b5097e 0x5be0cd83b880b3 0x94a02ac055023d)) (q (w 0x3d41c6411f89a2 0x89621e85cc81eb 0x1a0a126c43b108d 0x14ec67c425386a2) (w 0x98e2a28bc884c3 0x2342153c1991461 0x151436842bf8a8e 0x2be0c980ae85d7)))) (q (q (q (w 0x2a32052c27d0149 0x14ac050427d88ea 0xc862cb8c268143 0x72214cc39d0531) (w 0x14c422641c983b6 0xe0e001889486ff 0xb720e7c4fb039d 0x13d436b42dd878a)) (q (w 0xace159800e871b 0x3a15ac2b5001d 0xaf400742ab8556 0xe7629f800e857b) (w 0x3a160c2c1001d 0x21c00742ad855a 0x216042800e810f 0x3a113c227001d))) (q (q (w 0x82c00742098412 0x8ae115800e8417 0x3a114c229001d 0x8b400742318462) (w 0x836108820c801f 0xbb2044c2110111 0x151c0b642118422 0x26640a6835c82db)) (q (w 0x5fc1a38436829b 0x249c63181750682 0x5d60fe82c7170a 0x5fe18e8247176d) (w 0x1212116c48b135d 0x158414f42ed8296 0x8aa14fc86d0d52 0x944191814b073a)))))) (q (q (q (q (q (w 0x48c0e881d30666 0x74e62c86d483a3 0x1882128c58d0602 0x31424a85cf13c2) (w 0x2b6c0f281e307a6 0x216c36a85e111b6 0xbfc17640c58d96 0xc4c18f8679003e)) (q (w 0xf641cf43238cf6 0x1a2c2cc846d0d36 0xdd428c858b0d86 0x1b24354885b0ce2) (w 0x13ec1c286d30cce 0x14c42c686cb0d42 0x12542e443338cf6 0xea6063896b073f))) (q (q (w 0x19c41ba80c50665 0x7941d480d503c6 0x243c2f08adb11b6 0x190c36486a9058e) (w 0x14c427d858d0daa 0x1452062c67b0246 0x2f6414382810402 0xb1c19180c50f02)) (q (w 0x1b5430d8643075e 0x14c42c686c90d52 0xcce01f84fb0d26 0xdc41d4c2fb0655) (w 0xee611181c506e6 0xbfc0db84bb0be5 0x19e400f86890296 0x19ec189831f0646)))) (q (q (q (w 0x1a32191c6750a6e 0xf161c0833317ca 0x2c1c2da851b0d15 0x165c1c0851d0aba) (w 0x9f434d43db8cf6 0x19c41ba830b0646 0xfe41e883cb0072 0x1b2c3508385053e)) (q (w 0x21b456484fb0a6e 0x19ec2cb80370d92 0x136c33a83330d12 0x1b242cb829f018a) (w 0x13ec19980370d12 0x14dc33d84db0d1a 0x21b41ed40c58cea 0xf1434480370d92))) (q (q (w 0x136c33a80c5073a 0x2c17f81d0818b 0x2e9435d400b8246 0xa5417f82c10cf2) (w 0x7c18f86750a6e 0x2c06286930446 0x19ea0e8c67b0072 0x7c33a853707ca)) (q (w 0xe406286930446 0x47c675427d8016 0xdc45bf868b06aa 0x19e40a581c50772) (w 0x31434981d104fa 0x2c1c083cb0a6e 0x1aea062c0390cea 0x70400f86930356))))) (q (q (q (q (w 0x47e33d81b7038a 0xa541618b810d75 0x177a0d5c0c503ba 0x1a4c227842f033e) (w 0x74601c822301e2 0x127c2538097153d 0x2ca40d881d103da 0xc7c346836f003e)) (q (w 0x1aa422783af0602 0x1b2406a861b05d2 0xdc3ad86d50d96 0x11b406280390cf6) (w 0x297c4d240378d16 0x1afc11186931422 0x154c3118625003e 0x1dbc2b2831f0b4a))) (q (q (w 0xe34354886d1106 0x178400a86a105d2 0x1b2c36486d30c06 0x1a242cb858f0daa) (w 0xdd40ee81ab006e 0x31433d80390ce2 0x1a2c236811f058e 0x1b5c36540378cea)) (q (w 0xc4c2c78675023f 0x1a2c23680370cf2 0xde062853d0cf6 0xac1ea839f0d25) (w 0xb6c2c482cb08e2 0x2f0436b86d91276 0x6ae091867b03ba 0x186c2f0884f0cea)))) (q (q (q (w 0x163c36a86cb0d92 0x14f433d86790626 0x164a0d8c037018a 0x31429e811f823e) (w 0x7c18f84710cea 0x74633d80390446 0x186c35483af0ce9 0x9f606285910daa)) (q (w 0x149c1b7828f0419 0xe0434485691556 0xafa106c3d70796 0xa3e4d385531422) (w 0x16945b785850a09 0x2c1c16e828f097a 0x14ca147c6a105ea 0x8342b3824511e2))) (q (q (w 0x9f4346828f0d12 0xc7c18e801f036e 0x220c0d5876f0602 0x1b2c369861b0bc2) (w 0x74434985910daa 0x19c41ba884f10da 0xdc228853d0cf6 0x31433a81dd0362)) (q (w 0xfc062853d157e 0xe0428e40378fce 0x316344856718ee 0x1a3c338837519e9) (w 0x29dc1df41ab806e 0xb4412581ab084a 0x17fc50a812d0156 0x199c365885b0daa)))))))) (q (q (q (q (q (q (w 0x14dc2ca86d31106 0xdc34787e70cf6 0x92c03f40ab83ca 0xdd406c82d10842) (w 0x19ec01b868f0ce2 0x1b4c44186cb10b6 0x1b4c4418a828363 0x7463f385370b2a)) (q (w 0x6aa106c4af0355 0x220c10684e50916 0x19ec51a85950da6 0x83629b80370d1e) (w 0x14dc2ca81b103a2 0x2ae05581e50fce 0xb6c2c385a50a09 0x108403f41b185ae))) (q (q (w 0x12a40d880d914d2 0xdd427584e90916 0x1a8436a85e10ce2 0x220c34880ab0d96) (w 0x1a3c29b85950da6 0x1fe33d87e7006e 0x36421081ab0259 0x6c433681ab81c2)) (q (w 0x17fc33883750916 0x1b2c35086d50bc2 0x1b4c44186910156 0xdc34785370b2a) (w 0x1fc212867b0fce 0xdc0d5868e8157 0x6ae33883750cda 0x12bc0d5889f0419)))) (q (q (q (w 0x1fc21280ab09ca 0x178435088830d22 0x1b5436586d30bfe 0x1f9c33d85370b2a) (w 0x1d4c659407f8cea 0x1fa055c21f0436 0x1fe01b868f0336 0x1eca062c39d0189)) (q (w 0x2c434441ab88d6 0x2a9436a86570356 0x1a4c01b868f0d1a 0x19ec18987e700fe) (w 0xba405880c48357 0x165436a86cb0cae 0xc4c0d586750a6e 0xdc34787e70cf6))) (q (q (w 0x6ae03f869308d6 0x108c03a8a2305b5 0x113c2be86bb01aa 0x154417f839d15d2) (w 0x233c2ad82e90912 0x19d429b81ab0cf2 0x1fc349803908d6 0x199c36a85e10d96)) (q (w 0x1f9c33d85910da6 0xefa0d8c0370d1e 0x29b44bd80750e7e 0x13e425486bb0846) (w 0x128c0df812715d2 0xc7c18e830b003e 0x1b4c43686670362 0x1a3c33d85910d92))))) (q (q (q (q (w 0x14dc28581ab0cf2 0x1a4c01b846b0cea 0x2602093c7e700fe 0x49c34481b189a2) (w 0x176a093c07f0d26 0x113c06f831f0912 0x11ac01c80f7003e 0x14c434785930d96)) (q (w 0x1fc34981270d1a 0xe63f3867b006e 0x1aec23380f900ad 0x2ba407684f919fe) (w 0xe425181bf12ce 0x19e4093868d0a62 0x1fc349846b0356 0xe601b868f0fce))) (q (q (w 0x1a2c01b8c550d1d 0x25c1bd407f8072 0x10f411280c10526 0x1e435d824d05fe) (w 0x7c0c7819700c2 0x17fc60a81290256 0x19e408285910daa 0x1f9c01c868b00fe)) (q (w 0x2b1203fc0370d1e 0x2e542c28393070a 0x1aec61b84a908ae 0xdd408284bf00ae) (w 0xdc347867b0ce2 0x19d429b80390d16 0x1fc06f801f01c2 0x1b2c35080370d1e)))) (q (q (q (w 0x1f9c2c886c9109e 0x164462386d480ff 0x1f9c03f84a3003e 0xe434580370d1e) (w 0xdc10b868e803f 0x1a2c2c886d31106 0x1fe00f86930072 0x17fc02c819b1505)) (q (w 0x220c364884f0daa 0x16624885910da6 0x1a3c338837500fe 0xe4345867b006e) (w 0x7e3f3801f0d26 0x11dc1034039807e 0x13ac20086cb10b6 0x185a03fc6d31106))) (q (q (w 0x12e02583970536 0x3de15a82ad04a9 0x49e3fd83971729 0x23120b3c4cf02cd) (w 0x13405e41ab8952 0x143c493404d8182 0x7462c2810b1596 0xb62103c085171d)) (q (w 0x3ac01c420d8102 0x8961d987bc843f 0xc0418988a902d5 0x22a40a5814282d7) (w 0xc4c08f42458f7a 0x956112811f8a72 0x163a069c14f01a5 0x314c1a9414f8fba)))))) (w 0x127c26a83b3142e 0x27d8c8a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,6287809451250353047659524900691987),(3,1176501089039917271056484411686916),(4,15638249513),(5,10939998248),(6,17047003262),(7,8560081975006121230376),(9,119860593524869),(10,15975348769684663377956),(12,119860593524871),(14,119860593524883),(15,80273342496821),(17,140202094542912),(18,10330721645971466559493),(19,7564011834922329342097),(23,175928370536508),(24,1013430327178879126),(25,990910675546087557),(26,1459221260285812740),(27,84122438516868),(28,9798992004),(29,170437120532502),(31,52),(32,762603103169222970812085280774),(33,47833118318621),(34,10551960982613844508679),(35,170428463489031),(36,68009198625294443101831325),(37,381130707746119746003516050035947564351506),(38,7674638256168252833927),(39,7969822190145161560199),(40,990910679304741012),(41,69520577224711166858862737),(42,113262516691087),(43,544992731194376209),(44,309521583738535055180725501977),(45,968375085223272584),(46,122060287959175),(47,1071984270166900942),(50,1387141674136117293),(51,1012719580152844824450391343129),(53,170428664815638),(54,37782843027617680369983513),(56,9408879932265526206560),(57,170434436276277),(61,1040450275608043655),(63,7646777934906457516293054781685792),(64,84121834545192),(65,113945944516667357480370241),(66,84121834528808),(67,84122371432488),(68,648593671881523241),(69,96718530149646271223537696),(73,15053115179580162408514),(77,58337054090517623159799941),(78,1013422626637553797),(79,11806488217657465602077),(80,906280312266878369298641436742),(81,7674714813513627435144),(82,115465624213968196416708655),(83,1143983578947231797),(85,34714633822169376530274928229000724087436835160072),(86,4464607518428148318249),(87,4686017987456105095197),(88,1441221704109490201),(89,63144820480370397701593152072028954656),(91,17047404664),(92,7674552683927042113669),(98,8523053361275547402280),(100,1338760365869130634451910846971913),(101,8377397775155182643885397751701529),(102,6936696433976968110220),(103,139653010940109),(105,842259452048605331),(107,170434436784181),(110,314468810054909132746732879900),(115,12618536782715201241110),(118,123709555318944),(122,981903479848280197),(123,102266460979240),(126,2576165633193640812329880277819417),(127,3468379716618840866835),(131,67704310478912212856709140),(132,423386195876323335),(135,1788117074863382532),(138,15237582622516415488022),(140,1072088114281993257530836820006),(143,65286606490199487433580585),(146,995348298569588789),(147,12618536782715201241113),(152,1013396238090027144),(153,38388006895661207953637405),(162,4612231012260845723673),(165,106115288473640),(166,6490670686697011080463111577346070),(167,4464580496828504784918),(168,1148541614534811808),(169,544992735355478066),(170,7708108024104677745792057365340192),(171,66527433007121),(173,15385147560757058314260),(176,703187724824897537175839735820),(177,170434436784178),(179,1013432526134935672),(180,66498004403236016451911820),(181,4462518872524992528125962727432245),(182,446471402992809861226161444759919227248658),(183,544992736026238996),(186,58492320124122277468429808518591586345),(190,262473514794756239832709087236),(191,7708048548278898633409100779954184),(193,1261061223655587857),(194,8302034751047790502041),(195,1144037465621504206),(197,8302021227603383656601),(198,47525620721578902731620965680362438670),(200,2213847995569993334804),(209,170435510198337),(210,702645112807104545),(213,8227639708527095914504),(215,1261043631469543441),(216,140203236532439),(227,51509653805871888036842048633308332036),(228,6287809446716622969688733140688914),(229,8117540257923182264381),(230,9408852907919050023065),(231,886449697400281292996817920007),(232,103374595022301687643021337),(233,207261968801828),(236,58488567378209362450399145763029745696),(239,117655865204822),(243,10773348923201055662084),(244,207266465095705),(245,463926290983329833),(246,58337054090517623159799948),(247,126457663250566),(248,563016478237302820),(249,11544076420),(253,170427658084359),(255,2150190453584585897409895756611588),(258,1004372544281026585),(259,8301904129062719234088),(260,127005338427432),(261,127004801294376),(262,65289927228437563962351656),(263,126455515504774),(264,12886417449),(267,1585320401323089945),(268,11363757328498918924313),(271,84122639843460),(272,8296352310013454361379438493581316),(273,123708212748441),(274,1148544913605656640),(275,128105520898088),(276,6789194543930004275240),(277,8560118009300832780328),(278,1585335794821455904),(279,14499438108649850052614),(280,8560118009300832550952),(281,8560118009300698333224),(282,38388006936200201871032349),(288,93394205601230858849075253),(290,4543794588770929249411209024241704),(291,89464532510094128935411720),(292,20741505959989125066739336463031627655222048036275203713703940),(293,14020088499305101885472),(294,923344037020311688),(295,13209409045030117236743),(296,851246857006260260),(297,1148524020469530799),(298,42373828156925061191017344505804660777),(302,170430141259829),(304,10920927384338631565337),(305,4021840609816753848364),(306,1441187619047546897),(307,1067459227310989472),(309,1844845557902167146504),(310,4612231007314922176541),(313,1860056473280094255),(314,11363433067675876794373),(317,446468079780833630004434696546447553740816),(318,631417127962089159445340987488),(319,51509735027119074660960467526392889348),(320,170427658133519),(322,169328347742228),(323,544996584786927663),(325,126941269622481847775969294),(326,140203571937455),(328,108211478896886720404004943),(329,16040190086),(332,15237582630763155349583),(333,1261037034399776773),(334,299613528476544798892258172932),(336,113945944534679554886213685),(339,175926222913561),(340,32038895664264827462058000),(341,106114751782952),(342,11879702568),(343,122106193817088749860282421),(344,123709756727456),(345,106114751766568),(347,1787965337627713540),(350,106114751537192),(351,33551455035463848864268334),(352,11879456808),(354,1878070867628875802),(359,93695662009124756369096708),(367,170435509919766),(368,9408884439713376944262),(372,126038486251270416774897705),(373,32946918338680239438708780),(374,77076142236367667170844712),(376,117656200593472),(378,14093884498192760496175),(379,8486502191785355886726),(380,130870721258093759498174490),(382,2535462151402129954463010840084504),(383,12953460776),(386,37781330209931860799356952),(387,15089999660526313381934),(390,262463238002884740209696759812),(394,11806208965891655467037),(395,628920693377167965695565955169),(400,115464222261430136812830767),(402,869298643609600157),(404,37783396411919995588902941),(420,968358042658701432),(423,64684652621345415368786006),(426,17047216301),(428,391848905266298909),(433,4686017988557764313153),(434,9408875427565313441926),(435,238047824478228),(443,1612355194233610310),(444,3468379719917845553172),(446,8302003219802078027929),(447,38388007003779488404922412),(449,3910993494593413103620),(451,130881457461326684380110889),(452,1603336999258103813),(453,1459221259950268420),(454,1032507279370438803609830727721),(455,13691822212),(460,188022797295623),(462,15638257704),(464,15975173135897138208809),(465,123154966519841),(466,4686036002954126204957),(468,105016045437084),(469,8781623069317013020820),(470,11400524738399579013152),(473,1148544913606451296),(475,227055460081702),(477,252559717098202302111119622148),(480,103374595630360764525240345),(481,11806479192865823432736),(483,15053020595190753755202),(487,14020088513049668362285),(489,1365185175439756402694),(492,940899717311947450200185339941),(496,1477237858623922246),(498,563016480854646813),(502,767559396650614089233071276053),(503,123155503390753),(509,38388006895682650913603616),(511,170434436251701),(513,544992733677658137),(514,2150170653798176453410861072367660),(517,21104030033899525819814915468903825468),(519,56630687637529),(521,10330415388002196004872),(522,62569032400989367489888392),(523,1148540514956050552),(524,7748194943147648823083879971110956),(527,65289558293558289063157908),(528,1787965337627672585),(533,252559717614711136174987091972),(536,262472305868950137102397882384),(539,58488567378209363114481932416573603872),(543,17614096554156082120614521895129235460),(547,93702598165043754723098630),(548,1013428677172691077),(549,70126220802709190293602461),(553,4686036011203080855622),(556,1540298698364862486),(558,572023680042459161),(559,114859759342613973703311405),(560,544988883977445398),(569,1720444885033271343),(571,1711436584253612092),(572,1585320401323032655),(573,20937876489859058136802284616439480328),(574,12101528030948404568089),(575,572025878662783001),(576,4612122919274396909628),(577,562997786539630624),(578,77076142272404161106780313),(579,8191345281051787452550),(588,262472305979671133941301526556),(590,140203706245335),(597,1540284404982276118),(607,188022595969049),(614,69827108970521),(620,436896997912608790),(622,4686036011203483730014),(624,1585336894333091869),(630,1148536666665394383),(640,14648255077280829849604),(646,463918593730748438),(649,1603336998251470853),(656,69521204589642911155667092),(672,140203303641295),(673,262463237744544753136515039236),(679,122060220342422),(683,113954688291365544941494313),(689,1648378493358686254),(693,5756068766864311230488),(696,1148545463832207567),(697,4464580496828504981545),(705,463898251557543943),(709,1878068121400131634),(718,968358042658701436),(726,940906369503238031822543355964),(727,563016480385064989),(729,126452159684713),(732,38388007003777839204311069),(735,477897147109520365625875038224),(740,1033125766064871882756),(741,3481897),(743,1787965337157812228),(744,29319919527894322736472084),(745,1751958533056086060),(746,1823994134176776196),(747,1842008532686258180),(748,69827377963105),(750,1040471),(752,3547445),(753,572025878663102544),(754,4464580473187863863315),(756,3481873),(758,114859316629765052390809620),(764,3449113),(766,3514649),(767,3547417),(769,1697926886896082989),(770,3514653),(771,3383583),(772,3514655),(773,4686035992508765798425),(774,262473513872351464558688509956),(775,3252517),(776,51177306242105847302383458256748167174),(778,8265109703064537825376),(779,252559716987521837668862312452),(780,30527332484809677464608790),(781,3547433),(782,126941712344346214680379418),(783,14352044320389790793794),(784,1783483730447679532),(785,1819512527466643500),(786,1842030525603495980),(792,29319919505397767626555414),(793,1391681012522254396),(796,1148541614534877319),(797,1013430876934693071),(799,2576175538225075449395465035399212),(801,3547447),(802,1148544363515281623),(803,14942340130748496445506),(804,1824007332880343058),(806,314468809833471633322033012780),(811,3547457),(813,114859316620756203868667949),(814,3318085),(815,1148544363716608215),(817,4612230989719984799776),(818,31435023104301719850500104),(819,3514697),(820,124826092304153396034289690),(821,126035018123768025208995866),(822,14610298737421724516418),(825,140202833797270),(827,210023767433310),(830,4686036004053637832729),(832,983009018435173888415909429253),(834,3514711),(840,1585335794821341216),(844,1860034479557951510),(845,262470492037476332793191841836),(846,13208337187766832455727),(848,3416421),(849,1607853794636169276),(850,4686036011203349512284),(851,3726481021159518445573),(852,3383655),(853,15385147558008749203492),(854,544994385696464934),(855,31435871731111196553953302),(859,12101609091893540757529),(864,544992186069606422),(866,38386863053417298377703444),(867,4464580475937112850464),(870,1032508491653547823603615440937),(871,12685009052),(875,1032507279370420787559302340649),(878,7674624745370176069774),(879,4686017987456105054233),(883,1067474072463057044),(884,85766269542453),(886,572025878662758438),(891,51177427936563469212387987540404125700),(893,99143871166988697640960004),(896,51177427936563469212387987541813526534),(900,1720444884832075841),(908,1585355586030723152),(910,1860038328989499417),(911,119860593524856),(917,1711436585125765173),(921,4612235510912603635741),(922,38386863053417298377515028),(924,130857454403749),(926,1261037034668236822),(938,4612122919274396745760),(939,1860038328989302806),(943,14020097521897922011165),(944,1387177409069359124),(945,69827377684533),(946,8117540273316546453652),(950,767615918766318059631719661588),(951,1387177408666705956),(954,238048629981209),(956,1540287703248216083),(958,2398355985748044546068),(960,13209264929842041069615),(962,4612122903328927744024),(965,170432825843765),(971,1711473419906539573),(975,292766964483620886),(977,544992733543440404),(979,153935990169608),(980,17614339910880350967769306588158156806),(981,940944446718709452740103675948),(982,153942432620564),(983,37780887443026550422970388),(984,983009018435173888415909462037),(985,1148544363917934807),(986,1950128462002356249),(988,4464580475937247166496),(994,11363649248705133256724),(999,4686017987456105152544),(1001,1751958533525987372),(1002,193520556818449),(1006,13909313462567795212310),(1007,114859316620756205881958445),(1008,544992733879042077),(1009,139646433435753),(1011,80273342496888),(1020,10920940888539839766533),(1027,10920940892388331790341),(1031,15436030057),(1033,36573769570975876607320084),(1038,96718677692073663508422681),(1043,11363487112520941248532),(1045,210015244501051),(1052,175926223011869),(1053,1540287703718486098),(1054,29319845686869884097691656),(1055,123708816695429),(1056,1720444885033271358),(1057,210015244755038),(1058,1148524020670759074),(1060,68009198652320438912565405),(1061,1540284404713701401),(1062,1148536666665377990),(1063,3383639),(1064,56630687711273),(1065,3383607),(1066,2287567419519688425480),(1067,2287634973514098982932),(1068,210015244755041),(1069,3416445),(1072,51510160965148391581751650419803832326),(1073,66498963579883003948712076),(1074,207262304403481),(1076,170428463489046),(1077,170430141284405),(1078,3383679),(1079,4686035995259021279292),(1080,15385147558008279416877),(1081,544992733878886417),(1082,13208364209916567396422),(1083,3137913),(1085,292766964684996637),(1087,833250051756654632),(1089,3514721),(1091,833231906056503320),(1093,25233924137),(1094,1720444884831944769),(1096,292766964483596310),(1100,11363464594522804396052),(1101,96725429056282854917668884),(1102,66524010545172),(1105,3416373),(1106,114860939934234693262360653),(1107,7895931627206777421888),(1108,725165861937872960),(1109,3449209),(1111,170437120532505),(1112,1148541614803321039),(1114,1720444883154198590),(1115,139650796069031),(1117,990910679304274052),(1123,1396185707835703334),(1124,1540282755445891091),(1125,65288783381671362859958405),(1127,572025880273715260),(1129,9371914347487110922366),(1132,37783433305410893599178784),(1133,169328817643556),(1134,12416385065),(1135,12618144956902162448454),(1136,170428463489062),(1139,89464348029142593159110694),(1140,1396185707835727910),(1142,1711437685778513980),(1145,869291495843684413),(1149,680113370842333237),(1150,69824827408437),(1151,3468379737511440990233),(1152,1261090910939324424),(1156,19647332235236435579551764),(1157,4612230989719984816164),(1163,124825649627337670324174870),(1167,46525130010742826557751474642319720452),(1171,170427859386390),(1174,1261030437799796758),(1176,14647106646730057334788),(1178,10920927384338228887560),(1179,118761684983831),(1182,10920927384338228887577),(1183,170428664815654),(1184,572025878662783005),(1185,1585320401457348685),(1190,130857454641328),(1191,77076142290422957662797969),(1192,1040455223477985487),(1193,869299194304897169),(1195,869283249036984348),(1196,314470321470415540720478142508),(1198,210015244755031),(1201,1013428677844263072),(1202,1396185707835727894),(1203,8302021240249377882269),(1204,118757188673605),(1206,4686036011203080978492),(1207,10920940892388331913241),(1209,544992735825420358),(1210,66527366488151),(1211,1004372544281583720),(1212,4464580491881843671062),(1213,4686036011203080994878),(1214,123709958054038),(1216,17114652894),(1219,13208364209916567281702),(1223,14362534021),(1225,8322490473),(1226,1720444885033402430),(1227,1720444885033214017),(1228,544971293200875552),(1229,17114579007),(1230,544953148775759880),(1231,68727597441053),(1232,544953148775776276),(1236,1720514704021848161),(1242,170430141284371),(1243,170428463259667),(1249,210015244632161),(1250,8301904129062719357064),(1251,1720545490481061935),(1252,1396163716596441095),(1253,945885326617261420673136975940),(1255,1720444882952626235),(1258,25502244924),(1260,139652338819167),(1262,1441187619047645213),(1263,1711436584052031547),(1269,207264451731481),(1270,544992732268199961),(1272,66526963376153),(1280,544992736026566716),(1281,702640713217318928),(1282,13208337187768711766095),(1285,4611978786491584479254),(1286,1148545463832150192),(1289,519972560299795235629690440237428496515116),(1291,140203236507838),(1293,572025880273813598),(1296,11806488233050628382752),(1300,1441220604597854240),(1304,175926222913568),(1305,4686036011203081019454),(1306,4464580457792821968916),(1308,544992734885740552),(1311,170427658059801),(1314,14905446628855839596585),(1316,572025880273813601),(1318,38387896201692564689485856),(1322,1148539963723579554),(1324,113261375807631),(1328,12987070831177568362525),(1330,12618969113984703545351),(1331,1837537924649435182),(1333,4685765761686911189014),(1334,1720444885033402462),(1335,1148545463831888044),(1336,66498484090639526938181777),(1337,17114341551),(1340,85771571437601),(1343,15906414724),(1344,13208337187768913092687),(1345,193520556695584),(1347,1396172513696170031),(1349,421967749342159459622477478531062644752388),(1356,14020088513050138124341),(1361,122607224676495),(1362,25233924199),(1363,544953148775776264),(1365,1148544911525945506),(1366,118761685573767),(1367,37783396443450693290033181),(1368,1035946675980648582),(1371,309514329740872988338164072470),(1376,3210026231941050900497),(1378,56826646987983072070380302455355416580),(1379,572025880273862718),(1380,14093884496543895789647),(1381,1540278906820018201),(1387,67628085788694),(1388,66524614664214),(1389,169328817643540),(1393,170430141308981),(1395,140202632265903),(1399,140200484135007),(1402,66524816048160),(1403,1013431976714305681),(1405,1387177408263856148),(1406,8120885315),(1408,572024229797994543),(1410,8301904132363334844569),(1412,13909417057453517217817),(1413,7563957791726800871560),(1414,122060220711065),(1416,7969714099905612644361),(1418,1387177408263856153),(1422,118761685901462),(1424,170428463489049),(1425,544992735355453493),(1428,1148544913069760719),(1431,170432825565209),(1432,1441221704109490224),(1434,175928370536496),(1440,11363487112521276694548),(1441,206716307038249),(1442,1261055728781828104),(1447,544992733677658150),(1449,1013431976445812881),(1450,119305065381912),(1451,534845713462651804549718786168),(1452,262463237744553761983627837444),(1454,1008926177124515936),(1455,262470492037476332790507159556),(1456,1396172512890789910),(1459,170437120811061),(1460,11363649242107862130708),(1461,1387164214124421140),(1467,1396163717401845785),(1469,17114652862),(1473,169334790332452),(1474,1396172513494868009),(1477,1261021641035620360),(1484,130857387212871),(1486,130857454854183),(1487,188022797295635),(1488,262470492037476332793661743148),(1492,1013431975908999325),(1494,126037785180420023637155881),(1504,11363649245956354228265),(1506,262474118076930293647676858374),(1507,1540300898462031959),(1511,1396172515172687913),(1512,1396185710385864745),(1514,66526292484149),(1516,13208337187768711503919),(1518,846779399837820634627183788036),(1519,66526963753025),(1523,4464580493529634553916),(1524,1711436585125773363),(1525,119860593524860),(1526,1477237858758156356),(1533,14020088505352482988085),(1535,14905446628856040955950),(1541,66497856775238581576958099),(1542,684626312559861784),(1544,2150158270771006118245676999884844),(1545,8264848494286016135264),(1546,1261055727976554521),(1547,1013398437112578076),(1548,140202632405191),(1549,544992733073539092),(1550,11363649248705133297709),(1551,1013398437112283152),(1553,864774697848930337),(1556,1261029338288168967),(1558,1013431426018943096),(1560,79172890468361),(1563,1013431976714281105),(1564,1148541615004549240),(1567,1261055728781828116),(1568,154487222706229),(1570,886468435123296019597325123663),(1576,1035933475532513344),(1579,314465182133603519358027694100),(1582,12986944728737727643665),(1583,2150098845719558045365482201071620),(1585,11363757328498919055401),(1586,1148538315932745878),(1587,933473892936733709232706420761),(1588,83570937307169),(1593,1144040757646008425),(1596,83571004743704),(1599,12986944728737190772745),(1602,15975119076206586167301),(1603,14027366532),(1604,1387141674538803220),(1609,252559717614711136174987067396),(1611,1540300897656692758),(1612,107598382924364259122389033),(1613,1387164214594281513),(1614,11363649242107862032389),(1615,2213847997219260776468),(1617,262474118261451777580300820486),(1619,105561237299264),(1621,232759023736076107084845989908),(1626,140203236532443),(1628,4464566981082961395753),(1629,123153423343712),(1630,3210003713942310068249),(1633,8377266573155989247415624980283414),(1636,1540401503775940673),(1639,1365185175439622160390),(1643,15089733919008555704326),(1644,85770027999260),(1645,36573843402988166981034006),(1648,124825649627337670324174911),(1649,1540353675020132434),(1652,17046634583),(1653,123709958054086),(1654,20771337599837721755763337266649415684),(1655,126035017979635242799349789),(1656,65969227100266819955268136196873854997),(1658,262470492037476332790977060868),(1659,544992733879042080),(1666,1261025489527685125),(1668,1010196854899879905402200621122),(1672,4686036011203483729982),(1674,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e44018531029d 0x213458e8b290722 0x53e0fa827d16ba 0x9141d18a0b007d) (w 0x17141968573010a 0x185440180b90a62 0xe44208841b01f2 0x213458e856d1652)) (q (w 0x1fc440580f109ae 0x47c1ce40b98e46 0xfc3de851f1002 0x2d7432283b30ace) (w 0x1fc4405814f0172 0x95445485208173 0x185401f880b023e 0x20041e683c901ea))) (q (q (w 0x3dc2bb411f81e2 0x1ec062839d01a6 0x33da062c5b10ace 0x14840c788a90626) (w 0x321c29b811f018a 0x113c30a880114fe 0xf3425380f5007e 0x3c43b580b90792)) (q (w 0x2e639187f11016 0xe3a062c3370ef9 0x33c0c3844f0066 0x33e0a5820c8067) (w 0x317a069cb410e85 0x20460940f7821a 0x34a08fc13d0282 0x102a069c0d501e2)))) (q (q (q (w 0x14e4473414f8672 0x17741d9880c830f 0xb40158284841b 0x2b6c18581c88057) (w 0x1b542f08643113a 0xc2c644402d8b22 0x3384577845a848b 0x177440682e3065a)) (q (w 0x213c36a8643058e 0xfc404858d0d92 0x45c1068803072e 0x202410688030a62) (w 0x95665d8808841b 0xef433083d90069 0x93c1cb85d7077e 0xe406182e11006))) (q (q (w 0x1840408085026e 0x177440687d1001e 0x1aa442786cb10b6 0xc4c36986670d92) (w 0x75412a82c701a6 0x1b542f087610052 0x202c01f81f10b22 0x8343de880908a2)) (q (w 0x46460e8248801f 0x3c1ce88011006 0xb1c0f887610052 0x48c402803f0626) (w 0x178432186570d92 0x8343de85910daa 0x3e40482551016 0x190c1ce8cc91005))))) (q (q (q (q (w 0x1644364884f0daa 0xd6404820d0f7a 0x8ac0ea81f1007d 0x2024405800f006a) (w 0x190c0d1820d0f7a 0x8343de85910daa 0xe8c518400f9012 0x1ef42c886d50cae)) (q (w 0xb0414a8809041a 0x5dc3dc400f801e 0x34e1c48542806b 0xb9417183cf065e) (w 0x16242c085850886 0x1b5432188050fa2 0x1644365885b0d42 0x2024405820d0f7a))) (q (q (w 0xb341e780d28233 0xb8c1738ad70b0e 0x12a450b832d136a 0x20143e8811908ae) (w 0x1b5432185dd101a 0x213c365885b0d42 0x1ef400785910d92 0x45c404880b041a)) (q (w 0x1b543218bcf1006 0x8343de800f0b22 0x2652007c8011012 0x1082069c33d0ac2) (w 0x2f6420241198ef2 0x25642db887514da 0x141209bc59709f6 0x1a8c0bbc55503c6)))) (q (q (q (w 0x200a0d1c31d0aaa 0x1c640687bd00e2 0xaa2106c5311005 0x150c473821b00c6) (w 0xc6c184804101b6 0x326c0ee8b69002a 0xb1c2f08c9d0c36 0xbfc0a5822880c7)) (q (w 0xb945b0808503ea 0xfc16380f90c2a 0x9260678ab08437 0xecc23688011936) (w 0x75410d803f0602 0x1b5432185e105a6 0xecc40182c70b1a 0xc9210dc03f0602))) (q (q (w 0xfc58a874314e6 0x1c8c2c986d50bc2 0x86e405876b0436 0xcb44a980570e09) (w 0x8643a1864310d2 0xb1c2c686d50bc2 0x1fe460d40578206 0x2e14631838303b6)) (q (w 0x186c32182c703fa 0x44c2c686d50bc2 0x3e42368249021a 0x1c8c1d98803100a) (w 0xbfc0a5836a8433 0x8644348b61065a 0x1b5432180570e46 0xfc1d988030b1a)))))) (q (q (q (q (q (w 0x1b2202bc80b0436 0x254a10cc6d5070e 0x9a40f9421b865a 0x17041968cb883e7) (w 0x205c2b38023096a 0x66c081861884ab 0x2ab4236872f007e 0xe9c293881703ea)) (q (w 0x2d0a12ac56704aa 0x866414803f0432 0x2ac432180f916c1 0x1cbc445846d0daa) (w 0x2d0c4f58821007e 0x18c40b42699042 0x1b5459480f50e9e 0x1cbc2c6846d0b3a))) (q (q (w 0x1fa407c8461007e 0x107a07ac53d1052 0x2da43a7830101aa 0x2fac40b80631936) (w 0x11b436a8b1d0bc2 0xfc397858d058e 0x3d44f888290fd2 0x14f41348567093a)) (q (w 0x15b4276857a80c7 0x94e367825281eb 0x9a6236859d08c9 0xbda0e9c1d30b19) (w 0x1cba13ec4d10c72 0x306413e428f8806 0xdca14fc46b19d6 0x2c1215ac14b038a)))) (q (q (q (w 0x6400f42cb8296 0x1d1a166c013003a 0xb464108727162a 0xcac0c581510599) (w 0xad416580ed05f6 0x52c0e2800b090a 0x2e17f8471007e 0x1c9c38380751715)) (q (w 0x3b40e682cc8317 0x32a0e6c471038a 0x4c01c40cb84ba 0x10cc009c01d0032) (w 0xe7417f8a0d129a 0x61200cc567196a 0x2f44410401d88e2 0x3b40094185906a))) (q (q (w 0x10cc24d801285af 0x71400e80ed09e6 0x55c386401d88e2 0x258c15882d685b3) (w 0x9d456242db88d6 0xb7641d85890882 0x258c4b3837d0025 0x22dc16542e1838a)) (q (w 0xbfc0a582b50456 0x21400f42e5873a 0x3c3f8401f8102 0xcdc081814c8103) (w 0x21c11940858006 0x79c30786b2829b 0xb9e3cb882883cf 0x183421b8a810d35))))) (q (q (q (q (w 0x554348824b065e 0x1b2c42d86570786 0x1b4c44186c90d52 0x190c1638a870626) (w 0x17843b081f10052 0x92e298858d0daa 0x1d0a17bc42508f1 0x66404242fb933e)) (q (w 0x79e0f387aa810b 0x1a18dc8650b21 0xa9c11e806f00d2 0xc0a287a702ae) (w 0x206c0424157936e 0x44c10187dc847b 0x6dc46542038736 0x1b5432b8084854f))) (q (q (w 0xcce0cd872e8647 0x6fc1b882ab1091 0xc242f285ce8557 0x1ea219ec69b0cda) (w 0x280413b80470116 0x24fc0d08337166a 0x164436a86430cae 0x11c12d87a88117)) (q (w 0xcdc59a827706ba 0x4a13bc93f0342 0xd4e2b3849d0ae2 0x8c2191c3230b21) (w 0x8261ce82ad0412 0x159c1ce894d06a5 0x1f4c2f742ad85fe 0x1b5432180e507da)))) (q (q (q (w 0x39600280290b22 0xd1c1cc8b9f0c2d 0x213c43584b5076e 0x2a9c06c842a86a7) (w 0x2c840818a3f1a0a 0x190c163819b02de 0xdd62c886d50bfe 0x1b54321899b1709)) (q (w 0x1f24042872e86f7 0x2d8407c846486fb 0xe160da8a708703 0x7dc43480f70741) (w 0x190c0fd893f066e 0xd1c31040f7858e 0x762167c2cf0682 0x5402043878d22))) (q (q (w 0x163c36a85e1058e 0x76c3fc8284802b 0x2d840fe810d0706 0x7ec2f0861b170a) (w 0x33c2020c643058e 0x2c84167812b0682 0x172401642cf8206 0x1b5432182c71392)) (q (w 0x201c01643838b22 0xdbc1098250871f 0x2c8c08b832d124e 0x6b43634213852a) (w 0x5a2128c3111016 0xb1c631439f81aa 0xe9e26885c28747 0xe821d7c30b13bd))))))) (q (q (q (q (q (q (w 0x1a4467a43b38626 0x1b542ff892d1506 0x1b4c441819b045a 0x66c36a8079190a) (w 0x2c3402e8364876f 0x3e401d436588da 0x7c201dc5c308ca 0x240423443b987da)) (q (w 0x3221dfc3910762 0xee43b040c980ea 0x17545ff86f68773 0x267408080fb00de) (w 0x178432b889b146a 0x2bd2037c5950daa 0x1cc23241018626 0x164436a864308da))) (q (q (w 0x1cbc1f7824a80e7 0x216c17380730e4e 0xf0e00185910d96 0xc64530849500fd) (w 0xfa03fc6d31106 0xcb41b243198786 0x1b5407c864310d2 0x11b401f858d08ca)) (q (w 0xd963e0871b0a62 0x11b405c83e50e85 0xc6410687231016 0x21218cc45106ca) (w 0x165436a86571052 0x55a042c3190b66 0x8fc11c8531066e 0x190c32b823d0646)))) (q (q (q (w 0x2142c886d50bfe 0x5c01c40858632 0x2d7a008c01b0022 0x3641168a830d22) (w 0x80c0b7819b0536 0x220c36a85ff0206 0x1cba00bc5950da6 0x1fa00dc74f19b6)) (q (w 0x5c3e4407f835a 0xc6404287c30f82 0x2143de41578006 0x1ba43f0408582ae) (w 0xa3a0abc7c90e9e 0x5be39782d90436 0x191c35e80a10e49 0x16c43488a83045a))) (q (q (w 0x14c37940a18e52 0x1c9c050818f033e 0xddc00b421b8722 0xbb410d801786ea) (w 0x86e008839105fe 0x11a407c899b10d1 0x220c0b7821b0473 0x1b2436986430d52)) (q (w 0xbb4193858f0daa 0x4452a82ff0006 0x1cbc081801a82df 0x1b54321803b08da) (w 0x654050401b8b1e 0x8e2050c0170e22 0x11b416880a10722 0x178435488830076))))) (q (q (q (q (w 0x1b5436486d30c86 0xc0b7801b0b1e 0x249a00dc08500ae 0x11b423280f9173a) (w 0xdd4045871a8077 0x190c42d82e70076 0xc2c786d50d96 0xab41ce85670a16)) (q (w 0x1c8c321803a810b 0x1c42c881450daa 0x16c404288051016 0xe742b3850b0006) (w 0x3943b0401b8036 0x190c38d81f100fe 0xfa01dc6d50bc2 0x216407801b8036))) (q (q (w 0x7c433182590075 0xee00187290b22 0x142c03983ef0636 0x2144c98313055a) (w 0xab400d8ca70036 0x11b405c401b810a 0x267c0a287430e46 0x6c402880b00e2)) (q (w 0x142c00185b108a2 0x1caa00dc03f010a 0x2a9a038c23705d6 0x38406c830d0192) (w 0x178442d806f02aa 0x1b5436582790cae 0xc4c2c886630f72 0x22e42d81e6810b)))) (q (q (q (w 0x6c050c1b1053d 0x3dc03187c88037 0x11b4134805d0042 0x1cba064c8290036) (w 0x222c36a80c913e2 0x1f02064c0030036 0x21a41968a1700e6 0x222c36a86430702)) (q (w 0x11b423280f90036 0x7bc00480f480e7 0x1cc52a82b91302 0x6c2368b0d00ba) (w 0x260439340098022 0x6c445800906f6 0xefc1bb881a8013 0xc0cd83b718ce))) (q (q (w 0x1aa436a85ff0a7a 0x1ce00d888b0d92 0x1cc50b832d0805 0x324004801b0a7a) (w 0x208410c88168013 0x32619b83b280e7 0x222c02b86d50f7a 0x24405801b0a7a)) (q (w 0xcec1834009807e 0x191c52286c706be 0x8b45148a83078e 0x1a4436a86570a7a) (w 0x39644586d31106 0x21a419683a70011 0x3e42c786d50c86 0x6c29e80090ce6)))))) (q (q (q (q (q (w 0x11b43974009807e 0x3d607883848037 0x1ba438684890e5e 0xd743ea84e50602) (w 0x1b5436986571106 0x1f2419b81a10b22 0x4c26884a91016 0x5be00484d709aa)) (q (w 0x50c01bc0f3006d 0x21c0e0805b80b6 0x1b4c44187d50e1a 0x1cbc067814b0b22) (w 0x12a400d816f1016 0xdf200dc00909a2 0x1b5432b81231052 0x932079c01b0b22))) (q (q (w 0x1cf4553874f00c2 0xccc3ea81030e1a 0x17fc44180f31016 0x48c2c886d50da6) (w 0x4c26884a90036 0xfc00484d709aa 0x178419b83b88037 0x164436a807f0c86)) (q (w 0x2e417d40f38006 0x114400484d101e6 0x6d458540b988da 0x1cec0ca826c81e7) (w 0x1bf4160808701e6 0x164436988830faa 0x6c25480b90f7a 0x134426a84d70026)))) (q (q (q (w 0x92c01d40b98012 0x1c6c391872907de 0x134400d80030172 0xfbc080403b8012) (w 0x30a421f40b98246 0x941168a831342 0x1ef46118103147e 0x216c44187970172)) (q (w 0x1b2c36986430bfe 0xec09185910daa 0x4c1ee84d1058e 0x6c00484d709aa) (w 0x21c02d40258006 0xee236818f14f2 0x15ec1a8822706e1 0x13405e82930152))) (q (q (w 0x10ec04c824d0376 0xbfc17687d50de6 0x2a8c05f405b8022 0x21c0e08ab104a6) (w 0x1c4423680cf0296 0x139421184951406 0xab417f84a909d2 0x33c0a5803a8173)) (q (w 0x2e40ca871108da 0x1354009805b0faa 0x1b4c44184a909ae 0x9400d80090b22) (w 0x134410680568077 0xec400b405b8012 0x66c55384e9076a 0x220c36486a90206))))) (q (q (q (q (w 0xec00bc5910da6 0xc01282ad00b6 0x6e00d80090952 0x216c441815503b1) (w 0xcec19886570bc2 0x2f9c36a86cb0da6 0x1cea012c3130b2a 0x212012c025155e)) (q (w 0x6c01f403b8332 0xc045d688168037 0x4c07880f5089e 0xa5c608405b88da) (w 0x195c12889dd062a 0x1ca042c5950daa 0x18e3e4806304aa 0x16c3a7848d0109))) (q (q (w 0x6842728a830912 0x20a43ea870d00c6 0xf7426884a90e5e 0x2426b84d50026) (w 0x1b4c44186cb0006 0x18e00d853d0b2a 0x3d418086d70f7d 0xf7407280250dfa)) (q (w 0x139424484e9085e 0xb9c25486d31106 0x14f42ca86cb10b6 0x135c26a80130036) (w 0x1b1a012c46d0012 0x1c6a039c313148a 0x1ac42ab8073004a 0xf74173861f0c8e)))) (q (q (q (w 0xc26b84d50026 0x13a421286cb10b6 0x1b4c44184e50916 0x12a400d853d0b2a) (w 0xc92012c0630012 0x113c3b283f3051a 0x1ce00880f1036e 0x10dc0fb8347169d)) (q (w 0x187c35885570746 0xf7423680730e92 0x178426b84d50026 0x10942118aaf0daa) (w 0x1394245848909d2 0x14f42ca86d31106 0x21600484a90036 0x2f40268a730151))) (q (q (w 0xb0c0dd80b98132 0x9404287110de6 0x13a45578423085e 0x135c26a80130952) (w 0x1b4c44180030012 0x18c00d853d0b2a 0x90c52c86dc804b 0x129c078816910c6)) (q (w 0x1bf439d843b0132 0x4c3ea81950342 0x1c6a042c4a9031e 0x1ca042c08507de) (w 0x14625380f100a2 0x15e43a285510719 0x1d240ba87470ace 0x178432186cb032a)))))))) (q (q (q (q (q (q (q (w 0x165436988830daa 0x29e421d82c30a7a 0x1354009846d00a2 0x1ce00d800909ae) (w 0x1c4421d82c30171 0x1cc3ea81950de6 0x18c012818f010a 0x12a42ca86d31106)) (q (w 0x4c00d853d09a2 0xc00484d709aa 0x14f44f68025807e 0x96012819b0036) (w 0x2002031c3131015 0x1ef4031880b0dae 0xfc2ca86cb08da 0x1344012801b0a7a))) (q (q (w 0x14f402b40738012 0x2426880250036 0x1344012872300e6 0x14f44f680738012) (w 0x15c3de40858036 0x14f403980850332 0x2426880250036 0x152c2a387088013)) (q (w 0xda202bc083004b 0x2b2039c1b70296 0x2b242af83950afe 0x21641680f68107) (w 0xbac32e838b1395 0x1dbc5e086b503b6 0xb24395830b0aae 0x216c36a85e1046e)))) (q (q (q (w 0x199c364886d0d96 0x122c24885970da6 0x2e61898304815b 0xc4c16381030f3d) (w 0x1ec448440bf8366 0x3ec34082b681cb 0x220c541866d01ca 0x207432986550bf2)) (q (w 0xba072c1b30626 0x1e12017c6510626 0x2fe4188495017e 0x372079c3130d89) (w 0xcfc33e8a4d07d2 0x1cb43f2882518d2 0x56441885970626 0x260413e40dd817e))) (q (q (w 0x3ee26880f59162 0x122406e81019066 0x37605f880908d6 0x20cc050c4d10141) (w 0x1c2c0ce8a4c82df 0x2a4121816882eb 0x2c2c02680bd026a 0xe7c07940a98132)) (q (w 0x2f61ab82950576 0x2f402680a916ad 0x5d441883570132 0x10e42cb833f0692) (w 0x13440b38833013a 0x20c418984a9099e 0x6e4279846f0372 0x202406e804d88de))))) (q (q (q (q (w 0x20ca04cc489017e 0xc4425484d10e6a 0x2763a6872d01be 0x2a605f846b1011) (w 0x1d340d288250469 0x3d441940bd8132 0x2740548831017a 0x122405f88090132)) (q (w 0x16ec2068cec813b 0x181c4368189008a 0x36c071815d0c9e 0x64c19f8c5713ba) (w 0x48c18888250952 0x1d344188497013a 0x10f438540458132 0x8d40c781a909e2))) (q (q (w 0x11bc4128489008a 0x20c405f8809013a 0x11bc08080990e9a 0x122405f8809013a) (w 0x26618e8898808b 0x7f403c810304d5 0x11fc404409d858e 0x1a6a054c72d1062)) (q (w 0x327c42b830b068e 0x2f608183c719ae 0x16fc38f805518c9 0x6ec126805312a6) (w 0x199403080751862 0x2f41fe8425072a 0xc9c16381030b06 0xbfc3f2882504ae)))) (q (q (q (w 0x1560cd82ad103e 0x2f466b831d193d 0x30c203ac103078e 0x199205ec061049a) (w 0x160c03a8395084a 0x2f40cd82c70206 0x209402a8a55082e 0x1cb424584910fca)) (q (w 0x12543a688150a5a 0xab440f88091062 0x1143e380a91066 0x1b440a40558022) (w 0x20c402a872d104a 0x17424340559012 0x18ec21c871f12fa 0x154244846b09de))) (q (q (w 0x1b60df82da80bb 0x1cb4419820500b9 0x15602a80a11062 0x50c09e811b003d) (w 0x17602a804510fe 0x1b3453986eb1351 0x1d9429d8301064a 0x3c40db881500ba)) (q (w 0x20c424a874d16aa 0x48c24484511012 0x4402287c700aa 0x33c103821e80bb) (w 0x71416d40a188de 0x1143e380550153 0x11bc170404580ba 0x69c3d7883080ab)))))) (q (q (q (q (q (w 0x176163874d01be 0x2a8c21d80950175 0x1744044095882e 0x18cc56d405d8e5a) (w 0x129c24f80128177 0x934113894c817f 0x30c4217883c81bb 0xc7431040f38e16)) (q (w 0x60427140f58616 0x66c618842f016a 0x18a415280b58e16 0x17a434f89530ba6) (w 0x17ec2ff832d068e 0x215c180830b063a 0x20940228c9f0252 0x406081819b06ae))) (q (q (w 0xa9412c80f511b5 0x1a7c59080b5068e 0x17fc45188530bd2 0x60c2fb85f50bf6) (w 0x2d608188250e16 0x2b9c2b780dd082d 0xbfc4a98371064a 0x11a206ec0110376)) (q (w 0x9c0f68417019a 0x2114193809700a6 0x18ac05a81bb01ba 0x3642c1822f0b9e) (w 0x11408080d501c2 0xb1c17f83570fca 0x20cc156881f0336 0x2024396801108fe)))) (q (q (q (w 0x20c2013c83100ba 0x13aa029c5f702b6 0x195434f84e50166 0x17dc2fe85ff10b6) (w 0xcdc25780e480bb 0x209402284e50d22 0x25e41881b30fca 0xc4c04b87750d3d)) (q (w 0x9c40487c71062 0x14c09740278e5a 0x20240d3802700f2 0x14e3a6872d01be) (w 0x1a4434d826105d5 0x1a7c04c82450b4e 0x17fc451885b0b96 0x12b425b85f70bf6))) (q (q (w 0x165c03c85d1025e 0xc9c46e8372812f 0x6ec254883314aa 0x3cc2e880970586) (w 0x209402288310336 0x9c404872d0fca 0x14e3e3801100a6 0x1e4097805d1061)) (q (w 0x14c0d987e5008a 0x14e01388090e5a 0xe1c2a1834710a9 0x216c438869f075e) (w 0x40c49685f70bfe 0x1e406c80e1058e 0x209402288310336 0x1cb402988090fca))))) (q (q (q (q (w 0x444224027804e 0x176008832480a7 0x295204bc011129d 0x4455540998022) (w 0x12600880488167 0xaaa05ac0110895 0x4417640cd8022 0x2ec2cb816e8023)) (q (w 0x1143a680df063e 0x2ee39680271062 0x3763e3802700da 0x20cc47687b50dc9) (w 0x11423584a301f6 0x374189872d004e 0x7a013c0bb1062 0x250441840bb81d6))) (q (q (w 0x396404874d01bb 0x75421783ad11b5 0x7c04a82290e16 0x197c08d83490952) (w 0x33c1298ab1041e 0x1f1c022887f05fe 0xc7c228812316aa 0x20cc01381951062)) (q (w 0x2563a6880901ca 0xc7c04a81eb1029 0x25640f874d1062 0x1d3415680dd1065) (w 0x150a06ec8090f8e 0x1b9a047c091011e 0x3042bc813507ee 0x24d2048c1c10876)))) (q (q (q (w 0x14a047c077011e 0xdc41b9857904e2 0x1c2c0e0843b0122 0x2340a38149011e) (w 0x1f94412816102be 0x18dc30286350b96 0x4cc419831f1936 0x2360ca82c703ba)) (q (w 0x3545bd83ab00a5 0x2ca424e8013011a 0x4cc41985670166 0x11445aa881503ba) (w 0x1d340138123008a 0x37441882c71012 0xea2046c7c7012a 0x2a4046408f86aa))) (q (q (w 0x2d62046c0270f8e 0x1944071859b10e2 0x1ccc089810d0402 0x224443d8839018a) (w 0x1f944128045066e 0x20c40d682c70622 0x5ba048c08d0e9a 0x1d344128831074a)) (q (w 0x1ecc4194095811a 0x1d344128831074a 0x244404846f011a 0x21ea048c027103e) (w 0x20cc2b38311173a 0x6b44128831046a 0x244046874d1012 0x20e2048c091073a))))))) (q (q (q (q (q (q (w 0x205464d88a30ca2 0x234048874d0622 0x3a400f408d812a 0xa9a048c141027a) (w 0x24408d8349003e 0x48c05c8830812b 0x6840468159004e 0x30623680268173)) (q (w 0x9c04681b70129 0x9c09188870182 0x1bb441840958f8e 0x254163881f03fa) (w 0xd2404d8098818b 0x14429084170236 0x20cc06081b701e2 0x23401387c7018a))) (q (q (w 0x15404cc8090172 0x13204dc027011a 0x26404d87c70946 0xbf204cc027011a) (w 0x20c418981a1066e 0xb1c04681590246 0x2560138809012a 0x1dbc07c8b110155)) (q (w 0x1784350885b05c6 0x1bc437586430c36 0x178c42c834b085e 0x26e163853b03ba) (w 0x2ca4028849d0e3d 0x20ca028c46d0ace 0x11b440a80510136 0x264412804501e2)))) (q (q (q (w 0x20c4013808d036e 0x11640480950f8e 0xc4c29d86d7005d 0x9c2368831102a) (w 0xbe04a80451012 0x1f1c02689511859 0x9c017846f00aa 0x872013c099011a)) (q (w 0x27a017c1f9014a 0x37c0c840458622 0xf1c66b8caa809b 0x2b6a028c10909b2) (w 0x17d4451869911e6 0x2052046c12b0bee 0x20c418e88db03c6 0xa6c10080d91516))) (q (q (w 0xb1c12e88ff0252 0x66c08288250fca 0x1fec1cb84b50e5a 0x190c2ff85e1004e) (w 0x1cb440f81270d0e 0x25601387fb096a 0x215c1bc80ff1925 0x26625a819b020a)) (q (w 0x138c1c9849100e9 0x1a14441884b097e 0x8bc30984470c82 0x205421186a70132) (w 0x11fc0848833141a 0x41441287e5058e 0x142c25a872d0336 0xbfc01387fb1062))))) (q (q (q (q (w 0x25604a839d0f8e 0x228c04cc8530195 0x25449685f70bea 0x66c08288251062) (w 0x25601387fb0e5a 0x2052026c31f0099 0x1f9461b8c3108f6 0x1d341cb88fd0946)) (q (w 0x9c3fd8105009a 0x254404872d1062 0x30e405e81aa8137 0xe5c47e88330136) (w 0x1fec082804d0e9a 0x2544048831004e 0x2a2a04dc72d0f8e 0x38406c817704ba))) (q (q (w 0x13ec29686430d42 0x1a1c33f8201011a 0x49c47f80bd102a 0x1f945d484a91872) (w 0x23f441982c7104a 0x1343a681bf072e 0x20c401387fb020a 0x65c385843d0f8e)) (q (w 0x254404872d0136 0x2363e382ff103e 0x158c11d82890319 0x16f408786010d72) (w 0x1bc414d84bf1192 0x190c2fa86090d0a 0x2cbc1c9871d0c82 0x41447e804d0696)))) (q (q (q (w 0x20cc04dc4c70b2e 0x1fec046850b0032 0x2024418872d004e 0x122046c7c7012a) (w 0x20cc5bd80b306a2 0x13404d881f0e9a 0x1fec08288dd081e 0x2024418872d004e)) (q (w 0x12604687c7012a 0x42c55b849100a1 0x1d543fd88250fca 0x9c02483130366) (w 0x1fec41884b50e5a 0x32f2026c809004e 0x9c3fd874d034a 0x12441883130e5a))) (q (q (w 0x1cb46208b4480a3 0x23601387fb0092 0x1cb4013860b0ff5 0x12602488310626) (w 0x6f45858c391751 0xb04024883300a2 0x1846188079087a 0x126396804d011a)) (q (w 0x13601385dd0ff5 0x14616381fd0d5d 0x11cc2038943057d 0x220c073845b192e) (w 0x1b8c427886d022a 0x1f9424a875f0db6 0x9c3fd88330966 0x159c39c8232811b)))))) (q (q (q (q (q (w 0x14a04ac2ff073a 0x25c051837104de 0x108c217870b0382 0x39c427869509c6) (w 0x14e17f8095103e 0x16041ce85670b59 0x213c0738457103e 0x138c34b869510b6)) (q (w 0x14c043870b085e 0x12424a8195011a 0x9c3fd84b505fe 0x1a14377885880a7) (w 0x82c60587e6811b 0x824118898f00ba 0x234073881f073a 0x3c409c84b505fe))) (q (q (w 0x105202ec7fb036e 0xcb4385807302ca 0x2fc1fd886f033e 0x1fec17f805d0912) (w 0x4617f801080bb 0x21b408a8473057d 0x18c434a8491072e 0x1f5424088d909b2)) (q (w 0x165c25a842f033e 0x1c2c043805c80e7 0x1d34008883300e6 0x9c3fd87e500a6) (w 0x1f1c024887f0092 0x7d45cc40539062 0x18bc427875708b6 0x207c2b388151782)))) (q (q (q (w 0x9c3fd82c70a1a 0x9c3fd84b519d2 0x1ce01380b680bb 0x1fec1cb853500a1) (w 0x1740294051804e 0x14e01387fb022e 0xe6422b85130b91 0x1a843428b6b173e)) (q (w 0xb8c31e86411146 0x2cc1b78815065a 0x12d408b8051103e 0x1d340db8011058e) (w 0x1fec0398831063e 0x1f1c0248123004e 0xda028c0530602 0x120c418403781d6))) (q (q (w 0x68402880270ff6 0x22ec27c405180a2 0x11c4251820701e2 0x20243e381c510fe) (w 0xad404782ca80a7 0x2024024805d85fe 0x12400587c700a2 0x14c3e380511012)) (q (w 0x30e2029c0510092 0x1ce27984f907d6 0x14c01380430ff5 0x265c03988328087) (w 0x20c457186430de2 0x1d340dc84a30446 0x9c3fd84710086 0x14c02888090092))))) (q (q (q (q (w 0x128c03982228087 0x70c560870a80a7 0x202402480270ff6 0x72039c04300a2) (w 0x11c40e280ed1872 0x30e45a9870a811b 0x1cc1ac80ed0546 0x11c402180270ff6)) (q (w 0x144404808d0f8e 0x6e402940278092 0x13441980270e9a 0x144404804908e2) (w 0x10e1638850804f 0x236a024c3210e01 0x13616382d5199e 0x2e82028c38903fd))) (q (q (w 0x2f12029c2e30956 0x3841a94073808e 0x1b02046c0271026 0x23e1cb80271986) (w 0x20ac1a2817305f1 0x21b436a830b0592 0xb3a04ac5970d92 0x17842ff86430746)) (q (w 0x19b449883bc812f 0x294037409b82fa 0x1a6c34e8ac680df 0x2f1c22985ed12b2) (w 0x1aa442785310532 0x27e0138245072e 0x16241d78871026d 0x46411084990136)))) (q (q (q (w 0x19b41e380e101be 0xa645e38453013e 0x216c36a85e10a62 0x199c43686a90d96) (w 0x213c3bc83970da6 0x26e0138aa50d92 0x27e3fe80091069 0x243fa40a3804e)) (q (w 0x133401340ab9046 0x20d400d87fc816f 0xdba00dc0b7004e 0x177400d40b5816a) (w 0x190c1ce83c08173 0x1644364884f0daa 0x20d401388210ace 0x222a00dc01b0172))) (q (q (w 0x326205cc02703d2 0x6a05ec5450a92 0x9c04f80b98172 0x2ddc1968b7a817f) (w 0x2fc41080b9106a 0x6c44586d50c86 0x34541d7401b804e 0x243dd40b98e56)) (q (w 0x30a403a40bf8f96 0x66c25784b90d22 0x244168a3f002e 0x190c163800305e2) (w 0x1b5436988830bfe 0xdba00bc0270b22 0x1b44064075915e 0x178458a8751002e))))))))) (q (q (q (q (q (q (q (q (w 0x2405f85910daa 0x25a00bc02705e2 0x1b542f082c704ea 0x5c3f680791116) (w 0x6c1788009105a 0x203200bc027016e 0x51204bc7f10012 0x30601387f70f9a)) (q (w 0x243f6882d0289 0x6c00b80270182 0x2343644017816e 0x9c2c886d50c86) (w 0x2d41b8408d8fda 0x20340df8b77065a 0x1d441ce82ff011a 0x1b5432188230f96))) (q (q (w 0x85a046c0270b22 0x206c3ec880300b2 0x66c63f812c80b3 0x2d6082884b096a) (w 0x12a02cc22500b1 0x28fc464845b068e 0x2bdc25482c716ee 0x1d1c0c581bf0946)) (q (w 0x41432187d90f82 0x1b2442780b500b2 0x1b542ff8c15011a 0x16443698883016e) (w 0x12e013801b002e 0x4c1c983dd1589 0x260425484d308b6 0x32d400c87c30f6e)))) (q (q (q (w 0x23405a80590096 0x305425f81050536 0x1b542ff80b70036 0x1b4c44186c9109e) (w 0x12e01380170b22 0x55406c833b000d 0x1a4514835d06c2 0x66461f829b035e)) (q (w 0x12c1898105168a 0x17842ff86570036 0x1644365885b0daa 0x262003c027002e) (w 0x1b542f086c9017a 0x14f42c886cb0d42 0x5c003801b004e 0x1c0f48aa4800f))) (q (q (w 0x9c04f8017804e 0x15841a68ac68037 0x11dc26480b88097 0x1d202cc30b1056) (w 0x190c56d87ad0602 0x2a9436a85e10bfe 0x1a601380bf05fe 0x8b43488a83123d)) (q (w 0x1d44036880d0336 0x1a407080df01b2 0xbc400487ed105a 0x17fc00d8017017e) (w 0x2a9436988830daa 0x1b7a00bc027000e 0x1aa4298819900de 0x9c55286c910da))))) (q (q (q (q (w 0x2a94364886d004a 0xc0038017004e 0xe6c0e786fa8037 0x188432e85d50842) (w 0x17541cd86fa80d3 0x1a4311406f8cba 0x1aa436a85ff0a62 0x2a9436986670d92)) (q (w 0x2941a6899880d3 0x21b4354853100d2 0xc0c0138aa50d92 0x1b5432b81990162) (w 0x2a94364886d004a 0x1a606c80e1004e 0x195c034830f0161 0x6c0138aa50daa))) (q (q (w 0x2c243f48007002e 0x1c00b8027154a 0x1fdc004882c8037 0x1f3400487ec80d3) (w 0x1d401d80a280eb 0x14c400b801b00d2 0x9a00bc027000e 0x28140b6401b88ba)) (q (w 0x1b0448b869d0882 0x42c5bb81d11596 0x1aa436a86430a62 0x1de41cb86d30cce) (w 0x9c55286c9109e 0x5c57e801b0077 0x3f200bc027000e 0xc01381fd0d5a)))) (q (q (q (w 0x1a00dc0270a62 0x1ba03ac017013a 0x14c40ff8623127a 0x1b4c33386d50c36) (w 0x1e40138003154a 0x28a037c0d901c2 0x1d44036880d076e 0x2a9417880bf0012)) (q (w 0x6c03480df0006 0xa5c10e408d804e 0x186c298806f03fe 0x9c0018aa50daa) (w 0x1be06c80e100f2 0x23403783030539 0x6c03480e10006 0x2fa4169406f804e))) (q (q (w 0x91c4b7825b0146 0x1d400d806f03ae 0x1b542f0861b0a62 0x1c55286cb10b6) (w 0x6e00b8079004e 0x104c0c78ba90e9d 0x26c21880671016 0x17fc5e384b3078e)) (q (w 0xb74254842300f2 0x1784001847d07be 0x199c35b82910daa 0xddc42785310da6) (w 0x2a9436486a9072e 0x6c001803b004e 0x1cbc003c007002e 0x1b244368859002f)))))) (q (q (q (q (q (w 0x9c00487310b1e 0x1c4200dc0070e42 0x1cbc01dc06d15f6 0x1b542f0801b0e46) (w 0x1c390871b0b1e 0x1c0138c79004e 0x1b5412f836680cf 0x1be013858f0f46)) (q (w 0x271c1608c0d06bd 0x7d40ea8bc50456 0xa1417780470606 0x1ca419c87a311d2) (w 0x195c1ab8727073a 0x21b436a85e10c86 0x24398858f0d92 0xa8203ac027000e))) (q (q (w 0x31e403a40798006 0x1c390802700ce 0x17843e2872480eb 0x1d42c880070daa) (w 0xcf2033c02700ce 0xfa45f68477008e 0xd2c46d88cf07b2 0x38c2dc87251436)) (q (w 0x1b42358711063e 0x1ca4001801b0e46 0x1784321806701aa 0x199c365885b0daa) (w 0x5c2cb82730da6 0x24398858f0d92 0x1c390871b004e 0x6e003802718f2)))) (q (q (q (w 0x1cc42c786030e5d 0x31e401380070012 0x1c01387210036 0x259401a888c8037) (w 0x21b436a86430672 0xd6013858f0d92 0x2cc2033c2a10e5d 0x1642032c30f00ca)) (q (w 0x24398801b00ce 0x1c00180270e42 0x1c3b1872e8037 0x1c6411240678036) (w 0x29bc00c842304ce 0x159c5068b670aea 0x190c38d82ff073a 0x164436988830daa))) (q (q (w 0x9c00d80070e4e 0x6403387308033 0x9c00d8bd5000e 0x9c2988a488033) (w 0x1c8400487310037 0x19e0138019000e 0x1b542f080070075 0xee01385310b1e)) (q (w 0x38c06d82030ba9 0x1c001806d0e22 0x188c01385310b1e 0x1cc42cb8b010e52) (w 0x1d601380070012 0xc2c162817b05c5 0xec03a83431056 0x2439880670e46))))) (q (q (q (q (w 0x5c003871b0e42 0x1b2c36a8643058e 0x14c42c786c910da 0xd201dc0270032) (w 0x288201ac3130b2e 0x122c509869b09be 0x1062033c5971592 0xc19f80af00b2)) (q (w 0xfa4364886d0e52 0x165c54c831312da 0x1b2c42d80090e62 0xfa403380270b1e) (w 0xc4c02cc96d1532 0x21b400b80d30b2e 0x1b2c364865710b6 0xc01d858f0daa))) (q (q (w 0x1cc400c85310e52 0x1c01387210012 0x9c301858e8077 0x1d627d81a280cf) (w 0x642988067002d 0x9c39080090e62 0x344201dc03b000e 0x114c14c837f0c9a)) (q (w 0x1b244278bc7072e 0xc01385310b26 0x6401d872f0e52 0x45c0474067800e) (w 0x1b2436a864316ce 0x64298803b0b26 0x1c0338731004e 0x16046228cec80cf)))) (q (q (q (w 0x196c0f083e10afe 0x1bc0e9811110e2 0x17841cb82c7049e 0x213c365885b0daa) (w 0x1b4c33386c90d52 0xc7401385310b26 0x165c3ef88de80df 0x1bc22c865a811b)) (q (w 0x1b542f08397058e 0x1b2442786cb10b6 0x1be01385310b26 0x6401d872f00ce) (w 0x292200cc0070e52 0x2439880270a7a 0x9c00380170032 0x19e00387248077))) (q (q (w 0x11ac036856b05d1 0x14f4003858f0d96 0x19c04cc0270032 0x1c01d8723002e) (w 0x1c6c189814e8077 0x14f439480030076 0x2439880170032 0xeba01dc007004e)) (q (w 0x163c365885b015a 0x61a033c0270a7a 0x98c2c2844500a2 0x191c31f86a50cd2) (w 0x137445281710552 0x12ec1c387d50c46 0x20c033804b1466 0x1b5430d87290006))))))) (q (q (q (q (q (q (w 0x21b4365885b0d42 0x163c36988830d92 0x165c01d80190a7a 0x1c840048731002e) (w 0x1872028c007004e 0x98c16483450292 0x16e4025896d07d2 0x1b404c8711063e)) (q (w 0x163c45580510e46 0x165c01d80190a7a 0x1c840048731002e 0x12e003871b004e) (w 0x12c18980d300b1 0x1b5432b87290006 0x1b2443686cb10b6 0xec00c853d0b1e))) (q (q (w 0x2439880170b2e 0xee00380270e42 0x178401d83a3002d 0x6429e858f0daa) (w 0x25743974017804e 0x164c364886d000e 0x9c00c853d002e 0x190c5b38b7a8077)) (q (w 0x14f400b85930daa 0x1cc2025c0270032 0x1c393804b0076 0xbd403386228077) (w 0x14f42c986c910da 0xbc34d404b804e 0x114c13d807100ee 0x4da017c0270a7a)))) (q (q (q (w 0x12c01781dd0ede 0x2f1c14c84530c8e 0x216c36a85e10c36 0x21b4354884f0d96) (w 0x164c36986670d92 0xbe1cb80270a7a 0x15742c28ce30b89 0x7f41cb89870a2e)) (q (w 0x213c36a864316ce 0x5c2c986c90d52 0xec01380190a7a 0x23403b827a8097) (w 0x114c017807502fe 0x186c2cb8bc70532 0x1b2c42d86d50bc2 0x1b4c33386c9109e))) (q (q (w 0xe5c013853d0b26 0xbc0258730805f 0x6400b872f0076 0x1e00380030e52) (w 0x1b5432181c7169d 0x162a00bc0270b2a 0x178436582d309fa 0x1cc47440198daa)) (q (w 0x243f9402f8672 0xc1b1403b9032 0x14605780268097 0x1663a880090e81) (w 0x122033c4911a11 0x2cc1b540498626 0x52c4e2406d96ce 0x336402a87be80e3))))) (q (q (q (q (w 0x9c003831f0626 0x11c32d861080e7 0x1bac32185e110b6 0x119425488410de2) (w 0xc00f80c30236 0x1d62cb82c7000e 0x4c40c7823519b1 0x1de00380270276)) (q (w 0x29ac31e82590115 0xa403b80f912ca 0xb1c120876105a6 0x1efa03bc8110b2e) (w 0x1cc03a807700e2 0xdc1a589930a6e 0x11bc00487e300f6 0x32ec01381df000e))) (q (q (w 0x1c6013880f004e 0xe2039c0a90f81 0x46c08e801f054e 0x150402f40758122) (w 0xa843ff805f8ace 0xe7400180270b1e 0x7cc17240778fea 0x52c17f8207056a)) (q (w 0x1dc01187bb0107 0x1c04087f50ffa 0x72c026402380e2 0x4344ee81b90946) (w 0x1ac0ab83390226 0x11bc091807b006e 0x190c32b8357000e 0x9c2c786d50bc2)))) (q (q (q (w 0x136013858f00f2 0x24fc02383bb06b5 0x236c00281e5066e 0x307400183130ec2) (w 0x1a401d809f058e 0x195c32185e1009a 0x9c038858f0daa 0x2402a805c800b)) (q (w 0x21a2026c007004e 0x11bc1a58843126e 0x1b24321886d000e 0x9c2c780558daa) (w 0x22a40e2815680bb 0x1ae003802705b6 0x1ac02e804d017d 0x8c0388027000a))) (q (q (w 0x1c401a8820800b 0x1403980270156 0x202a002c023000e 0x25c2c680030542) (w 0xaba01ac02700e2 0x6400b848f0c92 0x32742dc80db12da 0x20140018107063e)) (q (w 0x9cc16386d50bc2 0x25c2c686c90b2e 0x47a00bc071004e 0x255c236800701ae) (w 0x1b5432180170e86 0x9c03880970b1a 0x1c01a87bd0296 0x8c00288011016)))))) (q (q (q (q (q (w 0x5e0a58074800b 0x28410388d30279 0x660a581c508de 0x1200bc017000d) (w 0x20c00340238bba 0x15040c782d6806b 0x264c3f18483196a 0xe74013800708e2)) (q (w 0x3c01182c702a6 0x1360138005000e 0x35407886e90f45 0x1f2a02ec007004e) (w 0x11441ce805f006a 0x1c0078023009a 0x2f540134023800a 0x2ec0a04035800a))) (q (q (w 0x1cea026c007027a 0x1c06a80f115f6 0x1d8c005882280bf 0x8c41080350f82) (w 0x3e0038005001e 0x8e0078bdf004d 0x9c2858bdf001d 0x190c13b800e806b)) (q (w 0x1a42c886d50cae 0xd6013850b006a 0x48c16983d305a9 0x153c4ec4069800e) (w 0xbc14185bb0952 0x11c01280690606 0x21b40228065118e 0x3e432b86430bc2)))) (q (q (q (w 0x164456c86d50d92 0xb1c285800f000e 0xd419c85b1004e 0xbfc0a68316805f) (w 0x14dc1788009073a 0xc7c35581d50076 0x2fc0a58159092a 0x16443658007005e)) (q (w 0x9c04f850b001e 0x5e2368016806b 0x1c0a581b7069e 0x11401a8058808b) (w 0xd6013802f017e 0x4e411480f905bd 0x1c0a58087057a 0xb54014835280cb))) (q (q (w 0x1b24163800305a6 0x164436a85e10c86 0x1ae013850b001e 0x190c035830100d9) (w 0x20d401385910daa 0xbc00387c90296 0x29945ee406b806a 0x213c32180070246)) (q (w 0xb5416980290d92 0x164436a85e1058e 0xca425a806d804e 0xd4a038c00f004e) (w 0x1b5432186c90006 0xd400780270b22 0x328c49340738a16 0x1b54321811710d6))))) (q (q (q (q (w 0x403ac0270b22 0xc2c18e87c300e6 0x142c017803500e2 0x299403a400180d6) (w 0x1b5432182c7096a 0x3c2c886c9109e 0x1c4185831d004e 0x1c6035850b006a)) (q (w 0x1c441680110e91 0x1c03583290002 0x9c285800f006a 0x3a01ac5dd0003) (w 0x4013850b0bb2 0x1ac01787c880d7 0x6dc00b87fc805f 0x1ac01a874f000e))) (q (q (w 0xa0c15f4017805e 0x238445a84931506 0xd2c4e184e1032a 0x1b4c321886d1106) (w 0xc2c886d50d92 0x400b8027001e 0x8c3e040018a16 0x5e01389750002)) (q (w 0x1e04143869d0515 0x22ac16382010502 0x1b2435486d50c86 0x245a011c0270b22) (w 0x45c262862514ce 0x1b2436a864304ba 0xb9c003812300de 0x9c2c886cb10b6)))) (q (q (q (w 0xe5c4b983970046 0x4571802718a2 0x164436a8643001e 0x2b8c3e44023804e) (w 0x164436a86430046 0x1d1a00bc017004e 0x208441183290022 0x460008007004e)) (q (w 0xe5c01384b512e5 0x5c01380110a62 0xa4037827e8023 0x275446d82f30186) (w 0xacc180832b003e 0x334165836d138a 0x21a43b6832d01aa 0x1b2c32185e110b6))) (q (q (w 0x3e409180030daa 0x52c0e28471009a 0x2c639401f800e 0x2e0008007004e) (w 0x20d4434832d011d 0x1b54364801f0c86 0x13407c800b0b1e 0x3c04081c508e2)) (q (w 0x1c00b814b0022 0x1a4171400b804e 0xb1c1f283370406 0x163c36a85e10c86) (w 0x3e18980270a62 0x2c05587bb0ffa 0xbc2008c0270002 0x2e005801106ae)))))))) (q (q (q (q (w 0x3c3fa40118bba 0x2a00bc0010022 0x400887f50036 0x11c40b1804c8037) (w 0x190c00d87f1114e 0x2c298858f0daa 0x1eec0a580010fea 0x9c0038011002e)) (q (w 0x2e00887fd058e 0x24c04a845f0c49 0x165c001833f0f9e 0x1b5432b8313004e) (w 0x27a008c6cb10b6 0x114405f8823001e 0x9c000800b0012 0x5e5248026801f))) (q (q (w 0xc02b87c9001e 0x9c2c786c910da 0x1543e4401b801e 0x444bd401f8f7a) (w 0x2a644b683e9067e 0x216c2cb80d30626 0x21b401280050d96 0x2c228858f0d92)) (q (w 0x6e43b24011804e 0x18c02e874f024a 0x259402380690602 0x190c163833900a2) (w 0x9c2c786d50bc2 0x44005800708da 0x2c2c7801b003e 0x12a007c00f004e)))) (q (w 0x163c364886d004a 0x21dc0124011804e 0x9c00183630b22 0x6c29880048037) (w 0x9c007800b08a2 0x3c013800118a2 0x24000800f18e6 0x7c0270016)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15502581800),(1,67),(2,459419944321720360),(3,1245237),(4,17114521721),(5,14361731112),(6,17047003262),(7,12885336104),(8,572014333790789685),(9,14631420108),(10,2454434036764687140827306878279686),(11,572025879132905525),(12,76775091548742154917494824),(14,123709957873817),(18,210015244607553),(19,983093),(21,169329421623301),(22,2535600813985710056992502360211474),(24,1013430327178879126),(25,628941248031092346536477229193),(27,10268876934),(28,9798992004),(29,69277353541718),(31,52),(32,130870131151458224239378473),(33,56630687735849),(34,7121150346868388438056),(36,34896920129756052148408557316846387822767640838150),(39,7969822190145161560199),(40,572014331643207709),(41,3813849396697957074204135630483677260290555926),(44,702630819223224348),(45,4650004858602349464140539844624938513027473449),(47,11364059122455544332341),(49,1008859097451700277),(50,767581161078984889785840476200),(51,123315045764145496264917058),(54,423386197755600924),(61,1040450275608043655),(63,13909408034861166895133),(64,123159664861280),(66,1072132845459561626903133888516),(68,648593671881523241),(75,1008875593884500054),(79,69277555040342),(83,1143983578947231797),(84,123709488111769),(94,1603340298195738665),(95,864760405808562240),(100,1950127362490671145),(103,7969961819875551797288),(107,170434436784181),(118,123709555318944),(123,130870130980300547678347268),(168,1148541614534811808),(169,544992735355478066),(181,4462518872524992528125962727432245),(194,11438125366457433235497),(228,6287809446716622969688733140688914),(230,9408852900770680610869),(253,170427658084359),(264,12886417449),(265,6288024870348679353282957219864617),(292,69521204589661053097525288),(302,170430141259829),(306,1441187619047546897),(322,169328347742228),(340,32038895664264827462058000),(344,123709756727456),(358,119860593524789),(376,117656200593472),(379,193520556802127),(395,628920693377167965695565955169),(449,170161290184056314158142089915509269217284),(451,7139717697535322519705594347487264),(454,1032507279370438803609830727721),(455,3300680450672716323361681909897478832780361733),(464,15975173135897138208809),(465,1387177408263987241),(473,15975443353524182097961),(489,1365185175439756402694),(511,170434436251701),(548,1013428677172691077),(597,1540284404982276118),(640,14648255077280829849604),(673,262463237744544753136515039236),(679,122060220342422),(727,563016480385064989),(729,126452159684713),(748,69827377963105),(752,3547445),(781,3547433),(784,1783483730447679532),(786,1842030525603495980),(801,3547447),(811,3547457),(819,3514697),(821,126035018123768025208995866),(827,210023767433310),(845,262470492037476332793191841836),(848,3416421),(944,1387177409069359124),(965,170432825843765),(971,1711473419906539573),(977,544992733543440404),(1008,544992733879042077),(1027,10920940892388331790341),(1043,11363487112520941248532),(1055,123708816695429),(1063,3383639),(1068,210015244755041),(1069,3416445),(1072,51510160965148391581751650419803832326),(1076,170428463489046),(1077,170430141284405),(1078,3383679),(1081,544992733878886417),(1089,3514721),(1106,114860939934234693262360653),(1108,725165861937872960),(1129,9371914347487110922366),(1149,680113370842333237),(1157,4612230989719984816164),(1171,170427859386390),(1192,1040455223477985487),(1202,1396185707835727894),(1204,118757188673605),(1211,1004372544281583720),(1212,4464580491881843671062),(1252,1396163716596441095),(1255,1720444882952626235),(1280,544992736026566716),(1308,544992734885740552),(1368,1035946675980648582),(1405,1387177408263856148),(1422,118761685901462),(1461,1387164214124421140),(1469,17114652862),(1473,169334790332452),(1487,188022797295635),(1512,1396185710385864745),(1533,14020088505352482988085),(1547,1013398437112578076),(1551,1013398437112283152),(1582,12986944728737727643665),(1593,1144040757646008425),(1613,1387164214594281513),(1655,126035017979635242799349789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xd2c17180f91561 0x11b406782c70002 0x1b5432180070016 0x16cc013800f0b1e) (w 0x9c2ec8001004e 0xc5c0e080648037 0x1140068037013e 0x1b54321846d019e)) (q (w 0x2c00484510b1e 0x6c0138007001e 0x24000801b18e6 0x922006c0270016) (w 0x3e4003800b0002 0x190c163834b05c6 0x11b4013858f0daa 0x14298800b000e))) (q (q (w 0x60058451004e 0x340008019012d 0x2c0048451000e 0x1f02000c00f004e) (w 0x1b54321801117a2 0x1601380010b1e 0x63c27289690779 0x4f4254839100c2)) (q (w 0xdc2a78467027e 0x84406b800700f6 0x220c33386d50c86 0x9c000858f0da6) (w 0x29c5004005800a 0x242288005017e 0x18c1d04005804e 0x114404b87bd0672)))) (q (q (q (w 0x9c000858f0daa 0x2c23680048017 0x25940424005800e 0x46c32180390042) (w 0x4f402786d501f2 0x400182110b1e 0x6e423780270012 0x1c32005c007000a)) (q (w 0x1f4000802710e6 0x6e423782110282 0xc0128049023a 0x195c4138039007a) (w 0x1b542f086c910da 0x3bc01380010b1e 0x2c06a800701d2 0x1f4387400d800a))) (q (q (w 0x4108814110e6 0x140dc846f0012 0x3a40778039023a 0x9c00680070016) (w 0x76c5c1813c8017 0xcfc13280f7183e 0x195c003800300a2 0x42c786d50bc2)) (q (w 0x84419f83ff004e 0x21b401286d50c86 0x9c000858f0d92 0x36002800708de) (w 0x3402c83110fc1 0x2e005802708a2 0xa1425489cf10c1 0x4f406a84650f46))))) (q (q (q (q (w 0x7ec17180f9021a 0xc10882c70696 0x1f0c003800508de 0x21b436a85e10c86) (w 0x2c3e5858f0d92 0x22a401380010012 0x1c002800b09b6 0x167c1848cee800b)) (q (w 0xb8c00a810d10c2 0xc163834b03f6 0x163c36a86430d96 0x1f0c006c0270002) (w 0x1cec01380090f96 0x9a002c00b000a 0x1600280010a7a 0x9c04b8bd11005))) (q (q (w 0x190c0c2400b8002 0x4004858f0daa 0x2a4005400f804e 0x142288007002e) (w 0x9c2c786d50c86 0x104411400b801e 0x3c1d1800b105a 0x242c786d50bc2)) (q (w 0x4ea005c0270002 0xdc58e854f0066 0x9a007c46d00f6 0x343a7401191f6) (w 0x3c25481b70cee 0x1b2443680050a9e 0x2c01380090b1e 0x136c0088017800e)))) (q (q (q (w 0x460138451013e 0x1c0db81c1062d 0x6600280270012 0x154c33582f70d35) (w 0x5c406385a30b4a 0x326c5b5838d02f2 0xd042a1803b070e 0x21a44938021068e)) (q (w 0x6400780f911a6 0x11440018859105a 0x1b2443686cb0c86 0x11b400586d31106) (w 0x441d184db000e 0x242c786d50bc2 0x1d3a007c0270002 0x1284006808900b6))) (q (q (w 0x20a4166813b0892 0x153c00b84cb038a 0x42c786cb163a 0x11b4005807b006e) (w 0x14013809f000e 0x114404f80d708a2 0x9c2c786d50c86 0xc407682cc801b)) (q (w 0x9c4bb854e8023 0x4a006c00d000e 0x32009c83f0562 0x163c36a864301ae) (w 0x714008400d804e 0x1c2368951000a 0x4400988d28023 0x3404b81c512a2)))))) (q (q (q (q (q (w 0x9c004800508a2 0x3c003846d0016 0x1601380010a7a 0x190c002878b0ff9) (w 0x26013858f0daa 0x10c1968b7b1041 0x2441a800110d6 0x163c36a86430ffa)) (q (w 0x1eea004c027000a 0x4005c0050192 0xf9c51c400d8daa 0x14c10a8bfb07c6) (w 0x1894258892700ce 0xcd4197806d07a6 0xc4c3b0890b00fe 0x1c09180030766))) (q (q (w 0x1b2442786cb10b6 0xb1c4e485e10746 0x42c786d50c86 0xac283400f804e) (w 0xe0c0e485850f7e 0x16bc1a38b9f12f2 0x21ac08b825d096a 0x178432180070246)) (q (w 0x1b2442786a10daa 0x216c3cb800d001e 0x24000858f0d96 0x2c36a400d804e) (w 0x2e01380010b1e 0x3e1638153004d 0x1efc068816b1935 0x128c09e804f0242)))) (q (q (q (w 0x4108873b182e 0x1c002808108e2 0x36c0e4401180be 0xd1c0088afb002a) (w 0x1784001886b04ba 0x1b5432182c71392 0x1e5c006800b001e 0x42c786cb10b6)) (q (w 0xbc2005c0270012 0x1b24436800510b2 0x361ab80270b1e 0xaa434d819f18b9) (w 0x16040168807114a 0x12ac22b8b9f0a86 0x97425a8347124e 0x190c001886b022e))) (q (q (w 0x213c365885b0c36 0xe8c36988830d92 0x42c786d50bc2 0x2f41ab800d004e) (w 0x42c786cb0d42 0x25dc00e4003804e 0xc0408027000e 0xbc4006c005000e)) (q (w 0x1402007c00506ae 0x213c30d8b9f071e 0x97431081170d92 0xe8c321886b068e) (w 0x42c786d50bc2 0x12a400e4011804e 0x2040e282130022 0x2c00780070006))))) (q (q (w 0x163c36a86430012 0x3e00280270002 0x3c41681510399 0xc0408471038a) (w 0x24005800d000e 0x4013853d000a 0x7e 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h27 h28 h36 h44 h58 h59 h64 h91 h100 h106 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2518951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4133 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z954 27),(R u37 Z1960 37),Z3445⟩,⟨Z175,(R u21 Z1141 21),(R u101 Z2304 101),Z3719⟩,⟨(R u15 Z517 15),Z1500,Z2560,Z3905⟩,⟨(R u15 Z744 15),(R u101 (R u65 Z1698 65) 101),(R u57 Z2924 57),Z4015⟩⟩,⟨⟨⟨Z35,(R Z4152 u126 126),Z35,Z35⟩,Z1022,(R u101 Z2000 101),Z3521⟩,⟨Z300,Z1196,(R u106 Z2366 106),Z3776⟩,⟨(R (R Z564 u79 79) u91 91),Z1520,(R Z2643 u113 113),Z3930⟩,⟨(R u15 Z787 15),Z1785,Z3166,(R Z4036 u90 90)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3578⟩,⟨Z405,(R u120 Z1227 120),(R u15 Z2398 15),Z3830⟩,⟨Z616,(R u27 (R u15 Z1565 15) 27),(R (R (R Z2697 u100 100) u114 114) u124 124),Z3951⟩,⟨Z820,(R (R u36 Z1844 36) u44 44),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4072⟩⟩,⟨⟨Z141,(R u21 Z1083 21),(R (R Z2217 u105 105) u123 123),Z3641⟩,⟨Z473,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3876⟩,⟨Z697,(R (R Z1632 u28 28) u64 64),Z2824,Z3991⟩,⟨Z900,(R u37 Z1907 37),Z3339,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4138 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R u37 Z1971 37),Z3465⟩,⟨(R Z190 u100 100),(R u21 Z1145 21),Z2329,Z3733⟩,⟨Z521,Z1506,(R Z2567 u58 58),Z3913⟩,⟨(R u15 Z748 15),(R u36 Z1728 36),(R u57 Z2928 57),Z4020⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4158 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,Z2020,Z3545⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1206 u56 56),Z2382,Z3784⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1548 u90 90) u126 126),Z2647,Z3934⟩,⟨Z791,(R Z1813 u100 100),(R (R Z3180 u58 58) u64 64),(R (R Z4042 u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1064 85),(R u122 (R u106 Z2155 106) 122),Z3596⟩,⟨(R u1 Z421 1),(R u57 Z1242 57),(R u15 Z2402 15),Z3858⟩,⟨(R u15 Z621 15),(R u27 Z1571 27),(R u37 (R u21 Z2719 21) 37),Z3955⟩,⟨Z830,(R u101 Z1889 101),Z3317,(R Z4077 u126 126)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1107 85),(R (R Z2222 u105 105) u123 123),Z3661⟩,⟨Z486,(R (R u27 Z1367 27) u59 59),(R (R Z2460 u44 44) u64 64),Z3881⟩,⟨Z719,Z1653,(R u120 Z2838 120),Z3999⟩,⟨Z908,(R u37 Z1913 37),Z3395,(R Z4099 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u101 Z1985 101),Z3495⟩,⟨Z261,(R u85 Z1169 85),Z2343,Z3742⟩,⟨(R u27 Z528 27),Z1512,Z2613,Z3918⟩,⟨(R u15 Z778 15),Z1765,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4165 u124 124) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1040,(R Z2035 u56 56),Z3564⟩,⟨Z363,(R u120 Z1217 120),Z2387,Z3810⟩,⟨Z593,(R u15 Z1556 15),(R u36 Z2655 36),Z3939⟩,⟨Z795,(R u36 Z1825 36),Z3211,(R (R Z4047 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1069 85),Z2170,Z3615⟩,⟨(R u65 Z443 65),Z1305,Z2414,Z3862⟩,⟨Z654,Z1588,Z2753,Z3960⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z3322,Z4085⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1111 85),(R u106 Z2262 106),Z3668⟩,⟨(R u106 Z498 106),(R (R (R Z1444 u90 90) u91 91) u124 124),Z2483,Z3886⟩,⟨(R u15 Z727 15),(R Z1657 u128 128),Z2849,Z4004⟩,⟨(R (R Z933 u90 90) u114 114),(R u101 Z1936 101),Z3415,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4147 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1011 u28 28),(R u101 Z1996 101),Z3512⟩,⟨Z288,Z1188,(R Z2351 u42 42),Z3760⟩,⟨(R u27 Z532 27),Z1516,(R Z2619 u59 59),(R Z3923 u90 90)⟩,⟨(R u15 Z783 15),(R u36 Z1774 36),(R u57 Z3111 57),(R Z4031 u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1048 21),(R u120 Z2051 120),Z3570⟩,⟨Z401,(R u120 Z1223 120),(R u15 Z2391 15),Z3821⟩,⟨Z612,(R u27 Z1560 27),Z2662,(R Z3944 u90 90)⟩,⟨Z816,(R (R u36 Z1840 36) u44 44),(R (R Z3234 u59 59) u64 64),Z4066⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3620⟩,⟨Z462,(R Z1313 u58 58),(R Z2432 u79 79),Z3868⟩,⟨Z671,(R Z1627 u28 28),(R u120 Z2795 120),(R Z3984 u90 90)⟩,⟨Z896,(R u101 Z1901 101),Z3328,Z4089⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1131 21),(R u37 Z2281 37),Z3703⟩,⟨Z512,Z1470,(R Z2487 u128 128),Z3900⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2909 120) u128 128),(R Z4011 u124 124)⟩,⟨Z943,(R u101 Z1941 101),Z3434,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4134,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z956 27),(R u37 Z1961 37),Z3447⟩,⟨Z178,(R u21 Z1142 21),(R u101 Z2311 101),Z3721⟩,⟨(R u27 (R u15 Z518 15) 27),Z1501,(R Z2562 u58 58),Z3908⟩,⟨(R u15 Z745 15),Z1712,(R u57 Z2925 57),Z4016⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1030,Z2011,Z3524⟩,⟨(R u15 Z305 15),Z1199,(R u106 Z2368 106),Z3778⟩,⟨Z565,Z1521,(R (R Z2644 u113 113) u123 123),Z3931⟩,⟨Z788,Z1808,Z3167,(R Z4037 u90 90)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1060 85),(R u57 Z2080 57),Z3579⟩,⟨Z406,(R u120 Z1228 120),Z2399,Z3833⟩,⟨Z617,(R u27 Z1566 27),Z2700,Z3952⟩,⟨Z821,(R u37 Z1878 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4073⟩⟩,⟨⟨Z147,(R u21 Z1085 21),(R Z2218 u105 105),Z3654⟩,⟨Z476,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2457 u44 44),Z3878⟩,⟨Z699,Z1634,(R Z2829 u56 56),Z3992⟩,⟨Z901,(R u37 Z1908 37),Z3341,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4139 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u37 Z1972 37),Z3467⟩,⟨(R Z191 u100 100),Z1154,Z2332,Z3735⟩,⟨(R u27 Z522 27),Z1507,Z2594,(R Z3915 u124 124)⟩,⟨(R u15 Z749 15),(R Z1737 u42 42),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4021⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4159 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,(R u36 Z2022 36),Z3546⟩,⟨Z353,Z1213,Z2383,Z3787⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1551 u90 90) u126 126),Z2649,Z3935⟩,⟨Z792,(R Z1814 u100 100),(R (R Z3181 u58 58) u64 64),(R Z4043 u90 90)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1065 85),(R u106 Z2158 106),Z3598⟩,⟨Z429,(R u57 Z1245 57),Z2409,Z3859⟩,⟨(R u15 Z622 15),(R u27 (R u15 Z1572 15) 27),(R u37 (R u21 Z2720 21) 37),Z3956⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z3318,Z4078⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1108 85),(R u106 Z2250 106),Z3663⟩,⟨(R u106 Z489 106),Z1437,(R (R Z2461 u44 44) u64 64),Z3882⟩,⟨Z720,(R Z1654 u128 128),(R u120 Z2839 120),Z4000⟩,⟨(R Z930 u90 90),(R u101 Z1932 101),Z3399,(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4143 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R u101 Z1986 101),Z3500⟩,⟨Z284,(R u85 Z1171 85),Z2344,Z3756⟩,⟨(R u27 (R u15 Z529 15) 27),Z1513,(R Z2615 u59 59),Z3920⟩,⟨(R u15 Z780 15),(R u36 Z1770 36),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4027⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,(R u120 Z2045 120),Z3566⟩,⟨Z375,Z1219,Z2388,Z3813⟩,⟨Z596,Z1557,Z2656,Z3941⟩,⟨Z796,(R u36 Z1831 36),Z3231,(R (R Z4048 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1073 85),Z2183,Z3616⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1310 u28 28) u58 58),Z2416,Z3863⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1600 u79 79) u91 91),Z2770,Z3981⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z3323,Z4086⟩⟩,⟨⟨Z158,(R u85 Z1112 85),(R (R Z2274 u100 100) u124 124),Z3670⟩,⟨(R u106 Z500 106),Z1447,(R Z2484 u128 128),Z3895⟩,⟨(R u15 Z728 15),(R Z1658 u128 128),(R (R u120 Z2906 120) u128 128),Z4006⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1937 101),Z3417,(R Z4125 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1013 u28 28),(R u101 Z1997 101),Z3515⟩,⟨Z290,Z1190,(R u106 Z2356 106),Z3762⟩,⟨Z542,Z1517,Z2626,Z3925⟩,⟨(R u15 Z784 15),(R u36 Z1775 36),(R u57 Z3112 57),(R Z4032 u126 126)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1050 21),(R u120 Z2053 120),Z3572⟩,⟨Z402,(R u120 Z1224 120),(R u15 Z2392 15),Z3823⟩,⟨Z613,(R u15 Z1561 15),(R u36 Z2663 36),Z3946⟩,⟨Z817,(R u36 Z1841 36),(R (R Z3236 u59 59) u64 64),Z4069⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3632⟩,⟨Z465,(R (R Z1314 u28 28) u58 58),Z2435,Z3873⟩,⟨Z674,(R (R Z1628 u28 28) u64 64),(R (R Z2804 u114 114) u126 126),Z3987⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z3331,Z4090⟩⟩,⟨⟨Z162,(R u21 Z1132 21),(R u37 Z2287 37),Z3704⟩,⟨(R u15 Z513 15),(R u85 Z1475 85),(R u57 Z2490 57),(R Z3901 u90 90)⟩,⟨(R u15 Z737 15),(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2910 120) u128 128),(R Z4012 u124 124)⟩,⟨(R u27 Z944 27),Z1957,Z3436,(R Z4130 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,(R u37 Z1969 37),Z3456⟩,⟨Z181,(R u21 Z1143 21),(R u101 Z2317 101),Z3722⟩,⟨(R u15 Z519 15),Z1503,(R Z2563 u58 58),Z3909⟩,⟨(R u15 Z746 15),(R u36 Z1724 36),(R u57 Z2926 57),(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4156 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1031,(R u36 Z2016 36),Z3525⟩,⟨(R u15 Z309 15),(R Z1204 u56 56),Z2370,Z3780⟩,⟨Z566,Z1529,(R Z2645 u123 123),(R Z3932 u114 114)⟩,⟨Z789,Z1809,Z3178,(R Z4040 u90 90)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1061 85),(R u57 Z2083 57),Z3591⟩,⟨(R u1 Z408 1),Z1229,(R u15 Z2400 15),Z3835⟩,⟨Z618,(R u15 Z1569 15),(R u37 (R u21 Z2710 21) 37),(R Z3953 u114 114)⟩,⟨Z822,(R u37 Z1879 37),(R (R Z3261 u125 125) u128 128),Z4074⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1103 85),(R (R Z2219 u105 105) u123 123),Z3656⟩,⟨(R Z481 u42 42),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3879⟩,⟨Z717,Z1637,(R Z2830 u56 56),Z3997⟩,⟨Z903,(R u37 Z1910 37),Z3352,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u91 91),(R u37 Z1974 37),Z3488⟩,⟨Z247,(R u85 Z1157 85),Z2333,Z3737⟩,⟨(R u27 (R u15 Z524 15) 27),Z1510,Z2607,(R Z3916 u126 126)⟩,⟨(R u15 Z750 15),(R u106 Z1756 106),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4160,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u36 Z2024 36),Z3547⟩,⟨Z359,(R u120 Z1215 120),Z2385,Z3789⟩,⟨(R (R Z590 u28 28) u44 44),Z1553,(R u36 Z2650 36),(R Z3937 u124 124)⟩,⟨Z793,(R u36 Z1819 36),(R Z3183 u58 58),(R Z4044 u90 90)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1066 85),(R u122 (R u106 Z2160 106) 122),Z3601⟩,⟨(R u65 Z434 65),(R u57 (R u27 Z1248 27) 57),Z2411,Z3860⟩,⟨(R Z643 u5 5),(R u15 Z1573 15),(R u101 (R u85 Z2736 85) 101),(R Z3958 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z3319,Z4083⟩⟩,⟨⟨Z155,(R u85 Z1109 85),(R u106 Z2253 106),Z3665⟩,⟨(R u106 Z492 106),(R (R (R Z1442 u90 90) u91 91) u124 124),Z2476,Z3883⟩,⟨Z722,(R Z1655 u128 128),(R u120 Z2840 120),(R Z4002 u114 114)⟩,⟨(R (R Z931 u90 90) u114 114),(R u101 Z1933 101),Z3401,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4145 u114 114) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R u101 Z1988 101),Z3501⟩,⟨Z286,Z1182,Z2345,Z3758⟩,⟨(R u15 Z530 15),Z1514,(R Z2616 u59 59),Z3921⟩,⟨(R u15 Z781 15),(R u36 Z1771 36),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4167 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),Z2046,Z3568⟩,⟨Z378,(R u120 Z1221 120),(R u15 Z2389 15),Z3816⟩,⟨Z605,(R u27 Z1558 27),(R u36 Z2657 36),Z3942⟩,⟨Z814,(R u36 Z1837 36),(R (R Z3232 u59 59) u64 64),(R Z4049 u90 90)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3618⟩,⟨Z459,(R (R Z1311 u28 28) u58 58),Z2420,Z3864⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1605 u79 79) u91 91),Z2771,Z3982⟩,⟨Z883,(R u101 Z1896 101),Z3325,(R Z4087 u114 114)⟩⟩,⟨⟨(R u36 Z159 36),Z1129,Z2276,Z3680⟩,⟨(R u106 Z503 106),(R u21 Z1449 21),(R Z2485 u128 128),Z3896⟩,⟨(R u15 Z730 15),Z1659,(R (R u120 Z2907 120) u128 128),Z4007⟩,⟨Z936,(R u101 Z1938 101),Z3432,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1014 u28 28),(R u101 Z1998 101),Z3517⟩,⟨Z291,Z1193,Z2359,Z3763⟩,⟨Z547,Z1518,(R (R Z2641 u113 113) u123 123),Z3926⟩,⟨(R u15 Z785 15),Z1782,(R u57 Z3117 57),Z4033⟩⟩,⟨⟨Z88,(R u21 Z1052 21),(R u120 Z2057 120),Z3574⟩,⟨Z403,Z1225,Z2394,Z3824⟩,⟨Z614,Z1562,(R u36 Z2667 36),Z3947⟩,⟨Z818,(R (R u36 Z1842 36) u44 44),(R Z3237 u59 59),Z4070⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1080 21),Z2205,Z3635⟩,⟨Z470,(R u27 Z1352 27),Z2437,Z3874⟩,⟨Z678,(R (R Z1629 u28 28) u64 64),Z2806,Z3988⟩,⟨Z898,Z1905,Z3333,Z4091⟩⟩,⟨⟨Z172,(R u21 Z1133 21),(R u37 Z2291 37),Z3716⟩,⟨(R u27 Z515 27),(R u85 Z1481 85),Z2548,Z3903⟩,⟨(R u15 Z740 15),(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2911 120) u128 128),(R Z4013 u126 126)⟩,⟨(R u27 Z945 27),Z1958,Z3437,(R Z4131 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4136,(R u1 Z11 1),(R u1 Z11 1)⟩,Z968,(R u37 Z1970 37),Z3460⟩,⟨Z184,(R u21 Z1144 21),(R (R Z2325 u105 105) u125 125),Z3724⟩,⟨(R u27 Z520 27),Z1504,(R Z2565 u58 58),Z3911⟩,⟨(R u15 Z747 15),(R u36 Z1725 36),(R u57 Z2927 57),Z4019⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4157 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1035,(R u36 Z2018 36),Z3539⟩,⟨(R Z323 u5 5),(R Z1205 u56 56),(R u106 Z2373 106),Z3783⟩,⟨Z567,Z1540,(R (R Z2646 u113 113) u123 123),Z3933⟩,⟨Z790,Z1811,(R (R Z3179 u58 58) u64 64),(R Z4041 u90 90)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1062 85),(R Z2086 u42 42),Z3593⟩,⟨(R u1 Z415 1),(R u57 (R u27 Z1239 27) 57),(R u15 Z2401 15),Z3854⟩,⟨(R u15 Z619 15),(R u27 (R u15 Z1570 15) 27),(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨Z823,(R u37 (R Z1888 u5 5) 37),(R (R Z3263 u123 123) u125 125),(R Z4076 u124 124)⟩⟩,⟨⟨Z149,(R u85 Z1106 85),(R (R Z2220 u105 105) u123 123),Z3658⟩,⟨(R Z484 u42 42),(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2459 u64 64),Z3880⟩,⟨Z718,Z1643,(R u120 Z2837 120),Z3998⟩,⟨Z906,(R u37 Z1911 37),Z3384,(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4141 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z988 u91 91),Z1983,Z3491⟩,⟨Z258,(R u85 Z1166 85),Z2339,Z3739⟩,⟨(R u15 Z525 15),Z1511,Z2610,Z3917⟩,⟨Z777,(R (R Z1761 u100 100) u114 114),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4161,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1039,(R u36 Z2029 36),Z3563⟩,⟨Z360,Z1216,(R u15 Z2386 15),Z3792⟩,⟨(R (R Z591 u28 28) u44 44),(R u27 Z1554 27),Z2651,(R Z3938 u126 126)⟩,⟨Z794,(R u36 Z1822 36),(R (R Z3184 u58 58) u64 64),(R Z4045 u90 90)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1068 85),(R u106 (R Z2165 u105 105) 106),Z3614⟩,⟨(R u65 Z437 65),(R u57 (R u27 Z1251 27) 57),Z2413,Z3861⟩,⟨Z650,Z1583,(R u101 (R u85 Z2742 85) 101),(R Z3959 u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z3321,Z4084⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1110 85),Z2256,Z3666⟩,⟨Z496,(R (R (R Z1443 u90 90) u91 91) u124 124),(R Z2482 u128 128),Z3885⟩,⟨Z723,(R Z1656 u128 128),(R u120 Z2841 120),Z4003⟩,⟨(R Z932 u114 114),(R u101 Z1934 101),Z3412,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4146 u114 114) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z996,(R u101 Z1995 101),Z3505⟩,⟨Z287,Z1187,Z2349,Z3759⟩,⟨(R u27 (R u15 Z531 15) 27),Z1515,(R Z2618 u59 59),Z3922⟩,⟨(R u15 Z782 15),(R u36 Z1773 36),(R u57 Z3106 57),Z4029⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1046 21),(R u120 Z2047 120),Z3569⟩,⟨Z400,Z1222,Z2390,Z3820⟩,⟨Z611,(R u27 (R u15 Z1559 15) 27),(R u36 Z2661 36),Z3943⟩,⟨Z815,(R (R u36 Z1839 36) u44 44),(R (R Z3233 u59 59) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z126 65),Z1076,(R (R Z2193 u44 44) u59 59),Z3619⟩,⟨Z460,(R (R Z1312 u28 28) u58 58),Z2425,Z3866⟩,⟨(R (R Z670 u69 69) u79 79),Z1606,(R Z2776 u56 56),(R Z3983 u90 90)⟩,⟨Z894,(R u101 Z1898 101),Z3327,(R Z4088 u114 114)⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1130 21),(R u37 Z2278 37),Z3689⟩,⟨(R Z506 u90 90),(R u21 Z1456 21),(R Z2486 u128 128),Z3899⟩,⟨(R u15 Z731 15),(R u37 (R u1 Z1666 1) 37),(R u120 Z2908 120),Z4008⟩,⟨(R u27 Z941 27),(R u101 Z1939 101),Z3433,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4151 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1015 u28 28),(R u101 Z1999 101),Z3519⟩,⟨Z293,Z1194,(R u106 Z2362 106),Z3764⟩,⟨(R (R Z559 u79 79) u91 91),Z1519,(R (R Z2642 u113 113) u123 123),Z3927⟩,⟨(R u15 Z786 15),Z1784,(R u57 Z3118 57),(R Z4035 u90 90)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1057 21),(R Z2059 u100 100),Z3575⟩,⟨Z404,(R u120 Z1226 120),(R u15 Z2395 15),Z3825⟩,⟨Z615,(R u15 Z1563 15),(R u120 Z2680 120),Z3948⟩,⟨Z819,(R (R u36 Z1843 36) u44 44),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4071 u114 114)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1081 21),Z2214,Z3639⟩,⟨Z471,(R u27 Z1358 27),Z2439,Z3875⟩,⟨Z694,(R (R Z1631 u28 28) u64 64),Z2823,Z3989⟩,⟨Z899,(R u37 Z1906 37),Z3337,Z4092⟩⟩,⟨⟨Z173,(R u21 Z1140 21),Z2299,Z3718⟩,⟨Z516,(R (R Z1496 u89 89) u125 125),Z2554,Z3904⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),(R Z4014 u126 126)⟩,⟨Z946,(R u37 Z1959 37),Z3439,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
