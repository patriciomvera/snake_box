import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158187999296) (lf 57349) (lf 57349)) (lf 132504104607913) (lf 6510305309) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 16913465468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311917) (lf 1108016365720846502) (lf 3293511)) (node (lf 10805797015) (lf 1728707) (lf 13577312604388730732592) (lf 3449251)) (node (lf 96768366002340) (lf 1712209) (lf 2072701) (lf 12215148598))) (node (node (node (lf 1089541) (lf 2031683) (lf 1089541) (lf 1089541)) (lf 33538661834773) (lf 12839492371139302883356) (lf 3490077)) (node (lf 46732801155093) (lf 35738356244535) (lf 1941613) (lf 3539285)) (node (lf 12953329809) (lf 12027736546106338197510) (lf 1666398938913718322) (lf 83572547584016)) (node (lf 1053944579064430754) (lf 16174948497) (lf 1720444884831944766) (lf 16107044899))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 1396149973036711974) (lf 9371954918371161194702) (lf 3522863)) (node (lf 47832447000599) (lf 12953575599) (lf 9298240007368015970476) (lf 3440993)) (node (lf 55528894275589) (lf 1679555) (lf 16980582645) (lf 123155503644696)) (node (lf 7449485359) (lf 52232641470535) (lf 141304358969537) (lf 15436415078))) (node (node (node (lf 84122371432581) (lf 15435915366) (lf 84122371432581) (lf 84122371432581)) (lf 12819341499) (lf 1099008066820260036) (lf 3244351)) (node (lf 1261025489527685140) (lf 1441187619047702560) (lf 140203773452495) (lf 3539303)) (node (lf 56628540137479) (lf 15906480269) (lf 17114783927) (lf 14227767324)) (node (lf 35737416622097) (lf 1745049) (lf 3162371) (lf 105565330604086)))) (node (node (node (node (lf 286727) (lf 16644571200) (lf 286727) (lf 286727)) (lf 3691421747) (lf 6510256205) (lf 3277077)) (node (lf 14161191059) (lf 68723570810909) (lf 9076870067985174806694) (lf 3244363)) (node (lf 1318945) (lf 55531042021381) (lf 141303419347121) (lf 3391869)) (node (lf 96768365985928) (lf 12396644407632502292496) (lf 141304224653501) (lf 1597475))) (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 1387137825643986964) (lf 53332690001999) (lf 3326245)) (node (lf 99516071190675) (lf 69823350956079) (lf 68727060930605) (lf 3473751)) (node (lf 1335331) (lf 1630405) (lf 2007251) (lf 9664552976)) (node (lf 4094009381) (lf 5839151123) (lf 9445881521099734106334) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (lf 105015642742935) (lf 1859683) (lf 3391797)) (node (lf 100615582834835) (lf 140200551866551) (lf 62129856897103) (lf 3539297)) (node (lf 125905692598437) (lf 1794255) (lf 16980549861) (lf 15771828248)) (node (lf 4228243471) (lf 1540278906820018198) (lf 141304224751809) (lf 16912810108))) (node (node (node (lf 10268844169) (lf 139653412798566) (lf 10268844169) (lf 10268844169)) (lf 9224227824150620029082) (lf 1099008066820014244) (lf 3408193)) (node (lf 84122774184073) (lf 106115691421857) (lf 9372026984762365821102) (lf 3211631)) (node (lf 100617059377319) (lf 7449747535) (lf 140754200477940) (lf 15435874332)) (node (lf 62126769446929) (lf 16711950489) (lf 3252619) (lf 123157516910646)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (lf 3691405331) (lf 6510190621) (lf 3473689)) (node (lf 15944596496403) (lf 139100906021045) (lf 893035) (lf 3178833)) (node (lf 35736342732817) (lf 13758931077) (lf 1153054011731607728) (lf 3539325)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 1153060609606910140) (lf 14362001443))) (node (node (node (lf 4630814725) (lf 14227955796) (lf 4630814725) (lf 4630814725)) (lf 1098981675319574692) (lf 69825364418639) (lf 3326247)) (node (lf 117110136283269) (lf 11732696719620923932718) (lf 132507057823949) (lf 3277149)) (node (lf 811043) (lf 1613961) (lf 2023635) (lf 10939990040)) (node (lf 15906250925) (lf 14698569875) (lf 9445881518900173848766) (lf 12080971828))) (node (node (node (lf 7305658333200028598407) (lf 15772418144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1107986125593821334) (lf 8634112179769926238370) (lf 3522869)) (node (lf 12282159251) (lf 17114325175) (lf 69826438291535) (lf 3457381)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 16443547829) (lf 286748)) (node (lf 12819243183) (lf 16711868629) (lf 141303956250849) (lf 117659824472116))) (node (node (node (lf 11745239183) (lf 2031851) (lf 11745239183) (lf 11745239183)) (lf 68723839311931) (lf 61029808365639) (lf 3547567)) (node (lf 1270064574820999186) (lf 1153027620231053472) (lf 62129856913457) (lf 3441009)) (node (lf 127005875314855) (lf 7449862223) (lf 8523833435) (lf 2031644)) (node (lf 132503030849705) (lf 778331) (lf 3350935) (lf 15772074038)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 12550856883) (lf 8389304349) (lf 3195163)) (node (lf 29139004497941) (lf 139100905971885) (lf 1941739) (lf 3375445)) (node (lf 53330676293657) (lf 125908377182341) (lf 1007667) (lf 3441023)) (node (lf 1433763) (lf 14027432081) (lf 69827243663455) (lf 15436374118))) (node (node (node (lf 13221666949) (lf 138552693194836) (lf 13221666949) (lf 13221666949)) (lf 1098981675319459988) (lf 17114603743) (lf 3260715)) (node (lf 30238247673875) (lf 140200686117051) (lf 139104127590605) (lf 3277151)) (node (lf 1859747) (lf 745549) (lf 1859795) (lf 105563317338136)) (node (lf 15906349229) (lf 1531270608053633044) (lf 141304359002337) (lf 14228455508))) (node (node (node (lf 1188959098322862084) (lf 139653010145376) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228358203) (lf 59930162274341) (lf 3506487)) (node (lf 118209782145159) (lf 35738356260897) (lf 132507192058063) (lf 3408231)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 16712130775) (lf 12214255644)) (node (lf 16040452263) (lf 1761433) (lf 9482770506747171700928) (lf 12080472116))) (node (node (node (lf 44532435656713) (lf 17047576702) (lf 44532435656713) (lf 44532435656713)) (lf 35738221977645) (lf 13208337187768711561254) (lf 3342661)) (node (lf 2214830101) (lf 680003) (lf 13577312605488510992464) (lf 3391859)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 16980598971) (lf 1376419)) (node (lf 97318390276241) (lf 8255135771) (lf 3547567) (lf 139650191573046))))) (node (node (node (node (node (lf 155653) (lf 12885778496) (lf 155653) (lf 155653)) (lf 132503030800529) (lf 8389353557) (lf 3391763)) (node (node (lf 82814444134824463330082835) (lf 17047683198) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723839311901) (lf 1071983720075411622) (lf 3342663)) (node (lf 14966595735) (lf 1859779) (lf 141303419363565) (lf 3187075)) (node (lf 792726454291169416) (lf 62128917192783) (lf 8389615677) (lf 12885426211))) (node (node (node (lf 872488965) (lf 2031811) (lf 872488965) (lf 872488965)) (lf 29140480991253) (lf 12839492374437837766684) (lf 3178789)) (node (lf 46732801187861) (lf 69823350956091) (lf 68727060930661) (lf 3359063)) (node (lf 15100813457) (lf 15503909063) (lf 2023669) (lf 9663905808)) (node (lf 1417261) (lf 8855446076609906966672) (lf 1720444884026638398) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 1396149973036711958) (lf 1843297) (lf 3211569)) (node (lf 47832446984211) (lf 140200686117039) (lf 9298226494919463764140) (lf 3473761)) (node (lf 10773348923200854310916) (lf 1794253) (lf 16712114405) (lf 125354526933016)) (node (lf 4228243495) (lf 52232641372183) (lf 141304358904001) (lf 1376363))) (node (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 12685107355) (lf 1099008066820260004) (lf 3277119)) (node (lf 1261021641035644936) (lf 11806208975238779502624) (lf 140203773452463) (lf 3228009)) (node (lf 10846928735012479320070) (lf 1695823) (lf 16577781943) (lf 14362001436)) (node (lf 62126769446959) (lf 16711852185) (lf 3187075) (lf 13087719478)))) (node (node (node (node (lf 9518817198302440767492) (lf 138551351017536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959857203) (lf 8389402709) (lf 3375385)) (node (lf 12013723795) (lf 95509714830349899919622172) (lf 62129454243941) (lf 3260747)) (node (lf 18143888220177) (lf 11953868503918561476612) (lf 141303419117745) (lf 3416479)) (node (lf 385069) (lf 12396716465226540220432) (lf 1153060609606975724) (lf 1597603))) (node (node (node (lf 2483134469) (lf 123159530176596) (lf 2483134469) (lf 2483134469)) (lf 1387141674136010772) (lf 69825498701911) (lf 3211559)) (node (lf 117110136283283) (lf 69823216705591) (lf 110016382146554406048989228) (lf 3490135)) (node (lf 303139) (lf 13356277897) (lf 2007219) (lf 16644177936)) (node (lf 7315234853) (lf 14698586323) (lf 9445881521099734106302) (lf 16912769148))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 855784546461073558) (lf 6913040483) (lf 3424565)) (node (lf 10268893319) (lf 17114325179) (lf 62129856897071) (lf 3228003)) (node (lf 99517145063557) (lf 1925327) (lf 16980549845) (lf 131951596797976)) (node (lf 7449600047) (lf 1540282755446259734) (lf 141304224686305) (lf 17047027838))) (node (node (node (lf 11342585993) (lf 16107044971) (lf 11342585993) (lf 11342585993)) (lf 1548349) (lf 1892455) (lf 3440961)) (node (lf 10268893333) (lf 869299194305052832) (lf 9372022478413690945710) (lf 3285391)) (node (lf 96218610196615) (lf 6375989319) (lf 2056315) (lf 876572)) (node (lf 11216124826914795126800) (lf 2039961) (lf 3260675) (lf 125356540198966)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 12282405043) (lf 8389402653) (lf 3490073)) (node (lf 29138736029715) (lf 106115557138605) (lf 909419) (lf 3211601)) (node (lf 53330676293661) (lf 15369674949) (lf 1153054011597390000) (lf 3359103)) (node (lf 1433773) (lf 132506252353743) (lf 1139548161054703804) (lf 14362632278))) (node (node (node (lf 10000343173) (lf 15772319828) (lf 10000343173) (lf 10000343173)) (lf 1098981675319574676) (lf 12913288357932669026382) (lf 3162411)) (node (lf 810731505810817156) (lf 11732696719070832541742) (lf 132507057823917) (lf 3293533)) (node (lf 1351843) (lf 1712265) (lf 2023603) (lf 11275534360)) (node (lf 12684992677) (lf 8043744303020015894674) (lf 9408965512754617893054) (lf 12215189558))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 1107989974220062870) (lf 1876069) (lf 3359031)) (node (lf 118209782145171) (lf 17114325167) (lf 69826438291503) (lf 3506533)) (node (lf 125905692565637) (lf 1679437) (lf 16443416757) (lf 1335324)) (node (lf 16040468655) (lf 1843415) (lf 141303956250817) (lf 123157382692916))) (node (node (node (lf 13892722831) (lf 16912449643) (lf 13892722831) (lf 13892722831)) (lf 33539064504349) (lf 61029808136231) (lf 3178821)) (node (lf 1270064576834273307) (lf 1153027620096835744) (lf 62129856716849) (lf 3457393)) (node (lf 127004935774343) (lf 14966989007) (lf 8523833403) (lf 16912449564)) (node (lf 132504104607919) (lf 745555) (lf 3416479) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 1925187) (lf 1335443) (lf 1335443)) (lf 12282388627) (lf 12839492374438240485452) (lf 3326235)) (node (lf 46731190542357) (lf 864795044787683500) (lf 1958123) (lf 3391829)) (node (lf 53330676293649) (lf 1630279) (lf 811091) (lf 3473791)) (node (lf 1532079) (lf 132506252353741) (lf 69827243532351) (lf 876579))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (lf 1499191) (lf 17114587355) (lf 3309867)) (node (lf 47830433718291) (lf 106115691372719) (lf 139104127590573) (lf 3318163)) (node (lf 1351717) (lf 745551) (lf 1859763) (lf 10201096216)) (node (lf 1433647) (lf 14295916693) (lf 141304359002305) (lf 14362673238))) (node (node (node (lf 9731907719) (lf 126459138850916) (lf 9731907719) (lf 9731907719)) (lf 4228341787) (lf 13134568226422340206660) (lf 3522871)) (node (lf 7896026202252887867526) (lf 35738356162593) (lf 132507192058031) (lf 3424615)) (node (lf 1368103) (lf 893005) (lf 16712130743) (lf 12885426204)) (node (lf 16040583343) (lf 1843413) (lf 9482770506746634698944) (lf 15772057652))) (node (node (node (lf 44533509398537) (lf 16644964464) (lf 44533509398537) (lf 44533509398537)) (lf 35738221977629) (lf 13208364209916567142438) (lf 3211591)) (node (lf 4093911069) (lf 811075) (lf 13577312605488510992432) (lf 3424627)) (node (lf 8486322024707295297670) (lf 13893165199) (lf 17114816731) (lf 12080021539)) (node (lf 132503030833321) (lf 1126021967331868826) (lf 3383707) (lf 13087801408))))) (node (node (node (node (node (lf 286725) (lf 15772155968) (lf 286725) (lf 286725)) (lf 8855301943827497320592) (lf 6107602973) (lf 3522835)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 33538661785629) (lf 1108012517094375590) (lf 3162443)) (node (lf 999903581619536014) (lf 1613893) (lf 132507192107217) (lf 3219847)) (node (lf 92919873962120) (lf 62128917192781) (lf 1711436586065690684) (lf 12886237248))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 1387141674136125476) (lf 1826911) (lf 3227941)) (node (lf 83417800140907063963435012) (lf 35738356211759) (lf 62129722662989) (lf 3408215)) (node (lf 15101075617) (lf 15503777927) (lf 2056437) (lf 116557896908816)) (node (lf 3288703013) (lf 5839167571) (lf 14093884496544365527102) (lf 2031651))) (node (node (node (lf 10134560903) (lf 16644751446) (lf 10134560903) (lf 10134560903)) (lf 1396146124410372118) (lf 1585320401457250336) (lf 3326257)) (node (lf 47832446984199) (lf 17114341567) (lf 1957999) (lf 3490145)) (node (lf 99517413531813) (lf 1925325) (lf 16712114389) (lf 126454038577176)) (node (lf 3154436111) (lf 1540282755446358086) (lf 141304224751857) (lf 1925288))) (node (node (node (lf 92919001325701) (lf 16644882534) (lf 92919001325701) (lf 92919001325701)) (lf 16845873339) (lf 1062975421309026468) (lf 3350935)) (node (lf 1261025489527685128) (lf 1441187619047604256) (lf 131407143362735) (lf 3178861)) (node (lf 10847144907794593103878) (lf 5436465223) (lf 16577650871) (lf 15033171996)) (node (lf 35737416605713) (lf 2040033) (lf 3195139) (lf 116560447045686)))) (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (lf 3557187603) (lf 6510256157) (lf 3408153)) (node (lf 14161207443) (lf 106115557187765) (lf 197919140266084) (lf 3293515)) (node (lf 35736342732825) (lf 11953940561512599404548) (lf 1153054011731837136) (lf 3473789)) (node (lf 876589) (lf 15101206735) (lf 9445872513900345131196) (lf 14227767331))) (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (lf 103915996881045) (lf 69825498701903) (lf 3227943)) (node (lf 99516071190661) (lf 69823216672815) (lf 110016824868412175078228012) (lf 3539287)) (node (lf 319523) (lf 1630345) (lf 2056439) (lf 10200776728)) (node (lf 11879686309) (lf 14295916691) (lf 9445881521099733975230) (lf 17046683683))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 1107989974220161190) (lf 106993846205060452603936802) (lf 3473717)) (node (lf 12282175639) (lf 12819292335) (lf 69826572574799) (lf 3375461)) (node (lf 125906229469349) (lf 1794243) (lf 16980549813) (lf 16644243480)) (node (lf 91277957943850287122137102) (lf 14967038151) (lf 141304224686273) (lf 100067638165556))) (node (node (node (lf 11342651529) (lf 16108052592) (lf 11342651529) (lf 11342651529)) (lf 35738222026805) (lf 57731273482279) (lf 3506497)) (node (lf 720660063086346376) (lf 1153027620231151792) (lf 1974385) (lf 3375473)) (node (lf 127005338443943) (lf 7449731143) (lf 8523849851) (lf 1925148)) (node (lf 106114751783081) (lf 1117015867253227672) (lf 3293443) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 12550840499) (lf 8389304397) (lf 3522841)) (node (lf 46730922074131) (lf 139101174472885) (lf 876643) (lf 3293521)) (node (lf 35736342700049) (lf 15369543813) (lf 1007715) (lf 3383707)) (node (lf 1417379) (lf 15101206733) (lf 1153060609204256956) (lf 15033172003))) (node (node (node (lf 11074084997) (lf 131955623329876) (lf 11074084997) (lf 11074084997)) (lf 1098977826827436180) (lf 15101321435) (lf 3195179)) (node (lf 954846693886673028) (lf 106115691405495) (lf 139104396091597) (lf 3342685)) (node (lf 1368227) (lf 114362498449544) (lf 2056419) (lf 98966247473176)) (node (lf 11611185293) (lf 1744981) (lf 141304359002361) (lf 12886278208))) (node (node (node (lf 13745036271623) (lf 16644833376) (lf 13745036271623) (lf 13745036271623)) (lf 9076653868811560468630) (lf 55531981545509) (lf 3408183)) (node (lf 12282159239) (lf 1581121) (lf 110620845065368920025317422) (lf 3539301)) (node (lf 125906229436549) (lf 663629) (lf 17114800375) (lf 1376284)) (node (lf 12819226791) (lf 16711950551) (lf 141303956119745) (lf 125356405981236))) (node (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 68723570860085) (lf 13208364209916567371846) (lf 3227973)) (node (lf 1270064576834265106) (lf 565315) (lf 62129722499121) (lf 3482023)) (node (lf 127005875364007) (lf 16040730831) (lf 17114833147) (lf 17046683676)) (node (lf 132503030849681) (lf 1007707) (lf 3449251) (lf 16644489270)))) (node (node (node (node (lf 1597587) (lf 1925315) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 12839492374438240485404) (lf 3391773)) (node (lf 29138736029701) (lf 1135012671898730668) (lf 1925347) (lf 3473749)) (node (lf 10805780625) (lf 56630687948871) (lf 811059) (lf 3506559)) (node (lf 1925295) (lf 16175079633) (lf 1720444884832075870) (lf 1925155))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 34638307680295) (lf 17114587351) (lf 3326251)) (node (lf 30238247673863) (lf 12953575607) (lf 130307497500845) (lf 3375457)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 1728691) (lf 116558433779736)) (node (lf 3288719399) (lf 1098995421161226388) (lf 141304358969585) (lf 15033761888))) (node (node (node (lf 92919001325703) (lf 15772450916) (lf 92919001325703) (lf 92919001325703)) (lf 8254873627) (lf 13134568226422340206628) (lf 3391803)) (node (lf 1253401) (lf 35738221944865) (lf 140203907735759) (lf 3457383)) (node (lf 30239724199943) (lf 15906513101) (lf 17114783975) (lf 548892)) (node (lf 16040452239) (lf 16711950549) (lf 9482770504547611443392) (lf 16644472884))) (node (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723839311925) (lf 131407143297191) (lf 3227975)) (node (lf 4093878293) (lf 1614019) (lf 13577312605488510795824) (lf 3539315)) (node (lf 97318121824421) (lf 16040845519) (lf 17114816699) (lf 12080930868)) (node (lf 132504104607917) (lf 6510305365) (lf 3178761) (lf 116561118134336))))) (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 1466419) (lf 8389353501) (lf 3178773)) (node (lf 10403094675) (lf 68723570810925) (lf 1108016365720617126) (lf 3195211)) (node (lf 999903581216882830) (lf 55531042086981) (lf 141303419363505) (lf 3375485)) (node (lf 96768366002312) (lf 62128917192721) (lf 141304224768189) (lf 548899))) (node (node (node (lf 2483101701) (lf 17047249022) (lf 2483101701) (lf 2483101701)) (lf 1387141674136125460) (lf 53332690034775) (lf 3309861)) (node (lf 83418980840616371454885892) (lf 69823350956087) (lf 62129722662957) (lf 3424599)) (node (lf 1008911880453030032) (lf 8486466157489704943750) (lf 2007267) (lf 123154966773776)) (node (lf 4094042157) (lf 6107619411) (lf 141304358887615) (lf 2031779))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 1396149973036613654) (lf 1153045214564843680) (lf 3375413)) (node (lf 10268893331) (lf 12819325111) (lf 69826572574823) (lf 3514795)) (node (lf 95119098552453) (lf 1695939) (lf 16712114357) (lf 10201423896)) (node (lf 7449468967) (lf 1540282755446358038) (lf 141304224751841) (lf 2031784))) (node (node (node (lf 11342520453) (lf 138553901154406) (lf 11342520453) (lf 11342520453)) (lf 16845889723) (lf 1099004218327990436) (lf 3375425)) (node (lf 1261025489527668744) (lf 1441187618913386528) (lf 8855513644349823500462) (lf 3309933)) (node (lf 10847144912192639614982) (lf 6376005711) (lf 17249018101) (lf 15301640220)) (node (lf 62126769446957) (lf 1843353) (lf 3227907) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 14227767363) (lf 1204357) (lf 1204357)) (lf 3959873587) (lf 8389402701) (lf 3424537)) (node (lf 1220629) (lf 139101174472891) (lf 1925227) (lf 3342667)) (node (lf 53328528777241) (lf 15369609413) (lf 1153054011731837104) (lf 3506557)) (node (lf 876591) (lf 16174948559) (lf 1153060609606975676) (lf 14228414548))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 846776247694688404) (lf 69825364451415) (lf 3309863)) (node (lf 117110136316053) (lf 11732417495893935570990) (lf 139104396091621) (lf 3195229)) (node (lf 417827) (lf 1712325) (lf 2023651) (lf 10200834072)) (node (lf 12685025453) (lf 14698602707) (lf 9445881521099197104318) (lf 17046986878))) (node (node (node (lf 13356032135) (lf 15033262176) (lf 13356032135) (lf 13356032135)) (lf 1107989974220161174) (lf 15504023779) (lf 3506485)) (node (lf 100615582834823) (lf 140200551833775) (lf 69826572574767) (lf 3391845)) (node (lf 125905424130181) (lf 1925339) (lf 16443547861) (lf 139648178307096)) (node (lf 11879702695) (lf 1761493) (lf 141304224555201) (lf 116560312827956))) (node (node (node (lf 9731956871) (lf 2031723) (lf 9731956871) (lf 9731956871)) (lf 35738222026781) (lf 57731273252903) (lf 3522881)) (node (lf 1269787) (lf 1153027620231151776) (lf 62129856913489) (lf 3408241)) (node (lf 100616656707719) (lf 5302181903) (lf 8389615675) (lf 16107044892)) (node (lf 97318524493969) (lf 1794139) (lf 3326211) (lf 12214689846)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 12148170899) (lf 5704884253) (lf 3162395)) (node (lf 15944596496389) (lf 139101174472877) (lf 1007723) (lf 3342673)) (node (lf 53328528744465) (lf 125908377247941) (lf 1007699) (lf 3408255)) (node (lf 1925293) (lf 16174948557) (lf 2089087) (lf 15033720928))) (node (node (node (lf 11074183301) (lf 16644735060) (lf 11074183301) (lf 11074183301)) (lf 9002857884217955877012) (lf 15101321423) (lf 3244331)) (node (lf 1237015) (lf 12953575611) (lf 139104396091565) (lf 3211615)) (node (lf 1466531) (lf 647245) (lf 2056371) (lf 100065759117336)) (node (lf 15906218149) (lf 5704818709) (lf 141304359002353) (lf 1597608))) (node (node (node (lf 13745036271621) (lf 138553498501216) (lf 13745036271621) (lf 13745036271621)) (lf 1531963) (lf 57731139018789) (lf 3424567)) (node (lf 14429905047) (lf 35738356260913) (lf 140203907735783) (lf 3359079)) (node (lf 6641602578041397330052) (lf 630853) (lf 16712130791) (lf 12080021532)) (node (lf 11745419407) (lf 2040023) (lf 141303419248833) (lf 126455917625396))) (node (node (node (lf 1187857) (lf 17046683755) (lf 1187857) (lf 1187857)) (lf 68723570860061) (lf 13208364209916567371814) (lf 3260741)) (node (lf 14698373275) (lf 581699) (lf 62129454063665) (lf 3359091)) (node (lf 127005875298439) (lf 14966972615) (lf 16980599003) (lf 1376291)) (node (lf 106114751766697) (lf 745499) (lf 3514795) (lf 138550679928886)))) (node (node (node (node (lf 873787397950718084) (lf 16107724912) (lf 873787397950718084) (lf 873787397950718084)) (lf 33538661834789) (lf 12839492374438240419868) (lf 3440925)) (node (lf 46730922074117) (lf 1564735) (lf 2056427) (lf 3490133)) (node (lf 12953329817) (lf 56630687883271) (lf 679987) (lf 3539327)) (node (lf 1925307) (lf 15101206673) (lf 1720444884832075838) (lf 1925283))) (node (node (node (lf 4764803079) (lf 126458199326806) (lf 4764803079) (lf 4764803079)) (lf 34638307581975) (lf 17114587343) (lf 3457327)) (node (lf 47830433718279) (lf 140200686117047) (lf 8855504637150434525356) (lf 3408225)) (node (lf 55528894341157) (lf 1695949) (lf 9224480056518695862450) (lf 117657945423896)) (node (lf 4228259887) (lf 1761367) (lf 141304358969569) (lf 15302197348))) (node (node (node (lf 11342520455) (lf 16644866148) (lf 11342520455) (lf 11342520455)) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 3277117)) (node (lf 10330320810210796666888) (lf 1441187619047702576) (lf 140203907735727) (lf 3506535)) (node (lf 56628540203047) (lf 15906480325) (lf 17114783959) (lf 1597468)) (node (lf 1450033) (lf 2040021) (lf 9482761497348356702400) (lf 138550545711156))) (node (node (node (lf 7674638256168252850312) (lf 139654083887216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738221912093) (lf 1108016365720846534) (lf 3260743)) (node (lf 85835946946058649289785356) (lf 1630403) (lf 13577312605488242360368) (lf 3252619)) (node (lf 792726454291169416) (lf 16040714383) (lf 16846119099) (lf 12214255651)) (node (lf 106114751733905) (lf 8389402715) (lf 3211529) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221e18e84290789 0x94a444c27b0ee1 0x1b02125c24b0a66 0x8e2129c60f0e02) (w 0x93a117c22f0a56 0x15b42d042398426 0x222e1d283c68d83 0xae615c82c30341)) (q (w 0x1b3a161c5170b41 0x223637786cf8e16 0x182c2fd86a30795 0x1642448c0e5111f) (w 0x89a2c8c5950a4a 0x224e10485958142 0x194a44ac7150d45 0x225e30586538e2a))) (q (q (w 0x226610480e10486 0x1c2c384489b8142 0x11942938468913b 0x178c311814288cb) (w 0x1202234c00b0bc2 0x38244fc5330a76 0x131c2cf48a18182 0x229644a860a9147)) (q (w 0x146412148a7878e 0x1c6432c88a98b42 0x1a9c35585f50bee 0x22b628f83c69157) (w 0x162a457c2090485 0x1c4a458c54b0aea 0x26411348b38e2a 0x220245ac51f04f6)))) (q (q (q (w 0x200245bc5470a9a 0x202a45cc5c90b8e 0x22ee45c88570baa 0xb0615b82c10341) (w 0x22f63ee83df0f9d 0x202445fc3df0ff9 0xfac1f088369183 0x23161ef873c9187)) (q (w 0x232646188c78e9a 0xfac465c3e710a9 0x1d341f28740919b 0x1c2c30e48cf919a) (w 0x15d42dd858e8c3b 0x1a8c38a869891a3 0x2154092880891a7 0x235e46983c491ab))) (q (q (w 0x1bde2fd86f70a41 0x202a46cc70b0cd1 0x203246dc5c10b6a 0x236e46d88850b92) (w 0x163a46ec7050d0d 0x1c5435e48df8aea 0x238e222871311c3 0x1112325c7010c95)) (q (w 0x1b1422248e58d7a 0x23a633688e78bee 0x220444185bb1011 0x1bd435448db91b6) (w 0x194c32348eb8dba 0xb1415e87f891db 0x23c6168824a91df 0x23ce2b082d1049d))))) (q (q (q (q (w 0x1a8a47ac70b0d35 0x1b1c36248e191c2 0x23de46c86488d8b 0x9761fc825d01e9) (w 0x8a21fcc56d0b39 0x23e634f85f70c9e 0x62247dc5170b39 0x163247ec1f7028a)) (q (w 0x23a417348ff8aea 0x53442e81a091d3 0x1682480c133028a 0x24162b68903854e) (w 0x1862483c7150ccd 0x199c17246198e0a 0x242e38985fb1213 0x199a486c7150e0d))) (q (q (w 0xb94120890f8ca6 0x192e325822a9223 0x1dc2489c1450341 0x7dc0d0491587d6) (w 0x7240e28240922f 0x7261048228838b 0x24662aa85591091 0x20da48dc7150dd9)) (q (w 0x164248ec7dd015e 0x14dc2c6491f895e 0x243c17249218a56 0x18862fb86209247) (w 0x24962a0854b106d 0x1a32493c14d0461 0x64419e863b0d76 0x15342a087dc9253)))) (q (q (q (w 0x24b60b782509257 0x24be05582170465 0x187a498c20105d9 0x163a30fc0ff0c96) (w 0x24ce2a6864b852a 0x18f60c885f10c79 0xf1249ac561049d 0x5bc12549378586)) (q (w 0x24ee2bc81a09273 0x94249ec4c70b45 0x84c119493f8a56 0x250e0d681a09283) (w 0x7a4a2c70b0c91 0x193a411c7a71046 0x252634f89478d8e 0x23e610488f90771))) (q (q (w 0xf661ec83eb1089 0x252e36886f50d39 0x92a4a6c45f0772 0xb240d0494f82d2) (w 0x241e48387128593 0x1a7a485c90b0b45 0x16d42b4469f8d8e 0x8040c449518aaa)) (q (w 0x4cc09a818492a7 0x1c5638a86d692ab 0xee24abc56104a1 0x18ec0c849598a3e) (w 0x1c4e48d87128c77 0x162a48dc173030d 0x13142d1495b8a56 0x257e0fd818892bb)))))) (q (q (q (q (q (w 0x258625b81fb0a25 0x143a4b1c2c3078d 0x61a4b2c189036e 0x243c17049678402) (w 0x25ae153824092d3 0x1ee2384c8d90e11 0xc4c23348d982e2 0x25be2bf853e92db)) (q (w 0x135419e88dd0dd1 0x1aac49b44d58552 0x19642fa85f70e32 0xa9c21582410cae) (w 0x17de38086a68beb 0x240c353c3c50e32 0x10ac2fa85190a3e 0x1ba62ba85a88beb))) (q (q (w 0x195e38c87010cad 0x179a46ec5a10482 0x2c31b89378dfe 0x6c40db818892e3) (w 0xa640d049738982 0x24dc34442918522 0x8d249bc33d0016 0x82411249139226)) (q (w 0x25de37f868892eb 0xf124bcc2130469 0xa9c172497b8856 0x25fe28e824092fb) (w 0x17ba4c0c2090481 0x6cc0d045ef8be2 0x8e411a8233058e 0x86429f45f18426)))) (q (q (q (w 0x1aae36386aa9307 0x8640d049858cb2 0x26261538980930f 0x1cf44c5c40d0e59) (w 0x151c2b4498d87be 0x26462ab8568931f 0x91a4c9c5410ad1 0xe941e249958cb2)) (q (w 0x23de47b82e0932f 0xf342d44999844e 0x6821e6c5690a4a 0x1c242c2499b8afa) (w 0x267613e82e70e13 0xf2c4c2c9850489 0x1ee24cfc0c10412 0xf7c3f249a187be))) (q (q (w 0x26961ef883a9347 0x1d8230ac5f90c29 0xe1c22249a78826 0x26ae04d87569353) (w 0x2a4d6c5430ad1 0x224a2f3c5e90bce 0x150c23045e984d6 0x234e469897a935f)) (q (w 0x26c60ea81cf05d9 0x8c21d7c3af12dd 0x99c29f49b38426 0x196e2fc865a936b) (w 0x7220b6c16d0341 0x17e432841c98142 0x19464b881908bf3 0x116a31bc6370321))))) (q (q (q (q (w 0x1a2419e49718a2a 0x26de14681a08d13 0x127c29b82651225 0x1bce37a86f29227) (w 0x16f443e49b98d86 0x171443f487d8b6a 0x183243ec87d110a 0x1dba43fc6490e16)) (q (w 0xdc11949bb8136 0x26fe0d98232937b 0x25aa4e0c0a10451 0x26aa491c2a71246) (w 0x146448149ab8142 0x271633582e49387 0x16824e3c4bb08c5 0x23d430649c98a32))) (q (q (w 0x178c2f0800a9397 0x27360b887c88bc3 0x1dca4e7c10f0ee5 0x182c4e780e10136) (w 0x3041e486a30bf6 0x17ee1d2831b0fee 0x17ea351c08d0a7d 0xc8c423898d139a)) (q (w 0x263644a86468bf7 0x30445088a50791 0x26141e448a5874a 0x273e04d8758939b) (w 0x17ea4cdc49f1335 0x48417545fb8816 0x274e206875a93a3 0x1624eac5fb0b92)))) (q (q (q (w 0x183a2f1c5e30bfa 0x275e335860f8e02 0x5c43aa49d981c2 0x1d642fa877493b7) (w 0x27540ad831b13b6 0x275620685fb0b6a 0x178e19e85e30d09 0x27544edc40d0ec5)) (q (w 0x15d42d549d58646 0x277e1d2897a93bb 0x16724f0c40d0eb1 0x27542b449e38a32) (w 0x17ee2fd85410aae 0x20a24eac5571325 0xc6c3f285f50646 0x1ff42da883b02b6))) (q (q (w 0x23642fd89d50b92 0x11122fac3df0bf6 0x192411344f389e6 0xc6423345f38be6) (w 0x236628f83c88c93 0x275617389d701c9 0x17ec1ef84131071 0x17ec1ef87610bea)) (q (w 0x17ee4d388388beb 0x16ca4f2c54308c5 0x27407349e785a2 0x185e381861693d3) (w 0x251e3098947044d 0x22d43b949eb81c2 0xf2c470844493db 0x1eec21587ca91c3))))))) (q (q (q (q (q (q (w 0xeb410d853e93df 0x17d61f585f493e3 0x161247bc8f70449 0xb9a4f9c4a9050e) (w 0x75c03a44f589ea 0x46c089872280eb 0x1c8e14989b683af 0xeca4dbc1b30539)) (q (w 0xf943de49f5811a 0x27e6476822693ef 0x243e172890f048d 0x1ef24fdc4390b51) (w 0x267c3f449fd82e2 0x233c41e87d313fa 0x151c2d4842507ca 0x56c2b483cd0a4a))) (q (q (w 0x17d423e831b0aae 0x11f61f28858879b 0x22921e6c5f5079a 0x1dd42d4c09b021a) (w 0x20ec3e581710ff2 0x1d3c1ea83dd1092 0x1754406831b07d2 0x1d3e1e685f510b2)) (q (w 0xb9a4fec0990ec9 0x16a43b249d993b2 0x200418d83df1056 0x1ef40b887e90b82) (w 0xf343a785bf0bea 0x16fc41e85f5119e 0xc8c2fa83cd0e9e 0x16a620c8764879b)))) (q (q (q (w 0x16923a7c51d08b9 0x14fa4ffc4750a2a 0xd3c24e881d13ea 0x146c23a481d893e) (w 0x1fa500c3c913eb 0x131c2ce407180e2 0x1c4e38984fe9407 0x1212502c7010e31)) (q (w 0x26ca503c557089e 0x208a4dec213137a 0x243436b40d381a6 0x112c25184770b0a) (w 0x243638586d88daf 0x13e026804f04a1 0x26cc04280371045 0x13a2504c2130466))) (q (q (w 0x134c4944a0b86f2 0x146c23c4a0d89a2 0x28462278480941f 0x1b6c27d87010de1) (w 0x131c36b46f188ee 0x223427d4a138ada 0x285e28a8474942b 0x1b6a4a5c94b08b5)) (q (w 0x1bd436e4a05940a 0x11e4486869a8dbb 0x243625185848d37 0x1226262831b0911) (w 0x26da368c6f50da1 0x26de11a823304c2 0x28660ad831b0909 0xf2250dc1750499))))) (q (q (q (q (w 0x163443a4a0f941e 0x20d4263882e943b 0x2060da8080943f 0x8c20dac1d11285) (w 0x8d24a1c5270a76 0x2a510c5270a76 0xb3c16445ef8bde 0x288e0ec824c8593)) (q (w 0x84c11c81d504a1 0x14b42bc81a1144b 0x28a62258476944f 0x8d2515c5630471) (w 0xa7c12549bf937e 0x28be2d18a2d82b6 0x932337c6710cdd 0x28942f84a31853e))) (q (q (w 0x28ce044853e8be3 0x28d609282c105e1 0x28de00a800d0169 0x168a51cc04b0499) (w 0x1c0436d4a3b940a 0xa5c14781a08db7 0x28fe15e824a947b 0x16c42d684df1335)) (q (w 0xcf44bb86749483 0x7f41794977861a 0x14b42d84a438526 0x12403a45af8b5e) (w 0x1d624d84ea8093 0x139a193c2ff064d 0xc0c22844e78936 0xece18083b288a3)))) (q (q (q (w 0x5e20bdc13502f5 0x126c2744179826a 0x12fe24c84be89d3 0x130a260c4990981) (w 0x4cc0ab44c38932 0x566099815882af 0x8e2275c5471365 0x151c4bc45b18ab6)) (q (w 0x29162ad898e92f3 0x282a0dac1330369 0x12442564a0b8936 0x12ae24884aa895b) (w 0x58a0b3c12d02cd 0x4b40b24163825a 0xc3617a830c82cb 0xc2a190c2f70641))) (q (q (w 0x1254226430b85ea 0x50e0958142889b 0x25b248dc05f1235 0x15244e3496d8a9e) (w 0x19262a78648938f 0x244a4b2c1fb12c9 0x12644b949138a4a 0x284e2458a1292e7)) (q (w 0x1b5a506c4931419 0x4ac23446d78916 0x17b62f6800a88d3 0x2a2f2c5e50015) (w 0x180c041400b8bd6 0x20e30280828bd7 0x642301c6330321 0x18e40c846058c6a)))))) (q (q (q (q (q (w 0x18ce31f81cc8323 0x97a0e6c6410399 0x1a1419e425f8cba 0x18e6343833c8c6b) (w 0xcf231fc68b0679 0x1a3c19e46418d1a 0x1136365844c867b 0x148232ec6f90a41)) (q (w 0x1bf429046858df6 0x17ae38585ea8a43 0x197212fc70b04bd 0x1bd4319465d8e16) (w 0x1a1638086848c67 0x20a309c6c70c25 0x19c40e640838ce2 0x180e3818602839b))) (q (q (w 0x1aba31ac7030c69 0x1c142f246718e0a 0x181638286048bcb 0x189231cc7050c71) (w 0x1bfc31646258dfe 0x19d637f86748c5b 0x1b8a33ec6ff0cf9 0x1bfc22646878dfe)) (q (w 0x19de3758676889b 0x2a33fc6eb0cfd 0x1bac0c8400b8dd6 0x18fe375863e8323) (w 0x1a52340c6bb0d01 0x1aec359468b8d76 0x17b635d85ec8d1b 0x18a2320c6bb0c81)))) (q (q (q (w 0x199430d46298cca 0x18c633286308c37 0x1912300c6650c01 0xd1c00f46458cca) (w 0xc06180801e868f 0x7a17ec2fd003d 0xbfc00f46658f12 0xc0e181801e85ff)) (q (w 0x7a1a0c341003d 0x1edc00f434d869a 0x1a56408801e8d1f 0x7a357c7fb003d) (w 0x209c00f46b3904a 0x1b1e40f801e8d77 0x7a365c813003d 0x206400f46e38fc6))) (q (q (w 0x1bd640b801e8dd7 0xd4200fc75f003d 0x1e2c1a8401d803a 0x4e00983508df3) (w 0x1be200cc01906a1 0x4e422843518f3e 0x1996094866488a3 0x26f2181c1390605)) (q (w 0x4c422646f98a8e 0x1a3e3bc868e889b 0x1aba34ac78f0d29 0x1eac35946af8f0a) (w 0x1aee3d786ba8d67 0x1b2a363c7a30d8d 0x1e0437146cb8f26 0x1bae3cc86ea8dc7))))) (q (q (q (q (w 0x7a37ac7970de9 0x324357401f8ea6 0x82c32846fb819e 0x744114651841a) (w 0x1bf643880130032 0x1bfe0b885630909 0x1c7c380c65b0485 0x15e40fd829a8e07)) (q (w 0x12bc2c8858b0a26 0x26dc12647058a92 0x131c5178a288e17 0x12fc0dc858e8ea7) (w 0x26fc14e82328ebf 0x8d22bec5370afa 0x24d23c0c14d042e 0x52c11a47898592))) (q (q (w 0x1e7e2a682130f17 0x162a2bec5250af9 0x22ac445475f8ebe 0x1ede0b884808f5f) (w 0x1b4422e47e389ae 0xaec178464d8c9a 0x204601b82308ff7 0x163a409c6730615)) (q (w 0x256411348178a5a 0x24ea40cc94511ea 0x207e2c8858f0362 0x179a412c5750b59) (w 0xe1419e48278172 0x129427c49358706 0x256610882429277 0x15e42c740b98172)))) (q (q (q (w 0x2e0058608937b 0x11d2304c0910bd9 0x1402517c44b098e 0x16ec4124a4788b2) (w 0x2f605e88269493 0x1af432d88b31151 0x161443948278d92 0x2432454c491092e)) (q (w 0x6443314a4b8ada 0x34a158c2590562 0x7042cf40d381b2 0x18d43484a4d837e) (w 0xb44412438b8716 0x1916322833c8d23 0x28a2005c00b014d 0x2502053c1c1037a))) (q (q (w 0x116a527c54d052a 0xa544d94a518896 0xafc1764a538a9a 0x254048842094ab) (w 0x1a2431f85e70d62 0x125c249859c812b 0x29661ad845a94af 0x10b422283690b39)) (q (w 0x25c64b8858494b7 0x2976099803b05f9 0x153414c84b711fd 0x15342db88de94bf) (w 0x190437384aa94c3 0x136c0ba84808957 0x298e2db8a5e8dcf 0x7400980190d95)))))))) (q (q (q (q (q (q (q (w 0x198c1594a659082 0x198e20987708567 0x299e307866b05c1 0x164a4ebc9d701cd) (w 0x270c1214a698af2 0x29024e1c6531166 0x16ba535c5c30572 0x12dc2c64a6d858a)) (q (w 0x2972537c1a10522 0x196c3704a718032 0x1c2638482e094e7 0x225e0728897048d) (w 0x23ca53ac8f50771 0x16d447f40d781ae 0x7f40f981a091ff 0x4dc099823083e7))) (q (q (w 0x297e52f82b883fb 0x94e07382530889 0x29de33386530485 0x270a53cc0ab05fd) (w 0x183c4e249c3854e 0x114624e8450938b 0x242615389c31211 0x35a408c8110465)) (q (w 0x12d44584a7b8426 0x286e1668a1a94fb 0x29fe51486db0cd5 0x16ca053c0a705c9) (w 0x57c120443d887a 0x5841224241854a 0x18ec31b85ed017a 0x2a060b4824c817b)))) (q (q (q (w 0x165c23f83cd0901 0x9f42c243cd8aaa 0x2a1604683b29507 0x27721bbc377064d) (w 0x12bc2c54a878ac2 0x2a2e28b83c69513 0x2772546c4a108b5 0x22544454a8f8b76)) (q (w 0x2a4e1c385009523 0x19ce2f086730619 0xdb426785731251 0x22cc1e285a30b42) (w 0x17d42404a95912a 0x16f42b445f588fe 0x2a6622789ae952f 0x281a511c1db1445))) (q (q (w 0x28e42d84a9b82ee 0x15a251cc2130ab6 0x113c2fa4a9d8b8a 0x13342ce4a9f8aae) (w 0xf2c47584749543 0x264e2e489929547 0x2092475c8eb08f1 0x1c545004aa58aaa)) (q (w 0x2a443054a01912a 0x2a9e502859e9523 0x11724a5c94b0771 0xf22554c44b0916) (w 0x113c29f4aab8182 0x8241134aad8a86 0x2ac604c80e0955f 0x2292559c11901c1))))) (q (q (q (q (w 0xa9c4554ab58136 0x10343ae4ab78856 0x1724325475d901e 0x2ae64a482268c97) (w 0x41226fc4df0b5d 0x28c1134abb83ba 0x1e062a88780957b 0x16ba55fc1b702ad)) (q (w 0x1632560c4dd087e 0x12ec2a48575052e 0x189631281429587 0x1b52380c7010d59) (w 0x191c1134ac58bf2 0x19743524ac78dee 0x2a962da8aa49593 0x9f4565ca7705c1))) (q (q (w 0x2b3e2a38232959b 0x12fa568c543152d 0x15642b44ad386be 0x2b5e13e889295ab) (w 0x13e256cc4af08c5 0xee222dc45b111a 0x223617a82f90142 0x89a56dc56b0cb9)) (q (w 0x45c4d44add811e 0xbae16082ea95bf 0x1972544c5491511 0x32c0764ae18412) (w 0x2b8e22784668197 0x90a55ccab90771 0x304572c209054e 0x2ba61f2882095cf)))) (q (q (q (w 0x168a27ec6f309f9 0xf7c3ae4aeb91c6 0x1d764108ae9102a 0x612574c11305c1) (w 0x5c40c24aed82e6 0x12bc2db858a95df 0x279a578c5490aea 0x150454e49e78ac2)) (q (w 0x2bce29e824e953b 0x8d257ac17104a1 0x208257bc2130aa2 0x53457b4af987d6) (w 0x2bf6033818495f7 0x228257fc27d05c1 0x22b41224b018142 0x4c00e86949607))) (q (q (w 0x13a2582c8330032 0x8541184b0783a6 0x7b448b4b09829a 0x2c2e2b1824c922f) (w 0x2c361ad83f10679 0x24a24c1c5631305 0x55a587c2ab055a 0x113c37f4b118076)) (q (w 0x2c562a38ad49627 0x90a543c2c9150d 0x225432980c1115a 0x6e413081a0962f) (w 0x5fa58cc58f0b16 0x89a58dc0370066 0x1a407646518ca2 0x51c0fc818280d3)))))) (q (q (q (q (q (w 0xdfc273406380c6 0xd9419041dd83ba 0xa9c215896286ff 0x4a42a385f0963b) (w 0x1e4258fc55b0f3a 0x1c642d04b2187ae 0x2dc58f46858d0a 0x2c7e07380e5011e)) (q (w 0x1992591c31b0795 0xa4437c8233010a 0x16c451c824d02d2 0x151c109879d0252) (w 0x3543324b258ab6 0x151c1098233010a 0xb341488b278df2 0x28ca594c1290f3a))) (q (q (w 0x19942288a3384ce 0x5140b781710342 0x151c109879d0252 0x9443bb8b2b8ab6) (w 0x8cc37c855b1652 0x1e7416682910462 0x2ca610985470252 0x8c4594814d0eed)) (q (w 0x1e7409482cd0522 0x1dda594c5470426 0x1d42592cb29164a 0x299c0704b29821a) (w 0x2ca404780b714cf 0x2c943d487510506 0x5fa594ca39053e 0x6bc58d4b2d835e)))) (q (q (q (w 0x2cc620c878c965f 0x21459486650162 0x2ca63a88b250f52 0x61c3078053163d) (w 0x98417081b50cd6 0x84c3ce824d053e 0x1a8a58fc26b0ab6 0x5c4332891308a2)) (q (w 0x52c58f804b02d2 0x156c094877715f6 0x8cc1f287950232 0x84c59489790a8e) (w 0x1a8e15d8a808097 0x1e0c3bb8b270e46 0x84c3ce81290096 0x2ac598404b8ab6))) (q (q (w 0x16c44db87510f52 0x4a4512879d0e46 0x84c0258b250a8e 0xcc0c44b1f8ab6) (w 0x9440b78b1f0cca 0x151c3918213136e 0x6840d981af164a 0x289409485b104c2)) (q (w 0x1ddc3ce855b0096 0x1ddc0a68b2a8253 0x4a437c82330462 0x12c2d88a2504a2) (w 0x12e2ad85470426 0x12c094c3eb0e5d 0x154c058878a8097 0x36606c892c8ccb))))) (q (q (q (q (w 0x6123bbc5631435 0x1e923c5c14b0066 0x5d4508404b8096 0x23ee47d83c68f3b) (w 0x1e9229ec53d0469 0x304122492d87ca 0x26164c283c69423 0x3043d683a50856)) (q (w 0xf7c3c885550f1a 0x4bc0968b15131e 0x24b43ca804b0efe 0x15744ee4a1b8252) (w 0x286c3d24b1589ae 0x2c7e2da87a49437 0x1cba592c5c90f49 0x1e441f58b1d0182))) (q (q (w 0x1aac496879507ae 0x25ac32d871f0cb2 0x12c3bf812d025e 0x286a025c7ad0f4a) (w 0x2c7c0254791964a 0x12e50d87910f06 0x167a3c8ca3b08ed 0x2842496c2a70cae)) (q (w 0x1e32096c12f025a 0x10ac2ce496b87be 0x17044c74a118ada 0xf7c205878c9437) (w 0xf943ca804b0f52 0xbae08f82ea8097 0x1e362a8828d1611 0xef2025c04b0f49)))) (q (q (q (w 0x1e9251dc54f0626 0x135c1e64b1f92d6 0x2c7c20c8750964b 0x724476812c8ea3) (w 0x4b6025877b0256 0x4a258fc06d01d9 0x15a2094c7a5025a 0x4a43bf812d8ab6)) (q (w 0x1d443d487a50a82 0x16430089348253 0x15c407389a9088a 0x193c37b86130d8a) (w 0x28408c82290c8e 0x24002812f0e5e 0x1e6c3c381310256 0x1e84025877b074a))) (q (q (w 0x17243c187ad0856 0x16d42e285c70f2a 0x1e9409487510f52 0x164b587a507d6) (w 0x1e92004c3550841 0x145c4bd4005800a 0x1e72025ca5b06ca 0xafc54741298ac6)) (q (w 0x122447d412b8ac2 0x149c1e6412f8796 0x4c62de84d70ad2 0x1d2002c0051641) (w 0xdd6287851306ea 0x122625a839b0a25 0x1e92397ca051405 0x2be439d4005800a))))))) (q (q (q (q (q (q (w 0xbee17d844c8e77 0x1cea226c54111fd 0x16ec5614751911a 0x1dfe2db8b148ef7) (w 0x4c23c1c5551435 0x155c2fa41318aba 0x1e1e2ae87e28beb 0x192a3cac5571559)) (q (w 0x159406c464b8a8e 0x1e6e2488b0c81b3 0x28ba3cec5511611 0x15d42be47a18916) (w 0x1e9629188168afb 0x297a3d4c54b11bd 0x153453745c38b86 0x120c29784868f5b))) (q (q (w 0x121e2aa8ad08907 0x1caa3f1c5b511bd 0x208a40bc7c700d6 0xcf2446c7c700be) (w 0x182246fc3fd0812 0x29c2304c005012e 0x50411448ff803a 0x19ce002867292d7)) (q (w 0x8aa502c5b90dd1 0x274c40049499292 0x2c0a50dc8c107ca 0x111a517c653112a) (w 0x15843484a5f873a 0x29be54880e08d23 0x11da538c0ad0df5 0x25fe0e081bf12fe)))) (q (q (q (w 0x612548c0bb078d 0x24da556c05d02de 0x222c1e280bb063a 0x1adc2194937800a) (w 0x2c453c46398c72 0x1adc19483bc8d6f 0x30c10882448653 0x178430380a494f3)) (q (w 0x138c2d940a5800a 0x1ba62da86e88c0f 0x30406180c50149 0x6f40e384fe814b) (w 0x2a8628b8aa0837b 0xb7a561c8e31405 0x29de153820914ee 0x24a2389c7130b45))) (q (q (w 0x117c22e8359094e 0x10bc2ce4359800a 0x1a0c1904ad18ae2 0x10bc218892895f3) (w 0x82c2ca4b03800a 0x2c262dc86908b2b 0x2c363af84bb0b15 0x14e629385390779)) (q (w 0x283258ac3550889 0x142f04a0d800a 0x179600285e48bc3 0x179a2f7c0050bdd) (w 0x142f645e7800a 0x18ee002863a8bdb 0x18da31ec0050c79 0x143014637800a))))) (q (q (q (q (w 0x181600286048c07 0x24a20c8c0050321 0x1404a4929800a 0x2e002800a812b) (w 0x2f2158c0050561 0x1454a40bd800a 0x2c3e0028b0e952b 0x592002c0050ca1)) (q (w 0x1ac2328c5ed0c5e 0x260048b218c7e 0x2c9e1c581e51251 0x1eda594c55b1539) (w 0x122c3c847b7889e 0x17f2595c44b098e 0x25ac598c0590bc2 0x2ccc01384689667))) (q (q (w 0x1fe259ac0a11382 0x2cde09685690aaa 0x2ce631b862d02c5 0x168a374c5550dd1) (w 0x10ac2d14b3b8862 0x15542ab8868967b 0x2d060608a6e967f 0x6437a4b438136)) (q (w 0x2d16428801d0026 0x2d1e25a83970a19 0x144a5a4c5ef0679 0x6025a5c39d095e) (w 0x256a01ac187006a 0x2643b0495b8a6e 0x4d40b64b4d8142 0x54e0a9846482db)))) (q (q (q (w 0x64e0c9819b0535 0x66e21484270d11 0x93c4c3c169130d 0x1e225a7c55b0496) (w 0x2af24c3c24b130e 0x158c57a4abd84f6 0x824060824295eb 0x127424d85f496a3)) (q (w 0x2d561f2885096a7 0x158c3db4b5396a6 0x1a2433e832096af 0x71e0e381648cfb) (w 0x21c25a9cb5310e1 0x15b44514b5987d6 0x2d6e30a80e29147 0x179a4f1c9e3044d))) (q (q (w 0x17242c54b5d8086 0x127c43a88710a82 0x102c4194b5f8932 0xf941ef8b4516c3) (w 0x21c41a7834b068a 0x102c5a2434596be 0x2d7e0608a2e8697 0x2be25b1c0c10795)) (q (w 0x147c5554af98bde 0x15042c54b65848a 0x11825b3c499093e 0xf1a588c4631622) (w 0x15745474b698186 0x2b7628f8adc951f 0x10ac08c80c11211 0x10ac55b83ca9213)))))) (q (q (q (q (q (w 0x2db6089876c96d7 0x67442e890108c5 0x240624e8499033e 0xcd25b7c3e510e1) (w 0x10f443c450b8a16 0x4ec0c2443d854e 0x127c14f843c96e3 0x4541c4443d8936)) (q (w 0xa9c2af887896e7 0x263c14d443d887a 0x67c0cb844d0b6a 0x65e2aa83450932) (w 0x67e43a83df16c1 0x157e438844d832e 0x27ea5b0c3eb0e91 0x127c2af88510b7e))) (q (q (w 0x157e43885550936 0x151c109881d04a1 0xf5c42045bf8ab6 0xfac3a4890913f7) (w 0xd14402885103be 0x9b413c863c96eb 0x266426984d111be 0x94414f82071216)) (q (w 0x28453780b70496 0x21042df842b0fb6 0x206c247811907ae 0x21445a9886303be) (w 0x156c4198345100a 0x21e45b78b750fe2 0x21c45b088710abe 0x21d22afc87107be)))) (q (q (q (w 0x3145074b6796ce 0x102c5b34a0f863e 0x2dde08c82e496eb 0x2de629185330461) (w 0x127c135827d1439 0x5f42314a1d8932 0x2dee2af849d0932 0xeec04483d70765)) (q (w 0x156c10989790a7e 0xd3c0ce849f02f6 0x151c0be8b53093a 0x1db25bec55f10e2) (w 0x3044ec4b7f881a 0xf441f188410e92 0x20140ef8b7f1066 0x5bc3f88871068a))) (q (q (w 0x9ac047855f16fa 0x2dfe1a2880516da 0x1fc40ad81df1221 0x20145b68b7d02de) (w 0x151c1188207068a 0x5f45b7885116fe 0x20ca488c8710abe 0x10943a483df1682)) (q (w 0x21e442085b316b2 0x244414f82a7087a 0x23c5b68b7f16f2 0xd14402849b093e) (w 0x21445be816f0fe2 0x21c42af817d16de 0x248c2268878887b 0xd1440281df0232))))) (q (q (q (q (w 0x2df40b787f102b6 0x8d41038b6f10a2 0x157c2a3817d087a 0x5f64388b6110e2) (w 0x20cc1f2840b10a1 0x21c42a0854510ea 0x30453b8878887b 0x15a450e87f10aaa)) (q (w 0x1d240ef843d025a 0x1f6c1a2880516b2 0x21420bec87102fa 0xf441ea883316ea) (w 0x5f6438817d1082 0x131c2458a7f05cd 0x164c43c886d04d6 0x102c43a81970b8a))) (q (q (w 0x56c0ef8499093e 0x159c5bd885d0abe 0x2d4c431817d10e2 0x1d241a288050232) (w 0xf7c419417d96b2 0x2d54438817d032f 0x27920bec7c510e2 0x2d421a2c49d0932)) (q (w 0x222c0cb43d192d2 0x30450887190bee 0x21e442084c70856 0x1db20cbc5550ab2) (w 0x15a42a288330832 0x12742fa8863032e 0x126c0be850f10da 0xfac3a48b670932)))) (q (q (q (w 0x2dd4419417d96aa 0x1fc42ad85690a8a 0x67a0becb5502fa 0x5f42ea88510b92) (w 0x22b438185a2832f 0x10ac06082a7156e 0x5e45958900887b 0xecc2d88015053e)) (q (w 0x16fc29f881d02b6 0xd3c0ce849f0426 0x21b42da88790a82 0x21442fa88630b8a) (w 0x127424d817d0b8e 0x26a459941798ab6 0x18542fc86c501ce 0x1d4c28c86e10dbe))) (q (q (w 0x24da0cec48b1406 0x17dc20483b90612 0x67438b871911ea 0xe941fe881b091e) (w 0x29bc05d80bf016e 0x280a0cec42b0142 0x22cc4e0834f8a32 0xee435086990bf2)) (q (w 0x26bc1a283050276 0x1f6c050819d10ba 0xf7c41983a502f2 0xefc215843d0fe2) (w 0x17d443184c70932 0x1714436849d0936 0x1d2408c85b510f2 0x21440cb880507d6))))))))) (q (q (q (q (q (q (q (q (w 0x67c4fd817d0b8e 0x11cc46e417996aa 0x10ac55b8b6b115a 0x5f606082a7087a) (w 0x1c0a0cbc13b0455 0x24140cec8ab115a 0x280a0cfc2a70182 0x241c16f43458d4e)) (q (w 0x24c05e43b39146 0x11361358226817b 0x1672247c42b16c5 0xcf2216c42d09a2) (w 0x2a841e244998862 0xffc49a436586ca 0x2fc2f7449b888a 0x24d4222449d8176))) (q (q (w 0x156608c8afe893f 0x30401f803d16c9 0x159e1cf84468abf 0x14022dfc6050c55) (w 0x16fc0b245d586aa 0xaa4151863a8b7f 0xcae19584648e07 0x131c501851508ed)) (q (w 0x1d4e0b08a0e8e93 0x72e0e181cb08ed 0x21c23b6c11f163d 0xd9c27f417982f2) (w 0x10e4584436786e2 0x17bc18f83c88f8b 0x1c0c59d47db893a 0x20161838a588fe3)))) (q (q (q (w 0xcd240dc11500b1 0x1ac420f481d873e 0x1bc19348338c7e 0xdee19a807f06f6) (w 0x8e2420c09b0ea9 0xdc05a4239857a 0x237a428ca4f14a6 0x15ac2ce485d893a)) (q (w 0x21b6153859e90c7 0x19ca438c3570ce5 0xa44bb48758052 0x21e61e480e306d6) (w 0x21e246ec02901cd 0xee41ab888b07e2 0x9ec1154879874a 0xa2c0c8865e9203))) (q (q (w 0x197e23985a28517 0xbdc05f80bb0ce5 0x9e409f822a920b 0x206e01f881a9223) (w 0x2b4419084710ded 0x11c6459833b07ea 0x248e14a85cf05e5 0x25a63a48a2d1279)) (q (w 0x12124f2c179144d 0x4d40d049fb82ee 0x93c12882b50576 0x125437b4a0f82f2) (w 0x15c419e4a1d892e 0xdb62d185a106da 0xc32028c06f00a1 0xd5c20f86b10cee))))) (q (q (q (q (w 0x12b61ad84ac80df 0x19de20a84030d11 0xee2513c4af08c9 0xd6c2ea487190e2) (w 0xd9e1b383f11066 0x17562b082bf1491 0x16b210fc21f0ded 0x1182516c561057e)) (q (w 0x166c37b4a498a6a 0x15742718a048b37 0x25660618958940b 0xb82108c2110b36) (w 0xae207cc0fd01f2 0x5e40d040fd82f2 0xae60bc82c08343 0x1c8a160c1790be1))) (q (q (w 0x5e40da459b82f2 0xb260bc82c8836b 0x28f22f8c1791469 0x5e4148472382f2) (w 0x1e260bc87888523 0x207a009c1790025 0x5e400c481f82f2 0x760bc801c8033)) (q (w 0x29aa3d6c1790f59 0x5e40f94a3582f2 0x170e0bc85c283e7 0x2a1a51ec1791631) (w 0x5e448b4a5382f2 0xbae0bc82ea922f 0x2d3a47fc17911fd 0x5e40b64a5982f2)))) (q (q (q (w 0x5e60bc898682db 0x92a11ec23d0ded 0xa9431d498781aa 0x7400c86ea94d7) (w 0xb445854a7f8026 0x2bfe051872c950f 0x1d923a5c9bb0e95 0x26c3b249bb824a)) (q (w 0x5a42cd4b098e82 0x26ac57f87349633 0x2bfe16881789357 0x7f42dd85c31261) (w 0x207a2e1c54d052a 0x153414a892303da 0xbbc15a8916903f 0x245c3fd492385e6))) (q (q (w 0x1fee491828f0e46 0xa4426fc2d309bd 0x86408082689247 0xf22080c1790342) (w 0x273c39b4179807e 0x9b413c863a9263 0x1d0405087d2939f 0x4dc0998234963f)) (q (w 0x2cce225845e9657 0x181a5a7c16b0309 0x2982303c55d05a6 0x61a491c5b71246) (w 0x10343ab4a618406 0x15602a80e496a7 0x68249cc0cf1271 0x50a5aac1f103f6)))))) (q (q (q (q (q (w 0x5344d94b5983ce 0xb1c0d04b618aa2 0x10343ba42c7859a 0x7b40fb810096c7) (w 0x162a080c2bf05da 0x2d962a68575096a 0x1dca5b3c1451365 0x26a25b5c40d0816)) (q (w 0xa442c749a98236 0x1aac1e24b6d8a9a 0x2dd6018887096df 0x2dee4268b131095) (w 0x143a5bec21b15e9 0x11a25bfc4d703f6 0x682234c03104f2 0xc245a442b5856a))) (q (q (w 0x2e0e1098af49703 0x2e1657a853b0dfd 0x25640b2c1c302c9 0x5c45854a7994f2) (w 0x207e2e7881e970f 0x6825c4c16f130d 0xb1c4a74b8b84d2 0x2e3e14c8b8d8522)) (q (w 0x1fea5aacb55030d 0x6225c8c5cf024a 0x2e4e0a6878d122e 0x17c2065c05d0195) (w 0x17c614b828f122e 0x1bd215ac2bb0569 0x23725cac0d101aa 0x133c2cf48dd821a)))) (q (q (q (w 0x1b3c2258804972f 0x2c4c50587b6900b 0x8645aa47b78ac6 0x5c45c28af5065a) (w 0x6ae0d5822496ab 0x2e662e58393088d 0x13ea526ca4d05bd 0xb3455d4b9b899e)) (q (w 0x2aee37f84811416 0x2e7609b8af50f31 0x2a2425785491491 0x2e7e2e682ec9493) (w 0x168a0b1c1c302c5 0x19ca0e3c981038e 0x8a41ab803108aa 0x84c38544558772))) (q (q (w 0x1df44bc87a68ce7 0x344411470b8266 0x282c240477d81aa 0x1dc404d874c9743) (w 0x2e9618283349747 0xb225d3c9b909fd 0x1584126817f035e 0x2eae20688549753)) (q (w 0x103442b4bad87ce 0xb341264baf8ee6 0x1cd25d8c29102d2 0x76c505473587d6) (w 0x2e1457a889f0496 0x2341804b8582e2 0x1aba5d9c4510a7e 0xb1c068824d1632))))) (q (q (q (q (w 0x166a58cc21301aa 0xd5c41946a38d46 0x2ede20c8880976b 0x26fc5c6479f8f3e) (w 0x106445b88810466 0x1e7c3d382130efa 0x2cb45bc479f8ee2 0x5bc12882c7028a)) (q (w 0x2a4411805d1272 0x1e9c10980cd015a 0xa440b4878a80bb 0x1e9c109877d1022) (w 0x24e620c8881116e 0xb1c4f2894f1715 0x26cc05a8145010e 0xed449c8b8f1022))) (q (q (w 0x22dc02e87a70426 0x1e7c3b884191102 0x61c196848280bb 0x84c4df82c68f3f) (w 0x2eca45bc05d0a8e 0x244e0b481711226 0x52c45b8a39049a 0x84c57d89790466)) (q (w 0x22de02e85470ab6 0x24e61248b2f058d 0x4b4193850b0311 0x284c542876f0692) (w 0xefc22887670a7e 0x1bc2285c7690ab6 0x1424224876f098e 0x62423384a103be)))) (q (q (q (w 0x14262a38465148a 0x9943b7895f0539 0x14243b3850b1426 0x84c1da84190ed2) (w 0xa76135854705aa 0x1034284c3e510ad 0xa4414e850b8ee6 0x9340ad816902e2)) (q (w 0x52c01980391272 0x3ac05a800d0df2 0x84c1da88b7010a 0x2d214ec05d0ab6) (w 0x6c0088b2b019a 0x1742a383b5053a 0x10341f48b44853b 0x7c1a68341068e))) (q (q (w 0x1d921f4c0ad0152 0x142c20c840b07ca 0x2244f2853e8de3 0x2d8405a814508a2) (w 0x1bc414886f909d6 0x4d40b782c107d2 0xa745c18a2504a2 0x151c2ad8213076a)) (q (w 0x161c522429d80ba 0x156c10984510a7e 0x288c046879f0a8e 0xb2414881b50d76) (w 0x2bec126867304c2 0x52c10989bf0466 0x244c2ad854712f2 0x151c1198afb0ab6))))))) (q (q (q (q (q (q (w 0xfa64bc814b0426 0x11413081b5030d 0x8cc1f48a3902de 0x151c109870b12f2) (w 0x3a45d486ba87d3 0x8b40428213015a 0x3a449c80b481d3 0x51416440e9810a)) (q (w 0x3a437c84eb0d76 0x2142ad8213049a 0xed41f580b481d3 0x1dd420c88848b0f) (w 0x5a414886f08ce7 0xa7416a83e901d2 0x161a074c3b500ba 0x21407485878df2))) (q (q (w 0xb5402e829d07d2 0x3406780b481d3 0x3ac05a40cf810a 0x33c074801101d7) (w 0xb541da83e9010a 0x26da074c29d00ba 0x19ca1f4c2330522 0x94409a829105a2)) (q (w 0x84c2d8855b144a 0x68451986ba8e17 0x2d840a2845115fe 0xfa438586f909d6) (w 0x2894128813502de 0xa740748b830b62 0xb5402e855b0a8e 0x293c5db405d8426)))) (q (q (q (w 0x2b44288bb681d3 0xed404280cf1046 0x33e404877101d2 0xa4c2cd82b5129d) (w 0x8e629182388527 0x5bc13480871045 0x14b44a7824b0342 0x26cc0a28a0f056a)) (q (w 0x33c14982391022 0x1e9c404877101d2 0x52c58c40cf8426 0x84c4bc8233137e) (w 0x202a074c5470ab6 0x5a411cc2910832 0x2d437c8939049a 0x1d6c0748a71010a))) (q (q (w 0x33c2ad8213076a 0x166c15a8a8081d3 0x156c1098acf137e 0x84c35142938a8e) (w 0xa4c0428587053b 0x3a6067855b01d2 0x6c00880eb1655 0x33c2a383b501d2)) (q (w 0x2244da81a081d3 0x2d84357814508a2 0xfa411c86f909d6 0x16c45c185470eb6) (w 0x9440b78135144a 0x3ae10980cf0ab6 0xa74507814509d5 0x3a4128813501d6))))) (q (q (q (q (w 0x84c02e80cf0ab6 0x33e1f287d280bb 0x282a074c14715f9 0x227c37f81db16aa) (w 0x156c128853b0496 0x8e60d1892881d7 0xa4e3ab840d019d 0x4b202ec05d0fba)) (q (w 0x174c09643e98b92 0x2234042824a8b0f 0x1e2c0c0818503a2 0xa440b4814d15f6) (w 0x1e9c440885f16c2 0x1abe0358a608d47 0x120237cc4190ee1 0x272c45044db89b6))) (q (q (w 0x2aaa385c3a50772 0x784171479f91d6 0x1a608e806885c7 0x43408ec3e70e99) (w 0x20ca428c8550ee2 0x10dc5cc48b7860e 0x25645ae8246886f 0x18e43448653054e)) (q (w 0x3841b583090c16 0x1d3455a8b430e16 0x105c20288cb1746 0x472428c8510ee2) (w 0x1fd43ae88510182 0x10ec37e411d90aa 0x232e206877090a3 0x23ae2158ab71115)))) (q (q (q (w 0x299a08ec8cb0239 0x244e3a6826b1746 0x1e9c42a88d5103d 0x220440fc8cb1012) (w 0x17437c811d1273 0x184c3558878823b 0x257e32a865911ea 0x285a4dac5cb1511)) (q (w 0x81c11849b7898e 0x10ca489c9130486 0x18fc35c8913054e 0x2d0c1b58417080a) (w 0x15440868ab512be 0x2e8c3a6877110be 0x2c6c0ea81a08867 0x85c2c680b50976))) (q (q (w 0x8bc11882ed0a6e 0xa543c685cf122e 0x110c1f384331012 0x1e9c3fa875d076a) (w 0x220442f814d0aa2 0x18fe46588548867 0x271c0d044338866 0x1d345d687708d73)) (q (w 0x10cc489c0c10f1b 0x1743fa811d0df2 0x1e744a186b8823b 0x6140c481cf0522) (w 0x4341538a668867 0x6844468b4e8d73 0x271c10b803905fa 0x8bc4a1823108ce)))))) (q (q (q (q (q (w 0x1e760a687a70f3a 0xcf43a9c7530bdd 0x179c0cd49bf910e 0x283e1f5811c9397) (w 0x10ce0a689550865 0x90a509c15b0309 0x206c5554a178caa 0x184c35580e101c6)) (q (w 0x2d6c356481b8182 0x20e07980829447 0x28ce04d810d0e15 0xcf432982110bdd) (w 0xfc4218860b063e 0x4345a088a1114a 0x69427d4a4f874a 0x27164e288a089f7))) (q (q (w 0x167a530c3e50239 0x29c645982430a32 0x263a540c05f15d9 0x2a1614a85c90f4a) (w 0x2a262aa85b5131d 0x283c567c98b0e81 0x196405c4aed94c2 0x215a57fc5ef1036)) (q (w 0x29845b588578b52 0x2c6e2af80e49633 0x2382596c6a50fb5 0x2cbe2148383063a) (w 0x24c45a2c0c111d5 0x10c44b4b4f9612 0x2ad420b867d007e 0x225e0608765021a)))) (q (q (q (w 0x252e183835b1295 0x20cc5198309149d 0xe9444b844b1296 0x225e42582a70b02) (w 0x225a4a5c10d0ec9 0xa9c3d78431085e 0x225e3ae87e90182 0x10ac08c8b4113c1)) (q (w 0x216244bcb4f112e 0x225e544889716c6 0x15a4325c52d0c95 0x293e2a388b91002) (w 0x2a162068a850eb5 0x2bb458c8897149e 0x474507805d14c2 0x132c0af8476912f))) (q (q (w 0x1d9435c88008997 0x8c4047826b052a 0x1bd406082170f02 0x1ae60a687e910b2) (w 0x1d6406088eb0ee9 0x1ae45428781881a 0x17c03383e5159e 0x225c58c84331512)) (q (w 0x283c08e854700ba 0x225e09d8a12823b 0x283e08e83e50fb9 0x1f724a8c54112a1) (w 0x2d4c3e947358e6a 0x47608e8a0f0fa7 0x206c57f80431329 0x20cc300810d156a))))) (q (q (q (q (w 0xc1c18483b7067a 0x38a1dbc0c1074a 0x10c12346018abe 0x26560f182e49037) (w 0x1aac36e871d13fd 0x10c426883c50d52 0x10c41db49ff863a 0x4345a18a33080a)) (q (w 0xa9c3a6875d0ee2 0x214621f8850941f 0x2a5a1dbc42f076d 0x12dc15c4a138aaa) (w 0xa54176858d03fa 0x2a7450d82010a5a 0x12ec15c41fd8a8e 0x17c42c6c58d05de))) (q (q (w 0x50447c4a4f824a 0x10c401f867c94c3 0x1a94071888b0792 0x2932542c3a50c1a) (w 0x24440a080050552 0x1c5c35085f90456 0x29361dc88190cd2 0x126254bc1e31735)) (q (w 0xe94542888b0fb6 0x224c4768b508933 0x2e82567c2a711db 0x2bb60b886ff0eee) (w 0x3aa57fc4c50905 0x87c34c4b1982e2 0x2a8a10fc3b9129a 0x2d424a6c431063a)))) (q (q (q (w 0x2202551c0c112be 0x7742d94b438df2 0x22b41134105820a 0x189e3138142969f) (w 0x2254309869f10f1 0x224c5aac6470c9e 0x206430680e296b7 0x2d245aec031004e)) (q (w 0x2e361638a589717 0x2d6e05080c116b5 0x2ce25ccc3e51685 0x14bc2334b9b8552) (w 0x56c34d4ba18a46 0x92c2d3889e8d37 0x28a22d3c17115ea 0x13c17f4aa7954e))) (q (q (w 0x94434d83b89753 0x119429d8449060a 0x2d54113469b88c6 0x2ece0ad8244975b) (w 0x2eba5dbc3eb1315 0x225c0e44b999732 0x20844af8b55048a 0x24a244bc2090142)) (q (w 0x10643ad4baf899a 0xac60e182b08eb7 0x202a5dccb51048a 0xcc42324bbb8816) (w 0x1b7438e89688663 0x9525dec6a90d56 0x5c43db82cd859a 0xaa40f28b02977f)))))))) (q (q (q (q (q (q (q (w 0x299c4ec8a6f0546 0x275e4eb82e083cb 0x233a5e0c5430259 0xfac3a04bc38816) (w 0x2f1e2a18990978b 0x66a5e4c2870561 0x4d40c04bcb8c5a 0xcb40c34bcd8266)) (q (w 0x16a25e7c1710dfe 0x4241794bd187ca 0x2b1c305826b1602 0x82405083a50dee) (w 0x102c5e88b428def 0x2f4620c872c9687 0x1fa25e9c3e51095 0x2d0c5cc4bd587ca))) (q (q (w 0xc7c18e8b489687 0x2bfe18d8afe9733 0x2d5c3db81db0495 0x4fc1ac4bd782e2) (w 0x19042b984cb0c76 0xff4367865d0dba 0x253435286a90812 0x82421583a51116)) (q (w 0x26fa1acc4c70896 0x17dc36d896b0ae2 0x1c642fc88050cba 0xe9449e871f0e2e) (w 0x30c22582090856 0xc41dc435986b2 0x251447a822910e2 0x3cc30b86228997)))) (q (q (q (w 0x9e4136814307fa 0x8a400180c30bd6 0x8244a284cb044e 0x1fa079c3a5081a) (w 0x22dc1dc407380e6 0x1fe4a288f5157a 0x1ba0a1c3071701 0x2af411483b90062)) (q (w 0x90c32a894511ea 0x2ae2037c209074a 0xc2453046179112 0x7e40f781a08c47) (w 0x1c06380888a8dbb 0x277c2d18473038d 0x262431588951166 0x1a640a0865b0bca))) (q (q (w 0xe941dc88f90d42 0x23ac06180c5054e 0x18f41fe849e838f 0x2152402c27905b2) (w 0x202446d85cf0856 0x20c2f248b78b02 0x25ac02c85ff0c32 0x2ae4350826d0bf2)) (q (w 0xc242f140838772 0x43408a8083060e 0x1fc30680e101c6 0x87c52640838142) (w 0x50c10fc51d0a32 0x129454b45e3841a 0x17bc2f3833d0c6e 0x9e413685f912d6))))) (q (q (q (q (w 0x50c1dc8ab90d42 0x20c37780bb0287 0x16041d285e300fe 0x20e08e80a11686) (w 0x1834352817901c5 0x1c0c5334179817e 0x20cc320827b021a 0x23d448883b9060e)) (q (w 0x20c05f8179128a 0x2844108581074a 0x21ec08e878d116e 0x220c21784310b96) (w 0x20e5a188550b72 0x8ac10684171715 0x284410827b157a 0x23e65da83b88bff))) (q (q (w 0x20845aa85ff0ee1 0x4743c688b70142 0x16e4441842f0862 0x17fe0418b4310aa) (w 0x185a4a6c5ed0e05 0x11a44e046178142 0x2ed2234c0a1044e 0x193c34f887111ba)) (q (w 0x132c306861708d2 0x2844108581074a 0x10bc218811d116e 0x2d0c42a85b91106) (w 0x1e342ff80bb0106 0x23762b18bbe8c2f 0x21c45da80311201 0x1b642fc88f50772)))) (q (q (q (w 0x219426384750dc2 0x185c103851d11ba 0x30405d83c30fea 0x16041d285ff016e) (w 0x1e3445b80a11042 0x10c42e5887b023a 0x21542dc8883085e 0x17fe041885f1686)) (q (w 0x18a41158b5913b1 0x2ed419e827b021a 0x2d5447a83b906ae 0x17fc00080bf02f2) (w 0x21ec218842f0106 0x21542dc85cb1106 0x2844108581074a 0x4743c68b43116e))) (q (q (w 0xee4184885c8003 0x232c0004083874a 0x14060f185008003 0x107c266868d0fe1) (w 0xe2452345ff976a 0xb6416d868b0456 0xcec2b885a10e06 0x24441dc83070bfe)) (q (w 0x17e447a86f30e3a 0x1aa4355810d022a 0x222c53786ad0d4a 0x2845a18581074a) (w 0x1bbc0a142db823a 0xb9a0a1c5e300fe 0x2514381866903ce 0x9ec0868abd1332)))))) (q (q (q (q (q (w 0x12742f686b5083e 0x2841d283b90612 0x13fa20fc0bf0176 0x89c1b28b3b05ae) (w 0x17e444a88b30de6 0x107c35086990d3a 0x2fc0a184cd066e 0x160405082db0176)) (q (w 0xd961d2811d1686 0xdbc0b381e30399 0xf1449b863b0e06 0x17e42fb862b1222) (w 0x1c7c38c85e50bda 0x82c10f859d0612 0xcdc26683650a32 0x2d0c2c083a50286))) (q (q (w 0x2ec060811d0142 0x1a120b3c2db017e 0x17b448884550e06 0xf120e6c3b90612) (w 0x734323889508e2 0xee4184849d0d06 0x2fc05d80a1074a 0x25342d041cd8ae2)) (q (w 0x17e4459891112d6 0x2840e686a10d32 0x7362b880bf0176 0x133c4858b730e25) (w 0xd9631d870303c6 0x244409f84a70c99 0x12742f6869706ca 0x1474105821f0612)))) (q (q (q (w 0x59c19d8339039a 0xe9416d80bb017e 0x278a0b3c11d0142 0x2ed42ff84cd04f2) (w 0x23d438e83b906ae 0x2d5435286ab021a 0x2841d2888b14de 0x24f45cd8748839b)) (q (w 0xf1418d8b1310ca 0x1a6444a87151166 0x89c1dc827904da 0x47405083a508d2) (w 0x172c43d816710be 0x16e444185cf1012 0x20840008b4310aa 0x3043fa80bf0176))) (q (q (w 0x4344f4421f8f1a 0xb6e1ab8bb512ee 0x21d416d831d10c9 0xee418d83571626) (w 0x2254309869f078a 0x20841d286470c9e 0xb6a19dc85f0142 0x23d41dc88710052)) (q (w 0xc7438f87170c2a 0x237443283451406 0xcec10f82070a32 0x30405d80bf0fea) (w 0x16041d281cd016e 0x59c42f811d0142 0x173c40485cb10f6 0x2d0c42a85b91106))))) (q (q (q (q (w 0x87e410878d0002 0x13144328b570fe9 0x15c45688a031206 0x1cac40b881c85b7) (w 0xc6c43a80e7022a 0xf1418280bb017e 0x23d42fb83b910f2 0x1c7c38b87190c2a)) (q (w 0x217c10f833905b6 0x220c404887b02ce 0x21542dc85cf0b96 0x2844108b43074a) (w 0x6000811d0f1a 0x1a842fc896b10b9 0x18ea041c0a10106 0x17b413684590a02))) (q (q (w 0x25ac11389c10772 0x17e447a86f31222 0x111436486bf0d86 0x2841d280830706) (w 0x20e05f80bb0232 0x3741df844307d9 0x2ec43a421f876a 0x232c0004305817e)) (q (w 0xa9c03f8a168003 0x8241d28431085e 0xd960f48a9280ff 0x27721b7c2a114d5) (w 0xb4e2ae84e305a6 0x1be21782a700dd 0x15244da853515b1 0x1c0c171863c883f)))) (q (q (q (w 0x251433689110b2a 0x9ec050860d0c26 0x15c24e42e3821a 0x190417180e101ce) (w 0x4340508417067a 0x159a22ac42f0862 0x115439584698246 0x11c63b88821084a)) (q (w 0x13fe2b1817104a9 0x2d1c4b08075058e 0x12d42c8895b0326 0x10dc21a86fd0736) (w 0x64e3e287a714be 0x1274171805713d1 0x43420b833d0c82 0x14c4024825485c7))) (q (q (w 0x86413183fb020e 0x3dc0d040498536 0x14ac12a83fb02d2 0x1242c785230a52) (w 0x1d2024c2c70aee 0x12244ad81f109fe 0x12207bc4b5168e 0x1f1407b86fd086a)) (q (w 0x1e9c1ce8961058e 0x3dc1b182e281ef 0x64c091872b080a 0x29bc0b380b710f6) (w 0x8743e2888308e2 0x28400088211686 0x43408e885505aa 0x167207bc78d0ee2))))))) (q (q (q (q (q (q (w 0x178c266838311c6 0xe941fe80830a32 0x4642158a6f017e 0x136c0d040838142) (w 0xb1c12a853b0432 0x232c07b42638ac6 0x19d418640f78fea 0x8ac344881916ba)) (q (w 0x3845aa84170c1a 0x43413d80a11042 0xe6c47f430d8ee2 0x1c1452485770726) (w 0x1221c9c9b5083e 0xe5437e8577161a 0x1e9c2b38447071a 0x20645ba822a8093))) (q (q (w 0x19a41cdc94511ea 0x1cac0f483fb85ce 0xe4c43d80490246 0x4410821d074a) (w 0x217c2a482d50142 0x10943b8810d04f6 0xc3405f80bb016e 0x1f144418431085e)) (q (w 0x1fd407b88551686 0x8aa024c11d0f1a 0x79c19d8005004e 0xb9c07382db0552) (w 0x19a4306871705c2 0xe941c9887b0736 0xb544108581043a 0x2ec441827b10be)))) (q (q (q (w 0x21543e28a6f017e 0x1240508771021a 0x3dc3fa80011686 0x220a024c78d023a) (w 0x3de212842b0d22 0x1263c6821f0091 0x224a20fc36b1769 0x1c0416c86ad0bf2)) (q (w 0x8240508b411116 0x21fc58044358182 0x10de104810d157a 0x9e444944898ee2) (w 0xa8415289450c7a 0x10a444d860d11be 0x12225ac1191566 0x12608e878d0912))) (q (q (w 0x20243d38b911685 0xa1444944db8092 0xdac4a28639161e 0x229444d860d06ae) (w 0x1dc40858b010e16 0xe541c686fd07de 0x20842b384470e56 0x49421280c10142)) (q (w 0x6a4145410b90aa 0x7240e180fb04b2 0x196c2fc82451126 0x2d0444587010d5a) (w 0x1fd410480c10216 0x2d0c2c0885509b6 0x4743c680a10002 0x402000c0491012))))) (q (q (q (q (w 0x2080c7fb0aea 0x2dea000c78d043e 0xb742cc84c7149a 0xf241b384f90636) (w 0x23d444a86f302f2 0xd541ad86990d3a 0xe945da88330772 0x2c7c2178431102a)) (q (w 0x21641f58741043a 0x171c2da85c510a6 0x2d0c2c080011176 0x1ac0c44125823a) (w 0x50c0fc884b0292 0x2dc05d80bf171a 0xe9408a8727024a 0x10bc21888150f2e))) (q (q (w 0xfac3a0821d163e 0x16d42e2885310b2 0x160400088bb0b8e 0x29d2092c11d1686) (w 0x966070860d176a 0x212c0a484bb0d35 0x2c645c68143109a 0x2dc05d80bf0786)) (q (w 0x10c440a8797074a 0x87458f855b085e 0x214c42c83eb0e82 0x171c2a085b50b8a) (w 0x2d0c2c080011176 0x49412c4143823a 0x10bc2188815074a 0xfac3a0821d163e)))) (q (q (q (w 0x42e385b510b2 0x50c08e8b430b02 0x79c20b8b02824b 0x276412cc2a30552) (w 0x49413d810d14ce 0xfac58f87410286 0x160445d811d043a 0x21642e28853102a)) (q (w 0x45a185c70b6a 0x1be03f806e824b 0x45a185c71789 0x50e060806e80ff) (w 0x4943f4807f0142 0x20542c088bb023a 0x2d0c2e385b510b2 0x2d5c426407f8002))) (q (q (w 0x1c745688a03098a 0x73444585710d56 0x1e42092c84b102a 0x93c128829f02b6) (w 0x131c4e3853b0892 0x2c645c6884d0292 0x59c4258125016e 0x4742ad83eb0e82)) (q (w 0x20543cb85811176 0x16d442c85c510a6 0x1fc0008b430b8e 0x1fa421a8bc4824b) (w 0x47445d807f024a 0x2d0c00085c70b02 0x2d0c2da8b6280ff 0x496000807f0856)))))) (q (q (q (q (q (w 0x2d0c00085c50edd 0xa2e1f5800082cf 0xe1c0f48ba71351 0xa2e145872c85bb) (w 0x1c5a1b3c07f081a 0xe9449e83590996 0x25721acc2a70412 0x1d0c2658a9f0e2e)) (q (w 0x10340b3438d8e76 0x58c49e416780fe 0xe0c318867d0e92 0x277c2228b15126a) (w 0x225438a88b30d7e 0x20120b1c69911ea 0x9b44e483958552 0xe6c26588b30d92))) (q (q (w 0x39c306860b0c2a 0x58c1dc88710052 0xe941fe84350106 0x29bc05d80bf02ce) (w 0x4941b380a10232 0x1d420b1c11d00fe 0xe940b182f711ae 0x16d43ba8125023a)) (q (w 0x1fc20680011686 0x17244e9807e824b 0x1fe00081251686 0xa2a092c5410259) (w 0x28e08e80a30142 0x58e59483e510a5 0x50c21a416797aa 0x160408e88cf02ce)))) (q (q (q (w 0x2d0c000875d0146 0x59e1f587368287 0xa2e2068b290eb1 0xd9e0a18b430002) (w 0x15041b3812d0fe5 0xd9e03f8b430002 0xfbe4c883eb0e89 0x111e21584350a82)) (q (w 0xe9431185ef11bd 0x136e47580c3018a 0x1c5c4c4865f132d 0x136c07986550d4a) (w 0x1d7405183a513fe 0x23ac06282a70856 0x111c1b3811d0286 0x408e814306ce))) (q (q (w 0x20a1c07f1686 0xd9e03f8b43024a 0x2b42223c60b01c1 0x222c0e686ab0e3a) (w 0x2ce413c8ab889ff 0x280c15182a90a32 0x1c544598749127a 0x2f52280c3b90d32)) (q (w 0x59a1b3c00106ce 0x2d0c0008541025a 0x26443f6416780fe 0x2d0c0008541025a) (w 0x22cc1a7453180fe 0x39c306860b0996 0x140417a8083060a 0x2ec05f84090a62))))) (q (q (q (q (w 0x10ac0b3811914de 0x28c08e83a506ce 0x30446740838286 0x28c5a1858100de) (w 0x59e041875d023a 0x4740b38435119d 0xd641f741678106 0x23ac21a80c50186)) (q (w 0x20c3ae81670856 0x150408e80a30286 0x20e03f8b430002 0x2cda051c12517a9) (w 0x2d0c000854100fe 0x26e422241258106 0x2edc467414389f2 0x1dd21a7c00102cf))) (q (q (w 0x1d7425a4359886e 0xd9e06084350142 0xee41f8841f1555 0x195432c88f50d56) (w 0x1554412829f16a2 0x10dc212836706b2 0x1d741a780a1086a 0x4741d28083024a)) (q (w 0x1fc0008b430b02 0x56c0298b708107 0x17e412280e30392 0xf1c356865b0c2a) (w 0x30410480a1074a 0xd3e4a88774824b 0xd6620681250856 0x1504206812d0eb1)))) (q (q (q (w 0x2834431435986b2 0x72413581a90b1e 0x1aac2fc871d1126 0xaac1fe84090d5a) (w 0xe942158701078e 0x17e42f441a98412 0xe941e386ad0b1e 0x225410884988557)) (q (w 0x251422583090ca6 0x224c5ad8ab90c8e 0x1d9420b858f04d6 0x30410480a1074a) (w 0x14b41f2842f0eba 0x1fc108c5410ad2 0x59c0928359023a 0x2162092c11d00fe))) (q (q (w 0xd6409283e512a2 0x49608e807f02ce 0x4941b3c3e51099 0x264408e816706b2) (w 0x1fa2092c54100fe 0x4941f283ef825a 0x15040b3811d06b2 0x2dc4b4412580fe)) (q (w 0x225438a88b3078e 0x10de3bd80fc883f 0x15d42d5837d1049 0x10340d4876886fb) (w 0x1d520d4c0c10eba 0x12d60928499881a 0x8aa265ca231115 0x12d44fb44f984d6)))))))))) (q (q (w 0x4242c64125824a 0x140626285f4896b 0x14c63a383590f85 0x14c22b3c98f0fb1) (w 0x49440185c907d6 0x49440185c90ace 0x159e1f2884e8a63 0x1692298c1250a62)) (q (w 0x1c5c1e38477047e 0x1f6223bc6a50db2 0x10ac23b8ae11266 0x12542498497074a) (w 0x155443b852d0b92 0x156c3f7855710c2 0x49440185310ace 0x24b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150346227178059522133),(2,51177427936563469212387987540404125700),(4,2515281261345065992355733280669724),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(26,96768366002309),(36,74959636293042663605313601),(37,7748752081750438496603893685411872),(39,1107994922022486151),(40,7305658333200229924999),(42,10330320810210796642311),(46,6752269496495165317172),(49,779215655408902277),(52,84122707067025),(55,11602052036812027049348190679017356138362270040084),(56,7674638264415596716168),(57,7674777876553801015432),(58,1144045712428351662),(63,9482387620504831451221),(64,62870636653088118829883528),(65,6235476935654773530689),(74,20605184092936967036127233118293770244),(81,1153060609538654262),(82,215421516141055859897210675204),(83,7261894951168312449307894763348000),(92,1396149973036507155),(94,28317776302989068642130713966038496449290116964356),(101,761196308224704647),(103,136901278040116),(105,1117010917370028164),(107,140202162446514),(108,968374537145360519),(116,95119098560645),(117,628948804112464204020376158358),(121,567607605341681827318476759867974232473606),(123,77380587624830883626475607),(124,1441187619047448597),(126,1148524020670759074),(128,633902378470036932749730062498),(130,5172633493308612027649046307143830),(133,348490353709677844789381452454102976339993),(142,6235476935654773530676),(146,9335173954784692183104),(148,1071983720276615343),(149,1148557009173881015),(150,140754200461495),(151,63477573991950504935607605853692813334),(152,140204444623079),(161,279807698323500492044639010848),(169,1062975419295572101),(171,810742502202318980),(172,1026919682631049348),(177,1139547607204233312),(178,1324114369768120326),(179,16710803480),(182,1040433780048076967),(188,15348082927575582801927),(189,1035927981531652230),(190,314473646016451012195346997273),(200,1806001728584532012),(201,348491185593042021364687726644726454288534),(203,1387199398966370324),(205,119687567288493311217205314),(206,115759333124481663594061846),(207,38388006882169101775986713),(208,102266259734690),(212,348491185511885118647028872252671392129049),(213,11363685274753373192237),(218,105015844151461),(222,13577312602188096593959),(226,1396146124410445839),(227,1416234810301726839448864548010531077642166292),(228,11363577185613537116185),(229,13208337187768711503919),(230,778600532898859793684434599269204704207767921376775839766),(235,79171347292193),(238,131957436235919),(242,11601851304241952313836607379128857739730062835729),(249,1085473625552068770),(254,77380587629366374728802368),(264,23386847580504401912964619393720272531391896789017),(271,1116946039740997657),(279,103366241058964),(284,428359293447726618612752400430),(286,124826092322162295106363431),(288,11437445232199360462895),(293,104465886920854),(297,29319919473846178935898120),(300,172882219891447854267913174424733117456413),(302,155039394127890),(303,126035017979635242799349786),(305,72846303851796762539081878),(325,9335174030101909774390),(328,1139514621721690274),(329,136901277950004),(334,74356059200793093166407842),(341,348491185633614228616031929718195129360406),(344,38085074315869460290175015),(345,14757962747159199006766),(346,869299743725289634),(348,106115691282594),(352,74357940741665912989597844),(353,1720444882952806462),(355,105015642783906),(356,1148522920622260386),(358,9076622340865188479126),(361,1153061709319823535),(365,63475667403339058339986763196408717377),(366,34156213156237184156049425),(369,95042366040462097220076160584827232745868140478652433),(373,7121289985950399873177),(381,218259904036963),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(386,247614304797868557028076740617),(389,1459212463857246212),(390,337577722284978921760494871287293544701974),(400,1468229558850871302),(403,1035945575865442438),(404,73752334255333115228864646),(405,1062975419496824969),(408,129757741351049),(413,127127681944819381986432197183706473034538959684974284334723907590),(414,15053020595190753755202),(416,923326993851793540),(418,314473646385412919117069566022),(419,932334193106534532),(421,8265123243004034785365),(422,986377388634980484),(423,139104932053020),(424,119860593524899),(428,5192923331456573738354173555417113),(434,111225344855152483302383633),(435,136904633532512),(438,8276168942867201469388755357417534),(439,14905446628856175190060),(442,77380624486822979638263982),(443,1035950524204638342),(445,569517103277352646072343863432),(446,9445881522749001294014),(447,1468229559052197894),(453,277330608654923736974124138512),(454,12505402796521533370921823496929208086821601150819969332822022),(457,633901773564567417594267992233),(458,32154452272425214981885379432336450017872614735925),(461,69288037731723697135210547218877661190),(471,74357940935341591244529842),(473,314474553079777614144354091056),(475,778600532259397070044484079773500874072669070929219215385),(486,1148554810150936802),(488,215421214167891416914290016281),(492,1253462),(500,1139547611298537655),(503,9445854496201957441590),(508,1720444885033402462),(509,1115152969557210032933933118475665126310690822),(527,8377088290750082539626954920484946),(534,14093884496543895789647),(537,1139536611954204808),(538,28412966877254317213392921),(539,9408979014204631015586),(542,38387453493357689371549721),(547,1855500640340590612),(550,1387212592636117012),(552,15436906723),(554,1416241616613699538520195329833520697117450257),(557,279807698323500494243930701892),(562,129757741613220),(564,140752589668497),(568,2854832982907018843016567504792099029407670297),(574,139654687866976),(577,130857387475110),(579,140204444623077),(580,74956610932417540439580697),(583,103367843486942513972305945),(588,11275083861),(589,8276094665860639745236720700375072),(590,15089828501747556081668),(591,8276094662233603991441755060322336),(597,2271899778577775274351287710793772),(598,1639378441399468076),(602,5192923331761572799402319124119585),(607,1080994217999302828),(608,1135039063399170220),(609,1135037413527748780),(613,28412966877232324765974536),(618,172882053839387668386208036979474164097087),(621,1416241616613740103339403075900736559091458068),(623,1153061708514443439),(627,1080995317645164718),(628,1144046262788145326),(629,1121499673590669476),(633,106389641590200916993515552),(634,96718235024267886302036000),(636,1387212592636002324),(637,111225344864161882049978405),(638,15680241429891399680048),(639,778600532898904403342273121190626084319379590086060613654),(640,1121523315975774305),(644,138555176222816),(645,138555176222805),(656,1945622115810689074),(668,124808865546388),(670,1098994319703179412),(684,96718677692073663508422681),(687,103374594950219900188172295),(702,1148555906575147156),(707,1121530463808659639),(714,11363577188362718978073),(717,869298644079460514),(723,9482774998797564321942),(724,123153691705429),(727,1153061708313116862),(728,1121500773102297238),(735,32040297616812779986280454),(737,9408979020801700700329),(746,1148557008100139191),(752,1751936540138848260),(754,1769950938648330244),(755,1787965337157812228),(757,126033542186047456325828627),(758,1823994134176776196),(759,1842008532686258180),(760,77380587521253595929714850),(761,1878034033519509524),(762,1121527164602957921),(763,3449175),(764,3547445),(765,138552692973652),(767,285857938287773657948827913358631050336706019669147676),(768,6937351691901245574964989965533191),(769,1751958533056086060),(770,1769972931565568044),(771,1148555359436914863),(772,14942159953224739758086),(775,3449113),(777,3514649),(778,3547417),(780,3219739),(781,3350811),(782,3416349),(783,148568824309665231264286933004),(784,3514653),(785,30528513261087326856183813),(786,1787984030600568836),(787,1819509227992162308),(790,3252519),(793,128452426897000134244352014),(794,14352044320389790793794),(795,1783483730447679532),(796,311992929976338370547801489474),(797,1819512527466643500),(798,1842030525603495980),(799,16644833365),(800,14942340130748496445506),(802,11252991316006586122306),(804,1031448573777313925),(805,1139547611499864245),(808,30830043577577798159613956),(809,3383607),(811,3137847),(813,3547447),(814,1878068121400131634),(817,16644022369),(818,959366238378991749),(823,3547457),(824,3219805),(825,139654889193557),(826,3252549),(827,14610384314611207356482),(830,262474119257666047147430658054),(831,3285319),(832,3318087),(835,3252585),(836,14610298737421724516418),(839,92368775725188),(840,1153061709319749815),(842,954843394345042004),(849,9150409318808891129956),(851,1724930340168548422),(853,3514711),(855,132502493905041),(857,1134987379439861884),(859,7859209291242790887558),(860,23204159869049341760236600647250965283330566316057),(861,1143994578694602878),(864,1720444885033271358),(866,3514721),(867,1080944183911415920),(869,963850593599782998),(871,3416421),(872,3481957),(875,309521886228302928163606331430),(877,3449191),(878,837766848812695697),(881,819735405523927094),(883,9076883578784056795311),(884,1148557009912447198),(885,1035908187637710950),(888,16913473621),(889,3481969),(890,1008886589873487968),(891,42539210805962582387219449050378444825),(892,16644022357),(893,7084373967159050666048),(894,136354073264332),(895,1040455772025577641),(897,14905541226988472623148),(900,37783433354935644885319712),(901,26297272829385728552280084),(906,3383655),(913,1139516821281816738),(919,13245334269153927553118),(922,12080021528),(932,945894393560867997995703713830),(933,1080947480969519125),(935,13134568226422339821604),(936,186922681524277),(937,67964043233924354043150126101660057604),(941,105561505570880),(942,67),(943,77380587633871627583520972),(950,869287647083937940),(955,127005875388591),(957,1148557008569901229),(958,136351724003460),(959,1148557009375518910),(960,76773504597268781186162713),(961,140204444229813),(963,9408924972110828724393),(964,9408663734191759048854),(965,815244452427899013),(970,9224493560170953719986),(973,1837528577726857282),(974,76473708774690071015497897),(975,2109625644049759195788039638269977),(976,13208440776058035019846),(978,140754468921532),(980,1153061709319676092),(982,633901773896662832675353378978),(983,38386863152510234679238678),(987,76775645023141753464930473),(994,140204712927415),(1001,123157382602804),(1005,8296352310013454361379438493581316),(1009,1148557009912496316),(1021,77380587377132908953485472),(1026,32154296157679423551372336200880341905584842776622),(1032,1098981675319574661),(1033,1747442840008957956),(1035,16644120592),(1036,15384967400829514850324),(1037,11437301115362016935943),(1039,9335169493521765408832),(1041,136349240836228),(1042,9445881522749001416894),(1043,13023973324872827199510),(1056,92364681191445),(1064,140204377366732),(1067,138553498271829),(1078,14093884496544365289527),(1086,1157562001888608368),(1087,2531609),(1091,12618036870511105556559),(1092,136343804420149),(1093,1540282755446382614),(1094,136349240860804),(1095,1265563178176659478),(1096,28412966809682178847457288),(1097,11363577188362450542617),(1098,3383639),(1099,337588190685652091714793988442330560143382),(1100,18740379584583234373206036),(1102,3416445),(1103,130857387319462),(1104,10330568524683647590420),(1105,14093884498193834369086),(1106,26297272838392927807021076),(1107,1265563178176757782),(1108,208924121587772),(1109,12655038443398636167190),(1110,1540282755446104086),(1111,1396149973036736534),(1112,1153061709319864533),(1113,3383679),(1114,11363568183911840456729),(1116,1157564209166024768),(1118,12080283700),(1119,136902083248192),(1120,12885590080),(1121,1253460),(1122,136899398893592),(1123,10201235480),(1124,688152),(1125,16643792981),(1126,1253472),(1127,786456),(1128,1148557009576534204),(1129,12581251468754743345222),(1130,136350247157824),(1132,1540278906014556182),(1133,141295700901952),(1135,15053020599039514230850),(1136,29319919505397767626555414),(1138,1855536379099480096),(1139,1932097572764778528),(1140,29319919473864323226796064),(1141,38386973832974677137874966),(1142,26297272802366881110859801),(1143,106115690905654),(1144,140200014823574),(1145,140200014921878),(1146,3416405),(1147,19647332235247982129479712),(1148,462804624196584106184806590227570263031828),(1149,115465033918161135642271766),(1150,869294245496037512),(1154,247614304797877565876598923268),(1155,3137857),(1156,38386973832963681350451225),(1157,38387453479834795660148768),(1158,14020088513050473963580),(1159,19647332212727234408218646),(1160,11363649248705133256724),(1161,1116940542048395287),(1162,1253404),(1163,869296994543542434),(1164,136905774579798),(1165,127005405552775),(1166,1116976830227316788),(1167,1153060609002873020),(1168,1153060608666992819),(1169,9408979020803646857378),(1170,16980549716),(1171,9003042535651170205865),(1172,262470492037476332793191841836),(1173,16980549684),(1174,11474446838077608960055),(1175,1098995419684708499),(1176,819738700769837077),(1177,1153060609606557877),(1178,123314603042287727034376258),(1180,9150400305009546403904),(1181,111225344864159682825683021),(1182,14093884491596093440062),(1183,1108020210789826710),(1184,1098981675453816980),(1185,124807187701924),(1186,3416373),(1187,1265544484197122068),(1188,1535760461839237140),(1189,1008859097451470873),(1191,855784546259771542),(1192,17114833145),(1193,1085473624411111560),(1194,11342733448),(1195,1148518522240155798),(1196,1396163717401862163),(1197,140754468831411),(1199,6308091860250353609142682482032660),(1200,9445872508950126370985),(1201,115465033918152339079282710),(1202,9445818464102981640328),(1203,1085473624411127944),(1204,7748766888976957276835357435682910),(1205,11363649242107861958661),(1206,125909249728676),(1207,74357940935341590908985522),(1208,940942028867007175288410374204),(1209,9298240007366002417800),(1210,1387141674270367780),(1211,262473514794756239832709087236),(1212,1121496924677243028),(1213,12618144956902162448454),(1214,11806488200064608370720),(1215,886458763716739078921877053478),(1216,1396149973036736550),(1217,75566866777478066511241399),(1218,28412966863738020437475350),(1219,104465886920839),(1221,83569393967128),(1222,2810165),(1223,140754200477877),(1224,140754200461543),(1225,139104933036225),(1226,11806425149670294937632),(1228,19647332235247982129446932),(1229,1148555905367113890),(1230,37783433354935644281241632),(1231,28412966809694825110355993),(1232,16711483476),(1233,136901412159542),(1234,139654687866964),(1235,116556621946964),(1237,98966247743509),(1238,140754200477925),(1239,1121526064957112516),(1240,1153027620096827559),(1241,1098981675453816996),(1243,108203546882508916916019270),(1245,106113677393948),(1246,1153060609203863739),(1249,15237582613718174720022),(1250,215421214167868895066453123092),(1252,1720444882952634419),(1253,2150175607069896720337864199553028),(1254,26297162157928486757777430),(1255,14905446628856040955950),(1256,869299194305052817),(1257,105559626522688),(1258,19647258394216945212899336),(1259,19647332235236435579535368),(1260,19647258394216945212899348),(1261,117654254436437),(1262,9445881522749001547966),(1264,100062068383798),(1266,76473819180408546650243222),(1267,1148555359906676919),(1268,10330415389651463372805),(1269,18135842874288826065534996),(1270,93096585827831583955394585),(1271,1144031964371361887),(1272,75566940623001156706558099),(1273,14020088513050473570349),(1274,13208364209916567248966),(1275,16711483488),(1276,1400652473018236948),(1277,9076838540037124972679),(1278,1008859096646098965),(1280,124825649627337670324174870),(1281,14093884496544566927454),(1282,9408979015306290380975),(1283,1121523316177813670),(1284,74962403673992326500507782),(1285,1144046262788087982),(1286,314470321470415540720478142508),(1287,337585365893663929991018595539896435744823),(1288,14093884498193632993367),(1289,140204444647665),(1290,13171484235866900856880),(1292,1108012517093335079),(1293,16711680064),(1294,227056332455986),(1295,8855473099851636269140),(1296,124806717800596),(1298,1107986125795221654),(1299,1139543212245418148),(1300,13208364209916567396390),(1301,1040435979809628310),(1302,9445881521098123124919),(1303,15237433991081509568534),(1304,1107986125593821247),(1305,26297272829391227653955609),(1306,77078097884006443927306402),(1307,116558434312327),(1308,1121500773102297223),(1309,125908377288852),(1310,77380587633871624294744226),(1311,106115154362518),(1312,633902378211998707192077582498),(1313,9445818439364506919072),(1314,140754199961781),(1316,1153060609002873028),(1317,14020097521898996146236),(1319,5192923331761572799419911645765794),(1320,13134568226422474448964),(1321,77380661434355418943291554),(1322,9445881489759759950000),(1323,210015244607582),(1324,75262642858011976906588310),(1325,115465402853049207104331808),(1326,108312969494662),(1329,1148557009375109293),(1330,981902380337037398),(1331,19647332235236435579551764),(1332,1139544861982556347),(1334,1153061708313116865),(1335,28412966877236173258014740),(1336,124833028428553792187195414),(1337,2941239),(1339,38385793119740276307787798),(1340,93702598165064096694820870),(1341,140202162446517),(1342,9445881522748665798861),(1343,1035947774888738918),(1344,127004935749767),(1345,14020088513050138124341),(1346,4638727882351105422964080925603990754098855956),(1347,1148544910854865062),(1348,140204713124021),(1349,1540298698834763798),(1350,13135149190774271000644),(1351,9408979019154983493822),(1352,12617996332616565071891),(1354,4605276765716465124106420426129301742576713772),(1356,1121526065091354820),(1357,9187519006128649724039),(1358,139104933036273),(1359,1121527164602982497),(1360,14093884491595489370191),(1361,17614299400537759427590288122937810964),(1362,1148557009912316094),(1363,314473646274736963223181312038),(1364,13134590746619634556964),(1365,12617964804669589348377),(1366,824251651548455047),(1367,1387141674270367764),(1368,10330415389651731947542),(1369,10330613566177009647636),(1370,26297272838392927807053849),(1371,103670074941846170930438166),(1373,345767763420894166528931127499050922016918),(1375,1067452079008948356),(1376,1153061708514320574),(1377,314473646385412920766806753312),(1378,2924853),(1379,36875853429412795251048468),(1380,1544801748974714930),(1381,19647332235249081641074710),(1382,309504657153557798708773650454),(1383,314463067251302467504370524185),(1384,1720444884026613847),(1385,1080994217999245484),(1386,140754200461527),(1387,93091900179186579986096153),(1388,9335151512112632447140),(1389,1878139039900123186),(1390,1387190604416909365),(1391,12987016787982039588881),(1392,15385134050509878386741),(1393,1099005318040944804),(1394,11437553318590417379350),(1395,93696436884977388666396697),(1396,11806353092076257116189),(1397,38387453493361538668937248),(1398,628947897750357090494603215017),(1399,1040432130579267720),(1400,140204713058533),(1401,1108001519562055830),(1402,1040432131183288470),(1403,1031424932129833108),(1404,30830486412040401280090116),(1405,1031424932129874068),(1406,92919873962117),(1407,127004733988935),(1409,2576128491667288936085707345477676),(1410,981901280825409620),(1411,1144046262788145329),(1412,1008889885857849365),(1413,1040435979809603750),(1416,73753182891143742128226472),(1417,1040457421293019305),(1418,1585320401457225760),(1419,15237433991081979469849),(1420,76775977064509790529798294),(1421,6937351691901245574968838457573383),(1422,945889557857517472536567668758),(1423,8264952076524132671509),(1424,12876304794493026664514),(1425,1540340480276619286),(1426,1148554810352263394),(1427,152464114477142015958780054190553332850734),(1428,139104932995255),(1429,134152566628500),(1430,8438495061204280295303905735229444),(1431,34155954870289456265691158),(1432,2435051291319650533380),(1433,13134550211474074664996),(1434,419242000432821672316397788856850294317062),(1435,1153058410180100150),(1436,32038674285319895036256262),(1438,14093884489946423287870),(1439,136905774579814),(1440,28412966877248818111520788),(1442,38386973832974677137874969),(1444,262470492037476332790507159556),(1445,9445872508951536083120),(1446,116551789518869),(1447,846844077627690166491336065044),(1448,11437373172956055117849),(1449,98962556756020),(1450,6267527041043050268294787979460628),(1451,1071983720276615337),(1455,15237433991081509568537),(1456,1031427681043259561),(1458,9445881522748665733301),(1459,9002857885317668905129),(1460,12617996332616565317651),(1461,16912228437),(1462,9445872513896116764834),(1463,1932095923027591238),(1467,11806353092076257017881),(1468,135802303979684),(1470,1040432130579153043),(1471,77380661380311127124451497),(1473,1040432131384615062),(1474,9372026980360896454806),(1475,1040435979809603753),(1476,104465886945415),(1478,9187302802008508219542),(1479,76471531784143406464516246),(1480,9335065917328345866402),(1481,8449478080004202184840),(1482,1008906931979452512),(1483,14093884496544566591535),(1484,2150190460839210870385628521054212),(1486,824251651481321574),(1487,9335137974922853712048),(1488,135805055565988),(1489,136349643087893),(1490,114362497957957),(1491,13023910283276955811888),(1492,74356280534697629862477956),(1493,136354474926109),(1494,144296340689205325230745844317963187044372),(1495,21103786620225480697436294949256937516),(1496,626472015790002236904969674914),(1497,1396207697397170198),(1499,136895707914264),(1500,3456787025699210412184038061023333265229160470),(1501,1135012665723887680),(1502,849282180840613479260470698078),(1504,140754200338615),(1505,8389304344),(1506,136904230830104),(1507,140754200355045),(1508,311998672742776795077575876647),(1509,89162190343223924555874370),(1510,11812544675),(1511,1040455771018887337),(1512,83571273015320),(1513,136904499298400),(1514,136901412257846),(1515,76775645023141753464889494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d40e484570771 0x222c35686a50bf2 0x72605083a50182 0x15a223bc99313a5) (w 0x11de2a084771172 0x15040d4864b0fad 0x155c3f68b3f0b92 0x11dc2ab83670ab6)) (q (w 0x6a43d8449382ce 0x15043e587b30c96 0x17242ad85570aaa 0xd643258b528a63) (w 0x11dc0b385c90a62 0x724108847c8a63 0x192c06742118b92 0x124c2988bd50422))) (q (q (w 0x11dc2ad8555024a 0x5343e0421182ce 0x6a43eb82950462 0x2cfc2e485330a82) (w 0x6a62ab855b0fda 0x6a44268a4f0f81 0x14b42a0879910b6 0x22920d4c5c90aae)) (q (w 0xa7c23782ef0212 0x89c5a8824504d6 0x304104895f16aa 0xd645ea447d8142) (w 0x156c3ae847d0f66 0x59c10885c90352 0x2d020d4c12508ee 0xf943de89ef096a)))) (q (q (q (w 0x1ec414a8233011e 0x15041df87bf0ef2 0x17242aa85330a5a 0x11f632587d486b3) (w 0xa4c249c295124d 0x14cc2a0835908fa 0x1f3424987ea8527 0x8440d482930f66)) (q (w 0x156c299854102ce 0x1f620d4ca1b08ee 0x21ac0fe82010dee 0x125424b848b0f86) (w 0x156c3f783eb0e8e 0x200c2e485410ad2 0x9142378aaa83fb 0x82457086550d4a))) (q (q (w 0x7f414980c1074a 0x21842b4855b0fde 0x17241f587471322 0x6a424b84951006) (w 0x2342092c541024a 0x3f454784e30e46 0x6a62a487a70ef6 0x7f646781251195)) (q (w 0x119a108c06d11f9 0x2c2a149c31502aa 0x2b621acc2b50436 0x245c0c344778a92) (w 0x138c547447d92aa 0x12d603689548927 0x1cc2298c4e30901 0x53c57144b5896a))))) (q (q (q (q (w 0x22cc3a44533862a 0x173c31f45678e2a 0x16362e78baa8aef 0x1646437842b0215) (w 0x7242658053112d 0x405080c10b22 0x23543fd44cb90de 0x132c2ccc7f5043e)) (q (w 0x16960fe81250f4e 0x724085c8cb0215 0x6a4080885f0fea 0x1f1c00085a51106) (w 0x21943d3886f03fa 0x49440f41a9824a 0x4940d487dd0f8e 0xa5c07e84928353))) (q (q (w 0xd6444644938e46 0x132c23e80350fea 0x220c3e3816d122e 0xa3c14a87dd0926) (w 0x1e9c0fe81a9052e 0x1f720d4c12510ca 0x4942bb43599272 0x152442f41a98352)) (q (w 0x152456d858e88fb 0x261442f86a508da 0x30410481c91116 0x43d38599074a) (w 0x11b60fe812510de 0x164442a8b910fe9 0x1e9c0fe846d0856 0x1f1c2c08359024a)))) (q (q (q (w 0x72423e4359824a 0x408580c10556 0x122c43d410b90de 0x1f743ce85c310be) (w 0x4043fa810b1256 0x41ac88830aea 0x1e9c43781fd0f8e 0x4940d48577024a)) (q (w 0x17c410f88548003 0x1f1c09287a703fa 0x1dc42c681250002 0x8045e64001824a) (w 0x42e57087d88203 0x8aa0d4c87f0455 0x1a942fc881908ae 0x12dc5bf41c98d5a))) (q (q (w 0x6840b6853083fb 0x4404416d8aba 0xdb44bd4001824a 0x87e26b8a52824b) (w 0x1c2155c2cb0341 0x22cc092407183ea 0x8a42f78647112a 0x30c10483a50c46)) (q (w 0x49621582a70f5e 0x73e0ec81cf0a1d 0x1a420fac9071391 0x6b428942cb90a2) (w 0x26bc5888463065e 0xd660ad8afe865f 0x16842ce82a31419 0x11b627389dc86db)))))) (q (q (q (q (q (w 0x27da23eca151551 0x17e448844998932 0x111448586c90e06 0x17b446f8935099a) (w 0x2ec05f83fd093a 0xe52265c11914de 0x1afc5bb82e70546 0xee435088f50cde)) (q (w 0x4641d284cb0612 0xbd440c8668872b 0x2ec1fdc3fb05ce 0x132e1d289d9017e) (w 0xe9417b88d30ea1 0xfdc2f586a489af 0x83405d81cd078e 0x83405d8bac839b))) (q (q (w 0x14c632b893c89cf 0x24d436184ad09f9 0x18f440283fd0dca 0x10ac2c082a90c06) (w 0x4136827909ae 0x39c18283b8895b 0x29bc1d2860b0d32 0x272413c8998860b)) (q (w 0x12b227ec8b3152a 0x135c13c82d7175e 0x12b600082a90546 0x79c35f863d093d) (w 0xaa425684cb0736 0x2ec18284fd0546 0xff45378409017e 0x10ac00083a50232)))) (q (q (q (w 0xe940e6430589ae 0x29fa0e6c0010b02 0x82c49443fd8876 0x127e1ae875e8813) (w 0x162a236c37d08d9 0x5d4166449f893e 0x12b60f189ce859b 0x1fd2271c4e30251)) (q (w 0x446787c50912 0x46c47444fd90aa 0x7d60fa89988aef 0xb322c5c4990f8d) (w 0x15043f142cd8ac6 0x164610986648b1b 0x2d2a149c5510525 0x158c37345998b96))) (q (q (w 0x16ae17b8af88b4b 0xb022e1c5b716c9 0x154c19442c19656 0x178e17a89768653) (w 0x2e622f4c2f70cf9 0x57c4bf42f785ee 0x17c60038a788bd7 0xcba23ec48b08f9)) (q (w 0x158c576432f8a86 0x185e2ab8a9c8c07 0x28f2027c04f1535 0x17a2311c825140a) (w 0x182c21786531036 0x22845a0836b060e 0xa9c0868ab51466 0x10343b446298182))))) (q (q (q (q (w 0x194c5384631909a 0xd3e206834e8c97 0x28e2e384430145 0xf941a7c34f10b1) (w 0x2cd232fc9510c9b 0x22cc073859d0a32 0x1b2435e86150bf2 0x79c27b84f1088a)) (q (w 0x2ec182839503d2 0x408c8a6f017e 0x1ac5d243058856 0xc6c47a87290772) (w 0xd1438b8381070e 0x218452b886b1586 0xd1621583a5092e 0xd1404183050edd))) (q (q (w 0x29bc59480b7170a 0x103408c89e109ae 0xc1600085970856 0x227c0d084e5160d) (w 0x51c1638b0b0432 0x2e145ca8afd006a 0x2e321a2c79702e2 0x6240a78149172a)) (q (w 0x77c0f4872700d6 0x1d94086827b0996 0xd14426848b1096 0x1e5c59481630106) (w 0x165c18287e9109e 0xc1605187d30002 0x126418288cf176e 0x125429043058cbe)))) (q (q (q (w 0x2d44037865b092e 0xa9c1d28209086a 0x1be06088eb0eba 0x160406088eb019e) (w 0xcdc09240cf8002 0x1d7426d81c708ae 0x49647580c50856 0x26044bd846f0e89)) (q (w 0x3cc32a86a5071a 0xe943a38083024a 0x10ac104875d054e 0xfac47580c3018a) (w 0xc1406788cf0002 0x33c39a84990cbe 0xd3a041c65f060a 0x1dba061c0a31512))) (q (q (w 0x472062c28b081a 0x111452b85a309de 0x225435586bd0e3a 0x93405b829f1116) (w 0x8741098171170a 0x2a242ab89e10856 0x10343b340cf8516 0xcc2079c6310916)) (q (w 0x2d84219814d0b12 0x494079805c824b 0x1e0410e8541025a 0x46454480c5019e) (w 0xd141b3405d8002 0x474092884b0916 0xfbc4278b2902c6 0x1504061805d0fd2))))))) (q (q (q (q (q (q (w 0x59c0518a89043a 0x193202ec4990106 0xeda051c0831512 0x28cc55a8b4106d6) (w 0x16045e98765021a 0xf9442782a70eba 0x30e060800111d6 0x14bc061814d08ed)) (q (w 0x18a43b240c3953a 0x213c08e884b0916 0x44758853043a 0x19c35c40c58182) (w 0x30c062843300be 0x8ec544854107ca 0x59c060800111d6 0x1264041805d0146))) (q (q (w 0x20e444800080bb 0xed41f640a380ba 0x217a061c05d077e 0x434537853308e2) (w 0x98c3b880b70efa 0xe744b087a71106 0x172c24487f502e2 0x30c3a6886f0002)) (q (w 0x25843d3821f00ba 0x172c24487f5073a 0x174061874d0002 0x1cac20282e2818b) (w 0x2dc18e81930246 0x11c40e48a6f078a 0x12416a8821074a 0x219443784890fea)))) (q (q (q (w 0x172c3b8827b021a 0x1f743a680010b16 0xe4c42f40cf80ba 0x42e582d5019e) (w 0x33e02e858b0186 0x33e06784fd1105 0x162c0618443018a 0x29ba062c05d0fba)) (q (w 0x11c43b880b7021a 0x5c43c3888304c6 0x172c24487f50f4e 0x1743a6886f0002) (w 0x149c2a4885f019e 0xe742e58961018a 0x1f742c580c30886 0x158c55d40c580ba))) (q (q (w 0x15c42ff40cf82e2 0x1c741dc85a1060e 0xb6435286ab11ea 0x3ce1d28a6f1116) (w 0x1f72092c20d0b55 0x2062041c05d0106 0x168c2d587170612 0x954274829f06c6)) (q (w 0x120c29d84c5059a 0x2ec05f831b0dfe 0xe9444583c5016e 0x58e0b8856308d6) (w 0xb1c0fc80810305 0x48c067853b04aa 0x115440b872b073e 0x1f743d388210ee2))))) (q (q (q (q (w 0x220c437874d0002 0x20621281710ac6 0x17e40bc8125044d 0x8aa067c6a111ea) (w 0x105c22b8a85128a 0x8406783b911f2 0x20405b877d0792 0x7240b1842f0862)) (q (w 0x12441083a50106 0x162c061844310de 0x1bc3fa80c508d6 0x1f7400088830b02) (w 0xbfa040c05d0e9a 0xc943be82cd0436 0x217c58985330f6e 0x220c03787f50102))) (q (q (w 0x42c587a70b02 0x31402e87dd0e9a 0x1f74061844309fa 0x14dc12a408180ba) (w 0xcec11340838a5a 0x1c5c50182db0a32 0x73405f88890736 0x110c41083a509fe)) (q (w 0x21bc024848b10be 0x160403787f5098e 0xb82067c05d0002 0x1dc408683fb04b2) (w 0xe9405f839b0cd2 0x174000886f1042 0x10c405184e7061a 0x208444180cf085e)))) (q (q (q (w 0x21bc00080490916 0x219427e805d10f6 0x162c06184430102 0x17406287dd0e9a) (w 0x3cc1ab8b028103 0x9ec13c826d0772 0xf2435281c911ea 0x282c0dd82cd016e)) (q (w 0x5c437f84810636 0x13f4441806f0fea 0x219441083a50b02 0x21bc00080490916) (w 0x152442f805d10f6 0x20429185270a56 0x1f740618443018a 0x1be02e874d0b16))) (q (q (w 0xf9c040c05d0c7d 0x232a037c06f0147 0x1743e340c380ba 0x33e0868770818b) (w 0xd43be40f38e9a 0xa445c7816903e2 0x9a43d641238f4e 0x2d44f2894f010e)) (q (w 0x48c4a088111412 0x3144b082c71712 0x84c2a687a7076a 0x172c037805d0fea) (w 0x110c4668081073a 0x52c4a140818102 0x1ddc301877d0522 0x12424588651706)))))) (q (q (q (q (q (w 0x43d3886f018a 0x21ec03787f50426 0x1f1a040c05d0102 0x1fd403785810d46) (w 0x283a040c05d0102 0x304475886f0b02 0x220c04080010e9a 0xa4448f412380ba)) (q (w 0x1664257850d03a6 0x1bc3d385cb073a 0x220c06088eb10aa 0x217c04080010e9a) (w 0x192a091c05d0246 0x22844e2860b09e2 0x12406780c1054e 0x1d34091887b018a))) (q (q (w 0x220c000808110de 0x11e2040c0a300ba 0x1e9c49140a394e6 0x20443d85c310a2) (w 0x382067c05d00de 0xd5c31c4123821a 0x2084437870b07e2 0x1dc40868ab506d6)) (q (w 0xb241488b66824b 0x21940b8824d059e 0x84c2b086a30916 0x58e2a687a70b02) (w 0x1240b189130fe9 0x1bc040886f0002 0x48c467416780ba 0xe941e386ad0c2a)))) (q (q (q (w 0x33c06281670002 0x59e02e80c30ee2 0x1fd42cb8125119d 0x21bc000804902c6) (w 0x20406180cf018a 0x1260b3805d00de 0x1cb202ec1f505c1 0x23aa037c1130232)) (q (w 0x1d743ac8775014a 0x2732040c09b013e 0x26e060879f0a3a 0xfac02488410e65) (w 0x13841e6409f8f8e 0x183c58d40a5889e 0x199c3358653112a 0xfac4d580488187))) (q (q (w 0x25041098bb0818b 0x23c2a08b2b0ab6 0x24c404f80c50092 0x2044c5409f8092) (w 0x2a24024821d1612 0x27c11d80c50002 0x18fc000c3e507d6 0x79c0f1863c8103)) (q (w 0x2e8c1f38080813f 0x93a000c0010092 0xb22024c52f0a76 0x2062db877f03fa) (w 0x20604081390f0d 0x131412a829f0b45 0x2dc24284830a76 0x22cc4bd83c70636))))) (q (q (q (q (w 0x3162158563112a 0x153414889bd0341 0x14d4293858e819f 0x14ec10c816c824b) (w 0x58e0b882c91616 0x220a0b3c1db0f6d 0x26843e34179934a 0x296c26a41938002)) (q (w 0x2c5452b82c30b3a 0xbe428b86c90e3e 0x2dc45380e0838f 0x73649a88e68393) (w 0x120f8c88f01c1 0x7d6488822b0282 0x19041bf83f30789 0x2fc1e341f98d02))) (q (q (w 0x7e632081f907e6 0x20aa0fec70300b9 0x2e9c222421f87ca 0x14602d805084b3) (w 0x264202dc2bf06f9 0x23bc55242638b92 0xa2e24988d084d3 0x142025c04b0889)) (q (w 0xb92028c177064a 0xb0e38182e1095a 0x89c26781f9139d 0x23ec5508b15088a) (w 0x22cc06286c9115a 0x182c30a8945112a 0x10ac05b80e10c1a 0x254441a883b170a)))) (q (q (q (w 0x20ac3fe8b290232 0x11ac4078831106e 0x3aa0fcc1710002 0x5c423585a7173a) (w 0x249409680f681d7 0x2dc57a40f78002 0x22cc09742cd8a6e 0x464070860b112a)) (q (w 0xb3409688091106 0x4942c780f70aea 0x5c42b18001124a 0xd40db815881ef) (w 0x222411341258302 0x20242b18255040e 0x10ac444805c825f 0x4bc14f82d11106))) (q (q (w 0x202408c8171016e 0x71e1d381c6825f 0x177421583c709da 0xaca166c8091106) (w 0x6460d281e30322 0x8ac4ec8a670416 0x21bc3b8827b044e 0x20443d85970232)) (q (w 0x182c30a8895059a 0x202408c812f01c2 0x7e423580f707be 0x174441412f8326) (w 0x72412a8957053e 0x72611382070a3e 0x299a0e8c1d10341 0x21ec05b89d90322)))))))) (q (q (q (q (q (q (q (w 0x10ac441808112ae 0x89c0e482070416 0x21bc11581710ac6 0x9ac1ef88090232) (w 0x4be0c981f9025e 0x8644ad81b90535 0x9ac170829f04aa 0x46407080b701ee)) (q (w 0x4492812d1012 0x31207bc1710ac6 0x220c2ee84ed038e 0x316404817108d6) (w 0x1440b680631045 0x86410d83870e56 0x2044ab887b0a76 0x1e9c0b88445018a))) (q (q (w 0x6dc0d8818280a3 0x6cc0c1406382e2 0x6840318593035e 0x15d44ab86070432) (w 0x144212842b1106 0x39c0708053016e 0xf7c3d388090232 0x184c362866901ee)) (q (w 0x191c32789450bf2 0x5c40008925025e 0x2152028c19303f2 0x64c0fc805107be) (w 0x268a028c001117a 0x14602887f50002 0x20da031c5c70259 0x2494031808187b6)))) (q (q (q (w 0xf743f240638002 0x402880630fea 0x86448b803480a3 0xaf451f824d0efa) (w 0xfa43d381710ac6 0x1fd2031c001124a 0x2494028806304c6 0x1c0a028c1930002)) (q (w 0xbfc37f406383ce 0x51c57740c58606 0x35406880c5058e 0x4be0b38b5681ef) (w 0x18ea0a3c1b30341 0xb9a0b3c26f04fe 0x18ea031c2e100c6 0x117a0b6c273050a))) (q (q (w 0x10e431141838052 0x6462ba855d0b72 0xb0c031818b139d 0x402888c68317) (w 0x64e1d4865080a3 0x123c517835911f5 0x2acc0918764838f 0x64a0fcc0c10393)) (q (w 0x2c5c51783c7055a 0x64e060875d112a 0x9be3d381911105 0xf743c781911075) (w 0x646000892504de 0x77c16b81970301 0x2164226858c832f 0x8ac0d282e684df))))) (q (q (q (q (w 0xf94040427984f2 0x7e6028800103f2 0x4640cb888905cd 0x19b4306894510aa) (w 0x9140ad8b510c26 0x194c57281910412 0x14406081f90c16 0x2b940008178832f)) (q (w 0x19fc358429b8182 0x22d4021842106fe 0xf2c58a8445074e 0xa6c5528425078e) (w 0x6440cb826f0232 0x2d441228ae5053e 0x251432988950d92 0x7e4306860b0c2a))) (q (q (w 0x30423580010b02 0x71a0c8c0510412 0x10ac06088951166 0x40c888c0832f) (w 0x173c4c880808323 0x1dc20e3c001124a 0x30407081f9821e 0x182a137c1c710aa)) (q (w 0x71c42a826f032e 0x71c1458882838f 0x24940c882630f4e 0x445e80510002) (w 0x26820c8c7c700a3 0x1460c880510002 0xf2a0c8c3531251 0x18b42f841c78086)))) (q (q (q (w 0x1d32137c6370bda 0x4462428b80a2 0x1dc2028c0510516 0xa6e028828b8132) (w 0xd4400c801d05f9 0x92a159c319062e 0xa6c3ee42c3809a 0xb3e0608b1c859b)) (q (w 0x30451781c70325 0x3ac0964193912a 0x71e1ef82cc81d7 0x2b9455b865712c5) (w 0x1ba2166c42b054e 0xf7c14d42d7887e 0x14404c80010ec2 0xa6e26289e680a3))) (q (q (w 0x402881c70f9d 0xb661d383c6838f 0xea45b442db885e 0x71c00088c885c7) (w 0xbe62088928838f 0x16a064c0c916f9 0xa14158405b8ac2 0x21fc55742b1848a)) (q (w 0x12d43bc430581c2 0x43c04c89ea860f 0x2d3a184c2090182 0x18343058945112a) (w 0x14fa186c09901c2 0x4dc09c83510756 0xb5e26e82d6826f 0x6418080b30779)))))) (q (q (q (q (q (w 0xacc1a8801d0026 0x39a159c54b0972 0x6a613d80990352 0x2aca180ca2f088d) (w 0x82413d8099128e 0x91428d80a2862f 0x2ecc24240a3939a 0x26c28f80a28633)) (q (w 0x28e21f84de8137 0xc2a04dc0c10135 0x214059433b8cf2 0xd3e4fc8b50868b) (w 0x28e56080a30555 0x1f2155c43f07f9 0x25c04a407d8242 0x25e08788a0812b))) (q (q (w 0x4865018517083d 0xb9c17081e706dd 0xd8e590842086b3 0x12e45988950095) (w 0x17a21b3ca5710ed 0x1061e283c70082 0x24d20b6c16d044d 0x2b421bec4450802)) (q (w 0xa944ca437f898e 0x19041c6c35902ce 0xd660b383588727 0xc621cac5bb14d9) (w 0xe4a18cc31b0786 0x304558439b8822 0x1ce1c88072873b 0xcd21c8c6810c5d)))) (q (q (q (w 0x22cc090439f8626 0x27a40a081828243 0x73e0e789668307 0x14e42c9808f09f1) (w 0x25b21dbc5350a96 0x4a09cc1330272 0xf2a1c7c38f072e 0x2a421dec0bf063e)) (q (w 0x18241ac43a98752 0x28021acc10d0246 0x11ea1e6c0bf063e 0x8fe38a8a01047e) (w 0x27421accb1b06b1 0x173440443dd83fe 0x2adc54543e98b8a 0x5f621580c102fa))) (q (q (w 0x5c42d3893f166d 0xfbe483859e87db 0xfee156815f154d 0x1f42146c28d03e5) (w 0x24921fec7cf0002 0x1c8a202c8450002 0x1eea174c2e9129e 0x107e3dc84178002)) (q (w 0x2c12210c0010f1d 0xc2221aca650002 0x9407042898512 0xc7c04d443981ca) (w 0x10e42f7409b82c2 0x19ac329860f0172 0x1ec222443f8cce 0x2c5c30586bd01ca))))) (q (q (q (q (w 0x103c19e44478182 0x18f42238429089b 0xb94140827103c2 0x2d22223c3ff05c2) (w 0x10e4072840f007a 0x183c05c82470852 0x199c3358653162e 0x2e606083ff088e)) (q (w 0x7860f081e30715 0xe2e3f380010fc9 0xd3a223c3851275 0x194062434f8412) (w 0x3240b88185155a 0x2c642cb83ec80cb 0x2afc4d740c98ac6 0xb7a1f6c54308ce))) (q (q (w 0x15ec09b445584fa 0x208a09bc3490686 0xd2600b80110036 0x6145e6806b0409) (w 0x4cc0ca84ed0ef2 0x25aa0cac199026a 0x5044a286cf0e9e 0x1e4c1ef84208333)) (q (w 0x10862e4854115aa 0x1eac1ef840b0f1d 0x6560ca83490842 0x1e5a1a4c98d1555) (w 0x5c411819507ca 0xb9a0cac0110036 0x2b32210c1e9022a 0xf5c37e44578412)))) (q (q (q (w 0x6541a0834d068e 0x11c61eb882288df 0x2cc223dc3df1045 0xf941a544898176) (w 0x10d435986951046 0xd041a6846f08f6 0xf221a5c195068e 0xe6419a446f8a2e)) (q (w 0x124e04985e48733 0x29e22581cb014d 0x72e1d283491125 0xb8e2f88bcb05c5) (w 0xd26000840b1109 0x26b20d4c10d0351 0x21fc07244998ba6 0x1262256c0c112ea))) (q (q (w 0x12c423044998ab6 0x12e613e88f6896b 0x1c3411285191219 0x2aa436a86d10bf2) (w 0xdac2f444cb8946 0x2fc02a81ea899f 0x18ec30285ed0c86 0x15617382e1037e)) (q (w 0x242a26ac54315c5 0x1f7226bcaeb09ee 0xf2a1fec3fd07ae 0x30444a8b5f1432) (w 0x137e1da88bc89b7 0xff2270c1db0341 0xff645e87df076a 0x144c28881b909c1))))))) (q (q (q (q (q (q (w 0x122c52844e184c2 0x10643e744e58946 0xff626f875707fa 0x10ac060819d0d81) (w 0x2e608c80b8833b 0x24a226fc1ad02c5 0x10c59c44e7910e 0x13be2db8a7c89d3)) (q (w 0x13c6367889d12e1 0x10c4381835b0c81 0x2b441fc859f0b0a 0x191c2fc88b30e22) (w 0x27424944f78ada 0xcc02286948927 0x10ac02544f9810a 0x9840d781d08097))) (q (q (w 0x5c43c5897883a3 0x9dc49444fd8296 0xc2e014830a84ef 0xce621183390839) (w 0x10762b1832513f5 0x952211c3b112dd 0x158c0ba812903b6 0x76e13089408253)) (q (w 0x2240ed808d1455 0x21451540898aa2 0x14fc13282671282 0x84c22785630112) (w 0x6e44d940898aa2 0x5d40d0815108c6 0x22400d8551089e 0x84c042825082eb)))) (q (q (q (w 0x8da0bac56302ea 0x15440a884630372 0x684068812883b7 0x6c044817503b6) (w 0x1072044c213089e 0xa4c17f4129889e 0x120423f813502ee 0x4d6044844f0ac6)) (q (w 0x22409480c50d1d 0x1e9a044c44f0526 0x1e8c2318503148a 0x4d40448133032a) (w 0xbf2044c551089e 0x1b1a062c4670c92 0x3140aa81298696 0x6543d140c58aa2))) (q (q (w 0x166c0a889b2826b 0x1cfa0a8c551056a 0x1d8a0aac73d0002 0x5d641488470832) (w 0x1ee43e484190ea9 0x20dc0008844832b 0x6d610c81b483b7 0x1b457a824b030e)) (q (w 0x59212ac17100ca 0x1102132c3210722 0x912133c33f0686 0xee20b2c24302ca) (w 0x150420242939292 0x98e2a08262856b 0x4d202dc5bb00b5 0x154c49741018202))))) (q (q (q (q (w 0x32e08f80ca8687 0x54208fc5430969 0x8ec06441518576 0xaee0e884e08193) (w 0xc02132c04304c9 0xd5400443018182 0x2c9c0c781e08013 0x786089839a831f)) (q (w 0x1940a786fb04a9 0x42c3f740658f0a 0x2c2a085c497092a 0x4bc20e82ff0116) (w 0x113c5898bd702e2 0x14cc094408b826a 0x133c1e342558436 0x2e1a17fc0c11556))) (q (q (w 0x3e00780db01ee 0x20e206dc47311f5 0x2f3a07bc3df0a16 0xd2e29d8219122e) (w 0x16b21c8c30f0731 0x22021ccc57b0876 0x3dc440439b87d6 0x17bc0cd837c81ef)) (q (w 0x14f2005c00b0bce 0x109c22643b98a52 0x204a202c49b0852 0x10ac0cf44418c6a) (w 0x9c41078aca889b 0x1b1421f840488ff 0x2ddc487866d02ba 0x57608c80c103c6)))) (q (q (q (w 0x90a061c0c10185 0x10fe329889511b2 0x60457781b10655 0x5c458981630292) (w 0x20e04185b282c7 0xcae0d0899b1305 0x11e4262815b0105 0x28ea041c56108ea)) (q (w 0xa341784475875a 0xff2146c5d305de 0xa541fe44798b36 0xbe0178440852b) (w 0x2b2a24ac40d1071 0x46455b842b115a 0xb3606082cc892f 0xdc44948b970955))) (q (q (w 0x4ba1b8c6c10b3e 0x4be0b88b0b02c6 0xff20b1c9b71405 0x31c094449b8afa) (w 0x12ae1eb8842818f 0x20d425ac00116d5 0x290c15c828c899f 0xf7c05a428d8ba6)) (q (w 0xa3400d80111656 0x12d442140b58a8e 0xa361f283d710a6 0xa34270c3df1069) (w 0xfac1fe80b5051b 0x254c0ea8146816b 0x98415d833312ce 0x80408082f105e6)))))) (q (q (q (q (q (w 0x45c39241478ba6 0x5d208bcaeb0816 0x3dc14f81170856 0x2124476883a822f) (w 0x45c14f82c511de 0xa5c0dc850f098a 0xaec1c083a10572 0xf7c17882f304d6)) (q (w 0x269a08bc3d70ba6 0x102c3dc41758816 0xa3c130c0f703ab 0x45c0f982b705de) (w 0x45e2e983df028e 0x45c3c784b50f25 0xa3405a83df07ae 0x2d40a38732816b))) (q (q (w 0x27da05ac28d07d6 0x2d614680b5028e 0x6544d083d7082d 0x1064415411787be) (w 0x102c4dd41478826 0x102c3f241958ec2 0x51e0a3819483e7 0xccc28289650985)) (q (w 0x149c5e74195872e 0xf7c1f28146851b 0x17c0ac8952828f 0x103441e428f801a) (w 0x193c309839d1052 0x1d8214bc0990456 0xa5c15bc7630002 0x144419989530276)))) (q (q (q (w 0x5ec4d881d904d6 0x42409284b7051e 0x98c10083e5043a 0x174c1ef83d70716) (w 0xccc0e742979652 0x73e100851306ea 0x98c0e784af052d 0x2d42cb814701ee)) (q (w 0x20ea0a3c5d3022e 0x2a744a889190002 0x20ec2058858839f 0xf7c0e780f707ca) (w 0x6e40818a58852f 0x5ec52a82bf145a 0xd7c19a410380be 0x28d4261828f06ee))) (q (q (w 0x7640818953036e 0x8040ca81250a22 0x15542e983d70202 0x284c2928131090e) (w 0x5641cc838e8207 0xb1417640fd81fa 0xccc4a980fd0366 0x155424381030a26)) (q (w 0x4040a381cf052e 0x2d408b820107be 0x2daa05ac21d0ba6 0x1d0439e80fd82aa) (w 0x2d41f283df07ae 0x269c41540b587d6 0x3dc1f286f10207 0x263c296893307be))))) (q (q (q (q (w 0x2d605a83fd0ba6 0xf9441e89db1051 0xf7c267412587be 0x12ac05a83e510a6) (w 0x17ac3194147816a 0xab40e284d302be 0x1db406580c682ab 0x2e4a063c22f0296)) (q (w 0x34409440cb80da 0x5ee0a3887a82bf 0x92a03ac0750a21 0x263a0cac047008a) (w 0xf5c1c541b38b92 0x1a9c1fc41c587be 0x7140f987f6839f 0x7ce1ef8bd503b3))) (q (q (w 0x1f22136c26d0b29 0x17d45e08507179e 0x141c5e7428f889e 0x2a6a14bc44f1782) (w 0x297414f81770586 0xff4103821b0972 0x13a0bbc13b0112 0xfbc2ac404f8aae)) (q (w 0xbf4068824f053e 0x5e42b68177009e 0x140c4d784630076 0x2c9426285430aae) (w 0x464205844f0bea 0xcba01dc08907fa 0x113c2fa8089052e 0x5de211801c809f)))) (q (q (q (w 0x6840bb831505f9 0x155c02784b30962 0x17d426c85a50a86 0xec227841d089e) (w 0x22cc5088828809f 0x2a0c29f87070756 0x6842b683af0afe 0x128425981790026)) (q (w 0x13c54c83ed023e 0x2c9426285430aae 0x17d414b84d90b4a 0x2241fe840b089e) (w 0x684259832e809f 0x169401d804f0432 0x22422785f5052e 0xec09c878e8077))) (q (q (w 0xf8c399403b8816 0x13c461873c809f 0x17d414b803b0816 0x1e5201dc28f089e) (w 0x2962027c57b0762 0xb241958157011a 0xc3c54c84d5097a 0x294271804f003a)) (q (w 0x86c044844f0a86 0xec2ed8bc6809f 0x4a402782d50886 0xec09a844f083a) (w 0xf7c29982608077 0x107a01dc5430076 0x22a027c03b07ae 0x150c027853312a2))))))))) (q (q (q (q (q (q (q (q (w 0x2ca41ef81f30076 0x1ed201dc1f30076 0xec22785f5052e 0x1ff2027c1f30932) (w 0x202c1ef808b8816 0x23604480dd038e 0x23439c80650f69 0x1941eb87fe80cb)) (q (w 0x20a201dc03b03e6 0x172413040658816 0x23601d83df178e 0x23409a834b025d) (w 0xee0f9804f0076 0x267433485190be5 0x23628c8a82809f 0x20f201dc03b13ed))) (q (q (w 0x107412a40a58002 0x2d5c14b8135025e 0x150c22781f30076 0x2c1c26f8aee8077) (w 0x12045e78379065a 0x5c409a85570dfe 0x4be0688302823f 0x5c407481ad1502)) (q (w 0x14ec5c38135058e 0xd448d812e81d3 0x47c075817101d2 0xd4293811e806b) (w 0x3a62098758806b 0x3ae01a87e90fee 0x3aa08fc5c11321 0x2f52075c035038a)))) (q (q (q (w 0xd601a80eb0886 0x1012046c08d044d 0xaf44c340eb8bde 0xf7c20f8260825f) (w 0xf943de803507ae 0x10540f24035806a 0x20543a08b1f022a 0xfac13e821d109e)) (q (w 0xf7c357882b0e4e 0x2164594850902e2 0x32405b883d0262 0x1e5c3f4803507ae) (w 0x80414640c98f7a 0x1ef406488010b0e 0x2e0a064c7e9006a 0xff43de84fd172a))) (q (q (w 0x3261f287e90192 0x7143fb415781d2 0x5620abc15702ef 0x7ec4aa8aef001e) (w 0x2bd40268323065a 0x149c2958485179e 0x155c0b8812d07d6 0xd40ab8a450076)) (q (w 0x151407b80c903aa 0x322007c9910a82 0x3c2e280f70826 0x102c3b0403b806a) (w 0x171407b803b0192 0x3e1ef8035001e 0xd62ac89070d81 0x19ca01dc3d90e7d))))) (q (q (q (q (w 0xbfa026c8490002 0x194c44a86130c02 0x191c32784150806 0xe9406080a11126) (w 0x32600080f704fa 0x1364d283d70099 0x4b610b80ab046d 0xbfa0abc42705b1)) (q (w 0x1d6c07b403f807e 0x5e646081598002 0x2d441228bc9044d 0x82406086590c9e) (w 0x18f42028054835b 0x89445482e7034a 0x227430986c50cce 0x195432c8653128a))) (q (q (w 0x9f404e80930232 0x18f43cd8a8280ab 0x227444a88a908de 0x183430581a50852) (w 0x39425689d51122 0x914328803d0086 0xf4415282a100aa 0x464060875d04fa)) (q (w 0x1dcc04e80930412 0x264235800f02f2 0x15606e821d00a2 0x59402189ed1555) (w 0x11ac43986050c56 0x251406e821d00a2 0x82412288950c1a 0x194c5a882a1054a)))) (q (q (q (w 0x3c0608ab30c16 0x71613e8aae834b 0x25143368279034a 0x154559860d0c26) (w 0x5e408c800f0182 0x20c431e840480ab 0xa9415083df106a 0x19b408c875d05c2)) (q (w 0x12d430a86c90c26 0x69600780c11566 0x101431e82a502b9 0x1dac0aec1190eba) (w 0x69414182710ede 0x2acc30a86c90262 0x13820d2c00f0182 0x69414089d903ce))) (q (q (w 0x46400780c1096a 0x1d2c41a41a58262 0x75609880dd07be 0x101420782e30bdd) (w 0x9432988950d8a 0x2754333866d0186 0xa040ea81e705ce 0x3043ae846b031a)) (q (w 0x11fa012c119001e 0x2564598418d8542 0x157c21c875d0172 0x1b2432d861501ca) (w 0x6340ae86bd112a 0xdba05cc0c10232 0x157c05c82a504de 0x185444a80e50872)))))) (q (q (q (q (q (w 0x57436486bd0cb6 0x30408c818d0eba 0x20c420c876a8173 0x3c01280b907be) (w 0x3dc0d281d508d6 0x5e402a83fd1512 0x184c0d64025809a 0x20c43b08099073a)) (q (w 0x1d8202ac2d50816 0x3dc2058055021e 0x98c3c1854507fa 0x3c0268025023e) (w 0x1560f48576804b 0x281a05cc3eb1189 0xf945e2411f9646 0x5741f580fc82bb))) (q (q (w 0x3f61eb88c9076a 0x1402052c0a51055 0x209c279415d8892 0x22e226808a82f3) (w 0xf5c0d2c0a510ad 0x6b61ef821f07ca 0x1d8a0d2c1a51055 0x3820eac8470826)) (q (w 0x3e6333860b01f2 0x20e41eb844d1051 0x4c454e804d07be 0x6b407e800f0aae) (w 0x4c60a388c109c2 0x4c400086170955 0xf5c0d681d503cb 0x3c5a2802483ab)))) (q (q (q (w 0x7540d6813101fa 0x3dc045802483ab 0x6b409883b503ca 0x51c0ea83d70ffe) (w 0x5d2045c00f01fa 0x20a2098c1ad07be 0x23020eac3df07ae 0x13ca0f2c001087a)) (q (w 0x270c08c89090d7a 0x421581e51182 0xf5c15b41e58182 0x6b40ea81f3881a) (w 0x3c13181e507be 0x6b604581ad01fa 0x16d42ba82d316d9 0x4c407b81ad009a))) (q (q (w 0xff404584ed026a 0x7541ef81f2809b 0x374026821d00a2 0xf9441e408b81fa) (w 0x374026821d00a2 0x22e04583d701fa 0x38c0e1803d0b7d 0x1ab432d8615115e)) (q (w 0xf244e6828704ea 0x30405083a50396 0x82441e884f1056 0x15b44968ae4807b) (w 0x194c18c84da8263 0x8240e588930c8e 0x19742c1834e826b 0x90c33d86550926))))) (q (q (q (q (w 0x121413283210892 0xf241e3831b06d6 0x8243ae855708d6 0x56c026808b01ee) (w 0x6b600780fd0182 0x2abc09f82750b7d 0x70c31584930452 0x196c2fc8b5102ca)) (q (w 0x1d7423581ad0d5a 0x13404580f70412 0x59600780fd0182 0x15b4508815d0cb9) (w 0x1a94355871d004a 0x824235803d1556 0xf5c1ef83e501fa 0x3c026808b01ee))) (q (q (w 0x59408586a4807b 0x8ec01e8043035a 0x10e026821d001e 0xf7c1f280651079) (w 0x19604580f707ae 0x42c0718415007d 0x87411d80a107e2 0x10ac012403f8182)) (q (w 0x184c355803f1056 0x9144c286550cb2 0x194060803d0086 0x3c026820908d6) (w 0x3dc1ef83e501fa 0xf74392403d8116 0x51c4868adf04d6 0x230438386bd053e)))) (q (q (q (w 0x11340cb842b033a 0xe9441587b9004a 0x3c01e851700ca 0x3dc1ef83e501fa) (w 0x56c08f403d8116 0x1c6432d85f7048a 0x13142158a110e3e 0x20ac4168a9f004a)) (q (w 0xf7c1f2804d0412 0x30401e808b01ee 0x1fa012c00f01fa 0x18dc4d68687091a) (w 0x70c09a828704ea 0x257c551844f048a 0x102c42787bd1096 0x11ac06080250142))) (q (q (w 0x3c104875d0aae 0x22c07b83e501fa 0x3e032803d009a 0x9614381ab0b09) (w 0xf6153853115cd 0x11f201fc2a708ad 0x10e0f384a7027e 0x2d2026c1b102a5)) (q (w 0x45c3e3406589da 0x22e40883fc80ff 0x2d625384fb08b9 0x147c10581bf09cd) (w 0x9e41ff855905ce 0x251444a866d044e 0x9f4306860b0c26 0x16c41fe40fd8232))))))) (q (q (q (q (q (q (w 0x3f620780fc8217 0x6fc13c8409044d 0x2b0208bc2e105ce 0xb441cc411f8b7a) (w 0x5160a283fc826b 0xff20a9c23107f9 0x8cc1fe415d846a 0x2be05783fc82cb)) (q (w 0x2ca0cbc22f07f9 0x2a41fe40b3843a 0x2ae05583fc8153 0xff2056c0ad07f9) (w 0x151c1fe40b18162 0x6ae2a983fc833b 0xff20d6c55107f9 0x84c1fe414b8296))) (q (q (w 0x79610a83fc83ab 0xff20a6c14d07f9 0xa641fe41f3845a 0x81e4d983fc83f7) (w 0xff2109c4eb07f9 0x29141fe42158582 0x87e14883fc842f 0xff2112ca2507f9)) (q (w 0x28841fe422d9286 0x8c653183fc845f 0xff2119ca3907f9 0x24cc1fe423594f6) (w 0x8ee57d83fc846f 0xff2121caf707f9 0x1adc1fe42458652 0x9863c183fc84ab)))) (q (q (q (w 0xff2131c59107f9 0x248c1fe426596f2 0x9c614e83fc84df 0xff213acb9307f9) (w 0x10cc1fe428196c2 0x14610e80508507 0xaca067c0cf07f9 0x8740e3428d843a)) (q (w 0x87610e8344838f 0xff2147c34307f9 0x3141fe415182a2 0x22604483fc818b) (w 0xff2148c3b907f9 0x4b41fe40c7818e 0x84610883fc825b 0xff2065c0cb07f9))) (q (q (w 0x3c41741b38366 0x19043134297906e 0xa5c000883e8533 0xf6c1e981da853b) (w 0x13c21042ad9102 0x13e13e811503d2 0x132a117c22f08cd 0x23209fc287027e)) (q (w 0x201a046c945113a 0x3ec19c417b82f6 0xa1e00080f681f7 0xace104827b1595) (w 0xbe215bc14d08c9 0x10ac12942bb8802 0x123c06d81928583 0x225421580c116be))))) (q (q (q (q (w 0x17c13a40db9166 0xf6c33188548327 0x208a169c3df0587 0x8ee11d82630156) (w 0x1f1a131c14d0f8d 0xb4c44084af056e 0xb9a16cc3df0626 0xa7c02442e3831e)) (q (w 0x19a43fa877d05c2 0x25140be8889006e 0xedc43288830a72 0x12bc0288af108c2) (w 0x230408c82d31102 0x23241f083130a9e 0x21141ed8855076a 0x4ec16c83cf07be))) (q (q (w 0xb4e2e68a48806f 0xb4c16cc2c31101 0xde01b831307be 0xdc1ef8a2705b1) (w 0xf6c42a40378626 0x225445988fa85a7 0x1d340fc82d285df 0x77408341f987c2)) (q (w 0x10944418395086e 0x205c1c38adf0582 0xcc059821d010e 0x14430a86c90272) (w 0x7e407384131102 0x21ec3b8809900a6 0x21e1f0874d006e 0x17c03384750251)))) (q (q (q (w 0x21e043803700fe 0x202413d8421102d 0x39c309866d010e 0x1dc402981f90132) (w 0xdc43d83e10e9a 0x9ac06089d4810f 0x7a4446812d0fea 0x17c033814d0476)) (q (w 0x21ec2a787c7102e 0x7e41f0874d006e 0x2ce043880900a6 0x53441180ab045d) (w 0x2cc03f819300ce 0xc4c2a78139010e 0x2ce1e78844810f 0x5441254087810e))) (q (q (w 0x21e04382d2825b 0x21c09c82750f8d 0xeec131829082a3 0x78633681e08327) (w 0x7c43b88613084e 0x64c51d808f01c2 0x21bc41080c1165e 0x202401b887b03f2)) (q (w 0x21541e7884502a2 0x5461f0874d07b6 0x7545d482631741 0xc9443281510fea) (w 0xc4c09c8015001a 0xeb406240158636 0x5412a82450a72 0x5601b83130272)))))) (q (q (q (q (q (w 0xadc141835d12e5 0xcd43e380370626 0x5600a80870626 0xf12062c6631101) (w 0xc7444a871513ea 0x3aa0a8c4290992 0x3ae30986c50872 0xdf20c9c6ab077a)) (q (w 0x234444141e98c7a 0x89c501880904d6 0xf1428f8517116a 0x11141c0839f0636) (w 0x251444a88b30d92 0x153c306860b0c2a 0x21ec169808703f2 0x540288865006e))) (q (q (w 0x8761f0874d05b2 0x20240ff82bd13a1 0x2952117c26b04f6 0x236c1bd880905d2) (w 0x280c36e8ae91106 0x3d412e825704b6 0x11141fb861b0702 0x1b1433480ff06fa)) (q (w 0x193c4a288b30c42 0x1cac117822b0c8e 0x1fd4013802300ae 0x3841ce80e7016e) (w 0x20841898139043a 0xc2c0808710de 0x1dc43e383bf013a 0x1d3416c805110ca)))) (q (q (q (w 0x21ec0fc801505a6 0x8aa001c3e1006e 0x4ec4a286530562 0x22645d0860d0c16) (w 0x16b410480c1012e 0x17542dd82c50fea 0x220c2ba886f05aa 0x25c30981e080af)) (q (w 0x3fc015822a81eb 0x187a015c61d128a 0x183407380270046 0x77408380ef0056) (w 0x1fd43be89e705a2 0x2084404827b01ea 0x21ec04e802110de 0x7e401b831300ae))) (q (q (w 0x1d3400a8051013a 0x109c214842507c2 0xc21588830aea 0x2cc3b882d905a6) (w 0x10ac26388fa8007 0xc4c02b87708047 0xf3c42282d9002a 0x7e41f0874d05a6)) (q (w 0x1a24312822a8057 0x9e43b8841104f6 0x2084229802b1012 0x21ec597800310de) (w 0x18344a28865006e 0x22540ab86130cda 0xb4c0fc80e10c16 0xb6400a8051016e))))) (q (q (q (q (w 0xf3c42283e10e9a 0x182c44a88b30046 0x21ec16981f901c2 0x21140288865006e) (w 0x1d3416c8015079e 0x5414580b707c2 0x1222011c3e10e9a 0x3840738421017e)) (q (w 0x20243b8809904f6 0xc00a81f91042 0xf3c42283e10e9a 0x182c333803710f6) (w 0xdf424e80e08057 0x1754441842b00af 0x208404c839d0fea 0xb6400a81f910de))) (q (q (w 0x21141f0874d0006 0xdc43d82d3079e 0x1dc401586bd0c16 0x221c20886888057) (w 0x131c5688a030a2e 0x1fd42ea88830856 0x2fc05d80c10bce 0xbba077c86f1042)) (q (w 0x1fd207fc42b098e 0x23442ea826b0612 0x1dc407780ff1106 0x21ec16980030a9e) (w 0x540288865006e 0x21141f0874d05b2 0xac4598895079e 0x8ac208829881df)))) (q (q (q (w 0x276430681e7128a 0x1dc404c827b0246 0xac44a8157020f 0xb640288865165e) (w 0xf3c42280ef1012 0x7e400a82d30006 0x20841f0874d10de 0x786229803710f6)) (q (w 0x24d402cc05904a5 0x1dc208819b0802 0x20840478771024e 0x1de3a6844310de) (w 0xb442b08af31475 0xb440828077024f 0xdc43d85750ac2 0x5402882d303f2))) (q (q (w 0x1274077802305b2 0x17f406087f50bce 0x208400180bb0bc2 0xf3c42281e1017e) (w 0x19b2011c3e10e9a 0x131c0c58ad1039a 0x8c441842b00ef 0x2fc05d849d0bda)) (q (w 0x22cc077880903c2 0x7e443788210056 0xdc43d82d30006 0xf3c422805110ca) (w 0xf843a682d9002a 0x222456e88868047 0x21441a9833d024e 0x202405b80c10fea)))))))) (q (q (q (q (q (q (w 0x24d422286c90bf2 0xef400183a90bde 0xb6400a805110ca 0xf843a6886f1042) (w 0xdc43d83cf108a 0x8c21282d303f2 0xac59781068057 0x21ec0fc886f08a6)) (q (w 0x21944108003006e 0xf3c42282d900a2 0x1d3400a880905a6 0x15402c402b87c2) (w 0x1541c0839e80ab 0x1fd40938889011e 0xf1405b80c10636 0x220c01583a702ae))) (q (q (w 0x7e4437880900ee 0x22cc01b887b010e 0x17842fe85ed0bde 0xef441080030752) (w 0x540288865112a 0x2114011842505b2 0xf843a682d3079e 0x10ec14688b08057)) (q (w 0xe8a02ac5bb00b6 0xcd43e3837307ba 0xabc18d81bb0e46 0x15cc14f80c1078a) (w 0x280c59e82ef0a2e 0x110c4418267098e 0x2254212887b108a 0x1fd202cc2d51166)))) (q (q (q (w 0x1b2430a839d00aa 0xac02c877106fa 0xea42f785e70cc2 0xc4c09c8895077a) (w 0x21c0fc886f1042 0xdc43d82d30006 0xb6400a805110ca 0xf3c42283e10e9a)) (q (w 0x15a015c023084a 0x21bc41087710132 0x1af43058003002a 0x211401b887b0056) (w 0x10941f0874d079e 0xe0fc82d30046 0x27ca00ac17d1191 0x15b42fc84f70e22))) (q (q (w 0x145454685928047 0x1ec173402b8ad6 0x1064143405180f2 0xf4c1f281da80ab) (w 0x7b403f405787b6 0x12942f7833a80b3 0x16e22f845d0052 0x1fa03bc72f0f41)) (q (w 0xa0403f40798292 0x3be0b8807e810f 0x4160ba84950ee5 0x41e41d80011091) (w 0x42a093c0550ec9 0x1fa085c23302be 0x62403f41398296 0x52e0a2807e8293))))) (q (q (q (q (w 0x1fa0afc17300fd 0x5fc03f414d829a 0x5ce14a80c482e3 0x514063820105d5) (w 0x31e03f81970266 0x217a099c17310a9 0xfac09941458006 0x472063c0c707ce)) (q (w 0x9c403f411d90de 0x254c0f982ea8267 0xb540bd82110402 0xc1c03f806d018e) (w 0xfac08e406d81ba 0xfac42f411d87b2 0x1fc065811d0916 0x1b603680dd060e))) (q (q (w 0x31c03683eb1239 0xa1c06e8bc280db 0x1b414b40cb87b2 0x1b606380af0196) (w 0x1fa063c28707b1 0x259c03f40cb830a 0x1bd4089801e823b 0x1bc4a58740803f)) (q (w 0x1c9c088876480df 0x2b4076806103ae 0x18606683e70212 0x1d9408880690e4d) (w 0xe6a034c3e7019a 0x2b641580a50832 0x7c05680d900fd 0x1d9403480af0152)))) (q (q (q (w 0x7e03083e703aa 0x7e00f81131229 0x18639081190e4d 0x1a608a811b0e81) (w 0x81a054c16f00fd 0xf9407940ad8296 0xd4200fc01f00de 0x1554277813705ae)) (q (w 0x3361f286f4815f 0x1b8c05786bb02fa 0x1e3c0078b290dd6 0x1b2c00087a7056a) (w 0x4a4183878508e2 0x2be03f81010d66 0xd341a383df0df9 0x10d206cc0af0682))) (q (q (w 0xd04359834d07ae 0x2be06c80af068e 0x18206cc5610269 0x134c1fd406180d2) (w 0x3b617a844080d3 0xba080c2a7092d 0x9f4046402f85ea 0x4460fb807e811b)) (q (w 0x1fa08dc1ff00fd 0x80c03f41298402 0x4de0f7807e826b 0x1fa035c06b00fd) (w 0x5a403f405f80be 0x5ae0b5807e82d3 0x1fa0a7c14f00fd 0x60403f406780ce)))))) (q (q (q (q (q (w 0x1fe0c3807e82df 0x208a0b9c49106e1 0x4a417840af815e 0x2bc20580cc82f7) (w 0x2be411847b0d2a 0x27407180270451 0x38e05480ae819b 0x58e38e86df02c5)) (q (w 0x5fe192815f0905 0x6060ad813b02e1 0x92c12881b500fd 0x61e0b481a0830b) (w 0x1e2416482190496 0x23c410d80e28313 0x131c01140e391e6 0x66e0a682428317))) (q (q (w 0x32a0dac3eb10a9 0x616054805f030a 0x73612681d102dd 0x1600380930009) (w 0x11c0d0814b0291 0x4c057400782d6 0x118a009c01d0032 0x662a484bb00f2)) (q (w 0x760d881b70291 0x11e49581fb0159 0x97a03cc09f0679 0x1814078856f041e) (w 0x27e0f586430c32 0x6c0088017015d 0x9240e881708023 0x6e0da8740802f)))) (q (q (q (w 0x2a1a056c11100fd 0x53c0a440ef81de 0x5a439140f180ce 0x68c10c8186829f) (w 0x178a0b5c24f0496 0x17e413c41878062 0x19b408b41b18cde 0x45e3068613128a)) (q (w 0x20641158911030d 0xf3c41b4187928a 0x21942458144836f 0x1dc420681b6828b) (w 0xb405e41d787ae 0x25d40e282a103ce 0x17e42ac82e70482 0x82413e866f0cb6))) (q (q (w 0xa7c0b58702805b 0x86412740bd8022 0x5ae00882c70342 0x71636c871712d1) (w 0x92c00c816902d5 0xf4c42a40198092 0x2002024c3d703ae 0x75e3fe816b9776)) (q (w 0x6fc2b384e902c5 0x1af43628573094e 0x2b0c0a1825915d6 0x6fe24584c7088a) (w 0x5b20f0c6f9106d 0x2514329871502aa 0x824306860b0c22 0x5b6209888082ab))))) (q (q (q (q (w 0x44125814f05d9 0x119402684c0829f 0x440d0404d81e2 0x68600882b881e3) (w 0xb220f3c01108f1 0x4439141ed8022 0x7ce008821e83df 0x9ba0fbc0111481)) (q (w 0x4416341f98022 0x33e00880ce83f7 0x4b20e8c01103a1 0x44051412d8022) (w 0x5e00880168147 0x732099c0110265 0x440c441cd8022 0x1e00880068313))) (q (q (w 0x219a008c3df1055 0xe720ffc82f0816 0x12720aac09902aa 0x182c36680e10306) (w 0xcf40aa87f50242 0x26420884010c82 0x10ac4378821021e 0x5562258049108a)) (q (w 0x241ad835708b5 0x56c51f400986c6 0xb6c51487f5016e 0x19742fb86db0412) (w 0xfcc1bf87170e32 0x211444184c70ae2 0x22100c44b0092 0xa1c437882102aa)))) (q (q (q (w 0x15c42a8049108a 0x55622584c71102 0x58c28b86ab110d 0x80e215831d00ee) (w 0x2154101820102a9 0x2114441888100ae 0x76c001885f0092 0x21940a280491102)) (q (w 0x1d3444081c703b6 0x5564048049108a 0x8062c082d903c1 0x83e1ab835508b5) (w 0x15b418e843100ed 0x21ec10081548423 0x806590841a82ab 0x802107c35b041d))) (q (q (w 0x86614383f10856 0x44c13d809903f9 0x83c00486410402 0x3ec33886928227) (w 0x2ddc16f81150712 0xaa40f180a7037a 0x1bcc1058a291672 0xc7c337865d0db6)) (q (w 0x1c7c38b87190e36 0x15c41f9837f00ee 0xa1c10c803d0226 0x131c225820f0086) (w 0x7b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,16644874453),(2,51177427936563469212387987540739776516),(3,837766298922442804),(4,1382800028217782033943337471990618224031449116),(5,263407994123709836569747424195309331632810708187529220),(7,2040039),(8,136904230830164),(9,14631420108),(10,38387195238940658712977463),(11,7047507517102942773384),(12,9335160512712199823510),(13,15033171992),(14,15906218120),(15,100609676443681),(17,420610109544294034534921802653665629536309),(18,114859316620756203868667949),(21,881489781532139233350628712516),(22,4828281495442836010299105454340272617519579161),(23,32039855012066195602448405),(26,314474552489441271389002047513),(27,16175112405),(29,14362001432),(30,11602052046341595040710504151433241152054939263001),(31,38388006751547119590703126),(32,6936846558568276579038940627583052),(35,139100503253044),(36,215),(37,124834577955048838641868832),(38,76171182104313496599822469),(39,309519165960538665034744758289),(40,11806281034482084618249),(42,5839167517),(43,2072801),(44,12953460911),(45,484580867950477526198041508983773958578182),(46,314465182133603519358027694100),(47,1122439),(48,1008889889078911009),(49,1000352270494138392211066683424),(50,16712081601),(51,1122437),(52,38387896246749454301323311),(53,1187977),(54,12953264180),(55,123155503390753),(56,8892267488468502978696),(57,932341890627543176),(58,633902075796026815506279694510),(59,38387896287281850947977286),(60,2292174755704676234238833057022001),(62,7674714826158011170956),(63,11812520072),(64,16644841556),(65,59488125375526724659727937540952178758),(67,125906699345972),(68,127008962437172),(69,1098981675117879348),(70,15385147566805177770004),(74,20605184092936967036127235317585584134),(75,84628386433217747979804692),(77,3837386685925652897799),(79,312047864807224770123569977191680805879127891995934736),(81,1153061708514320556),(82,1139533865390080096),(84,12282290311),(85,117107988783156),(86,106114483273864),(87,9798992004),(88,117107988668468),(89,16644743254),(90,911231467481445198121057140781),(92,16710795288),(94,1000329907432677502560640704575),(97,11843201538727830822919),(98,16913465441),(99,10268672085),(100,262474119147017101854177140761),(101,11141415048),(102,93097618525725993520513029),(103,1153060604506112052),(105,1117010917370028164),(107,140202162446514),(108,140754602909879),(109,124826276785102180816461828),(113,140200014692484),(116,100063947530294),(117,4783680005045774749157731231672740740323229702),(118,32039855012066195602448388),(119,140203236188338),(120,12483674284),(121,136349642924065),(122,1260136399559269766586853486936634398634876948),(123,2064508),(124,124521757776277158265823254),(126,382498151756759435198178190410558245904404),(127,124826276857168573766492182),(128,314466089639638480372145266710),(129,123159530414164),(130,16913170529),(131,1144053407936053374),(133,9187559517083812266036),(136,12953460909),(139,382494994515688989014953727337641728540692),(141,12953460881),(142,132504104517768),(143,1148554810352066750),(144,1022593785491953435013056020567),(145,10330469431197724491796),(146,16711860310),(147,123151745474645),(148,16174817457),(149,1148557009173881015),(150,8449478081103512387636),(151,106115154362503),(152,38388006954214600514904086),(153,1107991623890296884),(154,16174686353),(155,11879702673),(156,11074052148),(159,4612194981816908029997),(161,279807698323500492044639010848),(162,1117019165720191081),(163,16711688304),(164,11812503688),(165,11611185204),(166,15369281588),(167,77380587377136758183821462),(168,124825760307802113252712527),(169,1098981675118133300),(170,9372063014103636508725),(171,1540284404982276118),(172,105558955434048),(174,1098976176620339252),(175,15503515783),(177,129359748680723983330164806),(178,1098981675118002228),(179,14905446628856040898589),(180,12282355879),(181,1135030264285274176),(182,138555108892701),(183,11812520100),(184,96768164659336),(185,4259615217133407014784872632749628052252082220),(186,14228103265),(187,136901412487222),(188,21103786620222760761853058180589027350),(189,1153054008711561376),(190,38387195238940657437827097),(191,15973802119),(192,96766150369317),(193,7221231096757792477544315527307269),(194,135252212367495),(195,567608602120696844904411353793161001803796),(196,140200014872726),(197,420610109544294033325885302574594197520437),(198,4611978784842451255318),(199,18611342099260499994968268333807779889),(200,507587455961990950708201242668),(201,39187906601334986866819359137068886097504411762706),(202,104465886683271),(203,103365100077108),(204,126034501659974902866935813),(205,125906363514932),(206,16712114228),(207,38388006882169101775986713),(208,12953575596),(210,123159665344608),(212,2398315440155648008200),(213,16443416628),(214,16443547700),(216,15975173130948329078804),(217,1139547611432755252),(218,15033639008),(219,16644759636),(223,21103786607845174016140741836808831008),(226,1030021426576278999395742834782),(227,1139537709519003701),(228,10331185523329685700628),(229,26297272838395678129823769),(230,9076649365211933098148),(231,38388006954230545581228102),(232,12819341489),(234,12282388532),(235,1135030265628328000),(236,1121512867662405686),(237,139104865665236),(238,131957436235919),(240,16644735101),(242,12550823988),(243,106115557081140),(244,479136350120297425260026634645980542402589),(246,140200551833772),(247,139101174472878),(248,28412966809682178847457300),(249,139100905914420),(250,51177428023221085793878941840464576518),(251,77380661402831873436532908),(252,1148557009375445044),(253,12819292332),(255,1135033564162474081),(257,314470925970277396723616374863),(259,1098981675453677620),(263,4169459613798752862285),(264,38388006967746293205229647),(265,1121499673590530100),(266,9076897063189559279668),(267,140754199961652),(274,1107986125392363572),(278,124807187562548),(280,1148557009375043636),(282,140202162446388),(283,1153060609606557748),(284,428359293447726618612752400430),(286,124826092322162295106363431),(287,1022571721747150195295640870967),(293,104465886920854),(304,140204444229684),(306,135802303840308),(308,77078356174452272879616054),(310,11363577191111498047513),(315,20771337592410081520240228793716146205),(316,96725429056282854917668884),(323,8322211925),(324,37782510923150869070585881),(327,117110606028852),(329,25692699239116721896062996),(330,139101174472756),(331,14227914836),(333,1148555358832615535),(334,1139537163924963430),(341,1148544363783618662),(342,16644841596),(345,19647332212729982784610326),(349,262472607657615617999122038813),(353,16644743293),(357,9445881522749135487159),(358,38386973832963681350492185),(359,945889557857517472536567668761),(361,16644743264),(364,16913465557),(365,1540300897656692758),(366,34156213156237184156049425),(369,3568271695879376844661673703677928394424008736),(375,15237582622516214161430),(379,262474421489161483201370275844),(381,218259904036963),(384,28412966742131483441569812),(386,18135916674775919785852948),(388,29319661129369800717606937),(389,1459212463857246217),(390,232759023736076107085114449942),(395,29318849450111458238210070),(403,1035945575865442438),(408,129757741351049),(414,15053020595190753755202),(420,1143983581094928469),(423,26296424243129542303227924),(428,2096693380652512734807619436242222704152742674994162769942),(433,307041169597786374370585231388),(434,111225344855152483302383633),(435,210023767433310),(438,63473212966837899587181743815665393708),(446,8276094662233603991441753449431069),(454,1000352269977598010409147957277),(455,132505782591621),(456,1031437027898433672),(457,435580207154399965940830382033066233430045),(460,1153061708849963198),(462,84628017354219986402648089),(468,1540282755445891091),(473,314474553079777614144354091056),(486,124825649627337670323806215),(500,141304224686144),(508,1720444885033402462),(514,8276094665860639745236720230613024),(534,14093884496543895789647),(540,1261025489527685125),(542,38387453493357689371549721),(543,15237402456538739040278),(547,111225344864159682825822285),(552,15436906723),(554,11806479192865823432752),(555,37781330218940160975044630),(564,140752589668497),(566,633902378470275652120437309614),(571,1139543212245663908),(589,1148555906574876724),(590,15089828501747556081668),(591,77380587633871627583520977),(602,6510272597),(607,1080994217999302828),(613,37783101291044111051563044),(619,2576145827361974932342054689685536),(624,136905304703060),(626,13134644792563942072388),(631,1148557009375371469),(632,126035128867289459990233148),(634,96718235024267886302036000),(635,51344007512730298545539453113579569196),(636,954846144130785364),(644,138555176222816),(710,140204713124028),(724,123153691705429),(727,1153061708313116862),(746,1148557008100139191),(758,1823994134176776196),(763,3449175),(764,3547445),(765,138552692973652),(772,14942159953224739758086),(775,3449113),(777,3514649),(778,3547417),(796,311992929976338370547801489474),(798,1842030525603495980),(799,16644833365),(800,14942340130748496445506),(802,11252991316006586122306),(809,3383607),(813,3547447),(814,1878068121400131634),(817,16644022369),(823,3547457),(826,3252549),(827,14610384314611207356482),(836,14610298737421724516418),(840,1153061709319749815),(853,3514711),(866,3514721),(871,3416421),(875,309521886228302928163606331430),(877,3449191),(889,3481969),(892,16644022357),(897,14905541226988472623148),(900,37783433354935644885319712),(906,3383655),(937,67964043233924354043150126101660057604),(942,67),(943,77380587633871627583520972),(958,136351724003460),(978,140754468921532),(980,1153061709319676092),(1005,8296352310013454361379438493581316),(1036,15384967400829514850324),(1042,9445881522749001416894),(1043,13023973324872827199510),(1064,140204377366732),(1078,14093884496544365289527),(1086,1157562001888608368),(1093,1540282755446382614),(1096,28412966809682178847457288),(1098,3383639),(1100,18740379584583234373206036),(1102,3416445),(1105,14093884498193834369086),(1109,12655038443398636167190),(1112,1153061709319864533),(1113,3383679),(1114,11363568183911840456729),(1119,136902083248192),(1121,1253460),(1124,688152),(1125,16643792981),(1130,136350247157824),(1133,141295700901952),(1136,29319919505397767626555414),(1138,1855536379099480096),(1154,247614304797877565876598923268),(1155,3137857),(1156,38386973832963681350451225),(1158,14020088513050473963580),(1168,1153060608666992819),(1170,16980549716),(1172,262470492037476332793191841836),(1173,16980549684),(1186,3416373),(1192,17114833145),(1205,11363649242107861958661),(1214,11806488200064608370720),(1225,139104933036225),(1231,28412966809694825110355993),(1233,136901412159542),(1234,139654687866964),(1238,140754200477925),(1249,15237582613718174720022),(1253,2150175607069896720337864199553028),(1259,19647332235236435579535368),(1260,19647258394216945212899348),(1267,1148555359906676919),(1269,18135842874288826065534996),(1272,75566940623001156706558099),(1278,1008859096646098965),(1281,14093884496544566927454),(1286,314470321470415540720478142508),(1294,227056332455986),(1295,8855473099851636269140),(1300,13208364209916567396390),(1304,1107986125593821247),(1307,116558434312327),(1317,14020097521898996146236),(1320,13134568226422474448964),(1332,1139544861982556347),(1339,38385793119740276307787798),(1345,14020088513050138124341),(1358,139104933036273),(1362,1148557009912316094),(1364,13134590746619634556964),(1369,10330613566177009647636),(1378,2924853),(1379,36875853429412795251048468),(1380,1544801748974714930),(1383,314463067251302467504370524185),(1385,1080994217999245484),(1387,93091900179186579986096153),(1391,12987016787982039588881),(1395,93696436884977388666396697),(1411,1144046262788145329),(1413,1040435979809603750),(1418,1585320401457225760),(1419,15237433991081979469849),(1428,139104932995255),(1430,8438495061204280295303905735229444),(1431,34155954870289456265691158),(1432,2435051291319650533380),(1433,13134550211474074664996),(1439,136905774579814),(1442,38386973832974677137874969),(1446,116551789518869),(1461,16912228437),(1463,1932095923027591238),(1482,1008906931979452512),(1487,9335137974922853712048),(1493,136354474926109),(1499,136895707914264),(1500,3456787025699210412184038061023333265229160470),(1502,849282180840613479260470698078),(1512,83571273015320),(1514,136901412257846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1dc0b1851716dd 0xf418e84310087 0x21940a2800310be 0x208444081c703b6) (w 0x1d34024884510de 0x4f4596403d9106 0x8341d98703030e 0x9b4113822b00f2)) (q (w 0xe94050827d0316 0x10203bc33d0c82 0x1cac3528469084a 0x284437804f011a) (w 0x21540248845074a 0x1063a688370816 0x1e40b9890708a9 0xbec3818ac70416))) (q (q (w 0x1dc02084a30952 0x105420186770c82 0xb0c41b80a1074a 0x17642b6886f1042) (w 0x220c13e82d50b02 0xf43a68049108a 0x2412020c87b02aa 0x206411583c50062)) (q (w 0x20dc05083a51116 0x22742fb890d05b2 0x8c1fc87170e32 0x10419b84cd0862) (w 0xf42c0827d0ada 0x1d34437882102aa 0x124422888310f6 0x3041048bb88047)))) (q (q (q (w 0x22041ed81e08063 0x12442281c7007b 0x1060e380c510aa 0x13e024884510ca) (w 0x182c14286530061 0x264087809713d6 0x220402b877110aa 0x304104859710de)) (q (w 0xb0c018c049108a 0xc40f0874d0046 0x1caa03bc74d0046 0x43c0a1838700fa) (w 0x7740e984a106c2 0x1dc442a8425098a 0xc0a2875f093e 0x1754095846d1162))) (q (q (w 0x76c492857500ae 0x2114440828711b6 0x202415f859710f6 0x3b4272407d8ac2) (w 0x38430686cf0332 0x1f2053cb2f0946 0x11ac03b87f50cc6 0x1243a68023009e)) (q (w 0x64c3698a5081db 0x128c0538093005e 0x3b416940a7965e 0x11ac3a6807d03c2) (w 0x1dc3fa8049009e 0x104422404f8046 0x24c59840418092 0x2acc06680e506ca))))) (q (q (q (q (w 0x1b3c30a85f90dde 0xd6c1ab8a510daa 0x55a03bc2090232 0xd8c1fa83f31592) (w 0x26c143820900ee 0x217c06083170896 0x22040ed81450006 0x2194597886f1042)) (q (w 0x4643fa80c10082 0x21143a6887b009e 0x1d4c20240778092 0x1b8404e8093028a) (w 0xc1441b86ad0d92 0x1dc13e840b005a 0x1fd4060804110ca 0x211443d886f1042))) (q (q (w 0x1d3402781190092 0x21140e380c4805b 0x382020c8650092 0x82c03c407781fa) (w 0x9ec04c89eb13b2 0x279c262820f0012 0x21bc4108425084e 0x15d442f844b028a)) (q (w 0x11ac00183b51102 0x211443d8119165e 0x9ec18640098092 0x13d4554407d8232) (w 0x3841118221088a 0x1854367865d0d7a 0x1ab435288950cde 0xd8c1fa83f302ae)))) (q (q (q (w 0x1f408c8b2f0896 0xea41b28b30819b 0x225437980e50872 0x1af4361831f0c2a) (w 0xe1458a88e10d92 0x208400480cd094a 0x124422811910de 0x11ac43d8145076a)) (q (w 0x272a004c00310be 0x1b3c3768183088e 0x1b8436c87150c2a 0xf0c4f38083098a) (w 0x2fc05b844b084a 0x16a041c2d10176 0x5040d4822b158a 0xd8c19e827b093a))) (q (q (w 0x239202dc0bb017e 0x16a066c1510706 0x1dc202dc3630132 0x21bc410805b0802) (w 0xc42f844b076a 0x4642358145019a 0x16e024884510f6 0xe14428829b0285)) (q (w 0x20c02d8353094a 0x208444085750012 0x464024884510de 0xc42f887b028a) (w 0x14075400988d6 0x1c3c0e185f9079a 0x1b5c38487110e0e 0x16bc2b584c51506)))))) (q (q (q (q (q (w 0x208421282d10b5a 0x21142b0811910de 0x50409f84a30092 0x29a002c27d0996) (w 0x21bc4108005081e 0x464024884507fe 0x544207802e800b 0x1afc35e84f1011a)) (q (w 0x504002849d080a 0x128c26585df07fe 0x217c004858104fa 0x20841da81450006) (w 0x110c16a887b10de 0x11ac08c8049108a 0x1425a8836800b 0x124422802d0082))) (q (q (w 0xb4c02780230e9a 0x225431c888a800b 0x2b5c0e58647063a 0xa1a004c28704fa) (w 0xb641b80238df2 0x160248845000a 0x215446a85d702f5 0x4a41f4814e8083)) (q (w 0x25144b580da809f 0xc4306860b1106 0x82404c8289012e 0x1dc402488450fea) (w 0x143a6803710be 0x12442284b5106e 0x215402b803c8063 0x472018c031007b)))) (q (q (q (w 0x7bc3be816900ce 0x5b440482bd009e 0x202409482bd05da 0x17340b6404f8ee2) (w 0x20240028771009e 0xc415e80410062 0xb2a018c809000a 0x10644185b709de)) (q (w 0x27a027c11900ed 0x251444e8093004a 0x4c432a834f0382 0x30457382a714ee) (w 0x962b6827d0412 0x20202bc3db03b5 0x16e02b88810832 0x21143b8842b10aa))) (q (q (w 0x30418b40778092 0x16dc42a86910fea 0x1d34024884500ae 0x1dc42128031000a) (w 0x16a02bc0771106 0x220420988550092 0x1c0a02bc77100ae 0x39c4eb860d030e)) (q (w 0x9f408b405b8142 0x9c014829280ef 0x16c03b80e1093a 0x19041d280a104fa) (w 0xb8a014c415067a 0x111458a804b0802 0x193c4a286c50cd2 0xaa415181f50c8e))))) (q (q (q (q (w 0x217c020827b00ba 0x21bc41081db006e 0x264079800509da 0x9ec18487f5017e) (w 0xc43b8805700fa 0x5b43a68049108a 0x142002c03d0ee2 0xf8400240318cde)) (q (w 0x12444081db006f 0x10608880f0807b 0xf401b840b106d 0xf62db8824806f) (w 0xdc42a83e70009 0xdf401387da800b 0x1af411588b501ce 0x2ef409089450c16))) (q (q (w 0x2dc04c827b038a 0x9e215807d0176 0x1401bc0490249 0x10ac14389a48097) (w 0x1b241b381e880a3 0x182c30a81c31166 0x9cc14283011132 0x26418480c1073a)) (q (w 0x38407f860a80af 0x1d7402b817680b7 0xa1c4644057800a 0x14028805700bb) (w 0x12c14384e10096 0x43c4644051800a 0x12c143805100af 0xa7c55280f680a3)))) (q (q (q (w 0x26400280c11132 0x1fdc13487e080ef 0x165c002842500ee 0x163443982ba80ef) (w 0x70c36484450706 0xa1418088990c2a 0x3041ce826b04e6 0x1dc0bb80990612)) (q (w 0x268a03bc0050eba 0x1403b827b0612 0x1414384e1050e 0x14402b82871192) (w 0x20e2028c04b050e 0x156c1ef87fd1326 0x20b203bc005050e 0x122c05b829f0032))) (q (q (w 0x10ac013805b09ae 0x20e450f8831101e 0xf7c41a883b105e 0x142ad8287001e) (w 0xa1c05c80770132 0x254441c4019800a 0x1400c83df004f 0xa1c0288057050e)) (q (w 0x1d8200cc4130096 0x1d8c00284b507be 0x4200cc0190092 0x14024883d050e) (w 0x14420c801080a3 0x4600280190eca 0x131c459823f1145 0x1461f280048033))))))) (q (q (q (q (q (q (w 0x17c05740118022 0x454012405780ce 0x3040cf803f085e 0x16e0ff884c804b) (w 0x35407180d1015d 0x2874004407781c6 0x2b5c060875d0c8e 0x100c20a83a50412)) (q (w 0x206422c822a8013 0x283438b84f7011a 0x82c201841506da 0x15b413e844b158e) (w 0xf7c002407d874a 0x23606088988107 0x442768147117d 0x1940084097800a))) (q (q (w 0x40b54065800a 0xf9404b80650096 0x27f40e44065800a 0x184c355871f059e) (w 0x19457386590cb6 0xf204bc04b0182 0x1da204cc29f0556 0x46427780990566)) (q (w 0x219c14e8869167e 0x140078049109a 0x26602580c10022 0x21cc2bd81910025) (w 0x2a942d684dd0346 0x109c21485af03ee 0xa7c15082a5084a 0x4408c808d03e2)))) (q (q (q (w 0x12c06080050eba 0x216418b8774813f 0x2c5449440a78182 0xf40ab8279084a) (w 0x251444a866d0d92 0xc7414f82a1054a 0x183430586130c2a 0x44559809f011a)) (q (w 0x46402580c10eba 0x20ec5a680050aaa 0x20c41c88311056 0xf604b80650132) (w 0x1094214823903ed 0x1ab40188b30811b 0xf2c44888e102c2 0xd4c17b808d133e))) (q (q (w 0xa9408f83990026 0xffc04e8093053e 0x13c2aa8457031a 0x20c4415883b0232) (w 0xf413e8083105e 0x3043ae80650022 0x14007804b012e 0xc602880051346)) (q (w 0x4c19383110669 0xe3c08f800d00ce 0x3c06c82d100ee 0xf61f28102801b) (w 0x2a742b485451072 0x1400880310ab6 0xa1c13e8ace8063 0x12c14384190eb2))))) (q (q (q (q (w 0x322028c03100ca 0x2b5c3238a1d0012 0xa1c20583a50412 0xa1c2058bd48013) (w 0x19401880050012 0x1ab2004c0510096 0xc7403e83c50362 0x213c42580290862)) (q (w 0xed4007805b102a 0x102c05083a50002 0x14004855b135a 0xc414380650806) (w 0x600283e50096 0x124006c00d10b1 0xc4143840b0022 0x400280090096))) (q (q (w 0x1d2000c00507ca 0x1ac09a807100e6 0x42400780610742 0x4406e859707ca) (w 0x60328001000a 0x2400083e50019 0x12401882870816 0x600280110096)) (q (w 0x263fb82cd0a11 0x1fa2006c0c1007d 0x1744004800d01d2 0x12c00880010b8a) (w 0x1fa2006c065000a 0x464086884f004a 0x1942768009001a 0x4400085d10b8a)))) (q (q (q (w 0x1fe2004c0050096 0x16f40328009014e 0x4400280010ba2 0x171407b40098096) (w 0x3600280110002 0x9600783df00b5 0x1c74173842d031d 0xf2c35686ab0cde)) (q (w 0x27404982f711c2 0x103c1ff856d009e 0x10ac01a82a304fa 0x86c01080ae8063) (w 0x61405e824f0bda 0xc405b80bb017e 0xa7c0418831101e 0x13b4205842b006a))) (q (q (w 0x94006804b0ab6 0x42e285d10012 0x2600280650022 0x10c4268831d039d) (w 0x20ac1d284030052 0x2440a884f07be 0x17442e28065004a 0x12c00880050002)) (q (w 0x19406e806f001a 0x1400880010ba2 0x216420589a48013 0x16f42e8800910fa) (w 0x4427680050002 0xf7c1f280a48003 0x446440098a12 0x345e88286801b)))))) (q (q (q (q (q (w 0x600080490076 0x600083eb0009 0x21b2002c0590081 0x59c031400d88e6) (w 0xa5413281b28023 0x8b423140218002 0x32c0e88194804b 0xa014c0a902de)) (q (w 0x56c518400387be 0xd653480f08063 0x6b40d7801d0049 0x76000814d0292) (w 0xc012c8cb106d 0xfe4648bb70077 0x17ea01bc287006d 0x20a40be883b12a2))) (q (q (w 0xec01f83d70006 0x1265a281248083 0x12e001810716d5 0x124025895116d5) (w 0xec01f83d70082 0x1061438124807f 0x20bc41f80550ed1 0x3c00183d7007e)) (q (w 0xec00181d90076 0x5340108104807f 0xc3fe80010006 0xf5c20580408043) (w 0x8601d803f0042 0x57201dc00102a5 0x40b2403f8002 0x12e00081968093)))) (q (q (q (w 0x2c2027c0010155 0x40ce40518002 0x16e000892a80ab 0x752030c0010355) (w 0x40f240638002 0x19e000829480cb 0x84a038c001040d 0x410a40738002)) (q (w 0x1de00081e680eb 0x7ca03ec001042d 0x411240838002 0x24e000849a811b) (w 0x22a04bc0010461 0x411a408b8002 0x27600082368133 0x7e204fc00104c1))) (q (q (w 0x406740a18002 0x29e000828e814b 0x2a044c0010111 0x4096400b8002) (w 0x2c6000814c8157 0x42a036c00100d9 0x409c40b78002 0x7e000801e8173)) (q (w 0x21a05dc0010295 0x40cd40878002 0x11e0008046817b 0x1a05fc0010265) (w 0xf5c42a40018002 0x840d240078042 0xf4c003c003000e 0x32628488808043))))) (q (q (q (q (w 0x32e00183e5106d 0x33607b804103b5 0x32c00180210df2 0x1e00383e5000e) (w 0x732010c1271079 0x20c29780cf82d2 0xc41a883908ee 0x1c04380b100c6)) (q (w 0x2204067808281a3 0x1c04380b100c6 0x334003856507ae 0x20da067c00301a2) (w 0x3460678003007a 0x34206ac0d70bb5 0x3442d480cf0816 0x1be406740d7819e))) (q (q (w 0x33e06b83e501a2 0x7340b4808301a9 0xc41b80d180fa 0x13b404380b100c6) (w 0x1c2b282d5019e 0x34c019801681ab 0x20c0b4808d049a 0x21c05880631102)) (q (w 0xce0038565017a 0x18c068863f01a9 0x33c27680870162 0x346003856505aa) (w 0x23412684f9002d 0x2c4031800302d2 0x23600380bd010e 0x3441ea8003106d)))) (q (q (q (w 0x34c37c803281a7 0x20da019c0d107aa 0xc046c08d0ab6 0x23404140d1800e) (w 0x2360018007010e 0x2c400e81b90661 0xe4200ec007010e 0x814026833f064e)) (q (w 0x2dc01cc1490072 0x740c481ed09f2 0x230c03e8a370bb6 0x2f405880d1106e) (w 0xcc16a80cf09da 0xc04680070112 0xc066404d8196 0x132046c04d0066))) (q (q (w 0x13601988450046 0xe2065c0231089 0x7b404280b700ae 0x2242ed801d0312) (w 0xb5406784ed017a 0x1f404685810066 0x2c40e681690052 0x1342ad8063010e)) (q (w 0x7602683e5000e 0x159405f83d71011 0xa600e8007010e 0x5a40b884f90155) (w 0xc3fe807700b2 0x1c05e80870162 0xa40654003803a 0x5643ff40338006)))))))) (q (q (q (q (q (q (w 0xc019855b017e 0x1c043801d0052 0x9ac09d80728007 0x760db8844800f) (w 0x184053808b015d 0x13c02880ae8053 0x14405c803e8067 0x20c014403980c2)) (q (w 0x7ec12581690152 0x392014c063008e 0x182c22282e500f6 0xa9c4e188270cce) (w 0x18fc00e403f8232 0x164c2e684be803b 0x1360018067013a 0x13e0338129173d))) (q (q (w 0x2bc02880b90095 0x248401d404b814e 0x13c0d080bb096e 0xee033805b0b9a) (w 0xca027c3d70039 0x14603a82510152 0x7600e804f0249 0x1d32027c00310bd)) (q (w 0xa1c41b805787c2 0x191202cc663003a 0x7ac58a82db06d2 0x70441388ab088a) (w 0x464080803f034e 0x2024484843d054e 0x3043ae842b10de 0x12a01fc01d00b2)))) (q (q (q (w 0x1660b480a90106 0x741df802903b5 0x76c03180390efa 0xa63fa801d077e) (w 0x16e43281fb1615 0x198c01f80291101 0x1ff201fc3df0053 0x10401f8297002a)) (q (w 0x5600e83bf0052 0x3dc41a8b290fc9 0xefc0208015007e 0x1d8200ac029003a) (w 0xa600e8413096a 0x5600a803f02e9 0x54440803b10f5 0x5600a81470cc6))) (q (q (w 0x10f201dc05d0039 0x464060890902f2 0xa9c00a801d0856 0xee404803b007f) (w 0x190405281bb0021 0x80c1c286670802 0x10ac0df848b0242 0x1dc402d8047003e)) (q (w 0x164023882110de 0x5427685dd1102 0x202402780630b2e 0x20dc00e803b0fea) (w 0x46331801d050e 0x122c021403b87be 0x1ff401f88c88087 0x741df80110082))))) (q (q (q (q (w 0x20c01a403f8076 0x5a409b807e806b 0x1ac19a8ad3006a 0xb741c0831b0e4a) (w 0x11c00f81bf0086 0x154215803f0fca 0x287c41887fd01ee 0x20b424584ed001e)) (q (w 0x540088041052e 0xc01d801d077e 0x4401d80288023 0x28a40c08b328023) (w 0xac50187190db6 0x1b3424584c70856 0xc2c06f401f81fe 0x19d408d801f005e))) (q (q (w 0x104456f86890e56 0x3fc30586bd00be 0xed4215848b0406 0x2084033804b00c2) (w 0x43c060840110de 0x15e4026401f8ee2 0x2b45838005067e 0x165c02f817f00fe)) (q (w 0x13b400f886502be 0x16033804b00c2 0x143fa8059025d 0x13c44080670096) (w 0x1b400a801d0e9a 0xf7c33183df0022 0x17243d28992800b 0xa1c07b8067106e)))) (q (q (q (w 0x5d40028011003a 0xefc0044005800a 0x26002801d10aa 0x22cc21f800d048d) (w 0x1400d80c10ca6 0x2006c2a7003a 0x12c024807f00ca 0x77c135808f00a6)) (q (w 0x25f417080e101ca 0x7400d80c100c2 0x1bc0028801054e 0x343058667036a) (w 0x14400800f109a 0x142000c0090ada 0xe45ca806300c2 0x1fa42ad8063000a))) (q (q (w 0x600288550002 0x40a3800510a9 0x228c1e0823c8003 0x22cc00c82ef1452) (w 0x112c004856d0e2a 0x3c426848b098e 0x304000884b10aa 0xc00e80050036)) (q (w 0x1d942038276801b 0x1bb452580b5041e 0x1a400687070d9a 0x8442b6884f102a) (w 0x131c2258009003a 0x2154007884d0916 0xc00080051096 0x28a401888a2801b)))))) (q (q (q (q (q (w 0x131c00487151166 0x212c007884d0916 0x1fa42ad80630002 0xc0028855001a) (w 0x292c0038aa88023 0x1fa400887070d9a 0x2154007884d001a 0x212c00480010946)) (q (w 0x20aa000c003000a 0x1400e8001024e 0x2002c3d30003 0x14422800787ca) (w 0x261ed8000800b 0x76c41b86f90191 0x141df80010886 0x1d32000c0070012))) (q (q (w 0x1602b8837018e 0x28c009843b0141 0x1e27785b7012e 0x2cc1e9802510a9) (w 0x1c4414009908a 0x3600083bf03b6 0x4641c6860901e9 0x1044048800a801f)) (q (w 0x183c36281230872 0x1004007866b0cda 0x464597809b0ee2 0x304143886f0eba) (w 0x2204006887b0916 0x13c00480050fea 0x241df81db05a6 0x2cc0f040059102)))) (q (q (q (w 0xb0c0024009800a 0x27c2002c009005a 0x18401980af0126 0x5c03840098ac2) (w 0x93402281ed0176 0xe400480a904a2 0x262b0806300c2 0x1444180991089)) (q (w 0x24016400b8002 0x11ac22880051106 0xc000800b05aa 0xf4c5d582968007) (w 0x1dc44228003079e 0xa5c20580cc800b 0x141df800300ae 0x220c00380c48013))) (q (q (w 0x2c5c07c40078002 0x22541ac400b8182 0x1af4337865b0c2a 0x252006c0c10d92) (w 0x9fc4ec800f8186 0xe0c31e80790726 0xa84006844506fa 0x304200800b054a)) (q (w 0x3d2005c4110232 0x2c2148393001e 0x160408c84010822 0x21ec437877102da) (w 0x1fd40028009000e 0x8c14b40078eba 0xc00280070013 0x14001800905a6))))) (q (q (q (w 0x220c0778864800b 0x4001800500c6 0x20ec002c3df0007 0x1401340078002) (w 0xf2003c0070006 0x160038003000a 0x12003c003006e 0x82003c0070816)) (q (w 0x1c00283d707ca 0x444140038006 0x220403387a8800b 0xc404800511b6) (w 0x1641b86630002 0x16002808110a9 0x1be415640078c7e 0x75a002c005000e))) (q (q (w 0x1440683df12a2 0x141f280010006 0xc04f89a48007 0x2122003c001000a) (w 0xf5c003809f0692 0x216400080050006 0x40018005013e 0x507ca)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h46 h58 h59 h64 h78 h79 h92 h100 h108 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1226,(R u46 Z2333 46),Z3359⟩,⟨⟨Z405,(R Z4165 u60 60),Z405,Z405⟩,Z1515,(R Z2642 u116 116),Z3649⟩,⟨(R u79 Z751 79),(R u101 (R u65 Z1703 65) 101),(R Z2885 u64 64),Z3861⟩,⟨(R (R Z1037 u92 92) u116 116),Z2011,Z3158,Z3986⟩⟩,⟨⟨⟨Z35,(R Z4097 u60 60),Z35,Z35⟩,Z1294,(R u46 Z2354 46),Z3456⟩,⟨Z475,Z1554,Z2753,Z3715⟩,⟨(R u79 Z811 79),(R Z1788 u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3895⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2056 100),(R (R Z3234 u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1363 u28 28) u59 59),Z2429,Z3543⟩,⟨Z522,(R u79 Z1587 79),Z2803,Z3760⟩,⟨Z903,(R u101 Z1890 101),(R u121 Z2973 121),Z3931⟩,⟨(R u21 Z1133 21),Z2181,Z3297,(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z178,Z4148,Z178,Z178⟩,(R u85 Z1475 85),(R Z2588 u116 116),Z3609⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),Z2849,Z3792⟩,⟨Z956,(R u101 Z1941 101),(R u121 Z3038 121),(R Z3950 u78 78)⟩,⟨Z1190,(R u108 (R u100 Z2264 100) 108),Z3317,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4076 u60 60),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u57 Z1239 57),(R u46 Z2340 46),Z3417⟩,⟨(R u65 Z441 65),Z1519,Z2646,Z3665⟩,⟨Z777,Z1732,Z2900,Z3874⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z2033 u36 36),Z3199,Z3990⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1312 u28 28) u58 58),Z2387,Z3496⟩,⟨Z488,Z1562,Z2768,Z3721⟩,⟨Z830,(R u108 (R u100 Z1846 100) 108),(R u121 Z2933 121),Z3912⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),Z3258,Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1384,Z2488,Z3564⟩,⟨Z541,Z1592,Z2812,Z3764⟩,⟨Z922,(R u101 Z1895 101),(R u121 Z2977 121),Z3935⟩,⟨(R u21 Z1143 21),(R (R Z2194 u44 44) u59 59),Z3303,(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4153,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1496,(R Z2593 u116 116),Z3615⟩,⟨Z593,Z1635,Z2856,Z3820⟩,⟨Z967,(R u37 Z1961 37),(R (R Z3100 u92 92) u116 116),(R Z3954 u78 78)⟩,⟨Z1202,(R u108 Z2268 108),Z3322,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1251 57),(R u46 Z2344 46),Z3436⟩,⟨Z460,Z1533,(R u37 (R u21 Z2710 21) 37),Z3689⟩,⟨Z791,(R u100 Z1751 100),(R Z2910 u116 116),Z3879⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2044 100),(R Z3208 u110 110),Z3997⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1336 u92 92),Z2399,Z3506⟩,⟨Z505,(R Z1577 u15 15),Z2791,Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 (R u100 Z1859 100) 108),(R u121 Z2937 121),Z3921⟩,⟨(R u85 Z1106 85),(R u121 Z2109 121),Z3262,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,(R Z1391 u92 92),Z2537,Z3570⟩,⟨(R u79 Z550 79),(R u79 Z1598 79),Z2823,Z3780⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u121 Z2981 121),(R Z3941 u78 78)⟩,⟨(R u85 Z1157 85),(R u108 Z2252 108),Z3307,Z4040⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4157 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1504,Z2606,Z3620⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1657 u92 92),Z2866,Z3828⟩,⟨Z971,(R u37 Z1972 37),(R u57 Z3117 57),(R (R Z3958 u60 60) u78 78)⟩,⟨Z1215,(R u46 (R u37 Z2278 37) 46),Z3328,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1274 121),(R u46 Z2348 46),Z3443⟩,⟨Z471,Z1544,(R u101 (R u85 Z2736 85) 101),Z3707⟩,⟨Z796,Z1758,(R u57 Z2925 57),Z3883⟩,⟨(R u85 Z1065 85),(R u100 Z2050 100),Z3225,Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1340 u92 92),(R u79 Z2418 79),Z3522⟩,⟨Z515,Z1583,Z2796,Z3754⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1875 37),(R u121 Z2942 121),Z3925⟩,⟨(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),Z3293,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4140,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1449 21),Z2560,Z3578⟩,⟨Z558,Z1609,Z2838,Z3786⟩,⟨Z934,(R u37 Z1911 37),(R u121 Z3028 121),(R Z3945 u78 78)⟩,⟨(R u85 Z1168 85),(R u108 (R u100 Z2258 100) 108),Z3312,Z4044⟩⟩,⟨⟨⟨Z371,Z4161,Z371,Z371⟩,Z1511,(R Z2618 u59 59),Z3641⟩,⟨(R u46 Z684 46),(R u37 (R u1 Z1677 1) 37),(R Z2880 u64 64),Z3835⟩,⟨Z985,(R u101 Z1996 101),(R u121 Z3138 121),(R Z3982 u20 20)⟩,⟨Z1220,(R u37 Z2296 37),Z3339,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4073,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1227,(R u46 Z2335 46),Z3403⟩,⟨⟨Z429,(R Z4166 u60 60),Z429,Z429⟩,Z1516,(R Z2643 u116 116),Z3651⟩,⟨(R u79 Z757 79),(R u101 (R u65 Z1704 65) 101),Z2887,Z3866⟩,⟨(R Z1038 u116 116),Z2019,(R u46 Z3168 46),Z3987⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4098 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1296,(R u46 Z2355 46),Z3488⟩,⟨Z478,Z1557,Z2764,Z3716⟩,⟨(R u79 Z812 79),(R u100 Z1799 100),(R u121 Z2930 121),(R Z3896 u78 78)⟩,⟨Z1076,Z2061,(R (R Z3236 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1364 u28 28) u59 59),Z2435,Z3546⟩,⟨Z528,Z1588,Z2804,Z3761⟩,⟨(R Z906 u20 20),(R u101 Z1891 101),(R u121 Z2974 121),Z3932⟩,⟨(R u21 Z1140 21),Z2188,Z3299,(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,(R u85 Z1481 85),(R Z2589 u116 116),Z3610⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1630 u64 64),Z2850,Z3795⟩,⟨(R Z957 u20 20),Z1958,(R u121 Z3040 121),(R Z3951 u78 78)⟩,⟨Z1191,(R u108 Z2265 108),Z3318,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4077,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1242 57),(R u46 Z2341 46),Z3432⟩,⟨(R u65 Z446 65),Z1524,Z2648,Z3666⟩,⟨Z788,(R Z1734 u36 36),Z2905,Z3875⟩,⟨(R u21 Z1044 21),(R Z2034 u36 36),(R Z3205 u110 110),Z3992⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1314 u28 28) u58 58),Z2388,Z3500⟩,⟨Z495,Z1566,Z2776,Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1848 100),(R u121 Z2934 121),(R Z3915 u60 60)⟩,⟨(R u21 Z1083 21),(R u121 Z2096 121),Z3259,Z4014⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1388 u92 92),(R u57 Z2490 57),Z3566⟩,⟨(R u79 Z543 79),(R u79 Z1595 79),Z2813,Z3769⟩,⟨Z923,(R u101 Z1896 101),(R u121 Z2978 121),Z3936⟩,⟨(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3304,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4154,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1500,Z2594,Z3616⟩,⟨(R u108 Z595 108),(R Z1653 u92 92),Z2858,Z3823⟩,⟨Z968,(R u37 Z1969 37),Z3105,(R Z3955 u78 78)⟩,⟨(R Z1205 u20 20),(R u108 (R u100 Z2269 100) 108),Z3323,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1265 121),(R u46 Z2345 46),Z3437⟩,⟨Z462,Z1537,(R u37 (R u21 Z2716 21) 37),Z3690⟩,⟨Z793,(R u100 Z1752 100),(R Z2911 u116 116),Z3880⟩,⟨(R u85 Z1060 85),Z2045,(R Z3209 u110 110),Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1337 u92 92),(R Z2406 u15 15),Z3517⟩,⟨(R Z506 u78 78),(R Z1579 u15 15),Z2792,Z3747⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 (R u100 Z1862 100) 108),(R u121 Z2938 121),(R Z3922 u20 20)⟩,⟨(R u85 Z1107 85),Z2112,Z3263,(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,(R Z1392 u92 92),Z2541,Z3572⟩,⟨Z554,(R u79 Z1599 79),Z2824,Z3782⟩,⟨Z928,Z1905,(R u121 Z2982 121),(R Z3942 u78 78)⟩,⟨(R u85 Z1159 85),(R u108 (R u100 Z2254 100) 108),Z3308,Z4041⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4158,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1506,Z2613,Z3632⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1658 u92 92),Z2869,Z3829⟩,⟨Z972,(R u101 Z1986 101),(R u57 Z3118 57),(R Z3959 u78 78)⟩,⟨Z1217,(R u46 (R u37 Z2281 37) 46),Z3331,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1277 121),(R u46 Z2350 46),Z3449⟩,⟨Z472,(R Z1547 u78 78),(R u101 (R u85 Z2742 85) 101),Z3708⟩,⟨Z797,Z1765,(R u57 Z2926 57),Z3884⟩,⟨(R u85 Z1066 85),Z2051,Z3227,Z4005⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1341,(R u79 Z2424 79),Z3524⟩,⟨Z516,Z1584,Z2797,Z3756⟩,⟨Z883,(R u37 Z1879 37),(R u121 Z2943 121),Z3926⟩,⟨Z1129,(R u108 Z2147 108),Z3294,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4141,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1461 21),(R Z2562 u58 58),Z3579⟩,⟨Z562,Z1614,Z2839,Z3787⟩,⟨Z936,(R u46 (R u37 Z1913 37) 46),(R u121 Z3029 121),(R Z3946 u78 78)⟩,⟨(R u85 Z1170 85),(R u108 (R u100 Z2260 100) 108),Z3314,Z4045⟩⟩,⟨⟨⟨Z372,(R Z4162 u60 60),Z372,Z372⟩,Z1512,(R Z2619 u59 59),Z3644⟩,⟨(R u46 Z687 46),(R u37 (R u1 Z1678 1) 37),(R Z2881 u64 64),Z3837⟩,⟨Z988,(R u101 Z1997 101),(R u121 Z3143 121),Z3983⟩,⟨Z1221,(R Z2325 u110 110),Z3341,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4074,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1232,(R u46 Z2336 46),Z3410⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1517,(R Z2644 u116 116),Z3661⟩,⟨(R u79 Z775 79),Z1712,Z2888,Z3868⟩,⟨(R (R Z1039 u92 92) u116 116),Z2025,(R (R Z3180 u58 58) u64 64),Z3988⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1310 u28 28) u58 58),Z2382,Z3491⟩,⟨Z480,Z1558,Z2765,Z3718⟩,⟨(R u79 Z813 79),(R u100 Z1801 100),(R u121 Z2931 121),Z3907⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R Z3237 u59 59),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4130 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3551⟩,⟨Z532,(R u79 Z1589 79),Z2806,Z3762⟩,⟨Z920,(R u101 Z1892 101),(R u121 Z2975 121),Z3933⟩,⟨(R u21 Z1141 21),(R (R Z2191 u44 44) u59 59),Z3301,(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z181,(R Z4151 u60 60),Z181,Z181⟩,(R u85 Z1482 85),(R Z2590 u116 116),Z3613⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),Z2851,Z3810⟩,⟨(R Z959 u20 20),(R u37 Z1959 37),(R u121 Z3041 121),(R Z3952 u78 78)⟩,⟨Z1196,(R u108 (R u100 Z2266 100) 108),Z3319,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1245 57),(R u46 Z2342 46),Z3433⟩,⟨(R u65 Z447 65),Z1527,(R (R (R Z2671 u20 20) u36 36) u60 60),Z3668⟩,⟨Z789,(R Z1735 u36 36),(R Z2906 u116 116),Z3877⟩,⟨(R u21 Z1048 21),(R u100 Z2042 100),Z3206,Z3995⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1331,Z2390,Z3501⟩,⟨Z499,Z1571,Z2778,Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 (R u100 Z1853 100) 108),(R u121 Z2935 121),(R Z3918 u78 78)⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),Z3260,Z4015⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1389 u92 92),Z2511,Z3568⟩,⟨(R u79 Z544 79),(R u79 Z1596 79),Z2814,Z3775⟩,⟨Z924,(R u101 Z1898 101),(R u121 Z2979 121),(R Z3937 u60 60)⟩,⟨Z1154,(R u108 Z2201 108),Z3305,Z4034⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4155,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1501,Z2598,Z3618⟩,⟨(R Z612 u92 92),(R Z1654 u92 92),Z2859,Z3826⟩,⟨Z969,(R u37 Z1970 37),(R u57 Z3106 57),(R Z3956 u78 78)⟩,⟨Z1213,(R u108 Z2272 108),Z3325,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1268 121),(R u46 Z2346 46),Z3439⟩,⟨Z463,Z1539,(R u37 (R u21 Z2719 21) 37),Z3694⟩,⟨Z794,(R u100 Z1754 100),(R u57 Z2923 57),Z3881⟩,⟨(R u85 Z1061 85),(R u100 Z2048 100),(R Z3210 u110 110),Z3999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1338 u92 92),(R u79 Z2412 79),Z3519⟩,⟨(R Z507 u78 78),Z1580,Z2793,Z3749⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1867 100) u116 116),(R u121 Z2939 121),Z3923⟩,⟨(R u85 Z1108 85),Z2117,Z3291,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z146,(R Z4138 u60 60),Z146,Z146⟩,Z1393,Z2551,Z3574⟩,⟨(R u79 Z555 79),Z1606,Z2829,Z3783⟩,⟨Z929,(R u46 (R u37 Z1907 37) 46),(R u121 Z3026 121),(R (R Z3943 u20 20) u78 78)⟩,⟨(R u85 Z1166 85),(R u108 Z2255 108),Z3309,Z4042⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1507,(R Z2615 u59 59),Z3635⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),Z2875,Z3830⟩,⟨Z980,(R u101 Z1987 101),(R u121 Z3132 121),(R Z3960 u78 78)⟩,⟨Z1218,(R u46 (R u37 Z2284 37) 46),Z3333,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1288,(R u46 Z2352 46),Z3452⟩,⟨Z473,(R Z1550 u78 78),(R u101 (R u85 Z2745 85) 101),Z3712⟩,⟨(R u79 Z808 79),Z1782,(R u57 Z2927 57),Z3885⟩,⟨(R u85 Z1068 85),(R u100 Z2054 100),(R (R Z3232 u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1352,(R u79 Z2427 79),Z3525⟩,⟨Z520,(R u79 Z1585 79),Z2798,Z3758⟩,⟨Z900,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z3929⟩,⟨(R u21 Z1130 21),(R Z2168 u110 110),Z3295,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z175,Z4143,Z175,Z175⟩,(R u21 Z1467 21),(R Z2563 u58 58),Z3591⟩,⟨Z565,Z1620,Z2840,Z3789⟩,⟨Z953,(R u101 Z1934 101),(R u121 Z3036 121),(R Z3947 u78 78)⟩,⟨(R u85 Z1171 85),(R u108 Z2261 108),Z3315,(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z403,Z4163,Z403,Z403⟩,Z1513,Z2639,Z3645⟩,⟨(R u46 Z690 46),(R u101 (R u65 Z1692 65) 101),(R Z2883 u64 64),Z3841⟩,⟨Z1016,(R u101 Z1998 101),(R u121 Z3144 121),Z3984⟩,⟨Z1223,(R u46 Z2330 46),Z3351,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1235,(R u46 Z2339 46),Z3412⟩,⟨(R u65 Z437 65),Z1518,(R Z2645 u116 116),Z3663⟩,⟨(R u79 Z776 79),Z1729,Z2894,Z3873⟩,⟨(R (R Z1040 u92 92) u116 116),Z2031,Z3188,Z3989⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1311 u28 28) u58 58),Z2383,Z3495⟩,⟨Z484,Z1560,Z2766,Z3719⟩,⟨(R Z829 u78 78),Z1817,(R u121 Z2932 121),Z3909⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3246,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1366 u28 28) u59 59),(R Z2485 u110 110),Z3563⟩,⟨(R u79 Z539 79),(R u79 Z1591 79),Z2811,Z3763⟩,⟨Z921,(R u101 Z1894 101),(R u121 Z2976 121),Z3934⟩,⟨(R u21 Z1142 21),(R (R Z2193 u44 44) u59 59),Z3302,(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4152,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1488 85),(R Z2591 u116 116),Z3614⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),Z2855,Z3816⟩,⟨(R Z960 u20 20),(R u37 Z1960 37),(R u108 Z3090 108),(R Z3953 u78 78)⟩,⟨Z1197,(R u108 (R u100 Z2267 100) 108),Z3321,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4081,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1248 57),(R u46 Z2343 46),Z3434⟩,⟨Z459,Z1530,Z2700,Z3670⟩,⟨Z790,(R u100 Z1750 100),(R Z2907 u116 116),Z3878⟩,⟨(R u21 Z1052 21),(R u100 Z2043 100),(R Z3207 u110 110),Z3996⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1335 u92 92),Z2394,Z3505⟩,⟨Z501,(R Z1574 u15 15),Z2790,Z3743⟩,⟨(R u21 (R u1 Z847 1) 21),(R u108 (R u100 Z1855 100) 108),(R u121 Z2936 121),Z3920⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),Z3261,Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1390 u92 92),(R u121 Z2516 121),Z3569⟩,⟨Z546,Z1597,Z2815,Z3776⟩,⟨Z925,(R u101 Z1901 101),(R u121 Z2980 121),Z3939⟩,⟨(R u85 Z1156 85),(R u108 (R u100 Z2251 100) 108),Z3306,Z4039⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4156 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1503,Z2604,Z3619⟩,⟨Z618,(R Z1655 u92 92),Z2865,Z3827⟩,⟨Z970,(R u37 Z1971 37),(R u57 Z3112 57),(R Z3957 u78 78)⟩,⟨Z1214,Z2276,Z3327,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1271 121),(R u46 Z2347 46),Z3441⟩,⟨Z470,Z1541,(R u37 (R u21 Z2720 21) 37),Z3696⟩,⟨Z795,Z1755,(R u57 Z2924 57),Z3882⟩,⟨(R u85 Z1064 85),(R u100 Z2049 100),Z3211,Z4000⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4121 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1339,(R u79 Z2417 79),Z3521⟩,⟨Z512,(R u79 Z1582 79),Z2794,Z3752⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1873 37),(R u121 Z2941 121),Z3924⟩,⟨(R u85 Z1109 85),(R u46 Z2135 46),Z3292,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z152,Z4139,Z152,Z152⟩,Z1447,Z2557,Z3575⟩,⟨(R u79 Z557 79),Z1608,Z2837,Z3784⟩,⟨Z930,(R u46 (R u37 Z1910 37) 46),(R u121 Z3027 121),(R Z3944 u78 78)⟩,⟨(R u85 Z1167 85),(R u108 (R u100 Z2257 100) 108),Z3310,Z4043⟩⟩,⟨⟨⟨Z353,Z4160,Z353,Z353⟩,Z1510,(R Z2616 u59 59),Z3637⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1672 1) 37),Z2878,Z3833⟩,⟨Z982,(R u101 Z1995 101),(R u121 Z3137 121),(R Z3981 u20 20)⟩,⟨Z1219,(R u46 (R u37 Z2285 37) 46),Z3337,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4096,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1293,(R u46 Z2353 46),Z3454⟩,⟨Z474,Z1553,(R u101 (R u85 Z2746 85) 101),Z3713⟩,⟨(R u79 Z809 79),Z1785,(R u57 Z2928 57),Z3886⟩,⟨(R u85 Z1073 85),(R u100 Z2055 100),(R (R Z3233 u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1358,(R u79 Z2428 79),Z3540⟩,⟨Z521,Z1586,Z2802,Z3759⟩,⟨Z901,(R u101 Z1889 101),(R u121 Z2945 121),Z3930⟩,⟨(R u21 Z1131 21),Z2170,Z3296,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4145 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1470,(R Z2565 u58 58),Z3602⟩,⟨(R Z587 u44 44),(R (R Z1628 u28 28) u64 64),Z2841,Z3791⟩,⟨Z954,(R u101 Z1937 101),(R u121 Z3037 121),(R Z3948 u78 78)⟩,⟨Z1182,(R u108 (R u100 Z2263 100) 108),Z3316,Z4048⟩⟩,⟨⟨⟨Z404,Z4164,Z404,Z404⟩,Z1514,(R Z2641 u116 116),Z3647⟩,⟨Z692,(R u101 (R u65 Z1698 65) 101),(R Z2884 u64 64),Z3854⟩,⟨(R Z1036 u92 92),(R u101 Z2000 101),(R u121 Z3150 121),Z3985⟩,⟨Z1225,(R u46 Z2332 46),Z3352,Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
