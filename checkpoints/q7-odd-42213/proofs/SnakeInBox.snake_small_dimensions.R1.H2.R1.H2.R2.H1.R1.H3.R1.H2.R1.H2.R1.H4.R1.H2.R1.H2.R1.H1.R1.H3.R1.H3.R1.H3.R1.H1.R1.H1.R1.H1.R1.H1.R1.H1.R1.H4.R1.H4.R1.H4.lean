import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2722620 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318121808009) (lf 120960574849172) (lf 3547567)) (node (lf 113261375774854) (lf 3691421747) (lf 69825364451415) (lf 3539327)) (node (lf 3691175943) (lf 8523341883) (lf 69826438291503) (lf 1335363)) (node (lf 1318945) (lf 663621) (lf 3187075) (lf 126456722931776))) (node (node (lf 4630683653) (lf 1925295) (lf 123709622493337) (lf 3408215)) (node (lf 84672462880915) (lf 1396149973036711974) (lf 12986944728738600452128) (lf 15771762704)) (node (lf 1261021641035644936) (lf 11806208975238779502624) (lf 140753327751344) (lf 16644333688)) (node (lf 53330676293661) (lf 14832771277) (lf 3277077) (lf 1925187))) (node (node (lf 4764917767) (lf 15906218125) (lf 53332555816989) (lf 3178861)) (node (lf 46732801187861) (lf 4094124061) (lf 7315693605) (lf 126454038577176)) (node (lf 6107144219) (lf 565315) (lf 3080313) (lf 17047027838)) (node (lf 303139) (lf 14966989007) (lf 3309861) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 1450033) (lf 123709890863261) (lf 3449251)) (node (lf 99516339626117) (lf 103915996946589) (lf 893035) (lf 125354795368476)) (node (lf 121508719730829) (lf 1026937276495052932) (lf 1720444884832075838) (lf 13087719478)) (node (lf 125906229436549) (lf 1008921229322190992) (lf 3506485) (lf 15435915366)))) (node (node (node (lf 1204357) (lf 92919873962120) (lf 1540282755446358038) (lf 3490121)) (node (lf 82209907356971112272592904) (lf 3691405331) (lf 6376054863) (lf 10939924496)) (node (lf 100615582834835) (lf 8523341871) (lf 16040911023) (lf 14362001443)) (node (lf 6509830173) (lf 1695949) (lf 3293443) (lf 139650862661696))) (node (node (lf 11074084997) (lf 3288703013) (lf 1008925627905638552) (lf 3539287)) (node (lf 46730922074131) (lf 11437260579116744491030) (lf 123709890961617) (lf 10200834072)) (node (lf 119307280507017) (lf 106115691421857) (lf 1666398938913718322) (lf 12215189558)) (node (lf 53330676293649) (lf 13758931085) (lf 3473689) (lf 17046683715))) (node (node (lf 11208302727) (lf 7449485359) (lf 53332555767837) (lf 3211631)) (node (lf 83418980840616371454885892) (lf 4362575917) (lf 15369535652) (lf 139648178307096)) (node (lf 102265051635858) (lf 1614019) (lf 1007707) (lf 13087703092)) (node (lf 1351843) (lf 16040845519) (lf 3195179) (lf 139652339056726))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 995415378645057692) (lf 3219847)) (node (lf 6641530511650192507012) (lf 1564735) (lf 1941739) (lf 136349911810076)) (node (lf 8117414155484147122316) (lf 5839052807) (lf 14093884496544365527102) (lf 125356540198966)) (node (lf 56628540203047) (lf 6107619411) (lf 3424567) (lf 16643981419)))) (node (node (node (lf 1335431) (lf 483375) (lf 999917878962077846) (lf 3293515)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 140202833862875) (lf 105562780467216)) (node (lf 118209782161559) (lf 140200686117047) (lf 16040960177) (lf 15301640227)) (node (lf 4362346513) (lf 1794243) (lf 3449251) (lf 14362894422))) (node (node (lf 11074183301) (lf 7315234853) (lf 6376104027) (lf 3375457)) (node (lf 15944596496389) (lf 94905178124558541550665754) (lf 9445746397716005191888) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 141300197728417) (lf 2039991) (lf 14228455508)) (node (lf 106113677893777) (lf 5436465223) (lf 3277083) (lf 125358553464916))) (node (node (lf 13356032135) (lf 7449468943) (lf 6241820701) (lf 3482023)) (node (lf 99516339626131) (lf 4094009373) (lf 61029808136231) (lf 98966515908636)) (node (lf 1286173) (lf 6778691653) (lf 7315628093) (lf 125356405981236)) (node (lf 10773348923200854310916) (lf 6510223439) (lf 3326251) (lf 15772418144))) (node (node (lf 86321394720901) (lf 106114751766697) (lf 69825498701915) (lf 3441021)) (node (lf 3691192343) (lf 35738356211759) (lf 7315693613) (lf 12080021539)) (node (lf 6375612439) (lf 963883583311200390) (lf 17249067233) (lf 136351656640566)) (node (lf 96218610196615) (lf 1531274456545771588) (lf 3178813) (lf 139654620758136)))) (node (node (node (lf 873787397950718084) (lf 1532077) (lf 136904298930391) (lf 3424597)) (node (lf 82814444134824463330082835) (lf 12617949332) (lf 1843297) (lf 117657408552976)) (node (lf 13745439023113) (lf 35738356260897) (lf 140753462198448) (lf 1925155)) (node (lf 35736342732825) (lf 5436448781) (lf 3383707) (lf 15302418532))) (node (node (lf 2617319431) (lf 12685025453) (lf 14967070875) (lf 3514795)) (node (lf 46730922074117) (lf 1548349) (lf 9445746397715736690848) (lf 116558433779736)) (node (lf 972865490711117960) (lf 9445602264933595480224) (lf 1892567) (lf 15436415078)) (node (lf 123705863905425) (lf 7449731143) (lf 3490079) (lf 136353669906516))) (node (node (lf 1677795333) (lf 12819226767) (lf 123709890977949) (lf 3252619)) (node (lf 117108525703317) (lf 103916399665309) (lf 843877) (lf 13087506460)) (node (lf 85837127663781805736230924) (lf 125908377247941) (lf 1711434935858593852) (lf 136351522422836)) (node (lf 99517145063557) (lf 15101206733) (lf 3326257) (lf 15301697636))) (node (node (lf 918828891648401540) (lf 106114751733905) (lf 6510338135) (lf 3383707)) (node (lf 47832447000599) (lf 69823350956079) (lf 15906676909) (lf 12885426211)) (node (lf 10551960982613844508694) (lf 4765294601) (lf 17249018049) (lf 116561118134336)) (node (lf 127004935774343) (lf 119311307415701) (lf 3440961) (lf 127004935774343))))) (node (node (node (node (lf 155655) (lf 792726454291169416) (lf 990910679573102740) (lf 3342661)) (node (lf 1187857) (lf 3959857203) (lf 6376087639) (lf 83572547584016)) (node (lf 5838659591) (lf 4228309039) (lf 13503516619794991923246) (lf 1597603)) (node (lf 2214830105) (lf 663561) (lf 3227907) (lf 12885778496))) (node (node (lf 4630814725) (lf 1532067) (lf 136903762026649) (lf 3424599)) (node (lf 1220629) (lf 1396149973036711958) (lf 1585320401457250336) (lf 136349106503696)) (node (lf 1261025489527685128) (lf 1441187619047604256) (lf 1007699) (lf 17046683683)) (node (lf 35736342700049) (lf 15906513101) (lf 3375385) (lf 1597547))) (node (node (lf 4765048839) (lf 1433647) (lf 6241869909) (lf 3244397)) (node (lf 46732801122309) (lf 35738221977645) (lf 15839568068) (lf 10201423896)) (node (lf 10404369013426366930962) (lf 581699) (lf 17249018073) (lf 100067638165556)) (node (lf 319523) (lf 16040730831) (lf 3211559) (lf 14362173526))) (node (node (lf 84122371432581) (lf 35737416622097) (lf 121510330736797) (lf 3506553)) (node (lf 117108525670533) (lf 864795044787683500) (lf 909419) (lf 126454307012636)) (node (lf 6936696433977169445004) (lf 1630279) (lf 1720444884831944766) (lf 116560447045686)) (node (lf 6641602578041397330052) (lf 5839167571) (lf 3522869) (lf 15772467302)))) (node (node (node (lf 1335429) (lf 96768366002312) (lf 1540278906820018198) (lf 3162443)) (node (lf 6493974569610265067656) (lf 1482805) (lf 8523604055) (lf 11275468816)) (node (lf 118207768879251) (lf 106115691405495) (lf 17114718415) (lf 14362632278)) (node (lf 2214797329) (lf 1679555) (lf 3326211) (lf 14227767363))) (node (node (lf 13221568645) (lf 4094042157) (lf 1117012018962530456) (lf 3391835)) (node (lf 29139004465171) (lf 12282290327) (lf 141302345474257) (lf 10939990040)) (node (lf 88520954912905) (lf 141300197744829) (lf 2089209) (lf 12886278208)) (node (lf 88521223381137) (lf 15906611405) (lf 3490073) (lf 17047249022))) (node (node (lf 13355786375) (lf 4228243495) (lf 6510321741) (lf 3244399)) (node (lf 86321931657363) (lf 4362575901) (lf 1892455) (lf 10469269532)) (node (lf 119857237680274) (lf 1630403) (lf 1007675) (lf 116560312827956)) (node (lf 1368227) (lf 16040714383) (lf 3244331) (lf 125359358771296))) (node (node (lf 684626317392527492) (lf 11879702697) (lf 1008927826794610844) (lf 3375485)) (node (lf 1237015) (lf 35738356244535) (lf 1958123) (lf 139648446742556)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 1153061708313116862) (lf 126456051843126)) (node (lf 56628540137479) (lf 5839151123) (lf 3506487) (lf 16644923512)))) (node (node (node (lf 1597575) (lf 10994736881380318609442) (lf 123709622509781) (lf 3342667)) (node (lf 1543675923) (lf 1387141674136010772) (lf 123710025162959) (lf 9664225296)) (node (lf 963870385950048390) (lf 140200686117039) (lf 17248919761) (lf 15302156388)) (node (lf 6509830161) (lf 1053962173398220994) (lf 3457285) (lf 15033172035))) (node (node (lf 13221666949) (lf 7315365933) (lf 104576584825608357357961242) (lf 3408225)) (node (lf 29139004497941) (lf 12819341499) (lf 8302034753247350751392) (lf 105563317338136)) (node (lf 972865490711134356) (lf 869299194305052832) (lf 2089191) (lf 14362673238)) (node (lf 123705863938193) (lf 6376005711) (lf 3440925) (lf 126458065109076))) (node (node (lf 1122313) (lf 11879702695) (lf 6241755165) (lf 3359091)) (node (lf 117110136283283) (lf 95507501207548606221221916) (lf 13208364209366475784230) (lf 100066027552796)) (node (lf 51129237069845) (lf 5704818693) (lf 208915397443676) (lf 126455917625396)) (node (lf 99517413531813) (lf 6510223437) (lf 3178801) (lf 136354475212896))) (node (node (lf 95117487743109) (lf 11879686313) (lf 6510338139) (lf 3506557)) (node (lf 5838675991) (lf 4362592311) (lf 7315497005) (lf 12080930868)) (node (lf 4228079639) (lf 1035941177349128326) (lf 17249067201) (lf 139650191573046)) (node (lf 127005338443943) (lf 1531274456545771540) (lf 3350935) (lf 127005338443943)))) (node (node (node (lf 1409359877) (lf 1925293) (lf 123709622509721) (lf 3490133)) (node (lf 10134659219) (lf 12148048020) (lf 1585320401457348688) (lf 123154966773776)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 130857723101360) (lf 1335403)) (node (lf 53328528777241) (lf 7315497029) (lf 3522833) (lf 15435874371))) (node (node (lf 4764803079) (lf 12684992677) (lf 122060556427418) (lf 3539297)) (node (lf 46732801155093) (lf 35738222026805) (lf 9445746396616225063072) (lf 117657945423896)) (node (lf 1269787) (lf 1153027620231053472) (lf 1892535) (lf 1376363)) (node (lf 123708011454617) (lf 7449862223) (lf 3522847) (lf 139652204838996))) (node (node (lf 1677860873) (lf 16040583343) (lf 121510733455517) (lf 3375481)) (node (lf 99516071190661) (lf 106115557138605) (lf 991335) (lf 116558702215196)) (node (lf 121506840682651) (lf 125908377182341) (lf 208914457788476) (lf 139650057355316)) (node (lf 125906229469349) (lf 123709085556881) (lf 3375413) (lf 15772450916))) (node (node (lf 3154255887) (lf 12953460905) (lf 69825498701903) (lf 3408255)) (node (lf 3691175955) (lf 8523358271) (lf 1067481769849749676) (lf 12886237248)) (node (lf 10551960982613844508686) (lf 663623) (lf 141303956119745) (lf 117660629778496)) (node (lf 8486322024707295297670) (lf 120960776315076) (lf 3473729) (lf 8486322024707295297670))))) (node (node (node (node (lf 9518817198302440767492) (lf 96768366002340) (lf 1761367) (lf 3424585)) (node (lf 44533509398543) (lf 3557187603) (lf 8523604059) (lf 85771570872336)) (node (lf 5838921751) (lf 69823216672815) (lf 17114718439) (lf 14227767331)) (node (lf 2214830097) (lf 1477224662940811272) (lf 3252619) (lf 15772155968))) (node (node (lf 78582687194285503361908741) (lf 1925307) (lf 136904298930329) (lf 3473751)) (node (lf 15944596496403) (lf 1396146124410372118) (lf 1585320401323032608) (lf 139647641436176)) (node (lf 1261025489527668744) (lf 1441187618913386528) (lf 1007667) (lf 17046986878)) (node (lf 53328528744465) (lf 14832738501) (lf 3408153) (lf 16643981379))) (node (node (lf 9597689991) (lf 3288719399) (lf 6241869853) (lf 3309933)) (node (lf 83417800140907063963435012) (lf 35738221977629) (lf 15839568036) (lf 15771828248)) (node (lf 120407060603027) (lf 680003) (lf 17181909208) (lf 105565196386356)) (node (lf 417827) (lf 14027448463) (lf 3309863) (lf 15772336214))) (node (node (lf 92918464454789) (lf 35737416605713) (lf 1008927827197329564) (lf 3539321)) (node (lf 117110136348821) (lf 864795044787617948) (lf 876643) (lf 10469859356)) (node (lf 8117288054694580748428) (lf 5839118407) (lf 14093884496544365527102) (lf 117659958689846)) (node (lf 8412526040113556504708) (lf 6107603027) (lf 3359031) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 96768365985928) (lf 1540282755446259734) (lf 3195211)) (node (lf 7674638256168252850316) (lf 1387141674136125476) (lf 8523604047) (lf 98965710602256)) (node (lf 100615582834823) (lf 140200686117051) (lf 17114718383) (lf 15033172003)) (node (lf 4362346521) (lf 1794253) (lf 3350935) (lf 14228676692))) (node (node (lf 11074117765) (lf 7315267629) (lf 1117015867454570648) (lf 3178845)) (node (lf 46731190509587) (lf 104465886920854) (lf 123709890896033) (lf 11275534360)) (node (lf 119307817394325) (lf 106115557105825) (lf 2040039) (lf 1376323)) (node (lf 106113677893785) (lf 15906480269) (lf 3522841) (lf 117661971955796))) (node (node (lf 11208351879) (lf 7449468967) (lf 6510321693) (lf 3285391)) (node (lf 99516071190675) (lf 4094074925) (lf 7449927719) (lf 10940022812)) (node (lf 119859250954395) (lf 1613893) (lf 8523833435) (lf 117659824472116)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3260715) (lf 126458870415456))) (node (node (lf 756683911430455428) (lf 106114751783057) (lf 1826911) (lf 3391869)) (node (lf 30238247673875) (lf 4362592315) (lf 1941613) (lf 1376291)) (node (lf 2214813719) (lf 56630687883271) (lf 17249067257) (lf 12214689846)) (node (lf 10847144907794593103878) (lf 1744981) (lf 3522871) (lf 17046683755)))) (node (node (node (lf 1335443) (lf 1433773) (lf 136903762043093) (lf 3375445)) (node (lf 1812111379) (lf 103366241058964) (lf 140202833862871) (lf 13087408144)) (node (lf 1253401) (lf 1144019321196298414) (lf 17248919729) (lf 15435874339)) (node (lf 6510092321) (lf 6241787981) (lf 3514795) (lf 15033983072))) (node (node (lf 13221798021) (lf 7315234829) (lf 14967087323) (lf 3440993)) (node (lf 46731190542357) (lf 12685107355) (lf 9445746397716005191840) (lf 10201096216)) (node (lf 972861642219094152) (lf 1153027620231151792) (lf 2089175) (lf 15033761888)) (node (lf 123708011454621) (lf 7449747535) (lf 3522845) (lf 14227955796))) (node (node (lf 13745036271623) (lf 12819243183) (lf 105180088500219139439820828) (lf 3391859)) (node (lf 86321931657349) (lf 106115557187765) (lf 130857387475110) (lf 105563585773596)) (node (lf 51131384602653) (lf 55531042086981) (lf 208915397443644) (lf 12080472116)) (node (lf 95119098552453) (lf 6510223377) (lf 3211569) (lf 139653010145376))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 53332690001999) (lf 3539325)) (node (lf 30238247673863) (lf 69823350956087) (lf 13429720636300764741676) (lf 12214255651)) (node (lf 6375563287) (lf 1035945575395639430) (lf 141304358772929) (lf 12885450816)) (node (lf 100616656707719) (lf 1531270608053633044) (lf 3375425) (lf 100616656707719)))) (node (node (node (lf 2483101701) (lf 1433763) (lf 136903762043033) (lf 3539285)) (node (lf 10403094675) (lf 103366241058964) (lf 12986944728738600452128) (lf 125353990062096)) (node (lf 10330320810210796666888) (lf 1441187619047702576) (lf 1153052362329948336) (lf 1925283)) (node (lf 35736342732817) (lf 7315628109) (lf 3391763) (lf 15436636262))) (node (node (lf 1543626759) (lf 12684992653) (lf 1810525) (lf 3309923)) (node (lf 29139004465157) (lf 4362575931) (lf 106993846205060452603936802) (lf 123155503644696)) (node (lf 1946378259) (lf 1153027620096835744) (lf 1761463) (lf 1925288)) (node (lf 123708011454609) (lf 7449731087) (lf 3178789) (lf 123159664394326))) (node (node (lf 84122371432583) (lf 16040452239) (lf 123709890928845) (lf 3408249)) (node (lf 117108257235077) (lf 106115557138589) (lf 991333) (lf 117658213859356)) (node (lf 121508719730843) (lf 954875284410613892) (lf 2089087) (lf 105565330604086)) (node (lf 125905424130181) (lf 14027432081) (lf 3391797) (lf 136354743648356))) (node (node (lf 5301739535) (lf 11879653521) (lf 6510338127) (lf 3441023)) (node (lf 5838659603) (lf 4228341815) (lf 1957999) (lf 548899)) (node (lf 10551960982613844475918) (lf 5436399625) (lf 17248821441) (lf 123158187999296)) (node (lf 97318121824421) (lf 120960776315028) (lf 3506497) (lf 97318121824421))))) (node (node (node (node (lf 1106053) (lf 792726454291169416) (lf 1540282755446358086) (lf 3457353)) (node (lf 44533509398537) (lf 3959873587) (lf 69825364418639) (lf 9663963152)) (node (lf 47832446984199) (lf 8523341879) (lf 16040911055) (lf 14228414548)) (node (lf 4362346525) (lf 12175328519692063703106) (lf 3260675) (lf 136352327729216))) (node (node (lf 10000343173) (lf 1053944579064430754) (lf 1117015867454570708) (lf 3490135)) (node (lf 29138736029715) (lf 1396149973036613654) (lf 123710025179297) (lf 85772107743256)) (node (lf 119307817394327) (lf 106115691421873) (lf 679987) (lf 12080971828)) (node (lf 53330676293657) (lf 15906480325) (lf 3424537) (lf 16644595832))) (node (node (lf 10134560903) (lf 4228259887) (lf 6510321749) (lf 3342701)) (node (lf 83418980732527781374738436) (lf 4362575925) (lf 129757741613220) (lf 136349643374616)) (node (lf 120409073885339) (lf 811075) (lf 1040507) (lf 12080144436)) (node (lf 811043) (lf 13893165199) (lf 3162411) (lf 136353804124246))) (node (node (lf 92919001325701) (lf 1369121227842879504) (lf 1008927827197264028) (lf 3187075)) (node (lf 117110136283269) (lf 851282596235411612) (lf 1007723) (lf 15771861020)) (node (lf 8117414157133615939732) (lf 6912925767) (lf 1720444884026638398) (lf 123157516910646)) (node (lf 1368103) (lf 5704933395) (lf 3408183) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 483373) (lf 12617996332616565440534) (lf 3244363)) (node (lf 7674638256168252850312) (lf 1387141674136125460) (lf 123710025195735) (lf 100065222246416)) (node (lf 118207768879239) (lf 106115691372719) (lf 9372022478413690945710) (lf 15033720928)) (node (lf 6509830169) (lf 1695939) (lf 3416479) (lf 14362001475))) (node (node (lf 13221601413) (lf 4094009381) (lf 1794139) (lf 3318163)) (node (lf 46732801122323) (lf 4228358203) (lf 141302345474209) (lf 98966247473176)) (node (lf 720660063086346376) (lf 141300197728433) (lf 2040023) (lf 1597608)) (node (lf 123705863938201) (lf 1695823) (lf 3244315) (lf 123159530176596))) (node (node (lf 11208417415) (lf 7449600047) (lf 6241820749) (lf 3342703)) (node (lf 117108257235091) (lf 4094074909) (lf 61029808365607) (lf 11275567132)) (node (lf 119859250946194) (lf 5704884293) (lf 8523833403) (lf 123157382692916)) (node (lf 55528894275589) (lf 1712209) (lf 3309867) (lf 15033262176))) (node (node (lf 24740152582149) (lf 12953460911) (lf 53332690034775) (lf 3416479)) (node (lf 47830433718291) (lf 69823350956091) (lf 7315693645) (lf 1376419)) (node (lf 4228128795) (lf 118211393151111) (lf 141304358969569) (lf 15772074038)) (node (lf 100617059377319) (lf 51132995510293) (lf 3391803) (lf 17047576702)))) (node (node (node (lf 1597587) (lf 1417379) (lf 119311441764505) (lf 3391829)) (node (lf 3422740499) (lf 12617949348) (lf 140202833862863) (lf 116557896908816)) (node (lf 18143619768341) (lf 1581121) (lf 140753462198480) (lf 15436374118)) (node (lf 18143888220177) (lf 7315529805) (lf 3547567) (lf 15301640259))) (node (node (lf 1105927) (lf 11879686309) (lf 14832853147) (lf 3490145)) (node (lf 29138736029701) (lf 12819325083) (lf 9445746397716005126304) (lf 13087473688)) (node (lf 972865490711134344) (lf 1153027620231151776) (lf 2089143) (lf 15302197348)) (node (lf 106113677861009) (lf 6375989319) (lf 3359007) (lf 15772319828))) (node (node (lf 1677795335) (lf 12819226791) (lf 123709890978005) (lf 3539315)) (node (lf 99516339658901) (lf 106115557187741) (lf 8121016421) (lf 10469531676)) (node (lf 85837127663781805736280084) (lf 97926681115943859833552900) (lf 208915397312572) (lf 15772057652)) (node (lf 125905692598437) (lf 15101206735) (lf 3244337) (lf 126459138850916))) (node (node (lf 112710479126669) (lf 12953460909) (lf 69825498701911) (lf 3359103)) (node (lf 47830433718279) (lf 4362592303) (lf 15906676941) (lf 12215148598)) (node (lf 4228046863) (lf 581701) (lf 17249018081) (lf 13087801408)) (node (lf 127005875314855) (lf 1531274456545656852) (lf 3408193) (lf 127005875314855)))) (node (node (node (lf 2483200005) (lf 1532079) (lf 136904298930389) (lf 3359063)) (node (lf 10403111059) (lf 1499191) (lf 1585320401457348640) (lf 126453501706256)) (node (lf 1261025489527685140) (lf 1441187619047702560) (lf 140753461969072) (lf 16643981347)) (node (lf 53328528777233) (lf 14027432133) (lf 3178773) (lf 876611))) (node (node (lf 2617434119) (lf 15906349229) (lf 6510321755) (lf 3457383)) (node (lf 46731190509573) (lf 4094124085) (lf 1876069) (lf 125354526933016)) (node (lf 3959660571) (lf 1597507) (lf 2039929) (lf 16644374648)) (node (lf 1335331) (lf 14027448519) (lf 3227941) (lf 125358687682646))) (node (node (lf 92918464454791) (lf 8781505959783715618958) (lf 123709890928797) (lf 3424633)) (node (lf 117110136316053) (lf 106115557073053) (lf 1925227) (lf 123155772080156)) (node (lf 121508719763613) (lf 1026932878448541828) (lf 1720444884832075870) (lf 12214362166)) (node (lf 125906229502117) (lf 15101206673) (lf 3424565) (lf 139653278580836))) (node (node (lf 95667176464518) (lf 12953460881) (lf 8523620447) (lf 3506559)) (node (lf 47832446984211) (lf 69823216705591) (lf 69826438291535) (lf 1597475)) (node (lf 10551960982613441822734) (lf 581641) (lf 3162371) (lf 125357211287616)) (node (lf 92919941079177) (lf 118761551593620) (lf 3522881) (lf 92919941079177))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x61c3f9c2f3063d 0x1fde1b384068feb 0x1fe61b58475080d 0x1fee2d386610c69) (w 0x1ff607081d90529 0xc1c3ffc5470ac5 0x200e1f184089003 0x20162a9852307e1)) (q (w 0xc361868313044d 0x1032403c5230ac5 0x20262d185990c3e 0x203623c880b8246) (w 0x1032407c3a900f1 0x2ec147481188f2 0xb7414c48138502 0x205e33c861e902b))) (q (q (w 0x168c40cc6790bc9 0x206e140811f0546 0x11fc400481d8176 0x2086337866c903f) (w 0x127c2a988238c66 0x209e277844b104b 0x15fc2c085bd03a1 0x3e408f45bd800a)) (q (w 0x20ae40b85a29053 0x20b62b185250545 0x16442ca867d0bd6 0x1022417c6230c4e) (w 0xa0415148318a4e 0xfca41ac1051067 0x19e433b483787c6 0x158c41dc66b1073)))) (q (q (q (w 0x20f62a3848b0aae 0x102241fc1050815 0xf8c082848b105e 0xb14059828e9083) (w 0x3cc40848438a4e 0x19dc33c865a9023 0xff2423c541108b 0x19e430a484981be)) (q (w 0x19842d9484b8c3e 0x194c29445b38bbe 0x19bc2fb46538b32 0x213e334860c909b) (w 0x19dc428c6790c61 0xfd242ac4a310a7 0xf8c20388579096 0x216e2ba84b490b3))) (q (q (w 0x177a2b7c56f0a89 0x20642ed485d8cc2 0x185a430c2a110bf 0x219631988638cde) (w 0x1502433c6310939 0x18d4434c5910cbe 0x2146428861e90d7 0x2144203486d893a)) (q (w 0x21c631c863690df 0x21342ee48738bfa 0x21de2a3855e90eb 0x1862430c8610521) (w 0x19dc2b248798cc2 0x148c2af45658b32 0x21f642a856290f7 0x163c43fc65d0a81))))) (q (q (q (q (w 0xfd4441c6171103 0x1582443c3e3110b 0x1f6c11348898a8e 0x222e0e481d303b6) (w 0x151c446c2f50ac5 0x224633c85f4911f 0xc8c449c8690bf1 0x225e2fa8322912b)) (q (w 0x1b6a44cc8190be9 0x89a44dc6d101be 0x22042ee489d84e2 0x227e14082911103) (w 0xa42450c27b0679 0x14bc3e448a38502 0x37c3dc48a58a56 0x18bc30848a78eb2))) (q (q (w 0x22a610983870b9e 0x1742455c27b0669 0x21822e8c2130b1a 0x201c20348618502) (w 0x22be0fa82ac915b 0x128625088531001 0x226c06b80d90e95 0x8de11b82269137)) (q (w 0x62458c66f0bb9 0x17823d3c7210f4e 0x22d630d88b38c72 0xab245bc4770945) (w 0x224433b48b983de 0x22ee31c861a9123 0x22f63de81bb0ef5 0x197a45fc27b0419)))) (q (q (q (w 0x158a460c5f90cc2 0x149c1fa48c38a9a 0x173e2e78212918b 0x832463c1450875) (w 0xcea464c27103a6 0x201c20448cb84f6 0xa8c2c785e6919b 0x233e45182810bba)) (q (w 0x23460d680d70271 0x1dcc08681090031 0x226418f48d38f56 0x16642f282a491ab) (w 0x217642e86708bcb 0x155a46bc6610ce1 0x11342ab48d990ba 0x237617a82a091b7))) (q (q (w 0xa8246fc5f5063d 0x19b246ac2f511aa 0x238618f884d909a 0x1922471c0d50271) (w 0x213e2818387109e 0x165433e86271159 0xa842f485eb0b22 0x188a456c2f508ee)) (q (w 0x239e33e88e58cc2 0x1494293888d080e 0x1812456c477115a 0x19842f446058cc2) (w 0x158c15085e98cfa 0x166433b881e91d3 0x163c33685568cef 0x23b6411855691d7)))))) (q (q (q (q (q (w 0xa0414648ef894a 0x23ce23b840691e3 0xa8247ac2f50645 0x214c2b148f78502) (w 0x65423f887c91f3 0x16342c5487d85f6 0x1636438849a8b17 0x23ee40f847f0cfe)) (q (w 0x17ac313c6390c4d 0x155c18c87fe91fb 0x18c4335867d093e 0x187c31185990b22) (w 0x111c2a383e3080e 0x188e2a385528633 0xfca47fc2f511ed 0x155a480c4490182))) (q (q (w 0xc1c47449038a8e 0x1292482c54708fe 0xc2c19b48239046 0x21ce439831e920f) (w 0x127a437c86f093d 0xd2c1b8490990ca 0x242e15c833886e3 0x155a486c3e3080d)) (q (w 0x21d418f490f91c2 0x127a488c28f10eb 0x214424f491391da 0x245e47e840c922b) (w 0xa92426c84d0aa9 0xa04206891991fa 0x3cc406491b81f2 0x182631c8608901b)))) (q (q (q (w 0x14622d6c5970b59 0x2d4368491d89da 0x21e643c8670923f 0x13b41a6855307ee) (w 0xfca490c4c50992 0x19c430d85570a46 0x177c2f085910b2a 0x16142c180048b2b)) (q (w 0x164430c83f28b07 0x155c14786710a4e 0x212c47945858b2a 0xfca2c8c3e307e6) (w 0x23ea2efc2910a4e 0xe8c27d4619879e 0x161230dc5190a3e 0x146a491c0bb058e))) (q (q (w 0xe6c2a9492589da 0x17b62cb85ec8737 0x228a493c1f3044d 0x165c2f149298176) (w 0x16562ca828e8b2f 0xb1c05d85e38a4a 0x172c10949239246 0x24ae43c83f28b97)) (q (w 0x24b61f985230aa5 0x89a307c60f070d 0xb64113492f85aa 0xf5435242e185c2) (w 0xfc429185569263 0x185e2c786170cda 0x24ce2ee866f0b49 0x207249ac0bb0521))))) (q (q (q (q (w 0x181a49bc0f1060e 0x2ec48f46078ca2 0x24e6292888c923f 0xfd249dc05b0d15) (w 0x3c4153493d869a 0x25062928562927f 0xfd44a1c8630b49 0x16042bf8004928b)) (q (w 0x1606183893e8aff 0x102a49fc8170bb5 0xf8c07c88291056 0x2526224849e928f) (w 0x102a4a5c19b093d 0x3e414089199232 0xc6623b8318929b 0x24d24a7c94307e5))) (q (q (w 0xa9249ac1c1038a 0x187c205495181e2 0x16661f986150b32 0x169a30fc18f1019) (w 0x19862fc85a78cc2 0xa9a406c323023e 0xf8c479495385e6 0x255e02c812492ab)) (q (w 0xff24acc2810549 0xe124adc0a3087a 0x1f224aec401069a 0x18c424f495f88f2) (w 0x258e1ad84c892c3 0x48a4b2c5270815 0xbd448749678cc2 0x11344b049698a8e)))) (q (q (q (w 0x14942ab49618336 0x1774336828f12d7 0x1776319858f8b1e 0x47c2d588b3051d) (w 0x103442884a28cdb 0x22ce051840090a3 0x25b639984770e81 0x23da420c3071081)) (q (w 0x3042ca496f85e6 0x79c4824595859e 0x25ce034874092e3 0x244a43ac8750519) (w 0x126a4bac2cf0312 0x2394203497787a6 0x11e40ca886e92f3 0x25f615a82e292f7))) (q (q (w 0x18dc31c85fd0649 0xb3c36a4637894a 0xaa447e840a92ff 0x2606291840691fb) (w 0x24ba4c1c195093d 0x11344ba492f85b6 0x217c14749758a8e 0x13241d384c4930b)) (q (w 0xb2c0cc8324930f 0x165622885949313 0x262e24582fb0ac5 0x263641b88790aad) (w 0x23f6183810511f9 0xe8e28f83a30a31 0x263e1b3848b0819 0x2d44c8c451106d))))))) (q (q (q (q (q (q (w 0xcf413a830c9327 0x11441f94995866e 0x4fc0a088a8932f 0x200c42583f2827f) (w 0xb5c16f82269333 0x253e4a7811c9337 0x151c228892b0aad 0x26760da833c9257)) (q (w 0x267e27f85011151 0x16624d0c049026d 0x20022ccc3e306ce 0x9bc19d49a38916) (w 0xcf4187899a934b 0x266c48349a78676 0x269c13b826f044e 0x18fe328863e920f))) (q (q (w 0x12e24d4c3d70971 0x12d24d5c3d70926 0x4fa4d6c48f08b2 0x212c1f8407b80f6) (w 0x4dc0138132827f 0x26c621e8402935f 0xcea4d9c5770a89 0x9dc11349b584a6)) (q (w 0xcdc19e830b061e 0x197e46b865e936f 0x205c32d48d78aae 0x26ee18582269373) (w 0xffa11bc255046d 0xc1c41e49bd81be 0x162e2c58004937f 0x24ba4e0c26f125d)))) (q (q (q (w 0x270e19e833b061e 0xb924e2c2fb1079 0x78414d49c7843e 0x2400381129393) (w 0x19fc313840e9397 0x17fe30085fe939b 0x242190c6810642 0x239c20449cf87be)) (q (w 0x151c473c48b1316 0x274e23684b493a3 0xb9a4eac0c1132d 0x266210fc215043e) (w 0xac1ff499987c6 0x276606e813913af 0x25e633e848b12f1 0xbec2a383211315))) (q (q (w 0x16ee30085ba8643 0x22524edc5471315 0xb2c36949dd85f6 0x270c4e089b693bf) (w 0xb6c13b833c936f 0x270e24587fe9383 0x143a017c02f101d 0xd2c1b9450f89d6)) (q (w 0xd761a4835c86e7 0xd821afc34906bd 0x72c0fd43618692 0xd2e1a5837483f7) (w 0x78a1bac4e909f5 0x7240f241e38392 0x8de0e4823683cb 0x13d227dc0d71029))))) (q (q (q (q (w 0x70c0f644f589c2 0xd5e1a0835683db 0x12f2281c4e30a05 0x7040e844bd89ca) (w 0x203e39288d283a3 0x267a469c0f3131d 0x7042de498f89c6 0x16262c480048b7b)) (q (w 0x92002c5870009 0x167404c40258b26 0x161e2e382128133 0x84a2c9c5c90425) (w 0x17bc15842138b9a 0x167630583868563 0xe1a2e3c60d070d 0x184c1c345c98c22))) (q (q (w 0x10ce3158432870f 0x14a225ec63d0979 0x195c29445cd8caa 0x16de33c85b68a53) (w 0xac204cc66f0131 0x19bc21942b18cde 0x173633785cc8867 0x16aa012c6510049)) (q (w 0x18e42dc45ab8c72 0x16d630085b48b73 0x161a2cdc6010b35 0x199c2ce45878cce) (w 0x164e33485928b3b 0x16fa2e3c6690b8d 0x193400245bf8cb2 0x84e3268212800b)))) (q (q (q (w 0x17222c4c62f0b11 0x17cc2ec45c98c5e 0xe3e1c780188bb3 0x621a4c3490031) (w 0x1e8c00c45ef8dfe 0xcfe19f80188be7 0x621c5c38b0031 0x1cbc00c43918722)) (q (w 0x182e3cc80188c03 0x62306c78d0031 0x1eac00c46118eee 0x18ae3c880188c27) (w 0x62317c7610031 0x1adc00c46398f3a 0x19363ca80188c7b 0x62328c7490031))) (q (q (w 0x1b6400c46558d2a 0x5e00b83928033 0xe4a32bc7030725 0x4c1c9400d801a) (w 0xe4e38e86568027 0x17ca2f7c1bf0bdd 0x1c0419f45f38e36 0x12f60e384bc867f)) (q (w 0x182a300c6ef0c01 0x1c1c306460b8e26 0x184637d86108c1b 0x18aa309c7250c25) (w 0x1bdc317462b8e16 0x18e638b86388c5f 0x193231ec6ab0c79 0x1bcc328464d8e1e)))))) (q (q (q (q (q (w 0x195634486548ca3 0x1e9a00cc6cd0031 0x1fac0068013002e 0x43408483488caf) (w 0x43408487a68cb3 0xbcc08282a28ccf 0x19be2f682a28cd3 0xc1c4d186798d02)) (q (w 0xa6a344c1050502 0xf6428b469583b6 0x230418f46b789ee 0xd9c3a946cd8a82) (w 0x1bfe28285188db3 0x10341f583690b05 0x120c2e447038812 0xbcc3b9471b8912))) (q (q (w 0xa04334471d85f6 0x1d260ec829a8e5f 0x1da23b0c4dd0fbd 0x13743d8477789ba) (w 0xb1c16586d08f1b 0x1e561eb84b08f23 0x13743a84799892e 0x5e403d817c8f3b)) (q (w 0x20d203dc17d00fa 0x1e8e1798281130a 0x1eae16588930fe9 0xcea460c2c50fe9) (w 0x9d44dd499f8626 0x26ee19e833704da 0x250e092894307ed 0x22c443188c5051d)))) (q (q (q (w 0x16162f18584918b 0x9b613a826d044d 0x230a2f1c0ed0b05 0x3c441648c388e2) (w 0x214c24f49e1860e 0x279614482a293c7 0x201c1f940ed81da 0x18cc31888631072)) (q (w 0x149c15149e7893e 0x218c40c83f313d3 0x3c408f85a50b46 0x1600285a093d7) (w 0x168606980e7067d 0xa824f6c0a50b11 0xc042b149ef8a4a 0x178e07a85e28603))) (q (q (w 0x5e24f8c0f10545 0x20e441649f38b76 0x20b631d86310bda 0x27d627084e70aa9) (w 0x155a169c5f105a5 0xb0616085f18a96 0x27de12382490ac1 0x27e61a2834107e1)) (q (w 0x27ee12382490acd 0x91c12289ef13ed 0x27f62c385d293df 0xa9a2ecc5d9070d) (w 0x156a4ffc247048a 0xaf42f84a018456 0x1600280c89407 0x175a064c5ad0cc9))))) (q (q (q (q (w 0x141428f45d78b06 0x128c1da855e940b 0xbbc18f4a0788f6 0x282e01a83489413) (w 0x283615e82ed063d 0x198a500c22d1401 0x3942004a0f8c12 0x282e0e48a0a9423)) (q (w 0x1582509c64b0a05 0xe942334a158a9e 0x191427a4a1787fe 0x193c2814a198b92) (w 0x287627685209437 0x282250fc7fb0245 0x4c3154a09857a 0x28863e28017001a))) (q (q (w 0xc7a511c2cb0dd1 0x4922d3c5a70bf2 0x24e415145f98cc2 0xa62330c8191072) (w 0x289616e893981ca 0x207a513c8390ac5 0xe941af4a298bd2 0x34c515c3fd07fe)) (q (w 0x23844814a2d8012 0x278e4f187fe91c3 0x11fc517c5471225 0x1134165890e9463) (w 0x2136426831e921f 0x28ce23d84710b91 0x11c623d84710c1d 0x279e22480b513cd)))) (q (q (q (w 0x127a51ac41507f9 0x9bc1134a37888e 0x1fec2514a3984ee 0x39c00c47fb824a) (w 0xb7414a4a3b81ca 0x17d440c82a2947b 0x28ee0698a3a947f 0x225c330c2f50cc1)) (q (w 0x214c2af489785ea 0xb8414c4853893e 0x2d44cb4a4181ca 0xf3c43584a49487) (w 0x291e4fc878a948b 0x292607882f30545 0x2012525c3a706bd 0x208443184ef06aa))) (q (q (w 0x27f64fe826686ab 0xa92526c1fb040d 0x172c2c485e303d6 0x11f425145e38b9e) (w 0x293e0f3820a88fb 0x27e2528c4ed0ab5 0x3c44a94a539106 0x2956163855492a7)) (q (w 0x1196235838d08c9 0x1512235c64109e9 0xf542514a578af2 0x35c14c4a59834a) (w 0x2976236840694b7 0xc3252fc1110265 0x141428c833b09f2 0x18c440b840894c3)))))))) (q (q (q (q (q (q (q (w 0x2996291840894c7 0x25d2531ca63093d 0x23ac33d497588fe 0xb3c475c7ff0a8e) (w 0x148c4894a67889a 0x29ae031813894d3 0x298a536c8171005 0x18c3004a6f88f2)) (q (w 0x2704186833694e3 0x29d623c880294e7 0x1ce253bc1051005 0x11c09c4a7989b6) (w 0x148c5314a7b8266 0x208c2ad4a7d9226 0xd4409f87f69047 0x13e40ef84c4827f))) (q (q (w 0x32c06a860083bf 0x2a061b3831894ff 0x1802541c3810935 0x14bc39940d181a2) (w 0x2a1e1b3840c950b 0x162a544c8f9093d 0xe1c38180ef01ee 0x16fc3074a8b8c1e)) (q (w 0x2a3e20983fc951b 0x298a068c0e101a1 0x10fc2378a9187d2 0x280650083249527) (w 0x2a562a388470ac1 0xa860e181c50541 0x1a4a54bc0f90815 0xf7c1c28a9980b6)))) (q (q (q (w 0x2a6e1a08343079e 0x6040d98a990245 0x26e64dc85409533 0x2a761a28343152e) (w 0xd041a280bb1109 0xcdc15b8236953f 0x151c3d44237867a 0x12d4551c5751543)) (q (w 0x2a9e40c865a954b 0xa04554c2a30a82 0x2ab6140828e9557 0xff2557c57b0969) (w 0x2aba558c3fb0066 0xc1c0bc4aaf8376 0x207c23f86810b76 0x2ad603388e29567))) (q (q (w 0x1a4a55bc19b0949 0x14c02d820b04f2 0x2aee22389f89573 0xd7a55ec62110c6) (w 0x47a55fc0090d2a 0x69c08f4ac18166 0x2b161fa878a9587 0x2b1e05a844907ed)) (q (w 0x20ba564c09d067d 0x20fa565c47705ea 0xd0c55d8615102e 0x2ac45644acd868a) (w 0x2b3e21b842307fa 0x4144ed848b1399 0x2a5a4e6c3450686 0x282a568c3450686))))) (q (q (q (q (w 0x1684200829b157e 0xa8c14087470e5a 0x2a5c31485ed060e 0xd0c56786b501f2) (w 0x1ea421b838d068a 0x2d41fa4abf8a56 0x2052567c341068a 0xc1c41a874701c2)) (q (w 0x2b3c36b8145067e 0x18a431085ed10c6 0x27e2070c77515a2 0x1094557414588a2) (w 0x2abe55e88f2902b 0x38435a88150f26 0x27343ba8abf0f16 0x14bc3c7852b0f52))) (q (q (w 0x10e43af83450686 0x22d414740e1886e 0x2af606e8ac8902b 0x298a55fc4dd0f2d) (w 0x2b2608284790312 0x194c567c65b0a81 0x104c54e878e95a7 0xd141a1883e953b)) (q (w 0x2b561ef84b6907f 0x1e3c29c84db0f35 0x196c40b8ad7907e 0x1d7c56cc7a50a82) (w 0x20fa070c0e115b7 0x2b762a0865b102e 0xa5256fc9b90815 0x27cc3144ae183b6)))) (q (q (q (w 0x2b8e332854093e7 0x1502572c7ab0dad 0x28c4424a0f941e 0xd0c4f9840e95cf) (w 0x19c39649f3868a 0x2bae41f878e95d3 0x2b5e4dc8ad70ebd 0x27e2529ca530f15)) (q (w 0xcfa425c83f1096 0xf5c576c017001a 0x2bc6331854095df 0x12da574cae90271) (w 0x14c1c283cf0afa 0x6ec075846d025e 0x1e3c213840b080e 0x14fc1a083450686))) (q (q (w 0x198c304865b102e 0x106c55d87928c13 0x1e2c1fa80a30c12 0x19744318341068a) (w 0x182420b8aea8c13 0x2a92304c65b102e 0xf645774aa5892a 0x8de11b82949577)) (q (w 0x8dc15a82dd0299 0xba415142378f42 0x38c19f4aeb81e2 0x2d4442409d813a) (w 0xd041a284130f16 0x19be3378628910b 0x47a0a7c2b7029d 0x251a415c40b1056)))))) (q (q (q (q (q (w 0x16cc0ab4aef8176 0xa044f845b3851e 0xb3c05985b295e7 0x105450b45b38502) (w 0xc943ba4af5946a 0x1cb41058ab904c2 0xff257bc12300a6 0x79c57b4a17942e)) (q (w 0x18a407c85ad0bfe 0x1e3c1a18345152e 0x16cc3a385a115ea 0x1e4c0cd844d0276) (w 0x25ac48c4af78dae 0x188441080f915ee 0x1e3c1a18345152e 0x16cc3a385a115ea))) (q (q (w 0x1b5c3c9844d0336 0xae414c496b8276 0x16cc3a385a112d6 0x1e4c0cd844d0276) (w 0x108c50b45a18dae 0x16862d086b5157a 0xffc0ad802b0271 0x2b5c3d2842307fa)) (q (w 0x8322d9c33f013a 0x984103496b84c2 0xa3419281e7039a 0x285e14082c7129a) (w 0x8243a381e71299 0xd141a1872d0532 0x2bd6297878e957b 0x282c1fe815d157a)))) (q (q (q (w 0xcfc04e83ff0056 0x1e942d085b30d6a 0x5763af80e115ae 0x151c55ec52b0f51) (w 0x1d1c57bc2810b9a 0x2a5c31083470532 0x1e3c35a8343068a 0x18841a38af695f3)) (q (w 0x1ad41a18345152e 0x2be416e87470f1e 0x165c2ff8a1695ef 0x18a42d6812300a6) (w 0x3e41a18345152e 0x83412982e0942f 0x1c040ec87fd0412 0x285c3a342538f42))) (q (q (w 0x48c029872d04a6 0x16b457b8775034e 0x1e3c07c8a970c52 0x16cc35a815d082a) (w 0x1e4c1a28343067e 0x2b5c3d285a1013a 0x2af20aec75f01c2 0x1ad407c818f1566)) (q (w 0x1e4c20a84230f1e 0x14bc537878e84a7 0x16ce1a280f1031e 0x27c2d981330d69) (w 0xff40ad83fd087a 0x168404e815d04a6 0x1e94070813b0ebe 0x1e9204ec79315ae))))) (q (q (q (q (w 0xc7a0adcad70a5e 0x94e163815d947e 0x127a0adc15b0f1d 0x2b340ad45a1831e) (w 0x1d7c3c9809d0f16 0x56e3d08aba813b 0x15122d9c4251365 0xcea3fec4250af6)) (q (w 0x16cc3d24a1785d2 0x1e2a537c09d15ae 0x3e42074abb9082 0x14bc568878e881f) (w 0xd141a1840e959b 0x2bce1838af2881f 0xa042948af78bda 0x14a62a38347068a))) (q (q (w 0x8da207c40f15e9 0x129c3c583f50146 0x223c3ba8545083e 0x188431388630cfe) (w 0x15dc2948747081e 0x8de1a0834508da 0x1b5c21e81b5096d 0x56c3c5814513f2)) (q (w 0x1dd42bd8545083e 0x19fc3108863111e 0x122c3c741458c4e 0x8dc0a289b30832) (w 0x29bc35a80e1159a 0x1d7c56b87a5013a 0x27656b87a5157a 0xc8a070c36f0821)))) (q (q (q (w 0x1e5a0a2c2f3032a 0x17aa11bc1db09b2 0x292417981790b72 0xd74264436f81e2) (w 0x27cc1798774881f 0x129e0828181036a 0xfd2294c88f0ee9 0x27ce1a083450176)) (q (w 0x189c33f85790a51 0xd141a1847711e6 0x14a42b687a88a53 0xa6a479c78f0a53) (w 0xd141fa80a3046e 0x27cc3a3872d0682 0x1e2c568862110c6 0x8de21286b5083e))) (q (q (w 0xf6400949f98f26 0x12d425d84390782 0x2b360d7813894df 0x52a56bc05b0245) (w 0x10dc425878b08be 0x212e3c9800f087a 0x6ec3ba89cd1579 0x10e4253814a939b)) (q (w 0x12c20a5c13b08da 0x1894303814b1536 0x29bc4e686b5152e 0x1e841a185771096) (w 0x27e43c9800f068a 0x14bc04e878f0f36 0x134a0a5c52d0ebe 0x17c28f84fd149e))))))) (q (q (q (q (q (q (w 0xf3c1ea869304fa 0x189431f83470686 0x22dc3d44439907e 0x1a4c3ba81a90a56) (w 0x1dd2253c27d04f6 0xad415b88ff066a 0x76c0eb82270e8e 0x8343d481e703e2)) (q (w 0x1e84380852b0416 0x14c25384d90f2e 0x181c3188439070a 0x18a431288170bda) (w 0xd041a1872d107e 0x1d7c297878f013a 0x2760a5852d0f36 0x27221cc477111d))) (q (q (w 0x14bc3c7814b0a52 0x184105409d8ebe 0x150433b865a8297 0x134e2928aa8894f) (w 0xd1c1a2828115a5 0x19de167828e8c7f 0x12d241fc27b0295 0x196c304881714ba)) (q (w 0x2b62304c3450686 0x19da04ec75f013a 0x283c54d46778502 0x22de2d58af09097) (w 0x27e602d89cd8246 0x283e21e845f148d 0x1e9435a88850855 0x59a442c6d7153a)))) (q (q (q (w 0x2a62527c1b505ba 0x63418f4a5d81e2 0xae454cc2f314df 0x17fc2d68a5d02ce) (w 0x1d7c04e85410cca 0x28c0728ac49537 0x218c1a083451536 0x150454f865d0e8e)) (q (w 0x2a6e3af8a9d0f16 0x2a6c32e8863141d 0x45429f88850a82 0x293c36b48858ebe) (w 0x10f405180b50e8e 0xd1452383f513e6 0x2a74441878b0682 0x22143ba875f013a))) (q (q (w 0x1e843808a60910b 0x27cc42087a893e7 0x1cb43cd857d04f6 0x6ec26e84db0f2e) (w 0x10843c5841b0f1e 0xd7406d869493e7 0x76c26484c5074e 0x19942f68668949f)) (q (w 0x27cc3ba8a618a82 0x221435a841b0f1e 0x1d1a4f9c75f0502 0x1cb421089f3149e) (w 0x221435a84dd0f2e 0x36c06f835c910b 0x131426483a70d2a 0x47a4f9c72d03b6))))) (q (q (q (q (w 0x25161a08345128a 0x5a426982b91099 0x6cc3ba802f05e6 0x28c05a86d7036a) (w 0x60404e80f1128a 0x32452e402f8ebe 0x25163d586d70a82 0x834102804900d5)) (q (w 0x25143ba827b037a 0x1324017878b12c6 0x76c26284f909da 0x1d7c4f986b50e5a) (w 0x151c423888c805f 0x15c43ba87a9111b 0x12cc25d846d0afa 0x56e009815a928b))) (q (q (w 0x2aea425c84b1289 0x12443c787a91092 0xf641eb815b091e 0x27ce3d084bb096a) (w 0x130c0f0884906b9 0x25141ec8513098a 0xbc42586b513e6 0xbe55f88850ebe)) (q (w 0x6ec289c7ab0ee9 0x218c5078ae49097 0x98450e49f38cba 0x1b5c16583250ab6) (w 0x17fc4318821141e 0x10f42a086650cba 0xbc25784ad0302 0x19942d68ad6895f)))) (q (q (q (w 0x1a4c07885410302 0x1dd40dd81bd0d6a 0x2bb2257c75f095e 0xeac1e48a1d8026) (w 0x10d43d085210a3e 0x81412b833a8757 0x228449783c984d6 0x1c042be872d03b6)) (q (w 0xc9221ac4af0f42 0x1b5c0ce88939126 0x1a4c14b82b905b2 0x9cc135827d044e) (w 0x76c3d0870104c2 0xeae1d584b88d27 0x56e1eb87a102b5 0x293e21e845714a5))) (q (q (w 0xeaa529c3a102b5 0x294c25788850d26 0xbc21a8775149e 0x283c16586d68757) (w 0x151c43188210aae 0x15c42a087a90cba 0xeac3964693887a 0xbc21a87750d26)) (q (w 0x10d64f985408757 0xcec497825b0c35 0x1c0413d88a11382 0x1dd42be872d0f42) (w 0x1d7c25783ab086a 0x1e8450e402f805e 0x38608780e08757 0x1e2c1a0834515cd)))))) (q (q (q (q (q (w 0xf642308944886b 0xf7c5748078895f 0x12bc4a28167047a 0x30436b81af02ca) (w 0x218c52383f5087a 0x2a7c2a086b50cba 0x1d1c04e8341068a 0x221401784350f16)) (q (w 0xbd418e44358ebe 0x179c26985cc8d27 0x1dd41798a4901e2 0xd140d781b50d6a) (w 0x101c3c749f3868e 0x10ec40b846d091e 0xd141a185410cb6 0x117c4a2815b013a))) (q (q (w 0x1d1c14089f3095e 0x10d43af8885005e 0x56e248843a813b 0xf061e083c30ad5) (w 0x6ec3048aa50f1d 0xb3c14780b30d6a 0x2a8433285970502 0x10ee46087748787)) (q (w 0x19942ff863f0786 0x2a8c21d43c38a82 0x27436b88850786 0x150433285ff0c7e) (w 0xf0e3af802f0e8e 0x294c25c8aa30a25 0x2cc24b86b51096 0xb3c2a3828f0f52)))) (q (q (q (w 0xf0c22b845d0756 0x18fc2a086650b2e 0x221421a809d0dae 0xbc3a3875f0502) (w 0xa0417a82a2805f 0x15143d2409d81f2 0xbc3d28577005e 0x8dc296879a8757)) (q (w 0xeac3af84190f1e 0xa32017c02f0f4a 0x3ac1514237858e 0xf0e06c8a348757) (w 0x1e4c3af852f11e5 0x1ea221ac545005e 0x1e3c3c5852b155e 0xd0c21a841d0846))) (q (q (w 0x10d60178793068a 0x10ee1f684290a89 0x76c26483f90535 0x1e6c26c8797095f) (w 0x202a289c52d0a8a 0x9ec55c833b0302 0x1ea423b8acb0eea 0xd144a681e70a56)) (q (w 0xa0415182e90686 0x144c3a386290bda 0x2b44202843b0f16 0x3e401787930a52) (w 0xbe21a86b50ebe 0xf7403bc0770121 0x2bd4017872c886b 0x1e7c37e89fc805f))))) (q (q (q (q (w 0x144e0e684c68877 0x127a294c1a1063d 0xbc56d460988f2 0x37c20b83fc805f) (w 0x1ad629e802e8c7f 0xba36bc2c7063d 0x122c3d446fd8a6e 0x196c40b84070dfa)) (q (w 0xd1435a878f0686 0x14c43d246b58a82 0x276a35ac02f0d6a 0x37c14d46fd9072) (w 0x196c41c898a8e8f 0x76c066829a8ebf 0xfe61fc84c88f17 0xa5a3c9c8310549))) (q (q (w 0x9a444e479f83b6 0x22161f18ade9097 0x112448081891211 0x135429c8370913b) (w 0xe7421883869183 0xd601a81e291e7 0x78e05780c30b15 0x28230bc4470c2d)) (q (w 0x20c4151490981a6 0x251640b881901f2 0x23ca4a6c1831581 0xa3c2aa801f0b16) (w 0x236a4c5c28d0aae 0x155a46dc547059e 0x64c25149f3859a 0x109c09949fd87aa)))) (q (q (q (w 0xa34118855a941f 0x287641088b1059a 0x205c15280430815 0x41c332865b0bda) (w 0x1c541b388ac946b 0x70c295852d0e46 0x189c1f18a96915b 0x107c2f586a90e0a)) (q (w 0x1c3446e8367084a 0x14b445687230e2a 0x291e0e281c30a56 0x8de0e081c5046d) (w 0x4142f586271005 0x212c3764a4f906a 0x11e452786f50616 0xba419e8719037e))) (q (q (w 0x1bd2529c2b9066e 0x70c4828a5d8a62 0x15b43914905838a 0x15dc3864905920a) (w 0x211c4034905920a 0x122c17d89b90812 0x1bb434a87109537 0xb2c4894a9d89ae)) (q (w 0x36c4e44a9f889a 0x169e2d3811e9543 0x1d224a7c0f3129d 0x135c3884aa381ce) (w 0x824554c1db154b 0x17bc0fa8061155f 0x14c438f80cd01b6 0x1c7c54e853b0e2a))))))))) (q (q (q (q (q (q (q (q (w 0x2a7629d87150a62 0x9e0ec80270411 0x2aba45bc8b7023d 0xaac01385ef008e) (w 0x1c7c29d87150136 0x2aa438f40278a62 0xaae29d87150a62 0x24bc2f7c30f1171)) (q (w 0x1c640df82ab052e 0x3cc54d4027804e 0x1c2401386f90557 0x1c7c29b853d0e46) (w 0x9e54e86a90a62 0x1a5429d8aa50e29 0x9e298871f004e 0x1bb245cc187063d))) (q (q (w 0x21ec2044027804e 0x1514523870890f7 0x3e41524a478a5e 0x14b426c87149537) (w 0x2a962a0871e953b 0x19942f682f30541 0x11b42b542a18a82 0x2abe2f485609553)) (q (w 0x2a5a55cc3a706b9 0x151c1f185cd0c42 0x14ac20f87230e0a 0x7143fe85450d52) (w 0x15ec01386f5038e 0x1c24296871506ce 0x6ec19d4abb8a5e 0x1be42bb8a46957b)))) (q (q (q (w 0x291e01386f51576 0x71c0e283e30b99 0x7140e18a9a9577 0x151c23b855e9537) (w 0x2a742578710957f 0x151429781150852 0x12be52385790dda 0x1c1455d86211219)) (q (w 0xd9c25786a90846 0x1c8c38a854708ee 0x15e42a2852b0a5a 0x14bc3848a470e1a) (w 0x12bc45686f8895f 0x14bc3848a470e1a 0x20da257c0270dea 0xa8437a4837888e))) (q (q (w 0x9e257871f004e 0x8140f9892f0f3d 0x1c44376827b03b6 0x1c7c38c81bf09ba) (w 0x9e01386f9095e 0x17b40dfc1050549 0x7140e185410cca 0x13541df88c08543)) (q (w 0x1c6616a879e8e23 0x1c7a456c1970249 0x9c38a84af09b6 0x24bc18689a4804f) (w 0x1c52257ca731382 0x295a460c4db0a76 0xa8438f490d8846 0x1c7a150c6f9121a))))) (q (q (q (q (w 0x230646089a58a62 0x1c1411b82a10dea 0xa8601386f11162 0x11e402d8a1f14b1) (w 0x6040d8868701e6 0x9c11b86f08d0f 0x9ec343833c9383 0x107c2a246878af2)) (q (w 0x1a1c386857b143f 0x1b2c32d86ed154a 0xa9405982b91032 0x1bd407c8291051a) (w 0x1aa44e086f91182 0x7040e281c30542 0x22c438280270de2 0x18260c786088543))) (q (q (w 0x1c8a343c2a110fd 0x1bb617483111386 0x2972460c18f0945 0x1c7c15085e71536) (w 0x15e437c4a478d0e 0x14ac37a872311fe 0x1aa421185450a62 0x179c343871f148e)) (q (w 0x1bc40e187050542 0x70c0df42a1804e 0x294c38641bf838a 0x1be436587fd035a) (w 0xa3411b80c1120a 0x1bc40e081c50522 0x179c45882a1004e 0x206432d8aa5037e)))) (q (q (q (w 0x15cc19b41bf837e 0x20e42a386ed0e46 0x150432e865b1576 0x30415c86cb035a) (w 0x2704148828d0df2 0x9c37881c1038a 0x220415081bf0dea 0x6fe0df86f5134a)) (q (w 0x9c37885db1269 0x151c29587228383 0x71c0e281c10ca6 0xa840df86a907c6) (w 0x1c7c44089348383 0xa840df86a90382 0xa32013c0270de2 0xbec18f41bf9102))) (q (q (w 0x70e45a83f28383 0x1c220e2c4190a89 0x4e20e3c0270a5e 0xea41af423780ce) (w 0x9c29c87088543 0x71c38f84db0e2a 0x71e1a384bc804f 0x23ca1d4c5710f31)) (q (w 0x113c1aa44bd89c2 0x1a1e0d0890e86ab 0xdba257c573095d 0x66c4f3436f831a) (w 0x9c05889ec8d53 0x73e0e782908163 0x2662365c57115a9 0x205c3c946ed81f2)))))) (q (q (q (q (q (w 0x21e44cb46f19032 0x1bd629285270aae 0x9c133843b0bad 0x175e07c81208877) (w 0x82a37cc0ef0811 0x102a382c06103e2 0xe6c1f8470986ce 0xe6e4108863089e)) (q (w 0x9c2bf859f0189 0x1c3606d8a6a818b 0x1c5608580cd0265 0x1c7e21081bb0271) (w 0xe441a484670801 0x13c10447238716 0x1e661af84008f27 0x208a43cc47f12bd))) (q (q (w 0x7cc3eb48b5889a 0x82c26e84db1116 0x28c43f848f385aa 0x1ba42578189089a) (w 0xae413d88f30fd6 0xa6c0e4812705ba 0x49e06f84230252 0x49a479c4db0fc5)) (q (w 0x1a52093c0df0d2a 0x13743f5490581be 0x1c8a487c4230fb6 0x212c49782dd0e0a) (w 0x72416a8aa3121e 0x1c1606f89050e8e 0x5341c684370f31 0x37c382814d9212)))) (q (q (q (w 0x49c16e82d51546 0x37c3914127920a 0x49c14c44378392 0xc1c466412781be) (w 0x1f2a382c1050916 0x37c570879989ba 0x241621181270fa6 0x532487c7990fa5)) (q (w 0x4a4030864d0f16 0x136c3e6414d81be 0x53410581f3126b 0x212c49782dd1546) (w 0x241438787d105aa 0x49e21181270fa6 0xb74551814b086d 0xcb410081388297))) (q (q (w 0x76c516814a829b 0x52e06f8127029a 0x7245518a2d0e45 0x4d402788d103b6) (w 0x49c06f874703fe 0x53606f8298824f 0x49e3a381270296 0x52e0c481930d09)) (q (w 0x3e407f81070189 0x10de46b854083ff 0xc72387c2c90aad 0x1c8e17a8281147e) (w 0x234606986951459 0x15362a684810abd 0x235e07984830811 0x48a482c4d30ac1))))) (q (q (q (q (w 0x265e079895f831a 0xe562518395093d 0x15fa4c7c027131d 0x9c2c5457f804e) (w 0x160e01385828b17 0x173a2c4c0270b11 0x9c03d45cf804e 0x174601385d080f7)) (q (w 0x161a2e5c0270b95 0x9c2c94587804e 0x84e01382128b27 0x22a2381c0270e05) (w 0x9c00248a9804e 0x178e01385e2800b 0x262a4d2c0271515 0x9c0f1498b804e))) (q (q (w 0x78e1e888a8804f 0x240a4e0c2fb14dd 0x105c3e349e7858e 0x108c35d49ed8d8e) (w 0x1daa4f6c9ed082a 0x1ae2516c5310a5a 0x1e9a51fc7ad083a 0x7b2523c0cb01aa)) (q (w 0x5ea2e2c5890b8a 0x1ffa01ec179007a 0x294e17d817988fe 0x28fa52ec5890b9d) (w 0x1ffa51fc53f13da 0x17fc18f4a6b85f6 0xbec5298a6f8d02 0x14ac3b94a53832a)))) (q (q (q (w 0x14b43f34a738a62 0x162c1c34a8b8a56 0x26764cd899c9537 0x14041828aaf11ed) (w 0x2cc36d4a9d83d2 0x106c25d4aa38176 0x72c4934aa58376 0x16743168454924f)) (q (w 0x14e41b9841088ab 0xa3c00f85bc86e7 0x1cc0454411851a 0x312136c06304da) (w 0x11bc30740c58126 0x924281459d88ea 0x18b644c87f48b7b 0x4e23fac34f1535))) (q (q (w 0x22661ae802b0066 0xa8a4c1c4471305 0x1022557c28101f2 0x2b062458abb81e6) (w 0x19742cb88630bbd 0x9ec39e45df8cca 0xdc60258370958b 0x1352568c5ed1069)) (q (w 0x26c09c4ad386c6 0x62c0924ad5826e 0x1ffc242898e95b3 0x62c0914adb8ac2) (w 0x1c7e06e871e95bf 0x712572c0dd0271 0x20e438241c58af6 0x2b9e2a0865b102e))))))) (q (q (q (q (q (q (w 0x1602574c0f90819 0x149c54b4aed83ce 0xd42614af1854a 0xfac2e64035898a) (w 0x2be607f840895eb 0x7fa4d0c04f1341 0x225a0ffc3f10042 0x225e23b81a701f2)) (q (w 0x2bee23b8acb0819 0x131257ec45f096d 0x89411087db1116 0x27a454b422189d2) (w 0x205c33285ed01f2 0x1c143e247db8cb6 0x205c29985390fde 0x1c162a0865b1072))) (q (q (w 0x1faa445c2c70ead 0xc8a382c7050a5a 0x1dba4f4c2fb031a 0x222a382c7050a76) (w 0x68c37386c514b6 0x1a82373c2b9033a 0x1b9c19146a184fa 0xc74562878504c2)) (q (w 0x2b143c282610d42 0x1e1417d86650bfe 0x135c11046a1958a 0x1e12373c7050fc6) (w 0x19942f68ac50e5e 0x1f143b786e70eae 0x1a843f785350a6e 0x93c45446a18a82)))) (q (q (q (w 0x1a8429587ea8dcf 0x1a8429887ea9117 0x1d5c26c822094b7 0x2a5c31485ed155e) (w 0xd9c52d876f05ea 0x1edc36287c507c6 0x1e1420f84250832 0x1fbc35087eb158a)) (q (w 0x88638287e31116 0x1e1420e8a810f89 0x1f4438287e3158a 0x1fac297842894b7) (w 0x2bfe11081150d42 0x1edc57f8a5b0d89 0x222c3f786a10fd6 0x201c3fb4a5b8442))) (q (q (w 0x17d457fc8171072 0x225c298876e9603 0x105421187c50d8a 0x98411087d114b6) (w 0x1a843f58ac50f0a 0x1f42110c88b0fde 0x1f1444b84158aee 0x14c43b785450a5e)) (q (w 0x1fbc110878504c2 0x2b1435087eb1116 0xa640af82e48fa3 0x37c42482010272) (w 0x2b14112821b0e8e 0x223c243898a8437 0xa043d084df0a8e 0x41c41c88b11042))))) (q (q (q (q (w 0x1c8c2fa85f701fe 0x86c3ab82c7063a 0x14c43e2876f05ea 0x2b143c282610a5e) (w 0x89601384bc8437 0xa5c14d80d705c9 0x14bc42087c489bf 0x86c3db85310ede)) (q (w 0x1fac11087d10d8a 0x86e44587ef0d42 0x1cf2110c4471245 0x1c14479421b8436) (w 0x1c162e8864e8d43 0x1552391c2c71125 0x86c28c473d8a8e 0x15e43d0c4e909d6))) (q (q (w 0x20c433c85668fa3 0x11dc07c82f51596 0x222e2b687a09093 0xff433f843d0b19) (w 0x14c406f876f111e 0x146c1e787850846 0x13a4275821b0fa2 0x1fbc29787c508ee)) (q (w 0x2a043db421b9116 0x14b43f187850436 0x1fbc29787c50fa2 0xb1c529421b9116) (w 0x1fbc3e8878509d3 0x105410d87571116 0x205c384421b8f42 0x20c426888e889d7)))) (q (q (q (w 0x212423b8acb15f6 0x10542c6c0f905ea 0x14bc3f1876f0f8a 0x1fbc2a3852d0a62) (w 0x1f443c287a11116 0x263a10dc21b0d8a 0xd7c1fd4415887e 0x1d5e23b849a8d8b)) (q (w 0xfec1ff80d908cd 0x1e1617d85668edf 0x19e23d0c0d90265 0x223c41786799062) (w 0x26c23dbc2f501f2 0x128a3e2c0a3069a 0x11dc57447d19552 0x1fbe0538a9a8fc7))) (q (q (w 0x222e23d84ff0abd 0x23a605d83511189 0x1902479c2c71381 0xbbc50a498f8b0e) (w 0x152c15f855485df 0x1b5e0d386d68a97 0x1bb622380bb0dd9 0xac24a5c44d1295)) (q (w 0xe457842b18506 0x170a01dc0f90076 0xe6a4d8c1ed0b26 0x13c44544a1587c6) (w 0x1bf637e865a94a7 0x20d252dc1e7054d 0xf7c28e4a8185d2 0x2b161da88a89553)))))) (q (q (q (q (q (w 0x11e408288310cd1 0x196c2f68ae9902e 0x4143784af18cca 0x1e860d687a095f7) (w 0x1faa581c0c30b05 0x21da10dc21b0d42 0x121c20386a18772 0x1fae2788554890f)) (q (w 0x1cd2582c2e91529 0xbd42b04b0788f2 0x102c1bc81209613 0x1faa1bcc3e307ea) (w 0xd9454d47eb8592 0x13943294b0b86a6 0x153c18044e589ce 0x25260c489488603))) (q (q (w 0x2c362a782af0ac5 0x183a0e3c5c9038d 0x172a2e4c44f0886 0x2522587c2ed05ee) (w 0x6b4483494990e2 0x1b2439286eb0ee6 0xda45854b118436 0x40c0134b0b869e)) (q (w 0xd3c58583870816 0x102a585c0af07c6 0xa0c3294b138206 0x2c4e1b48b128ca7) (w 0xc3207fc0ff13c9 0x86c113430d8436 0x186e10d861a844f 0x24ba170c21b05c1)))) (q (q (q (w 0x86c4cd492f8436 0x269e10d89a69337 0x324dbc21b136d 0x86c4dd400d8436) (w 0x265610d89949377 0x5a009c21b0025 0x86c52040178436 0x28e610d8a3893cb)) (q (w 0x241a257c21b095d 0x86c42549078436 0x267610d899c9097 0x249a136c21b04d9) (w 0x14cc38b421b8436 0x15f44db49278e4a 0x29060068650936f 0xb4a58ac2f10b9d))) (q (q (w 0x4c31c42d38b0e 0x24ba58bc00d002e 0x6d44504b198a1a 0x2c6419a4b1b85ba) (w 0xcf416d830c9633 0xc3419b4b1d8676 0x2c741348271125e 0x2c7e0f7892e963b)) (q (w 0x290600b80131481 0xcdc19e82710619 0x75c27c84c49643 0x2c9603081fa9647) (w 0x2c9e0eb84f9098d 0x2ca60ed83c9125d 0x2cae00680170c01 0x2cb6186884b0675))))) (q (q (q (q (w 0xcf419b830b1095 0x2cc6163855a965f 0xc72599c5250519 0x2cd614684110452) (w 0x155a59bc2cb0d9d 0xda42054b399666 0x1a9c06086ae8817 0x41c205491f923e)) (q (w 0x2cee2ba8b1c8817 0x2cb259ec09f02cd 0x15d459082d705be 0x15602a812285af) (w 0xde216fc10d115d 0x3cc4a648af81f2 0xb5e0da82d6965b 0xfc2219c5490865))) (q (q (w 0x4c5954b3f8b92 0xc2e18582269657 0x2d0614082c7051d 0x16b44318817115d) (w 0x22be332865d0cb6 0xc2a58dc57d1635 0xd4c3fa430b861e 0x2a405c858a861f)) (q (w 0x2d0e118828c8feb 0xc725a2c57d120d 0x160c2e44b4793ee 0xfd41f880af0186) (w 0x2d2611781d087eb 0x2cbc4d382691335 0x1bca597c1ad134f 0x1b1a5a5c1c90536)))) (q (q (q (w 0x4ca5a6c6e9016a 0x27425a7c1af084a 0x8cc16949d187c6 0x25e64bc89da85a7) (w 0x1dc25a8c4590cad 0x41453a4b539082 0x9ec58c856a94eb 0xf7c25d4b198ae6)) (q (w 0x11dc565880296ab 0x2d660c78a6296af 0xde25adc0490f4d 0x16c35143798c4e) (w 0x2d7e030861296bb 0x2ae25b0c5e70545 0xce26484c50066 0x11e45ac4ab98536))) (q (q (w 0x2d8e126856096b3 0x2d425b2c1db1571 0x125c32b4b5188c2 0xcc5704b678922) (w 0x2d1e17c8b4696d3 0x4825b5c18d023d 0x13f426a4b6d80ae 0x2dc6418828e96df)) (q (w 0x2dce2ff85971669 0x3540658b5f026d 0x2dd62128b4f035e 0x25ea4c1c4791305) (w 0xf8c09f497b86ce 0x113c22188a8827f 0x263e4c784f496ef 0x189c5858b1307e9)))))))) (q (q (q (q (q (q (q (w 0x17ac244848310c6 0xbcc41a8a4f0bce 0x1e9416383e30f46 0x120e27487f087eb) (w 0x1226481883b0871 0x20ee1f988650935 0xc7a432c3d90975 0xb1c3d145f98bf2)) (q (w 0xbcc40e47a38176 0x14cc3b9481d831a 0x6b44cd833c949f 0x7240e582049617) (w 0x2dee0c0833c96f3 0x2dba376c4790dd9 0x19bc401436386c6 0x7ac1b689188cdf))) (q (q (w 0x24661758b1486db 0x5fa485c2e91215 0x3cc5b5417f8286 0x2dae23c87f6962b) (w 0x12725b7c0c10dd5 0x41c1b64b7d8326 0xc3e1a0830e86db 0x41424583070cdd)) (q (w 0x26e4401466f8502 0x101443c8a7696ff 0x24f6051893c9703 0x2dfa5c1c1810671) (w 0x9ec5bc4b7f81f2 0x24a45a4881296f3 0x2d260ed8b689253 0x25025b4c5ad1659)))) (q (q (q (w 0x66436f49419122 0xd8e0f38362970b 0x168a5c3c5ad1629 0x25044884b89928a) (w 0x235e1f488d69283 0x2d12062c6b50189 0x114437a4b45836a 0x9b6005826c8deb)) (q (w 0x1ea40ec0f11039 0x6dc136407b830a 0x2d660798b5884db 0x4924e9c18113a5) (w 0x1e225c5c1a300b6 0x1b1a5c6c52b0ffa 0x13643ee4b8f831a 0x47a5c9c7e51723))) (q (q (w 0x17942d14b958332 0x25064a0831e8bcb 0x1a9a5cbc0b50d9d 0x1ab25ccc1a1034e) (w 0x3cc4734b97972e 0x2e6e26e873691cf 0x1f9a4dcc9b914ed 0x47a5cec7df09ae)) (q (w 0x2bc42a040c98192 0x1c4c26b871695e3 0x137426d87d6973f 0x2e8e29987249743) (w 0x1042530c28114c1 0x19925d2c20f0576 0x47a5c3c541170e 0x142428f48099012))))) (q (q (q (q (w 0x1b9e1dc86e6974f 0x38e03880e302d5 0x1e1a12ac255044d 0xbec4a04ba9962a) (w 0x2eb61cf835e9757 0x150427e8ad30fb5 0x296c07c8839120a 0x164a482c0f91032)) (q (w 0x17142e183eb09ca 0xec11782af03da 0x175c556824b003a 0x165c40b8aaf054a) (w 0x199432d85ed0b5a 0xbc140889f0a82 0x21ea01dc0f9053e 0x7b63f186f106c6))) (q (q (w 0xb0c14982290649 0x205c41c81ec845f 0x10320f6c47701f2 0xd8e08382a50086) (w 0xe4c00980170691 0x101a1adc35b06b2 0x284a1a1c343068a 0x103443d87030772)) (q (w 0x15c1b4880a8727 0x93c40345c381ee 0x20e41c9887b0812 0x68c56b4393902e) (w 0x231e4638016900f 0x284e24083e90811 0x1ad42bf859f018d 0x160c0818702818f)))) (q (q (q (w 0x167e1f58af88207 0x122c0828661159d 0x286e2e88a1a94b7 0x24ce08f89331559) (w 0x2dc2567c3031361 0x16942d188b1102e 0x4142064ad3823e 0x41448b883495f3)) (q (w 0x245c3344b71860e 0x2ba248bc281020a 0x86418a4ae99032 0x2541b74baf842a) (w 0x9e435240958512 0x108c2a2436f8416 0x2ece07c89329763 0x2dc256bc19715ad))) (q (q (w 0x26c0744b718916 0x26164c28aae8137 0x2c525dac3670f99 0x1c225dbc2f31712) (w 0x414334c6690a4e 0x2eee13e820a9773 0x41441786791199 0xba447c4679860e)) (q (w 0x31a466c335093e 0x62437548f98b3e 0x2efe06f8400977b 0x3f638180fd0205) (w 0x40e2af824f0a05 0x26c22afc1810675 0x2aac15282f105d6 0x2dc053858a85e3)))))) (q (q (q (q (q (w 0x128c1be840c8e07 0x2f0626e877e86fb 0x1e025e1c4dd0dc1 0x136c3f34bc589b6) (w 0x2f2626d8752978f 0x19e25e5c4db0d81 0xb1445c46798916 0x2f36073863c9173)) (q (w 0x26bc09b80cf16bd 0xfae1f586f8935f 0x19a237cc2831749 0x48a334c81701f2) (w 0x2e960798b5f8306 0x1622482c2f51209 0x196a058c0b112ae 0x13743894957944e))) (q (q (w 0x2f4604980c6979f 0x174a5e9c0610c99 0x29925eac2670b0e 0x11dc07c858d1596) (w 0x153c17f85628b1b 0x153e0d984b685ff 0x299632e882114a9 0x27225ebca550f05)) (q (w 0x111c21b40e781ce 0x1db429e87c29393 0x19c6434867097b3 0x2702434cbd70ea9) (w 0xb1c5ebc6750bfe 0x10644d94bdb94aa 0x1134167891297bb 0x111406349138336)))) (q (q (q (w 0x1ad42c1860f0b92 0x17260d484a2818f 0x156253bc48b14ed 0x22ec1bc4559923a) (w 0x20544ea43798b56 0x95c4da48158182 0x2bcc42f8812923b 0x1e243f9877290bf)) (q (w 0x15040c580c88fe7 0x48c00d811e8193 0x132401582068037 0x6f4047420783ba) (w 0xad615a82e4936b 0x27fa172c0e5151d 0x2a3e44a8541154e 0x48c143803914b9))) (q (q (w 0x2a3c15182a70036 0x19942f680ed0b5a 0x211c4f740398a82 0x289e51385f493df) (w 0x1eea483c579120d 0x6b44834a5d8a56 0x6d44cd8336920f 0x13f42368876866f)) (q (w 0x26161408984951f 0x1c22553c06717a5 0x168c45888171086 0x210e0598b950b4a) (w 0x137a0dfc2c7037d 0x85e11181c9042e 0x54111c5310c5d 0x1c5a26fc0110016))))) (q (q (q (q (w 0x2e5639084d90a5a 0x23fc07f81eb1669 0x19d42ff85ed0b2e 0xbd42a382810aaa) (w 0x18e4295872509be 0x131427682c70a5a 0x1c040e48b950e26 0x1944297870b0c22)) (q (w 0x2c0088721042e 0x180210bc6ab002a 0x1806008800b002a 0x18ba328c5390e2d) (w 0x14cc29d872514b6 0x1c5c30886510e16 0x194600a80110016 0x1312355c1c90e8d))) (q (q (w 0x136c32847018392 0x1aac3794217842e 0x1aae0578b028ca3 0x18063008b79042d) (w 0x812389c4d90c15 0x7244c34a5b84f6 0x1bcc51d829c930f 0x218c410892c9477)) (q (w 0x2a5a496c5410cba 0x117c201493f927e 0xb1c1658a3a9607 0x28ee0e480110572) (w 0x2e5624784570969 0x1992172c45f05c9 0xa041294bd395ee 0x2f7e20983fa84a7)))) (q (q (q (w 0x18e25f0c45f07f5 0x108c3b74be389b2 0x2c0e2108b028edf 0x1fc242dc1bb10b5) (w 0x36c3154be58cf2 0x4343154be7819a 0x19c3154be98212 0x2abc0024beb80c2)) (q (w 0x3fe14f802f01fe 0x24fe1f1893f1025 0x2ce645888211671 0x1f7a40ac2cf1029) (w 0x73427684c1098a 0x11341678b390ab6 0x13062a0865d1042 0x2fb654584d90fbd))) (q (q (w 0x2fbe3f8875b03b6 0x12961e9844b0949 0x22a5f7cbef0e81 0x22e0d88091078a) (w 0x2dd243ac2c710e9 0x176c37588190756 0x1c7443a88f1030e 0x14c43b98281058e)) (q (w 0x21d21d5c1cd171a 0x14c43b9871d0502 0xeac0e687d5032a 0xeac48687888757) (w 0x21421d5c7410fe2 0x48a5bac47507a2 0x179602b81eb0bca 0x23c42ed88190cd1))))))) (q (q (q (q (q (q (w 0x14c429787730f92 0x2e36163852d0fce 0x14c02d81e706dd 0x1f5443c861f1236) (w 0x1f9c1b38545083e 0x14c43b987c90a5a 0xdbe2bc86c90a5e 0x7341b78b8d0f11)) (q (w 0xeac36487410fe2 0x1d021b7c7bb17de 0xa4a1d5c76103ba 0x19741638b3912b6) (w 0x2f1a5c6c6650b2e 0x2fc61b78bef8a72 0x2fce02b803f0245 0x224a432c45d10c9))) (q (q (w 0x4ca5fac233045a 0x14ec5e349af935e 0x48a5fcc36f17ef 0x3cc23c818f06fa) (w 0x2fee0ed876086fb 0x10c4084bfd86de 0x2abc152824b0b8a 0x199432d85ed102e)) (q (w 0x227c2a087d5014e 0xa0407c87a90afa 0x2ffc5c18bf297ff 0xb3415f85e30b8a) (w 0x92c05380b70572 0xa9445188f105d2 0x17b42d68597155e 0xa0407c87a90fda)))) (q (q (q (w 0x1d6c0e68ae304f6 0x1dcc5f887c917fa 0x92e3a0836f17f2 0x128a571c281037d) (w 0x12fc3b04b8390f2 0x3dc02a826697e7 0x173c2c985890baa 0x156192831f048e)) (q (w 0x20c22eacbf306dd 0x173c2c480f70e36 0x2fd4192831f048e 0x2ce405b839d031a) (w 0xb1c14282830526 0x1f7c3a081db0eb6 0x7343d487ed0baa 0x19942cb85ff0cba))) (q (q (w 0x1f242a0865b102e 0xdbc125878917e2 0x1d6c49c86ea8bab 0x155452a82b90596) (w 0x197441085250baa 0x92c3c487bb0a82 0x2fec3a045d586de 0x7342ea81bf0eb6)) (q (w 0x92e1b7824b0f12 0x101a15ac2b51211 0x173c454871b06d6 0x1f9c116839d088a) (w 0x149c29d8555086e 0x20843d487ed0a4a 0x150432d88170cba 0x203c15a861286d7))))) (q (q (q (q (w 0x1d6c0e981d9029a 0xb7c506836b037e 0x92c36481cd0ee6 0x91c1748151062e) (w 0x150433285ff063e 0x1f243dd82cb1126 0x1fca0a6c36f17e2 0x17fc1658317053e)) (q (w 0x5341b785410cca 0x2e343ad414d8e82 0x2e0a15ac54111a2 0xad421087d507aa) (w 0x184c2a0866310e2 0x25cc352874100c2 0x127a014c1cd0052 0xb7e43882b590f2))) (q (q (w 0xdae06c84211599 0xdac3ea887913f9 0xa42a0866310e2 0x1eec5f8824b0d92) (w 0xdae0a686eb06de 0x4ba1d5c3ab06dd 0x2ba43ea45d5901e 0x150432d81390842)) (q (w 0x6ac1d5871b8baa 0x3643e4836b0d4a 0x1b240a686eb0052 0x1eec1b78bf10496) (w 0x5360c386ea8053 0x53406c81810e35 0x5944be816a8357 0x6ac01681d903aa)))) (q (q (q (w 0x53406c8181062e 0x117c0ca87d4805b 0x1a92016c14d005a 0x1d0401680690322) (w 0x1f241b787bb0052 0xa612586c917e2 0x26ba016c031046d 0x22044784031901e)) (q (w 0x117c37582cf029b 0x44c468875b07fa 0xc414f81cd14f6 0x4cc21081bb005a) (w 0x20fa018c1bb0842 0xc406786131342 0x1eec21081bb005a 0xa43c4836f17e2))) (q (q (w 0x1a92016c24b0d92 0xc6034887913fa 0x5960d680d90272 0xd8c16682bf159d) (w 0x23c441a84db0de2 0x1fb42ea88790502 0x205c33285970bda 0x3ac3e485410cb6)) (q (w 0x6ac5fb89ca8357 0x6b406c81cd0252 0x1d6c26086eb02ca 0x15043318871024e) (w 0x4ba0b2c7890faa 0x3640d681650062 0x198c26088710dd6 0x1f5409385410eb6)))))) (q (q (q (q (q (w 0xdbc3dd8bf1005a 0xa43c4824b0d92 0x36458140298e82 0x6640598910805b) (w 0xeec2b040318502 0xfc41c80c7111e 0x114c2fa801f0156 0xc7c43a891102ba)) (q (w 0x151c14088d512d2 0xc616582f50062 0x28ba0b2c45f07f9 0x226c1fe41ab88ee) (w 0x7561f6843d089a 0x202125c56f0eb5 0xbec470425d84ba 0xdbe159831486d7))) (q (q (w 0x5721b5c2cb06d5 0x89a1d5c84d0a4a 0x1c07444c184b6 0xf5c1ec8a408adf) (w 0xa2401b830e8bab 0x23f41c2806b085e 0x13fc1e783df0baa 0x15a428f8053099a)) (q (w 0x122c12d81dd0416 0xcec1e4891d060e 0x264c36881b5133a 0x218c303867f04f6) (w 0x188431286270ea2 0x1d2c1f18a9709b2 0x1b642a28743083e 0x1d4c3aa86f30a62)))) (q (q (q (w 0x16cc35785470af6 0x1d0a217c1c50e9a 0x10bc39344cd8a62 0x147c11f84c0885f) (w 0x2be2260c2b30a42 0x19f43a688e50db2 0x1334296881f0a5e 0x111c5ac44cd88fe)) (q (w 0x23b424d46d987c6 0x1c6e4cd83388de7 0x1d460d6899f1615 0x1d323a9c52b0eb1) (w 0x13343ad47558a5e 0x10ba266c7590ea6 0x1d3c3a9875b0a5a 0x2f22217c759099a))) (q (q (w 0x13dc26144cd8a72 0xf2c12e47f386b6 0x16402b858284bb 0x1d3c21e8a448797) (w 0x203c0c786ae901f 0x104062480f8e9e 0xfc420388030042 0x18c4431881707e6)) (q (w 0xf8c23b849b0c66 0x8429e874c8043 0x10f41e785370eb6 0x8608a81510e9e) (w 0x1d0c3a7843d0c31 0x1d2c232880f0042 0x1062998bc88043 0x10da010c0210eb6))))) (q (q (q (q (w 0x1d6c3c880c58a8e 0x10f42ea853308b2 0xb9a203c0211792 0x226419d82b3164e) (w 0x1d14393827b067a 0x65c02d894e88cb 0x1b4423286af123e 0x10f43ce85d508b2)) (q (w 0x12b425484ab0742 0xf8c01083df0d1a 0x86203874b0e9a 0x821d0c19713f1) (w 0x1752010cbc90a72 0x1d6a010c02108ae 0x14ec299874311f6 0x843a7843d079e))) (q (q (w 0x11fc25040219792 0x1e4448f898c880f 0x175422b84590e96 0x1d142a385b3087a) (w 0x1d540108759085e 0x12a412580210eb2 0x92e01087590e9e 0x21f2232c0210ea5)) (q (w 0x10bc3a2824b079e 0x84232875b0a8e 0x92e3fc88a88043 0x3c42a084d312ad) (w 0x11fc3c2442f860e 0x128623f88c088cb 0x158a217c47f085d 0xf4424d41038206)))) (q (q (q (w 0x8425a44ab88f6 0x15f455440218972 0x3744eb44d384fe 0x11ce23988a88bab) (w 0x1a360db827f0121 0x1336266852f0eb1 0x21922d0c47f0b41 0x3c2b746af8afa)) (q (w 0x1b4611580388adf 0x95223ec3d108f9 0x27b41fe4727856e 0x434084860c8e8b) (w 0xacc11c82548e97 0x1aec05986dc8473 0x93c38242558e9a 0x15343ff8103161a))) (q (q (w 0x2a7a2a6c5470902 0x1a45dd474f8342 0xbdc17685868ea7 0x27a40c6896685db) (w 0xa34163897e8eab 0x1e460c8869a8f0b 0x1bd62ca80c10de9 0x1b721adc35b0985)) (q (w 0x16563d6874d0b2a 0x10ce1f284430865 0x164c1a283470ca5 0x8b428186490b8e) (w 0xeec2188249073a 0xc744818a5513ea 0x17dc33a85630ac2 0x176c45885971072)))))))))) (q (q (q (q (q (w 0x213a1a3c2c70a8e 0x158412483bb0862 0x19942ff831d0ac6 0xe744fa865b1072) (w 0xb1c481854714aa 0x2f32218c65d1042 0xabc169459381a6 0x171e05988ac85a7)) (q (w 0x1c5a324c55d1745 0x1926186864909b6 0x153a329c4db124d 0x6cc365454f87be) (w 0x6c02180fe8ff3 0x3e43ed8829054e 0x3fe33285ad0bda 0x127c251843f03c5))) (q (q (w 0x129445441e3872a 0x16f44f787048fb7 0xc7411685548b7b 0x93c43b431d8592) (w 0x195a401c7ff0e0b 0x2fa222ec45708ba 0x37c2c9480f8222 0x86610c826c8b27)) (q (w 0x1302136c41f17c1 0xb3c37a44c18472 0xb4e27082d28deb 0x2dd241fc4e31435) (w 0xd0c07e487586ca 0xd0e07a85e481fb 0x144a2f2c4db0ed5 0xfbc5988b3909da)))) (q (q (q (w 0xfbe1638821069a 0x76c38c821b14b5 0x138443441df83be 0x63416480388437) (w 0x144e2c18b3e8073 0x131a37ec6fd0a81 0x21a60ed8695127a 0xae443ec4ed0e79)) (q (w 0x832434c79f10d2 0x14841ec835d0056 0x9cc27c8b2703ae 0x15c42998a791742) (w 0x14cc4dc85e49133 0xf32456c53708da 0x7f420748d187ae 0x7f628b851f09ee))) (q (q (w 0x8409b891f10c1 0x12b422c81cd03b6 0xd740ad84c90952 0x23440fe83d90026) (w 0x13c028804d056e 0x7ec11380070092 0xba41f681e704ae 0x20d2010c5710ad6)) (q (w 0x1363c285db1032 0x1aca027c28108b2 0x5ac028c1af037e 0x233a0b5c0a30176) (w 0xb8c0a4816b020a 0xa04027815b056e 0x13240e681db1792 0xf7c009835d00f2))))) (q (q (q (q (w 0x2e8453c83d707b2 0xba429b85330bca 0x22b42b8856b0c92 0x1c00783ed1132) (w 0x526027815a801f 0x58a0b5c1c31145 0x5ac05180bb00a2 0xa041f6843d08d2)) (q (w 0x10ac0d7804c80a3 0x4c02883a9096e 0x76c5e482810292 0xd7403c84c9039a) (w 0x130427b827d0e4e 0x1c00785170a3e 0x29e41f1853f080a 0x14dc29985e51742))) (q (q (w 0x15c42b5864905d2 0x22642ae8653115a 0x136c58b400f87da 0x96413e807e80a3) (w 0x1fe1eb83cd0a3e 0x231a026c2810099 0x2f241c8804d009e 0x29e40e681db03ba)) (q (w 0x13602885e51742 0x10f41f88ad10c39 0x1c9c14e815b1792 0xd341ae82070472) (w 0x14402684c90066 0x3c1a586b700fe 0x15ac17486490042 0x157432983e3080a)))) (q (q (w 0x17945d08a790ae2 0xfb444c88ad0a66 0x136c371400f8a6e 0xa041f188150043) (w 0x82026c1470067 0x10f422c816b0182 0x76c5e4804d02b6 0x2e8453c83e3039a)) (w 0x143411385370bca 0x14cc007850b00a2 0x157432983ed1132 0x9b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(7,9408911458006364512341),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1261025489527685125),(16,126454307168284),(18,128450877253388956818538501),(19,15089819494550180372486),(20,139649050722388),(22,1013427027301343385),(23,1491011),(24,38387305775272318627741725),(25,69518990556975564298051637),(26,1062975418221822120),(28,2454434025279855001543575337115670),(29,36573769570976976991363092),(30,10551960982613844508679),(32,140199813128244),(38,77077322954090820999503957),(42,29233154995240032919045565305617155740800626343940),(59,62871706577752443885592712),(61,47522051017484428944849675546773340177),(69,62569032400989367489888392),(74,3468280650071422443539),(76,126033542186047456325828627),(77,6641530511650326749316),(78,93696436884977388666396697),(88,1002816059063645395572853194758),(98,69827109290044),(99,2150165698411241641351949769031684),(100,544949300283736081),(104,815243902068105350),(112,8191327264457945718919),(113,66498779238544706290983045),(115,125908377051269),(118,1396149973036507155),(126,1788117074863382532),(127,933433086857085603257308643353),(129,115465919361883271307444302),(147,8265100717857529208985),(159,3800484194429753286741),(162,1441205211435032624),(165,85771571437601),(166,544968543952085028),(167,119859586490514),(174,19647332235249081641074710),(178,1013428677709635732),(181,27808430166954411213226004),(188,210015244525630),(191,47525620721578902731620965680362438670),(213,4685909894469454888992),(223,544971292596912164),(224,1441221704109490208),(226,136904298913985),(227,262474119626695511910847709250),(231,11363649242107861958661),(232,1315106069726666756),(234,7969952790682306060340),(239,1040457420957458601),(241,7139670653093635900657790280368160),(242,1026919682631049348),(246,124830113842983000930181145),(253,1035927981531652230),(255,462799306899207946952516221462738133770261),(265,1806001728584532012),(267,12886237208),(268,7121222419309793493125),(269,1711473423597650027),(271,103915929854108),(272,436895897461628953),(273,1121476580557750326),(274,2211017883516157902312198535028742),(275,102266259734690),(279,96725429056282854917668884),(283,7969754636150751002757),(284,105016045478050),(293,3813571725788089097428966604677465285943738412),(297,2398355982999265476630),(298,7896017197252722999317),(302,16040190086),(310,1121520016569172125),(336,125357547167876),(341,572023678968537113),(344,126035017979635242799374362),(346,12987651859851130929184),(352,208913383776285),(361,32945590051500394952376348),(363,9408852893622244491421),(367,15828450447202401878048),(368,851279847053607069),(370,1013428127954018461),(374,1751958533525987372),(375,1720444884026400827),(376,421970241705587918949327415115770514030598),(383,1720444882952609847),(384,210015244501051),(389,869299743725289634),(390,1148524020670759074),(391,32039855016569794759639046),(396,4685909891720541683777),(398,14020966714974589665325),(400,4685864843627962171424),(411,77379554359468629844836509),(415,80273342496835),(417,3800277004653611393031),(419,11400659850784634552373),(420,887298196832829572),(426,229254953082957),(427,11953940565911115702276),(429,1062975420772294862),(430,116561924366468),(431,125358017388676),(432,125358554259588),(433,103374594981762691779411975),(437,572007734573269021),(438,3800421137435417001991),(439,1144019321397625006),(440,117661570228361),(441,8191327264457878585478),(442,130307430383788),(444,15827698275141298602004),(446,12988048212902223208473),(451,15053020595190753755202),(453,923326993851793540),(455,932334193106534532),(456,986377388634980484),(457,1022576859608056048777880059908),(458,1585320401457225760),(461,1878068120527716429),(464,544951499508334609),(465,140753461944496),(469,32643395485580735895830550),(480,1153061706366836926),(481,9187469458837173674137),(484,9445602256685983105184),(485,1787965337627672585),(501,1540282755445891091),(503,126038965686454756277919765),(506,614054531171238658752819683381),(508,1031443625974988949),(515,4685909894468985085984),(517,1540278906819895303),(520,6247229765882061438279230744051718),(522,2576140873485902440565880637571116),(535,572023679639543833),(536,113945944431076972180258869),(537,1878052727767605274),(538,7563957791726800871560),(539,67078330220604),(540,14093884482798926438455),(541,143615855595693014157250052100),(554,2150173130585465956269840052797468),(558,9150598491986426708088),(562,1720444884026662977),(565,1747456585514975276),(568,119688342092277903713206338),(569,2150175607069564678944540112306220),(574,193520556695584),(577,9372062948129247862837),(579,14094852773211485651023),(580,38386973855493774786396215),(592,1585336894332993561),(594,193520556679200),(595,69827109330999),(597,1585336894333091919),(599,1148524019999588512),(606,15053034108739421585474),(608,1153035866635477154),(614,14429880372),(617,1071986468787331217),(623,16711442486),(626,227056332455986),(628,69825498456117),(629,1860043276791988246),(634,1639370194458083372),(637,106115020071065),(641,1648378493358686254),(647,1144045712428351662),(649,56494339966751504211291841659926528004),(660,11806353092076257116189),(677,208914457518133),(678,7748194937405214353991784328568876),(679,9445746397716004708497),(684,114857398668308987412971580),(687,1153027620231053345),(690,15237582629114357727294),(695,810733705035423879),(703,1751936540138848260),(704,1396185707164516377),(705,1787965337157812228),(706,414377898989232148),(707,1751958533056086060),(708,1823994134176776196),(709,1842008532686258180),(710,38387195238940657437827097),(711,1878051626175340564),(712,38386973855493776128655380),(713,959366236432547864),(714,7896161325635206823986),(715,3547445),(716,3800443658184345960468),(717,3547409),(718,119687567288493311217205314),(719,1540282755446136851),(720,1585336894333091865),(723,19647332235236435579551764),(725,3514649),(726,3547417),(729,16711950489),(730,3547421),(731,3383583),(732,3514655),(733,3547423),(734,421971238930843197004938043762489885597740),(735,3252517),(737,423386195876323335),(738,30830043577577798159613956),(739,10330415388002196004872),(740,12986944728737795022865),(741,1783483730447679532),(742,1878068121400131634),(743,1819512527466643500),(744,1842030525603495980),(746,972894627769163909),(747,10330568524683177787400),(748,11252991316006586122306),(750,1589821250023628820),(751,13909259409475521249300),(753,3456759802610970293228846808983953707041439748),(754,126456051998774),(756,3137847),(758,3547447),(759,869295345141883030),(760,208913383784507),(761,80273342496875),(764,19647332235236435579535368),(767,3547457),(768,1335320),(770,3449161),(771,3481929),(772,1585320401323089945),(773,1026900988382969956),(774,954843394345042004),(775,14610298737421724516418),(776,864771401797632064),(777,1143994578694602878),(779,1878054376632254524),(780,941322147619110967),(781,1153052361792815276),(783,436896997308571656),(785,208915732987996),(787,3514711),(789,963850593599782998),(790,1400655222267109405),(791,819735405523927094),(795,29319845686888028388589600),(796,1035908187637710950),(798,684627416702812184),(799,990910129817165977),(804,1148524020670759033),(806,1008886589873487968),(808,117108928356404),(809,10939777145),(810,657604719426961424),(811,1117012568181407864),(812,7268841412844082880644),(815,3121529),(816,15237582613718174720022),(819,9150409303414520447096),(820,124833028320454756947910681),(822,18135842874288826065534996),(823,572004987136565301),(824,3121273),(827,1387138925356883988),(828,8523538487),(835,549492485215731741),(836,69824827285557),(838,7674714813513627435144),(841,11806488200064943972400),(842,125906229469332),(848,1720444882952773703),(852,38386973864499874327928857),(853,14647097636781151133702),(855,8302007727800557510816),(858,67),(866,8412706208291128705156),(869,9408852909568585629841),(870,544971293200973856),(872,164714279199478351238307587385444461125654),(875,11806353092076257058841),(876,53332153114649),(883,2251609936497299083896645445173292),(886,3579060210200169848857),(888,15237433991081509568534),(889,4501442454832206708796),(890,5704687645),(892,762601289780547599211818008582),(894,69827109249089),(895,1153061708178972848),(896,15839568035),(897,15089733919008555704326),(898,1720444882952642607),(900,1540287703248683030),(902,7969808679346279424133),(903,1711434934784630829),(904,1071983718934298758),(905,1026900988382969959),(906,7969961813278951940243),(908,1031430430090764457),(909,633883637795466583818462560413),(910,139650191073343),(911,8301994206003068993669),(913,544971292596895776),(919,1396163717603188789),(926,208915732987964),(930,8117526740524746850328),(931,117110136406169),(932,99517144924293),(933,7822243730107432730708),(935,549492487161913373),(936,77380661164105355031191705),(937,92919873872017),(938,4685765755087962161160),(939,12987079838376689066064),(943,1697926886695034945),(944,139653278580857),(951,75263897394257518451523737),(955,125356540370998),(965,1031423831812808851),(966,125358553636948),(968,1008885487811174433),(969,761198507113644167),(970,9445746397716005191887),(972,125359358943328),(974,125356406153268),(975,125906699329705),(976,7969952812676565639318),(977,3210116310531607797785),(979,1116972980930379896),(981,66524816007197),(987,4685896380920317272089),(994,972894623742074901),(1000,871587168318274488559465005088),(1005,58488181990141856815126896510853546016),(1009,103367843486942513972305945),(1013,1711434935388610605),(1015,17614096554156082120614521895129235460),(1017,1031444175731146957),(1018,15089819494548301324294),(1019,1540287703718486098),(1020,9408852909568585605265),(1021,29319919473846178935898120),(1022,136904298733721),(1023,210015244501054),(1024,210015244501047),(1025,210015244501039),(1026,14021056779272367808580),(1027,1261043631469543441),(1028,28412966809682178847457300),(1029,28412966809682178847457288),(1030,19647332181193240051105812),(1031,824242854582845526),(1032,1540284404713701401),(1033,11363577188362450542617),(1035,3383639),(1036,3383607),(1037,18740379584583234373206036),(1038,382841706145816601),(1039,210015244525623),(1040,3416445),(1041,3984933619668022165536),(1042,4501491996077509541920),(1043,4501460470880117825568),(1044,10330568524683647590420),(1045,26297162157915840696205332),(1046,13023973324872827199510),(1047,12655038443398636167190),(1048,1540282755446104086),(1049,1396149973036736534),(1050,1396163717401862197),(1051,1531277205459083284),(1052,3383679),(1053,29319919527918515348176916),(1054,572007736049909820),(1055,4095636594410358423596),(1056,69824827531319),(1057,31133049881308641494245398),(1058,3137913),(1059,3137657),(1060,38387453493357689371549721),(1061,869296994543542434),(1062,4501491978483175751712),(1063,274854729019115366590001463342),(1064,29319919505397767626555414),(1065,38387896273767753061204000),(1066,1724931989905735712),(1067,1544781406935744532),(1068,3468379745758919294996),(1069,77077323035185857238147225),(1070,3121461),(1071,4685855833679592857625),(1073,3416405),(1074,9445746394417000456352),(1075,15200554017583746646048),(1076,940937197000980282611969204306),(1077,2891897),(1078,12654903335411828523040),(1079,29319919527919614859722784),(1080,3514721),(1081,1589806406750928928),(1082,436896997912608790),(1083,210015244632158),(1084,139652338819167),(1085,115465033918161135642271766),(1086,208923115118652),(1087,3407993),(1088,2531449),(1089,2793593),(1090,544983389372465174),(1091,544983389372448788),(1092,210015244632126),(1093,14093884496543895789647),(1094,572023679438299191),(1095,1720444882952658999),(1096,3137857),(1097,544971293066657824),(1098,544971293200875552),(1099,38386973832963681350451225),(1101,689132662241525788),(1102,3579091735399373381661),(1103,544965795038658580),(1104,1153027620096778400),(1106,16711139414),(1107,9150274193224595308596),(1108,262470492037476332793191841836),(1109,1153027620231151785),(1110,1148540508646858837),(1111,13909236891477518524436),(1112,3416373),(1113,120960574849045),(1114,3984933613069609992221),(1115,544953148775776276),(1116,1441187619047645213),(1117,3514709),(1118,7895931627206777421888),(1119,106114214822024),(1120,1585320401457250329),(1121,1720444883154198590),(1122,15384967400829514850324),(1124,869294245496037512),(1125,1153027620230996128),(1126,42539210835689464898702162003615252512),(1129,1540300898461999129),(1130,38385793119740276106379296),(1131,188022595969049),(1132,169882734526524),(1133,1711437683899146269),(1134,11437553318590417354790),(1135,1855518784765788192),(1137,7969714102104837128325),(1138,3449175),(1139,4686022481711024578585),(1140,15385039467769401614361),(1141,572008835897081916),(1143,4501442453731889610784),(1144,1387141674270367780),(1145,1441221704109432857),(1146,11806488200064608370720),(1147,1396149973036736550),(1148,56826403581734853130793640006887981060),(1149,572010485164671031),(1151,11437553318590417379366),(1152,12544222866021097578525),(1153,208915732856892),(1154,1022608292601824830011772166169),(1155,9187347844051626074265),(1157,9445602257235134111805),(1158,136903493427353),(1159,136354744500320),(1160,19647332235247982129446932),(1161,4501442454829589045273),(1162,1544788004811014176),(1163,3468379737512246435893),(1164,14905446628856175190060),(1165,28412966809694825110355993),(1166,1153027619224346784),(1168,8449347443174247407636),(1169,414377899324776473),(1170,130855843790957),(1172,762659319474357768217977626628),(1173,4685855845774556110868),(1174,544994934714441748),(1175,869298644079460514),(1176,1143993478645817425),(1177,18135916674775919785852948),(1178,126458870571104),(1179,4685855830930679398425),(1181,92368640614409),(1183,26297272838395678129823769),(1184,314465182133603519358027694100),(1185,27808430103891370167140360),(1186,15237433991081979469849),(1187,26297272838392927807021076),(1188,1932097572764819485),(1189,1585320401456832537),(1190,1261037034668236822),(1192,1396146124410372121),(1193,1396151622304055321),(1194,12618144956902162473030),(1196,1396146124611698710),(1197,118761550749717),(1198,99140034735140114388271112),(1199,1261043631469543432),(1200,1855536379099062297),(1201,125908376912005),(1202,1540278906014556182),(1204,4685887361626099081248),(1205,92919739514929),(1206,1144031964371361887),(1207,1396151622304178214),(1208,752170963269247026),(1210,69825498357789),(1211,1585320401457348685),(1212,572004986935361601),(1213,3800466178931396591681),(1216,1540298698834763846),(1217,1585320400987529281),(1218,26296424243129542303227924),(1219,15369609379),(1220,1441187618107924505),(1221,4237560835869742099448911441112741049941508102),(1223,32947139744644019507281964),(1224,1531271707766267924),(1226,77380661164111952100982929),(1227,1261055728781828104),(1228,3468402264857574031380),(1229,869298643609600157),(1230,77379554359460933263442077),(1233,210015244443703),(1234,56826646987983072070380302455355416580),(1235,77378373722800370482413725),(1236,9445746397715736682656),(1237,9445746394417134690464),(1238,77379554476576516559077533),(1240,32040297616812779986280454),(1241,16711950552),(1242,68009752068149049088393352),(1243,8301904128514842706080),(1245,77378373745326065200660625),(1246,972894630655205529),(1247,572007736049893431),(1248,1441221704109490201),(1249,210015244443710),(1250,572007736049934396),(1251,864795044049420444),(1252,549505681502937148),(1253,117659959222405),(1254,544953148775776264),(1255,8301827554674377588872),(1256,572004987136647190),(1257,9445746396616224137249),(1258,1531270608053510173),(1260,972894628239057029),(1261,210015244443713),(1262,572023677492002848),(1263,819740898450972726),(1264,14094708658023879335961),(1265,4685909895569302077472),(1266,959366238110498973),(1267,1711437683563700277),(1269,27808430076882417256439828),(1270,977398225181523992),(1272,1396149973036711961),(1273,1711434934784532525),(1275,1720444884831576111),(1277,1720444882952527919),(1278,193520556818449),(1279,1396146124343336982),(1280,114859759193963849583009824),(1281,208913383825467),(1282,1153061707843240112),(1283,115465402853049207104331808),(1284,1441221704109482016),(1285,108312969494662),(1286,175926223003680),(1287,614085967227608350223638904980),(1288,990909029164687517),(1289,1540300897656692758),(1290,1878068120661958733),(1291,1153027619291398207),(1292,269902968788186869195566759980),(1294,1878051625705553965),(1295,140754200305877),(1296,981902380337037398),(1297,1116978477548445757),(1298,117110941851805),(1299,1445725307562344510),(1300,170982581739575),(1301,1026939476591673476),(1302,16710942774),(1304,572010485164507168),(1305,122408425186410819356295234),(1306,13909236889828251287559),(1307,1585320401457291296),(1308,106115355779234),(1309,117108927635517),(1310,869294244891959444),(1311,1121515609998917656),(1313,1531270608053313561),(1315,9150292209824074612856),(1316,1396151622304153625),(1317,130307430326404),(1318,569507430690105025281710424198),(1319,127005807853622),(1320,208923114831932),(1321,2211045120615058287353740191547438),(1322,1711434935858372661),(1323,16711876801),(1324,1585320401456799761),(1325,106114214838436),(1326,136903425769556),(1327,7969961814378463568020),(1328,544983388030165045),(1329,29319919527919614859411478),(1330,1697924136976261173),(1331,4685909895567288737821),(1332,3579091739247731245088),(1333,210015244501057),(1334,1860038328989687830),(1335,1724914395572043808),(1336,6198795139783477764230),(1337,16711139382),(1338,1540284404713824311),(1339,1540300897388240951),(1340,15436415097),(1341,972865490711117959),(1342,29319919527919613383016470),(1343,756691059329900678),(1344,1396220893684228149),(1345,1585320401457348677),(1346,16711483478),(1347,1540287703718486038),(1348,38387896215219308503482400),(1349,16711139430),(1350,10810269458237556883522),(1351,210022761750655),(1352,29319919527921814218211350),(1353,436899197472735254),(1354,69827109437502),(1355,12617964804669589348377),(1356,1441187618913443865),(1357,262470492037476332790507159556),(1358,4686022490505305563183),(1360,125906229338245),(1361,954848886466486293),(1362,77379554481079565961142425),(1363,8264902537481343279200),(1365,544969643463712790),(1366,1387141674270367764),(1367,11437373172956055117849),(1368,120960776315013),(1369,4685909874124798509078),(1370,7969754636151019479173),(1371,12986944727638283100185),(1372,125908309942436),(1373,1540282755446358041),(1374,9445746381771072995481),(1375,1720444884026662999),(1376,1540300897388216345),(1377,10330613566177009647636),(1378,2251609936497483573855380341899308),(1379,12544222866020157857817),(1380,3579082729299630284829),(1381,103670074941846170930438166),(1383,262474118261451783627883208710),(1385,232759023736076107084845989908),(1386,972865490711109768),(1387,1261023840260243473),(1388,1261021640901402632),(1389,7748194942240954458372908090081324),(1390,66526292500535),(1391,1261021641035620360),(1392,1031427680908943508),(1393,544971292731154468),(1394,7969952794534355206277),(1395,69827109249079),(1397,1396220891536703513),(1398,1396207702229049369),(1399,26297272838392929216364569),(1400,544988887064780855),(1401,1396185707164639257),(1402,15385134050510213890067),(1403,1950128461331210265),(1405,1860038328989442086),(1406,77379554490085665703985309),(1407,15237582618667923464254),(1408,11843381709105365966910),(1410,105011884269678),(1411,123156577378391),(1412,14093884496544365289527),(1413,77378373691277921869865113),(1414,1720444882952626235),(1415,1783483730917580844),(1416,77380624270589712572579864),(1417,188022327492615),(1418,1261055728781828116),(1420,77077212224100530763669666),(1421,1013416031178530973),(1422,77380661164108104280064160),(1423,58337644489923968843964578),(1424,77380661164111952570761376),(1425,15369347241),(1426,69519950026403262925840521),(1428,633894518238582130567208517792),(1429,119860593524904),(1430,1261055727976554521),(1431,77378373722800370482389145),(1433,1387176309222187044),(1434,435612606965043340591911241923478046261254),(1435,92369446248509),(1436,1878051626175340580),(1437,77077322904560024413290656),(1438,66497856775238581576958099),(1440,1387144423049437204),(1441,11363685274753373192237),(1442,1013416031312691357),(1443,115464222261428487545389103),(1444,1031440875518337193),(1445,10939957300),(1446,9150287705672744869909),(1447,9187491944945446731924),(1448,9150598491985956544632),(1449,9150404785519161172053),(1450,9445746396616224669841),(1451,38386973832974677137874966),(1453,9150337241971252297848),(1454,1116971880478351369),(1455,1261023840260243464),(1456,1873531533537984534),(1457,14093884496541143916583),(1458,125908309942441),(1459,9408956494009484279928),(1460,1950106470964240409),(1461,1540287703919812690),(1462,1261021641035644935),(1463,9371648620261259255829),(1464,572004986129932341),(1465,71946493676246669305866396131615981574),(1467,262471398990104467996261335084),(1468,12953395363),(1469,1153027620096835617),(1470,12986944728738600452113),(1471,4464535452037144829977),(1472,12618716914054838526007),(1474,8264843959344669401113),(1475,544983388029919252),(1476,10367493555622657843225),(1477,1261043631469527057),(1479,1116976278525190177),(1480,136354743648359),(1481,136354878750840),(1482,77379554476576516559511712),(1483,756690509506453525),(1484,702645111263600673),(1485,15302197369),(1486,1144040764491153529),(1487,126459139350649),(1488,15436906617),(1489,15503483006),(1490,1261055726365909000),(1491,1153048512159940783),(1492,84633957822841707158511636),(1493,38386863053417298377572372),(1494,125358352932996),(1495,139650796011693),(1496,140754200207513),(1497,26296350433634148407255060),(1498,1035951066040688711),(1499,3468379734762796032020),(1500,12618969118932505993271),(1502,1144000075715584033),(1503,990909029164687513),(1504,125357211459648),(1505,125354795540508),(1506,126456723087424),(1507,139653412798585),(1508,126455917781044),(1509,126454038732824),(1511,15302156409),(1512,25388475337674377253666820),(1513,1697926882198462489),(1514,3910970979345934680080),(1515,1715941281379090457),(1516,7181353014),(1517,4686022493254755721241),(1518,16711950551),(1519,1013430876867567812),(1520,1013428677709955229),(1521,1035908187637710949),(1522,1144050652847726647),(1523,7896021699202881994838),(1525,7895967656007152246870),(1526,139654688702590),(1527,139652406165625),(1530,544995482657988640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722620,get4 s2722620 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722620 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac28880071499 0x13426484c506ba 0x14cc5d08a790a6e 0x3e007850d07da) (w 0x1a540d780331791 0x12dc258842b025a 0x14dc2f284050a7e 0x3c5d0857107b2)) (q (w 0xfb4456853314f2 0x2f24060816a8057 0x8426381cd03b6 0xac21e8461074a) (w 0x2e842f2800f09ee 0xf8c29b853314f2 0x13940e385cc801f 0xce29d87728057))) (q (q (w 0x13d2026c53b0e51 0x31c323862313e6 0x151c06180af004e 0x2c6c4ed877e804f) (w 0x150432d88391736 0x1e7426e800f0ec2 0x15fc119846a809f 0x2fc0568623086e)) (q (w 0x1974410854708a2 0x13c37040518a82 0x2854410802700a2 0x20e424385470cba) (w 0x1d842a0865b102e 0x1e5c3ec83e3001e 0x25c187404f89ba 0xddc22188850056)))) (q (q (q (w 0x218c1f1888707e6 0x40a015c4dd142a 0x14632783870902 0x14401587f5009d) (w 0x121c26e87d90f2e 0x196c41c83e3102e 0x151c2a0865d142a 0x13e00784cb0ec2)) (q (w 0x102c03fc53b0eed 0x150432d8817009e 0xf8c589404f87c6 0x25e2a0865b102e) (w 0xaa056c53b0ed9 0x151c32e88870682 0x196c41c8817090e 0x142015c3e30a82))) (q (q (w 0xac29d802f0fea 0x205c24384cb015a 0x28541f1865b1072 0x1462a0865d0a8e) (w 0x12d41c3857d0f05 0xfc40c087f5087a 0x11b424089cd0242 0x24145bf837f06ee)) (q (w 0x14456e8a9701f2 0xf8c2a38487142a 0xfb408a842b012e 0x218c33285ad080a) (w 0x196c41c88170cba 0x144a028c53f0a82 0xd941bb80b90152 0x14ec3b98a97115e))))) (q (q (q (q (w 0x205c02887ed0f52 0x150432e865b10c6 0x14604b800f07c6 0x9ec19d8a810eb5) (w 0x2a62be81bb03be 0xfb45b2872f0eb5 0x1d042a086650bda 0x14ec3b980a90f12)) (q (w 0x19942f686c90e82 0x3c02780510a82 0x14ec5b287428153 0x2b40158027009a) (w 0x12fc26583ed1082 0x205c24388210d6a 0x28541f1865b1072 0x2a42a0865d0a8e))) (q (q (w 0x9e0278051012e 0x3c0138841178d 0x2d144ed87808057 0x1b8c38b865b1072) (w 0x17944348bc90dea 0x208453c88630056 0xf8c5d085410cba 0x9c26d800f178e)) (q (w 0x9e10a89c6801f 0xae4ed88911381 0x22aa027c57716a9 0x4ac46485730c92) (w 0xbd45378b0880a3 0x289c0e040978332 0x1a82056c2fb0153 0xecc43b40af876e)))) (q (q (q (w 0x64436640b9876a 0x215c38440bf858e 0x212c10240c387c6 0x1272081c1db0e32) (w 0x205c319895506f6 0x4ae23b861510c6 0xddc1c0886d12a9 0x11dc1f1812b07e2)) (q (w 0x4b62b98a048257 0xfcc1f283e7061d 0xeb41ba414987ee 0x11dc401415b8482) (w 0x106020875882d7 0x5720e1c4770f6d 0xa8a0e3c2bd050e 0x7f640c881712ca))) (q (q (w 0x14ac3a186790eb5 0x11fc54442078a62 0x9062a382fb032a 0x684165844d0c6d) (w 0x11bc1f4886e856f 0x81c266874c857b 0xb8e2268ab6840f 0x81c3ac853b1791)) (q (w 0xd061e884a2861f 0x2daa1a5c0f30819 0xe5c2a94375902e 0xaa21bbc44b0936) (w 0x19f42f688e51062 0x11dc446437f8d02 0xe962b988ca872f 0x1063ad82070081)))))) (q (q (q (q (q (w 0x1d32096c27b0259 0x3c401c43a98cf2 0x1240fd40399532 0x75c102820d075b) (w 0xea43a143b384e6 0x2f2429c8041061e 0x2db2020c2070eb2 0x13f458240f581ea)) (q (w 0x1ef44a486dc840f 0xea60668298861f 0xede3e4887913c5 0xc340e980510529) (w 0x604174870b076e 0x1b7418b88bd089a 0xf542034051835a 0x1f1c2988765114a))) (q (q (w 0x1b7434c844d00a2 0x6040d681b7117a 0x14618b88ab1142 0xc3c28c867314a1) (w 0x1f2458c850d08da 0x49c22687ad1462 0x6040dd88bd0652 0x1b7415c827b062e)) (q (w 0x144385892f05ba 0x9ec594861a861f 0xc3c19d825b05b6 0x9ec3858051125e) (w 0x15e426e87c680a3 0x2fac106405180a2 0x1efc3c581db061f 0x16f2028c27b00a2)))) (q (q (q (w 0x5c450489dd09b6 0x17fc18e85ed152a 0x197441085470cca 0x196c41c87ff091a) (w 0x22a20b8c2fb0a82 0x149c143824d0736 0x2a540b882a3054e 0x19942ff831d0bda)) (q (w 0x123432e88210a8e 0x196c41c87ff090a 0x2b120b8c2fb0a82 0xc041ca84a30456) (w 0x70423289fb1186 0x198c2ff883910e2 0x65444a86650cb6 0x125c4d441c185f6))) (q (q (w 0xede25780408653 0x1021e6c49110b5 0x1c6402043e7925e 0x19942ff803887d3) (w 0x95455640398a82 0x1c2c497899b0082 0x288212ac2b9022a 0x2882205c491092e)) (q (w 0x12d425c845707ae 0x104c5ca43d790ca 0xa561fc8294881f 0xfe622684470db5) (w 0x572232c8811025 0x69c56584771062 0x11ae255814888d3 0x299a240c1290ba9))))) (q (q (q (q (w 0x1f8a243c47f060e 0x2ec4cc449189a2 0x12a65148af2892f 0x1eb2256c4510da5) (w 0x12be0c08765126e 0x12d225bcbd30a81 0x2002266c1b508be 0x40a268caf30bd2)) (q (w 0xa1457a44e5963e 0x142e42389c2850b 0x1eea288c0bb0bbd 0x1b6a289c7c9001e) (w 0xab22bfc6dd001e 0x1eca023c049008e 0x26d22dec7c1001e 0xd436245cd84fe))) (q (q (w 0x2894020403593b2 0x1396272879e8bbf 0x14ec3928b9d0e82 0x105622584148bd3) (w 0x20da31bc0b70fdd 0x149452a46478176 0x1a862a38bda8c9f 0x12ea35bc9150819)) (q (w 0x193c14743db87b6 0x1b1615c8a308c9f 0x1b3633e88e50819 0xaa38bc85d1205) (w 0x6345d54719858e 0x1d0e02d87fa8e4f 0xa723a6c9750db9 0xb3c45a475981a6)))) (q (q (q (w 0x1040728a3c8eb7 0x20842fe8a008f0b 0x1e5e16485a50b56 0x10320e3c2eb038d) (w 0x1bca083c10706d2 0x295a175c43f0a92 0x7fc41b4369883a 0x19ec163886316ae)) (q (w 0xa7c01784390912 0x2a220ffc44707c6 0x10e623f83070312 0x57214cc2990081) (w 0xb1c1798195020a 0xae430b46f38502 0x1ede59b872a8f3b 0x1f663bd82cb0db9))) (q (q (w 0xf6a3f7c1fd0b45 0x3c44af43db8366 0x11bc2208a908feb 0x11be15d89b08883) (w 0x2dea3fdc2210f59 0xbcc12948138572 0xb345a18554902b 0x94e17a82529063)) (q (w 0x211e14082f51221 0xfc61f1844707e1 0x2caa1edc46107b5 0xb740204857891e) (w 0x1ca433c8a8485bb 0x216e29587410a62 0x60c05982cf1265 0x16242e0892890c3))))))) (q (q (q (q (q (q (w 0x21b629a874090d3 0x160c20884ef0c1d 0x152405580bd146a 0x10dc556855b0a46) (w 0x165c14082cf143a 0x152632e88210cca 0x152421b83b11301 0xec632d8817059e)) (q (w 0x1de0d8827f00ed 0x220602c80b70241 0x1cfc442c53314f1 0x1d02443c74110b6) (w 0x10cc4544885910a 0x8cc184816f0172 0x10dc24f849b06ee 0x111c2a386230ffe))) (q (q (w 0x198c438865d1042 0x150432d88390602 0x2c34454443388fe 0x1ccc4b6816b06ee) (w 0x20e42ae873b0e5a 0x8cc33188710cb6 0x19744108553086e 0x151c42d873f0a82)) (q (w 0x14e453c449f910e 0x70623f81c0911b 0x224639c852d0e7d 0x10244cc1870061) (w 0x216c39f42e585ca 0xe617980389143 0x29c2072c0e50081 0x4cc09c8a7b0216)))) (q (q (q (w 0x10fc15e48a3836e 0xd0623a8340857b 0x149c14182470495 0x8bc21f86d7064a) (w 0x163c40b85fd051e 0x16942d185ab1162 0x102117c1a7058e 0xb1c2c240d781ae)) (q (w 0x8bc225858e8497 0x29a443742838b4a 0x69c11781248b1f 0x18141ab8384824b) (w 0x2cca117c63509b2 0x2fd41928a550452 0x74c02043578586 0xa5e14b804083a7))) (q (q (w 0x10214dc29b0081 0xb6c02042d585aa 0x37e06f804085b7 0x3a214ec29d0081) (w 0x33402040e98516 0x34e0698040819b 0x10206dc0db0081 0xa2c17341d983b2)) (q (w 0xb6616c804085cf 0x1020edc1db0081 0xa2c0f241e183c2 0xb86170804083cb) (w 0x87a302c9bd0081 0x1a54020421f8516 0x1a5650880408c6b 0x10236bc9e50081))))) (q (q (q (q (w 0x2b8402040d181a2 0x1d1e3a38040915b 0x10231fc63f0081 0x49c020478b8f16) (w 0x1c5638a8040824f 0x102386c70d0081 0x13ec02048af9542 0x1e7e3cf804089f7)) (q (w 0x10245acb3b0081 0x26dc02048c7963a 0x233e58d80409193 0x102468cab90081) (w 0x2d2402048e196ca 0x39e073804091db 0x10204dc28b0135 0xa2c10d48fd977e))) (q (q (w 0x77e0ef80408437 0x1022cac28b0b29 0xa2c2b745938b26 0x40e08180408adf) (w 0x1023a4c7490081 0x2f9c02044e589ca 0x1460288040920b 0x1022f4c5e90081)) (q (w 0x1d640204295852a 0xd614580348eb3 0x22da020c3a90081 0xa2e3e3876501e2) (w 0xea63dc852d0f65 0x1fc240ac1051029 0xa2a45bc7c716a6 0x1f0205ac183016a)))) (q (q (q (w 0x242629d828b89b6 0x6ec35d853f016a 0x2d60da857f0f5a 0x262a488c4dd0f7d) (w 0xae407d81010776 0xcf441985610ffe 0x15f4465827b05d2 0x165416b85130a8e)) (q (w 0x1c2c3e180510502 0x17b43b280b50f1e 0x197441086650b2e 0x3ee2a0865b1072) (w 0x199407d8af70d75 0x322080c7650a82 0xce413c869901e2 0x404289857515d6))) (q (q (w 0xa0423280bb0572 0x19942f68765016a 0x3ec35d87ad0a82 0x290c467857e8193) (w 0x17b43b282a30a4e 0x150432e88630cca 0x32407d86bb0f5a 0x22d42898765060e)) (q (w 0x3c438580b50192 0x1ccc3b280fb0d76 0x15fc4d387328193 0x3242be88c90dea) (w 0x2d638587ad016a 0xe82064c05b0b8d 0x6d434c86dd01e2 0x3ee4848765037a)))))) (q (q (q (q (q (w 0xa1c1ce8a530f7d 0x155c081848d090a 0x2bcc39e880113e2 0xc4c12b87c90a8e) (w 0x208441c82550486 0x197432d85ed0b2e 0xba415c85410cca 0x1f0c07d833b067a)) (q (w 0x1d942be878f0e16 0x1f2207dc27b1212 0x11b420588390ffe 0x1abc1eb82e90cb6) (w 0x6ec21088cb0a82 0x1aea080c57d016a 0x3ee399810101f6 0x40622685490a81))) (q (q (w 0x40423a83b10935 0x10dc33184e710e2 0xa7c017844d0a82 0xb6414e4101859e) (w 0x59621081648487 0x193a12ac5230e9d 0x1b1a12bc8b11042 0x2b6a13cc7f10e4e)) (q (w 0x6dc1db42878a8e 0xe862bf86e885af 0x29c21d8c0510e65 0x4e453d810900d2) (w 0xdec42c43d7941e 0x111c1f1883b0702 0x195455a868a8703 0x3ac0848a630326)))) (q (q (q (w 0x6b40998a7b07ae 0x821ebc479080a 0x14dc2f4440b8a76 0xf8c44e81890256) (w 0x1b02095c44708f2 0x109c20583d70a76 0xe04051812b080a 0xf8c36c8479088e)) (q (w 0x4ae26d83ed001e 0x4ac1c0c53b0f99 0x1dca095c4db001e 0x17943b385330866) (w 0x3c095802f0eda 0xf5e29d87e48257 0x218c3188a8307e1 0xf8c3fb8621102e))) (q (q (w 0xfc623c83d7088e 0xfc43e987211689 0x205c3fb83d687e3 0x1ba41f189d50c2a) (w 0x14dc3f843f187e2 0xfc61f8848b0817 0x1c84272853b1725 0x4ac3b883f10e7e)) (q (w 0x4ac29e87c68257 0x13643f2412b8ee2 0xc442b9833a87e3 0x5b40b782a28623) (w 0x834592820482db 0x2dcc16189b082df 0x572151c5970df2 0x13d20aec281058a))))) (q (q (q (q (w 0xb1c2ab8a55073a 0x139650388a888cb 0x1f02289c5b30f8d 0x9022a4c52d09b2) (w 0x1dea2b0c7ad088e 0x15fe28987bd0482 0x15fc0ea84470f59 0x1f1c28985430f7a)) (q (w 0x1dec28987bd09d2 0x144c27487bc83ab 0x238426c87be8a87 0x1f040ea85431762) (w 0x7563bd87c70a5a 0x7542a1c52b0f91 0x15243e341d58f8e 0x130422386188a93))) (q (q (w 0x295c465833d147e 0x454385827b0af2 0x22940ea85130f7a 0x15fe3e385310eca) (w 0x21e41838a6700a1 0x1d942bf81ad0dba 0x75429888a50a56 0x1ccc28987bd0f8e)) (q (w 0xb1c1f7861683ab 0x2c82125c4470496 0xfbe38587330ae6 0x8ec39986ff02dd) (w 0xfbc1958327047e 0x75414f86490626 0xc9e39987c9074a 0xe9615c879f0e65)))) (q (q (q (w 0x4e20e0c1c10a81 0x35c36e43ef81ae 0x144e0c08187025e 0x144c1d2889303a9) (w 0x76c4b5878b17d6 0xa6a1d2c78b17d6 0x2fac1d28793120a 0xe9639981db0f16)) (q (w 0x76c3c5884b061d 0x1dec385873307d2 0x24240ea430f874a 0x1d942ae832687d3) (w 0xf3c276875a8a27 0x15cc09686ff0aff 0x1efa096c05104f6 0x15fc28f459589ae))) (q (q (w 0x22f40c085730a32 0x14413d81ad0dba 0xae40a6457f8ef6 0x5bc32481cd1156) (w 0x14413d85730766 0x1b74096876503aa 0x16542898181035a 0x4b43e0857f0a1a)) (q (w 0x22f40d686dd0e66 0x7541f485130302 0x141414540518ef6 0x192443887d0825b) (w 0x13e41e787bd0cc6 0x146428f80fb0a82 0x15cc463818104f6 0x23020a6c9110e16)))))))) (q (q (q (q (q (q (q (w 0x15ac236851f079e 0x198c2f6887115d6 0x53414085410cca 0x9ec09680fb0f7a) (w 0x1aec3b2877b0ae6 0x146484873300a2 0x146028852b0f8d 0x1d92096c6710c45)) (q (w 0xa6a0a6c0f301e2 0x15d425c40d381a6 0x11dc43d416f96ce 0x2aea1d9c839102e) (w 0xfa611685550a46 0x2c41f48a0d0b9d 0xb2c18f85c3048e 0x1cb439d81991312))) (q (q (w 0x208433285ad0bfe 0x196c40b83eb0cba 0x24ec5d240b18a82 0x9fc0de833a87d3) (w 0x15f43ff82e907d2 0x1cd4058872b110e 0x20e433285ad1296 0x150433188710cb6)) (q (w 0x13b421e80348163 0xb3c13b873d086e 0x268c39488c90676 0x10840dd857d0d5e) (w 0x1ab432e88210dde 0xba42a386cf0162 0x20e439588870ffe 0x153201ac5410cb6)))) (q (q (q (w 0x10dc24f82d109b6 0xd439a844d0956 0x1b3c39d88870a8e 0x21c432d8839080a) (w 0x221201ac5410cc6 0x115201ac0350dfa 0x2b5a058c485091a 0x14cc3a0427781e6)) (q (w 0xd45a2872887d3 0x1bbc443848b0cf2 0x150201ac88d0e66 0x151c01a872b0ebe) (w 0xd6442888d0e66 0x1ce222ac3d50b91 0x207c39484db0a76 0x150432d8839110e))) (q (q (w 0xd601a8735093f 0x10fc1168a0909c9 0x69c5a388930896 0x151c163890314aa) (w 0x196c41c86650bfe 0x13962a0866310e2 0x161c51987051185 0x12ac32086451432)) (q (w 0xc02255c55109ea 0x14bc39f430188fe 0xd601a88a089eb 0x576179810502b9) (w 0x13e64ed82fb14dd 0x12d44d583d910ad 0x15f40dd841b154a 0x216c26d873e8a27))))) (q (q (q (q (w 0x1cb439d84328a33 0xd4398885b0e7e 0xabc11984aa8a9b 0x2724223812d06ee) (w 0x1cfa255c5470ffe 0x1ca22a8c52f14f2 0x2ec5c540398072 0x20e44f0804c8ad7)) (q (w 0x1504332865b0bda 0x14b439f86ad110e 0x29aa026c5190e72 0x1cac2a0865b1072) (w 0x1cc400787330a26 0x1ce4296873f006a 0x1cd2026c04d0a32 0x21fa026c04d0a9a))) (q (q (w 0x1341f4424b8496 0x23c2026c5190e72 0x43c09743e98452 0xeec177405d80ba) (w 0x1542177ca19131e 0x12341c343bb8a72 0x2c1a242c5d1090a 0xeec399804d001e)) (q (w 0x13645080350e62 0xfdc1a684ed0985 0x24b42a0865d10c6 0x216c39f804d087a) (w 0x1b21ddc0350e62 0x228c09c8a7b03c2 0xae43db829d0376 0x106c05186cf0dea)))) (q (q (q (w 0x3c39983bb172e 0xd4398885b0e7e 0x1b4062888680db 0x216c39f804d087a) (w 0x14f40b8872880db 0xd4398872d0e76 0x16cc39f40c589ea 0x5c601a8731001e)) (q (w 0x5c439980c510d9 0x1cec29d8038818b 0xe639f86ad0e5a 0x28c06880370291) (w 0x34601a87310e76 0x31439f803914f1 0x34414c403990b6 0x1974431804d087a))) (q (q (w 0x31642d873f0a82 0x7441f2834f1519 0x14441f983f70046 0x31432e88630176) (w 0xae425f872d0e76 0x4b42a384370466 0x221c2a0804d087a 0x216c39f80350e62)) (q (w 0x1ab427d872a8047 0x2a7429c8738818b 0x1cec0a486ab0b96 0x1cc4026843d0e5a) (w 0x218c2a383af006a 0x23dc01f883281a3 0xafc06883070293 0x29fc52f8729018a)))))) (q (q (q (q (q (w 0x8c356841b01c2 0x199432e84930bda 0x1504399812d0466 0x1cfc2a3800f086e) (w 0x1cac42d8887036a 0x116459583af0072 0xd4398806d08c2 0x1cfa011c04d087a)) (q (w 0x8c39a885b093e 0xd617a85288047 0x1cdc5cd84d91121 0xae414e40238046) (w 0x1365d783348073 0x1f1a036c2690045 0x123c32b40c5950e 0x8c476878c81a3))) (q (q (w 0x5c607d87c681c3 0x2022119c1d90539 0x5244d843af81f2 0xc04982f08777) (w 0x61c0ae40038502 0x57617e88348127 0x206441c8b6311ed 0x137435f42f1860a)) (q (w 0xc1629d8bca85fb 0x1b1a0ebc1d70045 0x2c8c011443785fa 0x123e5e586c688b3) (w 0x8a24fc95b0aad 0x11f423944f58f3e 0x7dc01141e383c6 0x11ce223892c83ef)))) (q (q (q (w 0x150427dc2f50861 0x144e22387628a23 0x146626584470751 0x20120cfc19f1045) (w 0x8da2a6c8631042 0x8a11bc41b0376 0x27443dc455180d2 0x15fe20d84210f8e)) (q (w 0x1f6246807d02f5 0x1f4a2cac1270045 0x8a2e3c52f09ba 0x171c3e545c983b2) (w 0x173e10680228b8f 0x171c0f0829d065a 0x8a196c0db0272 0x26004832d154e))) (q (q (w 0x1e62119c2330045 0xcb606d829d03c2 0x78403382690419 0xf9c26e87cb0046) (w 0x2420e87d3065a 0x8a004c00b0762 0xec406d8009046e 0x8c0ef860a8013)) (q (w 0x77e26d84dd0c72 0x6ec38a852f0f4e 0x18d43e541e18836 0x193406684dd0046) (w 0x8de1d8800903c2 0x1f4a0e9c1d30045 0x240f082370a5e 0x18401140098762))))) (q (q (q (q (w 0x8a11bc13703c3 0x14e449a426983f2 0xcb61d8852f0fa6 0xcf22e3c1db0045) (w 0x8da2e8c57d04de 0x43c19681bb0836 0xec2004c3b10012 0x76445f432d8a6a)) (q (w 0x1ddc21c8bc283b3 0x2e843b0853b0a8e 0xcb41fc820d03b6 0x1264011812704f6) (w 0x1374305420d8012 0x4bc085810f0bd3 0x35c16e81ad115a 0xec401181d9041a))) (q (q (w 0x1b1423f88cc83b3 0x1b143b0420d8a8e 0x77c06686350082 0x8c0ec806700c2) (w 0xa62020c009065a 0x77c0a580cd05ba 0x1a403380610082 0x106004802303b2)) (q (w 0xfe422382dd01c1 0x126401181270082 0x97404740418012 0x1a8c28d806900ba) (w 0x23ec27683cf07aa 0xd44223867b0a9a 0x22b43ee812b103e 0x9ec06b82dd035a)))) (q (q (q (w 0x1264093852f0f72 0x112421c812a80bb 0x126409387b90a8e 0x14bc3f8805d0dd2) (w 0x2600480410762 0x1e9a020c70d0d45 0x8a02ec10b021e 0x80c01140098012)) (q (w 0x3860f98022811f 0x8a0ecc0db0465 0x14d400441f38412 0x11e43d740098762) (w 0x82622684388407 0x8ce2a387710dd2 0x49c3d7432d8fe2 0x1d9c42083b18046))) (q (q (w 0xdfa224c0090faa 0x1d8c40f8307020a 0x101400788b686ff 0x186a30bc0090a9b) (w 0x8041f3833b04b6 0x80616d81c903b6 0x8045bc83c907cd 0x8c2be81bb0272)) (q (w 0x40c3c642018532 0x1c1c3dc83e7123a 0xa6430b82010842 0x8c2be87fd0376) (w 0x440ef87208207 0x40c45a80150016 0x40e0dd80230ffa 0xe8c28f83c107c1))))))) (q (q (q (q (q (q (w 0x80616b8a390a1a 0x1a8c40b83d510cd 0x6040db847914ea 0xc3413780090676) (w 0x1c843b883f907ce 0xa6416d82dd0fa6 0xf9a12dc3ed0206 0x96c32486530402)) (q (w 0x40c14c82d505b6 0x1c1a100c52b0aba 0x41453e425b8ca2 0x1d8c10183f904df) (w 0xb7415c80090f5e 0x40c19d81810b2a 0x80412d82db061a 0x61434d42038532))) (q (q (w 0x28e20c2c14b0dbe 0x80412d820305aa 0x11444df42018532 0x80e3ea87670dbe) (w 0x23ac3b98ac90dd5 0xf8c202844710f2 0x1d4c01142038406 0x9fc19d8315123a)) (q (w 0x6dc100829905aa 0x6ac2ca83f884b7 0xb5e00482dd0572 0x1dcc375844d04dd) (w 0x24202887905ae 0x80422482dd0572 0xb74081825b030a 0x80c1d841858532)))) (q (q (q (w 0xc1c2ae82dd0572 0x40c14c80090ece 0x8042b987d48403 0x612100c1850206) (w 0x151c21c42038ae6 0xb742bc832c84b7 0x80c10081850532 0x19ac536837e84df)) (q (w 0x151c3a9855703ce 0x3ac53e8bbd0296 0x8c0938a0f07f2 0x80c43c826f0a7e) (w 0xae400484050402 0x614198810305ba 0x1d2433341038532 0xf9c01185ef0a62))) (q (q (w 0x49e08182991696 0x40c31a853b1741 0x8a081c1270046 0x4543008575118e) (w 0x1ff43f841278376 0x1532093c4db024e 0x243fe88a71192 0x6ec08a86010206)) (q (w 0x49e093855d09b6 0x52e08184db114d 0x226c06b83f904b5 0x14c43b181270f5e) (w 0x297408180df0296 0x52e08180df0296 0x1fda0c2c3f90b21 0x264430a88170916))))) (q (q (q (q (w 0x35c05181850dbe 0x52c1f1810301be 0x8060048367024e 0x49c101c52b0fa9) (w 0x20dc1ba861484b7 0x28c100825b04df 0x240a583e30206 0x40c051826e8403)) (q (w 0x52e004814b07c6 0x52c12dc4db0fa5 0x1f5a093c1270402 0x22fc10581db03f2) (w 0x8c030812704f6 0x33406d84dd03be 0xedc2a640618206 0x1c8400481bb1192))) (q (q (w 0xdec24d40cd80c2 0x1dc20a5c18508ee 0x52c3f8853714ea 0x205c31980cd0fa6) (w 0x11444c8861510c6 0x35c05180610dd2 0x336004810301be 0x37c09380610751)) (q (w 0x1f9a030c0cd0206 0x14c4295876b14ee 0x28c4c88615102e 0x14b437180df0f66) (w 0x49c08180d700c2 0x2cbc01140098012 0x18043fe87670dbe 0x5ac4c74061822a)))) (q (q (q (w 0x19fc180855313e6 0x188431388210736 0x1dac3b6813f0fee 0x11dc2a3844707c6) (w 0x18040048b11120e 0x18429581150a5a 0x18429886d280c3 0xf8c49540618af2)) (q (w 0x1f52060c0c1059e 0x2429580c10b66 0x14c43b940c180c2 0x14ac45d867311b6) (w 0xf8c00480611202 0xf3c5be40618182 0xcf43a984c10d4a 0x2c2c0d6891d1196))) (q (q (w 0x1664318827b16de 0x1fdc08288170046 0x2408a860110f2 0x21043f383e3080a) (w 0x14ac22385790a5a 0x1ff43ea40c180c2 0x182060c0c10a56 0x752030c0c11082)) (q (w 0x18629f806106d2 0x86404883c50101 0x18c0db821504ea 0x11841ec8aa48103) (w 0x14fc29781d48183 0x41436689a2819b 0x1eec3fe87af08ee 0xea406683670a56)))))) (q (q (q (q (q (w 0x18429887630a7e 0x208424f8aac80c3 0x243403040cd9162 0x40e06c816480c3) (w 0x49e167844d0ab5 0x18429e85e50ee1 0x14d43f8413f8a72 0x14d424387f08297)) (q (w 0x18400486e90fa6 0x4dc0dd87a1027e 0x217433b4165821e 0x14d45e3802111b6) (w 0x1e8429c813f0012 0x59408781350146 0x4dc0dd8934827f 0x59409f8539021e))) (q (q (w 0x291c01b846a827f 0x19fc374886310e2 0xc1c40f8a670cf6 0x28c23f80610fd2) (w 0x18409584470012 0x59600f8bd0806f 0x1d2a020c0410f4d 0x43400c8659005a)) (q (w 0x63435e41858212 0x2e1435e41db832a 0x61c1d041f99732 0x1084212841b0403) (w 0x640318684842b 0x4e408481870322 0x8660c0813314f6 0x37c29e85310401)))) (q (q (q (w 0x1a5a100c2150432 0x64434c86a3001e 0x10845a78069042b 0x80406b81330836) (w 0x195a034c0230302 0xe3c1c8800f0a62 0x22bc1d281850716 0x44418b8115042e)) (q (w 0x10210cc109021a 0x612020c1810322 0x8520c2c80f001e 0x1040c280630902) (w 0x43408481290a62 0x45410b80690222 0x1061008151062e 0x444488800f0f19))) (q (q (w 0x10840a8812f0432 0x35c0c080410272 0x15fc3f840638402 0x4e4075842500c6) (w 0x80406b8041025e 0x1932020c5370302 0x6543c84063832a 0x6543a4873480d3)) (q (w 0x434084806301b6 0x154409740638082 0x65403486df01ae 0x6040208063030e) (w 0x18e0c683050083 0x1a634181a70d35 0x36e0d181a90d79 0x18c0208531171d))))) (q (q (q (q (w 0x18e0fa80228083 0x44637481990d8d 0x189c33f89c314e5 0x1dac17480f30e12) (w 0x1d943b183e30a5a 0x109420c841f0d62 0x14cc2858772830b 0x1dc43b282e90bca)) (q (w 0xf345d74185830a 0x1eba0ccc4570842 0x136c31c41f58382 0x14e429787a70403) (w 0x85e26e87a6842b 0x14b42bb850f0a2d 0xe2410b8349043a 0xd6430583a7073e))) (q (q (w 0x14cc5f142178aba 0x85c39283590c16 0x282c52d42178692 0x8661a481cb0046) (w 0x21f210bc21706bd 0x28ec32e87011042 0x8761a486fb0a82 0x874390841f1365)) (q (w 0x85e10b83490432 0x1c9429586530f4d 0xd7210bc349042e 0xd841a48217130e) (w 0x2f3c1a44217842e 0x86429787208433 0xd2210cc3490c56 0x6c4d2421d8c02)))) (q (q (q (w 0x63c079847911ae 0x182c5d18be284df 0x182c2968be284eb 0x7b429d86f685af) (w 0x1e9c5cf85410cb6 0x86410e827505ae 0x7b610b864d0692 0x1cf451d8a5b0c21)) (q (w 0x8c2a0865d1042 0x1c042768a0b0396 0x21320e5c1ed0692 0x137c0d3854705ea) (w 0x8c5bc86fb1476 0x13b40e587210c02 0x85c32683490e02 0x2ec14d41cb83da))) (q (q (w 0xd2430089210146 0x193430684470a8e 0x72c50581ed042e 0x7b61a486530397) (w 0x1c840e5852b0e49 0x20520e5c34903da 0x45430041ed834e 0x1a606d8068842f)) (q (w 0x173206dc4e70435 0xe243f9421987be 0x1de1ee80768437 0x20210ec4e1131d) (w 0x138c4274007800e 0x9d62708a188103 0x95a16bc2f508d1 0x9c40114257858e))))))))) (q (q (q (q (q (q (q (q (w 0x9ce139802284e3 0x8a13dc27b0045 0x9ac011427d84fa 0x19e033802284d7) (w 0x8a032c0650045 0x7bc011405f80be 0x7c60f8802283df 0x8a0eec1dd0045)) (q (w 0x82c0114205840a 0x82e16382828047 0xa0e44a86d1063d 0x227a182c5c70991) (w 0x8a18ac43d1166 0x1b5c233432d84f6 0xcc62108ae311fa 0x72c1988ae30c09))) (q (q (w 0x7241c8838b039a 0x184c18a812c8663 0x7941ad853309da 0x72c19886110012) (w 0x7241c78391039a 0xc560eb85e883cb 0x80418a80e103c9 0x15042928a6483cb)) (q (w 0x7dc1004315837e 0x26ca0f2c1e50c5e 0x7943d3876f0846 0x7241c8838b0396) (w 0x197421e8b3883cb 0x854216854107f6 0x1e9c16381cd0396 0xcc6182860a8403)))) (q (q (q (w 0xcec1a4c2b305cd 0xb40dd857d067a 0xb3c226819e86b7 0xd76338855a833f) (w 0xae4199814f02c5 0x6b4200843d06ba 0xf540cf801901b2 0x195403c835b0c9a)) (q (w 0x184413d80230aa2 0x13b427b8391062a 0x7240e681e503ae 0x1e60e584c90986) (w 0x17a20a7c43d0ead 0x1374198407980f2 0x1e603c81638396 0x18ba0cfc2410c25))) (q (q (w 0x14cc30988410a76 0x85431584db0c72 0x67a03cc0790c1a 0x18430885450ada) (w 0xe2c3b7860d088e 0x45430083910396 0x1e43d385b30c9a 0x7262958612833f)) (q (w 0x107431583670632 0x19343b7860d033e 0x184431c81cb0b66 0x18041c8838b00c2) (w 0x45403c87a70a5a 0x67e165848880f3 0x13920ebc2c712d1 0x2f820f2c5410cbe))))) (q (q (q (q (w 0x60c56943158396 0x11b410a862b01e6 0xb3c03c863d0166 0xcc60e583fe8633) (w 0xc5618a83190031 0x1334074c0e90661 0xc5603c857d062a 0x9b4074c07901d1)) (q (w 0x2e1c3d3426d8396 0x117c20180a304da 0x72c18a861101d2 0x85431580790c7a) (w 0x1e45c3863c81d3 0x147a136c2150c56 0x9ec1ef821904ba 0x4840c580530caa))) (q (q (w 0x150433285ad023e 0x9b4308857d01e6 0x107c3d382150c56 0x9b603c863d01d2) (w 0x9b405181cb0801 0x15045b4866484db 0x1e9c136845f0032 0x1e431e80e9083e)) (q (w 0x18f2074c2150c56 0x198c43880790c12 0x193410a862b0a82 0x63c23e426d81d2) (w 0x205c33285ad04de 0x150433188710cb6 0xcfc136826f8896 0x18ac03c863d0be6)))) (q (q (q (w 0x9b6074864d042a 0xd9c03c88110c79 0xcea18ac52d0c72 0x1954174827f0362) (w 0x18c433f8a590ffe 0x6418a88170c4e 0x18f42a384771226 0x854315857900f2)) (q (w 0x184413687a70392 0x88a00cc0e90c9a 0x18f429586130b1a 0x3a4326801900f2) (w 0x854315852d0c72 0x135c29986388393 0x184c10084c90c16 0x640e487a703ca))) (q (q (w 0x19340e585f3067e 0x6603c863d01d2 0x18bc4a38813127d 0x9ec2bc83670a62) (w 0x183405d82150c56 0x18e403c863d0032 0x207430640e98a5a 0x88c03c863d0032)) (q (w 0x191a074c0e90c22 0x18f4007864d1106 0x183410a862b00f2 0x3a43d340198032) (w 0xc1438940198032 0x14b431c80190396 0x640b140e98f4e 0x27dc5ea40e981d2)))))) (q (q (q (q (q (w 0x273a0e4c7eb02c7 0x1c40e5c27d0366 0xd9c44085c483cb 0x7414840438086) (w 0x1e0200ec0b70242 0x80629686c100c2 0x856139826b044d 0xd2a111c1f70045)) (q (w 0x342136c7c706ce 0xd6426340d18926 0xe3410d427389ee 0x11b4079880a8437) (w 0x244022808c84ff 0xa460678132808b 0x3a2182c0670e3d 0xc5656a8137021a))) (q (q (w 0x3a2148c1090521 0xa44182831503c2 0xa3c00f81d08523 0xcc617d84308633) (w 0x3a209fc1e1027d 0x5d42b1433f819e 0xa3c0ab852502e6 0x14b426c87cc82e7)) (q (w 0xd2e13e85ce82eb 0x26a1acc1dd12c5 0x2b9418a409b9562 0xd6e1308022862b) (w 0x23a1aec5c70e8d 0x9f421a435f839a 0x1d9c33c820286c3 0x171c46842038a62)))) (q (q (q (w 0x80e101825a86d3 0x15020eec1dd01d1 0x80c1c0425b8662 0xdd433c876686eb) (w 0x14cc10187cc86eb 0x1a101c3750faa 0x1404444400780e6 0x74c2e7407385f2)) (q (w 0x74e0f88049044e 0x131a17cc4930f29 0x6ec19e43758b8e 0xe06134820486ff) (w 0x3400b80130031 0xacc17381990652 0x1d441bf8abd10ca 0x108400481bb042e))) (q (q (w 0x6d438d419984f6 0x1a7c02d8ade842f 0x7c403543298d82 0x74e0e9820480d7) (w 0x5c009800d01d1 0x2c0088018801b 0x21940064013802a 0x10840dd8290802f)) (q (w 0x26ac20780168523 0x30400640178826 0x3060dd89ab135a 0x1c4426a804b0045) (w 0xf9c260850901c2 0x12e13d833b067a 0x660f080670031 0xa0a1c4c2030f79))))) (q (q (q (q (w 0xa7c01782f301e2 0x7442df86428507 0xa741a6879c8717 0xdd21c6c5c70992) (w 0x11cc1fb84ed069a 0x111c125838d0146 0x150432e88631742 0x91c50681e28497)) (q (w 0x91e25281e3863e 0x92c1bac4db0f65 0xa0a125c935178a 0xe2c2324283831a) (w 0xe3626d85bc8717 0x1792125c24b0a6a 0x44074438f8a6e 0x238a005c0150016))) (q (q (w 0x4041c74011835a 0x4c10187510042 0x24d2009c57304f6 0x150432e8863106e) (w 0x1440098bcb0176 0xdd429a824b062e 0x2e82009c535071a 0xfba009c01306d2)) (q (w 0x1b419b4015835e 0x11ba125c1b50676 0x91418f81490456 0x25bc0ca82f3028a) (w 0x9162998012828b 0x2b6219bc1ad0665 0x8a1b4c68f00b6 0x1d9a1bac26b01c2)))) (q (q (q (w 0x21ac4c1438d8506 0x41c2cf85c4871f 0x20d423c8afb0606 0x243584107902e) (w 0x2435f43918eba 0xe8e15f85f08743 0x91a1d0c3a10efd 0x23a123c72306ae)) (q (w 0x1f3c1c6408f8b8e 0x9d42a5438d8bfe 0x3c45af420f841e 0x1e606e8078874b) (w 0x139c2718b0917b1 0xec629a8bee81bb 0xede29e85390bc9 0xec61db84a70761))) (q (q (w 0xede29784e90295 0xf0637180d90d81 0x2c21c5c3530715 0xbec35080a9073a) (w 0x1b1c3d287e9171e 0xedc0a88547058e 0x2c6297814b0a5e 0xa4c11888e904e9)) (q (w 0x270424685f71162 0x2ec3d282790d42 0x110c163855d0d8e 0x9e629780b1089e) (w 0x20741cec5370ee1 0x2c413c87f10d8e 0x64405440b18a5e 0x3643a242798d46))))))) (q (q (q (q (q (q (w 0xd821e2c115080a 0x151c17d82790aa2 0x11b424a80d10fe2 0x89213cc2c7035e) (w 0x2134054803f091a 0xa0442388d504a6 0xbec0c8853d0ee2 0xf7c3f886a30a8e)) (q (w 0x9e425a84b30ae2 0x1e941e287b9058e 0x1f4c05881af0836 0xfe297843d076e) (w 0xc4058c53d0ee1 0xfc37481110fd2 0x14bc29a87f10a5e 0x26e04d83fc844b))) (q (q (w 0xf42b383bd018d 0x17d42db883902f6 0x22e405580bd02a6 0x11b40c382fb1282) (w 0x89408a82c50fd2 0x14bc01f86e908a6 0x12cc1ef86a2807b 0x1dc40188181033a)) (q (w 0x1fa421e803d0a7a 0xedc3e982250836 0x52c297803f0dd2 0x6943a140318a5e) (w 0x111c3be403d87aa 0x5d43e5403f8ef2 0xf4442a888a8157 0x266c0f7832c817b)))) (q (q (q (w 0x2c0d880e300ca 0x1f4c25480b080cb 0x2d72063c52f0d8e 0x52a03bc05300ee) (w 0x38e29780c7818e 0xdca0a9c48d1151 0xbe41fe809b0ade 0x1ba422887b90826)) (q (w 0x1e1c071857d087a 0x2c5a2409b8062 0x1dc40c5893682eb 0x5c35187b902ea) (w 0x10f404d81b50a9e 0x1e1c071857d0d8e 0x2f7a04dc7f10062 0x11443dc8521074e))) (q (q (w 0x9ec2be843d0dd2 0x3441ec80310f0e 0x1dc2068c0e30136 0x11b4068817509a2) (w 0x1e1c36387f10136 0x2f7429a80e30062 0x19c02e409b81c6 0x4cc085801881a3)) (q (w 0x6b4071c09b0272 0x1ee437489ed01b2 0x10143e98447089a 0xc43c3809b022a) (w 0x4fc182833e82f7 0x17411b413f8836 0x114437480d5148e 0x106c071813f0f72))))) (q (q (q (q (w 0x1e1c04d817b0376 0x15f400b40d58062 0x106c2be80c081c7 0x184226877c8183) (w 0x4fe018809b01aa 0x4fc36a83c3007d 0x3540308031087a 0x26c06a85b30136)) (q (w 0xfe46c8aac8063 0x26e231845b0019 0x35615f82cd0b95 0x154c1f2834f04e9) (w 0x218c41083f307ee 0x5ce0b9894c827f 0x89a0bdc00b0619 0x2c170419d8016))) (q (q (w 0x89600583e6834b 0x26ea113c00b1335 0x2c4ca42378016 0x9e600586d684a7) (w 0xc2a170c00b1339 0x2c46442f98016 0x8e60058238860b 0x85a125c00b0495)) (q (w 0x2c3a842178016 0x12e005804a8617 0x74a10ac00b0429 0x151c0a5400b8016) (w 0x1ba405982cf007e 0x3520e9c6c70062 0x3b407a81cf0b06 0x17b42d6859705e2)))) (q (q (q (w 0xd441fb861d0c2a 0x151c05d85850502 0x179c246813e81eb 0x151c07a8af309a2) (w 0x161416687a50fd2 0x52c17487b90176 0x2ec2c282b90672 0x74c0da80170f72)) (q (w 0x9ec063857d0062 0x5ca07ac6c70f0e 0x16b436380b30306 0x20e433a85b50b2e) (w 0xc42a385570cd6 0x1dc40ba86e9059e 0x31e063878701ea 0x114046825d09a5))) (q (q (w 0xcec17c823d047e 0x15f41ef81bd046e 0x236063814a808b 0x14d43f88bd71205) (w 0x23416386c70062 0x31e14f812a811b 0x1ee207ac0cf0031 0x1ba209fc12b0522)) (q (w 0x52c3b887d3090e 0x173c0f081fa82e7 0x14f40b941cf840a 0xdfc5d7834882e7) (w 0x15f40dd827b0676 0x2340b9853503a7 0x5c3dc80c70f0e 0x1e1c0b981bb0afa)))))) (q (q (q (q (q (w 0x22640a540c7811a 0x2c406386e90fd2 0x4cc0658018818f 0x6400840cb826e) (w 0x5ce065810b00ba 0x244097807100b9 0xf3c1ea86a30aa2 0x1ee4095803711f6)) (q (w 0x9ec0d68031082e 0x5ca01bc08d018e 0x1c604680c7035a 0x1fc4048c5730615) (w 0x23413d8071006e 0x14d42418787018e 0x1c43c340378fa6 0xb1c38b8b4080e3))) (q (q (w 0x106c01881310146 0x17404680c7035e 0x644351855103ca 0x14f43b8803103ae) (w 0x31c046841b00e2 0x2d82018c0370296 0xbd401f80cd022e 0xb1c140854703ae)) (q (w 0xd61628034806f 0xc201fc18f0419 0xeb42e740318a5e 0x13643b4405d840a) (w 0x23627487e680e3 0x1a8c5ae81970239 0xe1c3818ad2818f 0x47a08bc5c310ea)))) (q (q (q (w 0x1c0c09241318416 0x11d42ce83870796 0x5ce1b381a7057a 0x13aa0cbc1d11671) (w 0x2ea433685a30a4e 0x1f1c07982c7062e 0xa142f141d18062 0xbfc418801d099e)) (q (w 0x20842a38281054a 0x242c556401d90ee 0x16942d188b103fa 0x2e9c10b41218242) (w 0xf4454d41d78afa 0x12740a0813d0732 0xb3c226815702b2 0x2cc08e805700b2))) (q (q (w 0x63c07987e90f4a 0xc43e384790d8e 0xb341af88f0827b 0x7a402980a70bc6) (w 0x187c08f888103ce 0x1e94140815d1236 0x1b1c0c780f30fd2 0xc43e3836708f2)) (q (w 0xe120a0c78704f6 0xf5408e849d0f8a 0x155208ec6a316ba 0x10541e782cd124a) (w 0x21442a3830109fa 0xc443f882b510ee 0x1ba40a087710362 0x1e1c3d2827b027a))))) (q (q (q (q (w 0x11e4363818f01e6 0x47401887c706ce 0x18c433f86470f72 0x16d443188210c0e) (w 0x189c2f685ad0b2e 0x18a43108625102e 0x3cc3f2836704da 0x1f1c23c86c7031e)) (q (w 0x4760188499085a 0x12a409ec5330fe1 0x14ec08e86c70ee2 0x181c4ae411d823a) (w 0x48c09085a90146 0x2bf43fc83cf16ba 0x2dc43f8845f0afa 0x218437481b506ce))) (q (q (w 0x1b1c01887c701e6 0x48608e87d30f0e 0x1de5b3807704fd 0x1dc0908aef0f71) (w 0x1ba41b38b710fe2 0xc43e380f310c2 0x1b1c3c3811d0fa6 0x2d9c10d8b9080ef)) (q (w 0x2dc43f8857d15fa 0x218437481b506ce 0x1e1c01887c701e6 0x1dc0c586a307be) (w 0x48608e87d30d8e 0x48421583db02dd 0x1dc0c586a307be 0x1fc443086e9036a)))) (q (q (q (w 0x15f436380f316e2 0xd9c3c3811d0fa6 0x102a03bc0310f8e 0x31c2d1881711a6) (w 0x5d402286e90166 0x3cc3f280770ee2 0x1f4c36380310f8e 0x1de3c3827b023a)) (q (w 0x140c108825102fd 0x15a407e85af0c96 0x1a0444088d707d6 0x17b42d185b90c4e) (w 0x2bcc1b289450bd6 0x3cc5b88861060e 0x1dc2063c48b0a8e 0x14cc3f880c70a76))) (q (q (w 0xc43e380770996 0x7dc10240778d8e 0x4860d38130823b 0xb1c5498395022d) (w 0x11e440888170c62 0x1e943f2836701e6 0x69c01887c70fd2 0x4c636380770fa6)) (q (w 0x4f20a0c44b022d 0x1f1c09882c709f2 0x1dc3e981a70062 0x14cc3f241318d8e) (w 0x13e40e887f1027b 0x1f1c37481110166 0x1dc16386c70062 0x55e57e842a8167)))))))) (q (q (q (q (q (q (w 0x168c40c872f0739 0x1b1c27c87f1132e 0xc43e38077058e 0x55e0ab84b882b3) (w 0x5645ae83df0366 0x2e3c27c87f10ae2 0x1b1c01887c70166 0x11b403b82c70262)) (q (w 0xa4c118838a82b3 0x208412b88c511d2 0x4f20aec2c71162 0x13e440587f106ce) (w 0xc43e38b8f01e6 0x56403b82c70d8e 0xc401587c6827b 0x1de3638077058e))) (q (q (w 0x6cc21a8b6702ad 0x1dc3f885710166 0x14c5ae83df04fa 0x1b1c0188131027a) (w 0x2ce333812e80ef 0x202098c1ad0465 0x284c40183b912ee 0xecc43880c5081a)) (q (w 0x19ac33988171072 0x11dc3d2844d11b6 0x4f601887c70fe2 0x1a3419d823d02f5) (w 0xf5435181b704a6 0x205c318849d079e 0x9ec29987e5018a 0x14142ac41578ae6)))) (q (q (q (w 0x31420487e50a46 0x18cc3188821102e 0x154435183d5093a 0x62409e857302ae) (w 0x11e413d8077089a 0x199a09ec0310f8e 0x207c351877100ca 0x189c318867f13fa)) (q (w 0x2cf43d34065902e 0x8c4e5822704d2 0x3143f2822306ea 0x4bc23c827b00ca) (w 0x1963e381ad01b2 0x1a8c19b81610115 0x6ac41e819305d2 0x9ec032843d0136))) (q (q (w 0x9ec04840658f8e 0xecc40180808117 0x18c422583671072 0xbac477887510a2) (w 0x11e41ea819313fa 0x210409540918a8e 0x1a8c2a880650f72 0x1ba404587f10122)) (q (w 0xc43e387a5027a 0x222032c78700ee 0x200c0bb88a900de 0x20e457f820f01fa) (w 0x13642cd8821102e 0x18cc318844b0c1e 0xbac0d580bd0c76 0x1a8c1ea819313fa))))) (q (q (q (q (w 0x36409780530aa2 0x151c4ba86e9035a 0x11e407587e90f4a 0x1dc082812b0f72) (w 0x102c01887c70fca 0xc43e381050ee2 0x1f1c08287710a76 0x19603287870062)) (q (w 0x1a8c0f385510045 0x21c408289fd0552 0x1ffc340867f0bda 0x9ec098833305d2) (w 0x1e1c03b829f0502 0x1fc423b80650572 0x2ca037c0310f8e 0x3643518551000e))) (q (q (w 0x4ac43887b913fa 0xba417c87ff0cfe 0xb3c37481ad066e 0x1dc037877104f6) (w 0x11dc03282b90f0e 0x1e01887c70fe2 0x1c167808b0dd1 0x1e032878700ee)) (q (w 0x1960d4887308a9 0x1be23b8b010a51 0x1a03cc0cf00f1 0x21ba044c7f109d2) (w 0x2460d0844d04aa 0x1c01888150f8d 0x1e00381950ee2 0x1e00385370111)))) (q (q (q (w 0x5ea044c1030fa5 0x15f4185824b04e2 0x1da04dc7b90a9a 0x1e1c00387d303a6) (w 0x2cc29981ce8167 0xacc10f82e70476 0x15f413d837f157a 0x1e1c00387d300ee)) (q (w 0x2cc044809a8167 0x1dc01887c70f0e 0x2d9a044c0070fa6 0x26e25a84bb073e) (w 0x1f1a059c3f50f71 0x1dc404480310126 0x1fc42b8809a8127 0x1cbc2f6868113b6))) (q (q (w 0x1ba40d7845f005a 0xc43e384210126 0x1dc400387d300ee 0x1f1c3f480b30112) (w 0xb63b880890062 0x1da044c1090031 0xa7c00387d3027e 0xd6c1904093805a)) (q (w 0x1e1c01887c70fe2 0x4d403c80630a6e 0x6bc37482c50302 0x1f4c0168421062a) (w 0x24c3c38077000e 0x9942dd807a80f3 0x2714190868108a6 0x102c17d89db0916)))))) (q (q (q (q (q (w 0x1ba4162807901d6 0x6040dc81af0d46 0x1f1c3f487a5062a 0x108404987870062) (w 0x1dc00387d3005a 0x1f415888a880f3 0x114c13182650b76 0xc84340867b088a)) (q (w 0xbec4ed89c50a8e 0x1ba420582c70322 0x284099813b035e 0x154406781090d46) (w 0x1e9421080790032 0x1f4c01887c70fd2 0x1e1c03b802d000e 0x25e43c340078126))) (q (q (w 0x1c3dc83e30126 0xb429d87e506ce 0xb420580310f8e 0xb60c384f8800f) (w 0x1de3c480610d91 0x1e635f80610efd 0x18635c80610ef1 0x1aea03dca1f000d)) (q (w 0x154418a407d83aa 0x15ec12540938372 0x2863fd87bc8137 0xb82059c5310d61) (w 0x3160bd831304e2 0x26a03cc4d900f1 0x1d92062c57b018a 0x107c29887bd0952)))) (q (q (q (w 0x1443bd87c914ae 0x2f2067c0070062 0x13a406740bd88f6 0x223a07ec0310f5a) (w 0x17dc33d831f13a6 0xbd401b80cd087a 0x15dc20f85310eca 0xb1c2a380fd0f7a)) (q (w 0xc43d680cf000e 0xde00380310a86 0xc4028885f0f91 0x12bc19e40cf806e) (w 0xfb43b280cf0572 0x9ec2bc80510f92 0xdc00380310ef6 0x147a028c0070a62))) (q (q (w 0xf7c13e854f151e 0x169433d856b0d32 0x248c0ae86dd087a 0x15dc05d85470dea) (w 0xc41f680510142 0xc42a18037000e 0xd9c5b84037800e 0x2862148a5680a3)) (q (w 0x205c1d984910de1 0x31c01b40cf88ee 0x2ecc174855e818f 0x14406340fd930a) (w 0x112c31b40c7806e 0x170c43a88091526 0xd9c079818f007e 0x1d9c3b5876d08f2))))) (q (q (q (q (w 0xdc296827b018e 0xfe0038531005e 0x176c2f6867f0039 0x18a431086270b46) (w 0x2a7407c87e3019e 0x1d7423b8367003b 0xfc3be87810f06 0xbc01b85470a5a)) (q (w 0x187a01fc0070a62 0xa41b385cf00a6 0x9ec2958a8b0faa 0xeba063c037000e) (w 0xd7a095c479031e 0x1a4406a88f104fa 0xf2c0f381e90b2e 0x246c314805300b6))) (q (q (w 0x29c23c88110c3e 0x1e0c3ae83670256 0xbc063877d0f02 0x1c01b852d0a62) (w 0x11dc00e403f807e 0x14c43ae401d8a8e 0x1dd41b3801d00b7 0x1c29687810f06)) (q (w 0x15e43be80370f12 0x76003803f0ada 0xdc29680510f65 0xb3c07e403f800e) (w 0x1eec0628aa30db6 0x107c2988763007e 0x15dc01b8a5704f6 0x1443ae403f800e)))) (q (q (w 0x1e0429585310f12 0xdc296801d007e 0x26c256401d800e 0x3cc2458185092e) (w 0xfb408a8a570852 0xdc003866f0062 0x1daa01fc0070a62 0xb3c22880fd0b32)) (w 0xba440d40518176 0xae419e83350302 0x4dc0bb01fa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51510039270701650262369069227596488723),(2,207993875794555023565875363844),(3,16643981365),(4,12953264180),(5,837766298721116212),(6,14631420108),(7,123703179010133),(8,7969862720892540354693),(9,140203169316985),(10,8302007697010741805108),(11,1153045214095122592),(12,84122438541365),(13,1261025489527685125),(14,540478139068227609),(16,126454307168284),(17,11812520072),(18,128450877253388956818538501),(19,105565801275548),(20,139649050722388),(21,572004985794428953),(22,572004985794428957),(23,1491011),(24,14429388853),(25,139653479907382),(26,96718751479049957876867101),(27,65976469463065),(28,90169886089268),(29,36573769570976976991363092),(30,436900842579329041),(31,7121015235580965330969),(32,100609676443681),(33,46524744597915008057069829775958392850),(34,1013416031312806033),(35,104465886683271),(37,1153048511153176628),(38,77380624270623806024188077),(39,9187491979584290947217),(40,348487362946875519792860032052612967899158),(42,29233154995240032919045565305617155740800626343940),(45,136902083084342),(46,1035927981665927332),(47,9731907719),(48,1121512861085466648),(49,12282290311),(50,3579091724402914983953),(51,10268778629),(52,1008889889078911009),(53,6457112610508662448260),(54,12953460911),(55,314467903397401865731149627421),(56,125356540223542),(57,1720444883556638767),(59,1144051203006005272),(60,1121521658453557272),(61,1153045213960142901),(62,117655797940248),(63,127008894820406),(64,33551455035463848864268334),(68,824242854582886453),(69,140200685838489),(70,9371981873440350543925),(71,1031421082832273460),(72,3579091736498079801373),(73,8302007727799080788113),(74,3468280650071422443539),(75,314473646274561299195126587417),(76,126033542186047456325828627),(77,5192774756585937964665324993454102),(78,93696436884977388666396697),(80,9187487472685860528280),(84,38387896201692564689485856),(85,136904500314208),(86,4686022485558174384160),(87,210015244378183),(88,136353871233078),(89,136899398647832),(90,8301998720050741059670),(92,210015244394575),(94,4686022490508124348448),(95,544971293200916497),(96,1013428126611644569),(97,3800421139085556629524),(98,1148554809278210205),(100,1261037034668236817),(101,7969714102104837242933),(102,126038486647598728855609397),(103,1022576859644963047723443101718),(104,9150553418602596343928),(105,117108995416116),(107,86321931657268),(109,208920095055925),(110,1720444883825246273),(111,117108257234996),(112,15503581351),(113,1013428127954116768),(114,117108525670452),(115,125908376657972),(116,9798992004),(118,1396149973036507155),(122,959350843269783605),(125,1013427576855535702),(127,933433086857085603257308643353),(128,4464548962834013659165),(129,123709353599129),(131,8377402719963684281233451002535940),(136,9150287705672744706081),(139,1182071540700742933386845876225243530068697110),(142,127005875372196),(144,17614360272525975631232482474752917524),(146,144296839352532795393407993016485148786696),(147,1711427238538682397),(150,69827109421148),(160,1182071540700803788046621612952737251447742486),(162,792375320804832673815572439093),(164,1396149973036736519),(165,136353871282296),(166,117659958190103),(167,12987503193234671853648),(169,2576128491667399616550149602787372),(173,15906668685),(177,945824577910286261933985595408),(178,25388807397082652425232390),(181,1720444883154165807),(182,1396146124410331163),(184,1117016417008885846),(185,1182079707976110946377330707929387274034364422),(186,123708011634845),(188,210015244525630),(203,1032530248038602196092157526020),(204,77380661308240886152741017),(206,12483674284),(207,38386973855493774786355229),(210,103915527053364),(213,4685909894469454888992),(223,544971292596912164),(224,4686017988557764313153),(225,4685909891719199383577),(226,136904298913985),(227,292766415063351318),(228,63478344428852766693067366024891211792),(229,1013396237553074312),(234,117658012811350),(235,69823768054432842254778525),(236,103364361756724),(237,123155503390753),(238,125905155539078),(239,7121100811673621438516),(241,479170743894688354518071863920728318771232),(246,3579060199205053571097),(247,12282355879),(248,11745419399),(249,11141415048),(250,554661215354307927057958977601),(252,1008892088639037473),(254,15237402456538739040278),(255,38386973832974677137874972),(256,136896043286552),(257,15033172055),(258,11812520100),(259,131404458352761),(260,572024229395357725),(265,1806001728584532012),(266,1523889),(268,1013416028762390664),(270,4021840609816753848364),(272,436895897461628953),(274,106115557081140),(275,106115557081245),(279,7160492806367435854482355118997508),(281,9150404801462549807201),(284,12819341489),(288,69825498677313),(289,842263300809064500),(290,17114497145),(291,4237620758468810191416432154140748592319995936),(301,4686017986356660674613),(308,15503515783),(309,1450159),(311,36573917189986455944445977),(313,125908377247908),(314,32946918338680239438708780),(315,1261055726365909009),(316,117109666586676),(317,1581233),(318,1450129),(321,11806461201007503663129),(323,945824577209174883543120560172),(325,126458199482454),(328,1013427027100229785),(330,8449586183988720205876),(331,12617809972),(332,12617678900),(333,11007066164),(334,103365100077108),(336,125357547167876),(337,39553070138614904739403911506344128523107070787590),(341,572023678968537113),(347,436893148682518557),(350,436899197473046560),(352,208913383776285),(361,32945590051500394952376348),(362,106115557187636),(363,314466089639638480372145266710),(364,103916399468596),(365,106115557072948),(366,106115556941876),(367,15828450447202401878048),(368,9445746381770133455005),(369,1585320400517308441),(370,1013428127953821748),(374,1751958533525987372),(375,4259615214474626482376950595803867541219426348),(376,15237582629110666403887),(382,125354527105048),(386,1013416031312674868),(391,1031441972680376372),(394,7969952807179208827016),(396,762659319474245177127580565541),(398,14020966714974589665325),(403,64684652513255174208929847),(404,10331212592764192342038),(406,12953370760),(408,13909417044809200705589),(411,7121298999746992775321),(416,1585320400987480096),(417,3800277004653611393031),(419,11400659850784634552373),(420,860291444220592181),(421,11007041672),(426,229254953082957),(427,940931155286197499954991570976),(428,15369674885),(430,125908376821812),(433,103374594981762691779411975),(436,10330996415577991618580),(437,572007734573269021),(438,3800421137435417001991),(439,1144019321397625006),(440,117661570228361),(442,15503581320),(443,14021110830164813267021),(444,15827698275141298602004),(446,12988048212902223208473),(447,9445746381770938777753),(448,127005405511815),(451,15053020595190753755202),(452,15034138720),(454,130874484934350289118961689),(455,544988887064944705),(456,819690320177823768),(457,1022576859608056048777880059908),(458,1585320401457225760),(459,4686017983609290891319),(461,1878068120527716429),(464,1026875694917255192),(465,208913383776309),(466,1261038134179864584),(468,116556286443604),(469,32643395485580735895830550),(472,14429397089),(477,51509735024641985656579104496087826471),(480,8486461622547485261848),(485,1787965337627672585),(491,136351723749478),(500,11363464595622852960301),(501,1540282755445891091),(504,136354877866085),(508,116558702321757),(515,4685909894468985085984),(520,6247229765882061438279230744051718),(535,572023679639543833),(537,4686017988557764468802),(538,7563957791726800871560),(539,136354743910424),(540,4686022487209253724189),(541,143615855595693014157250052100),(544,3579078225696647258134),(554,1585320401457127441),(556,1876141),(558,9150598491986426708088),(562,114861382642569566633762860),(568,119688342092277903713206338),(578,314468810017930061361778638892),(583,136354878128152),(592,1585336894332993561),(594,193520556679200),(595,69827109330999),(597,520014602124716409505283010309816293433410),(603,572023676820955161),(606,15053034108739421585474),(628,69825498456117),(634,15369470004),(637,113945944431076972180201525),(648,38387859344233764246446133),(649,954863183070994486),(652,1040448070208987229),(676,117655798063190),(678,9372063005859312754773),(680,10268844169),(688,7896161296494189264961),(690,15237582629114357727294),(704,1396185707164516377),(707,1751958533056086060),(708,1823994134176776196),(709,1842008532686258180),(711,29319919527919614054334496),(713,959348643239198744),(715,3547445),(720,1585336894333091865),(723,19647332235236435579551764),(725,3514649),(726,3547417),(729,16711950489),(733,3547423),(734,8486515701484524347494),(735,3252517),(737,423386195876323335),(739,15369281588),(740,11074052148),(743,11812503688),(744,1013416031648342176),(746,972894627769163909),(747,10330568524683177787400),(748,11252991316006586122306),(750,1589821250023628820),(751,117110941655092),(754,126456051998774),(758,3547447),(764,19647332235236435579535368),(767,3547457),(772,1585320401323089945),(781,1153052361792815276),(783,436896997308571656),(785,208915732987996),(787,3514711),(790,1400655222267109405),(799,990910129816936500),(803,12544222867120810532889),(816,15237582613718174720022),(820,124833028320454756947910681),(828,8523538487),(835,549492485215731741),(836,69824827285557),(841,11806488200064943972400),(842,990909029164490804),(852,38386973864499874327928857),(858,67),(859,29319919527919614054105110),(869,9408852909568585629841),(876,53332153114649),(883,2251609936497299083896645445173292),(886,3579060210200169848857),(889,436896996973273141),(890,5704687645),(897,15089733919008555704326),(900,1540287703248683030),(903,1711434934784630829),(908,572004985794371609),(910,139650191073343),(913,544971292596895776),(919,1396163717603188789),(926,208915732987964),(934,7895909094915056517173),(938,4685765755087962161160),(940,959370085729984564),(944,139653278580857),(955,125356540370998),(962,959372834509135924),(971,1265562077188431904),(972,125359358943328),(977,3210116310531607797785),(979,1116972980930379896),(981,66524816007197),(1004,963875883843239997),(1005,58488181990141856815126896510853546016),(1015,10367462021079417413654),(1018,1261043633482833928),(1020,9408852909568585605265),(1023,210015244501054),(1027,1261043631469543441),(1029,28412966809682178847457288),(1030,19647332181193240051105812),(1031,824242854582845526),(1032,1540284404713701401),(1035,3383639),(1036,3383607),(1039,210015244525623),(1040,3416445),(1041,3984933619668022165536),(1042,4501491996077509541920),(1043,4501460470880117825568),(1044,10330568524683647590420),(1045,26297162157915840696205332),(1046,13023973324872827199510),(1047,12655038443398636167190),(1050,1396163717401862197),(1052,3383679),(1055,4095636594410358423596),(1056,69824827531319),(1057,31133049881308641494245398),(1058,3137913),(1060,38387453493357689371549721),(1062,4501491978483175751712),(1065,38387896273767753061204000),(1073,3416405),(1076,51177306289149382257757807293560307716),(1080,3514721),(1082,436896997912608790),(1083,210015244632158),(1084,139652338819167),(1088,1261037034399776773),(1095,1720444882952658999),(1099,38386973832963681350451225),(1112,3416373),(1121,1720444883154198590),(1128,125908309803060),(1134,11437553318590417354790),(1135,1855518784765788192),(1137,7969714102104837128325),(1138,3449175),(1139,4686022481711024578585),(1145,1441221704109432857),(1146,11806488200064608370720),(1148,56826403581734853130793640006887981060),(1151,11437553318590417379366),(1153,208915732856892),(1159,136354744500320),(1160,125358687854678),(1163,3468379737512246435893),(1164,14905446628856175190060),(1176,1143993478645817425),(1177,18135916674775919785852948),(1185,27808430103891370167140360),(1187,26297272838392927807021076),(1189,1585320401456832537),(1192,1396146124410372121),(1193,1396151622304055321),(1194,12618144956902162473030),(1196,1396146124611698710),(1200,1855536379099062297),(1204,4685887361626099081248),(1208,752170963269247026),(1210,69825498357789),(1213,3800466178931396591681),(1227,1261055728781828104),(1249,210015244443710),(1263,819740898450972726),(1265,4685909895569302077472),(1267,1711437683563700277),(1269,27808430076882417256439828),(1273,1711434934784532525),(1278,193520556818449),(1279,1396146124343336982),(1281,208913383825467),(1284,1441221704109482016),(1286,175926223003680),(1289,1540300897656692758),(1291,1153027619291398207),(1297,1116978477548445757),(1301,1026939476591673476),(1302,16710942774),(1304,572010485164507168),(1307,1585320401457291296),(1316,1396151622304153625),(1317,130307430326404),(1319,127005807853622),(1323,16711876801),(1328,544983388030165045),(1342,29319919527919613383016470),(1348,38387896215219308503482400),(1349,16711139430),(1353,436899197472735254),(1365,544969643463712790),(1367,11437373172956055117849),(1368,120960776315013),(1369,4685909874124798509078),(1374,9445746381771072995481),(1375,1720444884026662999),(1376,1540300897388216345),(1377,10330613566177009647636),(1379,12544222866020157857817),(1383,262474118261451783627883208710),(1395,69827109249079),(1398,1396207702229049369),(1400,544988887064780855),(1415,1783483730917580844),(1418,1261055728781828116),(1430,1261055727976554521),(1434,435612606965043340591911241923478046261254),(1436,1878051626175340580),(1446,9150287705672744869909),(1448,9150598491985956544632),(1453,9150337241971252297848),(1454,1116971880478351369),(1459,9408956494009484279928),(1464,572004986129932341),(1467,262471398990104467996261335084),(1472,12618716914054838526007),(1476,10367493555622657843225),(1479,1116976278525190177),(1480,136354743648359),(1484,702645111263600673),(1488,15436906617),(1494,125358352932996),(1496,140754200207513),(1497,26296350433634148407255060),(1498,1035951066040688711),(1499,3468379734762796032020),(1500,12618969118932505993271),(1504,125357211459648),(1505,125354795540508),(1506,126456723087424),(1507,139653412798585),(1516,7181353014),(1518,16711950551),(1519,1013430876867567812),(1522,1144050652847726647),(1526,139654688702590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722620 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x26c3b980c50da5 0x14c429680f300a2 0x295c13d8429007e 0xfb400381150062) (w 0x264434403f806e 0x17ac2f0835302da 0x136406189470c42 0x2ec1b3870906f2)) (q (w 0xf8c140836d01f2 0x1e043ba80370eba 0x7401f80070a5a 0x16a01fc0070a62) (w 0x15dc2bc877d0dda 0xdc003801d007e 0xfe01b8719003b 0xb1c08a81db1765))) (q (q (w 0x740f6803680a3 0x176c26c84108133 0xd9c07c891903fa 0xc6a04dc2810686) (w 0x22c42fa828d0452 0x292417985e71032 0xa041a185890136 0x76c3e780a7016e)) (q (w 0x45402880990f9a 0x1c2968037005e 0x1292028c01d058e 0x3dc0b9844b0bba) (w 0xb1c0d3812101de 0x30e23c80368133 0xe1c1e8822f0681 0x2dc38181190c06)))) (q (q (q (w 0x112c0a68116818b 0xd9c15e80c30b1e 0x1dac3b681a7058e 0x7401880510ece) (w 0x1c2968037005e 0x151c06685e680a3 0x1a9204ec2c7013a 0x2ecc0c081a3009e)) (q (w 0x1bac22f83fd0146 0x14ac04e8a8b1086 0xdc07c8007083e 0xc6a027c01d058e) (w 0x7f42fa85db07d2 0x29c2c4809b05e6 0xa041a18933016e 0xd9c3da82c701f2))) (q (q (w 0x7402787b3031a 0x144003852d005e 0x1ec3b1404f806e 0x1c2988051009e) (w 0xd9c0a6882a809f 0x1dac05d83e30062 0x74027852d0f46 0x740c68007006e)) (q (w 0x21e2027c0070a62 0x15dc01f87d50062 0x146003804f0ada 0x1ea402881410d6d) (w 0xd9c15e82c70fda 0x742bb87d5034e 0x15b4296803f0fce 0x14601b8007009e))))) (q (q (q (q (w 0x170427784f3032d 0x12942c488230c66 0x5cc05b844b07a6 0x1ee0d382c70132) (w 0xf4029834b0d49 0xa43f687a9024a 0x69c2c7844b0442 0x112c06282c706ce)) (q (w 0x3bc07b807b0b1e 0x69c1b382bd00a2 0x1f9c3f682c70442 0x15dc01f87a90faa) (w 0x14b400e804f0ada 0x202a00ec037000e 0x2ca01bc0f30916 0x15e402d403d9762))) (q (q (w 0x1dc1b38b71007a 0x7403e80610402 0x1daa01ec0070062 0x14b43f385310cf2) (w 0x14c448b8772807f 0x1c01f836709d2 0x7403e803d10f2 0xf6003852b0062)) (q (w 0x14c43648b710d61 0x16cc360852b06ce 0xfe1c4807d0a5a 0xf40038031003a) (w 0x13e03c8200807b 0x27cc2a9816b0439 0x20841cd867f0746 0x25542a386210c4e)))) (q (q (q (w 0xf8c003852b00ee 0xc400e807d088e 0x12fc0274051807a 0x1c100836700a2) (w 0x146018801d00fa 0x14b4028852b0119 0x111c028897b000e 0x7403e803d07c6)) (q (w 0xc400e803f0062 0x14ac3644007800e 0xc625b8006803b 0x1c01d80b7020d) (w 0xf626d80068077 0xfe36980c90d1d 0x1dca028c4c50ed1 0x1f0202dc7650a6a))) (q (q (w 0xe4a030c7e70a6a 0x93c04040779102 0x21dc3ff843f0172 0x11fc2d084a106ee) (w 0x20e432e88210a8e 0x150433188710cb6 0xc43b38079800e 0x14f43c7407b805e)) (q (w 0x14f43de407980f2 0x1e603d80790103 0x1ee00380fb0ef5 0xfe0da81bd007d) (w 0x15f428f820703ad 0x2341ef8368811b 0x1d8c05d86f50da6 0x15f413d803f002e)))))) (q (q (q (q (q (w 0x1c2a086650b5a 0xfc198875c807f 0xbc01887650ed6 0xc603c80070a82) (w 0xc403c853d00f5 0x150433285ff11e6 0x122c03b4031800e 0x19942d6865b01e6)) (q (w 0x1f3a01fc0070a82 0xfa03bc4e3157e 0x196c40b8ac1068a 0xc601880070a82) (w 0xfe3c485350ef5 0x14e403cc5330f91 0x236018807b80c2 0x191c3b980290239))) (q (q (w 0x19942f6865b0076 0x1c2a0865d10c6 0x2aba014c7a90fce 0x5d40da8773142e) (w 0x9ec01487d50afa 0x19942f687890dd6 0x1822014c0070a82 0x1f843cd87cd04de)) (q (w 0xc0c021403b8a66 0x2abc4a883eb081a 0x1b2c3b5846d0502 0xca40ba81b508be) (w 0x17b43cd87810dc6 0x205c01d824501e6 0x16b459680290cb6 0x198c43880310cca)))) (q (q (q (w 0x14cc003808d0a82 0x16b40188b2d0052 0x1c04685410cca 0x29c17b843a8053) (w 0x283418f832506ae 0x2c54440880700ae 0xb1c0798997031a 0x165c2d685ff0052)) (q (w 0x150432e88210cca 0x1fb2014c007011a 0xa2018c7c30a6a 0x1b02014c00709b6) (w 0xee01486bb0a72 0x10e16183e90d25 0x1ac201dc6890075 0xa4360803b0a76))) (q (q (w 0xa429986c08077 0x23401d86c8811b 0xa600384db0052 0xee17a83bb11fd) (w 0x2363ef85350f7d 0x1b7204cc53b0ec5 0x1a04dc6eb0a6a 0x5c43bd409d894e)) (q (w 0x2d43bd40a78f7a 0x2d635a81c08167 0x1f0205bc44713cd 0x2ca05cc53b0a7a) (w 0x2442059c7c90a22 0x1c5d080070a72 0x52400182a28177 0x17b4178804311fe))))) (q (q (q (q (w 0x1cf433a866b0bfe 0xa3c0e684c509da 0xbd41638347051a 0xa0425f86b5000e) (w 0xd241bf40c38a8e 0x9ec2be8103157a 0x30c03c40c58052 0x1f0c22c80c50ef6)) (q (w 0x1e412280b280f3 0x1ad400383890eca 0x1e629c80b90176 0x10c0a480031669) (w 0x33414785f70bce 0x1ad417a82c7068e 0xe2a380070502 0xc3c081bb01c5))) (q (q (w 0xa420d87e1097e 0x13ec06087808007 0x1ecc37a85410042 0x1c01486b50006) (w 0x1f3403087c10ed6 0xe05c80bb00f2 0x43c00c801101d1 0x238a008c0cb0216)) (q (w 0xa4065880f00ce 0x4600880288033 0xc344807f000d 0x1c299876080cf) (w 0x15d40cc406780ce 0x1c35a825a80f3 0x314344875c80ff 0x80c03384590a76)))) (q (q (q (w 0x1dca03fc07f0006 0x1c29d853314c2 0x1e22059c00300fe 0x2e622c8533018a) (w 0xa409980f5026d 0x1fc05980b88177 0x19e03380030406 0x9143dd86890131)) (q (w 0xc101800f00ce 0x1c5d08067800e 0x149418c81be80ff 0xbb42df864108ca) (w 0x64405f8357161e 0x10843f080930d3e 0x165c2ff84bf058e 0x150432e88210cca))) (q (q (w 0x80c20285bd00fe 0x1c00180670052 0x1fc397876a80ff 0x19c2a086650bda) (w 0x1f9a03fc003000e 0xa443b5868900f2 0x19c2de807f0f02 0x1c00184050406)) (q (w 0x2f6405a40678052 0x14ec02d407f800e 0x16e265806700fe 0xb1c391835703c5) (w 0xe540ca80070d6a 0x165c2ff819508f2 0x36c33188710cca 0x19c2a0865d1042))))))) (q (q (q (q (q (q (w 0x1c18b805b0996 0x1fe379806680b7 0x1c2658af100cd 0x514033409380b6) (w 0x150433285ff0bda 0x16c26580930062 0x5941474093800e 0x2660148115051a)) (q (w 0x9342b3853910f1 0x37404c82bb0076 0xd402188dd0292 0x17fc2f685971072) (w 0x150455586650cb6 0xa041f684cb00ce 0x16c17a855d000e 0x19c04983970126))) (q (q (w 0xd602d80070996 0x73426284dd0119 0xb3c0938b3909da 0x150432e8821089a) (w 0xee00384cb00ce 0x6b419384170021 0xec04d40438052 0xee01a803f0086)) (q (w 0x17b435a81070cb5 0x1c03385410cca 0x4541b188f8807f 0x196c40b85ed0052) (w 0xa04147828d003e 0x1c2a086650b2e 0x19c003810108f2 0x132c01f803a803f)))) (q (q (q (w 0x20d45678958807f 0x150433285ed020a 0xfc0008043800e 0x7c15f82cd0f06) (w 0x132c1f680350076 0x11e41b180428003 0x205c33285ed0502 0x1c03385410cb6)) (q (w 0xec00f82bf059a 0x1b9200fc4cb07da 0x400f87ed0116 0x19c01d80290202) (w 0x1d72000c0070996 0x14ec527401f8a76 0xee33c80018002 0x7e01d8035003d))) (q (q (w 0x27c1bd814f02cd 0x9a40758113081a 0x1a3c2a88023025e 0x19fc472887113fa) (w 0xccc17487ff0cfa 0x19c0008477080a 0x36401d827b0996 0x8e00f8029035a)) (q (w 0xefc12f832b0a3d 0x38426a8371078e 0x8c11383750a12 0x9ec01d84050da6) (w 0x44ba853b003e 0x19a00fc4cb00ce 0x8e00384cb094e 0x6b4008403b8002))))) (q (q (q (q (w 0x1dec29e875c8023 0xec29d8764807f 0x443694043803e 0x10c20b853d12ea) (w 0xfc00084cb00ce 0xa401a801f0076 0xe5c42087788003 0x1eec5c087c88023)) (q (w 0x150432d8817048a 0x42658067000e 0x132c03383b10046 0x2dc3b1401f800e) (w 0x1974410853b0eba 0x132c0338001003e 0x1f22011c0070a82 0x9143dd8789071e))) (q (q (w 0x1c00084cb00ce 0x91401940238046 0xce00f80070002 0x1d8c3bb84bf0955) (w 0x20e429d887100ee 0x197432d86631042 0x126400f86b50a82 0x19c0198477000e)) (q (w 0x1a01ac0010996 0x6201dc6b50866 0x109c3a68029035a 0x8c01980350eca) (w 0x132c03384990a7e 0xec400f80070002 0x600384cb00ce 0x136c000807f0f01)))) (q (q (q (w 0x22c3714019800e 0xa400387e70202 0x6400384db0002 0x1c03c8bc6803f) (w 0x7c1c480010052 0x18200cc29f0032 0x1c000801909b6 0xc5404480ba8033)) (q (w 0x45e2401f8052 0x6541234023800e 0x17fc2cb882110e2 0x1504332865d0cc6) (w 0x435a87e100ce 0x8c26d82c7000e 0x42f24023800e 0x2f1a00cc0070032))) (q (q (w 0x400380190a6e 0x434485e48033 0x89a019c0070032 0xba419b82ad03de) (w 0x27f431888391386 0x42a881290d3e 0x77201ac4770052 0x4bc2e78109021a)) (q (w 0xf040d6801f006a 0x2e8413d89750042 0x1c0148001022a 0xa441c4800709b6) (w 0xa401980190046 0x1c000828a8033 0x4c5e340198032 0x4e00380010032)))))) (q (q (q (q (q (w 0x1f84033803b0f65 0xf400980190002 0x150442280dc8027 0x136c00140198382) (w 0xe0098405000e 0x14d4000809d178d 0x179400180070026 0x4c29e80070002)) (q (w 0xa0a001c35d0003 0xc4141400781ba 0x7c402f808e8027 0x1b1a00fc00104d6) (w 0x1aea010c6c30382 0x123a011c001061e 0x8e01185390006 0x1742e781bd00d5))) (q (q (w 0x15f400b80e7040a 0xc2e3853904f6 0xe5c35940178002 0x19e401140298d8e) (w 0x1242c9829a8047 0x171c13d82050b9e 0x1b02018c6b30002 0x19942f685331772)) (q (w 0x1aec2a0865b102e 0x8c01886c90a6a 0x10bc011c0030d8e 0xa7c1c6877c8067) (w 0xd601185410cca 0xd413d8aed0409 0x19942f685c70066 0xce00080230a82)))) (q (q (q (w 0xce01984db00f5 0xa6a01ac0010f09 0x14c2eb803b8146 0x42e3827b0b9e) (w 0x19942d6837c807b 0x198c438865b102e 0xfe01180330a82 0x1df429986690f99)) (q (w 0x19e401f87d5007a 0x19942d685ed0cb6 0xce01980230a82 0x19942ff80070025) (w 0x1e2a0865b1072 0x1c05385391789 0x1e01180330932 0xa7c003801702e1))) (q (q (w 0xbcc07f40078066 0x15041f687ab031a 0x20a40aa86d48027 0xae414e80a301ca) (w 0x131427686230e7a 0x2f12019c0010b8e 0x4c01987890a66 0x208433285ad007a)) (q (w 0x8c00385410cba 0x4e0788022800f 0x14047828912e1 0x47c00d805300ae) (w 0xbc1f680130246 0x85401181a7053e 0x1c37480e50486 0x1f6a009c0010b8e))))) (q (q (q (q (w 0x1cc4618a09063a 0x208441c85fd0c76 0x16942d185ab0b5a 0x1fa414f802f0026) (w 0x151c0d380bd05ea 0x1c01185390fca 0x1f4c2a382f50d0e 0xd41194013800e)) (q (w 0x1f4c14f80130f0e 0x4e00085c7000e 0x23a019c62d12a5 0x40298b5d04fa) (w 0x1c009814a807b 0x8c411a80248027 0x162c01e834d0146 0x7ac5ef83fd05de))) (q (q (w 0x111422984bd03ce 0x25a41d582a7087a 0x206441c80ed01e2 0x13fc28085f50bf6) (w 0xbd404b831f0152 0x1fa401784bf0a8e 0x8c08a81110826 0xa7c00b87870596)) (q (w 0x1f9400982e50dd2 0x400387c70a72 0x4e00387c70296 0x2542e180590009) (w 0xbc23c861f176e 0xfb400081a7053e 0x8b42ad40058fa6 0x18cc2ff882100aa)))) (q (q (q (w 0x29417182b70c76 0x48c00d8ac30706 0x69c0e3829f005e 0x5e165844d01f2) (w 0x18ec2ad84a504e9 0x16942d687971042 0x1422682cb002e 0x12fc29987e506ce)) (q (w 0x1fc43f4829f005e 0x69c43a8a930386 0x1f4c011801301f2 0x40694005800e) (w 0x173c5ad8204802f 0x171c00b827b01ce 0x1400dc7870002 0x1fbc4034005800e))) (q (q (w 0x2d9c3fc86a305e6 0x3e422f86790fe2 0xf60fe88de804b 0x2e3c07c80251446) (w 0x8c0098367022a 0x142e3827305e6 0x2f92002c001000e 0x4c00287e50a66)) (q (w 0x16003801b000e 0xc1c2458b890749 0x13b401c873c800f 0x171c07284bf00a2) (w 0x12407440138002 0x6e2e7820501ce 0x1d740ef827b0701 0x4c15c89df0eb2)))))))) (q (q (q (q (q (q (q (w 0x14cc27687730e7a 0x20842f2805106b2 0x12fc2e385410cba 0x11a009c001000a) (w 0x18c10281f30472 0x5c07380e90047 0x9600085c709ea 0x9ec00d40138026)) (q (w 0x6e00085c7002e 0x5c07380230f4d 0x143b885c709ea 0x2b2002c0010026) (w 0x60401b401388fe 0x1f2011c001060a 0xde002853f0a5e 0x17201cc52f0009))) (q (q (w 0x131407280270a2a 0x171c14b85450536 0xfe00080050a5a 0xec2fc4043862e) (w 0x3b425284710796 0x17d42fe881910e2 0x151c17a80a9063e 0x69c3e1852b0f92)) (q (w 0xae400085c7000a 0x1d9401785c7052a 0x14021841f0f7a 0xde00080370072) (w 0xa5c19782d50015 0x2a01cc0010a8a 0xee16a822500da 0x39c0748039052a)))) (q (q (q (w 0x171c29780170ef6 0xde01b8001000a 0x1a0c00fc01f0349 0x11dc03780650d4e) (w 0x39c00b80e905ea 0x1b042e382950572 0x10141c480030a5a 0x740008005083e)) (q (w 0xfc00180370d62 0x1a200ec005062e 0x3a400181f9003e 0x407385c7002e) (w 0xb5c5da803c803f 0x2a01ec0f905ea 0x40d282d904d6 0x9f449882b68017))) (q (q (w 0x1bac013805d04c2 0x14b429587d50016 0xc5c01f841f052a 0x39c2e3801701d2) (w 0xf4013c001000a 0x7415c80370a5a 0x171c14a841f003e 0x40028317007e)) (q (w 0x24400586d2803b 0x1d9c013836708ee 0x107c074801d0ed6 0xfc00b829501ce) (w 0x1429680370b8e 0xc200ec001062e 0x1b52001c01d0006 0x11dc00580cf12c2))))) (q (q (q (q (w 0xfc3c480e9052a 0x14ac00b80e70f02 0x7429685c70036 0x1401b800301f2) (w 0xe401f40038002 0x39c2e3801701d2 0x1df2005c001000a 0x39c20f80e90076)) (q (w 0x171c0058017052a 0x740018001000a 0xc00d875c8007 0x1ada001c025003a) (w 0x2342002c19b089a 0xe00085c70006 0x435d80090ef5 0x7fc0d089e28017))) (q (q (w 0x5e223847705ea 0xb6a00dc0010531 0x4072401d8002 0x9600081a4803f) (w 0x9e2013c0010d29 0x431f40318002 0xe60008304806f 0xb4a01dc00105c9)) (q (w 0x42ef403d8002 0x10e00080d6807f 0xb72023c00101bd 0x400440498002) (w 0x14600085c88013 0x762020c0010081 0x400a40558002 0x12e000804a802b)))) (q (q (q (w 0xe4202bc0010741 0x61c4b440018002 0x198202cc4510596 0x199202dcb77091a) (w 0x1d5202ec541071a 0x714359405f81e2 0x7143f240618d8e 0x34409940638f02)) (q (w 0x106c02181af002a 0x8601086b2802b 0x175402a815f0271 0xdc20b80471456) (w 0x10f412040438006 0x1c740bc4047806e 0x10e436a40558aba 0x151c02180470002))) (q (q (w 0xbc0108037087a 0x1f43e181c08043 0x8601780210ef6 0x13bc14385390f99) (w 0x151c0968a030e1e 0x208401b843d05ea 0x150432d88390cba 0x1df435e80030f96)) (q (w 0x843b387d30f7a 0x7d43dc4021805e 0xbc01087b50ef2 0x196c41c80548043) (w 0x10fc20340438a82 0x16c41338143010a 0x5f42c382130ba6 0x16ec47a80ed13fe)))))) (q (q (q (q (q (w 0x1a0416485f50bda 0x1a1c55981c70cc2 0x3c423f881f0026 0x10c3b887e905ea) (w 0x1e1a009c1a70a8e 0x84009875d085e 0x1f4c02e877c8027 0x14f4009c0210026)) (q (w 0x1e3c0e087c68043 0x4c14f8bd90042 0x1dea010c0130102 0x4e00980210a7a) (w 0x1e6200cc02f0031 0x6600c80218006 0x13643f285190481 0x4c1f680030fba))) (q (q (w 0x48a00cc0190fa6 0x168c2518323010e 0xbd4330882d0bea 0xc5e04043834e) (w 0x6600c8787008f 0x198c4388041146d 0x64009847f0a82 0x278a010c0470042)) (q (w 0x10417d847f088e 0x6401087870fa6 0x10e400040138026 0x1a9c2a3844d0a7a) (w 0x2418b86b9007e 0x14f421787768033 0x6600980190006 0x1b7c1d280530659)))) (q (q (q (w 0x17b42c081e7007e 0x1af42a086650b5a 0x1ebc29e87670012 0xbf200cc0130032) (w 0x10bc00980030012 0xc5c29e80008043 0x2094184803c8003 0x63c23f8a891462)) (q (w 0x54429e85130a8e 0xb4410e403d862e 0x154c2ab8309069e 0x1aa456382c10a8e) (w 0x18cc37088631042 0xfe423f85a109ba 0xc00083ed007a 0x1e6400980190042))) (q (q (w 0x600189110006 0x9c0b480510541 0x111c3dc801f006a 0x2acc4f1813b087a) (w 0x63c23f80f1060e 0xc02480090d8e 0xa7c3e982330fa6 0x4c00087c70162)) (q (w 0x6a009c52f0003 0x151c0d380a90572 0x14fc0ea86bb05ea 0x42b0801f08fe) (w 0x6429887648033 0x6600080130ef6 0x113448182df0ce5 0x75436e8b990fb2))))) (q (q (q (q (w 0x157400c80130ef6 0x200cc0010a7e 0x6600c80030156 0x1d9401f82090db9) (w 0x2452b84290a62 0x43de85470032 0xe5c3bf40018026 0x67a009c0030fba)) (q (w 0x4a00cc6e9089a 0xc2009c00109b2 0xe5c023402186ea 0x154422a86a2804f) (w 0x19fc43880190042 0x9c3c387e5111e 0x200cc00108ee 0x5c1d440118022))) (q (q (w 0x400c80110f0e 0x4600980010052 0xe5450983b50bb1 0x20b441784a304ce) (w 0xb5c021822b0492 0x225c42482f5034e 0xbc23b87e90f0e 0x4457380f9053e)) (q (w 0x14ec3b440118002 0x136c26e80030fae 0xf5c0018b908027 0x4600880130ee2) (w 0x28b2009c6790001 0x5e001853100e2 0x10da008c0130022 0x1b9a009c0030012)))) (q (q (q (w 0x214c35b82af05a2 0x110453e882713c6 0x151c23b819b089a 0x860018bc28033) (w 0x20e441f80af1021 0x93c15782d1102e 0x278c0d588530c62 0x11dc010844d1296)) (q (w 0x63c00084db0a8e 0x1ba407980188043 0x843d287e90fba 0x40088013007e) (w 0x1b643d840218006 0x1ee2013c4dd0006 0x8400980270db2 0x13a009c0110002))) (q (q (w 0x12010c003062e 0xc3eb86e106ce 0x1f8400c86e2800b 0x11dc01f800509b2) (w 0xbc01080f90a5a 0x2420280a1053e 0x5c00080110026 0x1605580018026)) (q (w 0x140018001121d 0x132c5d040018006 0xc3df852f0fba 0x1429c87d6800b) (w 0xb2002c0030f7e 0x40c37080118596 0xc35f800100ae 0x14000800f0f62))))))) (q (q (q (q (q (w 0x1415580138006 0x6633c8004802f 0x6f437082770d39 0x643b48039007e) (w 0x19942d680170efe 0x400787b10a82 0x1600180050026 0x1f7400c85310ed1)) (q (w 0x1374002c003000a 0x25a421e8036801f 0x16416581870f72 0x14bc00080150dd2) (w 0x4c5ee80b08027 0x2f7436340138002 0x4007807d0026 0x5600e804c8027))) (q (q (w 0x184004852f0f0d 0x4009800b001e 0x1242e882e08017 0x4e13d857d036a) (w 0x168c164883902c5 0x151c406811f0b4e 0x340a38166802f 0x14242838025033a)) (q (w 0x10d40ad80750a36 0x6cc13e83df0396 0x20e40e4400d8006 0x1d542d285a31042) (w 0x3c42a380050fea 0x2d44283851a8033 0x14c0e5800d02b6 0x9340a9401d8032)))) (q (q (q (w 0x2a4229844509e2 0x864268033012e 0x168c27e846d0ac9 0x2eb408d851d0962) (w 0xff455880a31496 0xc000841317be 0x11441a88942804b 0x1ba408a87b9169a)) (q (w 0x994131805a804f 0x2d74403805f0b46 0x3c43d287e90d46 0x14c051800c8053) (w 0xa40418019002e 0x1fa400284d90fca 0xc1c000803b0f72 0x10f43b880f1038e))) (q (q (w 0x2c08a800f171e 0xd542428660801b 0x1d542d285a304c6 0x1fa43518b5d100e) (w 0x7200bc0f10f4a 0x5c04183df04fa 0x13644f587e50146 0x401d87b90fd2)) (q (w 0xb2407881c7060e 0x1408a8b8f12d2 0x3c00680030ee2 0x4c3c3853d0016) (w 0x82006c00f0002 0x151c165836b038e 0x5e18380f10306 0x2d74013845d0049))))) (q (q (q (q (w 0x18c0258507037a 0x9ec00a861b09b2 0x3c40c185470aba 0x5c3c3857d060e) (w 0x1fa43d286e90ee2 0x3429e80030002 0x2f74002800f0016 0x3c00285490002)) (q (w 0x40c00886e88017 0x1b1c00487870002 0x153426c83d68013 0x2c00280010aba) (w 0x2c00780090f72 0x3633c800a8013 0xb2c00d801f0dd1 0x24007802b0572))) (q (q (w 0xf8c47340118016 0x3c2a380110f72 0xdba008c00b0012 0x86419d833d04b2) (w 0x1c0298b5d037a 0x9ec2be855d053e 0x1e00080130dd2 0x1f945ae83670045)) (q (w 0x1c3b880450a76 0x3c008878704f6 0x600580010012 0x1400684d91459) (w 0x1d843f840018002 0x2e82002c0030002 0x1e00180050a66 0x1c3ee853307e1)))) (w 0x2fb4002c003000a 0x1429580030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h62 h64 h79 h92 h120 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722620 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1027,(R (R Z2168 u105 105) u122 122),Z3620⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1239 57),Z2394,Z3886⟩,⟨(R u15 Z529 15),(R u15 Z1569 15),Z2824,Z3991⟩,⟨Z777,(R u52 (R u36 Z1830 36) 52),Z3318,Z4072⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1068 85),Z2262,Z3718⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1363 u28 28) u59 59),(R Z2459 u64 64),Z3913⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1630 u64 64),(R u120 (R Z2911 u116 116) 120),Z4012⟩,⟨Z793,(R u101 Z1933 101),Z3417,Z4092⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),Z2333,Z3810⟩,⟨Z478,(R u62 Z1510 62),(R u52 Z2554 52),Z3933⟩,⟨(R u15 Z622 15),(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4033 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z3495,Z4126⟩⟩,⟨⟨Z175,Z1182,Z2370,Z3861⟩,⟨Z502,Z1543,(R u37 (R u21 Z2710 21) 37),Z3953⟩,⟨Z717,(R Z1762 u100 100),(R (R Z3233 u59 59) u64 64),Z4052⟩,⟨Z929,(R Z2059 u100 100),Z3569,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1039 u92 92) u116 116),(R (R Z2193 u44 44) u59 59),Z3658⟩,⟨Z375,(R u57 Z1251 57),(R u15 Z2400 15),Z3899⟩,⟨Z541,(R u15 Z1573 15),(R u120 Z2839 120),Z3997⟩,⟨(R u15 Z781 15),(R u101 Z1889 101),Z3325,Z4078⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),(R Z2271 u100 100),Z3724⟩,⟨Z463,(R Z1367 u59 59),Z2472,Z3920⟩,⟨Z600,Z1635,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4018 u20 20)⟩,⟨Z797,(R u101 Z1938 101),Z3436,Z4101⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),Z2342,Z3820⟩,⟨Z484,(R u62 Z1515 62),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3939⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R u62 (R u57 Z3111 57) 62),Z4037⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),Z3519,Z4132⟩⟩,⟨⟨Z184,Z1213,(R Z2380 u126 126),Z3868⟩,⟨Z506,Z1553,(R u101 (R u85 Z2736 85) 101),Z3958⟩,⟨Z722,(R u36 Z1774 36),(R Z3237 u59 59),Z4057⟩,⟨Z954,(R u57 Z2076 57),Z3575,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1050 21),(R Z2218 u105 105),Z3668⟩,⟨Z405,(R (R Z1312 u28 28) u58 58),Z2411,Z3903⟩,⟨Z548,Z1586,(R u120 Z2889 120),Z4001⟩,⟨(R u15 Z785 15),(R u101 Z1898 101),Z3333,Z4084⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),(R u37 Z2278 37),Z3758⟩,⟨Z470,Z1470,Z2482,Z3924⟩,⟨Z613,Z1648,(R u123 (R u121 Z3029 121) 123),(R Z4023 u20 20)⟩,⟨Z817,(R u37 Z1959 37),Z3446,Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1145 21),(R u62 Z2348 62),Z3830⟩,⟨Z491,(R u62 Z1520 62),Z2613,Z3944⟩,⟨Z671,(R u36 Z1726 36),(R u62 Z3178 62),Z4042⟩,⟨(R Z906 u20 20),(R u36 Z2016 36),Z3525,Z4136⟩⟩,⟨⟨Z284,Z1219,Z2385,Z3876⟩,⟨(R u15 Z518 15),Z1558,(R u62 Z2771 62),Z3983⟩,⟨(R u15 Z731 15),(R Z1813 u100 100),(R u120 Z3298 120),Z4062⟩,⟨Z968,(R (R Z2138 u44 44) u58 58),Z3598,Z4166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1062 85),Z2255,Z3710⟩,⟨Z429,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2435,Z3908⟩,⟨Z567,Z1609,(R u120 (R Z2907 u116 116) 120),Z4006⟩,⟨Z789,(R u37 Z1909 37),Z3341,Z4088⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1104 85),(R u101 Z2317 101),Z3763⟩,⟨Z474,Z1500,Z2486,Z3929⟩,⟨(R Z617 u92 92),Z1656,(R u123 (R u121 Z3039 121) 123),(R Z4027 u20 20)⟩,⟨Z821,(R u37 Z1970 37),Z3465,Z4121⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1169 85),Z2359,Z3854⟩,⟨Z498,Z1532,(R u52 (R u36 Z2650 36) 52),Z3948⟩,⟨Z697,Z1755,(R u62 (R Z3183 u58 58) 62),Z4047⟩,⟨Z923,(R u120 Z2051 120),Z3551,Z4142⟩⟩,⟨⟨(R Z296 u69 69),Z1225,(R u15 Z2389 15),Z3881⟩,⟨Z522,Z1562,(R u120 Z2792 120),Z3987⟩,⟨(R u15 Z747 15),(R u36 Z1822 36),(R u120 Z3308 120),Z4068⟩,⟨Z972,Z2158,Z3616,Z972⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1036 u92 92),(R Z2169 u122 122),Z3641⟩,⟨Z353,(R u57 Z1242 57),(R u15 Z2395 15),Z3895⟩,⟨(R u15 Z530 15),(R u15 Z1570 15),(R Z2829 u56 56),Z3992⟩,⟨(R u15 Z778 15),(R u52 (R u36 Z1837 36) 52),Z3321,Z4073⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1069 85),Z2265,Z3719⟩,⟨Z459,(R (R Z1364 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3915⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R u57 Z2924 57),Z4015⟩,⟨Z794,(R u101 Z1934 101),Z3432,Z4093⟩⟩,⟨⟨(R u1 Z104 1),Z1129,(R u62 Z2335 62),Z3813⟩,⟨Z479,Z1511,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3934⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1672 1) 37),(R u123 Z3084 123),Z4034⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z3500,Z4127⟩⟩,⟨⟨Z178,Z1190,Z2373,Z3863⟩,⟨Z503,(R Z1548 u126 126),(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨Z718,Z1765,(R (R Z3234 u59 59) u64 64),Z4054⟩,⟨Z930,(R u57 Z2067 57),Z3570,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1040 u92 92) u116 116),(R (R Z2194 u44 44) u59 59),Z3661⟩,⟨Z400,Z1288,(R u15 Z2401 15),(R Z3900 u20 20)⟩,⟨Z542,Z1580,(R u120 Z2840 120),Z3998⟩,⟨(R u15 Z782 15),(R u101 Z1890 101),Z3327,Z4081⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1078 21),(R Z2273 u100 100),Z3735⟩,⟨Z465,(R u123 Z1387 123),Z2475,Z3921⟩,⟨Z602,Z1636,(R u123 (R u121 Z3026 121) 123),(R Z4019 u20 20)⟩,⟨Z814,(R u101 Z1939 101),Z3437,Z4102⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R u62 Z2343 62),Z3821⟩,⟨Z486,(R u62 Z1516 62),Z2594,Z3941⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R u62 (R u57 Z3112 57) 62),Z4039⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),Z3521,Z4133⟩⟩,⟨⟨(R Z189 u100 100),(R u120 Z1215 120),(R Z2381 u126 126),Z3873⟩,⟨Z512,Z1554,(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨Z723,Z1782,(R Z3261 u125 125),Z4058⟩,⟨Z956,(R u57 Z2080 57),Z3578,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 (R Z1059 u5 5) 21),Z2250,Z3670⟩,⟨(R u1 Z408 1),(R (R Z1314 u28 28) u58 58),Z2413,Z3904⟩,⟨(R Z564 u79 79),Z1588,(R u120 Z2899 120),Z4002⟩,⟨(R u15 Z786 15),(R u101 (R Z1904 u69 69) 101),Z3334,Z4085⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),Z2299,Z3759⟩,⟨Z471,(R u85 Z1475 85),Z2483,Z3925⟩,⟨(R Z614 u92 92),(R Z1653 u92 92),(R u123 (R u121 Z3036 121) 123),(R Z4024 u20 20)⟩,⟨Z818,(R u37 Z1960 37),Z3454,Z4117⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R u62 Z2349 62),Z3833⟩,⟨Z495,Z1521,(R Z2620 u59 59),Z3945⟩,⟨Z678,(R u36 Z1727 36),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4043⟩,⟨Z920,(R u36 Z2022 36),Z3545,Z4138⟩⟩,⟨⟨Z285,(R u120 Z1221 120),(R u15 Z2386 15),Z3878⟩,⟨(R u15 Z519 15),(R u15 Z1559 15),(R u62 Z2773 62),Z3984⟩,⟨(R u15 Z736 15),(R Z1814 u100 100),(R u120 Z3299 120),Z4064⟩,⟨Z969,(R (R Z2140 u44 44) u58 58),Z3613,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1064 85),Z2256,Z3713⟩,⟨(R u65 Z434 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3909⟩,⟨(R Z586 u28 28),(R Z1627 u28 28),(R u120 (R Z2908 u116 116) 120),Z4007⟩,⟨Z790,(R u37 Z1911 37),Z3399,Z4089⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1107 85),(R (R Z2325 u105 105) u125 125),Z3764⟩,⟨Z475,Z1501,Z2487,Z3930⟩,⟨Z618,(R Z1657 u92 92),(R u123 (R u121 Z3040 121) 123),(R Z4028 u20 20)⟩,⟨Z822,(R u37 Z1972 37),Z3467,Z4123⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1170 85),Z2362,Z3858⟩,⟨Z499,Z1537,(R u52 (R u36 Z2655 36) 52),Z3950⟩,⟨Z701,Z1758,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4049⟩,⟨Z924,Z2052,Z3563,Z4143⟩⟩,⟨⟨(R u15 Z308 15),(R u120 Z1226 120),Z2390,Z3882⟩,⟨(R u15 Z524 15),(R u15 Z1563 15),(R Z2804 u126 126),Z3988⟩,⟨(R u15 Z748 15),(R u52 (R u36 Z1824 36) 52),Z3309,Z4069⟩,⟨Z988,(R (R Z2164 u105 105) u122 122),Z3617,Z988⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1037 u92 92) u116 116),Z2170,Z3654⟩,⟨Z363,(R u57 Z1245 57),(R u15 Z2398 15),Z3896⟩,⟨(R u15 Z531 15),Z1571,(R u120 Z2837 120),Z3995⟩,⟨(R u15 Z779 15),(R (R u36 Z1840 36) u44 44),Z3322,Z4074⟩⟩,⟨⟨Z61,(R u85 Z1073 85),Z2268,Z3721⟩,⟨Z460,(R (R Z1365 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3917⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),(R u57 Z2925 57),Z4016⟩,⟨Z795,(R u101 Z1936 101),Z3433,Z4097⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),(R u62 Z2339 62),Z3816⟩,⟨Z480,Z1512,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3935⟩,⟨Z651,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4035⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1988 101),Z3505,Z4128⟩⟩,⟨⟨Z179,Z1196,(R Z2378 u126 126),Z3864⟩,⟨Z504,(R Z1550 u126 126),(R u37 (R u21 Z2719 21) 37),Z3955⟩,⟨Z719,(R u36 Z1770 36),(R Z3235 u64 64),Z4055⟩,⟨Z934,(R u57 Z2070 57),Z3572,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1041 u92 92) u116 116),(R (R Z2195 u44 44) u59 59),Z3663⟩,⟨Z403,(R (R Z1310 u28 28) u58 58),(R u15 Z2402 15),Z3901⟩,⟨Z546,Z1583,(R u120 Z2841 120),Z3999⟩,⟨(R u15 Z783 15),(R u101 Z1891 101),Z3328,Z4082⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1080 21),(R Z2274 u100 100),Z3742⟩,⟨Z466,(R (R Z1388 u89 89) u92 92),Z2476,(R Z3922 u20 20)⟩,⟨Z604,Z1646,(R u123 (R u121 Z3027 121) 123),(R Z4020 u20 20)⟩,⟨Z815,(R u101 Z1941 101),Z3439,Z4114⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),(R u62 Z2345 62),Z3823⟩,⟨Z488,(R u62 Z1518 62),(R u52 Z2601 52),Z3942⟩,⟨(R (R Z668 u69 69) u79 79),Z1712,(R u57 Z3117 57),Z4040⟩,⟨Z883,Z2009,Z3522,Z4134⟩⟩,⟨⟨(R Z190 u100 100),Z1216,Z2382,Z3874⟩,⟨Z515,(R u15 Z1556 15),Z2753,(R Z3981 u20 20)⟩,⟨(R u15 Z725 15),Z1785,(R u120 Z3295 120),Z4059⟩,⟨(R Z959 u20 20),Z2117,Z3579,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1060 85),Z2252,Z3707⟩,⟨(R u1 Z411 1),(R (R Z1335 u89 89) u92 92),Z2414,Z3905⟩,⟨Z565,(R Z1605 u79 79),(R u120 Z2900 120),Z4003⟩,⟨(R u15 Z787 15),(R u37 Z1907 37),Z3337,Z4086⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1086 21),(R u101 Z2304 101),Z3760⟩,⟨Z472,(R u85 Z1481 85),Z2484,Z3926⟩,⟨(R Z615 u92 92),(R Z1654 u92 92),(R u123 (R u121 Z3037 121) 123),(R Z4025 u20 20)⟩,⟨Z819,(R u37 Z1961 37),Z3458,Z4118⟩⟩,⟨⟨Z146,(R u85 Z1157 85),Z2351,Z3835⟩,⟨Z496,Z1527,(R (R Z2643 u113 113) u116 116),Z3946⟩,⟨Z687,Z1729,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4044⟩,⟨Z921,(R u36 Z2029 36),Z3546,Z4140⟩⟩,⟨⟨Z287,Z1222,Z2387,Z3879⟩,⟨Z520,Z1560,(R Z2776 u56 56),Z3985⟩,⟨(R u15 Z737 15),(R Z1815 u100 100),Z3300,Z4065⟩,⟨Z970,(R (R Z2141 u44 44) u58 58),Z3614,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1065 85),Z2259,Z3715⟩,⟨(R u65 Z437 65),(R (R Z1339 u89 89) u122 122),(R Z2457 u44 44),Z3910⟩,⟨(R Z587 u44 44),(R (R Z1628 u28 28) u64 64),(R u120 Z2909 120),Z4008⟩,⟨Z791,(R u37 Z1913 37),Z3403,Z4090⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1110 85),Z2329,Z3773⟩,⟨Z476,(R u62 Z1504 62),Z2511,Z3931⟩,⟨(R u15 Z619 15),(R Z1658 u92 92),(R u123 (R u121 Z3041 121) 123),(R Z4029 u20 20)⟩,⟨Z823,(R u37 Z1974 37),Z3488,Z4124⟩⟩,⟨⟨Z172,(R u85 Z1171 85),Z2366,Z3859⟩,⟨Z500,Z1538,(R u52 (R u36 Z2661 36) 52),Z3951⟩,⟨Z707,(R Z1760 u100 100),Z3211,Z4050⟩,⟨Z925,(R u120 Z2053 120),Z3564,Z4145⟩⟩,⟨⟨(R u15 Z309 15),(R u120 Z1227 120),(R u15 Z2391 15),Z3883⟩,⟨(R u15 Z525 15),(R u15 Z1565 15),Z2806,Z3989⟩,⟨(R u15 Z749 15),(R u36 Z1825 36),(R u120 Z3310 120),Z4070⟩,⟨Z1016,(R (R Z2166 u105 105) u122 122),Z3618,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1038 u116 116),(R (R Z2191 u44 44) u59 59),Z3656⟩,⟨Z372,(R u57 Z1248 57),Z2399,Z3898⟩,⟨Z532,(R u15 Z1572 15),(R u120 Z2838 120),Z3996⟩,⟨(R u15 Z780 15),(R u37 (R Z1888 u5 5) 37),Z3323,Z4076⟩⟩,⟨⟨(R u65 Z63 65),(R u85 (R Z1075 u69 69) 85),(R Z2270 u100 100),Z3722⟩,⟨Z462,(R (R Z1366 u28 28) u59 59),Z2468,Z3918⟩,⟨Z598,Z1634,(R u57 Z2928 57),(R Z4017 u20 20)⟩,⟨Z796,(R u101 Z1937 101),Z3434,Z4098⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R u62 Z2341 62),Z3817⟩,⟨Z481,(R u62 Z1513 62),(R (R Z2590 u113 113) u116 116),Z3937⟩,⟨Z654,(R u37 (R u1 Z1678 1) 37),(R u62 (R u57 Z3106 57) 62),Z4036⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1997 101),Z3517,Z4130⟩⟩,⟨⟨Z181,(R (R Z1205 u20 20) u56 56),(R Z2379 u126 126),Z3866⟩,⟨Z505,(R Z1551 u126 126),(R u37 (R u21 Z2720 21) 37),Z3956⟩,⟨Z720,(R u36 Z1773 36),(R (R Z3236 u59 59) u64 64),Z4056⟩,⟨Z936,(R u57 Z2074 57),Z3574,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1046 21),(R Z2196 u59 59),Z3665⟩,⟨Z404,(R (R Z1311 u28 28) u58 58),Z2409,Z3902⟩,⟨Z547,Z1584,Z2858,Z4000⟩,⟨(R u15 Z784 15),(R u101 Z1894 101),Z3331,Z4083⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1081 21),Z2276,Z3756⟩,⟨Z469,(R u21 Z1449 21),Z2477,Z3923⟩,⟨(R Z612 u92 92),Z1647,(R u123 (R u121 Z3028 121) 123),(R Z4021 u20 20)⟩,⟨Z816,Z1958,Z3445,Z4115⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),(R u62 Z2346 62),Z3825⟩,⟨Z489,(R u62 Z1519 62),Z2607,(R Z3943 u20 20)⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1723 36),(R u57 Z3118 57),Z4041⟩,⟨Z903,Z2011,Z3524,Z4135⟩⟩,⟨⟨Z259,(R u120 Z1217 120),Z2383,Z3875⟩,⟨Z516,Z1557,(R u62 Z2770 62),(R Z3982 u20 20)⟩,⟨(R u15 Z727 15),Z1809,Z3296,Z4060⟩,⟨Z967,Z2135,Z3591,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1061 85),Z2253,Z3708⟩,⟨(R u1 Z420 1),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2416,Z3907⟩,⟨Z566,Z1606,(R u120 (R Z2906 u116 116) 120),Z4004⟩,⟨Z788,(R u37 Z1908 37),Z3339,Z4087⟩⟩,⟨⟨Z88,(R u85 Z1103 85),(R u101 Z2311 101),Z3762⟩,⟨Z473,(R u85 Z1487 85),Z2485,Z3927⟩,⟨(R Z616 u92 92),(R Z1655 u92 92),(R u123 (R u121 Z3038 121) 123),(R Z4026 u20 20)⟩,⟨Z820,(R u37 Z1969 37),Z3460,Z4119⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1166 85),Z2356,Z3841⟩,⟨Z497,Z1529,(R u52 Z2649 52),Z3947⟩,⟨Z694,Z1737,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4045⟩,⟨Z922,(R u120 Z2045 120),Z3547,Z4141⟩⟩,⟨⟨Z288,(R u120 Z1223 120),Z2388,Z3880⟩,⟨Z521,(R u15 Z1561 15),(R u120 Z2791 120),Z3986⟩,⟨(R u15 Z741 15),(R u52 (R u36 Z1821 36) 52),(R u120 Z3307 120),Z4066⟩,⟨Z971,(R (R Z2143 u44 44) u58 58),Z3615,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1066 85),Z2261,Z3716⟩,⟨(R u65 Z443 65),Z1341,(R (R Z2458 u44 44) u64 64),Z3911⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),(R u120 (R Z2910 u116 116) 120),Z4011⟩,⟨Z792,(R u101 Z1932 101),Z3412,Z4091⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),(R u62 Z2332 62),Z3789⟩,⟨Z477,(R u62 Z1507 62),Z2541,Z3932⟩,⟨(R u15 Z621 15),Z1659,Z3052,(R Z4031 u20 20)⟩,⟨Z830,(R u101 Z1985 101),Z3491,Z4125⟩⟩,⟨⟨Z173,Z1180,Z2368,Z3860⟩,⟨Z501,Z1540,Z2700,Z3952⟩,⟨Z713,(R Z1761 u100 100),(R (R Z3232 u59 59) u64 64),Z4051⟩,⟨Z927,(R u120 Z2057 120),Z3566,Z4147⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u120 Z1228 120),(R u15 Z2392 15),Z3885⟩,⟨Z528,Z1566,Z2823,Z3990⟩,⟨(R u15 Z750 15),(R u52 (R u36 Z1828 36) 52),Z3317,Z4071⟩,⟨Z1018,(R (R Z2167 u105 105) u122 122),Z3619,Z1018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
