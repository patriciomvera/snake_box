import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2510315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001460) (lf 57349) (lf 57349)) (lf 876589) (lf 1925339) (lf 69826438291503)) (node (node (lf 110512261111941) (lf 139651399532616) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607919) (lf 132505178579145) (lf 140203706269886)) (node (lf 3691192343) (lf 12684992669) (lf 12839366271999003951132) (lf 3162443)) (node (lf 1318945) (lf 55531042086981) (lf 486445941139456036) (lf 15435874328))) (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 15906480325) (lf 62129856946257)) (node (node (lf 113261375783055) (lf 14362280022) (lf 113261375783055) (lf 113261375783055)) (lf 3959857203) (lf 102157552558725185994768402) (lf 3252619)) (node (lf 18143619768341) (lf 69823216672815) (lf 69825498701903) (lf 3318163)) (node (lf 53328528744465) (lf 56629748359175) (lf 130857454854310) (lf 10469802012))) (node (node (node (lf 1006706695) (lf 131954281152576) (lf 1006706695) (lf 1006706695)) (lf 3288719375) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 7674638256168252833928) (lf 15772467302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642742935) (lf 119311441649815) (lf 3178789)) (node (lf 119859250946194) (lf 35738221944865) (lf 140202699579599) (lf 9663873040)) (node (lf 1351717) (lf 40136939708425) (lf 132506789404873) (lf 1335380))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 62128917192781) (lf 17248919741)) (node (lf 29139004497941) (lf 12819325083) (lf 6376087635) (lf 3211569)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 123709890896033) (lf 9664659472)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 62129722662957) (lf 1376340)))) (node (node (node (node (lf 1106053) (lf 876596) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 6241787981) (lf 140203907735783)) (node (node (lf 9887797121271134789636) (lf 15435874388) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751766673) (lf 132505178579089) (lf 141304358904033)) (node (lf 47832447000599) (lf 4362592315) (lf 15101305037) (lf 3293515)) (node (lf 6509830173) (lf 97926681079912863791333380) (lf 61029942616135) (lf 983064))) (node (node (node (lf 4630683653) (lf 12214796342) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 5436465223) (lf 508967238281003088)) (node (node (lf 44533509398537) (lf 15033262176) (lf 44533509398537) (lf 44533509398537)) (lf 33538661834789) (lf 50583239802948) (lf 3178761)) (node (lf 13745371906056) (lf 140200686117051) (lf 6376087639) (lf 3260781)) (node (lf 123705863938193) (lf 98531217785703672605851654) (lf 130857387475110) (lf 131951865233436))) (node (node (node (lf 1543626759) (lf 13423370312) (lf 1543626759) (lf 1543626759)) (lf 7449468967) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 1812127763) (lf 16107044971) (lf 1812127763) (lf 1812127763)) (lf 12282282134) (lf 122060287959190) (lf 3162407)) (node (lf 51131384602653) (lf 292768064666468384) (lf 53332690051105) (lf 9664102416)) (node (lf 10773132750418740527108) (lf 468414498119122952) (lf 131957033582792) (lf 15436374118))) (node (node (node (lf 40133315338247) (lf 1597560) (lf 40133315338247) (lf 40133315338247)) (lf 62126769446959) (lf 62127843385361) (lf 69826438225983)) (node (lf 46732801155093) (lf 33539064504349) (lf 122060556427418) (lf 3309885)) (node (lf 2214780943) (lf 565315) (lf 8302034753247350751392) (lf 1335320)) (node (lf 127005875298439) (lf 876621) (lf 16175177933) (lf 15436415078)))) (node (node (node (node (lf 1204359) (lf 17046683700) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 5167947789) (lf 140203907735727)) (node (node (lf 112711552835717) (lf 983124) (lf 112711552835717) (lf 112711552835717)) (lf 132504104607913) (lf 132506252353681) (lf 17248952513)) (node (lf 3691175943) (lf 69823350956087) (lf 1008927827197264028) (lf 3293521)) (node (lf 4362346513) (lf 109964384813188) (lf 61029808136231) (lf 10469408796))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 7449731143) (lf 132507192107241)) (node (node (lf 2951695233922430500872) (lf 139653010145376) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988906012692) (lf 1761367) (lf 3326217)) (node (lf 10404369013426366930962) (lf 140200551866551) (lf 8523604055) (lf 3244399)) (node (lf 123156108116112) (lf 127008023060679) (lf 57731273498697) (lf 426019))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 62127843434569) (lf 811091)) (node (node (lf 10403111059) (lf 17046683755) (lf 10403111059) (lf 10403111059)) (lf 4094124083) (lf 15034163414) (lf 3326247)) (node (lf 88521223397525) (lf 106115691421857) (lf 53332622934048) (lf 9664364560)) (node (lf 94569074278532) (lf 119311039013063) (lf 893035) (lf 1335416))) (node (node (node (lf 40133852209157) (lf 117661166649416) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446929) (lf 101553901350691461298454544) (lf 69826371108926)) (node (lf 10470203538) (lf 11658630518499585654812) (lf 51133398294557) (lf 3195205)) (node (lf 4228079639) (lf 1614019) (lf 9445746396616225063072) (lf 12885426200)) (node (lf 128104984289447) (lf 1695949) (lf 1080994218401956012) (lf 1376376)))) (node (node (node (node (lf 1597587) (lf 12214501430) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 1140973575) (lf 126458199326806) (lf 1140973575) (lf 1140973575)) (lf 8855301943827497320616) (lf 6107603027) (lf 3162371)) (node (lf 118209782145171) (lf 4228341815) (lf 6510338139) (lf 3244381)) (node (lf 35736342732825) (lf 56630151028807) (lf 495453140528185382) (lf 109961632350236))) (node (node (node (lf 13221666949) (lf 12885721152) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 14027448519) (lf 132507057660081)) (node (node (lf 6493974569610265067656) (lf 16107044964) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34088551858214) (lf 47834259308566) (lf 3244315)) (node (lf 120409073868947) (lf 1144019321196298414) (lf 123710025162959) (lf 3187075)) (node (lf 417827) (lf 7896134315035445444742) (lf 66528037642341) (lf 1335363))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 62127843434513) (lf 8523833435)) (node (node (lf 29138736029715) (lf 17046683768) (lf 29138736029715) (lf 29138736029715)) (lf 8254906427) (lf 6376104027) (lf 3260715)) (node (lf 121506840682645) (lf 141300197728433) (lf 123710025212065) (lf 126453501706256)) (node (lf 56628540137479) (lf 8560262142083443769540) (lf 1941739) (lf 12886278208))) (node (node (node (lf 92918464454791) (lf 13422649416) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783081) (lf 132506252353743) (lf 140754603065566)) (node (lf 1677910035) (lf 12685107357) (lf 51132995575837) (lf 3211591)) (node (lf 423355958903881742) (lf 55530505183301) (lf 55531981545509) (lf 688152)) (node (lf 1044928033423917192) (lf 1695939) (lf 62129856897071) (lf 548916))))) (node (node (node (node (node (lf 155653) (lf 15033172020) (lf 155653) (lf 155653)) (lf 483375) (lf 1053962173398220994) (lf 69826438094895)) (node (node (lf 110512261177481) (lf 14362001492) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766697) (lf 114912724066449) (lf 17249067249)) (node (lf 5838675991) (lf 864795044787617948) (lf 15101305051) (lf 3195211)) (node (lf 2214830105) (lf 46734412128261) (lf 468429893160960036) (lf 876568))) (node (node (node (lf 4630585349) (lf 12214689846) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 15906611405) (lf 62129856946225)) (node (node (lf 113261375774854) (lf 139652339056726) (lf 113261375774854) (lf 113261375774854)) (lf 3557187603) (lf 51132995624981) (lf 3293443)) (node (lf 13745439023113) (lf 8523341879) (lf 6510338127) (lf 3342691)) (node (lf 53330676293657) (lf 56630687948871) (lf 1071984270166769830) (lf 126454307012636))) (node (node (node (lf 1543577607) (lf 12885884992) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 104465886920854) (lf 122609976533143) (lf 3195173)) (node (lf 1286173) (lf 292768064666468384) (lf 1144037465621479630) (lf 85771570872336)) (node (lf 55528894341157) (lf 44535120453641) (lf 132506789404841) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 62127843418129) (lf 140753327849660)) (node (lf 46731190542357) (lf 104466222637210) (lf 4501428942933745877018) (lf 3309873)) (node (lf 2214813719) (lf 1153027620231053472) (lf 141302345441489) (lf 139647641436176)) (node (lf 100616656707719) (lf 8560262142083443753096) (lf 13429734148749317144620) (lf 14362673238)))) (node (node (node (node (lf 1204357) (lf 1925172) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 7315529805) (lf 132507192058063)) (node (node (lf 86321394720901) (lf 876628) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607917) (lf 132506252353737) (lf 141304358904001)) (node (lf 3691175955) (lf 69823350956091) (lf 123709890863261) (lf 3342667)) (node (lf 2214797329) (lf 97926681115943859833552900) (lf 61029942616103) (lf 17046683672))) (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 6376005711) (lf 508967238281003056)) (node (node (lf 44533509529617) (lf 15772418144) (lf 44533509529617) (lf 44533509529617)) (lf 29140480991253) (lf 50583239802900) (lf 3211529)) (node (lf 17593863946248) (lf 106115691372719) (lf 8523604059) (lf 3309933)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 1908841) (lf 10469965852))) (node (node (node (lf 2617434119) (lf 688195) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 16040714383) (lf 1007715)) (node (node (lf 5570224147) (lf 16108052592) (lf 5570224147) (lf 5570224147)) (lf 104465886920854) (lf 118761685827734) (lf 3211559)) (node (lf 51131384569877) (lf 35738289045536) (lf 53332555735073) (lf 105562780467216)) (node (lf 10773348923200854310916) (lf 468418346611163144) (lf 131957033582760) (lf 1335403))) (node (node (node (lf 40133852209159) (lf 17046683715) (lf 40133852209159) (lf 40133852209159)) (lf 62125695688721) (lf 62128917192721) (lf 69827176546398)) (node (lf 29139004465157) (lf 35738221977645) (lf 1810525) (lf 3326269)) (node (lf 4228128791) (lf 581699) (lf 9445746397716005191840) (lf 1376280)) (node (lf 8486285992611741450374) (lf 745551) (lf 16175177901) (lf 1376363)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 7315628109) (lf 140203773452495)) (node (node (lf 918820095555379332) (lf 17046683732) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030800529) (lf 8265082710607389065360) (lf 17248821441)) (node (lf 5838659591) (lf 4362592303) (lf 1826911) (lf 3342673)) (node (lf 6509830161) (lf 112163408068740) (lf 495453140528414790) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 12885590080) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 5302181903) (lf 132507192107217)) (node (node (lf 2951695242168969052168) (lf 15435874404) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 29140413874196) (lf 52232641372183) (lf 3244301)) (node (lf 102814874558611) (lf 140200551833775) (lf 8523604047) (lf 3285391)) (node (lf 123158188531856) (lf 118210990497927) (lf 66528037642343) (lf 1335348))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 44535523123217) (lf 811059)) (node (node (lf 84672462880915) (lf 17047576702) (lf 84672462880915) (lf 84672462880915)) (lf 4094124059) (lf 14564376776) (lf 3162411)) (node (lf 103914654638235) (lf 106115691323553) (lf 436900847076114464) (lf 117657408552976)) (node (lf 1368103) (lf 114912455614601) (lf 909419) (lf 17046986878))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 11215908654132681342992) (lf 123709085573321) (lf 572024230268092478)) (node (lf 10000416900) (lf 11658617006051033448476) (lf 53332555767885) (lf 3227973)) (node (lf 6375563287) (lf 1630403) (lf 6913040483) (lf 548888)) (node (lf 792726454291169416) (lf 1679555) (lf 1957999) (lf 17047027838)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 9961593105863934074886) (lf 14362173526) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8855234388183685070992) (lf 5704933395) (lf 3187075)) (node (lf 118209782145159) (lf 69823216705591) (lf 53332690001999) (lf 3277149)) (node (lf 53328528777241) (lf 43435608825863) (lf 495452590436827174) (lf 10469670940))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 14966989007) (lf 141303419314353)) (node (node (lf 7674566190327676371080) (lf 983140) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34088551858198) (lf 51682885550102) (lf 3277083)) (node (lf 102265051635858) (lf 1581121) (lf 140202833862871) (lf 3219847)) (node (lf 811043) (lf 8486430125394151096454) (lf 62129454227529) (lf 1597603))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 53331750395977) (lf 8523833403)) (node (lf 46730922074131) (lf 4501284810151336230938) (lf 6241869907) (lf 3309867)) (node (lf 121506840682637) (lf 869299194305052832) (lf 123710025179297) (lf 9664552976)) (node (lf 10846928735012479320070) (lf 7969930299079227113608) (lf 1958123) (lf 1376323))) (node (node (node (lf 110510650499207) (lf 15772221512) (lf 110510650499207) (lf 110510650499207)) (lf 97318524493969) (lf 123709085573265) (lf 140754603065534)) (node (lf 30238247673875) (lf 106115557073053) (lf 12839366271999406669852) (lf 3227975)) (node (lf 423372451980984342) (lf 55531042054213) (lf 57731139018789) (lf 14362001432)) (node (lf 1044931881915957384) (lf 1794255) (lf 69826572574799) (lf 1597492))))) (node (node (node (node (node (lf 155655) (lf 819252) (lf 155655) (lf 155655)) (lf 876591) (lf 1679437) (lf 110620845065368920025317422)) (node (node (lf 900812294115631238) (lf 15033172052) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318390276241) (lf 132506252353741) (lf 17249067233)) (node (lf 30238247673863) (lf 1564735) (lf 123709890977949) (lf 3244363)) (node (lf 2214830097) (lf 55531042021381) (lf 486445941139210276) (lf 1925144))) (node (node (node (lf 2483134469) (lf 15772074038) (lf 2483134469) (lf 2483134469)) (lf 3020201997) (lf 15906480269) (lf 62129856716849)) (node (node (lf 1187857) (lf 15033204832) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 46734814781461) (lf 3326211)) (node (lf 144128933447761928) (lf 8523341871) (lf 8523620447) (lf 3178861)) (node (lf 53330676293649) (lf 56630687883271) (lf 127558852591782) (lf 10469859356))) (node (node (node (lf 2617319431) (lf 139650862661696) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 15436021862) (lf 1543675923) (lf 1543675923)) (lf 12752183462) (lf 122060287959238) (lf 3227941)) (node (lf 51131384569883) (lf 35738289143856) (lf 1843297) (lf 10939924496)) (node (lf 55528357404677) (lf 44535120437257) (lf 128108608430249) (lf 15033720928))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 62128917192777) (lf 2089087)) (node (lf 29138736029701) (lf 1548349) (lf 14967087323) (lf 3178813)) (node (lf 4228128795) (lf 1153027620096835744) (lf 123709622460577) (lf 10469212184)) (node (lf 127005875314855) (lf 647245) (lf 13429734148749316948012) (lf 15033761888)))) (node (node (node (node (lf 1335429) (lf 16107044916) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 6241755205) (lf 132507192058031)) (node (node (lf 95118293082253) (lf 1925204) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 123709085524113) (lf 141304358772929)) (node (lf 5838659603) (lf 35738356211759) (lf 15101304989) (lf 3178833)) (node (lf 4362346521) (lf 112713432342661) (lf 61029808365607) (lf 10940022812))) (node (node (node (lf 9463472261) (lf 12885450816) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 7449747535) (lf 508967238012370992)) (node (node (lf 1771031555610981269512) (lf 131956428636256) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 33538661720085) (lf 46734747664404) (lf 3227913)) (node (lf 17593863929864) (lf 140200686117047) (lf 69825364418639) (lf 3342701)) (node (lf 123708011454609) (lf 118211393167559) (lf 62129454243941) (lf 139648446742556))) (node (node (node (lf 4764917767) (lf 1597524) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 1712209) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 983147) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1531963) (lf 122060220711062) (lf 3227943)) (node (lf 2213753419977885646860) (lf 35738154827808) (lf 53332622934096) (lf 13087408144)) (node (lf 95119098552453) (lf 468418346611146760) (lf 131957033337000) (lf 1925283))) (node (node (node (lf 13745036271621) (lf 17047249022) (lf 13745036271621) (lf 13745036271621)) (lf 35737416605713) (lf 101553310987325458780586000) (lf 69827176546366)) (node (lf 46732801187861) (lf 35738221977629) (lf 53332555817045) (lf 3350935)) (node (lf 6375612439) (lf 680003) (lf 9445746397716005126304) (lf 426008)) (node (lf 8486322024707295297670) (lf 876623) (lf 132507057627309) (lf 1925288)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 6241755149) (lf 140203773452463)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607889) (lf 8855378520966094717072) (lf 141303419248833)) (node (lf 5838921751) (lf 69823350956079) (lf 53332690034775) (lf 3277139)) (node (lf 6510092321) (lf 1630279) (lf 495453140528414758) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 7449862223) (lf 132507192107185)) (node (node (lf 114910844559501) (lf 876644) (lf 114910844559501) (lf 114910844559501)) (lf 32988905898004) (lf 51682885648454) (lf 3293453)) (node (lf 120407060603027) (lf 864796144299327662) (lf 123710025195735) (lf 3309935)) (node (lf 303139) (lf 127008023109831) (lf 62129454243913) (lf 12215148598))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 62128917192783) (lf 679987)) (node (node (lf 1220629) (lf 16107110512) (lf 1220629) (lf 1220629)) (lf 8254890043) (lf 15034163400) (lf 3195179)) (node (lf 121506840682651) (lf 141300197744817) (lf 53332622835744) (lf 123154966773776)) (node (lf 56628540203047) (lf 128107668906183) (lf 876643) (lf 1376308))) (node (node (node (lf 9739988966106397196292) (lf 13422592072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11216124835161333678124) (lf 132505178595529) (lf 141304358887647)) (node (lf 10470203524) (lf 106115557187741) (lf 53332555767837) (lf 3293509)) (node (lf 6375858199) (lf 1613893) (lf 106993846205060452603936802) (lf 1597464)) (node (lf 1044931881915957412) (lf 1794253) (lf 69826572574823) (lf 12214255668)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 113809185431687) (lf 15772336214) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320592) (lf 6107619411) (lf 3195139)) (node (lf 100065692762246) (lf 8523341883) (lf 69825498701911) (lf 3293533)) (node (lf 53330676293661) (lf 56630687899719) (lf 128108608413863) (lf 117658213859356))) (node (node (node (lf 7231862348606289805445) (lf 12885778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 16040730831) (lf 141303419117745)) (node (node (lf 7674638256168252850316) (lf 17046683748) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 30239925518358) (lf 122610110881991) (lf 3293467)) (node (lf 119857237680274) (lf 35738356260913) (lf 140202833862863) (lf 3309947)) (node (lf 1351843) (lf 1646665) (lf 66527500738633) (lf 13423108168))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 62127843418185) (lf 13946306040904549089338)) (node (lf 46732801122323) (lf 12819341499) (lf 8255152219) (lf 3326251)) (node (lf 8117288054694580748428) (lf 1153027620231151792) (lf 123709890961617) (lf 15771762704)) (node (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 1941613) (lf 1597608))) (node (node (node (lf 110512261111943) (lf 131954818023496) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849705) (lf 132505178595473) (lf 140754602934462)) (node (lf 47830433718291) (lf 12953559213) (lf 12839366271999406604316) (lf 3293511)) (node (lf 423372451980984334) (lf 46734143692805) (lf 59930162274341) (lf 15033171992)) (node (lf 1044931881915941000) (lf 1925327) (lf 69826572574767) (lf 13422362676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 5436448837) (lf 110621361578709332567638062)) (node (node (lf 900812294115631236) (lf 819284) (lf 900812294115631236) (lf 900812294115631236)) (lf 132503030833321) (lf 123709085556881) (lf 17249067201)) (node (lf 47830433718279) (lf 35738356244535) (lf 14832853149) (lf 3260747)) (node (lf 4362346525) (lf 97926090784102505085681668) (lf 1892455) (lf 16107044888))) (node (node (node (lf 2483200005) (lf 131953610063926) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 1695823) (lf 62129722499121)) (node (node (lf 26940249612297) (lf 126458870415456) (lf 26940249612297) (lf 26940249612297)) (lf 3691405331) (lf 51132995510293) (lf 3350935)) (node (lf 17593863946260) (lf 106115691405495) (lf 69825364451415) (lf 3244397)) (node (lf 106113677893777) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 15771861020))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (lf 3154436111) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 12752183446) (lf 999917878962077846) (lf 3309861)) (node (lf 51129505521685) (lf 35738289143840) (lf 53332690051153) (lf 11275468816)) (node (lf 55528894275589) (lf 468418346611163204) (lf 132506789159081) (lf 1335396))) (node (node (node (lf 13745036271623) (lf 983107) (lf 13745036271623) (lf 13745036271623)) (lf 35737416622097) (lf 53331750363153) (lf 69827243663423)) (node (lf 46730922074117) (lf 35738222026805) (lf 14967070875) (lf 3277117)) (node (lf 6375612443) (lf 1597507) (lf 9445746397716005191888) (lf 286744)) (node (lf 127005875364007) (lf 745549) (lf 13429720636300764741676) (lf 1376356)))) (node (node (node (node (lf 1597573) (lf 983092) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 7315497029) (lf 140203907735759)) (node (node (lf 112710479126669) (lf 16107044948) (lf 112710479126669) (lf 112710479126669)) (lf 106114751733905) (lf 132505178546321) (lf 17248952545)) (node (lf 47832446984211) (lf 4362592311) (lf 14832738461) (lf 3211601)) (node (lf 6509830169) (lf 112163609419970) (lf 56631493189671) (lf 11275567132))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 6375989319) (lf 508966138500743216)) (node (node (lf 2951623176328392572936) (lf 15033368672) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 32988906012708) (lf 50583239688212) (lf 3293449)) (node (lf 1269787) (lf 140200686117039) (lf 6376054863) (lf 3211631)) (node (lf 105563922071696) (lf 127007486189767) (lf 66527500755045) (lf 1376419))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 4058562945784431820814) (lf 53331750412361) (lf 1007667)) (node (node (lf 10403094675) (lf 1925240) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 123709622509769) (lf 3309863)) (node (lf 3394345040695296950284) (lf 106115691421873) (lf 436900847076114464) (lf 109960827043856)) (node (lf 94569275629730) (lf 114912455614661) (lf 1925227) (lf 16107462768))) (node (node (node (lf 40133315338245) (lf 13422461000) (lf 40133315338245) (lf 40133315338245)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 69827176415294)) (node (lf 46732801122309) (lf 33538661785629) (lf 53332555816989) (lf 3178821)) (node (lf 6375858209) (lf 811075) (lf 9445746397715736690848) (lf 12214255640)) (node (lf 97318121824393) (lf 12175328519692063703106) (lf 15906480301) (lf 16107503728)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 1925307) (lf 3984911095072614285324) (lf 140203773255855)) (node (node (lf 918828892453732493) (lf 14362116182) (lf 918828892453732493) (lf 918828892453732493)) (lf 7084346957107568115856) (lf 5839167571) (lf 1157564758318907584)) (node (lf 47832446984199) (lf 8523358271) (lf 69825498701915) (lf 3178845)) (node (lf 18143888220177) (lf 47834058006599) (lf 468430992672604198) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 4058707078566841466894) (lf 132507057856721)) (node (node (lf 114910844690577) (lf 1925220) (lf 114910844690577) (lf 114910844690577)) (lf 1499191) (lf 51682885648406) (lf 3244303)) (node (lf 120409073885339) (lf 1144019871287689390) (lf 140202833862875) (lf 3252619)) (node (lf 319523) (lf 127008023044231) (lf 66527500755017) (lf 12886237248))) (node (node (node (lf 13355786375) (lf 1597540) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 53331750412305) (lf 67076786634802)) (node (node (lf 15944596496403) (lf 139654083887216) (lf 15944596496403) (lf 15944596496403)) (lf 4228341811) (lf 1794139) (lf 3244331)) (node (lf 103914386186389) (lf 106115557105825) (lf 53332488618016) (lf 9664495632)) (node (lf 56628003266567) (lf 119310502125705) (lf 1007723) (lf 12215189558))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11216124826914795126800) (lf 114912858284177) (lf 140203773386943)) (node (lf 1237015) (lf 12953559227) (lf 53332555702301) (lf 3342661)) (node (lf 279240770828025870) (lf 46734412161093) (lf 59930162520101) (lf 13422362648)) (node (lf 8560081976655523119240) (lf 1925325) (lf 62129856897103) (lf 12885426228)))) (node (node (node (node (lf 1409359877) (lf 12214632502) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 14832738501) (lf 1974385)) (node (node (lf 113259362508934) (lf 131955757547606) (lf 113259362508934) (lf 113259362508934)) (lf 3691421747) (lf 5839151123) (lf 3227907)) (node (lf 117657878806662) (lf 4228309039) (lf 6510338135) (lf 3342685)) (node (lf 35736342700049) (lf 47833655336967) (lf 130857454854342) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 15772155968) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 14027448463) (lf 9445818464107210014928)) (node (node (lf 7674638256168252850312) (lf 15435915366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34088551759894) (lf 122610110881943) (lf 3326235)) (node (lf 119859250954395) (lf 35738356260897) (lf 140202699612375) (lf 3342715)) (node (lf 1368227) (lf 44535120453701) (lf 66528037642313) (lf 688163))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 44535388905489) (lf 2105565)) (node (lf 15944596496389) (lf 12685107355) (lf 6241869851) (lf 3178801)) (node (lf 8117414157133615939732) (lf 1153027620231151776) (lf 123709890961569) (lf 131951059927056)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 62129722662989) (lf 13423149128))) (node (node (node (lf 92918464454789) (lf 13422755912) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783057) (lf 123709085556937) (lf 1153061708313116862)) (node (lf 1677910023) (lf 12953559197) (lf 12839352759550854397980) (lf 3342663)) (node (lf 423372451980951566) (lf 55530236715013) (lf 486445941139456068) (lf 819224)) (node (lf 385069) (lf 1794243) (lf 69826438291535) (lf 688180))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12d232ec5d70cb9 0x16cc41348db873a 0x125c25b48dd9042 0xca4197821891bf) (w 0x238e326866e91c3 0x12ea472c5c507b9 0x3a415848e78a3e 0x1312475c29f11d3)) (q (w 0x3a409348ed8a82 0x19ec12d82ca91df 0xbe418082190666 0x1b040e548f18cc6) (w 0x23ce00386990d36 0x19b247ac109024d 0x33c09d48f78bea 0xb7c0a040cf82a2))) (q (q (w 0xaea0a0c15d02c2 0x57633781518c9e 0xaea47cc655096d 0x23f608a88fb853e) (w 0x23fe24b81150971 0x125c08a8531096d 0x14e41d684c69203 0x239e08188e69207)) (q (w 0x1c0a482c5730b25 0x1ccc39449078e76 0x125c25a47298e36 0x242e2d9862c9213) (w 0x243646c86871085 0x1692487c6510b05 0x244e1d8891183ca 0x1e043bd87770ed6)))) (q (q (q (w 0x1ddc3b585c50ede 0xec426549158f02 0x2466326866a922f 0x19ba48dc4970959) (w 0xa0c10c491d8622 0x248614f82b2923f 0x91e12582470571 0x1c22125c3050695)) (q (w 0x81c1f786db0e42 0x24960f182c89247 0x6a493c29106b9 0x1a9c36e49298766) (w 0xcb416346dd840e 0x24b632985829257 0xf82497c5f50ce1 0x86220cc3df0832))) (q (q (w 0x21a400d422b8456 0x17a433148698fa2 0x1dfa499c50f1263 0xb0a49ac7870b72) (w 0xcc410c493783be 0x24a61b989289273 0x24ee0de81bf03f1 0xd2a49ec5dd0cc5)) (q (w 0x1964337493f8622 0x250e28485669283 0x81a4a2c6550959 0x79416446db8db6) (w 0x4d609a84e8928f 0x19224a4c64f0565 0x12da4a5c5eb050e 0xb243da494d91c6))))) (q (q (q (q (w 0x14742aa494f837e 0xed41d7887092a3 0x255618882b892a7 0xac24abc2710699) (w 0x241c39749598caa 0xd2a483c60507de 0x1cdc34f495b862e 0x257e00386d712bb)) (q (w 0xfbc003895d0e09 0x258614f82ae92bb 0x12d24b1c7370e09 0x6942ab49658a3a) (w 0x25a6292855492cf 0xae24b5c6530571 0xc0410c496d853e 0x1a9c352496f85f2))) (q (q (w 0x1a9e328857e8d4b 0xc444b649718952 0x13d407684aa92e7 0x25de0e082b292eb) (w 0x25e641c837b1061 0x155a4bdc30512d9 0x8bc31f497d88ca 0x42425d497f8c8e)) (q (w 0x260e23585549303 0x12a24c2c0a3017d 0x38c3c8498786f6 0x1a8434f80069313) (w 0x1a8624b84aa8d3f 0x262e12c825106b9 0x263615986550955 0x263e12c825106c1)))) (q (q (q (w 0x26463fe837b1009 0x205a4c9c0f7024d 0x8624cac81f06f6 0xc14336499783c2) (w 0x266e07489209333 0x81a4afc95f040d 0xc1434046d78dae 0x267e325857e933b)) (q (w 0xf1a382c70507dd 0xcd24d0c37b0b76 0x11944d049a3841a 0x269e032812c934b) (w 0xaca4d4c101024d 0x3a415949ab928a 0x26be08088ee935b 0x24724c4c0e91311))) (q (q (w 0x25564aa89b18c9e 0x1d1a4d9c18f135d 0x40415f49b580e6 0x68c0cd8794936f) (w 0x26ee327866e9373 0x1a6634d8699000d 0x12aa34dc323136d 0x13d42a849b789ea)) (q (w 0x26fe08484b8937b 0xaf24e0c32d0cf5 0x7943ec49c38202 0x271e18782be938b) (w 0xaf24e4c0710259 0x147c45149cb853e 0x273e072812c939b 0x15524e8c08d0179)))))) (q (q (q (q (q (w 0x36409349d38a3e 0x275e07b82c693ab 0x25b24e2c9c51025 0x3b425749d9861e) (w 0x27760ca855093b7 0x26fa4efc5250aa1 0x193425649e1892e 0x14c418b866e93c7)) (q (w 0x279e329858093cb 0x27a6323841d0c81 0x27ae00b8013023d 0x27b61ce85310975) (w 0x12e44f7c6510b25 0xd9414488e093e3 0x17d433549f386be 0x95c116829a93eb))) (q (q (w 0x131214dc36306be 0x14d426249f78a72 0x27ee08c84ca93f3 0x19f24fec11910d1) (w 0x132a4ffc32d0a76 0x8622adc4cd0ab6 0x12b2500c2f505f6 0x1cec3784a0392f2)) (q (w 0x28160d583648de3 0x281e02f80610591 0x248a504c4430c35 0x165a505c5ff0c02) (w 0x192c2c94a0d8ca2 0x142423f8570941f 0x11e429c856e9423 0x14d4282856a9427)))) (q (q (q (w 0x285e1ca85a8942b 0x16741644a198be6 0x3dc164459d8996 0x287611783649437) (w 0xc9c195828b0431 0xb1250fc35f06ca 0xe7425d4a2183ce 0x289619382189447)) (q (w 0x167a513c32d0589 0x1a344ff4a298be6 0x28ae1ce84b893ff 0x237a115c2530455) (w 0x11a41e64a2d8a62 0x28c612b867a945f 0x1a20ec41d0ae1 0x14ec26346a58d4a))) (q (q (w 0x24e619989389467 0x19ec51ac25b0589 0x15cc2ca4a378666 0x28ee29d84c89473) (w 0x74c51ec3050585 0x29062fa862a947f 0xb1a521c3050589 0x15cc2cb4a459272)) (q (w 0x2e2524c39d148f 0x86202cc05500b2 0x28a2525c2fd05ee 0x28c45254a29872a) (w 0x2936182867c9463 0xe241f789630de5 0x18762ed861c92c7 0xeea30cc5db0c31))))) (q (q (q (q (w 0xdcc1dc43bb86e6 0xe3e1b8838e8773 0xe421c9c3710725 0x133c481439186e2) (w 0x7b60df81ec9207 0x186a0f5c1bf03d5 0x17642f8461b8bb6 0x7460de81d08be3)) (q (w 0x8aa0e7c1bd039d 0x176c504422b837a 0x179e2e885e69413 0x178a2f2c5d10bc9) (w 0x6dc0ed45e38ba2 0x6de0db81dc83b7 0xe2a0eec36d0941 0xda41c4438b86d2))) (q (q (w 0xe9e1b583a68713 0xea21d5c36b0755 0x6d40e443a986d6 0x12862e986068393) (w 0x18121c3c369070d 0x17542ba46058ba6 0x72e0da81ca8aeb 0x27b2303c5b11491)) (q (w 0x4544e349ed8206 0xd661ac8a309493 0x23ca505c5d31415 0x1a8c00348f3836a) (w 0x1e34e80068d47 0x81a34ec6d3040d 0x1b6410346d38daa 0x1b5638083ee840f)))) (q (q (q (w 0xfba36cc70307dd 0x1c241f747018e0e 0xfbe38583ee8e07 0x15d20eec71503b9) (w 0x1cfc32e45758e46 0x197639e865c8e0f 0x1a72364c7390d91 0x1ce436a469d8e72)) (q (w 0x1b0e39d86c28dab 0x1b4a003c73b000d 0x1cec36c46d38e76 0x1ab639b86ac8db3) (w 0x1b32362c7370d89 0x1cdc37946cd8e6e 0x1bee39b86fa8de7 0x1c02103c733040d))) (q (q (w 0x1c8435747018e66 0x1ad639086b48d5f 0x1bd235ec7210d79 0x1c8437e46f58e42) (w 0x1c2639087108dfb 0x1a8a385c7210e39 0x1c8438146a38e42 0x1afe37686be8e07)) (q (w 0x1ac2368c6ed0da1 0x1bb437546b18dda 0xfe61fc801a8dd7 0x6a1b8c3710035) (w 0xd9c00d46ed90c2 0xdce1b9801a86cf 0x6a1f9c3f30035 0x1f7400d43ff87fe))))))) (q (q (q (q (q (q (w 0x1c5642b801a8e23 0x6a38ec8490035 0x20bc00d4721909a 0x1cce436801a8e47) (w 0x6a39bc8650035 0x205400d473990a2 0x1cf642d801a8e77 0x6a39fc7750035)) (q (w 0x1fec00d477590aa 0x1d363a6801a8fbb 0x100a00dc7970035 0x1eec20140198032) (w 0x3e00784028f2f 0x1e5a00ac0150805 0x1f2c37644038f9a 0xd9e3dc83668ddb))) (q (q (w 0x1c420ddc1bb0ae9 0x1f1c38a45758f5e 0x1c563de871c8e23 0x1c8a38ec7c10e41) (w 0x1f4c39947218f6e 0x1cce3e787368e47 0x1cea39bc7c30e71 0x1f2439e47398f6a)) (q (w 0x1cf63b4873e8e77 0x1f7239fc7c50ee9 0x1d143a647758f66 0x6e3c6801a8e8b) (w 0xaca1acc34f06b1 0x24b4157474d8ca6 0xa8c150895e8f2f 0x5400c88688f77)))) (q (q (q (w 0xaea3e6c8cf001e 0x23f23eec30f022a 0xa7c15847fb8646 0x20be18b8346902b) (w 0xf82424c2ed0699 0x20ba426c48b0b8e 0x97c19a485185da 0x1a7a19ac6790cfa)) (q (w 0x12dc25d849f073e 0x20342fa880690ab 0x216e14f87dc90af 0x2012430c2710695) (w 0x235a432c80d0b72 0x209a436c8bd0b72 0x22f2496c81f0b72 0x21d24afc8810b7a))) (q (q (w 0x205a518c5b90b7e 0x21ba527c81f0b7a 0x223a528c8870b7a 0x230a529c8870b72) (w 0x159a52ac5af0b72 0xc3c40b4a5788f2 0x1ff42de880494b3 0xb14198822a94b7)) (q (w 0x7942e181fb03f2 0x297e304867a94bb 0x1824530c1e50b41 0xd64197836294c7) (w 0xa2451243599496 0x28961b2835f04fe 0x9fc532c32b06c5 0xd7a533ca251496))))) (q (q (q (q (w 0x164164435986b2 0x68c4be40598236 0x126c24c895c94d3 0x29b607184ae94d7) (w 0xac2537c4650799 0x9fc10c4a71928a 0x3ec34f427f8512 0x29ce28b89408513)) (q (w 0x29d622a846107dd 0x154253bc5df0c51 0x144c33c4a798a32 0x57253ec5f314f7) (w 0x18aa53fc3230202 0x179a540c5d10ba6 0xaea541c7030e56 0x2a1e07d8a85854e))) (q (q (w 0x264a544c0d50959 0x13b42544a8b8302 0x2a3e28b8550951b 0x13b453c4a9189da) (w 0x36c07c812694f3 0x2a5629f87cc9527 0x18aa54bc6550575 0x1b9a54cc5f30bc2)) (q (w 0x2a3a54dc2f3040e 0x14943384a8f89de 0xeb44764a9d8646 0x2a8606b86a2953f) (w 0x15cc551c5f50b25 0x5400c8720954b 0x193c15c4aa7801e 0x3c00a87229553)))) (q (q (q (w 0x1a1c33e4aab91a6 0x2abe2308556955b 0xa2218ec31d0cdd 0x40415d4289820a) (w 0x27f608d89fc9563 0x2ace11f82430cd9 0x2ad61b683690951 0x2ade11f82430ce1)) (q (w 0x1e5255cc0d50259 0x1c942f24abb81c6 0x2aca55ec5d10daa 0x2aa611f823d1552) (w 0x192c2b986050cd5 0x2b0636a870c957f 0xec42624ac388de 0x2b1e11085e4958b))) (q (q (w 0xa41c386a50ded 0x1a0c33c46f786d2 0x2b2e2ea85809593 0x19f2566c6830cf9) (w 0x2b463458acf865a 0xafa569c6530b2d 0x165a56ac23f047a 0x8f451c4ad7809a)) (q (w 0xe045354ad98486 0x2b6e55a84ab095e 0x2b7621784350b25 0x2b1a56bc04b15ad) (w 0x18243234adf8816 0x2b8e2b9857e95c3 0xd720bec13102f9 0x104c55e4ae5865a)))))) (q (q (q (q (q (w 0x36c06b84fe95cf 0x1c14380869f0e36 0x2b1c36e872c81af 0x174c3354ac78ba2) (w 0x196c3374ae98bae 0x1a1c4204aeb8616 0x1a4446b4aed8d06 0x15fa577caed108a)) (q (w 0x104c2bf4af18ca6 0x2bd61d8859e95e7 0x2b5a57bc6090b82 0x17445654af98ae6) (w 0xee01d83709597 0x5da0bec24102f9 0xb2a120c23f0482 0x543884afb83ce))) (q (q (w 0x169a57ec00f0032 0x6f401d4aff8c12 0x2c0607b84c68077 0x2c0e16580610999) (w 0x25c2553c83f154d 0xd2a582c4070816 0x17542bf4b078626 0x196c3364b098ba2)) (q (w 0x2c3630786789617 0xdca587c1d30595 0x18242d04b118032 0x168258ac5c11627) (w 0x1cda58bc60d03ce 0x227400c800f002a 0x2c6e1d884cc9633 0x2c761d9811b0995)))) (q (q (q (w 0x248a58fc9390cf9 0x12642544b2195d6 0x26c64d882ba9647 0x2c9634588e10cf9) (w 0x1a2c14588e10cf5 0x2ca61bf83c8964f 0x1542595c3b107c1 0x18342d34b2d8856)) (q (w 0x2cc63048678965f 0x2cce29085170e05 0x2cd629085170e09 0x254e30589530b4d) (w 0x2aaa546c4991519 0x862555c8d30032 0x234a140c28b0502 0x133259bc5db0cf2))) (q (q (w 0x2cee07b8b39872a 0x2c461d683b31621 0x232c00c80150e65 0x2cfe203857e967b) (w 0x26c25a0c38d07c5 0xcc1ec49b18622 0xe4c1ec403387c2 0x19e412f86189687)) (q (w 0x46c2634b458cfa 0xe4c1ed4b478766 0x2d2e18b86709693 0x109c58c4b4d8a4a) (w 0xf1c2178554969f 0x99c5834b51889e 0x2d5656c834a96a7 0xaea5abc4e10cad))))) (q (q (q (q (w 0x15525acc101061e 0x13c1d34add95ba 0x2cb6596855696b7 0x2d7618681d50571) (w 0xa245afc1d90579 0x2d8636d86d70d46 0x2d8e21684290b25 0x1fc3904add95ba)) (q (w 0xe541e34b6580f2 0x2da613281fa96cf 0x2d525b5c72f0941 0x9b41a64b558626) (w 0x2dbe291855496db 0x2bfa5b8c1df0589 0x2bfe2e383b103ca 0x7225b9c53f0989))) (q (q (w 0x170c5314b75844e 0x271e08089c694c7 0x2dde1c280e7095d 0x17c22084c30771) (w 0x68423385548883 0x2de60ce89bc8987 0xb0a5bdc64d11b5 0x11cc2b74b7d81ee)) (q (w 0x2e0630c867a96ff 0x29921acc32d06b1 0x287c17b8a4b0502 0x2c9e3048b26943f) (w 0x12da5c1c37b0791 0x16e43f74b858c9a 0x1a1c1ac4b878fce 0x2e26343867a86b3)))) (q (q (q (w 0x155250fc691143d 0x11ac3174b8b88ca 0x288e28f8a22971b 0x2e3e2fb83990b25) (w 0xe225c8c11511bd 0x1e3a377c6990dde 0x14945c54b9385fe 0x283650688da972b)) (q (w 0x29b24e9c19513a5 0x69c3a34a6d86f6 0x2e6602e81ea972f 0x19aa5cdc2650c55) (w 0x89c55e4b9d8bf6 0x3f408386a4973f 0x215638283ef10aa 0x160a5d0c6c50e09))) (q (q (w 0x14943f94ba386f6 0x2e9e0398a2e974b 0x19225d4c25103d5 0x6b45334bab8916) (w 0x2eb61bd84ae94cf 0x2ebe2b985ad0b01 0x2ec6267848b0add 0x2ece26c84e10955)) (q (w 0xda41b680e90959 0x49a5dbc7f9176b 0x2eee0808bb9831e 0x66c5dec0e1024d) (w 0x2f060d18126977f 0x2f0e07184f5095d 0x23fa5e2c1931305 0x26a247fc84b06d6)))))))) (q (q (q (q (q (q (q (w 0x133c2b34bc78306 0x12442b64bc98916 0x23ea5e6c68f1797 0xebc2cf4bcf861e) (w 0x14e42398568875f 0x2f4e29e867e97a3 0x198a5eac0ed0561 0x171c0fa4bd785fe)) (q (w 0xcc5a14bd98522 0x122c26785e91687 0xc1415d4bdb9756 0x1b140e54bdd8202) (w 0x2f8614f8b5897bf 0x15ba5dbcbb71095 0xa7c5584be388f6 0x2f9e0c7855097cb))) (q (q (w 0x15b25f4c32317c9 0x17c2644beb8356 0x6541a5405f898a 0x1cc0954bed861e) (w 0x2fc617682b097df 0x198a5f9c1a11305 0xa7c32b441d883a 0x2fde29d8bb097eb)) (q (w 0xc3c5fcc18d068d 0x2ff6148864897f7 0x19125ffc53b0acd 0x14d42744c0184a6) (w 0x301618883449807 0x169a603c53709d1 0xc4415d45a78762 0x18b2605c29f1813)))) (q (q (q (w 0x302606c27108d2 0x30462448c0f811e 0x191a609c19b13bd 0x147c2a84c1588ea) (w 0x30661dd84c4982f 0x1dca60dc195068d 0x122c1f14bb7976e 0xdb41b584b8983b)) (q (w 0x30860c38850983f 0x2c32611c53b0cf1 0xdac5514b0d8a7a 0x40c25c4aa386de) (w 0x30963b9836b06da 0xe4a613c2270bc9 0x30a61ec80330842 0x1c72615c8f90579))) (q (q (w 0x223400a800f0032 0x247e13c891e985b 0xfba617c4970971 0x248a618c41309b2) (w 0x76a619c31b0642 0x30d62c985970492 0x198a5c7c5b5171d 0x1a9261bc2ff0d22)) (q (w 0x1cf261cc0dd01de 0x1e1400780150032 0x300e2818c029877 0x30f6239847f0029) (w 0x30fe2db85bf1185 0xaea620c9390cf5 0x2cf2621c10911f2 0x2ef259ec8cb001e))))) (q (q (q (q (w 0xb40f94c458306 0x1eec158402d806a 0x125c08184b6806b 0x73414281f68f77) (w 0x2f7c36b4c4780fe 0xaf402784b897bf 0x10a41d44117822e 0x1976381865c9893)) (q (w 0x312e29883171299 0x2dc2626c1e50589 0x46c4924c4f8656 0x314603281fc924b) (w 0x47a625c1031895 0xb1417181e301a2 0x31560c3834698a7 0x12da62bc4071585))) (q (q (w 0x133c1f14c599232 0x317638081dc98b7 0x305a597c1e1165d 0x183c60a4c17831e) (w 0x317e0e681fc982b 0x7ea630c18f0aa9 0x24f2631c1e5051e 0x8dc2f84c6585ca)) (q (w 0x198c633c161084a 0x2abe2798aae98d3 0x1ec40da81b90565 0x6e63088a4a836b) (w 0x13fa635c43b0ae1 0x11342aa4c6d8812 0x2e22638c51318df 0x13ac3314c73865a)))) (q (q (q (w 0x6d407487be98eb 0x198a0dac7670f62 0x121432447678bd6 0x142420e47b18bd2) (w 0x1efe17f8932883b 0x2b7a0ddc36f0375 0x2ed43b9436f8c4e 0x297e3418a5e8c4f)) (q (w 0x291a3dfc6910f7d 0x16bc51c4a478b5e 0x2ed62d78af895bf 0x30c25e8c4cf17a1) (w 0x170c5974c318ba2 0x2a962d68aa4965f 0x2a0a5a9c19116a5 0x1a4c5334a838ba2))) (q (q (w 0x2f6e3478bda94cf 0x2160428009010d 0x21e078800b01e9 0x1d82078c4091609) (w 0x21a207ac7f10106 0xfba582c7f100fa 0x2a8263bc4ed09e6 0xaca06fc1b501be)) (q (w 0x6d43774aa1838e 0x31e634286788ddf 0x19225e5c6891795 0x198a146c5eb051a) (w 0x30e463b4c7b8842 0x31f60da8987095a 0xe7424f80fd0971 0x15b424584d298ff)))))) (q (q (q (q (q (w 0xb4415c4c818ad6 0x25ac2ca4c83859e 0x164a4b5c243047e 0x321e2b98c85873a) (w 0x2bf2644c1090251 0x1a1c5eb4afd916e 0x323602281da9917 0x2572647c0fd096d)) (q (w 0x237c25a80fd0746 0x177c2bf495d836a 0x324e32883791923 0x21f24e6c5251399) (w 0x325651888b90b7a 0x45429883231299 0x6240c98742929b 0x160c613857e8e87))) (q (q (w 0x643a24c278ca2 0x325e3ae8015001e 0x1332635cc6b0ad5 0x9243164c998a76) (w 0x19345ce4c9b847a 0x11cc29e856c973b 0x327e0f28a26993b 0x18a431682211505)) (q (w 0x2db60cf8b6c9943 0x328e02e8061098d 0x160420785e11245 0x27e2652c1b50b06) (w 0x1ec5a44ca78762 0x149c335407b8012 0x14a425b4b498cb2 0x5443364ca98206)))) (q (q (q (w 0x1a9437f83a89957 0x4ac093804701ce 0x12b2656c1b51526 0x1b6400380e70706) (w 0x2a1c02783a90df2 0x26fc656816f057e 0x40c24b88df0a52 0x14b44914cad836a)) (q (w 0xf1a657c1b50a4e 0xa844744cb18b7a 0x121c23d800e91d3 0x32d60c6812a9967) (w 0x10242a84cb78206 0x6d45054cb98aaa 0x1a660da86989417 0x29aa003c1b5000d))) (q (q (w 0x6d43524a6b836a 0x1a7e0da869e8d4b 0x1b6a351c1b50d45 0x6d436e46db836a) (w 0x1b5e0da86d68dbb 0x1b4a34ec1b50d39 0x6d410346d3836a 0x2b6e0da8ada840f)) (q (w 0x248a590c1b51641 0x6d454d4923836a 0x35e0da80d69537 0x2b1a37bc1b50ded) (w 0x6d41444ac7836a 0x2d860da8b608513 0x30ca42ac1b510a9 0x6d401a4c33836a))))) (q (q (q (q (w 0x30e60da8c38806b 0x2fe20dac1b517bd 0x17fc4614bdf862e 0x1b3c0db4cbb8bf6) (w 0x16bc4104cbd8d46 0x1c0438d4cbf903e 0x306a636cc6d1983 0x1a8c36d4cc3862e)) (q (w 0x2b0c1368922998b 0x332608984b6998f 0x1aa2665cc3907dd 0x2a84666c0770d32) (w 0x333c01088f2999f 0x5f2667c0e9135a 0x1a8c34f86db0d72 0x1b5c36681da82fb))) (q (q (w 0x3346232862c8d73 0x195c56d84dd0cb9 0x3c00a873e8cbb 0x18fa669c8ab0032) (w 0xfba66ac5e90902 0x141c61d4cd78d4a 0x28045024cd98a1e 0x336e0d38360940b)) (q (w 0x31ea66ec1190991 0x6e45c44c7b883e 0x7ec01881f48373 0x33860c189ae99bf) (w 0x3a4671c0e10f35 0x8dc11a816099cb 0x265e0df899699cf 0xabc158802711e5)))) (q (q (q (w 0x8d4117836099d3 0x14b41cb84b4846b 0xe7c61c81ba99d7 0x40c09341bb873a) (w 0x1812676c18d073f 0xbb45ea4cef8486 0x33c61bb8cd697ab 0x33ce14f81090575)) (q (w 0x1e9a67ac1e50b51 0x22724edc50d13b6 0x176c2e28af50d42 0x232c14887ec99ef) (w 0x33ee14787ec99f3 0x17642ed848b0c7d 0x33fe0e985a099fb 0x10c42ef8a6b18f9))) (q (q (w 0x3344317806900de 0x217c2e783cd1342 0x232c45b837b08ce 0x1fb41478291192e) (w 0xfdc1fe8cd304ca 0x33e2034c87b0802 0x21ec034806f8b7e 0x176463a4069919e)) (q (w 0x3dc51d83389a03 0x84c412829f0576 0x1e1219cc305042e 0x13ac4468cf701d2) (w 0xd3c3f685d90cc6 0xdec4ed4a3b86aa 0x13ac4468afd00d2 0x10041fe83f70cc6))))))) (q (q (q (q (q (q (w 0x21ec1aa834f0bb2 0x7c43f640699476 0x28ee2898b3693b7 0x202a59bc1e50fd9) (w 0x1bec1d4406980d2 0x29ec4694cf78e0a 0x33e62d98cf894f7 0x26a2681c46b0aad)) (q (w 0xcb44128d058316 0x232c2be8a4111a6 0xa3c14884af192e 0x3a42d7898d0fda) (w 0x13ac4468afd1016 0xd542ec82650cc6 0xff42008c3b069e 0x1a603488c107ee))) (q (q (w 0x233a1a7ccfb0eb9 0x3a4094406980d2 0x102c560846c99f7 0x18b45a4851d0a5a) (w 0x173c2fa8a4118b2 0x2e641634ac190be 0x3a448d4b49858a 0xac407087a69733)) (q (w 0x176c0348b889a0f 0x178422c89229a13 0x196c32c82450bbe 0x19ac3388a411216) (w 0xff41fb8afd1472 0x17d442f85cf0802 0xff41478c9704ca 0x232c67c83f70802)))) (q (q (q (w 0x342446987ed0522 0x30cc67983a688b3 0xb1436c88250df2 0x13c2ef85e108d2) (w 0x2904485842f03a6 0x3a45d98aa51472 0x11644058afd111a 0x1a442f85cf04ca)) (q (w 0x10041fe828f192e 0x232c67c85f507ee 0x342446987ed0522 0x209222cc8cf0f0a) (w 0x234c57a889d129a 0x1a422c88c10cf6 0x2cdc2d040698bb6 0x116446085db00d2))) (q (q (w 0x2cde0848c2a80d3 0x1d7267cc5db0b3d 0xf2c3f68073051e 0x2302037c8cf00de) (w 0x34262ed84590b3e 0x18fc4658469069d 0x176c2ec806f089a 0x1a4684839510f6)) (q (w 0xfdc1fe84011876 0x21ec234806e80d3 0x171464b88cb069f 0xe543f6828f0522) (w 0x30ec03489db0b52 0x176c1fb83fd0802 0x325a034c4591182 0xfdc14785c5069e))))) (q (q (q (q (w 0x1164460840107fa 0x232c3f681f1142e 0x30ec03485db0c76 0x23041fb83fd0802) (w 0xe542cf406988b2 0x325c465846900de 0x1a42ed828f0522 0x100461d84591182)) (q (w 0x1be3f683f707fa 0xd3e15e8655137d 0xe54412863b8212 0x16842cf81d303ca) (w 0x325e2ed8af5113a 0x1a4037887b0fda 0x100461d84591182 0x2232034c3f707fa))) (q (q (w 0x13ac2ab406f9342 0x16a44ed859e88b3 0x6344ad4d098bb6 0x34362158cd69a17) (w 0x1a02687c195107d 0xe544d04d118496 0x34561bd888c9a27 0xae268bc5db14c1)) (q (w 0x176c63c4d199376 0x42454b89be9a37 0x34760c6834a952f 0x20fc1328d0b0f09) (w 0x6346884d1f80d2 0x176c68f878511a6 0x3446034883f04ca 0x144c25a84971119)))) (q (q (q (w 0x22746888d1f872a 0x88c3694d21876e 0x19640db8ca50d96 0x12c2fd85fd0c96) (w 0x30145758671123a 0x173c1888d191362 0x144c2c3826510be 0x232c45b85ab1a22)) (q (w 0x1fb4034883f0b86 0x22ac0ca8b8a9363 0x232c4d888d30a76 0x1fb4034883f0b86) (w 0x22aa4d8cd110a26 0x3444132853b17da 0x234a691c069107e 0x1a441f8d2312aa))) (q (q (w 0x16840e98d110a26 0x345a4d8c9b10bb6 0x12f44d888250b3a 0xff42208d210772) (w 0x110643d8d110fda 0x22722cec5db19e9 0x110468883b11a3e 0x2d7449144419a12)) (q (w 0x1964205822916c6 0x18b4585864f0c96 0x16cc2fa88f71482 0x2304132885f0b9e) (w 0x1a441f83110882 0x164c2598ac08817 0x23dc338864b190a 0xa4c46585b30bea)))))) (q (q (q (q (q (w 0x110446082650eba 0x26c618788248967 0x113431e862f1195 0xab42574ac184ca) (w 0x20fc0ca8adc990b 0x342622088c100d2 0x2af42fc81d71471 0x217c2e7892314d6)) (q (w 0xc5447b41d78932 0x1c5c46988cb0d3a 0x22ac27e86850d1e 0x104c33181d71a12) (w 0x12bc326849909d6 0x15fc15681c7095a 0x16bc2ec85cf0b06 0xb9422088c10ae6))) (q (q (w 0x223417382eb05da 0x26320ebc069107e 0x17e406a8ca509da 0x242c2be81610bee) (w 0x113456080b7016a 0x232c14e808307c6 0x217c2e78213041e 0x15cc2d7806904ca)) (q (w 0x21ec1ba84411182 0x282c2c940b586f6 0xf640d28a91072a 0x1a0c31e875d11a6) (w 0x176433180b50526 0x16bc034883f10be 0xdd422088c10ae6 0x2d61bd887b0702)))) (q (q (q (w 0x18fc3ae844d12cd 0x20fc2ec85db0526 0x2a9451d40b780d2 0xf7c22683950a9a) (w 0x232c14e808307c6 0x2d4275865f016e 0x11044608213041e 0xdec43d837500d2)) (q (w 0x176c29d8680816b 0x18f618b88d287c7 0xc5c41f465f87c6 0x1a1433d490b80d2) (w 0x176c182890b11a6 0xa7405284b29217 0x198c342868f11a6 0xb9417687a70a1a))) (q (q (w 0x84c107890b068a 0x1a441f82650bb2 0x242e68e87848967 0x259e11182290b01) (w 0xde01b80390281 0x33b201cc5db1845 0xbac36e4a3b81d2 0x238c46d4c2385ce)) (q (w 0x344619b82c49a13 0x2df260cc05f1831 0xe745064d1f860a 0x34860d1834a941b) (w 0xd2a691c5151139 0x1a441f8d2584ca 0x1a46878a431a4f 0x343c693883f1362))))) (q (q (q (q (w 0x1b1436b49b180d2 0x22aa687c1c91487 0x19ea693c9b10d0a 0x202a694c5db060a) (w 0xe444e87ed0966 0x233c4d888ab1a4e 0x1d7414987ec8967 0xd2c20581911196)) (q (w 0x234c1888265180a 0x1a441f88cf0966 0x22ac0d187848817 0x84c68849b1899e) (w 0x20942598069042e 0x7bc0f542178816 0xb040f6405580aa 0x1ec0f541ef9946))) (q (q (w 0x291c1ca884d052e 0x230403483f7041e 0x110410b805503a6 0xeea03dc48b0426) (w 0x16bc45b41eb80c2 0x1e1214bc4411182 0xe3c267889d1732 0x102e44683f706ea)) (q (w 0x1e9c286868f0cc5 0x17641a6884905ca 0x12ce034883f04ca 0x202a426c993058d) (w 0x1d743c2819f0966 0x28e42fa88cb0526 0xa5c10b81d3116e 0x11044608069107e)))) (q (q (q (w 0x7c41f042978fda 0x1ec14e8299091a 0x84c02a8069041e 0x11044608a47072a) (w 0x347203dc21703a6 0x99426983e3060a 0x20fc3c2829711a6 0x276c10b429980d2)) (q (w 0x12ce3448cfc87c3 0x12341ee840b1015 0xe541f084b3053a 0x83c14c88b7148e) (w 0x84c10b805503a6 0xa5c46984411182 0x28ca107c0691156 0x227429d83e303de))) (q (q (w 0x291c43d81eb073a 0x74c1fe821300f6 0x234c22088c1042e 0x22dc10788ab052e) (w 0x75e0eb88b680f7 0x2b044658d01016d 0x22dc2d782650c5e 0x113403d84411182)) (q (w 0x7be2fc8922816f 0x83e42f85cf157a 0x155c2a689b11a45 0x113405b820f09da) (w 0xdd41c080b507ba 0xbb417387a703ae 0x84c02a82e512ce 0x28e42188573111a))))))))) (q (q (q (q (q (q (q (q (w 0x1ec2d78a47072a 0x230445b8069107e 0x15610b81d30882 0x99402a81950699) (w 0x156034883f00f6 0x1aac0d281a300e9 0x116c003834d079a 0x71c535849b03ae)) (q (w 0xdec1d0858318fa 0x217c2e7805510f6 0x10c42b9888d04ca 0x1ec2d78a471472) (w 0x230445b8069107e 0x7c410b81d30882 0x233c40582170fda 0x1a61bd887a80ab))) (q (q (w 0x19ba03dc6a30d9d 0x29c205ac3110a3a 0x177c49140b781d2 0x16c1dd41d78bc2) (w 0xb9417f8d0680b7 0x198c0d3851083e3 0x176420083f706ca 0xcb44eb420f80aa)) (q (w 0x66c0708825024e 0xbfc0f887a7053e 0xfdc4558493041e 0x12b2109c80b07fa) (w 0xa5e074821786f6 0xe444e888d092e 0x22dc43d880b0426 0x176c32286410b8e)))) (q (q (q (w 0x84e34580550bb2 0x1fb214cc5db1381 0x171c3f642138426 0xf8606c8b60853b) (w 0x17642ed829d0c81 0x66c4b4429d80aa 0x22ac10782ff0f4e 0x234c14e8493089a)) (q (w 0x176c32283fd0426 0x20fc1fb80550bb2 0x345445b420f9196 0x113432085ab079a) (w 0x21ec248875d00e6 0x17642ed86450916 0x1e14465820f00aa 0x84e28e8980841f))) (q (q (w 0x248415882230dad 0x173c03881230512 0x49a14ec29f10be 0x74c56f43e381f6) (w 0x232c348883e8803 0x160c5ba857e8817 0x12ce06c8cd68883 0x260629085ff0cd5)) (q (w 0x29c2107c40b041d 0x1c92205c0e906f6 0x14b41f749b18d3a 0x22ac248875c9383) (w 0x202a4edc1a3033e 0x4b44468a3381d2 0xe24256888c9583 0x32c07d8c350ae6))))) (q (q (q (q (w 0x1bec34f8127074e 0x2cd406b86cd0de6 0x148426c885f0b9e 0x13cc4464b758a3a) (w 0x2b04036806716ea 0x147444e8af51182 0x123c2ab85550eba 0x21ec2e38643089a)) (q (w 0x2dd602a85d90bb6 0x1a7c1bf80270b05 0x4ac0968bb5018a 0xdfe2b988cf10be) (w 0x29ac1bd80db0959 0x1a7c446885f0b9e 0x2cd41bf807100d6 0x155a5ccc85f0b9e))) (q (q (w 0x31f622d837915e6 0x49a651ca911119 0x35c61a8cfd8512 0xdfc038806b0786) (w 0x328c38187050d9e 0x31f45cc85550aa2 0x217c2e7857315ba 0x1c370437f8346)) (q (w 0xf2c13b807100d6 0x2a1c1ca8aa9043e 0x33e4052834b068e 0x209422684930622) (w 0x23042e18d170c86 0x2dd41de88b706fe 0x17641fe83f70bb6 0x1a0c469805510be)))) (q (q (q (w 0x232c34788ab0346 0x30e44b184ac87ef 0x202c2798c7714d6 0x19c46085af111a) (w 0x2b0457a875d00da 0x217c2e7887b091e 0x1542d58643119e 0x22da249c5d90bb6)) (q (w 0x147444e84930b7a 0x155c2aa84d90a42 0xfdc2d58643089a 0x1a3c46988ab0346) (w 0x1542ec85db0d06 0xf321fbc8cf1196 0x12443ae80731a2a 0x29ec2aa4493889a))) (q (q (w 0x22dc24988ab06fe 0x11344ed887b1182 0x19142d585c70b86 0x83c3f683f70c82) (w 0x1542ec85db1196 0xc2c585420f8f0a 0x10ac2fd862c86ff 0x124e246856887ef)) (q (w 0x1a923aec6dd14e9 0x22da465c0fd020e 0x8a42fd89230bbe 0x217c2e7862f0c5a) (w 0xbac40549db841e 0x16cc68b88c094f7 0x1a146944ac18b56 0x1e143dd888c96eb)))))) (q (q (q (q (q (w 0xe54037887a9733 0x179c68b859d0b8a 0x276c2fa83e71182 0x1fb4107862f0c5a) (w 0x276e2e786dd0e5a 0x233a32fc3050cbd 0x2b063f6820f1582 0x1541b181811099)) (q (w 0xc8c412484d8f0a 0x22340748ca3909a 0x1a4c01c88d31016 0x1e14182865f107e) (w 0x13ac17286628cbf 0x238c4dd84ab0562 0x234c405888d01d2 0x242c41f86930072))) (q (q (w 0x17645cc889d0cbe 0x18f2485c8ab0f0a 0xde42bf463d96ea 0x345c2e288b710f6) (w 0x17ec31188c11246 0x2bac32586590bea 0x217c2e7866f0ce2 0x83c134826f0fda)) (q (w 0x1a1401c43799582 0x54402581b68073 0x1b2c1bc88251a32 0x19c457585f50da6) (w 0x9a413785cf0cde 0xe4469863d041e 0x234c1828ca286f3 0x1a4c44680e90072)))) (q (q (q (w 0x87c491463d8f0a 0x196c15885fb081a 0x19c425684ab0cb2 0x18f4471866f1376) (w 0x202c44680e9156e 0xe44698379107e 0x173c4858b99113a 0x22ac107878510be)) (q (w 0x18f64a383ba86f3 0xd12485c5c5192d 0x11940374b7584de 0x242c1ca88b710f6) (w 0xde43c287ed0b3a 0x8843144b99841e 0x1b4453a8c978c5a 0x91402786b903b6))) (q (q (w 0x196432d85950b26 0x23044fa85f50c96 0xadc42f85cf1732 0x2b0610783791582) (w 0x328e1378a7b0699 0x328c4918a791119 0x32e422a83130612 0x2e2441f81a30aaa)) (q (w 0x173c2ed8ac111a6 0x1e141bc820f10be 0x16e445b4ac1860a 0x341e279892299f3) (w 0x234a688c5db1711 0xc3c41f8d110646 0x2b061828ac1104a 0x230214cc6870531))))) (q (q (q (q (w 0x2b04107892f1732 0x22dc4d2887a9733 0x1fb42ce890b072a 0x202a2cec785041e) (w 0x13b422a892305ce 0x32e41a3826f04d2 0x68c69085510aaa 0xde4107885f0b9e)) (q (w 0xde64468ac10f0a 0x20fc14c8b9911a5 0x2f94405437986f2 0x2b043c28379104a) (w 0x346c469853106f3 0x242e1bc85131156 0x2da4d2c4130c51 0x104c206862f0682))) (q (q (w 0x9a436d4ac18812 0x17ec1fb8b0b04de 0x13f438b870b0daa 0x83c42f85cf1582) (w 0x202c51983791766 0x248a1fbc7850332 0x17f42fd89db080e 0x19b453d834105ce)) (q (w 0x12bc32a864d0562 0x173c40583f70956 0xde45d9820f10be 0xe4469865f1466) (w 0x1e9a4edc8ab0f0a 0x1a4c1b282ff0306 0x1540c089db107e 0x1c0a4edc8ab0f0a)))) (q (q (q (w 0x21ec037842b08ba 0x133445b84cf072a 0x202c17386db0992 0xd1c1a58a7b04d2) (w 0x83c42f85cf0cbe 0x3dc1bc8bb30a26 0x1be3c28a33024e 0x15ac26683d10775)) (q (w 0xd4449289470ada 0x144c2ec83fd0cc6 0xf463f6869306f2 0xac0a7841114d5) (w 0x12ac257898d0f4e 0x5cc1e884eb0a1a 0x1a4c405884d0a66 0x3dc021806f107e))) (q (q (w 0x173c4ed8127025a 0x234c519837910be 0x22ac485889d0072 0x2b6c479406f8f0a) (w 0x12c0158a7b0bf6 0xaec4d682b10cda 0x1954326880b0572 0x2a1c1fb84ab095e)) (q (w 0x83c42f85cf0622 0x227401c88d31466 0x20943c288ab1216 0x133c034403980de) (w 0x13ac19c88b7095e 0xa7c0f883610cc6 0xe441f86931016 0x28cc02a85d90302))))))) (q (q (q (q (q (q (w 0x1e14455890b113a 0x333a01cc06f104a 0xe44d44055853a 0x1e14519806f104a) (w 0x23a436d4039911a 0x18b459982e504d2 0x151c2798d011946 0x68c1bc885f0b9e)) (q (w 0x187c33286970f0a 0x1a62a2833b041e 0x2634230802b14d5 0x1a42ab84ab095e) (w 0x217c2e785210bea 0x10c1bc859d1182 0x202c0748127025a 0x1a63c2820f0346))) (q (q (w 0x248a037c4f30aad 0x148c17582e704d2 0x2ecc18283470696 0x202c46980e90d02) (w 0x217c2e785db00d2 0x68c55783790a26 0x152034c20f0f0a 0x23bc173812d0096)) (q (w 0x202c074829f12da 0x2a1c137826910c2 0x209418783470696 0x1e1442f81a300d2) (w 0x14944694055841e 0x15441f83790532 0xe40c7878480ab 0x1a44d7880a80d3)))) (q (q (q (w 0xe43c28055104a 0x11c022834e8073 0xe444640558212 0xe610788cf19f2) (w 0x15b42b5848d09a5 0x53e02786a480d3 0xfbc358818b00ed 0x7c636986ca82e7)) (q (w 0xd1a107c4090c5d 0x10bc1e34299860a 0x7c40db429d8856 0xc5418586da83e3) (w 0xd3e50788f68673 0xfba1bcc09502c1 0x14345eb43d18862 0x124432243f78d26))) (q (q (w 0x1046325859487fb 0x248a2cec5f513ea 0x22c0a045cf885a 0x45447c87dc8bb3) (w 0x9342ca45db8a3e 0x11341ed465f848a 0x1e16114862e8d2f 0x25d23d3c37b121d)) (q (w 0x13323f6cbd50caa 0x3bc34f463d8c7a 0x10d4215862c9017 0x20fe0cf8860904b) (w 0x12e2426c6850cf9 0x217e46586a5074a 0x21ee1c08af30951 0x13f2446c4dd0cad))))) (q (q (q (q (w 0x13f244ec7010e36 0x12d44658bb30e3e 0x12b420683690972 0x1342455c4970956) (w 0xf7e1ef83dd0916 0xea245bc3eb09f9 0x1bfc38f84fd07d6 0x4b408388cb0332)) (q (w 0xe541ef80650252 0x312425a43eb8962 0x233e35880769183 0x154421484ed0e09) (w 0x125c2aa84b51972 0x14142858aa691a7 0x1c5c21786d49217 0x10345d984fd1156))) (q (q (w 0x22ae24b84ab095a 0x146c09388cb18ed 0x243e24b84ab0a92 0xdec1c2805502e5) (w 0x23d46448bb3081a 0x26fc21784ab095a 0x5ce08488df092e 0x1a4c2868c8118d1)) (q (w 0x18a446449bf8356 0x28ce188866c93b7 0x29ee01183c10ddd 0x10bc01183c112c5) (w 0x4b2560c4b90252 0x243c2a48b998046 0x243e24b84ad0956 0x103446f8bb31581)))) (q (q (q (w 0x2f5e24b84ab095a 0x81c3734ca38206 0xbfc4df46e785e2 0xbac0e182b4937f) (w 0x19c426e83d0999f 0x232c35183390cde 0x10340748385199e 0x1f621e8c10701fa)) (q (w 0x33e63ea80e919da 0x11c03b81971155 0x232c25c8129024e 0x103429683ef0d62) (w 0xdec1c28bb30956 0x14b624b80e9095a 0x1fcc680c32d1559 0x1f6c0b987d70a5a))) (q (q (w 0x144c3ea80e90fd6 0x1f6c6518cf90f76 0x14b63ea80e90fd6 0x3a4296890f0f75) (w 0x14b63ed87eb0faa 0xf62651c6891901 0x335a67cc5c10916 0x33da1cbc37d072e)) (q (w 0x28fc4974d118862 0x1a9463b4d158b3a 0x346e0f485a49a2f 0xc9c19581bf0431) (w 0x348e01c82c70592 0x349e2eb85d50cad 0x34a621484310c51 0xfba18ec65b0639)))))) (q (q (q (q (q (w 0x19c433784310cb2 0x1964218889c9a57 0x195a696c66f0ce2 0xddc1cb81bb0cb2) (w 0x6ee06e849706f6 0x26f21cbc5fd0ce1 0x5ac2aa4d2f8312 0x19ba698cd2b0852)) (q (w 0x31da699c65b059e 0x34c657484f31a62 0x19ec620832d0f6d 0x1edc49c4d358072) (w 0x179a69bc039065a 0x34dc1654d398826 0xc2418986d69a77 0x22de1f288b69a7b))) (q (q (w 0x12ac256840d0ddd 0x137416a87068ddf 0x350617f83609a7f 0x350e34286831159) (w 0x3516454850d0f49 0x351e3478691106d 0x83a6a4c69f0e4d 0x209426c889d0826)) (q (w 0x207c6808838841f 0x353634988b09a97 0x20da6a7c1bf0589 0x21126a8c6870d0a) (w 0x2e6a6a6cd511a9a 0x43c0664b9b8bba 0x270629389c09aa3 0x354e401868f1019)))) (q (q (q (w 0x20443fa8acf0fed 0x207434788269aab 0x1fdc3438d549aaf 0x185463c4d559022) (w 0x43e0878a849ab3 0x52e0a58147068d 0x862470c03911c1 0xe447842198072)) (q (w 0x25be01c896e91e3 0x8aa500c0391401 0xe449c422b8072 0x292e01c8a4a9273) (w 0x2972522c0391489 0xe40074a5d8072 0x289601c8a24801f 0x9fa4f9c03913e5))) (q (q (w 0xe400a427f8072 0x6601c8018802b 0xa02542c0391649 0xe459342818072) (w 0x287e01c8a1e964b 0x2c421acc03906b1 0xe458f4b118072 0x299e01c8a66963f)) (q (w 0x247a593c0391881 0xe461e491f8072 0x310601c8cb2987b 0x265a502c0391409) (w 0xe40dc49978072 0x6e620385568073 0x1dd2659c26506b5 0xc3436d4d5b801e))))) (q (q (q (q (w 0x357e51387389abb 0x3c00c80150e75 0x14b6296876a9ac3 0x36c1c0885f07dd) (w 0x2ddc25584a9156a 0x17141ec485f892e 0x261c42f8cac956b 0x12aa42fc49711fe)) (q (w 0x1fdc3b88cad81d2 0x2044656878a9ac7 0xcb4346867c9acb 0x359e07487f51006) (w 0x30e408bc29f022d 0x6400a8d5a9ad3 0xd9414188e09ab7 0x6fc6af4d6b86be))) (q (q (w 0x357e00b800d0026 0x262242fc52910bd 0x35b606a8803137e 0x1db46b3852f10bd) (w 0x26fc3b2485f8a26 0x217c07480ed0efa 0x1a8428984b101aa 0x26fc3d6485f8a3e)) (q (w 0x1a843c580d501c6 0x12c442f851f1162 0x3a4402485f8a26 0x12ac6b7c77f1acf) (w 0x15d242fc85f092e 0xd8a6b8c00f0032 0xbdc6b9c8e1123e 0x35d63438d6b05fa)))) (q (q (q (w 0xd941af8327123d 0x292c48f8a649aef 0x358a532cd7705ee 0x31a242fc85f092e) (w 0x15b43318c790c66 0x35ee69b867c9af3 0x35f63fa80e90edd 0x314e5228c530431)) (q (w 0x30d26b4c4971ad1 0x11c25c4d7f95ae 0x36c465812b0d4a 0x12e26c0c4970346) (w 0x454524810f029e 0x14bc29483ef061e 0x33a410e8344821f 0x163c0db414f855e))) (q (q (w 0xb9c17586da8a53 0x1df407488029493 0x36162b985829b07 0x361e3c380e91019) (w 0x26243b280ed0ed9 0x125c1c0810e9b13 0x3a43bf410f8052 0x2edc0878d6e9b17)) (q (w 0x217c2558d7d0952 0x17cc33f410f892e 0x36364b786628cff 0x17ac0938d890a1a) (w 0x203449c8103031a 0x350c40187b30eda 0x25bc3b34d8f8666 0x3a428687691272)))))))) (q (q (q (q (q (q (q (w 0x12ac6c48d831b0e 0x350c33e83331b1e 0x6a43a44d91892e 0x1db44b7883f1af2) (w 0x364e342850d0f66 0x6040d488610e81 0x1da44b78d791b2b 0xc141998d9301d2)) (q (w 0x360c28686850cfa 0x364435080d51b12 0x365e2e38baa9b23 0x24cc331850719a5) (w 0x24e4307896f0bd6 0x350c3e288ad0f3e 0x147c6c84d438666 0x3594087885f0a26))) (q (q (w 0x15406b410f892e 0x360242fc0e70256 0x5cc5eb4d6581ce 0x36660c181269b03) (w 0xd1a6cdc5dd0c51 0xe142564d9d85ca 0x36760c38d9c9b3f 0x368614985c703f5)) (q (w 0x27ae0df89eb0591 0x243a6d1c1910e81 0x13642a484f310be 0x217e4f0842f0212) (w 0x2d64329887b1009 0x362444e81ab0fee 0x125c0c088f501c6 0x200c4f0842f09b2)))) (q (q (q (w 0x43c3fc876d10be 0x23d4071820e9b4b 0x369e42f819f04e2 0x22746bc840d1511) (w 0x1a14275814305fe 0x2a244c48d809513 0x12343a48da70fee 0x15ac2b6880d09a6)) (q (w 0x200c3428da51946 0x2784084842f10be 0x144c24b84b10eda 0x1fe408784d909d6) (w 0xbd417d8d7290bf 0x35e217ac68d1ad6 0x4aa17dc68512de 0x364c6c449e180ce))) (q (q (w 0x1db46c78ced01aa 0x1a1433e8333060a 0x1fd428f8d551006 0x248a42fc51310be) (w 0xa1c10c4a898612 0x4245eb4ca384fa 0x14bc44e417382e6 0x125c256840d09b2)) (q (w 0x31126b9c8531ad7 0x360c6b98d818206 0x217c087851f0efa 0xac4173865c9ae7) (w 0xe142b9869f0546 0xc4c491465d895a 0xd341a382a1043a 0xbb40768bd5056a))))) (q (q (q (q (w 0x6ac17a4d8f830e 0x1da43b2877105eb 0x2f5c6cf88aa9b27 0x125c0748103183e) (w 0x22ae6b9854510be 0x17ac3a088610f0d 0xbec33181810352 0xccc49c80d512de)) (q (w 0x1a1433e84ad060a 0x1dbc6c9889d081a 0x22ac3b987690eca 0x13ac28984970a5e) (w 0x35cc2a2810f09b2 0x34043b843338a5a 0x40c6cc48ab8ede 0x1dcc6c788aa97af))) (q (q (w 0x3b427c852f17ae 0x43c26c85130666 0x34043ec433390be 0x14a432b48ab8fae) (w 0x35a400387070d96 0x103425680ef01ba 0xaf425c831f0632 0x14bc08a88fd113a)) (q (w 0x35cc2a2810f09b2 0x2edc14f8497022e 0x72a25cc85f0666 0x1c1c36086570af2) (w 0xbbc6a886a50d32 0x12b401582e9028a 0x12e407689210562 0xccc08b829f176e)))) (q (q (q (w 0x43c26c849710be 0x45e2b98c34821f 0x5160d582ff1aed 0x35340a28bd70f59) (w 0x2044074890f1162 0x1f4c43587f3108a 0xcce087878b1056 0x1e2c1998a3b1021)) (q (w 0x3a44084333821e 0x43c435878b02e6 0x3dc46f410f8666 0x12e63dd876c8667) (w 0x35944658b990959 0x10a463b4529892e 0x12e2294c5290aaa 0xa0c6294707821e))) (q (q (w 0x9e6196835d04f2 0x9e417e83331489 0x12c43b787690d0e 0x14b424b8d63195a) (w 0x1a1c17f82788667 0x1dbc3b487710eca 0x13d429684b10f76 0xcce08787070666)) (q (w 0x4b42aa80650d2d 0xe144ae883a8d2f 0x20c424b88390b8a 0x33dc32e877e90bf) (w 0x31dc61c891b077e 0x189c2aa88d30852 0x13cc2768497096a 0x12d402689dd032a)))))) (q (q (q (q (q (w 0x1c1c19988df092e 0x14a4656465d821e 0x189c25a865d0346 0x125c383833311be) (w 0xcce0878b91021e 0xcb4148803906b9 0x197622186788a53 0x23c2469c507154d)) (q (w 0x34fc32b48fd8bd6 0x2412487c6a50af2 0x2a84487495d8be6 0x243e25682b30562) (w 0x6a47ec68311f9 0x28ee0078019002a 0x1dc25ccc1030edd 0x3dc4958c538206))) (q (q (w 0x34fe08788df1732 0x34fa6a8c1c10b01 0x1df269fc10f1722 0x2e6446f4d638206) (w 0x359656c83489733 0x92a6b4cd6311bd 0x171c3234d7384ca 0x43c6b44d778916)) (q (w 0x292c1ae4d698666 0x364e69e83469b1f 0x367e17581c3055d 0x369667482e70db5) (w 0x34a4314827108d9 0x35bc2f9862b130e 0x17bc2f48b270f0e 0x14f429b8c3b080a)))) (q (q (q (w 0x1a143b484971b22 0x36543c34d918bba 0x86c47e8ce71a7a 0x1da4286868511e2) (w 0x34f416d86da99cf 0x9bc13482ad0556 0x137426f862b0b0a 0x17a427e87871ade)) (q (w 0x14f429b8c3b080a 0x24e4593867d0be6 0x17746c884a719ce 0x1c7c286868511e2) (w 0x1da4351869f0e26 0x3bc61c8d7d1b12 0x35407480c501da 0x13431380f71ad2))) (q (q (w 0x43c46f8497096a 0xcce19987071a7e 0x74c0f285950f01 0x24e459382cb0be6) (w 0xd12673c6530ed2 0xaa436d8d3d04d2 0xe142c086a30d3e 0x86c47e87870efe)) (q (w 0x177432982a119ce 0x1dfa478c76911e2 0x243e2558627121e 0xad4015869f1b25) (w 0x86c3b282ed030e 0x4344878ce711e2 0x14b46b4876f0d0a 0x12d4026862701ee))))) (q (q (q (q (w 0x12ac275810f11be 0x34fc24b8333095a 0x2e4408787bb0e0e 0x356417d4333821e) (w 0xd1c1368d3c8e0f 0x2d4c5248191069a 0x1824143864084db 0x143438348f18b86)) (q (w 0x243e00a8d708e0f 0x23ce01582eb11e5 0x1e2a5c8c3270431 0x43e199810f0f76) (w 0x335a199c4f50f59 0x9a41a54ce7870a 0x9140db4d3f861a 0x35c6298810e9ad3))) (q (q (w 0x36460e085dd0b01 0x24426c9c1030eed 0x1db26cac73b0b8a 0x35c425c4d6d9ada) (w 0x339e673877e8973 0x5126d3c7bb0ee1 0xcac5c84da98d26 0x33c61be8cf09723)) (q (w 0x36ae06d80e70d49 0x19b26cacd950e29 0x259c1a44dad8bfa 0x36be2b9887a8693) (w 0x12b26d8cd830959 0x11e42b64db39afa 0x17f43154db58d1e 0x36e64a387c89b6f)))) (q (q (q (w 0xea417586011b49 0x102443d83cd029e 0x192c3388d2b00ea 0x279418b826d0c9e) (w 0x1be438b8771116e 0x1a7c3528da90d56 0x1da400386990d46 0x3b40778d89009a)) (q (w 0x12b425a80e901ba 0x43c24b862711be 0x53e2a28d710972 0x36243b48da90ee1) (w 0x1a94698426d81d2 0x12d406e80ef009a 0x125c31388df095a 0xea66b884b9021e))) (q (q (w 0xea46d8814f1b65 0xc5c696414f892e 0x151420683691842 0xac19f82b48753) (w 0x3f453d86ef025a 0x129c1b4849707a2 0x43a1e8c04d081a 0x125c25a84b90752)) (q (w 0x82c69143a99ae2 0x36a408187648e2f 0x237c07b8c530e2e 0x4341d18ce68e2f) (w 0x3dc1b489470f02 0x125c25a8103009a 0x314e6b88da693cb 0xea438b84f113c9))))))) (q (q (q (q (q (q (w 0x53c2068d7111be 0x1da46d487648753 0x337c0e881f48e2f 0x339e505867093cb) (w 0xbac6614d318672 0xda444e87031a62 0x229a698c3a3081a 0x21543bf4da5928e)) (q (w 0x125c67588a509da 0x10341b4837d06f6 0x1df41e88d2c86fb 0x274a1e8c40d06d2) (w 0x13b46988cf70852 0xda45758c2107a2 0x125c25a804d081a 0x20c3a543d191be))) (q (q (w 0x217c34b83df0342 0xdd425887711082 0x12d4026839506d2 0x31ba1efc8df092e) (w 0x171c50f8c290302 0x1da43b28787186e 0x364c1ef84eb0206 0xe546b184ed09ea)) (q (w 0xf4446f8497096a 0x12c4268810f06fa 0x53c253840d0752 0xd6a1efc4b91ae2) (w 0xc1413289371496 0x1554338862d0302 0x33dc6dc84290862 0x13b41ef8c531a2a)))) (q (q (q (w 0x10341b483d11ac6 0x125c25a804d01ee 0xea425c837d11be 0x2e640878d71029e) (w 0x5c4271414f9ae2 0x6ec6788d2b0c9e 0x374254837719d6 0x12ac25a804d1872)) (q (w 0x11d430e4171892e 0x34ac1c08d6e8377 0x9b63b9826d062e 0x101c6248d1508dd) (w 0x15442a681930852 0x1c4c0b8826d0efa 0x12d40268c390dfe 0x237c35080f70952))) (q (q (w 0x32b43b98d71021e 0x1dbc24b84b9029e 0x125c25c814f195a 0x88c0e5414f8a5a) (w 0x32ca136c2b102e3 0xdf6338862d060a 0x43a1d4c409078d 0x43e0a784b90ff6)) (q (w 0x74c0f28595117d 0x15fa0a7c5d50ba6 0x17542e888b506f6 0xf7e404810e87a3) (w 0x237c07b814f0591 0x1e0a0a7c10f0fd6 0x11be08783df01d2 0x1e0a25cc6850acd))))) (q (q (q (q (w 0x2f5c3d244d199da 0x1e0c268883d1b52 0x1f2c237851f1152 0x195c14f88230fd6) (w 0x125c1ef85d50bae 0xa7c411814f021e 0x175424b85d70cae 0x1682087c10f07be)) (q (w 0x2734458414f9412 0x1eb4071878a87bf 0x134603d8c8c88df 0x368234bc40d1139) (w 0x18342d048558106 0x11ec24387cc90bf 0x277628f89dc9413 0x2e6634784910ae1))) (q (q (w 0xd6a507c5f5141d 0x9bc3174c49834e 0x2bc657882ba98a7 0x19b2637c21d0c55) (w 0x36bc1f74cad8c9e 0x33ae0ea85949967 0x142c00c4d2b8bf2 0x192c6524d2d8a0a)) (q (w 0x32862f98ca0994b 0x34c63c882ff0fed 0x33326b1cc9b1979 0x11465e4d6f808a) (w 0x364e12f896e9ae3 0x1d226d0c61318f1 0x6a40958da780e6 0x265c42f4da98302)))) (q (q (q (w 0x14246ad4db18432 0x6340934db38a06 0x36ee1348db69b73 0x12d26dec06b0251) (w 0x17cc2d14dbf872a 0x370e0158a709b83 0x37161e480450b2d 0x12b2128c25103d9)) (q (w 0x68468145798af2 0x371e08488de9a07 0x34f21aac3550589 0x23042a64dc98d3e) (w 0x372e24285709183 0x1a826e6c4810c91 0x30a45d546a181d2 0x37460c688ee9b9f))) (q (q (w 0x2ee26e9c1c31245 0x335a6eac0e90212 0x33126ebc3a50746 0x3dc4a34dd983b2) (w 0x1bbc01584ac9bb7 0x6944304ddd8566 0x378622e83ee9bbf 0xac415982eb0395)) (q (w 0xa1413d82189bc7 0x1a4c28e88ae84f7 0x1aaa6f2c843121a 0x1a5c25546c38d86) (w 0x23cc4d64de7895a 0x12d2479c0e90562 0x4b408380fd14f6 0x29ee2068867092e)))))) (q (q (q (q (q (w 0x37a628185090f99 0x2e326f5c29118d1 0x2d4c36d4b8d84e2 0x35761838d5c9bdb) (w 0x12b26f7c317125d 0x6041cf4a7b94f6 0x50c6b5439f94ca 0x31143d54d6b90ce)) (q (w 0x42407486a11ad6 0x35ae11186e68d43 0x2e441ae4df1859e 0x37d614885eb1be7) (w 0x22726fbc0750799 0x143c4694df988ba 0x12dc07b8d1491a7 0x19ec223867c9bf7))) (q (q (w 0x37fe0818bb89bfb 0x243a0dac2230369 0xda46784e018a06 0xb144c58b4899e3) (w 0x2d2622a80d69317 0x2382701c39307b9 0x17cc54e4e058bd6 0xd7c0c088f49c0f)) (q (w 0xac467982e5060a 0x329247ac0e9053e 0x19c433785fd0bf6 0x38143204ca5863a) (w 0x3816592860914be 0x382646a85bb1175 0x287c705c9010edd 0x11344a54e0d8ed2)))) (q (q (q (w 0x7941628b9112a2 0x6043b489010ede 0x37d470549019c1a 0x2eac6bb860d1496) (w 0x1da414889010efa 0x25465c882c49203 0x1dac2d589011269 0x43c3c487810eee)) (q (w 0x1e2c70289349203 0x16ac3b487811202 0x1bfa480c789021e 0x125c25588c11872) (w 0x18d631a859e9183 0x16ac323848b0fc9 0x22b42dc88a49c17 0x24ec48f81fa9c1b))) (q (q (w 0x1ebc70287f29277 0x2e22707cb870b56 0x383c3f44e118c2a 0x16ac702895e9c1f) (w 0x38562de877e9c27 0x24063c4810f1202 0x24d270bcb87021d 0x43c3c489010d22)) (q (w 0x186612b86189203 0x1e2408785af0efd 0x53c2d249019202 0x38662e08e04829f) (w 0x237c466851d0d41 0xc9c49d4e1b8212 0x40c516493b858a 0x1a8270ec901145b))))) (q (q (q (q (w 0x9e44148dc70a3e 0x12c43f88e1d11b2 0x203c3e888cd1202 0xbf44708e108d43) (w 0x25444144e119496 0x23643f889971c36 0xbf417b880f1c22 0x23143e889010d42)) (q (w 0x1a4c5dc88ae932f 0x251c4144e1b81d2 0x1fc425b80f70212 0x265c6f28901092e) (w 0x29ec2a84997918a 0x43c70d85ad031e 0x240424b880f01d2 0x22bc34888d51bca))) (q (q (w 0x16b64cb86a10d26 0x1eac480898917ad 0x2a2c49b46a185fe 0x1a842d6499794ca) (w 0x189c15186ee8b5b 0x13b4688866a8d43 0x12ac32789650706 0x189c48d8ddd0dde)) (q (w 0x18347054383892e 0x5438a46ef8502 0x1fa253dc019001e 0x38144084d118b5e) (w 0x38644104de5900e 0x23aa705c82b102e 0x35b20b8c99b02e2 0x15ec48d4d6d81d2)))) (q (q (q (w 0x202270cc10f1242 0x5cc2eb85d517ea 0x22aa0b9c49711fe 0x144c3f987d511ea) (w 0x22ae4808a2d0f76 0x12c428f8d6d02e5 0x23d648087bb0a26 0x23fe46b82791259)) (q (w 0x37d44408bab07bd 0x23fc1488e0b04f2 0x12c42d785b911ea 0x28b43dd810f0b56) (w 0xf7e45589010b5a 0x33ca436c86d021d 0x9e445e4a4d949a 0x12c41ef88f5103e))) (q (q (w 0xf7e4558901145a 0x1ecc6808a4d0f69 0x1eec28983df0fa6 0x1bba1efc901145a) (w 0x1e3c5c387e912ea 0x1bbe2d787df0faa 0x200c3ddc60d1aed 0x2082455c7fd100e)) (q (w 0x1eee527881d0f76 0x1eea4f2c1df13c9 0x27942d78dc71bfe 0x24b2516c10f0b56) (w 0x16ac4f28a2d1b8e 0x38644554a2d821e 0x147408785af0f76 0x203470c892c8f77)))))))))) (q (q (q (q (w 0x247c4f28a2d0f76 0x16ac24b85b90dde 0x207a377c989021e 0x16ac6e387bb93ca) (w 0x23ac40248ab821e 0x22ae29888aa945b 0x22aa4cbcb91132d 0x292c37787e7123e)) (q (w 0x1bbe17f82f705fa 0x26243778bd70f19 0x379443246ef85fe 0x24b2455c5af0b56) (w 0x279445588eb1c16 0x16ac2d78e0f123e 0x292c51688ab821e 0x279617282fd05ee))) (q (q (w 0x16cc69a86110fdd 0x28b63f98e0f0fae 0x2794516891f0f75 0x43c2d58a4b1156) (w 0x1bbc17b82fd05ca 0xbde48085ad07be 0x1ecc4758a270f69 0x1bbc17b81bf0fa6)) (q (w 0x16b448083df05ca 0x22b46c38dfe85ef 0x360a1efc10f0b72 0x5ce0b98dc70a3a) (w 0x19ac2c483831149 0x41c07e8ddd0c9e 0x125c46f84b515d2 0x369207ec627021e)))) (q (q (w 0x22a456085b301ee 0x1474293881d115a 0x246c255840d01fa 0x219408784970c4e) (w 0x5cc70b810f1ace 0x1a442d6890107be 0x22ca07ec2f70d26 0x16b2083c8b90b66)) (q (w 0xbdc343869110da 0x63c5c540fd81fa 0x207c13c88c682e7 0x12c447a88ff1c26) (w 0x16f43f385b70f8e 0xef42df8e1d15de 0xbde2d6810f01fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,792726454290980997),(25,8560262142083443769477),(26,2150098844208105591415719610859524),(27,66498963746517840032841861),(28,9408924951217691926690),(29,108312969494662),(42,391843405828792327),(44,64986515105338800915710087),(45,1035941177416278159),(47,122060287959175),(52,77379554490089514397335697),(55,436895898468458528),(61,1328598175166021636),(66,109962438246537),(67,1278101),(90,4686022487208918261815),(91,382843355748802585),(103,102265387180181),(107,17614157431096058850378155918396276740),(111,14942159953224739758086),(120,468429892288651341),(122,110510113488912),(126,869242562543157312),(131,1080990362527146084),(135,6980034645),(139,88859885128368867582066694),(154,999920078253432979),(160,66498963579883003948712076),(162,77379554359464781218594973),(165,418870503634346005),(167,9372026980913873535142),(168,67624126308374),(174,572008833883758614),(184,88255274563518880117104644),(185,508960090515644441),(190,9683496604854182252543147880195922846789358632964),(218,32040223843353881234153476),(219,1324114368627269638),(220,436899746557763616),(221,76775681952659249403863214),(228,1315079681447600132),(229,1315106069726666756),(231,11544101029),(232,11544076420),(235,2292182188181463838263381710028846),(237,1324087980348203014),(238,14757800630218742456338),(245,1035941177416278183),(246,1035927981531652230),(247,18777597050402363529304283675741339692),(248,32040297616812779986280454),(259,1806001728584532012),(263,2292174759936580771259925106393116),(265,4685909891719534927897),(267,454910297112125460),(268,102266259734690),(277,105015844151461),(282,9445800424966601416864),(288,220702222412103702),(291,30239925592079),(293,105007722922016),(296,1035927981732978822),(310,88255274419400942188396548),(316,633902377031190895000385036450),(317,837766848812695697),(319,869296994543485073),(320,1085473625552068770),(324,14647012062339038109700),(326,9445818460806795600017),(331,3726625153942532038681),(332,105007723020320),(333,633897844481704544924962390160),(334,468426593351049284),(378,9408852893622244491421),(379,869298088014684224),(381,5172571589052354718950011425759380),(398,8523595835),(409,9371648620262064889941),(410,9445881505702947012790),(412,14905541226988472623148),(420,257522057164158973076612423712),(423,38387564232378275183771710),(426,1157531219388670118),(428,1148524020133806240),(435,80273342496835),(439,200118431785009),(440,887298196832829572),(441,896305396087570564),(444,4462635249165255850931743397904516),(446,3914970567321262461352308795752528),(447,69826370871355),(451,11953868503918762827780),(452,11953940561512800755716),(453,11953940565911115702276),(455,13691846853),(456,13423386756),(457,13691822212),(459,572019281391763503),(463,633883637537180634987033206804),(467,12027664488512367419398),(468,3837341644433029382212),(469,12027736550504854511622),(471,1071984270166843593),(476,963883583378350214),(477,1035941177416278150),(488,58830852104265),(496,1182079702824601934320332160512943456423944196),(497,247715573369307155),(501,12103674452111405091059832240910814392972173526411770159333380),(503,15053020595190753755202),(505,923326993851793540),(507,129757473153181),(508,932334193106534532),(510,77380144857966263972266129),(511,986377388634980484),(512,752167665607172197),(513,119860593524899),(517,3726625148993857298457),(520,554003234286264358),(524,8560262140434176327816),(526,9445746394416463446176),(544,88255422209552704338296836),(556,121502545084448),(567,1144000075715485717),(585,68010268698602296885641361),(592,13503584177088541343790),(601,17614096554156082120614521895129235460),(604,9408852909568586088656),(609,436900845800595473),(616,163424407381511098843497807876),(660,77380661380287484403196066),(662,11275001941),(685,1013428126947221654),(698,92368775725188),(700,3726688205987186515988),(718,4685981958661636603942),(723,8781695141207319584934),(726,869260704619339840),(743,2251609936497483573855380341899308),(748,544759509646401568347849367685),(749,53332152950839),(753,1639371844329701420),(754,1639371844329504812),(755,1639370194458083372),(760,131957301805228),(770,13503521126143398363182),(771,463926292795432998),(780,1080995317645164721),(781,1144046262788145326),(782,1144045712428351662),(787,5704802357),(794,8892398124198543278257),(797,391851654179504153),(798,549710364806472507283817545862),(814,1153061707239252167),(815,468430992672546863),(831,1153061707239112815),(843,262472305979671133940831764508),(844,1751936540138848260),(845,69822679662617),(846,1751958533056086060),(847,1787965337157812228),(848,2028451434957481429006789376000004),(849,1823994134176776196),(850,1842008532686258180),(851,486445941139333188),(854,3252489),(855,3318025),(856,3350793),(858,3318029),(860,32038674285319895036256262),(862,3318043),(863,3350811),(865,2400521),(866,3252517),(868,3186983),(870,3252519),(872,3350823),(873,1769972931565568044),(874,14352044320389790793794),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(883,32038895677780574146494492),(885,3350845),(886,80273342496875),(888,3219781),(889,3252549),(890,3318085),(891,25390246441303524251942918),(893,3252551),(894,3318087),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,631419243803661406391147667604),(900,3318097),(901,3318109),(904,80273342496868),(906,900800198816596040),(907,8301904128514036301848),(910,80273342496852),(912,864771401797632064),(913,1143994578694602878),(916,2990429),(921,1080944183911415920),(923,963850593599782998),(924,819735405523927094),(925,1035908187637710950),(926,80273342496792),(927,1008886589873487968),(929,85771571437601),(930,657604719426961424),(934,54429382639636),(942,2292174757820739162940200808988716),(947,1153054010523484333),(954,80273342496820),(962,4169432579004164341805),(971,3837377668281373466660),(979,3837377677628765970468),(984,9445818460807936712880),(991,132504910045341),(998,119860593524856),(1006,47833118335026),(1014,436895897461628957),(1021,69824827285557),(1029,119989023840511190087385094),(1034,32989040254996),(1042,508963938873499696),(1047,69823350931488),(1055,508942496181723153),(1060,292763116058705949),(1062,140202833854654),(1064,571992890360987677),(1066,1085478022457639057),(1067,1080990362929848372),(1069,47833118335029),(1071,1085495069048692902),(1072,508942496181780497),(1074,131949516365876),(1076,80273342496888),(1085,3837377684775725842509),(1094,441403896880578610),(1102,262472305979671133941301526556),(1115,1567305453124837404),(1120,16949624572749767481173605434639425542),(1125,15089828501747556081668),(1127,15089760920264280948740),(1129,995408780232728640),(1133,463922444504809545),(1134,8855473083358559150134),(1135,51682885672982),(1136,1148524020670759074),(1137,69825297276990),(1138,69823140833611887920095368),(1139,53332152991769),(1140,382838957635182617),(1141,382838957366747161),(1142,1148536666665377990),(1143,382835107532316694),(1144,77380661380311127124451497),(1145,16617074122983433899005190939286323206),(1147,572024230469492798),(1148,51682885394454),(1149,34088551882774),(1150,631422265933567367888969638038),(1152,106108711247896),(1153,1013428127551529110),(1154,495453140528439366),(1155,2271904730338006202848682145497134),(1156,51682885673030),(1157,8302030241949530955840),(1158,141295700869184),(1159,119860593524904),(1160,1044962120432017577),(1161,8560329699926144901289),(1162,459414445824065560),(1163,1040450275608436886),(1164,69826371108947),(1165,47834460618772),(1166,572024229194113079),(1167,869296994543542434),(1168,30240126828564),(1169,262470492037476332793191841836),(1170,118209782292615),(1171,9445818439365111021737),(1172,7933005284632488460420),(1173,140200686051478),(1174,1080963974248079414),(1175,572019281996005438),(1176,1153054010523623612),(1177,1153054009516851357),(1178,131949516365848),(1179,855784546259771542),(1180,1148522920622260386),(1181,8560158545545971155080),(1182,140752253845613),(1183,571992890495336480),(1184,69825297342526),(1185,9445746397715736690893),(1186,46733808001044),(1187,127005875314838),(1188,67623522172948),(1189,9445818460806795600041),(1190,8523538487),(1191,10939973686),(1192,869295344940531874),(1193,72846340961476933524832328),(1194,572008834085085222),(1195,508942496047562769),(1196,45633759518740),(1197,69823350833184),(1198,1076417492459233350),(1199,1144024264971591785),(1200,32989040255012),(1201,2150183033198643116711202311913476),(1202,572010484829143110),(1203,468429893160902701),(1204,69825498578976),(1205,3837386668333064380454),(1206,34088551882790),(1207,103915527094429),(1208,3984965149814021595204),(1209,571992890495377446),(1210,436895898602479645),(1211,90713266470932),(1212,900825484295184448),(1213,105007051874342),(1214,508960090381426720),(1215,9445818464106941382829),(1216,572024229798355023),(1217,508960090515308561),(1218,515045322516465976012119801990),(1219,454914145604223049),(1220,85767611424789),(1221,77379738826909367880048808),(1222,414377898519330836),(1223,9445602263833211363488),(1224,109956867596340),(1225,83015275585556),(1226,900819986737045558),(1227,5192774758704805167823745989156884),(1228,105011884277870),(1229,382836208453320729),(1230,140203706269759),(1231,554002134774620228),(1232,4169419070955336572998),(1233,864796144030826669),(1234,4169459613798215843917),(1235,75318694191124),(1236,30238717452308),(1237,382843355278901268),(1238,382835108740366361),(1239,382836208453287961),(1240,1643872141999194156),(1241,436895896790540313),(1242,756683907134595081),(1243,436895898602283028),(1244,864776896871931929),(1245,69825297104947),(1246,436900846605959197),(1247,8302034749947271946388),(1248,123315119551120691188826178),(1249,30239925518361),(1250,1040437078246555702),(1251,35737819201561),(1252,328780366661976069),(1253,30240126844950),(1254,139652338819167),(1255,238708374114467845),(1256,62870636653085369849487502),(1257,53332153073729),(1258,238708374114582547),(1259,12752183319),(1260,35737819324454),(1261,8854932610720404930640),(1262,53332488675393),(1263,69825498677280),(1264,144128933447737351),(1265,67625669918740),(1267,486445941139071012),(1268,9445818464106941358256),(1269,14362796195),(1270,572013783363952665),(1271,495453140528291910),(1272,4058752127208035762198),(1273,77380661164111952100982929),(1274,572024230469492830),(1275,1013428677844263110),(1276,1013430327178879174),(1277,972895730301067411),(1278,968374535333118072),(1279,1148541614467588279),(1280,869298643609600157),(1281,7379562367347023413268),(1282,77379554359460933263442077),(1283,13356163207),(1284,1013429776952729720),(1285,314470321470415540720478142508),(1286,3837386689776091471910),(1287,4686026999605779816518),(1288,9445746394416463552672),(1289,77380144799408473029337248),(1290,77379554476576516559077533),(1291,130857387212871),(1292,127004733988935),(1293,12282282007),(1294,9445800424966467199136),(1295,1085473625350619296),(1296,127006345191599),(1297,463924093772177430),(1298,77378373745326065200660625),(1299,140200686051494),(1300,127558851878983),(1301,463918595878494230),(1303,4169432575156343152648),(1304,109959283875945),(1305,572024230267854903),(1306,131404391702703),(1307,140754602614959),(1308,495453140528439334),(1309,981897982155915292),(1310,100616455241791),(1311,100615380787239),(1312,4685981960860727042096),(1313,1319612968828518444),(1314,1148518521837469846),(1315,544992186539229222),(1316,14905446628856040955950),(1317,106115557081250),(1319,900819989153259574),(1320,109959283810388),(1321,131949516365908),(1322,1080990362527146085),(1323,77380144799411771899838671),(1324,900819985864597567),(1325,109959283810356),(1326,9408924972107942928520),(1327,140203907670206),(1328,1071984270166646953),(1329,1148550411634270377),(1330,9445602261084029599904),(1331,1013416031312691345),(1332,4169401060404647960601),(1333,262468981064678267941168398340),(1334,3726656680789190877209),(1335,4169432588350818648072),(1336,382843355748802580),(1337,69825498669118),(1338,123314603042287727034376258),(1339,4169459613798752714829),(1340,53332421550112),(1341,981897982156275784),(1342,140754602025055),(1343,69825297047577),(1344,62129588469808),(1345,32946918338680239438708780),(1346,9408924967160811716770),(1347,34088551653395),(1348,2150158270771006118245676999884844),(1349,88520819679252),(1350,53332421550148),(1351,572010485097168925),(1352,572010485097603104),(1353,46731391868947),(1354,9408843898520101027960),(1355,391851654649405465),(1356,8818052631172441571373),(1357,32038784983802034472189980),(1358,69826371133495),(1359,1148536666665377993),(1360,454892702778163205),(1361,572019282063188035),(1362,572019281996062790),(1363,981897982156210240),(1364,69822679752751),(1365,1144034165945630846),(1366,140202632290494),(1367,508960089911697440),(1368,34088551858201),(1369,69827176046639),(1370,69823436013043914066395305),(1371,69825296998447),(1372,81915763957768),(1373,7084252332579876970517),(1374,33853944744784538091667500),(1375,906210496284196716207894282286),(1377,2271892346101135253292025345753104),(1378,1040453574210543817),(1379,33853944681723146380099628),(1380,140203907727582),(1381,58830852235300),(1382,140203907596478),(1383,1153061707239137463),(1384,1148550411030372535),(1385,468430990793400358),(1386,30239858483222),(1387,468430992672219143),(1388,468430992873758767),(1389,262473817100029646078455365636),(1390,3837386691975785865248),(1391,544996034964398118),(1392,77380661380308928101482672),(1393,486445941273698372),(1394,9445881489759759950000),(1395,33853944758301934177763372),(1396,8523702366),(1397,69825297129531),(1398,141304357847104),(1399,141295700803648),(1400,32644834507263269224767510),(1401,3837377684776262672452),(1402,1071984270166909129),(1403,1148550411634532553),(1404,468430992873545735),(1405,1040435979809579158),(1406,119860593524836),(1407,77077913371525862804349097),(1408,999917878962077719),(1409,8191322747112812363911),(1410,905303798645293176),(1411,35737349513248),(1412,58830852235332),(1413,69826370846779),(1414,1153061708514468047),(1415,104465886789671),(1416,65894390187793823386845316),(1417,1148550411701772454),(1418,1148550411634417830),(1419,1085495069048758447),(1420,981902380337037398),(1421,1040453574143320214),(1422,972895730502393991),(1423,9445881505702342918306),(1424,21103644601263457654040081686669410348),(1425,50583642480708),(1426,9408924972108614082722),(1427,9445881514498435940514),(1428,3837377671030823256069),(1429,70126220906306276918108296),(1430,53332488609824),(1431,1085494517078286505),(1432,1153061708514517214),(1433,122408425186410819356295234),(1434,119688342092277903713206338),(1435,423386197419933721),(1436,122060220317767),(1437,122060219670551),(1438,1080983771162443888),(1439,3984965149814424215629),(1440,70125667467949770584162437),(1441,8560262142083645120710),(1442,9445881515601102094542),(1443,8191327264457543311495),(1444,1260136399559330621244211740964267442271469572),(1445,69826371108929),(1446,69826371133505),(1447,981902380201853007),(1448,3837359659931050475552),(1449,4362461201),(1450,3837386693622905561120),(1451,549493036985049138),(1452,35737819299865),(1453,12027664488512367419431),(1454,463906499438460975),(1455,463901001544548359),(1456,144296838723706290810476723457673614475268),(1457,468430992672694351),(1458,7084310912915574169664),(1459,896273505820680260),(1460,1044928033423687729),(1461,14462814868921438027822),(1462,292766964148019217),(1463,53331683303456),(1464,104465886994601),(1465,1148538315999994054),(1466,508942496182009901),(1467,454914145603756037),(1468,436900846606229533),(1469,553999385324347465),(1470,104465886920727),(1471,77379554490087314904653984),(1472,77380661375804227284615342),(1473,3837377677628094857224),(1474,67626274054166),(1475,131952670613609),(1476,140203706032318),(1477,508960090515644448),(1478,4169450606599229415441),(1479,508963389319012425),(1480,869299743725289634),(1481,106115557031964),(1482,572019281593180192),(1483,869287097865052176),(1484,8892344074404938121361),(1485,1067450426050068584),(1486,572019281391935567),(1487,33853944744784538091667493),(1488,10810269458237556883522),(1489,3837377684775725768740),(1490,139649251811423),(1491,4169432575156343218193),(1492,1035925232349929606),(1493,77380144848956865694474416),(1494,454914145604149268),(1495,508966138433806372),(1496,77380144799411771564171424),(1497,52232909922324),(1498,544992186538844167),(1499,67),(1500,53327991848980),(1501,53330005139476),(1502,238708374383042582),(1503,436878302859436054),(1504,436884899660742676),(1505,436895897662758937),(1506,62128917299217),(1507,30238516125716),(1508,77380144799411771899830473),(1509,77077913344508114605703313),(1510,8892344075504718184593),(1511,35737819324438),(1512,8302025743298712903840),(1513,9445881514501254799550),(1514,382841706011574301),(1516,8892235973167320187044),(1517,72846340934459736156848304),(1518,105007051849753),(1519,69823350931481),(1520,35737819324441),(1521,77379554490087314904318097),(1522,34088551882777),(1523,53332622934041),(1524,69822679785497),(1525,77379554490089513994952861),(1526,53330676473904),(1527,328780366661992465),(1528,292763116192899092),(1529,508960090515251217),(1531,77380661380305078736986272),(1532,35738289143833),(1533,35738154885145),(1534,77380144848956864553558185),(1535,77380661308244735987212496),(1536,77380144857966262831538351),(1537,123709756727450),(1538,571992890830938160),(1539,1148541614803345562),(1540,571992890495352854),(1541,571992890495377430),(1542,4169459613796873543697),(1543,62871706577752443885592712),(1544,72845344589573134576918664),(1545,572010485164253209),(1546,77380661380308926490812592),(1547,53332488675353),(1548,8486502191785355886792),(1549,53330676531260),(1550,72846340934460285912645768),(1551,5839020054),(1552,69823350874141),(1553,15089914069593136472110),(1554,712771),(1555,110016382124033657992216644),(1556,8744801644813093511366),(1557,423386197419933718),(1558,119860593524820),(1559,47834460635158),(1560,15053034108739421585474),(1561,2576128490155799620174094440783916),(1562,88859885128367218314625030),(1563,1085497267333898397),(1564,15089819494550180372486),(1565,119860593524760),(1566,1013429776953188487),(1567,1080990362527146057),(1568,1013429776952729733),(1569,423386197889835033),(1570,29139004497942),(1571,8560068465856640852101),(1572,7121298999746992775313),(1573,69824827367449),(1574,127006345191593),(1575,106115154436265),(1576,1044931881915940873),(1577,4169450606598088564781),(1578,35738289143837),(1579,2271892346101135253289826121170960),(1580,572017632124526614),(1581,70125999540869944015618184),(1582,2150158273189152981948456065581074),(1583,8560081978854747472005),(1584,53332622835737),(1585,70126220802705890684838024),(1586,140752253198397),(1587,72544293924463971663061140),(1588,77380107883386930619195540),(1589,9445746396616225054880),(1590,2150165702038314504837535380291612),(1591,4169459615997977010213),(1592,122609573044256),(1593,140203706032311),(1594,140753327587421),(1595,123314344747336099095494722),(1596,140203706294494),(1597,140751247286460),(1598,31435797993689342836023328),(1599,463918595274121235),(1600,77380144799411771899822240),(1601,33539064520742),(1602,3394583752918373408805),(1603,4058752127208975425609),(1604,391843405828882440),(1605,1148547662117085341),(1606,1324087980348203017),(1607,423386199231766547),(1608,4169432590551519699012),(1609,4169432590550513066057),(1610,131954818097257),(1611,508967238012370989),(1612,1148541614467629206),(1613,508963937866604583),(1614,77380661308244735383117984),(1615,1148544911525994665),(1616,4847775701157388791428572875685954),(1617,1085469776657326242),(1618,21103786607845476247582132495257681956),(1619,8523409192380991725769),(1620,50033618206745),(1621,572017629976780822),(1622,69826370846771),(1623,2576128491667288936085707345477676),(1624,4464566973385440542788),(1625,67792777977971358333020945953740931138),(1626,35735805804552),(1627,47833118089224),(1628,53332622811168),(1629,1080990362929848399),(1630,30830043577577798159613956),(1631,1035927977974374454),(1632,12876304794493026664514),(1633,69825498456124),(1634,262463237744553761983627837444),(1635,1248986025796747394734326425294449235749904430),(1636,51682885648391),(1637,2150158272886700134584118252052486),(1638,21763099804354644795244548),(1639,454899300049461268),(1640,4169459613798484222000),(1641,1008926177124515936),(1642,9445818464106941358281),(1643,262470492037476332790507159556),(1644,121509860581400),(1645,77378373754336014173970577),(1646,999917878961954963),(1647,1044931881915957381),(1648,382836208453263385),(1649,702607724915138581),(1650,85765463941141),(1651,2576121063724932449364843182899244),(1652,247607957346947703477347958790),(1653,4058752127208773836847),(1654,47833118089236),(1655,13503521126143398363185),(1656,262470492295739760873408970758),(1657,391847256133115929),(1658,1071983718196240553),(1659,2150187984958800258232302042628102),(1660,72846304040972138493558980),(1661,382835107062530056),(1662,119988322814685248619708420),(1663,130857454854183),(1664,140202632290487),(1665,508960090381033489),(1666,30238247649297),(1667,17614238568165740802326436309092384812),(1668,4685936917166730846270),(1669,69823350833177),(1670,2150170653798360943369593620054020),(1671,32038674276312695781498884),(1672,1035920281392980069),(1673,7342313103625336520777),(1674,55313890842610679671480414),(1675,2150175606465360032561454028734468),(1676,572008833883758630),(1677,1044962120432017543),(1678,35738289045529),(1679,100616454529047),(1680,436884902143983641),(1681,106115154411670),(1682,97311141642272),(1683,7181320242),(1684,508966138500735047),(1685,4169432591651031146543),(1686,1013431426018943123),(1687,53332622876701),(1688,103908144218140),(1689,69825297096763),(1690,9445881514498435940416),(1691,1148522920622260288),(1692,1639370194458222636),(1693,9408663730892821413952),(1694,1783483730917580844),(1695,508942495712141344),(1696,9445602264932790042781),(1697,631421661618267547455279857692),(1698,121503216304156),(1699,141303418191936),(1700,1643850149081956356),(1701,1148539957481570358),(1702,141295700672576),(1703,12752183459),(1704,743153319124181090),(1705,141294761148468),(1706,999868390804209716),(1707,1157525167309324342),(1708,1148544913673797807),(1709,119860593524788),(1710,14905446628856175190060),(1711,140200685887542),(1712,1035947774888738918),(1713,2292169807571370293487072987627524),(1714,257522661737749244834262409248),(1716,1324114369768120326),(1717,32038895677780574146437148),(1719,21763099898931336951439364),(1720,30830043577577798159638532),(1721,105015239254048),(1722,1148524019194282144),(1723,77380144857960215047700649),(1724,5192928275965131871057595853938836),(1725,9445881505702342918208),(1726,100061262823445),(1727,88859885128367218314625047),(1728,47832312815641),(1729,123151745458197),(1730,468430992873914404),(1731,131948912222229),(1732,10469679125),(1733,54981286076437),(1734,9445795936209307189405),(1735,9445602264932790157474),(1736,1067443828376248418),(1737,1076465326986903709),(1738,490279570148915054280358805576),(1739,77380144848953015792959657),(1740,15944596504596),(1741,1067415241476603984),(1742,103908211408925),(1743,454899300049502253),(1744,1148544913673797839),(1745,79169199546392),(1747,648558482005630985),(1748,68008017912019902714290198),(1749,15089819494548301324294),(1750,572024230469156911),(1751,3837386693624248025165),(1752,72846340961465389056073890),(1753,123709890871348),(1754,8892344075504718569632),(1755,4685981960860726591535),(1756,35735805804564),(1757,4685981960860726730799),(1758,328776518169952263),(1759,109407715909714),(1760,1044962120431878255),(1761,3136216737647807332357),(1762,31435871780652443064893447),(1763,423386199433338905),(1764,262463238002884740209226858500),(1765,77380144799410672119685280),(1766,77380144848956864352297136),(1767,5192893615759762727196541350101168),(1768,382841706011369494),(1769,17614319690372888063741565640496234533),(1770,3579060210200169848857),(1771,2150190460839210870385628521054212),(1772,17614360195764928077432756408097587204),(1773,127005875314711),(1775,508960088569397265),(1776,1010193228122389529720215117890),(1777,88255274473445787856699396),(1779,2150173129678587115110931150110740),(1780,123709890871416),(1781,5192841610489720765259077930688660),(1782,14905446628855839555601),(1783,572019281996005441),(1784,32038895686789422668619804),(1785,77378373745326066140283042),(1786,633898146639372471188912939170),(1787,5354813651073422274204568320524292),(1788,18777495613592522170709033767429226524),(1789,453124441942654536740139360338),(1790,140754602811582),(1792,1013431426019328168),(1793,70125372302027993497272452),(1794,77380661380308928101359778),(1795,131400163139639),(1796,131949449257033),(1798,1080987063992262752),(1800,1148544911526043810),(1802,66527500509208),(1804,3726634162789846261780),(1806,106111395618901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510315,get4 s2510315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292c4758997103d 0x3a417b82e505fa 0x1f9c3e3890114b6 0x16fc70e8aef0b7a) (w 0x16b408780fd077a 0x20e217bc77101fb 0x3a470c43838b72 0x237c68f89ba87bf)) (q (w 0x147448d857b135a 0x2422293c0e9021e 0x20ec2d585a5072a 0x3f4421810f0b5e) (w 0x20ec1ef89c50a62 0x210c08787f70b5e 0x3f441c82f701fa 0xe0e1c1884087bf))) (q (q (w 0x15ee41d85af1071 0x204c69a85eb11e1 0x2cc430485131b8e 0x21143ec85af1076) (w 0x3f4421810f07be 0xe0c07e883905ee 0xbde07e8843021e 0x149a1efc5e90c91)) (q (w 0x20ec6e38813138a 0x1dc428e810f0b5e 0x16e44208aef1a8e 0x1fdc17b8843021e) (w 0x3f607e883901fa 0x13a217bc5eb0431 0x182c1d74527826e 0xc043088b26875f)))) (q (q (q (w 0x284470045ad92de 0xa660c082988ddf 0xc04593861512dd 0x1eee3518a488603) (w 0x248a436cced01f9 0x37f45c048ab8542 0xc0e16e830291bf 0x25bc10c85ef0cc5)) (q (w 0x23d614f8bd491e3 0x292247fc6690c59 0x17dc0f7490184d2 0x24262678ca683df) (w 0x2c324cbc53f0999 0x16ec64949e58d0a 0x1ec634787b0945b 0x29aa1d7c5c1075d))) (q (q (w 0x8845634a4d86da 0x2b0624e8ca894d7 0x3812520c5b31481 0x14945e24ac78d16) (w 0x16b634185ac961b 0x33da4b1c36912c5 0x82c47e4b2786d6 0x1a5e1b4869691fb)) (q (w 0x375a0ebc5d103ad 0x1a446fa436b86d6 0x2f5e0808dd09703 0x25aa0f7c5d303dd) (w 0x143417d496b83aa 0x2fd62868d7885f7 0x83a13cc68704f1 0x16c4643420f9502))))) (q (q (q (q (w 0x2fd63428bf4990f 0x4b2649c149095d 0x32a60cf8ca780e6 0x22ea436c86d0f11) (w 0x6343c44cf7842e 0x359e114862a9a6b 0x19c26b6c199024d 0x38c3c74a299452)) (q (w 0x11ec2b64d798ed6 0x371e07687929b4b 0x1e826e8c0ed0f45 0x75c2bf4dd781da) (w 0x203c07487889bbb 0x17bc007486d90da 0x9bc13486dc9bcb 0x344668887e69beb))) (q (q (w 0x37fe3ef85bd0fcd 0x230427984ed164d 0x230624b84b7009a 0x14744b285891695) (w 0x167a2c4c10f092e 0x12d24b2c5131b7e 0x125c18b85311452 0x10a44604a298b56)) (q (w 0x27342de89d3096a 0x22f4468886b1022 0x22c408784970962 0x18244b28b309183) (w 0x125c460868312cb 0x161c08785ab01fa 0x3a43c548c190da 0x33b43c54dbf9022)))) (q (q (q (w 0x1a3c4b280fd1b7e 0x43c2d584971182 0x22f42d788c69183 0x20142d7880692cb) (w 0x32e42148b269b7f 0x274c53c84b51992 0x22fc453851f032a 0x43c24b85bd0b5e)) (q (w 0x29142ed881e964f 0x12dc22680f71296 0x1f1c452851f13a6 0x14b42d58497164e) (w 0x43c46089650d06 0x1e022edc86d01fa 0x16bc4108e1901d2 0x2912664c86d021e))) (q (q (w 0x19f428984b701ee 0x252e245894b1272 0x16f42d787c910ee 0x21b408785ab092e) (w 0x21d2700c6830a5a 0x22cc3e385b71296 0x14b42d584971c02 0x21b408789650d06)) (q (w 0x332442d881e8a5b 0x43c4608dbf0a5a 0x14b62ed886d01fa 0x30bc25a88cb1381) (w 0xdd4206838507d6 0x125c074891b0956 0x189c08785bd0b56 0x125e182867087d7)))))) (q (q (q (q (q (w 0x3f42968a29021d 0x22cc2c488a48bb7 0x3f429685db164e 0xfac3c0458990da) (w 0x16f42d788bf10ee 0x151443680fd021e 0xfac625877e87d7 0x14b42ed8dbf0b12)) (q (w 0xfae43680fd021e 0x14b63bf85af0f01 0x16263e385af0f91 0x176e2de85af10ed) (w 0x176c43a85b71165 0x6fc58987d28bb7 0x232e1b9859e9183 0x3f467680e910c9))) (q (q (w 0x21b41f5810f126a 0x41e52a810681fb 0xfae0f289390589 0x21b640685b3100d) (w 0x246e43e85b310ed 0x1f824a5c0fd1121 0xe5c36d496581fa 0xb9c17589c18672)) (q (w 0xad40e380349453 0xcb46fe4a55999e 0x289617f8a249627 0x6240c987650e82) (w 0x22c2593c7690302 0xd2a617c68f0d06 0xce4480c3471202 0x140c2848c2c9993)))) (q (q (q (w 0x89c10e862e9c03 0x337c11981d09c0b 0x94c10c4e0b83ea 0xa445c0864884a7) (w 0x35b468f83469c1f 0x9bc19c4e138332 0x384e1768e129c2f 0x32ba70cc50d0f35)) (q (w 0x36b42c18581081e 0x193c32982a91376 0x32be1b989108553 0xad415982a10551) (w 0x3f467688328553 0x29565248a549c37 0x385e1a38e170699 0x387617482ef0db5))) (q (q (w 0x387e15a81c30069 0x35321cfc693073d 0x229445488ad0552 0xc145c889cd0436) (w 0xacc17288f906b6 0xd540f981c1056a 0x6040328a651aea 0x12c40938129183e)) (q (w 0xe7c0f281030676 0x20340b987fc8553 0xe7c15488030a3e 0xaa62d585c50b86) (w 0x29940c08ddb024d 0x19450d8128873f 0x7941cf835503f6 0x12c470d89eb0552))))) (q (q (q (q (w 0x8c2c142a992ca 0x385c0ff8a4886ab 0x99c690439f9992 0x273607e881891f3) (w 0xa8415842a98552 0x12ec50c8c5893d7 0x3f41548778983f 0x332624f8cbc8553)) (q (w 0x1b2c24f8d270da5 0x88c16781b7197a 0x2054122802100aa 0x248467982bd1912) (w 0x6de0848bb7053e 0xaa42c380fd0ffe 0x12dc1908cc88553 0x4245db8c431856))) (q (q (w 0xad410e834c896f 0x284461d4c8985d6 0x349e02784ba9993 0xaa607e82a90ef1) (w 0x20ca6a6c1a91799 0xd1a6bac0fd1896 0x1ac3514ddb8346 0x40c2988c1e9c2f)) (q (w 0x40c60f4e1b83ca 0xebc6344e2183ca 0x10946168c6b09a6 0x26fc0af816109ce) (w 0xbfc70c81ab07ee 0x38843f0415f8f36 0x57c44283af8a3a 0x35407e84b11032)))) (q (q (q (w 0x139e6ba82a901c2 0x1a4c40e8e1b0fc9 0x2062273cd7509ce 0xebe07e84e7075e) (w 0xf22273c0f7147d 0x386c3ea4a3f880e 0x12da1d7c3af0fea 0x12de0848c2b1a4e)) (q (w 0xeba615c1970e91 0x67c5f743af929a 0x14dc2438c2c9a4f 0x6a43838c6b0ae2) (w 0x20cc65b80730ea2 0x134c3428e1902be 0x1f04449879b110a 0x35407e84b1077a))) (q (q (w 0x35d615480e1075e 0x9c45a98a490699 0x1a270dc6a3199a 0x12ec3a885130352) (w 0x386c258804700ce 0x212c081818d196e 0x38640af88331116 0x1e6c442888f0d0a)) (q (w 0x3f42588d751126 0x39407083af01aa 0x24ca0afc2a901b2 0x30b440c8d758b5a) (w 0xc1428985371886 0x221452f8b3113ca 0x30bc3e088930f36 0x3841d780fd02be))))))) (q (q (q (q (q (q (w 0x11c5a4415f8552 0x305c09585551972 0x63c28f88e71582 0x212c445888f0206) (w 0x57c15480e501fa 0xb4c020817c9693 0x20cc1a3834b0256 0x5ec0bf8ac10436)) (q (w 0x24e41968103031e 0xc142898c431032 0x224c3418a5f1662 0x2d24425888b0f82) (w 0x3841d780fd02be 0x57e15480d901ca 0x5f60af80fd0ffd 0x5f4154c0fd0ef1))) (q (q (w 0xb4e138874682fb 0x2a821d7c9470fa9 0x70c5b040eb81d6 0x310e0818bbc9693) (w 0xe617e88e10071 0x2cc24d1c2091345 0xcbc5e94e1b8a6e 0x38860cb8bee97a7)) (q (w 0x36407280550d45 0x4ac18683070db6 0x4246798d9f024e 0x185c5e94055853e) (w 0x246e61f891a8c2f 0x2a5c4f883050cfd 0x11cc2b3467f8212 0x26e35b809a952f)))) (q (q (q (w 0x28aa35bc53d1b41 0x45608a87dd0caa 0x42433f85130975 0x2f4e20783868cff) (w 0x33ce3d1819b0f01 0x116c27bc4f70aad 0x8d611a85f09b43 0x37ea3d6c1890f59)) (q (w 0x27d26fdc9f50c9a 0x7a41624b7b96f6 0x13de23084f683d3 0x2342660ccc109fd) (w 0x9343024e2395d2 0x1a443f746058cd6 0x51c40a4e258fb2 0x13bc53a41478292))) (q (q (w 0x19c20a4c5550aa2 0x6243c944ef864a 0x2ff63488bfc9c4f 0x38a62e98c87117d) (w 0x276e2e885d313b5 0x181c36c824916d5 0xd1a5b5ce29190e 0x2043994e2985da)) (q (w 0x71c1aa4e2b80fa 0x34044114355939e 0xc146a74e2d907a 0x8401185849c5f) (w 0x1e02719cccd1c63 0x16fc40b4e3582fa 0x16cc3c34e37904e 0x16f44184e398f02))))) (q (q (q (q (w 0x3847094e3b9072 0x201c2db87fc9c27 0x1e042db87769c7b 0x31561768c549c7f) (w 0x2ca2714c1991c51 0x127c6474b2980e2 0x124e0d48492893f 0x20ba551caa310c5)) (q (w 0xc9c1714c8f85ca 0x168403083b89c83 0x272435140618b3e 0x16f43de43b981be) (w 0x1a4442149c98f8e 0x9dc34e86de9c87 0x4245c280b48dbf 0x250465240b58a3a))) (q (q (w 0x2e161768cc29283 0x329632d831b0cdd 0x232443c8aff1135 0x1fac41188d1117e) (w 0x330e26784c495ff 0x182463c4e458a76 0x234429d88bf1c8f 0x392e074888a9c93)) (q (w 0x276a726c18d024e 0x2ad2727c8c908ca 0xdec43c83b1099e 0x39244ed844d1116) (w 0x39265848375117e 0x1d6c1d8808311c9 0x1134232846b10f2 0x22a453188c913b6)))) (q (q (q (w 0x1fac58483751c92 0x22d4411889b11a2 0x16f457f49db917e 0x276c45a88cd0b72) (w 0x2324143893893b7 0x16cc16287eb19be 0x166c2c981d30b56 0xe542ea85d30f96)) (q (w 0x337402f86ed098a 0x13422cdc8230a76 0x3dc093812b01ce 0xe840c68a93099a) (w 0x8142c98595072a 0x16dc42e85d50ba6 0x13444ff883c89a3 0x166c267888b10f2))) (q (q (w 0x38b2268c8230a76 0x3934404459b897e 0x226c468859b01ee 0x22d420082c88b37) (w 0x276c41185d30b36 0x24141ca84ca8803 0x166e45a85d30b5e 0x241402383c10ded)) (q (w 0x3a406c812b1612 0x22d42d78809024e 0x10042cd80f7031e 0x174c1f484d11152) (w 0x23344ed88d11136 0x144c33843c18f06 0x133c1d684c487d3 0x134634a8bea8803)))))) (q (q (q (q (q (w 0x166e0b78175024d 0x388c2e985d70cda 0x19943c188091c96 0x256425543c18782) (w 0x154e291855290bb 0x2d120d2c1a50aa9 0x54c09d48b58d0a 0xf216fc0d105be)) (q (w 0x83411b8233019e 0x17c41e783d306e6 0xb7c33184c500be 0x16e431740cf81a2) (w 0xf3e44b889f04e2 0xf3c4acc0cf0991 0x198c2ee85f10416 0x11341fa84e902a6))) (q (q (w 0x12340d7848b01fa 0x140c2b5833b0ace 0x276e10a813a879f 0x33e26480d1019e) (w 0x26bc40d89d71889 0x275e07e818106a2 0x1a8c531ce1d0069 0x18bc021806d04d6)) (q (w 0x30c135cc45025a 0x86c2dc820d0276 0x17742f884e9112e 0x226c42783f50cc6) (w 0x275c400879d113e 0x6ac4c488010f3a 0x15ac0c088350ef6 0x3f42818567089a)))) (q (q (q (w 0x122c067856a93af 0x1edc4ac40cf8ace 0x275c60180cf0356 0x122c2b583f5079e) (w 0x198a1e7c5030ace 0x15ac06781531b36 0x16cc07e8753089a 0x1d7c3ac87630bea)) (q (w 0x2d142b3848b091a 0xf3c3a98c031212 0xfd41fd848b091a 0x33e07e85030ace) (w 0xf1a1e7c05f0775 0xbb4538475f92f2 0x3a409649d781da 0x1dec438880100e6))) (q (q (w 0x6fc10c4aff8ea6 0x4741dd85a1162e 0x18cc26484c500be 0x54c33185eb0c6e) (w 0x15ac1fd8c03026e 0x366e28181350ace 0x6bc6cd80fd15fd 0x1244067856b0302)) (q (w 0x1daa57fc5030ace 0xb7c08e86631702 0x300c264805f01a2 0x2bfc07e87690ef6) (w 0xd7270ec5030ad6 0x4ec33183270c72 0x17c06882df023a 0x6ac2b38c030992))))) (q (q (q (q (w 0xf3231cc5030ad6 0x21c403985bd06f6 0x387431c8753112e 0x159c226849115fe) (w 0x2bfe06780fd0a06 0x20047148c891a79 0x2a4c038806b0d3e 0x21c43ce80e3025a)) (q (w 0x20d43bd884f1136 0x8342f84e1d81fa 0x34416f813b0cc6 0x6a470e8c030992) (w 0x33c57f8495035a 0x6042b383f507f6 0x6ba067c5030ad6 0x8342f884910c72))) (q (q (w 0x34416f813b0cc6 0x159c2b583f50992 0x12520d7cc030a06 0xfec0d781a91b36) (w 0x140c2b3856b07ea 0x33c07e88a1035f 0x22844ac8c028c73 0xfd431c848b0fa2)) (q (w 0x3f428185670ad6 0x40c5f740cf819e 0x1de43a8888310de 0x256606787fe8c73) (w 0x1de44418c430f35 0x60431c81a912b2 0x6bc06785030ad6 0x1e6c6c087fe835f)))) (q (q (q (w 0x255c41946398ef2 0x60431c81ab12af 0x132444182e50ea2 0x13a4447856b05be) (w 0x159c0d7848d0916 0x220a4acc0cf0a06 0x4ec6c080d10992 0x92c33e4aff8f36)) (q (w 0x20cc138862e8497 0x8343bc8aff0356 0x256433185dd0be2 0x22443ff84e914a6) (w 0x122c2468751111e 0x159c22680cf035e 0x33e28183f50ad6 0x31a44df82e512ad))) (q (q (w 0x220c081812701aa 0xfec24a888f099e 0x1d440c5850307ea 0x6be06785650ef2) (w 0x255e0958b3b0795 0x122c640886f00e6 0x33c2268565035e 0x1de43a8818b0a06)) (q (w 0x3e407f86a4835f 0x4ac4e7856587de 0x1cc4ab845308be 0x212c44584d310de) (w 0x2062229c7790316 0x312c02a8893163e 0x222c22984cf1106 0x1de40c5884b0f82)))))))) (q (q (q (q (q (q (q (w 0x256c125889280ab 0x1542f5888f04e2 0x6ac0a988330cc6 0x135c44381af0ada) (w 0x62c28187ff019e 0x140c27487790ea2 0x224c3838b4480ab 0x55c419818d105e)) (q (w 0x54e3e082e505fe 0xbc0abc0a30171 0x8bc11b80f30012 0x198c2f88c690412) (w 0x1a46a68c0302a6 0xfd41fd80550352 0x1562818779026a 0x29420a9c5af110d))) (q (q (w 0x22240be8883099e 0x156067805502a6 0x220a0d7c5bd112d 0x8de02a822f8c72) (w 0xc1418b867d1125 0xbb43ff424b868e 0x4045de424b8496 0x25ea229c9ff1032)) (q (w 0x2a9407d85fd197a 0x113444788190c52 0x15b45e6836114ca 0x1d441ca828f035a) (w 0x1cc03884cd0fc2 0x2ef409680f70086 0x177444384531126 0x38442587c10cc6)))) (q (q (q (w 0x8940a644538ffe 0x10c0388035056a 0x8ec0708bbd025a 0x1ffc22982e51496) (w 0x222c437824b1066 0x60c528884b0f82 0x300c09787790f36 0x140c02a8237099e)) (q (w 0x62c3a54055819e 0xb7c49b414d831a 0x18f2112c3511496 0x17c4106813b01a2) (w 0x8943318b81124a 0x8de00b89da844b 0xf41ff811b1605 0xb8404b838f039e))) (q (q (w 0x8dc1fa813b041a 0x2e4457d8218807b 0x1f7c4da812c812f 0x1fc402a8d890ed6) (w 0x6b40d58237044a 0x140c1fa83fb0302 0x14d406784cf1806 0xbf4331413b8d26)) (q (w 0x25c106c5eb039f 0x34409c84cd0776 0x1254042803d0022 0x299c04383f507f6) (w 0x15b406784cf1806 0x1a4c53285350a06 0x17ac5c88360807b 0x240ab40858502))))) (q (q (q (q (w 0x9fc079802f0656 0x319c11a85f1011a 0xfdc09b8085092a 0xfec01e813505fe) (w 0x33c2678c0307ea 0x14d428186930ada 0x5846a68094805f 0x3cc11b82ff18d2)) (q (w 0xbc1058017001a 0x14d4601850307ea 0x2002017c13b0d26 0x165201ec7ff01fa) (w 0x74c6bf83a70862 0x1c16486cf0df2 0x1b407b80f90d46 0x15cc09681270086))) (q (q (w 0x198a042c2b70b5e 0xb141a883531c16 0x21204ac5c503ca 0x1dec44b88991b12) (w 0x216441884f0ea6 0x21404bc0fd045d 0x4e64a588a0810b 0x3f404280950fc5)) (q (w 0x1a4c2818139045e 0xef40d68181005e 0x21c40708ca6810b 0x20043ce87530ef6) (w 0x4ee0d68181005e 0x55e3a8807310dd 0x25e01780970275 0x1f0c09dc0fd0e39)))) (q (q (q (w 0x89600b800d0026 0x1f8a042c085012d 0x29943f1409792ca 0xbc349822f8f86) (w 0x29943f04235810a 0x1f045328964846f 0x1a4c042823501fa 0x6ac07e822e810b)) (q (w 0xbe349802f010a 0x6ac01787c1046d 0x8da017c693010a 0x2ef43ff40858d26) (w 0x40c0d5879b0302 0x2163bc87c1010a 0x2a5a117c5391b69 0x338c09642358a72))) (q (q (w 0x100211bc1810356 0x30b41c7824b8a72 0xb7e017869318f6 0xf6c5a3808107f1) (w 0x14e466e8473075a 0x8de0ab82368803 0x99404a8a411111 0x17bc4478b9106ba)) (q (w 0x380433185dd1702 0x8dc2678401185a 0x1a4c532802f05be 0x27fc44987c114ce) (w 0x292a04ac8910ffe 0x25411bc35116e2 0x25634987c114ca 0x1de216fc1191a45)))))) (q (q (q (q (q (w 0x2143f08883012a 0x34c193813e810b 0x198a04ac119058e 0x132c2ac83731bca) (w 0x4fe26789030992 0x1724096823318a1 0x13242af86631702 0x4fc2ad81eb0a72)) (q (w 0x26245328181005e 0xd441a98693028a 0x251c1638d230592 0x51404a8a65124a) (w 0x292a09fc02f0d26 0x247a0f5c351126e 0x8e21a8c35d05c6 0x13141b981cd005a))) (q (q (w 0x114e1bd8a2e8803 0x8cc0f980650249 0x5144c48a650302 0x157c200445f8d26) (w 0xb0422f86630ab2 0x29941a88b9106a6 0x1a4c0a28095027a 0x4fc08d80f7005e)) (q (w 0xd461bd8ae2827f 0x29940438237027d 0x4fe0428693028a 0x6f40f980650251) (w 0x62c0934401837e 0x3dc200828f0e8a 0x4c3d9894f01d2 0xadc09f8017001a)))) (q (q (q (w 0xd5c171413f810a 0x1dfa171c353123e 0x194040877708a6 0x73466f81f30b56) (w 0x17d4208866c8803 0x7943c08e3908a7 0xc145c8840103a6 0x117e3c3876906ba)) (q (w 0x8e45c084010f0d 0xb60e68769005a 0x1912200c45f0f15 0x158461d84c70886) (w 0x198c28485590abe 0x25409e82e31702 0xbc38b8143010e 0x4fc3b4869314ca))) (q (q (w 0x2e4401682c10802 0x1d043c489ff06ba 0x299409e82e314ce 0x1da4492873d0d26) (w 0x50c0428087012a 0x8dc017813f0e2e 0x4fc3b4869314ca 0x29940c08ca6805b)) (q (w 0x1e740718a670ea6 0x1f0c3bd8693028a 0x256016808501fa 0x16e444f848b1c1d) (w 0x4fe3e186930b56 0x198c16185ef1721 0x2c6451c850903a6 0x30d41d384270862))))) (q (q (q (q (w 0x1b3c37c88990ae6 0x30c3518007128e 0x1f0c01782b70d26 0x2a45204401909e) (w 0x227c4a3826b1132 0x213c3e185dd1702 0x228c5de80f901ee 0x14245a78ada84d7)) (q (w 0x86c135866309d6 0x4f4171835d1722 0x1b403380f70802 0xbc09f812d177a) (w 0x29940c082b70782 0x1e740718a670ea6 0x228434987c3028a 0x25444b80fd10e2))) (q (q (w 0x1f0c400877b04f2 0x8dc016808501fa 0x1a4c01687c314ca 0x1f8a016c08501fa) (w 0x256016808501fa 0x1fc209ec3570cc5 0x29b43f3413f805a 0x2143b5878f0fbe)) (q (w 0x51628684eb005a 0x198c25685dd0d4d 0xdec11bc0b705ca 0x37fc3ea87df0fce) (w 0x1a4c6c4826b8ed6 0xb40a2813f010a 0x214349826a84f3 0x9ae0168145027e)))) (q (q (q (w 0x8bc61d80e91ab5 0x3540b08c69084a 0xbfc1fb81ab04d6 0xbc349814504f2) (w 0x36b20a2c095010a 0x15cc6bf4161864a 0x156c1ca83b10fd2 0x3dc07c86a30d9e)) (q (w 0x4b4093806700da 0x26243ed87e70e8e 0xadc0c081ad0356 0x21404a8145005a) (w 0x133c29c8b7e810b 0x214508890f045f 0x133c016802f0d26 0x1ec2042c095028a))) (q (q (w 0x28445c385e9027a 0x16ac125890f0a12 0x4fc016802f0d26 0xbe04a8145099e) (w 0xb401780850ed5 0xbe07e87c0805b 0x21658c80fd1859 0x33a04ac53917c5)) (q (w 0x3b440a413d8a6a 0x133c08e8916827f 0xb408e84ca828b 0x1a4c267813d1622) (w 0x9e66c4812684d7 0x4f4135824b0029 0x240a135c693099e 0x9ac0098403023a))))))) (q (q (q (q (q (q (w 0x1a4c267813d005a 0x3624093876a84d7 0x1f840d5818105c7 0xbf41ab81d103e6) (w 0x14c02e83db18f6 0x1a4c508847f01ee 0xecc26583b3099e 0x2fa43ba4357899e)) (q (w 0xd5c39e87390e46 0x64007802d04d6 0x8bc545890284d7 0x14842fd867086af) (w 0x184c1da859e8803 0x46c08c8370884b 0x4ac00f812688bf 0x7641d2863a892b))) (q (q (w 0x7160e285808ab3 0x2322050c4490141 0x14ec42644499502 0x4b40218ada8ab7) (w 0x29322afcb77024e 0x12bc25580430046 0x165a2b0c127025a 0x2ed40958045008e)) (q (w 0x18e608c80d28be3 0x331231dcad50695 0x125409582a5008a 0x2a1c31d82bb057e) (w 0x18f61b984c48c77 0x20d2383c9cd1035 0x179a38bc833021e 0x29da2f3c6dd0e5a)))) (q (q (q (w 0x14745bd484d88c2 0x247e0e681f29143 0x24964f88a7d0975 0x85a49bc0fd1109) (w 0x6fc2d2494b8ca2 0x356a4a7c7c30762 0x100a4acc5410a7e 0x1bec36b497b8a0a)) (q (w 0x2904694821d074e 0xc3c39c49b5975e 0x25ee285897a937f 0x127624e84d90969) (w 0x31e21d4c40d0751 0xc4465549cd8a76 0x28be2e2857493b7 0xf1a533c5c70ae9))) (q (q (w 0x23ea53bcb630732 0x3744054a7d81ee 0x7641d085989017 0x2a2e24d84aa9503) (w 0x5bc2ab4a9781ba 0x10e41dd416f8a9a 0x2bee080863a95ab 0x1ee43818a490f65)) (q (w 0x26843e04aff8f96 0x3400b842f0e22 0x1c72581c4650026 0x9a45818aff09e6) (w 0x2e2c53484d91a42 0x4c0068017068e 0x38bc57fc7690346 0x4c0068017137e))))) (q (q (q (q (w 0x63c3b449bf95fe 0x1f4c2928aff9716 0x26fc6a7820b1a6e 0x4c00680170e72) (w 0x1b4c3708272937f 0x2cee18d8b0a9607 0x126c516801f19ad 0x1f2c3dc8987175a)) (q (w 0x11c57f829d151a 0xdec2dd83cd1342 0x4c00680170e22 0x33f25a3c4650f82) (w 0x1c143b4807101ae 0x11c5a3854909e6 0x2a344d0829d079a 0x5c38885bb06f6))) (q (q (w 0x1f2c3dc8013001a 0x1f0457f89bf08ca 0x68c0d0827281af 0x115456e86e10c5a) (w 0x26d42f081d70da6 0x1da406b87cb0f72 0x24bc32f865b0cb2 0x19ac3258593009e)) (q (w 0x1f1c2d9859d0bea 0x3400b80130276 0x2eca4dfc7d30a4a 0x1be437f86d91b56) (w 0x28e4027842f074e 0x1f2c3dc8905109a 0x2bfe3e3876901ae 0x2d1e2ca8b5b0b25)))) (q (q (q (w 0x1bec5a385730f8d 0x35c3e587b90e0a 0x63c2aa8455155e 0x4ec2d98aff0ed2) (w 0x13b400680170026 0x63c2d98aff0aa2 0x5c006813b0ed2 0x3a43d94aff8026)) (q (w 0x292447481ee969f 0x1c0c2fc87691912 0x2d6e3e587b90bee 0x2d6c69d81010e71) (w 0x49c27680f70eea 0x2bfc2fb8b4f0ac2 0x1da44df818f155e 0x343e581bf0416))) (q (q (w 0x253a105c013002e 0x1f0410587c9145e 0x21a406b87bd0276 0x35e0098017001a) (w 0x82e0e389e71541 0x49c1a38d1f0e71 0x29324dfc18d17f6 0x67c1a649e788a2)) (q (w 0xc145fc4a2f84e2 0x1ce41828be495ff 0x1cdc4ff855b0e7a 0x35c3e28775005e) (w 0x2d6e00b800d0026 0x4c0068017137d 0x9c43a249bf837e 0xc140c081a90696)))))) (q (q (q (q (q (w 0xbb43c6855b17ea 0x3a407989bf05ca 0x1f045ad87210ed2 0xbc39b853b0eea) (w 0x1f140098017001a 0x1140944b5b81ae 0x13ac49e857e96e3 0xb94257865116ef)) (q (w 0x2fa43b44b7f842e 0x343ba8b5b0fa6 0x1ce25dec013002e 0x1f145de8bcd805a) (w 0x4c00b800d01ae 0x4ac06c8e16977b 0xb2c07b8127092a 0x2fa40c68739073e))) (q (q (w 0x8440df8715066e 0x1c843e587b9042a 0x1da43ba8b5b0fa6 0x4c00b800d177a) (w 0x6a45e88984842b 0x1ebc286848d0106 0x2184132878d0e8a 0x634685831718aa)) (q (w 0x1c8406b87c50422 0x2d6c3e9802f0e6e 0x345de87690eea 0xbe10a8013002e) (w 0xfe41ff818d1875 0x156a06bc02f07e6 0xb945fa4211860a 0x1d140d48211068e)))) (q (q (q (w 0x38c51d812b00e6 0x1c7439e812701aa 0x326472280f70e2a 0xfe41b983ff0a76) (w 0x84606b802f07e6 0x8562628c7107b5 0x1dd219bc8ef0ee9 0x1154276892305ce)) (q (w 0x133428985550aa2 0x2abc39e833701ee 0xd1c1b983670dda 0x35c1a5826904de) (w 0xfcc1fc821119a6 0xf6e38e802f07fe 0x35c07b88ef0e39 0x29e43ae478d8eea))) (q (q (w 0x15d23aecc890aaa 0x3a43ae49859b2a 0x35c1b386ed0e3a 0xfcc1fc821119a6) (w 0xc24289877507fe 0xdcc3c684cd0626 0x84639e83db005e 0xd2c1edc26f15f5)) (q (w 0x35c1b386ed0622 0x33d23aec2110e46 0x24bc338873b0be6 0x1e362ba802f06e6) (w 0x133407b83370e39 0x35c01783730a26 0x35c18b878c81af 0x1d7439c82110e46))))) (q (q (q (q (w 0xffc1fc83f31876 0xc8c39c40d7805e 0x36c07386a28423 0x340c2908c30866f) (w 0x1b7437082730986 0x1d7631482210da6 0x16942cf825b0c35 0x8440f285748f1b)) (q (w 0x334418d875c95f7 0x313438a873908ca 0xd9c37685750b8a 0x186c11d85f30b56) (w 0x19943c68afb0b52 0xc1439e861f06e6 0x15d601783f901ae 0x8461828c4d0421))) (q (q (w 0x8442e682c50289 0x1e3457d857519a6 0xffc1fc83730c3e 0xc14332802f07e6) (w 0x13541de8b46828b 0x144c59a863d0df6 0x1bb401789f51302 0x1cec2fa84b106ce)) (q (w 0x26d2108c545028a 0xacc25682170afa 0x844327864d05b2 0x2134074865f009e) (w 0x1c742b98adf154a 0x12c437685b30e22 0x51439d85f50e7a 0x1bec5a341458eea)))) (q (q (q (w 0x1f322bac7050423 0xfcc1fc83ff028a 0xc8c5e64145805e 0x35c553814519a6) (w 0xbc1f983ff07f2 0x186e0358cf0828b 0x8ae1af822b06c9 0x1cf21afc2231a0d)) (q (w 0x2a9c5e6829f1562 0xfcc1ff83f901ae 0x1d763ba8145005e 0x3dc3c6c18f11dd) (w 0x334c3ba8373099a 0xffc1f983f90eba 0xd7c1584981805e 0x196c25585fd135a))) (q (q (w 0x19bc47186711376 0x1bb407489810a26 0x29cc200877506ce 0xfcc1fc875d19a6) (w 0x30ec0a2802f07fe 0xbc1f983f907fe 0x14940b941458e3a 0x4ac032821482e7)) (q (w 0x31a210ac4cb01ee 0x1d1417f80f3034e 0x11ac2758a3b0d0e 0x1c742aa8551137a) (w 0x14ec669873d031e 0x35c553861f0a26 0xbc1f983ff07f2 0x4721afc1450e46))))))))) (q (q (q (q (q (q (q (q (w 0xfe406b8aa71a02 0xd7c26683f307fe 0x514391802f06e6 0x51409d8b18828b) (w 0xbc1f983f907fe 0x17e29a805e828b 0x289a1afc685019d 0x220a02ec92b00ba)) (q (w 0x197c6b2475d86f6 0x1b0c03b465f8ae6 0xe00280030392 0x1b0e59e800f0289) (w 0x24ae23f8c3d0032 0x2e23d3c7a70951 0x27da21fc0c1087e 0x6242ab4981876a))) (q (q (w 0x27de0c5812a936b 0x37e21c5c4070715 0x14d42644a3b88a2 0x2cf614881f495f7) (w 0xad25adc3b119f1 0x379a5dec21f043a 0x1a245704bcd855a 0x17b62f68dcc97a3)) (q (w 0x2c4658883ad001d 0x2f8e30f8865101d 0x139421d841b1ab5 0x121c23d8d5a8877) (w 0x98613080a297f3 0x27d214dc29b0cf5 0x1b6459a8bfb8cb2 0x165261ec6f90df6)))) (q (q (q (w 0x2b742ba4b0f961e 0x84436b4575955e 0xf7e24483de8423 0x284c6d98dcb1ab5) (w 0x12146ad4c43827a 0x4643ba4c5188f2 0x2546154c718236 0x6042868db30f22)) (q (w 0x2fe40c58748812b 0x4f40c080950ae2 0x2fe61ca8904812b 0x1784520821d175d) (w 0xec455288069857 0x18641ae4c79872a 0x6843a446198cf6 0x335e1ca89969903))) (q (q (w 0x256a66ecb630a9d 0x6840964ce38322 0x33e64ac84c899eb 0x9821e7c3cf16e5) (w 0x1ac34f42618896 0x16fc406444b80e2 0x64c22c4b738ffa 0x11cc23b88030e92)) (q (w 0x1cc0924459889a 0x1d243b680f7030a 0x131c3ff87911b12 0x1ff42ae850d08f6) (w 0xf421c84590876 0x616292854c824b 0x49440184eb089a 0x1fdc0ca855688b3))))) (q (q (q (q (w 0x116440886790d0e 0x49440184eb089a 0x26d2092c43b087a 0x141c3c884eb089a) (w 0x36cc401841b1ab6 0x1a2c5984125824a 0x11661bb84ae8877 0xd3a21cc43911d9)) (q (w 0x180c4d8434f8bea 0x75a23bcabd0bca 0x89c23b84010bfa 0x1db223bc57f0b06) (w 0x171c3ea48ed94fe 0x36240cc85609363 0x26d63c888090eda 0x316a5afcad716bd))) (q (q (w 0x19403987fd0916 0x133c5ad8dbe98b7 0x2d6e407803d10ca 0x157a67ec9591661) (w 0x200c27a89bd0a42 0x20241a6826517b6 0x262417288050b56 0x25bc3c881990ffe)) (q (w 0x36fc1d887d5165e 0x1ecc407803d10ca 0x182466a8cfc9a0f 0xf443285ab0d06) (w 0x341c3b64cfd901e 0x203c6df8cfd1022 0x347e22689689a0f 0x20443b681a312d1)))) (q (q (q (w 0x34a64078dbf19fa 0x1fd269bc1a313bd 0x169448881d312aa 0x16ac6948d370a8e) (w 0xf43b683b10faa 0x203c6df8cfd1022 0x2d6c63d8b429223 0x200c6a9848b099e)) (q (w 0x2f8c2d58d071222 0xf46df83b110ca 0x381c3fa4911901e 0x1ecc5258e0f0c8e) (w 0x2f6c4018691165e 0x1f5448887f70522 0xf41d888650b56 0x203c6df8cfd1022))) (q (q (w 0x123c6408d1e92ab 0x2f6c401876d12aa 0x16ac48887f70522 0xf41d887d510ca) (w 0x203c6df8cfd1022 0x354c267813c90cb 0x200a488c03d1006 0x10b45a649558a4a)) (q (w 0x2d6e2f98b46965f 0x9e25f1c4f51825 0x32060c08c138202 0x26d2630c52518c1) (w 0x164a67ec79109ea 0x131401e4d07872a 0x347c26789549a3f 0x31e4289803d12ab)))))) (q (q (q (q (q (w 0x2d2e5a58805007a 0x1f5263cc04f0d71 0x74c2d18d1f8b8a 0xec42f98d191a53) (w 0xc4401e8b4b10ae 0x215a69bc61f0fea 0x187c01e8b4b1636 0xafa58dcd370a26)) (q (w 0xc4458d80f71a52 0x215c1d885f30fea 0x2c6e01e861f1696 0x2d2c42b83b112a9) (w 0x2556289803d0c3e 0x2c6a68fcd1f15e9 0x187c5a58857075e 0x741378d0e875f))) (q (q (w 0x51418b8d0b1282 0xebc08c811b0eda 0x17f458d895515d6 0xf440487f91696) (w 0xf21d7c80510ca 0x244e3ea85c51226 0x1fd40fd81d3138d 0x1714132876d1226)) (q (w 0x9c43a487d50106 0x1a0454c8a9a9227 0xd3418283090626 0x1ffc09380e30696) (w 0x204440288651012 0x1fd24aac18d075e 0x117c1a589c7861e 0x12fc4018215071a)))) (q (q (q (w 0x6344aa853b12b2 0x20443d9876d1226 0xf41d880f7075e 0x1bc42ef8386842b) (w 0x2a4c3558baf0b06 0x17c466680770006 0x1fe42b9812b092a 0x201c40280f7077a)) (q (w 0x1db4432880f042a 0x1db40c6827104de 0x1b6c06f8a9a8007 0x49c2f882cf12ce) (w 0x6341a5834d16aa 0x201c2b9876d0006 0x20243fc80f7042a 0xe407880510ca))) (q (q (w 0x15cc2f98d1f100d 0x37e2f089670c56 0x50c0a4882519f9 0x20243fc86dd1536) (w 0xb3c3ff8313155e 0xc142ad880301be 0xebc408834d0696 0x37e01e8865100a)) (q (w 0x74c3118d5103ed 0x201c2b98597120a 0x13341ea83950762 0x2014432895919f2) (w 0xc01e83af1022 0x1d243ea808304ca 0x188c571421584e2 0x12645268575070a))))) (q (q (q (q (w 0x2a6c16a82d10cae 0x2b742f88cfd0286 0x12c440487f90ae6 0x1ffc40283bd007a) (w 0x9a4137880f10ca 0x19d457a42d581be 0x171447284cd18f6 0x14ec45a43878762)) (q (w 0x201c16a8803071b 0xfc42028483070e 0x2044001803d042a 0x1f54041861f075e) (w 0xb9406f82710e92 0x11542768a88842b 0x1fe428985550aa2 0x201a16acaaf1012))) (q (q (w 0xe541d885f3120a 0x200c16a84cd0d02 0x8541a383050ab6 0x219406f826f04d2) (w 0xc3ff803d100a 0xe3b683af1022 0xe001818d0ed9 0x6ac11a8a111ab5)) (q (w 0x133c349813d0a1a 0x304c3ff40df807a 0x1fd42678693012a 0x37c01e876d005a) (w 0x37e00187f7012b 0x15d210ac52514fd 0x149447642359522 0x15421c3c81105ab)))) (q (q (q (w 0xbf42f783af98ea 0x19e4470851312b2 0x215c40886871712 0x63c53c85750be6) (w 0x20243fc88070ae6 0x21941de84b10f66 0xc3fb861f100a 0x1db43ff80df1006)) (q (w 0x3fc71943d5807a 0x3545498127025a 0x1d242ee81a718d2 0x1e44275846b1916) (w 0x1fe469785510aaa 0x3844343861f077a 0x1ecc1ea80030fee 0x1db40c7880510ca))) (q (q (w 0x120e3ff80df1006 0x49c15f80451b55 0xfbc08083050256 0x144c2918d55155a) (w 0x1fe45578a790906 0x1ffc00187f71012 0x37c401876d031e 0x20c63142bf9022)) (q (w 0x2c343a487d50b8a 0x1fdc15f82150fea 0x1db406f88030006 0x36cc2b3400387aa) (w 0x200c6a9848b099e 0x37e001880d007a 0x1e4415fc9bd0ffd 0x264098817887ab))))))) (q (q (q (q (q (q (w 0x76c6bf80050133 0x1b341ea81430b2e 0x180438087050d76 0x2b74476831d1972) (w 0x64c2a184d7120a 0x219440487f90a8a 0x201c2b983ad072a 0x144c3a488050762)) (q (w 0x1fda1eac665007a 0x254241c663191e 0x15c458881810bd2 0x354c488848b1b66) (w 0x20343d983d51006 0xf425e83ad0006 0x171c4ae8cd487ab 0x201c1ca880510ca))) (q (q (w 0xc406803d0762 0x203440886830faa 0xf5440889590006 0x331c1a443d5807a) (w 0x32e42aa8a731416 0x20442928317063a 0x165c2f982491592 0x20243fc890515ba)) (q (w 0xc4068865077a 0xec44038573072a 0xf5406f8193100a 0xd263a4803d075a) (w 0x74c3fa8b9104c5 0x24142cb88ed0be6 0x86454288110a4a 0x198c09b85eb0502)))) (q (q (q (w 0x1efc588850709d2 0x21943d981431a62 0xec44038573072a 0x37c1d9809f100a) (w 0x1a4401e83ad07aa 0xc40683490fee 0x204429282be813f 0x219448285f31592)) (q (w 0xe54001880d100a 0x37c0c983b1100e 0x1d2401e83ad07aa 0x2ff204fc09f0f22) (w 0x7da131c7d50b8e 0xa4c04186431b22 0x17cc0e987d50b8e 0xe5443289050b2e))) (q (q (w 0xf41d888070ae6 0x203404f848f100a 0x1ec4588409f8006 0xd2618e8a0a857f) (w 0x17a404a85090905 0x20346a98c430302 0xf440184cf0006 0x2544d88b42812b)) (q (w 0xc406848b013e 0x25601e8803099e 0x20444f2853b01bd 0x203401e8803012a) (w 0x9e43b640958006 0x6243ff84cd01ee 0xf404a809f0f22 0x198c29382f681bf))))) (q (q (q (q (w 0x25bc4998d5b0a0e 0x97c06f82f78f66 0x20443418acd1592 0x203206fc003101a) (w 0x1e42131c00304c6 0x15444de84eb1b1a 0x1ecc3248cd504ae 0x20342f484810d06)) (q (w 0x26c404a87ff0006 0x17a413187f7032a 0x37c28989590902 0xc406803d1022) (w 0x14945bc40df812a 0x12b2131c0950ffe 0x36ac1ee8375184e 0x2521eac03f00fa))) (q (q (w 0x2afc4b344838a4a 0x331a179c2f303fe 0x1cbc179834d04ce 0x1b5436c8ac30dca) (w 0x99e597855515d6 0x1db40d18a910aaa 0x10141de88090ff2 0x21943ff82630906)) (q (w 0x37c04a8003100a 0x616078818484c7 0x219404a880509e6 0x120c5bc826685e7) (w 0x1fe43b681a312d2 0xc40283bd1012 0xbcc432809509ae 0x267c33742678ffe)))) (q (q (q (w 0x98c1338d5a85e7 0x26c4019426381be 0x99e0c780948067 0x1f5225ec29519b5) (w 0x30dc47687f51702 0x26f427587911a62 0x1ffc3b682670aa2 0x203413187f70f66)) (q (w 0x149406f80950006 0x2b2206fc09501be 0x120c40842638c1e 0xc40680df04c6) (w 0x37c131838684cf 0xe1e04a8003101a 0x12b406d80991b55 0x2041ee8375184e))) (q (q (w 0x1afc39287d50b8e 0x2a4463b8ac30daa 0x15442aa8cb9137a 0x63c3ff8775063a) (w 0x1db407b81190236 0x99c1c387f5099a 0x20243fc82631022 0x201443283bd007a)) (q (w 0x11d42138095013e 0x266001880d01be 0x6cc0f58b81186d 0x20401b83dc81b7) (w 0x19841bc40378eea 0x328c32186470bd6 0x2ae400586390266 0x2c1c983dd00ca)))))) (q (q (q (q (q (w 0x171c1ea80db006e 0x1b5405287250faa 0x2a4463b87911586 0x1fe425f87ff137a) (w 0x20141de87b31012 0xfec1f88545013e 0xc4068475084e 0x13ac65c8555088e)) (q (w 0x20440c788650aa2 0x144c06f803d0a82 0xcc3ba4037812a 0x27c01b89fb163a) (w 0x264001880d08ea 0xe3b680df007a 0x204400182d50fe9 0x37c04c80950a82))) (q (q (w 0x15045644003807a 0x181433740338c1e 0x19ac21883c6806f 0x306a04cc521089e) (w 0x2a345cf409f861e 0x10ac22d89710f4e 0xd3206dc5510aae 0x11c1d540df8346)) (q (w 0x1532099c3c7079a 0x31720d9c521089e 0xb22131c4e1018e 0x1a541fe42678232) (w 0x88c2c242d5852a 0xe1e2928be686f3 0xf5629a85391ab5 0xd2a0f5c1eb06b9)))) (q (q (q (w 0x6845f743dd843e 0x10ae08087f487fb 0x18ea223ca0106b5 0x6a42b44475843e) (w 0x12fe2278b6e8907 0x3e407f869f0e0a 0x150e1d48cc089c3 0x118c0444575872a)) (q (w 0x3312056c0b3015a 0x118e2b98ad90be2 0x8b616e822d04a5 0x273c07280211241) (w 0x1dec070879c84a7 0x1816710874885bb 0x178a311c58716d5 0x37222f1c69d0e4a))) (q (q (w 0x1a7a321c0f901fe 0x1a72330c0f901fe 0x13ea33ac3130612 0x1cca27dc50107ce) (w 0xedc68d4501828a 0x1aee01787ce876f 0x1afe3bc80fd0ef5 0x2002372c1910ea9)) (q (w 0x25c2378c7ff021e 0x2534449473386f6 0x73e2f781ce90cb 0x17be08088fb0f65) (w 0x6fc0de8bd90f5d 0xc142f78768916b 0x23022f7c32d0f6a 0x1ed601787cf0b82))))) (q (q (q (q (w 0x25ea2f7c5ef11c1 0x14ec2678567153e 0xbc3e786890916 0xd54549846291cb) (w 0x23943e28d210346 0x26fc17682e70036 0x1f1c2b987b3199e 0x3f45a787370b12)) (q (w 0x19943da87c90f82 0x4c0068017060a 0x1da43db87cb0f72 0x12bc27582368f6b) (w 0x1ecc3e389c906f6 0x1a0c3e08b4f0f7a 0x1ed4017c02f0f9e 0x4841a347b58ed2))) (q (q (w 0xaec6b482bc8f73 0xcdc24d82168f8f 0x1c436086c70d32 0x32d43fb47c980d6) (w 0x1f3e0c6812c8f97 0x343a472cd0b0ed9 0x178401388e504d2 0x196c2bf8ba3042e)) (q (w 0xdec404864b0c9a 0x79450b48ed8ffe 0x17cc31287d51342 0x23b4336885711ca) (w 0x1ff42df87ff0c3e 0x25618b8545012a 0x282460c8c10d75 0x1a1c58940a184ba)))) (q (q (q (w 0x185e346861684bb 0x35321afc53706bd 0x143c47848e58a1a 0x14a6343852891db) (w 0x179a478c5bd1705 0x17442f145e78ba2 0x1e9e1bd87a68bc7 0x31b2488c6911c1d)) (q (w 0x1cc4fb49138812 0xda61b488f292ab 0x8da2f8c5af0be1 0x2b2c4a0423781d2) (w 0x118e2d7846291e7 0x30405d82550145 0x2ee2458bd08147 0xd2a12ac6891c35))) (q (q (w 0x24e24a0c3050322 0x2f423dac5ef0f6a 0x16f457e4959964a 0x25fc23c848514f6) (w 0x1a242d5860904aa 0x1a345f5495d8bb6 0x25ee07e888692d3 0x4146d5497f912e)) (q (w 0x1ba4cfc12d0256 0x36ac1f1406f88b6 0x267c038806b0d4a 0x112c299809a87c7) (w 0x9040bd817700d6 0xc5c430812b1526 0x18ea04dc18d12b6 0x5ee188893f04de)))))))) (q (q (q (q (q (q (w 0x90641980fd1069 0xb4616882cf0575 0x15aa31dc6931a81 0x35824cfc53b0d0a) (w 0x3f444449b1890e 0x26c07b8afa937f 0x20ec43b878110b2 0x15a40978693091a)) (q (w 0x230c29a8c03142a 0x14344cf88c71732 0x26e0d480fd1132 0x22ca097c47b1361) (w 0x196465d889d130e 0x2164337867111c6 0x21dc18b8405117e 0x9bc236862e891b))) (q (q (w 0x1b6449181d70e1e 0x19c432c85fd1976 0x22fc42c8aeb0cde 0xc5c46180a50a8a) (w 0x22cc08383bd118e 0x1a4c41d88c5091a 0x144c29c8d61080a 0x26c09785690ae2)) (q (w 0x15145cc899f118e 0x22640d4850d0286 0x50c246409b81fa 0xdfc2f38628891b) (w 0x32ec1bd826904de 0x1c3e14e8451104a 0x1582412c0e9100d 0x1c3c5d9889d031a)))) (q (q (q (w 0x30fc1c688c7091a 0x151445f88591186 0xfc426788770286 0x1e044628825080a) (w 0x123607e88990136 0x14ec1728bdf118d 0x123434788e51266 0x123607e88990f02)) (q (w 0xe342898a7f118d 0x1a4c3df88210ada 0xfc4246883b005a 0x22643c081a90a1a) (w 0x112c36b448d81fa 0x201c07482e7025a 0x2f7c549826904de 0x22fc42c818d1a16))) (q (q (w 0x231c41d870f9186 0x23942b686850d26 0x4bc2468d610a72 0x133c43b81a90a1a) (w 0x3f444c809b0f02 0x20845f48806825f 0x231c387883b005a 0xfec29a88e5071a)) (q (w 0x133c43b8781025e 0x26e07e88990136 0x4be23d85390ad1 0x226204dc09b1111) (w 0x9c4685448d937e 0x230c41d87810e1f 0x1d6420e89330356 0x644417441d8136))))) (q (q (q (q (w 0x107417282ff1076 0x26c3ac853b118e 0x342c463441d891a 0x1e04461838d04e2) (w 0x159c0d584851076 0x14341f8841d0ad6 0x1076246809b0eb2 0x1e04463870f1185)) (q (w 0x6ac21c84791076 0x358429c8c6b0ace 0x1d64286813d083a 0x231a20ec48d0136) (w 0x230c138868519c6 0x1074349883b0d1e 0x32a220ec09b0eb2 0x21dc403882581d2))) (q (q (w 0x123426788890f02 0x22ce04d8759083a 0xb441081010255 0x1cc0c588b31076) (w 0x1234267878110ee 0x26e04d8759083a 0x166220ec2e51265 0xf223acc245049a)) (q (w 0x31121c5c3cb0716 0x10e42b748b38202 0xf6420f8b42933f 0x26c62c88c58883f) (w 0x290a4fbc08118bd 0xa6a50acde305d6 0x3dc477429b865a 0x2a263458ae0942f)))) (q (q (q (w 0x342450684e70975 0x33c2273c39d0a3a 0x12bc25584990936 0x576191815c941b) (w 0x2b8a108c37f0421 0xc8c5584a998b5e 0x85c2098a4c9573 0x24ea55fc37b095e)) (q (w 0xe74473493b83ca 0x112c51f83ca9597 0x128439787310db2 0x28fe0408b408e63) (w 0x1db256cc5150aa1 0xdfc4914ae18856 0xb404a87f69627 0x201440781731006))) (q (q (w 0x204400187fd101a 0x29862e18a60812b 0x337c3ba811b128d 0x170c0f2829104ce) (w 0x15fc6d9893c8eeb 0xb944018d530c96 0x2d343368a5b1322 0x203c18b800317be)) (q (w 0x1ffc53085f30c16 0x20143ba87f70c3e 0x20440be8801012a 0xc5434e40958faa) (w 0x25604a876c8eeb 0x1db41418d270fed 0x7940f982850e92 0x1f2a49ec94701ee)))))) (q (q (q (q (w 0x1943b68a61944e 0x1ff407b81e5127a 0x298249ec095128e 0x29863b680f700ca) (w 0xf4133811b01ad 0x2c6c64f87f69637 0x7345308a5d101a 0x2544a381e5127a)) (q (w 0xfae04a87b307d6 0x1f2c1a5806516d1 0x31343fb8305031a 0xfac2e2876d144e) (w 0x79404a894701ee 0x1bfc21483aa812b 0x48c6d583c9079a 0x1f2432884408247))) (q (q (w 0xf26096821700e2 0x1e4204ac0950fa9 0x36cc18286631b3a 0xcc2ad85eb05ee) (w 0x1a2458f82090d12 0x11644da42098f66 0x36cc28684271b12 0xfae00187fd09d6)) (q (w 0x20142ee89911531 0xc6a983eb0cc6 0xfae40785450c3e 0x20443b68bdf05ca) (w 0x82604a88070412 0x19c410f86591415 0x256c5ef866f063a 0xc5c3fc876d031a)))) (q (q (q (w 0x14ec1ea8811080a 0x25440382090a26 0x4ac07f8daa8413 0xfbc382844b025a) (w 0x113c2aa44599526 0x202422c876c8f97 0x12fc0378a790ff2 0x200c00187fd032a)) (q (w 0x1162104c03d0412 0x116653c806f097e 0x172463882c1188d 0x110c6068749099a) (w 0x156c1c685f30f6a 0x1164401853b139a 0x1ff43b6818d0faa 0x20343fc88090006))) (q (q (w 0x254104886d0de2 0x13e44c342c1901e 0x19344918a9b100a 0x2c2c3fe852b0a66) (w 0x9a4001892f11ee 0x634685882f04de 0x201c3fc88090eda 0x204442b8317101a)) (q (w 0x1ffc04a82090582 0x8f41218598812b 0x12ea104c7590696 0x12541b542c18206) (w 0x63c4738103093e 0x36b8a3e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1646644),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,15101075639),(23,1148527867081990169),(25,140203907539151),(26,2150098844208105591415719610859524),(27,110621398517234025747955790),(28,1148550409084182690),(29,108312969494662),(30,1753140),(42,9445746397715937304660),(44,64986515105338800915710087),(45,1035941177416278159),(46,140200686051463),(47,1013430327178879111),(48,8781695141207252517064),(52,77379554490089514397335697),(55,436895898267099168),(61,1328598175166021636),(66,119861130412236),(67,1278101),(74,12281454644),(75,1753256),(76,38387896246746154290192452),(77,126458937974886),(79,53330676514871),(80,122608365469839),(81,62871743399174749788635270),(86,44531429889935437517165440723790659588),(90,4685909891719199383577),(91,382843355748802585),(93,77077913376038260135502000),(103,1153045214564933848),(107,7932757550916841644097),(109,18611301561680809775733615312790634528),(111,436884902009765913),(117,454892702778236933),(120,468429892288651341),(122,110510113488912),(126,712789),(131,131956831363177),(135,6980034645),(138,463918595274448951),(139,88859885128368867582066694),(145,141574414040554356264270793750158394957830),(146,14832771124),(151,68010194893611054184792209),(153,807168341448901064183173947460),(154,999920078253432979),(156,1753208),(157,80273342496855),(158,1153045214363582679),(159,382838957366747165),(160,66498963579883003948712076),(162,80273342496881),(163,418865005472260125),(164,1010193228122421062063626649629),(165,418870503634346005),(166,105562780213273),(167,9372026980913873535142),(168,67624126308374),(169,66527500755028),(171,900799095948648457),(174,69825297047574),(175,126999431913497),(176,69827176570927),(183,53332488618047),(184,88255274563518880117104644),(185,572019281593180185),(189,2576145826151610122553045402460182),(190,1892439),(194,38387232150448702736736333),(210,436900846270685201),(215,963836847757901897),(217,572010485164662857),(218,32040223843353881234153476),(219,3763527634444456501268),(220,436899746557763616),(221,76775681952659249403863214),(226,3984965149814423920645),(228,1315079681447600132),(229,1315106069726666756),(231,1153042464644800685),(232,11544076420),(235,279807395833728110513388732462),(237,1324087980348203014),(238,14757800630218742456338),(244,127006345191559),(245,5192774760820720518068924908314774),(246,1035927981531652230),(247,279808000370424893023302664236),(248,32040297616812779986280454),(259,1806001728584532012),(260,3837386676580475330592),(261,3984965149811403816965),(262,1153054010523525293),(263,279805884492008677734298812444),(264,1416247061962520352205627033400171076249829420),(265,4685909891719534927897),(266,69825498374169),(267,454910297112125460),(268,102266259734690),(274,1753251),(277,9445602263833949544608),(278,105016045478050),(279,9445746393866841956512),(282,11601929388159614719231963237096852506630597132320),(283,633891794871571182980719616025),(288,14362869824),(291,30239925592079),(293,123709488226505),(296,1035927981732978822),(297,247727118711201797),(298,1148550411634614491),(302,140201625657527),(304,16040190086),(305,2150170652589545835751205056823317),(307,118209782268051),(309,628941550078075305860471005377),(310,88255274419400942188396548),(316,702608273261666326),(317,837766848812695697),(319,869296994543485073),(320,1085473625552068770),(324,14647012062339038109700),(326,9445818460806795600017),(331,3726625153942532038681),(332,105014165512252),(333,633902377990421584083495944336),(334,468426593351049284),(340,712728),(351,4888635186668402090742303354650786),(352,51682885550105),(360,33539064520726),(361,756683909819277361),(362,8892402629996791210129),(366,963856087936049173),(367,968380035039068307),(369,756690505009725462),(377,38387379737914290452594750),(378,9408852893622244491421),(379,77380144785892173837213748),(381,631417430304035347223014514836),(384,77380661335249289106178205),(385,864796144500572316),(398,8523595835),(409,9371648620262064889941),(410,9445881505702947012790),(411,14942245541958624911366),(412,14905541226988472623148),(420,314470321470433562816240173100),(423,4685981958661636407358),(424,3984965150914137202761),(426,31435797993665150559920133),(427,77379554458557169306640404),(428,1148524020133806240),(431,140202833830104),(435,80273342496835),(436,2028451431028214260841663204311046),(437,32040334685965505014628377),(439,200118431785009),(440,887298196832829572),(441,896305396087570564),(444,3984965149812410785837),(446,3914970567321262461352308795752528),(447,69826370871355),(449,1080969471806218304),(451,69825498677273),(452,11953940561512800755716),(453,802216581217963555740656402436),(454,9408920467961378693326),(455,13691846853),(456,13423386756),(457,13691822212),(459,572019281391763503),(463,122106193763037305243082784),(467,12027664488512367419398),(468,468425493705203782),(469,12027736550504854511622),(471,9445795918611953205280),(475,1044962121572868231),(476,1002753497152480338513062150150),(477,1035941177416278150),(480,7181353014),(484,17282012679045747250239384360669356052),(487,631418941461512557183219908808),(488,58830852104265),(490,1013432526134935604),(493,2292174748450641638148698389348377),(494,292768064733552672),(495,9445818460806594298001),(496,1182079702824601934320332160512943456423944196),(497,123615801330887424110493721),(500,122604070223934),(501,72846082513347937573543988),(503,15053020595190753755202),(505,923326993851793540),(507,129757473153181),(508,932334193106534532),(510,436889297707253777),(511,986377388634980484),(512,572019281593229374),(513,119860593524899),(517,3726625148993857298457),(520,554003234286264358),(524,8560262140434176327816),(526,1153054009516597309),(527,8560284664480096919750),(530,1148545463832207567),(533,100059047993367),(540,1148536666665394383),(541,1148550411634589889),(543,7637744768020833730696),(544,88255422209552704338296836),(547,58337681351883070110957725),(548,131948576833584),(549,14647043593583743614985),(553,4685981958661636341798),(556,32040113270984077713080345),(559,7932987261437885997188),(561,1349339381350536310497796526711815125044707332),(567,1144000075715485717),(570,17613609744134922034277388468646780950),(571,11601907081969565950015251543158740746973231956026),(577,68010268698602297355378833),(582,15436791910),(585,68010268698602296885616785),(586,17593863946245),(587,105011884179550),(590,51133398310982),(592,13503584177088541343790),(601,17614096554156082120614521895129235460),(603,38387158331941710465277956),(604,9408852909568586088656),(606,77380144655278989489971345),(607,53331616145440),(609,436900845800595473),(616,72846082666534654589804701),(624,17614238560733868883469583799116029956),(627,55313042188794999574552649),(631,69826371108911),(635,508960089374457885),(637,1567305453124878364),(640,131951194325124),(659,999920078253678749),(660,9408924951217222000802),(662,126451958226968),(673,17614380545032966327125919641528451100),(681,436899746759172128),(684,463918594066161671),(685,140202833797310),(687,262473817100029646079260827668),(688,262471096758649569834780794900),(690,262470492037476332790977060868),(698,33066696588087408433004554862711029788),(700,3726688205987186515988),(701,1035933475532513344),(708,126454776930409),(717,52231030382612),(718,4685981958661636603942),(723,8781695141207319584934),(726,9408924949018198687901),(743,2251609936497483573855380341899308),(748,544759509646401568347849367685),(749,126457259958377),(753,4132561619849797025836),(754,1639371844329504812),(755,4021840609816753848364),(758,77380144830927622167199917),(759,140200686117036),(760,36573806527539157284364295),(770,5312991084590397595670),(771,463926292795432998),(779,1148541613930717359),(780,633902377990588229915770339516),(781,2150158272886700121074966758309897),(782,1144045712428351662),(785,20937612818534210775861838628795260994),(787,5704802357),(794,8892398124198543278257),(796,968374535534575763),(797,8301904132362797842589),(798,67103352950414751847989380),(801,262463238002884740209696759812),(814,1153061707239252167),(815,31435871794158843229233184),(816,1787965337627713540),(826,1751958533525987372),(831,633902372972501819284898897945),(843,32040076413534073967386652),(844,1751936540138848260),(845,69822679662617),(846,1751958533056086060),(847,1787965337157812228),(848,2028451434957481429006789376000004),(849,1823994134176776196),(850,1842008532686258180),(851,486445941139333188),(854,3252489),(855,3318025),(856,3350793),(858,3318029),(859,140203236532431),(860,32038674285319895036256262),(861,1966243),(862,3318043),(863,1753112),(865,8855419053362740609158),(866,3252517),(868,3186983),(870,3252519),(872,3350823),(873,1769972931565568044),(874,14352044320389790793794),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,33853833920188962826453008),(882,1008885487811174433),(883,32038895677780574146494492),(885,3350845),(886,80273342496875),(887,633893310345901795001750585504),(889,3252549),(890,3318085),(891,25390246441303524251942918),(893,3252551),(894,3318087),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,14362787894),(900,3318097),(901,3318109),(903,572019279445303313),(904,80273342496868),(906,900800198816596040),(907,117660629925952),(910,80273342496852),(912,864771401797632064),(913,1143994578694602878),(916,2990429),(920,11510574386814963489184223534510413179575968407570),(921,3984965149814021595209),(923,963850593599782998),(924,819735405523927094),(925,1035908187637710950),(926,80273342496792),(927,1008886589873487968),(929,85771571437601),(930,657604719426961424),(934,54429382639636),(940,468430990793498671),(942,963825851366449221),(943,495234047990799229445313445952),(947,1153054010523484333),(954,117572721907934708323794988),(962,4169432579004164341805),(966,436895896656093206),(971,3837377668281373466660),(979,3837377681477190885412),(982,1144000075715584033),(984,1085495068646285488),(986,1148522920622260345),(988,2398355985746165424149),(989,2150098845719558045365482201071620),(991,132504910045341),(995,10847144912743133528070),(996,88557542911920581306949641),(997,436900846203641888),(998,119860593524856),(999,35735805788168),(1006,47833118335026),(1014,436895897461628957),(1021,69824827285557),(1029,14647097636781151133702),(1034,32989040254996),(1042,3136275291041106698257),(1047,69823350931488),(1055,508942496181723153),(1060,292763116058705949),(1062,4169459613798752854093),(1064,571992890360987677),(1066,1085478022457639057),(1067,1080990362929848372),(1069,47833118335029),(1070,414377898989232148),(1071,1085495069048692902),(1072,508942496181780497),(1074,139643815886903),(1076,80273342496888),(1078,1080990362527146036),(1085,3837377684775725842509),(1094,441403896880578610),(1102,262472305979671133941301526556),(1104,4685981958111478079561),(1109,2150158270771006118239079124811820),(1113,30240126771225),(1114,132504641609891),(1115,1567305453124837404),(1120,127558852305022),(1125,71939646596741221290393732),(1127,15089760920264280948740),(1129,995408780232728640),(1133,463922444504809545),(1134,8855473083358559150134),(1135,9445881515601101832366),(1136,1148524020670759074),(1137,69825297276990),(1138,1085491220153868433),(1139,53332152991769),(1140,382838957635182617),(1141,382838957366747161),(1142,9445656305929161031837),(1143,382835107532316694),(1144,4464566976134219612168),(1145,314470925970268385673990357028),(1146,382841706145816605),(1147,572024230469492798),(1148,3578961118363446878225),(1149,34088551882774),(1150,77077913321968672837968022),(1151,38387564205351728073662512),(1152,122105677222655503794348064),(1153,1013428127551529110),(1154,495453140528439366),(1155,2271904730338006202848682145497134),(1156,1040455223679312073),(1157,8302030241949530955840),(1158,141295700869184),(1159,119860593524904),(1160,596757224307805773751142129826),(1161,262471399174598938578800623644),(1162,459414445824065560),(1163,1040450275608436886),(1164,69826371108947),(1165,1080990367828877417),(1166,572024229194113079),(1167,6494033129601170997381),(1168,30240126828564),(1169,262470492037476332793191841836),(1170,77380660763244850986926102),(1171,9445818439365111021737),(1172,7933005284632488460420),(1173,8855450585157538005193),(1174,1080963974248079414),(1175,572019281996005438),(1176,1153054010523623612),(1177,1153054009516851357),(1178,131949516365848),(1179,15033172055),(1180,1148522920622260386),(1181,8560329687830308921480),(1183,571992890495336480),(1184,105007722922001),(1185,9445746397715736690893),(1186,46733808001044),(1187,127005875314838),(1188,67623522172948),(1189,454917993894846484),(1190,8523538487),(1191,1044962120633180246),(1192,869295344940531874),(1193,72846340961476933524832328),(1194,40133852315665),(1195,549710361042796223809450090504),(1196,631422266376505427030502285474),(1197,69823350833184),(1198,77077913344496016823361641),(1199,1144024264971591785),(1200,32989040255012),(1201,262473514794756239832910438404),(1202,1376343),(1203,468429893160902701),(1204,77077323035185856701276317),(1205,468430989786751023),(1206,34088551882790),(1207,103915527094429),(1208,3984965149814021595204),(1209,571992890495377446),(1210,436895898602479645),(1211,90713266470932),(1212,900825484295184448),(1213,819287),(1214,508960090381426720),(1215,1753188),(1216,1040455223477985487),(1217,508960090515308561),(1218,59848580236854343578206280),(1219,454914145604223049),(1220,85767611424789),(1221,77379738826909367880048808),(1222,414377898519330836),(1223,9445602263833211363488),(1224,109956867596340),(1225,83015275585556),(1226,900819986737045558),(1227,1148538315932745878),(1228,105011884277870),(1229,382836208453320729),(1230,140203706269759),(1231,633902377437149884406499500192),(1232,4169419070955336572998),(1233,105565935550637),(1234,4169459613798215843917),(1235,75318694191124),(1236,30238717452308),(1237,382843355278901268),(1238,382835108740366361),(1239,382836208453287961),(1240,38387195225429858958237718),(1241,436895896790540313),(1243,436895898602283028),(1244,864776896871931929),(1245,69825297104947),(1246,436900846605959197),(1247,15435874391),(1248,1000293939306801620495058288684),(1249,30239925518361),(1250,1040437078246555702),(1251,100059920719924),(1252,109962102513769),(1253,30240126844950),(1254,140203706294487),(1255,238708374114467845),(1256,62870636653085369849487502),(1257,53332153073729),(1258,238708374114582547),(1259,382843356084346909),(1260,35737819324454),(1261,572017630178107414),(1262,53332488675393),(1263,69825498677280),(1264,144128933447737351),(1265,67625669918740),(1266,140203907621071),(1267,2292174754193703449684779915591684),(1268,9445818464106941358256),(1269,32989308690452),(1270,572013783363952665),(1271,495453140528291910),(1272,4058752127208035762198),(1273,77380661164111952100982929),(1274,572024230469492830),(1275,8560194570494967881861),(1276,1013430327178879174),(1277,972895730301067411),(1278,968374535333118072),(1279,1148541614467588279),(1280,869298643609600157),(1281,7379562367347023413268),(1282,77379554359460933263442077),(1283,13356163207),(1284,1013429776952729720),(1285,314470321470415540720478142508),(1286,32039928803546089866297350),(1287,4686026999605779816518),(1288,9445746394416463552672),(1289,77380144799408473029337248),(1290,17614299346061143848927427927080075268),(1291,680090276534157337),(1292,127004733988935),(1293,12282282007),(1294,9445800424966467199136),(1295,1085473625350619296),(1296,127006345191599),(1297,463924093772177430),(1298,77378373722796522057474193),(1299,140200686051494),(1300,1000293939306801620495058313269),(1301,463918595878494230),(1302,508962288800735305),(1303,508942496047505425),(1304,109959283875945),(1305,572024230267854903),(1306,131404391702703),(1307,140754602614959),(1308,495453140528439334),(1309,2292174757518618429041629762961436),(1310,100616455241791),(1311,70125667467949770584432773),(1312,4686017992406793510960),(1313,1319612968828518444),(1314,1148518521837469846),(1315,544992186539229222),(1316,14905446628856040955950),(1317,106115557081250),(1318,32039670540121858879045636),(1319,900819989153259574),(1320,109959283810388),(1321,131949516365908),(1322,8194355953691415560143200380420102),(1323,77380144799411771899838671),(1324,900819985864597567),(1325,109959283810356),(1327,140203907670206),(1329,67128163885980343808785914185186852868),(1330,9445602261084029599904),(1331,8892380092751898787972),(1332,4169401060404647960601),(1333,4132561606655657517102),(1334,3726656680789190877209),(1335,4169432588350818648072),(1336,382843355748802580),(1337,69825498669118),(1338,123314603042287727034376258),(1339,3837386691974577856580),(1340,53332421550112),(1341,981897982156275784),(1342,83017289097269),(1343,69825297047577),(1344,4058752127207096115207),(1345,32946918338680239438708780),(1346,9408924967160811716770),(1347,34088551653395),(1348,77077913376038258994585776),(1349,50583239294995),(1350,53332421550148),(1351,572010485097168925),(1352,572010485097603104),(1353,46731391868947),(1354,9408843898520101027960),(1355,50583239565331),(1356,544994935452770372),(1357,32038784983802034472189980),(1358,69826371133495),(1359,1148536666665377993),(1360,454892702778163205),(1361,1080933736537448515),(1362,572019281996062790),(1363,981897982156210240),(1364,69822679752751),(1365,1144034165945630846),(1366,140202632290494),(1367,508960089911697440),(1368,34088551858201),(1369,69827176046639),(1370,69823436013043914066395305),(1371,69825296998447),(1372,69822679760921),(1373,7084252332579876970517),(1374,33853944744784538091667500),(1375,2211045120614873819911350741155844),(1376,6107619353),(1377,2271892346101135253292025345753104),(1378,1040453574210543817),(1379,9408924972660920164514),(1380,140203907727582),(1381,463924093772177433),(1382,140203907596478),(1383,1153061707239137463),(1384,1148550411030372535),(1385,468430990793400358),(1386,1035942826683719814),(1387,468430992672219143),(1388,436899747497435168),(1389,262473817100029646078455365636),(1390,3837386691975785865248),(1391,544996034964398118),(1392,12214239255),(1393,486445941273698372),(1394,9445881489759759950000),(1395,33853944758301934177763372),(1396,8523702366),(1397,69825297129531),(1398,141304357847104),(1399,141295700803648),(1400,32644834507263269224767510),(1401,3837377684776262672452),(1402,1071984270166909129),(1403,1148550411634532553),(1404,468430992873545735),(1405,1013430327178879126),(1406,119860593524836),(1407,105007723020313),(1408,999917878962077719),(1409,32038895664264827462058000),(1410,905303798645293176),(1411,35737349513248),(1412,58830852235332),(1413,69826370846779),(1414,69826572460049),(1415,57430728615626287719702626),(1416,8043748802220925706402),(1417,21103725760612433203570904073253535788),(1418,1148550411634417830),(1419,1085495069048758447),(1420,981902380337037398),(1423,9445881505702342918306),(1424,21103644601263457654040081686669410348),(1425,50583642480708),(1426,9408924972108614082722),(1427,9445602261079196704792),(1428,3837377671030823395333),(1429,70126220906306276918108296),(1430,53332488609824),(1431,572010484426465345),(1432,1153061708514517214),(1433,122408425186410819356295234),(1434,119688342092277903713206338),(1435,423386197419933721),(1436,122060220317767),(1437,69826370822199),(1438,8892375584755768672420),(1439,3984965149814424215629),(1441,8560262142083645120710),(1442,9445881515601102094542),(1443,807170154911494033511581073480),(1444,9683596973179999703731512337621482112832281657348),(1446,69826371133505),(1447,89615902122005),(1448,3837359659931050475552),(1449,4362461201),(1450,3837386693622905561120),(1451,549493036985049138),(1452,35737819299865),(1453,807209142769176605302465347656),(1454,463906499438460975),(1455,3837386691972967055367),(1456,144296838723706290810476723457673614475268),(1457,468430992672694351),(1458,7084310912915574169664),(1459,896273505820680260),(1462,292766964148019217),(1463,53331683303456),(1464,175654130839355399),(1465,1080973869852729396),(1466,508942496182009901),(1467,77378188899537875133767748),(1469,4685981958111276752969),(1470,104465886920727),(1471,633856735912049830101288198164),(1474,572010483352510493),(1475,131952670613609),(1476,140203706032318),(1477,508960090515644448),(1478,4169450606599229415441),(1479,508963389319012425),(1480,869299743725289634),(1481,106115557031964),(1482,572019281593180192),(1483,869287097865052176),(1485,1067450426050068584),(1486,572019281391935567),(1487,33853944744784538091667493),(1488,10810269458237556883522),(1489,3837377684775725768740),(1490,139649251811423),(1491,4169432575156343218193),(1492,1035925232349929606),(1493,77380144848956865694474416),(1494,454914145604149268),(1496,77380144799411771564171424),(1498,544992186538844167),(1499,67),(1500,53327991848980),(1501,53330005139476),(1502,29140346839060),(1503,436878302859436054),(1504,436884899660742676),(1505,436895897662758937),(1506,62128917299217),(1507,30238516125716),(1508,77380144799411771899830473),(1509,77077913344508114605703313),(1510,144295676136054666420131823484289392353308),(1511,35737819324438),(1513,11953981098307493601284),(1514,382841706011574301),(1515,382841706145816601),(1517,72846340934459736156848304),(1518,105007051849753),(1519,69823350931481),(1520,35737819324441),(1521,572010484694491161),(1522,34088551882777),(1524,69822679785497),(1526,53330676473904),(1528,292763116192899092),(1529,508960090515251217),(1530,77077323035168261293711508),(1531,77380661380305078736986272),(1532,896276805966422117),(1533,572019281996005467),(1535,77380661308244735987212496),(1536,77380144857966262831538351),(1537,123709756727450),(1538,571992890830938160),(1539,1148541614803345562),(1540,571992890495352854),(1541,571992890495377430),(1543,62871706577752443885592712),(1544,72845344589573134576918664),(1546,77380661380308926490812592),(1547,53332488675353),(1548,8486502191785355886792),(1550,72846340934460285912645768),(1551,8523143429417253658646),(1552,69823350874141),(1553,15089914069593136472110),(1554,712771),(1555,110016382124033657992216644),(1556,8744801644813093511366),(1557,4686017992406457950253),(1558,119860593524820),(1559,141303418437728),(1560,15053034108739421585474),(1561,2576128490155799620174094440783916),(1562,88859885128367218314625030),(1563,1085497267333898397),(1564,15089819494550180372486),(1565,119860593524760),(1566,6632662411320140293001569326694466),(1568,1013429776952729733),(1570,29139004497942),(1572,7121298999746992775313),(1573,69824827367449),(1574,127006345191593),(1575,106115154436265),(1576,1085491219885858868),(1577,4169450606598088564781),(1578,35738289086493),(1579,2271892346101135253289826121170960),(1581,4888635186668291324627542882787337),(1584,69825498578969),(1586,140752253198397),(1587,72544293924463971663061140),(1588,77380107883386930619195540),(1589,9445746396616225054880),(1591,4169459615997977010213),(1593,140203706032311),(1595,123314344747336099095494722),(1596,32039153918684608174850087),(1598,31435797993689342836023328),(1599,463918595274121235),(1600,725165307618320409),(1601,33539064520742),(1602,3394583752918373408805),(1603,495452590638293065),(1604,292763115857379348),(1605,1148547662117085341),(1606,1324087980348203017),(1608,4169432590551519699012),(1609,3136252770842604445716),(1610,131954818097257),(1611,508967238012370989),(1612,1148541614467629206),(1613,508963937866604583),(1614,77380661308244735383117984),(1616,4847775701157388791428572875685954),(1618,69825297080375),(1619,328780366661976081),(1620,328798508603834385),(1621,572017629976780822),(1622,69826370846771),(1623,574474000446768720772995268740),(1624,4464566973385440542788),(1625,67792777977971358333020945953740931138),(1627,47833118089224),(1628,53332622811168),(1630,30830043577577798159613956),(1631,1035927977974374454),(1632,262471399174598936929398964252),(1633,1013431976379097286),(1636,633893310235221330559493210136),(1637,2150158272886700134584118252052486),(1638,21763099804354644795244548),(1639,454899300049461268),(1640,4169459613798484222000),(1641,1008926177124515936),(1642,9445818464106941358281),(1643,1148538315932352583),(1644,121509860581400),(1646,257522661627212913174414745632),(1648,382836208453263385),(1650,85765463941141),(1651,2576121063724932449364843182899244),(1652,247607957346947703477347958790),(1653,4058752127208773836847),(1654,47833118089236),(1655,13503521126143398363185),(1656,262470492295739760873408970758),(1657,1035913683048079393),(1658,436862909092601864),(1659,540478690032164884),(1661,382835107062530056),(1663,130857454854183),(1664,140202632290487),(1665,508960090381033489),(1666,30238247649297),(1667,896276805966422114),(1669,69823350833177),(1670,2150170653798360943369593620054020),(1672,126455112474729),(1673,7342313103625336520777),(1674,55313890842610679671480414),(1675,2150175606465360032561454028734468),(1676,572008833883758630),(1678,35738289045529),(1680,436884902143983641),(1681,106115154411670),(1682,97311141642272),(1685,4169432591651031146543),(1686,1013431426018943123),(1687,53332622876701),(1689,69825297096763),(1690,8053596193),(1692,1639370194458222636),(1694,1783483730917580844),(1695,508942495712141344),(1697,631421661618267547455279857692),(1698,121503216304156),(1699,141303418191936),(1700,1643850149081956356),(1701,1148539957481570358),(1703,12752183459),(1707,1157525167309324342),(1708,1148544913673797807),(1710,14905446628856175190060),(1711,140200685887542),(1713,2292169807571370293487072987627524),(1715,4169459613796068098093),(1717,32038895677780574146437148),(1718,292749920375586836),(1719,21763099898931336951439364),(1720,30830043577577798159638532),(1721,105015239254048),(1722,77380661380294081472905373),(1723,77380144857960215047700649),(1724,92369446412309),(1725,9445881505702342918208),(1726,100061262823445),(1727,88859885128367218314625047),(1729,123151745458197),(1730,468430992873914404),(1731,131948912222229),(1732,10469679125),(1733,54981286076437),(1735,9445602264932790157474),(1737,1076465326986903709),(1739,77380144848953015792959657),(1740,15944596504596),(1743,454899300049502253),(1744,436891499951816733),(1745,79169199546392),(1746,77379554490089513927573649),(1747,648558482005630985),(1748,68008017912019902714290198),(1750,572024230469156911),(1751,3837386693624248025165),(1752,72846340961465389056073890),(1753,123709890871348),(1754,8892344075504718569632),(1755,4685981960860726591535),(1756,35735805804564),(1757,4685981960860726730799),(1758,328776518169952263),(1759,126451958226996),(1760,1044962120431878255),(1761,3136216737647807332357),(1762,31435871780652443064893447),(1763,6715317451105015078933),(1765,77380144799410672119685280),(1766,77380144848956864352297136),(1767,5192893615759762727196541350101168),(1768,8486204891529061244949),(1769,17614319690372888063741565640496234533),(1770,3579060210200169848857),(1771,702616523155873813),(1772,17614360195764928077432756408097587204),(1773,436884902144081945),(1774,18777455061154226417482990611476201518),(1775,508960088569397265),(1776,1010193228122389529720215117890),(1777,88255274473445787856699396),(1779,2150173129678587115110931150110740),(1780,123709890871416),(1781,5192841610489720765259077930688660),(1782,14905446628855839555601),(1783,572019281996005441),(1784,32038895686789422668619804),(1785,77378373745326066140283042),(1786,15089945617330784911409),(1787,5354813651073422274204568320524292),(1789,55313042229327946379411543),(1790,140754602811582),(1791,109962438058089),(1792,123709890871380),(1793,70125372302027993497272452),(1794,508963937866588197),(1796,131949449257033),(1798,1080987063992262752),(1800,1148544911526043810),(1801,6752255964253524303897),(1802,66527500509208),(1804,123709889871900),(1807,2150185501824502583400235148558340),(1809,17046528094),(1810,141298519375936),(1811,819740900598399009),(1812,292768064196550681),(1813,8855342471824217809008),(1816,486445941138726917),(1818,6845816856),(1819,8855337975369738035254),(1820,1080990362527146008),(1821,900825486711398464),(1822,1035937873579024436),(1823,1035937873579024408),(1824,869298094726373530),(1825,141303418388544),(1826,1148541614467653830),(1827,1148550411634614494),(1831,1080922741421121609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db4221c18f08b1 0x1fe440480030ffa 0xb43fb44598ffe 0x25622c8803012a) (w 0x1a3417a8a250535 0xbd622c88028537 0x296a22ccb391341 0xf224fc80f0006)) (q (w 0x271a25dc2f5139a 0x6641e44599812a 0x1ffc3c889891322 0xc17b85af0ffa) (w 0x203c3fb87f9100a 0x183c30886890eda 0xf440382f50a76 0x369c1e642f78976))) (q (q (w 0x1774322844d0922 0xbd4402899106a2 0x1ffc40383c98ffa 0x1bc64078e3d0eda) (w 0xa4c49f819f0e91 0x1db404a87f504ca 0x1bc249ec7f70faa 0x204449e82f50d1e)) (q (w 0x12b2378c00305ee 0xb9432683470242 0x26441f589db0cda 0x1bc43ff85f30006) (w 0x201c17b88110622 0x2543fb82f50fea 0x48c4f142f78eda 0xc444ed866d020a)))) (q (q (q (w 0xf3462d87488247 0x17cc323844d0922 0x1ec452d838f0246 0x1ff43ff8991127a) (w 0xc0be803d0d1e 0x25417a87f50ff2 0xbdc2e185870eda 0x48e40787f70faa)) (q (w 0x166432382651a39 0x1a2412a860918a2 0xbdc2e181231022 0xbd43fb876d0faa) (w 0x1cc0c589568247 0x14ec22684910e92 0x2fe420f42f785ea 0x35dc2e385f3100a))) (q (q (w 0x3f44008695099e 0x48c14882f50ffe 0x183c6d94125824a 0x4941e482f51022) (w 0x14ec72388070522 0x1f5440880fd1002 0xbd409186950ffe 0x14ec7238dbe824b)) (q (w 0x203c3ff80fd1002 0x32042b6438f85ea 0x1ff417b89690793 0x14ec1c781251792) (w 0x20443ff80fd1002 0x1fd417a81230d2a 0x13441e44125812a 0x1fd417a81230d2a))))) (q (q (q (q (w 0x18143c842f7812a 0x17a43df85f305aa 0x404558864f0ce6 0xbdc28983d50646) (w 0x1fd409182f50ffe 0xb5601e8125012a 0xbde17a85350079 0x1a54407899100a9)) (q (w 0xbdc1e682f50246 0x1244628874900e6 0xbd43fe82d5089a 0x241a091c49f0006) (w 0x12a41bb8cf103b2 0x92432a85330a56 0x2a1c558866f0cda 0x40419181510d36))) (q (q (w 0x1fd430f87f91012 0x48c2758125012a 0x48e3ff80030ffa 0x1db2092c1051b79) (w 0x64443041238246 0xfec5a242d5861e 0x60c13c87fe85ef 0x2bc213cc7910eda)) (q (w 0x20143ff85dd06f6 0x9e4286896f0cc6 0x1ff45b9830504be 0xc2ad86850976) (w 0x203c04a87f50f66 0xf4408812305ea 0x97c04a842a84bf 0x254570425f8eda)))) (q (q (q (w 0x18b41108b0284f3 0x36246cc42218c52 0x1ffc0a182790eda 0xfdc5cd863a871f) (w 0x276c65587f7060a 0x1fd412f880d05ea 0x203c0018b73012a 0x26442bf43c98246)) (q (w 0x74c15e8653100a 0x1fdc1fb85dd0b52 0x36a41e488570be6 0x2dcc04a87f50eda) (w 0xc3fe87ff05ea 0x97c091838f0f22 0x6340bd438f901e 0x20243b6838f02f7))) (q (q (w 0x1fd412f880d0ff2 0x9e613c8123012a 0x2543fa832304bd 0xf2c30d83c6871f) (w 0x14ac0d6856d089a 0x26ec2fd87490a26 0x4045588cab12aa 0x36cc1ca88090d26)) (q (w 0x2a1c17a8279076a 0x127c01e87ff071e 0x1ff4091880d04be 0xe04a87f50006) (w 0xc3fb810102f5 0x1fd4091880d04be 0xe40487f9012a 0x1db201eca4d0959)))))) (q (q (q (q (q (w 0xc8c33640038006 0x2543fa85930c96 0x215c4038279072a 0x48c001886d04be) (w 0x111402d4003901e 0xbbc2168c3280b7 0x101c40a88e30cd6 0x25d4257864d0932)) (q (w 0x25627a854d01da 0x32e42aa821f0b9d 0x2d3455b8a73063a 0xc5c0ca834b105e) (w 0x19545ee8dfc8247 0x14343ce80e30956 0x206c4418c9d09d6 0x3a4682417b805a))) (q (q (w 0x140c03487530006 0x1dec0bd8b190a6e 0x1a6441802d1036 0x62c1b0828f0ea5) (w 0xac409387e305ca 0xc14f80e90202 0x14240e788e10ef6 0x206c3e1888300d2)) (q (w 0xf82034c895005a 0xb7440a417b8632 0x9e6217859284bf 0xbd624585c112b1) (w 0xa02ac53700a9 0xb943e18a0104be 0x14dc29e8b1884bf 0xf2607d8b60871f)))) (q (q (q (w 0x196c152831b05b5 0xf563478942854b 0xfae4718b9d1865 0x35c2215c5411529) (w 0x283c4fa442d863e 0x127e07e889e888b 0x7b217bc53f05ed 0x6ec320425984b2)) (q (w 0x2fa446b41bb8c92 0x7544b5824e8977 0x166619082470c02 0x93a2d4c2530511) (w 0x3f4447424f9552 0x18161ab838c8b9f 0x2bb43028bb91159 0x173c44f81010676))) (q (q (w 0x183e074888e8c0b 0x181643e84bb0c0a 0x391230dc60f1775 0x57c44f863b8762) (w 0x181443e861b115a 0xb441228d6a82bf 0x12ea302c2bd0576 0x9146ec415f82be)) (q (w 0x91614f88fb057a 0x12ee07b832311f5 0x227a30dc53f0991 0x57c3c346738b9e) (w 0x101c0828d0c82bf 0x4b424d84990046 0x2f0c4de81270aae 0x66c27a80e3136e))))) (q (q (q (q (w 0x1bc6596855e8d37 0x19c20afc15f0005 0x29cc2a884f30692 0xc1419688d70a4a) (w 0x348c16388c30436 0xd264318119128e 0x18c16180a10999 0x18e28081e30766)) (q (w 0x15cc2798add0e09 0x49c45c85510cc2 0x230c2d5852514e6 0xd4c4a389f711ae) (w 0x1aec1828b91065a 0x740c088631192 0x38ac0748063058e 0x285c0d381810692))) (q (q (w 0x8466640638302 0x3114549812d01fe 0x6c427a80a5131a 0x223c07480630f52) (w 0x1fbc3c3818110c6 0x21f40af88270006 0xd62031c673115a 0x125c1ad40a18d76)) (q (w 0x348c10d82831416 0x3dc3f789471186 0x49c18e8cb914f2 0xbfc05088d70a4a) (w 0x57c413818f10c6 0x14944de40a18c1e 0x1fba1a4caef014b 0x2843d4834914ca)))) (q (q (q (w 0x57c41386bb0676 0x18c456888f031e 0x1402031c0030f0e 0x209a050c11b0232) (w 0x57c0318349805a 0x57e29d8b1e80c7 0x15c21a9c28b0bd9 0x26321adc56f09ca)) (q (w 0x3f444943b381d2 0x1e6a272c8a3092f 0xf62339c79d01fa 0x46c08c845f06e6) (w 0x641b883d888bf 0x117c57d8b11002a 0x2c4222fc4cf0496 0x133c08c89fb15f6))) (q (q (w 0x17c48180148e93 0x299a02fc4cf0236 0x17c245845f0e92 0x117e2e0894e80bf) (w 0xeba3a4c9271315 0x149434885eb05fa 0x2e441968881031e 0x7ac53242fd8f7a)) (q (w 0x49c07b87df0522 0xbf40c786910f7a 0x7ac074886e83d7 0x18c43987770006) (w 0xc9449141eb805a 0x249c5928ba885fb 0x1745138d4f06ba 0x1afc60b87e280bb))))))) (q (q (q (q (q (q (w 0x224c1c38778875f 0xe1c37888bc8edb 0x1db43b580e9031e 0x1f941d784b10782) (w 0xc275802d056e 0x1a445c885eb0cc6 0xf4c2d243af80c6 0x24440dd893b03ca)) (q (w 0xa042f583af0b8e 0x18c34881eb1722 0x22d4525832b064e 0x6ee0f580630656) (w 0x1d22193c9371129 0xebe03186910376 0x5541d886350cc5 0x3440f481b1023e))) (q (q (w 0xa5414082c71c82 0x17043488a1f06ba 0x47e48c84aa81a3 0x6ec01680d1075d) (w 0x387a068c06303d6 0x66c07085f106aa 0x1f6c3f4878f0ae6 0x34443f387e50fd6)) (q (w 0x292c11d82ff05ca 0x168c1d887e28377 0x170430681e702fa 0xb43b58a4b0376) (w 0xc03180d103d6 0x77c42a81b08377 0xbfc52581bb14ca 0x1a440f5802d01a2)))) (q (q (q (w 0x7ac03188b500c6 0x6ee20786f681a3 0x23a20f3c0e50965 0x265425641e985ce) (w 0x265435381eb9afa 0x121c2b84281903e 0xebe2868662858f 0xf4e30583b50b45)) (q (w 0x212259c10112a9 0x3c00a801901ae 0x8f41a240d78a12 0x50628781408c17) (w 0x18d63ef837b0fc1 0x13ac4858abb0955 0x11fc2398aa68d4f 0x1b0e00a86c28def))) (q (q (w 0x1d262858d2d0a0a 0xb1a361c0190d85 0x121c24142c78352 0x184c2a086788907) (w 0x66c27a86f08edb 0x141c28786c28f23 0x1fe617381f08feb 0x18ba3fec6030ce1)) (q (w 0x2edc22147ff880e 0x20160c089a89003 0x15ac63585370d85 0x197460c42c7858e) (w 0x10240f74537898a 0x1f620f7c62b0c5e 0x14d4487465d831a 0x133c2b8856b08fe))))) (q (q (q (q (w 0xb43ec4807845e 0x20260c7818d0fca 0x1d22406c53f121d 0x14ec5a244398872) (w 0x2e4c331480f953e 0x3342408c4eb09ea 0x35e44d4485584ca 0x6240a1876b10af)) (q (w 0x2f943b5486d8fc2 0x243c6fe88b5860a 0xc343850f0a0e 0x22d645a8aac920f) (w 0x9942358b9706c1 0x17cc488c62b0c52 0x243c0e785ef1712 0x16e445a85410a7e))) (q (q (w 0x17743f88003012e 0x1f9c17f86870cc6 0x203454248b5920e 0x1fbc01985eb0bd2) (w 0x1ebc4838663116a 0x22d604b82ff0d0e 0x303a21bc399086d 0x2e214ac1a7052a)) (q (w 0x22d43c7426184c2 0x2752436c7f310da 0xfbc38286a50cc2 0x203404b48b58a46) (w 0x1ebc01c86630bd2 0x2e1c488480d8d0e 0x20443c785dd05fe 0x1a1c3f887e109ea)))) (q (q (q (w 0x2e242f9880d0fde 0x13ac196825d1a02 0x20242a8480d8fae 0x1f5c68085130ed6) (w 0x20263f9886d101a 0x187c3f987af0535 0xa6e40487e50356 0x4044aa89f30e8d)) (q (w 0x280426787df0ed6 0x1d2407e86170fc6 0x1ebc2b7856d0fc2 0x6ac30f87f30d1a) (w 0xa6c3eb88090fca 0x185e29d80968adf 0x20243f287f30ade 0x1f9430b87f28adf))) (q (q (w 0x9fc50246179012 0xbdc33c81370c2a 0x121c23d890f09d2 0x1dac08089550e8e) (w 0x1ebc2ae84cf0fbe 0x3f43f186170d1a 0x9fe3f988090fca 0x1f8c13f84390ad5)) (q (w 0x15bc30b87e101fa 0x6ac30f87f30d1a 0xa6c3eb88090fca 0x20242ad87e484ff) (w 0x2f1a14dc0970fe6 0x1f5c3f0876b1af2 0x1e3c3f9829b065a 0x2b443eb427f84fe)))))) (q (q (q (q (q (w 0x1f8c29d87df0966 0x1fbc3f987e101fa 0xa6e40487e504fe 0x1f8407e89ff0fc5) (w 0x10e63f988090fca 0x2ac432a89870fcd 0x10e43eb8363060a 0x1d1c0d68bcb09d6)) (q (w 0xa2c3ef868d0536 0x1f8c29d87af150a 0x1fbc3f987e101fa 0x1dac40487e504fe) (w 0x3f45fb87e2835b 0x215c3eb429b8fc2 0x6ac0c0876b005a 0x9fc3f781ad0536))) (q (q (w 0x20243f287f30d1a 0x25343f141ad8fc2 0x9fe01687d7035a 0x122c26786ef0ae1) (w 0x1f8214dc27f0d2a 0x1dac08082e385c6 0x6040d5802d0fae 0x604171429b8536)) (q (w 0x284c0d5890301ee 0x9fc26786950536 0x13d40dc856084ff 0x1fac3c78d791786) (w 0x64c62b41b98ed6 0xa6e2a8854d0952 0x1a942ee81c50fcd 0x162c2d387e8838b)))) (q (q (q (w 0xb8e0e985f30b56 0x282a1b1c5c10b4d 0x13cc63b8811038a 0xd8c3f485ff0536) (w 0x74c025810b05c6 0x34642f9864b02a2 0x2a743378a7311c6 0x389406887d70646)) (q (w 0x14943f0831d012e 0x199419d87eb0fb6 0x9fc3f2861f077a 0x2e1c0a8c1ad0fe2) (w 0x15e44d641c58fe2 0x9fe07486530ca2 0xa6e2f08c6f0b01 0x1532171c4a50fc1))) (q (q (w 0x15fc31087e10946 0x1f9400182b105c6 0x19bc16b8657005a 0x1f5c0d6865b1a66) (w 0x153427681d71866 0x19ac2fe85fb0c42 0x16e43f587db0cde 0x1fc42f085df035a)) (q (w 0x1964333847685af 0xabc2be837d0cb6 0x193c2ef87eb0fb6 0x19344ba878f05fe) (w 0x16e42aa818105ae 0x18b2171c7f1035a 0x1b9c1bec5fd156e 0x178419d87eb05c6))))) (q (q (q (q (w 0xb5c32689750cb6 0xb8e3f881ad0b72 0x115431084ef03ad 0xb5c32c865b05c6) (w 0xfaa16bc1ad0fb6 0x24842be84ad0932 0xb41fb87d71b12 0x1fac3ed82d70fca)) (q (w 0x17842ef85dd035a 0x15c56a42d78fc2 0x16c04689d10172 0x16e3308c4480af) (w 0x151c36c872f006d 0x149409140b9889e 0x29d423588ce8247 0x2ee2e080ba85c7))) (q (q (w 0x284c48785091b95 0x10e624283d487d7 0x11de29d8033121e 0x128e3088c010cf5) (w 0xf3a252c51b0f95 0xac21e7c3fb0a7e 0xd3411f8c891156 0x2acc316455d868e)) (q (w 0x23fc1a5456b8bfa 0x836348820c8adf 0x32222bcc2271481 0x49a2c5c19901c2) (w 0x251455045c19372 0x19544d64385870a 0x18560118021095a 0x20d230bc9a91035)))) (q (q (q (w 0x185a377c1a716b2 0x19cc35f818301c6 0x220c016850d0c2f 0xb45f487068e93) (w 0x23cc43d8dd29013 0x19bc32588e30b72 0x203633885fd0bf6 0x1392404c8090ef5)) (q (w 0x1a4c2a2880900d2 0x37ac33940698006 0x85c06a80ed06ca 0xdec2bf86510fc6) (w 0x21c4441897f0b7a 0x198c2ee80690006 0x19ca034c7490d26 0x1a417282ff027e))) (q (q (w 0xb438388830006 0x1a40d5861680d3 0xad2034c883005a 0x36621b2c0ef1b86) (w 0x133c407461781c6 0x24aa404c6850e93 0x133c595447388e6 0x24347088662901f)) (q (w 0x204619d86650fa2 0x1a5634a82911b2d 0x2c4242bc0631081 0x2222436c5030a12) (w 0x22ae441887b82fa 0x4aa467c4cf1301 0x14fc33c415782ae 0x284406786c291ff)))))))) (q (q (q (q (q (q (q (w 0x1d7a067c4cf045e 0x49c0c08569089a 0xe541de883301d2 0x1d7e26480f7098a) (w 0x6042b484910299 0x1d7c2df8841024e 0x3a442184c901ee 0xa4c3d844c99066)) (q (w 0x309a0a6c5c3029a 0x20c44bc8a030b7a 0x194330880f0e4e 0x20b4093812d070a) (w 0x14e429a8aa7080a 0x20e441980e91086 0x53424285c30c3e 0x53629c8535154e))) (q (q (w 0xc141918c4d1025 0x5360a687f6890b 0x32ba3afc3831085 0x106451f89fb00fa) (w 0xec42e284cf0dee 0x14e429a8aa70f6e 0x14ec24288448833 0x20e44bc8ddc890b)) (q (w 0x204a20cc82d0832 0x17f42fd841914fe 0x19bc338864b0cb2 0x21043af831d090a) (w 0x21142898833029a 0x13f20a6c7d90a76 0x33ec30b844b0e32 0x266220cc82d01ee)))) (q (q (q (w 0x106422c82cb0c42 0x193424d8499145a 0x9fc50184af0afe 0x20e442185bf01d2) (w 0x7943fb83bd12f2 0x20cc0a685450fb2 0xec466144199082 0x10660a684191062)) (q (w 0x1064422863b1061 0x35ec13d891e88b3 0x27e46038563026e 0x22c48580a31882) (w 0x1edc0c081830f2a 0x9ee08c8b650236 0x49c242c0e90005 0x25543a5827b0ac7))) (q (q (w 0x1adc07b814d1066 0x28422c87d9138a 0x9ee20c8845056e 0x293435384c90005) (w 0x268403580f108a2 0x20cc41e883911e2 0x7442185bf029a 0xe54050884108b2)) (q (w 0x9ee13d84c1076a 0x9ee13d89470fb1 0x2ca44d08a2d13cd 0x20c441e88391406) (w 0x20c442185bf024a 0xe541d88841090a 0x267a20cc8331026 0x59415d44598a76))))) (q (q (q (q (w 0x1a2c572416382c6 0xebc3ce44858522 0x19021d7c2e505da 0x25b2116c67b045a) (w 0xa5a126c249049a 0x4041fe4297949a 0x201416e86ef0ea6 0xb7640d829f0ef6)) (q (w 0x2f7416e825f06c1 0xc3bd881b053e 0x1a2c4388069112a 0x6ea12fc89f0522) (w 0x16044908d8501b2 0xa7c2b985af135a 0x2c40cb80888377 0xf945b184330166))) (q (q (w 0x1acc37f8275168e 0x1a8c34f86a50dc6 0x1f43a987370186 0x7dc03280810106) (w 0x6ec0e081c3038e 0x97c1de85c70006 0x24140e981d503b2 0x213c2d7857315be)) (q (w 0x20d4148877b1036 0x182444c86110be6 0x19ea044c897113e 0x224001829f17ba) (w 0x206c44f88350d16 0x292a044c7e30ef6 0x1f8c2428c4f0f86 0x4e444f88350112)))) (q (q (q (w 0x84c4d884b68113 0x2c628e8109166e 0x33d43a240b381ca 0x2b041b541978e7a) (w 0xe8c4f784b483ab 0x1a92109c51b0bee 0x119c0d2425f808e 0x9d6330812a834b)) (q (w 0x138216ec5250639 0x1fca1b5cda1151e 0x11cc2b343a38246 0x6a41698d0a87cb) (w 0xabc113862a87fb 0x27aa219c2eb04de 0x1f6c091448585ce 0xb945ef44b58fd6))) (q (q (w 0x13060c0812c896f 0xe5a264c6610dad 0x8744b04397862a 0x146e02d870489c3) (w 0x1042320c6f90265 0x15ae2fa856b1936 0x1a9e1bb845b078d 0x2d1a1eec3dd068d)) (q (w 0x19b4369864b0df2 0x8f420846b39616 0x1a3c5e446ef9566 0x1d2e08c84cc8def) (w 0x72c24c83771741 0xecc25584af0056 0x12c47d437781d2 0xc1456643b392da)))))) (q (q (q (q (q (w 0x1d7e4058a0c8957 0x158625784070ac1 0x17a449984a312dd 0x1fde48787c38902) (w 0x1be439784a1168d 0x115c5a98a790db2 0x34442b9855701e2 0x48c3f98af70fd2)) (q (w 0x1f9c3f087db0fd6 0x1fc430f83bd0962 0x2d8c53c8ac28943 0x1fac688855701e2) (w 0x1fa42b987e10fb6 0x2bdc3f9472f8fce 0x65425081230e5e 0x187c1de87db0fd6))) (q (q (w 0x12863f881510fb2 0x1dc19c88f91845 0x333c1c2855d0086 0x2a4407488ef025a) (w 0x1a0c3fb472f8346 0x23f23fbc7af0066 0x86419a812701ee 0x13a409b80e90c22)) (q (w 0x141c29f800311fe 0x48c3f986830fee 0x1f6c3d787eb0346 0x5443ec876b0fc2) (w 0x243c25b89328fef 0x14d429d85390fe6 0x1dac28686f70d1e 0x1fdc3f281510fb2)))) (q (q (q (w 0x2b142e5841e896f 0x1ebc28585051622 0x12e429d84cf096e 0x11ca20fc53b099e) (w 0x12dc267841f06be 0x2b142e58b42883f 0x155225cc3ad07e2 0x10c27682e3116a)) (q (w 0x23bc1aa812d0de2 0x1f6c3f580e904fe 0x1f8455783bd0fce 0x10d436c45058346) (w 0xb8c35585550c52 0x10c71884ed00ee 0x2abc093812d0de2 0x2e1c282800285c7))) (q (q (w 0x1f6420f87e50fe2 0x12dc3f78665035a 0x1f6c1d1841f8ed6 0x17d411a43a38fd6) (w 0x115432d82fc846b 0x1fac2aa866b0ce2 0xa6c5578a910fb6 0x1fcc29287e10fce)) (q (w 0xe8c3ec81c5083e 0x2e9214dc4b70fde 0x129c17142fd883e 0x15442aa86210afe) (w 0x1fac14d82fd1306 0x1fbc1de87e70fb6 0x1dac3f081c5096e 0xa0e2c3a30fb2))))) (q (q (q (q (w 0x1f9c3b581c504fe 0x7163b5818f0fc2 0x6ac2868693100d 0x1fc214dc1c50fca) (w 0x67c2b742e3970e 0x15a43a382d3089a 0xb4e1fe85130926 0x2a6c2fd86591799)) (q (w 0x19c433788f311c6 0x197418b882f07ba 0x14341698aeb072e 0x133c14d87d905c6) (w 0x107c3f981c50fca 0x1fac3b584b70fde 0x50c3f087e70fb6 0x2a6c1568216838b))) (q (q (w 0x20bc1ee88f311c6 0x1f6c3f5865d062e 0x1f841cb8aeb0676 0x1f7c0a187e70b76) (w 0x9c10b429b838a 0x1614328827f0392 0x136414d41c98afe 0x1f9c0e286351646)) (q (w 0x9a468542d38fc2 0x290c0e442fd83ae 0xbf62dd82fd1b76 0x1f242cf839511e1) (w 0x1b6432041c98392 0x7242ef86210747 0xc2c47b85f30fd2 0x1fac17e865b06fe)))) (q (q (q (w 0x16ec3f084b10fb6 0x119451d41c98fce 0x9bc399862f05fb 0xa6a185c5bb0bc2) (w 0xb4c18581c9053a 0x187c2e686350286 0x1f9c0e287df0b76 0x1dac3f587db0fc2)) (q (w 0xc074876a8393 0x18d42bf8651042e 0x1f9c3ef85bb0fc2 0x202c55f429b838a) (w 0x8416b8521166a 0x1f843ed87eb0aee 0x1c12169c7e70bbe 0x160c405864b0132))) (q (q (w 0x1f6c3f582d31356 0x29bc0238a8d0bbe 0x16ec31a8465078e 0xc3f087df0fce) (w 0xa6c2ee83f70fca 0x7260e281c90fb2 0x1aac14e81a500e9 0x37440580070e0a)) (q (w 0x2d441a0862c8537 0xf1c55f8a710862 0xa6a169c5bb08ca 0x16ec54682d301d2) (w 0x364c331429b8bbe 0x143434289cd0ab6 0xf1c023829a85a7 0xe1214dc5bb08ca))))))) (q (q (q (q (q (q (w 0x29bc14d82d781de 0x177400182d30fca 0x18d43ed87af0fd6 0x7143ef85bb0fc2) (w 0x6b43ec87f30fce 0x9fc3b541c98392 0x1f8431a81c90afe 0x1f9c0e287df0b76)) (q (w 0x1f5a0e4c7f10006 0x1ebc17285ad013e 0x1fbc33281ad0fb2 0x17ac3da430b8392) (w 0x4dc331867d066a 0x243c283853f09d2 0x1a0c019830b1266 0x19940d681c90fde))) (q (q (w 0x11c34c430b8fe2 0x3c435386c1079a 0x8a611483788683 0x2621bccc850f4d) (w 0x16142c18abd0c96 0x26455e857e870b 0xab4256864d0ca2 0xc1bc84f3070a)) (q (w 0x4ca1c2ca8d0452 0x15fc37c864b0172 0x13cc55e86d906a2 0x1794405872687fb) (w 0x192c1e3857f0736 0x13cc1fe8099089e 0x6cc0c28abc8737 0x1e5c0e1839b12e2)))) (q (q (q (w 0x12c43ed87eb14e2 0x6163f087e7151a 0x9c24d83410881 0x12bc4c38577157a) (w 0xd0654689710366 0x13cc04c80b90745 0xd442bf87330c96 0x6140014099951a)) (q (w 0x18d43ed8dff070a 0x1f843ef81c90fce 0x1fc40e2830b0fe6 0x61609e83ea8173) (w 0x2af2185cdff0fe1 0xe8e256839b8932 0x12a432b84dd1579 0x89c1d182ab0736))) (q (q (w 0xe6e1d588f08557 0xe8e1e6842911e1 0x1a3c28682370ed5 0x1f9c31a87e10faa) (w 0x2e43f281c90fde 0x25e04b81c50616 0x25c3c788510005 0x5443ec81850302)) (q (w 0x2e64b287e3099e 0x2e43f9813d08ed 0x2e64b287e3099e 0x35220c2c9d70fa9) (w 0x126c61380031542 0x49410b84f90caa 0x1dac6bc87d714da 0x18d430f87db005a))))) (q (q (q (q (w 0x1e3c05c87df0616 0x4963f087e7012e 0x4943ec89d70005 0x1f843f380b90c6a) (w 0x36a05cc0970f1e 0x1f6c3ef86350616 0x6743f084f50fce 0x1f8a06dc0970f1e)) (q (w 0x1f8427a89650942 0x1f9406d80970f1e 0xd0206dc61f0172 0x1e9c5d6822701da) (w 0x1f7c31a830b0132 0x36c3ec8151035a 0x1fac05c87e509ea 0x1e3c3f387e10fb6))) (q (q (w 0x26630f8965012e 0x2e604c861f1c49 0x1f9206dc68f0131 0x2e605c80db096a) (w 0x26405c86830fe5 0x155c22a81b88133 0x1e3c3f084f5033a 0x2e604c87ef012e)) (q (w 0x2a942fa842f0421 0x15cc6f78c2b16aa 0x1fbc4b287e70fd6 0x36e3f8809905c6) (w 0x36c07b89170fd1 0x1dac6bc81991ada 0xef404b878f0fc2 0x1f8c05c87e5099e)))) (q (q (q (w 0x10f425c40db92ca 0x49604c89650fc6 0x49423980d70acd 0x14ec4e6868506be) (w 0x133c3f780db0fe6 0x25943f180b90fca 0xd7c1f240998132 0x2e6267853b0d0a)) (q (w 0x1e3c04c86350309 0x2663f087e7012e 0x2e7206bc50301ad 0x2ae43eb40db853a) (w 0x12b43f28655005a 0x1f843b58d791786 0x1e3c04c87d9035a 0x20145084125812e))) (q (q (w 0xd5c09e87d7121e 0x1f94349802d099e 0x18d43b58d790f22 0x1f8c04c87d9024a) (w 0x1f9c04b878f12ca 0x24c204bc7eb0fc2 0x184c36140998a12 0x2e44e688090a12)) (q (w 0xac40c18604824b 0xa7c08089211352 0x8bc5088aaa82a3 0x49a0c2c4cf027a) (w 0x6140c081ab08de 0x1a4c0cec8930202 0x54007863c835b 0xcc1ea80190806)))))) (q (q (q (q (q (w 0x4f424581ad0a76 0x6720d6c693099e 0x133c09e81ad024a 0x3f4034419d8d26) (w 0x3945a481ba835b 0x156418c831f01b2 0xa7c4bf88fb02a2 0x222c084887b0006)) (q (w 0x67409c81ad00d2 0x4261de833b176e 0x30ea0cec1ad0ef1 0x494245803307aa) (w 0x1a4c267853b027a 0x4940ce8138824b 0x4e2084c1090f16 0x1fec4414125835a))) (q (q (w 0x49608481250006 0x133c09e822f1991 0xaec4368b00833b 0x19b4289864f0ace) (w 0xc8c2fa84cf125e 0xef419d885708e6 0x133c09e87690212 0x30a20dcc693024a)) (q (w 0x171c34a8291057e 0x122c34984cf027a 0x4943b481b9012e 0xb9409f80028373) (w 0x2ad404b41c58cc6 0x11fc28481c50842 0x1e041d888cf1876 0x6740d587650372)))) (q (q (q (w 0x4942678779027a 0x2fa400141258d26 0x9aa084c1250212 0x49634984cf027a) (w 0x1d946c48b7f027d 0x3544a5419d86f6 0x36d42ee8c670afe 0x14340d583f705fe)) (q (w 0x1a4c3bf837b033a 0x14e43bc81090eee 0x4243bb8e150d7e 0x14346d241b98f12) (w 0x60c0c587ab0ec2 0x224429c89af0302 0x7160dc86930272 0x6ac17f853d17e9))) (q (q (w 0x2fa406a8ce51126 0x222c0dc833b02a2 0x2c2457982968393 0xdec13f81c706f2) (w 0x11ec6a2856c8423 0x26a43ad81810306 0x3a429c81510966 0xcec2a281c9035a)) (q (w 0x7160e281b90d26 0x21bc074887902a1 0x4240e2833b0372 0x23844ae8c948373) (w 0x2fa4440853b0cfa 0x3f443887bd0d26 0x1ddc084887f0212 0x32520e2c10910de))))) (q (q (q (q (w 0x33843d041c98212 0x14d41068db10a4e 0x4244e48afd0a06 0xa443d885bd0372) (w 0x7140e485ab012e 0x1dfc52881090bb6 0x7260e285bd0212 0x16dc0e481ad1155)) (q (w 0x33843d541c9838a 0x1e244628db10a4e 0x140c29a820d0fa2 0x7242d888910f9a) (w 0xa443d881b9038a 0x72445d80970b56 0x4e40e481c51c12 0x14d43e641c58392))) (q (q (w 0x1d843df88e50393 0x26bc0c1818b0f56 0x4e43c488910372 0x14ec470867c84d7) (w 0x36243bc42bf8d26 0xb9440a82e399ca 0x14242f487bf0cc6 0x2fa4449430b8d26)) (q (w 0x30b43bc80550683 0xd5e1e8887880ab 0x3a4084833b02a2 0x217c3c04151838a) (w 0x18dc10c8351131e 0xbfc26881370bba 0x1dfc0ce81ab07ee 0x140c29a8c03041a)))) (q (q (q (w 0x5443bb87691876 0x7140dc81090d26 0x1a4c1858055035a 0x224209bc26b0372) (w 0x2872135c181135e 0xe3415f88111c22 0x9ac09b86bb0d26 0x2362135c1b91bd2)) (q (w 0x9ae3c4826b17d2 0xb9417f813f0ec9 0x319c06a82168617 0x6742bf86510356) (w 0x198c2ee877f06f6 0x4dc349850906bf 0x4243bc830b0eee 0x140c1af43d1838a))) (q (q (w 0x1de418583d10d86 0x4dc0dc86930eee 0x544185c1c50212 0x73c15f834082a3) (w 0xc2c0a88e0100aa 0x1aec0dc869304d6 0x19fc4324055826e 0x220c43788ab073a)) (q (w 0x1a4c02a86bf02a2 0x15600181c50212 0x842084c37b0efd 0xdec205899b14ee) (w 0x54614f857316be 0x16f402a8be10e2d 0x226c55f88828373 0x6441b78df6838b))))))))) (q (q (q (q (q (q (q (q (w 0xc1c3558347068a 0x37439686d7000e 0xab44418c391016 0x361453b81c7038a) (w 0x2d7c0dc875d1532 0x367c5db857316ba 0x16f438b8003053e 0x4e444d897f00aa)) (q (w 0x11402788f08373 0x32f4186860a838b 0x23c20e7cbb7038a 0xd2c1d5819100ea) (w 0xc3411e86ab116e 0x1c1bc86ff0e3e 0x7140e78c39197a 0x23d416b80dd13b2))) (q (q (w 0x1c5c3ae8545176e 0x7c20c8c0550b7a 0x64444141cf8766 0x227c4e084e48323) (w 0x1a3c342829d0e16 0x104c1d7889d09fa 0x194424c857f0bba 0xb9c4418217095e)) (q (w 0x1d740c88bf10562 0xa7c6cf8545176e 0x1542de87170006 0x6e444d813912fe) (w 0x15438b829f16b2 0xc09c897f0b7a 0x25fc2de87170fba 0x154001829f0272)))) (q (q (q (w 0x6e60c987408323 0xb74539880d0005 0x1e243c387790423 0xc143c187730d22) (w 0x1e2c016877d0a4a 0x1e1a135c77f065a 0x14943c187730422 0x846016877d0efe)) (q (w 0x8342758b270aa1 0xb43be85250422 0x9ac3c487790f16 0x1da45c8832d060a) (w 0x1dfc2de87768423 0xafe267849284d7 0x391a0f2c1e5012d 0x16c41a8430b8a76))) (q (q (w 0xf1c00f825e86a3 0x13d43b2425f879a 0x6040d3855706bf 0x3ec082869886df) (w 0x33ec02287c686f3 0x1b0436483791396 0x14d4293417182e2 0x5c614f81708757)) (q (w 0xf463a880fd0ea5 0xf961f883fb0a21 0xfae02a802d1035 0xfee32285f30cd9) (w 0x25a1fec5c3012d 0x7f404b441f8b8e 0x21bc27a879883fb 0x7ce0f980968853))))) (q (q (q (q (w 0x22120f0c1e1012d 0x16cc08744318a3e 0x7e60fc80968883 0x18fa237c41b0c89) (w 0x35cc4f444778836 0xb3c585447f8cf6 0xacc32989668943 0x333225acd6b0dce)) (q (w 0x49c09680fb020a 0x12e61458238896f 0x18fc324827d0c39 0x162c11f803489a3) (w 0x49c1a68043068e 0x137607082ed025a 0x14162da85bf1189 0x14460c3818d0ec9))) (q (q (w 0x147e0ca818d0ef9 0x25a29ec1950dc9 0x156616481e383c6 0x359a04cc68f0131) (w 0x146434089230be6 0x115423085510a26 0x29d45b745678aae 0x6541758c231246)) (q (w 0x206441188008adf 0x5061fa81408b3f 0x1c745a784c11421 0xfd6280868f07e6) (w 0x1a3c1ea853b09a1 0x122c26785c707e2 0x140422f83930842 0xf5604b83710962)))) (q (q (q (w 0x108601680550e71 0xe42268c68917fd 0x7dc04b43d587aa 0xf5409d87368b63) (w 0x68c56e8abc87ab 0x15cc0df8b3d0f6e 0x25c2e38097044e 0x16245468d8515c6)) (q (w 0x140422f87690e76 0xec1ba8367028a 0x1014388839106e2 0xf5439f88690726) (w 0x162201dc13b0e3a 0x4ee2d589c9129e 0x1b5c16582890e71 0x259c18282cf00da))) (q (q (w 0xa4c1a68d210e8a 0x3dc03281f704ca 0x1bb42808127025a 0x1f02113c1a306ce) (w 0x2d5411342cf969e 0x100a113c5730346 0xf6403283ad07ea 0x133c2458c1d027a)) (q (w 0xb3c113873f0d1e 0x171c39d88690276 0x6fc0de850108be 0xee258803b0e22) (w 0x124414985dd07f5 0x193432887450afe 0x2d3c1bd82171952 0x140434783170e3a)))))) (q (q (q (q (q (w 0x1c8c38a84b10276 0x89e388803b005e 0x1bb411381230e7d 0x25c01d802f0e46) (w 0x1f443b483670f6e 0x20c0cb402f844a 0xdec1c2840a8077 0x7dc032803a832f)) (q (w 0x4ec0cb87bd0b8e 0x25c3d9829110d2 0x1c7407e873d169e 0x6f41b381450a02) (w 0x108439f8711037e 0x26a46af403b805e 0x108439f818f169e 0xbc01d87d30ed2))) (q (q (w 0x63c378402f8f82 0x1c7407487110dda 0x1c0c524855c8077 0x2b745aa84f30277) (w 0x1cfc0d1803b1522 0xd9c37685af00be 0x1cf4388827f01d2 0x21428088690e3a)) (q (w 0xbc1fc83f307fe 0x5140688721130a 0x29ec434866506e6 0xbc1fc83f307fe) (w 0x5165dd873e80bf 0x1cf402f8be90e71 0x391401d873e80bf 0x17c391873d06e6)))) (q (q (q (w 0xfcc1ff808514f6 0x51201dc02f07f2 0x17c39183731c8a 0x21453d873d01d2) (w 0xbc1fc83f307fe 0x2d5409d41458e3a 0x14a439081a315ba 0x13b404b81450e72)) (q (w 0x15cc2d7803b09e6 0x2bdc722873b0e7e 0x1cf4074805f0e46 0x140453d871110d2) (w 0x2141b983670dda 0xbc1fc83f307fe 0xd9c221403b8e3a 0x17e01d871d0dda))) (q (q (w 0x12b209dc5bd0e21 0x16146138347055a 0x1c0c55e872b1aba 0xdec546806f16a2) (w 0x30ea0a2c29f1b3e 0xfe41f983ff00be 0xbec00d405f805e 0x3a409381810332)) (q (w 0x3dc308873d01e6 0xdcc29d8c99139a 0xfe41f983ff010a 0x1c84280871d005e) (w 0x21602f873f0842 0x1c440cbc37b046d 0x1a3c610801b0a1a 0x1c8404287230a02))))) (q (q (q (q (w 0x1c7402f873f0842 0xffc61d803b0276 0x1f3401783f907e6 0xbc1fc83f307fe) (w 0xee07e888a8037 0xba02fc48b08e5 0x14ec1c74017802e 0x2162858482805f)) (q (w 0x289209dc4890529 0x1a240af41bd834e 0x33e5d880ce82bf 0x98a0dfc5bd0e65) (w 0x6a416341f786da 0x89e0778aa0844b 0x8b2131c2430ddd 0x16f41d1422d8d06))) (q (q (w 0xb1e2d98dfa852b 0x17c2073c0e70c29 0xa0c04b42cf8ae6 0xa1614280968507) (w 0x25a143c287012d 0xa3c04b41cd839a 0xa461488096851f 0x25a17dc5c5012d)) (q (w 0x9f404b42938526 0x20e041809684fb 0x25a03fc07f012d 0x1f404b407980f2) (w 0x77e0ef809680fb 0x25a040c081012d 0x7ec04b41f583ea 0x7ee07d89d4812f)))) (q (q (q (w 0xd1a1b3c5d30e61 0xa1b6c34b08ea 0xa4404b401b8036 0xdce0f285a486e3) (w 0x232a1bacb91088d 0x1c8c28086091182 0x1b7a1c2c50107fa 0x84159438f9566)) (q (w 0x16c21c8c0e50252 0x6a1c9c1e507fa 0x1a82018c03104ce 0x10341c443a38caa) (w 0x122c40743ad895a 0xf6629e812c87ab 0x7e416281cd1721 0x2ed40228cfa87e7))) (q (q (w 0xfe62998de687eb 0xfee32686590ce2 0x137409680210569 0x6641ffc0e105da) (w 0xcdc54586a28333 0x15542908c76866f 0x17fc48244038aae 0xa1c13e8218881b)) (q (w 0x111e22a85528843 0x35d20e4c5390391 0x794513445f8d06 0x30402880bc88e7) (w 0x77c046837480a3 0x2f614781f30182 0xdd6258817d0919 0x14c40f28a1b183d))))))) (q (q (q (q (q (q (w 0x11d43fd870688eb 0x21ba23ac9bf0962 0x11d4298844116f6 0x192c68384c688eb) (w 0x24bc33680f70a26 0x120e2fa832311f6 0x46e0f1811b0585 0x32f20f1c2eb16e9)) (q (w 0xb43b7448981de 0x36415182b28923 0x11c026812889bb 0x132c50383ba809b) (w 0x142e20d86628997 0x14a61918cad1561 0x7e414183f303a1 0x74617d81e5012e))) (q (q (w 0x7e21f9c2930a79 0x25a128c1fd04a2 0x2482298c1e507fa 0xaba014c02b0052) (w 0x5b41a3455395a6 0x28ac46d81750abb 0x18fc116850a8b13 0x182429f8cd30bd2)) (q (w 0x142e3b687c51662 0x1e7c0d3828f06c1 0x23ec6228755060a 0x38443be81010966) (w 0x16d6239881d0f8a 0xbfc3cf8b7d1889 0xb2c50b88848b77 0x96c2dd83610302)))) (q (q (q (w 0xcb463988df04ae 0xeec26642578006 0x176196805c84b7 0x19f2165c3fd0a15) (w 0x334c29f88ff1a86 0xcc30f87c508be 0x149c19a43bb8f3e 0x21ca285c53f0a0e)) (q (w 0x1c9c24085e506a2 0x25bc40a84a31016 0x17a4499888505ca 0x367c2858cd3080a) (w 0xeec40e829f16be 0x187c3e288530f3e 0x229c2b988370066 0x22121ddc3270596))) (q (q (w 0x197c63c45bb91ea 0xa4c56f89050a7a 0x120466a86490be6 0xd0a29ec41f0bd2) (w 0x61c182877d08c6 0x14f4669853f0cfa 0xa8c1508ccf10e6 0x275c5ea80ed06f6)) (q (w 0xeec17685bb05ae 0xcc4548853114a 0xc9c16588a7110a 0x4c00b42cb906e) (w 0x13541e7400d801a 0x264c68389968027 0x20cc3b889b901c6 0x1e5447f85f3002f))))) (q (q (q (q (w 0x25e4257434391a6 0x204c1708b0e8777 0x21c4d4899301a6 0xa4c2f987430ee2) (w 0x16bc324863f0842 0x1e5407688390ae6 0x2eb441840879066 0x20cc0768087083e)) (q (w 0x2a9c2f480030836 0x20e42d785730686 0x234c3ca84eb001a 0x17a423b40d38066) (w 0x18241fe88ff154e 0x6c01980d31076 0x17a4116866281a7 0x18241fe88ff154e))) (q (q (w 0x21c00d43438066 0x21c24083ba810f 0x25bc3ca80ed09ea 0x17a441d822d0c22) (w 0x1dc2043c8330006 0x21c20f8979016e 0xc419866305ca 0x1e52043c3430bd2)) (q (w 0x23fc09a85f3002e 0x15cc0438aa70a7e 0x34c1a1883b0b5e 0x3441c801b0066) (w 0x70c53b8abc802f 0x15cc3d38971151a 0x135429b408786f6 0x182420f835d0cee)))) (q (q (q (w 0x106c14886450c92 0x34e01c85e90cc6 0x8aa116c017001a 0x123c04984b90362) (w 0x141c009841f0c92 0xca4106828b0bd6 0x14fc33e843b150a 0x5c01c822d0032)) (q (w 0x24e00680330036 0x1dc2005c00b0239 0x34c08ec8331366 0x34e019853f001e) (w 0x2a1414881cd0b61 0x942115c081083e 0x20ec3b881bb0382 0x2041d9822b1072))) (q (q (w 0x96412d83bd083e 0xcc069867d060a 0x361453b8b9e81a7 0x2412115c57306a2) (w 0x3a409380f719ae 0x15ec3b88833031e 0x2b3c6a585f31076 0x8b615b853f11fe)) (q (w 0xa1c11c82e510b9 0x17a458f8091039a 0x117c3ca84f501da 0x115c2a740919066) (w 0x3fc07c8adb199a 0x1dc45df812d010e 0x13d40c480910a26 0x15ec419879501da)))))) (q (q (q (q (q (w 0x7441688391076 0x8b4007845f080a 0x1682043c00d0066 0x182415b83fd138a) (w 0x198c1fe84768123 0xd0a116c5e90606 0x2444d1822d0a1e 0x198a048c60914be)) (q (w 0x24401c8b2508de 0x182447f80150bd2 0x2ac43bc422d8066 0x2eb2128c819053e) (w 0x24a448288771ba2 0xaec07b8997072a 0x33cc4d44259853e 0x9642d78dd10f02))) (q (q (w 0x2b6c2918cdc84b3 0x6242b9898d038e 0x20846e3879304b7 0x4412c83c1197e) (w 0x2b3c116803f0012 0xc18288ff0be6 0x83428384eb0cfa 0x1dfa12cc53f150a)) (q (w 0x375c3d081891352 0x2b3c12882591a96 0x141c33e8003060a 0x94629f8a85041a) (w 0x1e546c484f510b9 0x96617288130b5a 0x12042f2897915c5 0x25bc00a84a3080a)))) (q (q (q (w 0x202c3ca87270a16 0x258440a813f0386 0x198c1728259056e 0x20ec2bd882d007e) (w 0x340198839045a 0xcd417084e8827f 0x5429f867d163e 0x3409f85eb0bd2)) (q (w 0x934675413f8066 0x2a2c174869f0dae 0x248411381c310ba 0x89e0768573053e) (w 0x234c3ca80ed04b5 0x20f401f813f09d6 0x20e4116883b0af6 0x380a01fc00d0066))) (q (q (w 0x24a400a899700a6 0x18cc31880110012 0xff40f0885e8023 0x4fe20f8dcc80a7) (w 0x3c00a80190035 0x562848503001f 0x207c3b78995046d 0x12b454383688033)) (q (w 0x24143288d8b0efe 0x3dc26683950b26 0x6414f88fb0766 0x326407b8db883c3) (w 0x1ddc0748905072a 0x27342f9887510ee 0x14e452b422d8bb6 0x20e402a8d4a84b3))))) (q (q (q (q (w 0xa1e016882084b7 0xa2e02a802d102d 0x20cc02a802d1031 0x204c53e84cc8577) (w 0x982181c27b0832 0x31a2130c00900fe 0x2c7a09ac13501e6 0x8a457343358ece)) (q (w 0xd44257849914ee 0x25e450185730816 0x20b430f80e91072 0xdda114c8310b6e) (w 0xd0e42e82ef14da 0x11e400740e381c6 0xff41488a8913d2 0x3a12ac60904aa))) (q (q (w 0x8bc1ad85710846 0x7b40fa435b899e 0x2a141a982330022 0x2eac00682f50a76) (w 0xa443238611182a 0x2402008c41f0916 0x29e45c5870302ea 0x5d60ca84bf00de)) (q (w 0x1c0c289899d1201 0x1bc53c84bf1716 0x167c3b741ed832a 0xbd640e8233902e) (w 0xd4e32186a31201 0x7b425f8a791941 0x1ddc3c3846500de 0x7b60ca862711de)))) (q (q (q (w 0x13ac3cd80d50bb1 0x55c53483ff024e 0x21bc4258779111e 0x1e0206ac19503da) (w 0x21dc44481578886 0x246c06a436990b2 0x20cc3c6877081ab 0xd4414d8a6e86ef)) (q (w 0x1ddc3c3878106f6 0xa6e48d862711de 0x12fc28c8c7d1981 0x2e2c53483ff0ae6) (w 0x212c3bc8889111e 0x65406a829b10de 0x35600e891b06ee 0x1df46c1851f024d))) (q (q (w 0x46406a8885106e 0x13541e780f70142 0x1ddc0ba878681ab 0x106631384428233) (w 0x144c28c8575098d 0xffc5c58a69097e 0x21bc4258779111e 0xb5c14d441b832a)) (q (w 0x189c0ca877f0232 0x39c5aa84c88233 0x4b4644887710ea 0x3a447781e90832) (w 0x246c20d86270232 0x110c3b84119832a 0x20b420cc8331062 0x39c1a941198232)))))))) (q (q (q (q (q (q (w 0x49c0968c8901fe 0x360c28f841b9526 0x221441b88ad0efa 0x135406a811910a6) (w 0x1df46c1841a81ab 0x214c4428837115a 0x7b208cc4d50232 0x34f20f6c91b0536)) (q (w 0x1a944808c3118a6 0x1ac06c844b0d46 0x2e2c5348465097e 0x1de4447812b024e) (w 0xddc0f6886f1096 0x360c09341ed9236 0x740f688850efa 0x60408c80f70142))) (q (q (w 0xbd425883c101aa 0x21c422188828143 0x288c43740d5909e 0x35208cc0fd0206) (w 0x150a08cc1191136 0x29a41ff839d0a2a 0x3094109886f1716 0x68c06a80fd0b9e)) (q (w 0x84e727887883db 0x1c5c35f848d03da 0x1c0c48041ed864e 0x106e3298de28537) (w 0x108e40c810f1035 0x28648d80a103d9 0xa0f6cdf507dd 0x308c1f740a18142)))) (q (q (q (w 0x2d7404f8a79097e 0x10ee037829f176e 0x10ec4618175179d 0xb9c2b74175976e) (w 0xd1c5ae8aaf14f2 0x5d452c887710fa 0x84c14f82b7176e 0xea20bac1951236)) (q (w 0x14643148cc10b22 0x155c1768c231862 0x65404f84bf1716 0xa7c5ae8bb713b2) (w 0x21bc444888f08ca 0x5d648d821302ea 0x10ee06e84a704bd 0x1a94678802114dd))) (q (q (w 0x1814088810b08df 0x31dc21d88151242 0x155c53c84bf09ea 0x446232829f176e) (w 0x10ec64b85f707dd 0x5bc12284ed09e6 0x11945db816b0632 0x5ae40a80dd06ca)) (q (w 0x31dc0b7c5f7086d 0x5a40b68c390a9a 0x20540b588fb0766 0x1e120b5c465176e) (w 0xc7c3734245843e 0x11bc63b43198632 0x10ec4d5443789da 0x5bc63b8cf1086e))))) (q (q (q (q (w 0x5b4085854d09da 0xc6447d83b302d2 0x4440c4816b048a 0x21040b4c465176e) (w 0x5d4419883b1062 0x5ae48d80a10426 0x8424c82fd0799 0xa449084af095a)) (q (w 0xf220b6cbb701de 0x7a412988ef05d6 0x1ddc5ae88eb0346 0x5be14f8bb710ee) (w 0x28520bacbe10ef1 0x23ac0f4815102da 0x1df46c18bd516ba 0x229c4398837115a))) (q (q (w 0xa7c0b588a9110a 0x2d9a0b5c0a11236 0x3dc08584c719e2 0x2a6c64182d103b2) (w 0x27c25f836904de 0x13642898d3f17da 0x11942ab84f51716 0x284109816b09aa)) (q (w 0x46444c416b9236 0x246c087816b0ef6 0x110c3c341198a3e 0x84c5db811902d7) (w 0x4041b641199236 0x68c0eccbb7061e 0x4643bb891b0426 0xc3c1ed41198142)))) (q (q (q (w 0x223c0d18bb717da 0x246c10981190ef2 0x20f420c41198142 0x76208ccbb70232) (w 0x147c41b877d1152 0x2860508119106e 0x207c4ca8a8d0455 0x1d9208cc61f1042)) (q (w 0x3408c845f0886 0x117c3cc4119880a 0x3c08c800d102e 0xf043138033079e) (w 0x3543bd4119821e 0x43c1e0811905a3 0x1e8420e88ea8233 0x187c1ab81450efe))) (q (q (w 0x6543f686270d06 0x5be43c816e8633 0xcc1e78319001d 0x54444b431982de) (w 0x5bc18c877b1132 0x135405087ed0232 0xf2208cc003021e 0x176c08c416f9912)) (q (w 0xc6626d888c8233 0x3304183814b14a9 0x367c18c89230e06 0x29ac571414b853e) (w 0xd1c1a583bf05ce 0x19f42f98305120a 0x155c2a885131592 0x2b7463e8b5f0296)))))) (q (q (q (w 0x222c30f88870ae6 0xa7c5ae86831096 0x127456c414b8b6e 0x25ec2b98c7d0c46) (w 0xe7430f8665094a 0x117c40c43698b6e 0x3c1ff814b0f36 0x1f0443780330006)) (q (w 0x68c444884b1116 0x76440c414b879e 0x13540a580a086db 0x220a0a5c1190ef2) (w 0x1de40d1814b06d2 0x464437884b1112 0x4c55341198142 0x20e4546822b080a))) (w 0x28430f803312f2 0x20ec2db8717105a 0x4e08c88311066 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,52),(3,1769950938648330244),(5,100065692663941),(6,163),(7,14631420108),(8,633902378027459205013391810742),(9,77077507511622796860924001),(10,15101305038),(11,42540468476318324891390790527991160896),(12,633891798413710847149271859253),(13,9798992004),(20,37936842579973),(22,15101075639),(23,1148541615004549206),(24,7932924201697455186054),(25,140203907539151),(26,2150098844208105591415719610859524),(27,110621398517234025747955790),(28,1148550409084182690),(29,876631),(30,262468980880201815603684622340),(31,2854842513473533685844461157981448650218799157),(38,39034340671495),(40,7674638256168252833927),(41,16175128751),(42,15101075511),(43,569512871704852527901645709457),(44,64986515105338800915710087),(45,14647012061239794933764),(46,9445881516148374601911),(47,123709689569481),(48,8781695141207252517064),(49,131954348261448),(52,1013427576855535702),(55,436895898267099168),(60,9731907719),(61,1328598175166021636),(62,13490004103),(63,9731907717),(64,13490004101),(65,13490069641),(66,8302034751047588880529),(67,191585237978133960487456664052021251785039871945998389),(68,1148535560240545856),(72,5192928280801167168400789184200768),(73,42540468476321045823035150834273624128),(74,2576128492272010140842450311618589),(75,127555161342088),(76,132506252320956),(77,126458937974886),(79,53330676514871),(80,77077876473539063493165177),(81,62871743399174749788635270),(82,572010484694515741),(86,44531429889935437517165440723790659588),(88,4685909891718528049156),(89,38386973832958183657906197),(90,4685909891719199383577),(91,382843355748802585),(92,9408920465212264079561),(93,9408924972110761762992),(94,4219219097729119114063711906701448),(103,9445746397715669524640),(104,9371815284785969758280),(105,12857067679882227028518762179340075799265141813342277099511861),(106,7896107241753788727321),(107,1013431426018582593),(109,38387564205345130936868932),(111,436884902009765913),(113,2150163224646857262594418966503449),(115,382835107062423557),(117,454892702778236933),(120,468429892288651341),(122,110510113488912),(126,712789),(131,131956831363177),(132,46734143692824),(135,6980034645),(136,18777495633400771540591255563085979680),(138,463918595274448951),(139,88859885128368867582066694),(141,118210252169351),(142,864744459064500277),(143,4685968442364458082324),(145,572015433302425665),(146,76775091548749305166241985),(151,68010194893611054184792209),(153,807168341448901064183173947460),(154,5192891136857185153458482533605508),(155,1085491218206875701),(156,1753208),(157,8892253987565024190600),(158,1153045214363582679),(159,9445818463005617758384),(160,7563885732482891530380),(162,1248986028123302082594443849116662045293846560),(163,418865005472260125),(164,1010193228122421062063626649629),(166,69823768121998931426541593),(167,9372026980913873535142),(168,257522661737839322873788276761),(169,66527500755028),(171,69517145797005297981136962),(174,69825297047574),(175,77077913344504263832076450),(176,69827176570927),(177,30239925477403),(180,18777495633402585372096583419812044853),(181,72539681724985153942003778),(182,2292174759936174843790220100599813),(183,79328026014026155469214960339066258176028000108314628),(184,252569994295951702154945961988),(185,572019281593180185),(186,46183850893365),(189,1182079702824703346368350418865063192680374276),(190,1892439),(194,77380624414753838781956222),(200,123709420019767),(203,633891794871571182981055160345),(204,3911007016939516305433),(206,5192683127262882602305616920092696),(210,436900845800923153),(214,1013427576855535701),(215,963836847757901897),(217,572010485164662857),(218,32040223843353881234153476),(219,3763527634444456501268),(220,79171347030040),(221,2454426608217978433777366441598982),(222,9445602261083559796881),(223,4464598510128979419209),(226,4464566976134219358215),(228,1013432526134935672),(229,1315106069726666756),(230,11611185285),(231,2150187976495581556580910224474151),(232,8523301091694068646024),(234,3911173667720197144601),(235,279807395833728110513388732462),(236,477417298320424985),(237,1324087980348203014),(238,14757800630218742456338),(239,12282355879),(240,23386501879495693540172799403974125933965800357941),(241,508942496181952557),(242,15503646887),(243,2150158270771006118239077379776518),(244,382841706414252057),(245,900819986737152054),(246,2292174755704676234238833057022001),(247,18777536198221792527885992874081648684),(248,32040297616812779986280454),(249,96768164659336),(250,127555161342116),(251,262472003489934794403223273493),(252,127554490237064),(253,247727118711201811),(254,127555161325704),(259,1806001728584532012),(260,3837386676580475330592),(261,3984965149811403816965),(262,132505916678317),(263,279805884492008677734298812444),(264,106115691372568),(265,1080973868913197153),(266,69825498374169),(267,454910297112125460),(268,102266259734690),(272,2292184664061653044444680373518352),(274,633902377990565719615758114961),(275,144297005627761393287306378421767046930438),(276,4888555948528670641766780465750041),(278,42373807876991038153474379709787152437),(279,9445746393866841956512),(281,109963377385526),(282,1416251145350923403467188999759865823392972832),(283,633891794871571182980719616025),(288,14362869824),(290,508963937866719277),(291,30239925592079),(293,123709488226505),(294,61026586763311),(295,38387453335714109019439118),(296,2854842513473614872445648508911659238174670912),(297,247727118711201797),(298,9445881516150925041857),(299,5192928280498898860534783443468313),(300,77380144799410672119767247),(301,1148541614936588352),(302,140201625657527),(303,1012666387158558897180176982034),(304,8818336388738245034117),(305,572014334193311791),(307,118209782268051),(309,109959283810328),(310,88255274419400942188396548),(314,14647012049694654267396),(316,4058752127208774164559),(317,594281042625068489440999505945),(318,16174686383),(319,454917993894682649),(320,7379517343996609994806),(321,12953460909),(322,11879686289),(323,1035951622306185270),(324,14647012062339038109700),(325,123708481478728),(326,9445818460806795600017),(327,12953460881),(328,16174817457),(329,16174686353),(330,36573732668494825799581704),(331,17614319677993487670919285338238140420),(332,105014165512252),(333,18777495598732707710884520403392700448),(334,468426593351049284),(338,571990141984759834),(340,712728),(341,18611402966297560504365240302701027365),(349,15100182592),(351,68010268698601747129802897),(352,51682885550105),(355,55313042265361691200700503),(357,5192928280800908810354780426469429),(359,4464575992126815543303),(360,963880278534398038),(361,9408902450813418619037),(362,62126769496081),(363,55531041890309),(366,8523620411),(367,968380035039068307),(369,10469416981),(377,38387379737914290452594750),(378,123158725574710),(379,9445881515601102069975),(381,15638257865),(382,279806488844215496011892146204),(384,77380661335249289106178205),(385,39881525667306040717356557259355103257),(389,1148550411634614487),(396,53882311630898),(398,8523595835),(403,15034138720),(409,9371648620262064889941),(410,633902378027445696962416271522),(411,122407133819733020384477188),(412,14905541226988472623148),(416,1143960488531894297),(417,17614137136307054695173480173596254228),(420,1080987618579972150),(423,4685981958661636407358),(424,486445391383535689),(425,1260136394408004138490013392242441727372214276),(426,31435797993665150559920133),(427,109958344278101),(428,1148524020133806240),(429,77379997225455333127299232),(431,702614874425565208),(433,8892402627247341117606),(434,46733271146501),(435,1405099412452957873315653171656247455789555730),(437,21103644608685959512098964665788456964),(438,6715092270574628765721),(439,58336611301072870142771224),(440,1085495066498482312),(441,127558852591799),(442,835671),(443,864744459064483862),(444,14351864157159685283844),(446,4685981958661032509487),(447,69826370871355),(449,1080969471806218304),(450,1040411787265081470),(451,69825498677273),(452,11953940561512800755716),(453,802216581217963555740656402436),(454,9408920467961378693326),(455,314473646348532921974772826128),(456,238718269719232517),(457,8892371075659052908680),(459,572019281391788079),(461,54168495252367660237337110322134188038),(463,122106193763037305243082784),(465,247613700187312731283102154756),(467,12027664488512367419398),(468,468425493705203782),(469,8302025745498272915613),(470,802215372033894032627111985156),(471,633896635039470614642577350709),(473,34088551882759),(475,1044962121572868231),(476,1002753497152480338513062150150),(477,7379562371195515437076),(480,7181353014),(484,144296838723706290810476723457673614516228),(487,9408875425917187055816),(488,14362476560),(489,8892375605649576943782),(490,72846340961486832418758792),(492,8264789899104026263560),(494,35738289020960),(495,9445818460806594298001),(496,1182079702824601934320332160512943456423944196),(497,123615801330887424110493721),(498,123160135065756),(500,122604070223934),(501,123709421002838),(503,15053020595190753755202),(505,1085490667377401889),(506,299612623073542241224168251399),(507,129757473153181),(508,21103644606216729411218520034569846804),(509,21103989441845637356971235153400791060),(510,16175145191),(511,32038969482768517775466521),(512,572019281593229374),(513,1010197459362789708318875598880),(517,3726625148993857298457),(518,4685941425715100115014),(520,554003234286264358),(525,88255274626574772458389508),(527,16175145161),(528,132503634845858),(529,117659958837302),(530,1148545463832207567),(532,900805693891387464),(533,1148540514956050552),(534,252559717614778690169397649412),(536,123151678365780),(537,34156213156219589218418733),(540,1085491220154351821),(541,8295763047532366175352370523185173),(543,7637744768020833730696),(544,544997684231725141),(545,3911146639524423548953),(546,4685981958661636603974),(547,508960090381475872),(548,131948576833584),(549,14647043593583743614985),(553,4685981958661636341798),(556,77380661308242536896782496),(559,9408924957814291710109),(561,1349339381350536310497796526711815125044707332),(569,140203236270263),(570,7379269653164534194229),(575,633902378027517761154663850016),(577,534855081420070523736198406197),(578,35738087759892),(580,2069016249328380483589571822632966),(582,15436791910),(584,123708010577944),(585,68010268698602296885616785),(586,17593863946245),(587,17046683735),(591,131955757547605),(592,69826370838587),(597,140203907596351),(601,40135865606161),(602,17614380564832148089224198570364862484),(603,178283314962404378008220729348),(605,83021651173429),(606,77380144655278989489971345),(608,88512363921416),(609,436900845800595473),(613,69521204589668203077492886),(616,77077913344507014826090704),(622,29139474259987),(624,270246217769164845),(626,17047404670),(627,55313042188794999574552649),(631,69826371108911),(635,508960089374457885),(637,1567305453124878364),(640,131951194325124),(642,126451421356105),(645,77380661281220387833036957),(648,10469515297),(653,2150158270771006118239077648244740),(655,15032918049),(659,999920078253678749),(660,69826370789401),(662,126451958226968),(664,1085494516071661704),(681,31435871654544505531842596),(684,12282151047),(685,140202833797310),(686,427877702889340951),(687,262473817100029646079260827668),(688,262471096758663081733174534164),(689,46731391868950),(690,262470492037476332790977060868),(691,23294801069580369896888795490537144192329010495520),(693,4685981958661636489263),(695,153825244086824919354070533238271919956014),(700,38387859393793699971702821),(701,1035933475532513344),(708,3800421137436625084476),(709,292763115857354777),(716,4685941425712012869679),(717,52231030382612),(718,4685981958661636603942),(723,8781695141207319584934),(724,119988322814696793961603095),(726,9408924949018198687901),(730,633902377658519807837898088501),(736,7084252339174329466900),(749,126457259958377),(753,4132561619849797025836),(754,1639371844329504812),(755,4021840609816753848364),(758,77380144830927622167199917),(759,140200686117036),(770,262462633392364954807754260502),(771,463926292795432998),(775,1080925486777049109),(779,46731190542358),(780,633902377990588229915770339516),(781,1148538315999994006),(787,5704802357),(796,968374535534575763),(797,1148544913673740489),(801,262463238002884740209696759812),(816,1787965337627713540),(825,14362574876),(826,1751958533525987372),(843,32040076413534073967386652),(844,1751936540138848260),(845,32040113270980228684161049),(846,1751958533056086060),(847,1787965337157812228),(849,1823994134176776196),(850,1842008532686258180),(854,3252489),(855,3318025),(856,3350793),(857,172881721430971722680908198335741566500908),(858,3318029),(859,140203236532431),(860,32038674285319895036256262),(861,1966243),(862,3318043),(863,1753112),(865,131956026753228),(866,3252517),(870,3252519),(872,3350823),(873,1769972931565568044),(874,14352044320389790793794),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(883,32038895677780574146494492),(885,3350845),(888,262473817284528615862038634516),(889,3252549),(890,3318085),(893,3252551),(894,3318087),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,14362787894),(900,3318097),(901,3318109),(903,572019279445303313),(907,117660629925952),(916,2990429),(919,2507465037663466052457592222677368789153791754261701763097),(932,77380661375804228559888585),(933,999917328065290387),(934,54429382639636),(940,468430990793498671),(943,8052379083746471807875246555832326),(950,1153061707843297487),(954,117572721907934708323794988),(979,3837377681477190885412),(982,1144000075715584033),(984,1085495068646285488),(988,2398355985746165424149),(989,2150098845719558045365482201071620),(991,132504910045341),(993,77380661380294082680864925),(997,436900846203641888),(998,119860593524856),(999,35735805788168),(1006,47833118335026),(1014,436895897461628957),(1018,131956228079773),(1020,2150187977402386592745276683116550),(1022,572008835024666671),(1023,4169450606597887270960),(1024,477434892520071193),(1028,9408920467961378693321),(1030,1416262035549779929676059178658915905859698741),(1031,70126220946838673564442760),(1034,32989040254996),(1042,3136275291041106698257),(1047,69823350931488),(1055,508942496181723153),(1060,292763116058705949),(1062,4169459613798752854093),(1066,6530656369331193782345),(1067,131948912115776),(1069,47833118335029),(1070,414377898989232148),(1072,508942496181780497),(1102,262472305979671133941301526556),(1104,4685981958111478079561),(1113,30240126771225),(1115,1567305453124837404),(1134,8855473083358559150134),(1135,9445881515601101832366),(1137,69825297276990),(1138,1085491220153868433),(1139,53332152991769),(1140,382838957635182617),(1141,382838957366747161),(1142,9445656305929161031837),(1143,382835107532316694),(1145,314470925970268385673990357028),(1146,382841706145816605),(1147,572024230469492798),(1148,3578961118363446878225),(1149,34088551882774),(1151,1153061708313092311),(1152,122105677222655503794348064),(1154,495453140528439366),(1156,1040455223679312073),(1158,141295700869184),(1161,262471399174598938578800623644),(1162,459414445824065560),(1163,1040450275608436886),(1165,1080990367828877417),(1166,572024229194113079),(1168,30240126828564),(1169,262470492037476332793191841836),(1170,77380660763244850986926102),(1174,1080963974248079414),(1175,572019281996005438),(1177,1153054009516851357),(1178,131949516365848),(1179,15033172055),(1180,1148522920622260386),(1184,105007722922001),(1188,67623522172948),(1190,8523538487),(1192,869295344940531874),(1193,72846340961476933524832328),(1194,40133852315665),(1197,69823350833184),(1199,1144024264971591785),(1200,32989040255012),(1201,262473514794756239832910438404),(1203,468429893160902701),(1205,468430989786751023),(1206,34088551882790),(1207,103915527094429),(1209,571992890495377446),(1211,90713266470932),(1212,900825484295184448),(1213,819287),(1214,508960090381426720),(1215,1753188),(1226,900819986737045558),(1227,1148538315932745878),(1229,382836208453320729),(1234,4169459613798215843917),(1235,75318694191124),(1236,30238717452308),(1238,382835108740366361),(1239,382836208453287961),(1241,436895896790540313),(1243,436895898602283028),(1245,69825297104947),(1246,436900846605959197),(1249,30239925518361),(1250,1040437078246555702),(1253,30240126844950),(1254,140203706294487),(1255,238708374114467845),(1257,53332153073729),(1259,382843356084346909),(1260,35737819324454),(1262,53332488675393),(1263,69825498677280),(1264,144128933447737351),(1265,67625669918740),(1266,140203907621071),(1268,9445818464106941358256),(1270,572013783363952665),(1272,4058752127208035762198),(1276,1013430327178879174),(1277,972895730301067411),(1278,968374535333118072),(1284,1013429776952729720),(1285,314470321470415540720478142508),(1286,32039928803546089866297350),(1292,127004733988935),(1293,12282282007),(1295,1085473625350619296),(1296,127006345191599),(1300,1000293939306801620495058313269),(1302,508962288800735305),(1303,508942496047505425),(1304,109959283875945),(1305,572024230267854903),(1306,131404391702703),(1307,140754602614959),(1308,495453140528439334),(1310,100616455241791),(1314,1148518521837469846),(1315,544992186539229222),(1316,14905446628856040955950),(1317,106115557081250),(1318,32039670540121858879045636),(1319,900819989153259574),(1320,109959283810388),(1321,131949516365908),(1327,140203907670206),(1329,67128163885980343808785914185186852868),(1332,4169401060404647960601),(1335,4169432588350818648072),(1336,382843355748802580),(1337,69825498669118),(1338,123314603042287727034376258),(1339,3837386691974577856580),(1340,53332421550112),(1344,4058752127207096115207),(1345,32946918338680239438708780),(1346,9408924967160811716770),(1347,34088551653395),(1351,572010485097168925),(1352,572010485097603104),(1353,46731391868947),(1355,50583239565331),(1358,69826371133495),(1360,454892702778163205),(1361,1080933736537448515),(1362,572019281996062790),(1363,981897982156210240),(1364,69822679752751),(1366,140202632290494),(1367,508960089911697440),(1368,34088551858201),(1371,69825296998447),(1376,6107619353),(1379,9408924972660920164514),(1381,463924093772177433),(1383,1153061707239137463),(1387,468430992672219143),(1389,262473817100029646078455365636),(1390,3837386691975785865248),(1396,8523702366),(1397,69825297129531),(1399,141295700803648),(1402,1071984270166909129),(1404,468430992873545735),(1407,105007723020313),(1409,32038895664264827462058000),(1410,905303798645293176),(1411,35737349513248),(1413,69826370846779),(1414,69826572460049),(1416,8043748802220925706402),(1417,21103725760612433203570904073253535788),(1418,1148550411634417830),(1419,1085495069048758447),(1423,9445881505702342918306),(1424,21103644601263457654040081686669410348),(1431,572010484426465345),(1433,122408425186410819356295234),(1434,119688342092277903713206338),(1437,69826370822199),(1439,3984965149814424215629),(1443,807170154911494033511581073480),(1446,69826371133505),(1448,3837359659931050475552),(1449,4362461201),(1450,3837386693622905561120),(1451,549493036985049138),(1453,807209142769176605302465347656),(1454,463906499438460975),(1455,3837386691972967055367),(1456,144296838723706290810476723457673614475268),(1457,468430992672694351),(1462,292766964148019217),(1463,53331683303456),(1464,175654130839355399),(1467,77378188899537875133767748),(1474,572010483352510493),(1476,140203706032318),(1477,508960090515644448),(1478,4169450606599229415441),(1479,508963389319012425),(1480,869299743725289634),(1482,572019281593180192),(1489,3837377684775725768740),(1491,4169432575156343218193),(1494,454914145604149268),(1499,67),(1500,53327991848980),(1501,53330005139476),(1502,29140346839060),(1503,436878302859436054),(1504,436884899660742676),(1506,62128917299217),(1508,77380144799411771899830473),(1513,11953981098307493601284),(1515,382841706145816601),(1517,72846340934459736156848304),(1519,69823350931481),(1520,35737819324441),(1521,572010484694491161),(1522,34088551882777),(1524,69822679785497),(1526,53330676473904),(1528,292763116192899092),(1529,508960090515251217),(1533,572019281996005467),(1537,123709756727450),(1538,571992890830938160),(1540,571992890495352854),(1541,571992890495377430),(1544,72845344589573134576918664),(1546,77380661380308926490812592),(1552,69823350874141),(1553,15089914069593136472110),(1554,712771),(1557,4686017992406457950253),(1559,141303418437728),(1562,88859885128367218314625030),(1563,1085497267333898397),(1564,15089819494550180372486),(1566,6632662411320140293001569326694466),(1570,29139004497942),(1572,7121298999746992775313),(1573,69824827367449),(1578,35738289086493),(1584,69825498578969),(1586,140752253198397),(1593,140203706032311),(1595,123314344747336099095494722),(1596,32039153918684608174850087),(1599,463918595274121235),(1603,495452590638293065),(1604,292763115857379348),(1605,1148547662117085341),(1606,1324087980348203017),(1608,4169432590551519699012),(1609,3136252770842604445716),(1610,131954818097257),(1612,1148541614467629206),(1613,508963937866604583),(1618,69825297080375),(1619,328780366661976081),(1620,328798508603834385),(1624,4464566973385440542788),(1625,67792777977971358333020945953740931138),(1627,47833118089224),(1628,53332622811168),(1630,30830043577577798159613956),(1631,1035927977974374454),(1632,262471399174598936929398964252),(1637,2150158272886700134584118252052486),(1638,21763099804354644795244548),(1639,454899300049461268),(1640,4169459613798484222000),(1642,9445818464106941358281),(1644,121509860581400),(1650,85765463941141),(1651,2576121063724932449364843182899244),(1652,247607957346947703477347958790),(1654,47833118089236),(1655,13503521126143398363185),(1656,262470492295739760873408970758),(1659,540478690032164884),(1661,382835107062530056),(1663,130857454854183),(1664,140202632290487),(1665,508960090381033489),(1669,69823350833177),(1673,7342313103625336520777),(1674,55313890842610679671480414),(1675,2150175606465360032561454028734468),(1676,572008833883758630),(1680,436884902143983641),(1681,106115154411670),(1682,97311141642272),(1685,4169432591651031146543),(1687,53332622876701),(1689,69825297096763),(1690,8053596193),(1692,1639370194458222636),(1694,1783483730917580844),(1695,508942495712141344),(1699,141303418191936),(1701,1148539957481570358),(1707,1157525167309324342),(1708,1148544913673797807),(1710,14905446628856175190060),(1713,2292169807571370293487072987627524),(1715,4169459613796068098093),(1717,32038895677780574146437148),(1719,21763099898931336951439364),(1720,30830043577577798159638532),(1727,88859885128367218314625047),(1729,123151745458197),(1730,468430992873914404),(1731,131948912222229),(1732,10469679125),(1735,9445602264932790157474),(1745,79169199546392),(1750,572024230469156911),(1751,3837386693624248025165),(1755,4685981960860726591535),(1760,1044962120431878255),(1762,31435871780652443064893447),(1767,5192893615759762727196541350101168),(1770,3579060210200169848857),(1773,436884902144081945),(1775,508960088569397265),(1776,1010193228122389529720215117890),(1777,88255274473445787856699396),(1779,2150173129678587115110931150110740),(1782,14905446628855839555601),(1783,572019281996005441),(1784,32038895686789422668619804),(1785,77378373745326066140283042),(1794,508963937866588197),(1796,131949449257033),(1798,1080987063992262752),(1800,1148544911526043810),(1801,6752255964253524303897),(1804,123709889871900),(1807,2150185501824502583400235148558340),(1809,17046528094),(1811,819740900598399009),(1812,292768064196550681),(1818,6845816856),(1819,8855337975369738035254),(1820,1080990362527146008),(1821,900825486711398464),(1823,1035937873579024408),(1825,141303418388544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc08cc6830595 0x4c45388731006 0x143400c40138142 0x156c1828e290f26) (w 0x3262050c76f0d0a 0x52e1ca812701ee 0x2734286843d0ad9 0x8ae29d8685071a)) (q (w 0x1d5c3bf883f1171 0xc142ee81a906a2 0x1aec2ad82d30456 0x52c48242cb8026) (w 0xd1c17687650f42 0x273418285f30a22 0x246c1658d890ab6 0x14441ff42cb8026))) (q (q (w 0xb2c04d87810f46 0x189c00980fd0782 0xc142f981e08597 0x1a142ad89cd0a1a) (w 0x78648d82b70a76 0x7a40a8816d0369 0x1d943d48921102a 0x2d740f08d890f4a)) (q (w 0x6d648d88f5053e 0x6d40f0c09b0f45 0x6d600982cb11ea 0x896342850d0449) (w 0xf4411281990ce5 0x134c3bd889b104a 0x189c00980fd036a 0x17741a8825a836b)))) (q (q (q (w 0x45a112c53b05a6 0x96c1f1814b059e 0x1c141f781810d9a 0x13ac27c84f10ada) (w 0x10f4112879501c6 0x1a141c689cd084e 0x14ec41e86270d76 0x9043b880e91076)) (q (w 0x38e48d8013036a 0x1e643a781a90455 0x20c43bb8e29107e 0x21c42ad830510fa) (w 0x38e00980e301fa 0xa08bc18d03b1 0x27436140e381c6 0x14602880bf011e))) (q (q (w 0x144243847b0d85 0x156c14c845880a3 0x156a04ec685071a 0x52e3bc80bf95fe) (w 0x6040d488610ea1 0x1e6c2ad822b060a 0xc447814b05da 0x52e00980e31066)) (q (w 0x33a46bf81c700f5 0x1954328821b055e 0x4340898589148a 0x64440c892501ee) (w 0x220c1ce884b0d0a 0x246c44486bb00f7 0x17e435c410d90de 0x25ec0898c870c0e))))) (q (q (q (q (w 0xb9c3428191124a 0x222c48d810d05d6 0x21bc441839d111e 0x20cc0a580031112) (w 0x1d92071c01301c6 0x17ac18282d318aa 0x436006815f0ab6 0x1a640358ad719f5)) (q (w 0x194c15181cb0d82 0x3a420582b1056a 0x86c3138365021a 0x3152086c00d02be) (w 0x26c2ad87a3060a 0x17a4007410d821a 0x1d944f282d30a16 0x43405088f511d6))) (q (q (w 0x3400980e30d12 0x43600985db045a 0x21c435f840b12fd 0x198a086c0fd021a) (w 0x1a2401985eb002a 0x8641708c028297 0x2640a58611001e 0x6d62ad89cd0066)) (q (w 0xb9400680e30026 0x2c7c38341d9821a 0x2642f58191005e 0xb940ec8871075e) (w 0x3f40718689021a 0xbe001800d0026 0x57c05f82e50295 0x38c40c87790f82)))) (q (q (q (w 0x1de205fc013005e 0xbc44580bf022e 0xb9c12486b8817f 0x44c643860705d6) (w 0xc492897b00f6 0xe742db888b0f82 0x220c08a86891106 0x436081892480f7)) (q (w 0x27c4104852f06cd 0x40c0c682c11582 0x44e63f839d0b6e 0x21bc44480bf00f5) (w 0x4e00980e3005e 0x1dc441982290005 0x4e07180131076 0x1a1c12e82ff0c31))) (q (q (w 0xdbc0d8402f865a 0x11942218359005e 0x1a1c12b407b8d76 0x1ec3c340bf8efa) (w 0x1ee00186270886 0xbc2898d2f0f31 0xf0405f807b1a02 0x1ee258801305ea)) (q (w 0x2edc109816902d5 0x266c30b8604817f 0x22a43be88eb0202 0x110a05fc29f017e) (w 0x2fc00140e38426 0x4042b140bf8676 0x2fc4398777031e 0x55c43b40bf9236)))))) (q (q (q (q (q (w 0x2edc05f88a7117e 0x17203dc01300f6 0x1a2c3b780bf8072 0x12c41e08801001a) (w 0x1dfc3df819c822b 0x16dc3458033001e 0x52e1e780031366 0x2edc0a588bf02ad)) (q (w 0x26a440b4115822a 0xc074818f00ba 0x3408a87770072 0x4c03d84d50d16) (w 0x22940a8881c822b 0x16dc01c800300ba 0x1f1445388730efa 0x4c03d868b022a))) (q (q (w 0xb3c516829680bb 0x96c0f5818305ae 0xe3411284270f26 0x3429d833b104e) (w 0x2b3c24884b10782 0xc143868d0a76 0xa2c009805d00aa 0x6d203dc05d0026)) (q (w 0x17403d800d0072 0x7c49040398026 0x7e0148a6f0042 0x2e2c02ec5131559) (w 0x2214009832d031e 0xe43bc888f10de 0x2e2c182805c80f7 0x206414f818f1562)))) (q (q (q (w 0x4c447877900f6 0x17601c886f110a 0x1ee34587c1017d 0x19f409d8541001d) (w 0x4ac1828ce500ca 0x4045588bbb0ea2 0x1de41e7818f0966 0x1ec40c829f09aa)) (q (w 0x21bc009805d0d16 0xaec0018039110a 0xe601c80130676 0x246c087889b05a1) (w 0x246c08788950072 0x3f4044405d8072 0xcec02e861f00f7 0x1e6a02ec0390026))) (q (q (w 0x239c3bc41158312 0x22244418885073a 0x17601c805d10de 0x1a409dc0fd0575) (w 0xe4009833b00ba 0x142c3e1800e8027 0x2dba01cc6830066 0x7b41a6405d88aa)) (q (w 0x240418983090ade 0x189c557805d0e06 0x37b4666414b94f2 0x322407f80e70d46) (w 0x7a44778a93025a 0x52c3c38d8702a3 0xf0428f81578c4e 0x19820afc4b1077a))))) (q (q (q (q (w 0x4b4382816981ce 0x63c53c805d155e 0x1dc4074862706ee 0x4c0af884102d7) (w 0x33320afc4b10782 0x39c0218643107e 0x4b40938c891526 0x360c3be86270a3e)) (q (w 0xef40af8837115a 0x57e25883c10026 0x198c29f85eb163d 0x1a0c0198cd9001e) (w 0x6763b7845f0b5a 0x19846668b530dad 0x39c0daca9301fe 0x674074815083b3))) (q (q (w 0x189c25883c1001a 0x32240f481d882a3 0x36243b285c1025a 0x12c41e0851f02a2) (w 0x5461de87ed0c4e 0x2bbc01f8087002d 0x544409861f0cca 0x57c08c84b10782)) (q (w 0x141c19a40178026 0x117c2d6800f0a7e 0x76201fc6830066 0x3a464481e90c4e) (w 0x3a4043c12d024e 0xf0429681a302a3 0x5420afc57b0962 0x20dc3be819d831a)))) (q (q (q (w 0xef41e0801702be 0x55a00bc4b10026 0x31dc56d4157832a 0x378c2b98b5f15ba) (w 0x55a0afcbb7053e 0x34fc46141578f06 0x57e64486d702be 0x57c2e88b8d1191)) (q (w 0x3ec14486c10d4a 0x49c25b83790086 0x3a412981e9025a 0x57e5db81570346) (w 0x340ecc0390ec9 0xef40af88f5056e 0x174c5a388be83d7 0x9fc1a58d5d07da))) (q (q (w 0x1a8c6f182650dfe 0x3ec36081fd0d4a 0xde40e080650086 0x266c09681271912) (w 0x7ac0d180e904a6 0x12c41de815f083e 0x38e20afcbb7053e 0x23d415b800d03b2)) (q (w 0x22fc6ae41d982be 0x378c13285af0696 0x19436086a303fa 0xde40e0810501f6) (w 0x266c4778c89025a 0x7640d180e904a6 0x2edc14f815f0b56 0x49a0afc013023a))))))) (q (q (q (q (q (q (w 0x1df20eccbb70b52 0x5c0af883717c2 0x57e0198014802f 0x202429d86891792) (w 0x1da00bc013002e 0xad4093802101fe 0x11c2a941eb825a 0x118c09581cb191a)) (q (w 0x36407286a30cc2 0x1ab436286cd03d6 0x8fc1848d3d0db6 0x376c06f8a2f04de) (w 0x223c2d98013077a 0x222c0d1884b1112 0x7ae3a68c348397 0x1b3437d8021074e))) (q (q (w 0x82607f8d3d0c86 0x841d386cd03d5 0x9a466686fd0dae 0x8246908ddf1202) (w 0x4b409380f901fe 0x68c02e82e705d6 0x146409841eb8b66 0x4ac020817f02ee)) (q (w 0x240435e86a301fe 0x151c26f817882ff 0x10469c862f03de 0x1a7c392812b059e) (w 0x34f433a86430ace 0x16cc182833d0626 0x364072817f0346 0x72c17582e703d6)))) (q (q (q (w 0x223c2588013077a 0x68c425888907fe 0x20cc44287791116 0x9bc1f0417f802e) (w 0x376c06f8815060e 0x68c1298d3f053e 0x1b5c06c81d88397 0x72c17582e716c2)) (q (w 0x5fc14f8d3f04a6 0x222c44787790346 0x221444488331096 0xfc40c417f802e) (w 0x212c1ff879b001a 0xe20e5c88b0346 0xffc3cd81cb056e 0x222c00687790346))) (q (q (w 0x22140bf88331096 0x27201cc0170026 0x4c4198039099e 0x386405c409d802e) (w 0x20cc009809d05da 0x134200bc039002e 0x133c00b848b02be 0x52a00bc0130072)) (q (w 0x27644d8039832a 0x12320afc89f021e 0x1dea0bfc49f0b66 0x28dc46f41cb833a) (w 0x4c1de81ca83d7 0x90400b80fd1136 0x10240ea41cb802e 0x222c44489d313ba))))) (q (q (q (q (w 0x20cc44287791106 0x34f20f7c0170396 0x2d4c524834716da 0x364666869f0d46) (w 0x40c6768cb7092a 0x222c08683a5031a 0x1de41de86851096 0x20cc44188890026)) (q (w 0x54c0f780170396 0x30d200bc1cb1112 0x40e2b982cf074e 0x324200bc0170005) (w 0x1a6c3d1410d8702 0x17453c85648397 0x4340f7c18f11de 0x207c3b7827f05ae))) (q (q (w 0x8265db8823103a 0x1c1433c86fb16b5 0x2f1402e8a790a26 0x20c21f42258326) (w 0xcbc04688ed0d86 0x69c1b085ef0652 0xbfc34386bb051e 0x15cc08682248457)) (q (w 0x26cc3c1877f0e82 0x18c34382f70456 0x89608384b1077a 0x89611289b30f01) (w 0x22a419d81010c09 0x1df440a89210457 0xa7c0a182251b06 0x15cc5af8226844b)))) (q (q (q (w 0x1d943c1877f09ea 0x2edc5dd8227853e 0x1e02116cd89020e 0x2edc11688bf0396) (w 0x1e7c459877c8397 0x41c10482250396 0x4c1de801700c6 0x237421141cb976e)) (q (w 0x8b64d9877a844b 0x5fc0e58225021e 0x110444a417f8396 0x18c0e5817f114e) (w 0x5fe00983bd002e 0x1a3407e874900d1 0x1a600b801302fe 0x7ba0bfc28f1891))) (q (q (w 0x72e557812d01ce 0x2b7468b4225831e 0x3fc2b986f105ae 0x8fe0c78bb91526) (w 0x7ae196868703d5 0x1a60018069002e 0xa7c558817b1775 0x6ec0e181c702f7)) (q (w 0x222c14f8d2b16be 0x1de444385731096 0x5c03185b3110a 0x1a44448013077a) (w 0x6ec0f588188377 0xcec15d8069002e 0x1a6001801700d2 0x10c40c78cb903a9)))))) (q (q (q (q (q (w 0x13da0ddc8851116 0xf5c4cb41d58336 0x3dc00780970c36 0x25b447d85ed03a6) (w 0xbfc1ae83050bde 0x1a2c20f8291182a 0x1e04296822683d7 0x1dbc5db81eb0efa)) (q (w 0x1ec00b80690026 0x5c034861f0676 0x32fc11f881e83d7 0x208c41080e9176e) (w 0x2c0694227903a 0x1efc00782510126 0x12c4006868b0676 0x107c1488c150017))) (q (q (w 0xa7c0a1822b0d16 0x24e47580e91242 0x26cc3cf81010c2d 0x1a400982270126) (w 0xcec03d81eb002e 0x1ee034861f002e 0x1a4345800d017d 0x4203dc01700f6)) (q (w 0x4c03d81ad005a 0x4600b80690d16 0x63c093800b19c9 0xa4460a87790202) (w 0x1a43458013083e 0x444428819002e 0x220c0dd87788017 0xaec00888890016)))) (q (q (q (w 0x2fc00880170676 0x5c034868b001a 0x444418400b8006 0xe2008c3570296) (w 0x42c066401386ae 0x1aac00380dd0936 0x58c0c9804700ea 0x5b42328cb114de)) (q (w 0x4c41889791072 0x461ab829f0022 0x210445c81950289 0x461ab801110fa) (w 0x3b43f684f50775 0x1d4228839a8027 0x32f437f86a91936 0x23ec08586a50d32))) (q (q (w 0x276418782d5038a 0x4c008401785ae 0x209c01c881c8023 0x11e41188130027) (w 0x8f41d983dd0ff1 0x6541878bed013e 0x3254008406993b2 0x463be8047176e)) (q (w 0x11e64a8357022d 0xbd4023811d106d 0x38dc21140118022 0x127c07e809c808f) (w 0x21042df871680eb 0xe43c3407b9062 0x1df415b84b10782 0xe2049c0110ee2))))) (q (q (q (q (w 0xe615b84b10782 0x1bc1bd8b51052d 0x10c01c887d1172 0x68c096812701ce) (w 0x3a415b84b10782 0x112c14a4039992a 0x126427e889d0e32 0x85c08684af0936)) (q (w 0x22b4452827f06f6 0x384c313803910e6 0xf0400581e5192a 0xe607482b70962) (w 0x20b44188443106d 0x12c41e080930072 0x57a008c011056e 0x1ec1938c95021e))) (q (q (w 0x5c3bf40118022 0x3f42c387770ede 0x2c3c38c95176e 0x32545eb80a0802f) (w 0x1dc200bc011002e 0x5c2ad83050606 0x5e008800b0a76 0x11c01cc19110e1)) (q (w 0x5e00880fd002e 0x135c0df82fd0c51 0x23b4169800f0bba 0x275c19885f30eca) (w 0x156c4e686b71ab2 0xf043bf837b0d0a 0x189c29d80fd056e 0x11e64a87770f0e)))) (q (q (q (w 0xa1400782610269 0xc0447681a9011a 0x24e40cb87a10eae 0x1adc6ac80d70662) (w 0x34342855b139a 0x3a46548e130a76 0x79464a800d008e 0x1ee00880170016)) (q (w 0x12bc2758685032d 0x325403d88b906f6 0x4400b804701d2 0x49a03dc00d0016) (w 0x634049c12d036a 0x21d416b8ccf013b 0x11c07481e900f6 0xadc1e0800d0c4e))) (q (q (w 0x4400b800b01fa 0x1ee13d8770808f 0x2c00b8011008e 0x35c11b877a802f) (w 0x225c1bd86850d6e 0x904438889f0b7e 0x2c00880fd002e 0xef40ab877c8023)) (q (w 0x4e4118012802f 0x11e032808307b1 0xcfc0ec84490dad 0x74c132896d061a) (w 0x70402381f903fa 0x4c47589210446 0x4e07482fb03d2 0x25b42dc88c91ab9)))))))) (q (q (q (q (q (q (q (w 0x39c0e986a302e2 0x4b40fc80fb020a 0x11c11181c1024e 0x383447589210346) (w 0x5c0748013125a 0xdcc17d8587176e 0x20da009c3b105f6 0x4c41e884102d6)) (q (w 0xc9a009c00b0022 0x1b5a00bc01300ea 0x5c120404783b2 0x213c04e40138026) (w 0x333c16b80fd1136 0x1dec074889703d2 0x2c008863b077a 0x18ec120801301fa))) (q (q (w 0x4600580110026 0x3c4f483f308fd 0x4e019868311fe 0x4400583fd0c12) (w 0x1d60f285a0802f 0xcc04888ff154d 0x182430f866515de 0x2c008800d002e)) (q (w 0x191c23e8060802f 0x144c0d287530526 0x225443886830cf2 0x2c1fe860901fa) (w 0x2c52019c0170022 0x74c58a406183ca 0xc14030881b12da 0xcc00580fd14be)))) (q (q (q (w 0x5c12080170022 0xff43048074802f 0xc2c07e80388067 0x19ec4a087528073) (w 0xe405d82650526 0xcc40d86890c12 0x4400b830b01fa 0x5c18582410016)) (q (w 0x8ca008c00b0022 0x5e008800b08e6 0x2c00b84731039 0x17cc42a40178022) (w 0x1a1c7088b8906ba 0x7c2328d628073 0x23ec0858061976e 0x246182896d0766))) (q (q (w 0x2763c38d871775 0x16fc2c380910071 0x340058011002e 0x1dda01cc017013a) (w 0x5e00b80391366 0x5c43986870b69 0x82200bc0110016 0x11cc1de8063125a)) (q (w 0xe60058011002e 0xd840d389b30e81 0xae42358265060a 0x17cc0e986290c56) (w 0x322c2ee8af50b4a 0xef403183b10fea 0x246343876d053e 0x2934491831f0765))))) (q (q (q (q (w 0x88c174844714f2 0x62407589b709ee 0x20543c1877f09ea 0x36244d987651242) (w 0xef40318e110122 0x26cc49a4063853e 0x2edc006803900c6 0x2c00b801105f6)) (q (w 0xa7c459822a802f 0x1df46c188eb1242 0x2c2398017103a 0x8b440d40178022) (w 0x2c07e889508e6 0x3a00bc0170022 0x182434588ff084a 0x5c1fe8ac68073))) (q (q (w 0x5e008800b001a 0x26542ee827f0afd 0x352c49680b90cc6 0xcec35b8e11002a) (w 0x343b7853b0d1a 0x6b4239868d04aa 0x1540058011002e 0x1dda008c011002e)) (q (w 0xa00bc7870b7e 0x2041c240118022 0x27a401c406380fa 0xa44345860907fa) (w 0x213450c83a88073 0x112c2be84dc8123 0x10d438c83cb0c52 0x330427f829d085e)))) (q (q (q (w 0x384c5c584d90122 0x7943bc81a314d2 0x221c425888b0016 0x223c437846514a6) (w 0x2062048c011110a 0x2c2c3809100d2 0x4441988851116 0xec417d837280d3)) (q (w 0x68c1b6800b00d2 0x20cc442888b0ef2 0x5f444140698022 0x1a6005801100d2) (w 0x10b2048c4730015 0x270c24a812b01b2 0x63c5dd8be50202 0x2c2c3809d853e))) (q (q (w 0x1a404888191096 0x1a600888850ef2 0x20ca048c00b0066 0x182400880390026) (w 0x4e005806907fa 0xa7c00987dd1105 0x4e00880911032 0x340098ac71065)) (q (w 0x44005806907fa 0x117422883ee8027 0x9a431484d70dba 0x23b41a585dd0d86) (w 0x86c3cd82e705a6 0x17cc5298e29068e 0x356418283311272 0x156c4e6886f031a)))))) (q (q (q (q (q (w 0x35c44180b90a76 0x1a1415d83750d6e 0x222c0058587001a 0x1de444780131096) (w 0x5d415d40398022 0x4401c88190026 0x216c03a88188073 0xff418588830c12)) (q (w 0xe434482551066 0xc008800b0026 0x460c388488017 0x195a009c07b1025) (w 0x2f0201cc2a70936 0x68c14f8b5d02de 0x1e403f850080d3 0x1a8c524803480eb))) (q (q (w 0x4b407f80f900e2 0xd4a03ccc89024e 0x1ee644812701f2 0x49c09680ff00e2) (w 0x2054173806880ff 0x182034c1a304a6 0x246543896d0766 0x1e5204fc06503e5)) (q (w 0x2e42050c1950312 0x2f40bf80c10462 0x149444940bb851e 0x2fe1998892817b) (w 0x2c3c58b950f0d 0x38c44940cd8eee 0x3340b9800b10d6 0xf61e2803c81a7)))) (q (q (q (w 0x38a06bc555089e 0x334069888f10c6 0x21f407481ca81a7 0x34c109886f108e) (w 0x2c3c540cd819a 0x2204052879881a7 0x149406940a590de 0xce455b834a81c7)) (q (w 0x3712075c7031642 0x193c32980370742 0x30e4253821d055e 0x3ac1758c89069a) (w 0x1c0c39a83ef0aa2 0x1bc5488555089e 0x24846b58814806f 0xc141bd82f281d7))) (q (q (w 0x30dc25e85dd0efe 0x1dc43a0869105fe 0x154423384eb006e 0x2c0718e230aaa) (w 0x34c3b980cd0c3e 0x1a7c0628de2806f 0xde01b8778818b 0x189c00588d10885)) (q (w 0x149471180d68203 0x1c4035810101af 0x2c074806f025a 0x2c01b80bd0203) (w 0x2c0918892817b 0x2062082c84b1116 0x69c0068be9143e 0x130c3a881051066))))) (q (q (q (q (w 0xdc0808893017a 0x20c201bc0cd0016 0x205c1c480d10e5e 0x293407d86f3095a) (w 0x1ac43528b351666 0x211c2ab840309e6 0x220429080e910f2 0x2f42a38560817b)) (q (w 0x3a444088790a42 0x211c09140bd91de 0x3ee005888110f2 0x76425b84570e09) (w 0x3ec41880d1102e 0x10c05e8cb90aaa 0x3a4477812d01ce 0x21e44408a910eee))) (q (q (w 0x2c01b886f108e 0x1d9201bc0cd0c3e 0x2f601b80e3137a 0x2fc506844f0aad) (w 0x1ac03780d711a2 0x2f4672812d00e2 0xdaa037c0370016 0x33945df812d00e2)) (q (w 0x222c425879b0ef2 0xdc005806f1126 0xde0058037014a 0x175c2e98a330781) (w 0x2960ca803680df 0x2054490822305e1 0x19c205ec6eb0876 0x3aa05fc321049a)))) (q (q (q (w 0x34641d9810b0912 0xc8c0ae824d0bfe 0x2f463b8ca5153a 0xecc66540bd994a) (w 0x116c19180eb14e6 0x153465280bf019b 0x5fc0dc40d78a4a 0x38e3b8876f0422)) (q (w 0x152c2a482ff017a 0x1dc43c187730286 0xbfc06b80e281d7 0x1e0c3b880eb0366) (w 0x50c01b80d3014a 0x23a206bc7770ee6 0x63c06b40eb9a66 0x78c0f840d7806e))) (q (q (w 0x23dc064806081f7 0xc4432d82e7054a 0xa7c60489730096 0x18606b87788097) (w 0x2cec18d85f50121 0xdc0c780608193 0x35e0ef8a4a80c3 0x1494080c00b0f59)) (q (w 0x1e1a086c03700c2 0x340c080a1143e 0x389c1af854d08ca 0x1ddc01b8061021a) (w 0x2f2050c037031e 0x51c2a585490f4a 0x4040528bb70852 0x2f601b80610142))))))) (q (q (q (q (q (q (w 0x15343cc844f0199 0x388c04a8ca5017e 0x2f45db800b021a 0x18405080a50202) (w 0xdc0308115006e 0x12c41e08122806f 0x7d2030c0d30ee6 0x79429880958062)) (q (w 0x5c71f811b0522 0x1843b8876f0422 0xda030c0370b56 0x7942ed40a1949e) (w 0x3a409380f70592 0xdc03080a1031e 0x286005895e80c3 0xc8c2f98cff1a31))) (q (q (w 0x16ac052c525153a 0x18401b80d31c7e 0xdc2030c0611366 0x4144198291012a) (w 0x206204ac1e5076e 0x223c4448095014a 0x224c43785bf0b6e 0x2c01b85ab00c2)) (q (w 0x18625086e6806f 0x248a04aca3d1375 0xaca052ca0b09de 0x339a05ec2b11be2) (w 0x68c242834705d6 0x34e0d18554819b 0x34a080c1a30535 0xf04080852308aa)))) (q (q (q (w 0x41643384b1056e 0x4360f68c230699 0x4460d1845514ea 0x34c291810d18ed) (w 0x41418483130222 0xf0427984ed0346 0x1e2443384b1056e 0x13b414d410591aa)) (q (w 0x65402e410d89e6 0xc3c0ca810c822b 0x2edc41488cd022a 0xac4b14105820a) (w 0x41608288d48057 0x1e22086c5210ff9 0x22ea08ac8291366 0x2ccc3e5411d8816))) (q (q (w 0xd1c1758a491246 0x219c4668317090a 0x33bc338413581d2 0x187c29280cd0696) (w 0x236409a831501d2 0x1c0c39a8115007e 0x13cc08288cd10ce 0xc54086800d09da)) (q (w 0x45401f88d9026a 0x13b4279810510fe 0x7fc05240cd801a 0x3360668788814b) (w 0x29c415a8ccf0055 0xfc18b88d88057 0x4d60068115020a 0x31dc4918c230055))))) (q (q (q (q (w 0xae24284f309da 0xac2908b2f01a5 0xfc46c8867119a 0x3343c480e9077a) (w 0x3408a8105032a 0x7942f983628057 0x149405288c5169a 0x219c46684f309da)) (q (w 0x3a4242803f11b2 0xac086800d0f12 0x23640ca80cd026a 0x340828115007e) (w 0x13d4448402b9122 0x442015c02b0f56 0x115408083130612 0x26e04d88a6814b))) (q (q (w 0x16ac45d819710fd 0xbe421087b1027e 0x9643e689330bd2 0x336006868f027a) (w 0x7246088d35134d 0x1d8447281a90526 0x21fc3c480e9104a 0x34e3c480cd099e)) (q (w 0x1c2c27e849919ed 0x7241a384051452 0x233401588af0a26 0x21fc18b88d501d2) (w 0x113468989f88203 0x6a40428569001e 0x20943b081a9025e 0x50c43f81011176)))) (q (q (q (w 0x224406988d51a6a 0x13ac01588af0f12 0xafc3878760810b 0xc5c45784eb07d2) (w 0x43617d8af4820b 0x4142f985f5118a 0x34c46a8789010a 0x13ac01588af1122)) (q (w 0x144045801a810b 0x14603a81a9087e 0x22e061844b0259 0x144060808f001d) (w 0x30603a81a91412 0x135c17e89a51139 0x1c6c45b808b0182 0x9bc13482070dae))) (q (q (w 0x34d42428d0b04ca 0x14142fa88250ec2 0x50c43388cd118a 0x34c46a878901d2) (w 0x133c43f84eb1122 0x22e01588af010a 0xed43a58d2500a1 0x2407940518f9a)) (q (w 0xfc403a81410146 0x28240288267011e 0x260d481e51a6a 0x1c6c37c88b70265) (w 0x9bc13482070da6 0x38241bd8d0b05fa 0x233425884d71176 0x50c2c3887f10ce)))))) (q (q (q (q (q (w 0x22c46a80e9090a 0x1e240698085099e 0x2244275802b115e 0x24412876080a3) (w 0x26bc080882900a2 0x21fc0458d35062e 0x13ac0698085099e 0x22440a1802b115e)) (q (w 0xfc41440098f12 0x146006878917ae 0x21fc45d8e09032d 0x1443c480b90d0a) (w 0x22bc448800911b2 0x2362004c4eb0056 0x1e24176853b17be 0x96400740518f56))) (q (q (w 0x1443478439027a 0x13ac01588af0012 0x21fc176811c80a3 0x1e2402884cf1122) (w 0xac45780090f56 0x1e241768bde80a3 0x21fa042c0090f56 0xbb405c8891023a)) (q (w 0x1e24028808511b2 0x1eac01588af09d6 0xe840f340098012 0x26cc457402b8732) (w 0x3d40d380ba80a3 0x1554226846b0ec2 0x3446a8b8b10fe 0x1444148525031e)))) (q (q (q (w 0x224427a87ab05fe 0x1460048843115e 0x74413380811609 0x1e22042c00d03ca) (w 0x37cc414405180a2 0x83417f82911366 0x13ac0288e43001a 0x224427a87ab0f12)) (q (w 0x1460048843115e 0x20a2017c473005d 0x13d43d5802f1366 0x10ac542408b9086) (w 0x22c006820d0f7e 0x13d43d5805111b2 0x210c45784eb1122 0x20a2028c7890012))) (q (q (w 0x210c045c055005a 0x2eea004c0510012 0x1e243d5805181c2 0x91c64d824e811f) (w 0x23c45740a38642 0x2144be887e811f 0x1e243d5819b0012 0x22bc047882911aa)) (q (w 0x66c00489de810b 0x237a047c789115e 0x2434639832d146a 0x144414808f11b2) (w 0x1eac19d88af0f12 0x344a84051810a 0x22bc4d98890810b 0xe1a05dc789011f))))) (q (q (q (q (w 0xbc46c40c18012 0x1e2405d88290182 0x1eaa017c051115e 0x35c1ae40519166) (w 0x22ea061c00d0586 0x34e448887f175a 0xa340ef8b911b1d 0x107c247808306e2)) (q (w 0x6c4069800d0522 0x3419d8e43143e 0x1eac07080511052 0x146004802f0f12) (w 0x7344fe85590035 0x56c0aa82390c72 0x2e4410685eb02b2 0x2ec4148a1f06ba))) (q (q (w 0xa4419d82ff1c86 0xbe0068051005e 0x2abc2ab8a790149 0x2446a88910346) (w 0xbc4218867119a 0x12aa028c8af0f12 0x15441a388d90a26 0xbb40d18009170a)) (q (w 0x1e2401788430f56 0x22ba017c051115e 0xfc46c40a58182 0x340478829014a) (w 0xbe3c48051005e 0xba01fc04f0795 0x862028c8430116 0x344b7408b801a)))) (q (q (q (w 0x2960068a1e811f 0x2e4205dc00d1621 0x340de40c1801a 0x35e00681d081a7) (w 0x2242006c00d0841 0x1e24070800910ba 0x3ce02887ab05da 0x2444880e91759)) (q (w 0x2645d887f0f12 0x4f43d880bb17b5 0x20a205dc4cf0d1e 0x1d8207ac78917c2) (w 0xfa4080c49310c2 0x142082c8c50bea 0xbec08240f581ea 0x3cc0178009099e))) (q (q (w 0x133c080410580a2 0xec40f285a28203 0xfa42f985f5118a 0xc5c07a81050202) (w 0x143405c88d91a6a 0x3cc017800900a2 0x1434066405191aa 0x2444884cf0f12)) (q (w 0x2602880f3005e 0x2882017c2ad0f4d 0x79417d814f0656 0x26004813880a3) (w 0x2782031c06301ad 0x29c58140b98342 0x15f4314862f0bfa 0x1f400d40a78386))))))))) (q (q (q (q (q (q (q (q (w 0x3754458407d8102 0x2fa445840819126 0x1a7c01f82bc819b 0xc8436b82890896) (w 0xa7c06484650122 0x3942328245176e 0x2cc0db403f81b2 0xa7c12680a28167)) (q (w 0x224c01380b08147 0x23ac4b082b11106 0x28c05e4027853e 0x1194048803f0d36) (w 0x227c44d88830b7e 0xdc5db829f0166 0x228a01fc009077a 0xdc013803f0102))) (q (q (w 0x9e0668009077a 0x43c01fc0370ef5 0x9c00b877d0ef2 0xac2013c3bd0012) (w 0xecc07d40818f72 0xc4402589730146 0x1e0c3be878b08ca 0x9c5f080170f0e)) (q (w 0x5ea013c009077a 0x242db801f176e 0x9344b58cd08097 0x12a048c0090b6e) (w 0x242db89611c0a 0x5ea025c09108ca 0x7c048804b048a 0x2edc10a88d708ca)))) (q (q (q (w 0x241de85b70426 0x12e10f8d66803f 0x7e013801f0199 0x1df43c588a1007d) (w 0xef4013801f0f0e 0x1484335401f8012 0x27c09640278bf6 0x227a01fc2b30382)) (q (w 0x5cc1ba8091806e 0x228a04fc009077a 0xef40be80a3806e 0x27e04f88c70012) (w 0x5cc41384e70121 0x24600485b7077a 0x139400483bd006d 0x24600f809f0122))) (q (q (w 0x27e0f28a1b1889 0x2c60f28a1b024d 0x6a059c0e91109 0x3040e6808d00b2) (w 0xa3c03a817f03e6 0x2c40c0818b0eaa 0x27c3cf82ff0166 0x1660f2832704ce)) (q (w 0x36436b844b04e9 0x78c173826901ca 0xc5c417895b00fe 0x22c442988a9011b) (w 0x20744568059106e 0x20dc28f8091003e 0x7c40e88a700b2 0x14ac68a40598122))))) (q (q (q (q (w 0xf2c07b840f0056 0x2e9c4aa8ca70c52 0x242df846900e6 0x15ac110409f8bea) (w 0x166c3828b0b08ba 0x3454225852b0a66 0x311409680f701f2 0x17d400485bf01c2)) (q (w 0x1d404b40b1813e 0x10442e4874b03a6 0x24bc33680570a26 0x15e0bf83050182) (w 0x2c43cf82ff034e 0xc9c04f8755051e 0x16fc42988a9077a 0x22b42fa85870012))) (q (q (w 0xa3c02b4075906e 0x62c3cf875505fe 0xc9c03a81810306 0x242df83bd106e) (w 0x15e45685f50b0e 0x22b44548853011a 0x22c402c80570a3e 0x15e00f8091103a)) (q (w 0x7943b882110589 0x48c00f80570ede 0x1df43c187730f02 0x88200fc0570f16) (w 0x17d43c18b0d05ba 0x119400f856b0246 0x1e1c3c1877d0f16 0xef402b8773002e)))) (q (q (q (w 0x324c05b401f8012 0x97c37f405781c2 0x2c00f40598266 0x2fa4422401f8012) (w 0x381415a407580aa 0xdf436b4091848a 0x246074809101d6 0x14cc2958cf10265)) (q (w 0x198435286ff0122 0x49c016882b1526 0x4b4038806b0b7e 0x20ea048c00901d2) (w 0x117401e40138026 0x1ac038809108a2 0x7c15d80e9025a 0xf600f80750026))) (q (q (w 0x1fa048c08d1125 0xf601e809101d2 0x1e4a03ac075003d 0xa0402b85dd07ee) (w 0xef415d802d132a 0x1d400980090b7e 0xb44224013803e 0xf40c6801280af)) (q (w 0xf6313884a8027 0x213c04640138026 0x20d40c683eb106a 0x7c00988a307d6) (w 0x28cc02a883c8027 0x175c2e983c111a2 0x1fe1f5883480eb 0x4e00f80750025)))))) (q (q (q (q (q (w 0x25e1e08be911a1 0x298a048c0910575 0x3e407f80710772 0x27e0708c45025a) (w 0x4b403580710069 0x2ef42bc82b48163 0xac09640b38012 0x192c32c85930786)) (q (w 0x16fc2b5816108ba 0x2c2015c5f50012 0x27c048806101d2 0xae015808d0bea) (w 0x12c05980e90121 0x17d400485bf0056 0x242df8aa3003e 0x31e42ca402b8026))) (q (q (w 0x194c150808d8b26 0xbc2048c0610562 0xac404fc7030dd2 0x114422e864f0cb2) (w 0x244101856b02c2 0x245f485f50b7e 0x12e02580b28163 0x17d400485bf0162)) (q (w 0x2c407482ba8163 0x2a8c015818d0306 0x4c00485bf003e 0xae07488928027) (w 0x26a403d80571055 0x21ac096806b00e2 0xb441540578056 0x63442240b180aa)))) (q (q (q (w 0x7c00980570162 0x12e2fa804a8027 0x2400580970025 0x4c23a84968027) (w 0x2400583bd0012 0x15e02a83488027 0x104c27e87290bc9 0x9fc24c84af0afe)) (q (w 0x333c447821706f6 0x21040cc85451172 0x218c464801f00ae 0xef43078c950026) (w 0x1e2009c0090026 0x15e0c68d0b04c6 0x7c04bc0550921 0x19641fc40b38026))) (q (q (w 0xfec33640c98c9a 0x12bc06d889c819b 0xdec516849913ae 0x1dcc2a2877f042e) (w 0x1e1c3c183bd002e 0x1de4004800b0f16 0x4c00f80b30ee2 0x11743128b1281b7)) (q (w 0x9a4295853300b2 0x19bc32c880c80b3 0x3ae18b8009063a 0x1641a2820f005d) (w 0xdec18b81e301d6 0x36c06e80ed0efe 0x1dcc00f85450ef2 0x1dc43c183bd002e))))) (q (q (q (q (w 0x2c3c587870166 0x4c71a80090026 0x30840778de6805f 0x1b142998779018a) (w 0x1b5c497864d0cb2 0x30245408a330866 0x151414f8b5d0622 0x1dc41bf87830ee6)) (q (w 0xef400b801f012e 0x24005878b0bea 0x16601780130f0e 0x193c32981610119) (w 0x32447b40b38bea 0x2cc5f883171bde 0x1e0c3b985450096 0x5c04b877106fe))) (q (q (w 0x24005878b0bea 0x37842b540b38f0e 0x14cc0278c790d4a 0x78c229834f0a56) (w 0x37407783171bde 0x1dcc02c87790166 0x25c3b8837f0f06 0x2c3c585f5003e)) (q (w 0x1e1c1de8017005e 0x1de2027c0130012 0x193432c87031b5e 0xa7c5ae8a330db6) (w 0x17d41bf87830ee6 0x24005878b1856 0x1934254877880b3 0xe5c1df8011041e)))) (q (q (q (w 0x2342b5826302c2 0x15cc5528b8f00b2 0x1dc41bf804f1856 0x1dcc00f8545012e) (w 0x17d41de80170f06 0x1e1c004800b0f16 0x2262008c02f0026 0x4e00488a7006e)) (q (w 0x2444280371105 0x1d5401b8752802f 0xdc40d401f8012 0x241de8be9103a) (w 0x12bc13f8b76805f 0x13e15d89791072 0x642758995095d 0x2fa46ab881901d2))) (q (q (w 0x187c1de802f0a8a 0x224451402f8022 0x2c04e88b080b3 0x28c45840898012) (w 0x20aa051c0090016 0x2404480b38016 0x45c4224089976e 0x2cc004800b026e)) (q (w 0x24008802f0112 0x7d41db8030805f 0x7941fe829106e2 0xe4c04a89768063) (w 0x4b4093806501ee 0x3241c7408983ca 0x147c6858c890112 0x30840f4801f0526))))))) (q (q (q (q (q (q (w 0xc407488371952 0xf40098017006e 0xbc008861f077a 0x35444a40138012) (w 0x20ea009c3bd0026 0x7e0f0802d1842 0x3a405b82e5009d 0xe4a027c2bb12f2)) (q (w 0x193c03282b30382 0xb9c132838f025a 0x2f7c685818d05d6 0x22a044c61f1952) (w 0x17ac58b85350a4e 0xb9404c8663001e 0x13c04482e317be 0xc41de868f002a))) (q (q (w 0x441fe81e507a6 0x13e0178013003e 0x1e7428681971105 0x1fc709868f112e) (w 0x4c00f81e5009e 0x28a009c02f0022 0x2c463401f877a 0x224c0cb88bc809f)) (q (w 0x228c1e9868f002a 0x13c1fe803303ca 0x440178013003e 0x14a446840138012) (w 0x4c2e983c10016 0xef42ed40138012 0xdc44b401f8012 0x242de83bd114a)))) (q (q (q (w 0x14d4007402f8026 0x1d5c14988e507be 0x38ec70988250f42 0x293c0f2803107a6) (w 0x6bc3478a5117d2 0x242de85ab077a 0x4c008801f005e 0x241de80a0803f)) (q (w 0x4e1ba8013003e 0x30a00fc00b1089 0xdc06a402f8182 0x2fa41e083bd0012) (w 0x34c1f284ca8067 0x1cc0178755041a 0x3a4093812d01ee 0x2940c084d5002e))) (q (q (w 0x351c41b881d0522 0xef45f48033112a 0x5e00985870022 0x543c984270685) (w 0x3a400c84eb0a1a 0xef40168bb70576 0x1a3c00480130b6e 0x199403a8be90022)) (q (w 0xef41144019802e 0x5c00c82bb0012 0x28a00bc0130022 0x5c00f800b0162) (w 0x15a00bc009077a 0x5c03780090b6e 0xe2a00cc03d0026 0x1a8c22583a1059e))))) (q (q (q (q (w 0x202017c6d70dea 0xc4460483b30f76 0x364072829f0b32 0x16dc01786da8067) (w 0x98c192834a805f 0xb9c00485b7005e 0x3a4037818d17be 0x2f7a017c0d901ca)) (q (w 0x64017805785d6 0x3a44258013002e 0x106c2ca40198032 0x1a8c11e82430d8e) (w 0xa7c5ae83c8805f 0x2d54017834a80e7 0x1c403c864301f2 0x16dc093812d00d6))) (q (q (w 0x464458402f8012 0x634017406b8012 0xbc0c68c88805f 0x234200bc0170026) (w 0x6400b802f8016 0x2c43540178012 0x1e6005802a80e3 0x1c400b80898012)) (q (w 0x24da00bc0090032 0x242db810f0576 0x2430f8acb0226 0x4400b8c2513da) (w 0x25c3be40138026 0x1dec3b883bd006e 0x248200bc0090026 0xd2a00cc8150446)))) (q (q (q (w 0x7d455482931b46 0xb9c0e981c103e2 0x20544b989210766 0x1e041fe87830622) (w 0x4c005878b0022 0x1dcc09140718012 0x256005878b0f06 0x15fa050c0090026)) (q (w 0xdec3288a7118ca 0x543bc877f042e 0x7941e980130d1e 0x1df200ac01107fa) (w 0x1dbc00980150142 0x9ac009878100e2 0x1dec00483bd002e 0x333c3bf40158026))) (q (q (w 0x5600b80150026 0xc44605855d1239 0xf4c1d5800e80e3 0xab4038876f03ca) (w 0x15fc2c2808b0c96 0x26433185dd0bd6 0x1dfc1bd8053011e 0xb8c6c1868f0a1a)) (q (w 0xff41de8779006e 0x1e2c00a87810022 0x5c009877b0016 0x138460240158012) (w 0x9ac00a405385d6 0x38d400483bd0026 0x4244eb40158026 0x59c1a340718026)))))) (q (q (q (q (q (w 0x1b5c19c8aeb05b6 0xf1c1d0875f0d46 0x8ec32a864d018e 0x36bc078841314e2) (w 0x198c15582e5011e 0xdec5d185dd14ee 0x1dfc2b9835105ae 0x1a3c03887650a1a)) (q (w 0xef43bc80370efa 0x1e0c3b980110c3e 0x4c3bd800b0f16 0x2400a85b7002e) (w 0x70c1bd8d848023 0x4400987790efe 0x4600480150b6e 0x16dc008810f0ef1))) (q (q (w 0x460098009002a 0x2a3c3d082ff02fd 0x29cc3ab8305031e 0x2fcc139862f14ea) (w 0x1b7436d85e71666 0x3182009c6d30dc2 0x4e16e801308c2 0x207c00ac02d1149)) (q (w 0x2a44e78274802f 0x18a431582730156 0x1b4c37086d70bce 0x1a4c0d5822e80e3) (w 0x207440d8793024a 0x26c3d140a1902e 0x5e5f480168137 0x149427740138026)))) (q (q (q (w 0x4c052c5fd0147 0x29d43174013802e 0x15dc32b401783ae 0xa8417482b08153) (w 0x1b6c59981488157 0x66c0ea80ab0dba 0x3fc09340b781c2 0x71c01a818f0187)) (q (w 0xd605b86e7056a 0x2ba062c01305ba 0x19c05c84150092 0x5c13981a11a06) (w 0x1b8436e892314ea 0x1040bc40178da6 0xe1c07f812b09be 0x1a8c00b8517031e))) (q (q (w 0x36416e80178db6 0x4c2fd80c501ca 0xac41508034815f 0x9cc2bb862a806b) (w 0x330437186571a06 0x19ac28b8b3303ee 0x5c150865b055e 0x36407280e9109a)) (q (w 0x5e05b8061006a 0x9c5f982d90441 0x5c29084550802 0x75a00bc013015e) (w 0x2a8410589bb0a56 0x2a605482b2804f 0x16c1aa86531541 0x38405586d70306))))) (q (q (q (q (w 0xa8437382b480b7 0x4a2055caa1038e 0x19842038127014e 0x1b5c49181d70afe) (w 0xad432989bb0a56 0x2ac2fd86e70562 0x348c141803e815f 0x159420280a103ca)) (q (w 0x77201fc12701ee 0x142be80a9095e 0x11b413980770c5e 0x1b8c358870d0252) (w 0x1b5438085650316 0x2ac38183ef113a 0xbec2d340058566 0x7940168873112a))) (q (q (w 0xfc00284050142 0x196c337852b0156 0x17cc33280af0542 0x15fa002c5fb00b6) (w 0xfe49181d70ffe 0x11b427d80a70959 0x9cc01f83e709c6 0x30c09481650316)) (q (w 0x1c7c3708661056a 0x1b5c373869f0e26 0xa8415186dd0da6 0x199c05e86530caa) (w 0x16c05580050cd2 0x10409540058bf6 0x21ca01fc66102ee 0x1fc44a40418576)))) (q (q (q (w 0x3a4086804080ff 0x17cc02d809b000a 0x1fc008801317d2 0x166c3354005802e) (w 0x184158864f0cda 0xaec442404180b6 0x104050c0e900b7 0x160098017000a)) (q (w 0x193c37482f10561 0x10046d68a730e06 0x2cfc31440178406 0x146c04f40418bbe) (w 0x4c1588aa10a66 0x196433880410142 0x584192864f0c96 0x1410185fd014a))) (q (q (w 0x27405940058026 0x220413380628027 0x10623981e51146 0x18e00580b11161) (w 0x18c02780410025 0x1600880050012 0xd42d185f300c1 0xbec41c8be9138a)) (q (w 0x20d441d88310762 0xd6004801f016e 0xd601a80e91065 0xec4267814d0989) (w 0x20dc0528034813b 0x20d400f8831013a 0x2400880051076 0xc440e78972800b)))))))) (q (q (q (q (q (w 0x242402f880e806b 0x225c43a88a505f6 0xc5c0138660813f 0x49c0968065013e) (w 0x17ec24281990136 0x1d5c0418874804f 0x634013409f813e 0x19b40108948804f)) (q (w 0x49c09683170cc2 0x121436b8027031a 0x12405640278246 0x12613880670256) (w 0x23cc01f852b0261 0xc5c17382ad0dae 0x1a8c024809f17be 0x26c1cf86b50d7a))) (q (q (w 0x39406c81990246 0x11a013c18d004e 0x73c4b6403f890a 0x121440a803f067e) (w 0x160c00588bc807f 0x1ec01080230e9a 0x634004812d0186 0x2c4494021804e)) (q (w 0x9c03c80208047 0x63458340218012 0x44002802104d2 0x3445f48820800b) (w 0x199400880219076 0xc440b40278012 0x34440d40479062 0x2fa440c4049906a)))) (q (q (q (w 0x215c44188330062 0x9e00280270022 0x49c09681690dad 0x19e074818f05ba) (w 0x30c30180e71a2d 0xe1c54980a3025a 0x9c0748067031e 0x20ec0688820804f)) (q (w 0x20dc018881c80cf 0xa443478dce80f3 0x1e4267848b013a 0xff402383b100f3) (w 0x9c03f8be900ce 0x4442b80090cca 0x4c0314027800a 0x13c02c801f0062))) (q (q (w 0x440048857004e 0x1943e74013800a 0x183c484805f101e 0x21f444f88ad05f6) (w 0x1d5434780ce804f 0x7d4149874f0ea6 0x67c09089210382 0x2aa4289834b0302)) (q (w 0x74c1738035017e 0xc444b98c0b0102 0x21a018c011053e 0x6744374035831a) (w 0x2ec1b9881c80b3 0xec41fe8d0b04ca 0x23a02cc02700b2 0x1a3c04c8cd50c1a))))) (q (q (q (w 0x19c4289852680f7 0x17ac2f9860d0116 0xc5c13283af0c8e 0x1ec0078d0b17be) (w 0x794245868f12a6 0x1e7440d88950a1a 0xff4018805910e2 0x664091809b004e)) (q (w 0x9e00980050022 0x3332018c00b11ad 0x30c0fd830d11f2 0x224c074812d007e) (w 0x2c0d1803f84a6 0xdcc05940598012 0x22041d880590103 0x2402783fd0016))) (w 0xb3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,52),(2,2292174759936802091641568695255065),(3,1769950938648330244),(4,983093),(5,2089081),(6,16174760113),(7,14631420108),(8,598069),(9,2150192940346029961462072987713561),(10,106115153821792),(11,11601929382713600899002603049011064544725962031124),(12,30240126902292),(13,9798992004),(15,105561572974656),(16,42207654134853262965953393648254492697),(17,8456708180),(19,2576128494387925477576830213259289),(20,37936842579973),(21,1143983578141630485),(22,15101075639),(23,8456708203),(24,131949852041328),(25,21103644626026187005890031316419944469),(26,32039670490575114609041428),(27,968383879168401461),(28,549493036313665555),(29,876631),(30,548917),(31,23202743583872264454737594525016000855453091495961),(32,8523265057395665715272),(35,72846303995927337468690486),(36,628938221952939078589411229750),(37,38387564205356124308086804),(38,39034340671495),(39,126452293902438),(40,9372026980362104610999),(41,571992890495377453),(42,15101075511),(43,571992890361094169),(44,2687532460195983217233131751288069254359121945),(45,6443139136),(46,62128917176352),(47,123709689569481),(48,314470019349523999667450642460),(49,106111328788576),(51,628943057656217545902203076662),(52,2150190462954056241911740909166612),(53,72846045637886834322964533),(55,69826169716801),(56,10323081998932426610938568211158215846300752379929),(57,144296838723723622877905582458428570394628),(58,139653077098582),(60,40047699464041923187898399913092235289),(61,72846340961486831747670173),(62,13490077833),(63,117654187327552),(64,8560329690575262392374),(65,13490069641),(66,106115154411686),(68,69272789524501),(70,2231327531125884027896671909560364),(71,12685000861),(72,1416247061962520352195349983229221725108666388),(73,144293848082430042434910966447825842503684),(74,66526963572760),(75,15101075480),(76,132506252320956),(77,126450683084828),(81,69826371133487),(82,69826572460079),(88,139653077803134),(89,100064014835766),(90,4685909891719199383577),(91,21103786607843359335941049959078666265),(93,8892375602351042011312),(94,262462633466142923903941705748),(96,106115691372716),(97,17593863929863),(102,2576138398512481304993860455464980),(104,9371815284785969758280),(107,1040442027794686088),(111,436884902009765913),(113,56825306236411067861573656),(115,382835107062423557),(126,712789),(129,3635421659530673657595164001299102036666875929),(131,131956831363177),(141,118210252169351),(143,4685968442364458082324),(145,572015433302425665),(157,15100207168),(158,1153045214363582679),(168,32039670490575114609098777),(169,66527500755028),(176,69827176570927),(190,1892439),(194,77380624414753838781956222),(204,3911007016939516305433),(237,1324087980348203014),(241,508942496181952557),(242,15503646887),(244,382841706414252057),(247,2292174757820554672981465240903684),(266,69825498374169),(272,2292184664061653044444680373518352),(274,279806488991766922355751985172),(282,1416251145350923403467188999759865823392972832),(293,123709488226505),(297,247727118711201797),(300,77380144799410672119767247),(305,572014334193311791),(307,118209782268051),(310,88255274419400942188396548),(316,4058752127208774164559),(318,16174686383),(323,1035951622306185270),(325,123708481478728),(340,712728),(351,68010268698601747129802897),(355,55313042265361691200700503),(363,55531041890309),(367,968380035039068307),(381,15638257865),(396,53882311630898),(403,15034138720),(411,122407133819733020384477188),(416,1143960488531894297),(423,4685981958661636407358),(429,77379997225455333127299232),(441,127558852591799),(442,835671),(447,69826370871355),(449,1080969471806218304),(451,69825498677273),(456,238718269719232517),(463,122106193763037305243082784),(465,247613700187312731283102154756),(467,12027664488512367419398),(470,802215372033894032627111985156),(473,34088551882759),(480,7181353014),(490,72846340961486832418758792),(503,15053020595190753755202),(506,299612623073542241224168251399),(507,129757473153181),(510,16175145191),(518,4685941425715100115014),(527,16175145161),(546,4685981958661636603974),(553,4685981958661636341798),(577,534855081420070523736198406197),(578,35738087759892),(582,15436791910),(602,17614380564832148089224198570364862484),(605,83021651173429),(608,88512363921416),(622,29139474259987),(626,17047404670),(631,69826371108911),(637,1567305453124878364),(687,262473817100029646079260827668),(690,262470492037476332790977060868),(693,4685981958661636489263),(701,1035933475532513344),(709,292763115857354777),(716,4685941425712012869679),(718,4685981958661636603942),(753,4132561619849797025836),(775,1080925486777049109),(787,5704802357),(843,32040076413534073967386652),(844,1751936540138848260),(846,1751958533056086060),(847,1787965337157812228),(849,1823994134176776196),(850,1842008532686258180),(855,3318025),(857,172881721430971722680908198335741566500908),(860,32038674285319895036256262),(872,3350823),(873,1769972931565568044),(876,14499618272979467206722),(877,1819512527466643500),(890,3318085),(894,3318087),(899,14362787894),(900,3318097),(901,3318109),(940,468430990793498671),(954,117572721907934708323794988),(1031,70126220946838673564442760),(1034,32989040254996),(1067,131948912115776),(1115,1567305453124837404),(1137,69825297276990),(1143,382835107532316694),(1149,34088551882774),(1156,1040455223679312073),(1161,262471399174598938578800623644),(1162,459414445824065560),(1163,1040450275608436886),(1166,572024229194113079),(1168,30240126828564),(1174,1080963974248079414),(1175,572019281996005438),(1190,8523538487),(1203,468429893160902701),(1209,571992890495377446),(1238,382835108740366361),(1241,436895896790540313),(1253,30240126844950),(1265,67625669918740),(1277,972895730301067411),(1285,314470321470415540720478142508),(1304,109959283875945),(1305,572024230267854903),(1308,495453140528439334),(1315,544992186539229222),(1316,14905446628856040955950),(1337,69825498669118),(1340,53332421550112),(1345,32946918338680239438708780),(1347,34088551653395),(1352,572010485097603104),(1353,46731391868947),(1355,50583239565331),(1358,69826371133495),(1360,454892702778163205),(1367,508960089911697440),(1387,468430992672219143),(1390,3837386691975785865248),(1396,8523702366),(1402,1071984270166909129),(1404,468430992873545735),(1449,4362461201),(1451,549493036985049138),(1457,468430992672694351),(1464,175654130839355399),(1499,67),(1502,29140346839060),(1513,11953981098307493601284),(1519,69823350931481),(1520,35737819324441),(1521,572010484694491161),(1524,69822679785497),(1533,572019281996005467),(1541,571992890495377430),(1552,69823350874141),(1553,15089914069593136472110),(1559,141303418437728),(1562,88859885128367218314625030),(1566,6632662411320140293001569326694466),(1573,69824827367449),(1584,69825498578969),(1595,123314344747336099095494722),(1596,32039153918684608174850087),(1604,292763115857379348),(1625,67792777977971358333020945953740931138),(1630,30830043577577798159613956),(1631,1035927977974374454),(1639,454899300049461268),(1661,382835107062530056),(1669,69823350833177),(1676,572008833883758630),(1687,53332622876701),(1699,141303418191936),(1717,32038895677780574146437148),(1719,21763099898931336951439364),(1720,30830043577577798159638532),(1730,468430992873914404),(1751,3837386693624248025165),(1755,4685981960860726591535),(1760,1044962120431878255),(1777,88255274473445787856699396),(1783,572019281996005441),(1807,2150185501824502583400235148558340),(1820,1080990362527146008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x164043c00b1145 0x19426040598012 0x22444083d5030a 0x24617806b0016) (w 0xc41fe8059010e 0x4c19d8027009e 0x1600280110012 0x272c67d83911ae1)) (q (w 0x133444580f70072 0xa7c1d8866b0a26 0xf0443c889b005e 0x8142e985d5117e) (w 0x2400880050bae 0x4e0748224800b 0x41a013c055050d 0x1401080090c3e))) (q (q (w 0x44004800b007a 0x664091809a8043 0x22010c03d0042 0x99c03e40319462) (w 0xe0c49681e501ae 0x2430f803117d2 0x11e5f480468063 0x15641980d11031)) (q (w 0x19c4051864f0179 0x2bd429285f30cd6 0x1545f180e900b3 0x11c004800b17d2) (w 0x142d5803110ae 0x48c0108011007a 0xb5c0494031807a 0x11e0c680e903d2)))) (q (q (q (w 0xa2c418886f10ea 0x24b2035c03d10e6 0x16e45f48383002a 0x1e2045c0090c3e) (w 0x16ac045885717d2 0xd2a03cc06b0762 0x378c13886c10eea 0x10c07380770746)) (q (w 0xe7c093812d0d5e 0x221c0c681e901d2 0xd203bc0090b72 0x3a045c88f0c1e) (w 0x1ee484824b00f6 0x1e82049c8850f36 0x24c02388a500f6 0x16ac008803d0116))) (q (q (w 0x1ac03c819900ee 0xf400280210062 0x6846b740218022 0x23bc67d89cb0722) (w 0x222c266803901ee 0xa7c1d885131152 0xf0443c8ae900ea 0x842eb85d5117e)) (q (w 0x240058011007a 0xc64d988928043 0xe600480210016 0x211401c80410165) (w 0x8402780110016 0xf401f40398012 0x24005802f0022 0x16ac01c80810346))))) (q (q (q (q (w 0x22041d8803d000a 0x8402780110016 0x67c09640398012 0x203c03280830ec6) (w 0x224484801f00be 0x220401c88b10162 0x240058021009e 0x4401e80050b56)) (q (w 0x12430f8050800b 0x85441a88711036 0x199400288990022 0x226c01e81230012) (w 0x11c44b4021800a 0x4444d803d1106 0x86002802100fe 0x8401cc0870011))) (q (q (w 0x2222002c375000a 0x2abc0f7402181d2 0x6c00e8889031e 0x304453811b05be) (w 0x2c41d8067004e 0x6e0048821007a 0xbac2c580df0135 0x8400c8bbd0036)) (q (w 0x220200dc2010436 0x44004800b17d2 0xb401b8872803b 0x15c00488171062) (w 0x74004800b1102 0xd0200ec011000a 0x24005801901d2 0x5441c4019800a)))) (q (q (q (w 0x70c4438be3103e 0x16200ac2ef056a 0x6c00a820105f6 0x6ac02f835a8043) (w 0x1e4c48483f70d26 0x841b9881d1026 0x6c1d882fb002a 0x3a41b98818802b)) (q (w 0x6c1d882fb002a 0x44002801d00ae 0x3a464440158032 0x10400f818d1126) (w 0x12c400c80150166 0x1400d80090016 0x21441a40158022 0x86c02b881b03ca))) (q (q (w 0x5f400c803902fa 0x1600a848d000a 0x5640f80d11071 0x38402580a5016d) (w 0xc200cc0090b66 0x6e004800b17d2 0x242d9804b0121 0x1341d3401d8bea)) (q (w 0x115400b8c3d0eb2 0x12c00e856b08c2 0xf0400c80090b66 0x1745fd8912802f) (w 0x63c1c3852518c2 0x4400c801701d2 0x5e1e08005007a 0x23bc56e84f30ac9)))))) (q (q (q (q (q (w 0xb5c0c7838714f2 0x34400a8cbf0ae6 0x66004800b0b0e 0x40a010c0150011) (w 0x31dc36c86d10df2 0x2a4456e855f09e6 0x2401085730782 0x640c7857b01d2)) (q (w 0x442c3801700aa 0x24002803d0016 0x34200bc01b0782 0x7c05988930026) (w 0xf400d83c1002e 0x4e00480110016 0x253438382c700a9 0x3f400584e50a3a))) (q (q (w 0x1400880130962 0xec1e040138012 0xd1c1738072802f 0x1bc1888c0b00a6) (w 0xac0344019976e 0x94c5db8019005e 0x2400584b10346 0x9e01e81228037)) (q (w 0x14009801b002e 0xac0a888928057 0x44005801b002e 0x4c0d18009000a) (w 0x2d412980188037 0x9c00940198346 0x4c0028019002e 0x5e01d889a8027)))) (q (q (q (w 0x6c009800b09c9 0xa2c43940138012 0x9b44d640199062 0x76a00dc0e90746) (w 0x14cc51c8671064a 0x1be400d81030bfe 0x1a8c00386c70d9e 0x4b406180e71526)) (q (w 0x882013c00901d2 0x17d40258071080e 0x101c541402b81d2 0x36dc325865916c6) (w 0xac13181610ad6 0x9a015c0e90096 0x16c5f484b10306 0x16bc2d98014804f))) (q (q (w 0x32c1d640158012 0x1b1c34c86f5066e 0x6e074801b0d82 0x103421784ef1ad5) (w 0xc6434b865b1416 0x12b46d786570386 0x32c26e8a970562 0xb62b980e90546)) (q (w 0x17fc45b8533023d 0x1b3c38c86f90206 0xb4351869f000e 0x4b406180e70036) (w 0x1e00480e9024e 0x80c0b0802b13c5 0x540748021003a 0xfd452340218cca))))) (q (q (q (q (w 0xae00480e9009a 0x2ec323848f0ea9 0x12d42f982cd001a 0x107c70f896700c2) (w 0x6400e88571a8e 0xc94066400d8ae6 0xb5c015800d0c02 0x9c003818b0042)) (q (w 0x12c43328be9002a 0x22a2003c05b01d2 0x1994258800700ea 0xc9c09d807e800f) (w 0x1c313805a801b 0x18c00f4007801a 0x2472003c009000e 0x105c1f7865916ae))) (q (q (w 0xa7c2ff858d08e2 0x192c13c400d92e6 0x1bc51986b30ce2 0x67c12940158622) (w 0x542fa85e3001a 0xa4550802509f6 0x308c35187090e16 0x2a1c1d984851492)) (q (w 0xcc49088150b32 0x1bc14f831100a6 0x9da006c0070962 0x1b418b8d0b08a6) (w 0x17fc1d34015825a 0x5200cc08d186a 0x1b8400086b9031a 0x603784850da6)))) (q (q (q (w 0x13456b8b710b2d 0x378c32982a30d46 0x1b6c34e86c10002 0x342a000c48500de) (w 0x62000c001177a 0x1b4c36586db0dfa 0x4a40228a46802b 0x333c00a8af9009a)) (q (w 0x1c258806f090a 0x160200cc5730012 0xab437a8d8517a6 0x3945ef85731492) (w 0x3403788870032 0x4c00384b11842 0x342a006c011000a 0x333c00a401984c6))) (q (q (w 0x42b9802b002b 0x3407481e917c2 0x1c258806f0032 0x3600280110026) (w 0x562b984850029 0x760038c4b1105 0x64000802b0029 0x7407e80e917c2)) (q (w 0x4c003800d002e 0x54c000c011000a 0x6a006c0050012 0x49c09680e70086) (w 0x1c006818d01d2 0x42d780110026 0x601e80050012 0xd2006c0230011))))))) (q (q (q (q (w 0x340748009005e 0x440098001000e 0xc5c1a24001800a 0x24005878b0ee2) (w 0x26400740058002 0x4f4286808f04b2 0xbb400240078d1e 0x99413e80070eca)) (q (w 0x25c26780bb0ee2 0x40088777083e 0x1df404a8008800b 0x32ca003c001000a) (w 0x32f435285af0bfe 0x238c539810b0492 0xecc47d82d7153a 0x1dfc3bc83231a32))) (q (q (w 0x1c3b880d10ede 0x1e1c002877d0a4a 0x1e2c00887830ee6 0x24000877b0016) (w 0x25c6108770800b 0x1d94004800b0f16 0x34bc3bc40078002 0x1e2c003877d0a4a)) (q (w 0x43b280090016 0x245c25d876e800f 0x17c407807d13f6 0x1e2c17d89090762) (w 0x1ddc26780090016 0x36000877b0022 0x31e415f8b530e81 0x37bc1a784530a26)))) (q (q (q (w 0x1dc418b837f03c6 0x17d424180970a1a 0x133c00687811c72 0x1e2c00887770f06) (w 0x187c004877b0016 0x360008007000a 0x4400085871229 0x74c6e08a9c801f)) (q (w 0xec400783231a32 0x1494008877705f6 0x2c3c5800d0efa 0x3e00080090ef6) (w 0x38c3bc858f0469 0x1dc42ce82ff088a 0x38e449783170646 0x1df4292800f0f02))) (q (w 0x443c18773001a 0x187c004800b0f16 0xaa40008007000a 0x30002) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h62 h64 h76 h79 h92 h122 h126 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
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
  have good : Claims4 f s2510315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4040 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1048 21),(R u101 Z1901 101),Z2824⟩,⟨⟨Z183,Z4113,Z183,Z183⟩,Z1217,Z2049,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u15 Z518 15),(R u126 Z1546 126),(R Z2355 u62 62),Z3661⟩,⟨Z777,Z1729,(R (R Z2563 u58 58) u178 178),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2862⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4130 u124 124),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u57 Z1242 57),Z2086,Z3322⟩,⟨Z566,Z1571,Z2390,Z3756⟩,⟨Z795,Z1775,(R (R Z2642 u113 113) u123 123),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4075,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1132 21),(R u101 Z1995 101),Z2907⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,Z1384,Z2205,Z3488⟩,⟨(R (R Z670 u69 69) u79 79),Z1620,Z2425,(R Z3895 u76 76)⟩,⟨Z883,Z1822,Z2679,(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),Z2025,(R u126 Z3199 126)⟩,⟨Z471,(R u85 Z1487 85),(R u37 Z2287 37),Z3546⟩,⟨Z723,Z1656,Z2476,(R Z3915 u124 124)⟩,⟨Z969,Z1869,Z2766,(R (R Z4023 u20 20) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u37 Z1907 37),Z2837⟩,⟨⟨(R Z272 u5 5),(R Z4117 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1222,Z2053,Z3298⟩,⟨Z522,(R u15 Z1556 15),(R u126 Z2369 126),Z3668⟩,⟨(R u15 Z781 15),Z1735,Z2600,(R (R Z3937 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z372,Z4135,Z372,Z372⟩,Z1293,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3351⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1583,(R u15 Z2395 15),Z3814⟩,⟨Z818,Z1788,(R (R Z2646 u113 113) u123 123),Z3957⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1142 21),(R u101 Z1999 101),Z2911⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2219 u105 105) u123 123),Z3498⟩,⟨Z687,(R (R Z1630 u64 64) u160 160),Z2439,(R Z3901 u90 90)⟩,⟨(R Z904 u20 20),(R (R Z1842 u44 44) u164 164),(R (R Z2694 u114 114) u124 124),Z4004⟩⟩,⟨⟨⟨Z148,(R Z4098 u124 124),Z148,Z148⟩,Z1191,Z2030,Z3231⟩,⟨Z475,Z1506,(R (R Z2325 u105 105) u125 125),Z3603⟩,⟨(R u15 Z729 15),(R u37 (R u1 Z1666 1) 37),Z2483,(R Z3921 u76 76)⟩,⟨Z982,(R u37 Z1876 37),(R u126 Z2793 126),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4049 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u37 Z1912 37),Z2841⟩,⟨⟨Z292,(R (R Z4121 u106 106) u124 124),Z292,Z292⟩,Z1226,Z2057,(R u126 Z3305 126)⟩,⟨(R u15 Z529 15),Z1560,(R Z2377 u106 106),Z3694⟩,⟨(R u15 Z785 15),(R (R Z1762 u106 106) u114 114),Z2613,(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2886⟩,⟨⟨(R Z376 u136 136),Z4140,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2170,Z3359⟩,⟨(R Z643 u5 5),Z1592,(R u15 Z2401 15),Z3821⟩,⟨(R (R Z825 u76 76) u79 79),Z1799,Z2650,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1156 85),Z2017,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1452 21),(R (R (R Z2272 u76 76) u106 106) u124 124),Z3506⟩,⟨Z698,Z1635,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3907 u106 106)⟩,⟨(R (R Z934 u90 90) u114 114),Z1849,(R u37 (R u21 Z2710 21) 37),(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z156,Z4104,Z156,Z156⟩,Z1202,Z2036,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z1524 u62 62),Z2336,Z3633⟩,⟨(R u15 Z736 15),(R u101 (R u65 Z1692 65) 101),Z2487,(R Z3925 u76 76)⟩,⟨Z1022,(R u101 Z1889 101),(R Z2802 u114 114),(R (R Z4031 u20 20) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4054 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2855⟩,⟨⟨(R u15 Z305 15),Z4126,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1230,(R u57 Z2070 57),Z3317⟩,⟨Z554,(R u15 Z1565 15),(R u15 Z2386 15),Z3745⟩,⟨Z789,Z1771,(R (R Z2619 u59 59) u179 179),Z3949⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4071 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u101 Z1985 101),Z2901⟩,⟨⟨Z400,(R Z4144 u114 114),Z400,Z400⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3445⟩,⟨Z663,(R Z1605 u79 79),Z2413,Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,Z2658,Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z2021,(R u57 Z3117 57)⟩,⟨⟨Z462,(R Z4166 u124 124),Z462,Z462⟩,(R u21 Z1462 21),(R u37 Z2278 37),Z3522⟩,⟨Z710,Z1647,Z2465,Z3911⟩,⟨Z956,Z1865,(R u101 (R u85 Z2736 85) 101),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,Z1213,Z2045,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u15 Z513 15),(R u126 Z1536 126),Z2347,Z3644⟩,⟨(R (R u15 Z746 15) u143 143),Z1724,Z2551,(R (R Z3929 u76 76) u106 106)⟩,⟨(R Z1039 u92 92),(R u101 Z1894 101),Z2813,(R Z4036 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4041 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),Z2826⟩,⟨⟨Z186,(R Z4114 u106 106),Z186,Z186⟩,Z1219,Z2050,(R u126 Z3292 126)⟩,⟨(R u15 Z519 15),(R Z1547 u90 90),(R u126 Z2358 126),Z3663⟩,⟨(R u15 Z778 15),Z1730,(R (R Z2565 u58 58) u178 178),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u101 Z1939 101),Z2863⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4132,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1245 57),Z2124,Z3325⟩,⟨Z567,(R u15 Z1572 15),(R u15 Z2391 15),Z3774⟩,⟨Z796,Z1782,(R Z2643 u113 113),Z3954⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4076 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z2908⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R (R Z1388 u89 89) u92 92),Z2214,Z3489⟩,⟨Z671,(R (R Z1627 u28 28) u160 160),(R Z2432 u79 79),Z3896⟩,⟨Z901,Z1825,Z2680,Z3998⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,Z1180,Z2027,(R u126 (R Z3208 u125 125) 126)⟩,⟨Z472,(R (R Z1496 u89 89) u125 125),(R Z2299 u173 173),Z3550⟩,⟨(R u15 Z725 15),(R Z1657 u92 92),Z2478,Z3917⟩,⟨Z970,Z1870,(R Z2775 u62 62),(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4045 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u37 Z1908 37),Z2838⟩,⟨⟨Z284,(R Z4118 u106 106),Z284,Z284⟩,Z1223,Z2054,Z3299⟩,⟨(R u15 Z524 15),Z1557,Z2370,Z3670⟩,⟨(R u15 Z782 15),Z1737,Z2601,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z373,Z4136,Z373,Z373⟩,Z1296,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3352⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1584,(R u15 Z2398 15),Z3816⟩,⟨Z819,Z1791,Z2647,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4081 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3500⟩,⟨Z690,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2450,Z3903⟩,⟨(R Z906 u20 20),(R (R Z1843 u44 44) u164 164),(R (R Z2695 u114 114) u124 124),Z4007⟩⟩,⟨⟨⟨Z150,Z4101,Z150,Z150⟩,Z1192,Z2031,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z476,Z1511,Z2329,Z3604⟩,⟨(R u15 Z730 15),(R u37 (R u1 Z1672 1) 37),Z2484,(R (R Z3922 u20 20) u76 76)⟩,⟨Z985,(R u37 Z1879 37),(R u126 Z2794 126),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R u37 Z1913 37),Z2849⟩,⟨⟨(R Z295 u69 69),(R Z4123 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1227,Z2059,(R u126 Z3306 126)⟩,⟨(R u15 Z530 15),(R u15 Z1561 15),Z2382,Z3696⟩,⟨(R u15 Z786 15),(R (R Z1763 u106 106) u114 114),(R (R Z2615 u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4068 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z2888⟩,⟨⟨(R Z378 u136 136),(R Z4141 u114 114),(R Z378 u136 136),(R Z378 u136 136)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2188,Z3375⟩,⟨Z650,Z1597,(R u15 Z2402 15),Z3823⟩,⟨(R (R Z828 u76 76) u79 79),Z1800,Z2652,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),Z2018,(R u57 Z2927 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4161,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1455 21),(R (R (R Z2273 u76 76) u106 106) u124 124),Z3517⟩,⟨Z700,Z1640,(R (R Z2459 u64 64) u176 176),Z3908⟩,⟨Z936,Z1851,(R u37 (R u21 Z2716 21) 37),Z4016⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,(R Z1203 u20 20),Z2042,(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z1525 u62 62),Z2340,Z3635⟩,⟨(R u15 Z737 15),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),(R Z3926 u76 76)⟩,⟨(R Z1036 u92 92),(R u101 Z1890 101),Z2806,(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R u101 Z1933 101),Z2856⟩,⟨⟨(R Z323 u5 5),Z4127,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1231,(R u57 Z2074 57),Z3318⟩,⟨Z558,Z1566,Z2387,Z3746⟩,⟨Z790,Z1772,(R (R Z2620 u59 59) u179 179),(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u101 Z1986 101),Z2903⟩,⟨⟨Z401,(R (R Z4145 u114 114) u124 124),Z401,Z401⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446⟩,⟨(R (R Z665 u69 69) u79 79),Z1606,Z2414,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,Z2659,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),Z2022,(R u57 Z3118 57)⟩,⟨Z463,(R Z1470 u157 157),(R u37 Z2281 37),Z3524⟩,⟨Z712,(R Z1653 u92 92),Z2468,Z3912⟩,⟨(R Z957 u20 20),Z1866,(R u101 (R u85 Z2742 85) 101),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,Z1214,Z2046,(R (R Z3259 u123 123) u125 125)⟩,⟨Z515,Z1540,(R Z2352 u62 62),Z3645⟩,⟨(R (R u15 Z747 15) u143 143),Z1726,Z2557,(R Z3930 u76 76)⟩,⟨(R Z1040 u92 92),(R u101 Z1895 101),Z2814,(R Z4037 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4042 u90 90) u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),Z1905,Z2829⟩,⟨⟨(R Z192 u76 76),(R Z4115 u106 106),(R Z192 u76 76),(R Z192 u76 76)⟩,Z1220,Z2051,(R u126 Z3293 126)⟩,⟨Z520,Z1553,Z2359,Z3665⟩,⟨(R u15 Z779 15),Z1732,(R (R Z2567 u58 58) u178 178),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1082 21),(R u101 Z1941 101),Z2869⟩,⟨⟨Z353,(R Z4133 u114 114),Z353,Z353⟩,(R u57 Z1248 57),Z2126,Z3327⟩,⟨(R (R Z587 u44 44) u140 140),(R u15 Z1573 15),(R u15 Z2392 15),Z3810⟩,⟨Z797,Z1785,(R (R Z2644 u113 113) u123 123),Z3955⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z2909⟩,⟨⟨(R u1 Z408 1),(R Z4151 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2217 u105 105) u123 123),Z3491⟩,⟨Z681,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3899⟩,⟨Z902,Z1831,Z2683,Z4000⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,Z1182,Z2028,Z3211⟩,⟨Z473,Z1500,(R u101 Z2304 101),Z3598⟩,⟨(R u15 Z727 15),(R Z1658 u92 92),Z2479,(R Z3918 u76 76)⟩,⟨Z971,(R u37 Z1873 37),(R Z2777 u62 62),(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u37 Z1910 37),Z2839⟩,⟨⟨Z287,(R Z4119 u106 106),Z287,Z287⟩,Z1224,Z2055,Z3300⟩,⟨(R u15 Z525 15),Z1558,(R u126 Z2371 126),Z3689⟩,⟨(R u15 Z783 15),Z1751,Z2607,Z3942⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4065,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z374 u136 136),Z4137,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3353⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1586,Z2399,Z3817⟩,⟨Z823,Z1796,Z2648,Z3960⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4082 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),Z2011,(R u57 Z2924 57)⟩,⟨⟨(R Z429 u137 137),(R Z4156 u124 124),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1447,(R (R Z2222 u105 105) u123 123),Z3501⟩,⟨(R Z692 u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3905⟩,⟨Z921,(R (R Z1844 u44 44) u164 164),(R (R Z2699 u114 114) u124 124),Z4008⟩⟩,⟨⟨⟨Z152,Z4102,Z152,Z152⟩,Z1196,Z2033,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z478,Z1512,Z2330,Z3613⟩,⟨(R u15 Z731 15),(R u37 (R u1 Z1677 1) 37),Z2485,(R (R Z3923 u76 76) u90 90)⟩,⟨Z988,(R u37 Z1880 37),Z2795,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u37 Z1914 37),Z2850⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1228,Z2060,Z3310⟩,⟨(R u15 Z531 15),Z1562,Z2383,Z3703⟩,⟨(R u15 Z787 15),Z1765,(R (R Z2616 u59 59) u179 179),Z3946⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u37 Z1972 37),Z2889⟩,⟨⟨Z395,(R Z4142 u114 114),Z395,Z395⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3378⟩,⟨Z651,(R Z1600 u79 79),Z2409,Z3824⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2653,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),Z2019,(R u57 Z2928 57)⟩,⟨⟨Z459,(R Z4162 u124 124),Z459,Z459⟩,(R u21 Z1456 21),(R (R (R Z2275 u76 76) u106 106) u124 124),Z3519⟩,⟨Z701,Z1641,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3909⟩,⟨Z954,Z1852,(R u37 (R u21 Z2719 21) 37),(R (R Z4017 u20 20) u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4106 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1204 u20 20),Z2043,Z3245⟩,⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z1529,Z2342,Z3639⟩,⟨(R u15 Z743 15),Z1712,Z2511,(R Z3927 u76 76)⟩,⟨(R Z1037 u92 92),(R u101 Z1891 101),Z2811,(R Z4034 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2858⟩,⟨⟨Z333,Z4128,Z333,Z333⟩,Z1232,(R u57 Z2076 57),Z3319⟩,⟨(R (R Z559 u76 76) u79 79),(R u15 Z1569 15),Z2388,Z3747⟩,⟨Z793,Z1773,Z2630,Z3951⟩⟩,⟨⟨⟨Z87,Z4073,Z87,Z87⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z2905⟩,⟨⟨Z403,(R Z4147 u114 114),Z403,Z403⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2201,Z3447⟩,⟨(R (R Z666 u69 69) u79 79),Z1608,Z2416,Z3871⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,Z2661,Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),Z2023,(R Z3129 u62 62)⟩,⟨Z469,(R u85 Z1475 85),(R u37 Z2284 37),Z3525⟩,⟨Z719,(R Z1654 u92 92),Z2472,Z3913⟩,⟨(R Z959 u20 20),Z1867,Z2753,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z177,Z4110,Z177,Z177⟩,Z1215,Z2047,(R (R Z3260 u123 123) u125 125)⟩,⟨Z516,(R u126 Z1541 126),(R Z2353 u62 62),Z3649⟩,⟨(R (R u15 Z748 15) u143 143),Z1727,Z2560,(R Z3931 u76 76)⟩,⟨(R Z1041 u92 92),(R u101 Z1896 101),Z2815,(R Z4038 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4043 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2830⟩,⟨⟨(R Z193 u76 76),(R (R Z4116 u106 106) u114 114),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1221,Z2052,(R u126 Z3294 126)⟩,⟨Z521,Z1554,(R u126 Z2365 126),Z3666⟩,⟨(R u15 Z780 15),Z1734,Z2594,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4061,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),Z1958,Z2875⟩,⟨⟨Z370,Z4134,Z370,Z370⟩,(R u57 Z1251 57),Z2135,Z3328⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1580,Z2394,Z3813⟩,⟨Z817,Z1787,(R Z2645 u123 123),Z3956⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4079,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1141 21),(R u101 Z1998 101),Z2910⟩,⟨⟨(R u1 Z415 1),Z4153,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2218 u105 105),Z3495⟩,⟨Z684,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437,(R Z3900 u20 20)⟩,⟨Z903,(R (R Z1839 u44 44) u164 164),Z2692,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z146,(R Z4097 u124 124),Z146,Z146⟩,Z1190,Z2029,Z3226⟩,⟨Z474,Z1501,(R u101 Z2317 101),Z3602⟩,⟨(R u15 Z728 15),Z1659,Z2482,(R Z3920 u76 76)⟩,⟨Z980,(R u37 Z1875 37),(R Z2778 u62 62),(R (R Z4026 u20 20) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4047 u90 90) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u37 Z1911 37),Z2840⟩,⟨⟨Z288,(R Z4120 u106 106),Z288,Z288⟩,Z1225,Z2056,(R u126 Z3304 126)⟩,⟨Z528,(R u15 Z1559 15),(R u126 Z2375 126),Z3690⟩,⟨(R u15 Z784 15),(R (R Z1759 u106 106) u114 114),Z2610,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z375 u136 136),(R Z4138 u124 124),(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3357⟩,⟨Z618,Z1588,(R u15 Z2400 15),Z3820⟩,⟨(R (R Z824 u76 76) u79 79),Z1797,Z2649,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1154 u151 151),Z2016,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z437 65),(R Z4157 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),Z2254,Z3505⟩,⟨(R Z693 u142 142),Z1634,(R (R Z2457 u44 44) u176 176),Z3906⟩,⟨(R (R Z931 u90 90) u114 114),Z1845,Z2700,Z4010⟩⟩,⟨⟨⟨Z154,(R Z4103 u106 106),Z154,Z154⟩,Z1197,Z2034,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1517,Z2333,Z3632⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1678 1) 37),Z2486,(R Z3924 u76 76)⟩,⟨Z1021,(R u37 (R Z1888 u5 5) 37),(R u126 Z2799 126),(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1073 85),(R Z1931 u166 166),Z2852⟩,⟨⟨(R Z297 u69 69),(R Z4125 u114 114),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1229,(R u57 Z2067 57),(R Z3315 u124 124)⟩,⟨Z532,(R u15 Z1563 15),Z2385,Z3742⟩,⟨Z788,Z1770,(R (R Z2618 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),(R Z1983 u167 167),Z2897⟩,⟨⟨Z399,(R Z4143 u114 114),Z399,Z399⟩,Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3385⟩,⟨Z654,(R Z1603 u79 79),Z2411,Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2655,Z3988⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4088 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,(R u21 Z1458 21),Z2276,Z3521⟩,⟨Z703,Z1646,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3910 u114 114)⟩,⟨Z955,Z1853,(R u37 (R u21 Z2720 21) 37),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4107,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1205 u20 20),Z2044,Z3257⟩,⟨Z512,(R u126 Z1530 126),Z2344,Z3641⟩,⟨(R (R u15 Z745 15) u143 143),Z1723,Z2548,(R Z3928 u76 76)⟩,⟨Z1038,(R u101 Z1892 101),Z2812,(R Z4035 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4057 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2859⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4129,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3321⟩,⟨(R (R Z560 u76 76) u79 79),(R u15 Z1570 15),(R u15 Z2389 15),Z3749⟩,⟨Z794,Z1774,(R (R Z2641 u113 113) u123 123),Z3952⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R u21 Z1131 21),(R u101 Z1988 101),Z2906⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2203,Z3449⟩,⟨(R (R Z668 u69 69) u79 79),Z1609,Z2420,Z3872⟩,⟨(R u85 (R u65 Z868 65) 85),Z1819,Z2664,(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),Z2024,(R u126 (R u122 Z3196 122) 126)⟩,⟨Z470,(R u85 Z1481 85),(R u37 Z2285 37),Z3545⟩,⟨Z720,(R Z1655 u92 92),Z2474,Z3914⟩,⟨Z967,Z1868,Z2765,(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4111 u124 124),Z179,Z179⟩,Z1216,Z2048,(R Z3261 u125 125)⟩,⟨(R u15 Z517 15),(R u126 Z1542 126),(R Z2354 u62 62),Z3651⟩,⟨(R (R u15 Z749 15) u143 143),Z1728,(R (R Z2562 u58 58) u178 178),(R (R Z3932 u76 76) u114 114)⟩,⟨(R u21 Z1044 21),(R u101 Z1898 101),Z2823,(R (R Z4039 u90 90) u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
