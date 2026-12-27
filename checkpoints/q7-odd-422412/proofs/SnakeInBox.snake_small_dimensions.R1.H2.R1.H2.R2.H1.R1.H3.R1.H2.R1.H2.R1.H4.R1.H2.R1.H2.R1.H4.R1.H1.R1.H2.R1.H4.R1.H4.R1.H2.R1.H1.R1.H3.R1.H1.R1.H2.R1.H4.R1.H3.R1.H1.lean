import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685090997) (lf 7315726385) (lf 141838208024582)) (node (lf 14429708441) (lf 127008023060679) (lf 3522863) (lf 14429708441)) (node (lf 2214846489) (lf 114912858316945) (lf 3424627) (lf 2214846489)) (node (lf 129205167055019) (lf 6241820701) (lf 126456051843126) (lf 129205167055019))) (node (node (lf 2885902347) (lf 3825541145) (lf 133605831098546) (lf 2885902347)) (node (lf 48932092846101) (lf 13490512009) (lf 3547567) (lf 48932092846101)) (node (lf 1417385) (lf 1089988771796639890) (lf 86871082516496) (lf 1417385)) (node (lf 12685025453) (lf 6376054815) (lf 1753174) (lf 12685025453))) (node (node (lf 3154370567) (lf 846779546229620890) (lf 3227907) (lf 3154370567)) (node (lf 87421711769739) (lf 120410416439435) (lf 3490135) (lf 87421711769739)) (node (lf 127005875364007) (lf 1540282755513507910) (lf 119856968712216) (lf 127005875364007)) (node (lf 97318524526737) (lf 57731273482279) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 1269907) (lf 175925887434800) (lf 3359007) (lf 1269907)) (node (lf 51131384569883) (lf 15906513101) (lf 3457383) (lf 51131384569883)) (node (lf 15637749897) (lf 51133398278171) (lf 117658348077086) (lf 15637749897)) (node (lf 133603213615283) (lf 1630362445917470762) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 9799024774) (lf 1396146674501828646) (lf 202317119488048) (lf 9799024774)) (node (lf 12282224787) (lf 127007486173319) (lf 3424567) (lf 12282224787)) (node (lf 270365) (lf 63228026216531) (lf 3449251) (lf 270365)) (node (lf 1053937981860438154) (lf 14832853197) (lf 117660227125306) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 101717040758936) (lf 134706416484532) (lf 11476885643)) (node (lf 32437673631771) (lf 15638012041) (lf 3293509) (lf 32437673631771)) (node (lf 1368103) (lf 7852433491) (lf 113259361976336) (lf 1368103)) (node (lf 1360113478899417126) (lf 1585318752055590944) (lf 1785946) (lf 1360113478899417126))) (node (node (lf 9961593097067841011718) (lf 102816283967642) (lf 3350935) (lf 9961593097067841011718)) (node (lf 120407060603027) (lf 1053955576194228362) (lf 3391835) (lf 120407060603027)) (node (lf 1035927981128999046) (lf 14430134471) (lf 86871887822876) (lf 1035927981128999046)) (node (lf 97318323159184) (lf 127008828350631) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 14161240211) (lf 178126521466952) (lf 3178789) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 114363102478534) (lf 3391851) (lf 8117288054694580748428)) (node (lf 58827026571307) (lf 12765570287955624935450) (lf 133051511095326) (lf 58827026571307)) (node (lf 133602945163411) (lf 129207851638955) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 1122439) (lf 12416639143) (lf 1666395090623021106) (lf 1122439)) (node (lf 14429708423) (lf 1646665) (lf 3359035) (lf 14429708423)) (node (lf 88521357631641) (lf 133605092925651) (lf 3359103) (lf 88521357631641)) (node (lf 7315234859) (lf 778331) (lf 1523770) (lf 7315234859))) (node (node (lf 3154255883) (lf 33539064422427) (lf 1941693) (lf 3154255883)) (node (lf 50029859659795) (lf 12175256455500821782538) (lf 3162443) (lf 50029859659795)) (node (lf 56628540203047) (lf 14832804051) (lf 128652524994576) (lf 56628540203047)) (node (lf 11745444006) (lf 194620672491619) (lf 1982578) (lf 11745444006))) (node (node (lf 114910844690577) (lf 4094124061) (lf 3547567) (lf 114910844690577)) (node (lf 120407194820755) (lf 7315497035) (lf 3318163) (lf 120407194820755)) (node (lf 3825606697) (lf 5973401673) (lf 117658213859356) (lf 3825606697)) (node (lf 32439284424723) (lf 127008761233574) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 99516339658901) (lf 14228750536) (lf 3326245) (lf 99516339658901)) (node (lf 8117414157133615890572) (lf 1712209) (lf 3309933) (lf 8117414157133615890572)) (node (lf 10994736874783114616842) (lf 120960977617050) (lf 119858445107246) (lf 10994736874783114616842)) (node (lf 1089973376486105234) (lf 129207784521898) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 1138699) (lf 3825655861) (lf 133605898215603) (lf 1138699)) (node (lf 963857191877623942) (lf 7047159881) (lf 3375425) (lf 963857191877623942)) (node (lf 88521290481808) (lf 120410953375891) (lf 3473791) (lf 88521290481808)) (node (lf 11879686315) (lf 6376087639) (lf 1687630) (lf 11879686315))) (node (node (lf 5301985297) (lf 1414163272302936090) (lf 134156258083004) (lf 5301985297)) (node (lf 50031738707987) (lf 113813212455051) (lf 3342675) (lf 50031738707987)) (node (lf 96218610196615) (lf 16443482325) (lf 100065759117336) (lf 96218610196615)) (node (lf 3288719377) (lf 15705358563) (lf 3288719377) (lf 3288719377))) (node (node (lf 3422773267) (lf 12685107373) (lf 3277077) (lf 3422773267)) (node (lf 120409073868947) (lf 14027432139) (lf 3539297) (lf 120409073868947)) (node (lf 15637749927) (lf 119311441666201) (lf 95668115193886) (lf 15637749927)) (node (lf 11289920815357093109778) (lf 1621353597059530792) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 12282175635) (lf 56630687883271) (lf 3309867) (lf 12282175635)) (node (lf 10805829787) (lf 5436465169) (lf 3482023) (lf 10805829787)) (node (lf 102815948431499) (lf 1810525) (lf 102266795671606) (lf 102815948431499)) (node (lf 3825639445) (lf 1639370194860736556) (lf 3825639445) (lf 3825639445))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 202317388120144) (lf 1138823)) (node (lf 12282175623) (lf 127007083520135) (lf 3277107) (lf 12282175623)) (node (lf 2214846481) (lf 114912858284177) (lf 3277173) (lf 2214846481)) (node (lf 129204361715851) (lf 6241755165) (lf 128655075131446) (lf 129204361715851))) (node (node (lf 5033385995) (lf 101717107974297) (lf 204517015191604) (lf 5033385995)) (node (lf 48932092911641) (lf 14564335817) (lf 3178821) (lf 48932092911641)) (node (lf 1482921) (lf 1089990970819895442) (lf 95667175669776) (lf 1482921)) (node (lf 1433647) (lf 6375989279) (lf 126458467762266) (lf 1433647))) (node (node (lf 5301854215) (lf 103366643826858) (lf 3260675) (lf 5301854215)) (node (lf 102815008792731) (lf 129206509461643) (lf 3539287) (lf 102815008792731)) (node (lf 127005338427527) (lf 1540282755446358086) (lf 126454038577176) (lf 127005338427527)) (node (lf 97318524493969) (lf 56631493189671) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1466515) (lf 175925887434784) (lf 3408159) (lf 1466515)) (node (lf 85837127663781805736280084) (lf 8707854109071898132620) (lf 3309929) (lf 85837127663781805736280084)) (node (lf 8560118009301034123400) (lf 51133398212635) (lf 119857371365406) (lf 8560118009301034123400)) (node (lf 133602810945683) (lf 1630362445917274154) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 1105927) (lf 170428060852274) (lf 1990771) (lf 1105927)) (node (lf 14429708435) (lf 127008023044231) (lf 3473719) (lf 14429708435)) (node (lf 2214797329) (lf 63227757748243) (lf 3187075) (lf 2214797329)) (node (lf 1053944578930204810) (lf 14832853149) (lf 119859250413626) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 101716906541208) (lf 2007277) (lf 13624369291)) (node (lf 50029859676187) (lf 8560262142083443769480) (lf 3342661) (lf 50029859676187)) (node (lf 30239724216359) (lf 6241853525) (lf 117657408552976) (lf 30239724216359)) (node (lf 96768768688294) (lf 1585318751787155488) (lf 133056342933606) (lf 96768768688294))) (node (node (lf 9961593105863934033926) (lf 1548349) (lf 3449251) (lf 9961593105863934033926)) (node (lf 102814874558603) (lf 1053962173263995018) (lf 3490139) (lf 102814874558603)) (node (lf 1035927981531652230) (lf 118761685926086) (lf 100066027552796) (lf 1035927981531652230)) (node (lf 1466419) (lf 127558852821190) (lf 1466419) (lf 1466419))) (node (node (lf 14161436819) (lf 1679561) (lf 3227941) (lf 14161436819)) (node (lf 8117414157133615939732) (lf 13960339658) (lf 3457387) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 12765570287405265141786) (lf 1294366) (lf 58827831894059)) (node (lf 133603213598867) (lf 129758144512202) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 1368199) (lf 12282388647) (lf 134706483716307) (lf 1368199)) (node (lf 14429905055) (lf 5973286983) (lf 3391803) (lf 14429905055)) (node (lf 88521357631633) (lf 133605361361107) (lf 3383707) (lf 88521357631633)) (node (lf 4094042157) (lf 778327) (lf 117661569302606) (lf 4094042157))) (node (node (lf 2080514055) (lf 32439015923739) (lf 1810621) (lf 2080514055)) (node (lf 32437673615371) (lf 12175328519691929477130) (lf 3244363) (lf 32437673615371)) (node (lf 56628003266567) (lf 16443416787) (lf 1179664) (lf 56628003266567)) (node (lf 1450033) (lf 194621209362531) (lf 1450033) (lf 1450033))) (node (node (lf 936845489248239752) (lf 4094074909) (lf 3383707) (lf 936845489248239752)) (node (lf 102815008776331) (lf 6241787981) (lf 3375457) (lf 102815008776331)) (node (lf 7046897705) (lf 5973401625) (lf 119857237147676) (lf 7046897705)) (node (lf 63225878470707) (lf 1908841) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 117108525703317) (lf 1630279) (lf 3162407) (lf 117108525703317)) (node (lf 1302559) (lf 5436465229) (lf 3285391) (lf 1302559)) (node (lf 10994736881380184383498) (lf 120960977551514) (lf 126455514972206) (lf 10994736881380184383498)) (node (lf 3825639475) (lf 1941613) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 221195) (lf 3825655849) (lf 134156727894226) (lf 221195)) (node (lf 963870386017157254) (lf 14027399367) (lf 3473729) (lf 963870386017157254)) (node (lf 88521156264080) (lf 133605092909203) (lf 3506559) (lf 88521156264080)) (node (lf 12684992683) (lf 6376087631) (lf 119861129461846) (lf 12684992683))) (node (node (lf 3154370571) (lf 1414162721943142426) (lf 3129438) (lf 3154370571)) (node (lf 50031738707979) (lf 129207314784459) (lf 3359063) (lf 50031738707979)) (node (lf 127005338443943) (lf 1761367) (lf 102264782405656) (lf 127005338443943)) (node (lf 401453) (lf 16242229475) (lf 401453) (lf 401453))) (node (node (lf 5570256915) (lf 12685107357) (lf 3244315) (lf 5570256915)) (node (lf 120409073868939) (lf 14832738507) (lf 3162467) (lf 120409073868939)) (node (lf 12416589993) (lf 119311374647496) (lf 100066161770526) (lf 12416589993)) (node (lf 102816619602099) (lf 15638003880) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 14429659283) (lf 12027736546106405347334) (lf 3359023) (lf 14429659283)) (node (lf 10738720922) (lf 663629) (lf 3506545) (lf 10738720922)) (node (lf 129205167038635) (lf 6241869909) (lf 113261912113206) (lf 129205167038635)) (node (lf 12685058227) (lf 15906726093) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 202317388120112) (lf 1204359)) (node (lf 14429659271) (lf 127008023109831) (lf 3309875) (lf 14429659271)) (node (lf 270367) (lf 114912656949392) (lf 3342709) (lf 270367)) (node (lf 129205167022219) (lf 12839352759550854397980) (lf 1490998) (lf 129205167022219))) (node (node (lf 11476770955) (lf 101717107875993) (lf 16443662549) (lf 11476770955)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 3195205) (lf 7969822190145161560200)) (node (lf 1482925) (lf 1089990970954113170) (lf 100065222246416) (lf 1482925)) (node (lf 3288719403) (lf 6241853521) (lf 128657491050586) (lf 3288719403))) (node (node (lf 5301985287) (lf 103366643826842) (lf 3293443) (lf 5301985287)) (node (lf 120407194837147) (lf 129207314768011) (lf 3211609) (lf 120407194837147)) (node (lf 127005875298439) (lf 14564384979) (lf 128653061865496) (lf 127005875298439)) (node (lf 97318457409680) (lf 1612345848116297766) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 1728659) (lf 175925887369248) (lf 3490079) (lf 1728659)) (node (lf 85837127663781805736280076) (lf 1695823) (lf 3342697) (lf 85837127663781805736280076)) (node (lf 1400875) (lf 12765570287955625001034) (lf 126454441230366) (lf 1400875)) (node (lf 102816619585683) (lf 1630361895557480490) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 319495) (lf 170428060852262) (lf 1666395641519816786) (lf 319495)) (node (lf 14429905043) (lf 963883583378350214) (lf 3506487) (lf 14429905043)) (node (lf 270361) (lf 12470512453668838203410) (lf 3219847) (lf 270361)) (node (lf 3288703019) (lf 14832803997) (lf 126456320278586) (lf 3288703019))) (node (node (lf 13624500363) (lf 1531963) (lf 2007261) (lf 13624500363)) (node (lf 50031738724379) (lf 1663051) (lf 3293511) (lf 50031738724379)) (node (lf 56628003282983) (lf 5973385237) (lf 119856431841296) (lf 56628003282983)) (node (lf 11812593834) (lf 1859683) (lf 1884262) (lf 11812593834))) (node (node (lf 1187857) (lf 4094124085) (lf 3482023) (lf 1187857)) (node (lf 120409073885339) (lf 5436448843) (lf 3244381) (lf 120409073885339)) (node (lf 1384489) (lf 1777753) (lf 102265050841116) (lf 1384489)) (node (lf 32439284441139) (lf 127558852821158) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 10182981059645284720658) (lf 1745097) (lf 3260709) (lf 10182981059645284720658)) (node (lf 8117414157133615939724) (lf 13960339654) (lf 3539307) (lf 8117414157133615939724)) (node (lf 58827026554891) (lf 120410684874907) (lf 100067235512366) (lf 58827026554891)) (node (lf 837769598330101906) (lf 129758144512170) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 1630343) (lf 101167352135846) (lf 134706483716275) (lf 1630343)) (node (lf 14429905031) (lf 5973352521) (lf 3522875) (lf 14429905031)) (node (lf 88521357598865) (lf 133604958691475) (lf 3408255) (lf 88521357598865)) (node (lf 3288702989) (lf 778319) (lf 119860592590926) (lf 3288702989))) (node (node (lf 3154370577) (lf 1414163272303001642) (lf 16443613405) (lf 3154370577)) (node (lf 50029859659787) (lf 120410416455883) (lf 3342667) (lf 50029859659787)) (node (lf 10847144912192706764806) (lf 14295916693) (lf 85772107743256) (lf 10847144912192706764806)) (node (lf 3288719401) (lf 194621209395299) (lf 3288719401) (lf 3288719401))) (node (node (lf 1204243) (lf 103916399665309) (lf 3162383) (lf 1204243)) (node (lf 120407194820747) (lf 5436448781) (lf 3490145) (lf 120407194820747)) (node (lf 11879653543) (lf 12691760790363645214744) (lf 128653330300956) (lf 11879653543)) (node (lf 63225610002451) (lf 7047274569) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 954862087250813074) (lf 56630151028807) (lf 3162411) (lf 954862087250813074)) (node (lf 2214846491) (lf 5436465225) (lf 3375473) (lf 2214846491)) (node (lf 102816082665643) (lf 990912328639266970) (lf 133052584837166) (lf 102816082665643)) (node (lf 7852171315) (lf 7315742797) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 352267) (lf 3825655833) (lf 134156727894194) (lf 352267)) (node (lf 963870386419810438) (lf 14564270279) (lf 3506497) (lf 963870386419810438)) (node (lf 368681) (lf 133605361344659) (lf 3539327) (lf 368681)) (node (lf 11611234445) (lf 6376087583) (lf 126458199326806) (lf 11611234445))) (node (node (lf 5301854219) (lf 103916399583387) (lf 3162371) (lf 5301854219)) (node (lf 85232590957988797898440714) (lf 120410282221707) (lf 3408215) (lf 85232590957988797898440714)) (node (lf 127005875314855) (lf 12617996333166656897094) (lf 113259898847256) (lf 127005875314855)) (node (lf 401449) (lf 16242262243) (lf 401449) (lf 401449))) (node (node (lf 12013707411) (lf 4094107697) (lf 3490077) (lf 12013707411)) (node (lf 8043492070650799079562) (lf 15906480331) (lf 3342691) (lf 8043492070650799079562)) (node (lf 15637815465) (lf 119311240331416) (lf 102265185058846) (lf 15637815465)) (node (lf 133602945179827) (lf 1925227) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10671562887) (lf 118211393167559) (lf 3440943) (lf 10671562887)) (node (lf 1318945) (lf 663625) (lf 3539313) (lf 1318945)) (node (lf 129204227498123) (lf 6241869901) (lf 117659958689846) (lf 129204227498123)) (node (lf 12148170901) (lf 15906726061) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 1204363) (lf 31339772796967) (lf 202317387923504) (lf 1204363)) (node (lf 14429905049) (lf 118211393151111) (lf 3359031) (lf 14429905049)) (node (lf 2214830105) (lf 1728595) (lf 3252619) (lf 2214830105)) (node (lf 837765199746654346) (lf 14832853205) (lf 113262180548666) (lf 837765199746654346))) (node (node (lf 13624254603) (lf 101717040857240) (lf 16443662517) (lf 13624254603)) (node (lf 1269787) (lf 15638143177) (lf 3227973) (lf 1269787)) (node (lf 12081004712) (lf 5973385299) (lf 102264245534736) (lf 12081004712)) (node (lf 3154468903) (lf 1585318752055656480) (lf 133055537627226) (lf 3154468903))) (node (node (lf 5301985311) (lf 103366643761306) (lf 3326211) (lf 5301985311)) (node (lf 102814874558611) (lf 981897982156300426) (lf 3359067) (lf 102814874558611)) (node (lf 819750800968704134) (lf 14564384967) (lf 1245208) (lf 819750800968704134)) (node (lf 97318457376912) (lf 1612345298024710182) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 12013756563) (lf 175925618933792) (lf 3522847) (lf 12013756563)) (node (lf 6936696433977169445004) (lf 12322848423588720623686) (lf 3359083) (lf 6936696433977169445004)) (node (lf 32438747504683) (lf 12765570287955625000986) (lf 128653464518686) (lf 32438747504683)) (node (lf 133603213631667) (lf 130307900137643) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 581639) (lf 170427993702438) (lf 1666395641519816754) (lf 581639)) (node (lf 12282224775) (lf 1035945575462789254) (lf 3522871) (lf 12282224775)) (node (lf 270353) (lf 120410953392339) (lf 3416479) (lf 270353)) (node (lf 4094009387) (lf 14832738461) (lf 128655343566906) (lf 4094009387))) (node (node (lf 86321394720907) (lf 33539064487979) (lf 2007229) (lf 86321394720907)) (node (lf 32437673615379) (lf 58829979639883) (lf 3342663) (lf 32437673615379)) (node (lf 30239724199943) (lf 14564368595) (lf 126453501706256) (lf 30239724199943)) (node (lf 11812593830) (lf 63229100089443) (lf 1917034) (lf 11812593830))) (node (node (lf 114910844559501) (lf 4094124077) (lf 3514795) (lf 114910844559501)) (node (lf 102815008776339) (lf 6241755211) (lf 3342685) (lf 102815008776339)) (node (lf 3825541159) (lf 5973401685) (lf 113260167282716) (lf 3825541159)) (node (lf 63225610018867) (lf 127558852591782) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 86321931657363) (lf 1745101) (lf 3309861) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 13893189830) (lf 3244397) (lf 8117414155484147122316)) (node (lf 10994520702001000833034) (lf 120960977617098) (lf 117659421818926) (lf 10994520702001000833034)) (node (lf 1089971177462849682) (lf 129758144315562) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 134706483585203) (lf 13356032135)) (node (lf 819742003801768070) (lf 7047094345) (lf 3350935) (lf 819742003801768070)) (node (lf 88521223381137) (lf 133605361377491) (lf 3441023) (lf 88521223381137)) (node (lf 7315365933) (lf 778271) (lf 133054732320846) (lf 7315365933))) (node (node (lf 5301854225) (lf 1414163272303001626) (lf 16443482301) (lf 5301854225)) (node (lf 50031738740763) (lf 129206509478091) (lf 3490127) (lf 50031738740763)) (node (lf 100617059377319) (lf 16443449557) (lf 86871619387416) (lf 100617059377319)) (node (lf 401455) (lf 133606435250403) (lf 401455) (lf 401455))) (node (node (lf 5570207763) (lf 12685107381) (lf 3244303) (lf 5570207763)) (node (lf 120409073901723) (lf 7315628109) (lf 3514795) (lf 120409073901723)) (node (lf 11342766217) (lf 119311441764505) (lf 1277980) (lf 11342766217)) (node (lf 11289668611578937106450) (lf 7047274537) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 10671562899) (lf 56630687948871) (lf 3244331) (lf 10671562899)) (node (lf 1288081172622204954) (lf 663631) (lf 3457393) (lf 1288081172622204954)) (node (lf 129204361732267) (lf 120410617757850) (lf 1425454) (lf 129204361732267)) (node (lf 4094107701) (lf 7315742765) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 614411) (lf 3825639449) (lf 134156727763122) (lf 614411)) (node (lf 1253401) (lf 15638012103) (lf 3522881) (lf 1253401)) (node (lf 160532187676712) (lf 981902380739747986) (lf 83572547584016) (lf 160532187676712)) (node (lf 15906218155) (lf 6376054863) (lf 128657222615126) (lf 15906218155))) (node (node (lf 5301985291) (lf 102816351084699) (lf 3187075) (lf 5301985291)) (node (lf 87421711769747) (lf 129207314800843) (lf 3424599) (lf 87421711769747)) (node (lf 100617059360903) (lf 1540282755513507922) (lf 117657945423896) (lf 100617059360903)) (node (lf 401425) (lf 1892455) (lf 401425) (lf 401425))) (node (node (lf 14161191059) (lf 4094107681) (lf 3522845) (lf 14161191059)) (node (lf 1286173) (lf 14832771277) (lf 3424615) (lf 1286173)) (node (lf 15637881001) (lf 1794139) (lf 113260301500446) (lf 15637881001)) (node (lf 102816485367955) (lf 1630362445917470794) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 12282224793) (lf 127007486189767) (lf 3457327) (lf 12282224793)) (node (lf 2214846493) (lf 663569) (lf 3391859) (lf 2214846493)) (node (lf 102816082649227) (lf 6241869853) (lf 119858981978166) (lf 102816082649227)) (node (lf 16443154611) (lf 130307833036972) (lf 16443154611) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148a2d9c3170695 0xb9a291c1bf036e 0x16de17b85b5872a 0xadc2dcc2a304e1) (w 0xbaa2ddc2ef05da 0x14ca2dec2ef0536 0x21400445bf837e 0x9f41a5831b0b83)) (q (w 0x170e16182b704e2 0x12642e2c51308c1 0x137c284847c8b8f 0x15dc09883c70352) (w 0x148c23ec5ad0b0a 0x60c17585c98602 0x9cc043807b0012 0xfbc0b28287050a))) (q (q (w 0x9c415b83eb075a 0x172e215842504fa 0x3ec07783010235 0x9404b807505d6) (w 0xb8a2e6c0070052 0x9140c3819d0b92 0x5942e6800900c2 0x1726289849885c7)) (q (w 0x94407b85c704c9 0x155c1c88105016e 0x148c2d4856b0b22 0x9417580ef0602) (w 0x1d40048029030a 0xfbc171808d0126 0xb8e15b83eb075a 0x414291c0b701ed)))) (q (q (q (w 0x16a42b585910722 0x22c2e680088b8f 0xc0417545cd8126 0x127e228849e8b9f) (w 0x113c24e45d184ce 0x8740df846504ce 0x151c29985c7020a 0x2342e785850ad6)) (q (w 0xb8c0c181810012 0x10541b785cb0b9a 0xadc1f783eb0826 0xa1413e828704e2) (w 0x10bc216842b04e6 0x912171c427084a 0x118407b85c7014e 0x6fc133849908a6))) (q (q (w 0x14cc1c88105043a 0x16a42c2856b0a8e 0xbb42e5c30308c3 0x2413880950122) (w 0xfac16182b70b86 0xd2c18d84170826 0x10ac1a682e30b66 0x99a171c425085e)) (q (w 0xa8c1ae45b3837e 0xfac17484130696 0xf2a151c4250856 0xa94176435d876e) (w 0x174e2dd834a8b9f 0x170c1acc35904e1 0x174c20983eb056e 0x11ea2e1c4250856))))) (q (q (q (q (w 0xe5c1d5447b8a26 0x172c15545d5820a 0x16ec00880950122 0x10bc18d84170012) (w 0xadc13885cf057e 0x170c15182c3084a 0x134a151c4250ba6 0x144421d42ab8b8a)) (q (w 0xc0423045bb88a6 0x11861b785cd05d6 0x17522e1c51309a5 0x15ac2e382ab8556) (w 0x134c28985108b97 0x174e1d585cf8876 0x172a248c5130921 0x175617582f10102))) (q (q (w 0x47c25484d108dd 0x11822ecc2690baf 0xfbc143842f0baa 0xadc216836f0856) (w 0x1382230c27d04e2 0x176e1e385d5889a 0x6042bb81b708f9 0x594142827308c2)) (q (w 0xadc1f583ad07de 0x1186215827d04e2 0x11f60c2808d0011 0x172a155c2ab01ed) (w 0x21c2e682eb05e2 0xa1c217846108fa 0x10b41b7842b07de 0x105413e8271056e)))) (q (q (q (w 0x9c415b83eb0826 0x10ac17182a304fa 0xa8e2d08427084a 0xbba171c27305dd) (w 0x5641ed44618692 0x172e18b836e88fb 0x16e617682d90b71 0x16ba2e6c2d905d9)) (q (w 0xc0c13842a38546 0xa3a180c3010bbb 0xedc2efc2ef0b7a 0x178600182c307d6) (w 0x17842f1c0150011 0x119a19dc42b0676 0xadc2ee446788a2 0x13ba2eec2ef05da))) (q (q (w 0xfe423584ef8a0e 0x13bc25345e1823e 0x65c277c26907f2 0xea4203834f06fa) (w 0x134c27a82650756 0xbfc2dd83930932 0x17961c9810f037e 0x6a22f3c1810361)) (q (w 0xa442f245e98262 0xafc15b85a904e2 0xcec2ee853305de 0xcee21285af0546) (w 0xafc1b7841307d5 0xbb2209c42d0856 0x79c12145dd85e2 0x17b60db82668bd7)))))) (q (q (q (q (q (w 0x113c2f7c51b0875 0x17ce2e385f188ca 0x17d603b8061048a 0x12fc1a982e30681) (w 0x1084225854707d2 0x18c03285170bea 0x3ea171c3930876 0x10bc17145f580c2)) (q (w 0xc0c29942e38826 0xf1c13982ed0bca 0x522181c2910262 0x17960d681b102aa) (w 0x161418185f78aee 0x112c26f80890b5a 0x142d4843b0a2e 0x10ac1f683ad0726))) (q (q (w 0x17ce1c985f28607 0x17ca2fcc39301ed 0xadc12182710606 0xfb41f783b7082a) (w 0x1094217833b05c6 0x16bc209842b0546 0xe441c9859a8547 0xc0e2dc82ee85c7)) (q (w 0x85219dc2c105dd 0x104e09e83cf02be 0x2220ac143079d 0xa142d145b983d6) (w 0x124424c45f38b36 0x17f60a083cc8bf7 0x13522ffc25b0489 0x180e24e860189ae)))) (q (q (q (w 0x122225bc4d7096d 0xe642b1444b8896 0x131e28984c68913 0x143c249460589a6) (w 0x182606080088c0f 0x13cc23640bf817e 0x1b6036811f08b2 0x10ea174c28505d1)) (q (w 0xad41b944598a2e 0xd5c1ac45178712 0x182e226847e86b3 0x18362af83a10b25) (w 0x18341d1839f0ac1 0x18362898486873f 0x1846106860f8932 0x12ea25fc509097d))) (q (q (w 0x13e428c44bb8a26 0x120223fc43b08fe 0xe24138448188a2 0x12ee25d84d28713) (w 0x3ea227c44f08c9 0x128c134446581a6 0x47c22484708947 0x9a40fc85d68893)) (q (w 0x175e160837288e3 0x90a309c46106ed 0x162230ac2450052 0x33c00445898726) (w 0x6040d5461781a6 0x186e0a081ae8c33 0xbb230ec50f0991 0x9f4176461f850a))))) (q (q (q (q (w 0x122624485608c43 0x12241d0839d0b35 0x1586160836e8913 0x1442311c1410361) (w 0x144621d82650b92 0x6b22e4c3af0acd 0x135c28d462582fe 0x189e22684f68a37)) (q (w 0x18a6136826f0609 0xbb2273c51309cd 0x48c11345138512 0x6cc0d742278452) (w 0x140628485008453 0x6b2315c28705d9 0x142c21e462d82ea 0x18be08f800108d2))) (q (q (w 0x13fa0b6c16902da 0x10f400044ff8a1e 0x54176443d887e 0x18c60cc818a887f) (w 0x8e2319c21d0a8d 0x15da2fdc2630bf6 0x165a31ac59102d6 0xe542bd4597872a)) (q (w 0x18e61ca85988c6f 0x18ee1c883950b29 0x125231ec02d0491 0x87429f445188a2) (w 0x18fe09883c6892b 0xbba245c44d0915 0xac1f846418586 0xafc17746438052)))) (q (q (q (w 0x191e1c985928c8b 0x19261ca82e3057e 0x6c2226c44d0935 0x113427b464b82ca) (w 0x13de17f8408889b 0xe22326c3970ab5 0xe261b78387870e 0x82a323c3950c8d)) (q (w 0xdc2327c2630c1e 0x13e4275465181b2 0x13e60d081ac89d7 0x5540d646538336) (w 0x122e24584e08cab 0x13a2270c1d3046d 0x114411a44e98a1e 0x19661c8858a8caf))) (q (q (w 0x169232dc3910b45 0x142c258465d8722 0x197e15f83768963 0x137a330c31706ed) (w 0xa1417744df8a12 0x198e01481ac8a13 0x8aa332c1250391 0x4840e2422b8242)) (q (w 0xac17541c5838e 0x199e0c181b0838f 0x7360e681d10c5d 0x3ea334c0d501f5) (w 0x79c124466b81a2 0x16ac09885748cdb 0x121c105820d03a6 0x114e133849908a6))))))) (q (q (q (q (q (q (w 0xbba2bac2ff0755 0x135c27d45ab8056 0xce619c841a89f7 0x183e105860f04cd) (w 0x15b62b680350a49 0xb6e1bb82db06e1 0x118a337c1e70841 0x173c1d346718a1e)) (q (w 0xa9414d83ce8ce7 0xdbc01582c88ceb 0x105c214467786e2 0x35c122467983fe) (w 0xf9411984108cf7 0x132633884c88cfb 0x19c615780ab06d1 0x17d233fc0a901ed))) (q (q (w 0x19540d846818226 0x145628a843a8cab 0xe9e1b38605074d 0x107226ac4fb09a9) (w 0x30c07d44fb83ce 0x1a0e06280fa8c0b 0x1302342c1850cd9 0x146e1a0843b0a36)) (q (w 0x9a22f8c5f10a45 0x109420d44ab8956 0x121e2e184868d0f 0x130228cc5190875) (w 0x6142dc44c189ae 0x8ec228851c8b87 0x3f407d423b8876 0x123e250848e8d13)))) (q (q (q (w 0x1a2e21d820b0a3a 0x83a346c0150695 0xfec138468f891e 0x1a4e09e83cc8d23) (w 0xf42253c4a704d1 0x11f41e846958512 0x143c28a447d8796 0x143e11c84938926)) (q (w 0xbaa34bc2030489 0x12a413446998586 0x132e26b84ca8953 0xb1a34dc0db06ed) (w 0x1a761f683eb005a 0xb9a249c493046d 0x9dc2db469f84ee 0x1a8e142834a8d43))) (q (q (w 0x148a352c21d04cd 0xe5c155439d873a 0xe9e1c883a68557 0x2222c4450001) (w 0x11040004447888e 0x622180008883 0x47a221c469023d 0x11b408f446988d6)) (q (w 0x47e237811e88d7 0x10ea134c4a504d1 0x135c22e443b8a3a 0x117e250845e88bb) (w 0x1152236c50b09b5 0x142c23944558a16 0x11ce285847488df 0x1102134c50d04d1))))) (q (q (q (q (w 0x141c23444418a0e 0x11d628384a688d3 0x11aa000c4f30001 0x1344256446b89e6) (w 0x111626884448943 0x111a252c4d10951 0xccc33c4447892e 0x129e1d0851a892f)) (q (w 0x98a254c2af0d3d 0xa40c444ad84a2 0x9140cd818889a3 0x16ec24c44d78492) (w 0x1136226840689b7 0x3ea242c4450909 0xcc419c44f3814e 0x107419984208673))) (q (q (w 0x141e06080fa8667 0x142e04780890011 0xc7a286c4db04cd 0x1134132451b80d6) (w 0x148e22384b88a3b 0x29c33cc30706e1 0x113c07b469f867e 0x127c13146a78bde)) (q (w 0x136e26d82628d53 0x9ea355c0d706e5 0x9c2356c447095e 0x98a1c6c38d071e) (w 0xc2419f438f821a 0xd2c03283228d5f 0x1ac61db83ea8647 0x1ace21283110835)))) (q (q (q (w 0x77435ac4270839 0xb4c16782e68d6f 0x1ae616e82c885a7 0x11d623a84cd0709) (w 0xace173801f0565 0x133616b82cf07bd 0x10a2272c44909c9 0xa7c1e6442983fe)) (q (w 0x10cc122429f87a2 0x1af606682448d77 0x92412381fb03dd 0x109c0f0841c8d7f) (w 0x1b0e06582468d83 0x1b161638007063d 0x1b1e13682810645 0xdca30ac1e70c29))) (q (q (w 0x79c10a46c98592 0x1b3622485048d97 0x5c6234847702e1 0x128a23bc5cf0751) (w 0x3ea258c2b30962 0x5c0a345cf8226 0xdba367c3cd0796 0xc2c1a146d1860e)) (q (w 0x1b5606483708da7 0x90c123806703dd 0x10c22384b48daf 0x9dc36982b3007a) (w 0x1164280840c8567 0x12d618e8420881b 0x9c236cc23107c9 0x79c12246db85be)))))) (q (q (q (q (q (w 0x106c28d841c8dbb 0x1b7e15f82ea8a37 0x61a370c2850795 0xab417746e3833e) (w 0x1b9e1a9833e8dcb 0xa3a374c07d0011 0x125c21c46eb802a 0x6ec0de84488ddb)) (q (w 0x17462e884d88ddf 0xd6e135826f06b5 0x1bc6177802b01f5 0x75a379c1eb0491) (w 0x13541d541d78906 0x1bd60a286948907 0xf3a36ac31d0da9 0x19020a2c1450512))) (q (q (w 0x19435146f7850a 0xf2c153847c8df3 0xb8617082708df7 0x102237ec2f10555) (w 0x141c37444d589aa 0x16e412246818d02 0x1c0605683668dff 0x4c381c0650011)) (q (w 0x6bc0a183b88e0b 0x2442be47078302 0x3ea326c64d0726 0xbdc2e946098c12) (w 0x184e16086128e13 0xcb40fc805700d9 0xd9c0a881950142 0x98c13280e501c6)))) (q (q (q (w 0x134c24f845f098e 0x11c202bc25109b2 0x5440ca82d5065a 0x14e2036c0e501c6) (w 0x14942a5855b0d02 0x43c0848105021a 0x4c00440a181fa 0x3960b281ac81c7)) (q (w 0x111a0cac1850491 0x6c20fcc0af0166 0x2d422242d587d2 0x87c131432d8162) (w 0x7ec124445f849a 0xe9a263c24708e3 0xcbc20d43a786fe 0x604123432f866e))) (q (q (w 0xcbe1db832e866f 0x6c229cc1830bc9 0xdba2a5c1af0c62 0xb2a318c37300d2) (w 0xb7416342d985b2 0x912340c3f107da 0x19c121470b83d6 0x4a40d8470d848e)) (q (w 0x1c461cb856a8e1f 0xdc2389c0610011 0x2540044715870e 0x11a42594717811a) (w 0x12ce382834a88d3 0x193a1e3c48b078d 0xc3c38a448b843a 0x92c0e5848a8c9f))))) (q (q (q (q (w 0x183a245c2470492 0x1844133460f843a 0x1c6e03180088e33 0xddc1b983310db5) (w 0x1b6e17782eb0536 0x4c17786490a95 0x1c440018091002a 0x106c0ff81ec8c93)) (q (w 0xb64176471d8842 0xa42a542d985de 0x1844131471f8362 0x1792308c251043a) (w 0xac01482ef050a 0x354004472181f6 0x22c391c0fb0122 0x1c96323863b0e22))) (q (q (w 0x1082393c3170841 0x7fe18b841b03fe 0xc5c0ff81ed0841 0xe4c048859283ff) (w 0x1afa394c3950e22 0x183c29e472b82fe 0x1c440d781b30102 0x3f41c983950b26)) (q (w 0x165e2cb81d30e4a 0x35c045872b0011 0x164c38885970b0e 0x81431d8393072a) (w 0xb40d845978e52 0x1cbe04580088e5b 0x1ca42cb86610e5a 0xe4c1ca85930c76)))) (q (q (q (w 0x34400445978e22 0x18ec388872d81aa 0x164c39787108e63 0x1cce3948393072a) (w 0x3f408986110a9d 0x99c0d981ac8e6b 0xdcc306802d0932 0x46c10e838b041a)) (q (w 0x165c094872501fa 0x1cc439980810a7a 0x1c441c985930e52 0x161c39a863b072a) (w 0xe4c2c980810a7a 0x1ca439885970252 0x161e1ca87110e4a 0x14f42c3817f0915))) (q (q (w 0x1ca439887330102 0xe4c1ca85930e22 0x18da2c3c72501fa 0x164c38885870126) (w 0x152a2c3c393072a 0xb0436d4593827e 0x22404780090b2f 0x161a31bc7110b0e)) (q (w 0xe4c2d047258b2e 0x1c44392872f0e53 0xf941e084088e4b 0x18342738627041a) (w 0x19d424c849b0b3a 0x14ac18284950b66 0x6cc02881650b3e 0xab415f82b505e2)))))))) (q (q (q (q (q (q (q (w 0xbbc17681af0362 0x54009807d0c9a 0x3f431b87250122 0x161c388839301f6) (w 0x34432480088783 0x161c1e080d701aa 0x10842d340d18e22 0x150430781cb03a6)) (q (w 0x5fc2c5857f0102 0xbbc1a481830772 0x2404985e5005a 0x1c442c380910116) (w 0xe4c1c880d10b36 0x1c621e0c1b301fa 0x6c4094852b843a 0xf0414282ef005a))) (q (q (w 0x15fc04085410366 0x24404580090126 0xe4406883930b36 0xf0607e87110b0e) (w 0x74c1d783c7041d 0x48c0f684210b4e 0xa141a481490772 0x169417782730be6)) (q (w 0x162c0948183005a 0xf0431281af035a 0x22c00480930afe 0x3441c9859b0122) (w 0x1c8438885870722 0x244049808b0012 0xe442c380d10b36 0x1cba068c7110726)))) (q (q (q (w 0x1c4437883c18122 0xf1e171863b050a 0xf2c1e88159028d 0x162c30885528797) (w 0xf0430b85410182 0x15022c3c0fb0102 0x2440408587021a 0x15c417187110262)) (q (w 0xf1e1e3865b01a2 0xb8e17180930e21 0xe4417183c70afd 0xfc437183ea85c7) (w 0x161e14283d0878f 0x16240b582510bf5 0x3ec38880a701ae 0x41c068856f0e22))) (q (q (w 0xb8c17782bf0b3e 0x1252083c3930c8e 0x1a0c2a844958726 0x5429f8495020e) (w 0xe4c171871100fa 0x19a4004808f0afa 0x1c8c1c982e30e22 0x1c4433582e30e22)) (q (w 0xa141e5410785c6 0x4cc096862e85c7 0x41c07c8710825b 0x4ce239844281f3) (w 0xc12239c1b70a55 0x24c2c242df85be 0x3e430944958e22 0x14fe24081a88a57))))) (q (q (q (q (w 0x4c408380fd08e5 0xe442a04473892a 0x15461c88570892b 0x344295849508e6) (w 0x24400487110102 0x822239c7110116 0xb04004452b83a6 0x114a2b8c5090adf)) (q (w 0x1a6c2c681b7043a 0x160407e82ef0692 0x198404085430ae6 0x24c2b880090582) (w 0x11cc045809101a2 0x114e07c8711020e 0x1a92245c0fd0915 0xf94276849f036e))) (q (q (w 0x3f4245865902d6 0x41c0408495055a 0xb0c32e83ad005a 0x2441e5808b0012) (w 0xa1438880f90126 0x114c32d850901a2 0xe442bf40f988e6 0x3e40688550820f)) (q (w 0x1c440498453020e 0xe2c1b940d18c72 0xcc41b940f9818a 0x26a083c69b0642) (w 0x1ca2229c003000e 0xcc419040d181a2 0x122e032841e88e7 0x125613883130e29)))) (q (q (q (w 0xb761f682dd07e1 0x13b601c80470a41 0x13b42af80350a51 0x14a617c840889db) (w 0x11e22a8c6570875 0x62a0b7c16f088a 0x35c12444798336 0x15ce32982468ae3)) (q (w 0xf322bec06b06ed 0x96436b4589876e 0x1676198831e8b37 0x5dc2cfc3fd07d9) (w 0x15ce0ba85728b4f 0x15322d9c13f035d 0xabc17345f386fe 0xddc16d82c885cf))) (q (q (w 0xb6e1d785808593 0x6c22c0c139035d 0x60434045fb8286 0x183e00985e68c1b) (w 0x6ba308c143035d 0xbdc1d446138026 0x18be15783688c4b 0xa76153829d06b9)) (q (w 0xa9e15b83fb0d61 0x8d42a4824b01dd 0x145411d8607015a 0x170c01480250aba) (w 0x2416183f102ca 0xcd418a85630912 0xccc0e583390626 0xa9c1388687076e)))))) (q (q (q (q (q (w 0xedc142828904fe 0xb403185e284ff 0x9c41898686854f 0xa34002831e856f) (w 0xa2c18d8008862b 0x9c415d83148517 0x1a7418e80088577 0xa2c15d826b0506)) (q (w 0xb415384210666 0xa2e13f83b707ce 0xa9e18e82c50011 0x10ac20d42bb8d8a) (w 0x9b414082830576 0xa2c16e83ed04fe 0xb7415b82bb876e 0xa3215bc3b70516))) (q (q (w 0xadc16380030d66 0xa2c16e82bb04e2 0x1aca145c27f076e 0xa2c3588691076e) (w 0xadc00a828c856f 0x6cc029428d84fe 0x156423f81a909da 0xfc40b28183004a)) (q (w 0xe7c150829b0516 0xa7c094828104fe 0xdd213fc3b7051a 0x106c2108067086a) (w 0x1c14210429b863a 0x49c09d83c703d6 0xfc4358819f084e 0x2414d851b076e)))) (q (q (q (w 0xa04141829f04fe 0xa2c358828d04da 0x1adc093427f876e 0xc0c1817d0796) (w 0xd741db83d102b2 0x50c0c3417d84fe 0x107403581e10012 0xf4409284270836)) (q (w 0x5f60be827f076e 0x6a423d84f509ed 0xaa402985210372 0x5dc2ac83db054a) (w 0x5f40938199033a 0x56409483d302ca 0x9fc1ae83b707a2 0x68c00983ca82fb))) (q (q (w 0x14c290419987a2 0x101420181b305f2 0x157c1cd85bb09ea 0xa9c16180270ac6) (w 0x6642ac81430012 0x109c20d841d03ba 0xf6c09382a50552 0xf440ac83d307fa)) (q (w 0xfcc1f8827f06ba 0x14e1db817d07da 0x78c0ccc3fd024d 0x9fc1ae83d102b2) (w 0x14c1db817d07da 0x1074213819880a7 0x5640be83ed00a6 0xedc13f835d07a2))))) (q (q (q (q (w 0x43410e850c80a7 0xebc2ed851882fb 0x67615283da8333 0x16840dcc3530a8d) (w 0x78e1dc842083bb 0x7c610a806303e1 0x15a213fc1830359 0x5640d7405380a6)) (q (w 0xb2c2de428182ba 0x5fc38d426b84d6 0x1482141c245048e 0xcfa145c105021e) (w 0xe64357428d8742 0xa861cd86708537 0x1b4a153c39b0951 0xe5c2f742b78742))) (q (q (w 0xace1d182b28577 0x1892163c3930dcd 0x1c39542dd872a 0x15e0568056862b) (w 0xffa19cc2510a21 0x115c025419f833e 0xde41b8404b8882 0xdd61d783c486bb)) (q (w 0xa3a1cac2bf0db5 0xf6a1ccc2d904d6 0x3ea1cfc3cd053e 0xb40c343a18e5a) (w 0xf620c3c3ed07d6 0x1c6c10a43a389ca 0x100e15f85bc87fb 0x10ae00182c30bbd)))) (q (q (q (w 0x37221ac2af07c9 0x18412240dd80c2 0x11ee0ed812688af 0x11fe06c857d0489) (w 0x1a32244c3170835 0x3341b944a9862e 0x13b6030824889cb 0x12aa27bc0130d95)) (q (w 0x794276450d8dde 0x146e0ae839e89db 0xdda2acc137035d 0x1c140f1457d855a) (w 0x78e0f386cb0282 0xbaa1aec30706b9 0x74c10545c3805a 0x178e12b82448bb7))) (q (q (w 0x9c2312c69709f5 0x2a42a946218c42 0x2dc2a44637816e 0x2ac2a64639815a) (w 0x149c01a855c8c77 0x192601a85628c8f 0x16b229fc53f0875 0x14b2326c5850262)) (q (w 0xfe420246498c92 0x195e0c0865487f3 0x9920bdc17b0b3d 0x744107459f836e) (w 0x122e38d848a83a3 0x107a03dc07b0b81 0x494115441f83ce 0x3b61bc80ec8457))))))) (q (q (q (q (q (q (w 0x182232cc0d10b75 0x197603e865b8bea 0x5ca330c6590931 0x1a5200ec1a9003a) (w 0x50428d46698286 0x4d228dc61b0bfa 0x99a09ac1a9001a 0xa041cf45fd8cc2)) (q (w 0xa7c1384281879a 0x110c2378134853f 0xf3618e8650826b 0x71e0e3863d05d5) (w 0xff60a0866707f9 0x11da237c2d709dd 0x13ac1f044ef86fe 0x194616087048c7b))) (q (q (w 0x136a330c0b30879 0xb621cbc397020a 0x17940018017802e 0xccc18f44db8362) (w 0xdfc38046678842 0x108e19484228cd7 0xb7e2de82df05d5 0x110c330c0af0cc1)) (q (w 0x15460b585508ce3 0x108e20784230821 0x112423685050762 0xec22245058886) (w 0xa5c1ec46818082 0x64c0cb8407080a 0xedc212829e8327 0xfc401486da853f)))) (q (q (q (w 0x9a42628354884b 0xd560b5823484d3 0x1a4a262c0790011 0xfec14f415f82be) (w 0x145427483e4853f 0x80410a43fb875e 0x7a425a41fb83f6 0x76624281d883d3)) (q (w 0x18b2100c17f0d85 0x116c05e42158382 0x1640ec40bd8882 0x11060e081ac83b3) (w 0x110a22dc2770c7d 0xbfc1d444858432 0x18b60238598896b 0x156231fc6330b09))) (q (q (w 0x6dc28845598386 0x1a46023856a8d0f 0xf9e01683e70d71 0xe061c183810955) (w 0x9ea0f8c13d03e1 0xb341b443838526 0xdf428a84770c3a 0x49c23d85e2859b)) (q (w 0x11ee1be85d886d3 0x124a2ecc6350b5d 0x864224469383a6 0xd4417a85d28d2b) (w 0x1a5e084833885eb 0x2e605c80bb0889 0xdd205dc37f0541 0x5ac2d742a18262))))) (q (q (q (q (w 0x43429b469b8b22 0xbdc2cc469d820a 0x42c29b46a58752 0x40428f41038206) (w 0x1a7a081c1030a42 0xde422c86a7097e 0x4061a981010ce6 0x149a085c19d05d9)) (q (w 0x3dc01a852d016e 0x1b1c32882e886a7 0x1bec23e819d0d46 0x6761cf82850dc2) (w 0x1c5a0f8c12303e1 0x17cc2c542e98dee 0x326064800888fb 0x14ca290c2bf078d))) (q (q (w 0x154a01bc599006e 0x16622f9c67f073a 0xb9a01cc5330072 0xe4433542e78736) (w 0x194608985068723 0x189222bc06308ad 0x1424541db83b6 0x47608e81928917)) (q (w 0x106a0c9c3930969 0xe6c3174393876e 0xcc413786c88737 0xe9a20dc2c90642) (w 0x4dc30c43a7815a 0x18660f28008896b 0x75a312c141073d 0x5640ce40018002)))) (q (q (q (w 0x8da0acc6e10b0e 0x11c2bb419d8152 0x18b42b541d78b32 0x18be1bf85a88c5b) (w 0x49a01bc0370ad5 0xb40d6466b82ea 0x1abe0db81a88d3f 0xda229dc10d0a75)) (q (w 0x772358c24704b2 0x5e41b446b780fe 0x145c13841798d62 0x1864122436984fa) (w 0x34c06585488d63 0x120e24184088d73 0x1522361c0930b41 0x157a2a4c109020a))) (q (q (w 0xe2c1b846c5820a 0x1b2608285648d8f 0x14d2369c25b0d61 0x2236bc109021a) (w 0x1b9e2a486e3818e 0xf8421183f70d99 0x6142d885af075e 0x7dc0e581e702ca)) (q (w 0x92c2f68245048e 0x1a1c24c84e909fe 0x5e40a685bb0a2a 0x1ac20a6c5770b5a) (w 0x15dc0a686870496 0xf5c1ea847a829b 0x15d420484770656 0x16ec27a84d305fe)))))) (q (q (q (q (q (w 0x14cc2e785c688f7 0x17bc22785a908f6 0x155c343824d049e 0x15dc0db85910d2e) (w 0xf941e1853e88f7 0x16642d785d90b6e 0xdcc15682c1058a 0x13a42ab847b0716)) (q (w 0x17bc28a8697096e 0x16b42c88577036e 0x18d41fc43c3829a 0x13c408f81a907ae) (w 0xb3401d8681025a 0x154044856b016e 0x10ec24085bb09ea 0x1644343824d049e))) (q (q (w 0xfea02ac577036e 0x166415f85af0bb2 0xc642d885a10d42 0x18c41b886d5055a) (w 0x155c02a85a90716 0x6dc2f78697096e 0xf0c00485910aee 0x5e202ac5ad029a)) (q (w 0x53602a817f0caa 0x8542ac85e3024d 0xdfc23b82ff0a66 0x8543698556842b) (w 0x151a0f2c00903ca 0x15ac2d0810100f2 0x7942d48089011a 0x1e602a814d0012)))) (q (q (q (w 0xbf419381f30a19 0x98c33982cd0926 0x1a5c05684ef0722 0x16ec24c825106fe) (w 0x15d2056c5ef0996 0x173c088853303ba 0x16ec26985c701f6 0x2b42ab85ef089e)) (q (w 0x171a080c5910b52 0x17bc22781010126 0x5362cb810180f2 0x1684049867f0ad5) (w 0x155c1b982ad0d42 0x11d20f2c3790b22 0x12dc17a827705a6 0x134c16e832b0bde))) (q (q (w 0x11d210ac7090b76 0x101c20482d707aa 0x6cc34f8372859b 0xcac0f280df059a) (w 0xbdc38482dd06f2 0x4041af814d0b32 0x134c27a844f096e 0x1542d685bb0bde)) (q (w 0xe2c2ab414d80f2 0x6640f485b083cb 0x16bc2a582730252 0xbc436f82ed0772) (w 0xcf20f4c5ad08ee 0xe9417682730cf2 0x1bba17ec37905e2 0xe041cb849303e6))))) (q (q (q (q (w 0xc6612886970152 0x6b407582bf08f1 0x6fc29981170bbe 0x155c166806f0366) (w 0x7741a783510632 0x7a41bc82fd0ba6 0x2402a80890ad6 0x16ec27a85a1029a)) (q (w 0x1e42c885ef0982 0x156080835f0b5a 0x77418c80770ad5 0x1c2417a821505ba) (w 0x4041af80550b32 0x16b42d085bb09a6 0x53400480790b22 0x1560a68009011a))) (q (q (w 0x29c06986a70ad5 0x3042e3407980aa 0x113c2d480ad0aae 0x15aa046c5910bde) (w 0x113c04680d50bf2 0x23605385a10bde 0x29c35380930ad5 0x1c4c02a8079011a)) (q (w 0x1944004405580aa 0x15ac046c08900f3 0x43c08285570a66 0x8e202ac0550212) (w 0x1a4210410184a2 0x43428f406780ce 0x32c3734069821e 0xebc21a414d8a92)))) (q (q (q (w 0xf1c14483ba83d3 0x85600182bf0c8a 0x6bc0d8815b0cd5 0x1c06d8106859b) (w 0xaf615e836e820f 0x2217ac0d50bad 0xaf433b42fd8df2 0xc6637b83bc857b)) (q (w 0x41a0afc15f03e1 0x5fc2f241078582 0xe4616582ee83e3 0x14c202fc05f00e9) (w 0x4142b143a5821e 0xf1e08285668787 0x15121fcc0ff0aa5 0x2040344479821a))) (q (q (w 0x124e17b859488f7 0x3442f786010d49 0x143606886a489e3 0x157a2cac0d10be1) (w 0x6dc13045b785ee 0x16ee082856a84c3 0x14922e3c63f04cd 0x19aa292c52f0262)) (q (w 0x80437f45d783c2 0x91c2eb82448be3 0x18d62dc84d68baf 0x17c610086e30be1) (w 0x1a9a335c17f0011 0x25402a467781a2 0x34407b467981a2 0xcf6068833c81ef))))))))) (q (q (q (q (q (q (q (q (w 0xd9a1d5c0d10755 0x3441b2436781a2 0xea606883a886cb 0xd0a1a0c0d10681) (w 0x34419f434381a2 0xdae068836a867f 0x15d2339c0d10ce5 0x34433f457581a2)) (q (w 0x1a2e068868a8cff 0x116221dc0d10875 0x34428a445981a2 0x17be06885ee8a2b) (w 0x8ea28cc0d10a31 0x344169423b81a2 0x12c606884b085a7 0x174a02bc0d100ad))) (q (q (w 0x3440cc45d381a2 0x1036068840c8333 0xce20bec0d102f9 0x34423b433981a2) (w 0x1546068855088ef 0x13ba288c0d10a21 0x3441fd44ef81a2 0x14fe068853e87f7)) (q (w 0x1a5a287c0d10a1d 0x344343469781a2 0x1a4e06886928d0f 0xd4a2f9c0d10be5) (w 0x344241435381a2 0x15606880548907 0x2b2352c0d10e11 0x13041a040ad81a2)))) (q (q (q (w 0x1a9e0d7857681a3 0x18ee07b839d0c75 0x102420381970745 0x1b4e01780e88d9b) (w 0x15da301c6030755 0x9942cf81b30c36 0xea416b84068c37 0xbee17d84d309ea)) (q (w 0xbce179837d0751 0x2620c1c1830c45 0x6a204cc003000e 0x54c1d141a9829e) (w 0x4d60d481348747 0x3c20d4c2c501f1 0x34c0ca404f809e 0x656214843881e3))) (q (q (w 0x1792214c16b0475 0x15cc09346e38302 0xc122b9c17f0caa 0xebc2d7430580a2) (w 0x1326264836a8dcf 0x8e60cb81910471 0xd0a0bcc0d302f1 0x18ec2c546ef8612)) (q (w 0x189c28c45f38be6 0x1bde0df84068c77 0x10ea0bbc1770881 0x13ac28c44418d52) (w 0x1be617f83a88d53 0x17ba37dc2f70755 0x134412146ff896e 0xabc1b544d1848a))))) (q (q (q (q (w 0x158c2b385690612 0xd44255455f8abe 0x1bfc15344ab869e 0x9dc06885ee854f) (w 0x5fc0c081e281a3 0x15a626085ee83c7 0x155a354c6a907c9 0x1a3c21d40ff81fe)) (q (w 0x8ee0e9823a8d1f 0xd041a183270619 0x1a2c33084848683 0xf402181cd0cee) (w 0x99c127821b039b 0x121632c849904ca 0xeaa212c2bf0849 0xe2c27243ab8976))) (q (q (w 0x131604184c48977 0xcfa027c051009d 0x116425f867306ba 0x139622384aa86bb) (w 0x1b4a330c2770ddd 0x3f42a4828b0196 0xc6618c85868ddf 0x17b21f6c18107d9)) (q (w 0xa5c1d14701893e 0xe461378390852f 0x24c28581830855 0x17362e682ee8307) (w 0x19d41ed470984e2 0x1b72209c413079e 0x19bc20e836d085e 0xc0f382cb0772)))) (q (q (q (w 0x92412d80dc8dbb 0x191433383e90bd6 0x173417784130dba 0x4c04a808f05da) (w 0x54002800303ce 0x8ac16684d081bb 0x79c20e8427085e 0x37606e85988457)) (q (w 0x104e276819b08ad 0x96412bc257024d 0x1b7622b800889a3 0xcf4261849f0c35) (w 0x6e4217841f060e 0xee428485a10496 0xcf636586150456 0x1102112c225024d))) (q (q (w 0x185410b841f8496 0x1a2404c44c38d96 0x8ac1dc85090986 0x66c0c2802d044a) (w 0x18540fd86cb047a 0x964112833c8457 0x6dc20383f307de 0x13f4139802b03f6)) (q (w 0x6c42bb86150e02 0x1b2c10b81e70492 0x34c01582ef0a92 0xbc411582490196) (w 0x15da112c1e7038e 0x9940d986630b3e 0xea219ec4990457 0x8ac24e860106fe)))))) (q (q (q (q (q (w 0x171407b86b90ac6 0x18541258549067a 0x34c06580a705e2 0x32e0f381c701b6) (w 0x177c1dc83490cdd 0x76c09341c785de 0xbbc0e3813d0792 0x19b4342819b005a)) (q (w 0x32e30a82250196 0x66e0f3842f0839 0x6240e3c3e90bbd 0x1c5c36581e3027a) (w 0x80c209812709da 0x1b740cd80090916 0xedc0e341db8196 0x76c10882cd0312))) (q (q (w 0x122c27684130406 0x1b740cd87170012 0x32e06e85990196 0xbb206ec1250b35) (w 0x3741ff41898602 0x9b432740dd833e 0x71e30a86dc8337 0x122a0edc25b0d79)) (q (w 0x158415e41e3800e 0x84606985728407 0x1682056c1090159 0x57408542258bf2) (w 0x42e14484150c22 0x94c00d800d03b1 0x98c2fc820d0416 0x82e24f8467091e)))) (q (q (q (w 0x8ae2de82e105d5 0xdac1b280a701d9 0x94e02386c481db 0x1082136c25b0be1) (w 0x762144c31b03d6 0x766107820d03e6 0x4dc25a815b0d95 0x56e24383a8826f)) (q (w 0x7ce1b9847306ed 0x1a34162871306e1 0x12c215ec5cb062e 0x5c2162c5b5059e) (w 0x8dc11a8021031a 0x1b614a806c82e3 0x6360e081c3024d 0x162c05586390a99))) (q (q (w 0xbe437b41c18c6e 0xb360db8406852b 0x14ca167c6a50b31 0x176a089c5570226) (w 0xf12170c43b091e 0x19a0a7c153029e 0x18cc1c742eb876e 0x42429a42f98a8e)) (q (w 0x163c1d7858c8637 0xb6e16d8582867b 0x9c21bbc16b0bd1 0x1a7214ec32f053a) (w 0x18ec204432f811e 0x65c23482b0871f 0x6e42e942b185a2 0xbc42d08083065e))))) (q (q (q (q (w 0x5416c42d1887e 0xf260018592878b 0xcba1ffc1b70905 0x194333432f8106) (w 0x197a209c1e70cde 0x7c220ac06500c2 0x1fc18d41f18006 0x6dc2fe4469821a)) (q (w 0x120e2b4834288e7 0xc6e08680810635 0xa02243c1230cc9 0x5841ed448b8286) (w 0x5fc23841618552 0x1c22154c2830422 0x1a8c18883db850a 0x12c626a83a888e3))) (q (q (w 0x6cc07d80fd0a21 0x164411880a701ca 0x19c2072c5d90ad6 0x29c33b423188be) (w 0x1096212852088bf 0x6d60da82210bf9 0xb6225ac0b10ced 0x9aa261c2ef005a)) (q (w 0xa3e14785df005a 0x5560ae8155079d 0x17541ba84010a7d 0x1bfc173415d8a32) (w 0xdec1be84a285cf 0x244328872e86eb 0x10061808620879f 0x14ca251c7270b61)))) (q (q (q (w 0x18a417644d58326 0x108621085b089db 0x6c227ec5010a09 0x194c09345218026) (w 0x131c27c81268a6b 0x13e632a80610e1a 0x14d62638535048d 0x3fc22f45618caa)) (q (w 0x19540d0812704aa 0x80407141a1835a 0x6840d8845f01fe 0x185a07fc4f90ac2) (w 0x158407f856b0a42 0x68637985b081ff 0x19c20e842f0e15 0x8640b8406783d6))) (q (q (w 0x1a3a0a8c15103a6 0x5c611d81d3034e 0x16c20d3c3170b61 0x109c2d841e183c2) (w 0x95620e85b08403 0x16c218bc3b70b61 0x102c1de43b78b72 0x106620c85b0877b)) (q (w 0x16c20f7c40b03dd 0xc442d842a38546 0xc4e18985b08623 0xc92190c40b0641) (w 0xc742d843258816 0x105e20b85b0863b 0x16c20f3c1e70b61 0x102c1dd41eb83d6))))))) (q (q (q (q (q (q (w 0x107634285b08777 0x16c2191c40b0645 0xccc2d844278d66 0x13e636a85b08667) (w 0x16c20ffc1ff0b61 0x102c18a4495892a 0x148638585b0862b 0x16c2254c4a90b61)) (q (w 0x13dc2d844898912 0x13ee27d85b089ef 0x16c22b1c5eb0b61 0x1ad42d845738d96) (w 0x166e38e85b08b27 0x16c22dcc6c10b61 0x199c2d841e383c6 0xf361e685b08b97))) (q (q (w 0x56214fc29f0b61 0xe4c2d841598816 0x85620582148727 0x41a0afc40b02bd) (w 0x17c42d841078816 0x175e2eb85b08bab 0x106a2efc6350b61 0x102c0ca441b8816)) (q (w 0x16262c485b0832b 0x3722afc40b0abd 0x32c2d840dd8816 0x71e0e385b08197) (w 0xc622f5c40b0d7d 0x102c0f943198816 0x9b613685b083e7 0x16c215ec2bd0b61)))) (q (q (q (w 0x4dc2d842898512 0xbae17585b0826f 0x16c214ec29d0b61 0x104c2d8440b88e2) (w 0x19e03385b08827 0x47c1ec81910bd1 0xb5c14c84a509c6 0x189c30582cd0812)) (q (w 0x19ac12343d9836e 0x24430b44718a42 0x16c60d382c88a43 0x14841e080910551) (w 0x148600185388783 0x1426284869f0011 0x18f229cc63f0bf9 0xea22f4c519075e))) (q (q (w 0x155c1bf83a700ae 0x6642c640578b22 0xa5c20243a78b1e 0xa842bc4297880e) (w 0x151a202c58f0b1a 0x140c21145f1821a 0xa6e2b4829a8847 0x155a072c0e50469)) (q (w 0x4242a645038212 0x16441bb85ac8a9b 0x48c13f81468c2b 0x18c25141478012) (w 0x1bf428941ff83fe 0x59438782088c43 0x112c270823b04be 0x74c28a860708b2))))) (q (q (q (q (w 0x7f402e81ee89c3 0xc5202ec24501d6 0x179c1de41ef81a6 0x179e0a0851b03fb) (w 0x7f62bb81fd0501 0x50c004825708ad 0x179c0f781fd0276 0x19420d41fd8aee)) (q (w 0x179e047805484af 0x1520b9c19102e5 0xbfc37b46358792 0x32c08383248c6f) (w 0x15a419f410785ca 0x132605b84c88ad3 0x18e6296852706a6 0x5b40d2821f04cd))) (q (q (w 0x12d435480410932 0x32c1d78659036a 0xb0c29686390a62 0x147c004852f0582) (w 0xc1c01a82ad05ca 0xc6433a840a843f 0xd412486388633 0xb401583190426)) (q (w 0xc1c10f82fd0582 0xbbc1768103055a 0x15ac1a28095010e 0x13241ce421f80ca) (w 0x92c120852705fb 0x14521cec52d0a22 0x46407644c98c3a 0x1324183836b0382)))) (q (q (q (w 0x884019823081db 0x127c233826701ee 0x15042c5824f0876 0x40c125824101da) (w 0xcc08185108067 0x6c4109839d004e 0xb401581ad0366 0x19404a80090582)) (q (w 0x21c081821f0aee 0xc1c2b582ef055a 0x2540ac80548067 0xbb41808311077a) (w 0x2417782c30066 0xcfa019c065012a 0x168422c84bf03ba 0x21e2628033060e))) (q (q (w 0xef433a831304e1 0xf44322843f0b9a 0x9c01580e881db 0x152408cc2ef01d3) (w 0x167418f833501fa 0x84c2e541ad8676 0xc9431181b10772 0xb416180650066)) (q (w 0x5ac0804213810e 0xdac2d2858b0aa6 0x70423186070c3a 0xd431c41018be6) (w 0x15dc08080e9022e 0xc1c15682c30426 0x16742b58099035a 0x21c083831f066a)))))) (q (q (q (q (q (w 0xcec17780650066 0x45c3694033810e 0x3a624185a0810f 0xd0c2d04101860e) (w 0xd241398100822f 0x38423a40338066 0x6fc1a782fb0a22 0x19dc19f853309aa)) (q (w 0x19642b584c10c02 0xa4414585a10bde 0xd7c183831304e2 0x19404e80150b9a) (w 0x18a419040e18066 0x19404e843f01c2 0x17ac2c840e18066 0xebc0b2841103a6))) (q (q (w 0x16142d785ad07f6 0xc0418984590a02 0x10fc322830701c2 0x54177836d055a) (w 0x3b40198065013a 0x19404e80150026 0x2c427240e18066 0xd941b5837d016a)) (q (w 0x17bc26084cb067e 0xbbc156856b0016 0xcc04e85a1002a 0x3842d48065060e) (w 0xc441a48188813b 0xa8c12a40b5813a 0x406161800881c3 0xd24032808505de)))) (q (q (q (w 0x165432441ad813a 0x84e2b581030c8e 0x89c0b1817b024d 0x5ee10985b9038a) (w 0x89c0b184d10485 0x84c1f48419038a 0x4405a857702f6 0x9c415282ef0026)) (q (w 0x18ac18883490b9a 0x19401981ad012e 0x7b40704011813a 0xb540d783dd090e) (w 0xd241778013016a 0x25c008860f013a 0x460328033035a 0x2d604e80650b81))) (q (q (w 0x18fc2ca85db0ab5 0x11ca070c60f0b22 0x5ee2bb81638c7e 0x16a421d848f01c2) (w 0x19401980b5012e 0x170434e40118022 0x1904032809d0022 0xd24322809d0692)) (q (w 0x118404e4011813a 0x15dc01a8532816b 0x7d402c800081c3 0x1034208867d0036) (w 0x160c16d800b0cee 0x116428080090142 0xf92000c51509d2 0xe0437c40598c96))))) (q (q (q (q (w 0x16429880bd088e 0x134c20881d503a6 0x13a422c85010cb2 0x6cc0be40598a2a) (w 0x15140d6c1af017b 0xebc0d68542838b 0x19dc00d8059038a 0x161c00580850206)) (q (w 0x3840008009077a 0xab41af8065060e 0xc3c15a82710522 0x2d416087050b0e) (w 0x69c0198011077a 0xc3c1a48189013a 0x17ac2ae4001813a 0x10441f281d302ca))) (q (q (w 0x14542e4850109d2 0x156c2b3856508b2 0xb0438285870002 0xef405a82ad06da) (w 0xcc0328307034e 0xb62000c011013a 0x130c0d840598692 0x15fc17e8578810b)) (q (w 0x38626185e4816b 0x52a081c1c10ced 0x52e009831505c6 0x21c0a585490205) (w 0xbb431482ef0056 0xcc2598013012e 0x441de80650ad6 0xd241918331066a)))) (q (q (q (w 0x4e000809d068a 0x21e1a980870be5 0xfe41b3817108f9 0x3f405081190382) (w 0x113c26585ab010e 0x25c04285770bde 0x1942b583070006 0xd241918331066a)) (q (w 0x2740098001068a 0xc8a009c0330022 0x2741a283490722 0x40098011010b) (w 0x4400080848027 0x29c01685ea810b 0x21437782ef0cee 0xc8c19a83310026))) (q (q (w 0xd241a2803300ca 0x4e2b5809d0002 0xd4020852503b1 0x640f885770ada) (w 0x10ec33b848f045a 0x1b8420c82488033 0xbbc205802d054a 0x62400c85ab05da)) (q (w 0x4c188856b068a 0x66019809d0692 0x113c1a980e10aed 0x1aa201ac0030bde) (w 0x83c2c885af0466 0xeb433b843b091e 0xa9409480b50dc2 0xbbc1ed8319055a)))))))) (q (q (q (q (q (q (q (w 0xc441808035060e 0x41a2801905da 0xd24009856b0022 0xa2a00cc033013a) (w 0x27400983110602 0x2741a482ed0032 0x400880588027 0x120a000c09d0026)) (q (w 0xbd4192401184e6 0x661a486f08027 0xc7a019c6c30001 0x15c2d440358b2e) (w 0x24c08382f1060e 0x1fc32886d700ca 0x4c18083130002 0xc0419880650126))) (q (q (w 0x35401a40138002 0x1940098629063e 0x2009c0010126 0xbb2009c0130a16) (w 0x4c01983070022 0xcfc17883aa8027 0x168404d81dd087e 0xce0098065060e)) (q (w 0xd600080910e05 0x24400981630bed 0xc1407d40578002 0x1b8417182a50a12) (w 0xde40ad820c80b3 0x17c32980ef0c66 0x121c0e4811b0b0a 0xbc4284865501f6)))) (q (q (q (w 0xc44200817b0622 0xc640948059077a 0x4c03280570c3e 0x401a83450122) (w 0xac15c8027005a 0x9e01980350586 0xce13782b5063d 0x9c03e80650201)) (q (w 0x9cc27640358002 0x3ec08a83070906 0xb2c015831f0b42 0x401380810066) (w 0x1f42b7803500ca 0x9e000802700ca 0xc1c1398349022d 0x9e01382ee8057))) (q (q (w 0x9c139834901d1 0x4442834027860e 0xae260802a8067 0xf4419283170595) (w 0x244382806501da 0x1c0c00a85cd05de 0x18741b540358002 0x168c2a182c7097a)) (q (w 0x834051854080af 0x132c225833f06d6 0x4c42f784590982 0x3f407d80a700ae) (w 0xfa432281b10aee 0xbbc15683070772 0x72c051868a80af 0x9c05083330a8e))))) (q (q (q (q (w 0x15a4000807d0026 0xc7c19285a1060e 0x16603280010122 0x15c02c836d01f5) (w 0x1f417785a1006a 0x1c1438180150122 0x9c05080fd0002 0x6422940358026)) (q (w 0xd401380fd0026 0x3f437840138002 0x168401a83070022 0x9c00080130102) (w 0xd1c1ab83028003 0x4e000834a8023 0xc3200cc07101cd 0x120c193805b0a46))) (q (q (w 0x6c021827701a2 0x435140278cee 0x15e2018388806b 0x197a02cc2870605) (w 0x146a02dc2eb063a 0x9440ce405f862e 0x1c617b82aa80cb 0x2160c086570a69)) (q (w 0x21e08785d10df1 0x9cc14284a70b41 0x174c1bf8492812f 0xcac1ec409b8ce6) (w 0x86c16782f705ba 0x146423981f70b0a 0x166434385ef0c02 0x2c400786ac813b)))) (q (q (q (w 0x19dc24183510036 0xb22051c3090536 0x8041c940b584ae 0x386114857681ab) (w 0x532073c0d30551 0xc07340e98c2e 0x3b6054850e81cf 0x406160800106dd)) (q (w 0xb0408085bd070d 0x40e09081488203 0xdc2083c5bf0a21 0xa240ff4117834e) (w 0xf7c0c8816e8233 0x15da0a4c2af086a 0x13dc0e3414b8a96 0x8d4010823682b7))) (q (q (w 0x5c618b859a82df 0x8d20bdc1050ab9 0x112c22885db04be 0x6260e984590876) (w 0x120a0aec15d0bd1 0x40c2a5419d8612 0xa641d141038316 0x99413386fb03ee)) (q (w 0x1b20c5c49909a6 0x11dc1cb851108ba 0x62a036c2bb0ce6 0x6b62048407032e) (w 0x3c149843d06e9 0xf405883630b6a 0x70608585768163 0xd20e2c1310419)))))) (q (q (q (q (q (w 0xf3c18d40118022 0x97c17041c788f6 0x71c2dd41f58d26 0x14fc00d812c838f) (w 0x1f403b8078825b 0x11e41d281090aaa 0x29c1ae4079878e 0x10e02181f88213)) (q (w 0x3e006800f0331 0x8601080230d51 0x15da011c1d3041d 0x85c220417582ea) (w 0x4d612781348333 0x15da100c24f04c9 0x2142bb42138916 0x54612e8150810b))) (q (q (w 0xaca0afc15f0c49 0xb7417b827705a6 0x5fc06d8560843f 0xabc35040db8012) (w 0x8862d485990b5e 0xa9a113c1b304c9 0x16b42d7822985ee 0x16ba118c5990b52)) (q (w 0x9c2cc42338d52 0x111c26e40278b5a 0x16542c84237876a 0x1022120c1050b52) (w 0x15da0c5c2f70316 0x90e023805f80be 0x6212bc0010b35 0xa4017809903f6)))) (q (q (q (w 0x6bc2a58623031a 0x13d40c540198282 0xefc1278659005f 0x11d405482388133) (w 0xa6419582d708de 0x180420482dd0df6 0x126c24e84910c4e 0x26430d851d0932)) (q (w 0x26617b83dd06be 0xfa42ab838b0c61 0x9fc0d580a90012 0x57c0a086770c22) (w 0x2640d981b70aee 0x110204cc5910482 0x13fc0a88505049a 0x6dc0dd81bd08a2))) (q (q (w 0x74c242843b0a2a 0xf741df80990b0a 0x15da04cc5990b22 0x264121418b82be) (w 0x6ec0de81cc8133 0x804017418d890a 0x6342c2402f8932 0x16642c880990357)) (q (w 0x42c20a80088133 0x854064410b8202 0x6dc34b85570db6 0x164408082bf0aee) (w 0x42e04c82410216 0x1094334805b0011 0x264080810b062e 0xdc202dc1050482))))) (q (q (q (q (w 0x152a04cc0950192 0x192064c623005a 0x16442c2855703a6 0x12642e2867e80cb) (w 0x42e2c882510c36 0x16c1de815f03ad 0x16640d58590835f 0x4d20d7c105035e)) (q (w 0x7dc2bb85910bb2 0x15dc23981b70d0e 0x12041df820502be 0x57e02d83bd0876) (w 0xc1c1a8827b0685 0x7e4363835d095e 0x8c2fc800d014e 0x1304227858500ca))) (q (q (w 0x114422c844b0bde 0x16840af85910876 0xef412083bf02b2 0x4140d782e500b6) (w 0x69c1018098801b 0x186c15686d88047 0x29c24f84e706e6 0x1bec03884d909a6)) (q (w 0x13a4266847480e3 0xd441a7851508ee 0xeb401185a100e2 0xbdc2ab851b0716) (w 0xd7c2cc81d70216 0x3cc2dd800d0482 0x8e02d85af0b22 0x1b1a038c1010e2d)))) (q (q (q (w 0xf24004831d00c2 0x7741ff40998202 0xf4c28982f10106 0xe2c27c8009028a) (w 0x42c2ab80990aee 0x904011810100e2 0x16c07985bb001a 0x1c605486768047)) (q (w 0x3cc2dd818d0b31 0x8e01185850b22 0x19dc1bc80a7022d 0x188400440998ce6) (w 0xe2c36384f9014e 0x69c01a834d0202 0xd4413d83408217 0x7e41ae84af0972))) (q (q (w 0x17e400580a7015e 0x130427c85a10012 0x17bc1c5810b089e 0xb9408080710aae) (w 0x3cc2dd85910046 0x904006835f077e 0x8e0848676801b 0x262021c0430ced)) (q (w 0x15da01ac035069a 0x94407640998502 0x2a40f2837281db 0x19e40d540f3814e) (w 0x16b42cc821f0b42 0x12dc32c84d30b22 0x16ca084c5ef0982 0x1541c48335009e))))))) (q (q (q (q (q (q (w 0x100c36f822b0716 0x14cc2ab85850496 0x18dc076823b0a1e 0xfc407983f302ca) (w 0x42421282bf07d6 0xeec2c8865909ea 0x21a027c35f07ba 0x13c1204087837e)) (q (w 0x10c267404f801a 0xcac03884cd070a 0x166416783af05ba 0x196426985ad0b5e) (w 0x13c28a84e90b22 0x10e120835f001a 0xec126814f0561 0x1a1c23986a907c2))) (q (q (w 0x16b42d785d9075e 0x16442bb845909be 0x145427480550792 0xee172835f001a) (w 0x1044183845f06e1 0x1941d781d30716 0x14042d685af0b0a 0x164421d845108b2)) (q (w 0x3402780430076 0x18d42bb403b8482 0xbdc05882dc8087 0x164405b85a8809f) (w 0x934127812c80cb 0x15dc2ec8687036e 0x12c0df82fa80e3 0x1c40d1828d0956)))) (q (q (q (w 0x404004800b03f2 0x2cc3508599057e 0x12dc32c82ad015e 0xc1c2d085ef0982) (w 0xe2c363811709f2 0x29c2d680f30aae 0xec03285910152 0x2201dc677001a)) (q (w 0xde415e404b8406 0x19637d82dd069a 0x16a2038c27f0aed 0xea054c5ad0cc2) (w 0x6f4133403b820a 0x156409340af8436 0x12a402540b182ee 0xb74032834d06f2))) (q (q (w 0x1442025c1a70d4a 0x2ce32c84f5035a 0x25e04b85dd0ba5 0x5b205bc35b0539) (w 0x7540e7815d04f2 0x101410783a707ae 0x163c2bc858d0262 0x3b622c84df0896)) (q (w 0x6c098804103b1 0x9f41ac80128037 0x6c07b40f384e2 0x15a00dc467091e) (w 0x1c7a02bc2bf0002 0x38e07d85f501c6 0xa607d84db0052 0x3de2fa85210011))))) (q (q (q (q (w 0xbdc16e82770589 0x3ea084c351069e 0x4242d0410b8c86 0xf74277862f00ca) (w 0x180416e82f7096e 0x16dc2e940658bde 0xc1c2be86a88213 0x4b622c85010822)) (q (w 0x15da0a2c1ed04a9 0x4fc2bb414f8302 0x50e0a18576827f 0x15da09cc1390aed) (w 0x5fc2bb415f8362 0x5060a0857682ef 0x15da09dc13b0aed 0x194c2bb417f8386))) (q (q (w 0x6360d186ce8303 0x15da0d3c7070aed 0x68c26b41ab862a 0x6be0d183ca835b) (w 0x15da0d8c60d0aed 0x184c2bb41bb8506 0x70e3118576837b 0x61a0e6c5810aed)) (q (w 0x17542bb41878346 0x7662eb857683af 0x15da0d1c1a30bbd 0xcdc2bb41e58c22) (w 0x7de2d3857683db 0x15da0fcc2110aed 0x17ec2bb41fb87da 0x60e0c185768403)))) (q (q (q (w 0x15da101c3fd0aed 0x136c2bb4137826e 0x7c60f885768423 0x15da073c0e70aed) (w 0x15842bb42158c1e 0x3fe07f8576843f 0x15da115c26d0aed 0x13842bb42398cd6)) (q (w 0x90633485768477 0x15da121c4710aed 0xf042bb42558a42 0x7be0f7857684cf) (w 0x15da136c71f0aed 0x40c2bb426f8dc6 0x36e06d85768207 0x15da058c0b10aed))) (q (q (w 0x38c2bb40c98192 0x3de07b857681c7 0x15da014c0290aed 0x71c2d040198032) (w 0x34403e81b884e3 0x3f407d80610012 0x404071406184e2 0xec2b540298052)) (q (w 0x17f409480e081a3 0x38621d848f0a56 0x18cc071c1110cb9 0x4c410741b981c2) (w 0x123c0e981b904f3 0x38c2f8427b8876 0x16b4056855704f6 0x34402b85910b52)))))) (q (q (q (q (q (w 0x93c1ea846e84f7 0x544288838f080e 0xb3c23b832b01c2 0x16b41ee8205013a) (w 0x196427a859905ee 0x2a213ec43b08a2 0x140c35082ad01f2 0x12dc260827d04e2)) (q (w 0x16442cc85ad0bde 0x17c2054c0d104f6 0x9ee07e80f700fa 0x6fc08981bd01ed) (w 0x12642fe84ad0366 0x15c2d440f78cb2 0x18cc0718557015a 0x81413d820501ee))) (q (q (w 0x83a02bc59101a2 0x1a1c29f848f045e 0x1ba207bc1b70876 0x434215854700ee) (w 0x15c32680f7038e 0x15e06882050b22 0x2fa07bc2510aad 0xf3c07d81dd00fa)) (q (w 0x9ee2ab85330226 0x41c1ea819708dd 0x1340df8529052a 0x13d4032832b04f6) (w 0xf7432c82cf08ee 0x344054859905ee 0x16b403080570b5a 0x34410282550b32)))) (q (q (q (w 0x81404e404d80ae 0x74411b845a80c3 0x10ec22c848f09be 0x1841388045007e) (w 0x16442cc85ad0c9a 0xf741028057009a 0x4ac282403f8152 0x74c127852b049a)) (q (w 0x11613081c50b1a 0x1412026c4f30475 0x86411a816704f2 0x74c022825f0436) (w 0x149c05f85ce808b 0x14ec2a6810f00fa 0x13607e804c80af 0x3840a886970aad))) (q (q (w 0xf7421d84510372 0xfc02d85910ad6 0xfc02d856a80c3 0x244019872e80cb) (w 0x19402680568067 0x93c27e404d80c2 0x1a1c22c821b0432 0xfc1df83dd08e6)) (q (w 0x1862c881d3009a 0xec4222830b0821 0x110c107846d025e 0x8d40b78167023e) (w 0x86424784510a02 0x10ec22c825f0436 0x9c42c881d305c2 0xfc1df83dd00c2))))) (q (q (q (q (w 0x454229404d809a 0x51c08581c900c3 0x3542c9806b0012 0x7dc04c813b024e) (w 0x151a032c3170426 0x2040048071017a 0x14c10980650116 0x81401f831700b6)) (q (w 0x1ae2398065809a 0xbec12785e1052d 0x6dc32c868709ea 0x1644035821b0432) (w 0xfc03283bf07ba 0x16240ab818c80d7 0x1232038c31702c2 0x8340b881af0056))) (q (q (w 0x14c094807700fa 0x134032831700b6 0x512015c205007e 0x4840c38077053e) (w 0x14c015839f0246 0x134032831700b6 0xc7a015c205007e 0x1cc0b880090352)) (q (w 0x85c052807700fa 0x140c08685470056 0x3f402d8053016e 0x194038806b038e) (w 0xae102803f009a 0x1a4a01fc05702f5 0x13605380c501ee 0x4040a58129041d)))) (q (q (q (w 0x74c015843b091e 0xa3c040863e80a7 0x84426180150bb6 0x10ec247820500a6) (w 0x1341b840538056 0x11642808411060e 0xde4286404d83a6 0x16bc2d683af009a)) (q (w 0x1644029865909a6 0xb9a026c02b01a2 0x8742d4826904ea 0x166437d82f705c2) (w 0x1044194865909a6 0x74c22c8501081e 0xebc28a84e9099a 0x134c28682310b5a))) (q (w 0x14c02685af0cb2 0x1362c880d10056 0x3f407d80a703e9 0xfe068804d007e) (w 0x10ec22880e50d25 0x26c1d30056 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1728719),(6,15503671327),(7,63229100089351),(8,127008023109785),(9,118761685901510),(11,8634058125025498710151),(12,38884604643221791435288120031727198254),(13,1072090532207288853196399968287),(14,747805852612901954708832616486),(16,58830448975883),(17,986336702744494111),(19,69520835199859387263090719),(20,579425459257975625943077871662),(21,15772106807),(23,15200576527333331435552),(25,118208171581593),(26,69823546725036846611693599),(27,13825720464),(28,13825605679),(29,1523743),(31,1035930176594567214),(33,1053968769125638190),(34,4126073475336311033461058394358867969022746657),(37,106393552768345844042293280),(38,6862706742366409515038),(39,871610736320553820279902822427),(42,15436537990),(44,977399330868158599),(46,544750443698991235197847158899),(47,1058472918306930734),(48,7896026207201227055243),(51,124257364500594),(52,10201727009),(54,3394471143134466383898),(60,15704342561),(61,14429659274),(66,129205166882862),(67,6174474257),(70,824246153520488582),(75,1040445319281901599),(76,127008760971310),(77,981897974370271261),(78,113261911859232),(80,12214255649),(81,34760380859587025602609183),(86,6107389981),(87,175925551767584),(88,1058446529826791470),(89,459411147758895136),(90,70730241085243671794761843),(92,1824007880823758854),(93,12765628834200219279389),(100,70730683757550851753033774),(101,102816619053134),(104,1523870),(109,986391132530327598),(110,8744810645413869043827),(113,10671595673),(115,102815008645166),(116,102814740168737),(118,579425458483194323610227916847),(120,1058448728715944075),(121,968390482010407065),(124,120410080534685),(127,12550750254),(128,14698537099),(129,579425458483194354399976669230),(131,9664167968),(132,927828390562758686),(137,88521356574736),(139,990912328974418034),(140,8338914727844826472562),(142,1657522581810946093),(143,222104838832168),(150,66194370739048437453832234),(153,164380478373928),(154,50180425797706665224329715836525076522),(155,8670811988390463815726),(156,92919940833326),(157,127004935774254),(159,100616522227758),(160,127005875298350),(161,127004801294382),(164,60149737269758787654810196241998233606),(165,1053944578527281198),(166,842260002139848737),(167,129205167022126),(170,127006882013353),(172,1040455773166624883),(173,846779546632380530),(174,4243233078741328805926),(175,11409866798),(177,100065759060000),(182,32340684347767820887670790),(185,10994750418568285085706),(186,102815948431406),(187,102815813951534),(188,842273746907816075),(190,3691380761),(191,97318121644078),(192,12684992558),(193,1058459724167766062),(196,517946396431958049),(197,8523413677836461826094),(201,1585317652208025617),(202,8707854111269780349043),(204,12415631392),(205,120410953392282),(206,63228026216518),(207,130307833036971),(208,842266599142613106),(209,70729060223369592003510319),(211,8375664079362954682414),(213,6899902023371278147630),(214,8633918497493259206703),(216,71032730812578761746235438),(218,25841274978329),(221,846779544618713134),(222,11812266030),(224,127007485648942),(225,127005875322926),(227,1761313),(230,96768365748270),(235,6936818031165765992494),(236,6936818037214422122542),(237,120409074057373),(238,14362542169),(240,102816485367922),(241,16375767154),(242,127005405274158),(243,102816619585650),(244,109412029908202684592807978),(245,102816350888050),(246,1058449279075696686),(247,6899902026120057217070),(248,1035930730847363118),(249,8080637785666051260531),(252,842272097036230702),(253,1062978719843835950),(254,8523238029752802369582),(255,8338914727845095194738),(256,127005002620974),(257,8671010147324763619374),(261,8782565635006407011434389515264029),(264,70730646931628243549503534),(265,127008760717358),(266,129205166727214),(271,102815746965550),(272,12323479003411377872983),(274,1288147143319871514),(275,175933739204640),(276,481941791085092943),(277,842259450974584878),(280,1053968771273310295),(281,128649437724714),(284,842267148361449518),(288,1040455772629164078),(289,6936818029516498550830),(297,927828387811303455),(299,8338860668706379415666),(304,175925887434799),(307,118210050646062),(308,3283907800872843280408),(309,1053962173465305226),(310,1053944578527420462),(311,8671005645374336581678),(312,704545),(325,10604380193),(326,1540279456911474719),(331,111225160360664306899353644),(336,108203104088588605979025455),(337,134704066871402),(344,269898132273184108093777444874),(347,12618090908207934595091),(358,202317387923503),(359,13825146912),(360,117661637206151),(364,1053962173465280650),(366,193520221151264),(367,121509928059024),(368,63225878478903),(371,481935193277063238),(372,1058472920455176375),(377,1585317101915709472),(380,175932061483063),(381,226504563097632),(400,963886882650996851),(406,1824007878944710662),(407,12282028065),(412,32438814507037),(414,8634112156672665083962),(417,188022327492678),(426,11585037196439035723823),(436,8080642294766793973914),(437,1558295504352788506),(443,91277847448039477437923375),(449,12027736552154121953286),(454,14832697501),(455,6979977264),(457,1099007517198532722),(458,129207314800794),(460,70730646931632093517660294),(461,12765628834750780792858),(464,120407261962374),(468,193520221159456),(475,842271545871089778),(477,15436898419),(478,15705333875),(481,119857371365409),(482,1053962173464789127),(486,990912327095312498),(487,118208171581585),(499,130305953980587),(509,517972787932512298),(514,7261682063565781206096727329161263),(521,8338910223695779127410),(523,134704335839346),(525,579422134970316159343226077299),(526,8670811988389457387634),(527,12684034080),(528,124258908258418),(529,14759061654058264068146),(531,124259244089458),(532,481917599077490714),(538,13355924648408021327914),(541,432),(544,4026990624),(545,213308745809960),(548,224853617901608),(549,3449143),(550,176478864670768),(552,3547451),(553,117659959230603),(554,3186959),(555,12617998483),(556,420),(559,10402136095),(562,102815075917963),(563,3547423),(564,100615985528865),(565,220455571390504),(569,3758481440),(575,986399381686542483),(576,3547439),(577,5839142982),(579,12148154512),(580,1099002568590942322),(583,3547447),(586,986400482003206258),(587,16443400371),(591,3547457),(592,3318087),(593,1017933926738837618),(594,222656742391880),(596,986407080079450226),(597,224306345467980),(600,468424944150511648),(602,50029926801427),(603,3514703),(605,120410080764061),(608,3514711),(611,102816485294234),(613,3514715),(616,12685107368),(623,3449191),(628,3416427),(629,3481963),(632,13825179680),(637,1099002566443196530),(640,3449203),(641,1277985),(642,916110389599664463393199587368),(645,12282224778),(646,193527871668256),(648,4026925088),(650,416),(651,120410416455834),(652,424),(661,11437499272096421175334),(668,100065759068192),(676,10604478497),(680,481918149437308975),(687,7018293144695921463842028973703194),(689,846779546565165170),(696,986391134678106271),(697,842274297670320242),(698,193519952330769),(719,175925887361056),(728,70730241089747271422132338),(733,1294369),(734,13893189833),(735,1179697),(737,114363102224523),(739,1441251946517626912),(740,8633787858466026315806),(741,8338910223695174844530),(745,5906235424),(753,102816485359770),(755,15436538015),(758,175925618925600),(759,428),(762,10738720915),(764,1288077324331507738),(766,3758489632),(767,102816283861146),(768,3514721),(769,176477522493472),(770,102815075917981),(772,720663362090975366),(773,3481903),(778,91282385720906767338438703),(779,102815008776326),(780,842273747645841542),(788,14295900304),(790,13825720367),(791,14630494237),(793,10201014327),(799,12215058489),(806,126456051392551),(812,413),(813,87971601817734),(825,6174736416),(827,2147737626),(828,15436800183),(829,986391685037965471),(832,222654258995218),(833,120407261962397),(835,4026916896),(836,10671570977),(837,3758546994),(840,10603847727),(842,1842003587367272488),(844,129206576603275),(845,128655343083563),(846,10604445729),(848,1504258906229694538),(850,5906227232),(851,11812519982),(852,58830449360938),(853,990912328102273183),(855,166029410254886),(856,6936818045460759527558),(859,117660026396761),(861,121508585685146),(866,113260301500449),(867,120410617389210),(868,126454441230369),(870,911154699474243399875004071976),(872,120960977551443),(875,10470228001),(882,13893156939),(883,128650578813027),(885,126458200129735),(886,1062970472500002995),(890,1040455772629557383),(892,193520220766225),(909,12013617286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5b423581d50845 0x1abc0c7800f00a7 0x4c41eb859f0432 0xcf4202858f08e6) (w 0x196424c82050b1a 0x140426f843b0902 0x15e01f802b08b2 0x14aa02dc02b0b5d)) (q (w 0x1544098837704ba 0x15c02d85ad03a6 0xfc21d848f0902 0xac10280ec80af) (w 0x1264022405b807e 0x10ec228848f0cb2 0x16c01f84590a02 0x622022c05704e2))) (q (q (w 0x9c402d804502d6 0x155a01fc03f00ae 0x18cc2b5825101c6 0x1644170800d009a) (w 0x1bc190400d807e 0xe2c36380eb066a 0x40c0038256807f 0x8140ff80910422)) (q (w 0x5f2003c02b0772 0x9d42998269037e 0xdec2ab82e7079e 0x13c405682f705e6) (w 0x16b416785a90b32 0x134c2d081ff000e 0xee42b585af0cb2 0x342c8803b040a)))) (q (q (q (w 0x6fc2e340078056 0x11606f80e30226 0x944083811505f1 0x81401480450aae) (w 0xac2b586590932 0x120a026c5910076 0x1a841bc82ad0da2 0x1664110850d04ee)) (q (w 0x134c003804d0b5a 0xac2f784b70cb2 0x1360db8614800f 0xac21d84810b5e) (w 0x1a0c1184007800e 0x8142dd80290a06 0x1c13880fd0056 0x10ec240804c8053))) (q (q (w 0xac00380790052 0xf3c2df85c6800f 0x20417c40298066 0x814014855704a2) (w 0x196a014c6590932 0x772019c1c1008a 0xce01982cf01c6 0x16a40f281150741)) (q (w 0x2b40d9810705f2 0xcc2ab833904a2 0x81432c84990052 0xa606880070b22) (w 0x8cc01080b90561 0x4bc10383b30852 0x1abc14b811f09ba 0x8641278449005e))))) (q (q (q (q (w 0x1a1c2d780af0d36 0x13d424081b708e6 0xa432c843b0932 0xefc2c8800d0056) (w 0x3042814021800e 0x3ec13681430012 0x3f400385bb0bea 0x16a2014c02b0042)) (q (w 0x7c07c8049086a 0x11541d983e5055a 0x93c224844309ba 0x81c1aa401f849a) (w 0x4ac097801f04c2 0x16ec28186af021e 0x1144274802902d6 0x10ec28a84990902))) (q (q (w 0xefc01d85910cb2 0x8403c800d000e 0x60c2c240078056 0x1612006c00701a2) (w 0x34021801f800e 0xef40c585848043 0x360108007001a 0x992014c05f0b09)) (q (w 0x1d4077824b0c06 0x46c16f84870c52 0x6cc0ee82f100a2 0x1fc01285c301f6) (w 0x9b406486a70126 0x50404481c30296 0x3401480d1003e 0x80a006c0070042)))) (q (q (q (w 0xa2c34e80b10446 0x1522012c183065e 0x71c07e828b0032 0x6600380a1004a) (w 0x9400c826d01f5 0x3f405080210282 0x7a006c007001a 0x7c068808f00aa)) (q (w 0x120412681348033 0x6dc21d868708e6 0xa8c00083928043 0x151a012c01907ba) (w 0x8bc282807f036a 0x84126824f0a02 0x1c2c8868708b2 0x941ee83bf001a))) (q (q (w 0x9600f80d10032 0x1c2c8869b0041 0x9400c83bf001a 0x11a40448608801b) (w 0x3405080fd011e 0x362cc800701a2 0x24c00686b70d49 0x2ca006c0d1003e)) (q (w 0x77200cc2f7036e 0x1fc034401f80fa 0x86003800d0142 0x961f982f10599) (w 0x344047808d08d1 0x1e003800d0142 0x1e003802101a1 0x9bc003400d845a)))))) (q (q (q (q (q (w 0x1c0a780fe8043 0xae04280068053 0x145c24b80dd0871 0x96c0ed838b0d8e) (w 0x4a017c007019a 0x6541bc8673069a 0x18fc220824b048a 0x145c0cd836901e6)) (q (w 0x41b84013800e 0xfec2d740338866 0x1c23f803b855a 0x10c01d81f28087) (w 0x37400980330b5a 0x4e00381650a2e 0x15aa019c1b30a71 0x1bb201dc0a70cee))) (q (q (w 0x76c1c586c707ce 0x1c066825b0976 0x72c35d83728087 0x1c354812d055a) (w 0x1141d785ac808b 0xa42d781650076 0x15240178042808b 0x1a017c029008a)) (q (w 0xbe017804381fe 0x1a022c1df000d 0x614003404983c2 0x1460a78006809b) (w 0x1a02bc3b7000d 0x334003405b81b2 0x19606b800680bf 0x1a034c0d3000d)))) (q (q (q (w 0x30c003406b847e 0x1c6067800680df 0x1a039c0c7000d 0x9140034075848e) (w 0x21612d800680ef 0x1a045c249000d 0x5d4003408d83ce 0x2960bb80068143)) (q (w 0x1a054c1eb000d 0x8f400340ad84b2 0x2ce30b80068163 0x1a05bc41d000d) (w 0x68400340b9834e 0x2fe0d58006817b 0x1a060c1ad000d 0x6ec00340c38362))) (q (q (w 0x31e22b8006818b 0x1a064c4fb000d 0x15cc00340cd8ac6 0x76006801c819f) (w 0x1a068c5e3000d 0x53400340d3879a 0x35e358800681ab 0x1a06cc1d7000d)) (q (w 0x181400340dd83b2 0x3860d1800681bf 0x1a072c1ed000d 0x7e400340eb81e2) (w 0x3be355800681db 0x1a078c179000d 0x32c00340f383f6 0x3de0ed80068197))))) (q (q (q (q (w 0x82a07cc4d1000d 0x19ec00340ff801a 0x41e09b80068207 0x1a085c1f1000d) (w 0x104c00340e781ce 0x43e10a8006821b 0x1a033c067000d 0x131c0034113843e)) (q (w 0x4862b880068237 0x1a074c0e9000d 0x8e400341238456 0x17602e80068253) (w 0x1a095c00d02e5 0x99c003412d8486 0x4d60fe8006825f 0x1a09bc1ef000d))) (q (q (w 0x1864003414188ca 0x51600681488287 0x1a0a3c15b000d 0x36c00341498bfe) (w 0x36006801a800f 0x6e2fc80a70225 0x1b1c0cf84170871 0x21407b838b0a2e)) (q (w 0x10b408b40db80be 0x1a5407f40f78912 0x8c2ab84ab015e 0x161432c84990876) (w 0xab41f183f507ee 0x125407b85a10b7a 0x8e28c84eb0a2e 0x29c03584a30449)))) (q (q (q (w 0x5941dc85af0046 0x15ac21d846701b6 0x16c2011c029005e 0x15aa06dc4a300d6) (w 0x9e2d0835f004e 0x9a07bc17f0399 0xbc052802301b6 0x12a2011c0290772)) (q (w 0x128c213805700b2 0x6c2b540598202 0x1642d0843b08ce 0x8c01780290772) (w 0x134c02585988037 0x9c1dc81190cb2 0x16ec00d802f0052 0x8e04a82d08037))) (q (q (w 0x25420d402780aa 0x1602a8005014a 0x20c33b81dd0211 0x15400280a7012a) (w 0x20c0ee85d2800b 0x1406580db05ee 0x9c05283b900aa 0x57a002c01b0052)) (q (w 0x6c0028055027e 0x1b9c2d640058b76 0x98c03d863e8037 0x127c05f80770496) (w 0xe6405f871b0876 0xa6002802b017e 0xe6200bc0170d4d 0x2fc00b8029038e))))))) (q (q (q (q (q (q (w 0x4a200bc0050056 0xa1c375402980c6 0x144412580770052 0x5c16c826b0366) (w 0x5e05f80050056 0x1524042838d00b9 0x2fc135801701fa 0x5e02180050056)) (q (w 0x155c2cc80bb0b51 0x17bc26580850ad6 0xeec06180c50b5e 0x6f40028017017e) (w 0xa6411882688053 0x1a9416e838f0656 0x27c2cc82fb05ee 0x134c01481b30a72))) (q (q (w 0xeec00b80c30cb2 0xf0a014c005017e 0x1e436286c903d2 0x146427581650052) (w 0x2fc1dd80170186 0x1d200bc113000a 0x2ac03640298496 0x92c042855706fe)) (q (w 0x17e41b08342805f 0xa1c29985a10df2 0xbc09680dd01ee 0x119c26984c104e6) (w 0x10ec32c85ef05b2 0x144085856b0b52 0x21407b80dc805f 0x10e2a4828b0246)))) (q (q (q (w 0x5c0218005005d 0x2b409c8126805f 0x46c03a800902be 0x5c085802f017a) (w 0x16a40278676802f 0x12dc2b582cf0b32 0x1432c85ef09a6 0x8a41e1402f802e)) (q (w 0x9c403c86c50d92 0x14400b8005005e 0x5e2dd803b0226 0xbe04d86a50a9d) (w 0x152021c4b50289 0xeec01380c30006 0x332001c017000a 0x144001810701f2))) (q (q (w 0x9c00b4003802e 0x6c01e8042804f 0x2c28c84eb0b32 0x16bc2b585a900aa) (w 0xc00b80050b76 0x19e4086400b804e 0x1400183b90016 0x10c40724003802e)) (q (w 0x44a002c06501e6 0xeec00280650026 0x4dc03280b50006 0xc1dd812f000a) (w 0x1600180650d12 0xe62005c10f0041 0x2c009c10b078a 0x5e001812f000a))))) (q (q (q (q (w 0x4bc00582310b41 0x160018005002e 0xca009c12f0025 0x108402b81bd00fa) (w 0xac1dc81010002 0x6001800500ca 0x4bc0ee807d000d 0x14341bc80d3059e)) (q (w 0xc000865909a6 0xc0328689000a 0x400580128003 0x107c03b40078006) (w 0x1f431f868b0396 0x4c03381288027 0xc00583b9000a 0xe6a002c5850226))) (q (q (w 0x16bc2cc855706fe 0x14053806f0b52 0x1c00085ef0996 0x3a2000c0030016) (w 0x1b5c002c0fb00fa 0x2e07e800781be 0xa000c0030002 0x342000c0010bce)) (q (w 0x17c2a440038092 0x4a407b81268027 0x89c35340178142 0x344093401b8276) (w 0x28421d849f0036 0x6e03b824b0002 0x862d0819d0b51 0x9e093813b0131)))) (q (q (q (w 0xef400082130251 0x6c0a485488057 0x144015401b8116 0xac02280268057) (w 0x1441de80a10002 0x5c01b40278036 0x15c02480a90382 0x6c00080a5004e)) (q (w 0x6e01d80178226 0x90409480730a91 0x9e02883bd0002 0x29c00981050abd) (w 0x9c2f784cb04e2 0x9e02880170036 0x40e080d90a91 0x10d41d685ca8057))) (q (q (w 0x1e41e186c500e6 0x146427581c70a92 0x1ac05881650056 0x9c00d80170026) (w 0x80406a401380a2 0x6c00980170002 0x2e400a81548027 0x10bc0f140158426)) (q (w 0x49c00a8129025a 0x4c00080a1026a 0x4d40c08074802b 0x5e0008013002a) (w 0x5c05e80ed0011 0x4c00080150402 0x49409a8002802b 0xe0098001002a)))))) (q (q (q (q (q (w 0x12640d9800b0b8d 0x84c05c807d0cb2 0x1c400080090402 0x6009800300d2) (w 0x22404780e70011 0x1aba000c0130002 0x59428c860b0c9a 0xa434340038002)) (q (w 0xe2dd80030002 0x4e0c781330039 0x560c881330255 0x5e0e782190411) (w 0x1aba00dc085007d 0x1a1c2f6821b0026 0x117c0014013836e 0x112c00b8012803b))) (q (q (w 0x146422c84990c16 0x1132013c3dd0cb2 0x6dc3578013002a 0x159409880268027) (w 0x562c28001003a 0x6942fe815300a5 0x137c1508501001e 0x5c0ae816908b2)) (q (w 0x172421d848f0262 0xc22f85650ace 0x156a001c0150002 0x47a001c003003a) (w 0xcb4007c4e3023a 0x5e3168000802b 0xc2c15b83830519 0x13d400784a10d02)))) (q (q (q (w 0x196410d82190982 0x10423986870bde 0x443198472803b 0x4600b80030002) (w 0xc1df801d0001 0x168400b82e50ad6 0x2001c5850022 0x642cc4011808e)) (q (w 0x7606380088033 0x13434c802507dd 0x1a1c125801d0586 0xb4432c84f50002) (w 0x9600b800305d2 0x408081430181 0x9c02d8008804f 0x28c2d440278202))) (q (q (w 0x1bd401382e50b42 0x941df83bd02b2 0x72012c003002e 0x40400086870496) (w 0xc0128054804f 0x15ac00180170046 0x1a7402f801a8007 0xc0e380fd0a92)) (q (w 0xc1298000802f 0x132c372836a8037 0x8413980f50bde 0x9c41e18309038e) (w 0x15ac00d80170006 0x5e03080fa8007 0x58a00dc09d0001 0x8600180010102))))) (q (q (q (q (w 0x155c299862f0325 0x50400b84530222 0x742f786010b42 0x8401386870496) (w 0x5e00d80030002 0x5c00ec07d02c5 0xea200bc0030002 0x17bc30085570c5e)) (q (w 0x5c00e80b28043 0x6200bc0030002 0x5c0008055077e 0x1a1c12580d68033) (w 0x170c03a401d8002 0x1fc0ee85d305e2 0x1a1c1258093003a 0xc00b80190002))) (q (q (w 0x6600b8003011e 0x24048801f005d 0x194037806900e2 0x2401180030032) (w 0x5c00c806900e2 0x1c00140098006 0x32a001c00901fa 0x1e00080030d22)) (q (w 0x2600180110195 0x5e29e821d0af5 0x2006c00d0875 0x5c239401988e6) (w 0x4634e80010022 0x14dc2ad821d08e5 0x1c000869d0022 0x3f406f86d6800f)))) (q (q (q (w 0x431f84730023 0x6640674017800e 0xee400180f1027a 0x92c07784370192) (w 0x40c34480b7005a 0x1c032850b0242 0x760018017011a 0x23400380eb0a15)) (q (w 0x1a00fc003002e 0x3e2011c0170126 0x85c0678147027a 0x8c08683b908e6) (w 0xc00b8001003e 0x1e0038011003a 0xb94065863f0031 0x1a74003c003000e))) (q (q (w 0x660328394802f 0x1e00b8011000d 0x36001800d0001 0xd441a784a5001d) (w 0x86c10c84f505f6 0x11cc3438659012e 0x272007c3bf036e 0x460018001006a)) (q (w 0x1684023800f0b31 0x19da007c0010022 0x16a410c8041002a 0x1a1c1df8473015e) (w 0x432c84f50932 0x16b2007c585001e 0x15ac2c2800f001a 0x262dd856b0012)))))))) (q (q (q (w 0x36080807d01c1 0x3e0048081000d 0x45403e80b301f5 0x1b32008c009000e) (w 0x14cc17f857506a2 0x6dc23980af0432 0x196427a84d30932 0x168434385850022)) (q (w 0x3e00083bf001e 0xc00080650019 0x3f40024003800e 0x160038009001e) (w 0x3600880390001 0x4a007c0e3000d 0x13640a982190902 0xea404384b10062))) (q (q (w 0x19342ab85330c5e 0xbfc29940138b0a 0xf740db8013002b 0x4008800f0032) (w 0x6004800d000a 0x6c00180150041 0x2400780010022 0x2403f80090016)) (w 0xe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h48 h55 h59 h60 h61 h75 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u56 := (R (R (R Z4163 u60 60) u120 120) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1325 82),(R u56 Z2872 56),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u75 Z545 75),Z1780,Z3543,(R u75 Z545 75)⟩,⟨(R u48 Z784 48),Z2041,Z3837,(R u48 Z784 48)⟩,⟨Z1064,(R u48 Z2342 48),Z4044,Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1411 32),(R (R Z2964 u123 123) u125 125),(R u1 Z211 1)⟩,⟨Z581,(R u98 Z1829 98),Z3620,Z581⟩,⟨(R u82 Z906 82),(R Z2114 u97 97),Z3897,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R u63 Z2401 63),(R (R Z4122 u60 60) u124 124),(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z317 7),(R Z1494 u95 95),Z3321,(R u7 Z317 7)⟩,⟨Z646,Z1893,Z3722,Z646⟩,⟨Z961,(R (R Z2195 u11 11) u59 59),Z3930,Z961⟩,⟨Z1211,Z2598,Z1211,Z1211⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3460,(R u75 (R u65 Z443 65) 75)⟩,⟨Z681,(R u98 Z1943 98),Z3789,Z681⟩,⟨(R u82 Z1012 82),Z2283,Z3970,(R u82 Z1012 82)⟩,⟨Z1268,(R (R Z2722 u55 55) u61 61),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1363 u31 31) u59 59),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u75 Z550 75),Z1791,Z3575,(R u75 Z550 75)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2076,Z3861,(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1072 u81 81),(R u126 Z2363 126),Z4054,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1445 u96 96) u124 124),(R (R Z3015 u114 114) u124 124),(R u65 Z237 65)⟩,⟨Z621,(R u98 Z1841 98),Z3639,Z621⟩,⟨Z917,(R u34 Z2125 34),Z3906,Z917⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u48 Z2459 48) u64 64),(R (R Z4131 u60 60) u124 124),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z322 7),(R (R Z1499 u95 95) u125 125),Z3328,(R u7 Z322 7)⟩,⟨Z651,(R Z1901 u97 97),Z3735,Z651⟩,⟨(R Z967 u81 81),(R u75 Z2211 75),Z3940,(R Z967 u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2636,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3488,(R u65 Z450 65)⟩,⟨Z719,(R (R Z2005 u111 111) u119 119),Z3803,Z719⟩,⟨Z1027,(R Z2300 u61 61),Z3978,Z1027⟩,⟨Z1277,Z2745,Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R u75 Z1375 75),(R (R Z2938 u59 59) u61 61),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u75 Z556 75),Z1799,Z3589,(R u75 Z556 75)⟩,⟨Z804,Z2093,Z3880,Z804⟩,⟨(R u18 Z1083 18),(R u63 (R u48 Z2385 48) 63),(R (R Z4063 u60 60) u124 124),(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z303 7),Z1455,(R u128 (R u126 Z3218 126) 128),(R u7 Z303 7)⟩,⟨Z631,(R Z1874 u33 33),Z3661,Z631⟩,⟨Z935,(R u98 Z2148 98),Z3913,Z935⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4165 u60 60) u124 124),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z399,(R u32 Z1503 32),Z3339,Z399⟩,⟨Z657,(R u34 Z1911 34),Z3756,Z657⟩,⟨(R u18 Z981 18),(R u48 Z2228 48),Z3950,(R u18 Z981 18)⟩,⟨Z1247,(R (R Z2646 u119 119) u123 123),Z1247,Z1247⟩⟩,⟨⟨Z497,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3496,Z497⟩,⟨Z723,Z2011,Z3816,Z723⟩,⟨(R Z1046 u17 17),(R (R Z2325 u111 111) u125 125),Z4024,(R Z1046 u17 17)⟩,⟨(R Z1286 u81 81),(R (R Z2752 u119 119) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨Z194,(R u32 Z1395 32),Z2958,Z194⟩,⟨(R u75 Z560 75),(R u34 Z1813 34),Z3614,(R u75 Z560 75)⟩,⟨(R (R Z828 u96 96) u112 112),Z2103,Z3884,(R (R Z828 u96 96) u112 112)⟩,⟨(R u82 Z1103 82),(R u63 Z2394 63),(R (R Z4112 u60 60) u124 124),(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1471 u31 31) u61 61),(R u126 (R Z3228 u125 125) 126),(R u7 Z310 7)⟩,⟨Z637,Z1882,Z3706,Z637⟩,⟨Z949,(R u98 Z2160 98),Z3923,Z949⟩,⟨(R u56 Z1192 56),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u1 Z423 1),(R u126 Z1535 126),Z3417,(R u1 Z423 1)⟩,⟨Z663,(R u98 Z1932 98),Z3764,Z663⟩,⟨(R u82 Z1000 82),Z2258,Z3963,(R u82 Z1000 82)⟩,⟨(R Z1260 u17 17),(R (R Z2671 u50 50) u60 60),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u75 Z541 75),Z1766,Z3524,(R u75 Z541 75)⟩,⟨(R u75 Z751 75),(R u56 Z2021 56),Z3830,(R u75 Z751 75)⟩,⟨Z1057,Z2329,Z4034,Z1057⟩,⟨(R u18 Z1302 18),(R (R Z2778 u50 50) u62 62),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u65 Z24 65)⟩,⟨(R u75 Z546 75),Z1782,Z3559,(R u75 Z546 75)⟩,⟨(R u48 Z786 48),Z2044,Z3847,(R u48 Z786 48)⟩,⟨Z1065,(R u48 Z2344 48),Z4045,Z1065⟩⟩,⟨⟨(R u1 Z212 1),Z1423,(R (R (R Z2991 u50 50) u60 60) u62 62),(R u1 Z212 1)⟩,⟨Z584,(R u98 Z1836 98),Z3632,Z584⟩,⟨(R u82 Z907 82),(R Z2115 u97 97),Z3900,(R u82 Z907 82)⟩,⟨Z1129,(R u63 Z2402 63),Z4127,Z1129⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1495 u95 95) u125 125),Z3323,(R u7 Z318 7)⟩,⟨Z647,Z1894,Z3724,Z647⟩,⟨Z962,(R (R Z2196 u11 11) u59 59),Z3934,Z962⟩,⟨Z1214,Z2610,Z1214,Z1214⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3462,(R u75 (R u65 Z446 65) 75)⟩,⟨Z694,Z1955,Z3799,Z694⟩,⟨Z1021,Z2285,Z3971,Z1021⟩,⟨Z1271,(R (R Z2724 u55 55) u61 61),Z1271,Z1271⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2912,Z88⟩,⟨(R u75 Z551 75),Z1792,Z3577,(R u75 Z551 75)⟩,⟨(R u48 Z795 48),Z2080,Z3866,(R u48 Z795 48)⟩,⟨(R Z1074 u81 81),(R u126 Z2365 126),Z4055,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1446 u96 96) u124 124),(R u128 (R u126 Z3214 126) 128),(R u65 Z238 65)⟩,⟨Z622,Z1850,Z3641,Z622⟩,⟨Z922,(R u34 Z2128 34),Z3907,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u48 Z2460 48) u64 64),Z4155,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z323 7),Z1500,Z3333,(R u7 Z323 7)⟩,⟨Z652,(R Z1903 u97 97),Z3739,Z652⟩,⟨(R Z969 u81 81),(R (R Z2217 u111 111) u123 123),Z3944,(R Z969 u81 81)⟩,⟨Z1235,(R (R Z2641 u119 119) u123 123),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1735 98),Z3491,(R u65 Z452 65)⟩,⟨Z720,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3806,Z720⟩,⟨Z1038,(R Z2302 u61 61),(R (R Z3979 u60 60) u124 124),Z1038⟩,⟨Z1280,(R (R Z2747 u119 119) u125 125),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R u75 Z1381 75),Z2946,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u75 Z557 75),(R u34 Z1801 34),Z3591,(R u75 Z557 75)⟩,⟨Z805,Z2096,Z3881,Z805⟩,⟨(R u18 Z1087 18),(R u63 (R u48 Z2388 48) 63),Z4103,(R u18 Z1087 18)⟩⟩,⟨⟨(R u7 Z305 7),Z1464,(R u128 (R u126 Z3219 126) 128),(R u7 Z305 7)⟩,⟨Z632,(R Z1877 u33 33),Z3665,Z632⟩,⟨Z936,(R u98 Z2151 98),(R (R Z3916 u60 60) u124 124),Z936⟩,⟨Z1182,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1182,Z1182⟩⟩,⟨⟨(R Z402 u71 71),(R u32 Z1512 32),Z3341,(R Z402 u71 71)⟩,⟨Z658,(R u34 Z1916 34),Z3758,Z658⟩,⟨(R u18 Z985 18),(R u48 Z2230 48),Z3951,(R u18 Z985 18)⟩,⟨Z1248,Z2647,Z1248,Z1248⟩⟩,⟨⟨Z498,Z1746,Z3498,Z498⟩,⟨Z724,(R u48 Z2013 48),Z3823,Z724⟩,⟨(R Z1048 u17 17),(R (R Z2326 u111 111) u125 125),Z4028,(R Z1048 u17 17)⟩,⟨(R u18 Z1290 18),Z2753,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u32 Z1399 32),(R (R Z2959 u123 123) u125 125),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u75 Z562 75),(R u98 Z1826 98),Z3617,(R u75 Z562 75)⟩,⟨(R (R Z829 u96 96) u112 112),Z2106,Z3885,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),Z4114,(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1473 u31 31) u61 61),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u7 Z314 7)⟩,⟨Z638,Z1886,Z3716,Z638⟩,⟨Z950,Z2170,Z3924,Z950⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u1 Z424 1),(R u126 Z1536 126),Z3445,(R u1 Z424 1)⟩,⟨Z664,(R u98 Z1936 98),Z3765,Z664⟩,⟨(R u82 Z1007 82),(R (R Z2270 u112 112) u124 124),Z3964,(R u82 Z1007 82)⟩,⟨Z1262,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1262,Z1262⟩⟩,⟨⟨(R u75 Z542 75),(R Z1769 u33 33),Z3536,(R u75 Z542 75)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u56 (R u48 Z2025 48) 56),Z3831,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨Z1058,(R u48 Z2330 48),Z4038,Z1058⟩,⟨(R u82 Z1319 82),(R u126 Z2787 126),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u65 Z25 65)⟩,⟨(R u75 Z547 75),Z1789,Z3560,(R u75 Z547 75)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z2063 u112 112) u120 120),Z3849,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1069,(R Z2354 u62 62),(R (R Z4048 u60 60) u124 124),Z1069⟩⟩,⟨⟨(R u65 Z226 65),Z1428,(R u126 Z2997 126),(R u65 Z226 65)⟩,⟨Z617,(R u98 Z1837 98),Z3633,Z617⟩,⟨(R u82 Z910 82),(R Z2116 u97 97),Z3901,(R u82 Z910 82)⟩,⟨(R u7 Z1132 7),(R u48 Z2446 48),Z4128,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1496 u95 95) u125 125),Z3325,(R u7 Z319 7)⟩,⟨Z648,Z1898,Z3726,Z648⟩,⟨Z963,(R u75 Z2200 75),Z3935,Z963⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2616 u55 55) u59 59),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3465,(R u75 (R u65 Z447 65) 75)⟩,⟨Z695,Z1958,Z3800,Z695⟩,⟨Z1023,(R Z2297 u61 61),Z3975,Z1023⟩,⟨Z1273,(R (R Z2726 u55 55) u61 61),Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1366 u11 11) u31 31) u59 59),(R (R Z2933 u59 59) u61 61),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u75 Z554 75),(R Z1794 u97 97),Z3578,(R u75 Z554 75)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z2089 u33 33),Z3868,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u18 Z1077 18),(R u126 Z2374 126),Z4059,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,(R u128 (R u126 Z3215 126) 128),(R u65 Z239 65)⟩,⟨Z628,Z1852,Z3649,Z628⟩,⟨Z924,(R u34 Z2132 34),Z3908,Z924⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2488,(R (R Z4156 u60 60) u124 124),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z353,(R u32 Z1501 32),Z3335,Z353⟩,⟨Z654,(R u34 Z1906 34),Z3745,Z654⟩,⟨Z970,Z2223,Z3945,Z970⟩,⟨Z1236,(R (R Z2642 u119 119) u123 123),Z1236,Z1236⟩⟩,⟨⟨(R Z483 u2 2),(R u98 Z1736 98),Z3493,(R Z483 u2 2)⟩,⟨Z721,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3809,Z721⟩,⟨Z1039,Z2320,Z4017,Z1039⟩,⟨(R Z1282 u81 81),(R (R Z2748 u119 119) u125 125),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R Z1389 u95 95) u123 123),Z2947,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u75 Z558 75),(R u34 Z1810 34),Z3596,(R u75 Z558 75)⟩,⟨Z808,Z2100,Z3882,Z808⟩,⟨(R u18 Z1088 18),(R u63 (R u48 Z2390 48) 63),Z4104,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1469 u31 31) u61 61),(R u126 Z3220 126),(R u7 Z308 7)⟩,⟨Z633,Z1880,Z3670,Z633⟩,⟨(R Z941 u17 17),(R u98 Z2152 98),Z3918,(R Z941 u17 17)⟩,⟨(R u32 Z1187 32),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z406,Z1532,Z3382,Z406⟩,⟨Z659,(R u34 Z1918 34),Z3762,Z659⟩,⟨(R u82 Z997 82),(R Z2247 u60 60),Z3956,(R u82 Z997 82)⟩,⟨Z1251,(R u56 Z2653 56),Z1251,Z1251⟩⟩,⟨⟨(R Z509 u66 66),Z1752,Z3517,(R Z509 u66 66)⟩,⟨(R u7 Z726 7),(R u48 Z2016 48),Z3826,(R u7 Z726 7)⟩,⟨Z1051,(R Z2327 u125 125),Z4031,Z1051⟩,⟨(R u18 Z1297 18),(R u56 Z2756 56),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 Z1400 32),(R (R Z2960 u123 123) u125 125),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u75 Z564 75),(R u98 Z1827 98),Z3618,(R u75 Z564 75)⟩,⟨(R u18 Z890 18),Z2109,Z3886,(R u18 Z890 18)⟩,⟨(R u82 Z1108 82),(R u63 Z2398 63),Z4118,(R u82 Z1108 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1481,Z3317,(R u7 Z315 7)⟩,⟨Z643,Z1887,Z3718,Z643⟩,⟨Z952,(R Z2191 u59 59),Z3928,Z952⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1617 32),Z3456,(R u65 Z440 65)⟩,⟨Z666,(R u98 Z1937 98),Z3774,Z666⟩,⟨(R u82 Z1009 82),(R (R Z2275 u112 112) u124 124),Z3965,(R u82 Z1009 82)⟩,⟨Z1265,Z2700,Z1265,Z1265⟩⟩,⟨⟨(R u75 Z543 75),Z1777,Z3539,(R u75 Z543 75)⟩,⟨Z777,(R u56 (R u48 Z2028 48) 56),Z3832,Z777⟩,⟨Z1059,(R u48 Z2331 48),Z4039,Z1059⟩,⟨(R u82 Z1322 82),(R u126 Z2788 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1343,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u65 Z28 65)⟩,⟨(R u75 Z548 75),Z1790,Z3572,(R u75 Z548 75)⟩,⟨(R u48 Z790 48),Z2064,Z3854,(R u48 Z790 48)⟩,⟨(R Z1070 u81 81),(R u126 Z2361 126),Z4053,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1443 u96 96) u124 124),(R u126 Z2998 126),(R u65 Z227 65)⟩,⟨Z618,(R u98 Z1839 98),Z3635,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2119 34),Z3902,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u7 Z1141 7),(R (R u48 Z2458 48) u64 64),Z4130,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1497 u95 95) u125 125),Z3327,(R u7 Z320 7)⟩,⟨Z650,(R Z1900 u97 97),Z3733,Z650⟩,⟨(R Z964 u81 81),(R u75 Z2205 75),(R (R Z3938 u60 60) u124 124),(R Z964 u81 81)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2620 u55 55) u59 59),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3467,(R u65 Z449 65)⟩,⟨Z718,(R Z1979 u55 55),Z3801,Z718⟩,⟨Z1025,(R Z2299 u61 61),Z3976,Z1025⟩,⟨Z1274,Z2736,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1367 u11 11) u31 31) u59 59),(R (R Z2934 u59 59) u61 61),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u75 Z555 75),(R Z1796 u97 97),Z3579,(R u75 Z555 75)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2091,Z3875,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u18 Z1081 18),(R u126 Z2375 126),Z4060,(R u18 Z1081 18)⟩⟩,⟨⟨Z275,Z1452,(R u128 (R u126 Z3216 126) 128),Z275⟩,⟨Z630,Z1866,Z3651,Z630⟩,⟨Z934,(R u98 Z2145 98),Z3912,Z934⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2499,(R (R Z4160 u60 60) u124 124),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z395,(R u32 Z1502 32),Z3337,Z395⟩,⟨Z656,(R u34 Z1910 34),Z3749,Z656⟩,⟨(R u18 Z972 18),(R u48 Z2224 48),Z3949,(R u18 Z972 18)⟩,⟨Z1239,(R (R Z2645 u119 119) u123 123),Z1239,Z1239⟩⟩,⟨⟨Z486,(R u98 Z1739 98),Z3495,Z486⟩,⟨Z722,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3813,Z722⟩,⟨(R Z1044 u17 17),(R (R Z2323 u111 111) u125 125),Z4023,(R Z1044 u17 17)⟩,⟨(R Z1285 u81 81),(R (R Z2750 u119 119) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,Z2948,(R u65 Z130 65)⟩,⟨(R u75 Z559 75),(R u34 Z1811 34),Z3613,(R u75 Z559 75)⟩,⟨Z814,Z2102,Z3883,Z814⟩,⟨(R u18 Z1094 18),(R u63 (R u48 Z2392 48) 63),Z4111,(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1470 u31 31) u61 61),(R u126 Z3222 126),(R u7 Z309 7)⟩,⟨Z634,Z1881,Z3686,Z634⟩,⟨Z948,(R u98 Z2157 98),Z3919,Z948⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2525,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u1 Z415 1),(R u126 Z1533 126),Z3385,(R u1 Z415 1)⟩,⟨Z660,(R u34 Z1922 34),Z3763,Z660⟩,⟨(R u82 Z999 82),Z2253,(R (R Z3959 u60 60) u124 124),(R u82 Z999 82)⟩,⟨(R Z1256 u17 17),(R u56 Z2654 56),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u75 Z539 75),Z1763,Z3521,(R u75 Z539 75)⟩,⟨(R (R Z747 u11 11) u31 31),(R u56 (R u48 Z2019 48) 56),Z3829,(R (R Z747 u11 11) u31 31)⟩,⟨Z1053,(R (R Z2328 u111 111) u125 125),(R (R Z4032 u60 60) u124 124),Z1053⟩,⟨(R u18 Z1299 18),(R u56 Z2757 56),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u32 Z1406 32),(R (R Z2961 u123 123) u125 125),(R u7 (R u1 Z207 1) 7)⟩,⟨Z565,(R u98 Z1828 98),Z3619,Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2112 u97 97),Z3895,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R u63 Z2399 63),Z4119,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z316 7),Z1490,Z3318,(R u7 Z316 7)⟩,⟨Z645,Z1892,Z3719,Z645⟩,⟨Z960,(R (R Z2193 u11 11) u59 59),Z3929,Z960⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2594,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1618 32),Z3458,(R u65 Z441 65)⟩,⟨Z671,(R u98 Z1942 98),Z3787,Z671⟩,⟨(R u82 Z1011 82),Z2276,Z3969,(R u82 Z1011 82)⟩,⟨Z1267,(R (R Z2721 u55 55) u61 61),Z1267,Z1267⟩⟩,⟨⟨(R u75 Z544 75),Z1778,Z3540,(R u75 Z544 75)⟩,⟨(R u32 Z780 32),(R u56 (R u48 Z2031 48) 56),Z3835,(R u32 Z780 32)⟩,⟨Z1063,(R u48 Z2333 48),Z4040,Z1063⟩,⟨(R u82 Z1323 82),(R (R Z2802 u114 114) u120 120),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
