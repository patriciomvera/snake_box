import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 4094009373) (lf 62129454243913)) (node (node (lf 5301739535) (lf 105563585773596) (lf 5301739535) (lf 5301739535)) (lf 12685025453) (lf 15638012103) (lf 64329148555315)) (node (node (lf 810733705035423890) (lf 1982578) (lf 810733705035423890) (lf 810733705035423890)) (lf 32439284441139) (lf 50033618214931) (lf 1056889)) (node (lf 85232590957988797898440714) (lf 66524279136309) (lf 136903762043081) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 11806492703664571351088) (lf 136905372803241)) (node (node (lf 113811198697607) (lf 113261912113206) (lf 113811198697607) (lf 113811198697607)) (lf 97318524510375) (lf 120410416455883) (lf 66528306159669)) (node (lf 47832446984199) (lf 133603213631667) (lf 981902380739747986) (lf 3482023)) (node (lf 121508719730843) (lf 94300641436780481642561560) (lf 14832853203) (lf 3260741))) (node (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (lf 1400875) (lf 1679561) (lf 15906726059)) (node (node (lf 720655664502898824) (lf 136351925076026) (lf 720655664502898824) (lf 720655664502898824)) (lf 62125695688745) (lf 7315628109) (lf 66527500640313)) (node (lf 84628054252200188107210760) (lf 12685058227) (lf 14564368533) (lf 3195173)) (node (lf 1288081172622163982) (lf 136901614182553) (lf 6376087639) (lf 3408215))) (node (node (node (lf 7453250302387237781643) (lf 133050571571216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167055019) (lf 113812943986823) (lf 132507057873101)) (node (node (lf 14161191059) (lf 133054732320846) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 13893189774) (lf 1990875)) (node (lf 7969714099905612644488) (lf 1396146674501828630) (lf 118761685926086) (lf 3506479)) (node (lf 105563922071704) (lf 12685107371) (lf 57731273482279) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 103916399665309) (lf 57731273269289)) (node (node (lf 43433863536651) (lf 1277980) (lf 43433863536651) (lf 43433863536651)) (lf 15906349229) (lf 15638012041) (lf 1666395641519685682)) (node (node (lf 1677910035) (lf 133056342933606) (lf 1677910035) (lf 1677910035)) (lf 63225878470707) (lf 12470512451469814947858) (lf 8658034753)) (node (lf 120407060603019) (lf 31339772715033) (lf 136903761928345) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 106115557171377) (lf 1080992019110232232)) (node (node (lf 927837190414786694) (lf 126456051843126) (lf 927837190414786694) (lf 927837190414786694)) (lf 792729753094504590) (lf 129206375243915) (lf 8121131061)) (node (lf 100615582834823) (lf 1089973376486105234) (lf 1744981) (lf 3244303)) (node (lf 8117288054694580748428) (lf 106115288719529) (lf 1810525) (lf 3211591))) (node (node (node (lf 5033385995) (lf 85771570872336) (lf 5033385995) (lf 5033385995)) (lf 32438747488267) (lf 1630279) (lf 129207851638955)) (node (node (lf 792721505079361672) (lf 1572928) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416605713) (lf 15906611405) (lf 13872528070709319761976)) (node (lf 119307280507029) (lf 12416622741) (lf 9003002018649834406036) (lf 3326245)) (node (lf 2214830105) (lf 1531963) (lf 778327) (lf 3539287))) (node (node (node (lf 95118293049483) (lf 102264782405656) (lf 95118293049483) (lf 95118293049483)) (lf 1053944578930204810) (lf 118211393151111) (lf 130307833036972)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 132503030849681) (lf 7583948873) (lf 1794235)) (node (lf 7969822190145161560200) (lf 101717107957911) (lf 118211594469526) (lf 3162419)) (node (lf 160532187676712) (lf 846779546229620890) (lf 1612345298024710182) (lf 3342691)))) (node (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (lf 127005875364007) (lf 864795044787683500) (lf 13282196222757367775272)) (node (node (lf 5301985295) (lf 133051376877596) (lf 5301985295) (lf 5301985295)) (lf 26941189349415) (lf 58829174317131) (lf 134706483585203)) (node (node (lf 5838675991) (lf 133057014022256) (lf 5838675991) (lf 5838675991)) (lf 11289920813158069854226) (lf 118211795902611) (lf 3195139)) (node (lf 981870491076804746) (lf 66524816023605) (lf 1794139) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (lf 11342766217) (lf 869298094524989600) (lf 59930565173323)) (node (node (lf 3288473615) (lf 105565599039546) (lf 3288473615) (lf 3288473615)) (lf 96768768655502) (lf 1053955576194228362) (lf 136905641074869)) (node (lf 118209782145159) (lf 4094074931) (lf 6241853525) (lf 3391773)) (node (lf 8117414157133615890572) (lf 136901614297257) (lf 6241820701) (lf 3457359))) (node (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (lf 10994736874783114616842) (lf 47834057990151) (lf 7584194667)) (node (node (lf 3422740499) (lf 133053792796736) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 1695823) (lf 136904835801273)) (node (lf 119307280507017) (lf 16443154581) (lf 12617996333166656897094) (lf 3326247)) (node (lf 4362346521) (lf 32439015923739) (lf 194620672491619) (lf 3440987))) (node (node (node (lf 112710479126669) (lf 119856968712216) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 1035941177416278150) (lf 13577380161132188991536)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 7583899665) (lf 7852630077)) (node (lf 6107144219) (lf 101167352135846) (lf 66526426882121) (lf 3424565)) (node (lf 12081004712) (lf 35738222026781) (lf 127008828350631) (lf 3457383)))) (node (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (lf 1035923583082487942) (lf 35738222010401) (lf 132506789404841)) (node (node (lf 96216999387271) (lf 131953073193006) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417126) (lf 58829979607051) (lf 133605898215603)) (node (lf 47832446984211) (lf 133602945179827) (lf 120410953375891) (lf 3293443)) (node (lf 1286173) (lf 66524816023577) (lf 12765570287955625001034) (lf 3522881))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (lf 15637815465) (lf 106115221553312) (lf 1630362445917470762)) (node (node (lf 97316511015049) (lf 1523770) (lf 97316511015049) (lf 97316511015049)) (lf 26941189365777) (lf 630859) (lf 136355885252788)) (node (lf 963870386017198214) (lf 4094074901) (lf 16443416787) (lf 3473695)) (node (lf 1812127759) (lf 136901614280857) (lf 121510733389981) (lf 3162451))) (node (node (node (lf 13624270987) (lf 1179664) (lf 13624270987) (lf 13624270987)) (lf 129204361732267) (lf 12027736546106405347334) (lf 7315742765)) (node (node (lf 5570453523) (lf 1687630) (lf 5570453523) (lf 5570453523)) (lf 106114751783085) (lf 113813078204559) (lf 1121530463204868280)) (node (lf 101715631349897) (lf 31339772796951) (lf 119311441748167) (lf 3359023)) (node (lf 106113677893785) (lf 1414163272302936090) (lf 15705358563) (lf 3244381))) (node (node (node (lf 1140973579) (lf 131951596797976) (lf 1140973579) (lf 1140973579)) (lf 11879686315) (lf 729161) (lf 132506990739632)) (node (node (lf 99516339626131) (lf 136354072559706) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 50033618231379) (lf 1711438234930348092)) (node (lf 6107127827) (lf 100617260679318) (lf 66526426767385) (lf 3473719)) (node (lf 56628540153895) (lf 4094124061) (lf 127558852591782) (lf 3309929))))) (node (node (node (node (node (lf 141838208024582) (lf 3457387) (lf 141838208024582) (lf 141838208024582)) (lf 10847144907794660253702) (lf 106115557187765) (lf 62129454243881)) (node (node (lf 43433863553039) (lf 113260167282716) (lf 43433863553039) (lf 43433863553039)) (lf 11879686285) (lf 13490512009) (lf 64329148424243)) (node (node (lf 954862087250813074) (lf 2031736) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225610018867) (lf 63227757748243) (lf 1056881)) (node (lf 102814874558611) (lf 35737953558569) (lf 119311441666201) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 11806492703664571351072) (lf 132506789159081)) (node (node (lf 783705509597364358) (lf 117659958689846) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524510351) (lf 129206509478091) (lf 7852679253)) (node (lf 84023517546404981246148614) (lf 133602945163411) (lf 1089988771796639890) (lf 3514795)) (node (lf 103914386137229) (lf 106115288719541) (lf 14698569931) (lf 3293509))) (node (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (lf 32438747504683) (lf 1745097) (lf 130307900137643)) (node (node (lf 792713258540826760) (lf 113262583201856) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416622097) (lf 14832738507) (lf 13872528070710125199448)) (node (lf 88520954929301) (lf 12148170901) (lf 16443482325) (lf 3227941)) (node (lf 1288081172622131214) (lf 7084382990303170461848) (lf 6376087631) (lf 3424599))) (node (node (node (lf 86321394720907) (lf 136349106503696) (lf 86321394720907) (lf 86321394720907)) (lf 129204361715851) (lf 127008023060679) (lf 132507057873069)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 13893157006) (lf 1990843)) (node (lf 7969822190145161576596) (lf 1396146674501730326) (lf 972895731106496662) (lf 3522863)) (node (lf 105563922071696) (lf 12550824107) (lf 1612345848116297798) (lf 3162467)))) (node (node (node (node (lf 9799024774) (lf 3285391) (lf 9799024774) (lf 9799024774)) (lf 100616656707719) (lf 103916399599773) (lf 66528037642313)) (node (node (lf 3154239495) (lf 126454307012636) (lf 3154239495) (lf 3154239495)) (lf 15906218125) (lf 1044953874296258696) (lf 1666395090623021106)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 63225610002451) (lf 12470512453668838203410) (lf 8657969217)) (node (lf 120409073885339) (lf 66524279136297) (lf 1117012018962530504) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 106115557171361) (lf 1117020816129196200)) (node (node (lf 927837190347636870) (lf 128655075131446) (lf 927837190347636870) (lf 927837190347636870)) (lf 96768768688294) (lf 129207314800843) (lf 13724918087124272185396)) (node (lf 118207768879239) (lf 1089973376620322962) (lf 5973385299) (lf 3211543)) (node (lf 8117414157133615939732) (lf 106115288719513) (lf 6241869909) (lf 3342663))) (node (node (node (lf 5033517067) (lf 95667175669776) (lf 5033517067) (lf 5033517067)) (lf 58827831894059) (lf 47834058006599) (lf 15772246187)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 14832738445) (lf 136905641238745)) (node (lf 101715631349911) (lf 16443187381) (lf 1761367) (lf 3162407)) (node (lf 2214830097) (lf 33539064487979) (lf 778319) (lf 3178841))) (node (node (node (lf 112710479093899) (lf 105563317338136) (lf 112710479093899) (lf 112710479093899)) (lf 1417261) (lf 127007486173319) (lf 1974385)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 5302198289) (lf 133056612221114)) (node (lf 1269787) (lf 101717107859607) (lf 1777753) (lf 3277107)) (node (lf 1417385) (lf 1548349) (lf 128108608643271) (lf 3359079)))) (node (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 127005338427527) (lf 851282596235411612) (lf 13282196226605859799080)) (node (node (lf 81605370723237347941498886) (lf 136349911810076) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189349391) (lf 58829979639883) (lf 16309313747)) (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 11289920815357093109778) (lf 120410819158163) (lf 3227907)) (node (lf 981886983818403986) (lf 66524279119897) (lf 51133398278219) (lf 3440961))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (lf 15637749927) (lf 106115490054320) (lf 59930564976683)) (node (node (lf 3288604689) (lf 113262180548666) (lf 3288604689) (lf 3288604689)) (lf 96218677297294) (lf 1053962173263995018) (lf 136355885498580)) (node (lf 819738705199775878) (lf 7852171315) (lf 7852499029) (lf 3359007)) (node (lf 2214813719) (lf 136901614297241) (lf 6241755165) (lf 3490127))) (node (node (node (lf 13624254603) (lf 113259361976336) (lf 13624254603) (lf 13624254603)) (lf 10994736881380184383498) (lf 56630151012359) (lf 62129722712141)) (node (node (lf 5570224147) (lf 136352327729216) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 5302214671) (lf 136905574121688)) (node (lf 101715094446217) (lf 9002857885867424759956) (lf 12617996333166656897046) (lf 3162411)) (node (lf 4362346513) (lf 11584825526706189451290) (lf 194621209362531) (lf 3473755))) (node (node (node (lf 112711552966797) (lf 1245208) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 1035945575462789254) (lf 132507057856689)) (node (node (lf 86321931657363) (lf 128657491050586) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 1513252360850833424) (lf 7852499005)) (node (lf 32437539397651) (lf 101167352135830) (lf 48934106505241) (lf 3359031)) (node (lf 1368103) (lf 4362575931) (lf 127558852821190) (lf 3539303)))) (node (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (lf 1035927981128999046) (lf 35738221944865) (lf 136904835915977)) (node (node (lf 113809185431687) (lf 136351119769646) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417102) (lf 12175256455500821782538) (lf 1099011914909499570)) (node (lf 3691175943) (lf 102816485367955) (lf 133605092909203) (lf 3326211)) (node (lf 51131384569883) (lf 66524279021593) (lf 12765570287955625000986) (lf 3547567))) (node (node (node (lf 900812294115631238) (lf 3383707) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 696393) (lf 1630362445917274154)) (node (node (lf 97317584773263) (lf 126456320278586) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688749) (lf 6241755211) (lf 2039929)) (node (lf 963870385950048390) (lf 7852236853) (lf 14295916693) (lf 3490079)) (node (lf 1288047087359016974) (lf 106115288604825) (lf 121510666338508) (lf 3293523))) (node (node (node (lf 11476885643) (lf 126453501706256) (lf 11476885643) (lf 11476885643)) (lf 102815948431499) (lf 12027736550504451858438) (lf 7584194637)) (node (node (lf 10134659219) (lf 126457662455886) (lf 10134659219) (lf 10134659219)) (lf 97318524526737) (lf 13893189830) (lf 136904768684216)) (node (lf 119307817394313) (lf 31339772698647) (lf 119311441748119) (lf 3408175)) (node (lf 106113677893777) (lf 1414162721943142426) (lf 16242229475) (lf 3293533))) (node (node (node (lf 1140973575) (lf 136349643374616) (lf 1140973575) (lf 1140973575)) (lf 12684992683) (lf 860233) (lf 16175169712)) (node (node (lf 117108525670547) (lf 1884262) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 63227757764691) (lf 1711438234393477180)) (node (lf 3959644171) (lf 1515577) (lf 12691900403601361141784) (lf 3506487)) (node (lf 30239724199943) (lf 4362575925) (lf 127008761233574) (lf 3342697))))) (node (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (lf 10847144912192706764806) (lf 106115557187757) (lf 66527500755017)) (node (node (lf 3154239499) (lf 117658213859356) (lf 3154239499) (lf 3154239499)) (lf 15906250925) (lf 15638143177) (lf 1666395641519816786)) (node (node (lf 954862087519248530) (lf 128658296356966) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878454323) (lf 63228026183699) (lf 1056833)) (node (lf 120407060603027) (lf 35737953558553) (lf 136903762043033) (lf 3440955))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 11806492703664571285536) (lf 136904835670185)) (node (node (lf 927820697673220230) (lf 119858981978166) (lf 927820697673220230) (lf 927820697673220230)) (lf 97318524477583) (lf 113813212455051) (lf 7852679221)) (node (lf 100615582834835) (lf 837769598330101906) (lf 1089990970819895442) (lf 3547567)) (node (lf 121508719730837) (lf 101717107974297) (lf 14698569883) (lf 3342661))) (node (node (node (lf 5033287691) (lf 3539327) (lf 5033287691) (lf 5033287691)) (lf 58827026571307) (lf 1745101) (lf 15772442827)) (node (node (lf 792721505079378060) (lf 117660629778496) (lf 792721505079378060) (lf 792721505079378060)) (lf 62126769446959) (lf 15906480331) (lf 13872528070710125199416)) (node (lf 84122774184073) (lf 16443154611) (lf 14832803989) (lf 3260709)) (node (lf 1288081172219478030) (lf 9150449853405433594024) (lf 778331) (lf 3473751))) (node (node (node (lf 95117487743115) (lf 85772107743256) (lf 95117487743115) (lf 95117487743115)) (lf 1053944579064430763) (lf 118210990497927) (lf 132507057627309)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 113813011087502) (lf 1925339)) (node (lf 7969822186296669536392) (lf 1396146124410372118) (lf 118761685926038) (lf 3211569)) (node (lf 105563922038928) (lf 12550824091) (lf 1612345848116297766) (lf 3228003)))) (node (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 106115557138589) (lf 66528037642281)) (node (node (lf 5301723143) (lf 128653330300956) (lf 5301723143) (lf 5301723143)) (lf 8707709976289488486540) (lf 1663051) (lf 16443662547)) (node (node (lf 1677910023) (lf 131957099724906) (lf 1677910023) (lf 1677910023)) (lf 63225878437907) (lf 120410953392339) (lf 3162371)) (node (lf 120409073868947) (lf 66524279136281) (lf 977398781112287384) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 106115557105825) (lf 1117024664621220008)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 120410416439435) (lf 136905641320661)) (node (lf 118209782161559) (lf 1482805) (lf 6241820755) (lf 3490073)) (node (lf 8117414157133615939724) (lf 136902151184567) (lf 6241869901) (lf 3162443))) (node (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (lf 58827026554891) (lf 56630687899719) (lf 1062978719843958954)) (node (node (lf 1812111379) (lf 128655746220096) (lf 1812111379) (lf 1812111379)) (lf 62125695672337) (lf 15906480269) (lf 136905641238713)) (node (lf 119307817394327) (lf 12685058197) (lf 48934106587159) (lf 3211559)) (node (lf 4362346525) (lf 33539064487963) (lf 1859683) (lf 3359067))) (node (node (node (lf 112711552835723) (lf 113259898847256) (lf 112711552835723) (lf 112711552835723)) (lf 3288703019) (lf 127008023044231) (lf 62129722695729)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 7583948817) (lf 8657936445)) (node (lf 1946378251) (lf 100617327796375) (lf 66526426882133) (lf 3309875)) (node (lf 1482921) (lf 35738222026805) (lf 128108608643239) (lf 3408231)))) (node (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 1581121) (lf 136905372803303)) (node (node (lf 96216999387275) (lf 105564793733166) (lf 96216999387275) (lf 96216999387275)) (lf 26941189316623) (lf 50033081278475) (lf 16309313715)) (node (node (lf 3691175955) (lf 136355683172466) (lf 3691175955) (lf 3691175955)) (lf 102816619602099) (lf 133604958691475) (lf 3260675)) (node (lf 981886983818403978) (lf 35737953443865) (lf 51133398212635) (lf 3473729))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 106115490054304) (lf 58830516477995)) (node (node (lf 79724190736521) (lf 117660227125306) (lf 79724190736521) (lf 79724190736521)) (lf 1450033) (lf 1053962173398212746) (lf 136355885498548)) (node (lf 963853893275631750) (lf 4094107701) (lf 14564368595) (lf 3408159)) (node (lf 2214813711) (lf 106115288703129) (lf 12839352759550854397980) (lf 3244369))) (node (node (node (lf 10403045515) (lf 117657408552976) (lf 10403045515) (lf 10403045515)) (lf 102816082665643) (lf 56630687883271) (lf 62129722712109)) (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 91882494582086001678942224) (lf 43435743043599) (lf 136905574121656)) (node (lf 119307280490633) (lf 1499191) (lf 12617996333166656798742) (lf 3244331)) (node (lf 35736342732817) (lf 1414163272303001642) (lf 194621209395299) (lf 3490139))) (node (node (node (lf 918828891648401546) (lf 126454038577176) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 5973286983) (lf 16175169768)) (node (node (lf 99516071190675) (lf 131956025983066) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 1513271052548505616) (lf 1711438234930479196)) (node (lf 50031738724379) (lf 828762948696850582) (lf 66526426882073) (lf 3408183)) (node (lf 30239724216359) (lf 4094124085) (lf 127558852821158) (lf 3178857)))) (node (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 35737953509409) (lf 136904835915945)) (node (node (lf 113811198713999) (lf 102266795671606) (lf 113811198713999) (lf 113811198713999)) (lf 1360113478899384334) (lf 12175328513094859710474) (lf 2007157)) (node (lf 5838659591) (lf 133602810945683) (lf 133605361344659) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 94298575369917379513745432) (lf 12765570287955624935450) (lf 3178821))) (node (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 696397) (lf 1630361895557480490)) (node (node (lf 97316510998665) (lf 128655343566906) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622121) (lf 7315497035) (lf 66528306077753)) (node (lf 1253401) (lf 93091568025198314593337364) (lf 14832836821) (lf 3522847)) (node (lf 10551960966120767406094) (lf 136902151184553) (lf 121510666338460) (lf 3342675))) (node (node (node (lf 13624369291) (lf 128652524994576) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 118211393167559) (lf 7584194605)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 113813011087502) (lf 1121530463204868280)) (node (lf 119309428072601) (lf 30239992635415) (lf 119311441649815) (lf 3440943)) (node (lf 106113677861009) (lf 103916399648939) (lf 16242262243) (lf 3342685))) (node (node (node (lf 25839664226311) (lf 100066027552796) (lf 25839664226311) (lf 25839664226311)) (lf 11611234445) (lf 7047159881) (lf 16175136944)) (node (node (lf 99516339658901) (lf 1917034) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 63228026200147) (lf 1056863)) (node (lf 6107127819) (lf 35737953558581) (lf 136903762043093) (lf 3522871)) (node (lf 56628540203047) (lf 4362575917) (lf 1908841) (lf 3359083))))) (node (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 106115557187741) (lf 66527500754985)) (node (node (lf 5301723147) (lf 119857237147676) (lf 5301723147) (lf 5301723147)) (lf 12684992653) (lf 14564270217) (lf 1666395641519816754)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 32439284424723) (lf 12470404365078758055954) (lf 8658034801)) (node (lf 102814874558603) (lf 66524816023607) (lf 136903762026649) (lf 3473723))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 11806492703664302850080) (lf 1117024664621465800)) (node (node (lf 927837190414786698) (lf 1490998) (lf 927837190414786698) (lf 927837190414786698)) (lf 96218744414351) (lf 120410282221707) (lf 8121131093)) (node (lf 118207768879251) (lf 1089971177462849682) (lf 1089990970954113170) (lf 3383707)) (node (lf 6936696433977169445004) (lf 136901614297269) (lf 990912328639266970) (lf 3162439))) (node (node (node (lf 2885902347) (lf 83572547584016) (lf 2885902347) (lf 2885902347)) (lf 58827831877675) (lf 14228750536) (lf 15772442795)) (node (node (lf 792721505079378056) (lf 119859653066816) (lf 792721505079378056) (lf 792721505079378056)) (lf 62125695688721) (lf 13758980237) (lf 13872528070710125068344)) (node (lf 101715094462613) (lf 12685090997) (lf 16443416725) (lf 3309861)) (node (lf 1318945) (lf 9150418326558640242840) (lf 6376054863) (lf 3490135))) (node (node (node (lf 112709673787531) (lf 100065759117336) (lf 112709673787531) (lf 112709673787531)) (lf 1053937981860438154) (lf 127008023109831) (lf 131957302050988)) (node (node (lf 14161207443) (lf 1753174) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 7583948877) (lf 1925307)) (node (lf 7969822190145161576584) (lf 101717107957927) (lf 118761685827734) (lf 3244337)) (node (lf 368681) (lf 12550758555) (lf 1612345848116068390) (lf 3309923)))) (node (node (node (node (lf 1006706695) (lf 3441009) (lf 1006706695) (lf 1006706695)) (lf 100617059360903) (lf 106115557073053) (lf 13282160193960348811304)) (node (node (lf 43433863536647) (lf 131951865233436) (lf 43433863536647) (lf 43433863536647)) (lf 1433647) (lf 50033081294923) (lf 16443662515)) (node (node (lf 3691192343) (lf 136355146301546) (lf 3691192343) (lf 3691192343)) (lf 11289668611578937106450) (lf 133605092925651) (lf 3187075)) (node (lf 120409073868939) (lf 35737953542169) (lf 1117012018828214424) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 106115288670369) (lf 1925227)) (node (node (lf 2214731791) (lf 136351656640566) (lf 2214731791) (lf 2214731791)) (lf 96768768688270) (lf 129206509461643) (lf 136905641320629)) (node (lf 118209782145171) (lf 3825639475) (lf 7852433491) (lf 3244315)) (node (lf 8117414155484147122316) (lf 101717107875993) (lf 6241869853) (lf 3342667))) (node (node (node (lf 10403029131) (lf 102264245534736) (lf 10403029131) (lf 10403029131)) (lf 10994520702001000833034) (lf 56630687948871) (lf 1941613)) (node (node (lf 1812127763) (lf 131954281152576) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 1062970472097464460) (lf 136905641107641)) (node (lf 101715094462601) (lf 16443220149) (lf 47834326425623) (lf 3309863)) (node (lf 2214797329) (lf 33539064422427) (lf 63229100089443) (lf 3391835))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 963883583378350214) (lf 7584194609)) (node (node (lf 7748434236364146507923) (lf 1785946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 7583932433) (lf 7852630109)) (node (lf 3959660571) (lf 828762948696850582) (lf 48934106603545) (lf 3326259)) (node (lf 1482925) (lf 35738222026797) (lf 128108608413863) (lf 3424615)))) (node (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 819750800968704134) (lf 35738222010417) (lf 132506789404873)) (node (node (lf 113809185431691) (lf 1425454) (lf 113809185431691) (lf 113809185431691)) (lf 25841409253391) (lf 58829174300683) (lf 16309182643)) (node (lf 5838659603) (lf 100617462112403) (lf 133605361377491) (lf 3285391)) (node (lf 981886983751221386) (lf 66524816023593) (lf 50033349713947) (lf 3506497))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 106115489988768) (lf 1630362445917470794)) (node (node (lf 97316511015053) (lf 119859250413626) (lf 97316511015053) (lf 97316511015053)) (lf 35737416622125) (lf 1679437) (lf 134706416484532)) (node (lf 963870386017198226) (lf 7852204085) (lf 14832804051) (lf 3440927)) (node (lf 2214780943) (lf 136902151184565) (lf 121510733455517) (lf 3342673))) (node (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (lf 96218878664843) (lf 12027664488512367419398) (lf 7315742797)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 91882494649641645356941328) (lf 12322848423038629232654) (lf 136905573990584)) (node (lf 119309428007061) (lf 31339772796967) (lf 12617996332616565440534) (lf 3309867)) (node (lf 88521223381137) (lf 1414163272303001626) (lf 133606435250403) (lf 3539291))) (node (node (node (lf 1171471) (lf 128653061865496) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 7047028807) (lf 132506990739632)) (node (node (lf 117108257235091) (lf 133055537627226) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 1728595) (lf 1711438234930479164)) (node (lf 3959644179) (lf 101167352037526) (lf 66526426865689) (lf 3424567)) (node (lf 56628003282983) (lf 4094124077) (lf 1044962122311188646) (lf 3211625)))) (node (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 70922862534705) (lf 136905372803273)) (node (node (lf 113811198697611) (lf 105565330604086) (lf 113811198697611) (lf 113811198697611)) (lf 1360112928808026126) (lf 12175328519691929477130) (lf 8121131123)) (node (lf 5838921751) (lf 102816619585683) (lf 1089990970954121427) (lf 3449251)) (node (lf 103914386186389) (lf 94300641405253634983526424) (lf 12765570287405265141786) (lf 3227973))) (node (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (lf 8560118009301034123400) (lf 178126521466952) (lf 15906726091)) (node (node (lf 6493974569610265067656) (lf 131953878499386) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 761933) (lf 66528305946681)) (node (lf 84628054252200188107210772) (lf 12416622771) (lf 16443449557) (lf 3178789)) (node (lf 1288081172622163990) (lf 136902151184537) (lf 121510666272924) (lf 3359063))) (node (node (node (lf 13624500363) (lf 131951059927056) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 127007486189767) (lf 13429734148749316948012)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 113813011087502) (lf 1990891)) (node (lf 6789122479188201341064) (lf 1396146674501828646) (lf 118211661586583) (lf 3457327)) (node (lf 88521156264080) (lf 12685107379) (lf 1892455) (lf 3318163))) (node (node (node (lf 3154255887) (lf 102265050841116) (lf 3154255887) (lf 3154255887)) (lf 15906218155) (lf 14564270279) (lf 1990771)) (node (node (lf 117108525703317) (lf 1966192) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 63228026216531) (lf 25636634718)) (node (lf 6107389979) (lf 31339772813337) (lf 119311441764505) (lf 3211577)) (node (lf 56628003266567) (lf 4362575901) (lf 66528037642343) (lf 3391851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245e42c82c7112d 0x225616382d31129 0x225442582c510a1 0x225603f829a9097) (w 0x1cca3f5c83b0fd5 0x24663c787339076 0x209c3ae491b837e 0x240a48fc7ef123b)) (q (w 0x1e3a490c8fb0bfe 0x5fc0df49239076 0x249e04e84e0924b 0x1e5a3ccc7250f31) (w 0x1e5e39d84270e46 0x1e4c494c8271049 0x2094413880e9257 0x209601084e2901f))) (q (q (w 0x22e2496c2d3084d 0x160c223492f82fe 0x1d6641d87589263 0x22ea499c5ff0d85) (w 0x1bfa49ac8f102fe 0x2082393c7271072 0x1dc27049379076 0x24ee41d88389273)) (q (w 0x24cc2f187eb1041 0x20ec3c0493d8bfe 0x1e8c3ef87468f03 0x1fc249fc43f03d2) (w 0x250e2f489418e42 0x1bfc49dc93b1041 0x1dca4a3c933128b 0x157c26d4937926e)))) (q (q (q (w 0x252e23384da9293 0x138a4a6c2330c59 0x1294223494f80b2 0x20a6391882892a3) (w 0x13824a9c05509c1 0x1c9439e49558946 0x255e04d84e28e7b 0x138a4acc1fd0531)) (q (w 0xb14213495b8046 0x257e42186fe92bb 0x1ce24b0c73b0e46 0x138a4b1c75f1026) (w 0x4ac2b349658892 0x25a60bf81c092cf 0xa6a4b5c5c511dd 0x74c42c496d8496))) (q (q (w 0x239423388f092df 0x1da6416876892e3 0x25ce0f483110e7e 0x18aa4bac38706bd) (w 0x136a4bbc4810bde 0xfcc2104979894a 0x25f61a586b892f7 0x1c0435483f50ded)) (q (w 0xb04306867092ff 0x1b2440786709303 0x203e38086510bfe 0xc924c1c9630381) (w 0x1e043c74985867e 0x26260ec88c8930f 0x1f643cfc81f0f3d 0x17d23ecc5b5087e))))) (q (q (q (q (w 0x161436d498b8422 0x109448c81c2931b 0x26461d7815e931f 0x10e23d8c8130f61) (w 0x1f843d9499385e6 0x1c7e38f87768f67 0x265641988350f21 0x265e0c281890015)) (q (w 0x1e223e6c83b0f99 0x20d43c149998e46 0x1f524cec7351337 0x61c00549999332) (w 0x1f34418499f8306 0x10e414084129343 0x1c743d249a3886a 0x20fe41f86fe934b))) (q (q (w 0xaaa498c57f1261 0x1c843af49a78422 0x65400481929353 0x65641d87728327) (w 0x1b1a3b9c93706c5 0x1c8c3bd48299052 0x1f0a4d5c73b06c6 0x26b639b87c3904e)) (q (w 0x20843dfc83b0f7d 0x26c638f8736935f 0x1bfc3af88131081 0x1d8a4dac29d1367) (w 0x20a43e347638e4a 0x26de12b82ae9053 0xde24dcc2d9086d 0x20d441949bb8422)))) (q (q (q (w 0x26fe391873a937b 0x240a4e0c5850dad 0x229c46489c3870e 0x1dfc4178740938b) (w 0xb7c0f849c783d2 0x272e16c81f09393 0x1cec14e87230ec1 0xc4c38b876a8e47)) (q (w 0x1e7421f47178e8a 0x7a438e87488e8b 0x1d2616f89ca8e3b 0x1dd24e5c2e70865) (w 0x20d43e749cd9336 0x138a3e0c7c1139f 0x117427149d188ce 0x2756380890293a7))) (q (q (w 0x1dda4ebc7071205 0xbb421b4777923a 0x15140d28104923b 0x1640514105869a) (w 0x70a0d2c4e309b6 0x1d7e3af87210e72 0x8443a4834106e1 0x276e25284e093b3)) (q (w 0x17c4eec2110565 0x27c27184e108e6 0x1094491883893bf 0x248e1ff88398dfe) (w 0x278646384ff11a1 0x179a4f1c6e90dc6 0x1e5c0e149e58bfe 0xe7e4e3839e8f2f)))))) (q (q (q (q (q (w 0x23f24f3c5c911cd 0x27ae48089e98b9e 0x23ba4f6c5b90351 0xaba4f7c88902e2) (w 0x27ce04f89f184be 0x15923afc75f0539 0x27de2bf89f58a22 0x27e61a2868f0651)) (q (w 0x27ee10382df0561 0x1cec421c7e11085 0x27f64b081c28e77 0xdca4ebc9d711fd) (w 0x19f24ffc125063e 0x1c844084a01890a 0x22242d788ee9023 0x281630b848a9407))) (q (q (w 0x20843fec83b0ff9 0x282623584e2940f 0x1b24505c5fd0cf9 0x92c1ec4a0d9042) (w 0x7bc1e34a0f87f2 0x19d447f4a1183d6 0x206641388189427 0x20ec40a4a158f0a)) (q (w 0x20ee327867a902b 0x19f250bc64f0ced 0x11a42714a198476 0x287628685629437) (w 0x108a17cc23505f1 0x23c24cac6f9132a 0x1dd250fc8a503fa 0x122a510c817106a)))) (q (q (q (w 0xd1c2094a238476 0x289e41086c8944b 0x208a514c02909c5 0x261c1eb4823937a) (w 0x1ddc14f4a2b8846 0x28b6416870c8eef 0x28be0f480030e7e 0x205a518c245049a)) (q (w 0x28841b04a33906a 0x92c14f4a218d0e 0x205c41a87ec946b 0x28e6243803a946f) (w 0x28ee48783871199 0x1c36387870d0005 0x19f2387c4ad09c1 0xac2714a3d85ce))) (q (q (w 0x290634f8688947f 0xc241ea89cd06c9 0xd8c49b86c8939b 0x291613c82689487) (w 0x1e0c523c8350eb5 0xe141c3887a8f07 0xbcc20984329493 0x29360f581ed1497)) (q (w 0x226e460824b1135 0x1e2a527c1fd053d 0x1a7c37c47258e4a 0x29460fe85e88f17) (w 0x1de2529c7811061 0x12ac27247218e42 0x295e2e588d894ab 0x1b22513c5ff144d))))) (q (q (q (q (w 0x117426d4a598bfe 0x24c4093856294b7 0x1ee4416873e8ac7 0x291c40b4a5d83d2) (w 0x200e4098802902f 0xa0415748138f0e 0x8b41574a5f84f6 0x1c8639087f094c3)) (q (w 0x18ea3f8c30907ad 0x204c1ec4a638496 0x20d43ff4a658c76 0x18e2534c77514cf) (w 0x10ca409c3d91026 0x1c941ea4a6b8752 0x1ffe52387fe94db 0x1ee2523c2b50cf9))) (q (q (w 0x17f42f147b9905a 0x1eb641687ac94df 0x8fa496c6fd1259 0x217a538c4830902) (w 0xb14539c8990586 0x212c5394a75851e 0x296637e8a5894e7 0xdca53bc6510df5)) (q (w 0xe344694a7985fe 0x1fbe41387ee94f7 0x220253ec46709c9 0x1dcc3624a7f87f2) (w 0x2a0629e84468ee7 0x18aa541c1ef05f9 0x2a1633a867b0472 0x111a543c4690ad1)))) (q (q (q (w 0xbfc1bc4a8988fe 0x2a3612588b09517 0x1ada547c537088d 0x2a4636986db0696) (w 0x2332549c5750d8d 0xd8a54ac8cb0b9e 0x18a2390c5e70e42 0x2a5e36986d70476)) (q (w 0x18ea54cc2390db5 0x8bc10c4a9b9006 0x10e254ec37906e6 0xd1c21b4a9f856a) (w 0x28b43ce4aa18872 0x10d23cec43f0006 0xc964c283250682 0x26161808307145d))) (q (q (w 0x28b6034840f034d 0x10dc21a8235078d 0x204e12588129547 0x10d2552c5fd0da9) (w 0xa0421a4aa78752 0x29c42394aa98872 0xe601c844694e3 0x16fa555c47f08dd)) (q (w 0x13922dec5bd088a 0xc841bc45bf80ba 0x259e4988966955b 0x1b5a557c4ab09b5) (w 0x7a2558c6d30476 0xb9415747178e2e 0x172408881be9567 0x2ade18b8372956b))))))) (q (q (q (q (q (q (w 0x1b1a55cc8350e69 0x1a7c49dc6ff1276 0x2af64e7883c9577 0x1e7255fc6ff0b32) (w 0xf62560c48f092a 0x5bc55a8ac3933a 0xd844d881c2958b 0x1c141ff8422958f)) (q (w 0x2b2e26486689593 0x2b3631e83d10d15 0x2b3e2af855d0a91 0x18da568c2f30ced) (w 0x185433e4ad38ca2 0x2b5e0ec843495ab 0x24943e7cab90f9d 0x1ed255cc17f0b3a))) (q (q (w 0x13ce279843f0f3e 0x13e628084f90f39 0x1e7e24981710b39 0x19f433a82851595) (w 0x2b660b781be8f6b 0x2b6e42381cb10c9 0xaca56ec4670ad1 0x8c0d24a6194c2)) (q (w 0x1744a94adf89c6 0x1bfc39d81c095c3 0x1c6c3c687ae8e77 0x6fa571c003093a) (w 0x2044fe4ae592c2 0x137e03b84de95cf 0x2ba62a989ad0385 0x17d2575c06300c1)))) (q (q (q (w 0x862576c20d0c32 0x210c3e34aef845a 0x258449248438dfe 0x2bc641e86fe92c3) (w 0x1bd4579c833106a 0x82c1d7837695eb 0x2be62038ad695ef 0x20ce41988351079)) (q (w 0x57a3d2c7a5087d 0x25c270483d805e 0x1f1e3f087c695f7 0x20ce37f88330df5) (w 0xf6c57ec7251089 0x1e6c3be4aff8dfe 0x1bfc1b088450efb 0x158401485648f37))) (q (q (w 0x138401284da9603 0x2c161d986d69607 0xd92583c3f907ad 0x15ac36d4b098efa) (w 0x2c0423885609617 0x136c58184729603 0xdcc0138218961b 0x5fc57f4b0f86e2)) (q (w 0x2c4e08f81be9623 0xdda58ac5ff0bc5 0xea41b84b17846a 0x2c6e10685f49633) (w 0xac2374b1d8c3a 0x17ea58fc5f30bea 0x25342fd4b2188d6 0x1854369494d8be6))))) (q (q (q (q (w 0x2c961d683769647 0x2c32593c17f07b5 0x8cc3144b298946 0x2cb60bf859c9657) (w 0x1d423d1c7a3087d 0x1bfa3a8c43f134a 0x88c30948419082 0x1b5a111c5e30bd2)) (q (w 0x17f433a49a58b0e 0x1f843ea4b2f8bc6 0x2bf657e86fe8fab 0xf5a598c11f06c1) (w 0xfac2194b3395fa 0x1bfc55e859a966b 0x2cde2338560957b 0x70259cc6150ce9))) (q (q (w 0xeb436b4b3b8102 0x29ce20a8a72967b 0x27da499c7071265 0x117c50249f7824e) (w 0x24962e28924940b 0x260257bc12915ed 0x1c1c49e49818e0e 0x276621489d8927b)) (q (w 0xa491c7051245 0x1c6c00147198e32 0x1c4638880028e37 0xa389c7130005) (w 0x1cfc0f440038e2a 0x1cfe3a081e88e2b 0x7a23a0c74303d1 0x1dc419e41e98e8e)))) (q (q (q (w 0x10fe3d0843e867b 0x1cc237fc8450dfd 0x209c19e4731906a 0x1cb63f0872c867b) (w 0x1e9a3a1c82d0fc5 0x20b43a54747905a 0x1d4e41687528e97 0x1cfa388c82f0e21)) (q (w 0x207c3f2473f905e 0x1c4e40f87128ee3 0xa3a0c81f0e81 0x202c21f40039016) (w 0x1e863ef87ba887f 0x1c623d3c7df0fb5 0x1f7c3d147198fbe 0x1dbe3c6876e8f47))) (q (q (w 0x25da38dc78d0e35 0x1c144bd478d8466 0x1f6e2e48b128f77 0x277a3efc5c51571) (w 0x72456247e1800a 0x15c42b687a28fc7 0x155c0dc84d68fcb 0x273c3e187b10b3e)) (q (w 0x202e578883f1082 0xa140f5862b0cf9 0x209e542881f8cd2 0x1b12416c175160d) (w 0x208433886f7082e 0x2bc43938811137a 0x294c37b482f9082 0x211600e8218906b)))))) (q (q (q (q (q (w 0x2bc24bbc3f10845 0x124c55f497b939e 0x10bc264867a93bf 0x2afe23c893e9573) (w 0x2b163028607127d 0x1db2583c7270f1d 0x12845864b138e32 0x2d0602c84b2967f)) (q (w 0x19a25a1c4e309b6 0x2d1633a867d050a 0x70c08e81170e35 0x2d261fe871c968f) (w 0x16725a5c48d09c1 0x2c8a5a6c17512f6 0x112c3ce4b4f8d5a 0x103c21b4b5188a2))) (q (q (w 0x2d562d7879e96a7 0x99a5abc0e70a41 0x2c1c2134b5980ae 0x109c49586c8960f) (w 0x2d76123893e96b7 0x2cd25afc6150f69 0x12c24d4b3586f6 0x2d8e116837096c3)) (q (w 0x10da5b2c46d0ad1 0x26f43f64b6787d6 0x2dae3cc842296d3 0x10d25b6c9a10b35) (w 0x20ec37d4b6f86f6 0x2db437c483b856a 0x2bd25b6c3f902ea 0x18c437a4b718ca2)))) (q (q (q (w 0x18c64de85990d0a 0x138a5b9c1751579 0x1640028b7588e6 0x1a0c2cd4b778966) (w 0x19ea341c6f9105a 0xbfc344482d8cc6 0x2dee011800a96f3 0x20225bec7a30ff1)) (q (w 0x1cea404c65f0f46 0x281c569473b8102 0x281e34f85cf1266 0x2db25bfc4bd15c5) (w 0x196c49f4b6d8b5e 0xa0417d465d8cba 0x10d25c0c439086a 0xbfc3434b8387d6))) (q (q (w 0xbb42028436970b 0x2e2608889fc970f 0x2e2e38d87ab08b1 0x1b5a5c6c6630ced) (w 0x5d43414b8f8d3a 0x16bc2cd46838b5e 0xeac56b4b9182e2 0x2e5601285689727)) (q (w 0x183a5cbc3ab0869 0x194437a4b998456 0x158407385249737 0x201c32f4b9d8ace) (w 0x2e8630b85f2973f 0xbdc21b4ba388c6 0x2e9e2408674974b 0x174c28487a10fcd))))) (q (q (q (q (w 0x2ea617b867c8a13 0x12c25d5c12d0acd 0x2e6436344b1898a 0xd641874b998d86) (w 0x2ebe0ed8436975b 0x1a1c34280d90a0d 0x2ece20681f09763 0x3025dac2f70871)) (q (w 0x4c45b24bb7898e 0x2ee608381be96cb 0x18da5ddc4490acd 0x1fea5dec4c10976) (w 0x1a7c5cd4bbf8e3a 0x8fe01a823e9783 0x2f0e2fd84810be9 0x159a5e2c2b5018d))) (q (q (w 0xd041934bc788da 0x2f2e3c784269793 0xdca5e6c0f301dd 0xfcc41c4bcf81d2) (w 0x2f4e08e8ac097a3 0x10825eac44f0aa1 0x1a9c32e839705a2 0x2f5e37d86f90d52)) (q (w 0x2f6622184631739 0x2d1250bc5fd142d 0xdc230bc4410c2e 0x16dc2234bdb8642) (w 0x1d541284bdd8b72 0xeb42194bdf8e82 0x17cc015821697c3 0xcfc1944be38bea)))) (q (q (q (w 0x1b525f2c37906ee 0x198433a4be786f6 0x140c08b855697d3 0x2fb630f844697d7) (w 0x2fbe2c0857d088d 0x2c7a5f8c61b0be5 0x111a5f9c5f308fe 0x10e25fac5890b0e)) (q (w 0x150c5484bf7877e 0x2fee30a8b2317f3 0x2ff6221861f1521 0x1b6a5ffc6b70dad) (w 0xfcc2114c01877e 0x159c2f783769807 0x301e1f98424980b 0x93a604c74d0405))) (q (q (w 0x1a12605c7150ea6 0xde2606c83f1032 0x17f42f34c0f863e 0x304e1d386d69823) (w 0x59a60ac34f0d6d 0x7b435b4c17806a 0x17b41bb4c198c52 0x13fc5ea4c1b8da2)) (q (w 0x1abc60948439086 0x304e08781be97ab 0x2c3a60ec4050865 0x128c26d4c1f8642) (w 0x1a0e1fc86829843 0x252a611c4670be5 0x173c2f14c258942 0x30a635886d6984f)))))))) (q (q (q (q (q (q (q (w 0xb5616a873f0ec9 0x1d9623488250acd 0x1272412c09709c9 0x8623d6c7450f5a) (w 0x136a615c6210c2a 0x11745ce4c2d895a 0x117c26d4c2f8886 0x30ce07b80ee9863)) (q (w 0x1c7261ac4f70ad1 0x179261bc2cb05a2 0x70a61cc60703f2 0xcbc4b94c3b823e) (w 0x30fe22485e2987b 0x19c2620c023042d 0x1b5421985fd056a 0x31161d684349887))) (q (q (w 0x206e3d1881b0d55 0x2492623c4c31501 0x120426d4c498e7a 0x313625784e09897) (w 0x313e28d812f0ac9 0x2d12628c4c50ce9 0x2ca2629c4470c3e 0x2d042714b298882)) (q (w 0x162a5a0c4671296 0x249262ac441088a 0x87c6044c57820e 0x316622e8b429813) (w 0x131440f4c5b8882 0x31761448436903f 0x166a62fc2ed0cf6 0x31445a24c6182fe)))) (q (q (q (w 0x207e40f8a8498a3 0x2a3a631c48d09c9 0x25143644a8f8986 0x319e3b5830e98cb) (w 0x12842f185fd1689 0x31a627184e10892 0x2c0a635c2151641 0x11ac2fc4c6d891a)) (q (w 0x14d42924c6f842a 0x159c0738b3698e3 0x38c56e4c7388ce 0x12144a64c7581d6) (w 0x1a743444c778be6 0x18741e086da98f3 0x2fc622f8bf098f7 0x138a63ec22d042d))) (q (q (w 0x13fc2a94c7f88c2 0x320e27f85509903 0x2ba608884ff15d1 0x155a513c727144d) (w 0x2bd2642c5990f82 0x26641ec4c878c9e 0x322608389fc9333 0x1f7a645c2ff06e1)) (q (w 0x43c5634c8d821e 0x324639283d8991f 0x324e22384c90ce9 0x1b6a64ac6150be5) (w 0xbb433e4c97877a 0x326e29f86b69933 0xd3c36a4c9d8daa 0x32862638074993f))))) (q (q (q (q (w 0xdc2651c1750b35 0x27143624ca587be 0x9c073800a994f 0x32ae23485669953) (w 0x1bea656c399115d 0x183432e4caf87f2 0x27c2704cb18c16 0x5dc0bd871a9967)) (q (w 0xe441fd8422996b 0xadc15e8714996f 0x5e40be87189973 0xfb41c784229977) (w 0xadc15e81e8997b 0x33062518926997f 0x31f601182a518f9 0xac2661c48d09bd))) (q (q (w 0xb741574cc58132 0x332604f84e4998f 0xaca665c5350a41 0xaca666ca610436) (w 0x29141594ccf8056 0xc7434d4cd18562 0x334e10485f4863b 0x15425abc53516ad)) (q (w 0x10e23e0c59f0f82 0x335e1788cd58776 0x336620683b50869 0x6aa5a9c2eb16a5) (w 0x103421a4cdb8306 0x337e2078bb299bb 0x2d6a66dc0f919b5 0x6c25adc2c50bfe)))) (q (q (q (w 0x86a06ec1ad01ba 0x8241554ce18466 0x3396140867a99c7 0x6a40d5828700e9) (w 0x33a60ba8a0e99cf 0xed4675c3bb03e1 0x5c42e281c099db 0x33c622f844699df)) (q (w 0x2714679c58510e5 0x24e40dd4cf5870a 0x295c1eb8789137e 0x24e654588a68377) (w 0x29da409c3f91025 0x294e1fc8a0f14a6 0x33de234809b09b9 0x1e1c3278941165d))) (q (q (w 0x23f44f58a0f1026 0x2cbe4b586e50dc2 0xa7267cc46912ad 0x4c40054cfb83e6) (w 0x279c67fc12f19fb 0x340e37085dc9a03 0x169a5fccbf90da5 0x306454b4d0595c2)) (q (w 0x28dc3424c199522 0x342634e86d89a0f 0x25aa67dc76319f5 0xd141934d0b8dca) (w 0x343e26d8a569a1b 0x34462b08ca90acd 0x17ec2fe81f31485 0x240c1c68d030be6)))))) (q (q (q (q (q (w 0x1bf42bf857d10e6 0x229c2b58107155e 0x119c59b8c2d1a02 0x295c4f38add12d6) (w 0x340e370896a9487 0x17cc2428c25088d 0x2abc5218d030bba 0x295c4f38467166e)) (q (w 0xaac44b4a4392d6 0x18f40fe8241184b 0x20843be87fd06c6 0x8cc11c86c91056) (w 0x1bf42fe84850c56 0x1ff6481856b11f6 0x18dc52c864f1425 0x1de40ca88031042))) (q (q (w 0x284e37488b89057 0x1ff441583610612 0x290c47d890113d6 0x41c2b58aaf11fa) (w 0x2fbc481838d091a 0x15a46168d01114e 0x343c250893110e6 0x279c2b0896b14ae)) (q (w 0x20ae010800a8ffb 0x1b843fe4d0f81ca 0xb7433d47fd92d6 0x24f441388fe9a27) (w 0x15ac5f789030d3e 0x240422e84490aca 0x23ec68189eb088a 0x279c52b87fd1486)))) (q (q (q (w 0x1a7c1c68a20904f 0x1b4c4a08a6e927b 0x28841b0869d0ef2 0x178c51b86869443) (w 0x1b6c36b85fd0d3a 0x24f44818a2106f6 0x157468088a70612 0x1ba445c8827020e)) (q (w 0x25ac00589f710e6 0x279c3fe84690892 0x340c4f5890114ae 0x2222413ca4311f6) (w 0x16a42db86f907f2 0x12b437e8d05127b 0x26f44b58a57104e 0x27ac2fe85e30fda))) (q (q (w 0x23ec3fe84491a06 0x15f436d8b8f1486 0x16dc4444a2193ce 0x2e3e0b5816f0b4e) (w 0x1c9431c86f107b1 0x34563f68a670fe6 0x34541258cb3112d 0x12b447d85fd0bc6)) (q (w 0x341268aca5712d6 0x12b42be8d0317f2 0x209c4b589e714ae 0xd240a381009a2f) (w 0x24f42d385490312 0x34542f187ed137a 0x2e3c68b85fd0d9a 0x23f422486fd1442))))) (q (q (q (q (w 0x290c47d8d0313d6 0x1ff441384ad0012 0x15f42b2896b14ae 0x181c52e410193ce) (w 0x178c5d88247060a 0x1fac40a83d907ae 0x20dc41883f90e4a 0x1bf42db893d1112)) (q (w 0x14a44b585910b92 0x4044818d050d3e 0x12b437488b9171e 0x25ac47e89eb104e) (w 0x1ff42248a4311f6 0x1b94681890114ae 0xeb4481410192d6 0x20844968a591192))) (q (q (w 0x17a43f987eb0f32 0xde41b981f306f6 0x16a44188a768a53 0x3a41eb85a70f02) (w 0x178a2bec6fd05fe 0x21cc4a085851242 0x6ec1eb810f0f0e 0x15f429488a70612)) (q (w 0x1124270809f0016 0x27ac47e890108d2 0x290c47d8d030dca 0x22e41fc85650ad6) (w 0x249c42c81cb0dd2 0x117408084470942 0x295c4b589e70ffa 0x2f744cb85a68a53)))) (q (q (q (w 0x40422384a108d2 0x295c4f387fd08ba 0x2da437b457d92d6 0x240c490869f0bc6) (w 0x225c294855d1832 0x1bf447f86511026 0x27ac47e89010892 0x290c47d8d030dca)) (q (w 0x15f444483f902de 0x117408086e91172 0x25ac4f38a570ffa 0x229c18481ba8a53) (w 0x240a303c1071a02 0x20642c286870d3e 0xf5c087878510e6 0x6ee4f383090376))) (q (q (w 0x1ed41bc80e90b4d 0x178c2f485fd03e6 0x19f4368862a8dfb 0xde41b98207054a) (w 0x1fcc39283d705fe 0x15940dd88a70dfa 0x216400581cb0c0e 0x2cbc44b8927013e)) (q (w 0x5bc1fc852909c2 0x1ba445c857d1112 0x111c25086e513d6 0x117468189010202) (w 0x279c3fe844908d2 0x290c47d896b14ae 0x295c2d184da8203 0x279c4b581010ab2))))))) (q (q (q (q (q (q (w 0x1a2c0f989388377 0x1d8c40c829f149e 0x92c31c88051002 0x27ac374864f1172) (w 0x342c44b84cf11fa 0x23ec03b809f009a 0x252c270800b0abe 0x295c223876509b6)) (q (w 0x2404286851909ee 0x279c4b581010a2e 0x279c52b8a5b0376 0x12b43b2800a8a53) (w 0x146452b81bb0a52 0x16844f3896b0202 0x159a080c96b0202 0x39400541bb98e2))) (q (q (w 0x156632c86f68a53 0x15a42b2847f08e1 0x181e27688588afb 0xdda37ec26f145d) (w 0x8cc10b47858422 0x23f210bc5f30bf6 0x1b7c47e47878496 0xfc40ea84248fd7)) (q (w 0x1fb667a88a683ab 0x11a454385350acd 0x1e1e3c388b88ffb 0xf52400c6e90dca) (w 0x1ffc31d47838f06 0x201623385fa8fff 0xdca409c467042d 0x8640f6822f0652)))) (q (q (q (w 0x6ec2b4481597ca 0x7fc0fb8a2e904f 0x24b61a286d483ef 0x1a2249cc2c7109d) (w 0x28cc344493d8612 0x279e3b1829892d7 0x30724f5c30906bd 0x119c2fc4a2185da)) (q (w 0x293e2ae84e29487 0x295e24284810acd 0x2f9252cc0830539 0xa7a52ec8150046) (w 0x15ac5dd47838f06 0x8c01285fa965f 0x24a434f86c496d3 0xf540f98c8a971f))) (q (q (w 0x2ec63b187250532 0x23ea411c8230ded 0x12042714bbb83fa 0x18542fa4b45968a) (w 0xc041fa83d49917 0x2a2e0f98a8a99eb 0x1b4a680c4c30965 0x12042394d0394de)) (q (w 0x342e32886f69a0b 0x1a1a68ac47f08e5 0x187c33a4d178b9e 0x24403f88529a33) (w 0x346e30388d890a7 0x27f268ec9b3053d 0x7f44da4d1f8122 0x2eee5dd88a6936b))))) (q (q (q (q (w 0x2222690c11f0aa5 0x1c40644d2387fe 0x22fc0b7888e9a4b 0x25be4b788c89a4f) (w 0xfcc536ca6d0dfd 0x34ae04888c29a53 0x93c696c7190ead 0x34be13d8268849f)) (q (w 0x1545bd4d318556 0xc9a5bdc2af0556 0x1b12699c3e90dc6 0x9540f848239046) (w 0x83c09483789a6b 0x13fc34f8b6c9a6f 0x34ee5e1846e9a73 0xaaa69ec5d70be9))) (q (q (w 0x148269fc235045e 0xcc0b04d418a6e 0x35162b385209a87 0x351e159825919a1) (w 0x174a52bca570c55 0x352e38e8d498fd2 0xde26a6c51b0af9 0x1b446114d4f841e)) (q (w 0x1a7c4704d5198e6 0x209e37188269aa7 0x34ca6aac6e704cd 0x22a26abc3e901ca) (w 0x100c21a4d598b9e 0x1d626580749ab7 0x23646aec60711fd 0x35861de84389abf)))) (q (q (q (w 0x358e5b482130561 0x1b9c37185dd0be9 0x8401382b09acb 0x193436f85da9acf) (w 0x35ae2428b2a9ad3 0x1b6a6b6c6d50dae 0x1adc29f84431656 0x12fc55f4d6f9ada)) (q (w 0x1bd41398225066a 0x2afe38186710dee 0x9a26b8c2a106e1 0x7ac69f82b100ae) (w 0x19c26b9c235045e 0xdc0b04d758bfe 0xcbc0688bac9aef 0x35e630a8676975b))) (q (q (w 0x19f26bdc6210cf9 0x124c2ce4d7d85c6 0x341e68385e29aff 0x14945ce800708e1) (w 0x360e242862c9b03 0x18e26c2c6d10476 0x18742fa4d878496 0x362e02e81969b13)) (q (w 0x23226c6c3ad1839 0xeb41b84d8f8e0a 0x173c4a188409b23 0x321627f8c849287) (w 0x364e460857510d1 0x19ea688c02b1a21 0xeb436d4d958512 0x36662ba88729b2f)))))) (q (q (q (q (q (w 0xea421c4d9b9206 0x1a4407683289b3b 0x366c4734691868a 0x36861a283709b3f) (w 0x368e2b084811601 0x19ec6d2c28903e1 0x36a602b82aa9b4f 0xddc1b880e50651)) (q (w 0x36a66d482b09b57 0xac2652cca51b55 0x138a6d6c2390466 0x11045a24daf9a0a) (w 0x110425984e0968b 0x304e0e48c129b63 0x36ce1df84070869 0x7c26dac4830075))) (q (q (w 0x36e61798db785da 0x36ee17582f103e1 0x22826dec0fd02d1 0x1a741a94dbf8122) (w 0xf5c37c80f105fe 0x1cc44cd89bd033a 0x156c5ab419d87f2 0x2d5e2a18c148e63)) (q (w 0x3362650c0531941 0x77466b4cd983b2 0x36666cc88e699af 0x301a6d9c1d91b65) (w 0x17145964c078e0a 0x336e2048cda965b 0x29da3c5c7010f15 0x17246904a778e06)))) (q (q (q (w 0x32062e08c809a43 0x353a6e0c259198d 0x170c3cf4d4f8262 0x2e462e28b908f3f) (w 0x2d5259dc5cb1675 0x17144b44b558b86 0x2fae2e48bea92d3 0x30ea65bc701196d)) (q (w 0x10543f64c3b8b92 0x210e2e188428fdb 0x251a529c70314a5 0x1c0455d49478e0e) (w 0x2cfe2208b3e9577 0x1f024cac7051329 0x171457447c18b82 0x17262e48b4695d3))) (q (q (w 0x20ba405c5cb1015 0x14054482f8e02 0x1c09c40a7814e 0x170464140a9826e) (w 0x4e62c08c2e826f 0x2f02413c6e9104d 0x170c4ef4b478e0e 0x2f063828bd093bf)) (q (w 0x32125e8c7051a51 0x1c2c5ad45c18b82 0x1c4c394809296b7 0x1ca60108b948127) (w 0x26525cac20f17c9 0x1a7c414499587fe 0x1b4433b4829826e 0x320e69782a8985f))))) (q (q (q (q (w 0x1382642c5cf0bc9 0x17bc6704d298956 0x9fc1344d2f8056 0x3716321805f1b87) (w 0x370e1558da91b85 0x19a26e3c3a30865 0x7cc1584dc98882 0xd041b94dcb80ee)) (q (w 0xca400382189b9b 0x37461a08ca51b9f 0x19ea6e9c4710acd 0x841bb4dd59b86) (w 0x37266e4862a9baf 0x18e26ecc2111ad9 0x36c42394ddb8ca2 0x377e02f84e09bbb))) (q (q (w 0x18b26f0cdd906ed 0xdc26f1c5f51786 0x1dfc1ce4d0f9a1e 0x274271439d8e7e) (w 0x18465df86108eff 0x28a25dfc5dd0be5 0xd141b94de58142 0xc642ee4de78daa)) (q (w 0x24242ff89149bd3 0x24142ff890e9bd7 0x37be1d187489bdb 0x17ea6f8c3a303e1) (w 0x32044734d3b9a76 0x167a6f9c90111de 0x124c31e4df58926 0x37e62558b029bef)))) (q (q (q (w 0x19ea0c8c0e30321 0x81c1b84dfb9596 0x37fe1f589ca9bfb 0x7c2700c4890079) (w 0x38162028e038806 0x29c433d864309b5 0x381e1768d8c94e3 0x240718d5507d1)) (q (w 0x382637385dc9aab 0xdca535c2f314d5 0x8cc6524e0b825a 0x13c6278865c9c1b) (w 0x307e60f822d17b5 0x7c2707c2111bc5 0xb6460e4e11862a 0x385629c86b69c27))) (q (q (w 0x23e270bc69f1221 0x381270cc8930b5e 0xa842194e1b840e 0x387e1378c0a9c3b) (w 0x10ca710c69f115d 0x3062711c3bd05be 0x312c3144e258a86 0x389e15184e09897)) (q (w 0xaba714c5ff0d89 0xc541f44e2b85d2 0xbc47084e2d8812 0x60c1f44e2f85d6) (w 0xa41bb4e31880e 0x82c70883729c67 0x157409a4e35804e 0x15a423f8a809c6f))))))))) (q (q (q (q (q (q (q (q (w 0x139c3d24e398aca 0x38f62ba8c809c77 0x1ada6ebc0231bad 0xaca71fc321062a) (w 0x199433d4e41841e 0x38b60c38e2c9c87 0xc7c1f480e306e5 0x391e150867c9c8b)) (q (w 0xdca6e4cdc90cf9 0x8441b84e49825e 0x393602b8dde9c97 0xdcc1bb820d1c21) (w 0x39461ee84329c9f 0x2bce3808af30f15 0x365a729c2f30cf9 0x395e3108e55993a))) (q (q (w 0xbcc72cc6190cf9 0x39760c68b7a9cb7 0x1b6a72fc6a903d1 0x1874730c6d51936) (w 0x15c43614e63877a 0x3996380865d1962 0xd82733c3bd0da9 0xedc0f84e698612)) (q (w 0x399e36a8e671cd7 0x39b61d383b103e1 0x39be4af87b309ad 0x2372738c31706e1) (w 0x5bc4434e7389c2 0x39de0e089691ceb 0x1ffe12587ff12d9 0xa6273cc61517c5)))) (q (q (q (w 0x299240bc687102e 0x173c4784a658496 0x236424988ee9cf7 0x39d60bf8e749cfb) (w 0x7f46c38a6906bd 0x1f7e24987de94d3 0x29a618485cf14d1 0x184c25e852f16f9)) (q (w 0x1a2c34384770452 0xa642f285e90c7a 0x26a42e7824b14d2 0x28cc3bc88031282) (w 0x7f4184835f0eea 0x47c087886e94d3 0x1c860fe872090df 0x2df644e824b1155))) (q (q (w 0x21fa688c0051a21 0x44445a4e7f82e2 0x444451486990d2 0x21d2451c86f10ce) (w 0x2162740c1fd021e 0x258c4b44e83839e 0x123431d4e858536 0x3a1603f8e849d0f)) (q (w 0x242a4f3c9e70dfd 0x1e72744c8af03fa 0x1c0c4204e8b897e 0x113c04884d69d1b) (w 0x3a4608f83629d1f 0xa7414c80430df9 0x3a561bd84309d27 0x109274bc16f1825))))) (q (q (q (q (w 0x7442114e99858a 0xc1c1b24e9b870a 0x88419b81e89d3b 0x3a86095800a9d3f) (w 0x24446c4ea3824e 0x3a9e048875e9d4b 0x2e42754c1c70869 0x14fc3594eab8f9e)) (q (w 0x69c03885ba9d5b 0x1f1c6f94eaf8356 0x24f627f893c9d63 0xc44355876f1039) (w 0x212c467476f8666 0x7f4482484b94ea 0x3ace14e896d1156 0x361a75ac7bb1199))) (q (q (w 0xe1c5834eb78ca2 0x3ae61758436960f 0x3124ccc9990b39 0x378a75dc28b050a) (w 0x1fc0e04ebd83e6 0x92c7424ebf82fe 0x25164a286c49d0b 0x20725a4c3fb1691)) (q (w 0x3b0619b86ab186e 0x854761c12906ed 0x3b1e33f8daa9d8b 0x2c82764c7e70ba5) (w 0x4c1024b218426 0x80a765c2990536 0x36b46f14ecd802e 0x1af437b4ecf8bea)))) (q (q (q (w 0x1d2c76546bd8ce2 0x12b457d4ed18e2a 0x3b4e04d8a0895f7 0x27c276ac263055d) (w 0x200c31c4ed7812a 0x3b6e04f82ae9db3 0x1c32654c4ad1951 0x185436a4edd82f6)) (q (w 0x3b86330867a9dbf 0x2e7a6c4c2091b11 0x17f42fa4b9f8e82 0x194476c8e8c9dc7) (w 0x324664886fe9dcb 0xb8c773c2dd03e1 0x3bae670867c9dd3 0x3bb615582af0046))) (q (q (w 0x1672777c64f1671 0x2aca778c6fb0c66 0x103c0f84ab38482 0x33ae2078cea9de7) (w 0x76466c84370872 0x3bde03b82b09deb 0x3bd677a8cd90e91 0x1dc77cc1f30551)) (q (w 0xf644ce81c49df7 0x1abc1db86d69dfb 0x3c0608d870c9dff 0x2eba156c2410559) (w 0xcfc4e54f0385ca 0xa0c0d34f058682 0x57c00e8a389e0f 0x761a3834d02c6)))))) (q (q (q (q (q (w 0x1c5251cc02319c1 0x1fa42e84f098e96 0x3c360808af09e17 0x1c9a787c3d71336) (w 0x15040d84f118202 0x3c4e1848b328a83 0x2cea714c7071c51 0x189436e4f158e7a)) (q (w 0x3c661628bc09e2f 0x17942f484770c25 0x280426484469e37 0x7d41af4a018cf6) (w 0x6e41b24f1d8716 0x5dc76e4f1f853e 0x7d4790c7151dbb 0x33d478f83f703f6))) (q (q (w 0x1df43b18aff07aa 0x3c0278fc6ff0e4a 0xbb44164f01822a 0x3c961db84349e47) (w 0x29b2793c2b50535 0x1a843434a6d8496 0x1a863f381e90ba2 0x3ca604580850e31)) (q (w 0x2802795c2430531 0x1c643504a018a7a 0x3cb64b1829a8d43 0x19ec33e866517d9) (w 0x3cc612583d49e5f 0x30f2799c1011781 0x30f61ec83d501aa 0x14a279ac06f0189)))) (q (q (q (w 0x1e141b88da91ace 0x1fc42a4f378422 0x35b41a28d6e9e73 0x3cf62e7868a9e77) (w 0x3cfe6d482690555 0xdd258dc23b1635 0xb1441c4f4183e6 0x186c2c486da9e87)) (q (w 0x299c31e45898766 0x3c6a7a2c5cf15e2 0x3d2638e8f478ff6 0x3d2e1a0834706e1) (w 0x32fa7a6c09112d1 0x124c5314f4f9e52 0x3d461038daa94c7 0x70c0f9810706ed))) (q (q (w 0x7b400e836e9ea7 0x3ae40f8401d8682 0x18541738b0e86df 0x1a7c4484f55875a) (w 0x3d6627f8a409eaf 0x7c2189cb130625 0x602589c4090816 0xa7a0c0c7130e5e)) (q (w 0x225a397c1c312c6 0x7cc14a89638562 0xc4a7adc2b500ee 0xb3c213431381aa) (w 0x1440d74f5d8706 0x263e03f898e80a3 0x2b527afc2f51af5 0xdf438a4f6185d2))))) (q (q (q (q (w 0xa241408d789ec7 0x31e663c86d69ecb 0x263a7b3c0a10565 0xbcc6bd498f8586) (w 0x1226244803a9ed3 0x1cd27b5c61d03e1 0x3db667784ff12d6 0x32ea7b7c61d0bf1)) (q (w 0x150c71f4f718116 0x3dd638188fe9ee7 0x1b5429e84850b19 0xb6c1574f778dae) (w 0x219a7bdc2551ef3 0x21aa433ca49195a 0x70a524ca4914f6 0x32b60888a7b8122))) (q (q (w 0x3df617082070561 0x2b8a7bfc3b90dad 0xbd40f84f818976 0x190c2584f8385de) (w 0xb1469544b180be 0x223c0b888f48c87 0x33ee67d83769f0b 0x33ea7c3c73d19dd)) (q (w 0x33ee4fe86ff020e 0x3e2646b81751105 0x25a27c5c20d1b55 0x2f0464889bf0526) (w 0x3e360bf83f312be 0x109c0f9837b06ed 0x185436d4f8f853a 0x239408f88a49f23)))) (q (q (q (w 0x3e4e0bc879c91cb 0x3cd27cac9bf19dd 0x1bc0604f3585de 0x3e667088b0e9f2f) (w 0x3e6e03180970181 0x3227cec0570181 0x1c0cb415382a6 0x5fc44e4f9f800a)) (q (w 0x3e8e03881a89f43 0x362a7d2c03b02d1 0x6a27d3c4cf01ba 0x57a2dbc5b701fe) (w 0x8cc6d54fa981fa 0x226e44d890e9f57 0x48a60bc3af182d 0x3f40b141238e56))) (q (q (w 0x206e23d881a8e57 0x3eb638482c5160d 0xd927d7c2f51cb1 0x1c147c647778eee) (w 0x3d0e3858f429f1b 0x1bc12e86630519 0x3ece71f86d69f63 0x22327d3cfa70359)) (q (w 0x179a7dac8830926 0x3ede0fe844f1416 0x1b5a506c7271419 0x3eda7dcc3b90d5e) (w 0x29bc36d4fb7856a 0x237432888de94df 0x22841c388e29f77 0x161c07f81629f7b))))))) (q (q (q (q (q (q (w 0xad403b80c49f7f 0x8c611888449f83 0x211620882870351 0x5445fa8067017d) (w 0x3f163578ede9f87 0x1b521d0c9c70741 0x13ec3ce49c78d5e 0x22c41258b109f8f)) (q (w 0x2c9a588c2ff0642 0x12642cf4b278496 0x9e40f84fc982fa 0x3f360fe8c849f97) (w 0x1f5a2cbc5970d15 0xefc4c64f879f0e 0x3f460ee84369f9f 0x2304449816f141d))) (q (q (w 0x3f5605e84ce9fa7 0x3f5e45f824b1219 0xbea7c3cf8716a9 0x2ed27ecc1ed03de) (w 0x2444594bb583ba 0x1e0e12587829fb7 0x222249cc939117d 0x101475c4fdd8396)) (q (w 0x2de65bc83729d73 0x3f7e47c817f1181 0x7c27a9cf530539 0x76c6b04fe185d6) (w 0x32ec72f4fe385e2 0x7044b4810d1182 0x2f6c72a4e5f8386 0xea40f6822d0472)))) (q (q (q (w 0x3f961d4899297b7 0x2ee27f3cf4b1b55 0x5bc0ce83730e6a 0x6b42a28102833b) (w 0x103c5d74545834e 0x2aa25d7c88d03e2 0x76c5d24bb983b6 0x3fae03f8ae89fd3)) (q (w 0x119c0978c2d0015 0x6ba5b2cb6515ba 0x3fb620784330506 0x3c1a7f7c4c300c1) (w 0x2f82783c40f085e 0x2b7a7f8c2ed1b2a 0x131433d4adf88ce 0x3fce17b8b411296))) (q (q (w 0x76c7facbb30869 0x31dc2b34ff79772 0x2d4e0ed8b529ff3 0x119c62d86931299) (w 0x213a349c6df15ba 0x6fc03f885702fe 0x11142c74c5b8386 0x3fee03180c48b1f)) (q (w 0x243a7fec40d1b8d 0x6242d34fd39fa6 0xeb46f38e549fff 0x400e256894aa003) (w 0x2442802ca570cf9 0x119c7fc50079576 0x209625788249ff3 0x2cdc5ec8ca91295))))) (q (q (q (q (w 0x378c2338c77129a 0x297451f881498ef 0x7b47c54ca997ca 0x20147f98ade9f17) (w 0xeb47038f9895bf 0x2c3c5108e109fe7 0x401e8038912a013 0x18a4221848517fd)) (q (w 0xeb458783151caa 0x7b41068ca497ff 0x402e1d482f30866 0x395e1d481ed1cad) (w 0x19f2806c6e91405 0xf7c2194e0d9c1a 0x40462338566a01f 0x2447ed817f11ad))) (q (q (w 0x10ca7edc1c3037e 0x404e1b88b0f045a 0x2d9280ac3450651 0x395c7f945178a2e) (w 0xa42ae8aaa96cb 0x76466f84309557 0x279c2e68ebca02f 0x22da75ec24b1dca)) (q (w 0x311280cc87f02e2 0x3954800834f029a 0x406e30a8edf1b2e 0x2ada80ec22b0739) (w 0x18546cb4ab7824a 0x382c34b8564a03f 0x2bf47e95021825a 0x3f641a78be095fb)))) (q (q (q (w 0x408e6b78daa9fa7 0x36aa812c02b0431 0x10ca6e7cb0f1b9e 0x345a813c2ed1b2a) (w 0x40a6488890d1c2e 0x2414685c69f1a15 0x221a484c9071212 0x17d2815cad9124a)) (q (w 0xa6a816c20d0472 0x7ac52549839306 0x14fc2ae858c9497 0x325430b9001205f) (w 0x177480f86151dbe 0x40ce256800aa063 0x199a81ac6952059 0x1a7c4a350379d76))) (q (q (w 0x2476207891ca073 0xeb45b286e72061 0x380611e8e00a063 0x3f22425c28f1095) (w 0xe9c6f34fc98b8a 0x35560728d549bcf 0x398a747c5c71d1d 0x172c7534e6383da)) (q (w 0x2576385895c9d4f 0x35d27aac6211ea9 0xbbc7d84d758e0e 0x37361a38dcc9f63) (w 0x32b200ec3470039 0x74c4c745c78b8e 0x208e3808822931f 0x3952656c5cb1a3d)))))) (q (q (q (q (q (w 0x170c7374d1f875a 0x172e2e5873a9cab 0x2f5a39dcd2918d1 0x102c7d84bd78e16) (w 0x170e2e18d7e98d3 0x20a26bfc5c51d7d 0x1c2458348298e02 0x2c1e1778f2e8e13)) (q (w 0x2c42737c14d1f85 0x406c5b245c58b8a 0x241a588c3ad2062 0x217275fc9132052) (w 0x6ea7d8c6710ca2 0x7c20ddc729004a 0x9e41334fc384fe 0x36761788d9ca037))) (q (q (w 0x295c0f683a91f55 0x3eae32888fc94af 0x16c43618cb10ded 0x2bcc1c98929137a) (w 0xfe455d883f15e2 0xe6c27850318d3e 0x1b2433886a90d4e 0x1b8447744f18d86)) (q (w 0x1bfc3928ce92077 0x273c5198630a07b 0x245c03f8f528c63 0x7747a9c28f10b2) (w 0x2e2a81fc1c70756 0x155404580850a06 0x171c30581c30aa6 0x21cc4a386c30222)))) (q (q (q (w 0x1c9c41089031b36 0x20fc3e186ff0e7a 0x26a439e903f0aa7 0x1a7c0e388410dfe) (w 0x3ca40e145c79206 0xdcc18781070eda 0x1a1c28182ff065e 0x1bfc39e8355181a)) (q (w 0x40fe1bd883f1032 0x393c37481071be5 0x288481f85cf11f6 0x1f0c48088e70792) (w 0x2b126f9c37b107e 0x195c32c84fb060a 0x173c6c38c0d0d0e 0x206442088030d3e))) (q (q (w 0xad44f3503f907e 0x23ec2fa81f30cfa 0x37cc45c824b207e 0x24ec41086c30bfa) (w 0x239c47e85dd0e4e 0x21626f9c9010d3e 0x7640ed88731fd6 0x23bc27f8b6d1112)) (q (w 0x37cc37388b90dca 0x240434f88e7038e 0x41c2a68b7896db 0x1fc41f89fd1032) (w 0x367c1d581dd10b2 0x240c34f81c716da 0x239c48085c711fe 0x1fc5d488588b8f))))) (q (q (q (q (w 0x21cc4c4888896db 0x27ba5bcc11102de 0x21626f9cae50dc2 0x27f46f9807f03b6) (w 0x239c0e388730222 0x5bc45c4df38b8e 0x26fc1b981c10642 0x3fae4fe895f020e)) (q (w 0x262442c888900fe 0x10546f983ab03ba 0x7022e3c5c7038e 0x26fc0e389fd16f2) (w 0x2c4445c4b7992be 0x3d4c03f88ff16f2 0x71c20a828f10b2 0x26fc42089a9075a))) (q (q (w 0x284c4f74b1192be 0x22240888ab515b2 0x2c440ee81db10e6 0x171c0e3895f137e) (w 0x1fc5bc45c791ce 0x22e4473841510b2 0x2b62509c5c70dc6 0x21cc4448b118222)) (q (w 0x26fc50981dd03b6 0x71c37188b912be 0x291a2e3c5c711ce 0xb1c42e4a138c2a) (w 0x20326f9c24b1fae 0x3d4e3288d750e4e 0x356a81fcf8b1701 0x3f945c381f10746)))) (q (q (q (w 0x410e34188eea083 0x2dca45acd931169 0x23e470c88c109fe 0x3ac44af4b739126) (w 0x239c6cf88730222 0x386618f8e309b27 0x2bca718c1cf1091 0x3ac648189011406)) (q (w 0x1fc822c1cb19dd 0x411e43088f71122 0x2e5c1f584071d61 0x7c25cbc5c71b26) (w 0x87473250498752 0x16ac59981f1060a 0x2bcc0bf8cd90dee 0x23bc75888b90d3e))) (q (q (w 0x240c473890111fe 0xa0439388311042 0x171c21a843907d6 0x2cce6c983ab172e) (w 0x19445cbc6e511f9 0x1ba45994d938dee 0x41360e4888ea097 0x2d4c21a8f8b1765)) (q (w 0x22241bd88fb1d06 0x40c455d89470aa6 0x22e46cf88730d3e 0x412c48188e711fe) (w 0x72456c45538b8e 0x154e2a98900a097 0x20c447f869f1b25 0x2ccc21a83eb0e4e)))))))) (q (q (q (q (q (q (q (w 0x240c2e385530756 0x2ecc44445539202 0x10d421c904b0502 0x4444af837b137e) (w 0x367c43988b91576 0x240c47389012082 0x7247184b339fca 0x171c5994adb95b6)) (q (w 0x72c56c4b338aa6 0x257c4448107137e 0x7c445c840d003a 0x2ed47f2904110b2) (w 0xeac21a84390502 0x171c2a98b331b27 0x100c5ed81f08aa7 0x1b944774b338502))) (q (q (w 0x22e4444868317b7 0x347c7b590229c63 0x92c47e8e31081a 0x20c44cd89cf1762) (w 0x22e43938af10dfe 0xad41f589011666 0x31141d684390502 0x347a718c5c70aa6)) (q (w 0x1b527b5c1ed0472 0xeb41a0834f1eaa 0x347c30a8dcea09f 0x2ccc7b58e31209e) (w 0x154c1d68c450872 0x2a9a2a9c5c7051e 0x3af44904aa78b8e 0x22e436f8c6511fa)))) (q (q (q (w 0xad448188ff1b3e 0x3b2c25c87509c63 0x1d46328824b0c76 0x18342ff860b0d4e) (w 0x2bc45338c651276 0x289a75ec8411352 0x19446ba4ecb8aea 0x26044bf8d4aa0a3)) (q (w 0x38c26a5c6511d6e 0x10d41bd83ab0dc6 0x154c55385c7086e 0x414e6a588fc9c63) (w 0x10d421b83a31b6d 0x2a9e2e38aa71c62 0x38c647e8a6d1171 0x415645f8a6d1219))) (q (q (w 0x8b458c82ff1c61 0x154c55386e307d6 0x154c37188b89c63 0x12342698e72a0af) (w 0x1dc2d781750b3a 0x7cc370829d11e6 0x7c42068f4b111a 0x273c4d48bb10496)) (q (w 0x415c57888410dfe 0x10a471882b507d6 0x1b7c2a98aa70502 0x366440744298aa6) (w 0x203e47d890311fa 0x203c2ef90531205 0x299c3938831101a 0x9ac1bd867f15e2))))) (q (q (q (q (w 0x154c82b83a91be2 0x171c21484390756 0x3f5c69383d8901f 0xfac6f8840f101e) (w 0x415c578899b0752 0x171c21484390dc6 0x352a407c553154e 0x2154423885d1d96)) (q (w 0x299c3938831101a 0x3544b9484795e2 0x29b412583d912fe 0x16cc6574d278ca2) (w 0x7a43058cb10f46 0x15d435486a718ca 0x23a45d788771526 0x20c441088471a4e))) (q (q (w 0x16ce578899b0e4e 0xea40f8840f15f9 0xb0415d85b30dc6 0xfac33f8355058e) (w 0xeac1d4837b1542 0x154c55385c70872 0x319411489728b67 0x9ac2ba86a901aa)) (q (w 0x7c443c8a9307b2 0x244c4758fd720aa 0x20844cd880f0b66 0xd5482b872715e2) (w 0xdec55083eb0cfe 0x10e437183ab0752 0x154c55385c70852 0x36644908c648853)))) (q (q (q (w 0x154c36f84288b67 0x32bc2808b7e8853 0x20c03e8ca3169a 0x7cc479829d0b5e) (w 0x10347a5888d0dc2 0x92447481f110ba 0x273c4d48bb10496 0x2bc442086ff1062)) (q (w 0xad41f585530e4e 0xbdc2e384390502 0x3f9436f8aa70872 0x415c2a984290b8e) (w 0x2474674888880fb 0x1b8447e81f111de 0x171c7f28af11336 0x415c2a984290dbe))) (q (q (w 0x225a03ec07d0746 0x81c652442985be 0x10cc0f688970aa7 0x10a61d4807d0852) (w 0x41422e3c31f0015 0x23fc47e88fb101a 0x240c21982b50e4e 0xdec55d8900901f)) (q (w 0x240c423c3ab1b3e 0x10a42ee8e0f101e 0x23ea407c07d112e 0x23a648088ff2072) (w 0x34e44444aa79b3e 0x239c48088ef1172 0x1b945538ad715fb 0x203c42386e71206)))))) (q (q (q (q (q (w 0x71c4fe48479206 0x1dc2178785020e 0x378c32389dd0556 0x225c40788470422) (w 0x319a407c42900fa 0x2aec6f540038006 0x5bc55a484798ca 0x222481888b8954f)) (q (w 0x381448088ff10e6 0x2afc3624b4d9b3e 0x1a7c32885b1128e 0x222447e892115e6) (w 0x20c4484890111fe 0x337c393880d1042 0x2bf2484c90307d6 0x2dca57eccdf0dca))) (q (q (w 0x337c47689150dca 0x242648486e715fa 0x24561088f4b1949 0x10a403e88971212) (w 0x225a214c80f0856 0x21ea407c3ab1396 0x1dc50688ed1712 0x19ec0f8827f055e)) (q (w 0x272c173837b0746 0x367c53581c7112e 0x242603e8429101e 0x1f444b85531c09) (w 0x154e48484030856 0x22e257ecdc90cf5 0x239c43988890fc6 0x22e23f1c2af0482)))) (q (q (q (w 0x1f8c03b88e716f2 0x225c21683eb082a 0x1f8e484855300fa 0x375c0528a7104d1) (w 0x81c4fd82ab1b52 0x76c206840f03e2 0x225c48a842d0fc6 0x2424215807d0aa6)) (q (w 0x280c41947e38852 0x193c1448afd0dca 0x1f8c0ec8a4d0cf6 0x10b42a98897122a) (w 0x1f448483eb0856 0x37c421a44298852 0xb7c70282d905be 0x10e420290488aa7))) (q (q (w 0x225c2a98aa1086e 0x240a2a9c07d0852 0xb7c6f78435169a 0x27641d184348fc7) (w 0x20ce16c82df03e2 0x222445c89bf15b1 0x3f7442c490992be 0x740838909122b)) (q (w 0x1f8c1d584350826 0x240a00ec2e505b2 0x269c6cf9007108e 0x104c1bd83ab04f6) (w 0x7455084370872 0x746f78ff4803b 0x41223f1c2d905be 0x2a8421b8439081e))))) (q (q (q (q (w 0x225c2a9801d0fc6 0x313200ec42900fa 0x2a840f84553813e 0x3f9444b82e70fc7) (w 0x10a400e8c5f108f 0x2484278401d80fa 0x2164439880d1042 0x225c172872711fe)) (q (w 0x10a615a807d1b3e 0x1d2444b49099206 0x11242718d1a934f 0x223a4ecc5ff0bce) (w 0x24120cec8bf033a 0x1fbc0ce89d916e2 0xd4c501869d107e 0xa940a186e10dbe))) (q (q (w 0xc641b8837303e6 0xb9421781c7134e 0x1f400e86e3112e 0x50e481890903b2) (w 0x383c108869506e1 0x225c21782df0286 0x50e216807d003a 0x67648185b311fd)) (q (w 0x21ec4608b111125 0xeac0ce490991da 0x6760a1843306f6 0x257c4df8b1110e5) (w 0x71c45c88e71112 0x13c40588b78934f 0x22e4473885910e6 0x10542ff89a703b6)))) (q (q (q (w 0x367c3938821101a 0x13c647f88fb1206 0x13c24d3c0b11ae9 0x269a278c01d0dc6) (w 0x222447e8feb0ca2 0x20340e388fb10b2 0x23fc0ec81dd0e4e 0x67421584f11206)) (q (w 0xde20cec01d0dbe 0xea470786951912 0x84415880771e6e 0x225c0e38143033a) (w 0x2d9a0a1c01d00fa 0x10a421c419d85ca 0xdec2d944298286 0x2eca214c9030852))) (q (q (w 0x10e421a82df05b2 0x10a621488fe89e3 0x21e22d9c40f1371 0x36a469849a7a09a) (w 0x26e64198211086e 0x148466584431f49 0x2adc69b869b0dc2 0x10d41a78319069a)) (q (w 0xeac21c82e505be 0x10e416f82d903e2 0x26e42ec84290756 0x1b8c44b86df0286) (w 0x2bf20a1c01d00fa 0xb9c4e58a4d1b2a 0x283473b88b4869b 0x71c4af89bf1212))))))) (q (q (q (q (q (q (w 0xabc62e807705ce 0xea40f8867b04fe 0xb9c1a6837b0746 0x22d61198f3e8853) (w 0x2832484c67d15fa 0x272c1bd89031b3e 0xb9c4848429081e 0x1f437188970dc2)) (q (w 0x10a600e81430dbe 0x225c17382111ba9 0x1b7c03e84290dc6 0x2422214c01d0286) (w 0xb9c4e5834d081e 0x276636f86e3112e 0x276444b82e71e6d 0x740a184290756))) (q (q (w 0x3d4c47e401d80fa 0x23fc47d890300fb 0x342c47e4143856a 0xdca214c90111fe) (w 0x20c42144a0d9912 0xfac48184298e4e 0x24844a24a4d8866 0x240447f89458d3e)) (q (w 0x2934538c90306f6 0x72444441438286 0x23fc4a28902949b 0x1b9c0a149459202) (w 0x2840054b118dc6 0x8b46e74b4d93e6 0x280c53b4b739b56 0x397a5bfc3eb16f3)))) (q (q (q (w 0x23bc10e80b1059a 0x76c0f8887310b2 0x71c5bf81d9081e 0xb3632883eb0dee) (w 0x1b84166840d1405 0x10e421983eb14ee 0x23f43288d75056a 0x1c9c39e880d1062)) (q (w 0x23ec0a18b110dfe 0x79c3a842cd91fe 0x3af46a585790aee 0x1f445d890510ea) (w 0x1d8c406883114ce 0x225c37f872715e2 0x19fc58883550e92 0xeac1d1837b0286))) (q (q (w 0x22e203ec2cd056a 0x2c44b441e79622 0x71c0ed88ef10b2 0x280c65788888163) (w 0x280a058c6510162 0x10dc1f58a771de6 0x20c433886e10162 0x1bfc39388110e7a)) (q (w 0x50c32881e71d1a 0x1f416683a90746 0x23fc47d88fd0bfe 0x389c6b4407d9206) (w 0x240482188888163 0x1bfc392807d0dca 0x2bc44e787271062 0x50e03e86df03ce))))) (q (q (q (q (w 0x10ca0f3c1ed1ea1 0x2afa166c40f05b2 0x15e42bb87518cba 0x23a434f839b0726) (w 0x20c44a2890110e6 0x23ec39388110bfe 0x2dca1c9c1d91d1a 0x10e4207840d1392)) (q (w 0x2c440a18393086a 0x1f436f88ff14e2 0x40345b8407d9206 0x1b9c47e89010d3e) (w 0x3fe41198c768287 0x23fa1c9cc23100a 0xfe421441438286 0x3ac21cdc8891172))) (q (q (w 0x10a644488b907f2 0x119c1c9864509b5 0xe6c37284288af3 0xea47c541438286) (w 0x191681e88fc8737 0x5bc52986e11405 0x23a644488b911fa 0x25161fc816f07ad)) (q (w 0x1b8c44b86df11d1 0x378a4e4c8ff0286 0xdc479b869505be 0x33fc1bc4a718422) (w 0x10bc7078da90d2a 0x27241088a710752 0x50e03e801d0286 0x23a636f88e911fd)))) (q (q (q (w 0x145c2fc836b0d25 0x9ec512469388ce 0x10e421b82ab07c2 0x50c4e482111066) (w 0x76c6af414380fa 0x357c5a981f09393 0x272421a83a30752 0x1b8c20385dd0726)) (q (w 0x50c03e801d0dce 0xf4430686a09393 0x70436282490486 0x434084896d0536) (w 0x1cf44108a3306f6 0x2bc467d89fd0ec6 0x1a8634f86ff0e4e 0x346c742851711dd))) (q (q (w 0x1a8448086df11fa 0x21cc42c891700fe 0x76c0ec88b911fe 0x1f42ef801d038e) (w 0x28964e488970286 0x742ee83931abd 0x3a0c3504abf80fa 0x22e44398901122e)) (q (w 0x40fc1d585df112e 0x2afc2bc885311fe 0x1f44e48a25112e 0x5fc2e54579803a) (w 0x1a866f88ff48b97 0x272403e8a250736 0xe6e0a1857916a6 0x2e0410690351631)))))) (q (q (q (q (q (w 0x11045a045798872 0x1b7c28b86930c5a 0x742bc83a91a36 0xad4742451780fa) (w 0x23d420781cf086e 0x24340f8887910be 0xea43708517117e 0x225c2bc83a30756)) (q (w 0x3fd228bc07d0dbe 0x36745a98df116a6 0x2724512839b0a2e 0xb7c79b41438286) (w 0x172c46c439b8752 0x27c45c885911de 0xb940e3878519fe 0x27741558833085e))) (q (q (w 0x177432386e70dca 0x74108839b1c1e 0x33fa28bc14300fa 0xde44dc842f1b52) (w 0x175c34a86e314e2 0x8441cd8e0f0a2e 0x240c03e801d0286 0x50e643867a80fb)) (q (w 0x7b41798e0d14d5 0x145e03e8a211f32 0x1ba43328c590c55 0x15e633d867d15fa) (w 0x2a742e5cd1106f1 0x159427b868905fe 0x175e34f8abb0ad6 0x41c2eb86e9208d)))) (q (q (q (w 0x10bc2bc885313fa 0x71c28b837b0752 0x2bc4519895f137e 0x1f400e86e7112e) (w 0x40241bd85d68a2f 0x1fc51989fd020e 0x225c42c890115e2 0x7428b840714d6)) (q (w 0x70a28bc1c700fa 0xdc4083823316da 0x32b22ebc373161e 0x15ac46c8565020e) (w 0xdec1d48abb0af2 0x1a1c27b82ff0bae 0x173c4df8a330d0a 0x23f44af8af10d3e))) (q (q (w 0xbdc44b88fb1202 0x7437381c70a2e 0x145e03e904100fa 0x1b1443985771589) (w 0x175c1bd83ab1576 0x18f425e82ff060a 0x92c6c386590d0e 0x240447e869f0b9e)) (q (w 0x1c9c41088b911f6 0x28cc533895f137e 0x12f60e3889715e2 0x1cf40ed8d7f10b1) (w 0x22e447786ff0852 0x1f425e86e5038e 0x2db225ec517112e 0x7240e0810714ae))))) (q (q (q (q (w 0x15de45c816f2096 0x1a822ebc3a319b9 0x15dc4448693923a 0x257c6c989bf10e6) (w 0x225c03e8fe5003a 0x12f648184bd0a2e 0x1f543cf8adf11b1 0x23bc501888912be)) (q (w 0x1b9c37485dd11fa 0x145e00e807d097a 0x39543d584eb08b5 0x5f446c8e7d0e36) (w 0x42408681c115be 0x1bfc03f89fd0e7a 0x23f4477885910e6 0x225c28b81db03b2))) (q (q (w 0x152c37386e90bba 0x1f425e85df003a 0x2004648445b838e 0xfe40b788b90852) (w 0x10a644b88b91112 0xafc10244eb88b6 0x1c6414d829f0e9e 0x704477817b1002)) (q (w 0x1d8c084810d1afe 0x257c37f89fd137e 0x22e442c887300fe 0x225c27581db03b2) (w 0x12f42ef835508b6 0x4104214445b838e 0x402c349807d08b6 0x10a603e84bd08b6)))) (q (q (q (w 0x225c45c86451111 0x7b41d48a4a88b7 0x213c03f8cee897b 0x116a275c8b710fe) (w 0x116e21486e30dbe 0x257c4df8d7f2075 0x116c0ed88b910b2 0x71c21486e3112e)) (q (w 0x3f94349845a8853 0x812214c07d0852 0x1cfc4b9874d0002 0x224c7ab81428003) (w 0x1a7c0a1445b82e2 0x116c0a1c8f911ee 0xf7c1b9445b9406 0xeae09683ab101e))) (q (q (w 0xb9c2bc809d13f5 0x170c46c45178dce 0x15de47e895f0faa 0x116c1d581df0a2e) (w 0xb9c1478a030286 0x7421486e90dce 0xf7c6fe414380fa 0xfa21d5c42b1c0a)) (q (w 0xd9c5a680a5030e 0xaac1578e19041e 0x19ec0a18fc303b6 0xeac53589cb1b8e) (w 0x50e03e842905ce 0x1f40a18b87108d 0x19f20a1c429051e 0xeae6e1836b14ae)))))))))) (q (q (q (q (q (q (w 0xd36173867b069a 0x3c141d180771419 0x20b432081f1055e 0xb9c25e867b069a) (w 0x50c00e807d0852 0xeac166434d838e 0xeae17389091a26 0x7c222dc3a903cd)) (q (w 0xd341d586631ffa 0x740a1845b0cf6 0x50e03e842905ce 0x19ec0a18c5d108d) (w 0x1f421482e7051e 0x370c1b590048287 0x276448483a91a26 0x740a186df0dc6))) (q (q (w 0x1f421482e7051e 0x50e7e1867a803b 0xaac1cd8f370746 0x10a4173801d0422) (w 0x2d8c587401d80fa 0xd3617f8b2680fb 0x10e2036c06d099d 0x2a2c2f4439b85be)) (q (w 0x159c27b84490d16 0x7cc66843ab8aca 0x12f618f8e488853 0x3b5228bc2071b51) (w 0x1bc0644579812a 0x30c03181e08c8b 0x190c14f40c7818e 0x377427141e18532)))) (q (q (q (w 0xc7c0978a9c8c87 0x1a8637488f48d27 0x1e7e1bc80ed17c9 0x3132407c6df1199) (w 0x2547fd4833812e 0x22cc4b088d6908f 0x3cc0eb815e92e7 0x27260eb81a69373)) (q (w 0x138424689650f81 0x231c6fa88c28f83 0xdc06049d9919a 0x283604f870e93f7) (w 0x374a512c547035d 0x292e29284430a6a 0x3cf252bc0951c55 0x250c4664a6b89fe))) (q (q (w 0x15f2538c8cb11a2 0x7940d54a4b9496 0x145e17185169517 0x136c22084c51509) (w 0x81c1554abf9686 0x120c0b24ac585c6 0xfc41ec4adf88fe 0x188c01c848a95e3)) (q (w 0x122e56f84728073 0x211a311c09d1c55 0x140c7e3484785d2 0x2c4655785dc95bf) (w 0x334258cc23505f9 0x34d2593c20f0142 0x2d3615882b3046a 0x2a1a5b1c5dd0bf5))))) (q (q (q (q (w 0x2db600387fd0a4a 0xdd20ddc0070375 0x201434c85f91b0a 0x1d244db81f08d33) (w 0x2dce2408470936f 0x3e2a5bfcc730015 0x28543f84b1b9636 0x2e262e78d06942b)) (q (w 0x2d042628c7d0cf5 0x2ebe4a5880513a2 0x2a5a5d8c14b0265 0x1d940994c4d9c4a) (w 0x241c0fe89748ecb 0x3e241ec4975915a 0x22664ba889898b3 0x35ea4bac61517e5))) (q (q (w 0x18542fa8bf3845a 0x292444f4c5d9cf2 0x9401085669493 0x159c5d886d698bf) (w 0x2d7c58084710d1a 0x1e341bc4bb18dbe 0x1e362b285670d2e 0x159400586970b95)) (q (w 0x21222e5cc4f19fa 0x215a627c1d3039a 0x4044b089fd0102 0x25ce080897318cf) (w 0x24943e7810118c1 0x31ce4ef88fc98c3 0x1e3c418883b0f75 0x37ea41dc72707e6)))) (q (q (q (w 0x1e3263bc91d05ee 0x321e09690210766 0x40446489c51075 0x22944da88f09077) (w 0x225c15a885318e6 0x317c2648cd10cf6 0x2ec42dd80051a22 0x368c27b851b0a6e)) (q (w 0x236441d8b5f0c3e 0x1b7c2d487b5190e 0x4040f28d8f0dc6 0x21cc73e8c8c9913) (w 0x257a646c8a711fa 0x43c5734cb18202 0x3234452885710e2 0x2ae436b4c8d8202))) (q (q (w 0x368c29b868d0b76 0x2ae636f87b516be 0x2ae44ea801d1919 0x71c64481d911b2) (w 0x40436f85bd0b52 0x31cc5e088c69573 0x16ec264867b056a 0x2d7c6d184f70a6e)) (q (w 0x1ed42d488d91076 0x2f06080896f1b1e 0x363c3c6810718cd 0x1e5c4634c6792de) (w 0x225c1bd885318c2 0xb7436b8107056a 0x14dc34685671e5e 0x368c23881f109ee)))))) (q (q (q (w 0x2d7c310861f17aa 0x172c00288d918ce 0x16a46c7896f1782 0x172e08086df0f6a) (w 0x32325e0c2f303e1 0x336421a83b713aa 0x236448e8bc1081a 0x31ce741887298cf)) (q (w 0x31cc644ccd903e1 0x175c6334c8d85e6 0x2b2c33d8c8d1782 0x16a455c85cb123a) (w 0x26d22e5c6df0b7a 0x22ac48285d78122 0x175c4784ab98202 0xad455c89df114a))) (q (w 0x9a4715867b112e 0x2c1c0028c5f0992 0x146c29b8bb10b76 0x2d7c30f8da309ee) (w 0x172c37185a91076 0x1b7c3da88d91b1e 0x5d78202 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(14,1116998822741934174),(28,596752388752150814567853006993),(40,66497856824778177679360139),(54,8707854107422429126795),(58,995390085313699978),(62,8486331036855090684078),(73,23575750664013640577925126),(83,113261375783055),(84,117659959230615),(88,71335294362919492103053487),(99,58034933280043013631991944),(110,8117414157133615882380),(128,95),(130,121508719665298),(145,118477903405421912725274630),(155,12618090910408166268998),(156,9187568539678377894089),(161,1085466478055350440),(169,55919313131750608111542412),(192,27202970889757340920266758),(200,981870491076845706),(201,119859250954395),(202,3383607),(206,869290946088542269),(210,932353986194964614),(221,8929206034601757237383),(234,96718788228419618215272465),(240,91281500304216125042147366),(243,8929061902373466005673),(244,222104838832168),(251,31131758528153741401669642),(267,8523413684433464967302),(273,891425031574052344718489616454),(280,126455515504777),(287,70124486732194071539032209),(295,17531121683048928624328710),(342,792729752825872427),(358,869295894897729693),(362,33851841631294956146851856),(380,7084382987553988771984),(393,34456525915544701768908806),(398,9003105606938620502163),(402,7121280982050149761170),(414,127243722429311588778786836),(422,11585361481452877209647),(439,7121289988149154676881),(457,74962330121229603585056975),(461,869295894897696928),(462,19344916285881439817629720),(463,36269877760486248263516184),(464,36270136028414079079350296),(469,7505377983709173572520184189345890),(532,8633913992243559088167),(543,220457719136328),(557,8929093428670369226921),(580,1049431081818857606),(581,569517102945257196904988704902),(600,130305953980587),(606,968376736571383955),(623,113813011087375),(629,708167595791297950662873440288),(632,869295894897623197),(633,378345254753468432),(636,27506272503542194532073478),(644,34458149440711615975153682),(651,1085468127255666827),(660,98416425255046),(672,66498926925102680015872140),(674,465519862336850895076083253388),(681,129206509232267),(684,14020102020550418202669),(689,7933045819780329840787),(699,70729761082526610580267034),(700,1058442681200550027),(702,8486470663288824971398),(708,1121523314298642585),(711,1117012018358452376),(715,111829881506892948152139803),(729,869290946961080477),(731,66196547657538609962229900),(734,14832844956),(735,932353984919879819),(736,34760011924705551143452694),(737,12765628834750780792858),(738,4929100957977402257311998371430447),(739,842273747645841542),(740,15090724729618744590346),(741,4929222287587486753331813545017403),(747,330794508123477536631146222092327310336059),(771,9664602191),(776,36271648864101102147436584),(779,132506856513737),(785,1085481321395208337),(792,8458081752435895626034420575330386),(801,579425459663930110096941596806),(802,6494033124652764766344),(814,4169455099202062680104),(833,7708172398800219968447085843800093),(840,134704335896755),(841,69521167570066619963170950),(844,330794342172799683370721218246018749218966),(848,131953945608282),(862,7708226811946639649682388093968432),(894,18438037404183536125165574),(895,28992077918),(900,4464535439940503601184),(902,213856219643910),(903,120410415939723),(904,216055242899462),(905,218254266155014),(906,213308745809960),(907,34456525915544702910005266),(908,222652312666118),(909,224851335921670),(910,224853617901608),(911,3449143),(912,31435871654542306642878486),(913,1292559484488826894),(914,3547451),(915,27717009502),(916,118211594018951),(917,65288783476248604570755222),(918,3514649),(919,28411490944058791521599502),(920,119861331779735),(921,3383583),(925,108207753172554966517997666),(926,3547423),(927,216057524879400),(928,218256548134952),(929,3187043),(930,213310893555784),(931,3187015),(932,106114953126063),(933,3186983),(936,517290344560671890502310452308502714417192),(937,3186987),(940,3383599),(943,28411527860064937077555214),(945,3547439),(946,65289927291486859166933138),(948,3186995),(951,36272091640008663909163026),(952,3252579),(953,316949224343213723158590046230),(955,16624574905800796888285198),(958,3547447),(959,113812742463633),(960,3383611),(961,32340979549720044529565710),(962,1040432681274695830),(963,128655343083563),(965,1711434386572542012),(966,74962366983184306536898710),(971,316941062212147251711582584846),(972,3547457),(973,4722789852024635015190),(974,3099395317538511470598),(975,8929174493463661822102),(976,3318099),(977,222656742391880),(978,224306009833544),(979,3318109),(982,32039633624114613744893962),(984,3481935),(985,3514703),(986,132506856521949),(988,3187027),(989,1441187618846343216),(991,3383639),(992,62567150450249943745183770),(993,3449175),(995,3514711),(998,3383643),(999,2842911),(1002,3514715),(1004,3431499767861029175324),(1005,1288077325875019802),(1007,32342160285471893740584982),(1008,7896138818633998917771),(1009,869291496649851040),(1010,1824024375511933004),(1013,1990762),(1014,977399328853729337),(1015,3449191),(1016,11585073225236054728730),(1022,968391031765778567),(1023,32644945066125572801159182),(1024,14697226283),(1025,3481963),(1026,1040455773166624934),(1028,33853944816845430664527916),(1029,38688983926947801589170246),(1031,133603548545088),(1032,3481969),(1033,69823804979453883109982342),(1034,599232499111764944048062873734),(1035,287236849347309189185243791398),(1036,3449203),(1037,36272091640020210794725428),(1039,9150670556728431042760),(1041,4464634542775094181944),(1042,1058459725174284427),(1043,968382784086392978),(1044,36574249204355436173115448),(1045,83022926962826),(1046,132506923172013),(1047,36574286196933771651694657),(1049,129206508986507),(1050,1418704259151396924),(1052,4722789856972772868128),(1053,74962293011541729439612987),(1054,55616491349509745386070151),(1055,28186771550),(1056,28455207006),(1057,38689869442725882091987023),(1058,4462605538907061055616509398958228),(1059,8892118861434261217419),(1061,1080969473349263407),(1065,113259361722383),(1075,1116992773347090489),(1076,963872585039691799),(1079,117657945169943),(1098,1360113478899417105),(1100,6288141257870824840332470433357874),(1101,9150639005139001606187),(1105,117659959230487),(1114,70730757467960454830981289),(1138,981902378725490711),(1140,1094506663329890351),(1156,614091105900292554434501009580),(1162,10470162465),(1163,95667176218673),(1164,2629919),(1165,1445707159580131350),(1166,1085473624679514269),(1167,2941231),(1168,136354877808745),(1169,423374102322216989),(1170,1288079525166710806),(1171,113813010899089),(1172,3449209),(1173,3088705),(1174,1121523862913589427),(1175,12482994203),(1176,119311441690777),(1177,13872496542763753201752),(1178,1035947773545725979),(1179,3088695),(1180,8855274904080005603375),(1181,4722911482202540408888),(1182,111829918476942290041921591),(1183,3099395317540793450536),(1184,3481959),(1185,38689869460746878073749542),(1186,172627285393437),(1187,4464634545523806421080),(1188,968389932254576791),(1189,127008023109834),(1190,9150666051479267770566),(1191,113813078196363),(1192,954876934080757899),(1193,113813010735243),(1194,129206509478030),(1195,113812742217863),(1196,11142297321521979711530),(1197,113812742398087),(1198,11806425149669892284448),(1199,28723642462),(1200,4722789871266356789270),(1201,96768164479022),(1202,13892698183),(1203,968386083359498375),(1204,1288079525166710798),(1205,1878064824006098994),(1206,11142315338119512449038),(1207,12886081569),(1208,8043712770668483002454),(1209,539804123670973337397513945110),(1210,75264524642109967430238414),(1211,96718788228419618752167965),(1212,113813212414091),(1213,23287824478),(1214,136355885252793),(1215,1711434386102509621),(1216,13577348635934796931113),(1217,28411527860067136100843534),(1218,17833685210871661313736710),(1219,2629947),(1220,88521223381056),(1221,1044962122311065775),(1222,1121523864993988761),(1223,38689094508320955268513809),(1224,55314591967526261657600136),(1225,1085473625417785504),(1226,4280058992004220321821),(1227,120407060603014),(1228,232760536037143348928926007322),(1229,3416379),(1230,2580767),(1231,102814874558598),(1232,3121499),(1233,7121280983149728497820),(1234,1121530461929537689),(1235,1080949682677350433),(1236,3481903),(1237,1292563883072208918),(1238,2810143),(1239,3088727),(1240,2547999),(1241,20335034462),(1242,38689426680315922522431502),(1243,7121253956603356496011),(1244,55616380669045303061651592),(1245,1040432131183337622),(1246,3416445),(1247,3514655),(1248,1121530462063755417),(1249,136343804387383),(1250,136352328237113),(1251,1121529913448792245),(1252,56825306493165181198278796),(1253,1085473625686343855),(1254,34758831188952051322503190),(1255,3416411),(1256,127008023109774),(1257,118211393167502),(1258,2031745),(1259,16644964481),(1260,7018293144695921616952871096942618),(1261,113813211955339),(1262,1040432130981970062),(1263,4722848418613416312911),(1264,8929206021953145167936),(1265,864793938631483456),(1266,13208413754460270542886),(1267,4722789847626051567654),(1268,128650578813027),(1269,11437499272096421175334),(1270,66196252509633430609363084),(1271,14631010331),(1272,842269899086741643),(1273,932347939015483531),(1274,972895731307430035),(1275,118211795427475),(1276,134702658117778),(1277,7416311777693990502540),(1278,576512431497592846),(1279,842274297670213779),(1280,132505983983792),(1281,14631010397),(1282,8892371093803075444872),(1283,36574249303445074409619530),(1284,127007485706375),(1285,16174678121),(1286,120410416210059),(1287,11585037195888474431514),(1288,1116994424628682904),(1289,136905372786737),(1290,13688002049638943612954),(1291,132502963200105),(1292,132503567728809),(1293,118211392684167),(1294,8080646800016091431062),(1295,8486484158686758821927),(1296,1085473625619234989),(1297,7969898772231695442056),(1298,74054823978158554413744268),(1299,38690090848697360352739384),(1300,113809588076679),(1301,316932297315501120111107112986),(1302,58337054090517623562469515),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1305,3416435),(1306,11142315338119445266446),(1307,3039591),(1308,1049465169229701263),(1309,9150639008432972570679),(1310,132506721984687),(1311,113810661818503),(1312,1666398390298755122),(1313,1044962121573064870),(1314,1053944579265749130),(1315,16175136817),(1316,9150449851754151936057),(1317,599232500292500697545736077446),(1318,10469253145),(1319,977399330532155534),(1320,13208332681418425950255),(1321,34156102421708652494954522),(1322,1058466322848465038),(1323,1085463728873414795),(1324,11142189231282564939793),(1325,118211393175753),(1326,599232499111764944048062873743),(1327,103915594293390),(1328,96218677321870),(1329,109411771653779054783848495),(1330,32644945066126123295170586),(1331,3416427),(1332,2434173912501107104681488659439663),(1333,111829881547431942942285874),(1334,38689574254271261716135983),(1335,108208048306936699987705926),(1336,4908922549542408554641803662852134),(1337,1080959577744744497),(1338,1080943079768596527),(1339,1711429987989159996),(1340,101167351906355),(1341,10551960991960700026902),(1342,1040449725315760270),(1343,864776894657568827),(1344,121510599164104),(1345,8855301946026721869968),(1346,1117025214578606280),(1347,968389382498336903),(1348,119311240364231),(1349,544751652661591744684886229136),(1350,7084387452663326171179),(1351,121510196502728),(1352,1121529363693240532),(1353,113643749955257344492765209),(1354,8634112159971199967296),(1355,9187577558973267247304),(1356,1121515066820534441),(1357,1914089222441615402),(1358,8486326530506415587462),(1359,106115221422129),(1360,106115020226720),(1361,74960522106096258303393944),(1362,136905573728361),(1363,10551929455767185498137),(1364,106115221528736),(1365,119310837670039),(1366,1094477526070509718),(1367,129207314800838),(1368,136905573990569),(1369,869290945081884715),(1370,1288077324331466777),(1371,828762948898070675),(1373,544998783139381304),(1374,4722789871818260496410),(1375,74962293200719308108980422),(1376,27506161805062804009533446),(1377,1292566082363932698),(1378,1085468127255675049),(1379,28411823044005510519111694),(1380,1441187618644819997),(1381,130307833176236),(1382,7505387856700126030729720984199195),(1383,73752592532275843088703636),(1384,1085497268139204777),(1385,1630365194696540234),(1386,136905372786864),(1387,869298094524833945),(1388,10551960980964577091606),(1389,85772108693537),(1390,1040449725517127830),(1391,34759827421229969580310534),(1392,13892804747),(1393,32039412254177976394006534),(1394,576512431497625622),(1395,4722789864667475001361),(1396,34759975017706602023297038),(1397,61057026490673648194666635),(1398,1085494518957400233),(1399,1035925232752582790),(1400,11584848044703789326362),(1401,544998783139414076),(1402,576524531226361948),(1403,100616656593031),(1404,869297544769020057),(1405,120410415964299),(1406,74962293200719305290121384),(1407,4722789853673566847002),(1408,8486475169637500305608),(1409,13893189767),(1410,1121530462130856089),(1411,1121528812594897041),(1412,1950088878576943126),(1413,136904768421977),(1414,1035945575932575944),(1415,8486331036855090659496),(1416,1089995919091949766),(1417,103916399558813),(1418,13208413754460270772294),(1419,824256049930616982),(1420,8855301948225745158288),(1421,8929264587446643253417),(1422,1121523315976364201),(1423,8560329705974331457736),(1424,1040455772629491847),(1425,1121530463808970968),(1426,1121502422369616022),(1427,70729798237272470224715911),(1428,1058472370632253645),(1429,1080992019110232231),(1430,1558296054712582203),(1431,118207567044679),(1432,1396163716999209010),(1433,9187347847351838892209),(1434,106114683740217),(1435,1040450275608510671),(1436,136905372827879),(1437,1288072926284955665),(1438,1121530462130938039),(1439,1035948325181448397),(1440,8634116677871190270156),(1441,1053962173465329862),(1442,1085496166949920910),(1443,14020070494803673833564),(1444,224854490456104),(1445,13892698187),(1446,6899915548466227757198),(1447,9187573055923462799573),(1448,26297235985448724523532298),(1449,106114483200145),(1450,1558304301049831453),(1451,134706416558269),(1452,1053937981860438159),(1453,299615645461891771489036132384),(1454,264944558653512676857186967592),(1455,1121528814071767261),(1456,12175256455500821782571),(1457,1089999768187879590),(1458,616567288468572639522555617454),(1459,106114684551229),(1460,127008760782983),(1461,15975456864322930016288),(1462,8929206034605582499975),(1463,106115489857593),(1464,4722888962556008579164),(1465,1049465170840576134),(1466,8486466158039527440518),(1467,579425459663930110101102878920),(1468,14020507366507517141052),(1469,792729753094414482),(1470,8633913996085943459883),(1471,8523368657784717525126),(1472,72542670448848202592682128),(1473,106115221422141),(1474,1666430276203339874),(1475,1085473625619144864),(1476,35063092001903540909523014),(1477,30830486416546749686562822),(1478,1085496718383251629),(1479,15532735037343917735992),(1480,190221619183645),(1481,869298094457725081),(1482,73146875099735434166681735),(1483,1794154),(1484,7627077366491404415415201427030088),(1485,14020102020550821240924),(1486,8929206035155875692742),(1487,33853944816841031007174696),(1488,1085494518957547718),(1489,1085494518957662409),(1490,1085473625686147217),(1491,132506990485703),(1492,132506721984657),(1493,972895730301067417),(1494,1378133375638200343),(1495,596757829619414443738894295222),(1497,869298643475431581),(1498,1085473625417654417),(1499,7564079388915934544008),(1500,869295894763380881),(1501,126456051392551),(1502,1630361895557636173),(1503,1089999768255258822),(1505,127008761258150),(1506,720655664502865969),(1507,1040450275608019079),(1508,1089975025887764626),(1509,15200693613226860347424),(1510,63475173277808086433841299),(1511,828762947153215635),(1512,423374103060561962),(1513,225331384385924658206475477010),(1514,1121529912375042229),(1515,940931148387079202435282509884),(1516,8929264583050610270409),(1517,1925210),(1518,121510733349021),(1519,32038452888361113923944458),(1520,1121502422705299632),(1521,8560329705972183711912),(1522,8929061901822569136274),(1523,136905574121529),(1524,132506923630797),(1525,1540294300318351379),(1526,1121528814004502732),(1527,136903762043084),(1528,1121523315976560841),(1529,136905372278951),(1530,136903761952921),(1531,1121502421899804825),(1532,1121529363693281496),(1533,9187568552323835470040),(1534,1121529364297220297),(1535,5050919226832315608065118324506792),(1536,1121523865061171353),(1537,11806492703664504242208),(1538,70428452361209932601024662),(1539,1441187618846277664),(1540,14462706747891402465286),(1541,17531343052985563827470346),(1542,4722888963654916227154),(1543,842273746773524627),(1544,1612416766616059942),(1545,10551960978765352484889),(1546,134706416484541),(1547,65288746528717261354746001),(1548,75264561576132710451806408),(1549,75264229494205337832972438),(1550,869297544769175725),(1551,73450729886136926427553966),(1552,129206509478086),(1553,1044962122311327951),(1554,96768433111086),(1555,13208386729564038815814),(1556,1121515068766748853),(1557,9187564044322335940742),(1558,120410416398475),(1559,9187564045974489211056),(1560,127007486197961),(1561,64383048328715367900954771),(1562,118210788769875),(1563,1842034374364004401),(1564,13208413748962376736809),(1565,1288077325875019790),(1566,6368958884011645846577117779017768),(1567,1612398074985767010),(1568,819750800968704143),(1569,7464543302034975121872213387386988),(1570,1121502422705299616),(1571,121510599155912),(1572,1950108670390173718),(1573,8855486620551492485288),(1574,75264561576132710787383496),(1575,85771571175457),(1576,132506856521931),(1577,1121528814071611596),(1578,136354006221005),(1579,1288112512663248928),(1580,777492238729148972721857060906),(1581,708167595791243879978815979542),(1582,9187564043226314096814),(1583,118761685377159),(1584,3394610782212584636438),(1585,113812742193227),(1586,4722911475605470642232),(1588,8892389092256384262289),(1589,1040455772629557383),(1590,13892640843),(1591,1044962121035997319),(1592,1089990971155439762),(1593,10201727009),(1594,1040449725315375251),(1595,72846414703409535105867921),(1596,111834825765780588316999730),(1597,1121523315305160857),(1598,100067437764751),(1599,113812943519879),(1600,12618090910408166268950),(1601,579413066993516285054074077322),(1602,13208386729564038815782),(1603,8966167077297705115801),(1604,869289297358069913),(1605,1121528813870399654),(1606,72844901872225562244808737),(1607,28411823044005510519136270),(1608,4722789854223926640666),(1609,1085495068377907400),(1610,1121528813870399686),(1611,1121523865061171369),(1612,132506721984685),(1613,134706416525492),(1614,9187568547375093317812),(1615,1121523863249158325),(1616,111611974123661),(1617,104575551798932480008347677),(1618,8929075413172348158118),(1619,931005870027791523546487750760),(1620,599232499886541710892159123602),(1621,972895730904776839),(1622,576504186167099414),(1623,14020102016151365050397),(1624,3506304),(1625,113813010899083),(1626,224854087524358),(1627,1441218405574549536),(1628,1747432393037717551),(1629,222657211752454),(1630,96718788228419618550841369),(1631,1819489987075645487),(1632,1058459725644292241),(1633,113812741644303),(1634,792729752825897095),(1635,1085463729074946190),(1636,932356186829086859),(1638,8486322025257252274310),(1639,896312544523829383),(1640,8633913992245169733770),(1641,1044962122311000233),(1642,869291496448458905),(1643,106114214731921),(1644,106115020071065),(1645,8117409665079062012051),(1647,106115557032093),(1648,1049465169229701254),(1649,1040428282691272873),(1650,132506990387373),(1651,544755278406032920444406988938),(1653,7121294494498366398617),(1654,106115288629401),(1655,1288079523354746894),(1656,1040448076048335047),(1657,136903762042904),(1658,1414162722278776874),(1659,968387732895309959),(1660,118211392708743),(1663,118209782145162),(1664,1053963823470960778),(1665,108208048433055081740124230),(1666,1049465171377447046),(1668,1121523865061097589),(1670,1103514961828012178),(1671,6789226069126523510922),(1674,1035947225669755014),(1675,13651113095330943262770),(1676,136905372827849),(1677,13825605745),(1678,4722789847075960176654),(1679,9187568547373482696884),(1680,1540279456911474743),(1681,10469515325),(1682,7563957791726800871560),(1684,129207314800782),(1685,927847080649941007),(1686,164378196393990),(1687,128106460790951),(1689,56826413423925238221193362),(1693,8523413693231168536710),(1694,1094503917638443174),(1695,101716571013289),(1696,995415378779332754),(1697,65289410570967669760229511),(1698,65894427117316265315844242),(1699,6862977020473640075402),(1700,224308023312483),(1702,73450730012249808406995078),(1703,968374537145409671),(1704,75264155684704447117074579),(1705,1089984367642452046),(1706,6936818040514165268627),(1707,56826413423925238221193367),(1708,8486321992267675230262),(1709,869297544769216672),(1710,16107307087),(1711,16107815056),(1712,1121502421899878560),(1713,1040455770549117063),(1714,127558852501670),(1715,96768768532615),(1716,1062978720112394410),(1717,1080992019110371495),(1718,9187577558973266985127),(1719,75264561576132708304060583),(1720,6789226075725338370219),(1721,1053944579802652841),(1722,13577348635934797389872),(1723,65289410570967669760229521),(1724,1121528814205984944),(1725,136905372336297),(1726,132506721837225),(1728,4908912642396202648349303235002568),(1729,1117024664621359272),(1731,13355929156955920621615),(1732,1121523315976298665),(1733,981896331680506002),(1734,9187347846252058771629),(1735,1572993),(1736,1121502422369714342),(1739,1121523865061171383),(1741,136349643120727),(1742,869295344739156113),(1743,136353804386393),(1744,1103483076057931942),(1745,8597218685024632193230),(1746,130304812941480),(1747,1085471426126151848),(1748,96768768655499),(1749,8929061902373466046630),(1750,128104850071694),(1751,8597218683924583137414),(1752,8634058125027780444298),(1753,1121502422637977753),(1754,896308694488260742),(1755,1085473625149415592),(1756,132504104632497),(1757,106114953126033),(1758,65288783476248604570755208),(1759,927841582420713487),(1760,1085496714558021774),(1761,8744810635517526139046),(1762,130305752514731),(1763,869298094457921712),(1765,96768767614991),(1766,103916131229846),(1767,599232499111769452597506064552),(1768,4908912633630383511871285630451880),(1771,101167351849095),(1772,75264635363083714307678375),(1773,1630365194696540202),(1775,113810930253963),(1776,75264635363083714307678358),(1777,9150666051479267508390),(1778,113811198763143),(1779,1121523862846480534),(1780,1053967119656853683),(1782,9150639029324163661929),(1785,594281947880267333963476230187),(1787,13355924648408021327914),(1788,129207314800775),(1791,1085473625417834557),(1792,128103306305670),(1793,869298644482097320),(1794,106115557187752),(1795,9187564022332975931565),(1796,16242204859),(1797,968375087236792473),(1799,74962256293718160435437736),(1800,842273747646120104),(1801,869297544769167533),(1802,134706416476340),(1803,1090003059340124272),(1805,7121294495598079500455),(1806,7121289990348647784615),(1807,18438258805648117498970122),(1808,1116992770998689846),(1809,1121502422705234089),(1812,13872496542763753201720),(1813,1085463728873414798),(1814,6899906541816393212043),(1815,7121285486199533084817),(1817,896317493198766215),(1818,6899911046515666509959),(1819,8006783227888810475654),(1820,995413729243398294),(1821,1837530776011923528),(1822,103367622207080622914215958),(1823,1103498469489172659),(1824,824254950485901447),(1825,132504909906093),(1826,6936818046012461760659),(1827,1085495065290563751),(1828,968375087236792467),(1829,1040432681274720431),(1830,13892935819),(1831,8523238036351483216022),(1832,7121285486749288890539),(1833,132506721984681),(1834,4722776353871411855374),(1835,9187568552321285021865),(1836,132506654736553),(1837,132506654875817),(1838,8080516174183870578843),(1840,1121529363692978356),(1841,1121529363625943209),(1842,7626485627525553365355790273511464),(1843,1121530463204679852),(1844,11437499272096421175318),(1845,1121502422503882920),(1846,136901614297260),(1847,616559730283776518244101374091),(1848,828762948898177171),(1850,119857236893723),(1851,86446239585475346231984142),(1853,8486484121854260568154),(1854,119860592730187),(1855,837755298705260571),(1856,8486186851289478258711),(1857,9663946777),(1858,32342123247851515010088977),(1859,1630414672786972714),(1860,9150620988537844391975),(1861,3431472739662302363654),(1862,28455084126),(1863,12322888959833657655343),(1864,1396163716999208998),(1865,6125438744705404038538038238920710),(1866,869298093987987513),(1867,10551960980966120595481),(1868,96718788444595699669393440),(1869,11806492703664571342873),(1870,11437247068317056942099),(1871,1819518574713471015),(1872,968358042658816138),(1873,118207768879242),(1874,13824811023),(1875,2914801762269296590870),(1876,106115490054177),(1877,157786026164253),(1878,136355885498585),(1879,539805937133561809179447034001),(1881,747786514375139103323181146126),(1882,96722699510146236577939504),(1883,13355951674954057474095),(1884,869297544030847121),(1885,1067448230181216398),(1887,916150591401302634678472015922),(1888,297140974715081595626671513649),(1889,828762947891437703),(1890,1040432681274515591),(1891,6863017558368784269427),(1892,222109000056931),(1894,10847144907794660253719),(1895,74962256293718159898493070),(1896,6125540256393235927987932551790632),(1897,127007485730951),(1899,842269899086766219),(1900,1914089222441812010),(1901,932341891634380939),(1902,213858971246598),(1903,1121530463808970936),(1904,132506923409584),(1905,127008760971369),(1906,508965588342390826),(1907,1085466478122492072),(1908,132503232192687),(1909,8892366571509669748870),(1910,8892366571509669814442),(1911,136905372786797),(1912,63145347830451359732031829871780257818),(1914,106114617417881),(1915,96768768655375),(1916,792729753094307879),(1917,792729753093464079),(1918,28411970635968100255842318),(1919,1121529912375124149),(1920,213858702778378),(1921,869298093920854161),(1922,1085473625216540847),(1923,58337496888945382551404692),(1924,162181455118376),(1925,224307486441571),(1926,3408000),(1927,576493741612089370),(1928,3383424),(1929,38689869402176441069002778),(1930,1950102071508418577),(1931,9187577545777181294761),(1932,4169387534761419202592),(1933,891425031574052344718489354278),(1934,11437526291494759424041),(1935,38689094481296608926752810),(1936,2176950012070290743302),(1937,132506923311277),(1938,1121502422705283232),(1939,1360184397399408654),(1940,222654258888719),(1941,11142099159290017587238),(1942,1292559484488859662),(1943,1121528812594921645),(1944,11585037196439035723823),(1945,35738087718944),(1946,8892109854235006476430),(1947,1040432681274704047),(1948,963849490866233359),(1949,75264561576132708304052391),(1951,8633913992795529773222),(1952,828762948696719399),(1953,4169387534761486311456),(1954,38689869460746878073782314),(1955,1010267275345448851108805279782),(1956,7261399777570449922909246547361830),(1957,103916131229862),(1958,10551947481162623344672),(1959,2398310943704054120463),(1962,75264524651099022461124785),(1964,13651135613328006242354),(1965,3288653839),(1966,96718788228417418722279441),(1967,136905372278929),(1968,1121528813869981841),(1969,14314966166514163875880),(1970,1121528813870096557),(1971,932341341542989959),(1972,136905372475561),(1973,9187568525932334817449),(1974,287236849089221406438027665422),(1975,1121523314097201318),(1976,1824007880018452495),(1977,1103503417291497651),(1978,1966209),(1979,9187577548526832779416),(1980,788225053955334286),(1981,842269349196734606),(1982,824254950418817166),(1983,1121530462130839705),(1984,32039965665507386935296006),(1985,132503232192657),(1986,1080983767806246939),(1987,3948013102772791779342),(1990,3468397749161574129696),(1991,53175245572228331539964286925090848782),(1992,1121528813870317752),(1993,27506161791550352840015878),(1994,1932094270068727822),(1995,6383294111765278867592),(1997,7637672708777528352904),(1998,6309507128873035325576),(1999,119859250946183),(2000,837769592356388891),(2001,66498483964537087903039633),(2003,4787193425973100968219013121548428),(2004,55617266144289887205113992),(2005,15704399981),(2006,36574175430877293685628960),(2007,132506654679185),(2008,911194596387726154242516713488),(2009,75263602219316446341030067),(2010,8634004053787322966044),(2011,886437909709385194021698543663),(2012,1121529912375025817),(2013,1080992567254687822),(2014,9150512902143969075257),(2015,75263491412736369298186390),(2016,720655664367935503),(2017,130304208887976),(2018,9187573055923462537397),(2020,1558304301049856011),(2021,98967926169768),(2022,108203104088588605979025455),(2023,1121523864994062489),(2024,869298093987930257),(2025,616568195125877223662843969680),(2026,71334740848004539675189385),(2027,8855491099955487432747),(2028,1080963428250927248),(2029,708167596529302794111547605014),(2031,1117012566838542363),(2032,869293696008650897),(2033,1121502421430018193),(2035,8929075414271926919334),(2036,1085473625686122641),(2038,66498041350774506225090708),(2039,66800715464475091397607563),(2040,1121528811319910573),(2041,616566985831122729758635704488),(2043,869295894427836561),(2044,74962256293718162583183510),(2047,8117553796212875042955),(2048,9187568547373482696854),(2049,1040451924875927691),(2051,74962330121164173783793720),(2054,12550635613),(2055,869297544769200304),(2056,1040450275608486038),(2057,69520355917831526730317998),(2058,1103514962096447634),(2059,7121271971551621914777),(2060,981886983817609243),(2061,1053939631262097546),(2062,31736664204860319722733592),(2063,9187564043225643098295),(2065,616567288431679147526644490420),(2066,1035937327380496551),(2067,132504104665261),(2068,916148777938759152711781638194),(2069,86446239585475346231984150),(2070,1040455771018895529),(2071,9039881987201338376343),(2073,986402131471908998),(2075,8855504637145870639246),(2082,1288079523153321998),(2085,10551960980964375732246),(2087,75264524470952838343073969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c02a8e010181 0xd241a38eaf1f3e 0x16ec36b84cb0786 0x368c28d85370d1a) (w 0x16a441d8b5f0c42 0x363c2e585bd0dc6 0x175e2eb86df0f6a 0x7c241dcd8f1075)) (q (w 0x2c1c36b8ab98772 0x18846d185370d1a 0x1ed42eb883b16be 0x175e2e586df0b52) (w 0x23ba346c537160d 0x1e3447e81070fbe 0x1a340f8478d8dbe 0x2d7c3108bd51b46))) (q (q (w 0x1ed42d488d90f1a 0x1a362e585d70dbe 0x1e3646481d110e5 0x1b7c3da8c870d1a) (w 0x76c63b45d78bae 0x172c2eb868d8dbe 0x268453b45cb8b7a 0x23f473e83f3165a)) (q (w 0x175e46488ff11de 0x1ed62e586df0b52 0x225a3efc40d1e49 0x3d3431d80771566) (w 0x1cf4401885912d2 0x2cb43eb87d309da 0x23bc47e8e7d0ca2 0x16a441dc8d911fe)))) (q (q (q (w 0x67444b49a18dbe 0x20c45318a771a36 0x2cb43e987cd1006 0x23bc47e8e7d0ca2) (w 0x71c0cec8d911fe 0x1ed436f85a91342 0x2c1c0f845cb8b96 0x1b8c2e588b88f6b)) (q (w 0xad43cc8c068b97 0x39f45968a010fae 0x16a447788fd1192 0x16a42eb86df0b96) (w 0x4044bd47d38dbe 0x26860e6888692f7 0x2ace44081c910d5 0x2664174824b112d))) (q (q (w 0x25bc1f9817f1402 0x23bc47e88c91cfa 0x21925afc1010b52 0x2d7c2eb4bb183a2) (w 0x172c36f85a90fa6 0x5d41fc89988baf 0x29da3e9c4930202 0x20c431d85c3079e)) (q (w 0x257c39388030faa 0x40432887031d1a 0x216478a87d68e4f 0x39f43468b2d02fe) (w 0x16f447788d911fa 0x20ec2eb86df0b52 0x20ee2eb86df0b52 0x1a3448e8c8d1401))))) (q (q (q (q (w 0x1c9a346c1c70b7a 0x1a340ce47278926 0x16a42eb883b038e 0x1b8c45c85cb0dbe) (w 0x3a6c087891a833b 0x110c2dd45cb8202 0xbcc6b045d78882 0x19ec15a8f328d1b)) (q (w 0x4040fe8d1c9077 0x15de08085769237 0x7c24afc3eb1749 0x1f7e346891d0fbe) (w 0x35824ccc3b31c15 0x2ec254cc3bd1532 0x3eac47f4b5f839a 0x2ec616f8d60974b))) (q (q (w 0x181a531c65114c5 0xeec1cd460783b6 0x2f0619f84348737 0x23ba633c49315a5) (w 0x11944b34c779e9a 0x32360e68888990f 0xba41584ccb9192 0x4044d581be99bb)) (q (w 0x3cc09381609357 0x33ee162842099d3 0x109a67ec17f07ad 0xbc46b04d0790ce) (w 0x20e608088389a17 0x304a559cb5f1565 0x21ec44988af02e2 0x3aac2754b5f8202)))) (q (q (q (w 0x220a275c8b710fe 0x7f44264d119722 0x246c44f4d1390b6 0x26ca68ecd2b1196) (w 0x84c66249b38202 0x349e1048f6e998b 0x34c623682130bf5 0x2c0269ac25f0015)) (q (w 0x22b269bc5370a7a 0x2a5a69cc90703fa 0x40441f4d4b8a86 0x1c260808708907f) (w 0x2af23b8c771100d 0x1cc41b948078202 0x2c0469b8d808e63 0x354c4714abd833a))) (q (q (w 0xd8c15a8efa9aa7 0x1cf43be84270386 0x2a6b0c1010f32 0x353e1bc8d4f025e) (w 0xde41bd82ff1455 0x6fa515c2110f0a 0x4040e141bf8202 0x154608085508387)) (q (w 0x6f20e0c1010381 0x4040e241bd8202 0x1676080859c838b 0x16622cdc1010b35) (w 0x4042aa45998202 0x155e08085568aab 0x135a2cfc1010b3d 0x4044fe44d78202)))))) (q (q (q (q (q (w 0x1d7e080875e93fb 0x248a3cbc1010f2d 0x40456349238202 0x2aee0808aba958f) (w 0x1e6a56cc10115b1 0x40449d479b8202 0x20be080882e9277 0x210237fc1010dfd)) (q (w 0x40457f48418202 0x2b960808ae495ff 0x2f42341c1010d05 0x4046514bd18202) (w 0x250e08089429947 0x251a606c1011819 0x40460949478202 0x2bd60808af49827))) (q (q (w 0x2bca6bfc1011ced 0x40474b4af38202 0x364e0808e8c9b0b 0x3bc26cac1011dc9) (w 0x4045364d998202 0x37260808f1894db 0x3bf26e9c1011e3d 0x4047a24dd58202)) (q (w 0x279e08089e69bbb 0x32424dac1011369 0x4044c74c918202 0x2b9e0808ae6931f) (w 0x3eb26f5c1011f19 0x4046474def8202 0x37c60808f42991f 0x260a6fac1011e25)))) (q (q (q (w 0x40451349838202 0x37ee0809006944f 0x1cba5b8c10116e1 0x404815472f8202) (w 0x316e0808c5a9bfb 0x3192706c1012095 0x4047ed4c658202 0x18c608086309c33)) (q (w 0x29c200ec1010039 0x4044ec4a718202 0x2586080896093b3 0x3902080c10114f5) (w 0x3e546584a7b8042 0x2c342628b769c4b 0x7f43af4b778cf6 0x1cf40df4e2780fe))) (q (q (w 0x325e3108c969c63 0x325a720c3b71851 0x7b431083bd193a 0x397e3e38554993b) (w 0x1a6a739c31903e1 0xac71947318e62 0x375c73bc4e31c67 0x3a3612589589cf3)) (q (w 0x1ffa3bbc1fd0eed 0xbb479747ff8926 0x26b64d685569d2f 0x37467f98dd1161d) (w 0x361a74dc0230435 0x266c53383d50dda 0x173c125896d0eb6 0x1cd44e7859a8ddb))))) (q (q (q (q (w 0x39ae1de8e6a9d57 0x28e61558a39055d 0x39fe0df89251cfd 0x6ea758c1f31e35) (w 0x95414641bb8042 0x3af603181a8851b 0x35921e1c34b0785 0x225a5f9c61517e6)) (q (w 0xdec15a8ecb9e6e 0x3b562128e990846 0x3b961d38da10dad 0xaac69d82590bb9) (w 0x2d8a662c2db198a 0x3bc610a846b0dce 0x5bc0ea89190381 0x3bce18b8e4883ab))) (q (q (w 0x32aa4fac12f13e9 0x19940364cab8262 0x102c037828c80db 0x77c52b800a851b) (w 0x10347828e0b1c92 0x295e10782e70872 0x70277dc55d0db5 0x3cb40e14efd82de)) (q (w 0x368476f4f1380fe 0x2409a4da1874e 0x35c3ce4f15800a 0x88414c4f198a5a) (w 0x5c11086fc9e3f 0xa7414d80cf008e 0x1cf43b181c30382 0x146456e46fd866a)))) (q (q (q (w 0x18641d7823e9e4b 0xa1456a423f841a 0x198c6bc4f2d9672 0x184611586109e7b) (w 0x1092768cf1f1da1 0x1bf63cc84270dfa 0x42409f80cd037d 0x1e643b18f8e819b)) (q (w 0x3d0e39e86fe9e3f 0x365c00e4f45838a 0x3d4e78888309ea3 0x20c45eb4f578df6) (w 0xfcc37f8f110f32 0x5540644bd78e0a 0x3e260388f6f8352 0x16d201ec4870079))) (q (q (w 0x92c57f4f8b8fba 0x1cdc38f8e909f1b 0x225616388949f1f 0x2a7cac1d702c1) (w 0x3e967b38f99813e 0x167a7d5c1cf10d5 0x37641544fad939e 0x3f6e15384e29f8f)) (q (w 0xddc1b9820f0b8d 0x1a7c4d78a929fbb 0x8442fd49af9c7a 0x38f6246859e9527) (w 0x7127f2c4ff100d 0x13fc2cf4feb935a 0x285650a893c9fe7 0x167a7fac5cf121d))))))) (q (q (q (q (q (q (w 0x250461347cf8f9e 0x37066e081f0984f 0x3a1642c8e8511f9 0x377a7fdc4a500c1) (w 0x2ae25acc26716b2 0x2ce45944ffd8782 0x22fa594cd19088e 0x1f542e150058612)) (q (w 0x7f418488168b87 0x9dc13883d8902f 0x219e4338a48a00f 0x205a50ac1751429) (w 0x360428f48178b9e 0x3606020870c9493 0x992804c615163d 0x744464500b8dd2))) (q (q (w 0x5fc3e78968a043 0x2f2e7888bcaa057 0x2272818c07f0381 0x3ace75988bb136a) (w 0x27f22cdc4ff0b35 0x13fc2ab503580ee 0x40ee0b58ae4a073 0x37f66fe8e7f116d)) (q (w 0x229c43989ef0b95 0x20fa2e5cd8f1192 0x40f63438e7f9032 0x230a81fc44d0bc5) (w 0x9647bc4fbd9f7a 0x2ad60e88ab49ef3 0x1bda820c7c70aad 0x363c6584f539ea6)))) (q (q (q (w 0x7142a784d6a087 0xb145e5454f8f66 0x25ae4b58f0ca08f 0x16ac2cf8fc91f25) (w 0x114422589cf0b5a 0x124c4058f0d13be 0x2440e2444b89fe 0x71426a855688a3)) (q (w 0x101c7814f938b3e 0x2dae5b586fea093 0x210266accd51c09 0x33646994a9b9536) (w 0xc40948990a097 0x413611a80c89323 0x271a64fc347193d 0xf0c36d49c7876e))) (q (q (w 0xedc21943c38da6 0x414e4018840a0a3 0x3d4e32887031ea5 0x3a6e1578e9b0555) (w 0x41562f289411081 0x411a82bc0ed064d 0xcc438b50478e16 0x41661098f668e2f)) (q (w 0x416e6288c7d09c1 0x326e76f8c9b1f21 0x17dc63ecc7d09c5 0x2a6e2498a9a8bef) (w 0x272a82ecf430381 0x27844ec505f876a 0x2786249859e93b3 0x229445088ab09fe))))) (q (q (q (q (w 0x39a435f893ca0c3 0x1f5c3be811f1a42 0x13fc3e888190f86 0xa7c6f989388d7f) (w 0x91c51747d1853a 0x7041ec80430022 0x266c65889bf15ca 0x13a471d47d79e1a)) (q (w 0x24f611a8fca9273 0x32c2690c437086a 0x38ee2278df39cbe 0x3c1398339145d) (w 0x109c066813f044e 0x3d5a007c1c30282 0x1a7c57a40cd87e6 0x138c23f8c46827f))) (q (q (w 0x36641ec414189c2 0x1cd44cd89cf137a 0x243445f83f912d2 0x25da113c6df0dc6) (w 0x173c6064339839a 0x7c41a3837288ff 0x3afa4bbc2071c22 0xdec1b982ff1e76)) (q (w 0x1bfc40c87990846 0x223a72fc3eb107e 0x1b8c3738e5f039a 0x10142058d8f119e) (w 0x23aa4bbc21112ee 0x15d43f788190756 0x37ec43c883f0ad6 0xdec1d2891313ae)))) (q (q (q (w 0x38440f88373074e 0x275c73f43ab9222 0xbfc1b38f3b1d7e 0x173c1d5825507d2) (w 0x1b8c3738911121a 0x25dc1088907040e 0x112461a88ea8757 0x201e4a18fe5100e)) (q (w 0x30d66c783ad13ad 0x23d448685af100d 0x39140c686e7186a 0x223c0b5890703e6) (w 0x244410783ab133e 0x25dc12a86e30422 0x233c627892292ef 0xabc15a82d905b6))) (q (q (w 0x2c02a8255111e 0x83c1d5899f12ee 0x243461a880692ef 0x16bc48886e706e6) (w 0x241c0c788f50dc6 0x385c4ca480782d6 0x269c46786e31226 0xdec1d283a3074e)) (q (w 0x23d42d78fdd111e 0x7c4403800b031a 0x8440f989771c22 0xeac4cf888f040e) (w 0x387472243ab841e 0x25de1d58376900f 0x34fc4cac28103e1 0x2f2a4d3c3470556)))))) (q (q (q (q (q (w 0x1d2442f88cf03a6 0xacc1558095056a 0x25dc1bc831506f6 0x25dc61a83ab04be) (w 0x2c944eb801c986b 0xad45e54b258756 0xdec6c782ab1a7f 0x2d3404c885f03a6)) (q (w 0x2c4bb83150756 0x2c944678c35063e 0x241c40c90288133 0x9842ee8b69107e) (w 0xc5417f8b4d0132 0x363c61a831f0016 0x2ab44898977164a 0x95404c4aad8756))) (q (q (w 0x25dc55683b103e2 0xebc0f84099862a 0x2641bc43af874a 0x3c21140998756) (w 0x10439689bf0f1e 0x27f46588f1115ca 0x3e4678d8f03a2 0x23ac154825f1a9d)) (q (w 0x7444fe857500ee 0xdac1bd8107001e 0x363c11a809906d2 0x21e448983a9119e) (w 0xbf20e8c3af03e2 0xea66d482b3012a 0x3a1d5c1ed04be 0xeac6a788eb0aea)))) (q (q (q (w 0x41c48981d10746 0x2641b4836b06f6 0x74673683af10f2 0xfa44cf80550321) (w 0x1ba45a689a714f6 0x7bc04c836906d6 0x2b920c8c1d104aa 0x7466c788cf039a)) (q (w 0xfa40b5899f111e 0x29ec08382b306da 0x74c573436b8132 0x27c04a88df10be) (w 0x41c722800b06d6 0x233c04c8a7b0322 0x223c7c281d086d7 0x74604c81071626))) (q (q (w 0x7421d5c5af15e5 0xdac1ef8371040e 0x64437489d7003a 0x343a1d7c3e103a3) (w 0x26412f8191054e 0x233c1cc800e8e5b 0x3e43c88eb0aea 0x14a43a481290262)) (q (w 0x41c1588371062a 0x2640c8825f1226 0x3a396c1d10e5a 0x2c0928807097a) (w 0x41c1d7872d041e 0x2640c8825f1226 0x15ac537400f83a2 0x173c41f8e3b0fde))))) (q (q (q (q (w 0x36b473041d1889e 0x9541b88e11062a 0x26453d80270042 0x1a821d7c00f0322) (w 0x1a742e78c0d09fe 0xdc41088dd9120e 0x64404c83af0a52 0x24343718911001e)) (q (w 0x363c04c8cff11d6 0xd3c0f843af8dce 0x81c6ec8807097b 0x264294800b06e2) (w 0x1a860c8800f1c26 0x1d2471183dd0551 0x841b883151c22 0x26470986a1004e))) (q (q (w 0xebe1d7800f0322 0x3c321eec34f1bb1 0x74c4fe46a19b1e 0x1d2442f8d8f119e) (w 0xacc1558077012a 0xebc04c810704be 0x1cb60c88371062a 0x237c42f8c4f15cd)) (q (w 0x27c04a83e91626 0xebc12f810700aa 0x1cb4103809906da 0xeba403c8cf1b1e) (w 0x7c2403c80713e2 0x644403828107ba 0xdac3968207001e 0xdae1d7825f1b1e)))) (q (q (q (w 0x17a446f84491991 0x1cdc4e787ef16aa 0x2b8446f43dd8e6a 0x173c1ee81bd0102) (w 0x1740e388f510be 0x223c172890d02d6 0xfa462289110dd2 0x1abc7168dc70dce)) (q (w 0x384c6ec81f10806 0x844103890706d6 0x97c39681f306da 0x41c0c8800f075e) (w 0x734491400f8132 0x2664d088c68103 0x18f20c8c5af1119 0x23942aa41bda0a6))) (q (q (w 0xe1c458436b826e 0x5c444643af9182 0x221c596887e87bb 0x1cb64d9829c8c7b) (w 0x201e47a817f117d 0x2b2a4bbc4c1173d 0x2c2437f49a18512 0x27c61848afe934f)) (q (w 0x10e2537c2c50531 0x2ab61d68c451666 0x338a57fc99d1289 0x26740e24b2585c6) (w 0x18a2596c94502de 0x1b540f68b33890a 0x14ac2854b4da046 0x1aaa285c5550aae)))))))) (q (q (q (q (q (q (q (w 0xfcc06686f70a66 0x279a355cf111062 0x3c840e04b558496 0x46c1be838307de) (w 0x27f45e588390e7a 0x30d620a8d8f0dfe 0x3c041eb83ed0e29 0x3b747b14d0f8372)) (q (w 0x26146878ae50f36 0x10546c786ff0e4a 0x37ee13a89769a1f 0x3876043808d1a1d) (w 0x109c61a83ef0706 0x363c788878f084a 0xf2c2114c35882a 0x363c10f822506be))) (q (q (w 0x19447434e23882a 0x3a1e08789609cbf 0x260a6bbc1d71aed 0x121c540498380fe) (w 0x69a540c15f02c6 0xe940f84f638306 0x40a604884d69fbb 0x322829c07f0ebd)) (q (w 0x26b461d506383ba 0x380406149ad823e 0x419e3708730a0cb 0x365c1b48239201d) (w 0x24047b688e6a0d3 0x2cdc7f688ef1112 0x38545ff86e90a8e 0x71c02a8f731c7e)))) (q (q (q (w 0x38bc5c080a3014e 0x7c460e8e131442 0xbfc59e869d20d2 0x8403b83150642) (w 0x2d8c5ff40a786d2 0x53409a86e70aba 0x384c5108e2f1702 0xc7c19081f1183a)) (q (w 0xda4010836d062a 0x3dac80740a7814e 0x29e19080a706d2 0x2d8e03b810713f9) (w 0x29c04a896f1b1e 0x110c2428fb297ff 0xc541908e610c52 0x2b1477382aa890b))) (q (q (w 0x173c81e4ac5862a 0x3db61f182b29dcf 0x23527d9cd8f1959 0x238446e88db14d6) (w 0x38bc21c48d591ae 0x23860e38c730f1a 0x23624f4c9e911f5 0x138c46a503d995a)) (q (w 0x17ec7d9883f1032 0xbfc6c786e70bba 0x4c46eb836d020e 0x238419086e90052) (w 0x23561b485c70252 0x240447381d111f9 0x23547b6889683a3 0x171c1b48dd706da))))) (q (q (q (q (w 0x1d2472882a891ab 0x15ac5198c789ca3 0x1fc0e18ae90e6a 0x21cc477885909fe) (w 0x38bc63cc90111ce 0x41c17f8897201e 0x238409883210dd2 0x375c46a8e510252)) (q (w 0xc541b4836d0b8e 0x3d4c1ee8ae491ab 0x3c4440643dd8e06 0x394622790389c5f) (w 0x9f6061827d04cd 0x4d27b6c25f1589 0x23ca7d9cbef17ea 0x223247bc8f71a2e))) (q (q (w 0x23dc0b888911a2e 0x222c0b888f09123 0x1a845728a331122 0x1a7466588919b1e) (w 0x1b9c08382ff0dae 0xc8418a8c9b16ca 0xdb446a83691eda 0x129442948f78dd2)) (q (w 0x16f4583806d13fa 0x23dc7d984451996 0x363c0028107063e 0x225c730862103e2) (w 0x23547b68c9b16ca 0xdb41b483210dd2 0x3fec429406d862a 0x2c1c4b789fd00ee)))) (q (q (q (w 0x41c36b8fb3088a 0x38fa47bcd8f000a 0x23dc512cf73144a 0xf94652806d00d2) (w 0x2d940f8825b112e 0xc847308c9b0c42 0xda47b68315063e 0x2892036c36d11aa)) (q (w 0x1492034c40b00d2 0x8e424245398a72 0x39845ff89dd0552 0xdb41b483150642) (w 0x23de46a825f00da 0x13fc4774a25912e 0x1b5c519869d0d12 0x1ba40d381490d42))) (q (q (w 0x61c47380631202 0x2384665896f025a 0xc8417f81c7086a 0x32b2470c36911aa) (w 0x289408388d91eea 0x1b5a512c06d11c2 0x28925b2cc710a72 0x61c75e4a2587be)) (q (w 0x2ffe0e38ccb12de 0x25ba64dcd231191 0x238205fc1c7017e 0x12bc2ee48e187be) (w 0x2bd253ec80514fa 0x1ba434e8ba51406 0x5347ba86d70dce 0x121453e81351726)))))) (q (q (q (q (q (w 0x2ab41ef84330472 0x1b400283211cc2 0xdb446a80a7144a 0x29e18f831506d2) (w 0x2d8a5c9c55d08e5 0x2d8e0538d8f11c2 0x2242063c12d018d 0x1a742a3816903ae)) (q (w 0x4d473786d71832 0x31e0028107018e 0x27f403f8fb110bd 0x203437480c71096) (w 0x8e4312823d1e22 0x41c18f82ff090a 0x17f46c788e111aa 0x225c18a83691cc2))) (q (q (w 0x23dc3738321014e 0x215a036cb6300da 0x155c03f886109fe 0x410c4fe87c71e72) (w 0x27bc57240c79b1e 0x12947d986d700d2 0x1124063806500c2 0x17ec0f883e307ca)) (q (w 0x1b430e8a7d0dd2 0xc7c37385dd16c6 0x2354002836d020e 0x39846c788e1144a) (w 0x225c18a83690642 0x3982034c0a711ee 0x3cea036c3b10c42 0xec403683771c9e)))) (q (q (q (w 0x1a418a832103e2 0x29e7a1896880db 0x33f2063ca6d11f9 0x22244778aa7133a) (w 0xc5645c887311ce 0x216448b8c7320a5 0x31e06388b88643 0x41c1b982ff1e1d)) (q (w 0xf9674288ee86d3 0x3f122a3c47b0c21 0x1cc45ea4611874e 0x18761d383190d5e) (w 0x225c0f48f2913f9 0x44420f832f044a 0x107c79b88a6883f 0x107e1c2837b056a))) (q (q (w 0x3cdc4578ad51159 0x107c16582b7112e 0xdec15a8399070a 0x9547358432883f) (w 0x19f2312c2af1c0a 0x345427147319a5e 0x38dc27148619ea2 0x4e46d74891829a)) (q (w 0xa944488f511832 0x235600e80270422 0xdcc70982071c21 0x1a3c79d48e186ee) (w 0xddc1b98de10f0a 0x3cfa47bc01d075a 0x89a512c1f1040e 0x23d47c2888f0b5e))))) (q (q (q (q (w 0x40d452f42278dc2 0x1b842ec861d144a 0x71c79b81070dbe 0x741d684330872) (w 0x37641a7902294fb 0x3cdc2198a7d1fce 0x218253ec01d075a 0x40cc62548619b5e)) (q (w 0x39244488f5111aa 0xd3c3588c4510c2 0x8446ec82a52046 0x741d6802706da) (w 0x3934005486185be 0x224615984e30052 0x39444880211f31 0x218600e88611b22))) (q (q (w 0x36446ec86af0e91 0xb7c16c88611ce6 0xeb447b88d914fa 0x17bc2714861803a) (w 0xeb446ac6d51123 0x3ce43af48f7803a 0x138c4e884491be6 0x71c08388970ad6)) (q (w 0x2a9e4488f5094fb 0xa041758c4514fa 0xad403e822d03e2 0xdb40f9801d075a) (w 0x7cc061832094fb 0x53401e8433050e 0x10e408381f1154e 0x83400e83ad14fa)))) (q (q (q (w 0xa1e47f8897004e 0x22e447f891707c9 0x39840ed86df0dc2 0x2c3c0f582330826) (w 0x10e421981c7050e 0x225c00e83ad14fa 0x3f4c47b428786da 0x5bc57243e5803a)) (q (w 0x76c47bc8b91112 0x224464f4a7d838e 0xf9453e801d188a 0x41c14381ed0432) (w 0x2d5447e4287804e 0x225c45c88ff122e 0x7cc1d690230dbe 0x23fc48b875e87cb))) (q (q (w 0xeb41068b81038e 0x2a9e03b81f3020e 0x404c6b6834f07c9 0xdb444b83ad154e) (w 0x2f8405d8c4487cb 0x41c0e388f696ab 0x22240e489fc91ef 0x1034005812510e6)) (q (w 0x25c03b8027020e 0x7414383e516aa 0x36744ca843896c7 0x2f540ed88f697ab) (w 0xa1c1f28b5516c6 0x39ca143c01d075a 0x311421c8fe70502 0xf966c883ad1b3a))))))) (q (q (q (q (q (q (w 0xfac7f38f310fd5 0x29f41f248f79172 0x3c4a53ec01d020e 0x22e442c88fd0496) (w 0x2d565f082b5038e 0x27f257fcaff15b1 0x1b7c5aa4b6380fe 0xeb45f08fd91b56)) (q (w 0xa1c53e801d020e 0x1b7c0634b55912e 0xeb45aa83eb1fce 0xa1c00e8d9105fe) (w 0x2e9441a40c7912e 0xfac6c882ff11ee 0x741d68fe70dbe 0x2e0411c86d50d3a))) (q (q (w 0x29f40638c450872 0x225c00e83ad050e 0xfe40ba8f0e818f 0xa1e44486e511de) (w 0x1d6c4cd83f907a9 0xa1c47e824b0532 0xd044ca42879112 0xeb462284391b3a)) (q (w 0x20d61168fe08533 0x1dc4e888e91b9d 0x4444df88e70382 0x225c4a28aff0f12) (w 0x22240b7837305fe 0x7ac20948e99172 0xddc41a843311d2 0x77443981db038e)))) (q (q (q (w 0xeb406383730532 0xad41434835803a 0x76c41a834117c2 0xbfc1bb81f30532) (w 0x741d680c706e6 0x1cb2143c8971172 0xa1c42c891700fe 0x31c1bb81f311fe)) (q (w 0x236444b801d075a 0x110425940c790c2 0x3642143cb2b1896 0xc6477f89c71ad6) (w 0x31e7ba80c68533 0x35a463c84a317dd 0x1bb4120880111fa 0x240447d807f1e26))) (q (q (w 0x71c0a688591172 0x311415a82f70ce6 0xbfc7a5831917c2 0x1b5459e8edf020e) (w 0x36441bb80e513f2 0x7c2396c0c7075a 0x31c1d6872d204e 0xe8c7a584348e5b)) (q (w 0x1cb639689d48747 0xe8e1d18db70871 0x74400cff103e1 0xbdc5b18858906b) (w 0x71c41a8f4b17c2 0xeb41bb81070746 0x1cb6063872d003a 0xc641a28edf1951))))) (q (q (q (q (w 0x20d61d6836d062e 0x53409a855d0349 0x138431f8c50834b 0x2ce40d280090146) (w 0x1f47aa8027203e 0xeb417b883506e6 0xd3c76f8b0e8147 0xeb40518be10682)) (q (w 0x2c3c7b281f08147 0x31148278438834b 0x28e1d688010146 0x28c00ec9d50039) (w 0x28e06388970e5a 0x1cb610c902512b5 0x273c1eb83f90c79 0x39d46bf87351336))) (q (q (w 0xbcc6bd801c8c7b 0x260a051c0c70146 0x28c46c480182de 0xda61b48ae48147) (w 0x77a41ac3ad0039 0x2cf40a68b930efe 0x103410783730c3e 0x3d2c7828c9f069e)) (q (w 0x20d479b84391396 0x272c6d3801d05ce 0x723bfc2e7106a 0x7ac51286df1cae) (w 0x2364173877f03da 0x1212051c0c70146 0x2f848098c1f1ed6 0x8cc68f40c7875a)))) (q (q (q (w 0xf7c20181f106e2 0x1b8c00e83ad080a 0x2ec4e881348467 0x4d617d8d5503ba) (w 0xfa42f785bf0015 0x9e468f8aa71c8a 0x85409a81ef05d6 0x2ab41d6837106e6)) (q (w 0x4d65f08f6b018e 0x40042fe8e2f0ce1 0x2f8415a813500d2 0x1b9c5d286e30466) (w 0x3dd444b88ff11b2 0xfa209ac0a3003a 0x100c6e382a12076 0x41c1b8820703e2))) (q (q (w 0x4d470988e100da 0x3dd41d68aad038e 0xdda09ac0a3003a 0xeb46c882fb80d2) (w 0x1dfe37180a2890b 0x325430b814d205d 0x1f42ee901f1dbe 0x100c6e386e71396)) (q (w 0xdcc3bf8e5703e2 0xeb45568e0700da 0x28e00e81350146 0x23144688a6b118d) (w 0x234209ac8cd1196 0x363c46688cb1dce 0x20d63108d7c8eff 0xdc2430c2e31cb1)))))) (q (q (q (q (q (w 0x82c1d882fb85f6 0x23a61628fd691c3 0x85447bc20b0e59 0xbc41dd843092b7) (w 0x22040e588509307 0x7744c14995989e 0x29f61d28ab69307 0x300a349c0070d25)) (q (w 0x1c2c74c4aa78e0a 0x8fe17a823e956f 0x321a3e9c5af0fa5 0x2ab41f24b2b8882) (w 0x2d562218d3687cb 0x15924d7c701135d 0x7340ea4b6381da 0x2dc63818b7083ab))) (q (q (w 0x3b5201cc4430071 0x75c7c4470b8e16 0xdae2a5836a9703 0x2b725c9c31920cd) (w 0x75c42346998d32 0x300e72b8dd0908f 0x109252bca571395 0x289a212c4151b1e)) (q (w 0x363c53847078e0e 0x29c60728b62944f 0x33209fc701027d 0x1abc5c940cd8e0a) (w 0x2d8e17388968e03 0x347234cc4670d31 0x363c2e24b939b1e 0x300e1d68c028b8b)))) (q (q (q (w 0x30660c080411875 0x12ca60fc4490aad 0xad477b4c4b898a 0x33640ec8d20989f) (w 0x204c5b489d098f3 0x329603b89d0990f 0xb5a2acc3f70ab1 0x21c216bc7410ece)) (q (w 0x297c21b47418222 0x1c8c0e2476785b2 0x33f610388969953 0x334268ec41317c1) (w 0x191e53d85fb0c8e 0x746c68e0317c1 0x216448b8a5894f7 0x35bc3478b0e922f))) (q (q (w 0xeb46b681ef03d6 0x39cc79d4a59803a 0x2c3e00e83ad161e 0x10e437186070825) (w 0x7b41168d6f17c2 0xeb40518a59161e 0x2222303c8ff003a 0x266c48b81db128a)) (q (w 0x2aa46c98f0d1352 0x71c1f28c72922f 0x41c2948129195a 0x28c3038d9106ee) (w 0x3dd444b801d075a 0x21640ed83e48c0f 0x244596888909da 0xddc17f88b9020e))))) (q (q (q (q (w 0xeb40518d91090a 0x13b644b88ff003a 0xc5c45c891703e1 0x23fc05182ff063e) (w 0xeb40f98f75112e 0x10345ea4317803a 0x71c0e48c451112 0xc8481e801d075a)) (q (w 0xdcc083812510e6 0x83410a800b062e 0x23fc30384ed03e6 0xeb405184d1112e) (w 0x191a18bcf75003a 0x12142948dd70052 0xeb41088e4b0f0a 0x2d34772431f803a))) (q (q (w 0x1b7c6b3874913f2 0x3942428317063e 0x741d68d9106ee 0x3b9459986d48643) (w 0xeb4811845b068a 0x12146c88317063e 0x320c5f0445b803a 0xeb46eb83210e92)) (q (w 0xc7c22d8299090a 0x394005801d062e 0x741d68d9106ee 0x89c1ee88ee8643) (w 0x1a3c3708373020e 0x71c5128d6f059a 0x10e453d83eb069e 0x3dd403b82a517c2)))) (q (q (q (w 0xc846b6869d040e 0x7418b831f075a 0xb6452f8be0844f 0x81c00e829903e2) (w 0x89c18b831f0642 0x39240e888fa844f 0x3cec1b981070016 0xeb40518f75044e)) (q (w 0xc84107801d063e 0xb946ae41d1862e 0x408c1a78433044f 0x35b40e886e70dbe) (w 0x28c18b831f0642 0x1faa0e8c01d075a 0x23fc45c88ef0e4e 0x357405142999406))) (q (q (w 0x7411980c6862f 0x81c1728a7a818f 0x741d682fb018e 0xf406140c7862e) (w 0x7c403290651b2e 0x146b68207069e 0x7745f081d1012a 0x741d682e50872)) (q (w 0x95c209403d862e 0x76c01e8f4b0552 0xb9404a8be10872 0xc5c0e8801d075a) (w 0x2bfc444403d818e 0xf9417f810703b6 0x741d68d9106ee 0x3f8c68e40659172))))))))) (q (q (q (q (q (q (q (q (w 0x86457781ed03d6 0xc5c063803d00ca 0xf60e88005003a 0xa94116834f136d) (w 0x31e0028d6d15de 0x10e406383e51ab9 0x28c01e81c7188a 0xf60e8801d075a)) (q (w 0x12141f281c700c9 0x89c79b4065803a 0x741d680a309da 0x1c8c77e40c7807a) (w 0x32a20e8c1c70122 0x3734083809102de 0x3fdc44481d1188a 0x22e418b83ad041a))) (q (q (w 0x7cc01e8211112e 0x268c00e80a3018e 0x22e40f980a303a2 0x83418b8ff71112) (w 0x84444b801d075a 0x23ba0e8c03d018e 0x1b7c37289010d06 0x1cd44cd89cf137a)) (q (w 0x10e40e380911dfa 0x22e405181d1056a 0x83418b8ff71112 0x84444b801d075a) (w 0x7467ba803d018e 0x5cc2d886810edd 0x3cc475b8a770dee 0x266c53389bd141e)))) (q (q (q (w 0x24414f417387f2 0x23f412581730eb6 0x3fdc44481d1174a 0x1aec1aa88b9062e) (w 0x8340f9801d075a 0x84444b88ff0146 0x5ce7ba803d018e 0x3e1c0e8c6e911dd)) (q (w 0x2ab40e380a30122 0x84444b86e711fa 0x5cc00e803d018e 0x22247fb8d1a82e7) (w 0x31c10688ff02e6 0xeb405184d1007a 0x291c753403d803a 0x38d4051828f1856))) (q (q (w 0x2ab40e382fb03e6 0x381c0368373020e 0x1b600e83ad007a 0xbec01e8e1b1395) (w 0x225a063c01d075a 0x300a036c0c700da 0x2f8401e86df15aa 0x35ec0d240c7803a)) (q (w 0xdcc0138c2b193e 0x741d68be1007a 0x22e4048878282e7 0x28c0b982ff11fa) (w 0x745f083eb051e 0xa3c063806d03e6 0x28c3728c7682e7 0x69603688b9038e))))) (q (q (q (q (w 0x407c3088aab177d 0x13441b9807d1eaa 0x7c400e83ad0146 0x1f601e82ed05e6) (w 0x17f447d89e90bc9 0xd146f389011dbe 0x69403e836d1ce6 0x1d743b087ef137e)) (q (w 0xeb442c8083053a 0xad40f980a3051e 0x7c48278c4505ee 0x5cc01e82ed05e6) (w 0xbcc739407d803a 0x4020b9c03d05da 0x71c7988789137e 0x5cc5f0843907d6))) (q (q (w 0xddc0838d9105fe 0x7403688b9075a 0x26ca0b9c0a300fa 0xad447d896d0dda) (w 0x36ac48084331b42 0xbfc1d681731fce 0x20c03688b91b22 0x7401e806510b2)) (q (w 0x6920b9c0a300fa 0x1b7c64e83a30e72 0xeb401e817311fa 0x40aa0d2c01d00fa) (w 0x19340fb848d0a0a 0xa6c12082430492 0x71c0d289a9053a 0xcb447d85db0ce6)))) (q (q (q (w 0x23bc76f86d50746 0x32746d58901056a 0x1b7c06386e513f2 0x2164041817311fa) (w 0xddc07288b900ca 0x28c147807d1b22 0x1b401e801d075a 0x295c131800a80cb)) (q (w 0x179c22788e71de6 0x23ec0518c9f0bfa 0x83c0f982e71e6e 0xf44e586df1fce) (w 0x19444b801d075a 0x20b40f8407d80da 0xf417386df193a 0x28e00e8065112e))) (q (q (w 0xdcc3f981071891 0x23bc0518f0500fa 0xb9c21c81c70dca 0xeb401e8065112e) (w 0x1f603688b9003a 0x17943f9873d1c19 0x534480887313d2 0x17f459e81070e02)) (q (w 0xd3c1b981f31112 0x3c147a5840d193e 0x23ec45c84391396 0xb9c79b807d0bb2) (w 0x1b40328897007a 0x35ec6d3801d075a 0x19444b82e71396 0x7600e83ad007a)))))) (q (q (q (q (q (w 0x23ec48089e920a9 0x1965268872807b 0x1b6438810f1149 0x240c1c6810f0f35) (w 0x6ba03ec8a710e6 0x13c0d840a380de 0x6aa063c1970326 0x7642d940e5908a)) (q (w 0x334c11c8ce2829b 0x235c0bf88b282e7 0x6960bf89e08327 0x2c5a103c2591d35) (w 0x1540cb4227845a 0x1c00480a4845b 0x21cc0878ae48467 0x2e9454d42a9914e))) (q (q (w 0x3dd447788d911fa 0x71c0d68cca862f 0x240c4908ca6863f 0x2272190c9d711fe) (w 0xe1c489436d875e 0x32421d1c8ad119e 0xe1c55343ad82fe 0x26e21eec8f9075f)) (q (w 0x24c467443e5824e 0x121604888de88b7 0x21fa276c12701dd 0x6aa2d8c3f307fe) (w 0x113c2a840c7818e 0x191e7d282b28c0f 0x6b2347c0a11435 0x336448a46ed80e2)))) (q (q (q (w 0x1fd2391cc730e03 0x98c32347278e8e 0x392c10881250a52 0xbfc4dd45298f0a) (w 0x19fc2e685db0d16 0x1d2608f88a88e73 0x135a3b7c53d1925 0x14f46a547eb80ee)) (q (w 0x20b62c285648fe7 0x21160e3839b12dd 0x2f7a1d4c2630751 0xf5c1ea804704da) (w 0x11744a78a5a90ff 0x21164228c72922f 0x3d5a4a7c4c10fb1 0x3d8a4d1c67b0c9e))) (q (q (w 0x1dbc5fd49b381e6 0xecc60249b78c2a 0x273c6cc49e1825a 0x3c4478683ad1062) (w 0xd240b043ad82fe 0x39d480c49f982ce 0x293675581be941f 0x25ee6c7897b13b1)) (q (w 0x21322a7c9bf0a9d 0x47c4df88a11676 0x32424eccae51962 0x2cd43f84a578496) (w 0x1c7c39a899b1cd2 0x23427c4a598e6e 0x1642674a7b810e 0x231c0e988569557))))) (q (q (q (q (w 0x2bfe7d088a4955b 0x363c2118ab70745 0x33bc61d887c961f 0x410c2a78fac962f) (w 0x2cd604884930d42 0x23d44868a6b120d 0x3b12488c8eb1222 0x1b840ce4b3b8766)) (q (w 0x2d360038d4c967b 0x356a5dfc67f17f9 0x3cac38a4bd5876e 0x2f7e1be83831972) (w 0x179208cc1191d39 0x15925f0c22b0442 0x36da5fdc50f0afe 0xd1c6d24c039cb6))) (q (q (w 0x22f42e788ba980b 0x31266ac88aa988b 0x135a309c7fb0c25 0x1d5c1294c838f66) (w 0x324e2ff8fcc8eaf 0x1222653ce1106f1 0xecc7614489847a 0x119c2578cc89953)) (q (w 0x255c0054b7f96fe 0x220407f8f9499a7 0x15ac088817110d6 0x1f5409b85570b3e) (w 0x231c27f8cb10f8e 0x363c5818d29091a 0x255422388d10136 0xa400e809b118a)))) (q (q (q (w 0x4de2248461003e 0xde417f86e90269 0x4dc7868a3317ca 0x334c235802b0052) (w 0xae00e800b1b1e 0x231a09bc01d0f19 0x334444b85c50dc2 0xde400e86e30c5e)) (q (w 0x26c2718029101e 0x83c47b45c5803a 0x2c04d8a090b8a 0x17f461f402b8056) (w 0x13fc0bf859e8b8b 0x30fe5938896901f 0x41c0948fab13f9 0x3c82669c01d1b1e))) (q (q (w 0xbfc5368f8d07ea 0xafc66982b906f2 0x26a4006807f12da 0x23346c788b11082) (w 0x2144147895b003a 0x256e0058c3f003a 0x32c43ea8c6d0b3d 0x13fc458817f1b1e)) (q (w 0x231c36f801d11a2 0x2c4ad8df9003a 0x231401586e712b7 0x1ba44ad4c3f803a) (w 0x31b600e88c50056 0xc06a81170389 0x3034199807f1f92 0x31b409a88c709fe))))))) (q (q (q (q (q (q (w 0x28cc63588cb0b9e 0x410c78689bf0faa 0x225c37188d10bba 0x2c0068d8f06aa) (w 0xac4ad83c910a2 0x7461f88cd118a 0x3543778fe498db 0x126440180030c72)) (q (w 0x31ac4658ddd1082 0xd5446885dd0d02 0xf2400688c51b1e 0xccc00e88c7119a) (w 0x83c7b382410dc6 0x31ac73f81348667 0x363c19986e30bba 0x11fc4654135803a))) (q (q (w 0x363c46885dd18d6 0x13fc09a801d119a 0x231446386e311a2 0x30fc63686e9003a) (w 0x2314005802b12b6 0x1fc37e402b803a 0x2b4a199c2c3026b 0x11fe47f88fd13d2)) (q (w 0x138213ed01b04f9 0xffc445481f903e 0x23463718ef087ff 0x2d0a4adc01d12dd) (w 0x30fe314844108c2 0x136c636c6e70965 0x334e002844108c2 0x2c0c33d86650965)))) (q (q (q (w 0x7c469f8665800a 0x334c31583a70dce 0x1c015801d1b1e 0x8ec1bd86e9000a) (w 0x30fa68dc8d112b6 0x8ec3748d1b0dce 0x1b9c1434c3f91a2 0xa1e00288e105f6)) (q (w 0xa1e1438cd30c4d 0x189e17d8dd7147d 0x36c4315823916ed 0x1446882870c4e) (w 0x2afa51fc6e9187e 0xa1c3138a3f004a 0x963748c3f11a2 0xa1e42b8f5910c5))) (q (q (w 0x2f2a012c6e70049 0x746c7884b12b6 0xdec00280070056 0xac412a8b188c4f) (w 0x225c050820f1ece 0x39da313c01d0c4e 0x217251fc6270142 0x74c58cc85b14d6)) (q (w 0x4d458c4aad955a 0x4d41998856826b 0x225c4738d8f155a 0x14003802b14e6) (w 0x28fc7868a330dfe 0x1ba4468801d1b1e 0xdc209ac6e31202 0x4d417f8373004e))))) (q (q (q (q (w 0x217a013c6e70c4e 0x84514413580fe 0x189e2628c6c8043 0x1ba40028b030cea) (w 0x3842012c027004a 0x9e1bb83790476 0xe644818b5b11fd 0x1c015890310e6)) (q (w 0x23ec6cf8137000a 0x189c5424a29912e 0x1ba40028b0318fe 0x189e51480250136) (w 0x6cc37e81d71789 0x3fcc2ab81b913de 0x1f1c3ea890109fe 0x12346c790430dfe))) (q (q (w 0xbc00e84e30892 0x1ba4012809b1606 0x23bc00280070056 0x1b8c44b88e70dd2) (w 0x9404d8a090c4e 0x3df46f28ca68c4f 0x28a604d8f7b041e 0x92313c627004a)) (q (w 0xecc4abce3312ae 0x198c3324a3f8c4e 0x38c2332c2ef0cf6 0x1da418780d50216) (w 0xd5448883311972 0x3c3451986ff16d6 0x363c5e582c511d6 0xb1443c86e7003a)))) (q (q (q (w 0x7c433286e31796 0x363c4ab837b074e 0x14003802b003a 0x225c47086e90792) (w 0x943138a3f026e 0x189e3718e088217 0x9451488d10215 0x946a381f0804b)) (q (w 0x42e050820f000a 0x137218ac5b10629 0x3e7c18a85451942 0x79417f8a550822) (w 0x8d47be83711c66 0x1c015801d0216 0x140128cd11a8e 0x4dc050820f0562))) (q (q (w 0xe9c49683708217 0x2cca332c20f0216 0x13743248ee518d6 0x38cc0f680a11ece) (w 0x2a2a324c20f074e 0x743248cdd1eee 0xdc41a183451e96 0x33447198a551f3e)) (q (w 0x42c1d380a1041e 0x199418a8025000a 0xbfc00381370056 0xe9c7198a5506e2) (w 0x83c0128cd10216 0x83c65480a1000a 0xc5619986fe8217 0x3e0c4b78f33109e)))))) (q (q (q (q (q (w 0x19266c7867b056a 0x82c10a810b0e59 0x372447f46659952 0x3b7455a48d19172) (w 0x21e445f8cbd1972 0x2f2c4df8799058a 0x746c790430dfe 0x39e41bd8897001a)) (q (w 0x239c00280070056 0x36012810b0cca 0x22e2470c61518dd 0xac1bd8911954e) (w 0x1bfc3cc8005000e 0x24b6012801d1b1e 0x1400389110055 0x1dc73b4911804a))) (q (q (w 0x199401288690386 0x2c42488c91106f6 0x11ae635846b0dc2 0x33fc5e3869916d9) (w 0x244210ac215000a 0x1bfc4df8799180e 0x42c44b82c52086 0x1c01586650f1a)) (q (w 0x23842358215000a 0x238447f801d1b1e 0x2a9c48c8924842b 0x1a660038b9488d7) (w 0x1884396802106ed 0x85458184ab18a2 0x199409b892d0216 0x1b7c62586488957)))) (q (q (q (w 0xe9c1d8872d17ca 0x1c0158215003a 0x42c44b8025000a 0xae0108b030956) (w 0x8401588f706ed 0x23c2015c10b042a 0x18f427544ab9bd6 0xdd40d482ff1406)) (q (w 0x18743688f9f0206 0x31c42ec86750dc6 0x13142638137112e 0x79424684a11842) (w 0x2a3c03b80a10046 0x2fbc2c2858109ee 0x1ff450d8cf91606 0x32ac0988469150e))) (q (q (w 0x85400e80070056 0x28450d810a8057 0x746c786fe8207 0x363c67c88590666) (w 0x340818897003a 0x3600e88c90056 0x4dc33285851955 0x2edc67b400d801a)) (q (w 0xbc04d846912ce 0xe947d4402b838e 0x3fc230858a8207 0x82c4c88c17005a) (w 0x332c0818f9703e2 0x256c04d802f0056 0x4a4006801d038e 0xb60028b268057))))) (q (q (q (q (w 0x36a2015c02b026d 0x9a433e800519c2 0xb9c6bd8e9b04f6 0x74665410b9396) (w 0x19c7268060826f 0x18604b8ae1094a 0x3b3a033c1ed1505 0x378a105cb690426)) (q (w 0x1bd210ac5f50476 0x1e94353893b0a62 0x20c43c784211692 0x2034338860b1e22) (w 0x1b043a843339e22 0x1a621bac391072e 0x3ca476444618252 0x13ae125896d12b2))) (q (q (w 0x1d0c794891b0ba5 0xaec160871503d2 0x13ae1258eb709d6 0xb3c19780d10fad) (w 0x3ccc5b58f0f15ca 0x2012167c70507e6 0x286a2c5c46718fa 0x182e40288131882)) (q (w 0x42a18ec51b0639 0x154699463d8c2a 0x331c01180a50466 0x7bc12a84050556) (w 0x417c0f84023803a 0xf844e546499c0a 0x192472d823b1472 0x8c33e801d0c93)))) (q (q (q (w 0x199666a84368047 0x1cdc38f8e91114d 0x1dc80888e7162e 0xdec0a5815d03e6) (w 0x384c1558cc71472 0x71c33e801d04aa 0x8c324866503b2 0x2012011c67d003a)) (q (w 0x239c3b988d903e6 0x43c4d7869f15ce 0x229c43989031202 0x52e2ee89d510b2) (w 0x192640284671fb5 0x284457e86e30295 0x101c4e5837b0476 0x19f42fe801d03be))) (q (q (w 0x39aa011c1c70046 0x381474d89cb04aa 0x740118d7b0c2a 0x8ec0f840238cfa) (w 0x52e21c8aa1170e 0x1b8c39b8b8f1201 0x21cc48189ef1826 0x39ac4ea8889114e)) (q (w 0x77482485fd003a 0x19f40a5837b0046 0x185451c46c18b22 0x7436082551422) (w 0x19f40a5802303ba 0x18844ea89a28d83 0x1b044e583eb1c0a 0x52c01190491406)))))))) (q (q (q (q (q (q (w 0x1aaa011c5910cfa 0x30dc34086ab903a 0x194467a863917a2 0x1bfc3928d931006) (w 0x1aaa360c3f31ea6 0x6cc1b046ab986e 0xdf41808aa71e1e 0xfcc37f877d0f32)) (q (w 0x25140bf85b48da3 0x1aac3ee83090fe2 0xfcc37f8725186e 0x1c1636880cd097e) (w 0x1b04340881b0ce1 0x204467a863917a2 0x1bfc3928d931006 0x12fc1f98f530a66))) (q (q (w 0x2d72360c651019a 0xe0c25f86c108f6 0x364c40887bb0ce2 0x3d4c29986ff0f32) (w 0x12fe32880cd07e6 0x14cc33589d70e0a 0x194406683f31ea6 0x275c36888c1121e)) (q (w 0x3b72360c8c10cd6 0x1b460e181bf00f6 0x10e2382ccbd1e41 0x121c01d8743846e) (w 0xfa2243c15f02c6 0x3fa23a8c40718f2 0xfac5b747dd880e 0x2b94069859e8ffb)))) (q (q (q (w 0x206e65887d502f2 0x282240ec1d71edd 0xb9c01148e18142 0x18547238c8a8047) (w 0x244608381c291ef 0x24b64a2899d1df9 0x2516158873109c5 0x22d24abc3b906a5)) (q (w 0xecc1b948b583d6 0x140408b8f9292b7 0x259e19f89ba8a03 0x11cc270805f1b61) (w 0x26760ec839a9323 0x1e6a4d1c211181d 0x363c5728b6b079a 0x1ef428549af882a))) (q (q (w 0x275e00e88c88a17 0x392c79b83191dd1 0x286e0bf81c49413 0x2402514cc19037d) (w 0x1b844804a3f8dbe 0x29ce34f8f5294ab 0x2a0e32a82470c71 0x1a7c543c6e31201)) (q (w 0x2a3e17f8e4a9517 0x2ab616981d31e65 0x3c3a55ac5cf18cd 0x279a381c70307f2) (w 0xf5220dcc910836 0x2b9e18489eb0522 0x374a588c30917a1 0xc1c2754b278496))))) (q (q (q (q (w 0x1d8c40183090602 0x13ae37f8841164e 0x23e2599c3b706a5 0x155c27f88710aea) (w 0xc0c51845558aaa 0x7d40fd8b5b8616 0x7c25aec36306c2 0x363c5c3868d17aa)) (q (w 0x1e1c7ba89d50d1b 0x2d765ae8a8696df 0xd943fb832f0e7d 0x27a45dd8be11e36) (w 0x24042ee8c5d11f6 0xa3c00e8b5d0dc6 0x1c7c33588fd048a 0x363c7ba86bb0fde))) (q (q (w 0x70c39b8b5d93aa 0x1e1c5b781c700fe 0x317437185dc96ef 0x2e1e6c789d5003a) (w 0x100c21982f710b1 0x7c25c7cf751b1e 0x2e3e5108b8f1ed2 0x115a5aecb5d0f0d)) (q (w 0x2ea430488571632 0x173c2fe8f1b0bd2 0x1eac62e88fb1f9a 0x1c6c48085dd0fea) (w 0xbfc4a08a330e1a 0x1dd406586e30dd2 0xd8c69983e90ef2 0x741bd842b076e)))) (q (q (q (w 0x23f41268241051e 0x275435d8d8f0cd6 0x5ac5c78b6f1eea 0x70c0df808b052e) (w 0x27545ae87370202 0x1e1c5bb81c71b1e 0x229a080cb6f1eea 0x2c666c78609803a)) (q (w 0x11243718b891201 0x159c34e88fb09ee 0x27045c385fd0aca 0x21cc1df898d0b0a) (w 0x41c5aecd8f13aa 0x47c5b7c8e7021e 0x3dd458c810116ef 0x4063c3828f11fa))) (q (q (w 0x3f323c3ce051b1d 0x247e5528959123e 0x15a2552c11f1631 0x112455288e70d2e) (w 0x24044e385fd0bce 0x1fbc1b28107123e 0x25640fe875d0e3e 0xd1476f88fb1632)) (q (w 0xbfc4ea81f1076e 0x363c17682f3056a 0x1a5e7ba810111fa 0x318a0e5c1cb1001) (w 0x1c8431d875d8892 0x2b542fe864f11f6 0x1de45d4867b1006 0x1fc1b088d910b2)))))) (q (q (q (q (q (w 0x323c08780770122 0x2c644ea8f751b1e 0x23f44ea83bf10e6 0x10dc219837b038e) (w 0x40417f8d8f0d2e 0x1a4634885648d2f 0x216417b8f5f1b4d 0x1c866c789d500fe)) (q (w 0x23ea400c6970682 0x1e0c20981fd1eca 0x2c644ea83eb0792 0x23ec5bb87768827) (w 0xa3c6c787871cb6 0x23f434b82ff0202 0x396c0f847779632 0x104c0fe840f11f6))) (q (q (w 0x2c643bb88b90f06 0xfac17f8d8f1002 0x3dd447e86970682 0x31744e385dc8827) (w 0x19f234bc01d0c2a 0x50c1f447779806 0x22e408789ab02d6 0xedc1df8a6910e6)) (q (w 0x10dc21981c706f6 0x1aec47e866b0826 0x32744808b1903fa 0x22220a1cd8f13aa) (w 0x1fc0b7885903b6 0x21cc087872f1356 0x10cc0e3837b077e 0x2c644ea8d8f086e)))) (q (q (q (w 0x2c640fe81011172 0x2dba0a1c1430dc6 0x363c391875f1876 0x1fc58c88fd051e) (w 0x43c3af46e390b2 0x24023afc87318e6 0x2ccc34e86af102e 0x72c444875f01fa)) (q (w 0x1fc4df86e31172 0x256442c81f10ec2 0xad417982f705da 0x4046c781fd0286) (w 0x2c644ea88fd0826 0x185434b87768287 0x1f7c03244139b1e 0x363c390872f038e))) (q (q (w 0x104c47d814303fa 0x43c147810113aa 0x361234bcb1910e6 0x22e4444816f1586) (w 0x2c646c78403081a 0x50c439869707d6 0x4044ea841311f6 0x72c4444697851e)) (q (w 0x7c442c88b9081a 0xa0417982f70d1a 0x27546c782b5085a 0x1fc5da88588397) (w 0x239c0b7811f1baa 0x103445c89c11112 0xefc1f58403069e 0x23ec0a18d8f0d2e))))) (q (q (q (q (w 0xa3c4ea8b190826 0x2d7445c468d8202 0x222408388e702de 0x21643978c3b2062) (w 0x10e45da81c703b2 0x1c8414f8761137e 0x4f41df81cb0d1a 0x23ec0fe81430d2e)) (q (w 0x23f44ea8b190826 0x406080828f1b1e 0x2afa0a1ca59037d 0x3aa20e5c62b0902) (w 0x1d742f4441386f6 0x4060808f748903 0xa72346c33f0865 0x1f143b189411f6e))) (q (q (w 0x414a34bc1fd0f92 0x111a0e7c10f039e 0x1b8e77f8e4117fa 0x1c863718f2303e1) (w 0x23ec7c88a890bf1 0x1cbe58c81f303fa 0xd3c21a81c720a5 0x1c823afcd8f076e)) (q (w 0x363c0808bef192e 0x222450a88ee8e43 0x22e41f5840f0dca 0xbb451089010866) (w 0x1b8c22381f10d5a 0x40430f86cd0c42 0x1c84473869d1632 0xbb45c646e39b1e)))) (q (q (q (w 0x39ac6c747779b1e 0x71c82988588f07 0x2a9421a82b505ee 0x7f439088e70866) (w 0x1ddc3c18f9111f6 0x363c58c81010dc6 0xd3c72981f08f8b 0x40437187770f8a)) (q (w 0x1cbc3af46e39b1e 0xbcc089885903e2 0x19f443982b505ee 0x14fc3658bf50eee) (w 0x1c8447386e30d9e 0x44e6c78b190202 0x22e442983091659 0x33643738b291112))) (q (q (w 0x11142208b190b1a 0x240408081130cc2 0x23ea367cd8f0d5e 0x2c647c886e39c4e) (w 0x10d40e382f710b2 0x239c5528433056a 0x2a943678d8f0f06 0xd3c21982f711ce)) (w 0x367cd8f0f06 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(6,136903090692231),(7,1080966727188471920),(14,1581239),(16,13892771975),(17,8892384591956231446619),(18,963884132261617799),(19,8597025012095827361942),(21,113811735502881),(22,8634008573885799587975),(28,72845750544066088493457553),(30,8929278100440655659046),(40,66497856824778177679360139),(48,113813211979915),(50,10470228001),(51,1080969475833340048),(52,1121499123834839191),(54,981884784526180375),(58,995390085313699978),(62,1116992773347606578),(64,4362469405),(73,23575750664013640577925126),(76,981890282352754721),(81,66497856833785376934101137),(83,576510784042172430),(84,117659959230615),(88,71335294362919492103053487),(95,7084342435913606955041),(99,544759510679549847462585991314),(102,59379802447931),(110,8117414157133615882380),(114,544751652587908354480348020884),(128,15704530991),(129,55315034689386229911437448),(130,121508719665298),(133,5050916749138848307882075075559599),(137,9187582063120904888367),(140,11437373171306787553299),(145,118477903405421912725274630),(154,1080943082922696719),(155,12282200097),(156,9187568539678377894089),(159,66528171884636),(160,121510599188622),(161,477898052143236709364678213654),(165,8892380088356604084384),(166,869290946961055897),(169,55919313131750608111542412),(185,1040455770481967273),(192,27202970889757340920266758),(200,1053928081825964123),(201,981897980947316763),(202,3383607),(206,1094496220117393614),(210,12765628834200420999227),(221,1089990971020664967),(222,576519582752784426),(223,157232310468630),(224,157232310468622),(225,157232310435854),(226,157231907782670),(229,614091105900306089425457766568),(231,2029358046731238055953),(232,1531994),(234,38688024570136484072529934),(240,91281500304216125042147366),(243,8929061902373466005673),(244,222104838832168),(251,31131758528153741401669642),(259,71032878224385271357874344),(261,9150666051479267565703),(266,9150666051479267647654),(267,8523413684433464967302),(273,891425031574052344718489616454),(275,100617193595030),(278,981886983751221391),(280,126455515504777),(281,113259563843727),(287,8892371075658583056529),(295,17531121683048928624328710),(318,70728580684588718048231560),(323,916150590515426508145647042576),(326,71333523232276441975726225),(332,8966198603592661958735),(340,819738703655338010),(342,792729752825872427),(358,869295894897729693),(359,3947895998187363844113),(362,33851841631294956146851856),(363,33852284366665173325643792),(380,7084382987553988771984),(381,1121499123901980838),(393,34456525915544701768908806),(394,576496489585704977),(395,1080992568060788778),(398,9003105606938956046483),(399,8117432186925086769185),(400,113648177709826069652488308),(402,7121280982050149761170),(409,2596448044913060119434278767820840),(412,11806492703664504242205),(414,127243722429311588778786836),(422,11585361481452877209647),(436,55617339787097661344317466),(437,103371201177185291808202822),(438,9150449853955188408377),(439,7121289988149154676881),(442,63145794026134200302842725932959539257),(457,74962330121229603585056975),(461,869290946692645017),(462,19344916285881439817629720),(463,36269877760486248263516184),(464,36270136028414079079350296),(465,9150666030035837517881),(468,594282250333222840224126910603),(469,544998782937825309),(470,4722848418613416132667),(471,11806461178467112640544),(481,75264192533143952200892568),(494,792356586586645258786186911776),(498,64986551913254707258335368),(511,1035913683047817277),(521,106115489013793),(525,316932297278553581070772871194),(527,4685452039657519251372295651008530),(530,1441187618913386528),(532,8633913992243559088167),(543,220457719136328),(549,4722884455656772526159),(552,1288072927291588630),(557,64987289796530653948436616),(560,8929061901823173140615),(565,3357600187830268854294),(575,13356523701934580719690),(576,108206498447123605403295782),(578,1080977167783157775),(579,477900471655506295856448012422),(580,128102769434758),(581,569517102945257196904988704902),(597,69521277867660214989611040),(600,130305953980587),(606,134702859387048),(607,2596445569032944605642687047434288),(619,1504245711217672206),(623,113813011087375),(629,4722875448455370039343),(630,64987511238522682488291475),(632,869295894897623197),(633,378345254753468432),(636,27506272503542194532073478),(640,856757880895007686586643202067),(644,34458149440711615975153682),(645,1010262439420710375717817466898),(651,1085468127255666827),(660,581901641567992283501677453446),(668,1103514964244193426),(672,66498926925102680015872140),(674,465519862336850895076083253388),(675,4427691511730084937772),(679,129660504260980009196535822),(680,1540279456911474758),(681,129206509232267),(682,846825948315481241548315213846),(683,1540278906820018198),(684,14020102020550418194477),(689,7933045819780329840787),(699,8634004038394227417114),(700,1058442681200550027),(702,8486470663288824971398),(708,1121523314298642585),(709,8523413693780991590577),(711,1117012018358452376),(715,111829881506892948152139803),(716,1558296054712647754),(717,12765664863547799822362),(718,1558296054712582170),(719,1558295504352788506),(728,102265050898493),(729,869290946961080477),(731,66196547657538609962229900),(734,14832844956),(735,932353984919879819),(736,34760011924705551143452694),(737,15827788350986566361114),(738,1612416773058781282),(739,842273747645841542),(740,15090724729618744590346),(741,65893541538462498778742816),(747,14832845001),(763,70126220951337874474057905),(771,12618036865563303231567),(772,1581110),(773,69823804979453883109982376),(776,9187573055923462529205),(777,15053083657681976754216),(779,132506856513737),(782,9187573047676252905653),(785,1085481321395208337),(786,75262753556493017099337870),(787,1859771),(792,1032480682670397415287270629458),(798,5050916749138958988346517332869295),(801,579425459663930110096941596806),(802,6494033124652764766344),(803,932341341542989970),(804,8523413693780991533227),(814,4169455099202062680104),(818,869297544232173721),(833,940939013525417476616874319901),(838,869298094323687600),(839,118211392954503),(840,9039877491847176020118),(841,8486470650642897944723),(843,849299708530823785774724800526),(844,8929061901823173116039),(848,3408064),(853,2596445569335397615133311635980337),(862,7708226811946639649682388093968432),(863,104878779481598909382877239),(864,74962034730069013874352183),(871,616568195162865286302321877039),(872,14352854951277199802385),(881,69515263985887908380983313),(886,66498484090639526938230929),(894,130870942632526845019684878),(895,3539072),(896,869294244153655329),(897,508939196841566234),(898,53171716140775940716398939242125008902),(899,544997684231733304),(900,544971292731113504),(901,96722588789153246367678496),(902,213856219643910),(903,120410415939723),(904,216055242899462),(905,218254266155014),(906,213308745809960),(907,34456636623030742931537938),(908,222652312666118),(909,224851335921670),(910,224853617901608),(911,3449143),(913,106115019964449),(914,3547451),(915,2957639),(916,118211594018951),(917,65288783476248604570755222),(918,1035941725427007655),(920,1085476923818508455),(921,3383583),(924,111834013960417611940257874),(925,108207753172554966517997666),(926,3547423),(927,216057524879400),(928,981868287690989591),(929,869295894494969993),(930,213310893555784),(931,3187015),(932,1035927976699158551),(933,3186983),(936,7121285483449277431961),(937,3186987),(939,14905446625006609326090),(940,3383599),(942,113808983547975),(945,3547439),(946,65289927291486859166933138),(947,869290946961080462),(948,3186995),(951,1085495068377948360),(952,2990435),(953,316949224343213723158590046230),(958,3547447),(959,73148646198845036336513074),(960,3383611),(961,136901614207105),(962,1040432681274695830),(963,103916399558785),(965,1711434386572542012),(966,12886147105),(971,38688024556625685391785998),(972,3547457),(973,576491542320398358),(974,3099395317538511470598),(975,8929174493463661822102),(976,3318099),(977,222656742391880),(978,224306009833544),(979,3318109),(982,32039633624114613744893962),(984,3481935),(985,3514703),(986,9187564032777866510481),(988,3187027),(989,1441187618846343216),(991,3383639),(992,62567150450249943745183770),(993,3449175),(995,3514711),(998,3383643),(999,1292583126337929242),(1000,747788327911460538984306098190),(1001,3948013102774603825181),(1002,3514715),(1003,2596413366571885129873384928395282),(1004,3431499767861029175324),(1005,1288077325875019802),(1006,1085473625619013777),(1008,7896138818633998917771),(1009,869291496649851040),(1010,1824024375511933004),(1013,1504280895925338182),(1014,977399328853729337),(1015,3449191),(1016,11585073225236054728730),(1017,9187559539076595622088),(1022,106113609998393),(1023,267427390608980068933149515790),(1025,3481963),(1026,1040455773166624934),(1027,1080983769819512859),(1028,33853944816845430664527916),(1029,38688983926947801589170246),(1031,12765664862997775466555),(1032,3481969),(1033,69823804979453883109982342),(1034,599232499111764944048062873734),(1036,3449203),(1037,576510785048805395),(1038,544759208005242478348265988236),(1039,74962293200719307370725518),(1041,4464634542775094181944),(1042,1058459725174284427),(1043,968382784086392978),(1044,36574249204355436173115448),(1045,83022926962826),(1046,1121514518809354390),(1047,4464634545524142047297),(1049,129206508986507),(1050,136905372328105),(1052,576496490458251296),(1053,1085497256930926624),(1054,55616491349509745386070151),(1055,3440768),(1056,3473536),(1057,38689869442725882091987023),(1058,96218610008097),(1059,8892118859784725340299),(1061,1080969473349263407),(1065,113259361722383),(1072,132506654728361),(1075,1116998272919207993),(1076,963872585039691799),(1079,117657945169943),(1087,6368939076971017257972522568499240),(1096,1049465720663236750),(1098,1360149213027319825),(1100,6288141257870824840332470433357874),(1101,9150639005139001606187),(1105,117659959230487),(1114,8634125667475641458857),(1128,1080966169512763424),(1130,75264635322563962112106638),(1136,127007485976711),(1138,981902378725490711),(1140,72544183090809514660061227),(1147,9187564043226314039467),(1156,614091105900292554434501009580),(1160,157240296472590),(1162,10470162465),(1163,118211393167499),(1164,2629919),(1165,4722830383870988599310),(1166,1085473624679514269),(1168,136354877808745),(1169,35737349390365),(1170,1288079525166710806),(1171,113813010899089),(1172,3449209),(1173,3088705),(1174,265739867953274894),(1175,12482994203),(1176,119311441690777),(1177,13872496542763753201752),(1178,1035947773545725979),(1179,3088695),(1180,224307956056143),(1181,576527280542253112),(1182,101716906614955),(1183,3099395317540793450536),(1184,3481959),(1185,4722884455657577693222),(1186,8892262988718240293006),(1187,544999334170386520),(1188,968389932254576791),(1189,127008023109834),(1190,9150666051479267770566),(1191,4021809092317688692764),(1192,954876934080757899),(1193,113813010735243),(1194,129206509478030),(1195,75264635128894884081246356),(1196,11142297321521979711530),(1197,1121496924475826326),(1198,11806425149669892284448),(1199,1085473623806976061),(1200,576510784042172438),(1201,96768164479022),(1202,13892698183),(1203,8523229028602338467990),(1204,1288079525166710798),(1205,576524531696025650),(1206,11142315338119512449038),(1207,12886081569),(1208,8043712770668483002454),(1209,539804123670973337397513945110),(1210,75264524642109967430238414),(1211,33853944816850376856010792),(1212,113813212414091),(1213,599233709218279772077454524442),(1214,136355885252793),(1215,1711434386102509621),(1216,13577348635934796931113),(1217,869298093518168209),(1218,17833685210871661313736710),(1219,2629947),(1220,88521223381056),(1221,1044962122311065775),(1222,1121523864993988761),(1223,4722659249833927426065),(1224,4746653365566915461945483857084550),(1225,1085473625417785504),(1226,105563586428961),(1227,120407060603014),(1228,1121514516997619865),(1229,3416379),(1230,869290946692620441),(1231,102814874558598),(1232,130307833176253),(1233,8523238035801190350995),(1234,1121530461929537689),(1235,576490992228941846),(1236,3481903),(1237,2066283055127843782678),(1238,3210102802481504583694),(1239,2398342472750273396758),(1240,2547999),(1241,56826413324833400894414988),(1242,4722830383871055749134),(1243,9187568552323835470024),(1244,55616380669045303061651592),(1245,1040432131183337622),(1246,3416445),(1247,3514655),(1248,1121530462063755417),(1249,136343804387383),(1250,136352328237113),(1251,1121529913448865973),(1252,56825306493165181198278796),(1253,1085473625686343855),(1254,34758831188952051322503190),(1255,3416411),(1256,127008023109774),(1257,118211393167502),(1258,2031745),(1259,1499200),(1260,62266394973584953698418714),(1261,113813211955339),(1262,1040432130981970062),(1263,4722848418613416312911),(1264,75264229494199290384801945),(1265,864793938631483456),(1266,13208413754460270542886),(1267,576487143736950822),(1268,128658296430691),(1269,11437499272096421175334),(1270,66196252509633430609363084),(1271,14631010331),(1272,4722884429266077171738),(1273,932347939015483531),(1274,972895731307700371),(1275,118211795427475),(1276,7969808679346279465096),(1277,7416311777693990502540),(1278,70370891841550),(1279,842274297670213779),(1280,132505983983792),(1281,14631010397),(1282,8892371093803075444872),(1283,36574249303445074409619530),(1284,8966203114338980913327),(1285,16174678121),(1286,120410416210059),(1287,119859250954267),(1288,1116994424628682904),(1289,136905372786737),(1291,132502963200105),(1292,132503567728809),(1293,1288079525166628878),(1294,8080646800016091431062),(1295,8486484158686758821927),(1297,7969898772231695442056),(1298,70729023460508926341406892),(1299,73148646198845033249505318),(1300,47521726481594169395975816303884779526),(1301,38385170492571267276562905856058064922),(1302,58337054090517623562469515),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1305,3416435),(1306,11142315338119445266446),(1307,3039591),(1308,8597218666330316988586),(1309,9150639008432972570679),(1310,132506721984687),(1311,1925234),(1312,1666398390298755122),(1313,1044962121573064870),(1314,1053944579265749130),(1315,16175136817),(1316,599232500292505204447992463560),(1317,599232500292500697545736077446),(1318,3394610782210772647958),(1319,977399330532155534),(1320,13208332681418425950255),(1321,34156102421708652494954522),(1322,1794162),(1323,4722848401019082498074),(1324,710635919714376543991970873366),(1325,118211393175753),(1326,599232499111764944048062873743),(1327,103915594293390),(1328,96218677321870),(1329,109411956121219791879364655),(1330,32644945066126123295170586),(1331,3416427),(1333,111829881547431942942285874),(1334,4722848401019082522671),(1335,11142342363015744405542),(1336,118761685672083),(1337,544998784414605372),(1338,1080943079768596527),(1339,1711429987989159996),(1340,101167351906355),(1341,27506272503543844068458511),(1342,100617461899411),(1343,864776894657568827),(1344,66800678634040638034854036),(1345,13355951674954057474093),(1346,1117025214578606280),(1347,1532018),(1349,12550348917),(1350,7084387452663326171179),(1351,1040432681274695731),(1352,1121529363693240532),(1353,1040455772025577647),(1354,8634112159971199967296),(1355,9187577558973267247304),(1356,1121515067424448672),(1357,4722852930459380867114),(1358,8486326530506415587462),(1359,106115221422129),(1360,106115020226720),(1361,74960522106096258303393944),(1363,1441187618846343200),(1364,106115221528736),(1365,8707854107418469433483),(1366,62126769528849),(1367,129207314800838),(1368,136905573990569),(1369,105563586494497),(1370,109412029935226482185691215),(1371,11806425149670160719904),(1372,1121498023584923801),(1373,66528171720760),(1374,69521389070625237620080840),(1376,27506161805062804009533446),(1377,1292566082363932698),(1378,72844680538322124993282214),(1379,2066283061724913516558),(1380,1441187618644819997),(1381,130307833176236),(1382,7505387856700126030729720984199195),(1383,73752592532275843088703636),(1384,1085497268139204777),(1385,1630365194696540234),(1386,136905372786864),(1387,869298094524833945),(1388,1288061931168702486),(1389,85772108693537),(1390,1040449725517127830),(1391,34759827421229969580310534),(1392,13892804747),(1393,32039412254177976394006534),(1394,70370891874326),(1395,6369444173129812637842476311650351),(1396,34759975017706602023297038),(1397,61057026490673648194666635),(1398,1085494518957400233),(1399,1035925232752582790),(1400,11584848044703789326362),(1401,66528171753532),(1402,70376529690716),(1403,100616656593031),(1404,869297544769020057),(1405,120410415964299),(1406,74962293200719305290121384),(1407,981886985562406939),(1408,8486475169637500305608),(1409,13893189767),(1410,1121530462130856089),(1411,1121528812594897041),(1412,1950088878576943126),(1413,136904768421977),(1414,1035945575932575944),(1415,6490985163970653630572395663581216),(1416,517949695235383338),(1417,103916399558813),(1418,13208413754460270772294),(1419,86444911419900391755874318),(1420,1056822),(1421,8929264587446643253417),(1422,1121523315976364201),(1423,8560329705974331457736),(1424,1040455772629491847),(1425,1121530463808970968),(1426,1085494515534741673),(1427,4722848400469058273327),(1428,75264524664632913168072911),(1429,118210990121095),(1431,118207567044679),(1432,1396163716999209010),(1434,58032387354609374378450970),(1435,1040450275608510671),(1436,136905372827879),(1437,1121523313090437255),(1438,133605495595214),(1439,1035948325181448397),(1440,8634116677871190270156),(1441,1053962173465329862),(1442,1085496166949920910),(1443,14020070494803673833564),(1444,224854490456104),(1445,13892698187),(1446,8966153565948462940307),(1447,9187573055923462799573),(1448,26297235985448724523532298),(1449,106114483200145),(1450,1035949424760234190),(1451,134706416558269),(1452,1053956123936522411),(1453,284758549830683712087677796358),(1455,86447346507247450219020379),(1456,12175256455500821782571),(1457,132504104607790),(1458,9187568539678109270162),(1459,106114684551229),(1460,127008760782983),(1461,576496490458316832),(1462,8929206034605582499975),(1464,63779258589276),(1465,1049465170840576134),(1466,8486466158039527440518),(1468,14020507366507517141052),(1469,792729753094414482),(1470,8633913996085943459883),(1471,71032915271017248731816070),(1472,544759209075239204665674637457),(1473,106115221422141),(1474,1666430276203339874),(1477,30830486416546749686562822),(1480,190221619183645),(1481,69520835551190734189486122),(1483,1794154),(1484,7627077366491404415415201427030088),(1485,14020102020550821240924),(1486,8929206035155875692742),(1487,33853944816841031007174696),(1488,1085494518957547718),(1489,1085494518957662409),(1490,16108044397),(1491,132506990485703),(1492,132506721984657),(1493,972895730301067417),(1494,1378133375638200343),(1495,596757829619414443738894295222),(1496,1121502421832769696),(1497,869298643475431581),(1498,1085473625417654417),(1500,869295894763380881),(1501,126456051392551),(1502,1630361895557636173),(1503,1121528812863561843),(1504,869298094323687584),(1505,127008761258150),(1508,1089975025887764626),(1509,576496490189815840),(1510,63475173277808086433841299),(1511,828762947153215635),(1512,35738087735338),(1513,225331384385924658206475477010),(1514,1121502422638174368),(1515,4464621023177971605563),(1516,8929264583050610270409),(1517,1925210),(1518,121510733349021),(1519,960732746783178471124440047654),(1520,1612345298024603689),(1521,8560329705972183711912),(1522,8929061901822569136274),(1523,136905574121529),(1524,132506923630797),(1525,1540294300318351379),(1526,1121528814004502732),(1527,136903762043084),(1528,1121523315976560841),(1529,1121528813870080169),(1530,136903761952921),(1531,1121502421899804825),(1532,1121529363693281496),(1533,1094492921246458006),(1535,8117432186374928293921),(1536,1121523865061171353),(1538,130304812982440),(1539,1441187618846277664),(1540,14462706747891402465286),(1541,17531343052985563827470346),(1542,576524531696156754),(1544,1612416766616059942),(1545,1288059731944095769),(1546,134706416484541),(1547,65288746528717261354746001),(1549,75264229494205337832972438),(1550,869297544769175725),(1551,1540340479806816278),(1552,129206509478086),(1553,1044962122311327951),(1554,96768433111086),(1555,15680250435441118732358),(1556,1121515068766748853),(1557,9187564044322335940742),(1558,120410416398475),(1559,9187564045974489211056),(1560,127007486197961),(1561,64383048328715367900954771),(1562,2914878330061172637728),(1563,1842034374364004401),(1564,13208413748962376736809),(1565,1288077325875019790),(1566,6368958884011645846577117779017768),(1569,7464543302034975121872213387386988),(1570,8634112156672665083962),(1571,121510599155912),(1572,8634112154473641828406),(1574,75264561576132710787383496),(1575,96218407903247),(1576,132506856521931),(1577,1121528814071611596),(1578,136354006221005),(1579,1288112512663248928),(1580,777492238729148972721857060906),(1581,86446239720610822038487062),(1582,9187564043226314096814),(1583,118761685377159),(1584,3394610782212584636438),(1585,113812742193227),(1586,576527279736946744),(1588,8892389092256384262289),(1589,1040455772629557383),(1592,1089990971155439762),(1593,10201727009),(1594,1040449725315375251),(1595,10552519438315299397664),(1596,869298093652418713),(1597,1121523315305160857),(1600,12618090910408166268950),(1601,1932087675817869326),(1602,13208386729564038815782),(1603,8523413693780991590574),(1604,869289297358069913),(1605,1121528813870399654),(1606,10469515297),(1607,2066283061724913541134),(1608,576493741612023834),(1609,886401642377635721902182293551),(1610,1121528813870399686),(1611,1121528812863496361),(1612,132506721984685),(1613,12886179901),(1615,136904768463029),(1617,12765561280206010277917),(1618,127008023109647),(1621,972895730905047175),(1622,576504186167099414),(1623,14020102016151365050397),(1624,3506304),(1625,113813010899083),(1626,224854087524358),(1627,1441218405574549536),(1628,1747432393037717551),(1629,222657211752454),(1630,96718788228419618550841369),(1631,1819489987075645487),(1632,1058459725644292241),(1633,113812741644303),(1634,599232802376341099175820443793),(1635,1085463729074946190),(1636,932356186829086859),(1637,12886179873),(1638,8486322025257252274310),(1639,896312544523829383),(1640,8633913992245169733770),(1643,106114214731921),(1644,106115020071065),(1645,8117409665079062012051),(1646,1085463728604979342),(1647,106115557032093),(1648,1049465169229701254),(1649,1040428282691272873),(1650,132506990387373),(1651,544755278406032920444406988938),(1652,65289927079803932852248712),(1653,7121294494498366398617),(1654,106115288629401),(1655,1288079523354746894),(1656,1040448076048335047),(1657,136903762042904),(1660,118211392708743),(1661,96718788444595699669467183),(1662,100616656707630),(1664,1053963823470960778),(1665,108208048433055081740124230),(1666,1049465171377447046),(1667,792356585258758943291015036960),(1668,1121523865061097589),(1669,1121502421430042769),(1670,1103514961828012178),(1671,1318502717786347765770225310580742),(1672,12766074726298262585422),(1673,8486322008206566809616),(1674,1035947225669755014),(1675,13651113095330943262770),(1676,136905372827849),(1680,869298094256513184),(1682,7563957791726800871560),(1683,1121523314097250473),(1684,129207314800782),(1685,927847080649941007),(1686,164378196393990),(1687,128106460790951),(1688,1040455773166362759),(1689,56826413423925238221193362),(1690,842269349062525062),(1692,8855473083357954695207),(1693,8523413693231168536710),(1694,1094503917638443174),(1695,797207507151290400),(1696,995415378779332754),(1697,65289410570967669760229511),(1698,65894427117316265315844242),(1699,6862977020473640075402),(1700,224308023312483),(1703,7932924208295196278922),(1704,75264155684704447117074579),(1705,1117025762320228430),(1707,56826413423925238221193367),(1709,869297544769216672),(1711,16107815056),(1712,8782716688778993169534749866459158),(1713,1040455770549117063),(1714,127558852501670),(1718,9187577558973266985127),(1719,75264561576132708304060583),(1720,6789226075725338370219),(1721,1053944579802652841),(1722,13577348635934797389872),(1723,65289410557456870878118033),(1724,1121528814205984944),(1725,136905372336297),(1728,1751915099662180358),(1729,1117024664621359272),(1731,13355929156955920621615),(1732,1121523315976298665),(1733,981896331680506002),(1735,1572993),(1738,62129588420650),(1740,7708172342584394489531290641326106),(1741,136349643120727),(1743,136353804386393),(1744,9187564043223428407462),(1745,8597218685024632193230),(1748,96768768655499),(1750,128104850071694),(1751,8597218683924583137414),(1752,8634058125027780444298),(1753,1121502422637977753),(1754,896308694488260742),(1755,1085473625149415592),(1756,132504104632497),(1757,106114953126033),(1758,65288783476248604570755208),(1759,927841582420713487),(1760,8892389088408227872910),(1761,8744810635517526139046),(1762,130305752514731),(1764,508942495980576800),(1765,96768767614991),(1767,599232499111769452597506064552),(1773,1630365194696540202),(1774,4722884455657577725994),(1775,113810930253963),(1777,9150666051479267508390),(1779,1121523862846480534),(1780,1053967119656853683),(1781,409863304178425888),(1782,9150639029324163661929),(1783,4464621008333423632416),(1784,508942496047685664),(1786,4722884429816101527578),(1787,13355924648408021327914),(1789,33853944816850376856051752),(1790,10552519497145680920598),(1791,1085473625417834557),(1792,128103306305670),(1794,106115557187752),(1797,968375087236792473),(1799,74962256293718160435437736),(1800,842273747646120104),(1801,869297544769167533),(1802,134706416476340),(1803,1090003059340124272),(1804,86446239810705904330080278),(1806,195614173428622344027323498511),(1807,18438258805648117498970122),(1808,1116992770998689846),(1809,6491138615640113003696900110884896),(1810,576510782230208526),(1812,13872496542763753201720),(1813,1085463728873414798),(1814,6899906541816393212043),(1817,109413756493959),(1820,995413729243398294),(1821,4722830402015615115286),(1822,1558357077607989274),(1825,132504909906093),(1827,1085495065290563751),(1829,1040432681274720431),(1830,13892935819),(1832,103367400792108542871592982),(1834,4722776353871411855374),(1836,132506654736553),(1837,132506654875817),(1838,8080516174183870578843),(1839,1630414673122517034),(1840,1121529363692978356),(1841,1121529363625943209),(1842,7626485627525553365355790273511464),(1843,1121530463204679852),(1844,11437499272096421175318),(1845,136902151184556),(1846,136901614297260),(1848,828762948898177171),(1850,119857236893723),(1853,8486484121854260568154),(1854,119860592730187),(1856,8486186851289478258711),(1857,9663946777),(1859,4722776342875020197913),(1860,9150620988537844391975),(1861,3431472739662302363654),(1862,91277847448039477437923375),(1863,12322888959833657655343),(1864,1396163716999208998),(1865,6125438744705404038538038238920710),(1866,869298093987987513),(1867,1121528812595060909),(1869,8486322025807343861928),(1871,1819518574713471015),(1872,968358042658816138),(1873,118207768879242),(1874,13824811023),(1878,136355885498585),(1879,539805937133561809179447034001),(1880,891425033308082321392344514600),(1881,6125867125761287662362824324538382),(1882,96722699510146236577939504),(1884,869297544030847121),(1885,1067448230181216398),(1886,66496823744058005491163275),(1887,916150591401302634678472015922),(1888,297140974715081595626671513649),(1891,6863017558368784269427),(1893,1040432681274703918),(1894,10847144907794660253719),(1895,74962256293718159898493070),(1896,6125540257300004097690147737665578),(1897,127007485730951),(1899,842269899086766219),(1900,1914089222441812010),(1901,932341891634380939),(1902,213858971246598),(1903,1121530463808970936),(1904,132506923409584),(1905,127008760971369),(1906,1121515066753458342),(1908,132503232192687),(1909,8892366571509669748870),(1910,8892366571509669814442),(1911,136905372786797),(1913,968375087236817043),(1914,106114617417881),(1915,96768768655375),(1916,792729753094307879),(1917,9187523502031762817175),(1918,1288061931168702478),(1920,213858702778378),(1921,869298093920854161),(1922,1085473625216540847),(1923,58337496888945382551404692),(1924,162181455118376),(1925,224307486441571),(1926,3408000),(1927,576493741612089370),(1928,3383424),(1930,117657945956491),(1931,9187577545777181294761),(1932,28110587807869520008265734),(1933,891425031574052344718489354278),(1934,11437526291494759424041),(1935,8782736489774992637541603795533838),(1936,2176950012070290743302),(1937,132506923311277),(1938,8523382168583599734931),(1939,1360184397399408654),(1940,222654258888719),(1942,136905372786861),(1943,1121528812594921645),(1944,11585037196439035723823),(1945,35738087718944),(1946,8892109854235006476430),(1947,1040432681274704047),(1949,75264561576132708304052391),(1950,9187564045425672847533),(1951,8633913992795529773222),(1952,828762948696719399),(1953,2351232),(1954,70370489188366),(1955,1010267275345448851108805279782),(1956,7261399777570449922909246547361830),(1957,103916131229862),(1958,10551947481162623344672),(1959,2398310943704054120463),(1961,63779258589244),(1965,3288653839),(1966,96718788228417418722279441),(1967,136905372278929),(1968,1121528813869981841),(1969,56826413324833400558870668),(1970,1121528813870096557),(1976,1824007880018452495),(1978,1966209),(1980,1058442131310518414),(1981,842269349196734606),(1982,824254950418817166),(1983,1121530462130839705),(1984,32039965665507386935296006),(1986,1080983767806246939),(1989,15052962048396000591900),(1990,4722848400468722704410),(1991,1292580925569687590),(1992,1121528813870317752),(1996,932341339932188806),(1997,7637672708777528352904),(1998,6309507128873035325576),(1999,119859250946183),(2001,66498483964537087903039633),(2003,4787193425973100968219013121548428),(2007,132506654679185),(2010,8634004053787322966044),(2012,1121529912375025817),(2013,1080992567254687822),(2014,9150512907648506642489),(2015,75263491412736369298186390),(2016,720655664367935503),(2017,130304208887976),(2019,5050924178590775604089392517693582),(2020,1558304301049856011),(2021,98967926169768),(2022,108203104088588605979025455),(2023,1121523864994062489),(2024,869298093987930257),(2026,71334740848004539675189385),(2028,1080963428250927248),(2030,833266547921584281),(2031,1117012566838542363),(2032,869293696008650897),(2033,1121502421430018193),(2034,4722884447410435317786),(2035,8929075414271926919334),(2037,3210102802479558344718),(2038,66498041350774506225090708),(2039,66800715464475091397607563),(2041,12765664862997775466522),(2042,9150638968851158327395),(2044,74962256293718162583183510),(2046,136901614207129),(2047,8117553796212875042955),(2049,1040451924875927691),(2050,8855274888140710928435),(2051,1414190210337841178),(2052,75264524642109967228846280),(2053,1053962721006289067),(2054,12550635613),(2056,1040450275608486038),(2058,1103514962096447634),(2059,7121271971551621914777),(2062,31736664204860319722733592),(2064,12885172249),(2065,616567288431679147526644490420),(2068,1504245711217672239),(2069,3357676757270472687630),(2070,1040455771018895529),(2072,1288055334098911249),(2073,986402131471908998),(2074,78623671582742),(2075,8855504637145870639246),(2079,13208337187768711700553),(2080,1932092074401251350),(2081,3506368),(2082,1288079523153321998),(2083,508942495779250208),(2084,869297544165040273),(2085,3914970575483541142330184414994578),(2086,6826056503580221866120),(2088,1121502422705283248),(2091,1089987120515678387),(2092,1040445325121503367),(2093,72846414752956829064896679),(2094,70370891874318),(2095,8892199941622327533721),(2096,7018293144695921571928420030791706),(2097,7121235930108675588232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c860808be90225 0x2c6439086150dc5 0x216421a81c7056a 0x1e0c1a7843305ee) (w 0x1a22371cd8f03e2 0x112427b85e7146e 0x1c864808b9d0aca 0x1b9c39083091171)) (q (w 0x185447d81fd0dca 0x2c6408085fd0d96 0x240408984450d3a 0x1b3c37181070cea) (w 0x44c33081f10d5e 0x3a5c6c746758202 0x188456846cb888a 0x44c33086cb0cea))) (q (q (w 0x2162089cd8f0202 0x19f45d482b5039e 0x1b745f48bf510e6 0x3b7c47d81fd0202) (w 0x363c58c81130f06 0xc2437388b8839f 0x32043e4877d06ca 0x3b7c47d81fd0202)) (q (w 0x15ac58c81130f06 0x1b2e36f81008ceb 0x1b2c480867517b5 0x24450d46758202) (w 0x1dec4df88ef0d97 0x2c640fe830906ca 0x1b3c61088d88d9f 0x1de44a085e70892)))) (q (q (q (w 0x1b9c45c830906ca 0x3b7c47d81fd0dca 0x1e0c0e785fd1632 0x2fbc51f81010226) (w 0x19d6080867511ce 0x181c42c80830d2d 0x2ca427f8bb511b2 0x23ec58c88e70b1a)) (q (w 0x23bc48086610ad6 0x187c22286df0dca 0x44c3c18edf039e 0x21ca041cd8f0202) (w 0x2c6404189c1021e 0x20e33a81130f06 0x20c5f78bf510dd 0x1e0c36b8b190cea))) (q (q (w 0x4046c78f230226 0x19f2041c9d51eea 0x7477641018296 0x363c041889705ce) (w 0x225c17389d515aa 0x44e7ba8d8f0106 0x52e0fc82011309 0x10e421b827b1cd5)) (q (w 0x363c173811313aa 0x3f220e7c083112e 0x1b8434d88ef09ee 0x24041ed82ff0296) (w 0x1cd452c899b139e 0x71c12081bf1356 0x23f412a88b904d6 0x23ec33b86cd06f6))))) (q (q (q (q (w 0xb9c13f8d790bb2 0xefc439810f04b2 0x225c089827b1396 0x73c58c8d8f0106) (w 0x351a0fcc9d51eea 0x250403b8c8503e6 0x39a41848779191e 0x95445c8257038e)) (q (w 0x17f41bd825911fa 0x9fc6bc88fb0cee 0xefc439810f05ce 0x225c089827b1396) (w 0x73c58c8d8f0106 0x2954477458d93aa 0x7e40bf858d0c3f 0x20c44b82551172))) (q (q (w 0x12f20fccf750226 0x1e0c21986d7192e 0x225c7ba82e713aa 0x273225ecd8f0106) (w 0x1e244df8c3b1b96 0x44c120830907aa 0x20c44b8d8f05ce 0x73c58c811f038e)) (q (w 0x16366bd8786839f 0x16320fcc1f90979 0x20c44b8d8f05ce 0x30bc4e544bd93aa) (w 0x225c6c7827b04fe 0x7e408989d50106 0x12f436f810a8227 0x44c3c1843315aa)))) (q (q (q (w 0x363c0418897003a 0x3dd22c6cf7513aa 0x20c44b867585ce 0x42a2c6c58d1b1e) (w 0x745f78ad51dc2 0x1e0c21984bd03f2 0x363c04188970226 0x73c473410b93aa)) (q (w 0xfac25e88b90216 0x363c08987830866 0x3dd42c6890113aa 0x363c04188970cea) (w 0x40d2085cf430107 0x2d3448041138106 0x69c03a8cda839f 0x7bc0c1840901f2))) (q (q (w 0x26543328ada80eb 0x233a03ac1c700ea 0x1af20fcc8cd14e6 0x10841c883970cba) (w 0x12f63d28c370106 0x1636041809120b9 0x163446b8deb1165 0x23242d980648cbb)) (q (w 0x20c67d4665838e 0x40617381008ceb 0x303233bcded1219 0x1a5e04184ff0d3e) (w 0x1af60bf83f307ad 0x20c2d6865b15e9 0x5f424a859e8cb7 0x14060bc8500892b)))))) (q (q (q (q (q (w 0x894184837d10fd 0x1b3e04a8aea8d9b 0x1b762568bdd1ffd 0x27c41848297134d) (w 0x19fc19446df8106 0xc6618c89008653 0x2402357c6af1201 0x19fc359469b8d36)) (q (w 0x1ade33f86b68d67 0x24022eec67f0bb9 0x20c21346958d2a 0x10860418420884f) (w 0x1492193c67f064d 0x20c36345258cfe 0x1b2604186c88d8f 0x1b12361c0830d85))) (q (q (w 0x143c48046c58106 0x145628a89008a1f 0x148a28fc67f0a3d 0x19fc29345238cfe) (w 0x147628e89008a4f 0x1bd228dc51b1201 0x20c37d46e18106 0x19c604186708dc7)) (q (w 0x1be237ac0830ded 0x19fc37546f78106 0xcae33f832a8dd7 0x240235ac67f0d69) (w 0xc8c48046ad8d5a 0x108e04184228647 0x1e5a37cc08313f9 0x19fc2ed46fb8106)))) (q (q (q (w 0x1c8633f8a908bb7 0x2e72397c0830f35 0x2d3c480475f8cfe 0x1de6041880a8eef) (w 0x24ea3c1c0831e21 0x20c5cc47878106 0x1bfe04186fe8f2f 0x3c323cdc083107d)) (q (w 0x20c65847c58106 0x1f7e04188408f93 0x2b92400c08313bd 0x20c341480b8106) (w 0x205e33f8bd88d07 0x4e241fc0831085 0x20c65e41398cfe 0x205633f88149083))) (q (q (w 0x3052421c67f17c9 0x19fc52e486f8cfe 0x24ee33f8bf8923f 0x250a4cac67f16ad) (w 0x19fc6b749438106 0x27360418c0c934f 0x398a4eac67f1c2d 0x20c78749df8cfe)) (q (w 0x28560418e5493fb 0x29b250dc0831b31 0x20c41c4a218106 0x28de33f8f3a9073) (w 0x279a52cc0831bb9 0x20c4da49e78106 0x29760418cac936b 0x3d72534c0831921))))) (q (q (q (q (w 0x20c4c74a6d8106 0x2a260418df4931f 0xe4a548c67f2045 0x19fc6e743938cfe) (w 0x2afe33f8fe6954b 0x319256dc67f1d7d 0x20c6574ae58106 0x18c6041863095d7)) (q (w 0x289a0f3c67f03cd 0x20c4b04a278cfe 0x6ee33f81ba92c3 0x2db23cfc67f0f3d) (w 0x19fc5254af58cfe 0x2c6633f8b1a9497 0x2402515c0831455 0x20c48d419d833a))) (q (q (w 0x2c6e0418d069237 0x2f22594c0831ac1 0x20c4b94b2d8cfe 0x2cce33f8c4c92e7) (w 0x1bf25a6c67f1aa5 0x20c7f246fd8106 0x2d5e0418bca969f 0x3aca5aec0831e3d)) (q (w 0x19fc5244b6d8106 0x2dbe33f8cc49493 0x38525bbc67f1a19 0x20c19c4b878cfe) (w 0x75604181d48673 0x1f5a4f8c08313e1 0x20c74347d78106 0x2e3669e89009713)))) (q (q (q (w 0x112a5c7c0831c75 0x20c712444b8106 0x271e4e38900972b 0x6f23b9c0830ee5) (w 0x20c54d41bd8106 0x2e660418c429537 0x24025cec0831e89 0x19fc75646118c22)) (q (w 0x2f1633f8e60976f 0xda25b2c67f16c9 0x19fc3bf43698106 0x2f1e33f8c708eff) (w 0xf6041867f0079 0x25aa14cc2991201 0x19fc29c496b8106 0x156604185588a73))) (q (q (w 0x276230ec61d1201 0x19fc4bd49d98106 0x2cf659e890092f7 0xeb25b5c08316d5) (w 0x20c7c643ad8106 0x2e6e0418b9a9793 0x29a03ec08300f9 0x20c15440a78106)) (q (w 0x2f2e0418d3e8553 0x26da18ac0830629 0xc7448049b78cfe 0x295e0418a56863b) (w 0x12fa2bbc0830aed 0x19fc34c44bf8106 0x118633f84608d33 0xcca5eccbfb1201))))))) (q (q (q (q (q (q (w 0x20c38243338106 0x2f9633f90148e0b 0x1aaa33fc67f20ad 0x20c40d46ab8106) (w 0x282650489009037 0x2c9a20dc0830835 0x20c2754b278106 0x13ae7dc89008107)) (q (w 0xf4c480c26d0849 0xdf41ac871507de 0xf4e39287990706 0x27b25f4c8d11191) (w 0x161434849ed83ae 0xecc4e08999025a 0x66434182988d23 0x26f44e7899b1172))) (q (q (w 0x1e6a0ccc8ef0f8a 0x170c3e442998e3e 0x1a7c36245c38b5e 0x26661c28b6a8d07) (w 0x1c825fcc7831041 0x1b62390c5650a22 0x15ac57246d98ad6 0xfe450d83d897f7)) (q (w 0x7c20bac1750b5e 0xd8a50dc2e105b6 0xc2439742998532 0x14602d805097fb) (w 0x3b62601ca9b1141 0x2374606c7df0b9e 0x39ec31c4c0f91b6 0x193c3ef88031536)))) (q (q (q (w 0x3bac6d44c158482 0x3066002801d05ce 0x2f441f986810de9 0x173c6228c191196) (w 0x1f7c41888030c72 0x9a413286670f06 0x9043278c150dd2 0x1904607827f0c82)) (q (w 0x190447e864f0482 0x169c22285228d03 0x9fc3208acb0cd2 0x383a60ac05b0012) (w 0x15747e186731dca 0x2a4c58c82b11086 0x242ee82111316 0x190413f826500ae))) (q (q (w 0x210e3b186fe80af 0x6ba617c64111f9 0xdec6ff4c3f81f2 0x230458888ae9883) (w 0x310e5fc86c49623 0xfcc3c188310de9 0x17d2625c41506da 0x312c6214c4d9c8e)) (q (w 0x234a588cb110d3e 0x29041ea837b1bfe 0x1bd2621c30913d6 0x227c620c6c51882) (w 0x20c46218e21115e 0x1df439289291032 0x310e37f879b0f06 0x1a7c49488311881))))) (q (q (q (q (w 0x2304458879b0f06 0x36a40f98b111886 0x23dc62685fd0ce6 0x30542d3805709ee) (w 0x193c3758acb0cce 0x1a042ee84b10482 0x190413f826500b6 0x22cc54d88b680af)) (q (w 0x370c33985f48963 0x2c4608f83648d03 0x1ba473e4c158612 0x193c3ef88030c76) (w 0x15c617cc2f0482 0x15c617826880af 0x23e202bc27f0c82 0x12c445e4c2f9536))) (q (q (w 0x230c3e988809883 0x2a6c44147d3919a 0x312e2d781911887 0x20dc3cc8ccb0845) (w 0x1f4c2d88c4b0dc6 0x2b2c1a480511882 0x9946b98fc3068e 0x2a1c52a827f04d2)) (q (w 0x193c120864100ae 0x328c7da85988dc7 0x2bac621888c8fa7 0x13dc3e987cd1062) (w 0x312c6d485ed0d36 0x1b8c60c82e7147a 0x199c120864f1882 0x19a4222897d14aa)))) (q (q (q (w 0x2b2c1a48051067e 0x35cc7e1834704d2 0x2a1c320827f04ca 0x39d453446e380ae) (w 0x22dc44383f9106f 0xd1c1a480510dc6 0x9941208d731f86 0x9fc32082691596)) (q (w 0x14602b8a8714aa 0x3f0c57e83191ae1 0x99413485171412 0x9fc3208667150e) (w 0x242615a89088dc7 0x22dc60c88c70f76 0x41c2b388e692fb 0x1b241b187e50ad6))) (q (q (w 0x17f40f98d2f0fce 0x177c62686810ba6 0x200c31c85cd12fa 0x1f7c3c788210efa) (w 0x23cc45287830dfe 0x99413482410c9e 0x9fc33484b70cce 0x1b8c5438a550c82)) (q (w 0x22aa2e9c05700a2 0x351434d46819806 0xd7c1b182ff020e 0x1df434e856b0d02) (w 0x295437f86c50d92 0x7cc69785ed0012 0x193c2fe86731b52 0x9a433382650482)))))) (q (q (q (q (q (w 0x9fc3348445150e 0x15c02886e30c82 0x230a028c8210ba6 0x310475a8a9b0f76) (w 0x19f415a82e70fcf 0x904327878f00a2 0x199c543826514aa 0x174c02b827f0c82)) (q (w 0x24243f340518f06 0x14460c86ff0f32 0x9a4120864f0ba6 0x9fc320866704ca) (w 0x14602b8a8714aa 0x174e7de8a9b1199 0x12c62588a9b18b1 0x12c445e81910fa5))) (q (q (w 0xd3c206869b09ee 0x33847e185ed1e0a 0x193c6d4867d116a 0x1433382650482) (w 0xfac13f864104d2 0x1f243ea86ff0e4a 0xb9c02b8a8714aa 0x1a041c385d31396)) (q (w 0x199c13282410c9e 0x1b8c543864104fe 0x64602b805106f6 0x272c80b83eb106d) (w 0x21c460c82e71cb6 0x22941c3838d118e 0xdec3718191116e 0x9a452a824100a2)))) (q (q (q (w 0x15c3338a8704ca 0x243a028c64104fe 0x193c02888e3185e 0x15c52a86410482) (w 0x6462ec861c80a3 0x1e0c3c744b18c22 0xad41bd87e70ba7 0x185456a8edf1cce)) (q (w 0x99441a8fc30d5e 0x295413f866700a2 0x9043208057150e 0x2f9c3f345ed8c9e) (w 0x370c3cc82b50ce6 0x17b460c821b0dfe 0x9a400282410c9e 0x20d47e184b10d5e))) (q (q (w 0x199c0288a8704ca 0x190402b8a5504fe 0x19cc5f384208bdb 0x231c6e183f3056a) (w 0x173447b8c190436 0x1f7c3cc88030c72 0x17b447988b70dfe 0x20d47e186af0962)) (q (w 0x994333800500a2 0x15c5438a5504d2 0x9fc32082410c9e 0x25c461387de80a3) (w 0x222a02bc44911e6 0x2e54446426599de 0x250413285e30b9e 0x99637f87df0e7a))))) (q (q (q (q (w 0x20d47e18c3f00ea 0x1dc22484cd1596 0xf841f3800b013a 0x2c0c239854b00ae) (w 0xa8c33e85fd0882 0x1ba4543826709c2 0x131426d8e4d04d2 0x1904028827f0cd2)) (q (w 0x15944338bfa8bdb 0x6bc07080db01e6 0x8ec219896f04ca 0x15c2f681cb1206) (w 0x2b2c239854b1a9e 0x136c22484cd0882 0x2c153809d00ee 0x2a1c37483e71606))) (q (q (w 0x17f413483e307c2 0x131427082a30cfa 0x1443348e4d04ce 0x2c5a02bc27f0c82) (w 0x70c44281071376 0x26ec45340db99de 0x13fc2ab89ad020e 0x1a7c2d786e081c3)) (q (w 0x26f43e180e1110a 0x2a1c06d87350e6e 0x41c4dd88e481b7 0x26f450186e081c3) (w 0x1a7c07081c30e6a 0x3f0c61f807501b6 0x192447b8e591206 0xf841f185dd00ae)))) (q (q (q (w 0x2c1f386e9150e 0x112403b809d0546 0x1384581826904ce 0x13142668e4d09b6) (w 0x19043278acb0cd2 0x9fc333805104fe 0x65c0d640518c82 0x17fc642405781ba)) (q (w 0x36e2a3867080eb 0x2272070c7c70f91 0x65e45e88bb1f9a 0x72e44f83090efd) (w 0x232c4668fcd113d 0x99e04681c484cb 0x1bd213fc4410b1d 0xf8e34f878b129e))) (q (q (w 0x302266c0e11901 0x1a7c361454782aa 0x17b614084108b1f 0x2a82320c3470789) (w 0xfcc5b54649838e 0x41c80888a28ce7 0x19a426284dc8d03 0xac433e867b1a5e)) (q (w 0x25043ef46af813a 0x1b8e5d3875e8dc3 0x25aa39bcba71741 0x1fc4da47c389fe) (w 0x1f9e08f880a8fa7 0x279a12bc2571db5 0xaf47a4483783fa 0x7ac12a8e9a90e3)))))))) (q (q (q (q (q (q (q (w 0x1b144958422910b 0x3b341af4909870e 0x29c452492b86c2 0x1c8c4b7494f913a) (w 0x191617786448e47 0x7c211ec23d02d1 0x10dc21a82350692 0x1b7e36f8b9c92e3)) (q (w 0x1c540fa82c10539 0x1a1a4bec1b71e02 0x18da4d6c5d11d3e 0x22a46248c0d16c2) (w 0x14cc4e64a3d9156 0x11ec81f44fb89f6 0x14d629a851e9537 0x66646c81991111))) (q (q (w 0x57a565c5370a3d 0x41c5ae40318062 0x2c8c1a581f095d7 0x2c0e17182dd1f22) (w 0x1f2258bc3870845 0x174c2104b61a082 0x7e60fc88d28843 0x174e2e887710cbd)) (q (w 0x197e8048975177d 0x166a3b8c5b114fd 0x1bcc4b549758b5e 0xc2427f8a89169e) (w 0x29dc4de87c494ff 0x2e863288c0c972b 0x2bd234cc1310d31 0xad44da4af58262)))) (q (q (q (w 0xb1e16387d2974f 0x2a3e9c407086d 0x2fee4b78be7812e 0x300e54386e90a4d) (w 0x254648b895109b5 0x32ac0738be709b9 0x25bc37c4be78ab6 0x1dc5f3801d020e)) (q (w 0x5fc3e74be789ba 0x215c4278c5b0f9f 0x1f3e3e789249833 0x39c27180590015) (w 0x2f9e5f3855b1956 0x22c2089c11309c5 0x202a613c8c70f9e 0x41c0894c2f941e))) (q (q (w 0x1e34094800a9883 0x310600e80e71882 0x742568bfb09b9 0x16fc0d44c43800a) (w 0x145fd896f00c6 0x16fe00e8ccb038e 0x312e029805d0351 0x3504290853b0b7d)) (q (w 0x110c3f045bf9886 0x31040738be70a42 0x221c1258af08fc3 0x167c46388f3116e) (w 0x283c39a899b139e 0x263c61348879bfa 0x6bc0eb83eb1832 0x1f8444b88871896))))) (q (q (q (q (w 0x1234257805300ba 0x16fc00e84f7020e 0x148429d8d411e2a 0x39c5f38c411806) (w 0x225c0858c5a8fc3 0x5ac40548879992 0x221c0eb80630352 0x14ec60187e1185e)) (q (w 0x16fc0838d410a42 0x39c5f38c411e2a 0x41c26f86f88a43 0x310429084ad0b7e) (w 0x2d8226fcbe701ce 0x239c224852189ee 0x137e26f855f020e 0x4ea2dfc1d71d79))) (q (q (w 0x8626f80e70042 0x16c63b885b11161 0x156c07384df0ec9 0x7640d447658042) (w 0x139402a804d0ee3 0x25bc48a800b095e 0x41c3b2812b0226 0x1d7c29b853b01ce)) (q (w 0x842ad855f147e 0x14ee67c81328a6f 0x14ec0738ea10041 0x14dc01084df01ce) (w 0x842af8537104a 0x137e010855f155e 0x14de2d189490041 0x1d7c22284df1685)))) (q (q (q (w 0x14dc010855b0abe 0x71c6258cca89bf 0x137c28789508a6f 0x138a26fc0210abe) (w 0x39c41580210abe 0xc24520402189be 0x137e5a98c8881cf 0x14ee2038c792095)) (q (w 0x293c59b8ddf1999 0x84002801d013e 0x11742c185608ab7 0x842b045a38dba) (w 0x22ec0bf86de8ecb 0x23023f0c8a911e2 0xc2460088bf13ca 0x7f42f383650bfa))) (q (q (w 0x1fbc38f87e1114e 0x69a3f0c01d0f36 0x51c676828312a6 0x20960ec8ad7086e) (w 0x1a6e51f85d90d35 0xc9600e83250fc2 0x5a407f86b9080e 0x10e454c82f3046e)) (q (w 0x20942078ced03e2 0x41c3b2844919b2 0x168c2ad889703b2 0x4ec0108b370266) (w 0x1dc2179c01d000a 0xc94223854301fe 0x14ec2b0844908ba 0x41c59b81d9003a)))))) (q (q (q (q (q (w 0x14c252805d0b46 0xbcc099855b112e 0x74002813b0042 0x7c411e8ad0864b) (w 0x103420789a119da 0x111c07f81a70ee2 0x12940298325122e 0x76417984af00ba)) (q (w 0x74002813b0266 0x15744bc893080a7 0x14099813b00a6 0x1ac0604053803a) (w 0x24c40ec8d5f00aa 0x8f6178906280bb 0x103420781f11abe 0x24c4035805d034e))) (q (q (w 0x76409d814902a2 0x14c00e80050266 0x53c0ec874280bb 0x52600e80050266) (w 0x2b5a179c5250339 0x53c0a4832599be 0x52600e80050266 0x5240b48a2d19d9)) (q (w 0x74002813303b2 0x764554414980ba 0x1ac7f781ac895f 0x156e4c18d5e8a87) (w 0x51c02984af03e2 0x14099814901fa 0xa4444a4147803a 0x14c6af455d9a72)))) (q (q (q (w 0x337c0d1823d0b47 0x4cc0a48145028e 0x5a20a3c01d000a 0x337c0cf8ced0e86) (w 0x168a0a4c1d9081e 0x51c0a4855b09be 0x14099805300ba 0x18844c64053803a)) (q (w 0x7641dd899280bb 0xc9448e8cec828f 0x4cc0ec8053028e 0x7c2029c01d000a) (w 0x14c7504147829a 0x11142dc82f28293 0xbce1768e42847b 0x19ea192c0fd034d))) (q (q (w 0x5d447744df980a 0x52e0a5836282eb 0xaa22adc7831019 0x222420288b902de) (w 0xb642d98665086e 0xedc1df83bd03e2 0x2a222d1c01d082a 0x271c310c8b902de)) (q (w 0x19c40f885fd0806 0xb7c16c83eb1112 0x10e421a84f1056a 0x229c5d2855b0b46) (w 0x1be22adc8ff003a 0xacc172807718e6 0x3b3c47d45a38556 0x23fc15a82a31aea))))) (q (q (q (q (w 0x18e42e68aa11206 0x7cc5d285a30482 0x1c7c4068a6706c6 0x43c3cd87830f8a) (w 0x23f445383b510e6 0x168e1bd855b003a 0xb64155827b1a41 0x1d9615387668d73)) (q (w 0x3fe454385b30331 0x146c664800a8333 0x2b4c2b4848d1cfa 0x84c0cc85cd0be2) (w 0x41c52a87651d36 0x7cc748836311ce 0x1c7c16c837b0d72 0x7c43e28a670f36))) (q (q (w 0x74453855b0b46 0x29ca0ccc8fd11fe 0x7c416c819916ce 0x240c47e88ff0b46) (w 0x1f4c03241998ab6 0xc2445c8ef70df2 0x8bc11a855b00fa 0x6641dd8873021e)) (q (w 0x35cc543801d114e 0x280c1d6407d8332 0x13c447783eb0333 0x1f445c8a55086a) (w 0x29ca1d6ca8711fa 0x240c03e83ad1706 0x1f647e88ff0ab6 0x10e40808d7309bd)))) (q (q (q (w 0x1f603e82e7086e 0x202c38f817b0295 0x221445c879b0e5e 0x2b5413588a711f6) (w 0x39ac1df8873021e 0x71c00e88a706f6 0x18f20a5c2e700fa 0x52c4e5867d1c0a)) (q (w 0x52e173801d1af6 0x1a7c01e835b0d89 0x8c0e188ef14aa 0x22d44df892900ee) (w 0x1f243cd85fd1b5a 0x71c453867d15fa 0x240c00e82e700fa 0x9ec51c403d8296))) (q (q (w 0x74173867d007a 0x29540ba403d9396 0x266c4e789bd02eb 0x24b477e83090e6a) (w 0x22e444483ad80ee 0x23f470982cd14be 0x1f40e3801d114e 0xeb415742cd9396)) (q (w 0x137e1208a68875b 0x1034444816f075a 0x396c70281f11172 0x1f40e388a711fa) (w 0x272c1f5801d05ce 0x74201ec2cd007a 0x1a7c30f40238046 0x43c4d5877302fe))))))) (q (q (q (q (q (q (w 0x17f482f81f310e6 0x229c33e81f11e7e 0x52c481801d038e 0x286403e842b06f6) (w 0x8c45c803d05ce 0x229c5448a5483a3 0x66447742cd82de 0x53444483f9059a)) (q (w 0x8c45c81d11422 0xf400e814b11fa 0x24a45458e288047 0x23fc73589030f36) (w 0x22141bd88fb0046 0xf603e801d085e 0xfac203900d1729 0x23f401188ff0866))) (q (q (w 0x1a745cc414b807a 0x12c70f8f53029b 0x180c543847f1742 0x2e946ba86711206) (w 0x203419688fb0792 0x23fc3e28a670f06 0xb7c21681f111fa 0xf4709814b056a)) (q (w 0xf6011807d051e 0x16546af86811015 0x22243ec904903b2 0x24ac18181e90802) (w 0xa3c25d87a30e9e 0x1e6c38f85df038e 0x28ba0a5c01d114e 0x46c08a830302fa)))) (q (q (q (w 0xd8c1af81c111de 0xabc0f980770dd2 0x18ec120826f0556 0x11f4298860d0296) (w 0x29cc55d86c50ad6 0x26fc0e3869f027e 0x1e6c38f89290f92 0x7445387c514ce)) (q (w 0x52e219837b11fe 0x21cc03b810f0df1 0x240c1df83bd0c4a 0x7445384330296) (w 0x3624481414b838e 0x52c1f58e0514e6 0x23fc03e88fd0bba 0x2a1c0118ba5007a))) (q (q (w 0x2d8422485f68297 0x30ec020807b15be 0x308c473811f0fb6 0x11ec2778a870bba) (w 0x19c442c8d5f0bfa 0x20340a582b505ca 0x229c3e48783137e 0x23fc03e81c7003a)) (q (w 0xf60118ba5007a 0x80c38a85cf1505 0x39a41b2838906fe 0x1c443a68a550612) (w 0x21cc42c86d100f6 0x23bc44481d903b6 0x1be456c817b02ee 0x74453880b12c2))))) (q (q (q (q (w 0x1f244df88b9038e 0x1f14533879b0e3e 0x1c0a03dc8fd11fe 0x5bc0ba88b90612) (w 0x43c43989891112 0x1f54392883100f6 0x10543e486ff0f06 0x23f447f801d114e)) (q (w 0x8c01e828f1172 0xb6c146402380fa 0x20e42998ec0807b 0x1ee7a98b9516d6) (w 0x404203ec35b16ad 0x6aa0a5cb370042 0x301a0bacbdd030a 0x6661f98aa70d9a))) (q (q (w 0x70a0e8c1d316ad 0x1e6439e8427189e 0xb360ee8bf6851b 0xdfe043817d0381) (w 0xe26439810f1015 0x7421d6c97b1189 0x246421341d185a6 0x11740e744018382)) (q (w 0x30ca215c51b0ad2 0x7ac103442d8a22 0x81e56181be83d7 0x216447f8aad1171) (w 0x5fc103442f9192 0x11760978f24840f 0x11ee3c1878f161d 0x13be46f8fbd208d)))) (q (q (q (w 0x144637f80910df9 0x10542778533858a 0x23c044870c8ab7 0x16340238f008113) (w 0xcc465c8089053e 0xd8c1af870901a2 0x22b469c89130746 0x1e6c38f84ef0ab6)) (q (w 0x105423d87df1352 0xa7c02381c08113 0x32e465f8f011e52 0x22641b180d10662) (w 0x1c2438f89a9137e 0x1e6c3ef87c908f6 0x244c456828f1a72 0x146a047c4150746))) (q (q (w 0x26c0058c210bba 0x27442338931012e 0x2b747fc88792022 0x30ec083810f11ce) (w 0x1f244df88ad0df2 0x3c0419887148ab7 0xa54042836306be 0xadc53a82bd0ab6)) (q (w 0x1e6c23d87090e3e 0x10541d18913115a 0x2744473455b811e 0x70c7b881be8b47) (w 0xcc419d87c28b67 0x178c23a86c28677 0x10474545f18c0a 0x2b0450a85990b3e)))))) (q (q (q (q (q (w 0x166627f85710ada 0x135c2cf8d810f95 0x3b1a2bdcac10af6 0x26c40df45f79ce2) (w 0x16141c941bf86c2 0xa3c54e46058296 0x108c1128c3c8c4b 0x18f63cc8725084a)) (q (w 0x2722340c7fb0c1d 0xdec5b546b980e2 0x3a7c10087188d9b 0x1c0e08f8b3106ca) (w 0x279a3b2c84312d9 0x1f7c4d48a351e9e 0x1dc62e7890c8ecf 0xf523b9c6e50bb9))) (q (q (w 0xc5444b47a387d6 0x3ee07d8ce68f97 0xdca242c4851739 0x15923f0c1250646) (w 0x34e414c4825824e 0x225a415c8ad112e 0x24029468f8d1e 0x210e00e8aa280a7)) (q (w 0x172a0a3c99d028d 0xf244b945cb80ca 0x52c5e38adc910b 0x22040858efc910f) (w 0xf3c14d410b9162 0x70444ac425079f 0x1bfc4df87990ec6 0x74c4584899a086)))) (q (q (q (w 0x1f2c45848b5803a 0x2bec42788b5003a 0xe723e5c4ad1966 0x1b14327857512fe) (w 0x17f434f867b0d86 0x20142fa88d311ce 0xae415f81f315aa 0xa6c51a82b50586)) (q (w 0x741aa870f00ee 0x1d8c44b824b14aa 0x1e0c41888210dfe 0x177447e84ad1966) (w 0x1b7215cc7cb14aa 0x6c00b88e70a42 0x1c644028bc31092 0x28d465f81f302de))) (q (q (w 0x2bec01f807712da 0xc3427086ff0ec6 0xfcc5108a57060a 0x7415c885110ba) (w 0x1774659889715f6 0x1ba43e584ad14aa 0x70c083891e8037 0x27c3e489bf12de)) (q (w 0x295400e800900ee 0x1ba4387801b15f6 0x154387401b8dca 0x746f8810a80ab) (w 0x223c0ea885e8217 0x212c08588cf117e 0x1dc04b809f112e 0x742d881370036))))) (q (q (q (q (w 0x379c1d38efa8217 0x42e085870e83ab 0x26fc0838bfb0385 0x1c3c3e48077123e) (w 0x295400e8009000a 0x1dc04b87d08573 0x1e7c0f984e1057f 0x1d8c61886dd0042)) (q (w 0x295425686e50dfe 0x42c50682b9112e 0x36a200dc6e90036 0xebc48740218e62) (w 0x42e45588cd117a 0x23fc42c82c711f5 0x59c6768c99112e 0x71c5068bfb18e6))) (q (q (w 0x341400d813b114e 0x11cc00484831a2a 0x30b43878097000a 0x1b742918a548277) (w 0x24542db8c310012 0x25c256813b18e6 0x4ee0e3870f009a 0x6b421c840f19d9)) (q (w 0xae448b8bdc8573 0x1bfc3b18b6d056a 0x245437490030dca 0x240028bfb18e6) (w 0x25c03b8a0d112e 0x4ec0e3870f009a 0x18ec482404d8036 0x28f424d81fd0277)))) (q (q (q (w 0xa4400b871b0f5e 0x28d42f389048573 0x1be40e080cf0572 0x1fbc3e489bf032e) (w 0x2db43e28a670f36 0x344a0cbc6ff0ec6 0xae604b82bf0aba 0x193c2fe84b7032d)) (q (w 0x19ec33e8449088e 0xad415c84db14b6 0x204c37f876316da 0x143437286e90bba) (w 0xfc002859109a2 0x1dc50688970036 0x12b452a804d0e1e 0x28044888564832f))) (q (q (w 0x1d8c5b682b50572 0x252c3e486ff137e 0x65c37486e50b4e 0x283444b801b095a) (w 0x65e026870f00ee 0x1f244df8c3b114d 0x13438782b980ee 0x6e00d819711ce)) (q (w 0x6a026c11f0df1 0xc2c1b2401b80aa 0x65e17f80ee80ab 0xafe3838b2f13c9) (w 0x37dc31b8271049d 0x334444b424f8926 0xe761088da084e3 0x2b5224dc6e11909))))))))) (q (q (q (q (q (q (q (q (w 0x27466e44ad9606 0xbfc35e45218422 0xff41cb87148a47 0x1e3c65b883916ae) (w 0x3c0438a455d8f06 0xf5402383d68aeb 0x27f41ac880a8b63 0x1b7654688cc8c77)) (q (w 0x5a229ac53501dd 0x39420b4c3c117ea 0x320c3e446e1820e 0x4014456470f889e) (w 0x1f2e3c288968e63 0x10023e8c9670f09 0x261c58b481380ee 0x7cc1af48498fe2))) (q (q (w 0x90421982ab06f6 0x1e243f883db07d6 0x135a1edc3090ef6 0x22c2229c08d08a6) (w 0x48a26bc8c702fe 0x25a4492808d0e22 0x1bf437f412386fe 0xb6c16c896e8f13)) (q (w 0x4ac01789f88fe3 0x214657989029097 0xc2454487fd0e5d 0xfd4124897c8ffb) (w 0x1bfc54489f10ec6 0x22d600e88a70dbe 0x229c45a83f71511 0x9244c243f7803a)))) (q (q (q (w 0x1c941eb8a690486 0x16bc44443d78dfe 0x28fc01148b595e6 0x2ff41bd84f0922f) (w 0x43c37388b9122e 0x229c0e380650046 0x1f8a278c873003a 0x2eca3f1c1c716a6)) (q (w 0x23fa48cc4311772 0x22e4041891d8cfa 0x8ec1de8843080e 0x10e447e81ed112e) (w 0x13c400e88a7038e 0x3ca40f4491f8fc6 0x2eec58486fe925b 0x25460e384389293))) (q (q (w 0x2ff45c68bbb0531 0x1f4c45c4299803a 0xdec11d822f0532 0x43c3f1891f12a2) (w 0x21cc00e88a7038e 0x69a117c4f1112e 0x8ee206806312e2 0x2f4373827d07d1)) (q (w 0x3e47b1831b016e 0x10344cf823b0016 0x2de17582f103e2 0x17e46c188170c59) (w 0xd8c0f98bbb08da 0x7437486ff0efa 0x21cc481838d021e 0x7c45ea80b7150e))))) (q (q (q (q (w 0xbac178889705ee 0x23fc04188fc816f 0x104c5fe8a3f1172 0x43c20680b71172) (w 0xbdc17882eb03e2 0x7445381c7045e 0x194278889710e6 0x8be38887a8816f)) (q (w 0x2a05bc0b718e5 0x3c045ce427d80a6 0x4140d1881c8533 0x5240af819f02ce) (w 0x260c01a83bb07ca 0x67e0e380b705e2 0x67c66f8fd1016d 0xe36095883c8347))) (q (q (w 0xe3400581870475 0x71c6dd83b501fa 0x8ee05b81a305d6 0x60c0f8831b0ea1) (w 0xbac0cf80b70476 0x5040ce423b8346 0x69c0748353176e 0x2f42c2817501ba)) (q (w 0xf940b180370172 0x67205ec0fd024e 0x2edc1a940dd95c2 0x16140c480dd0656) (w 0x18c0b181a70362 0xe3405e800b00a6 0x7c400e83b501fa 0x67c0e380b70476)))) (q (q (q (w 0xbac5d981a305d6 0xd8a029c19f0346 0x2f60fe82bf020e 0x2dc0e3898306dd) (w 0x7c466b80b681bb 0x10143108888833f 0x14c00e88a7033e 0x23f20cfc0dd07d6)) (q (w 0x229c04181a3947e 0x245c44b88b9003a 0x335c0f8419f833e 0x294c52a8a028477) (w 0xafe47f888911fa 0x8ea0cfc19f11fd 0x37405b819f080a 0x8ec06e828919ca))) (q (q (w 0xed45da40dd816e 0x3720cfc0b701ba 0x28fc15f423b8c92 0x22e40b783f91512) (w 0x67c00e88a71112 0x8ec172889700a6 0x71c06e83b51ab6 0x3b7414c4053816e)) (q (w 0x90c0fa81fb0e2a 0x1d8c14d829d0492 0x14c38040dd8dfe 0xc40f8419f816e) (w 0x9f2018c12b19da 0x14c48a80b7024e 0x92667589148477 0xc47cf82830fa5)))))) (q (q (q (q (q (w 0x57c11b843084fb 0x36d42b142378776 0x8dc0f8807308b6 0x9f411d800b01d6) (w 0x71c0d581b1009e 0x67c0298915016e 0x9f61dd8742809f 0x14c48a804f19be)) (q (w 0x57a14cc1c7016e 0xc411d82990492 0x2dc0e3804f081e 0x13e0cf8053122a) (w 0x121a14cc9971229 0x103c018823b0492 0x14c48a80b7038e 0x287422342bf833e))) (q (q (w 0x24c40b08033003e 0xa64095803100e6 0x13c15f81ab0362 0x14c48a80b7038e) (w 0x4ac6a14033833e 0x3c1c676404f8b06 0xa645408249086e 0x2f742dc804f0476)) (q (w 0x14c48a80b7038e 0x159a027c033033e 0xea14cc5830906 0x2dc0e3829904fa) (w 0x10da13ec23b00a6 0x9f40af82998492 0x2dc029819f0476 0x252c0ce42bf838e)))) (q (q (q (w 0x1c1c44b83f711f6 0x267c47f87f11172 0x15ac1bd804f03e2 0xefc4818583188e) (w 0x24c426581a702d6 0x92448a803302c2 0x57c1dd82bf1b6e 0x2dc0e3823b04fa)) (q (w 0x209a019c053033e 0x357c095800708d2 0xa0c17681a71f3e 0x67c018840f009e) (w 0xcc0298915038e 0xc42078437016e 0x71c48a819f0066 0x10e2018c053016e))) (q (q (w 0x14c05b81c70532 0xce0cf8db9033e 0x1222027c463088d 0x5240b38567003e) (w 0x71c2c283bf1802 0x245405b803101e6 0x4ac11d401f80a6 0x12bc0f84149816e)) (q (w 0x1aa41fa833c8477 0x3743cd83810602 0x67c11d42499172 0x8ee05b8053122a) (w 0xad442c807f0491 0x7445384391206 0x2be401880f1003e 0xe6c44b8053122a))))) (q (q (q (q (w 0x7e0e380b70476 0x36a41588c5f0015 0x86c4da88970fe2 0x2cc0a5846911f6) (w 0x744538d5f015e 0xeec0f8856710b2 0x2454019819f01e6 0xc400f815700a6)) (q (w 0x22e200fc149016e 0x133a018c8fd0eca 0x282c572403389b2 0x332c5958bdc80a7) (w 0x1ca2057c01f0f1a 0x24c403880c10b4a 0x1e3401781c71996 0x17b2059c01f12de))) (q (q (w 0x27b40d680fd0dd2 0x24c403880c90166 0xbc66580af038e 0x2be00f878d12de) (w 0x111c0f884651445 0x302059c07100de 0x3fc05980b798be 0x2bc425816102ce)) (q (w 0x332c4b7812b005e 0x2be00f81c70f1a 0x25bc0e3802f016d 0x2de00f878d003e) (w 0x2ca078c01f0f19 0x212c0b3816101fe 0x3c4095896f005e 0x332c00f81c7016e)))) (q (q (q (w 0x19040d840b3803e 0x7c407e8103071a 0x1614095864505ea 0x1c40e3802f0192) (w 0x2cc4b78ccb1262 0xa1433340b7803e 0x2dc51f84b5099e 0x1439481bb047a)) (q (w 0x26c06480af000e 0x1c40e3802f0182 0x7c4b78ccb1262 0x26e00f878d0166) (w 0x2be158893d0565 0x29ca059c41d1191 0x62447e81ad07d6 0x332c0e380630dca))) (q (q (w 0x6142d340b792de 0x54c4e0412b8a32 0x19ec47f80b71206 0x21bc2f684110512) (w 0x16fc2db81ad01fa 0x4ac00580630312 0x1e3404d81c714aa 0x4ae00f896f1996)) (q (w 0xcdc20e80dd112d 0x90437b8bfd0d9e 0x2f4441881b50366 0xfcc184878313fa) (w 0x25bc45c8ccb1192 0x52604d800b003e 0x229c09685a11c71 0x1e342dc85a90292))))))) (q (q (q (q (q (q (w 0x624095801b167a 0x7c665809b0016 0x2f744988d768293 0x16e40a4812701e6) (w 0x25bc665878d0256 0x27ec223412b803e 0x6b407e85ec8293 0x5220a9c0630b7e)) (q (w 0x18c02c84a70b6e 0x25bc665878d038e 0xdc22d4149803e 0x3920abc5b917ba) (w 0x13b40ab81ab0682 0x52400580f30a32 0x332c3c6809b038e 0x4ac4cb801f12de))) (q (q (w 0x4ae04d801f1996 0x2ff20a4c3f315e5 0x12f20abca890832 0x1a9c3c7880d1062) (w 0x1e1c3c184e90d52 0x1614481856b070e 0x67e1f9801f0f1a 0x1c520d9c50f0ac1)) (q (w 0x1ab434d41bb85a2 0x8ee00f896e8437 0x8f61bd8e0b1389 0x38aa124c09d112d) (w 0x9f604e8a851b8a 0xacc726864b1489 0x8ec04e84e10562 0x9f447f89e503e6)))) (q (q (q (w 0x27427084e30892 0x240c11d879b0fde 0x29c454e427d91f6 0xa6405e88a68533) (w 0xdec315867d11fe 0x33a40b180350172 0x71c5fd812701e6 0x1bfc3be8ccb0136)) (q (w 0x240c11d879b0fde 0x2e644b801f11f6 0x27ac05ec51b0ac9 0x58c453837b03fa) (w 0x71c09380f30532 0x2a7214cc8970136 0x3a34453812d069a 0x20cc06288fd056a))) (q (q (w 0x2e414c800b00c6 0x1d8c3be827d112e 0x71c35086ff1336 0x22e4665823b0136) (w 0x7c47d812b11de 0x3e6c22d800a8173 0x332c05c8441006e 0x8ec04d801f038e)) (q (w 0x9f61f98a568173 0x148c54e429991fa 0x23bc45c88c90136 0x18400581270256) (w 0x160c2bf84470476 0x2e4350899b0136 0x17f448e42bf803e 0x26d44f285e7056a))))) (q (q (q (q (w 0x255461080770892 0xbb60fe879b0fde 0x23f47468fc11469 0xafc45381fd05da) (w 0x71c44b86ff0ec6 0x111c03888fb1172 0x332c11d85830afe 0xafe05c801f1206)) (q (w 0xd3c18e8a0711fd 0xba43f8805703e2 0x23f42ec848d006a 0x249c06080c50282) (w 0x2c15f809d1982 0x4ac04d81c700c2 0x1c448188fb0ad6 0x8ec2c1857f088e))) (q (q (w 0x1e3400f80b91996 0xfcc4644057803e 0x50634f86f50173 0x8ee54284430dc5) (w 0x116c6de83290479 0x332c0e38441006e 0x8f61bd801f12de 0x2eac27b80e7114d)) (q (w 0x38a411e84711602 0x3c404d823b11fe 0x1a7c3508a331042 0x1e0c41881410c9e) (w 0x4ac481805711f6 0x23fa073c01f1172 0x15ac2c18947150a 0x1a7c0a0864f01ce)))) (q (q (q (w 0x20c448188b901e2 0x39e00f88fb0f06 0x35d20e7c127039d 0x198447f87070166) (w 0x203425484cf0c9e 0x23f2059c9030f06 0x15ac49880b3034a 0x18c47d87c90faa)) (q (w 0x54a059c01f12de 0x8ee06480c1045a 0x8f62b384710906 0x71c2be84f70166) (w 0x4ac47788b9033a 0x73c005806311b2 0x332c04d805701e2 0x2ce00f896f01ce))) (q (q (w 0x286c03b89b5112d 0x51406480c1056a 0x2e7215fc06301fa 0x23bc27b859f09a6) (w 0x2c02176c7c90faa 0x30401b82ed02a2 0xafc0d4816b045a 0x2cc083812d114e)) (q (w 0x236447d800b00c6 0x332c04d81c712de 0x73c095819d003e 0x15e02b80f101ce) (w 0x2a5c47f869d16e1 0xd401b81f11e6a 0x25c4198f9b11fa 0x25bc665878d038e)))))) (q (q (q (q (q (w 0x49c05e40978b52 0x67427580970016 0x7c3c685850136 0x58c5838ab88167) (w 0x161409380f313ee 0x1ac41dc89c0817b 0x20cc04b806118a6 0x2ccc7af80bd0016)) (q (w 0x25bc665809b0272 0x7c0e3878d0b0a 0x2ff445340978166 0x1b6c083812d06f6) (w 0x1d7c22d8b731496 0x2af45aa8441006e 0x332c04d80b3012e 0x71c3c6858512de))) (q (q (w 0x368c4c64097803e 0x229c5fe837b16ca 0x26c5258107025a 0x35dc52440b38b0a) (w 0x49c07989f70afa 0x25bc665809b0166 0x2ce00f878d0b0a 0x159422380eb1f45)) (q (w 0x2f609380f313ee 0x159c29c84491a05 0xd3c2f640e78aca 0x53c0a289c1018e) (w 0x173c3cd87ef01ce 0x20cc7cd80c511fa 0x2f40058bfb00c6 0x332c04d80b30272)))) (q (q (q (w 0x1e342c288fb12de 0x7c0e388b9012e 0x111a059c12b00ae 0x362c14280ff1faa) (w 0x17b40a981f10362 0x3e6c0628035006e 0x71c0058bfb00c6 0x39e4b78ccb0f1a)) (q (w 0x3c6093842b0179 0x16fc2f6822d0189 0x229a09cc063018e 0x8f40e3812d057e) (w 0x2c07380630272 0x25c05984eb01e2 0x25bc665812b0136 0x1e342c288fb1172))) (q (q (w 0x15e02b801f038e 0x1c8204bc0630475 0x200447e864d0bd6 0x31405589bb078a) (w 0xd1c0f885ed04f6 0x13dc07580ed034e 0x15942b38163006a 0x15c04d81c719d2)) (q (w 0x23bc07981270012 0x2ce00f88d90256 0x240c2b5837b0f0d 0x7c0cf88c881cf) (w 0x23fc1748a0081e3 0x23643c288a701e2 0x37480e40f19296 0xfcc4108d2b0d86))))) (q (q (q (q (w 0x1e0c15a827707ea 0x31455d813f15e6 0x39c07888970156 0x15ac2c289030d3e) (w 0x130c4a5819d0166 0x22e425b80710992 0x26c00f81c7088e 0x49c004813d0256)) (q (w 0x2ae2d4805713ee 0x1422059c5831aed 0x16742cf86370a5a 0x1f2435087d514ce) (w 0x12d424984cf0c9e 0x242ef8a3f11fa 0x2364477816b0196 0x1a844de814081bb))) (q (q (w 0x2852073c01f0c9e 0x2a2445340f19d4a 0x3c444b89bb029f 0x37407384cf091a) (w 0x240c2b488d90892 0x31d41f588b911de 0x16140b580eb01d2 0x1c405e81a90362)) (q (w 0x152c05984470156 0x49c095801f038e 0x25bc079805713ee 0x2ae00f8ccb003e) (w 0x214449d89e1029d 0xfcc2d488ef02fe 0x4ac0a5819d1172 0x7c46440b380ae)))) (q (q (q (w 0x1492059c0b3017b 0x41c0d8856501fe 0x71c544815707d6 0x22e445380bd02fe) (w 0x26c055800b00c6 0x23bc059896f1996 0x4e205ec01f0256 0x3fc0b180c7068e)) (q (w 0x71c09685650a4a 0x2c4b78ccb0256 0x2cc00f809b0156 0x2b3c0d940bd817a) (w 0x3c6174889681bb 0x193c81b813994ca 0x58c06e8447099e 0x7c4249834f068e))) (q (q (w 0xd401b828111fa 0xfac06080c5147e 0x14dc063816b045a 0x23bc45c81c70352) (w 0x15c0a588d90256 0x26c055800b00c6 0x2cc00f896f1996 0x51404b40bd817a)) (q (w 0x2ac005812b038e 0x2f4059896f0136 0x59a04bc01f1996 0x31e01a80c9046a) (w 0x17b41448aab0189 0x118c22380c703e2 0x15c0e380970ace 0x26c055800b00c6)))))))) (q (q (q (q (q (q (w 0x3fc07e80b312de 0x25e00f8ccb017a 0x7c422382851f4d 0x3040628035006e) (w 0x3fc04b831f045a 0x18c05980bd01fa 0x71c665896f0016 0x2ac095809b003e)) (q (w 0x6c41168546812f 0x25bc66581c7063e 0x67405c8af28167 0x2cc2d48c471296) (w 0x4ac45c858300ae 0x2c03185851206 0x25bc665809b0156 0x1e2a059c01f012e))) (q (q (w 0x54c5c040bd8b52 0x71c35089bd017a 0x1ffa05ec96f1996 0x2e0447e864f056a) (w 0x2f40ce8a3f099e 0x25411688d9112e 0x22e403b8bfb00b2 0x160c223812b11de)) (q (w 0x18c2c289030afe 0x332c04d80ab0016 0xfac00f809712de 0x4e433340598166) (w 0x5ac26784930c9e 0x28fc2df853711fa 0x332c03188ef033a 0x37600f88d912de)))) (q (q (q (w 0x332c0318537099d 0x68405e413992de 0xa0406e80e70272 0x274406080c502aa) (w 0x18c05983eb00b2 0x22e400584471206 0x160c2c28ccb12de 0x71c05580970afe)) (q (w 0x15c095809b003e 0x2a1c02bc01f0f1a 0x23ec15f80c680b3 0x3f420481a6812f) (w 0x1dc2498a148157 0x1842a1844911b2 0x23bc2dd882711fa 0x34cc374812d0dce))) (q (q (w 0x96c0d681a701fe 0x102c4d9800b030e 0x26c0e381ef00de 0x25bc665878d00ae) (w 0x89c06440b3803e 0x15c0558d33025a 0x349205ec035038e 0x1b9c47e40c185ea)) (q (w 0x30447f80c794e6 0x71c2c289311206 0x2cc0f8803500b2 0x15c1f5896f0f1a) (w 0x240a064c01f1996 0x23fc02c80c71562 0x7c43c680350182 0x71c665896f0166))))) (q (q (q (q (w 0x305a060c057003e 0x1adc06040c7825a 0x2ffa060c059088a 0x1e344ca86b701fe) (w 0x16a442840dd9996 0xd40e38bff02d2 0x25a073c96f0f1a 0x3fc22388a708c6)) (q (w 0x32406080c701ce 0x2cc0f880bd07d6 0x2ac4b780590012 0x15c3c68ccb030e) (w 0xc8204bc01f038e 0x1aec34f80b7102e 0x2de00f88ff00b2 0x2dc48183c11e2d))) (q (q (w 0x25c01c87831042 0x39c07f8105088e 0x32406380c101ba 0x1644b780bd07d6) (w 0x61c05581f10012 0x15c00f878d1996 0xd47ce80b3038e 0x71c0c380ab03e2)) (q (w 0x25bc665878d00ae 0xf9201cc0b3003e 0x2ac0f88035209a 0x71c01c800b0306) (w 0x332c3c680570136 0xe6059801f12de 0x111c0f8831b0859 0x49c0798d77006a)))) (q (q (q (w 0x2c498845b0306 0x2cc01c806300e2 0x71c3c68ccb12de 0x7e02b809b003e) (w 0x26d201ac2c50f11 0x14433d4039953e 0x16608f896080af 0x25e3a2874708b1)) (q (w 0x1df403b842906c9 0x202a04dc6ff0df2 0x544a140b382f2 0x1240de40b78026) (w 0xd2c5914049808e 0xb7444b40bd9f22 0x31e12a88968183 0x210438e8395154d))) (q (q (w 0x1ccc25d878f0f4a 0x4443e7892518c2 0x1e3c48082068193 0x2494064873307de) (w 0x32608888c90f1a 0x225a06ec861112d 0xfcc4cc40e79a4e 0x49e15a8426820b)) (q (w 0x238a095c20b112d 0x4b647c890f0896 0x23ba09cc0490381 0x14f42a04145899a) (w 0x1bc5838f650eee 0x5465c788d8829f 0x7aa0a9ccc7112d 0x225a0aac01d05b2)))))) (q (q (q (q (w 0x1c643a74167906a 0x23ba0bcc20302d3 0x5ec5ce419d925e 0x80c3a68711010e) (w 0xc2473483650716 0x1caa0cfc6ff0efa 0x5c452641a18772 0x73e58c8e0e8367)) (q (w 0x17f4364893713d5 0x1e0c3c7819883d7 0x22920ccc7c51336 0x1f6a101c8ab0896) (w 0x1f244df88a7033a 0x1f6c830420791ce 0x89e05787848417 0x23f4116c3f300f5))) (q (q (w 0xecc79b423591fe 0x22ac11688ac8477 0x12fa116c89f113a 0x6145e6423d8d56) (w 0x95628e8323024a 0x30ea12dcf091255 0xadc31e42779f1e 0x175438d87e884f7)) (q (w 0xb7665b8cb8857f 0x225a176c71b1271 0x3a407242af855e 0xa7c474829c81cb) (w 0xbd604188f281d3 0x89e10887d1044d 0x202c0e0810700ee 0x67418ec7c9137e)))) (q (q (q (w 0x240c1d788a6863f 0x1e6446488b90653 0x174a18fc31f0dfe 0x123c0a08697200e) (w 0x13fc0bf81a50b3e 0x239c47788b91206 0x19ac2ef831f003e 0x1a844de89cf1336)) (q (w 0x225c0ce858c8283 0x1a5a19bc1410657 0x47438d87e90ba2 0x140436581a5092a) (w 0x239c45c890309fe 0x273c2ef8337003e 0x1f243e389bf0d42 0x5064778141112e))) (q (w 0xd8a18fc31f0655 0x1c441f984211812 0x99c04388c9138a 0x5fc453811f173a) (w 0x273c28086ff0efa 0x1f243e389bf0d42 0x195c01f11ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(6,136903090692231),(7,1080966727188471920),(13,14698537099),(14,1581239),(15,1761313),(16,8892226959921221329035),(17,15705055407),(18,963884132261617799),(19,8597025012095827361942),(21,113811735502881),(22,8634008573885799587975),(24,1053944570607689742),(25,71334740857013389673750668),(26,508942495175147534),(28,58337459918857551714050062),(30,8707705472140105195665),(36,58830448975883),(38,47832447057934),(39,1040449725651321031),(40,1941675),(41,1085464275340427320),(42,11437499269896189689875),(43,16174678187),(44,409875398806396960),(46,9187564034427402395801),(48,113813211979915),(50,10470228001),(51,1080969475833340048),(52,1121499123834839191),(54,981884784526180375),(58,108203325485551235583762470),(61,36271980955053267146473504),(62,2398324453952643661847),(64,4362469405),(65,508965585724825647),(68,614090803521155609590000640032),(71,614090803521047484716036775968),(73,23575750664013640577925126),(75,30830707804499984368852998),(76,981890282352754721),(77,579412159893152001696259637270),(81,66497856833785376934101137),(83,50031738748942),(84,117659959230615),(85,56523960509000859153277068),(87,833264898855452814),(88,71335294362919492103053487),(89,50029926727699),(91,517972787932028935),(92,12885401659),(94,1121528813870317749),(95,7084342435913606955041),(96,132503030833198),(99,102815948431406),(100,3894599005179335985050534275407897),(102,59379802447931),(109,7464223873909382567510261274902572),(110,132506654679086),(112,343),(114,4462605538000145325473053375889555),(115,1121523314097201198),(116,747788327911460495553596801038),(120,132503030603822),(125,4462657536921223530864991035064458),(128,1085473625619161248),(129,55315034689386229911437448),(130,292766415063351321),(133,792356587177400502835592642592),(137,113812741292054),(140,11437373171306787553299),(145,5800994477726347653479185850236946),(147,1441249191900151840),(149,9150666051479267237934),(150,74962034874231481420374103),(154,1080943082922696719),(155,12282200097),(156,10552019549200209526795),(157,109416420787237731149889578),(159,66528171884636),(160,614091105789558050095920734287),(161,477898052143236709364678213654),(162,981847946591658006),(163,869293695874343065),(164,544998783004975163),(165,127008090284239),(166,911199131667600883336635883628),(167,616566985867926131068355354738),(168,927798153993445398),(169,1085462629361762350),(170,1058472369222705325),(171,34759015656392787813941270),(179,136905372278830),(180,162179173138438),(185,1040455770481967273),(186,66196068168295132548989075),(188,30829305680793252013359110),(192,27202970889757340920266758),(200,75264266383184935540662386),(201,981897980947316763),(202,3383607),(203,7748326147773932134451),(204,34760528316430630261211168),(206,14631256091),(207,20106906165914918995887324693736341510),(208,75263602079690012673384598),(209,933994),(210,12765628834200420999227),(217,3394610782210772672534),(221,14315182343694122885164),(222,58830449360938),(223,2066283061724913549334),(224,157232310468622),(225,157232310435854),(226,157231907782670),(229,579425458704555253046377447483),(231,614090803558139171936910303347),(232,62126769504273),(234,9187523502031762809013),(240,91281500304216125042147366),(243,6863017558368448749683),(244,222104838832168),(245,576916632556178036795283791910),(251,31131758528153741401669642),(252,74962256307210263055564860),(257,70730204047590304023961654),(259,981902378994679840),(261,57494912166266088324436146942078353434),(266,9150666051479267647654),(267,8523413684433464967302),(269,9187514493733734596722),(273,891425031574052344718489616454),(275,1040432130981806222),(278,4868357718850088809734723967828000),(279,179771359182854),(280,126455515504777),(281,113259563843727),(282,72544182793598878362329120),(283,58337607533373880695701652),(285,9187518980838405824665),(286,2434171436923296900330440819662900),(287,8892371075658583056529),(292,113809185431598),(295,60149737269758787654810196241998233606),(298,8080498149338524049522),(299,932341891634405515),(301,6287799533827022899667315317899304),(306,7261682063566002567025611843829807),(307,1288072925882269703),(312,8633913987295756763182),(315,3209985700643714891790),(317,71946777627503729082699564317621436448),(318,481920898216353818),(319,136354006147224),(323,916150590515426508145647042576),(326,130872677081342682534772758),(332,1053878050892406810),(340,100065758937114),(342,792729752825872427),(343,96768432914478),(348,100065155407904),(351,4206335084793312657414),(355,508963386433069073),(358,1121502421899747473),(359,3947895998187363844113),(362,33851841631294956146851856),(363,33852284366665173325643792),(366,117277610963797496387985440),(374,4169342506458975125510),(377,132504910045357),(378,70730203736828183960805423),(380,7084382987553988771984),(381,1121499123901980838),(393,34456525915544701768908806),(394,35737282281489),(395,1080992568060788778),(396,100617462112370),(398,1040432130980839450),(399,74961924193759347010560032),(400,113648177709826069652488308),(401,100617327632498),(402,56826191963904516446953612),(403,819754100241612915),(404,11807033199941621604384),(405,5030513005690588189292144540106785),(409,299615645646305169030603210792),(412,1441187618846343197),(413,517963990765641781),(436,6789226010846232313882),(437,103371201177185291808202822),(438,9150449853955188408377),(442,63145794026134200302842725932959539257),(447,1288079526508888075),(452,83566574960666),(457,74962256293718162583183475),(462,9187564043223428407471),(463,36269877760486248263516184),(464,36270136028414079079350296),(465,9150666030035837517881),(468,594282250333222840224126910603),(469,544998782937825309),(470,579421832738861276574572347418),(471,11806461178467112640544),(481,75264192533143952200892568),(487,91276150149420264703877134),(489,8783244019498880289936320820887575),(491,18136064257743956060880902),(493,1059735010793124028277760385050),(494,792356586586645258786186911776),(497,940871004106088858559850184732),(511,1035913683047817277),(512,2398328957551801221134),(525,19647221496230696597069850),(527,4685452039657519251372295651008530),(528,35738154893360),(529,1441187618913452064),(530,1441187618913386528),(531,1441187618644951072),(534,64987621918987124745617555),(535,131954281758864),(543,220457719136328),(549,517972787127312463),(552,1288072927291588630),(553,1504258905692782599),(558,8523382168583600005267),(560,6863013050369298194547),(565,3357600187830268854294),(573,614090802119094909275252056096),(575,13356523701934580719690),(576,108206498447123605403295782),(578,8855364958479628582934),(580,128102769434758),(581,569517102945257196904988704902),(586,1558295504352829451),(589,517972787999858726),(597,69521277867660214989611040),(598,1121528813870317743),(600,75264524655616365983866994),(607,297139765530791377438882824240),(614,517963990832963606),(619,981890284365807643),(623,94012271190042),(631,5030631855191235327246594361122848),(633,378345254753468432),(636,27506272503542194532073478),(637,517967839459205205),(640,104584702257691367991533587),(645,1010262439420710375717817466898),(648,355820107911782432),(650,117112149532786),(651,1085468127255666827),(655,981902380739747955),(656,8892371088853662294161),(659,981902380672106611),(660,581901641567992283501677453446),(665,508950192964624416),(666,4422102624257213091369524367876211),(669,58337570698430879232106642),(674,465519862336850895076083253388),(679,129660504260980009196535822),(680,1540279456911474758),(681,129206509232267),(682,846825948315481241548315213846),(683,1540278906820018198),(684,1711431637256331309),(685,614090802672497257325397401632),(686,1747463180235702304),(698,2029376059480614297610),(699,1053955568677117978),(700,1058442681200550027),(701,31608697295079588116064290290408068527680766754822),(702,8486470663288824971398),(708,1121523314298642585),(709,8523413693780991590577),(710,43433863675930),(711,1693419988063158360),(715,111829881506892948152139803),(716,57491565274013368737156950738342133766),(717,12765664863547799822362),(719,1558295504352788506),(721,127007485706326),(728,1414163272303001611),(729,14943150779229098213398),(734,14832844956),(735,66496713050082214595928203),(736,34760011924705551143452694),(737,481935193209544730),(738,1612416773058781282),(739,842273747645841542),(740,15090724729618744590346),(741,8043645207331847995452),(747,14832845001),(749,15436898419),(750,15705333875),(760,113652235457531251960594505),(763,6863017558367844589683),(770,72544072590571531473723507),(771,12618036865563303231567),(772,1581110),(773,69823804979453883109982376),(776,9187564043223428407410),(777,15053083657681976754216),(779,132506856513737),(782,9187496482082192269426),(783,933978),(785,1085481321395208337),(786,8486326530504804843567),(787,1859771),(792,126034796857422979273547858),(797,2213875032562933694490),(801,579425459663930110096941596806),(803,932341341542989970),(813,63779258458189),(814,65894058065260926329946138),(815,75264524642109967228846195),(818,788225052746711073),(824,1657386792527921200),(825,35738087784480),(826,11806425149670160793647),(827,9150666053128802877545),(831,950359589014364275),(832,15053047625036465766440),(833,1693419988063158328),(838,869298094323687600),(839,118211392626734),(840,1121514517198987417),(841,8486470650642897944723),(842,15235178610),(843,544998783407841367),(844,7932937721842857205875),(848,3408064),(853,297140067983800868063471370289),(854,136905641074802),(855,596757828733772546724802691217),(857,136355885252723),(858,136355884990579),(859,134704402956403),(860,61964384938171274156474513),(862,1414180315135959090),(863,104878779481598909382877239),(864,74962034730069013874352183),(865,1693419988130267224),(866,1693419988130267192),(867,1693419988130136120),(869,10551947481162623344662),(870,101709188136992),(871,61057211016662830317445259),(872,14352854951277199802385),(876,1121530463204606041),(878,8633941019883402027051),(879,4243016879570935824406),(880,103368729011731642826022991),(885,128657491705971),(886,66498484090639526938230929),(890,208914994790460),(891,208914994659388),(892,2147663886),(893,2398328957551801188366),(894,15975173128199684227086),(895,432),(897,6287836686234260446678971253407754),(898,6490532023206920968054703158140934),(899,544997684231733304),(900,544971292731113504),(901,96722588789153246367678496),(902,213856219643910),(903,463918595677175822),(905,218254266155014),(906,213308745809960),(907,34456636623030742931537938),(908,222652312666118),(909,224851335921670),(910,224853617901608),(911,3449143),(913,12147884065),(914,3547451),(915,2957639),(918,1035941725427007655),(919,30790016974870),(920,8855274924974552252467),(921,3383583),(923,1085497268072366281),(924,111834013960417611940257874),(925,108207753172554966517997666),(926,3547423),(927,216057524879400),(928,981868287690989591),(932,1035927976699158551),(933,3186983),(937,3186987),(939,14905446625006609326090),(940,3383599),(942,113808983547975),(945,3547439),(947,264938815628590130272194052114),(948,3186995),(951,1085495068377948360),(952,8855491060922825105507),(953,15235506291),(956,3357699279667998572614),(958,3547447),(959,70730646814484620961644594),(960,3383611),(961,413),(964,292760367212527630),(965,1711434386572542012),(966,12886147105),(971,931039717331005828323848421448),(972,3547457),(973,420),(974,3099395317538511470598),(975,7785363769252576936051),(976,3318099),(977,1414234190802993194),(979,3318109),(982,32039633624114613744893962),(984,3481935),(985,3514703),(986,9187564032777866510481),(988,3187027),(989,1441187618846343216),(991,3383639),(992,62567150450249943745183770),(993,522480784801194034),(994,416),(995,3514711),(996,428),(997,1040432681274490926),(998,3383643),(1001,869297544232173725),(1002,3514715),(1003,264937304471315608136763785234),(1004,3431499767861029175324),(1005,1288077325875019802),(1006,1085473625619013777),(1007,424),(1008,828762947018973298),(1010,1824024375511933004),(1011,47832447057946),(1013,1504280895925338182),(1014,977399328853729337),(1015,3449191),(1016,97318524526625),(1017,9187559539076595622088),(1022,58336574272455841167917078),(1025,3481963),(1026,1040455773166624934),(1027,1080983769819512859),(1028,33853944816845430664527916),(1029,2147696662),(1031,12765664862997775466555),(1032,3481969),(1033,5276061569846257909786),(1034,569508639874179046496250413171),(1036,3449203),(1037,50032745381907),(1039,74962293200719307370725518),(1041,4464634542775094181944),(1042,972895731106128019),(1043,968382784086392978),(1044,36574249204355436173115448),(1045,72544035498902454085812246),(1046,1121514518809354390),(1047,4464634545524142047297),(1049,129206508986507),(1050,136905372328105),(1051,463901001410535466),(1052,35738154827808),(1053,1085497256930926624),(1055,4243215057748501389391),(1057,9150454358654194024600),(1058,96218610008097),(1059,8892118859784725340299),(1060,299616248522722925113529073690),(1065,113259361722383),(1075,1116998272919207993),(1076,963872585039691799),(1080,487304290122605574295806762269036482232358),(1087,6368939076971017257972522568499240),(1090,8043708236829399711766),(1091,69823509831548701609443443),(1096,1049465720663236750),(1098,6491118808599484406086204083363854),(1100,58030837683970552075911182),(1101,9150639005139001606187),(1105,117659959230487),(1114,702628070041542716),(1128,1080966169512763424),(1130,75264635322563962112106638),(1136,127007485976711),(1138,981902378725490711),(1147,9187564043226314039467),(1156,36574286156377732552253472),(1160,157240296472590),(1162,10470162465),(1163,12953444466),(1164,58337459990950886927212689),(1165,463901001343385614),(1168,136354877808745),(1169,35737349390365),(1170,1288079525166710806),(1171,113813010899089),(1172,3449209),(1173,767611684168065468537604784168),(1174,1918673077040220094479),(1176,119311441690777),(1177,13872496542763753201752),(1178,1035947773545725979),(1180,224307956056143),(1183,3099395317540793450536),(1184,3481959),(1185,517972787932479526),(1186,8892262988718240293006),(1187,544999334170386520),(1188,8486321959278500765718),(1189,127008023109834),(1190,9150666051479267770566),(1191,8043618185727237685262),(1194,129206509478030),(1195,75264635128894884081246356),(1196,11142297321521979711530),(1197,1121496924475826326),(1198,11806425149669892284448),(1199,1085473623806976061),(1200,50031738748950),(1201,96768164479022),(1202,13892698183),(1204,1288079525166710798),(1205,63779392602162),(1206,11142315338119512449038),(1207,12886081569),(1210,12765664862997775097882),(1211,33853944816850376856010792),(1216,13577348635934796931113),(1217,869298093518168209),(1218,17833685210871661313736710),(1221,1044962122311065775),(1224,4746653365566915461945483857084550),(1229,3416379),(1231,102814874558598),(1233,8523238035801190350995),(1234,1121530461929537689),(1235,75264487744095128156168307),(1236,3481903),(1238,67133519155187911042231414372339908647),(1239,2398342472750273396758),(1241,56826413324833400894414988),(1242,463901001410535438),(1243,9187564043225978699891),(1244,55616380669045303061651592),(1245,1040432131183337622),(1246,3416445),(1247,3514655),(1248,1121530462063755417),(1249,136343804387383),(1250,136352328237113),(1254,63779392733266),(1255,3416411),(1256,127008023109774),(1257,118211393167502),(1258,1080930438875078768),(1259,1499200),(1260,7600878292671192629274),(1261,113813211955339),(1262,1040432130981970062),(1263,1121523313761656947),(1265,864793938631483456),(1266,13208413754460270542886),(1267,26391433527334),(1268,128658296430691),(1269,11437499272096421175334),(1271,14631010331),(1272,517946396431958042),(1273,932347939015483531),(1274,972895731307700371),(1276,7969808679346279465096),(1278,32989308665882),(1279,842274297670213779),(1280,132505983983792),(1281,14631010397),(1282,8892371093803075444872),(1284,8892371076209278574706),(1289,136905372786737),(1291,132502963200105),(1293,98967926202513),(1295,8486484158686758821927),(1296,481918149437308975),(1298,70729023460508926341406892),(1299,70730646814484068185931814),(1300,47521726481594169395975816303884779526),(1301,4685689757393953241241532473016346),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1305,3416435),(1306,11142315338119445266446),(1307,75264487744095128089059443),(1309,9150639008432972570679),(1311,1925234),(1312,1666398390298755122),(1313,1044962121573064870),(1315,16175136817),(1320,13208332681418425950255),(1322,1794162),(1323,481918149437284378),(1324,517972787932512298),(1326,43433863675926),(1327,103915594293390),(1328,96218677321870),(1329,109411956121219791879364655),(1331,3416427),(1332,32989308600346),(1333,111829881547431942942285874),(1334,11806208971389213605905),(1335,11142342363015744405542),(1337,544998784414605372),(1339,1711429987989159996),(1340,101167351906355),(1341,27506272503543844068458511),(1342,100617461899411),(1343,4243161012352003268634),(1344,66800678634040638034854036),(1347,1532018),(1348,517946946456313882),(1351,1040432681274695731),(1352,616566683599636299254683041907),(1353,1040455772025577647),(1354,8634112159971199967296),(1357,1612345298024849481),(1358,8486326530506415587462),(1360,106115020226720),(1362,569508639911113083534869594227),(1363,1441187618846343200),(1367,129207314800838),(1369,105563586494497),(1370,109412029935226482185691215),(1371,11806425149670160719904),(1372,1121498023584923801),(1373,66528171720760),(1375,6973707030560253460595),(1378,72844680538322124993282214),(1379,2066283061724913516558),(1380,1441187618644819997),(1381,995415378779332723),(1382,7505387856700126030729720984199195),(1385,1630365194696540234),(1386,136905372786864),(1389,916150591327488634579128811570),(1390,1040449725517127830),(1391,34759827421229969580310534),(1392,13892804747),(1393,32039412254177976394006534),(1394,66527433523256),(1395,6369444173129812637842476311650351),(1396,34759975017706602023297038),(1397,1072111384775679615552410804238),(1398,1085494518957400233),(1399,1035925232752582790),(1401,66528171753532),(1402,8043748803868984664179),(1403,100616656593031),(1404,869297544769020057),(1407,981886985562406939),(1410,1121530462130856089),(1411,1121528812594897041),(1413,136904768421977),(1414,1035945575932575944),(1416,1396163716932059174),(1417,103916399558813),(1418,13208413754460270772294),(1419,11806461178467179749408),(1421,96723215973969593341706272),(1422,1121523315976364201),(1423,8560329705974331457736),(1424,1040455772629491847),(1426,1085494515534741673),(1427,481917599413059631),(1428,1072108970797933207916078432278),(1430,851280397144834163),(1432,1396163716999209010),(1434,58032387354609374378450970),(1436,136905372827879),(1437,1121523313090437255),(1439,1035948325181448397),(1440,8634116677871190270156),(1441,1053962173465329862),(1442,1085496166949920910),(1443,14020070494803673833564),(1444,224854490456104),(1445,13892698187),(1446,1117005965138223182),(1447,517964540790104090),(1448,26297235985448724523532298),(1449,106114483200145),(1451,35737886392352),(1452,1053956123936522411),(1453,284758549830683712087677796358),(1454,1072111387911702669827462397966),(1455,86447346507247450219020379),(1456,47834259308566),(1457,132504104607790),(1460,127008760782983),(1461,35738154893344),(1463,571992983282041853086264336499),(1464,63779258589276),(1466,8486466158039527440518),(1467,1103481976277581939),(1468,14020507366507517141052),(1469,792729753094414482),(1470,8633913996085943459883),(1471,71032915271017248731816070),(1474,1666430276203339874),(1475,134704335847539),(1476,409860005374984217),(1477,30830486416546749686562822),(1479,463919145969901590),(1480,190221619183645),(1481,69520835551190734189486122),(1482,62129588371516),(1483,1794154),(1485,1711431637659377756),(1486,1745010702),(1487,33853944816841031007174696),(1488,517976086736068650),(1489,1085494518957662409),(1490,16108044397),(1491,797193762584780814),(1492,132506721984657),(1494,1378133375638200343),(1495,596757829619414443738894295222),(1496,1121502421832769696),(1501,126456051392551),(1502,1630361895557636173),(1503,1121528812863561843),(1504,869298094323687584),(1505,127008761258150),(1506,1121523862913581171),(1508,481917599077490714),(1509,97311141593120),(1511,828762947153215635),(1512,35738087735338),(1513,225331384385924658206475477010),(1514,1121502422638174368),(1515,4464621023177971605563),(1516,968391028141899890),(1517,1925210),(1518,121510733349021),(1519,960732746783178471124440047654),(1520,1612345298024603689),(1521,8560329705972183711912),(1522,1103484175300837491),(1524,1080969476167819296),(1525,1540294300318351379),(1526,1121528814004502732),(1527,136903762043084),(1528,1121523315976560841),(1529,1121528813870080169),(1530,136903761952921),(1532,377),(1533,7637816817918155997217),(1534,517946396499173398),(1541,17531343052985563827470346),(1542,517973337956999210),(1543,70730646877534465519370282),(1544,1612416766616059942),(1545,1288059731944095769),(1546,11437499287489785290790),(1549,75264229494205337832972438),(1550,869297544769175725),(1551,1540340479806816278),(1552,129206509478086),(1553,1044962122311327951),(1554,96768433111086),(1556,1121515068766748853),(1557,9187564044322335940742),(1562,2914878330061172637728),(1563,1842034374364004401),(1564,13208413748962376736809),(1565,1288077325875019790),(1567,66497856869814173953056908),(1570,8634112156672665083962),(1571,121510599155912),(1572,8634112154473641828406),(1576,132506856521931),(1577,1121528814071611596),(1578,136354006221005),(1579,1288112512663248928),(1582,9187564043226314096814),(1585,113812742193227),(1588,8892389092256384262289),(1589,1040455772629557383),(1593,10201727009),(1594,1040449725315375251),(1595,10552519438315299397664),(1597,1121523315305160857),(1602,13208386729564038815782),(1603,8523413693780991590574),(1605,1121528813870399654),(1606,10469515297),(1609,886401642377635721902182293551),(1610,1121528813870399686),(1613,12886179901),(1615,136904768463029),(1618,127008023109647),(1626,224854087524358),(1627,1441218405574549536),(1628,1747432393037717551),(1629,222657211752454),(1631,1819489987075645487),(1633,113812741644303),(1637,12886179873),(1638,8486322025257252274310),(1639,896312544523829383),(1640,8633913992245169733770),(1643,106114214731921),(1645,8117409665079062012051),(1647,106115557032093),(1649,1040428282691272873),(1656,1040448076048335047),(1657,136903762042904),(1662,100616656707630),(1664,1053963823470960778),(1668,1121523865061097589),(1669,1121502421430042769),(1671,1318502717786347765770225310580742),(1672,12766074726298262585422),(1675,13651113095330943262770),(1676,136905372827849),(1684,129207314800782),(1685,927847080649941007),(1686,164378196393990),(1688,1040455773166362759),(1689,56826413423925238221193362),(1690,842269349062525062),(1692,8855473083357954695207),(1693,8523413693231168536710),(1700,224308023312483),(1703,7932924208295196278922),(1704,75264155684704447117074579),(1707,56826413423925238221193367),(1711,16107815056),(1713,1040455770549117063),(1714,127558852501670),(1718,9187577558973266985127),(1722,13577348635934797389872),(1725,136905372336297),(1731,13355929156955920621615),(1732,1121523315976298665),(1738,62129588420650),(1741,136349643120727),(1743,136353804386393),(1751,8597218683924583137414),(1752,8634058125027780444298),(1753,1121502422637977753),(1756,132504104632497),(1757,106114953126033),(1759,927841582420713487),(1760,8892389088408227872910),(1764,508942495980576800),(1773,1630365194696540202),(1777,9150666051479267508390),(1780,1053967119656853683),(1781,409863304178425888),(1783,4464621008333423632416),(1784,508942496047685664),(1789,33853944816850376856051752),(1790,10552519497145680920598),(1792,128103306305670),(1794,106115557187752),(1797,968375087236792473),(1799,74962256293718160435437736),(1800,842273747646120104),(1801,869297544769167533),(1804,86446239810705904330080278),(1806,195614173428622344027323498511),(1807,18438258805648117498970122),(1808,1116992770998689846),(1809,6491138615640113003696900110884896),(1812,13872496542763753201720),(1814,6899906541816393212043),(1817,109413756493959),(1822,1558357077607989274),(1829,1040432681274720431),(1830,13892935819),(1832,103367400792108542871592982),(1837,132506654875817),(1838,8080516174183870578843),(1839,1630414673122517034),(1842,7626485627525553365355790273511464),(1844,11437499272096421175318),(1845,136902151184556),(1846,136901614297260),(1854,119860592730187),(1856,8486186851289478258711),(1857,9663946777),(1860,9150620988537844391975),(1862,91277847448039477437923375),(1863,12322888959833657655343),(1864,1396163716999208998),(1865,6125438744705404038538038238920710),(1866,869298093987987513),(1869,8486322025807343861928),(1873,118207768879242),(1874,13824811023),(1879,539805937133561809179447034001),(1880,891425033308082321392344514600),(1884,869297544030847121),(1885,1067448230181216398),(1891,6863017558368784269427),(1893,1040432681274703918),(1896,6125540257300004097690147737665578),(1897,127007485730951),(1899,842269899086766219),(1902,213858971246598),(1903,1121530463808970936),(1905,127008760971369),(1908,132503232192687),(1911,136905372786797),(1913,968375087236817043),(1914,106114617417881),(1916,792729753094307879),(1918,1288061931168702478),(1920,213858702778378),(1921,869298093920854161),(1922,1085473625216540847),(1925,224307486441571),(1930,117657945956491),(1932,28110587807869520008265734),(1933,891425031574052344718489354278),(1934,11437526291494759424041),(1936,2176950012070290743302),(1938,8523382168583599734931),(1939,1360184397399408654),(1940,222654258888719),(1942,136905372786861),(1943,1121528812594921645),(1944,11585037196439035723823),(1945,35738087718944),(1946,8892109854235006476430),(1947,1040432681274704047),(1950,9187564045425672847533),(1952,828762948696719399),(1955,1010267275345448851108805279782),(1956,7261399777570449922909246547361830),(1957,103916131229862),(1958,10551947481162623344672),(1961,63779258589244),(1965,3288653839),(1967,136905372278929),(1968,1121528813869981841),(1970,1121528813870096557),(1980,1058442131310518414),(1981,842269349196734606),(1982,824254950418817166),(1983,1121530462130839705),(1984,32039965665507386935296006),(1986,1080983767806246939),(1989,15052962048396000591900),(1992,1121528813870317752),(1996,932341339932188806),(2007,132506654679185),(2013,1080992567254687822),(2014,9150512907648506642489),(2015,75263491412736369298186390),(2017,130304208887976),(2019,5050924178590775604089392517693582),(2020,1558304301049856011),(2021,98967926169768),(2022,108203104088588605979025455),(2023,1121523864994062489),(2024,869298093987930257),(2028,1080963428250927248),(2030,833266547921584281),(2031,1117012566838542363),(2032,869293696008650897),(2033,1121502421430018193),(2037,3210102802479558344718),(2038,66498041350774506225090708),(2041,12765664862997775466522),(2042,9150638968851158327395),(2046,136901614207129),(2053,1053962721006289067),(2064,12885172249),(2068,1504245711217672239),(2069,3357676757270472687630),(2070,1040455771018895529),(2072,1288055334098911249),(2073,986402131471908998),(2081,3506368),(2082,1288079523153321998),(2083,508942495779250208),(2088,1121502422705283248),(2092,1040445325121503367),(2093,72846414752956829064896679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c15583f309bd 0xa3c174832b0422 0xaae0bf896f0bbe 0xaac44b8b350345) (w 0x7c47388b902fe 0x5064778141063e 0x2a3a155c1071455 0x266c23586bd06f6)) (q (w 0x3f7218fc9250e6a 0x84411f8f3716de 0xaac18f433785d2 0x3fca155c17f07e6) (w 0x239c5a781171f02 0x1dc042808b13a2 0x1f244b080a70faa 0x2d2c7f9431f82fe))) (q (q (w 0x273c03b89d111ce 0xcf60bf86a1014e 0x64c18e865d112d 0x22e21a0c1411186) (w 0x22821a0c341067a 0x230c45988e3075e 0x23041b68aba8697 0xdbe65280a6869b)) (q (w 0x81c0a5856b069a 0xd0437f87990696 0xaac44b43418282 0x3ca43b6434b9bd6) (w 0xcc406883118622 0xe361a588c2869b 0xfcc1c68fbd16d5 0xe360a088c31166)))) (q (q (q (w 0x2322155c2ab13ad 0x2b721cac8b90696 0x1dc81584f71d46 0x138c13f84a5091a) (w 0x119c0a58b411296 0xe341a08a3f1172 0xe1c08f846a84ff 0x239c4648903114e)) (q (w 0x9fe13f88b9072a 0x138c0f980771469 0x9fc47743418bf6 0x15ac0f981ea84ff) (w 0x7ae0a588051846 0x20243e685ad0b35 0x17f434188231042 0x9ac33182ef0cf2))) (q (q (w 0x58c1bd83a503e2 0x19ac2b585710ada 0x9ae092862f0d3e 0x31545408bcf0351) (w 0x4940af8163016a 0x1f3471e415f81e6 0x1b1c224882109b6 0x1f040af837b1052)) (q (w 0x20cc00580f304d6 0x239c27f8ed3038e 0x1a7c3c6823f003e 0x295c47e415f9206) (w 0x148444b83f302be 0x25bc47788b902fe 0x9fc0a088d9026e 0xa6444b415f9192))))) (q (q (q (q (w 0x22e40bf8a3f02c7 0x57c4b7852111de 0x23240a0827f11b2 0x22e40ce815682bf) (w 0x239c0af88a7023e 0x3faa135c27f003e 0x138426d80770892 0x234c35f8ff3091a)) (q (w 0x13fc13584d71162 0x47c0a088d911de 0x7c473815f114e 0x3cd4357426b84fe) (w 0x58c14cc09d05d2 0x57c66581c7147e 0x236413588b902fe 0x9fc477896f0282))) (q (q (w 0xc7444b41419192 0x9ae24e881a82bf 0x19720afc58d02bd 0xaac44b427f82fe) (w 0x9fe45c88ef04fe 0x1c2404382d11a1d 0x6fc1f7811b014e 0x240c47f83091092)) (q (w 0x5fc46c88a7138a 0x23bc13f81411172 0x9fe0bf815e837f 0x84479b80671d8d) (w 0xc540e8889706f6 0x89a155c8bf109e 0x1e3c03b873318ae 0xba60bf84270802)))) (q (q (q (w 0xe441f7824b1da1 0x257455b82c5063e 0xc743cc8763112e 0xd5426885df0dfe) (w 0x50448188ff02fe 0x1c2a18fc8b9037e 0x22e437f879907e6 0xc7c0a0838d91ea)) (q (w 0x81c1b788b8863f 0x6fe477831f037e 0x3d02103c14111fd 0x3a94228829d020e) (w 0x27f417f8e4b112e 0x1d8c1bd8419083a 0x2d8218fc6ff0e7a 0x1ce427d810716a2))) (q (q (w 0x7c47381cf0b9a 0x1c6c785868a872b 0x19d414d811d0796 0x225c75282c508a2) (w 0x239c2ef831f072a 0x1bfc39e87630f32 0x47c0ab431f803e 0x1254247831f114e)) (q (w 0x28cc280859f034a 0x2d3c39e87c70faa 0x13fc37f87c90d42 0x236445c88ef033a) (w 0x6fc00f88e70282 0x173434b431f840e 0x15b404b4395839e 0x13340e28475002a)))))) (q (q (q (q (q (w 0x1bfc39e845116c2 0x1f243ea859f0976 0x2b8a04bcb4f09fe 0x45c4b6829b0096) (w 0xb1404b81b7023a 0x167c1ca84bb112e 0x1f245a787630faa 0x239c27f85df0dfe)) (q (w 0x240c45c84d1003e 0x307c272439591fe 0x225c24687c7013a 0x39a436f859f0ef6) (w 0x229c4e2811f0d7e 0x25bc0ce84ff072a 0x50445c890311de 0xc7c0df801f11ce))) (q (q (w 0xc7e0f985f6837f 0x22e20dfc1bf1191 0x9fe47788d904fe 0x3c041f783ed0375) (w 0x27144538b6b16ae 0x22e40538961010e 0x23bc46c820704fe 0x81e0df8a3e8377)) (q (w 0x1dc08382271135 0x1e044b4892507b2 0xfcc385878f0e66 0xd2c45f427f82fe) (w 0x239c08b8a2e8697 0xe5c1f7807713a2 0x22c04289610722 0x411c6f882c51132)))) (q (q (q (w 0x5fc13f831d112e 0x5041a58a3f1172 0x5041c681bb037e 0x239c38b8b3084ff) (w 0x27424689d11036 0xb2c168884f124e 0x2dac0e888970efa 0x22fc6f786ff0e12)) (q (w 0x504460889d06da 0xd2e13f81bb037e 0xdbc4738059114d 0x1661a5827f0376) (w 0x23ba050c0a11f31 0x16fa02cc8c900b2 0x277450d805b01fa 0x84403b82b119a2))) (q (q (w 0x6942d488970a9e 0x23f42bb8493166a 0x239c46c878d12de 0x1f243ea817f003e) (w 0x3c547a58324834b 0x89c50d805b00c6 0x8441588cd113ba 0x22e451f81a480b7)) (q (w 0x23bc02c81bf1996 0x22e4365832a834b 0x239c453811f11b2 0x177c00f86ff0e7a) (w 0x6964778059034a 0x13ca02dc09d00b5 0x2b9432985710ada 0xfb4000860d1302))))) (q (q (q (q (w 0x295c20d841907de 0x16c44b824b1792 0x67447e8783101a 0x22e4481896f11fe) (w 0x239c0e381410bbe 0x74c0df8ccb003e 0x6941aa84d100b2 0xfc6684001840e)) (q (w 0x6ee03b828f0126 0x2140fa83ef1309 0x4c0dd88970cea 0x1df41838e9103e6) (w 0x2e7437f872f0f32 0x22e447f819d138a 0x239c453811f03a6 0x410384d1003e))) (q (q (w 0x23240a08059034a 0x3b7416e8f328003 0x25dc37a40598116 0xfcc34f8cb715e6) (w 0x16444a82bd056e 0x20c437f87630f32 0x34b412841418f06 0x5060a0858c834b)) (q (w 0xfbc1f682d104b5 0x814023829e8377 0xb2c1688e1c837f 0x2103cc350df2) (w 0xfcc3c542278dca 0x47c5fe427f8b52 0xca2158c8a7138a 0xb7645c87830f1e)))) (q (q (q (w 0x225a192ca93112d 0x524481432991a2 0x1e7a0a4c5a91172 0x17c668432b8abe) (w 0x5a4102405f93ba 0x5dc4b6821f002e 0x24452e8a3502f6 0xd542ef814102be)) (q (w 0x1be20a0c6ff0ec6 0x3b743b3815f802e 0x29a465c830d00b2 0xfcc7998cb717a2) (w 0x1e3c0a088dd0496 0x1fac02f40598f06 0xcac46c85a7091a 0x2a4c108816b0892))) (q (q (w 0x240c02c8897063a 0x40a485dd0cd6 0x17e11387c90f66 0xdec5498e3308dd) (w 0x240c02c8683112e 0x208402f8b1f0bfa 0x22e42ee866b0f06 0xb741138617044e)) (q (w 0x23fc752803480b3 0x89c2ee81cf112e 0x1634495405f80b2 0x87c38a874b1dba) (w 0x27ac1f783ed0236 0x1cc43848b17135e 0x1e3c46f88ad0746 0x5063cd871f0f06))))))) (q (q (q (q (q (q (w 0x1c2418481bb162d 0x50445389c51bde 0x1e3c38f89031172 0x16402f87830f36) (w 0x3b8c34140598bbe 0xc451a841d03e6 0x177419b88970122 0x1bfc3b187831042)) (q (w 0xac4473405f803e 0x52600f88b90283 0x225c04882c50061 0x52402f88ff039e) (w 0x240c4b788fd11b2 0x177402c878d1172 0xe7a02cc8c9044e 0x288415b8305083e))) (q (q (w 0xdec1128f37112e 0xfcc7998aa7056a 0x117447387830f1e 0xd54635800b0196) (w 0x2304000801b0bba 0x2a02fc227121e 0xd9459081071e4a 0x201430c81f30c16)) (q (w 0x5a6457801b1846 0x343c1f7824707a9 0x2cc40bd80130706 0x239c60a87db1876) (w 0x26fc38f872502d2 0x1f243cd86ff0612 0x2304487805f115e 0x17e11385dd0002)))) (q (q (q (w 0x31ac00d845d0015 0x16d421d879682d3 0x1e9c3f287f702de 0x13040f4873f0fae) (w 0x2bcc2ac86f5072e 0xfcc34f8aa7196e 0x239c47e800b0196 0x177c63588b902d2)) (q (w 0x400d85dd0b22 0x208437f87990cd6 0x16402f87831062 0xe1c0f54169844e) (w 0x5a445c8141114e 0x16411385dd00be 0x17c0e7832880bf 0x2cc20a0c2270bba))) (q (q (w 0x22e445389c50612 0x239c3cd871f0282 0x89c2ee805f0726 0x17dc005405f80b2) (w 0x144c0cb41418422 0xfac03884471442 0xd040d581a908be 0x1bfc418876304fe)) (q (w 0x16c09288970f06 0x22e400f81c70bba 0x6143c680f311fa 0x6c4b78ed30016) (w 0x16400081491996 0x16602f82271206 0x232202fcb27112d 0x2954000405980b2))))) (q (q (q (q (w 0x18ec19c400180b2 0x1e0c3c7816f07e2 0x5a608d81c280b3 0xd920cbc2550015) (w 0x15dc47741bb87a2 0x73e15688968387 0x24e20f5cef9112d 0xe5c6fd4255986e)) (q (w 0x3ccc65b86f70dea 0x240c34f83f3154e 0x1e0c3c788311172 0x239a13fc66b0c5e) (w 0x399443982ff1c16 0xdec1c8839910fe 0x208439282d10a62 0x3ccc5798b6b114e))) (q (q (w 0x20bc48487830dfe 0x1a7c4a385ff07e6 0x240c47d88ff11a2 0x4317827f1172) (w 0x91c32c863884ff 0x2ef4296893e848f 0x32dc2f88559044a 0x1fbc5338b6b15e6)) (q (w 0x27343c788211062 0x1e6c35083f31e66 0x240c47d869f0f06 0x9fc4f488fd1172) (w 0x1e40e0427f8002 0x43408487050e32 0x7a438a82d50da2 0x1f5a084c225071e)))) (q (q (q (w 0x202c4fe80d1060a 0x9fe13f88c8855b 0xf34579852d07c5 0x111a158c17f02de) (w 0xb2c68742d593a6 0xb7661a808705a2 0x225a186c37b06d1 0x9fc52a402d805a)) (q (w 0xca613f8a3e863b 0x702186c30d16d5 0x804189432b937e 0x1f6c7488b3102fa) (w 0x22ec45b889d06da 0xc3213fc27f0002 0x22e4189c3f3033a 0xce65a2881e866f))) (q (q (w 0xd0657f817f07b9 0x4404981231149 0x295c31d80d10086 0x202c4fe8a690382) (w 0x219c09e8341059e 0x152c45c83f3154e 0x1e3c08587c9137e 0x24e19b83290f06)) (q (w 0x42e4608cb704fd 0x42c1a087db114d 0x26fc38f809311ce 0x1e0c3e4879b0f1e) (w 0x32fc2ae4093866e 0x32dc0428f290e1a 0x24a085c7830f1e 0x1662049c8c9063a)))))) (q (q (q (q (q (w 0x113c2808e51023a 0x1f543e389bf107e 0x29f407241238f92 0x2740798125153a) (w 0x71c41984e10016 0xac4b78ccb0f1a 0x9fe4f4869681cb 0x123409188d901ca)) (q (w 0x2d3c3ea85a91fe6 0x447d81490f92 0x24c00f88e71206 0xdd2072c8ef033a) (w 0x13e2091c5710ada 0x2340438b8f0ae2 0x239c2cf870f036e 0x15c45e94149803e))) (q (q (w 0x5242c9860716c2 0x1f1c28085ad0b56 0x113c3e487d5137e 0x70a0a4c01f11ce) (w 0x23644778149147e 0x28fc31181628293 0x25bc1f98a690482 0xb3e47d89030292)) (q (w 0x1c1c377841d1ae9 0x15c4279431d9266 0x2e540d14329863a 0x16b42d583288683) (w 0xb3c47f83f30682 0x2034410814909a2 0x74c00f88e70f06 0x447d88ef01ca)))) (q (q (q (w 0x24c0ce89031172 0x1f64298831c81cb 0x203427484e717ae 0xac20a4c7831042) (w 0x27a44e686870be2 0x20c4410869f0dca 0x1e6c40c87ef0f06 0xac64818a5511f6)) (q (w 0x155c043857115bd 0x113c0e28b8f04ce 0x18cc32688fc859f 0xb3c0db870f091a) (w 0x2bcc37a84c10c9e 0x7c47385db0d3e 0x1f1c4df87831062 0xb3e12088fb0f92))) (q (q (w 0x21c06c871b0a15 0x26fc0e282670aae 0x18d454d41c58f8e 0x1ebc3db849f09ea) (w 0x1c3c25c804b0e36 0x7140db811d022e 0x239c2278149059e 0x1f240e681d3003e)) (q (w 0x27f447d879b0fde 0x2e92025c3f314d2 0x1bd437281630c46 0x25bc3c188310d3e) (w 0x23641f98a690482 0x22e448182b10096 0x39404980010b22 0x646480e514aa))))) (q (q (q (q (w 0x2fbc25682f91f21 0x3cb456a8b390cc2 0x7c45f780bc8097 0x3cb459c8faf0cc2) (w 0xe0c16884268127 0x2360468168817b 0x1ed2072c3a71de5 0x5dc0fb4149906a)) (q (w 0x3df40f8416382f6 0xf4c55341699ef2 0x29c3c780871e02 0x229c3c186ff12c2) (w 0x22e446c88ef033a 0x3cb40f84087866e 0x17cc58e81d5036f 0x12a0e2c6150bba))) (q (q (w 0x197a025c1c50126 0x4043804b0ee6 0x19f42fe849a8097 0x7162c08bbe8127) (w 0x58a0e6c3b103cd 0xdda0b1ca35060a 0x172408387fb1d62 0x1fbc3e489bf0df2)) (q (w 0x1b341b941d38f36 0x13dc34582ff079a 0x1be40e081070afa 0x1e6c40c87c9137e) (w 0x1a9412a867083cf 0x262c37a85fd0d46 0x236437285dd174a 0x1e544088791137a)))) (q (q (q (w 0x22e404383f30e16 0x2e5a12ac04b11fe 0x225c75282c512da 0x1c2c3c7875904aa) (w 0x21c02588ff07e6 0x284c799404b9172 0x424348887284ab 0x42633588b9051e)) (q (w 0x225c75281631e61 0x27a415682470212 0x2a9c11286e511fa 0x1e0c3c783f31e66) (w 0x1d8c3e489bf1172 0x42647d86ff0e4a 0xdec120869d1f8d 0x2a9c5d086f5056a))) (q (q (w 0x1dc5d283f31e66 0x1b9447e89e903ce 0x23fc29988970d32 0x1e3c46c80870212) (w 0x299c45c87831062 0x402588fb0d42 0x250c7ad81d28213 0xc3447e89e902f6)) (q (w 0x19ac47d86bb0dca 0x3ccc553837b044a 0x22e43c1878f07e6 0x23ec46c88e7089e) (w 0x13ec30087d882c7 0x11fc53b85e30922 0x5bc37288fd13d2 0x58c47f83f3061a)))))))) (q (q (q (q (q (q (q (w 0x299c08488e7089e 0x20c43cd86a10fde 0x164402588fb0f06 0x236445c8001010e) (w 0x2f42025c08714aa 0x1a744e041098496 0xb7465a81c082c7 0x5be3e489bf011a)) (q (w 0x5e2043ca55010d 0x3f8c66f41798442 0x24946fe88571e06 0x221470c80ad112e) (w 0x202a0e9c7c9137e 0x258447741e7833a 0xab6011889684cf 0x1f244df8a3f18ee))) (q (q (w 0x21ca158c8b911b2 0x1a2434e86d7077e 0x2064679856509ee 0x239c167c1070f36) (w 0xc240e9811f021e 0x67a0e9c8b90562 0x3f7c0c981770026 0x1be44058e1906ca)) (q (w 0x1e6c38f87c9137e 0x18bc01141938612 0x26fc7a6889704a2 0x1d54544826f0f92) (w 0x46c05380430e26 0x23640bf89f1022a 0xac42ef819311de 0x64e30488b903a6)))) (q (q (q (w 0x1b94011805f11f9 0x17e0c988b90612 0x15942b3850d009d 0x64c02f8a54809f) (w 0x5dc0bc836480bf 0x361a0bcc3091cd2 0x18220c9c8b9174a 0x131c0d7405f80be)) (q (w 0x26fc0ce81c0833f 0x239c4e880770f92 0x17720e9c05f023e 0x3c940058b69155e) (w 0x119c4e881d30036 0x17c083811f11ce 0x2c9a0f3c1e703a7 0xac644b82518612))) (q (q (w 0x34a447e80231172 0x79c0e986f900ee 0x44a0e9c60900be 0x1ab44d241138892) (w 0x74e0e98a5483cf 0x1824473811f04ce 0x29c47742679172 0x74c13389d100ee)) (q (w 0x352202fc8b900be 0x29e12581bd0e36 0x74e6cd8ef51111 0x7c2027c931009d) (w 0xb7c17282d90e46 0x7c2133c1c70872 0xefc1de83b70cca 0xa443d1843085a3))))) (q (q (q (q (w 0x1fa44d642dd856a 0x5dc65a82430e32 0x2a2479885b107aa 0x1c943cd88190612) (w 0xf3a0fdc1fb0dfe 0xb740fd86df036a 0xdec60a8267112e 0x1cbc38f87630e4a)) (q (w 0x47c0e3879b0dfe 0x229c184801f11ce 0x22e42ef805f003a 0x29a16eca5503f7) (w 0x29e18384e1091a 0xb7e0bf82f5100d 0x29a17ac01d114e 0x2f2403b808b010a))) (q (q (w 0x177c17a80a7973a 0x7c47388a7023e 0x740fd889705ba 0x7ec51f805f11fa) (w 0xbd60fd8a3f0046 0x47c16f80830909 0x23f416e801f11ce 0xbd402f801d114e)) (q (w 0x8c0fd8a3f112e 0x29a16fc1fb147e 0xb740ce811f0bbe 0x74453801f11ce) (w 0x17c47e889703f6 0x295c4af8852814f 0x29c16e819d173a 0x229c08f81c711fa)))) (q (q (q (w 0x17c00f88e7003a 0x7ec51f889705be 0x17e45c81fb122e 0x22ac4568b7d1b29) (w 0x17c00e82511892 0xaec4c240a791fa 0x29c52a41fb8582 0x20c4834251912e)) (q (w 0xb7e125891b05bb 0x7f415a8e9506c5 0xfac16e82f59d1a 0x1c7c16f81b514ae) (w 0x71c37f87630f36 0x295a16ec01d114e 0x253c4b08bc9069a 0x23f400e8aff114a))) (q (q (w 0x29e1288897014e 0x23f4053808311fd 0x47c16e4083912e 0x20c00f88e7114e) (w 0x23f402f801d112e 0x13946678ccc8107 0x20e0118082814f 0x1a2c343852f0a0d)) (q (w 0xb7608f87fc84a3 0xb46133841505a1 0xb3a16fc6e50105 0x2792167c309021e) (w 0x46c10086f9002a 0x67217cc79b0fde 0xc3604183078dca 0x454021826f0349)))))) (q (q (q (q (q (w 0x460088a8913e2 0x202c4df81c1114e 0x20c317801d0f92 0x20c51f830d051e) (w 0xdec0ee8038834b 0x27ac42b81b900da 0x201c50f82c706ca 0x225c00e817f126a)) (q (w 0xc2402f879b0e3e 0xf440fd89588073 0x3f7c2fe8fce83f7 0x3c842ea83810bca) (w 0x90c16087e906be 0x246c4da8cb507a2 0x6e408d88e500da 0x24d43cd87ef0e3e))) (q (q (w 0x5fc00e805f143e 0xd9404581fa80db 0x201c50f806d0df2 0x740bf817b126a) (w 0x1bfc3b1879b0e3e 0x1b9401c406d80be 0x3c7448140398106 0x90c78082cf0e2a)) (q (w 0x2a244f88085066a 0x252447380390382 0x26fc1848c1513d6 0x2eec3cd871f0f92) (w 0x7402f81a5112e 0x18bc52a806c8073 0x2f644aa82d480db 0x2364083807711ce)))) (q (q (q (w 0x202c0e087db0552 0x26fc01c806d0b1a 0x225c041801d0f92 0xe600e88a7034a) (w 0x6d40fe81bb1235 0x1b600f88e7023e 0x239c0e3819d05b9 0xe400f82df114e)) (q (w 0x9cc7494039803a 0x20c01c8a3e834b 0x20e63181bc8073 0x288204ec09d1289) (w 0x7020ddc30507ea 0x26fc06883310622 0x1f245e48a571016 0x26fc00881c083f7))) (q (q (w 0xac2008c14307b6 0x7445388fd0046 0x42139c3070287 0x74453828f05ce) (w 0x9cc01c81430c5e 0xbdc4c189188023 0x222442c837b03b2 0xfac1fc903113d6)) (q (w 0x27f41c489bf0e3e 0x225c5dd87c90f36 0xe418482730022 0x4602f801d114e) (w 0x50e0088a550339 0xfac42c82b51fa1 0x1d8c52b90311d1a 0x1bfc1c48897137e))))) (q (q (q (q (w 0x229c47e80230f92 0x50c02f88fb003a 0x21b2008c011147e 0xeec04e8d9f171e) (w 0x2a840f888fb108a 0xb9c13382d102aa 0x7c473811f038e 0xf5a0a1c01d114e)) (q (w 0x2f8479481e9034a 0xd941b182bf0602 0x21447d81fd0232 0x1c7c3f787630116) (w 0x47c3cd86ff173a 0x74453801f11ce 0xbd41f58a68834b 0x1c7c3b1824b00da))) (q (q (w 0x8c3cd86ff112e 0x239c08f81c711fa 0x23ec00e88a7003e 0x17c00883070047) (w 0x74c04e815084e7 0x5547358e830392 0x47c17382670286 0x74453801f11ce)) (q (w 0xc240d2414391f6 0x9cc0a188971292 0x229c08f80230c5e 0x74008801f11ce) (w 0x115a008c03900be 0x47c08d8115045e 0xd940458b5a8047 0xe63cd871f0df2)))) (q (q (q (w 0x11c13687190ead 0x46c0dc891b136a 0x4445c405f822a 0x50e23c857a8023) (w 0x345a0a8c5191049 0x55646d88e30d3e 0x367c2b5814b11f5 0x7261728896834b)) (q (w 0x225a0e9c263112d 0x98444b422f84b2 0x83e107889684b3 0x225a109c213112d) (w 0xacc44b426185c6 0x97e12f889684c7 0x225a108c211112d 0xa9444b4267854e))) (q (q (w 0x27e04f889684e7 0x225a151c2a3112d 0x82444b4095812a 0xa9617088968413) (w 0x225a153c2db112d 0xb6444b42a18542 0xac64f988968553 0x225a10cc28f0431)) (q (w 0x298444b42b394be 0xb061478be2857f 0x85a167c28f1029 0x338c44b4217851e) (w 0xb565bd889685a3 0x30aa16cce13112d 0x277444b42db851e 0xb7e4c5889685bb))))))) (q (q (q (q (q (q (w 0x225a170ce5d112d 0x3df444b42e39e0a 0xb9e7bd889685cb 0x225a17ac28f1fb1) (w 0xa3c55243079c1e 0x2c60588896861b 0x225a188c28f0d25 0x145c44b431d8aa6)) (q (w 0xcde42388968653 0x2bba1a0c579112d 0xa3c118434b851e 0xd361478c5c8463) (w 0x225a1b4cb29112d 0x34c444b436d9b12 0xdd66a7889686df 0x2d621c4cdc1112d))) (q (q (w 0xa3c805438d851e 0xe564dd8896871f 0x225a007c00f112d 0x2c9444b43979d36) (w 0xe6e82c88968733 0x225a1cfca25112d 0x2b1444b43af9c96 0xee61478c86876b)) (q (w 0x225a1ddc28f0e59 0x14a444b43c59dae 0xf3e3238896879b 0x225a1d4c3a9112d) (w 0x5cc44b43d19dd2 0xf4e470889682e7 0x225a1eacd63112d 0x2dfc44b43d788c2)))) (q (q (q (w 0xf6e4d1889687b3 0x225a1eec6cf112d 0x34d444b43e39412 0x51e0a3889687cb) (w 0x225a1f8cb21112d 0x3d8444b43f59436 0x95e12b889687ef 0x225a1fcc8f7112d)) (q (w 0xf444b41018202 0xa361468896807b 0x225a147c28f1055 0x148444b40218042) (w 0xe761ce8896880b 0x225a057c0af112d 0x1fc444b409b8136 0x8ee11d8896881b))) (q (q (w 0x225a04ec09d112d 0x5a444b40a18142 0x5260a4889682d3 0x225a0e6c1cd112d) (w 0x29c44b41418282 0xa6614c8896814f 0x225a02dc05b112d 0x2ec444b42e985d2)) (q (w 0x104600f88e6881f 0x1e72209c0111191 0x44000441b8ae2 0x4640908e928003) (w 0xf2e1e581fd06ca 0x30543ed80131e41 0x17f4684441f9876 0x112427b85e712d6))))) (q (q (q (q (w 0xd9408385670aca 0x1e6c3f786ff0efa 0x18bc0cc84128853 0x445f4442b9172) (w 0x10a2215c42b0863 0x5fc53f44298b0a 0x1b9421bc41111de 0x10ae215843b9172)) (q (w 0x1c32228c62f0331 0xd9408c81210b62 0x37ac47a445997be 0x19bc355445b9b92) (w 0x16c42ba836488bb 0x7f415b82bd06fa 0x12ac7998aa707e6 0x22e418484510dca))) (q (q (w 0x1c943be87830f1e 0x114651f84130dfe 0x256419a83830795 0x1df43b1883916ae) (w 0x2c433d43cb8dfe 0x1b6a058c6610946 0x117e5fa81e717da 0x22e204ec0f10139)) (q (w 0x10ec2284437886e 0x44113843b947e 0xfb410f825a844f 0x2dac5ab89eb07de) (w 0x87e18486ff0efa 0x1df43928ae70f75 0x19c212dc3f30f32 0x2fd47bf43ed858a)))) (q (q (q (w 0x3e4463d8ab887df 0x37ac477445197ea 0x232412a88b888c3 0x89c21d84638022) (w 0x28fc37284370856 0x10ae2c28150844f 0x26a21bc10510e5 0x10ac21b886b021e)) (q (w 0x1a3c45c83090016 0x6c00082270022 0xda41be8c0a8857 0x6f431b82410caa) (w 0x1dc02084e1091a 0x2f408f8c3b0fb6 0x311445e88b1117e 0x1cf43c1878f0022))) (q (q (w 0x89c3e28a670dfe 0x1c52020c42b11ce 0x2cc476e86a50442 0x72c12387db182a) (w 0x1cf41aa88cd152a 0x1f1453386ff0efa 0x173c12341cb8612 0x1f6c0bd81791a1e)) (q (w 0x1df439e811f1876 0x388c3e28a670dfe 0x72c0cc8f3317a2 0x1bfc3be87830f1e) (w 0x48404d41cb8612 0x239c02083090396 0x89c008801b0856 0x12442968f8a8083)))))) (q (q (q (q (q (w 0x11fc066816f0d16 0x2e9447f88d913d2 0x16443e28a6700b2 0x89c3cd88190612) (w 0x66400888b91192 0x4402088b91192 0x16635e88ee8083 0x10437f87250826)) (q (w 0x55a020c8b90612 0x88438183a102f6 0x1df408f8c151662 0x26e18484110dfe) (w 0x299c34f82470d4a 0x1a2c28186870f8a 0xc243cd88190b9e 0x22e43c6813d0822))) (q (q (w 0x4402088fd11f6 0xfec70f4041844e 0x55e3b88906819b 0x361a0b7c2d31071) (w 0x2a541328e8d0cda 0xd5446588cf119a 0x3a3420b89ea8397 0x8861848a2103fa)) (q (w 0x1d8c00881cb1161 0x299c3cd87ef0dfe 0x72e02082270f8a 0x135403b84dd1165) (w 0x2b4c0748449091a 0x22f445f81fd14a2 0x1bfc3b188bb188a 0x1f14533879b0fde)))) (q (q (q (w 0x3a60e58041044e 0x1041138dc91219 0x4221b4c0e90396 0x116420841098612) (w 0xda412d83f303fa 0x3a41848109120a 0x1df439280410396 0x10611386ff0ec6)) (q (w 0x1f6c0bd801302f1 0x239c60a811f1876 0x3a63f6814a8027 0x81c16585b10ae9) (w 0x23fc46c84bf07e6 0xe1c18486ff0e4a 0x4a0bcc38306fa 0x1cf41aa817901d2))) (q (q (w 0x87c0cc86ff0efa 0x10445c84130bbe 0x23fc53986c08027 0x22e41f9822711fa) (w 0x12fc20e8b308083 0x1df42088f530d4a 0x23fc18483f30dfe 0x23f420980410d76)) (q (w 0x4c020c8b9044e 0x36a009c01117d2 0x4a074c65107fa 0x16140a540138082) (w 0x5e652a88068083 0x5ee79986bb08b9 0x2dac00981790c75 0x5ec20988b907e6))))) (q (q (q (q (w 0x41f98b6b06fa 0x5e645c84130026 0x8f41be83011661 0x1bfc3be88ff174a) (w 0x435d841111fa 0x104c11380131172 0x1e3c093401382f2 0x91415b8958824f)) (q (w 0x1c3420b85b082f3 0x239c09081190796 0xd9443b8bdf0852 0x1df43b181fd0442) (w 0xdec18486ff0e4a 0x1e409c4119870a 0x1cba03cc6ff0e7a 0x80438c8f010616))) (q (q (w 0x7a438a87fb1e36 0x108c1fd83fd1692 0x1e6c3f787830f1e 0x1c0c16489228243) (w 0x30ec28180b71452 0x27044738a6b023e 0x1cf4343868b0d3a 0x1e6c40c86ff0efa)) (q (w 0x20b4435413980f2 0x2cc4083810f11ce 0x141a0bdc3091cd2 0x2e243d0880b02ee) (w 0xe8420f81e9021e 0x1a2c27b817b17c2 0x2a5435186a5048e 0x1cf4466877f1196)))) (q (q (q (w 0x299c3f786ff0efa 0x206418486bb0f8a 0x35ec1cb41778f36 0x3ccc5e882b50482) (w 0x22e4184835502ee 0x4411380130002 0x2d5c1fd887082ef 0x1fbc3c1878f0846)) (q (w 0xe0c7a4417b8f36 0x5e40bd837d0333 0x22c462288bb03fa 0x4c3358011117a) (w 0x1e6c3f786ff0ec6 0x1bc46c341cb844e 0x23343bf8a951442 0x80618487c514ce))) (q (q (w 0x424482811904b5 0x1aec0bb81cb0402 0x89c00886ff0002 0x1a94281809a8213) (w 0x91c343868b0d3e 0x23ec3c685cf027a 0x42447e84110022 0x1f14533879b1032)) (q (w 0x26e45c8309044e 0x3142084c0c11e5d 0x138c27084491822 0x1bd40b18b0c8233) (w 0x110433d864f098a 0x1e0c418887308be 0x26c009808706f6 0xfcc79982b5020a))))))))) (q (q (q (q (q (q (q (q (w 0x22e43c1878f154e 0x314a043c4130002 0x1c43344105967e 0x19ec03b8ebb018a) (w 0x295447784930e1e 0x23ec14c80f111b2 0x10440e38ccb12de 0x4c1aa801111fa)) (q (w 0x26e04382270136 0x23ec1f9806d14ad 0x22e404d86ff0efa 0x21c11388fd0826) (w 0x21e5a4868080db 0x361a04dc3f712dd 0x128427040c59dde 0x1b42318012827b))) (q (q (w 0x1b4008809b0002 0x22e204dc0130002 0x23f43e28a67018a 0xd5404d834d0b9a) (w 0x403682270026 0x185482d8ad48027 0x26e00988a680db 0x31616e8e4d04e1)) (q (w 0x1b9445c83131191 0x3fca0b1c0110136 0x20643e487d5159a 0x13fc3e28a670f36) (w 0x72e124842e82ef 0x8064668a9515a5 0xabc13481ef1521 0x3ccc55382b506f6)))) (q (q (q (w 0x23fc10087830f1e 0x1f1453380110036 0x22e4270848d0dd6 0x72c00081630136) (w 0x72e51f81638022 0x104a103c257073d 0x1aec0e588b9046a 0xaaa0b1c00102c6)) (q (w 0xe9c0a041cb8022 0xb744b181d31f96 0x2b7210fc211039a 0x1bec08388690f3e) (w 0x88645f884f05a6 0x2c521812f1835 0x84400683d9100a 0x1bec1748740825f))) (q (q (w 0x7c41178c25056a 0x1b9403b89d70422 0xe9c110812f11ce 0x27c0a0837b0766) (w 0x3410f80770492 0x26c10881cd13ae 0x312097c00102c6 0xdec339421f8422)) (q (w 0x92404f81cb0282 0x344eb812f043e 0x4be00081630136 0x28fc00886bb0459) (w 0x5060098001025e 0x5041088a3f0189 0x1bfa062c12f02c6 0xe541bd8107051a))))) (q (q (q (q (w 0x3140508323075e 0x504108812f13ae 0x29f40b440a182c6 0x25bc3c6800b0492) (w 0x44062c31d0056 0x4be00980a1114e 0xabc53e840d03e1 0x296447782412066)) (q (w 0x173c270848d02ee 0x25bc3c688fb0492 0x138a0a0c4110056 0x7c420682af1322) (w 0xb940a08a550c3a 0x42ec896f0492 0x7c008812f11fa 0x284453802b1172))) (q (q (w 0xe941e6412f8026 0x25bc3c6824902d2 0x16c66541638056 0x58c00f81c712de) (w 0x16e0088013114e 0x111a050c0a1025e 0x4be0e28bef1852 0x7145f789f5088d)) (q (w 0x1b6c29f844682c7 0x18fc6d78d190daa 0xe241d3812f09c2 0x2a0b4c0b1001a) (w 0x28404f800d02c6 0x3dc0b241778136 0x4945e286b70912 0xecc5fa8b0514fa)))) (q (q (q (w 0x15cc2b780c881ef 0x239c43984ff15d2 0x2c477817701ee 0x2c400680111172) (w 0x27c12480770dca 0x26c00081cd02d2 0x58c5ba40b18142 0x1bac00d800b168a)) (q (w 0x2c401680a10002 0x2c4375813d0136 0x6c016800a8193 0x4f604d80b10dd6) (w 0x110c0c28bdd01f5 0x59643486f881f7 0x26fc0888efd10c9 0x3ec0b287c90df2))) (q (q (w 0x3dc0b181e511ce 0x3de00d801118a6 0x41408480e503e1 0x92409e80f7088a) (w 0x73401680c900ee 0x28400080b10dd6 0x304103402d8136 0x2c6050832903e2)) (q (w 0x7c2064c5150435 0xc8c064810902ce 0x2c51f8a550962 0x295425880b10193) (w 0xb4000800d147e 0x3cf2016c09b0142 0x322c0f885dd0182 0x41ce81cd01ef)))))) (q (q (q (q (q (w 0x26c01682110142 0x47968e6c81f7 0x26c01680fb07c6 0x50447e402d8142) (w 0x73400880c51172 0x4c01688a70002 0x8441ce80f6818b 0x28400081cd018a)) (q (w 0x322062c013114e 0x295425880b100b6 0x314000800d147e 0x4c050802d114e) (w 0x16e00886dc805b 0x286606864f1075 0x104c01686e508b5 0x308422340b19172))) (q (q (w 0x3cc7df80370916 0x20cc00581251372 0x332c00f81c7001a 0xde3c683b312de) (w 0x123432685cd1399 0x36c407864f0dde 0x203418282410486 0x29a45a78421139e)) (q (w 0xb14350878313fa 0x1aec016819d11fe 0x104c1f984ff0bbe 0x22e420886e511de) (w 0x4404d8001006e 0xb2058ca3f0162 0x135c0fd40c58862 0x4c00888b1119a)))) (q (q (q (w 0xcd407440c9805a 0x138c0308cf081d3 0x23f42e7819281ef 0xb405886a114ce) (w 0x2d427040fb8022 0x3cc0c289b90352 0x6c5ee800b024a 0xecc4b781c7001a)) (q (w 0x5fc13e40b58f1a 0x22e401688ef0826 0x23fa082c0b111fa 0x2fc408280b51cbe) (w 0x1a8453380fb11f6 0x26c09b80010bba 0xb405888fd0496 0x2d600880c51172))) (q (q (w 0x23bc0bf80b914ad 0x65a05cc8fd14aa 0x2e2062c78d0036 0xb400888b9016a) (w 0x118401640b18162 0x1b9445c8413016b 0x3d7c10c85f68173 0xc54553885d06f6)) (q (w 0x3400888cd0016 0x1e3c00d80b10136 0x3ee000802d0f06 0x1cec33d80771e4d) (w 0x232c54a8c0d0c9e 0x1e6c3f786ff0ec6 0x3ca40af8edc820b 0x32fc3b38cb914ae))))) (q (q (q (q (w 0x32c0dd8f3307e6 0x3ec12581050016 0x26c00680111172 0xb405c80010162) (w 0x284255401b8036 0x2c445c88fd0496 0xb405c801b0826 0x138403b86fc8037)) (q (w 0x1bfc33e8c51056a 0x28601680111162 0xb402d8a4713cd 0x177464581f304aa) (w 0x1b9400086150142 0x231a02dc0b10036 0x16c45c833d016a 0x3cca00dc01b0022))) (q (q (w 0x23f412583f304f6 0x295400980c90dfe 0x22e4016801b0172 0x16e62884e08037) (w 0x193c2468d191619 0x1ed2050cc0d14b2 0x28406281e70962 0x23ec01b88fd0496)) (q (w 0xecc665801f001a 0xde4b78f5f0f1a 0xd440388c9f0361 0x3b7c3b7845103e2) (w 0x185479685891f22 0x22e41d98f5f006e 0x443c68ccb12de 0x4058802d0136)))) (q (q (q (w 0x12a00dc01b038e 0x104c04d801b0022 0x23bc370895a805b 0x74c3728263146e) (w 0x23ec3c683b3012a 0x29f44d340378822 0x236401b800b0bee 0x6c3e487c70766)) (q (w 0x4c453800107ae 0xde01680110f1a 0x41c5f286d9171d 0xddc1b885f70bfa) (w 0x250c2e781f30bc6 0x1e341d9803711fa 0x1f7c4a088d9089e 0x6c208801111f6))) (q (q (w 0x4c01688a70002 0x4a41078376806f 0x2f441fa81ce8097 0x2541b882ff0632) (w 0xfcc7a9869d1ada 0xecc02588b90016 0x229c51f88fd0f1a 0x1f84008802d0026)) (q (w 0x1e341d98413006e 0x4c01688a70022 0x39445ed40378002 0x4c45382cf020e) (w 0x1f243e3801b11b2 0xc3204ac41111f6 0x4a40178af70206 0xbe00988a7038e))))))) (q (q (q (q (q (q (w 0x25447e824b1741 0x26e204ac8fb1172 0x2542fb81250462 0x1e341d98ccb005e) (w 0xb400988a70022 0x68a017c0370002 0xdc417f83f31e62 0x1f144cd878d0766)) (q (w 0x6c752829c812b 0x7cc04a409b858a 0xdc01784130136 0x4445c87df1352) (w 0x4009802d114e 0xde008896e805f 0xea46f44095805a 0xa94092800b03e2))) (q (q (w 0xebc0258d3b081a 0x6c108823b0f96 0x25447f802f003e 0x229c008878d0766) (w 0x12e0008013005a 0x69c27f818911dd 0x3f417f868b00c6 0xdc42fb85cd0016)) (q (w 0x6c69d8abf1d8e 0xecc665801f038e 0x443c68b3b0822 0xa7204dc013114e) (w 0x7cc20982c50122 0xbc3cd88190136 0x23643ef89a9012a 0x12c00d800111fe)))) (q (q (q (w 0x28651f809b805a 0x7c1b886951a75 0x26c59d83b30036 0x1e3404a88ff005e) (w 0x440008013114e 0x298c30f402f805a 0x7cc0f0875b14ce 0x28447e824b005e)) (q (w 0x12c00d88d91172 0xbe00888ff0136 0x2a025c0110f19 0x49453c4095863e) (w 0xd04372800b00b2 0x444b780f11172 0x4c45383b3005e 0x250c19b809480b3))) (q (q (w 0x1c94209805911fa 0x332c47d844f0dfe 0x229c02583b307ae 0x25bc20880010026) (w 0x44016801b11b2 0x285c2f1404b805e 0xc42e78d87056a 0xc645c802f11fa)) (q (w 0x2d3c08e85310285 0x5fc27f8e51107e 0x2fac01886e511de 0x22e481088fb089e) (w 0x1f543e387b30d76 0x25043508a672086 0x24400084110fbe 0x12c008802d11b2))))) (q (q (q (q (w 0x1c40d840318036 0x26dc5fa8c9f01fa 0xecc2c48f91178a 0x71c008878d1996) (w 0x1854009802d114e 0xc6000802f0062 0x28fc52a81910291 0x23f4249861e8097)) (q (w 0x1ec40258e8f147e 0x236420888fb0fbe 0x1e341d981e70036 0xc400988a70022) (w 0x40168037005e 0x53c11f81f08037 0x332c3c6801b0c22 0x71c45380370062))) (q (q (w 0x4c0088001005a 0x461e48001805e 0x242a009c6e70001 0x28ec341401b9742) (w 0x2084455890f0cee 0x6c489402d8f06 0x23ec5d28c0c8037 0xc63748000805f)) (q (w 0x2017c02f11f9 0x100c00040378636 0x16620480008097 0x204ac25d0001) (w 0x63c000409b84b2 0x2c60c680008143 0x205ac18b0001 0xf9c00040b9830e)))) (q (q (q (w 0x3262038000818b 0x207dc1830001 0x44129410387d2 0x446008830e820b) (w 0x2094ca870001 0x31c000413787c2 0x4f612f8000818f 0x20a0c3df0001)) (q (w 0x27fc00041438816 0x53e15880008293 0x20afc9e30001 0x336c0004165983a) (w 0x5a6413800082cf 0x20bbcd570001 0x445d6417f9a66 0x6166b280008307))) (q (q (w 0x20c3c2d90001 0x36cc00041899c22 0x63670280008317 0x20c7c6270001) (w 0xb8400041919c5a 0x60600881808327 0x20cbc2e70001 0x267c000419d98d2)) (q (w 0x6a675c80008347 0x20d8caf90001 0x2fcc00041bb8622 0x73658980008397) (w 0x2007c00f0001 0x1a400041cf85f6 0x74e1da800080d3 0x20f0c3c50001)))))) (q (q (q (q (q (w 0x9c00041e78fba 0xe0088002804f 0x2012c0250001 0x2f5400041fb87b6) (w 0x86e1f28000840f 0x210fc53b0001 0x40400042218fa6 0xf601e80008203)) (q (w 0x93a113c5c70001 0x2ac000422d8022 0x64d980008157 0x33202fc01100bd) (w 0x4409c40cd8022 0x4e615f81f08023 0x227c456816f1099 0x34c624868a82df))) (q (q (w 0x7aa117c11501a2 0x47c61d836500ee 0x73a0f5c77d0e7a 0x1a1211ac3b119fa) (w 0x242a11dcc491c42 0xe1c200423d9fea 0x91e156896e8487 0xba125cba11151)) (q (w 0xab2127c0130482 0x1a7c19042538026 0x240c3c1882104a6 0x95e1c38b6a84ab) (w 0x966120809b062d 0x5ba12ac2550251 0x88a0b7c6f9023e 0x88e78080230fea)))) (q (q (q (w 0x303a12dc81b0459 0x16540e0425d9f76 0x29c066807714ee 0x11fc120848d0932) (w 0x232447e88ff005e 0x1cf44778129055a 0x1f7c40187831062 0x23fc15688c9017a)) (q (w 0xc400986ff0f32 0x33403d40a7914e 0x206c11689e9062e 0x236473e837f011a) (w 0x1cf440180bd014e 0x1bfc3ef88c90f32 0x1aec00988fd055a 0x23bc47f88a704aa))) (q (q (w 0x13fc094407b8062 0x924271844916c2 0x139c53d40a78822 0x2e3c387877908f2) (w 0x29c46c8e7d089e 0x4c47e82ad12de 0x23bc03d8411023e 0xc445388ff11f6)) (q (w 0x19f42fe868280f7 0x138c2e2805a814f 0x44e089894284ab 0x1c2415a80a70251) (w 0x23244538903138a 0x29e3c18821055a 0x1be43fc80151975 0xd6478d85e91016))))) (q (q (q (q (w 0xe14439801106ae 0x27a403c812106f6 0x29b405386bb0252 0x1f7c46487991282) (w 0x23f415688590dfe 0xc445388fb11de 0x1ec009809d0cd6 0x71c080896e8023)) (q (w 0x4603d809d0022 0xdfc0468e7d04b5 0x23bc46c88fd13d2 0x1f7c39e8803114e) (w 0x4401881290dfe 0x3944094407b8026 0x23643e4811f0f8e 0x104445388fb11de))) (q (q (w 0x46018801100f6 0x10fc2d68657027d 0x13f428281110ed6 0x32dc4e686870be2) (w 0x1bfc3cc83550d3e 0x1f7c4a087831042 0x23bc47d879b1032 0x7446489e911fa)) (q (w 0x1ec34b841080f7 0x4c477890313d2 0x1ee09480110062 0xdcc0f981070225) (w 0x7c40c483a7039e 0x23611a8249032e 0x2b840818daf193d 0x7c43218189027a)))) (q (q (q (w 0x3411a8249032e 0x44e1248196814f 0x7400f80a712dd 0x4262228108814f) (w 0x7c41d389db025d 0x86c04f823502a6 0x7c41d381ce8243 0x65e11a80c704ce)) (q (w 0x24a12dc5cf04a9 0x41c1bc81f304e6 0x332049c0770df2 0xb4c0e8883917c2) (w 0x3c01787df1282 0x27a403c801d1192 0x2a007c8fb11fa 0x7c203cc00d0242))) (q (q (w 0x1e407281630212 0x3040f84079846a 0x86c0a781910183 0x24c32140cd8016) (w 0x2e4444480cd0012 0x239c53584ff05fe 0x23442c800f00f2 0x1f243cd87d51032)) (q (w 0x29c47d88ef11fa 0x4c0188235001a 0x8b2007c01100f6 0x4624985cf08a6) (w 0x113c27f84930ef1 0x23f447d88ef11b2 0xdfc00840798822 0x1f7c4df87b31006)))))))) (q (q (q (q (q (q (w 0x39f446c87c91036 0x1e447d88ef11fa 0x4a40188013001e 0x23c45d088f2801f) (w 0xd4c21686b28023 0x3d41bd83eb006e 0x109c41c81f11d46 0x31c15a82611636)) (q (w 0x1e63c1878f027a 0xc9a008c01111e9 0x22b203dcb2d0d1a 0x22b2046c8ab0496) (w 0x24e45788ab14e6 0x31c103840f03e1 0x39442258904814f 0x2232008c01104ba))) (q (q (w 0x2202066cf851736 0x233446188c70b86 0x426143885481cb 0x48615282a70311) (w 0x784612820f044d 0x28400541218242 0x47c5b041638162 0x239c47788a709fe)) (q (w 0x138c13385fa8323 0x17741c981910892 0x78600780310026 0x4a2107cddb1199) (w 0xc412c41e183c2 0x2daa0f0c1e1045b 0x734646424b9386 0x24c0c681f90496)))) (q (q (q (w 0x63c09483eb02e6 0x3c00981e10206 0x7260e48d5e83f3 0x642125c171118d) (w 0x3dc221894d0892 0xc9c0a7809f00ce 0x177400783930016 0x23fc4e281d084b3)) (q (w 0x7c408988591192 0xc40b98259006e 0x7840fc800f0736 0x74600985dd04a6) (w 0xbfc45389c506bd 0x378c0f986ff0efa 0x94c0fc85dd001e 0xa9411942598026))) (q (q (w 0x824168832704c6 0x3c0e8825903da 0x74609481e103f2 0x15e0e88b6300ad) (w 0x119c402826709c5 0x7e6448896283c3 0x170408389f91145 0x31540f18a0311de)) (q (w 0x131c2618c3f11ce 0x1124270848d0966 0xec33d82a309c6 0x14409b873703c2) (w 0x27402b813d0062 0x86c06380dd03e2 0x74404d85dd07a6 0x80c45040dd801e))))) (q (q (q (q (w 0x229c12b88c88407 0x86c03c867a8413 0x26c2ee800f06de 0x15c0e880511192) (w 0x220412580e480f3 0x95e0b885c28497 0x22ac45088a510fa 0x23e412b889284b3)) (q (w 0x230a12bc90f11c6 0x97646688c70896 0x9741c38bf90d05 0x17f409688e70406) (w 0x1cdc03c88e7163e 0x744007803100a2 0x37402b809b0bba 0x1e622588ee80af))) (q (q (w 0x25bc04e88d90062 0x71c208810111fa 0x74404d8057013b 0x240c1f5820880af) (w 0x3760078399031a 0x231c0af85af0365 0x40a0d9c0311102 0x37602b81d101ba)) (q (w 0x152450282f3088d 0x3f440ae85bd0466 0x1ad41e38159028e 0xc407680df03e2) (w 0x63417182af0866 0xe640808b6300f6 0x3b602b800f03a2 0x28a0a3cbaf001d)))) (q (q (q (w 0x54c2b280a51402 0xf440bb800901be 0xe64193867f03e2 0x41c56340a3801e) (w 0xabc010807702d2 0x232445383871796 0x28c01b800b1206 0x51c1b7814105fe)) (q (w 0x3c02b80ed0062 0x74400985dd01ba 0xd7c0f98c248043 0x1bfc384877d056a) (w 0x92c12c8257070e 0xbfc2ee81470042 0x4c06e80ed0062 0x9da010c1d100ae))) (q (q (w 0x239c46488a7070e 0x54c612807703e6 0x3c1cc81f107a2 0x57c52040a39206) (w 0x2941c38426814b 0x1dd40ca8a330f1e 0xad4453811f06ca 0x2c1e7814f03e6)) (q (w 0x239c17f80a3006e 0x28e481800f0736 0x29644f811f0365 0x1dc0ca8127055d) (w 0x47c1c38ac706c2 0x28c096825d0406 0x3b4018802111ce 0x15c0e880dd05fe)))))) (q (w 0x744009809d0026 0x15e06280218252 0x239c405811f114d 0x273c2cd88ee813b) (w 0x280c45387db0e6a 0x1f9c10140a391ce 0x1bb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936696433977102327948),(1,1992482575180009390086),(6,136903090692231),(7,1884206),(8,56829365177535489631433529885989355542),(9,235),(13,74962256289156282127835178),(14,1581239),(15,1761313),(16,136351656919086),(17,2878016373708214689802),(18,117661637206151),(19,1049439330035351702),(21,113811735502881),(22,614090803668837654076144377962),(23,1080992568865349674),(24,219),(25,71334740857013389673750668),(26,508942495175147534),(27,12148170899),(28,2332742040212813377453618920423446),(30,1062944630352519214),(32,1121523315238363289),(36,58830448975883),(37,12953559221),(38,47832447057934),(39,8523382168583398432918),(40,1941675),(41,1085464275340427320),(42,11437499269896189689875),(43,136351657058350),(44,12685058205),(45,1085496168627691662),(46,9187564034427402395801),(47,3911173644627768205335),(48,113813211979915),(50,10470228001),(51,1080969475833340048),(52,136901480046743),(54,75264524655623514420068519),(58,108203325485551235583762470),(60,981847947866726479),(61,7121262966002171396211),(62,2398324453952643661847),(64,4362469405),(65,7637843837314480750634),(67,33853797224871844670578728),(68,614090803521155609590000640032),(70,72544183289032224123830314),(71,614090803521047484716036775968),(73,74962256307204765497393206),(74,15772000427),(75,299616249887921613549110247446),(76,981890282352754721),(77,15771983918),(78,117659958247450),(79,113809051181102),(80,14698111115),(81,65894353195201739515756570),(82,7084369465204395212832),(83,1121502421564260398),(84,117659959230615),(85,6678442016945235763340),(87,833264898251276334),(88,14698111123),(89,50029926727699),(90,14698127515),(91,517972787932028935),(92,10537361547),(94,11806425149669825126432),(95,7084342435913606955041),(96,1085466478122434606),(98,1400987),(99,11611234350),(100,12953559197),(102,7707909931336695674129170871582747),(109,7464223873909382567510261274902572),(110,579421832443605242671085649946),(112,343),(114,70730204155719030908911642),(115,1121523314097201198),(116,7464223873909345674026512506363952),(120,132503030603822),(123,8523350638984000815243),(125,10537361555),(128,132504104468526),(129,103366039781530),(130,1342130966025822218),(132,916150590515741776064360628240),(133,36572404331758890657112070),(136,1378131176279400466),(137,113811064496174),(140,108207753240108960928555046),(144,824257149509181486),(145,7708226809830834997905606394257465),(148,114),(149,9150666051479267237934),(151,75264524570040276549542003),(154,1080943082922696719),(155,1548459),(156,810742502336348206),(157,109416420787237731149889578),(158,11476754478),(159,66528171884636),(160,1548467),(161,12684992669),(162,981847946591658006),(164,101167351931027),(165,127008090284239),(166,911199131667600883336635883628),(167,113811265773614),(168,986407080079597715),(170,916150590958427589092915658802),(171,8855491124144945102947),(177,14698111110),(178,106115221553325),(179,990891434562527379),(180,118210788769938),(183,594269254011587443161366265870),(185,1040455770146414638),(186,66196068168295132548989075),(187,6936795525814429106327),(188,91277847448042775972798509),(189,19940691821694616254342440043199905824),(191,6936795525814429106322),(192,3320540048901900681222),(193,168229104672791),(194,15571148966),(195,106115221528622),(196,100617327837352),(197,136902150955161),(198,12953559208),(199,227),(200,981902378725695558),(201,986385086827159598),(203,1121496924005982254),(204,487304290122605574295806784790333489512486),(206,1085496714423672977),(207,66498484158208914511577236),(208,75263602079690012673384598),(209,10537361542),(210,1117006517242740825),(212,106114483224721),(216,106115221397657),(219,1121528813870022824),(221,1035946124077326383),(222,58830449360938),(223,50184320121860138040179832348880232454),(224,157232310468622),(225,1053962173397303322),(226,1121528812796452979),(228,1080977173220040750),(229,136905372786857),(230,12684951709),(231,136901547188390),(233,8892154900677513232430),(234,9187523502031762809013),(240,8523413693780991500334),(243,132504104444049),(244,222104838832168),(245,1072109273029487190215083016224),(251,31131758528153741401669642),(252,8597223183673839435822),(253,1040432129304059950),(256,896339319089429803098037633088),(257,70730204155713530599497782),(259,136902151151776),(261,57494912166266088324436146942078353434),(263,109416420616103693820362794),(264,127005875298350),(265,127004801294382),(266,9150666051479267647654),(267,8523413684433464639535),(268,1035920284480225327),(269,94018043166766),(271,7121262953906067153042),(272,106114684551325),(273,59485386977857125768589656700469043210),(275,100617327558790),(278,131955221159982),(279,111834272426507672301527059),(280,126455045496879),(281,113259563843727),(282,136901479964718),(283,58337607533373880695701652),(285,916150591106109664907825397814),(286,9150639029324633497699),(287,8892371075658583056529),(289,36572404367796484708712462),(291,128652524503073),(292,113809185431598),(295,131956831772787),(296,916177787546131378791088799762),(297,1581102),(298,108207753240108960928555106),(300,8634058124476749676598),(301,886437914542972607927528808551),(305,93469629595694),(306,7261682063566002567025611843829807),(309,817072465820229513076214489098),(313,97317987409966),(319,8634112120938537115735),(327,72544035498868365467181078),(336,97318256042030),(337,97318255845422),(340,106114751766574),(342,15705055278),(343,96768432914478),(345,103915459821614),(348,100065155407904),(352,8560329705972183662639),(355,508963386433069073),(358,1121502421899747473),(362,792727003308638254),(363,33852284366665173325643792),(365,9187564044321865908271),(366,1040432130646196270),(367,1044962122311065646),(374,4169342506458975125510),(378,1080963428250681391),(380,4464621029224144437255),(387,74962256293718160435380270),(394,35737282281489),(395,1080992568060788778),(402,1040455772025577518),(405,235847391854606),(409,299615645646305169030603210792),(412,9150670556728431075470),(413,517963990765641781),(421,1035925232282550319),(422,9187564043226314096687),(437,103371201177185291808202822),(438,1121523315976249390),(439,1040455773166034990),(442,7932924208294592069678),(454,1053956123802296367),(455,1053962720872063023),(457,74962256293718162583183475),(458,1040432131183132718),(461,1040445324785672238),(465,9150666030035837517881),(469,544998782937825309),(470,579421832738861276574572347418),(471,1040432681274720302),(476,8523413693780991590447),(477,1035941725024346159),(481,75264192533143952200892568),(487,932338592495321134),(490,1040455770548789294),(494,61057026490673648194641966),(502,13577312604388730609711),(503,1121530461325533337),(504,1040455772629164078),(508,9187564043226314006574),(511,1035913683047817277),(514,8892371088853662048302),(520,704545),(525,299608391316660265001536274438),(530,1441187618913386528),(531,1441187618644951072),(552,9187564043224837619865),(573,614090802119094909275252056096),(576,108206498447123605403295782),(589,517972787999858726),(614,517963990832963606),(631,5030631855191235327246594361122848),(648,355820107911782432),(655,981902380739747955),(659,981902380672106611),(665,508950192964624416),(666,4422102624257213091369524367876211),(674,465519862336850895076083253388),(680,1540279456911474758),(682,846825948315481241548315213846),(685,614090802672497257325397401632),(698,2029376059480614297610),(709,8523413693780991590577),(710,43433863675930),(711,1693419988063158360),(715,111829881506892948152139803),(717,12765664863547799822362),(719,1558295504352788506),(721,127007485706326),(729,14943150779229098213398),(734,14832844956),(737,481935193209544730),(741,8043645207331847995452),(747,14832845001),(750,15705333875),(760,113652235457531251960594505),(770,72544072590571531473723507),(777,15053083657681976754216),(786,8486326530504804843567),(792,126034796857422979273547858),(813,63779258458189),(815,75264524642109967228846195),(824,1657386792527921200),(831,950359589014364275),(833,1693419988063158328),(843,544998783407841367),(848,3408064),(859,134704402956403),(860,61964384938171274156474513),(865,1693419988130267224),(866,1693419988130267192),(867,1693419988130136120),(886,66498484090639526938230929),(890,208914994790460),(892,2147663886),(893,2398328957551801188366),(894,15975173128199684227086),(895,432),(900,544971292731113504),(905,218254266155014),(906,213308745809960),(908,222652312666118),(909,224851335921670),(910,224853617901608),(911,3449143),(913,12147884065),(915,2957639),(919,30790016974870),(926,3547423),(927,216057524879400),(932,1035927976699158551),(933,3186983),(937,3186987),(942,113808983547975),(945,3547439),(948,3186995),(958,3547447),(961,413),(964,292760367212527630),(966,12886147105),(972,3547457),(973,420),(976,3318099),(982,32039633624114613744893962),(985,3514703),(988,3187027),(991,3383639),(993,522480784801194034),(994,416),(995,3514711),(996,428),(1002,3514715),(1005,1288077325875019802),(1007,424),(1011,47832447057946),(1015,3449191),(1017,9187559539076595622088),(1025,3481963),(1029,2147696662),(1033,5276061569846257909786),(1036,3449203),(1049,129206508986507),(1051,463901001410535466),(1052,35738154827808),(1057,9150454358654194024600),(1065,113259361722383),(1091,69823509831548701609443443),(1105,117659959230487),(1114,702628070041542716),(1130,75264635322563962112106638),(1160,157240296472590),(1162,10470162465),(1165,463901001343385614),(1168,136354877808745),(1169,35737349390365),(1172,3449209),(1174,1918673077040220094479),(1184,3481959),(1185,517972787932479526),(1187,544999334170386520),(1190,9150666051479267770566),(1195,75264635128894884081246356),(1196,11142297321521979711530),(1198,11806425149669892284448),(1202,13892698183),(1205,63779392602162),(1207,12886081569),(1210,12765664862997775097882),(1216,13577348635934796931113),(1217,869298093518168209),(1235,75264487744095128156168307),(1236,3481903),(1242,463901001410535438),(1247,3514655),(1248,1121530462063755417),(1254,63779392733266),(1256,127008023109774),(1258,1080930438875078768),(1259,1499200),(1260,7600878292671192629274),(1263,1121523313761656947),(1266,13208413754460270542886),(1267,26391433527334),(1268,128658296430691),(1271,14631010331),(1281,14631010397),(1289,136905372786737),(1295,8486484158686758821927),(1299,70730646814484068185931814),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1305,3416435),(1312,1666398390298755122),(1320,13208332681418425950255),(1326,43433863675926),(1331,3416427),(1335,11142342363015744405542),(1337,544998784414605372),(1342,100617461899411),(1354,8634112159971199967296),(1360,106115020226720),(1369,105563586494497),(1370,109412029935226482185691215),(1373,66528171720760),(1380,1441187618644819997),(1381,995415378779332723),(1385,1630365194696540234),(1386,136905372786864),(1389,916150591327488634579128811570),(1390,1040449725517127830),(1391,34759827421229969580310534),(1397,1072111384775679615552410804238),(1398,1085494518957400233),(1401,66528171753532),(1402,8043748803868984664179),(1411,1121528812594897041),(1413,136904768421977),(1416,1396163716932059174),(1418,13208413754460270772294),(1419,11806461178467179749408),(1436,136905372827879),(1441,1053962173465329862),(1442,1085496166949920910),(1443,14020070494803673833564),(1446,1117005965138223182),(1447,517964540790104090),(1449,106114483200145),(1451,35737886392352),(1453,284758549830683712087677796358),(1454,1072111387911702669827462397966),(1455,86447346507247450219020379),(1456,47834259308566),(1457,132504104607790),(1460,127008760782983),(1461,35738154893344),(1464,63779258589276),(1467,1103481976277581939),(1468,14020507366507517141052),(1474,1666430276203339874),(1475,134704335847539),(1477,30830486416546749686562822),(1481,69520835551190734189486122),(1485,1711431637659377756),(1486,1745010702),(1487,33853944816841031007174696),(1488,517976086736068650),(1489,1085494518957662409),(1490,16108044397),(1491,797193762584780814),(1492,132506721984657),(1501,126456051392551),(1504,869298094323687584),(1505,127008761258150),(1506,1121523862913581171),(1518,121510733349021),(1520,1612345298024603689),(1525,1540294300318351379),(1527,136903762043084),(1528,1121523315976560841),(1533,7637816817918155997217),(1542,517973337956999210),(1545,1288059731944095769),(1553,1044962122311327951),(1554,96768433111086),(1564,13208413748962376736809),(1565,1288077325875019790),(1571,121510599155912),(1572,8634112154473641828406),(1589,1040455772629557383),(1593,10201727009),(1594,1040449725315375251),(1602,13208386729564038815782),(1605,1121528813870399654),(1609,886401642377635721902182293551),(1610,1121528813870399686),(1613,12886179901),(1615,136904768463029),(1627,1441218405574549536),(1628,1747432393037717551),(1629,222657211752454),(1631,1819489987075645487),(1633,113812741644303),(1637,12886179873),(1643,106114214731921),(1664,1053963823470960778),(1669,1121502421430042769),(1672,12766074726298262585422),(1685,927847080649941007),(1686,164378196393990),(1692,8855473083357954695207),(1693,8523413693231168536710),(1704,75264155684704447117074579),(1711,16107815056),(1725,136905372336297),(1752,8634058125027780444298),(1756,132504104632497),(1757,106114953126033),(1759,927841582420713487),(1783,4464621008333423632416),(1784,508942496047685664),(1792,128103306305670),(1808,1116992770998689846),(1812,13872496542763753201720),(1837,132506654875817),(1856,8486186851289478258711),(1860,9150620988537844391975),(1864,1396163716999208998),(1865,6125438744705404038538038238920710),(1874,13824811023),(1879,539805937133561809179447034001),(1880,891425033308082321392344514600),(1885,1067448230181216398),(1893,1040432681274703918),(1897,127007485730951),(1903,1121530463808970936),(1920,213858702778378),(1932,28110587807869520008265734),(1933,891425031574052344718489354278),(1940,222654258888719),(1942,136905372786861),(1955,1010267275345448851108805279782),(1967,136905372278929),(1970,1121528813870096557),(1986,1080983767806246939),(2013,1080992567254687822),(2014,9150512907648506642489),(2017,130304208887976),(2020,1558304301049856011),(2022,108203104088588605979025455),(2024,869298093987930257),(2032,869293696008650897),(2038,66498041350774506225090708),(2041,12765664862997775466522),(2046,136901614207129),(2068,1504245711217672239),(2070,1040455771018895529),(2082,1288079523153321998),(2083,508942495779250208),(2088,1121502422705283248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3b607180eb0ad1 0x3ec05c839b0015 0x19442d7813e824f 0x1f9c45688ab114a) (w 0xe4c47381271112 0x840b5800f1206 0xc400985dd00ae 0x222404080e4824f)) (q (w 0xabc15a81c90346 0x704473807706de 0x840b5800f0416 0x26fc01885dd00ae) (w 0x4c09387c90faa 0x3c1cd81628103 0x68c63a80a2824f 0x3c1cd816b05aa))) (q (q (w 0x4b60108057024e 0x4b42c581a30145 0x840b5839b024e 0x4c2ee800f00ae) (w 0xdbc4ec88e68147 0x2840c980f10016 0x204010816b0162 0x4c2ee800f00ae)) (q (w 0xe1c02940a18146 0x17bc2b58ba901ca 0x30940b580ed0aca 0xb5407580fb01c6) (w 0x3744734053801e 0x3ec119825900a6 0x5ac15782d51206 0x4c04080570042)))) (q (q (q (w 0x224a029c0a10146 0x243c47c88e30b86 0x2c612c80e50e12 0x1dc48182430405) (w 0xdbc13188e7075a 0x3ec05c800b0426 0x14c15a8b630162 0x4c2ee80a30142)) (q (w 0x840b5800f0102 0x68c665405380ae 0x58c04c408184a6 0x5ac0d1888912ea) (w 0x4ac3e487d50822 0x3c00985dd04a6 0xb5204cc0530042 0x25bc66580f101f6))) (q (q (w 0x14c0e380990202 0x8609480570042 0xc1c10a902d1d95 0x3c010818f0422) (w 0x155434188ec80a7 0x1e3c3c987bf1252 0x25bc33d82b5084e 0xdec202803100a2)) (q (w 0xdd40838d3b024a 0x1124014800b075e 0xc940c485fd004e 0x4f42ee8aed0bea) (w 0x275c00e809b018e 0x3c01080530422 0x41c1bd86fa8053 0x3c41ca83af12de))))) (q (q (q (q (w 0x30940e98077056a 0x275c00e802905ba 0x3c01080530422 0x3841b540218252) (w 0x239c36d80298ad6 0x2a429a83c280a3 0x11240288ffd0692 0x414401b81f909c6)) (q (w 0x31c1b681f1026e 0x3c010803103c2 0x147a028c09b0bba 0xdc1a980ef0d62) (w 0x228c7fe80f500a7 0x14403b86f9020e 0x7c409b803103c2 0x3c04d85dd06da))) (q (q (w 0x86c1168021018e 0xa601488e680a3 0x62c22386b900cd 0x14c1a980a90d62) (w 0x12ca029c0f9006e 0x3bc2708acb033e 0x3e40298ffd0152 0x14e09b8031006e)) (q (w 0x3340b88b7111e5 0xdac2b586d70d3a 0x2743e388311f0a 0x280c47387c90f06) (w 0x2d5c05240578062 0x7c402b837b076e 0x31c04d85dd06da 0x86c09e805311ce)))) (q (q (q (w 0xad4063836d03e2 0xa842fd84491786 0x844e8809b0bba 0x8b400780510546) (w 0x23d4328867080a3 0x47c5b084ff11e6 0x11243c1880d0406 0xc447382b50bfa)) (q (w 0xdbc1ea85f50bf6 0x1774007821307e2 0x1ac44ab40538136 0x3e402c81751d5e) (w 0x2fc4665878d12de 0x71c01b800f0042 0x71c053822d00af 0x7c4029821b00a2))) (q (q (w 0x8404d85dd06da 0x14606280c7001e 0x14e44386050265 0x7c4159809f0015) (w 0x1440c7817302fe 0xcfc46a4067801e 0x5cc0e6810316ee 0x26604f8263031e)) (q (w 0xedc0818b7711a9 0x172a04dc2630096 0x15ac0a240a187d6 0x28408183430a92) (w 0x228c35888e70b7a 0x3dc22286b107de 0x27c04c809b05fa 0x19c0f7800b029e)))))) (q (q (q (q (q (w 0x63c0b980530a4e 0xc4028800f0042 0x5dc33f8adc80cf 0x39c0f881430206) (w 0x7ac453409988ce 0xae4270409b8dfe 0x26c14181af1a02 0x5cc0e6810305fe)) (q (w 0x37c47380130bba 0x5cc0f881cd0206 0x8404c80130bba 0x240188051001e) (w 0x326c2e5409980ce 0x840208d51030e 0x5ba04fc5dd001e 0x26a050c3eb031a))) (q (q (w 0x1dc050810305fe 0x2c2c1b5409b855e 0x1f245ab87c706f6 0x98c27184490bde) (w 0x228c2c381608147 0x17ec01986f9088e 0x37c051807704e6 0x78c0818177014a)) (q (w 0xaa41408283050a 0x44c5f8809b056a 0x5cc0f8809f11ce 0x842de80510bba) (w 0x7c4089803b001e 0x4c2ee817317e2 0x14400780210132 0x172a019c0670062)))) (q (q (q (w 0xee00780210082 0x138c03b82490141 0xec47380290892 0x12c1a3834f0dae) (w 0xdc08183eb00b2 0x84033803303da 0x5fa014c03100a2 0xab40f24033839a)) (q (w 0x69c0d784c9007a 0x15942c28bef00e6 0x80a01dc1430042 0x1bfc3be803d9622) (w 0xec4738d3b03e6 0x5dc17f867f01be 0xcc0f881430206 0x3c00985dd02e6))) (q (q (w 0xce014803100a2 0xee50189ef0385 0xc401480130066 0x10617f803c8067) (w 0x30941ee82ad05f9 0x5a40d785ef188e 0x27045f7813300d6 0x1b5430d800b0026)) (q (w 0x19e00780210dae 0x239c69d81f30079 0xcfc37f877d00ce 0xbfc01b8343068a) (w 0xc400780590206 0x4c0c781ef03da 0xce01480510066 0xa401980130075))))) (q (q (q (q (w 0x31d402940298062 0x4c2ee8031013a 0xce014816b001e 0x5ac01dca030385) (w 0xcc01881a30026 0x63c5b440298052 0x4e2019c21304c6 0xf612381130492)) (q (w 0x734020c0410205 0x104437f877d03e6 0x19e1568cca80a7 0xc401e8d3b00a6) (w 0x7c00985dd02e6 0x3c02880330052 0x14e0d18066807b 0xcc01480810079))) (q (q (w 0x2aa01ec00f00a2 0x2c3c6896f00c6 0x71c10380571996 0x16402040578042) (w 0x34ec0f980310822 0x3c2ee801f00ae 0xf437f877d00ce 0x3c02880330052)) (q (w 0xa400980530026 0x4a400780510066 0x3c0e581b68053 0xd1419f8ede8067) (w 0x68c036803a807b 0x327c01e810302d6 0x6141fc82130066 0x185400985dd0062)))) (q (q (q (w 0x3c01080290252 0xa0c0f285448053 0xde401381210282 0xb7c1d9801d03f6) (w 0x4a461280130bba 0x73c1d380af032e 0xa400780210422 0x40c0a181f0804f)) (q (w 0x65c11a802700d2 0x8440e783a7015e 0x9e014800f0042 0xde409083cf1abd) (w 0x2acc37d810703f6 0xdec4eb801d004e 0x309415a80770766 0x73c1d380af032e))) (q (q (w 0xa400782110042 0x743c68812804f 0xad41d9837b13ae 0x9c0b58197184a) (w 0x840e783a7015e 0x30400780290422 0xe9c0578197184a 0xa41088235039e)) (q (w 0x23e2007c00f0042 0x2de447e402196be 0x29cc45a88f2804f 0x242c16388628053) (w 0x8466b818c8067 0x23d201dc0c90062 0x222401d80290756 0x1f244df83eb0192))))))) (q (q (q (q (q (q (w 0x8dc421403b8062 0xf65a981db03e2 0x1064c18fe11fa1 0x8447e8a03168d) (w 0x37c56d803d0082 0x40c0bf817705fe 0x20c43e489bf0076 0xc43cd88190f06)) (q (w 0xa601480328043 0x23d401dd04510bd 0x24c4448029026a 0x1f244df83eb0192) (w 0x20644f486868053 0xcc710403d8f36 0xbfc56d803d0d3e 0xc401080290206))) (q (q (w 0x4c3cd8819049e 0xfac0134021801e 0x21e2019c0c90053 0x36ec4478c13059a) (w 0x32401988ad1f0a 0xef417884328067 0xd7c740872e807b 0x229c028c79b0e3e)) (q (w 0xbac0b2805386f6 0x10417f803d03e2 0x1f244df80330206 0xc400987831062) (w 0x1e0c41880268067 0x223a013c0c907d6 0x9c09a88f50076 0x9e3e489bf0192)))) (q (q (q (w 0xef421982391789 0x18a435b86d48077 0x14c7f685d70fe6 0x5345cd403d8316) (w 0xefc47e8a030ca2 0x10d41bd80508083 0x241a028c1df114e 0x59409a88ad174e)) (q (w 0xf402883bf0082 0xbfc06f803b03e2 0xcc013810302fe 0x1e0c40688310062) (w 0x3c12780210026 0x9e04788ce8043 0xce69c83a31d21 0xee0e381a71995))) (q (q (w 0xe0401180b3145d 0xaec4a38e2908ea 0x1a7c17c808513ca 0x231c48d81fd12b2) (w 0x208446588d3113e 0x1f7c4a089a90f06 0x3ca432d826a807b 0x7a4042869f0f5e)) (q (w 0xa6c7448a1f0e3a 0xb1453783fd07f6 0x1f7c4d4803d08f6 0x1460448b92807b) (w 0xf4029c55b119d 0x25a01ec05109a2 0x3a2450f8749036a 0xb14537829b12b2))))) (q (q (q (q (w 0x229c20887df1352 0xcc02bc00f1192 0x1c7c01e8411114e 0x7c410e86e50f36) (w 0x84007862f012a 0x2e84465403d8482 0x23402880531bde 0xa3a00dc02d0036)) (q (w 0x47c01880570746 0xf4046801b0822 0xf61208021001e 0x14637c805f0381) (w 0x234c44f8c931199 0x8ac1f640539196 0x2504009805280af 0x16600780538fbe))) (q (q (w 0x6c32880571461 0x22c0658013005a 0xfac19a86fd02fe 0x16423d9047058a) (w 0x3c3c186ff101a 0x84013803d0042 0x14c0194027801e 0xfb201ec79b0e3e)) (q (w 0x203400786511242 0xf4009802d0f06 0x9c20888a70066 0x84007879b0e3e) (w 0xce3a98104804f 0x2ad418187bd04a1 0x47c0118a310e36 0x93401c822f0236)))) (q (q (q (w 0x2e844a186010c06 0x23341328a9503fa 0xf63ef89411196 0x5fa029c0e91209) (w 0x256474982410196 0xdf4045805303fa 0x411c05e86fd07d6 0x1bfc01e82c51be2)) (q (w 0x26a43c1880d0f1e 0x1d746df40578fbe 0x2b4c14b894300ee 0x312404688ab006a) (w 0x299c02b88a9113e 0x1aec00986a11466 0xc0c1be835e80af 0x5e40cc817a80b3))) (q (q (w 0x4c02fc157121a 0x26a44a0871f00b2 0x34e446787df0f36 0x3c02b88ad120e) (w 0x9e01386bb0042 0x2d6a02bcbbb001d 0x250c301836508aa 0x233413281fd1742)) (q (w 0x28c447e40679196 0xe0c185808b00d3 0x1645378365053a 0x19c16280571d22) (w 0x229c208800f023e 0x1c7c3ef89411352 0x23fc00980578f36 0x28c2010c021004e)))))) (q (q (q (q (q (w 0x144117811b057a 0x1f244df86f9136a 0x1e6c38f80591032 0x239c1e0805c804f) (w 0x3d7c42d405d90ea 0x1f244df805080cf 0x32e4780836280a3 0x34ac7de80590e12)) (q (w 0x214048879b0e3e 0x1b1c23e808680b3 0x1e3c4108b170d8a 0xe041af406b870e) (w 0x30e40f4406d8606 0x93412285cf0e32 0x246c028822f0236 0x20643ef89410df2))) (q (q (w 0x1e6c38f81fd00da 0x1f7c4a0811880e7 0x279c13a892c8103 0xc2c61c8a31181a) (w 0x20446e81550b9e 0x1cc03b808b0122 0x1c7c3ef894100da 0x3c0fe879b1032)) (q (w 0x93438d8f46810f 0x246c117811b0452 0x1e6c40c86f9136a 0x1f7c4a081fd0bca) (w 0x1fc5d488628113 0x243c2f285fd0112 0x19ac0fe8087047a 0x21e00787df1282)))) (q (q (q (w 0x1fe43dc8cbb0a0d 0x14ac23e860f0fea 0xd7455d86c512d6 0x1e0c41081f506b6) (w 0x1b12047c11b0d3e 0xa7c518838b0452 0x24e047806d053a 0x30ec0e0822f0236)) (q (w 0x20843e489bf0df2 0x1c7c3ef89a90f06 0x1a7c482879b1032 0x24419c88da812b) (w 0x21c485809500ee 0x8a043c66b001e 0x42c54a8a270be2 0x25043c18821045e))) (q (q (w 0x7f43cd88190fbe 0x214048808b0d3e 0x2594513409580e6 0x2541b14097870e) (w 0x1cc03b8059012e 0x2560fe879b0e3e 0x1dc04884e311c5 0x243c52880890892)) (q (w 0x25043358095047a 0xaf403540958fbe 0x242c465869f0e12 0x1e0c3358087012a) (w 0x1145174087801e 0x30340de80b70cb2 0x130478c40459236 0xc1988af30dea))))) (q (q (q (q (w 0x644a1409581b2 0x704024809503fe 0x20c43e489bf0df2 0x17c43cd88190d0e) (w 0x1e0c41087df1282 0x1dc19c8dbe812b 0x22bc71088ab012a 0x21c454823b1892)) (q (w 0x3c009879b1032 0x8ac74840978042 0x179478d847708ae 0x17204cc1fd14a2) (w 0x26fc37c8c3b021e 0x1fc033405d8f92 0x1442e7808880cf 0x2060fe808080a3))) (q (q (w 0x112044c00f00ee 0xcbc5f080459462 0x202c1b1836501aa 0x3f344a184770446) (w 0x21404488dd0b9e 0x7f4028808b0122 0x1f7c4a086bb0cd6 0x26e007879b0e3e)) (q (w 0x32ec0d68bdd11e1 0xffc65f81d700de 0x2d5c42d83eb07f6 0xefc132831516d6) (w 0x1b4c36b85fd06f6 0x7142c28565170e 0x46c08788e710ea 0x30ec0e081f1020e)))) (q (q (q (w 0x1f244df805d0df2 0x26c00787df1282 0x11cc0a884b280bb 0x1c0048e0102b6) (w 0xa2c75d817f0186 0x19ec22282891f86 0x2c1c27084e300b6 0x216c0f88b4505de)) (q (w 0x24403f806711b6 0x3c04d805d00ee 0x2601080970026 0x11dc114871b0c25) (w 0x250c24d829d0032 0x1dc12d8dbe80bb 0x2600488a680cf 0x1074112826d05ad))) (q (q (w 0x25bc05689b51236 0x19ac4da82b50872 0x2362037c37b038e 0xc0c03780910112) (w 0x47c0fe836306ca 0x1e6c38f8411114e 0x8400988fb001e 0xcc38a40098012)) (q (w 0xce5d088fc8043 0x23f40ee807510f5 0xd9403d810f05ea 0xbfc01b833f086a) (w 0x250401982410206 0x12c3cd871f0fbe 0x22c022403383fa 0x2b6c0398c390616)))))))) (q (q (q (q (q (q (q (w 0xcc4898157121a 0x20643ef8941065a 0x16cc47840338f36 0x7a438a80311e02) (w 0x26040178245049a 0x241c482890b0ca2 0x1f244df832d0066 0x3a92017c783101a)) (q (w 0x7f44da894312ca 0x23ec0259051056a 0x414417a80bb11fa 0xbe025802f040e) (w 0xe2019c4770045 0xf430185330046 0x9343cd88191006 0x1f7c4a08fcd08ee))) (q (q (w 0x16201bc1fd1286 0x244c46780730ab6 0x7f4016801b006e 0xdc04280208037) (w 0xe0c537802704de 0x1e3c01e8df112ba 0x1f7c40189a90f06 0x860fe879b1032)) (q (w 0x1aec010805f119d 0x26a419681fd0036 0x14a00dc7df1282 0xb146f8895d070e) (w 0xbc00d89071196 0x6e3c1880d0f1e 0x2c5414b84490105 0x1dc3ef894100ea)))) (q (q (q (w 0x4c00d88a68043 0xa6a00dc009001e 0x239a013c7df1352 0x34b4082402d825e) (w 0x45402a402f808e 0xe60259050806f 0x91412681f50ae9 0x26a4013829d0df2)) (q (w 0xbdc01c403d8fbe 0x1ae45f5802c80a7 0x21d40f480fd1e52 0xe0c44583eb07fa) (w 0x248c41c837b070a 0x112402988cb16ae 0x1fc46d885b09c6 0x3c01e80770122))) (q (q (w 0xb63e487c7065a 0x161444581d70341 0x3c04473887502da 0x30ec0e08107021e) (w 0xf63e489bf0df2 0xf414a80371e51 0xc5465f8cb910b6 0xb415a80391196)) (q (w 0x6c004832d010e 0x2414007879b0e3e 0x1094466402d8026 0x2174082805304de) (w 0x1eac3fd80990b9e 0x1fc389871b0eaa 0x19ac01b808b0122 0x26d402186bb03fa))))) (q (q (q (q (w 0x1e0c3c78009106e 0x1e6c38f87df1282 0x4c043800f005a 0x96c466403d8036) (w 0x28ba021c0771a56 0x21402182bd056e 0xcb401b80510116 0x1c7c3ef89410cd6)) (q (w 0xad401c81fd0f36 0x2404386bb007a 0x3c01680130036 0x91411781f6805b) (w 0x9c14e86f9049a 0x1e6c40c87df1352 0x1f7c4a08066804f 0xadc0fb403d9156))) (q (q (w 0x1aec01c805d113e 0xe615a866b065a 0x22bc11d8e210129 0x9c11780490072) (w 0xcb401e86f90382 0x1f7c4d487c9137e 0x3124454879b1032 0x6c009802d1156)) (q (w 0x1c8a00dc009001e 0x9e0e38aa105ee 0x22c021838300d1 0x20dc4da8e91006e) (w 0x250420888fb03fa 0x3c3cd871f0fbe 0x241968013004e 0x112016c01b114e)))) (q (q (q (w 0x289c466806f002a 0xdc20e8225152a 0x104447d81fd1d22 0x9c007879b0e3e) (w 0x24196802d0026 0x40a00ac01b114e 0x42013c04b1782 0x9041c7811f071a)) (q (w 0x1f1c02b81ef004e 0x240e384110f92 0x54009801b114e 0x2600a88ff001e) (w 0x1aa008c1a903e1 0x204007401b8d3e 0x294401985e4804f 0x7f43ef894102ae))) (q (q (w 0x250c3008022805b 0xb40fe88fd1f9a 0x16343ef8941004e 0x70404280771016) (w 0x23ec0b587c9137e 0x8e00780090026 0x23747e680331285 0x250447d81fd0046)) (q (w 0x214405858d0fbe 0x4c3e489bf0382 0x8e007800902d6 0x23456982970901) (w 0x299c3cd87ef115a 0x22ac4548c490f8a 0x228403b825500ee 0x3124454858d0382)))))) (q (q (q (q (q (w 0x1e6c39e87ef0046 0x24009816b0dfe 0x1f6c2d14023801e 0x3a013c6ff0e7a) (w 0x1f414e402d8772 0xde02688e68067 0xb1415e801b1225 0x105427787830a22)) (q (w 0xa7c136802e8073 0xdf4564402f853a 0x124c78081811972 0x159c2249029092e) (w 0xb1448688790b0a 0x43c08a81070066 0xa4020403d8236 0x20c440688730316))) (q (q (w 0x62c43c40298f06 0x232401880291f0a 0x7043cc87b3007a 0x1f244df8c3b11ce) (w 0x1bfc3b186f9021e 0x235a014c00f0026 0x62c01884f71a22 0xd42c288c30aca)) (q (w 0x239c01488df10da 0x1be461d8107021e 0x3c3e487d5137e 0xbb2014c00f1d4a) (w 0x23bc5a3824d0b56 0xc447e8903062e 0x46c08a87831062 0x24a01ec00f0df2)))) (q (q (q (w 0xf4486891313aa 0x177c3c188210efa 0x46c08a86ff0ec6 0x26fc0e08c3b0df2) (w 0x87a01ec00f0f92 0x220c0ec81ab01e6 0x1bd42d4819b07d6 0x238c461886d027e)) (q (w 0x5ac01e8fbb169a 0x26fc37c81c1021e 0xe43c188310f92 0x3a01cc00f0bbe) (w 0x8c01480391d4a 0x1a7c04940298026 0x20843be88d3119a 0x45437f87630f06))) (q (q (w 0x2f7437640398236 0x2b241f5889303ae 0xf637f879916d6 0xd6c020ca31053d) (w 0xf4027404386fa 0xfec65f8cbb11f2 0x21ec431804316d6 0x43c08a8107121e)) (q (w 0x26fc0e0816b0236 0xcc15e82c30f92 0x3c37f87630df2 0x177c01982bd0036) (w 0x1d8c00786f90f06 0xe2c518401b8dfe 0x23c362829f00da 0x17f447e89030d3e))))) (q (q (q (q (w 0x6c01c8e5b0582 0x1e0c410877d0bbe 0x3c0e0834d0cd6 0x46c08a86ff0ec6) (w 0x30ec4738ba30df2 0x3a942ee87c9137e 0x4c00780230052 0x1a2c1ae802e8037)) (q (w 0xb456e85cd09ee 0x47c08d81c111ce 0x1d8c40c8107022a 0x1bfc3cd86f9137e) (w 0xa6317800f0f92 0xa42ee802d006d 0x11d40598b8a8053 0x239c0a2819111de))) (q (q (w 0x21426885df0062 0x1dc01381b90116 0xa400985dd005a 0x229c00780230036) (w 0xec410681ce8037 0x1bfc5758a5c8047 0x236416280278122 0x3c00d801d1192)) (q (w 0x24445ae402991fe 0x2544e6402d8e7a 0x5ac1958760805f 0x9e44298103053a) (w 0xd9c56a82b505de 0x7540f88bc51eca 0x8c64a865f03e6 0x4c2ee86151916)))) (q (q (q (w 0xce00780290036 0xfec0bd804903ed 0xadc06788fd0b9e 0x7cc02e403796d6) (w 0x173c1bd8049039e 0x33c35d88fd006e 0x1d8c013858d14ba 0x19ac47d80910dfe)) (q (w 0x81402040378026 0xe615e8cb90e96 0x3c6c23b872708ad 0x22c14a8943190a) (w 0x1a945c2403d8b9e 0x1740f981f706f2 0x70408380cf0092 0xadc15e803d0df2))) (q (q (w 0x1d8c3e489bf0b9e 0x1e6c40c87ef0dfe 0x73c3fb8eb0807b 0xfec1bd8be10e7e) (w 0x1aec41c8b5707fa 0x2362020c79b0fde 0x3c01989d7006e 0x6fa019c0290036)) (q (w 0x32fc65c87190e96 0x18d43434037857a 0x5c0889029053e 0x32e401c87690032) (w 0x32dc34f88fd002f 0x1ecc2ef83551206 0x1e6c40c87990f92 0x1d8c52e858d019e))))))) (q (q (q (q (q (q (w 0x4c01380910dfe 0x6c01989d7001e 0x9e082829e8033 0x20643e487b3002d) (w 0x24437f87630f36 0x35c06a8a40802f 0x202c37c808b0216 0x25aa01cc79b1032)) (q (w 0x42a021c0d101a6 0x6446c40458116 0x233454a802e8033 0x232c469869f0026) (w 0x6c00e83551a56 0x12e0198019001e 0x10f42968b9f027d 0x1da40888a410a0e))) (q (q (w 0xaf465f8cb90f42 0x1e6465b86fd056e 0x7dc3a98026809b 0x1d8c37e82b71972) (w 0x15342f086c2804f 0xa7c0888a410d0e 0x5f40238769009a 0x70437e80271972)) (q (w 0x20843b187c9137e 0x32dc3cd88190f06 0xe402186ff0f32 0x1a1c0c18b6a804f) (w 0x1c6435283fb0eda 0xadc02e81ff03ee 0x242c11e86fd0092 0x2443cd8819121e)))) (q (q (q (w 0x163406786ff0ec6 0x5c37e404794ba 0x33c37f8091120a 0xba00bca5d0b1a) (w 0x9e34f80270b9e 0x11c34f8cb7002e 0x5e37f87990122 0x9c01c80430089)) (q (w 0x5c46d88e3169a 0xcc00c804b0026 0x19ac00d8355001e 0x1bc45b540178052) (w 0xa440e78c0d06f6 0x1cfc3fb8f1b03e6 0x1e6c3f786bb0d4a 0x6602082bd056e))) (q (q (w 0xc417f8597118d 0x1be40e081070c4a 0x20643e489bf003a 0x275c00d40298f36) (w 0xce08b80b2805f 0xcd41fe8ba501b5 0x1aec8238df1058a 0x23fc0078783101a)) (q (w 0x284c01640458bbe 0x11c03b805a808f 0x4c00780450c2a 0xbc00d80170dfe) (w 0x189400c8b84808b 0x41c486890702ae 0x1e6c40c86f9006a 0x8640f689a6808f))))) (q (q (q (q (w 0x3c823837b039e 0x113432b8ade8093 0xf44e68943181a 0x10400c82950526) (w 0x124486890702ae 0x3c02380850116 0x6600686bb09a2 0x43443a803d10ed)) (q (w 0xfec65f8719023a 0x73c1bd83b316d6 0x35ec1138219007e 0x41c06782b50c4a) (w 0x3c37c81c1005a 0x1bfc3e489bf0d76 0x193c09d402d8cd6 0xa54149867b0bce))) (q (q (w 0x73c1bd8b57056a 0x17f416d8449091a 0x1dc02d84e309c2 0xbc0228019005a) (w 0x1e6c3e287ef14ce 0x5c00684d1001e 0x2daa006c0130036 0x32ec0f483910676)) (q (w 0x23d415b82bd023a 0xd43c4891311d6 0x1be40e080311192 0x3c00e87c9137e) (w 0x2d840dc8ff28033 0x138c2708449091a 0x1f5446288c709fe 0x42a016c0770f92)))) (q (q (q (w 0x23b434f80390086 0x41c0a2402f8116 0x89c0a48373034a 0x2d3a01ec5df0016) (w 0x11245b081b90de6 0x1f0c07b8443129a 0xe4c3cd88190212 0xa020c4ff00ee)) (q (w 0xf447780410066 0x411c6f8837b066a 0x22c042835511fe 0xc403f802d005e) (w 0xe4c00e8c6b0032 0x5c009800f0bba 0xa200cc00d0036 0x1d4100820f052e))) (q (q (w 0x233446588cf152a 0x1e6c3f7801d11a6 0xd2014c7c514ce 0x23f448189e90042) (w 0x3c01488fb11fe 0x5c00680190026 0x11a40b440198036 0x640128131000e)) (q (w 0x1e22003c01b002e 0x47408581c1006e 0x1f244df8039022e 0x1bfc3cc8cb70ec6) (w 0x1e0c410858e8033 0x17f4481814b0ad6 0x8600985dd1846 0x275c481801911cd)))))) (q (q (q (q (q (w 0x177c1aa800f0042 0x6600b800d0036 0x22c02180030d0d 0x9c65b869f0072) (w 0x275c48189e911f6 0x1e641aa800b007e 0x6ec3cd88190dfe 0x19ac007803115ea)) (q (w 0x5c0068019000e 0x239a001c0130036 0x240c4f488ef0d2e 0x6400980030062) (w 0x4448a4003801a 0x3f846394007838e 0x81c003818b0442 0x464ef800d838e))) (q (q (w 0x104447e807911b1 0x5e00980310006 0xbdc66b8aa1000d 0x1e0e3891500ca) (w 0x79c11087231b71 0x73a003c1c7000e 0x342c00640198766 0x330c2cf401b838e)) (q (w 0x863e487d5173a 0x4c2ee8ed3042d 0x229c08f8b610892 0x23bc27f896f002e) (w 0xc40018411001e 0x2e407f803a804b 0x2fec00580f700c6 0x8c1d98149039a)))) (q (q (q (w 0x25bc00b80250056 0x8e001878d1996 0x232416284190665 0x1944539865b1302) (w 0x203400988fd0d3e 0x8c48188ff0f06 0xc4001800f11de 0x145b48db08047)) (q (w 0x4c2ee8217129a 0x7400b81910892 0xc018801f0022 0x82002c023001e) (w 0x2fa008cb610892 0x8c41a58bfb00c6 0x47c0b580108043 0x1400b88a70012))) (q (q (w 0x104401888ef09fe 0x8400540238006 0xac1d980190292 0x1400b800f0046) (w 0xc3c68ccb12de 0x251c09188c88043 0x240c2ff86830d3e 0x203447d88ff0042)) (q (w 0x143c188311042 0x31ca010c0030822 0x6c1de89150362 0x2eec24d400d801a) (w 0x16b43d688fb1242 0x3fcc47f84750a62 0x64447784cd0b36 0x7c3e487d5001a))))) (q (q (q (w 0x229c08f8b9d010a 0x240b58411003a 0xc40028021003a 0x5c2688003001e) (w 0x13240b3800a800b 0x3cb422881f100c2 0x267698f5f1672 0x20cc0058a7d03e1)) (q (w 0x2e3c68ccb033a 0x2fac2a8811d0835 0x363e487c716c2 0x7345fd80710001) (w 0x3422484e31686 0x3f2431885ab0b5a 0x71c3e487c50faa 0x13fc769878d1996))) (q (q (w 0x2c47e869f0822 0xc44778025047e 0x71c76980091206 0x332c002801712de) (w 0x42000c0030f1a 0x5ac05a88ef09fe 0x10444538015023e 0xc0008ccb002e)) (q (w 0xeec00c4009800a 0x4c13f400b9ebe 0x2c481803111de 0x3c3c680010012) (w 0x144b780170822 0xc00280070006 0x252 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h40 h48 h55 h59 h61 h62 h79 h95 h112 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,Z937,(R u62 Z1520 62),Z2653⟩,⟨⟨(R u15 Z309 15),Z3946,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1113 82),(R u98 Z1828 98),Z2921⟩,⟨⟨(R Z506 u66 66),(R (R Z4138 u48 48) u112 112),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1236,Z2077,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z643,Z1398,Z2257,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),(R Z1628 u31 31),Z2691⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,Z1156,Z1880,Z2969⟩,⟨Z532,Z1274,(R Z2112 u97 97),Z3335⟩,⟨Z707,Z1420,(R u125 Z2308 125),Z3637⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3884,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1023,(R u98 Z1735 98),(R u125 Z2735 125)⟩,⟨⟨(R Z401 u104 104),Z4063,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1189,(R u34 Z1922 34),Z3091⟩,⟨Z590,(R u82 Z1319 82),(R u98 Z2158 98),Z3489⟩,⟨(R (R u15 Z748 15) u31 31),Z1440,(R u63 Z2394 63),Z3718⟩⟩,⟨⟨⟨Z244,Z3915,Z244,Z244⟩,Z1064,Z1779,Z2782⟩,⟨⟨(R u65 Z441 65),Z4111,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z613,(R (R Z1364 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3542⟩,⟨(R (R Z826 u79 79) u112 112),(R u125 Z1482 125),Z2598,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,Z1532,Z2657⟩,⟨⟨Z316,(R (R Z3952 u48 48) u112 112),Z316,Z316⟩,(R u82 Z1120 82),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z513 15),Z4155,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1248,(R Z2088 u33 33),(R u63 Z3271 63)⟩,⟨Z653,Z1402,Z2269,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),Z1643,(R Z2696 u114 114)⟩,⟨⟨(R Z351 u79 79),Z4044,(R Z351 u79 79),(R Z351 u79 79)⟩,(R Z1176 u95 95),Z1888,(R u62 Z2978 62)⟩,⟨Z546,(R Z1286 u81 81),Z2117,Z3385⟩,⟨Z719,Z1425,Z2329,Z3644⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3896,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1037,Z1746,Z2745⟩,⟨⟨(R Z405 u104 104),(R (R Z4070 u48 48) u112 112),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1196,(R u98 Z1948 98),(R Z3096 u59 59)⟩,⟨Z595,(R u82 Z1328 82),Z2166,Z3496⟩,⟨(R u15 Z778 15),Z1447,(R u63 (R u15 Z2401 15) 63),Z3724⟩⟩,⟨⟨⟨Z281,Z3924,Z281,Z281⟩,(R Z1074 u81 81),Z1790,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1218,(R u40 Z2017 40),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z617,Z1370,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1494 u95 95),(R (R Z2620 u55 55) u59 59),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,Z961,(R Z1548 u126 126),(R Z2671 u50 50)⟩,⟨⟨(R u15 Z320 15),Z3958,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1130,Z1855,Z2948⟩,⟨⟨(R u15 Z519 15),Z4162,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1259 u17 17),Z2094,Z3319⟩,⟨(R Z666 u79 79),Z1407,Z2276,Z3615⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,(R u82 Z999 82),(R Z1653 u95 95),Z2706⟩,⟨⟨(R u40 Z363 40),Z4050,(R u40 Z363 40),(R u40 Z363 40)⟩,(R (R Z1180 u95 95) u119 119),(R Z1901 u97 97),Z3007⟩,⟨Z558,(R u18 Z1293 18),(R u34 Z2128 34),Z3452⟩,⟨Z723,Z1429,(R u62 Z2348 62),Z3684⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3903,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1046 u17 17),Z1764,(R u62 Z2755 62)⟩,⟨⟨(R u1 Z420 1),Z4076,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,Z1958,Z3117⟩,⟨Z600,(R u82 Z1334 82),(R Z2191 u59 59),Z3506⟩,⟨(R u15 Z783 15),Z1464,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3737⟩⟩,⟨⟨⟨Z288,Z3930,Z288,Z288⟩,(R u18 Z1083 18),(R Z1795 u97 97),(R Z2881 u55 55)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1225,(R u40 Z2030 40),(R u62 Z3195 62)⟩,⟨(R u15 Z622 15),(R (R Z1389 u95 95) u123 123),Z2231,Z3566⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1503,Z2636,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z966 u81 81),Z1618,Z2680⟩,⟨⟨Z332,Z4030,Z332,Z332⟩,(R (R Z1151 u31 31) u55 55),Z1872,Z2958⟩,⟨Z528,Z1265,Z2103,Z3325⟩,⟨Z671,Z1413,(R Z2297 u61 61),Z3619⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,(R u82 Z1009 82),(R (R Z1657 u95 95) u128 128),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z385,(R (R Z4056 u48 48) u112 112),Z385,Z385⟩,Z1185,(R u40 (R u34 Z1906 34) 40),(R (R Z3017 u114 114) u126 126)⟩,⟨(R Z563 u79 79),(R u18 Z1305 18),(R u98 Z2151 98),Z3464⟩,⟨(R u15 Z735 15),Z1436,Z2364,Z3697⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3909 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1053,(R Z1769 u33 33),(R u62 Z2762 62)⟩,⟨⟨(R u1 Z426 1),(R (R Z4105 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1210,Z1997,(R Z3121 u123 123)⟩,⟨Z608,Z1344,Z2198,Z3536⟩,⟨Z815,(R (R Z1471 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3936,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1103 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,Z1229,Z2065,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u15 Z631 15),(R (R Z1393 u95 95) u123 123),Z2243,Z3577⟩,⟨Z926,(R u62 Z1510 62),(R (R Z2645 u119 119) u123 123),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3806,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z940 u17 17),Z1527,Z2654⟩,⟨⟨Z310,Z3949,Z310,Z310⟩,(R u82 Z1114 82),(R u98 Z1829 98),Z2922⟩,⟨⟨(R Z509 u66 66),(R (R Z4139 u48 48) u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1239,Z2080,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z650,Z1399,Z2258,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R Z1629 u31 31),Z2692⟩,⟨⟨(R Z347 u79 79),Z4039,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1158,Z1881,(R u62 Z2971 62)⟩,⟨Z536,Z1277,(R Z2114 u97 97),Z3337⟩,⟨Z714,Z1421,(R u125 Z2319 125),Z3639⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1025,(R u98 Z1736 98),Z2736⟩,⟨⟨(R Z402 u104 104),Z4067,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1190,(R u98 Z1936 98),(R Z3092 u59 59)⟩,⟨Z592,(R u82 Z1322 82),(R u98 Z2160 98),Z3491⟩,⟨(R (R u15 Z749 15) u31 31),Z1441,(R u63 Z2396 63),Z3719⟩⟩,⟨⟨⟨Z275,Z3916,Z275,Z275⟩,Z1065,Z1780,Z2783⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z614,(R (R Z1366 u31 31) u59 59),(R Z2218 u111 111),Z3543⟩,⟨(R (R Z827 u79 79) u112 112),(R u125 Z1491 125),(R (R Z2615 u55 55) u59 59),Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3823,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z951,Z1534,Z2664⟩,⟨⟨(R u15 Z317 15),Z3955,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1121 82),(R Z1850 u104 104),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z516,Z4156,Z516,Z516⟩,Z1251,(R Z2089 u33 33),(R u63 Z3273 63)⟩,⟨Z654,Z1403,(R Z2270 u112 112),Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),Z1644,(R Z2697 u114 114)⟩,⟨⟨(R Z352 u79 79),Z4045,(R Z352 u79 79),(R Z352 u79 79)⟩,(R (R Z1177 u95 95) u119 119),Z1892,(R Z2989 u50 50)⟩,⟨Z547,(R Z1287 u81 81),(R u34 Z2119 34),Z3424⟩,⟨Z720,Z1426,(R u62 Z2335 62),Z3651⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3900,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1038,Z1751,(R u125 Z2746 125)⟩,⟨⟨Z406,Z4073,Z406,Z406⟩,Z1197,(R u98 Z1949 98),Z3111⟩,⟨Z597,(R u82 Z1329 82),Z2170,Z3498⟩,⟨(R u15 Z779 15),Z1452,(R u63 (R u15 Z2402 15) 63),Z3725⟩⟩,⟨⟨⟨Z282,Z3925,Z282,Z282⟩,Z1076,Z1791,Z2859⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u40 Z2018 40),(R (R u125 Z3175 125) u126 126)⟩,⟨Z618,Z1375,Z2223,Z3559⟩,⟨(R u82 Z906 82),Z1500,Z2623,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,Z962,(R Z1551 u126 126),(R Z2673 u50 50)⟩,⟨⟨Z323,Z3959,Z323,Z323⟩,Z1132,Z1866,(R u125 Z2955 125)⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,(R Z1260 u17 17),Z2097,Z3321⟩,⟨(R Z667 u79 79),Z1410,Z2281,Z3616⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,(R u82 Z1000 82),(R (R Z1654 u95 95) u128 128),Z2710⟩,⟨⟨(R u40 Z373 40),Z4053,(R u40 Z373 40),(R u40 Z373 40)⟩,(R (R Z1181 u95 95) u119 119),(R Z1903 u97 97),(R (R Z3012 u114 114) u126 126)⟩,⟨(R Z559 u79 79),(R u18 Z1297 18),(R u34 Z2134 34),Z3460⟩,⟨(R u15 Z725 15),Z1430,(R u62 Z2349 62),Z3686⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3906,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1048 u17 17),Z1765,Z2756⟩,⟨⟨(R u1 Z421 1),Z4077,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,(R u40 Z1962 40),(R (R Z3118 u123 123) u128 128)⟩,⟨Z605,Z1337,(R Z2193 u59 59),Z3517⟩,⟨(R u15 Z785 15),(R Z1468 u31 31),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3738⟩⟩,⟨⟨⟨Z293,(R (R Z3931 u48 48) u112 112),Z293,Z293⟩,(R u18 Z1087 18),(R Z1796 u97 97),Z2898⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,Z1226,(R (R u40 Z2033 40) u48 48),(R u62 Z3196 62)⟩,⟨Z624,(R (R Z1390 u95 95) u123 123),Z2232,Z3572⟩,⟨Z917,(R u62 Z1504 62),(R (R Z2641 u119 119) u123 123),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z967 u81 81),Z1620,Z2681⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,(R (R Z1153 u31 31) u55 55),(R Z1874 u33 33),(R Z2962 u123 123)⟩,⟨(R u15 Z529 15),Z1267,Z2106,Z3327⟩,⟨Z681,Z1414,(R Z2299 u61 61),Z3620⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3881,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),(R u34 Z1720 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,Z1186,(R u34 Z1910 34),Z3071⟩,⟨(R Z564 u79 79),(R u18 Z1306 18),(R u98 Z2152 98),Z3465⟩,⟨(R (R u15 Z745 15) u31 31),Z1437,(R (R Z2376 u112 112) u126 126),Z3704⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3912,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1057,(R Z1770 u33 33),(R u62 Z2767 62)⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1211,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨Z609,Z1349,Z2200,Z3538⟩,⟨Z817,(R (R Z1473 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3747⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3938,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1107 82),(R u40 (R u34 Z1811 34) 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z492,(R (R Z4135 u48 48) u112 112),Z492,Z492⟩,Z1231,Z2067,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u15 Z632 15),Z1394,(R Z2249 u48 48),Z3578⟩,⟨Z934,(R u62 Z1513 62),(R (R Z2646 u119 119) u123 123),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u17 17),Z1528,Z2655⟩,⟨⟨(R u15 Z314 15),Z3950,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1115 82),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4153,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1242,Z2083,(R u63 (R u62 Z3268 62) 63)⟩,⟨Z651,Z1400,Z2259,Z3593⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R Z1630 u31 31),Z2693⟩,⟨⟨(R Z348 u79 79),Z4040,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1161,Z1882,(R u62 Z2972 62)⟩,⟨Z541,(R Z1282 u81 81),(R Z2115 u97 97),Z3339⟩,⟨Z716,Z1423,(R u125 Z2321 125),Z3641⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3886,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1027,(R u98 Z1739 98),(R u125 Z2743 125)⟩,⟨⟨(R Z403 u104 104),Z4068,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1191,(R u98 Z1937 98),(R Z3093 u59 59)⟩,⟨Z593,(R u82 Z1323 82),(R u98 Z2161 98),Z3493⟩,⟨(R (R u15 Z750 15) u31 31),Z1442,(R u63 (R u15 Z2398 15) 63),Z3721⟩⟩,⟨⟨⟨Z276,Z3918,Z276,Z276⟩,(R Z1071 u81 81),Z1781,Z2795⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z615,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3546⟩,⟨(R (R Z828 u79 79) u112 112),(R u125 Z1492 125),(R (R Z2616 u55 55) u59 59),Z3769⟩⟩⟩,⟨⟨⟨⟨Z88,Z3826,Z88,Z88⟩,Z952,Z1538,Z2665⟩,⟨⟨(R u15 Z318 15),Z3956,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1126,Z1852,(R u125 Z2944 125)⟩,⟨⟨(R u15 Z517 15),Z4158,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1254,Z2091,Z3317⟩,⟨Z663,Z1404,(R Z2271 u112 112),Z3613⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,(R u82 Z997 82),Z1646,(R Z2699 u114 114)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,(R Z1178 u119 119),Z1893,Z2994⟩,⟨Z548,Z1288,(R u34 Z2122 34),Z3437⟩,⟨Z721,Z1427,(R u62 Z2337 62),Z3661⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3901,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1039,Z1754,(R Z2749 u119 119)⟩,⟨⟨(R u1 Z411 1),Z4074,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1198,(R u98 Z1950 98),Z3112⟩,⟨Z598,(R u82 Z1331 82),Z2174,Z3500⟩,⟨(R u15 Z780 15),Z1453,Z2488,Z3733⟩⟩,⟨⟨⟨Z283,Z3928,Z283,Z283⟩,(R u18 Z1077 18),Z1792,Z2872⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,(R u40 Z2021 40),(R u62 Z3192 62)⟩,⟨(R u15 Z620 15),Z1381,Z2226,Z3560⟩,⟨(R u82 Z907 82),Z1501,Z2624,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,Z963,Z1606,Z2678⟩,⟨⟨Z329,Z4019,Z329,Z329⟩,Z1135,Z1867,(R u125 Z2956 125)⟩,⟨⟨(R u15 Z524 15),Z4165,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1262,Z2100,Z3323⟩,⟨(R Z668 u79 79),Z1411,Z2285,Z3617⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,(R u82 Z1007 82),(R (R Z1655 u95 95) u128 128),Z2719⟩,⟨⟨Z380,Z4054,Z380,Z380⟩,Z1182,(R Z1904 u97 97),(R (R Z3013 u114 114) u126 126)⟩,⟨(R Z560 u79 79),(R u18 Z1299 18),(R u98 Z2145 98),Z3462⟩,⟨(R u15 Z726 15),Z1432,(R Z2351 u48 48),Z3691⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3907,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1051,Z1766,Z2757⟩,⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1205,Z1971,(R (R Z3119 u123 123) u128 128)⟩,⟨Z606,Z1341,(R Z2195 u59 59),Z3521⟩,⟨Z791,(R (R Z1469 u31 31) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3739⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3934,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),(R u34 Z1801 34),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z488,Z4129,Z488,Z488⟩,Z1227,(R (R u40 Z2037 40) u48 48),(R u62 (R Z3198 u61 61) 62)⟩,⟨Z628,(R Z1391 u123 123),Z2233,Z3574⟩,⟨Z922,(R u62 Z1507 62),(R (R Z2642 u119 119) u123 123),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,Z1623,Z2682⟩,⟨⟨Z336,Z4034,Z336,Z336⟩,(R (R Z1154 u31 31) u55 55),(R Z1875 u33 33),Z2965⟩,⟨(R u15 Z530 15),Z1271,Z2109,Z3328⟩,⟨Z694,Z1415,(R Z2300 u61 61),Z3632⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3882,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),(R u34 Z1723 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z391,Z4060,Z391,Z391⟩,Z1187,(R u34 Z1911 34),Z3086⟩,⟨Z565,Z1311,(R u98 Z2154 98),Z3467⟩,⟨(R u15 Z746 15),Z1438,(R (R Z2378 u112 112) u126 126),Z3706⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3913,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,Z1777,(R u62 Z2768 62)⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1212,(R (R Z2006 u104 104) u111 111),(R Z3123 u128 128)⟩,⟨Z610,Z1355,Z2205,Z3539⟩,⟨Z820,Z1478,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3749⟩⟩,⟨⟨⟨Z306,Z3944,Z306,Z306⟩,(R u82 Z1108 82),(R u34 Z1813 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z497,(R (R Z4136 u48 48) u112 112),Z497,Z497⟩,Z1234,Z2070,(R u63 Z3235 63)⟩,⟨(R u15 Z633 15),Z1395,Z2252,Z3579⟩,⟨Z935,(R u62 Z1515 62),Z2647,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z1529,Z2656⟩,⟨⟨(R u15 Z315 15),Z3951,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1119 82),(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1247,(R Z2086 u33 33),(R u63 Z3269 63)⟩,⟨Z652,Z1401,Z2265,Z3594⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),(R Z1631 u31 31),(R Z2694 u114 114)⟩,⟨⟨(R Z350 u79 79),(R (R Z4041 u48 48) u112 112),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1167,Z1887,(R u62 Z2977 62)⟩,⟨Z542,(R Z1285 u81 81),(R Z2116 u97 97),Z3341⟩,⟨Z718,Z1424,(R Z2324 u111 111),Z3642⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3895,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1032,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u125 Z2744 125)⟩,⟨⟨(R Z404 u104 104),Z4069,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1192,(R u98 Z1938 98),(R Z3094 u59 59)⟩,⟨Z594,(R u82 Z1325 82),(R u98 Z2163 98),Z3495⟩,⟨Z777,Z1444,(R u63 Z2399 63),Z3722⟩⟩,⟨⟨⟨Z277,Z3923,Z277,Z277⟩,(R Z1072 u81 81),Z1789,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z4115 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,(R u40 Z2014 40),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z616,Z1369,(R (R Z2221 u111 111) u123 123),Z3547⟩,⟨(R u18 Z890 18),(R u125 Z1493 125),(R (R Z2619 u55 55) u59 59),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3828,(R u1 Z89 1),(R u1 Z89 1)⟩,Z960,Z1540,(R Z2670 u50 50)⟩,⟨⟨Z319,Z3957,Z319,Z319⟩,Z1129,Z1854,(R u125 Z2945 125)⟩,⟨⟨(R u15 Z518 15),Z4160,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1256 u17 17),Z2093,Z3318⟩,⟨Z664,Z1406,(R Z2275 u112 112),Z3614⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,(R u82 Z998 82),Z1649,Z2700⟩,⟨⟨(R u40 Z362 40),Z4048,(R u40 Z362 40),(R u40 Z362 40)⟩,(R (R Z1179 u95 95) u119 119),Z1894,Z2995⟩,⟨Z554,(R u18 Z1290 18),(R u34 Z2125 34),Z3445⟩,⟨Z722,Z1428,(R u62 Z2339 62),Z3670⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3902,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1044 u17 17),Z1763,Z2753⟩,⟨⟨(R u1 Z417 1),Z4075,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R Z1955 u104 104),Z3113⟩,⟨Z599,(R u82 Z1332 82),Z2185,Z3505⟩,⟨(R u15 Z782 15),Z1455,Z2499,Z3735⟩⟩,⟨⟨⟨Z287,Z3929,Z287,Z287⟩,(R u18 Z1081 18),(R Z1794 u97 97),(R u40 Z2875 40)⟩,⟨⟨Z455,(R (R Z4124 u48 48) u112 112),Z455,Z455⟩,Z1224,(R u40 Z2027 40),(R u62 Z3194 62)⟩,⟨(R u15 Z621 15),(R Z1388 u95 95),Z2227,Z3561⟩,⟨(R u82 Z910 82),Z1502,Z2630,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z964 u81 81),Z1617,Z2679⟩,⟨⟨Z330,(R (R Z4025 u48 48) u112 112),Z330,Z330⟩,Z1141,Z1868,(R u125 Z2957 125)⟩,⟨(R u15 Z525 15),Z1264,Z2102,Z3324⟩,⟨(R Z670 u79 79),Z1412,Z2294,Z3618⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,(R u82 Z1008 82),(R (R Z1656 u95 95) u128 128),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z382,Z4055,Z382,Z382⟩,Z1184,Z1905,(R (R Z3016 u114 114) u126 126)⟩,⟨(R Z561 u79 79),(R u18 Z1303 18),(R u98 Z2148 98),Z3463⟩,⟨(R u15 Z729 15),Z1433,Z2362,Z3696⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3908,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1052,(R Z1768 u33 33),(R u62 Z2761 62)⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1208,(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨Z607,Z1343,(R Z2196 u59 59),Z3524⟩,⟨Z814,(R (R Z1470 u31 31) u61 61),Z2525,Z3741⟩⟩,⟨⟨⟨Z300,Z3935,Z300,Z300⟩,(R u18 Z1094 18),(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,Z1228,Z2064,(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u15 Z630 15),(R (R Z1392 u95 95) u123 123),Z2239,Z3575⟩,⟨Z924,(R u62 Z1509 62),(R Z2643 u119 119),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z971 18),Z1624,Z2690⟩,⟨⟨Z342,Z4035,Z342,Z342⟩,(R (R Z1155 u31 31) u55 55),(R Z1877 u33 33),(R u62 Z2966 62)⟩,⟨(R u15 Z531 15),Z1273,(R Z2111 u97 97),Z3333⟩,⟨Z703,Z1418,(R Z2302 u61 61),Z3635⟩⟩,⟨⟨⟨Z194,Z3883,Z194,Z194⟩,Z1021,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u125 Z2734 125)⟩,⟨⟨Z400,Z4061,Z400,Z400⟩,Z1188,(R u40 (R u34 Z1916 34) 40),Z3087⟩,⟨Z588,(R u82 Z1316 82),(R u98 Z2157 98),Z3488⟩,⟨(R (R u15 Z747 15) u31 31),Z1439,(R (R Z2379 u112 112) u126 126),Z3716⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3914,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,Z1778,(R Z2776 u50 50)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,(R (R Z2007 u104 104) u119 119),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z612,(R (R Z1363 u31 31) u59 59),Z2211,Z3540⟩,⟨(R (R Z825 u79 79) u112 112),(R u125 Z1480 125),Z2594,Z3756⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3945,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1109 82),(R u98 Z1827 98),Z2912⟩,⟨⟨Z498,(R (R Z4137 u48 48) u112 112),Z498,Z498⟩,Z1235,Z2076,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z634 15),Z1397,Z2253,Z3582⟩,⟨Z936,(R u62 Z1516 62),Z2652,Z3803⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
