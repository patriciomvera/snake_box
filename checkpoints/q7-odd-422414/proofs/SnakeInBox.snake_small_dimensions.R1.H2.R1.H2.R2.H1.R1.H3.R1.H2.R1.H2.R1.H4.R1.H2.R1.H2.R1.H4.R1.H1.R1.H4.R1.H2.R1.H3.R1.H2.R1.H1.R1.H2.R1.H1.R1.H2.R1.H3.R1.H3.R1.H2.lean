import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2539051 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 11677769774) (lf 548875) (lf 548875)) (lf 1360113478899384334) (lf 63227757764691) (lf 16980484317)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3359035)) (node (lf 10551960966121102950414) (lf 1135011022027194524) (lf 827491) (lf 3539303)) (node (lf 127005875364007) (lf 99739700883462732043010058) (lf 1135037413930598572) (lf 286744))) (node (node (node (lf 5033287691) (lf 133053121708086) (lf 5033287691) (lf 5033287691)) (lf 3288719377) (lf 5973385299) (lf 3449251)) (node (node (lf 117659959279767) (lf 138554169589866) (lf 117659959279767) (lf 117659959279767)) (lf 3825655861) (lf 6241869853) (lf 3293509)) (node (lf 18144022437905) (lf 1876169) (lf 128108608643271) (lf 3506545)) (node (lf 15637815465) (lf 6241787981) (lf 1666395641519816786) (lf 10469269532))) (node (node (node (lf 43433863667727) (lf 14630469699) (lf 43433863667727) (lf 43433863667727)) (lf 63225878454323) (lf 48934106587207) (lf 3440927)) (node (lf 85231410240267290920763402) (lf 11584825526706189451290) (lf 995415378645057692) (lf 3162451)) (node (lf 88521357631633) (lf 127008023060679) (lf 1049465172316979368) (lf 3391869)) (node (lf 102816082665643) (lf 1695823) (lf 13724936101521842143284) (lf 95668115193886))) (node (node (node (lf 82209907429036952849072136) (lf 138552290541646) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852171315) (lf 1777753) (lf 3326251)) (node (lf 121506840682651) (lf 4094124077) (lf 6241787937) (lf 3342685)) (node (lf 125356406571176) (lf 14564270279) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 12684992683) (lf 1712209) (lf 16712016057) (lf 12482723875)))) (node (node (node (node (lf 1630345) (lf 133052584837166) (lf 1630345) (lf 1630345)) (lf 97318524477583) (lf 63227757748243) (lf 1139544861982818492)) (node (node (lf 17044108140563) (lf 16241279077) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501730326) (lf 121510733439131) (lf 3522875)) (node (lf 88521357582479) (lf 175925887434800) (lf 1876195) (lf 3359083)) (node (lf 3288670247) (lf 129206509478091) (lf 7315726385) (lf 548888))) (node (node (node (lf 1155085) (lf 113262180548666) (lf 1155085) (lf 1155085)) (lf 3288670225) (lf 7852466261) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 3825541145) (lf 8389369933) (lf 3293511)) (node (lf 2214846481) (lf 125358554317000) (lf 127558852821158) (lf 3424627)) (node (lf 8560118009301034123400) (lf 100344827939109294114947084) (lf 134706483716307) (lf 10469531676))) (node (node (node (lf 11745239183) (lf 15704342595) (lf 11745239183) (lf 11745239183)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3178789)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 778331) (lf 3408215)) (node (lf 319523) (lf 14430101703) (lf 59930564976683) (lf 3539325)) (node (lf 102266259734699) (lf 43435743043599) (lf 139104664576213) (lf 113260301500446))) (node (node (node (lf 114910844559497) (lf 126458199326806) (lf 114910844559497) (lf 114910844559497)) (lf 7852236853) (lf 5973385241) (lf 3457327)) (node (lf 121508719763613) (lf 68723570860061) (lf 1585318752055590944) (lf 3440993)) (node (lf 56628540153895) (lf 14027399305) (lf 1941613) (lf 113259361976336)) (node (lf 11879686285) (lf 5436465225) (lf 2072701) (lf 1876003)))) (node (node (node (node (lf 1368215) (lf 12214362166) (lf 1368215) (lf 1368215)) (lf 96768768688270) (lf 133605092925651) (lf 3162371)) (node (node (lf 30238650327059) (lf 16912449637) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 120960977617050) (lf 3473729)) (node (lf 87971601793166) (lf 581699) (lf 1892455) (lf 3539307)) (node (lf 7046832169) (lf 128656686547147) (lf 202317388120112) (lf 827416))) (node (node (node (lf 112161730035853) (lf 15369453626) (lf 112161730035853) (lf 112161730035853)) (lf 97318524493969) (lf 14832804051) (lf 3490065)) (node (lf 50031738724379) (lf 101717040857256) (lf 139103053766869) (lf 3244363)) (node (lf 2214830105) (lf 56630687899719) (lf 1908841) (lf 3277173)) (node (lf 58827831877675) (lf 13758980237) (lf 134156727894226) (lf 10469810204))) (node (node (node (lf 113811198713999) (lf 117661569302606) (lf 113811198713999) (lf 113811198713999)) (lf 133602945179827) (lf 119311441748167) (lf 3309861)) (node (lf 119859250954395) (lf 102816351084699) (lf 6376087639) (lf 3539287)) (node (lf 368681) (lf 5436416071) (lf 1630362445917274154) (lf 3441023)) (node (lf 3288703019) (lf 12322848423038629232654) (lf 9298276040562678857908) (lf 15369224222))) (node (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 136903762043081) (lf 3277107)) (node (lf 8117414155484147122316) (lf 8389107757) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 10847144912192706764834) (lf 1663051) (lf 68726792478765) (lf 15369109520)) (node (lf 15906218125) (lf 663629) (lf 68726792364093) (lf 2031651)))) (node (node (node (node (lf 40133852274697) (lf 12214640694) (lf 40133852274697) (lf 40133852274697)) (lf 3288719405) (lf 133055269994707) (lf 3260675)) (node (node (lf 12282224791) (lf 16644882534) (lf 12282224791) (lf 12282224791)) (lf 828762948696850582) (lf 1810525) (lf 3178821)) (node (lf 18144022470681) (lf 630857) (lf 1612345848116297798) (lf 3375473)) (node (lf 12416524455) (lf 5436448843) (lf 64329148555347) (lf 16241279000))) (node (node (node (lf 43433863553039) (lf 16644522042) (lf 43433863553039) (lf 43433863553039)) (lf 97318323159184) (lf 16443449557) (lf 3244315)) (node (lf 50029859659787) (lf 1531963) (lf 139103053766813) (lf 3440975)) (node (lf 2214797329) (lf 12027736550504451858498) (lf 136904835915977) (lf 3449251)) (node (lf 58827831861259) (lf 15906611405) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (lf 133053122248883) (lf 972895731106496662) (lf 3309863)) (node (lf 33537319477261) (lf 846779546229620890) (lf 6376054815) (lf 3440987)) (node (lf 1876137) (lf 7047094345) (lf 130307900137643) (lf 9663873040)) (node (lf 3288702989) (lf 936862535504150670) (lf 136905641238745) (lf 16644292638))) (node (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 51133398278219) (lf 3473719)) (node (lf 18144022421519) (lf 103916399599773) (lf 128658297356515) (lf 3359079)) (node (lf 12282306727) (lf 58829979639883) (lf 139104127639757) (lf 16644177936)) (node (lf 26941189316623) (lf 114912858284177) (lf 1711436585126035516) (lf 11677491246))))) (node (node (node (node (node (lf 1161964990027153418) (lf 15369355310) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1360112928808026126) (lf 63228026200147) (lf 16980484285)) (node (node (lf 10182981059645553156114) (lf 15436914790) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 30239992635415) (lf 12765570287955624935450) (lf 3391803)) (node (lf 10551960965571011592206) (lf 4094107697) (lf 860261) (lf 3178857)) (node (lf 15503581351) (lf 99740291179273090748661770) (lf 1067481769849749676) (lf 11677319192))) (node (node (node (lf 2885902347) (lf 16644489270) (lf 2885902347) (lf 2885902347)) (lf 401455) (lf 6241820755) (lf 3482023)) (node (node (lf 48932092846103) (lf 16644980850) (lf 48932092846103) (lf 48932092846103)) (lf 3825655849) (lf 68725718605853) (lf 3342661)) (node (lf 2214846489) (lf 1745101) (lf 128108608413863) (lf 3539313)) (node (lf 12416524425) (lf 7315529805) (lf 1666395641519816754) (lf 95667980976156))) (node (node (node (lf 9961593097067841052682) (lf 827459) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 32439284424723) (lf 48934106587159) (lf 3473695)) (node (lf 85232590957988797898440714) (lf 1414163272303001642) (lf 1135028616763703452) (lf 3277139)) (node (lf 10805821596) (lf 14430052551) (lf 1117020815994978472) (lf 3416479)) (node (lf 129204361732267) (lf 44535523139655) (lf 139104933028083) (lf 100066161770526))) (node (node (node (lf 82209907429036952849055752) (lf 119861129461846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094107701) (lf 5973401685) (lf 3359023)) (node (lf 121506572230805) (lf 4094124061) (lf 5973352481) (lf 3318163)) (node (lf 1368103) (lf 15638012103) (lf 129758144315562) (lf 100065222246416)) (node (lf 11611234445) (lf 5436465229) (lf 16711884985) (lf 13825064995)))) (node (node (node (node (lf 1237135) (lf 16644423726) (lf 1237135) (lf 1237135)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 3129438)) (node (node (lf 30238650343447) (lf 16242221170) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 121510733373595) (lf 3350935)) (node (lf 87421577519247) (lf 175925887434784) (lf 1908965) (lf 3391851)) (node (lf 3825541159) (lf 129207314784459) (lf 7315529777) (lf 13825064984))) (node (node (node (lf 24740957921293) (lf 117660227125306) (lf 24740957921293) (lf 24740957921293)) (lf 401449) (lf 5973385237) (lf 3162383)) (node (lf 1269787) (lf 11511025036863824265240) (lf 6241755165) (lf 3342663)) (node (lf 270367) (lf 1630279) (lf 1044962122311188646) (lf 3473779)) (node (lf 1400875) (lf 14027432139) (lf 134706483716275) (lf 113260167282716))) (node (node (node (lf 13892722831) (lf 16241279043) (lf 13892722831) (lf 13892722831)) (lf 92487031301390908245950482) (lf 12617996333166656897046) (lf 3195173)) (node (lf 120409073901723) (lf 103916399648939) (lf 778327) (lf 3424599)) (node (lf 352291) (lf 15503843527) (lf 58830516477995) (lf 3359103)) (node (lf 128654538801323) (lf 12322848423588720623686) (lf 139104664576181) (lf 117658348077086))) (node (node (node (lf 114910844690577) (lf 128657222615126) (lf 114910844690577) (lf 114910844690577)) (lf 12416622771) (lf 5973286937) (lf 3506479)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 1585318751787155488) (lf 3473761)) (node (lf 56628540203047) (lf 15638143177) (lf 8389501035) (lf 117657408552976)) (node (lf 15906250925) (lf 663631) (lf 68727329366109) (lf 15435874339)))) (node (node (node (node (lf 1630359) (lf 113261912113206) (lf 1630359) (lf 1630359)) (lf 96768768655502) (lf 133605361361107) (lf 3187075)) (node (node (lf 47830836371475) (lf 16913309820) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 120960977551514) (lf 3506497)) (node (lf 87971601760398) (lf 614467) (lf 57731273482311) (lf 3178861)) (node (lf 3825541129) (lf 128657491853515) (lf 202317387923504) (lf 1875992))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 97318457409704) (lf 16443416787) (lf 3522833)) (node (lf 32437673615379) (lf 136351858475188) (lf 121510733455517) (lf 3342667)) (node (lf 2214830097) (lf 56630687948871) (lf 7047274569) (lf 3309941)) (node (lf 32438747488267) (lf 14832771277) (lf 134156727894194) (lf 15369207836))) (node (node (node (lf 11745353871) (lf 119860592590926) (lf 11745353871) (lf 11745353871)) (lf 133603213615283) (lf 119311441748119) (lf 3326245)) (node (lf 119859250970779) (lf 103366643826858) (lf 6376087631) (lf 3211609)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 1630361895557480490) (lf 3473791)) (node (lf 4094009387) (lf 114912858300615) (lf 16712114409) (lf 126454441230366))) (node (node (node (lf 7674638256168252850316) (lf 14630559834) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685090997) (lf 119311374647496) (lf 3309875)) (node (lf 8117414157133615890572) (lf 8389107741) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 100617059377319) (lf 50033081294923) (lf 8389501005) (lf 126453501706256)) (node (lf 1433647) (lf 663625) (lf 1711436585663037532) (lf 16912449571)))) (node (node (node (node (lf 1812045835) (lf 15369420854) (lf 1812045835) (lf 1812045835)) (lf 3288719405) (lf 133055538430163) (lf 3293443)) (node (node (lf 14429708439) (lf 138553901154406) (lf 14429708439) (lf 14429708439)) (lf 101167352037526) (lf 6241869909) (lf 3195205)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3408241)) (node (lf 15637749927) (lf 6241755211) (lf 64329148555315) (lf 2031640))) (node (node (node (lf 25840603750411) (lf 138550948364346) (lf 25840603750411) (lf 25840603750411)) (lf 1466419) (lf 16443482325) (lf 3490077)) (node (lf 50031738740763) (lf 33539064487963) (lf 139103053717661) (lf 3457359)) (node (lf 2214797329) (lf 118211393167559) (lf 136904835915945) (lf 3187075)) (node (lf 90067113590792198824411146) (lf 14832738445) (lf 68727329415253) (lf 16644276252))) (node (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 133053390684339) (lf 118761685926038) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 6375989279) (lf 3490139)) (node (lf 1482925) (lf 7047159881) (lf 129207851638955) (lf 85771570872336)) (node (lf 7315267629) (lf 114363102478478) (lf 136905641238713) (lf 138549069316126))) (node (node (node (lf 5570224147) (lf 133055537627226) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 51133398278171) (lf 3522871)) (node (lf 17044242358287) (lf 139100906021037) (lf 133056343867619) (lf 3424615)) (node (lf 127005875314855) (lf 50033081278475) (lf 139104127639725) (lf 138548129792016)) (node (lf 25841409253391) (lf 114912656949392) (lf 16980549869) (lf 113261375242286))))) (node (node (node (node (node (lf 1237129) (lf 126455514972206) (lf 1237129) (lf 1237129)) (lf 97318524510375) (lf 63228026216531) (lf 16980353213)) (node (node (lf 14228553877) (lf 15704342629) (lf 14228553877) (lf 14228553877)) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3440955)) (node (lf 88521357615255) (lf 4094107681) (lf 893029) (lf 3309929)) (node (lf 15503646887) (lf 99740291233316286277107722) (lf 1135037413527748780) (lf 12214255640))) (node (node (node (lf 5033385995) (lf 138550679928886) (lf 5033385995) (lf 5033385995)) (lf 3288719377) (lf 7852433491) (lf 3514795)) (node (node (lf 48932092911641) (lf 138554706460786) (lf 48932092911641) (lf 48932092911641)) (lf 3825655833) (lf 8389369941) (lf 3162439)) (node (lf 2214846489) (lf 1876173) (lf 127008828350631) (lf 3359091)) (node (lf 15637881001) (lf 5436448781) (lf 1666395641519685682) (lf 100066027552796))) (node (node (node (lf 9961593105863934074890) (lf 1876035) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 63225878470707) (lf 48934106488855) (lf 3490079)) (node (lf 102815008792731) (lf 1414163272303001626) (lf 1135028616763637916) (lf 3342675)) (node (lf 10805821584) (lf 15503794375) (lf 1925227) (lf 3473789)) (node (lf 129205167038635) (lf 44535523139599) (lf 136905641320661) (lf 102265185058846))) (node (node (node (lf 114910844559501) (lf 14362124374) (lf 114910844559501) (lf 114910844559501)) (lf 3825639445) (lf 5973401673) (lf 3408175)) (node (lf 103914386186381) (lf 8389107771) (lf 1585318752055656528) (lf 3375457)) (node (lf 30239724216359) (lf 14564335817) (lf 1062978719843958954) (lf 102264245534736)) (node (lf 15906218155) (lf 5436465229) (lf 136904835801273) (lf 14362001443)))) (node (node (node (node (lf 1368207) (lf 138550143057966) (lf 1368207) (lf 1368207)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 2072825)) (node (node (lf 47830836387863) (lf 2031717) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 120410684874907) (lf 3375425)) (node (lf 720663361889681550) (lf 175925887369248) (lf 1941733) (lf 3457387)) (node (lf 7046766631) (lf 129207314800843) (lf 7047094321) (lf 14362001432))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 401425) (lf 7852499029) (lf 3244303)) (node (lf 32437673631771) (lf 136901614297269) (lf 8389369885) (lf 3162443)) (node (lf 18143888220177) (lf 47834058006599) (lf 127558852591782) (lf 3539315)) (node (lf 32438747504683) (lf 14832738507) (lf 134706483585203) (lf 117658213859356))) (node (node (node (lf 96217938927759) (lf 2031683) (lf 96217938927759) (lf 96217938927759)) (lf 92487031319405306755432466) (lf 12617996333166656798742) (lf 3227941)) (node (lf 102265185861787) (lf 103916399648923) (lf 778319) (lf 3473751)) (node (lf 417827) (lf 15503909063) (lf 1630362445917470794) (lf 3383707)) (node (lf 128655344107691) (lf 12322848423588720623630) (lf 9150688575524852891828) (lf 119857371365406))) (node (node (node (lf 6493974569610265067656) (lf 133055269191766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058227) (lf 12691760790363645214744) (lf 3522863)) (node (lf 8117414157133615939732) (lf 8389107765) (lf 1859683) (lf 3490145)) (node (lf 10846928735012546469922) (lf 15638012041) (lf 7315742797) (lf 119856431841296)) (node (lf 12684992653) (lf 5436465169) (lf 68727329366077) (lf 15704342563)))) (node (node (node (node (lf 1630375) (lf 117659958689846) (lf 1630375) (lf 1630375)) (lf 96218677297294) (lf 133605361377491) (lf 3195139)) (node (node (lf 47832446984211) (lf 128658296356966) (lf 47832446984211) (lf 47832446984211)) (lf 101167352135846) (lf 990912328639266970) (lf 3522881)) (node (lf 87421510402190) (lf 680003) (lf 57731273482279) (lf 3244397)) (node (lf 7046897705) (lf 128657491869899) (lf 202317119488048) (lf 15435874328))) (node (node (node (lf 25840603766799) (lf 128655343566906) (lf 25840603766799) (lf 25840603766799)) (lf 97318457409680) (lf 14295916693) (lf 3178773)) (node (lf 50029859659795) (lf 136351858475176) (lf 139103053766861) (lf 3375437)) (node (lf 2214830097) (lf 12027664488512367419458) (lf 7047274537) (lf 3342709)) (node (lf 58827831894059) (lf 15906513101) (lf 134156727763122) (lf 126454307012636))) (node (node (node (lf 13892837519) (lf 13825253454) (lf 13892837519) (lf 13892837519)) (lf 133603213631667) (lf 118211661586583) (lf 3162407)) (node (lf 1286173) (lf 103366643826842) (lf 6376087583) (lf 3359067)) (node (lf 1417385) (lf 7047028807) (lf 130307900334283) (lf 3506559)) (node (lf 7315234859) (lf 114912858300559) (lf 16712114393) (lf 128653464518686))) (node (node (node (lf 7674638256168252850312) (lf 15369715802) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443187381) (lf 136354006204616) (lf 3359031)) (node (lf 1302559) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 11745435815) (lf 58829174317131) (lf 8389500973) (lf 128652524994576)) (node (lf 26941189349415) (lf 663569) (lf 1711436585663037500) (lf 100067235512366)))) (node (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 3288719401) (lf 133055538446547) (lf 3326211)) (node (node (lf 118209782210711) (lf 133056611369066) (lf 118209782210711) (lf 118209782210711)) (lf 100617260679318) (lf 6241869901) (lf 3227973)) (node (lf 2214846493) (lf 1679561) (lf 1612345848116068390) (lf 3457393)) (node (lf 12416589993) (lf 7315497035) (lf 64329148424243) (lf 16912449560))) (node (node (node (lf 43432789794827) (lf 13825065027) (lf 43432789794827) (lf 43432789794827)) (lf 32439284441139) (lf 14832803989) (lf 3359007)) (node (lf 50031738707987) (lf 33539064422427) (lf 139103053652125) (lf 3490127)) (node (lf 270361) (lf 127007486189767) (lf 1117020816129425608) (lf 3219847)) (node (lf 90068884478223274941366282) (lf 15906480269) (lf 68727329415221) (lf 138548935098396))) (node (node (node (lf 26940249612303) (lf 133054732320846) (lf 26940249612303) (lf 26940249612303)) (lf 1482805) (lf 118761685827734) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 6241853521) (lf 3539291)) (node (lf 1876141) (lf 5973286921) (lf 129758144512202) (lf 86871082516496)) (node (lf 7315365933) (lf 114363102445710) (lf 136905641107641) (lf 11677319203))) (node (node (node (lf 3422773267) (lf 16644784218) (lf 3422773267) (lf 3422773267)) (lf 31339772796967) (lf 51133398212635) (lf 3211577)) (node (lf 10551960966121102983190) (lf 139100906021021) (lf 133056612303075) (lf 3457383)) (node (lf 15503532199) (lf 58829174300683) (lf 130307900154029) (lf 10469212184)) (node (lf 1360113478899417126) (lf 1728595) (lf 16980549853) (lf 117659421818926))))) (node (node (node (node (node (lf 1368201) (lf 128654538260526) (lf 1368201) (lf 1368201)) (lf 97318524510351) (lf 50033618214931) (lf 139104664395965)) (node (node (lf 1237015) (lf 15705350250) (lf 1237015) (lf 1237015)) (lf 1396146674501828630) (lf 121510733439179) (lf 3473723)) (node (lf 88521357615247) (lf 4094042145) (lf 958565) (lf 3342697)) (node (lf 1384489) (lf 120410416455883) (lf 7315726417) (lf 12482723864))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 401453) (lf 6241853525) (lf 3547567)) (node (node (lf 84628054144109948558278664) (lf 16913465468) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3825639449) (lf 6241820701) (lf 3211591)) (node (lf 2214846481) (lf 1876181) (lf 127558852821190) (lf 3391859)) (node (lf 15637749897) (lf 7315628109) (lf 1666395090623021106) (lf 102265050841116))) (node (node (node (lf 10671497359) (lf 15435874371) (lf 10671497359) (lf 10671497359)) (lf 63225610002451) (lf 47834326425623) (lf 3522847)) (node (lf 120407194837147) (lf 1414163272302936090) (lf 1135028616360984732) (lf 3359063)) (node (lf 10805805200) (lf 127008023109831) (lf 59930565173323) (lf 3506557)) (node (lf 129205167055019) (lf 44535523106831) (lf 136905641320629) (lf 10603749406))) (node (node (node (lf 97317584773257) (lf 15369683030) (lf 97317584773257) (lf 97317584773257)) (lf 7852204085) (lf 5973401625) (lf 3440943)) (node (lf 121506572230797) (lf 68723570860085) (lf 1585318752055656480) (lf 3408225)) (node (lf 56628003282983) (lf 15638077641) (lf 129207784521898) (lf 9664225296)) (node (lf 12685025453) (lf 5436465225) (lf 1121530463204868280) (lf 14630469667)))) (node (node (node (node (lf 1630351) (lf 102266795671606) (lf 1630351) (lf 1630351)) (lf 96768768688294) (lf 120410953392339) (lf 2064632)) (node (node (lf 47832447000599) (lf 2031845) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 120960977617098) (lf 3408193)) (node (lf 87971601793174) (lf 175925618933792) (lf 2007269) (lf 3506539)) (node (lf 3825606697) (lf 119860593524939) (lf 202317388120144) (lf 14630469656))) (node (node (node (lf 112161729937549) (lf 12483076154) (lf 112161729937549) (lf 112161729937549)) (lf 97318524526737) (lf 14564368595) (lf 3457297)) (node (lf 50029859676187) (lf 136901614297257) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 2214830105) (lf 56630151028807) (lf 127008761233574) (lf 3178869)) (node (lf 58827026571307) (lf 15906480331) (lf 133605898215603) (lf 119857237147676))) (node (node (node (lf 113810124972175) (lf 16912449603) (lf 113810124972175) (lf 113810124972175)) (lf 102816619602099) (lf 12617996332616565440534) (lf 3260709)) (node (lf 119857371906203) (lf 103916399583387) (lf 778271) (lf 3490135)) (node (lf 811043) (lf 1646665) (lf 1630362445917470762) (lf 3408255)) (node (lf 1417261) (lf 12322848423588720590862) (lf 9298262528114529304756) (lf 10604027934))) (node (node (node (lf 7674566190327676371080) (lf 16644751446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170901) (lf 136903762043093) (lf 3162419)) (node (lf 8117414157133615939724) (lf 4094009373) (lf 63229100089443) (lf 3514795)) (node (lf 10847144907794660253730) (lf 8560262142083443769480) (lf 7315742765) (lf 9664503824)) (node (lf 15906349229) (lf 5436465169) (lf 68727329235005) (lf 16241279011)))) (node (node (node (node (lf 891803995751956616) (lf 119858981978166) (lf 891803995751956616) (lf 891803995751956616)) (lf 1450033) (lf 119861130461395) (lf 3227907)) (node (node (lf 47832447049751) (lf 133056342933606) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135830) (lf 120410617757850) (lf 3547567)) (node (lf 1318945) (lf 811075) (lf 56631493189671) (lf 3285391)) (node (lf 11879653543) (lf 1679437) (lf 1990771) (lf 15704342552))) (node (node (node (lf 43432789811215) (lf 133053390143546) (lf 43432789811215) (lf 43432789811215)) (lf 97318457376912) (lf 14832836821) (lf 3522841)) (node (lf 32437673615371) (lf 136351858458792) (lf 121510733389981) (lf 3359055)) (node (lf 270365) (lf 12027736546106405347394) (lf 13282128667113555558440) (lf 3252619)) (node (lf 58827026554891) (lf 14027432077) (lf 133605831098546) (lf 128653330300956))) (node (node (node (lf 13892968591) (lf 15369617486) (lf 13892968591) (lf 13892968591)) (lf 102266796671155) (lf 118761685926086) (lf 3211559)) (node (lf 33537051025421) (lf 103366643761306) (lf 6376054863) (lf 3391835)) (node (lf 1482921) (lf 5973352521) (lf 130307900334251) (lf 3539327)) (node (lf 4094042157) (lf 114363102478534) (lf 16712114361) (lf 133051511095326))) (node (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 16443154581) (lf 1794139) (lf 3424567)) (node (lf 18144022454295) (lf 139100906021045) (lf 133606435250403) (lf 3342691)) (node (lf 127005338443943) (lf 58829979623499) (lf 110016824868412175078228012) (lf 133050571571216)) (node (lf 26941189349391) (lf 114912858316945) (lf 1711436585662906428) (lf 102266258800686)))) (node (node (node (node (lf 2885804043) (lf 128655075131446) (lf 2885804043) (lf 2885804043)) (lf 3288719401) (lf 1744981) (lf 3350935)) (node (node (lf 14429905047) (lf 16644915306) (lf 14429905047) (lf 14429905047)) (lf 1515577) (lf 8389369947) (lf 3260741)) (node (lf 2214846493) (lf 1745097) (lf 1612345298024710182) (lf 3482023)) (node (lf 11879653513) (lf 5167996941) (lf 63228563054643) (lf 86871887822876))) (node (node (node (lf 43433863536651) (lf 14362001475) (lf 43433863536651) (lf 43433863536651)) (lf 63225610018867) (lf 1761367) (lf 3408159)) (node (lf 50031738707979) (lf 32439015923739) (lf 1135028616763703500) (lf 3539279)) (node (lf 270353) (lf 13893181639) (lf 1117020816129425576) (lf 3375485)) (node (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 13724904574675183108148) (lf 10603487262))) (node (node (node (lf 82209907429036952849072140) (lf 16644685902) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825639475) (lf 118211594469526) (lf 3309867)) (node (lf 103914654638235) (lf 4094124085) (lf 6241853473) (lf 3244381)) (node (lf 1876149) (lf 14027399367) (lf 129758144512170) (lf 9663963152)) (node (lf 11879686315) (lf 113813011087502) (lf 16712016089) (lf 12214255651))) (node (node (node (lf 5570256915) (lf 138553095848026) (lf 5570256915) (lf 5570256915)) (lf 31339772796951) (lf 12765570287955625001034) (lf 3326265)) (node (lf 10551960966121102983182) (lf 1135011022429913260) (lf 1876069) (lf 3506535)) (node (lf 12282355879) (lf 58829979607051) (lf 1135037413930598604) (lf 10603446296)) (node (lf 1360113478899417102) (lf 50033618231379) (lf 16980549821) (lf 119858445107246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15da454c41508ad 0x88c3b048ab8a0a 0x13341e548ad845a 0xca2458c3eb115f) (w 0xf741c488b386ca 0xd7c1ed48b587be 0x8b43bc48b787be 0x1be63a686f89173)) (q (w 0x1a3445dc74d0c79 0x1bec39c8666917b 0x202c0b5851f03fa 0x1a32333c8991046) (w 0x2ec07e48bf8e9a 0x20e4264812b1183 0xf6a461c87d0fb2 0x231e02888c587ee))) (q (q (w 0xc3c34ac6270d29 0xc3c31286929193 0x2ac16a48cb8c8a 0x18f407e88c3119b) (w 0x8b4187868d0c52 0x1de4264812b054a 0x21f441187d90f36 0x233e116830e8c7b)) (q (w 0x115c468c36508e9 0x18342ae83d70b52 0x149a469c5c90bf6 0x2c22e48d589ee) (w 0xdac46cc3dd11af 0x1d3433148db86ce 0x1e6c045863c91bb 0x3414e88230fb2)))) (q (q (q (w 0x22d4229804b00aa 0x133c27548df8a1e 0x2ec41948e18256 0xfe431e48e390ee) (w 0x1404f809b06de 0x16b446f845d010e 0x236c1c685ff0c1a 0x143c2e483890652)) (q (w 0x2c45a463d91a6 0x143c31e845708be 0x22ec372463d8b92 0x234e3aa860a916b) (w 0x237e32288db8c4a 0x1d2c30548e58202 0x22d447048e78c52 0x1b943a6874a91d3))) (q (q (w 0x13ac476c60b11d7 0x23c643e84c911df 0x1dca340c74d0d01 0xfd43ae48f387ea) (w 0x23de31186fc91eb 0x88c33348f98a3e 0x23a407e48fb9016 0x18f61a4863c91d3)) (q (w 0xd9c47ec00d07b9 0x23fe19e852f0a4e 0xf7a331c8bf0cc5 0x240e2ad89018016) (w 0x21ba482c38d091d 0x150a31ec60d0c7a 0x105424749078336 0x242e00583dc9213))))) (q (q (q (q (w 0xf74486c3ab1165 0x24463a68718921f 0x183444f49138e96 0xca231ec63d122b) (w 0x24661fb891787f2 0x23c448dc4670f35 0xfdc4828779027e 0x15741ed85a907c2)) (q (w 0xcfc00783290712 0x17242fe860d0a1e 0x15c33348f18bf6 0x199e2b183df0356) (w 0xda61ea8369002d 0x3fc323c6270c8d 0x20e430587570176 0x241443e855b05a6))) (q (q (w 0x17fc2fe860d0b52 0x24740d5855e923b 0x15402b87d911f6 0xca41b483dd0066) (w 0x17ec28786670712 0xa74116813f0b92 0xe2448b43698c1a 0x199e02583df07ba)) (q (w 0x193447dc7370e29 0x1a7248bc1530aee 0x15de18d857711f6 0x164c231849d03ba) (w 0x1c6418684eb09d2 0x23ee265868d0dca 0x1c84318c6ef0c61 0x213447388fa923b)))) (q (q (q (w 0x132c09f822d07ea 0x71c10a491f911a 0x7f2491c17f1243 0xd3c48f492582d6) (w 0xe341c4887d0652 0x7fc46e88fa923f 0xda4405887d0662 0xcc02b800d120a)) (q (w 0x240c27685a90b56 0x158c2ae83df0356 0x4fc11683f5123e 0x223444c84cb0ef2) (w 0x17f430685e9109a 0x17ec31e88f10cce 0xda628785c9122a 0xa6a2e4c255052d))) (q (q (w 0x15c491466782fe 0x240e46e871891f7 0x150a48fc25505a5 0x149c297819b11fe) (w 0x143c478836909ee 0xda631e89150c1a 0x190a31ec223061d 0xf7a478c6690e3e)) (q (w 0x21c14b48ff8656 0x147c0b1829c922b 0xfd409d84ea9247 0x13242658862924f) (w 0x24ae05d80fe9253 0xa52487c90f07bd 0x24b60bd852d034a 0x24be26484cf0f99)))))) (q (q (q (q (q (w 0x14b2498c1b503fd 0x1cec33749338306 0x54c12586490cdf 0x24d604e81148497) (w 0x174249bc2e50611 0xd9422e493984ea 0x23c407f493b86be 0x233616e88cc927b)) (q (w 0x24fe092808b0201 0x1eda4a0c6810d19 0x250e3d787ab071a 0x14a2486c42f1219) (w 0x1d0c37349458302 0x16408849478e82 0x252e37786ec9293 0x253e274894d8d26))) (q (q (w 0x1af24a8c71f0d75 0x254e33586bd8dde 0x13a2310c6210ced 0x1d3436a4677916a) (w 0x1a0a4abc6e512ab 0x256e31f89598e86 0x1a8a4aec9550e7d 0x257e329831b0c3e)) (q (w 0x182a4b0c34707ad 0xe1c24949638ea2 0x188c3344965896a 0x25a6348820112cf) (w 0x1ff24b5c29f0511 0x1364428496d8996 0x135c3e5496f8f92 0x205a4b7c96f09b6)))) (q (q (q (w 0x21d24b8c81509a2 0x1d3433a49738992 0xa244bac68d0ceb 0x25e611d82c492ef) (w 0x25ee28085050a99 0x19044bec7390d95 0x25fe3a686c68c83 0x182c334871f0ea5)) (q (w 0x19b24c0c2010cd3 0x60414e466d8c4e 0x261625a83289307 0x1d024c3c97f0dc9) (w 0x189432249898e86 0x19f439e864a8c4b 0x164108464582a6 0x263643381609317))) (q (q (w 0x5824c7c6990635 0x187c32949919126 0x994351861f82a6 0x143c2d942658636) (w 0x1b924c9c5090ca7 0x2534186499591ba 0x26660658114932f 0x83a4cdc4cb1055)) (q (w 0x71c2b1499d838e 0x268602c8114933f 0x157a4d1c5c30b65 0x25a418649a589ee) (w 0x269e26584e892d3 0x1b944d4c74d0d6d 0x26b63a186d69357 0xf724d7c60d0f35))))) (q (q (q (q (w 0x254432149b18676 0x1fec26d87c09367 0x26de0c0852c936b 0x1ef24dcc1810429) (w 0x1d2a4ddc2e505c6 0x22fe305830d117e 0xbcc40649bd85e6 0x232c08049bf8f46)) (q (w 0x223432282aa9383 0x132c26787ca8c8b 0x271626787d29387 0x1f5c4e3c4ef0fa9) (w 0x1f424e5c4cf1393 0x143c2d849cd899e 0x23c408049cf8a12 0xeac1fd48f18402))) (q (q (w 0x27461ee83df06ca 0x16124e9c6230e39 0xfea4eac50d076a 0x1c224ebc31f0646) (w 0xd2c1ee47098e9a 0xad40ab82b293b3 0xad61fe84968567 0x240c2c849db86e2)) (q (w 0x1ca639c872893bb 0x1c924efc3ab0725 0xd241ee47258e9a 0x125c1d6839093c3) (w 0xd2400b49e38922 0x205c0b5887693cb 0x27a61d984c693cf 0xb524f5c3e107b9)))) (q (q (q (w 0xb124f6c26b04e6 0x27c618589ef9282 0x18424f9c13d0f19 0xc32489f58e76) (w 0x6bc0db89f782a6 0x1f14027876493f3 0x1d0c39349fb9052 0x27f6152878c8e4f)) (q (w 0x27fe0ff86630619 0xa4a500c22105ca 0x18440014a038476 0x262438d46118c26) (w 0x1c6e00983dc8c27 0x1992502c1df0399 0x1e6a503c6830e86 0x25041634a09854a))) (q (q (w 0x202a505c30b1283 0x2172506c839036a 0x13344094a0f899a 0x284e266885e9423) (w 0x124250ac4cd10c1 0x13344294a178196 0xcac22c4a198992 0x286e12282c888b3)) (q (w 0x1a2250ec16b0405 0x21c08a46278c4e 0x5ac28f4a1f8512 0x13ee28484fa9443) (w 0x19e2511c0550225 0xe341ef46798c46 0x289e2658850944b 0x28a62668929071a))))))) (q (q (q (q (q (q (w 0x28ae1fa82250b29 0x1a42488c9110d6d 0x133c3e446238c46 0x24bc1c68a2d899a) (w 0x28c60d58214945f 0x842519c2e313e1 0x188c38e4a35838e 0x1c761228a328c47)) (q (w 0x1f0a51bc03303fd 0x9142d34a39899e 0x261625889849477 0x13345134a3d891e) (w 0x27764ee81fe944f 0xc2c51fc975050d 0x290e26787c09483 0x1c32522c4cf0fa9))) (q (q (w 0x154c343870d8e3e 0x79c1084a479436 0x65c1084a4983c2 0xa1433c86fc9497) (w 0x91416246798a3e 0x1c2e3a1870a8dfb 0x7fa526c6270585 0x89451589039206)) (q (w 0x294602a8a10949f 0x2862529c4cd1051 0x133442c4a5580aa 0x1b0639d86c094af) (w 0x1a64356c73b0d59 0x125a52cc31b0702 0x15ac2fc4a5b871a 0x297e0d582da94bb)))) (q (q (q (w 0x452530c05507bd 0x125a531c0550022 0x15ac2c94a65882a 0x29a639c86fa94cf) (w 0x117a535c34707bd 0x29be0088a6d802a 0xf6a538c4370651 0x5422e4a7380b2)) (q (w 0x29de1b0845a94eb 0x8e253cc3ad0921 0x243422e4a7b82b6 0x291e2778a46921b) (w 0xada53ec34908bd 0x55411a4a7f82aa 0x1c342a84235846e 0x240e4818592846f))) (q (q (w 0x17e2540c05907bd 0x1a62314c6290e7e 0x27d618d800313ea 0x2a0e11e824313ed) (w 0x286a542c2550539 0x95416d4a87940e 0x257e4af81529513 0x2a2e3fe84d10ffd)) (q (w 0x2a363fa82a50f05 0xa94547c16b0f29 0x13e628484f89523 0x1fea549c4cd10b5) (w 0x265c2734a95899a 0x130c19184c4932f 0x13161fa84ea8987 0x116a390c6ef0e41))))) (q (q (q (q (w 0x10ec2d84a97882a 0x2a6e20984911533 0x27be17189ef0619 0x117a54ec38d07ad) (w 0x25d41874a7794ee 0xd43b14a9f850e 0x125a551c7f51543 0x23407e4a7994f2)) (q (w 0x9542db4aa589b2 0x2aa629284fa954f 0x139a555c7430c7d 0x26b43a74aad91da) (w 0x2ac6305847f155f 0x27d2559c4c9093e 0x14b255ac37306f6 0xc2a55bc36706be))) (q (q (w 0x16b42e64ab985e6 0x32c16a4abb84e2 0x154c15f85a6957b 0x11fc31486d4957f) (w 0x2b062b5854c8c53 0x2b0e226898709d5 0x2b1630682e51049 0x27d2555caab0dad)) (q (w 0x5b2563c40707fe 0x5b628f85190a6a 0x2b261bc80af0905 0xe3a565c0ad01f9) (w 0x1df2566c329081e 0x117a08dc7590236 0x127c2414acf868e 0x292e525821495a3)))) (q (q (q (w 0x2b4e240895709cd 0xe0c30e868b0d65 0x15e42ae4ad58006 0x1bb256cc38915af) (w 0x8ac2c847218e42 0x1b8c32881530a6a 0x9a4178831b0d42 0x1cfc2f985f90852)) (q (w 0x9542d94adb8e32 0x2b7e133830a95bb 0x26408a4ae185da 0x13a418385f895c7) (w 0xbb457085f495cb 0x14cc1f9858e95c3 0x13c062811095cf 0x2ba608b812b0f82))) (q (q (w 0x442575c60d1015 0x2bbe0a08aed818e 0xf2a578c1250f05 0x163a579c4eb1356) (w 0xfac2754af587d6 0x182c3a5874d0dca 0x1bd427a851895ef 0x2bee46f88c095f3)) (q (w 0x2ab257ec74f0c15 0x127c5564aff895a 0x2c0e57887c09603 0x1d063a087430e9d) (w 0x2c1e2f98b058c16 0x1e0a351c6a30635 0x542944b09827a 0x1b6a586c5271617)))))) (q (q (q (q (q (w 0x1d4c30548db91b6 0x2b0a588c71f161f 0x43a561c08f027a 0x2b942c94b13822e) (w 0x2b9637287190e7e 0x1b3a58ac4670f05 0x1d042fc46cf8dde 0x189c3ab47418c16)) (q (w 0x2ae258bc60b0592 0x19ea58cc6f10d2a 0xa1c3ab867b8d2e 0x4c22d4b1b8c16) (w 0x11bc4054b1d88ae 0x17144054b1f963a 0x2c8e09e8aac9643 0x2a2c24f8b258f06))) (q (q (w 0xf5a593cb1f0ffe 0x1392594c3db001e 0x11c3b04b2b91da 0x2cbe58a87fc965b) (w 0x240258fcb27163e 0x2032593ca7d0692 0x16c258fcb1f15d6 0x17e22aac5551642)) (q (w 0x2c8637686ef0e8e 0x15a44df813709ce 0x26fe265880d0f46 0x26fa598c2e90589) (w 0x10dc58e87fd162a 0x123c24c84b30962 0x1392258c555163e 0x4522aac58f0e42)))) (q (q (q (w 0xb440e449bf8026 0x2cce16987f6963f 0x2c7259ac67b0515 0x1cc3b04b3788c2) (w 0xcc02e8117042e 0x13945738ada80bb 0x1d2c3a686e50e32 0x20043ee87f90c16)) (q (w 0x2ca43fd83eb100a 0x54009829a9673 0x127c2648b389677 0x2cfe3a18afc967b) (w 0xebc1cb85691679 0xca42bc880d076a 0x164a59ec8030962 0x4414b4b4187d6))) (q (q (w 0x1ffa5a2c2951687 0xee41d78b3d091e 0x2cf640184b10652 0x17445a3c53b1619) (w 0x16c42db827102c2 0x15e42be8b3d09ee 0x12c640184b10652 0x2cca59cc5691671)) (q (w 0x2ce2599c2dd05ca 0x15e41da880d093e 0x1d0259cc4c9072e 0x7942b385af1666) (w 0x18344068585093e 0x12c42b488031672 0x20323a0c80b0992 0x12c41fe860d1566))))) (q (q (q (q (w 0x1d063a083711016 0x13ac2c9805d079d 0x1ce437287190d72 0x112436386cb0e9a) (w 0x17658a83eb0996 0x17235cc09701f9 0x2ca43fd833307fa 0xca41d783b5077a)) (q (w 0x10543fe88030826 0x201425887410ffe 0x244c305405d8ad2 0x244e02381128e83) (w 0xc6c379873b0d31 0x2cce37187328d33 0xa7259cc19d0535 0x18344064b3d8026))) (q (q (w 0xca42be81609693 0x14a25a5c4330b8e 0x2d3e29d8b4d82f6 0x2d462e382510b65) (w 0x200c5a3cb471695 0x2d2e02e84f70962 0x1554298834d0a4d 0xed44b087fb07d6)) (q (w 0x200c1948417075e 0x12c402e84f70ad2 0x16fc59986a88aab 0xfac1f98269066e) (w 0x1b2427285f30892 0x1d343a186e50e7e 0x11fc31486d50dae 0x1ff40f2856706e2)))) (q (q (q (w 0xc8c20f84110b0a 0x11dc264849f0aaa 0x165c40188010ff2 0x144425883fd0ad2) (w 0x15562f4805d09ee 0x15f42b38b1f0925 0x104c19483af0772 0x16cc3ff8b1f89ee)) (q (w 0x17427b8b4b0aaa 0x200c258860d101a 0x1a7634e831a8aab 0x1fec1f588e715c9) (w 0x105c1d783b512c2 0x11dc02e85690652 0x1834406849f0992 0x1e8a572c4b11006))) (q (q (w 0x13a406c811701e6 0x1a7c18d83f10752 0x9a42df87310e2e 0x1ad4372873f0be6) (w 0x11fc31486d50e9a 0x7c4232856706e2 0x16143fe81e503de 0x107c20884350862)) (q (w 0x132424f8ae50646 0x15a42cb88010ff2 0x155402e84f707fa 0x200c258860d101a) (w 0x2c7c5a385b281b3 0x12c440180d90ffe 0x2c3202ec05d09ee 0xd2c29740d98a62)))))))) (q (q (q (q (q (q (q (w 0x149c483852e8753 0x17602e880a8963 0xb1c2aacb3f0d05 0x1d54264860a8c53) (w 0x127c27286ed0dde 0xb0a341c3eb0992 0xe2459346b585ca 0x241e04d8b028dab)) (q (w 0x2c7423086830ff5 0x200c19486d51692 0x1d5454a860a8d07 0x118427286ed0dde) (w 0x1fec54a8b1d07d6 0xe2c2478499164e 0x200c19486830ffe 0xb2605d82c88d07))) (q (q (w 0x1d343728af109d1 0x269a36ac60b0e96 0x1d843a6813f0dca 0x182c1f083f70e96) (w 0x1ff426583891652 0x2ad404a844e8eab 0x1194231837b158e 0x1b2c35d84e51162)) (q (w 0x1d3439c871f0dca 0x132c3a587510ea6 0x1b2e30583eb0666 0x1f743fc87550ff6) (w 0x200c19483971002 0x1ff426587f5100a 0x2c5427249a7893e 0x132c3a5874d0dca)))) (q (q (q (w 0x2ca43fd83eb0c16 0xe2c24784990766 0xca426589a70ffe 0x2ca24d3c7fd1006) (w 0x1a0c4d34ae58712 0x13d40b649a79692 0x1a8437186f50cb2 0x139423284630636)) (q (w 0x1d3439c86e50df6 0x1f743fc874b0ea2 0xfac19984cb1002 0x14cc3718af882db) (w 0x101c0018ac70c36 0x1b1c458844906f6 0x1bbc3a686ff0d6e 0x132c27286ed0dca))) (q (q (w 0x1fec58a83eb0666 0x20043ee87f90eaa 0x20141cb85450b2e 0x182a35bc49f0ffa) (w 0x1fec0b687fd0996 0x123c24c83b31652 0x165c35b87ff0716 0x200c19483970a8a)) (q (w 0x9ec40286830ffa 0x1fd20b6cb49134e 0x20043ee87f90d96 0x1a86350831a8d07) (w 0x182a35bc38b091d 0x9c42e846c789aa 0x202a365c5b10b6e 0x47c273416d82da))))) (q (q (q (q (w 0x1bd62378b1c8ddb 0x1e8a36dc6ef0db5 0x1ad409b87f715d2 0x1a5c372868909d2) (w 0x182c3a587570e9a 0xfec306880d093e 0x11dc5458b2907c2 0x22c41b986828dff)) (q (w 0x95437f87fb0666 0x158c0d586b50fee 0x1a2424f823b00ba 0x1c7c35d87570d2e) (w 0x20143fe860b0ea6 0x11dc545860d101a 0x14642c38ada8d07 0x13a4232844107e2))) (q (q (w 0x1d2c3a686e5155a 0x182c3a887390df6 0x1a0c1b8847f1612 0x182c3a787430dae) (w 0x1fe4306880d093e 0x2a2c19188010fba 0x1bd440287fd08ee 0x17142da85b109da)) (q (w 0x2c5c3fb468382da 0x125c0d580ab05a2 0x1aea344c23b0ac6 0x1fec19988b11622) (w 0x16d43448371071a 0x1bd43fe84cb0b8a 0x201402e86830ffe 0x25c143416d82da)))) (q (q (q (w 0x1a2658c84e68d07 0xb1235ac38f0ab9 0x5b440546d78aaa 0x1b1c47584e882db) (w 0x2abc24046c7893e 0xccc1e546f58c16 0x1bfe19988b08df7 0x1ce616581e10391)) (q (w 0x2c323a1c34708ad 0x13dc2d8880b0ba6 0xdc07f416d82da 0x1aec19583ce8e97) (w 0x1d4c043871f08ba 0xc3a35dc60b11ca 0x143c2e6474d854a 0x173e28785ce8b9b))) (q (q (w 0x17423a7c50f1271 0x14342c145d18a1e 0x14fe285853e8b07 0x150229ec50b0a79) (w 0x142c2a145418a16 0x161628685848a87 0x16022bfc50d0afd 0x295449745818a1a)) (q (w 0x1d4e2878aba8ea3 0xce20dec14b0379 0xc4c1c243398622 0xe0e1898382870b) (w 0x6fa1c0c3130701 0x140c29b41bf8296 0x170628385c08a6f 0x9322dfc5070b7d)))))) (q (q (q (q (q (w 0x534124424d829a 0x103618a840c8493 0x6ea205c3150815 0x5240b841bb8296) (w 0x5be0a4816e82e3 0xcd219bc311066d 0x53c27943358622 0x13c60a784f089e7)) (q (w 0x24fa27ac14f09e9 0x294451c4755899e 0x230626a88c091d7 0x92a49cc4c915a1) (w 0x1fc4322424b829a 0x24fe1898ad48c8b 0x2ad24d3c14b13f1 0x133457949f98626))) (q (q (w 0x29562648b0094a3 0x23a2545c315158d 0x132456948e9899e 0x1b1e26786c6955f) (w 0xa55ac4671585 0x1874001461b8c36 0x185630a80028c3b 0xa30bc6170005)) (q (w 0x19240a940038c32 0x192632581528c33 0x54a325c64d02a5 0x19440a9464d8c9e) (w 0x193e34d831a82a7 0x182a18dc69f0635 0x1c7c317460b8eae 0x18ee377863a8c5f)))) (q (q (q (w 0x18da319c6970c65 0x1cec37946378d2e 0x1a5e39d86a48ca3 0x1952315c73b0c55) (w 0x1cec32d46558e76 0x1a6e39e86ae8cb7 0x192230ac73d0c29 0x1cf432746498e7a)) (q (w 0x185e39b86168c9f 0x1a72325c7370c95 0x1c5c001469d8e6e 0x193638b864c8007) (w 0x1aa218dc7170635 0x1b8c30d469f8dc6 0x1a8637186a08c37 0x19fa330c68b0cc1))) (q (q (w 0x1a2c30e467f8d16 0x13ce18b84f28c3b 0x13d2278c31709e1 0x140427944f5862e) (w 0x13c628084f089e7 0x13f227ac50109e9 0x10cc3a944fd8a12 0x1a9626c86b88d17)) (q (w 0x95a354c32b07ad 0xde437d46af830a 0x1b8e171830a8d73 0x72a377c3791561) (w 0xb6c16a86f383c2 0x1c5e473868c8df7 0x164a38fc7410b25 0x186c33947378c46))))) (q (q (q (q (w 0x1cf61c38b288e77 0x16da3a9c4311531 0x3fa3abc5b30866 0x2a661e889b39366) (w 0x2c3a558c0ff0f81 0x2aee4038ac10e1a 0x404561c0930c39 0x2b46178861e958f)) (q (w 0x27d2569c34b07bd 0x188c1864ad5865a 0x1d042c74adb85ca 0x2ba638b830e8e83) (w 0x1bda579c1a50a85 0x1cdc1864af98c3a 0x2c0630e86c48e6f 0x432581c3fd0b69))) (q (q (w 0x237c07e4b11810e 0xfbc4d983cc9633 0x6c44af49b3806e 0x1c7e2b5871e963f) (w 0x1fda599c0270701 0xc2c3d182e50192 0xff42484b3f9572 0x2d261a6845e968f)) (q (w 0xc2a5a5c6950615 0x16742fb47178e2e 0x2d560f2858496a7 0x2d662ae8b578ace) (w 0x112a5adc08708b9 0x8ec48a4b5d811e 0x2d7e3508704922b 0x2c725b0c38d0925)))) (q (q (q (w 0x12345944b63881e 0x2d9e04d811296cb 0x257a5b4c0990225 0x163a5b5c5750ae6) (w 0x1aac19b4b6d8ad6 0x2ac2494b6f8c3a 0xdc42474b7186e2 0x1af422783cb07fa)) (q (w 0x2dce4b188d312fa 0x116a5bac38d16b1 0xb9445f4b7787fa 0xc3c311859496f3) (w 0x2df6007845e96f7 0x2caa5bfc137132d 0x12f41944b2b87d6 0xc8c23a44bb8976))) (q (q (w 0x2e0e09e830a9703 0x149a5c2c41b08ad 0x13dc2ae4b878682 0xe841cd83ca9713) (w 0xf2c010861c9717 0x1ec2064b8d879e 0x1b125c7c449089a 0x113403d840d171a)) (q (w 0xebc1c84b918892 0xf9c1968b909727 0x5b41a7831a972b 0x11245c783fd0d86) (w 0xc6e40487f91002 0x200c194841302d9 0x2e6613f8248972f 0x12ba5cdc0470221))))))) (q (q (q (q (q (q (w 0x102a36fc69d0dbe 0x2e762d185a10102 0xf3c1e580210709 0x18740448782973f) (w 0x1a8c07f80fd007a 0x1fe440083e709c2 0x2e8625284a90fba 0x2e845d1caf109d5)) (q (w 0x124405580c70f82 0x12b43d18499082a 0x2d2604f8b489743 0x2e961d3839b0a99) (w 0x1c1a5d3c4151639 0xe2c5cb47078c3e 0x17dc4a384e69753 0x2eae4a684e6928f))) (q (q (w 0x168c5ce80811601 0x9c42e640818b42 0x79418e85848b9b 0x13dc5c4856700ba) (w 0x14bc1b18528975b 0x16d430382d4975f 0x181630282d48c0f 0x2dfa5d8c0c905a9)) (q (w 0x12b43764b7f85c6 0x32406587a30f82 0x2e241d686b48ddb 0x21c22f4bb389ee) (w 0x2ede1a6845c976b 0xb5c5dcc26d04b1 0xc745c04bbb85b6 0x2ef633b80fc9703)))) (q (q (q (w 0x2efe2e582530b65 0x17da5e0c68d061d 0xccc2264b05960a 0x2f1646a88049787) (w 0x124a5bbc08716ed 0x21c5e143918722 0x2f1e12a82949787 0x234c4a58b1509d5)) (q (w 0xc2a5e4cb0907d6 0x12cc1944bcb853e 0xee45aa44b3896e 0x6f25aac55d0ace) (w 0x2eda5e6c64b0cba 0x26c22e4bcf8136 0x2b341a1c34317a3 0x31c24884930716))) (q (q (w 0x13ac25684610f46 0xfac469894b09d2 0x20343e083c11006 0x2f56483810e97a7) (w 0x4d45964bd7822e 0x31c04d87a30226 0x1f045e9811717ae 0x2cb647684e8826b)) (q (w 0x4d424c8bd387d6 0x1f025ebcbc90ffa 0x2f5608b87fd17aa 0x11845ea84891639) (w 0x4d424c8bd71656 0x263a09acbc90ffa 0xe6c244cb9f0d5a 0xfac37f84650666))))) (q (q (q (q (w 0x2bac09a4bc9884e 0x2d7c29b41358ffe 0xd6c25284a916bf 0x164c27484eb0322) (w 0x234c4e9894b0b1e 0x24442c94bd7961e 0xcc45683cd17b3 0x43c08a83710282)) (q (w 0x2f5a5edc0c70926 0x14441f58bdd8ad6 0x203440387f91002 0x2f862f5854c97bf) (w 0x31c5f1c1411735 0xdc45f085a097cb 0x31c248849307fa 0x13a25f0c4ad0f46))) (q (q (w 0x252c5f08be787d6 0x2bf446987290e16 0x2f7c40284ef12c6 0x203440387c10ffe) (w 0xba459084e897bf 0x2f7c4044b21895a 0x2f943d14bdf826a 0x1f041f68761026e)) (q (w 0x2f6c005811097cb 0x4dc3d14bdb818e 0x15ac08b87c117b6 0x2f6e5f2880d100e) (w 0x163a5f2c033079d 0x3664e9856b01b2 0x4d43ff8bdb17bd 0xa6c135825a97b7)))) (q (q (q (w 0x2640c28bdf853a 0x117419987fc97d3 0xa740b180150a3e 0x8ec12287f50132) (w 0x202c3068bda97d7 0x201c06c8b0e97b7 0x2cc206cc80d07d6 0x31c3fb87a317d6)) (q (w 0x43a598c0ab0196 0x1e8c0638bd51786 0x45c3e084e3026e 0x4441998be49787) (w 0x2cc408b87c117aa 0x2f4c5e184e508c2 0x29a44ac89511296 0x2bf458788d312fa))) (q (q (w 0x36440284ef12c6 0x126440387c1101a 0x2cc614f830e81b3 0x13f45ed8aeb01b1) (w 0x3663ff8809026a 0x113a09ac4611745 0xca25d1c4090126 0x13a25e1c47108de)) (q (w 0xf3c07c84eb1792 0x25442a2833316e6 0xfac469894b161e 0x1694123861081f3) (w 0x11a42f587f5131e 0x241c27584e9013e 0x115c22e878307fa 0x2dce195832f007a)))))) (q (q (q (q (q (w 0x15742b3857d0391 0x2e7c22085a097a7 0x263c32886ad09e2 0x13a423184650bd6) (w 0x25444a5857311c2 0x2c3c4698bd70e52 0x2f5609583eb12c6 0xcac5edc5390a4d)) (q (w 0xdc41c588b10652 0x13b40404be58aba 0x13a425285eb17ca 0x25444a58569007a) (w 0x234c5eb86bb0e52 0xfac2888963161e 0x1aee29c8b868103 0x2025c3c09f176d))) (q (q (w 0x1fe4400880316c6 0x1ffc06c88090fba 0x2a32040c7fd1016 0x114459f852d030a) (w 0x1bc424784930d2a 0x177c5e188e10716 0x2f543fe808108c2 0x200440183eb0256)) (q (w 0x151406c88090ff2 0x202c288880d0ffe 0x129423184e48103 0x1fe440080f888a3) (w 0x2dcc1e540f98ffe 0x1fe44008371079a 0x89c30f4a8d8fba 0x163c2c986a30a6a)))) (q (q (q (w 0x1fe44008ae715c2 0x2a342ae4ae18fba 0x12942548ae10ad2 0x1ca4406812b09d2) (w 0x254457e898912c6 0x234c4a58b0f13a6 0xfac404860b0d2a 0x3e43fe83eb026a)) (q (w 0x234c4a584fb01b2 0x22ca040c081100a 0x1b5207cc4370766 0x364040849907d6) (w 0x4d620c848e8103 0x2f5a040caeb0101 0x14443fc880115e2 0x22ce172830a8dab))) (q (q (w 0x1b52546c19116bd 0x2b8640683eb0ad6 0x201a578c2e50619 0x9042d14ae195c2) (w 0x198430f81bb0b7a 0x17ca59fc7dd1002 0x2cfc35184a50b76 0x163c2c981d10a6a)) (q (w 0xdf41ba8ae70a9e 0x200455d83eb0ad6 0x1cfc38c84ef0ff2 0x1c2c4b1872911ce) (w 0x2b84402880715fa 0x20406c8809101a 0x2b5a040c80b0c1a 0x96416940d98716))))) (q (q (q (q (w 0x2b861b8813495af 0x1aca59fc58b0bf1 0xf3c5cf803d0c3a 0x6ea5afc3331746) (w 0x16825b1c6190cb6 0x149a5b9c9630e52 0x2c245964bd58a62 0x203424f8be587d6)) (q (w 0x202c306808117d7 0x2b6e56d85948103 0x15925f6c4ed0abd 0xb944cb4bef86e2) (w 0x2fce24f8b2a97e3 0x2eb25fac4f71619 0x154a5d4c5391752 0xebc2474bad857a))) (q (q (w 0xc8c2394bf78772 0xecc1944473863a 0x2fee12a82d497f3 0x2caa5f9c46117e5) (w 0x234c37286251742 0x2fcc3ff846111ce 0x13b42ae4ba18102 0x112436688f70a32)) (q (w 0xe2c5c488050666 0x5b402e8b9707fa 0xfac5b6405d8ffe 0x201c473871902db) (w 0x1184298836b00ba 0x2e843fe808117e6 0x1b3c2528b9080bb 0xccc4698b2b0d7a)))) (q (q (q (w 0x1f743fc8b9187d6 0x20145f984610b2e 0x1ff4040805d17ea 0x94c2da405d9742) (w 0x2e545464b978b8e 0x2cac22885930952 0xfac2b5816d1722 0x1af447387190dca)) (q (w 0x201c546c8d30d9e 0x2fcc5d087fd00ba 0x1f743fc8801101a 0x183423080810b2e) (w 0xccc5e2405d9016 0x2f245c84b958656 0x5b44038ba9100a 0x165c3ee87f91002))) (q (q (w 0x1af44738719101a 0x2f945d387fd11a6 0x2045f587ff1016 0x1a725c8c53100ba) (w 0x2e7c18d86b108ca 0x1fe44008545172a 0x2c54546431b8b2e 0x20041f5831b100e)) (q (w 0x1af42cb87dd0ff2 0x12a425288d30d9e 0x2f945d387fd101a 0x1740408beb0ffe) (w 0x176405860d1722 0x442040c2551689 0x4d218dc04f0282 0x1a765ba8b550646))))))))) (q (q (q (q (q (q (q (q (w 0x44a405c3470a4d 0x1f043b0804f120e 0x4ee08b81250276 0x2962483c04f0221) (w 0x10bc4824a8d804e 0xcc02a8ab09723 0x2e561c483289563 0x72209dc13b0f05)) (q (w 0xd2446c4ba183ca 0x4ee09d84e891b3 0xe0e4c786ad0705 0x16842d382610b81) (w 0x2d762338b5c9753 0x16e45e2c29f0bcd 0x1a761c6869c9793 0x124a5f2c0ab1561))) (q (q (w 0xcdc2244beb8966 0xc7c19d8b8497e7 0x2e4621b8b9097fb 0x124a5ffc68b0c11) (w 0x124a5f2c38d17ca 0x2d961c6890516ca 0x2ac2248ab111fd 0xe34482849307fa)) (q (w 0x30061a388fc91ff 0x1302601c64f0d4d 0x8ac30f4c05863e 0x25c0804c07844e) (w 0x302e12f824a9813 0x452606c37107b5 0x2a143fb4c0f80aa 0x1a8439985be9823)))) (q (q (q (w 0x30561d68a709827 0x2cbc46c83e10275 0x118402e87fb11da 0x9a42148c128277) (w 0x305e2e285b0965f 0x2cbc2f94c198822 0x4ec59245f38bf2 0x23161c488c48277)) (q (w 0x1bc2592c38907ad 0x25c46048c99192 0x19c63388248965f 0x13aa60dc23b0b4d) (w 0xf842c78c1d8e42 0x202c29785311802 0x2b9c5464c01868e 0x2aec38589d30a9e))) (q (q (w 0x20042778afd161e 0x201c2b5805d0ff2 0x25f419b844c951b 0x8407f4c1f92c6) (w 0x30860dc80b70aa2 0x263c34b8ac3183d 0x129426e83f30d46 0x191c5f24c1f8952)) (q (w 0x13ac1a486f107be 0x12645b2838d07c2 0x1fec09d849f0ffe 0x30044024be580ba) (w 0x201c27e8a8d0ad6 0x129402e87fb17ca 0x202409d849f0952 0x13ec5e98b7497cb))))) (q (q (q (q (w 0xd241ef800b176e 0x30061c684930192 0x308e22e80110a5d 0x13f45468805068e) (w 0x12645f284611802 0x12b43d184a9094a 0x4ec406849f0ffe 0x2f96404805d0ff6)) (q (w 0x13ec4eb804b15a5 0x2d941c6869d026a 0x11243768b469803 0x308434b83370fee) (w 0x13ac1f98c1f131e 0x12643ee87f91002 0x127c3ff84a9094a 0x1b942b5805d0276))) (q (q (w 0x234c367862511ce 0x1b52376cafd0e16 0x15ac40286ed09ba 0x1ff46008807151a) (w 0x126402e87fb17ca 0x127c3ff84a9094a 0x1b5640688090276 0x1b94323897f11fd)) (q (w 0x2d941f084eb0de2 0x1743fd813b0932 0x15ac1fa8bd68ddb 0x201c3fc8801151a) (w 0x2a360dc855291ff 0x13c0a08b110895 0x23fc46987610d9e 0x1ffc063805d0ff6)))) (q (q (q (w 0x12441fe8be50ffa 0x12640638493071a 0x1f0402e87fb0ffe 0x12b43d188090daa) (w 0x4ec24f84a50952 0x1c9c5f04761901a 0x201c2778afd0e16 0x1e8c0638493071a)) (q (w 0x127c3ff8499095a 0x23fe02e87fb0276 0x23fc3b084dd17b9 0x31c249838d100e) (w 0x200440486d50f82 0x12b43d184990ff2 0x4ec406849f0ffe 0x23a236ac05d0ff6))) (q (q (w 0x29f4005808713d6 0x2ac06387c10692 0x2e9c20a84610922 0x1fec25687a30932) (w 0x127c3ff86d500ba 0xea23b0c13b101a 0xdc455d4807830a 0x1fec28884f31652)) (q (w 0xd2c29648ff80ba 0x23fa588c1851577 0x13ac1f083f30d32 0x1fe440088e70dca) (w 0x165c25484a50dda 0x1ffc36a87610ffa 0x1a6609d880d093e 0x2b1c3fa80b71821)))))) (q (q (q (q (q (w 0x2ac400687c1012e 0xf74351803300aa 0x1124043832b0662 0x1f743fc88010896) (w 0x8ec00f8b169003 0xca436187570006 0xcac19f807b171e 0x1f041ee80fd01fe)) (q (w 0x3240638ab10fee 0x20041fe84910156 0x13ac1f08b29070e 0x234c37286250d9e) (w 0x201437684f911ce 0x1f743fc88030d32 0x1ff42cb84a9094a 0x1743fd86d50ec2))) (q (q (w 0x127c3ff84ad0f46 0x2c5409d8499101a 0x106a02ec7610ffa 0x12c4f0413b885e) (w 0x176575805c8d33 0x1b0e293836b0961 0x2f6a36ac01108b9 0xf844ec433d867a)) (q (w 0x1d861da83288ddb 0x1723d1c4050895 0x1014224405d9612 0x1f7611d82948f83) (w 0x153a3fbc3710dfd 0xec401748018356 0x201605884809007 0x13e2258c4f70961)))) (q (q (q (w 0x20360e382130306 0x132c08a809b1029 0x4443e148ff9472 0x4524f0c117023a) (w 0x23fc4734ab18136 0xbcc4f0830d0d1a 0x2bae1a4845c93c3 0x12b427384670f09)) (q (w 0x2c2626586931296 0x209458ac60d1045 0xd2440a8b09168f 0x196c0df4b0987ba) (w 0x84c3fa4b658c32 0x1e125c7c2170446 0xb5c4074bd7827a 0x127c5f84bdb85ba))) (q (q (w 0x209424f899697bb 0x204a5f0c60d158a 0x10ac1324be587d6 0x36c0c781d9074a) (w 0x158c40f40db81ba 0x2f6a06ec5690ad6 0x7fa0ecc30d15e2 0x19b40ec82658356)) (q (w 0x124c40b41d98d2a 0x13a41b88499093e 0x76435f86f1079a 0x182a0ecc10f022e) (w 0x3143d243a589ae 0x2bc4186880f05e6 0x7645eb83a50d2a 0xfb41108b4709ae))))) (q (q (q (q (w 0x11c40987f50ec6 0xcc005805500a6 0xe9609c878483b3 0x1a22215c2e3117d) (w 0x12b44cb4689895a 0x2f5c4774bdb85e6 0x30060e3881e97e3 0xbcc2568223132d)) (q (w 0x2fc2608c1410f4a 0x204c3b1846107da 0x154023800f08ba 0x76440a88eb0016) (w 0x23ae0e382da83b3 0x44a5f8c60d1049 0x307e02d81d9028e 0x253e24f894f15e1))) (q (q (w 0x205c407822d168e 0x45c60f80c7018a 0x84a60fc1d90226 0x8843fa8c218022) (w 0x13dc2b34c25842e 0x12b457687a4984f 0x2b144128817132e 0x119c411860d17c2)) (q (w 0x4140ec84cb027a 0x2b163c2809b102a 0x18344cb82f31049 0x205423388230942) (w 0x1e9440b8971025e 0x2b1440780c50196 0x204a4b8c7850136 0x2b161b8837907be)))) (q (q (q (w 0xf741ef83f70725 0x7640088b8e97c3 0x6ac108497192e2 0x88c3fa82c71853) (w 0xb8c10b80ab0c4e 0x44c0a087a5101e 0x30ae3b181d912e2 0x30b627484ad168d)) (q (w 0x20942c584ad0bf1 0x1e9440782e30c1a 0x7644b881130282 0x1d2661587490ec6) (w 0x2c261f58b091025 0x45c61687491045 0x25c408981410f4a 0x30ac378876303b2))) (q (q (w 0x12341ef47498196 0x2054615ca7d0692 0x25c43a48a110996 0x10bc487474983b2) (w 0x30be53e834908ba 0x2f841118a350fe9 0x545c74be1842e 0x2e3a5f0c1d917c2)) (q (w 0x2b142414b8f83b2 0x1b940e38955103e 0xfac3fa8c2d0422 0x2f8440980150446) (w 0x85c08b80ab01a2 0x2e3c0a087a50942 0x44c3a488170992 0x1d263b181d912e2))))))) (q (q (q (q (q (q (w 0xfac24089571859 0x30bc22d881307fa 0x206c2308467102a 0x128408b87850156) (w 0x25c408981410f4a 0x372562c76303b2 0x17e43fa856b1802 0x183441282f31822)) (q (w 0x262424183711046 0x139c37286e712aa 0x11dc25080d1158a 0x1d8c0a087a50156) (w 0x7644b88113022e 0x30b41f08b0881bb 0xb8c18686931296 0x37440b80cb101e))) (q (q (w 0x1d8c3a481410f4a 0x7644b88113022e 0x132c617881481bb 0x25c406e87499422) (w 0x1d2206ec1d91036 0x3723a4c1d91036 0x1d2406e83f5183e 0x127c5a34749820a)) (q (w 0x1e945bf880e92e3 0x44c6128aed0196 0x54a562c1d901ba 0xa9c15480830056) (w 0x18d403180a9014e 0x27e430d86110032 0xf7c40983ed06f6 0x120c20383ff06e2)))) (q (q (q (w 0x25545628817155e 0x1bc437286330c6e 0x20643ef881109ce 0x37461280870156) (w 0x205423384cb0026 0x1d2408987850136 0x131200cc97103b2 0xb8c18686931296)) (q (w 0x2bb406587a5101e 0x132c2338019102e 0x309404d88150f0a 0x3740ec87490226) (w 0x131200cc0dd074a 0x44408b84cb11da 0x26c40a878508ce 0xae0ec8019022a))) (q (q (w 0x1e940088b8f13c1 0x44401587630282 0x2d1c0ec8019022a 0xae3118a668033) (w 0x1872041c66303fd 0x17da053c0b3016e 0x2a6176830b04ce 0x37610c821d0c31)) (q (w 0x76605a80b90c35 0xe9616f82a70615 0x188e10c821d02a5 0xb6a319c389118d) (w 0xb5a31ac2d704da 0x13b45ea46378192 0x10e421785b08cc7 0x1d2602482128873))))) (q (q (q (q (w 0xb5a476c08d0f09 0x8449f4971838e 0x2abe00a821493c3 0x852562c5971551) (w 0x14a2502c213140a 0x1641ee4b0982ee 0x157c1d7838e968f 0xf325c7c56716ff)) (q (w 0x13dc5ab4bd59356 0x171c2d94b579712 0x3c22e4be184a6 0x5dc1074c018226) (w 0x307e52a88249823 0x309614d85e308b9 0x1f62616c1630429 0x27341c38c319786))) (q (q (w 0x133c4978a2d1386 0x158c0d58a4e9867 0xca427e8531076a 0x14bc296875d1486) (w 0x15c20a840f1276 0x2c9c005800d0096 0x25841a383df0066 0x24bc51689c3139a)) (q (w 0x24ec3b04a4f899e 0x234249dca9d0aba 0x8040b58a39184a 0x15c3ae8a43044a) (w 0xf7c019800d0096 0x293c22e89c51652 0x133c1a48a7d081e 0x23464e18a2d125e)))) (q (q (q (w 0x1f624e2c2dd0619 0x299c3ed8a398c1a 0x89449d8719148a 0x293c46884fb11ba) (w 0x12c02b875d1486 0x103c59483df07c2 0x27341a48a7d082a 0x23464978a2d1386)) (q (w 0x123c49dc4371639 0x270c4978329081e 0x30cc22b4a43939a 0x28b452183d3149f) (w 0x270c4e68329081e 0x28b41fb83f9125e 0x290e4c2849087ef 0x30ce19484370921))) (q (q (w 0xdbe2988c3106dd 0x28b41fb86991385 0x293e52789c287ef 0x30d651683491385) (w 0x293c5168b271385 0x30de51689c30692 0x168261cc5b90bcd 0x1a5439288cf1792)) (q (w 0x8b453387230e32 0xca45e18367027e 0x2c468472587ea 0xe1c51688d187be) (w 0x1d7451689cd0e4a 0x103c1fe87db07ee 0x270c49784150fae 0x28b41c383d68e4b)))))) (q (q (q (q (q (w 0xdc41eb4c3b925e 0x163c38c87091582 0xfdc3ae83f5145a 0x141b743d78ad6) (w 0xca45e1845d07ae 0x103c4e687251876 0x272c52287db0fb2 0x30dc4e1892f082a)) (q (w 0xdbe51689c30692 0x79461a89d51539 0x105427d855d0ace 0x28bc4978a2d1386) (w 0x270c1b78a2f164e 0x1ac21b7c511145a 0x28e41b743d78c96 0x1f4c1a388d086df))) (q (q (w 0x1b521fbca2d06de 0x273427e852f1862 0x270c1b787d3068e 0x28b44978387145e) (w 0x1c9420a8a4e8e4b 0xdbc3e98347125e 0x270c1fb89c3145a 0x85c4e2436f899e)) (q (w 0x1c9633681fe87ef 0xd84468ca791865 0xc32497c45f08b6 0x6ac17189419282) (w 0x45c1098215042e 0x45c10b89ee9387 0x79c1368300938b 0x27146148a1a9397)))) (q (q (q (w 0x26c1b749cd848a 0x286e1528a9e93df 0x11724bbc977061d 0x10c45fc4a2d8276) (w 0xd7c517c4970926 0x2a045148a0486bf 0xdbc04d80130022 0x277e4ef83dc948b)) (q (w 0x24341ee4a4f9502 0xd2453e8a81121b 0x289c5b3836e953f 0x16da5b3c36f00a6) (w 0x9c42db4bf9882a 0x27da138c4150b62 0x95c2db4c2983a6 0x1e2a138c41504e2))) (q (q (w 0x1a143108285054a 0x105450789cd048a 0x2d9c4e1816314de 0x1eac06588290156) (w 0x214404d8115018e 0xdbc50c80530996 0x184c52e49cd899a 0x8b40158af08c27)) (q (w 0x1eac0bf89c28057 0x32c06381071052 0x2864266836f0156 0x2d9e4e68a1116ce) (w 0x28445b380531269 0x1334428836f139a 0x60414d49cd8996 0x273402c8ae296cf))))) (q (q (q (q (w 0x14542ca4c3186de 0x1c244e982890aa6 0x1a3434888690cea 0xfec4fe88cf156e) (w 0x1ac0d5886b0ed6 0xe341c383e1042e 0xf74109821506e2 0x4c00888ff1502)) (q (w 0x45c0438c310136 0x1642658111022a 0x21b2467c9cd06de 0x56c12b85b7148e) (w 0x21ac40a81ab039a 0x9142db886c839b 0x73410889c50476 0xdc41c6848d09f2))) (q (q (w 0x60c40a8a8110d2 0x1eb44e1817f002a 0x31c05584cb1336 0x233c0658a450226) (w 0x7361b789cd00b2 0xd2453e848d1501 0x233c0658a45039a 0x7361b789cd00b2)) (q (w 0x233e02c809b153d 0x218a47fc2a512ed 0x27340e68875119e 0x7361b784cb0992) (w 0xdbc04d87510225 0xa943c747519252 0x91457c84f492ef 0x147c0da81b300f2)))) (q (q (q (w 0x1be40fe8289050a 0xc3c34688dd0cea 0x4f43c746f982d6 0xb8c099830c9387) (w 0x29f4217845c8267 0x4e437c49c58692 0x2da209cc2a50442 0x9dc04246f980aa)) (q (w 0x6cc30d4277886a 0x189c18482c70c46 0x1c04121823d0d2a 0x188e0b5851f0cf2) (w 0x8ec122829d1421 0x1c0604d810e8cf3 0x7fa4e6ca070585 0x2e842ae4a07950e))) (q (q (w 0x274c5154a458ace 0x169c296872b0a62 0x2a4c2b384ed09f6 0x7343fd81ab036a) (w 0x281a395ca0f099a 0x2f7c00c872b0442 0x123420a8a0f0cf2 0x3c3b4845f07fa)) (q (w 0x42c4148047001a 0x1d441b780ab0196 0x1fec26588510066 0xdba085c4cd039a) (w 0x42e005810b021e 0x1eb2395c3470a5d 0x27fc43882e30972 0xe3443581b51402)))))))) (q (q (q (q (q (q (q (w 0x1fee11084970922 0x42e1b780550215 0xcac1a6862314ad 0x1054138845f09da) (w 0xb8c508871d141e 0x1c76195851e8c47 0x281e085811306dd 0x266c0da82e31415)) (q (w 0x4441b780ab0196 0x4c40e687fd06de 0x1d441ef838d10d6 0x282e08584cb144e) (w 0x1eb24fec4cb13f9 0x1e344fe8a0b15da 0x42c3a8836f0026 0xd7c1ed410b8996))) (q (q (w 0x42c40a435f87be 0x281c265836f0132 0x42e1b78a070136 0x28ca3a8c22303f9) (w 0xa7414d823b053e 0x59e0b389f693fb 0xdbc0828973185d 0x8943b249738216)) (q (w 0x4146158972940f 0x158a082c10b06de 0x196c30c49738ad2 0xc4460183349417) (w 0x28ce11188fe9457 0x7f22d2c7270b49 0x9141424a478cda 0xdbc4f78114950f)))) (q (q (q (w 0x202c4414105820a 0x286a4f7c5090a16 0x45c07482d50476 0x1d36111874c953f) (w 0xd1c535890d159d 0xc5c28089f6921b 0x2be6266885694d7 0xd8e1b5836308b9)) (q (w 0x27f6085811713f9 0x6d417182231281 0x2a5408581171526 0x13ec0e68a45039a) (w 0x27f40c28a6f082a 0x123450c84cd1052 0x20a405589fd14de 0x31c26687ab0196))) (q (q (w 0xdbc0828a19022a 0x27f630688609283 0x42c08b82a50c45 0x28440e68a951432) (w 0x20a43d589410f16 0x133442a883d0fc6 0x45405580cb018e 0x26c0828a1906de)) (q (w 0x178c509410586de 0x58c1fe829b08b6 0x259c39482030b4e 0xcc16186870d0a) (w 0xdbc08581050212 0xb940e68a95036a 0x188c00686788c47 0xdbc08581050212))))) (q (q (q (q (w 0x2732311ca5709de 0x188c5088a1d048a 0x41401981b505ca 0x188e52b81cd152a) (w 0x1c9c2a989db0b4d 0x13bc50e86650e16 0x19e40d58bba8cf3 0x41408380331422)) (q (w 0x73454a836f0216 0x297233cca19141e 0x2f2c14d46858932 0x45c16b82dd001a) (w 0x188c5298679020e 0x169c3968695142a 0xdbc0848b7d07fa 0x295c27781050216))) (q (q (w 0x30945094687941e 0x6ac1018163001e 0x169c396866d0d0e 0x73454a80330cf2) (w 0xdbc0848b7d07fa 0x295c27781050216 0x2854507862314a6 0x19e411d86fa8cf3)) (q (w 0x734507862314a6 0xdbc0858105020e 0x124a311c545142a 0x2f0c1c5867996aa) (w 0x41c007845d1426 0x188c54984fb15f2 0xdbc0848b7d082a 0x188e50c81050216)))) (q (q (q (w 0x188a0f7c1ef0b09 0x14ba311ca130c1a 0x2342343c00d001e 0x1cb622f845b0682) (w 0x14b41b185df08e9 0x2edc007800d081e 0x28640838af90e5a 0xdbc08281090c46)) (q (w 0x88457841078216 0x41402a81068213 0x7344b6410586de 0x25cc2c94107820a) (w 0x21ac4e98a2906c7 0x280401586910356 0x41408581170212 0xfd42658107044a))) (q (q (w 0x182413b80f08213 0x12e42b480290ff6 0x1eb42a8805f018e 0xb74171870b0c62) (w 0x7fc4ff86650cd6 0xdc41c6886b036a 0x12e42494029822e 0xd8c4354277818e)) (q (w 0x1a440d581b513a6 0x1eb4171813313fe 0x424438802904ee 0x42c08b836f1336) (w 0x132c0828929144e 0xa61fa8107044a 0x414084c60d10dd 0xd8e009852e8267)))))) (q (q (q (q (q (w 0x58c0b584ed10d2 0x19b438482011582 0x21ac53387230e32 0x27a2311c371071a) (w 0x4c3c683d9153e 0x188c24b84930862 0x21c0838a270216 0x24a41b780cb022a)) (q (w 0x41440a810510e2 0x32c08a81330132 0x414494836f0052 0xfd408382250996) (w 0x414513836f00aa 0x15a41f085928053 0x28a42b183db0267 0x6ac0da89d310d6))) (q (q (w 0xb8c18689ff0d22 0x414513810b022e 0xd7a311c1070446 0x219c332ca271452) (w 0x414494836f0196 0x237413282da8cd7 0x1d3450d868d0476 0x26440a42658446)) (q (w 0x45404382650e5b 0x1eb4311882b0196 0x1dac02781410f1a 0x42c08b836f0052) (w 0x41c0828929144e 0x32c57140298996 0x188e50d878c84cb 0x205437982d50476)))) (q (q (q (w 0x454043811704ca 0x21c31142658196 0x8ec39680cb022a 0x45408b826505b6) (w 0x184c53342658196 0x42c0e682648c27 0xa401984cb0cd6 0x736082892906de)) (q (w 0x2ca2132c3f514cd 0x21ac51485630266 0x274c16381ab036a 0xc3434686910d02) (w 0x2ac06387ad05c6 0x266c4948a27022e 0x41c2658223039a 0x4ce082836f0216))) (q (q (w 0x188e08286651251 0x1454298852b10d1 0x154c2ca816309da 0x237438489d303fa) (w 0x21c2295c68d0d22 0x14ac57886658212 0x6d408b83e107a6 0xcc099862310d6)) (q (w 0x7344cd88670052 0x42c08384cb0446 0xf4e0828a2706e2 0x1dac09c89d910d1) (w 0xb8c3d681410f1a 0x2054195883f0fca 0x15bc535413995c6 0x59400e807d047a))))) (q (q (q (q (w 0xb1c16185510aa6 0x2374340870903fa 0x205409c830d0d1a 0xdc41e983dd15c6) (w 0x24a4513811706be 0x188c43581b50fca 0x219c01480330266 0x132c11181cd1336)) (q (w 0x4141b7810b020e 0x4161f08c0c8053 0xa6a083c1ab146d 0x10c420c410b8132) (w 0xca42098a428267 0x8f417382c28273 0xdbe168829c839b 0x13bc2d143d3842a))) (q (q (w 0x157c1d785668a57 0x19ae11189dc8c47 0x1bce01c80410eb9 0x1bcc3e480350ed1) (w 0x1cb64da805c8de7 0x1da23fdc333079d 0xfbc2ca48d187d6 0x250602088e49253)) (q (w 0x25b61f58bd509d5 0x139a4b9c0970895 0xfac1e6499b895a 0x159c246838e936b) (w 0xb5a4e6c2d10c46 0x7be311855f03de 0xb944edca4d0c15 0x16c44e681ee93bb)))) (q (q (q (w 0x22c24e6c60d0b66 0x157c1b8856917b2 0x197a4f4c3eb0ace 0x582500c1bb0c36) (w 0x32c16d4a0f9062 0x844006820e9423 0x58250ac1c11427 0x1d5c3a74a198fa2)) (q (w 0x13dc297474f8b66 0x287627b85289437 0x83a513c27305a5 0x14ba514c19d0332) (w 0xbec56b4a378656 0x294e2188416949b 0x295e10a81c31409 0x70c535c57b0abd))) (q (q (w 0x70452482d69527 0x289e1358a26952b 0x2a7e24f84a10f79 0x2be622d85dd0b61) (w 0x28b25d0c3790795 0x84a5e5ca6f002a 0x14c08a4bd58332 0x5fc14e4bd98136)) (q (w 0x30ae0628bd89807 0x2df2618c17f0429 0xb5a516c00f145a 0x12b443f4c338196) (w 0x207261aca9f0f5e 0xdcc5454c3789de 0xbdc1694c3b86f6 0x2e3e0e38b8e987b))))))) (q (q (q (q (q (q (w 0x2c0a61fc0110225 0x15ac3ea4b038b72 0x310e0c182129883 0x5d43a44c458d0e) (w 0x31260e08a19188f 0x312662480490421 0x3082625c0490419 0x79450c4c218016)) (q (w 0x18de17e8636989b 0x2e6612f80791731 0xf32627c6970c31 0x134c1bc88d30d7a) (w 0x314e152877e98a3 0xa45914c558f86 0x316609e877e98af 0x124262dc3790905))) (q (q (w 0x15ac3a04c5d8192 0x2f760148bdc8e83 0x17940d2836b0a85 0x317e24f87cc8bcb) (w 0x31863cf81310efd 0x318e1b5836111a9 0x105a632c53b0a51 0x802633c3290716)) (q (w 0x14ec626495392a6 0x319c58686231712 0x1f441a683450652 0x1f642e385c509ee) (w 0x286429d8b0a989b 0x95a585c7d909ee 0x148c2ed80130536 0x188c58581c5161a)))) (q (q (q (w 0x171c2e287d10652 0xd1427b85b70fb2 0x2d743bf4345989a 0x9443e188d30d9e) (w 0x13dc2d883fd0b66 0x171e2f0829a8a47 0x13dc58685b304ae 0x176c0e289cc8bb7)) (q (w 0x2c3429d85231432 0x1f2c4b780150026 0xd2c27b8345069a 0xc745ab43458fb2) (w 0x722291c5cb0a86 0x25be5f085db8306 0x148c2d982530bb5 0x7942ac8a1912de))) (q (q (w 0x235427b852f0336 0x25bc3ec4523868a 0x13dc1a2852f02b6 0x1b5421984168bb7) (w 0x14e42ec83290716 0x1abc2d987570ba2 0x7142918b890fa2 0x66c2ed8a190bd2)) (q (w 0xd1446a84f70a5e 0x1746357852e8a47 0x148c3ed85c30fb1 0x7142e885b30b6e) (w 0x14bc0cd85db1432 0x148e1a288d509ee 0xff42b383711565 0x17142d884130f9a))))) (q (q (q (q (w 0xd1446a85390652 0x1f4427b85230c46 0xd1651c87db0fb2 0x2ba2291c38d07b5) (w 0x2c3a2e2c13d054a 0x150a2e8c4ef11f2 0x246c43745d986ce 0x1abe1bc88a08bb7)) (q (w 0x23e63c5846710a1 0x1e624b7c4670f2d 0x96c14a49cd88ce 0x2c2e1a287d695d3) (w 0x84a5abc08f0efd 0x22da626c1a10336 0x30d2633c31d0726 0x5c2634c4990922))) (q (q (w 0x63429b87030caa 0x4ac09f875c831b 0x31ae02088128e07 0x25ca476c8ed1029) (w 0x13443d1497389b2 0x31b604f8c028f47 0x1ae2564c4d31591 0x136c3a546b989a6)) (q (w 0x114626584508e97 0x2e8a495c4d51255 0x13646044ba389b2 0x31be26788d29813) (w 0x2ad2365c9cf0d95 0x141c60949cf8996 0xe0e1898382956b 0x2f6a500c14b1401)))) (q (q (q (w 0x136c4d94bdb826e 0x2dae2828b6a9367 0x59a4a7c4c9129d 0x136456341678292) (w 0x2b1e26d8b5e89b3 0x1f02265c4cb16b9 0x11c45fe47c189a2 0x26d626689b496bb)) (q (w 0x25b25afc4cd17cd 0x1334595496d899a 0x1bbe26986ee9657 0x160a527c059149d) (w 0x18b40224be783ca 0x122c1c940458c2e 0x18b60058b7c8917 0x1e1a5fec17f17bd))) (q (q (w 0x1242609c80f0116 0x13bc28d4c718932 0x31d61c6835e98e7 0x84a63bc56d12bd) (w 0x226a63cc03302c6 0xa6a63dc8610666 0x262452e4c7d8016 0x2ebc2a14c7f8dce)) (q (w 0x1441ee4c818a52 0x32160e4855e9907 0x42a383c7070a6d 0x15c38d410b82fe) (w 0x157c3118584990f 0x322e44781609913 0x284a646c3790aa5 0x9543a74c8f838e)))))) (q (q (q (q (q (w 0x297e0558a5e8e9f 0x182648c4050b41 0x14240b04061923a 0x324e1278160923b) (w 0x325601381d316c5 0x325e21a843304f1 0x16c2569c05715a5 0x31fc5af4c99882a)) (q (w 0x326e064849298ff 0xb6c16b82f91925 0x327e0248214993b 0x440bc8c93052d) (w 0xade51382b69943 0x852651cc070d45 0x18343ed4ca580ae 0x117c1b08a70994f))) (q (q (w 0xd342964a7188b6 0x31f2655c4f91953 0x1c9c2d14c7d801a 0x32240f5855e995b) (w 0x32c61b88496995f 0x31c2659c1810529 0x5ec6494cb587fa 0x17da65bc2970536)) (q (w 0x1cfc581c4811606 0x32e646988e70db6 0x2ca265dc3330f91 0xd143ea4cbd871a) (w 0x91414343458fae 0x289c514891c997f 0xab4157891c9453 0x15ac17985f89983)))) (q (q (q (w 0x33163c981609987 0x204a663c85702c1 0x1e32664c85902d6 0x116a665c0970116) (w 0x332c4764ccd810e 0x332e045879491db 0x26540ff4ccf82d6 0x33464418160932b)) (q (w 0x22c01a816b11e1 0x1e1c3b288330f8a 0x33561b8855099a7 0x2262523ca470c15) (w 0x24ba66bc82302d6 0x136c54c492f882a 0x336604b82889533 0x8040fe801f1851))) (q (q (w 0x29ae0e28a6a99b7 0x1d3e3a785d715b9 0x43a66ec1c5123d 0xc3266fc1110016) (w 0x48c1854ce18446 0x328414d4ce3854a 0x339e121828a99cb 0xb0c16280230379)) (q (w 0xef61de858499d3 0x141c0c5826702a5 0xccc1bc889499d7 0x8ca676c3cf079a) (w 0x67c1194cef833a 0x16d2039c07300de 0x28fc3a6423384aa 0x56c53f4a3f854a))))) (q (q (q (w 0x33c60ba821294ff 0x239a679c0350f95 0x27744154cf58052 0x21aa67bc23b04aa) (w 0x13b42b485470aba 0x175c5a2454786e2 0xa42768cf70b66 0x21aa67bc60d10e2)) (q (w 0x13b40d5854b0ace 0x2b945ba4cf986e2 0x5ac5234ae590a2 0xa467c8cf7102a) (w 0xfac5724cf78446 0x88c5234ae587c2 0x20540b5802919f7 0x33fe25286a099fb))) (q (q (w 0x2b42680c38d10c5 0x32bc5094ad185da 0xb944158caf838e 0x31466f4d038bd2) (w 0x341e0d585509a0b 0x8441ed81ab19a9 0x301c39a4cd580a2 0x1f2c68287ac9a13)) (w 0xc3c08b812b026e 0x685c9371056 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(12,12215115830),(20,95),(21,4612167947571941343249),(34,193138595101796551330933891082),(46,11677712430),(48,111526358554691710335696904),(57,62870562861605474578579596),(64,133603213639863),(65,1445681871819456526),(83,15089733922307694649371),(84,14020966716625668972576),(108,1139539913509396685),(109,212523165492200682788326650029407069528578917757329434),(110,14315123789751940145186),(124,125359158403281),(130,113808983597131),(131,1360181105307025455),(132,16980295766),(133,101167352111263),(141,702640708921843736),(153,133055739773139),(154,8929215044004330766538),(156,76473524235186243397812378),(157,133055538471123),(169,14905419600110310195234),(179,2089335797133173826439968242941962),(182,1657393389530579023),(183,1324114368627277863),(184,1324114369164148775),(198,472934040799199271),(221,10994520702001000833034),(222,10994736874783114616842),(223,10994736881380184383498),(230,11585118260682304167978),(236,14942272563556993196059),(247,9298217483319410770074),(281,1099011913835569335),(282,11879694480),(283,1914089222441615402),(292,11289668611578937106450),(293,282280554095039643588122443794),(294,11289920815357093109778),(306,1657393389530120209),(312,8966135553749580988598),(315,1139531115805270173),(345,16644513974),(346,120410080493651),(347,1116995524341612712),(356,11584965138294637936671),(397,932332544577454225),(410,1468220762757857351),(411,1468229558850879559),(412,1468229559387750471),(414,1121523315976560841),(417,118761685852319),(418,1040418382992457758),(431,8412701699742960402574),(433,127008760971415),(436,1139545412208287850),(439,6899906536318566621334),(448,12175256455500821782538),(449,262473514573395310948597170186),(450,12175328519691929477130),(456,8634067138824441004186),(466,1441184319908610073),(468,127008761307302),(478,138554371309709),(489,56524034363536096271450254),(491,12212194965348715659298),(507,175934545469472),(517,12470404365078758055954),(518,12470512453668838203410),(533,423370803787333661),(540,133605831155925),(552,1585335794150318160),(556,972895731106103367),(569,14564376781),(580,3724368744495445259213762556098501381221564482),(581,1053963822531436699),(600,74962366992199753001402566),(601,1026942225773822109),(605,1139536064882999453),(609,138553297944732),(610,1585318751786762257),(613,1540278906819895321),(620,8296213655892576140887563882840074),(632,194620672491619),(633,194621209362531),(634,194621209395299),(636,15705358563),(637,16242229475),(638,16242262243),(657,1058466322915647630),(661,13651113095330943262770),(667,1621353597059530792),(670,136355080093896),(671,136355080093864),(672,128108541313192),(673,136355079848104),(675,963830250285482059),(682,2580574),(699,2515288693821595292415957181939756),(703,138554371817676),(704,138554371817644),(705,130307833036972),(706,138554371571884),(722,1878064824006098994),(735,1675403390463148084),(736,1675407238955171892),(738,51680737886233),(739,1121524412602171542),(740,1094477526137757846),(742,1117027414004367539),(743,1135041812513849524),(744,4243233078744483151910),(748,136355079921832),(749,16644751449),(754,15638143161),(761,63140865383266934065693321275441217602),(770,1139532214310420634),(771,76473524203656097062863002),(773,3539038),(776,1751936541212688394),(777,4612167954170420625456),(778,1769950939722170378),(779,1787965338231652362),(780,14315123789751604543522),(781,1823994135250616330),(782,1842008533760098314),(783,15089887040847405711394),(784,3449143),(785,129207784546474),(786,3514655),(787,3547451),(788,423371354281426970),(789,3186959),(790,14430126223),(791,3481873),(792,3514641),(793,1058459725644292241),(794,102816485294234),(795,1139531114798727325),(797,3514653),(798,175925618925600),(800,2810143),(802,74955503988154381854113816),(803,3547423),(804,14499591230488700059682),(805,14647165183078376472610),(806,14794739135668052885538),(807,14499591248083033849922),(808,3187043),(809,133606032556210),(810,3186983),(813,3186987),(816,3350827),(817,127006881423459),(818,14362312790),(819,101167352111254),(820,2482270),(821,486445937515118606),(822,3547439),(823,3186995),(824,14757656497436332810258),(826,3383607),(827,1292584776276508704),(828,9298217483321558515866),(829,3547447),(831,3350841),(832,3383611),(833,11437373169657520209951),(834,1711489362825142332),(835,15503999119),(836,4612109405174630711325),(837,136355885244595),(842,3547457),(843,3187015),(844,118211460325521),(845,3219787),(846,76171255918323485374070991),(847,3318087),(848,14942313105852063088706),(849,15052993570294320398402),(850,10551929453568162258970),(852,114363102478407),(854,3187019),(855,9298212923638247186507),(858,8707921672962785788108),(859,1058466873409683661),(860,100949254004974105169363023),(861,1121523315976626377),(862,3514703),(864,3187027),(865,9150625517433354133702),(867,562999986569347103),(869,9298276039463033012434),(871,3514711),(874,118761685827751),(875,423371354281492506),(877,3514715),(879,2515266406971510306941989988876316),(881,1441184320109936669),(886,127007485706321),(887,481935743771099215),(889,927828394320977935),(890,423388948615282714),(892,113811735707807),(893,1053945129088696474),(894,11585073225236054728730),(895,1504258906229694538),(896,118208238706842),(897,10604380193),(899,259998239548003133278107533346),(900,3383659),(901,3416427),(902,3481963),(907,51681073496096),(909,114363102060686),(910,1612398074918617126),(911,563008783602286640),(912,3023201),(914,1950085030084952078),(915,3416435),(916,3449203),(917,1040455773166624934),(918,113261375897646),(923,486432744248049696),(924,103915862737067),(925,1382641371768307722),(926,120410483581133),(928,563008784273490000),(929,1040450275608510671),(932,96768768655505),(933,10551893412126692425745),(934,1441182120482701337),(935,9298253512116429856951),(936,166029410254886),(937,133605831188693),(938,1288059732078305294),(939,133605831123122),(944,1067478470241165512),(977,12618090910408166268950),(992,12618090910408166268998),(1006,101167352037427),(1019,1504313882884890703),(1021,100949106390486919353589774),(1024,1630397080600928354),(1025,111611974123661),(1026,104575551798932480008347677),(1027,127008761307319),(1029,1044962122311327951),(1030,8375664079363223412878),(1108,1094495120471548102),(1109,13429788191944845393964),(1110,11678122033),(1111,1504246261309063238),(1112,183623744045126),(1113,1441220604195176480),(1114,2892063),(1115,113813011112078),(1116,16644177969),(1117,3383583),(1118,2629919),(1119,51681073430560),(1120,10551947470165694996502),(1121,10552654622728702378006),(1122,1058459725644046478),(1123,932357836364963985),(1124,194067560792096),(1125,157783677075488),(1126,102816283074587),(1127,1026938926433427615),(1128,113259362000912),(1129,3506270),(1130,1094503917638443206),(1131,118761685827727),(1132,118761685909711),(1133,2842718),(1134,3383599),(1135,2351198),(1136,193519952723999),(1137,8486484160886587252763),(1138,423355959239426062),(1139,3383390),(1140,3246987262537337356310),(1141,1058448728716075162),(1142,117659958239255),(1143,51682952740896),(1144,232747236229651964539936358414),(1145,126453501706321),(1146,86871082934302),(1147,3481959),(1148,117661569327182),(1149,1058459724436398255),(1150,114363102445735),(1151,2029358041783033077782),(1152,113813011087511),(1153,3984857034282886316046),(1154,1058466873409683663),(1155,932333094467485841),(1156,1094495670428688586),(1157,114363102445719),(1158,8523422700980246069390),(1159,8412692695292820635790),(1160,3023183),(1161,87971601760401),(1162,101167351095319),(1163,2515288693821595256373964144181282),(1164,1026937277300465809),(1165,16643727447),(1166,124806650757288),(1167,1094478076094898346),(1168,1058448728514674830),(1169,108205613165563492789141574),(1170,11142297321521979711530),(1171,1585318751786704913),(1172,1657381842778980369),(1173,10551947470165694996494),(1174,1040440377856114857),(1175,8966144560948835467414),(1176,11142315338119512449038),(1177,127558852591791),(1178,968374535870169230),(1179,1441220604195176496),(1180,1558314196654440474),(1181,121510465020114),(1182,11179150264627227738126),(1183,32039412254177977467813898),(1184,3468343696068628963350),(1185,7490080713748104462364),(1186,1044962122311065775),(1187,37783211930971210739318816),(1188,932341340871843994),(1189,3514721),(1190,2892097),(1191,4612095889977903546400),(1192,3481935),(1193,1508732266602610702),(1194,3383643),(1195,2892123),(1196,3416379),(1197,2580767),(1198,3121499),(1199,2028448957264014187371642338213922),(1200,1040449725382910154),(1201,3440734),(1202,1139531116141191322),(1203,3481903),(1204,2213825487468333629454),(1205,1396217593001721878),(1206,396360202884218894),(1207,128649974718551),(1208,1058449279075868826),(1209,12617969311018801094687),(1210,2629943),(1211,119852807692343),(1212,1414228693312036890),(1213,199018786103370),(1214,3449175),(1215,3383639),(1216,423364756406321166),(1217,1040432131183337622),(1218,1139536064883155144),(1219,2892119),(1220,3416445),(1221,932341891634380959),(1222,963869287847886934),(1223,14315123807345938333762),(1224,1135006073687965820),(1225,16309330098),(1226,1589797059895312398),(1227,3468402265405652336672),(1228,986391133402873998),(1229,12987070829527897997341),(1230,1058448728581857446),(1231,1062978718233223343),(1232,932341340804694166),(1233,1139547611231699122),(1234,1094504467595583658),(1235,264949393987766175309473579026),(1236,3383631),(1237,2892111),(1238,3416411),(1239,2072600),(1240,968388282987126926),(1241,2914918847612801204241),(1242,183623744045070),(1243,1044962120432017583),(1244,1040432130981970062),(1245,138548934582331),(1246,563001633689305117),(1247,109412078534798),(1248,28411823012470417455759374),(1249,14630469665),(1250,118211795869846),(1251,8633787858466026315806),(1252,8929278060856559296542),(1253,1135011021960126620),(1254,133048558100567),(1255,391857152744415257),(1256,977394931881607310),(1257,3481969),(1258,138554371612844),(1259,14295900304),(1260,127007553347726),(1261,423371354281492522),(1262,563001634427650090),(1263,8634058125027915120782),(1264,32039412254177977467813903),(1265,1053962723422486682),(1266,7933032288087505485960),(1267,8486484158686758821927),(1268,8670987621623065526320),(1269,113812742193233),(1270,102816753819802),(1271,125908511481958),(1272,2213875032012842336282),(1273,14362001441),(1274,247613398103517356855681761290),(1275,247607957051759260403119570954),(1276,247615514018881117783834509330),(1277,6862832853051513225232),(1278,136903023099982),(1279,2213825487468602064910),(1280,19949416053143706691321866),(1281,828762947891413043),(1282,1053944579131490446),(1283,837748699420827695),(1284,16643465271),(1285,11031603344631304355874),(1286,1116994973847085099),(1287,837768498281513018),(1288,986391134678106271),(1289,11812593834),(1290,102816149790893),(1291,990912328639144095),(1292,810742502202261534),(1293,1094503917571063974),(1294,1094503917638443174),(1295,93697617778381612376317990),(1296,13208332681418425950255),(1297,113810192195734),(1298,1058466322848465038),(1299,102816753819818),(1300,8375664084311025746090),(1301,30226318708691662164000839),(1302,1089990971020722319),(1303,8412701700842472407194),(1304,96218408665131),(1305,2029353538183405707286),(1306,1058448728581857422),(1307,127008760971335),(1308,16979836958),(1309,13651108582383788974135),(1310,9335079442422691348680),(1311,2029367053930090143766),(1312,2213861520664204410902),(1313,9335079442422691332250),(1314,1058470170803519662),(1315,423364756406353958),(1316,103915594293390),(1317,96218677321870),(1318,76473487157030168680571050),(1319,8634058125027579388063),(1320,3246987288378746650656),(1321,121510666354899),(1322,68725584363552),(1323,837765749569536142),(1324,2028463814962558657141726528421898),(1325,1058466323049865370),(1326,1711436585058926652),(1327,102816282927131),(1328,113813011087519),(1329,113810661957786),(1330,1094495120404332698),(1331,1657393389530382384),(1332,3449191),(1333,1139539913509134509),(1334,118211594215574),(1335,14430126247),(1336,8412710711340798935190),(1337,936862535503962271),(1338,118761685573782),(1339,118211594494102),(1340,120410617782426),(1341,99517681959056),(1342,118211594543254),(1343,16644513965),(1344,932356186829086879),(1345,2028404386284037923462673126932490),(1346,1094477526070509718),(1347,11437499272096421175334),(1348,1094477526070542490),(1349,247615514129579597174357114890),(1350,13355924648406880313355),(1351,1035858154019414040),(1352,1035859254067978279),(1353,1139539913509036205),(1354,842269349196808334),(1355,1094495120471548054),(1356,23879015370781403396653070),(1357,1094498968963555482),(1358,1058466322915647686),(1359,138548934844507),(1360,6715263390866586460175),(1361,6715398548333900587023),(1362,10551929440923711389721),(1363,1094498968359362743),(1364,133056142303399),(1365,2842911),(1366,51683221241888),(1367,109413152407694),(1368,118208171557006),(1369,68725584314442),(1370,35365286459720864111280180),(1371,127007620407462),(1372,1441220603993653277),(1373,127558852665510),(1374,986391685037965471),(1375,7505387856700126030729720984199195),(1376,1630371791766306890),(1377,123615875086320927760375818),(1378,124807925784691),(1379,31243321878943707634555287773012210295862385197087),(1380,104576031414278396255133725),(1381,86441664356061815668711446),(1382,68916704768358342830153928),(1383,1040449725517127830),(1384,15089999657227509891106),(1385,127007486197935),(1386,16617114724944771795730637837180223498),(1387,8929070911221921120426),(1388,1139539913509298381),(1389,4612154436773059362848),(1390,1099011914909311159),(1391,1441216206215749664),(1392,8929215044004330766411),(1393,100615985512590),(1394,76170997623370208166723665),(1395,202317388111945),(1396,8929061902373466046630),(1397,118761685901462),(1398,986376289995956366),(1399,986375740105826446),(1400,1441220604195110944),(1401,136355079848121),(1402,202317388120143),(1403,51682952732704),(1404,75264598406562216347639958),(1405,3468397745861227175958),(1406,3407966),(1407,563001636373659677),(1408,1526756559844163594),(1409,63145348115199028344674593087513133082),(1410,563013731404709948),(1411,563013732344250460),(1412,1044962122311000233),(1413,1058472916629209118),(1414,15571149026),(1415,3473502),(1416,127558852665527),(1417,87421510402081),(1418,16980033590),(1419,423370803921633306),(1420,423355959239458838),(1421,423369154989801494),(1422,14497276114),(1423,145657470096019569166547312004427082432546),(1424,37782916783059432370339869),(1425,51683221241881),(1426,1058460275534569670),(1427,118211594543306),(1428,13960339658),(1429,6174736463),(1430,51683221176352),(1431,86441553801713007995387935),(1432,175934275977248),(1433,12175256455500821782571),(1434,1950088878576943126),(1435,14430126169),(1436,824256049930616982),(1437,13356171447),(1438,109413689344166),(1439,14020088496555651727409),(1440,202317387915312),(1441,101167352135847),(1442,12349530290),(1443,936862535235526815),(1444,127008023134391),(1445,238048294404128),(1446,1044962122311065769),(1447,1121523315976364201),(1448,1121529913046130869),(1449,114852565067372739238002739),(1450,1135036313882042570),(1451,711616573571579927),(1452,1135036313881903306),(1453,118761685827607),(1454,9187568539678377894089),(1455,193520221151264),(1456,1058466873409659034),(1457,2028384577127457100133599765872650),(1458,2150183023526277184971203076702218),(1459,1040432681274695830),(1460,100616052662414),(1461,309517956149306867213540851746),(1462,1657393389530579024),(1463,252563344724350999822212415498),(1464,120960976511003),(1465,522480785271013458),(1466,9298217483321558556876),(1467,118761684885527),(1468,563001634427633696),(1469,468418345470132256),(1470,118211594076303),(1471,8670987648019868508330),(1472,16644776141),(1473,175925887434777),(1474,8929206035155875692742),(1475,127008090284215),(1476,1094504467595583690),(1477,12322848430735546228806),(1478,8296332500252484433236495423520786),(1479,8670987648019868377263),(1480,1058466323519676623),(1481,130307833053387),(1482,8670996651920655474888),(1483,1121529911972421813),(1484,1378133375638200343),(1485,87971601793169),(1486,916177787583101432530488442964),(1487,6775141880085588885621298107613254),(1488,100949253964441708053258310),(1489,12618090908207934595091),(1490,1630361895557636173),(1491,133605361385687),(1492,112443752373284640605765714),(1493,1445707163607171104),(1494,109411734719749163661615131),(1495,127008761258150),(1496,986391685037965469),(1497,73450951463264434129682638),(1498,118211594469399),(1499,127008090284182),(1500,133053592027315),(1501,1089973926376063130),(1502,28413151322158912619364374),(1503,1139544311555645621),(1504,226503153811488),(1505,1121521666105204940),(1506,1121530463204868153),(1507,1094477526137757862),(1508,1121523865060548665),(1509,1089990971020861590),(1510,2150183021712667094620374800023562),(1511,127008090284191),(1512,118761685827743),(1513,8670987640872774353070),(1514,833262699832221838),(1515,12214255649),(1516,118209245339802),(1517,563001636373790749),(1518,4612095894375950057504),(1519,1089973376687325334),(1520,1121529913046163637),(1521,87421711761553),(1522,113261912137782),(1523,130307833036971),(1524,1089998115900416159),(1525,8412701696994047139994),(1526,129758144053347),(1527,1062978719843696715),(1528,136901412487222),(1529,6937391252185562137352696987500616),(1530,133606435258599),(1531,130306826453197),(1532,1094498968963571890),(1533,1094478076094898330),(1534,1089973376687399062),(1535,76473708738656327737770163),(1536,972895727750733974),(1537,100617260753046),(1538,995415378108162204),(1539,1842027226665984034),(1540,10551929453568162258958),(1541,282280554205729115229634494482),(1542,114363101986891),(1543,113810125045910),(1544,1040428282691272873),(1545,837769590141607959),(1546,1026942225639629000),(1547,1121529913046376658),(1548,1121529913046393045),(1549,1666430276136091730),(1550,1661879945452453920),(1551,9297978718315480530976),(1552,11812593815),(1553,1040455773233799366),(1554,9187446931491174793366),(1555,1094503917571096746),(1556,2028404386888390116774549011972106),(1557,968376735967207581),(1558,96218677100583),(1559,1026938926433222798),(1560,100617059385486),(1561,986391685037899935),(1562,138553096110173),(1563,8486321992267675230262),(1564,1121523865061097589),(1565,247615514129579598823826194466),(1566,1139513522210095274),(1567,91819959640206),(1568,1053929182612791326),(1569,127005405601934),(1570,127008761053359),(1571,96768768680081),(1572,56523923687580201645121566),(1573,792729753094504593),(1574,128104850071694),(1575,12064621012759039246370),(1576,481935193277063182),(1577,86865244250142),(1578,100066161795102),(1579,6174736409),(1580,10603470878),(1581,104576031423286146071388186),(1582,990912328639144093),(1583,981871588574732318),(1584,86871887847454),(1585,1094503917571219657),(1586,1121523315976249510),(1587,1053962173465305230),(1588,1135022565288525917),(1589,7600878243190485016591),(1590,118209782366383),(1591,3506207),(1592,120410617364573),(1593,13208386729564038815782),(1594,8670996655768945770638),(1595,18112901908010467452966108524538298402),(1596,96768767614991),(1597,9298194954321929101383),(1598,12349530255),(1599,4612167954170353516576),(1600,1117019716348870822),(1601,936862535235526801),(1602,8707921672960638042284),(1603,114363102257303),(1604,1135036313881641130),(1605,136351522848936),(1606,13355924648408021327914),(1607,129205167063215),(1608,13651113095330339184727),(1609,8412557571359201657000),(1610,2028426669809318655084077496205346),(1611,7859263338288086687922),(1612,1099011914909573335),(1613,990912328102273181),(1614,68915671624569631903293594),(1615,96218677297297),(1616,8412557571909225906343),(1617,247613398103517356856889974818),(1618,113811198918822),(1619,136899801874462),(1620,127558852731046),(1621,1053969871388991654),(1622,1878064824006230066),(1623,1135036313881764015),(1624,120410617364555),(1625,1040432681274720431),(1626,120406858768467),(1627,69823878640316744065187990),(1628,601692660903777071975251804186),(1629,7600770183740147687454),(1630,129207314809039),(1631,11437499272096421175318),(1632,1121521114201645228),(1633,1711436585058926621),(1634,98967590600728),(1635,927840490828922958),(1636,8486430115490425069607),(1637,1035883993079472151),(1638,118761685925911),(1639,8485749997727039873047),(1640,1035926881885814886),(1641,38219077798235187768618725565786349600),(1642,896331460222980056011221336171),(1643,1117019163639275559),(1644,11437373169657520111647),(1645,411077715929231053555777641852316439298066),(1646,8966176069101918019757),(1647,10738720922),(1648,175925887361056),(1649,1441184869798633497),(1650,8412557571909225906326),(1651,11437247068317056942099),(1652,777516413555760094553181634604),(1653,14905496164052754554914),(1654,6774904233074746505169469876854798),(1655,101716705263788),(1656,96768768680078),(1657,7895918079570966880271),(1658,413),(1659,616567589703331354363032068143),(1660,963824751854837803),(1661,51680200966182),(1662,7896026175310490099754),(1663,122408351372410726455509058),(1664,8670933598776823857238),(1665,71032730794547316645347389),(1666,102815075917981),(1667,1630397080600928330),(1668,1679897640080646178),(1669,11806880046219618877488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539051,get4 s2539051 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539051 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a54686c0290c15 0x344600f81be9a1f 0x1454100857503fa 0x2bc2689c5950b26) (w 0x345e4388d1593e6 0xaa4153840316d5 0xfcc431878d1566 0x16442ca854715ca)) (q (w 0x21b427687e5107e 0x183443888e70e32 0x340268cc86f0052 0x2ac4288d019272) (w 0x33e42b381ef13d2 0x144c28a81fd0356 0x183465787fd10e2 0x34644f4c4ed10de))) (q (q (w 0x182c469866d0db6 0x2a9c67e4cf98052 0x2acc2af83fd0356 0x2b942c888630ad2) (w 0x19b436d8d1313d2 0x239c30588d30e32 0x198465787fd19ee 0x33e42cb84f50dee)) (q (w 0x13b40148d171056 0x18344388d0f1a16 0x2cb24f4c86b10de 0x239c39f8b3f967e) (w 0x27741208b6a99ef 0x157c45881ab06a6 0x1f9441f85690a8e 0xa4587895109da)))) (q (q (q (w 0x151e437860d10e2 0x163c57385130911 0x21b434e88510a8e 0x25444e98865107e) (w 0x218c5728029161e 0x13b4437860d10d6 0x301c12f8ce88a27 0x165c27a86f70cc2)) (q (w 0x218c57288ef0a26 0x33dc24f84a9094a 0x1f94432860b0c4e 0x20ac11582270052) (w 0x27cc687830b195e 0x27a411187fd1a06 0x21ac437860d10e2 0x138452e451389da))) (q (q (w 0x1cfc34682e515e2 0x26322a3c71914ce 0x1a7666a822f0462 0x29742f9830514a9) (w 0x257a4f4c56b093e 0x205419482a1083e 0x218c39e8081067e 0x6bc01983dd13d2)) (q (w 0x1a743fe81fd0402 0x1dac2a3882b17c2 0xfd428a853510a2 0xa7c1f083f107d6) (w 0x342c533859115ce 0x1c6439f866d0e1a 0x239c3058b0f0d1a 0x1f944338865107e))))) (q (q (q (q (w 0x21c42b5802909da 0x13bc436886f0c1a 0x99c55a45158a26 0x17d418584a9094a) (w 0x1a8a34ec56b14ba 0x2ad24afc4a9094a 0x2c1c55683f10852 0xbb4603895f165a)) (q (w 0x1c6439f8ae70d3a 0x1a762b588e70d1a 0x27a642883e119a9 0x2b961338d090b7d) (w 0x13bc28a89f30d39 0x1f94432883f0a26 0x21bc30688710052 0x14560d58c888a27))) (q (q (w 0x1a760fe8d110401 0x1e3266ac4a919fd 0xbb4178861f0552 0x1f944328d0b061a) (w 0x1bdc6878cf993e6 0x1ff267ec51309e2 0x33a267fccaf0446 0x27cc185825f0aaa)) (q (w 0xa41118227180e 0xb9433087e510ca 0x1bdc67e8d0f0aab 0x20aa684c51309e2) (w 0x17a42768d0919fe 0xea267eccfd10d6 0x33d42a343a98306 0x23ba684ccfd19ff)))) (q (q (q (w 0x257c1f9874106b6 0x17d41858267180e 0xa439f89f314ba 0x1f94432883f19ea) (w 0x33f46848d118ad6 0x342641582e51a1e 0x344e4f98d110619 0x2d9a68bccfd1a1e)) (q (w 0x6543834d199842 0x342c533859107e6 0x346e2b587e510ca 0x27a65af89e909d1) (w 0x126424f8c9b10c5 0x6ac2a8837113d2 0x8b43fe876b1426 0x1c3468d82170446))) (q (q (w 0x1c644f9856b161e 0x1eb467a80290dca 0x33f468782ed05e6 0x342468b82f10a26) (w 0x27a60b881fc8a27 0x32040d081a51a31 0x199267ec9450302 0x313464045138a26)) (q (w 0x23b43e54d098a52 0xa468188be9a2f 0x340e4f9860d10e2 0x25140c083630b8d) (w 0x12941f58a589a37 0x2b9c013849f0952 0x2b042a78a5d14ce 0x1a44384898913a6)))))) (q (q (q (q (q (w 0xb9457885470d1e 0x9c5b145478ad6 0x153c17682f10a6a 0x1c3418685911582) (w 0x239c587868d0e32 0x346c43485470ad6 0x21c44f98d0310d6 0x219441f860d0052)) (q (w 0x21bc0f985130fca 0x183467f88708a8f 0xa8c1508c9494b3 0x342c1868ac10a9e) (w 0x239c587868d0e1a 0x15ac28987e510ca 0x27cc681886b14b2 0x7cc306802910e2))) (q (q (w 0x151e2a3886f102a 0x2f1c11d85a310d9 0x58c14f85ed052a 0x1a340fe8d0b061a) (w 0x2bf447389670e4e 0x2de44158513161e 0x157c0d589f30052 0x2ab252cc7fd0ad2)) (q (w 0x335435082ab08d2 0xbc432481530cfa 0xd641f8819505da 0x16442c98d0b061a) (w 0x2c3c47389d30d1a 0xa43f28865107e 0x9ec52c8cff93e6 0x17143c645478a8e)))) (q (q (q (w 0x2d8252cc029102a 0x151c52c4b618192 0x15ac67f454790d6 0x2ab252cc27b0a8e) (w 0x33543508b070852 0xbc41f883f302a6 0x344c53382a30542 0x1a3438c89f31a16)) (q (w 0x219441f8cf50052 0x151c681c56b0fca 0x151e3328a59102a 0x199630c865513d1) (w 0x1eb240ac4130651 0x127c256886316c2 0x14429149e98932 0xfac1fa88510ed6))) (q (q (w 0xd4c5cf4a5987c2 0x12a44f4895f10a2 0x20fc27584e9093e 0x342e359886b10ca) (w 0x156c16b80ab1a01 0x12c4ec4d0186e2 0x33d43468d149a27 0x10845b94d1590e2)) (q (w 0x1a8c4af85bb155a 0x254468583f107e6 0xa458789f319f2 0x21b42898865107e) (w 0x1b94346854709ee 0x3454415887119ea 0x17c42744cf990d6 0x1aa428c4d0b8b26))))) (q (q (q (q (w 0x23dc4d685871a02 0x20fc5878afd0be6 0xfc41f0851310ca 0xfac42889e907e6) (w 0xfac42889e909ce 0x27cc18682dd1a16 0x21a427d85970052 0x21c468a882b19f2)) (q (w 0x1c64372868d0a8e 0x4244358cf50e7e 0x15ac6818cfe8213 0x424437860d10e2) (w 0x241440a886c8213 0x17ac4288b9d0c66 0xd6c1a9858f173e 0x1b1452c834f11de))) (q (q (w 0x155443186a30d66 0x126424f84a9094a 0x274c4a886950e4e 0x2c3c3058afd19ee) (w 0x219c432883f05ca 0xa4116876b0a26 0x1ff44f9860d10e2 0x151e43581090446)) (q (w 0x85c2a38c8f1055 0x21ac08482230ffa 0x155602681108a8f 0x15da2a3c54710dd) (w 0xb9464a4577874e 0x3444560854f05da 0x33d4587868d0e1a 0x183401488710ad6)))) (q (q (q (w 0x88c28987e510ca 0x4262a381090456 0x21ba289c4a11659 0x1c342a741098212) (w 0x161e24f84e88a8f 0xce630e86ab0671 0x1f72354c0571409 0x84a3eec181053e)) (q (w 0x1ff602b87e582fe 0x2b8a3f2cc7d0fc9 0x2dc308481580a6 0x27a60bb8c6490db) (w 0x27ce2b58547161d 0x1c5e267812b0e2d 0x268252cc3530a31 0xf845394b9d8156))) (q (q (w 0x16dc3ab841698cb 0x26244d68b02992b 0x33de01982129607 0x161a106c1630419) (w 0x127c5de458787ea 0x328a67cc4cf0176 0x12844024cff87e2 0x170621285c09a03)) (q (w 0x1bf232ac6550c31 0x1d2a681c68d0d02 0x88c5bc48df91be 0x21b6059886c9a17) (w 0x2443084d118c32 0x346e27a851a9a2b 0x169a4edc1b513b5 0x13c42e0c5a30b82))))))) (q (q (q (q (q (q (w 0x186430f86510e6a 0x347601d861a8ca3 0x14da68fc1ad03f9 0x7742c9859106b2) (w 0x2ec5814d2183ae 0x25e605d8979093e 0x348e32786d308d9 0x34960ef81eb0ac5)) (q (w 0x302a693c1b50585 0x302e16382c300fa 0xe1419783e70795 0x33a21e5c6b30d46) (w 0x13bc2d34d298482 0x2d360d28b4c9a57 0x154a696c37107b1 0x34be2778afd0e16))) (q (q (w 0x9b613682730529 0x932698c32f0a31 0x784180424d8e76 0x30a180c2d505b6) (w 0x84a061c6170c72 0xc54227473b80ae 0x84c02e4d338622 0x85c019816303f2)) (q (w 0x53403e824c9a6b 0x34de02b8c42849b 0x8a61518229061d 0x158a2fbc49f0bed) (w 0xbcc3d5457d8afa 0x34ee1998a209a73 0x2b4269ec2a10c31 0xf40614d3f8546)))) (q (q (q (w 0x327e0e38c9e9a83 0x23422bec1c50af9 0x14ec29648d187ea 0x2c1624f8b049a87) (w 0x35160e0822f0421 0x208a635cc6b0f85 0x1f9c0614d479412 0x10fc4768b569a93)) (q (w 0x352e152879c96af 0x84a6a6c0410201 0x22fa6a7c23102e6 0x110c2404d518446) (w 0x2e542ae4d538db6 0x26060b58980972b 0x2c626aac17d175d 0x354e55688d31aa6))) (q (q (w 0x2c64367847b0895 0x2e4a6abc8d3155a 0x88c5a045598ab2 0x2e4e3908b5e9683) (w 0xde449c4d599682 0x1dec24f876c9ab7 0x317e62f87da9abb 0x357e5af894d0c79)) (q (w 0x129e25584a70d45 0x120c23f807f0c21 0x354a255c03f078a 0x254c3fd4d538176) (w 0x8ec36b495382d6 0x5ee0bd8ae89ac3 0x18a431281f71255 0x2ec17288d316f2))))) (q (q (q (q (w 0x58c14f829a95d3 0x205a6b1c201061e 0xcda6b2c863012e 0xe642414d6786a6) (w 0x127457e8b2d135a 0x35ae0e2855e9ad3 0x203a6b6cad112bd 0x283444f4d6f8176)) (q (w 0x35c61ac8ab4941b 0x3026b9c2450dad 0x30603f86170c72 0x18e611d80871635) (w 0x147a6bac18509f1 0x15ac42d4d778666 0x35ee4a68b5e9af3 0x169a6bec2a10c3d))) (q (q (w 0x10aa6bfc245080a 0x127c43c442b826e 0x2fc30d4d819142 0x15e45ca40bd817a) (w 0xcc1ec45798652 0x125624c8494972b 0xb22200c40113e9 0x128456442c9836a)) (q (w 0x2e41bf84849593 0x360e0ef816086ff 0x227a6c2c16b18e5 0x1f6a6c3c839036a) (w 0x1f126c4c83b1256 0x32126c5c8290082 0x15a44814d8d8a1a 0x4ac62c49038356)))) (q (q (q (w 0x119c0468d5698b3 0x363e046879a9aaf 0x3184092811f0ef9 0x318643a8160823f) (w 0x21826c8c77102c1 0x21c26c9c7ab095a 0x217a438c79d08ce 0x1e526cac4e907d6)) (q (w 0x35e44304d9788ce 0x1e2c09887aa9b33 0x21846bc85f89b37 0x3bc21e80849b3b) (w 0xe3452240ef81d6 0x367e0058a84887b 0x21fa536ca6d0535 0x2ec43f4d899b12))) (q (q (w 0xd46ae4da19076 0x3696361845c9b47 0x25b26d3c04b185d 0x27bc6d2496d8082) (w 0x17641ee4da5868e 0x36a60088c808bb3 0x5ea6d2c5111b49 0x142c293417b82ae)) (q (w 0x36b61a3845c9b57 0x2c1a6d7c347121d 0x10240614db18ad6 0x24f649e81fe9b67) (w 0x4d26dac7b302c1 0x2d56191838b16aa 0x23426dbc3f50eb5 0x21aa6dcc3e107ba)))))) (q (q (q (q (q (w 0x119c4154dbb92de 0x119c3d6482b8f0e 0x2644894dbd8efa 0x11c04e81129b7f) (w 0x370e20a862c9b83 0xef2245c3ad0915 0x52467541f183e2 0x2d5e13d8b56877b)) (q (w 0x2e8226bc4d70ff5 0x132468047fb89a6 0xdfe26a837e9743 0x1c1a26ac4c90b0d) (w 0x52c5b145878a06 0x15de28285768e0f 0x2ef25b1c8411a91 0x134467644cf899e))) (q (q (w 0x5460a88d2089a3 0x2502541c14d1505 0x136c46f494189b6 0x12ae26984aa89b7) (w 0x16c246fc4c912f1 0x134c62d497989ee 0x13262648b0489a7 0xf2a344c1370d11)) (q (w 0xfb41e643cb899a 0x10c41918390899b 0x2f2a1c8c9e30832 0x58220cc09d0196) (w 0x58c14941e583ca 0x77e0ef81ca960b 0x1d6a5deccbb0fa5 0x46c3bf41218242)))) (q (q (q (w 0x46c08c81208237 0x48619988768233 0x26725e5cd33107d 0x604640499d82e6) (w 0xe001867098b7 0x2d6a338c6b30701 0xfd46ae4b5b8656 0x32ee0d582c69903)) (q (w 0x36a2675c4111639 0x202c3958da50336 0x202e05682c48337 0x195c0b84ced85d2) (w 0x1d720b8c14d0c92 0x46408d879f025a 0x46e250887c8233 0x1312096c1631409))) (q (q (w 0x7040b046498252 0x340609e87868caf 0x348652a8d0b1059 0xcee19d89650651) (w 0x27fe0d582dd13fd 0x1652699c2551929 0x4ac3e44c1d983a 0x369625c84909a93)) (q (w 0xfcc210825f1945 0xc2c5568d690dae 0x10ac05885131742 0x239c34682e30942) (w 0x2cfa058c8d30db6 0x1cfc5bc82e5093e 0x12e43dd442b91ce 0x5340a785a6967f))))) (q (q (q (q (w 0x34ae2028d2a9947 0x1d626d4c499091d 0x32326e2c13f027a 0x1d4c25f4dc789de) (w 0x372e09587d09b93 0x1002582c29f1609 0xd2c27d44018812 0x29161c68a25148a)) (q (w 0x1aa26e6c2551259 0x67432b4dcf82fe 0x96a6e8c213042a 0x55c0aa8299196e) (w 0x179628585430bca 0x32de4e2841b14f9 0x3636284815d1b19 0x4d619183af0269))) (q (q (w 0x1b0a1d7c2230401 0x88c2c846c39b56 0x5ee5a6817a9b57 0x83a5a6c6d5175d) (w 0x2d5c68b4baf842e 0x345e0658cde96af 0x337a489c09b1225 0x7a40184dd3818e)) (q (w 0x2b0203ac06f00ea 0xed42ae41e989de 0x2184269887e876b 0x297443c4dd59142) (w 0x26b46ea84811baf 0x235a6eac0291312 0x22c3ce48d7801e 0xa405d84809bb3)))) (q (q (q (w 0x377646b89349bb7 0x1f326efc13f0ed9 0x25542694de18256 0x236e01488da9bc7) (w 0x1e5a6f2c13d0f15 0x4f43ce4de7827a 0x252c6f284e69bd3 0x1d1e1728d9d0e8e)) (q (w 0x32e60148d611971 0x22ca5bcc02916f1 0x45c66f4d619a8e 0x2ec1728cb899bf) (w 0x379655584d29973 0x80a6f5c21716f1 0x19a6014816b0cd2 0x2ecc27b83b91b91))) (q (q (w 0xfb433b874a9767 0x8b43ba46778052 0x30060708c009b93 0x10aa6f6c6e716bd) (w 0xb942fc856b1bce 0x12640148afd1312 0x1f226f8cbb31bdf 0x337c2154cb99972)) (q (w 0xff424080ab0052 0xa457e89ad163a 0xd6c698442b8932 0x6ac1618261156a) (w 0x10a42ae856309da 0xee41728b2b0992 0x1f4c3e3837106e6 0x10c46ed847f097e)))))))) (q (q (q (q (q (q (q (w 0x2c74014849907fa 0x29a46f7842b1972 0x2bf44b18627135a 0x165c24c8df10c16) (w 0xcac331442b8052 0x274c3fd854d02da 0x1cfc3a289a90e12 0xde452e856b07d6)) (q (w 0x2746008ddc8993 0x29744ae84d28cc7 0x237e4ac88de8e8b 0x270c4aec0291659) (w 0x10ac42983eb0932 0x12646f48b2c8857 0x10ac43083eb0052 0x1d1e01487468857))) (q (q (w 0x300623084991655 0x126421584610e8e 0x6ac2d785648e8f 0x302c04e8a6d052e) (w 0xa9415481db1026 0x26245c185f9053e 0x1bc437386950c4e 0xb9409e84e7132e)) (q (w 0xa42cb88550f16 0x1d1c24c84611802 0x10dc25f83b9075a 0x316455644378856) (w 0x10ac2308499086e 0xfac42944378052 0x1d1e1bc8ac08acb 0x118424c8b230f39)))) (q (q (q (w 0x10ae014842b086e 0x1e2a21bc6ef113d 0x4dc3d74b239646 0x214c5d087aa9803) (w 0x32e60148d949743 0x16ca602c31d1809 0x57c284850f04ae 0x3652698c6630976)) (q (w 0xa424c88d31296 0x37761f587c89b2b 0x234c36d88050f75 0x2c741fe8c010052) (w 0x372a402cd950932 0xc22698c4bb1a62 0xd0c6984de98446 0xae42158d95100a))) (q (q (w 0x2cb21a1cd9518b2 0xd0a402c0291bba 0x1e2a1a1c42b0c1a 0x2cac591442b98ae) (w 0xd0c24c802908c2 0x2c8e6a3830e8687 0x20e2698cd3910c1 0x29d45424d398686)) (q (w 0x1dcc0b587629bdf 0x195e12986569be3 0x3026f9cc21176d 0xf3423f84d3003a) (w 0x13a437289a912aa 0x1d74014837907da 0x3063ea87c70f7e 0x195e16b865705a9))))) (q (q (q (q (w 0x1dd23a4c1830e91 0xa433b80ff1bca 0x11661fe84588cef 0x37960c2809f1509) (w 0x1c645af830714cd 0xfac38787091296 0x8c6f187188e1f 0x198460381bb14ce)) (q (w 0x2b042a884f30dee 0xfac17882ed0e1e 0x20ec1bc84c90ad6 0x1f844148835105e) (w 0x2472264c1f30a22 0x7042f0853b04f2 0xb4c1a6893301c6 0x38e2d485af05aa))) (q (q (w 0x5840c1853b1955 0x142407182f505f2 0x12642cb84c9163a 0x9e61a6893281c7) (w 0x153a071c0e30bbe 0x1326430885b1af2 0x350a2d4c6770181 0x60c297467782ee)) (q (w 0xd0c0718cab869a 0x184a071c4c30c1e 0x1d1c11183eb0e1e 0x20a441a883b00ba) (w 0x2eac3a6470f8052 0xa4409878b027a 0x1c0c37985a89757 0x126405580e100de)))) (q (q (q (w 0x1d1c3ea45a981aa 0x1c246a68d438fb6 0x139c37886e50c8e 0x2eac2d480ef022e) (w 0x21c04d800500ba 0xd346f2862d08be 0x11845e180f90776 0x1c3c2848b97163a)) (q (w 0x130c30780e309da 0x16a601484990686 0x11ac34789890be5 0x1e2c5d58d490e9a) (w 0x20f44308d791026 0x3fc0604de390aa 0x1b7438186f30c8e 0x2ac070848100de))) (q (q (w 0xb5401480d50932 0x2edc46b80051bc6 0xa402e8499179e 0x1b9462c84e68183) (w 0x2ac062848112aa 0x30423082d50052 0xe5c1d983bb1bca 0xff421885af097e)) (q (w 0x13b438785970b52 0x12641a184c301c6 0xd340be852c8183 0xbd417c891d0a76) (w 0x1264276870f0182 0x38c261860f0686 0x15ac6808d588183 0x20a441a883b00ba)))))) (q (q (q (q (q (w 0xd34611417d8052 0x1745958baa8b53 0xa423084991bca 0x38c060817d0b52) (w 0x2d7a060c3430932 0x37845c940e39296 0x195c29880c515ea 0xd340c186770a5a)) (q (w 0x13b4400417d90ea 0x5dc4f48709041e 0x184c630873f042e 0xb7417a82f91bae) (w 0xfac43c856b02fa 0x1ffc4e18d5882fb 0x21e42b5887d02fa 0x304429887f105a))) (q (q (w 0x30626183430932 0xff424c843710bd 0x30427c87530d96 0x10de0628ab082fb) (w 0x10aa0bec17d10f9 0x262438c8ae70be6 0x35e442c8afd11ce 0xa442a883d10c2)) (q (w 0x234c6f380e28857 0x38e1fe80290dde 0x38c2d845a9963a 0x10ac27c85a90baa) (w 0xe5c0be85970932 0x30427c8753097e 0x5f604f8dee81c7 0x1d044c485330be5)))) (q (q (q (w 0x21cc4208afd1656 0xe5c01483eb0ad6 0x1d4c2cb8499097e 0x21dc43c887f10a6) (w 0x30606084f901c6 0x267a071c2171425 0x24ea215c3b9075a 0x175625f85a98862)) (q (w 0x8ce218843b0465 0x26b40ff8a5f0901 0xa43058afd0cda 0x10ee3a6879c8863) (w 0x239c3728d0116bd 0xa41a184991052 0xa46648cfa8c27 0xb5c07487008dbb))) (q (q (w 0x88c0ff40e9818a 0x3a40d584370066 0xa4305866d00ba 0x182e020899481d3) (w 0x1c0609e82a51abd 0x2cb4379811700e5 0xfac014805d0862 0x235c21b86dd0446)) (q (w 0x17458e83fd0b5e 0x2d7a039c0290356 0x88c62c88050c16 0x1cc2308bab01d2) (w 0xa40d5805d0932 0x10ac2be855d0ac6 0xee41d984c30c26 0x16a425f83ad0776))))) (q (q (q (q (w 0x7fa039c0c11766 0x172074c2231b16 0x198c2d780e918da 0x3a601481ab163a) (w 0x172218c09f0ccd 0x11842f184311a42 0x2d7c378866d01d2 0x1264414883b1a02)) (q (w 0x183c03984c30686 0xeb41dc85630aba 0xa406085a9097e 0x330404f85c881d3) (w 0xeb42ae80e90afa 0x183c2d484bf0772 0x1e3a039c0730182 0x126421587ff0e02))) (q (q (w 0x214c06085d5105a 0x3a603988170686 0x19b40b1865d0d39 0x1bc42ba8bc70c96) (w 0x356414f82a9054e 0x270c1118d5f16be 0x21cc2a284990f1e 0x1ffc429887f0fce)) (q (w 0x3a411984bf0856 0x1cc0608343105a 0x306306883880e7 0xa401b822d1381) (w 0x181c31c810e81d3 0x2bf44d684d30156 0xa424c86ef07fa 0xfac09b8b2c8687)))) (q (q (q (w 0xff459b44318f4a 0x10de01486ef155a 0x1eda1a1ca090685 0x10dc44f44bf826e) (w 0xd0c25f443790fa 0x10dc600811f022e 0x1264309885f00e6 0xa424c885f0862)) (q (w 0x12645048d5e8687 0xc3a218c82310be 0x4dc3be40e381c6 0x366c00c8701086f) (w 0x17424c8431023e 0xd0c2d484c10856 0x1f621a1c0290c26 0x45c682842b8256))) (q (q (w 0xd0e1a186131b2a 0x12f4300838f133d 0x12f601486f48863 0xd0e039860d0685) (w 0x17f456e8de509f1 0x12fe1a180731a72 0x33720bec47502f9 0x30140be447585f6)) (q (w 0x5f61a18d390466 0x1bcc111893d0fb1 0x1c006806d0e06 0x6ac3968a8519de) (w 0x384073809f0102 0x2fec48f80ab018a 0x11d40be82fd0862 0x1cc1a184bf1a72))))))) (q (q (q (q (q (q (w 0x1ce039860d0052 0xa7414f823b13e1 0x3f2070c18116ce 0xa408040e78052) (w 0x406014844881fb 0x139a0bec02909d5 0xa407f42338052 0x40e014810281ff)) (q (w 0x120a1a1c029124d 0xa424044318052 0x11fe014847e8893 0x1392240c02909d1) (w 0xa422644838052 0x113e014844e889b 0x1212225c0290895 0xa41e644858052))) (q (q (w 0xf3e01483ce879b 0x23921e8c02907a1 0xa447844bf8052 0x130e01489c08983) (w 0x2ab2272c0291379 0xa44cb44e78052 0x131601484c489d3 0x2c6a275c0291595)) (q (w 0xa44b1457d8052 0x17260148afc8b53 0x2c3a2eac02911a5 0xa45cf46018052) (w 0x182e0148b8c8c0f 0x2c62309c029162d 0xa45c546398052 0x1b760148b208cc7)))) (q (q (q (w 0x172244c0290911 0xa45f9405d8052 0x1bd601488ee8ddf 0x2f6a380c02913b9) (w 0xa43a0470f8052 0x174601485d08e5b 0x17123a0c02916e5 0xa458345c58052)) (q (w 0x20060148cd28fff 0x27ca36bc0290dad 0xa44ed48058052 0x1c7e014871e91a7) (w 0x22fa472c0291a15 0xa458148bf8052 0x144e014851291cf 0x291a477c0291a5d))) (q (q (w 0xa46a948f18052 0x24ee0148980924f 0x1a224a9c02912a5 0xa469a46898052) (w 0x26060148d6892c7 0x2ba2314c0290c51 0xa46ab49958052 0x267e0148d50932f)) (q (w 0x24f24dec0291ae5 0xa46d8493d8052 0x133601484cc9383 0x2bfa4cdc0291335) (w 0xa45e549db8052 0x27c60148c1c93bb 0x2bda4a3c029128d 0xa457d49f38052))))) (q (q (q (q (w 0x297e0148d4c948f 0x2c2324c0290c91 0x2c10a40298052 0x2c61840b18522) (w 0x2ac60b584c0955b 0x1132565c21100b9 0x2d5c3e14ae98d9e 0x20044074af791da)) (q (w 0x2bee59d83dc9003 0x113a57ec21300b9 0x134443546418c82 0x33cc3b544d186f2) (w 0x2bfe01b80fc8ed7 0x16542c981dd0b0d 0x2c1e1c389609607 0xf3a516c00b1459))) (q (q (w 0x11ac3514b0f96b6 0xcac1e7446988d2 0x2c5e053846888d7 0x1724a6c94d02f9) (w 0xc2c14f82171a32 0x164a58cc30d19c2 0x1b9438c8481074e 0x27c5754b1b87e2)) (q (w 0xf8c24e84809643 0x1a4c4a582329657 0x2cde05680fe965b 0x1e625abc0c91939) (w 0x1b940be4b5b827a 0x297c1f58b739176 0x108c03f89f49717 0x7f60c581fc93eb)))) (q (q (q (w 0x1dc011818b1851 0x3f407f820103fe 0x2e3613186470cda 0x7fc03b80230c39) (w 0x22ec46e8a5f01fe 0x26ac2404a5f8082 0x3140a0810e9727 0x6d457888aa973f)) (q (w 0x2ece0ca85869157 0x2f2e2f8860d1149 0xc32332c1fd0cc9 0x2e3634a830f171a) (w 0x2f6e34a866d1ac5 0x54c15082df0611 0x5940d681b30c36 0x1a54336820103fe))) (q (q (w 0x3ce03280f297e7 0x1722602c6471a19 0x18342e64c1d9312 0x71c52545cd8c12) (w 0x25361f5894c9847 0x184a614c217117d 0x26ac1e74c31836a 0x33824d5c3eb02fa)) (q (w 0xd8454e4cd385e6 0x32c249436586ca 0x33be24f847e953b 0x1212679c17f1949) (w 0x277c1ef4cfb935a 0x342e168839093bf 0x1a12488c911079d 0x604297468585ba)))))) (q (q (q (q (q (w 0x20420c829a9a43 0x101425e44198136 0x34d620284849a5f 0x121269cc4ef113d) (w 0xeb41c74aab9556 0x1afc32380fe875b 0x35460198d2c9a9b 0xb1a6a9c00907b9)) (q (w 0xf326abc1dd03aa 0x2aac4954d4d9a9a 0x33d45e04d598176 0x358e01a80fe9783) (w 0xb1a6b4c4050891 0x10142274d7392b6 0x366e39485a89af3 0x1c626d8c4990901))) (q (q (w 0x378e2ca8dd799ea 0x1e2a6f2c1c701c5 0x8b42c94def811a 0x128e25188e69beb) (w 0x1752473c1231549 0x30742fa4aa58d9e 0x37e604b86389bef 0xf326fdc2231781)) (q (w 0x16942e444d189a2 0x52c0a785528b4b 0x40c1e4844e9bfb 0x2d2c6864103890a) (w 0x37fe60e8a5c9697 0x8ca11bc2370c01 0x22f40734e01893e 0x38165c68d0c9c07)))) (q (q (q (w 0x1802465c8cb01fd 0x15ac6fb4e078e1a 0x18f402080829bef 0xfd424040838446) (w 0x382e1f5817c9c13 0x992706c1831949 0x1af42ea4265845a 0x6e00d80c29c1f)) (q (w 0x8da5b0c4b316c1 0x72c1694e1186f2 0x385624f895c9c27 0x207c20283790909) (w 0x17e270bc8171026 0xe641c04c1d983a 0x7c0d889f69c33 0x175431280ff058e))) (q (q (w 0x1a8a4fbc5c912b2 0x1ae270dc46308ca 0xf9435146b99c1e 0x119c0be43e587d2) (w 0x5f44c387a287d3 0x12b44ae4e1d88ce 0x2ba657485d49c3f 0xb9460e4e218666)) (q (w 0x388e5458100983b 0xf6c1ee83611829 0x47608e86e286c3 0x154a712ce030615) (w 0x2cd46864e079c0e 0x389e1228612966b 0x22ca4adc95b19d9 0x21224baccbf12ea))))) (q (q (q (q (w 0x33b618983170a9a 0x113422784210819 0x17d421685be9c53 0x33d439f82e5183a) (w 0xb8468880fe9c57 0x22fc32382a10546 0x1862716cd0d1782 0x3ec68a82c505be)) (q (w 0x15f44368d3c9c5f 0x189c5418e2f0c72 0xa8c01e8d3d9a1a 0xc341878e2d05c2) (w 0x1172716ccf50d1a 0x22c523446b88d6 0x261e4c3817c9c5f 0x2c72718c4b91935))) (q (q (w 0xe3445b4e33891a 0xa9404584c29c6b 0x22d645a80e68987 0xf42079c06b01e5) (w 0xd42604e378082 0x85c1118afc9c73 0x143c28686089c77 0x25c3208c089c7b)) (q (w 0x38fe4da88608c83 0x1c7a720c2dd117d 0x34ac4284e4387d6 0x214c42e885b10b2) (w 0x1f4c09287949c8b 0xec6d9844a9c8f 0x16a425f863912fa 0x1f34431846713b6)))) (q (q (q (w 0x5b43ed4db38f1e 0x1d62724c7d50f92 0x27ac3e44e4b88ce 0x1dfc23389f30dea) (w 0x139c65a844a93d7 0x299a726c5a912fa 0x1e5c1f08e4f8446 0x119c1ef83dd071a)) (q (w 0x274c72688f910e2 0x18e44a086010156 0x18340848c5913d6 0x27c1478c7d010e) (w 0x25ba728c0990026 0x3164726887114ce 0x180464389d307c2 0x2ab410b82d11a16))) (q (q (w 0x24843f2860d0212 0x21c12a8e5100ba 0xa3c63e80990522 0x15ac4384aad813e) (w 0x2d7c37a85931b02 0x18044e98c5907d6 0x1ca472285d51296 0x13f410b852f0b52)) (q (w 0x342e49089df0fca 0x1e443c0861d1c35 0x39464cb80b51c02 0x36ce43d87e71b65) (w 0x36cc36383f11ca1 0xec2ea894b0c72 0x25f44ee8c59097e 0x21c43d14db38b52))))))))) (q (q (q (q (q (q (q (q (w 0x25f46d988a510fe 0x17462c89eb0b52 0x8ec30681091a16 0x31f414880870572) (w 0x2ab4009809f051e 0x35e2147c09904aa 0xec401842918666 0x1c40f181ca8063)) (q (w 0x14ae29588788763 0x1f4a4f5c56f0e0d 0x317c4ae4aad8082 0x272465685c89a17) (w 0xf624e4c7d70fa6 0x71c2af43b7876e 0x35e61f588f8995b 0x249a495cc051255))) (q (q (w 0xd645d94db3893e 0x6644f681609ca3 0x6043438a569ca7 0x395e1f086f49cab) (w 0xf7272cc05515c5 0x13aa1d5c3df0756 0x5447e495b92b6 0x376c2ce85f691fb)) (q (w 0x18e448a86d68b3b 0x376e147829a922b 0x396e00a80131509 0x14b455b85e10a85) (w 0x17fc5fd492d925a 0x2a9c2d9874f091a 0x20412a839309f2 0xbe4660860e9cbb)))) (q (q (q (w 0x247c16d80cf05fa 0x39745128c950ab6 0xf741d583df125a 0x4404f80990016) (w 0x24b672d808104aa 0x18f4349894b0901 0x33c61a8a23022e 0x289c48e847505f2)) (q (w 0xa7c2ad891f05b6 0x5fc02e81790102 0x95414e800d144a 0xda43a744759cb6) (w 0xf842a284750b66 0x23f41d583df1cba 0x24b414e800d030a 0x11d672d808104aa))) (q (q (w 0x367a184cd0f0611 0x3744709492d801a 0x175c2e585ff14fe 0x172e12a85b30e9e) (w 0x13e429685e110bd 0x217a2e5c8570b96 0x27b40f08cc7055e 0x239c0558a8917f6)) (q (w 0x17431e868d1176 0x1f2409185cb1242 0x27c04c878b10a2 0x20414f8e5b150a) (w 0xbe43d545cb925a 0x218447c868919ba 0x178c3068cc70daa 0xa7c72d885f055a))))) (q (q (q (q (w 0x11d42e581790102 0x16cc2eb885e8d13 0x172c0c2868909f2 0x11d612a808108ea) (w 0x194a2e5c8f70c01 0x78472985d7923a 0x9cc0cc82551512 0x95414b829d17f6)) (q (w 0x1d6c233870e83c3 0x284a139c7590ef6 0x56c52642cf859e 0xf7a2c1cbe70b06) (w 0x194e02b8349070e 0x17c03b80d70035 0x6e3a5803715fe 0x290a02fcddb0529))) (q (q (w 0x205206bc31f081e 0xabc02f46898196 0x14340f2470f82f2 0x175e2eb816083cb) (w 0x1e723a7c2fd1761 0x170c2d848e7825e 0x4d61dc81348b87 0x35a261c1230985)) (q (w 0x3645aa40d7864e 0x289e0a58bcc81b3 0x15fa058c2d10161 0x4944cb457f8b06) (w 0x160e18a89f4824b 0x22aa200c3150801 0x4dc01448ab83aa 0x3a609380e88053)))) (q (q (q (w 0x33c21b5c36b0bc9 0x140d445e580ae 0x27d6043844a932f 0xbde17d82f71239) (w 0x34dc0d080570bb1 0x9322ecc34b1266 0x1a9434182eb003a 0x191c33d830b1812)) (q (w 0x258c66c4a438d2a 0x29fe10b8cf6949b 0x1b525aac9190d31 0x1cac34383471b5e) (w 0x22dc3b083da9763 0xf3c09088628ec3 0x15ac36e412189a2 0x387c6de44d187d6))) (q (q (w 0x1b9236ec6f510e2 0x127c3c7486399ea 0x5f4240846710e2 0xa945a54bcd887e) (w 0x33061fe844897f7 0x205a35ac5850d69 0x2092663c78f0116 0x32e2678c79d0116)) (q (w 0x684608486390c6 0x351402e4b099612 0x1dec4a7876c9973 0x253c3ed4cf78eca) (w 0x2ce2687c7cd0f8a 0x301407f4b39832e 0x1740e082149b3f 0x21fa379c0330de6)))))) (q (q (q (q (q (w 0x22c31c46af8d5e 0x384e0208cb89bb7 0x38fa379c0330de6 0x93271fc8610d5e) (w 0xa846034e5384be 0x33de4688cf69cbb 0x343c72fc22d0eb9 0x2dce5b980fe9a1f)) (q (w 0x2f1a730c22d117d 0x26760b9899d033a 0x1e2a731c49f10c1 0xbcc41d4e658b8a) (w 0x214a4ddc9bb0f4e 0xccc0804e639cc6 0x39a60a08dbe9ccf 0x54c60382a9061d))) (q (q (w 0x39ae69186a10d46 0x16542c883eb1b31 0x124c09984969cdb 0x16a4534851e8267) (w 0x15740f285669cdf 0x39c600a892083cb 0x1f4a739c08f0f29 0x122273ac81d012e)) (q (w 0x1226457839b0626 0x257a73bc8ad117d 0x39e6119817d07ce 0x17e405481db0c31) (w 0x39ee186830b031e 0x382c56d835b12bd 0x88c1f58a5f16be 0x3384349894b0d1a)))) (q (q (q (w 0x7445134a5f85ca 0x39f616282c30046 0x286206dc35701b5 0x3126624822f0462) (w 0x1fc44268c77113d 0x164c28185350a66 0x189400d4c778b2a 0x18042ea88bf0c5e)) (q (w 0x18be0198e128037 0x208a6b7cd6f102d 0xfbc6fa4e13812e 0x3a0611185929cff) (w 0x247a515ca2b0a31 0x217a0f1c1ed03c6 0x119425341ed93e6 0x1e6a741c48111c2))) (q (q (w 0x2994039412f825e 0x3a1609f877894cb 0x3a1e3dd81410ef1 0xa8c06e8d1f0c31) (w 0x25467340dd8542 0x6540c5851a99cf 0xd7403085949a3f 0x2d32030cb0306b6)) (q (w 0xd7627b834118c6 0x2c0e3cd8a091705 0x20ca5a6c13d086d 0x207a631c83509de) (w 0x544ef4c37986e 0x3a2e02c82151d13 0xca2746c1b51249 0xf425c8cb9106ca))))) (q (q (q (q (w 0x197c0df4e8f8d7a 0x3a4e552844e9d23 0x1c6413182a300c1 0x33d473b8bc10dea) (w 0x240c2b34061827e 0x177c36149038aba 0x1be462c45278a4e 0x12cc48246c3822e)) (q (w 0xc7c63a8413019a 0x3a5e05d84849d2b 0x366c2d34e99880a 0x32408c8bc09d37) (w 0x85c14f8dd113da 0x4c1494e9d8426 0x11d409983df05a2 0x5fc65280570782))) (q (q (w 0x227c47788988527 0x13f44038ca50356 0x17c1e0847511f6 0xa4c1b888a302fe) (w 0x5fc3448e9d00be 0x3a761e0847500ae 0xdc45e0829f0525 0x221c3e888ef024e)) (q (w 0x1a243b8888b1106 0x84c10b8ca50356 0x13f4403805702fe 0x3a741e0847511f6) (w 0x7741eb83808527 0x1ed21cec505073a 0x1404277866505de 0x5240c5839d0a9e)))) (q (q (q (w 0x19b40ff88f10042 0x98c300870d1a1a 0x1dcc1cf806287af 0x347c0c98e190702) (w 0x102430e89a70d66 0x8ec2d185a70a0e 0x6ac2a581b705a6 0x180447b83d70296)) (q (w 0x2f0413185c90e4e 0x18e18988bf05ba 0x1ddc0c9c0351719 0x22243f7839f8fae) (w 0x464686831300c6 0xe7e425839e80c7 0x269c16984091835 0x13bc4778d1f0356))) (q (q (w 0x1724393860111ee 0xf5c0c987d287af 0xb745e082631a1a 0x18043868dfd117e) (w 0x1a246b187c68d13 0x1d9c1eb87728d13 0x424686839f0d12 0x22fc16e8bc104c6)) (q (w 0x25ec300870d1bfa 0x32c084811900c6 0x1c3423b80ab0192 0xf5c1cf40638c02) (w 0x1dac28283170cca 0x7fc2a88e07039e 0xb7416b81ab0396 0x9ec5e088bf04c6))))))) (q (q (q (q (q (q (w 0x37f4686866d00ba 0xdc438186010e1a 0x9ec03181331cb2 0x201c2ea86250c62) (w 0x11d4149805d09fa 0xec56140638782 0x1741118062873f 0x8840c940638526)) (q (w 0xf5e0658e588327 0x1dd43ea81270325 0x18c42488850fda 0xa4c02e83d71a1a) (w 0xbac0b3869c80c7 0x88c177865f0ee6 0x1d6c30d834b1cee 0x28943b787670ebe))) (q (q (w 0x24c01980350076 0x1894336810901fe 0xae42ea8d0d0c72 0x464055854500ba) (w 0x4661c681330192 0x2c63e85c715e5 0xd2c5888ab7144a 0xbae1c68b29030a)) (q (w 0xcc318ce3507f5 0x4643ae82211206 0xf8417584fb01b2 0x174031838d1652) (w 0xf5c1e084750526 0x4c1b7856680c7 0x289409984fb002a 0xf0423a838d05d6)))) (q (q (q (w 0x246c37a41198096 0x18341f081090d86 0x2b0424c8ae08527 0x224c277812b12ba) (w 0x222c44188870fa2 0xbae300870d064e 0x27321b7cc9b0db9 0x4246dd887103d2)) (q (w 0x252c0be86010e1a 0x365c43441e98baa 0xdbc1b881e90d13 0xf842ea894b02fa) (w 0xf0423a84fd100e 0x47c4ae41e98d86 0xbac0f484990966 0xf5c1f083f90526))) (q (q (w 0x11d408c84fd100e 0x12c6a941e98782 0xb5c0ef83b08527 0x2d2c10b82dd0426) (w 0x4c14d829f1782 0x12c1ee80150012 0x18c0f481190192 0x50c03a41198d86)) (q (w 0xa4c02583d70e7a 0x18e03181e90232 0x378a03ac5e100bd 0x46629883e10446) (w 0x31f42ad81a5056d 0x1d408c89d91652 0x201c27e88fb00ba 0xf0423a81851622))))) (q (q (q (q (w 0x6942f0853e8233 0x1c3c2a041a58232 0x324443241df8a7a 0x141c28088731112) (w 0x21fc27287ae83d3 0xd9c0ef42939a6a 0x69463e8b3b07ba 0x173c2f341a58232)) (q (w 0x2d144e889d7049e 0xf741e084750c1a 0x3a020efcc7d1676 0x77c30742b78ad2) (w 0xc8464941df834a 0x2d140ef8a6b07f6 0xf0423a811909f6 0x18c1d5839307ba))) (q (q (w 0x46663e8b3b07be 0x5640bc899719c9 0x69411a811902aa 0x18c1d5839311f6) (w 0x46663e8b3b07be 0x37444ef824f1679 0x55602b817f11f6 0x5e608b86f90e05)) (q (w 0x6963ec81270ef1 0x84c0e081590471 0x15c0bf8ca502aa 0x22b40bc8bc082ab) (w 0x18c08c829f02aa 0x5564568bc08233 0x12843ec8e690f75 0x464437887d024a)))) (q (q (q (w 0x1b0c3cd806309ce 0x1c6415b41798bb6 0xf841c98cf51ad6 0x328447e83ab07be) (w 0x20402f8b3b09f6 0x5e408c804b00c6 0x37ec02e41df80ba 0x77c14f86c3049f)) (q (w 0xade14f8dfa83bf 0x77c0c280751621 0x38044c841df82f2 0x21d4361860d08ce) (w 0x219c2ea894b0f26 0x57c0bc870f02ba 0x2f020efc06303be 0x85c36182eb853e))) (q (q (w 0x77c0bf821300be 0x46608c804b02f2 0x2dd44c88bdd18c1 0x247419284670c1a) (w 0x4240b08cc5141e 0x85c08c8a0514ae 0x1b0c02b817f0426 0x30d44dd84e882f3)) (q (w 0x200c0f8855c83bf 0x9cc4dd8e6083e3 0xedc01742738212 0x34c13980ef1006) (w 0x18340a28a2505fe 0x6746a7810b1676 0x4645028a5702f2 0x15c0bf8213042e)))))) (q (q (q (q (q (w 0x19407540ef8d86 0x84c11c8c8700d6 0xa6c136815700ae 0x5fc156829504de) (w 0x2cec51280d314ae 0x42c02b817f140a 0x19608c80ef055a 0x119c415895b0efd)) (q (w 0x1940ef88711b7a 0x1b0c10982170212 0x8ec14d80870216 0xab459d8a25052a) (w 0x5fc08c8a0501de 0x3432032c60d00ae 0x12c57d40eb8326 0x1bd41a183e10eca))) (q (q (w 0x17544a587871056 0x183443840ef8232 0xb141f082e50dea 0xa5c05583dd0476) (w 0x15404c8e591676 0x2e320a2cd0d0c4e 0x1dfc3518639073e 0x2c6c3c887810f12)) (q (w 0x3434231846508ce 0xf8457d417999ea 0x29c70d41938dea 0x1e443c087890efe) (w 0x33d423381791636 0x5e463e819282f3 0x19402e81090606 0x3bc127899f028a)))) (q (q (q (w 0x93a077c06500ba 0x3be03280ef053e 0x51645988bd1181 0x27420bcc00b0e35) (w 0x77e590834900aa 0x58c3068da30401 0x3434273829b0cda 0x22b40ef841511ea)) (q (w 0x2c84230809f14fa 0x1dc20efc1f301de 0x32dc1c3832907ea 0x27141f08b2903be) (w 0x3bc5908471013e 0x3bc59084610dea 0x77e0778b210bc6 0x9b607785e31641))) (q (q (w 0x3be077809f1b4d 0x142c2f384610325 0x77c136804b0a1e 0xf72077c1df01de) (w 0xd244e8801700d2 0x84c0328b21013e 0x172032c05702fe 0x196361806501de)) (q (w 0x29f2077c22313e1 0x85c50a4193813e 0x18f418789bb00ba 0x3408a41df8616) (w 0x30d469787ac84db 0x2ac06584190f5e 0x1ee4147805f04da 0x88c702426d84aa))))) (q (q (q (q (w 0x1ec40bf805d0082 0x17c3d587a90f42 0x1834136811f0f3e 0x9b602f8b4300ca) (w 0x2de44ae858b1839 0x47c6df8dc484e7 0x5fc02e4295822e 0x1a3414a8ce105ff)) (q (w 0xa6c11d82c50d02 0x9b43d389bb052e 0x33214ac0ab0c1a 0xa5613682950132) (w 0xa5614a8c7d15c5 0x297c02e8deb0fc9 0xa543cf80650f56 0x1ec413687a7169a))) (q (q (w 0x18343de87a90f42 0x18345bc87bc84db 0x1c0405b8a82852b 0x12410881ab0c52) (w 0x8ac113805d0eb6 0xa5410b8223045a 0x9b43d287a90f62 0xc8630687bd05ca)) (q (w 0x1a0416380ab143d 0xa94185868d0cea 0x8440b181ab0efa 0x1743ad804d0426) (w 0x1e9410b8223045a 0x18343de82e504da 0x2d3414a83210f3e 0xfcc1768cfe852b)))) (q (q (q (w 0x1bd42e28b4b094a 0x1df4152813d09ce 0x1ea43d087b108c2 0x9b43d2860d0f7a) (w 0x36dc34c87aa8643 0x1721a1c3e107d6 0x85c111836f9842 0x47c3be82a51782)) (q (w 0x9b43d28bd108ba 0x38ec2e2877c873f 0x9b43d2839f002a 0x6a190c32111ae) (w 0x11dc3cf87ab045a 0x15c6e2875b1b6e 0x248464f841d00a6 0x1e9c3d487a11436))) (q (q (w 0x344c3d5401b8306 0xe7e1f083eb1b6e 0x2acc298872d1285 0xec621983710bce) (w 0x344c025891907be 0xff430687bd0f66 0x1df21dbc7ab073e 0x8b41ebcbc1054a)) (q (w 0xedc1fccdc50eb6 0x1821dbc26d0f4a 0x1edc00d805d0072 0x1e843ad822d0e3e) (w 0xf5c3d240618a22 0x1eda1fdc22304da 0x6c0248e3b0e3e 0x2d341fd805d0306)))))))) (q (q (q (q (q (q (q (w 0x1ef41cf83b700c2 0x9b414a87a50c1a 0x273c3be401b8642 0x1e941f5833300c3) (w 0xe7e19087ad04da 0xede13683f90f49 0xf7c1f083b11231 0x1eac1db804b07ba)) (q (w 0x1ecc00d87b5073e 0x6e1fe860d0f7a 0xa8c0808ad11c35 0x2f0445f83f10d9e) (w 0x250a1cfc71f0baa 0x1eac1ed83711566 0x18343de83e107d6 0x1ec45a6839f00c2))) (q (q (w 0x18343de87a90f42 0x1eb41fe826d0f4a 0x5471d832b0642 0x6e00d8061801e) (w 0x36dc3d5804b121d 0x1df21cfc7b307d6 0x5f4372897f0996 0x11842178061073e)) (q (w 0xff419087ad0036 0x6e5a6826d0f4a 0x30243d580550f3d 0x14b43d687b509ae) (w 0x186019800d0c5a 0xc3c14481631c75 0x1df43d682a5011e 0x2d3413687a508de)))) (q (q (q (w 0xe7e4f987aa8643 0x26a40308321121e 0x1b9434a86470cf6 0x11842ef817d0de2) (w 0x2d3413687a50f66 0x1a943cf40618036 0x30d46348a170156 0x17544ae86250932)) (q (w 0xa543d387a50c1a 0x1eb400d8b4d04da 0x18600d8061163a 0x285c0558df90f3d) (w 0x183424c8c3518d2 0x9b414a87a70f4a 0xf5a00dc01b169a 0x18400a800f1c76))) (q (q (w 0x1865a6826d0f4a 0x22fc5e08d3f1c35 0x6c00a8e3b09ce 0x1eac3d6804b07ba) (w 0xfac6db83f10686 0x1ec45a6806107c2 0x18343de87a90f42 0x371200dc26d0f4a)) (q (w 0x10546344061920e 0x88c565426d986a 0x31943d54295842e 0x1a4c4a58b5f0902) (w 0x6c14f860d03be 0x14c6e84321969a 0x6c3d98db50332 0x260460384688763))))) (q (q (q (q (w 0x2d343d78bc118ae 0x27b405580cb0efa 0x1ec419083b104ba 0x6c14f87a90f42) (w 0xede6ed877c8643 0x27b415680ab0f4a 0x3a43ad43d78036 0x6742f28c470f56)) (q (w 0xa7c3d282b10116 0x77a074c77d0036 0x1946da87ab1af6 0x6c14f860d055e) (w 0x1e7c08f83d701d2 0x2d345e040e98642 0x174111801b053e 0x7fc02e40e981d2))) (q (q (w 0xf6c0d5803300a2 0xf846db858b0ac6 0x12043db85690f56 0x252c52e85f916be) (w 0x1a3c34988dd1312 0xa7c3de830b0d1a 0x183407489bb0036 0x26ec5a540e9969a)) (q (w 0x2d3400d829f153a 0x3a424c860d186a 0x22ec31780fe8563 0x5843d581df0d1a) (w 0x1ecc15682af00ca 0x2d34055801b053e 0x124c15880cd0f3e 0x3a424c860d186a)))) (q (q (q (w 0x124c05583b68643 0x3a424c860d186a 0x1e7c19087a5169a 0x8b45e040e98562) (w 0xa7c5a680e90eb6 0x37e43d240e98036 0x18e3d687ab00c6 0x35146e881991b69)) (q (w 0xcc020805d07ae 0x18c4d98d4d0eb6 0x1ecc067848d163a 0x1e7c1b8801b0bc6) (w 0x236c49c419981d2 0xd0c03142b18f5e 0x1e7c0cc83eb019e 0x36d40198bd480c7))) (q (q (w 0x77c07f821700ba 0x1a54323830f0c7a 0x343400d829f0c1a 0x6c3cf806313da) (w 0x13c132875a80c7 0xcc4da87ab1286 0xa1c3d2419986e2 0x66408a8087051e)) (q (w 0x1ebc06583010476 0x26a44aa89d31272 0x1ef434686910cea 0xdc400d829f0c1a) (w 0xec402e419981d2 0x18340cc863d03be 0x666031801b053e 0x6644f680cb0561)))))) (q (q (q (q (q (w 0x6c30687bd00c6 0x2a52031c0e906e2 0x2ac4f683b100a6 0x93c00d8b4d00c6) (w 0x6665a6801b053e 0x1eac4d486f31369 0x36d40ef80650d1a 0xdc414f82af051a)) (q (w 0x27b4306830101d2 0x6c5a680630156 0x12020efc1990f3e 0x42412c834304da) (w 0x1a4c33a894b0d06 0xc0411d829f0d1a 0x18c05589ed0c1a 0x6643cf801b169a))) (q (q (w 0x8da031c1df0f4a 0x284c3db81ab0ad6 0x18f410b805d191e 0x1ef45a68063061e) (w 0xdc400d829f0c1a 0xa7c5a5406381d2 0x18344dd801b01d3 0x29ea00dcb4d00c6)) (q (w 0x441b1406382ae 0x1a1c0c18d088333 0xdb40d3854283bf 0xc3c5268c08834f) (w 0x8de34a86470cf6 0x45200dc01b0f75 0x93e029817f07a6 0x253431e426d8132)))) (q (q (q (w 0xac639687da851b 0xca2180c011185d 0x22c3cd43218756 0xd8e2378cea8687) (w 0xdb628480551b5d 0xc821d8c22d0ef5 0x11fa190c34713de 0x93c5f443b792ae)) (q (w 0x360a1e9cd210026 0x42c14e8b3904d6 0x32343f643d7840a 0x38aa1fcc14b029e) (w 0x301c2cd83fb8e6a 0x15ac0e6854f0e02 0x343431386010e1a 0xfea219c2e51bee))) (q (q (w 0x3dc14343fb980e 0xa8411e88b30dae 0xb94686867b0d2a 0x301c1f986a281ef) (w 0x14f607b8c1d0742 0x10cc2cd8d710b21 0x274c0e6854f0e02 0x343431386010e1a)) (q (w 0xe841728df7085a 0x2c7a0e6c56b183a 0xa8c1d081cd06b2 0x274c49b871f0b22) (w 0x10b468686950c02 0x15ac60e82e51bee 0x217c0cd8108839b 0x152c2cc88af0202))))) (q (q (q (q (w 0x186a29fc6cf0d7a 0x226429f85a700fe 0x1a8c1aa835b0a66 0x1754446884d0fe2) (w 0x37dc21685c90e4e 0x6e42b58c1d05ca 0x13bc2c3453f9072 0x163429f8319174a)) (q (w 0x301c60e86010e1a 0x54c41c856b07f6 0x223411587f1044e 0x1f644c5885e8633) (w 0xc64396853d07ca 0x165c12286fd09fa 0x301c1fd805d0356 0x73410b82230866))) (q (q (w 0x189c446884d0fe2 0xb946fb842d1a1a 0x20e444f856b183a 0x21c0558b128633) (w 0x22cc14386d70fb2 0xc64150823d01ee 0xb94686867b0d2a 0x21b407340f79072)) (q (w 0xc661d28d10847b 0x1f5c1f2c12709b5 0x217410a877700a6 0x71c7068183193e) (w 0x71c16b80ab09f6 0x136e05586388867 0x217229ec0c917c5 0xfac410853f80ca)))) (q (q (q (w 0x2024111895d0b8a 0x15064518799027a 0x274c5e58b410a7d 0x171441088090c02) (w 0x4f44048223133e 0x14fe2a088a30f32 0x1bd424d83e70d45 0x252c595846909ce)) (q (w 0xaa45e045418baa 0x1ec242454b843a 0x175436d80b50c72 0x12645c983cc8b0f) (w 0x125e24b849106e2 0xdc43728db1091d 0x2ac07f8d4d1176 0xdc449c4497892e))) (q (q (w 0x2d2c31d80da8b33 0x12b42ea89db1c3e 0x178e1528bc08b37 0x22c31c82bb050d) (w 0x22fa2fccd0d0cf6 0x2c490462d8be2 0xfac70f462f8022 0x1bce30688a28d87)) (q (w 0x40a38dc479115d 0xf3a081c4070126 0x27cc1f5875b888a 0x1dae13589828ebf) (w 0x257424f86f31149 0x99c5a5476f96b6 0x1dc66038ad11bee 0x1bd43ccc35b12be))))))) (q (q (q (q (q (w 0x1cb40c8884b12ba 0x229467a871914ce 0x22245ad889d0de6 0xb9c41b47a18fde) (w 0x17d40eb8c8f02a6 0x22243f781910b12 0x18b42c941918a7e 0x229467a871916b6)) (q (w 0x17bc56f8ab485cf 0x1cfc34682e70322 0x1e8437a842719ea 0x25744258cd50952) (w 0x646452888916b6 0x97c6748c8f106d 0x25645ad81f31696 0x301c29f85450b92))) (q (q (w 0x16542f881db05cf 0x257c32f81910b1e 0x222442587ef19aa 0x2d6c4ae8cf50e32) (w 0x225a0c8c8a50f42 0x181c28c885d1a6e 0x14fc37b86b309ea 0x18b433082e68c5b)) (q (w 0x163c2ca85f103b6 0x12a40c8835306b6 0x29a444487ef114a 0x254467a87190b52) (w 0x2d6c4ae86f50c02 0x1bcc3b787a10a8a 0x379445988368323 0x164a0edcb5b0a7e)))) (q (q (q (w 0x22fc30688a50be2 0x25740c882171146 0x64667a871916b6 0x15ac44e8433195d) (w 0x22244258b1b0be6 0x22fc16e873f0a7e 0x1a344528af1106e 0x13741ab8b5b19ea)) (q (w 0x341c44e42e78322 0x3241b8897105ae 0x21ec24c85f11936 0x20dc1738a5509ce) (w 0x22941798af10f72 0x1c3467a868d0a7e 0x2d6c45f82dd0c02 0x1dda173c8a30c1a))) (q (q (w 0xfac1fa885d1906 0x20da219c3e10a7e 0x32bc41082a107f6 0x225c44e818103b6) (w 0x2aa40d5851d0aa2 0x84c108837102c6 0x1ddc195805107b6 0x162c2c6843310ba)) (q (w 0x1bcc45283eb07ea 0x22243f782e7042e 0x1a342d48a690a7e 0xf84300870d19ea) (w 0x15c1ef41918322 0x14b20edc38d0692 0x28a20cbc1a1032e 0xaec2be41a183ce))))) (q (q (w 0xb4a173c6391696 0x6041078cb30342 0x124c34282d68343 0x2b042a783710356) (w 0x162447844338ad6 0x147630088f718e6 0x93a29fce0f0ff5 0x49c5bc424f813a)) (q (w 0x2c3c57f458d845a 0x286c0c8462d806e 0x138c61d88ae8d0b 0xccc710844f08ca) (w 0x1bce2ea86cf0d7a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425616602537183590800834570),(12,12215115830),(13,1277980),(20,3689758678595844456477),(21,4612167947571941343249),(24,111611974221965),(34,193138595101796551330933891082),(46,1425454),(47,1121499123901980838),(48,932333094467485729),(49,12148154512),(50,16711803063),(57,1094496220117393614),(58,1121524412870746278),(64,133603213639863),(65,2914837791066583990303),(83,15089733922307694649371),(84,14020966716625668972576),(88,6899906540717217112215),(94,14942272563558670942235),(96,16980066362),(97,222849156487367541195838472202),(107,1139531116678127770),(108,8929282601847367581901),(109,25942769225122153660669548427196984680334556897306),(110,7870322672225898957079418149060642),(112,571983612963129055019895357466),(113,1441248099434954784),(115,1288047087694594070),(116,12415631392),(117,30225580672271335360290833),(119,468422745127247904),(121,66498631664601462463430801),(123,1117021362931605559),(124,125359158403281),(126,1288047087694561294),(127,1288047087694594062),(128,1540279456911474758),(129,7018560560291902968517781446934547),(130,113808983597131),(131,1360181105307025455),(132,1753174),(133,101167352111263),(140,117661637238967),(141,136354072338461),(142,1441184320109928477),(143,10604478497),(144,827014676889565655717609332750),(146,50033617788953),(150,1053944579131293735),(151,16643268637),(153,1089991520709853338),(154,1090001416650145997),(156,76473524235186243397812378),(157,133055538471123),(162,37782289436121743336136726),(168,1657522581810946093),(169,14905419600110310195234),(170,95667175751712),(179,2089335797133173826439968242941962),(182,1657393389530579023),(183,1324114368627277863),(184,252569993152190516990543462439),(188,13960339607),(189,8929264587446643253417),(190,193519952724000),(198,472934040799199271),(200,1982578),(201,118211594543287),(203,127006882013353),(204,15503999127),(205,1117019716349255887),(208,69823841746828046554751146),(210,136350046224417),(211,16644907145),(221,10994520702001000833034),(222,10994736874783114616842),(223,10994736881380184383498),(230,2535566149850446600698311926480930),(236,14942272563556993196059),(237,1058466323385409711),(239,136354945843375),(240,1094477526070411414),(241,1094477526070567053),(242,1058470170803470504),(244,1666464917665529957),(246,136353266991136),(247,9298217483319410770074),(248,9298217483318403924109),(254,11142090152090762821673),(262,792729753094307879),(276,1441182120080048145),(281,193520221224992),(282,11879694480),(283,15975272211790069760031),(286,963203791195364248659031220246),(292,11289668611578937106450),(293,282280554095039643588122443794),(294,34456821090472030252523530),(295,968376736504209567),(306,202318528995345),(310,102816619552927),(312,8966135553749580988598),(313,68725651234848),(315,1139531115805270173),(316,127558852731055),(326,396360201676382240),(327,1121499123834839191),(328,103367400792108542871592982),(329,57494222524706741202570251264210501658),(330,11409670193),(344,9297870640721590616094),(345,16644513974),(346,120410080493651),(347,12415524896),(356,94904624852840169098043423),(359,851283145722814619),(371,2176968032515577339926),(373,12415533088),(379,1139535512979595432),(383,12282290222),(384,1026938926433362062),(388,4026990640),(396,435578046347533668746836626380672779640857),(397,932332544577454225),(400,69823399137573463825432678),(410,1468220762757857351),(411,1468229558850879559),(412,252565762575990229080561827850),(413,626466576730762747728709083290),(414,1121523315976560841),(417,136343133085719),(418,1040418382992457758),(430,1094503917571203273),(431,8412701699742960402574),(432,8412710712440176369806),(433,136905506873557),(434,1058466323519627465),(436,1139545412208287850),(437,614091408094858490586902872214),(438,69823841881953629843873951),(439,11812397102),(447,12765628834200420605963),(448,12175256455500821782538),(449,262473514573395310948597170186),(450,12175328519691929477130),(456,8929278094399113904282),(462,2211005499581924213504224828604426),(463,927827291051130908),(466,1441184319908610073),(468,127008761307311),(469,113813212414094),(470,121510666289355),(471,166029410222094),(472,138548129792049),(474,1058470171273437386),(475,1589821252104241226),(478,1819518574713471015),(485,555396320233986056471557229193251877568522),(486,1504246261309063182),(487,1504246261309030414),(488,1504245711217672206),(489,8929264587446441861279),(491,68915524023598193443070102),(498,43432789884945),(500,1585314902959194137),(507,175934545469472),(508,1630431714076123171),(509,309519468192151197979343462434),(512,284756435391235138336973930506),(517,12470404365078758055954),(518,12470512453668838203410),(524,7932942225992777457819),(533,16644292641),(536,1558296054712582170),(537,940943845724080294949532033122),(539,10469253144),(540,133605831155925),(541,11807051182453622693920),(542,8670987648569691291822),(548,1558296054712647706),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(552,1585335794150318160),(556,972895727079022663),(564,15052993573043099418649),(565,100953275899617767240359950),(569,14564376781),(570,133603213631566),(575,1558296054712647754),(576,193520221159456),(577,193520221225040),(578,1558295504352788506),(580,55497419007054343473973257905663180870),(581,128657693171867),(586,986403780672307293),(587,66196436616743308373516302),(593,1032515441575152628214060523546),(595,15052993575241854238749),(597,64640729236572871077548868048787881999),(600,74962366992199753001402566),(601,1026942225773822109),(605,1139536064882999453),(606,50583642456090),(607,17594266599438),(608,14508844000472858901004302),(609,247724369865023502),(610,193519952330769),(612,109417084888092659004588074),(613,1540278906819895321),(614,1504245711217238030),(615,3394561215127013769238),(616,4612167947022185529373),(617,12765628834750780792858),(618,1585335794418319377),(619,12322888959833724805134),(620,8296213655892576140887563882840074),(621,85214298890262),(626,68722698223645),(627,6174736416),(628,414379548256632864),(629,10551803340134145040406),(632,194620672491619),(633,194621209362531),(634,194621209395299),(636,15705358563),(637,16242229475),(638,16242262243),(649,50033148035101),(650,1135036313881641003),(654,34760639186070445586989094),(657,1058466322915647630),(659,127008761389254),(661,916146359274931756155043266610),(667,1621353597059530792),(670,986391133402931345),(671,481935193277063238),(672,123314123359377918959812633),(673,136355079848104),(675,1914089222441812010),(677,25841274978329),(682,788217906391629969),(684,130305953980587),(690,119860592590929),(699,307042076882487431396084695084),(700,76473229087284912872612040),(702,30790016974870),(703,8929291613443661979830),(704,138554371817644),(705,247616118444883924500303011850),(706,138554371571884),(707,409868250168680467),(710,68723436412945),(716,1558357079889764378),(717,2535548808413805732673688350990362),(718,63145347823026137274167280543772074015),(722,63779392602162),(724,420),(735,1675403390463148084),(736,112443752373284640605503538),(737,1139547611231699154),(738,3691380761),(739,1121524412602171542),(740,416),(741,359),(742,76473487377727443290259635),(743,1135041812513849524),(744,517972787932479526),(746,428),(747,1094473677444317352),(748,136354945687727),(749,16644751449),(753,30239791251481),(754,113811266068649),(761,63140865383266934065693321275441217602),(763,1711436585662898236),(764,18438295717155610491609113),(768,424),(770,1139532214310420634),(771,827043686533867342118183862342),(773,1012735900393213761054998544402),(776,1751936541212688394),(777,32438948806682),(778,1769950939722170378),(779,1787965338231652362),(780,14315123789751604543522),(781,1823994135250616330),(782,1842008533760098314),(783,15089887040847405711394),(784,3449143),(785,129207784546474),(786,3514655),(787,3547451),(788,32989308600346),(789,3186959),(790,6775032974612055878588697816588305),(791,129205167054999),(792,71032472517629884062892174),(793,1058459725644292241),(794,102816485294234),(795,1139531114798727325),(796,17594266632214),(797,3514653),(798,175925618925600),(800,26297162157928485549760526),(802,74955503988154381854113816),(803,3547423),(804,193519952322577),(805,14647165183078376472610),(806,14794739135668052885538),(807,14499591248083033849922),(808,503638508409663170661393010583121042931746),(809,986406529787338927),(810,10884029392041627942946),(811,73450656103665879947215002),(813,3186987),(816,3350827),(817,1504253408134668358),(818,411078048925822023393198867443441444667426),(819,101167352111254),(820,463901001343385614),(821,486445937515118606),(822,3547439),(823,3186995),(824,15052948530999511834634),(826,3383607),(827,1121523314097250473),(828,9298217483321558515866),(829,3547447),(831,3350841),(832,3383611),(833,11437373169657520209951),(834,1058472919313989746),(835,15503999119),(836,126458199326809),(837,136355885244595),(842,3547457),(843,3187015),(844,118211460325521),(845,3219787),(846,747805852612901954708832616486),(847,3318087),(848,14942313105852063088706),(849,15052993570294320398402),(850,10551929453568162258970),(852,1053956124741853350),(854,3187019),(855,9298212975317508284491),(858,76170997623369657875005612),(859,1058466873409683661),(860,3948067152569081397327),(861,1121523315976626377),(862,3514703),(864,3187027),(865,68724778598429),(867,562999986569347103),(869,9298276039463033012434),(871,3514711),(874,118761685827751),(875,32989308665882),(877,3514715),(878,1135024764311175200),(879,2515266406971510306941989988876316),(881,1441184320109936669),(886,127007485706321),(887,846849518089030855946956030024),(889,255045874595977980374298140694),(890,5906235424),(892,113811735707807),(893,1053945129088696474),(894,11585073225236054728730),(895,1504258906229694538),(896,68723436568618),(897,10604380193),(899,247605539200129040543652315146),(900,3383659),(901,3416427),(902,3481963),(903,136901748514985),(907,4026990623),(909,100948737442092447257190470),(910,1612398074918617126),(911,68726658039856),(912,3023201),(914,1950085030084952078),(915,3416435),(916,3449203),(917,1040455773166624934),(918,68726658236496),(923,486432744248049696),(924,103915862737067),(925,113811266068646),(926,120410483581133),(928,63779392733266),(929,1040450275608510671),(930,37782879880570134352855066),(931,13356005718149586182223),(932,127005405601937),(933,10551893412126692425745),(934,1441182120482701337),(935,1139531114798792861),(936,166029410254886),(937,133605831188693),(938,1288059732078305294),(939,133605831123122),(941,100948589850123809736286222),(943,12322816897838418681870),(944,8744783628215493673102),(949,8523229028602338467990),(952,1012672735015357640706493792288),(972,170158964014813479483578986454521303285792),(977,12618090910408166268950),(992,12618090910408166268998),(1006,1040432130981044275),(1019,1504313882884890703),(1022,113811735838895),(1023,68727262249052),(1024,4665414777546452971113285337604128),(1025,111611974123661),(1026,68726658187306),(1027,127008761307319),(1029,11584825526706189361181),(1030,8375664079363223412878),(1034,100617059295386),(1045,117660227149882),(1073,136353267023904),(1078,14351864159359312584731),(1080,138552827412569),(1108,1094495120471548102),(1109,7383589410300383433029353218596896),(1111,1504246261309063238),(1112,183623744045126),(1113,1441220604195176480),(1114,1589788262728417302),(1115,113813011112078),(1116,16644177969),(1117,3383583),(1119,4026925088),(1120,10551947470165694996502),(1121,10552654622728702378006),(1122,1058459725644046478),(1123,932357836364963985),(1124,194067560792096),(1125,2066251526631850197006),(1126,102816283074587),(1127,1026938926433427615),(1128,13825605713),(1129,481918149437308975),(1130,1094503917638443206),(1131,14497276047),(1132,118761685909711),(1133,347),(1134,3383599),(1135,126039482375444899532595231),(1136,193519952723999),(1137,8486484160886587252763),(1138,68723436544032),(1139,138546786869277),(1140,3246987262537337356310),(1141,1058448728716075162),(1142,117659958239255),(1143,517972787932512298),(1144,26391433527334),(1145,126453501706321),(1146,86871082934302),(1147,3481959),(1148,117661569327182),(1151,2029358041783033077782),(1152,113813011087511),(1153,71032730740451889146880014),(1154,1058466873409683663),(1156,1094495670428688586),(1157,114363102445719),(1158,8523422700980246069390),(1159,8412692695292820635790),(1160,1661872248266997774),(1161,118208238706833),(1162,55617339480852335115362330),(1163,2515288693821595256373964144181282),(1164,1026937277300465809),(1166,124806650757288),(1167,1094478076094898346),(1168,1058448728514674830),(1169,108205613165563492789141574),(1170,11142297321521979711530),(1171,3394610784961363705887),(1172,1657381842778980369),(1173,409860003831472142),(1174,133603213631631),(1175,8966144560948835467414),(1176,11142315338119512449038),(1177,127558852591791),(1178,968374535870169230),(1179,1441220604195176496),(1180,1558314196654440474),(1181,463901001410535438),(1182,14508844018487257410519054),(1183,32039412254177977467813898),(1184,355810211233259542),(1186,1044962122311065775),(1187,4612208486567603830816),(1188,932341340871843994),(1189,3514721),(1191,4612095889977903546400),(1192,3481935),(1193,255041945181199821217651351566),(1194,3383643),(1196,3416379),(1198,6174670880),(1199,15053106169082238533698),(1200,1040449725382910154),(1201,3288653839),(1202,1139531116141191322),(1203,3481903),(1204,2213825487468333629454),(1205,1396217593001721878),(1206,3246982782028527960095),(1207,128649974718551),(1208,1058449279075868826),(1209,12617969311018801094687),(1210,37783174879837282938126358),(1211,119852807692343),(1212,1099011915513651410),(1214,3449175),(1215,3383639),(1216,50032946708506),(1217,1040432131183337622),(1218,1139536064883155144),(1219,188572150399008),(1220,3416445),(1221,932341891634380959),(1222,963869287847886934),(1223,14315123807345938333762),(1224,1135006073687965820),(1225,16309330098),(1226,4612095878432226017311),(1228,986391133402873998),(1229,1585335794216992797),(1230,8966176068551893704873),(1231,4026916896),(1232,932341340804694166),(1233,1139547611231699122),(1234,1094504467595583658),(1235,264949393987766175309473579026),(1236,3383631),(1237,396360202615783438),(1238,3416411),(1239,2072600),(1240,968388282987126926),(1242,183623744045070),(1243,1044962120432017583),(1244,1040432130981970062),(1245,138550948626493),(1246,517946946456313882),(1247,109412078534798),(1248,68727262240860),(1249,14630469665),(1251,8633787858466026315806),(1252,73148646198826344638726174),(1253,1135011021960126620),(1256,977394931881607310),(1257,3481969),(1258,138554371612844),(1259,14295900304),(1260,127007553347726),(1261,68725382578205),(1262,188030850195478),(1263,1053962173465280654),(1264,32039412254177977467813903),(1265,1053962723422486682),(1266,7933032288087505485960),(1267,8486484158686758821927),(1268,1121523315976298665),(1269,2211047596191724694479830755115018),(1270,102816753819802),(1271,125908511481958),(1273,5906227232),(1274,1540314091594899538),(1275,1193225992035504769351963476334033625973735442),(1276,247615514018881117783834509330),(1277,6862832853051513225232),(1278,136903023099982),(1279,6973639401789924311054),(1280,19949416053143706691321866),(1281,828762947891413043),(1282,1053944579131490446),(1283,837748699420827695),(1284,16643465271),(1285,11031603344631304355874),(1286,1117021362932006955),(1287,837768498281513018),(1288,986391134678106271),(1289,11812593834),(1291,990912328639144095),(1292,810742502202261534),(1293,1094503917571063974),(1294,1094503917638443174),(1296,13208332681418425950255),(1297,113810192195734),(1298,1058466322848465038),(1299,262473513392659557448776220682),(1300,8375664084311025746090),(1301,59485062437019639940397353020015870024),(1302,133055538454671),(1303,8412701700842472407194),(1304,96218408665131),(1305,2029353538183405707286),(1306,1058448728581857422),(1307,127008760971335),(1308,16979836958),(1309,13651108582383788974135),(1310,9335079442422691348680),(1311,2029367053930090143766),(1312,2213861520664204410902),(1313,71946777681974904163101240706308759581),(1314,73148683042801838890270862),(1315,409860003831472150),(1316,103915594293390),(1317,96218677321870),(1319,8634058125027579388063),(1320,3246987288378746650656),(1321,121510666354899),(1322,68725584363552),(1324,13208337187768711716937),(1325,1058466323049865370),(1326,1711436585058926652),(1328,113813011087519),(1329,113810661957786),(1330,8966113033551817031834),(1331,1657393389530382384),(1332,3449191),(1333,1139539913509134509),(1334,968389380955103382),(1335,14430126247),(1336,8412710711340798935190),(1337,936862535503962271),(1338,118761685573782),(1339,118211594494102),(1340,120410617782426),(1342,118211594543254),(1343,96218407903247),(1344,932356186829086879),(1345,247607957310063223078939590666),(1346,1094477526070509718),(1347,11437499272096421175334),(1348,1094477526070542490),(1349,247615514129579597174357114890),(1350,13355924648406880313355),(1351,1035858154019414040),(1352,1035859254067978279),(1353,1139539913509036205),(1354,842269349196808334),(1355,1094495120471548054),(1356,23879015370781403396653070),(1357,1094498968963555482),(1359,138548934844507),(1360,6715263390866586460175),(1361,6715398548333900587023),(1362,343),(1363,1094498968359362743),(1365,1292583126337929242),(1366,8486213898727913283599),(1367,109413152407694),(1368,255032272593907155633241767950),(1369,68725584314442),(1370,35365286459720864111280180),(1371,127007620407462),(1372,1441220603993653277),(1373,127558852665510),(1374,986391685037965471),(1375,7505387856700126030729720984199195),(1376,1630371791766306890),(1378,124807925784691),(1379,31243321878943707634555287773012210295862385197087),(1380,12765628834200219279389),(1381,96768432914478),(1382,68916704768358342830153928),(1383,1040449725517127830),(1384,15089999657227509891106),(1385,127007486197935),(1386,16617114724944771795730637837180223498),(1387,8929070911221921120426),(1388,1139539913509298381),(1389,4612154436773059362848),(1390,1099011914909311159),(1394,35365286531782855188946978),(1395,202317388111945),(1396,48384350666774),(1397,118761685901462),(1398,986376289995956366),(1399,986375740105826446),(1400,1441220604195110944),(1402,202317388120143),(1403,117659959279639),(1404,75264598406562216347639958),(1406,96768164479022),(1407,10551893412126692392977),(1408,1526756559844163594),(1409,175938503934007),(1410,824256598410469415),(1411,8523382168583667310797),(1412,1040455770481967273),(1413,1058472916629209118),(1414,15571149026),(1416,127558852665527),(1417,87421510402081),(1418,16980033590),(1419,2028461336664185648710412946071577),(1420,1441278886632980512),(1421,226504563097632),(1422,14497276114),(1424,118761685901495),(1425,1441288232414609440),(1426,1058460275534569670),(1427,118211594543306),(1429,1585317101915709472),(1430,176477790994464),(1431,86441553801713007995387935),(1432,175934275977248),(1433,12175256455500821782571),(1434,30239925518358),(1435,10551803340134145040398),(1439,1139547059999432732),(1440,202317387915311),(1443,936862535235526815),(1444,127008023134391),(1445,4026990624),(1446,1277985),(1447,1121523315976364201),(1448,1121529913046130869),(1449,114852565067372739238002739),(1450,1026938926769234065),(1451,68916852234211894783967389),(1452,1135036313881903306),(1454,9187568539678377894089),(1455,193520221151264),(1456,71032804604059206840443037),(1457,65889777844154731103141898),(1458,2150183023526277184971203076702218),(1459,1040432681274695830),(1460,100616052662414),(1461,309517956149306867213540851746),(1462,1657393389530579024),(1463,252563344724350999822212415498),(1464,120960976511003),(1465,3246987262537337356302),(1466,9298217483321558556876),(1467,118761684885527),(1468,68723436552224),(1469,468418345470132256),(1470,118211594076303),(1471,8670987648019868508330),(1472,16644776141),(1473,175925887434777),(1474,8929206035155875692742),(1475,127008090284215),(1476,1094504467595583690),(1477,3246982767184114343958),(1478,8782530966338077492384473463119886),(1479,8670987648019868377263),(1480,8670996655769617293516),(1482,936862535504150543),(1483,1121529911972421813),(1484,1378133375638200343),(1485,87971601793169),(1486,932341340804661275),(1487,842260552030011537),(1488,104580127104908851625443387),(1489,12618090908207934595091),(1490,1630361895557636173),(1491,133605361385687),(1492,112443752373284640605765714),(1493,7600878264083957792815),(1494,109411734719749163661615131),(1495,96218677297201),(1496,8523422707028097401039),(1497,31738066224965565326655522),(1498,118211594469399),(1499,127008090284182),(1500,133053592027315),(1501,1089973926376063130),(1502,8486430102296889712670),(1503,1139544311555645621),(1504,3758489632),(1505,1121521666105204940),(1506,1121530463204868153),(1507,1094477526137757862),(1508,1121523865060548665),(1510,12987642854850228256800),(1511,127008090284191),(1513,8670987640872774353070),(1515,12214255649),(1516,118209245339802),(1517,130872972157180921396854798),(1519,1089973376687325334),(1520,1121529913046163637),(1522,113261912137782),(1523,130307833036971),(1525,8412701696994047139994),(1526,129758144053347),(1527,1062978719843696715),(1528,136901412487222),(1529,71946493676244855658828510660783128590),(1530,133606435258599),(1531,130306826453197),(1532,1094498968963571890),(1533,32989040082969),(1534,1089973376687399062),(1535,76473708738656327737770163),(1536,119857237147681),(1537,100617260753046),(1538,287),(1539,1842027226665984034),(1540,10551929453568162258958),(1541,52174511276858908223245567086349860904),(1542,114363101986891),(1543,113810125045910),(1544,1040428282691272873),(1545,837769590141607959),(1546,1026942225639629000),(1547,1121529913046376658),(1548,1121529913046393045),(1550,68726725247035),(1551,9297978718315480530976),(1553,1058448728514699406),(1554,9187446931491174793366),(1555,1094503917571096746),(1556,11878760480),(1557,968376735967207581),(1558,96218677100583),(1559,1026938926433222798),(1560,481917599077490714),(1561,986391685037899935),(1562,138553096110173),(1563,8634112154473641828406),(1564,1121523865061097589),(1565,247615514129579598823826194466),(1566,1139513522210095274),(1567,91819959640206),(1568,1053929182612791326),(1569,127005405601934),(1570,127008761053359),(1571,96768768680081),(1572,6899893027718170812446),(1573,792729753094504593),(1574,128104850071694),(1575,12064621012759039246370),(1576,481935193277063182),(1577,86865244250142),(1578,100066161795102),(1579,6174736409),(1580,1294369),(1581,9150625516330956480680),(1582,990912328639144093),(1583,1135026963468754974),(1585,8634112156672665083962),(1587,1053962173465305230),(1589,7600878300365559554063),(1590,118209782366383),(1591,3506207),(1592,120410617364573),(1593,13208386729564038815782),(1594,8670996655768945770638),(1595,7464540823129261119710281981100076),(1596,96768767614991),(1597,9298194954321929101383),(1598,12349530255),(1599,4612167954170353516576),(1600,1135026962529230929),(1601,936862535235526801),(1602,8707921672960638042284),(1603,114363102257303),(1604,1135036313881641130),(1605,136351522848936),(1606,13355924648408021327914),(1609,8412557571359201657000),(1610,1094498968896454834),(1611,7859263338288086687922),(1612,1099011914909573335),(1613,990912328102273181),(1614,68915671624569631903293594),(1615,1058448728514674833),(1616,8412557571909225906343),(1617,203417369329699),(1618,113811198918822),(1619,136899801874462),(1620,127558852731046),(1621,127008761372847),(1622,1062978719843836079),(1623,1135036313881764015),(1624,120410617364555),(1625,1040432681274720431),(1626,120406858768467),(1627,1089990971021189270),(1628,842268247806033966),(1629,1414224295265525786),(1630,129207314809039),(1631,11437499272096421175318),(1632,1558361475721682970),(1633,1711436585058926621),(1635,981884780364947479),(1636,8486430115490425069607),(1637,1035883993079472151),(1638,118761685925911),(1639,8485749997727039873047),(1640,1035926881885814886),(1641,1441220603389673501),(1642,14942425704639981224002),(1643,1117019163639275559),(1644,11437373169657520111647),(1645,411077715929231053555777641852316439298066),(1646,8966176069101918019757),(1647,10671570977),(1648,175925887361056),(1649,1441184869798633497),(1651,11437373171306787553299),(1654,199027308986435),(1655,1558314196654506058),(1656,1135007169977245719),(1657,113811735830698),(1658,413),(1659,623987673857896962906264961040),(1660,37782289530698984778358806),(1661,1878051077896093722),(1662,1117019716348993711),(1663,247613398287984797593985490978),(1664,12482723873),(1665,11843327642267988451354),(1666,102815075917981),(1669,9298140884735168348190),(1670,432),(1671,623987673119901099170464006174),(1673,127007553347729),(1674,117570471175457090184601610),(1675,120409073909919),(1676,1040432681274704047),(1677,108211921663782136115421222),(1678,122406174417886809864421391),(1679,1612345298024603689),(1680,1040455772025577647),(1681,247614909629780805311978291224),(1682,129206173704365),(1683,11585037196439035723823),(1684,6369414462570566893675908771987500),(1685,111829881547431942942285874),(1686,936862535235256395),(1687,517964540790104090),(1688,1135020366264647741),(1689,8966135553199758074039),(1690,12765664862997775466522),(1692,1117021358166696035),(1693,108202661326189092844003375),(1694,136123914096138964260731154650880610000906),(1696,14955417426364607916704153666395979791),(1697,896344759403038889784344436766),(1699,16644489273),(1700,113260301500449),(1701,138546787065911),(1704,936862535234707471),(1706,127008761258153),(1707,1414190210337841178),(1708,27506087995559712257204238),(1709,12765709907790410670106),(1710,1135026962529230864),(1711,414374600185864224),(1712,11807033199945648136224),(1714,8043744286519219970071),(1715,1468229559589126215),(1716,12765664863547799822362),(1718,309515236398254127625273671714),(1719,8043618185727237677083),(1721,1292566082363932698),(1722,128658095661223),(1723,13208332681419566997542),(1724,117661569327185),(1726,123616354661145993307029538),(1727,111829881506892948957519927),(1728,1135035763588415581),(1729,1026919682966642856),(1730,108203104088588605979025455),(1731,1117021362930966571),(1732,708177872841491411418101317646),(1733,7600896314764337471503),(1734,129207985717422),(1735,136345280569367),(1736,810742502202146832),(1737,1135020366264770638),(1738,136354274590752),(1739,126450683027543),(1740,1135035762783133774),(1741,371),(1742,114857251076358489888112700),(1743,17594266632206),(1744,9298140900131283918875),(1746,1139531116342124698),(1748,120410617757789),(1749,202317388120111),(1750,1040450275608486038),(1753,4612095893826194112543),(1756,108861315989585),(1757,128657222615129),(1759,100616052662417),(1760,968374535937319057),(1761,133605361377423),(1762,1179681),(1763,109412029908202684592807978),(1764,128652524994609),(1765,15369224225),(1766,8966158060200966676649),(1767,1053956124741918895),(1769,120407261962397),(1770,8458388797232750554108603306311706),(1771,369),(1772,1134975279509528599),(1774,113260301525022),(1775,119856431841313),(1776,119857371365409),(1777,6979977264),(1778,11806974655902626807840),(1779,15704342561),(1780,175925887434799),(1782,228704593240096),(1783,927789357228875799),(1784,8486322008206566809616),(1785,1040450275608232111),(1786,202317387923473),(1787,68727262240828),(1788,391843406298734618),(1789,3758481440),(1790,199018785882147),(1791,68726658138172),(1792,1585335794418778144),(1793,1445673074652561430),(1795,58830449360938),(1796,193520220766225),(1797,193519952715808),(1798,127007485976746),(1799,335),(1800,486447589735653418),(1801,1116992768984735767),(1802,68725584298016),(1803,7018293144695921571928420030791706),(1805,15052993573043837698114),(1806,34759975013199154105229334),(1807,68724845707293),(1808,463919145969901590),(1809,56826525286097205461726660409856114698),(1810,2213861508018545573910),(1811,517946396431958042),(1812,846853145309220564801958363154),(1814,2028436574840827119644608366379039),(1815,3357573164031870754841),(1816,1139531115805499549),(1817,986407080080007323),(1818,1058466322848489614),(1819,12322780866295170981919),(1820,14508844000472858901004305),(1821,11141234737),(1822,139103590645948),(1823,100954604150796859099545614),(1824,12683968544),(1825,68726658031664),(1826,7505090787060779112545627602010162),(1827,126454441230369),(1828,111230473617514606793392158),(1829,79170810601488),(1830,8080367507011749019670),(1831,1657393389530382383),(1832,31738066265497961972989986),(1833,34456821090474779031592970),(1834,8523413677836462317741),(1835,14026473504),(1837,133604018970807),(1838,15089887043596923052066),(1839,86871082672158),(1840,4026794001),(1841,1135026966689980494),(1842,113254932602928),(1843,12618036865563303231567),(1845,3568255359501074026361102250323000474680442912),(1846,13577938674013013082160),(1847,56631426072614),(1848,1058455326389821582),(1849,1035883995227152407),(1850,8486322015906839584791),(1851,95667175784480),(1852,1010265462141132818458998226976),(1853,7870515857365382719099762496520224),(1854,52174349017582079009859655311515041832),(1855,202317387915281),(1856,202317387923503),(1857,8276094658303894024842818558877725),(1858,16644177953),(1859,1116981228944457744),(1860,1053962173465026702),(1861,8634058125026035843231),(1862,91277847448039477437923375),(1863,1932087675817869326),(1864,14905446625006609326090),(1865,47834259308566),(1866,4929207434422672393067064959680654),(1867,12765556771658043711519),(1868,104576326557677776622018591),(1869,63228495937586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539051 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112626f84430891 0x118c26f89f908fd 0x12744c7476f88ca 0x1dc22447778936) (w 0xccc733876f089e 0x112422186f28893 0x110e2ea86cf0db6 0xf42224c71b0905)) (q (w 0x13844c784ab1876 0x252c22483e707c6 0xccc1ff85d50db6 0x44c04386f287ff) (w 0x31643c88781009a 0xffa255c1171b8a 0x12ac3c185d50d7a 0xffe3c887890f02))) (q (q (w 0xffc3c681171225 0x1e321ffcdc518b2 0x1e041ff84431226 0x45c6e28c590f22) (w 0x37144898c5887ff 0xc1c3144443822e 0xfc0d980bf17e6 0x12741f18482817f)) (q (w 0x2fc6828d008957 0x45c3c887890f02 0x286c50240bf98b2 0x13406281130022) (w 0x2a2c05f87830aaa 0xcac19684410956 0x316408b87910f02 0x2fe2028191080e)))) (q (q (q (w 0xf44270801d0861 0x388a1bdc37b115e 0x22bc1f383e309c6 0x17ec3ff879c880f) (w 0x2e244bc85690b72 0xdc41bc84790f2e 0x1b6c05f837b080e 0x175437286bd0d9e)) (q (w 0x1e043c28d0d19ea 0xff46e284370f22 0x10140c883ff0f2a 0x2e6a05fc4430f1a) (w 0x1e321bdcc59022e 0x137c489811313ea 0x31642ea84bd0d9e 0xdec0558047022e))) (q (q (w 0x31646df80bf18b2 0x1e7205fc1171b8a 0xf7c1b88939135e 0xc6c08980ab0026) (w 0x1e2c02785d50db6 0x371462c8437017e 0x7d4161404f822e 0x1e3a05fc245150e)) (q (w 0x10dc08b804f1ba6 0x2fe40c841f598b2 0xffe46f819086f7 0x101e3b180371025) (w 0xde3bc803710bd 0x10c6227840510f9 0xd444d82251561 0x11e65be8114886f))))) (q (q (q (q (w 0x642255c32b1a59 0x13bc0c844df8b6e 0x138e54182c289c3 0xff4276859f09bd) (w 0x167e394865089bf 0x381a2dbca071001 0x13e44ef8bf909c2 0x6ac0e382d1113e)) (q (w 0x15c1ef83711132 0xc0465244e18692 0xc0602b888f09c2 0x223c51288cf01a5) (w 0x229a069c34900ae 0x15a42f685b90c12 0x1ca4386854d0b46 0x26f416e85a90c02))) (q (q (w 0x208c0c8824509de 0x277c2458dcf04e2 0x2ac44c889f09f2 0xd2402b83df06e2) (w 0x34e18080d31072 0x10fc08c8df91045 0x3834069886f0156 0x16425f87d88603)) (q (w 0x30a4108448b8066 0x2cd2245c2dd0916 0x208c24582d30476 0x122e652816319e6) (w 0x2922270c0571495 0x18d416b8c8b00ae 0x10ac18044e189c2 0x1e6a180c4e101ea)))) (q (q (q (w 0x208c08b848b011e 0x440bf886f1446 0x15c10a8e0d01a6 0x34e27083010fb2) (w 0xc0644f8c5110f9 0x22c6a381231481 0x208c3ec82dd0f36 0xb6c11d8a8905ae)) (q (w 0x13860298a488917 0x14c2708a4b1915 0x122e31a82d70916 0x2ebc16e842b117d) (w 0x122c5dc881502fe 0x71c245c2db05ae 0x217c05583e489c3 0x34c3bc87d909c2))) (q (q (w 0xf960298049038e 0x18942668b710e95 0x18042ea849912a2 0x1f6401983ed12ba) (w 0x1240d2877910be 0xfb418044cd80a6 0x13341f2885f0066 0xc0402487788603)) (q (w 0xd0e1a188228603 0x2f02180c0570601 0x1cfc5a943e59cbe 0x133667a86d7097a) (w 0x20a2270c0411b3d 0x17ee41d88351c86 0x1bce05d82e50589 0x39f2081c0b50205)))))) (q (q (q (q (q (w 0x1c6e0c782450542 0x33223a5c0870af9 0x6423b7cdf10072 0x10540c84783934a) (w 0x96e2cb825a882b 0x642128c2510321 0x16cc0c8425384a6 0x16c62d881908b67)) (q (w 0x6422dac5b50321 0x165c2e744f789ee 0x13f62cb84fc8b9f 0x6422d5c5ab0321) (w 0x165c12c45af8b5e 0x106e2cb841a84b3 0x6421b4c3690321 0x104c0c844118822))) (q (q (w 0x10762cb841c8827 0x6422d6c5ad0321 0x165c27d425584aa 0x1e36553819089f7) (w 0x6423d0ca9b0321 0x2a140c846cb8d96 0x1ec62cb8b848f5b 0x6423dcc8d50321)) (q (w 0x1d5c0c847538ea6 0x1f4660c81908eaf 0x6423ebc8a90321 0x12c40c840818102) (w 0x10e621c81908963 0x6423f2c59716b9 0x165c5ef427184e2 0x1fee5f081908fdf)))) (q (q (q (w 0x64209cc1390321 0x268c0c8480195f2 0x20565fa81909013 0x642410cba70321) (w 0x2b740c848379932 0x217648f81909097 0x642432cbc70321 0x33740c84867972e)) (q (w 0x21ee54b819090d3 0x642441c92f0321 0x2d440c84889977e 0x225e64a81909117) (w 0x36244ecc270321 0x165c09a40d98b2e 0x228e2cb8a2c826b 0xdaa452c597196d))) (q (q (w 0x165c522436b8b2e 0x5ee2cb817a9153 0x642039c0730321 0x195c0c848ad9212) (w 0x22f654481908caf 0x2b5a1c8c5970721 0x170c0c848d58b2e 0x17362cb85cc8b87)) (q (w 0x15fa46fca1d0321 0x11d40c8457f8b2e 0x23ee2cb8e4488eb 0x642251c4a30321) (w 0x7840c845d78bae 0x23f62cb8bba83c3 0x272209dc5970275 0x24b40c849078b2e))))) (q (q (q (q (w 0x246e4c981909213 0x64248fce5b0321 0x165c099492d982e 0x24be6e681908267) (w 0x6424a1ca650321 0x26740c841e383c6 0xd761ae8190929b 0x2ff20f4c59703d1)) (q (w 0x165c1e949578b2e 0xd8e1b1819087a7 0x6422cbcd330321 0x370c0c8495b9d2a) (w 0xb040e8830c8323 0xa8413f861905c2 0xb0631386950546 0x159422d83fd0979))) (q (q (w 0x2794273895d08c2 0x19e08b823900ce 0x7040338231028d 0x44c05582150426) (w 0x18346158c350136 0x19e5ec80cb00a6 0x25e6230811709cd 0x30d403380150daa)) (q (w 0x2f640658c2b0c1a 0x19e029809b0226 0x70416888890bad 0x175e51a8a1309f2) (w 0x17fe17b85ff0b65 0x25e4089497b85a6 0x5436a80530136 0x5840f5860892f3)))) (q (q (q (w 0xb34129868b1c7a 0x30d42eb820512f6 0x29bc09d89790932 0x60c00a81750daa) (w 0x14c5ec80cb1856 0x1a34591420580ce 0x175e10b82cd99ea 0x45c03382050426)) (q (w 0x93c029809b0226 0x81609d8a6e80cf 0x179a127c41513c5 0x189c65d497988c2) (w 0x264e152878692f7 0x151a4cbc60d1a8d 0x216c2a3c60109de 0x1744419499d90b2))) (q (q (w 0x23d42c949a3906a 0x164c7288590934b 0x20cc6c2880e935f 0xfcc67f49b3906a) (w 0x13e09e804e938b 0x2942398c7310b81 0x27cc41449c987d6 0x273e4f98812939b)) (q (w 0x20924f2c2451861 0x1e14098860d13b6 0x4c641187a508c2 0x1e8a4f8c1ab1c0d) (w 0x8469a47a3954a 0x27e611d85b493eb 0x2f5c41282e51695 0x26a43164a07901e))))))) (q (q (q (q (q (q (w 0x6ac14a4a159176 0x286e1728b790c52 0x257250ec4f7195d 0x6546b645eb8bd6) (w 0x9f42d1435986b2 0x4be09787ba943f 0x2262511c13d03e9 0x24ea516c8391d1a)) (q (w 0xa943ca4a41806a 0x29260b78284948b 0x170e20a85c31045 0x170c41288b51335) (w 0x285c3d280ab0f86 0x21c5eb8c5d0922 0x1f5c230841508be 0x2f0c41045c384e2))) (q (q (w 0x1f5e40d841514f2 0x24203814300dd 0x21c019845f14fa 0x1f0c5eb80e701fe) (w 0x8cc37280cb1176 0xecc1dd882108c2 0x1f5c05580c9098e 0x9c420a8bd70d96)) (q (w 0x39a004c7530932 0x1bc45388647010e 0x11840048233096a 0x2f5c06587c31042) (w 0x126440d8271082a 0x1be3eb88228013 0x2603780ab0011 0x1184037c9c91025)))) (q (q (q (w 0xdc419588210692 0x2f5c00488ad0b86 0x29f4195806e8013 0xdc420a8bd708be) (w 0x1be4108461115a 0x2f5c04d86390f85 0x1244055806f010e 0x16e44fc406f882a)) (q (w 0x203c1748947058a 0x13e20a1c82517ae 0xd3420387f5193e 0x2f5c19589ab18d6) (w 0x133c5da87c31026 0x50c06587c314de 0x30543d289430156 0x2420a84b3130a))) (q (q (w 0x1bc431383eb0932 0x204c40d806f1c16 0x208a004cbd708c2 0xd82004c00908e2) (w 0x1bc40d80f90322 0x11a2004c8210012 0x24476406f8c3a 0x11845eb8e568287)) (q (w 0x1bd41fa87631a26 0xe02174cbd708c2 0x30dc2a3854d0372 0x317440782e9103a) (w 0x11dc0988329085e 0x206c5c8881f0ad6 0x1ab42e4870b0932 0xe8425283f3131e))))) (q (q (q (q (w 0x11845eb86f509ce 0x4c640888190782 0x30dc2a38b330a99 0x1ab42b5881f103a) (w 0x20641a7833d131e 0x13f440f88131022 0xe844098b910262 0x206c2e4870b0dea)) (q (w 0x295440b84e7094a 0x1bd41f58bd708c2 0x4c65f8846117ae 0x208a174c4050ddd) (w 0x2fc45c081318262 0x4c439e89ce867b 0xf8419e8a55102e 0x4c62308bd70dea))) (q (q (w 0xa1219ecc4d02c1 0x389c18281ab185a 0x25642d486210dfa 0x9621b0c2450b92) (w 0x3b616a80ed04de 0x9be4ae8d7909cd 0x13f21c0cbd7139d 0xf845e643bb838e)) (q (w 0x11c649084fc885f 0x85225ac2e10ca1 0x2732263c0530306 0xe45ed45c39056) (w 0x1bbe0438bda8d5b 0x170a37ecb3116cd 0x30d413745c39a02 0x1cf620284ca84df)))) (q (q (q (w 0x77a3a9c1c7098d 0x174306875309fa 0x38341dd83a88faf 0x1fd620285a48777) (w 0x310c10b8d470611 0x10c245ac2dd0613 0x15f411d8abd146e 0x16a44be8d471046)) (q (w 0x10c63a984fd0212 0xa4c698837910f9 0x32c0628117113e 0x26b408a81130156) (w 0x21c21842938b92 0x85c3a981090526 0x22d418481830426 0xa4e3eb80530776))) (q (q (w 0x4545a680cb04dd 0x14bc11c8013173e 0x13f44f483bb0426 0x205c4bb82888613) (w 0x1d4c0c183088777 0xa4e02987d70526 0xa4c0c0847107a5 0x1692149c05d00a6)) (q (w 0x10144de8d2f0bde 0xdc44574309848a 0x11c62b585468863 0x6fa2f7c13d0f25) (w 0x21c589475383aa 0x22d630688928faf 0x23b60af82571235 0x223a4a1c5ef117d)))))) (q (q (q (q (q (w 0x31c2aa49478c1a 0x4fc6e587b31b22 0x57c0ac8117026e 0x27c4ab498582ba) (w 0x273e04f88a49337 0x250e02e82231285 0x264424f804f04e5 0x5640ae8831128e)) (q (w 0xa9440d49f982be 0x114c12d82970f26 0x126414f84910bce 0x143c2f782731166) (w 0x5740ac89910a16 0x20c467a868d02be 0xa5a12dc9470c1e 0x2e0c50d829f0016))) (q (q (w 0x206c11d8793027a 0x96c05589bd0dae 0x5644a3899105ca 0x33d4346815d02be) (w 0x96e4fc88751062 0x15ac3b88ae712bd 0x8ac42287e909fe 0x7943fb885693f3)) (q (w 0x21d44fc888716ea 0x14241398af1093e 0x175435e8831064a 0x5740ac89471322) (w 0x26342f787f782be 0x33d4346871904b6 0x57c0ae815919a2 0x145628a870084b7)))) (q (q (q (w 0x5644a389911062 0x914284815f02ba 0x14246c689451036 0x286e12d88310a16) (w 0x271414f897902f9 0x9140e68285130a 0x2514294881b02c6 0x142c27f850f0a12)) (q (w 0x252c12d88450fd2 0x16f4252888f0baa 0x21d4686867b1bee 0x286c4438dff093e) (w 0x251c4c8883105ca 0x250c0af815d02b2 0x5644a3899105ca 0x736418815d02be))) (q (q (w 0x45c6e5805315d9 0x1744a28cd10fee 0x246c4c6823b11a6 0x21d43d9883711da) (w 0x127c256868d0e32 0x143c2848dff19ea 0x251c4c882e50a16 0x20c40ae815f02b2)) (q (w 0x8ec28a425b839a 0x73412d88871236 0x5644a389910a12 0x736418815d02be) (w 0x2d7c0b6822b0f31 0x1fa427f8e4313e6 0x96e67a8719108a 0x2f042c8819515a1))))) (q (q (q (q (w 0x13fc4fc895f117e 0x1c6457388450fd2 0x39aa28ac56b19ea 0x2a4178842907e2) (w 0x37fc4e084e70902 0x215c4f78ae70a2a 0x1fa427f856b04b6 0x252c2f7843f108a)) (q (w 0x5640338a1918de 0x1c64346815d02be 0x32b44438cf50e7e 0x22d40e6850d0a12) (w 0x57c0ac8c8a84b7 0x322a12dc25b02ba 0x143c27384610bce 0x5646fd829f0a16))) (q (q (w 0x1742f7815d02be 0xd642c8451584b6 0x1fa427f85f11d02 0x37ec4cf8223108a) (w 0x17467a87190bde 0x224a1acc51504b6 0x145424c83590c12 0x96c02e899f05ba)) (q (w 0x96e286850f0bde 0x27146038e1b0de9 0x13fc5a588bf04ce 0x96c4c688450fd2) (w 0x5644c884a9094a 0x26144a3815f02ba 0x142465688871bee 0x127c43a81cd0a1a)))) (q (q (q (w 0x5740ac89471322 0x372a133c94302be 0x21d40e681171a2e 0x5644a38991093e) (w 0x3c21acc15f02ba 0x57c29e802f010a 0x324193832502ba 0xc961fa8df4805f)) (q (w 0x2634233808d1c99 0x28641ac80c904b6 0x1ecc13382dd005e 0x264424f8875095a) (w 0x5640e68499128e 0xbe3c9815f02ba 0x2a42f389c505d5 0x1cfc2308c8b08c6))) (q (q (w 0x33d4273895d0d1a 0x1fa428584ff0a1e 0x57412d898d108a 0xbe017815902be) (w 0x17bc01789471125 0x2361128a40805f 0x12020accaa50895 0x114c590415d876e)) (q (w 0xd601a84be82bf 0x38e20e6c0bb1555 0x73446042258442 0x25f42ed844a839b) (w 0x21c03281090b52 0xca20afc15f07fa 0xeac27e8ab70826 0x2c2978a2502f2)))))))) (q (q (q (q (q (q (q (w 0x36143ba425b805e 0x1dea133c7630ee6 0xfd41584327886e 0x20921acc7d50eba) (w 0x35742404327864e 0xf841b8815c876f 0x2c009817907be 0x2860af80a082bb)) (q (w 0xbc050841116a9 0x279c0948224886f 0x291c112c7cd0eda 0x13fe3ec87030b6e) (w 0xacc0d48a6b02c1 0x183427f8889046a 0x127c0ae4509805e 0x342c11283270a17))) (q (q (w 0x89602e8703010e 0xacc0d482f705a5 0x13fc2ad85af046a 0x174112860d0a12) (w 0x1421b83fd010e 0xf841ef80110d0a 0x2c1d5832906ce 0x57c46c841108aa)) (q (w 0x1601780a108a6 0x16ca0d4c55b1949 0x1514031825706d2 0x263a0d4c1a90e76) (w 0x1f9c439882d047a 0x368424f84a91082 0x18e437a84270c4a 0x6a4685895d0baa)))) (q (q (q (w 0x4421b8703010e 0xca41a783e107be 0x104422a800b0756 0x18bc050845311b2) (w 0x16017815f000a 0x6a63e68c5f02b9 0x143d889d711b1 0x896050845308aa)) (q (w 0x21cc3c78b171059 0x142c25488410fce 0x18e44ae86f51b42 0x279c1dd4235810e) (w 0x1ba11ecd0d0cf6 0x1e7442787f31122 0x1be37a86c7093a 0x7411e858708fe))) (q (q (w 0x175425f86390db6 0x21c11a862f00ba 0xdc4112869907c2 0x6a422a800b07be) (w 0x8d61fe80a102be 0x18e42c3801d00dd 0xf84043815d097e 0x1c642f5858e80df)) (q (w 0x1bc43f8cf50e82 0x1cac29684ed0a62 0x141fe81a9046a 0x89434c83e10022) (w 0x115400583df06e2 0x32fc3e1406f8142 0x18bc41c8d47148e 0x351c6fd415d810e))))) (q (q (q (q (w 0x19ec0ae805d0353 0x1bc306887d1a1a 0x1662c800502be 0x1154002800b1449) (w 0x115448040058142 0x30e43bc406f8142 0x99c27785310e82 0x16a4534808d0eea)) (q (w 0x343433d816b12d6 0x1dcc0948034811b 0x2f5c55184be806b 0x21c02e8035011a) (w 0xa01ac45307fa 0x2afc00e826100fa 0x12fc31c87410b4e 0x20445eb881f186e))) (q (q (w 0x1c2c2d487290fbe 0x28c42a940038b92 0x18742538e08811b 0x23442487750186) (w 0x141c0a68247048a 0x33d437287410b4e 0x172438585a90e52 0x1cec10b85c4811b)) (q (w 0x1e520aec7970253 0x2340ae84ef0252 0x1c0c25f8639003a 0xc27e872b010e) (w 0xff4043800b006a 0xca41a7837108ee 0x44395840f070e 0x57c00284fd00de)))) (q (q (q (w 0xe01780a1082a 0x115400189191215 0xe01780a1081e 0x9140d588fd0f89) (w 0x1ca438585a70aa6 0x1f4c2d485c9138e 0x1cac00187c30faa 0x1bc1b8848d0022)) (q (w 0x57c1fe841509fa 0x277a001c0050142 0x28400184550016 0x1604d8003800a) (w 0x200a005c32b1d25 0x294a018c0310636 0xf844c34035890e 0x4242ed81790896))) (q (q (w 0x28ca037c3fd010e 0x1c8426a408d82d6 0x96c1c940a194ce 0xc02a80110756) (w 0x5ac47f41298026 0x576412889b0f3a 0x1c7c40f85e30f2d 0xf84306822302ba)) (q (w 0x21472080f082bb 0x18c01889d7028e 0x1cec54a821700d6 0x57402e86a91292) (w 0xd404383dd00de 0x4c00180550022 0x141c9848d0252 0xe1c20b403182be)))))) (q (q (q (q (q (w 0x142c3c740358646 0x25fc22584cb10e2 0x18345e680190dca 0xe341ee83e100de) (w 0x15400980350062 0xff404380050212 0xa002c15f0006 0x16009800514c2)) (q (w 0x14bc20e84f70725 0xf7c04d801104b6 0xc02a80130756 0x132c67d86c88063) (w 0x1e3a01ac8770f2a 0x112c2428289014a 0x16a436786db0c42 0x2ac01a816b0baa))) (q (q (w 0x85402e81170222 0xff427c855b144a 0x1d2a01ac3df06e2 0x1d5c0fa823b014a) (w 0x5640af800517ae 0x107408483fd010e 0x1be001809b082e 0xd4037848d0221)) (q (w 0x26c1ef81090062 0x21c00880550026 0x145eb81170006 0xfd4050400382be) (w 0x203c67c8824800b 0xc63e18bd7102e 0xc8c25b841b00e5 0x34343b78724806b)))) (q (q (q (w 0xbc194406f91e2 0x2960178acc8143 0x582094c02f121d 0xbc5e14159805e) (w 0x3e601780f882bb 0x12c20b0c02f0965 0xbc6174179805e 0x89601788ce83eb)) (q (w 0x243211ac02f0975 0xbc517423d805e 0x96e017835e84af 0x28f209cc02f0271) (w 0xbc6494267805e 0xc9e0178c9c8567 0x220a194c02f1941 0xbc5f5435f805e))) (q (q (w 0xcee017833a86cf 0x2d5a1b4c02f0cad 0xbc5b043bb805e 0x106e0178d8287bb) (w 0x15e220ec02f1231 0xbc5aa4437805e 0x11560178bb088a7 0x31d2243c02f0ec1)) (q (w 0xbc1eb44b1805e 0x12ce017895a87af 0x1032017c02f0679 0x3a4c210807f1602) (w 0x18e400e83331c42 0x10b4572433d897e 0x37dc6ff8b4b117e 0x10b672f830c881b))))) (q (q (q (q (w 0x56c156832900bd 0x12de1408bc08653 0x277225dce0f1c6d 0x381a27fc83f012e) (w 0xc5c189805d036a 0x119c3c44509904e 0x1d0c0018dac8a17 0x28ea287c15d0a1b)) (q (w 0x3a5a28ac315062e 0x12ea29ec3150626 0x20f425dc3130622 0xc541898cee8af3) (w 0x209c59788408b1f 0xcc05589210962 0xc54188864101ce 0x2e743e345b7812e))) (q (q (w 0xc54189853d090a 0xc5c1888a20890b 0x17ae09187888bc7 0x2b04427860d1099) (w 0xc5c18986010e1a 0x190609587c68bdf 0x1a342f5874d0f11 0x17ae3e387f919ea)) (q (w 0x32c50881070961 0x163c4588841107a 0x169c11d860d109e 0x1ca433689510db6) (w 0x16a468686010baa 0xc5418b83130622 0x2124111884d0bd6 0x2d92083c7f90bde)))) (q (q (q (w 0x7140ac45eb83a6 0x14ec2c885690f06 0x2c3427b87fb0a62 0x88c67a8719109a) (w 0x195e42484f70ff2 0x195c42385cb0bc5 0x41e3fc85ef020e 0xc4430089511161)) (q (w 0x366c28a45ef8626 0x195e0838515904e 0x10f44278ab31081 0x178c42384f70c1a) (w 0xc5418985a914d2 0x195c2f7883d0ff2 0x41e08385091092 0x2132284ce3504cd))) (q (q (w 0x10e422a4107820e 0x14f22f1c4f70a1a 0x2084420865791b6 0x58c65246a9904e) (w 0xc442d48a690a3e 0x2baa363c1c7062e 0x1aa608386a90c5e 0x235c1a4882113bd)) (q (w 0xd2409446a98d52 0x13e421c812980ae 0x7d221cc6a9020e 0x41c31786a980ae) (w 0x195c0ed88408d93 0x41c21c86c9104e 0x10e411287c68873 0x21c2424439820e))))))) (q (q (q (q (q (q (w 0xc442ea8e930db6 0x27c47454485862a 0xc5c18986c71092 0x20fc4208485104e) (w 0x121608388470872 0xc444d080871d25 0x41c21c883f062a 0xa0408b86e28caf)) (q (w 0x1a54043851f0226 0x16a46868e9314d2 0x31c06587a9104e 0xc4402c84850cae) (w 0x41c4238315062e 0x2122242c439107e 0x190442785b71582 0x41c18b83130c1a))) (q (q (w 0x147c42681630f8e 0x1b3432388f70e1a 0x12143e384ff0da2 0xc5c1888439107e) (w 0x18346574439908e 0x33b44f58e06890b 0x14d411f84851092 0x1c3428c85a7109a)) (q (w 0x16a43008a690e52 0xc5c18983110572 0x7cc18a80011086 0x10e427d8515020e) (w 0x17bc41e4001908e 0x2c240ac40018002 0x28740e3888914d6 0x383441e443989ee)))) (q (q (q (w 0x71c70644ff9162 0x381c0d58e0c8b6f 0xc5c18985b71092 0x145628a81070002) (w 0x14542dbc8b11079 0x175435e83130622 0x13dc1d481068a2b 0xc442db80010a2a)) (q (w 0x14562ea86bd0626 0x212470381ab09fd 0x42ea86bd0a2a 0x41c18b83130622) (w 0x13dc21c82708003 0x13fe20a8b48820f 0x25f4080c50b0201 0x142e18a83110b52))) (q (q (w 0x4f44e44515907e 0xc4441084610f12 0x20f22dbc5150626 0x145420a85b70326) (w 0x7822dbc0011022 0x163c42745ef8196 0x21042e489ad0c1a 0x235a2c7c84d0b6e)) (q (w 0x1d9c1f68a5108c2 0x24d408781170282 0x204404e83130622 0x4ec22e45b78002) (w 0x3143f78a6f002a 0x204404e858f018e 0x16de2db86418002 0x1fe41108bdb1a19))))) (q (q (q (q (w 0xcc2db883d00b2 0x5043b38117126a 0x204404e8641021e 0x155228ac5150002) (w 0xc5c74d45b78282 0x8ec320c58f062a 0xc5c1888e6e8caf 0x260c6fd87f88d8f)) (q (w 0xa7c0b186c7108e 0x27432b8297053a 0x1ea409b850b107e 0x4de00088110a2a) (w 0xc541888101107d 0xa5e171880a8203 0xc44749809f107d 0x21c0008811062a))) (q (q (w 0x8ec53489228a17 0x211c28586410b52 0x440883170622 0x25f411e81008623) (w 0x356404386d90066 0xc5418981cd0a7a 0xc4409b87c70256 0x2b1415b8298839b)) (q (w 0x4ac2c78033144a 0x440881370f8e 0x3fc15d8b188533 0x189411d86950532) (w 0x4ac63786411a1a 0x440881370f8e 0xa660e688410622 0x21c0af84db14b5)))) (q (q (q (w 0x4dc3e3812b0532 0x73442080011022 0x7cc0e68841087a 0x294248415f904e) (w 0x57c2bc40a58716 0x1f1a0afc1370f8e 0x2c420e6c1370976 0x4645c3818506d6)) (q (w 0x20440e6883d00ca 0x57c188858f0002 0x201c408415f8a16 0x57c27e83110002) (w 0x4dc3e385790b1e 0xc3c53f80fc82bf 0x4020e6c6950c8e 0xa7c0e686d118da))) (q (q (w 0x195c4c18cb3010e 0x60409b87c70256 0x57c3fc80011022 0x1c3c0ac40018622) (w 0x2e407f41018652 0x9419c4137807a 0x26ac5b9807706aa 0xfac020896d1716)) (q (w 0x398c5d5415f8002 0x1b43818b4a839b 0x56414f819d0346 0xbd417c89090102) (w 0x217416e80df01ca 0x8bc625406d818a 0x8b40938bc081bf 0x146422c85a681cb)))))) (q (q (q (q (q (w 0x1a5471d86fc824f 0x23a43788033010e 0xfac0c08e0b16e6 0xe341da8cbc8347) (w 0x6ac311429996ea 0x11e0238114856f 0x2ab466442f98136 0x2a5431a81588623)) (q (w 0x7d2189c1c71846 0x1540fa43158066 0xce60a08dc0862f 0x112a1b5cd7301cd) (w 0x7472943b58b06 0x1a94604828b19b2 0x116600086470cf6 0x1b940be8c8109cd))) (q (q (w 0x23d468744bb99ea 0x2f341fa8e4a89b7 0x12ee67a86e50976 0x142e09f88c91c11) (w 0xd743dc85df02f1 0x15920bccbb7069a 0xd7627386f50942 0xd3429385af08bd)) (q (w 0x20645c64515976e 0x1041008149096e 0x18044b38d0d1282 0x21c11e45278002) (w 0x2f040fc84588a7b 0x15e604b84bf1a1a 0x119400e80b516dd 0x1e8c25f86391d26)))) (q (q (q (w 0x300a2c7c001080a 0x35dc3f5464184aa 0x1dda32bc149029e 0x18941f381371a2a) (w 0x42ea86f509ce 0x1ddc1a9853e8d8f 0x2b5226ec00109ba 0x2ac18946c98002)) (q (w 0x1b3660486a50066 0x1b660ac82b31879 0x5e4008834d0d09 0x1086210847e8dfb) (w 0xc34185818f1815 0x1bd2390c6950c4e 0xef21e3cae9078e 0x25c341828b0c36))) (q (q (w 0x48c4ba43bd8002 0x2572392c2a50116 0x5bc1f183330cc6 0x186c30e86591c36) (w 0x18e425f80b7078e 0x42ea86bd1282 0x1d0e04389408e57 0x185a3abc001134d)) (q (w 0x430d46178002 0x1876000861c8c37 0x1b7a26cc00109b1 0x435046df8002) (w 0x1d86000898e8d43 0x193a351c0010d45 0x4308464f8002 0x185600086148c23))))) (q (q (q (q (w 0x17ca305c0010c15 0x455a45f38002 0x1dbe0008ac68ecf 0x7623b9c00116d5) (w 0x405341d98002 0x1e0e0008a00814f 0x33520b3c00102cd 0x466d47898002)) (q (w 0x1e66000895e8f27 0x34721e5c0010795 0x468a47a98002 0x1ece0008a828f63) (w 0x15da3dcc00110d9 0x425345778002 0x30e00080c2894f 0x3502126c0010499))) (q (q (w 0x405e47c78002 0xa60008028817b 0x11a23f4c0011719 0x45f944698002) (w 0x1fde00089f68fdf 0x38b23fcc0011a79 0x469148038002 0x20460008e1a9017)) (q (w 0x290a022c0010089 0x44e2481b8002 0x36e00080da904f 0x3a0a418c0011cf1) (w 0x4075483d8002 0x1506000854081d7 0x166a18cc0010631 0x46b6459b8002)))) (q (q (q (w 0x138e00084e2907f 0xcf23bbc0010eed 0x1b445e40018002 0x4a6094805c80db) (w 0x7fa19ec8cd1695 0x3fc420c30d057a 0x343431286950cda 0x1a3458c48438baa)) (q (w 0x211e0568628908b 0x1d8a424c8b9117d 0x207c40788250056 0x1f6c669879e8057) (w 0x213e7048762909b 0x12fa42bc3e112b9 0x23d44ae486d812e 0x1e7c70f87da90eb))) (q (q (w 0x220e57b86388f3f 0x198c23284630dbd 0x18044a8895d11c2 0x1242443ccf50dca) (w 0x18443b04889882a 0x48e091879c911f 0x32342a681d50f05 0x281402e489386f2)) (q (w 0x88401c81fe916b 0x172e2e58c729193 0x1d0c0f080ab09c1 0x1d0e02e883b08ea) (w 0x1202466c2dd1695 0x1c603883e1186a 0x1dec110803912d1 0x174003816300e2))))))))) (q (q (q (q (q (q (q (q (w 0x2644308a350f5a 0x95450880651212 0x10402e400780da 0x3fc0198a3508ea) (w 0x22ec4a580070fb6 0x2ac185868d0d26 0x21a445e82dd03ce 0x1d0a003c1e3038a)) (q (w 0x21c32040718572 0x22f416e80ab1c4a 0xabc4c881c105a6 0x20414f88a7055a) (w 0x1172038c07104aa 0x247c42585970bba 0x264400387ad1aea 0xa7c45382af055a))) (q (q (w 0x1c43ed80990bde 0x2640f040078102 0x1c600381230fb6 0x1c406288e70f79) (w 0x1e00381230fb6 0x182c038c6631021 0x160a091c095088a 0x280a0f0c3510742)) (q (w 0x78e18582c5053e 0xa441998ba30f8d 0xc2e04f81f48443 0xb122c1c37d1519) (w 0x18e22eec2c30046 0xc322f7c6d704fe 0x8f408446419a06 0x112c65a82328e87)))) (q (q (q (w 0x1a34349897f1296 0x1ef630886188f5b 0x212e02680590ed1 0x1f6a434c12b0f89) (w 0xc1416148cf8256 0x34343108627197e 0x125a46cc2450b52 0x21c14548db87d6)) (q (w 0x23b62b58e1091cf 0x22fa28ec51d0a8d 0x17522a3c2f30b36 0x2eca2cdc3331d1e) (w 0x382c131890186b6 0x1a34372830d061e 0x1dae3b58b669217 0x1c5c45f863b01b5))) (q (q (w 0x2bc63784e712ba 0xa0419e80fe815f 0x175431284b712c6 0xf341cd895c81b7) (w 0xcf62ea86bd07c6 0x16542c981dd1215 0x226044861a8c77 0x1dda486c7e90de1)) (q (w 0x22bc1a9890f8c22 0x11f609b80b508fa 0x172457c4e100b9 0x1fa468649198446) (w 0x9d413585b49237 0x9d62ec805c84d7 0x168c30885070c31 0x52c12281ad0366))))) (q (q (q (q (w 0x185630a86a68b6b 0x282353c1630515 0x1e240a943418682 0x117409d845e9247) (w 0x8540ce841a8277 0x26ec4de42138426 0x251e53b80a09287 0x17207bc0f7114d)) (q (w 0x504489405180a2 0xf9c21487669227 0x29542fb84cd0152 0x2604172849f1c2a) (w 0x33d434685c91312 0x210400e8166899b 0x19b467a868d11e2 0x88c48d45f79a1a))) (q (q (w 0x210608c8dce8ecf 0x246e02c80030225 0x256e31c8b770979 0xe1630b86b10709) (w 0x2044226835102f9 0xa2a226c4a90f32 0x12fc33d8033025a 0x2e41c1412d9a1a)) (q (w 0xa1e33d82868707 0x381a358c0b50c71 0xa2a4afc023004a 0x63c0fe4963848a) (w 0x24c222860a83fb 0x7060e0805c92d7 0x1724b6c3330d11 0x308c02e4975952a)))) (q (q (q (w 0x19de33b805c92f3 0x25fe3f3800110ed 0x137a4c2c2e517f5 0x5ac69d828b0476) (w 0xf1e1e384be89bf 0x1724c3c2e10619 0x1b3402e41df83be 0x38e071805c931b)) (q (w 0x172189c31300b9 0xe841da44398872 0x139c3678351003a 0x17545748639097e) (w 0x1e8c3f388730dea 0x21543f181e08743 0x741e384e70dea 0x1b3c2258639097e))) (q (q (w 0x2c620f0cae90baa 0x104c49643b585ca 0x21cc30e844c8827 0x139c6d0847b0fce) (w 0x112c03f801d1296 0x12fc2ea86cf0c72 0x1e8e6f2805c8897 0x1dda496c83f17f5)) (q (w 0x1f041a882e90d2e 0x175427386f50d9e 0x1a5e360876085d3 0x1b060f08bbd15d1) (w 0x166a1bfc37f0c21 0x100401e80ff004a 0x254433183e71cce 0x139c37a864712fa)))))) (q (q (q (q (q (w 0xccc68685a90c02 0x166e52a879c87cf 0x5be0b7861b0cb1 0x260469a89e101fd) (w 0x19662ea86db0c4a 0x316a38dc3030e35 0x25c4b1417b82f6 0xccc331876e92c7)) (q (w 0x38223b7cb5f07d6 0x263e30880450eee 0x260440880930c39 0x204a174c2e90b1e) (w 0x206404b87df07ce 0x39d42c74991812e 0x269e3e987eb10ee 0xccc74986630801))) (q (q (w 0x217c3f8888d16be 0x175435e8cf50dca 0x12fc31c801d08ca 0x27164f988589357) (w 0x1c64b5807116bd 0x1fc444683eb088a 0x33d437289ab10be 0x1bfa4d5c5d50d7a)) (q (w 0x21f442f889f06f2 0x1ddc049837e9393 0x227c3f88405124e 0x20e443e88c30fb2) (w 0x1b021bfc10908ca 0x140c3b046c19322 0xdf427785190c22 0x1bfc3b786631746)))) (q (q (q (w 0xdf632b8b5f0666 0x22ca28ccb1b0801 0x33d43468b790e36 0x20ea3bbc5c912b2) (w 0x264643f8825165e 0x1dda366c8250d9a 0x52410149d791ca 0x191c07e49dd8296)) (q (w 0xba44fa892a93d7 0x175436d880f1ade 0x10142e487271946 0x27bc04b858e93df) (w 0x172439381e91946 0x385a2c7c109080a 0x84c5b349ef8d4a 0x27d6172840c93e3))) (q (q (w 0x1f6c4fbcc5f04e5 0x1ae61f586b893f3 0x217c43e8899113e 0x399c19984489403) (w 0x217c43e889907d6 0x280e703889e8893 0x203c3d284d1103d 0x37743cf44d19026)) (q (w 0x203c4fa881e9423 0x1de250cc8190fbe 0x18943ec885f15fe 0xdc1e74a1b8baa) (w 0x1af422287d910be 0xde2ea8a1b0dea 0x217a0a1c0970285 0xf3e3f888990002))))) (q (q (q (q (w 0x2042222c6551491 0x25ae35e865592d6 0x27c210cc2190e41 0xcc3b5c1810ed6) (w 0x189431c80ff010e 0x1ec426e49f18baa 0x208c44f86c71437 0x17543128137111a)) (q (w 0x18b6230862c8d8f 0x38250ecd5b1069 0x1f7437940e1810e 0x230431f8959028a) (w 0x38605d82e501c2 0x21c04b81790211 0x24ac019853c828b 0x38402e453d948e))) (q (q (w 0x2ec4f847dd932a 0x22be42f80bb115e 0x172460c0bb09c1 0x21824cac4e113e2) (w 0x21f2517ce6304e6 0x1862457c839115e 0xb7c00f822b0f62 0x200c4958a4705c2)) (q (w 0x208c12286d70c26 0x217c05d888d0fe2 0x28ce45788390c27 0x28d601e822b0ff1) (w 0x422519ca3310f9 0xcc01d823d05d2 0x2dca174c05d010e 0x1de44e883f50066)))) (q (q (q (w 0x27c417449d188c2 0xf04288892b148e 0xba644687f10176 0x28ca51bc50d0211) (w 0xba643e883905d2 0x14442c7853d1071 0x21f41748a330782 0x14f607a842a85d3)) (q (w 0xc142be42e985d2 0x1652519c245137a 0x33f2485c3eb1216 0x5143634a3b89ee) (w 0x291c5af87f11046 0x22bc41c8cf50dca 0x1b1e43e885f05d2 0xcc043876b1419))) (q (q (w 0x1c4c45542c7858e 0x26bc33286111302 0x98c111888d0fe2 0x1a544cf82e11bf6) (w 0x33d438c8d0d0cda 0x21c0bc81090126 0x1744958a470076 0x144441c80bb1476)) (q (w 0xb7c0b8471384f6 0x88c47881fd05c2 0x283458c863d0592 0x1a54336862700ba) (w 0x223444f8d0d13e2 0x20e405d827b0a22 0x16420b8c2e90e26 0x21f20fec5030a0a))))))) (q (q (q (q (q (q (w 0x25c3a1417182e2 0x24ac5238033010e 0x20e40b886c71046 0x2dfc44e417190fa) (w 0x5c629e81708593 0x1202174c0331409 0x20c22c8c3e30952 0x1644153861f08d2)) (q (w 0x197a363c64508d3 0x1d0e0de87138c36 0x1bd432386bd0c59 0x2182316cd0d0baa) (w 0x2941b3476b8eee 0x20c638c890a814b 0x1fc428882e119ea 0x1b7c0568d56913b))) (q (q (w 0xd6c21383a70aee 0x252c2ca8b5f1c16 0x1a44349868113a6 0x227458c87370d1a) (w 0x22342f4854508ee 0x1d243bc489d87d6 0x85c111822d00ba 0x227641c8171113a)) (q (w 0x1c6c32882df1695 0x89c11586270e4e 0x200c68685c90446 0x22343f88823048a) (w 0x20e42a28511113a 0x1c9e307885f0bd2 0x1fa41b886bf1369 0x362c44ec2231206)))) (q (q (q (w 0xfac3f0882f01ea 0x29c2c88810915f 0xf1c67a86390dca 0x1fc41f5889c878f) (w 0x28ec02e8041111a 0x28d244ec72709ee 0x200c25f8903844e 0x1a344c3883093e3)) (q (w 0x1fc44f88822930f 0x9c40848143111a 0x1c9c27b8171113a 0x1043b347279072) (w 0x1c9e393885e913b 0x1743b380331151 0x5c42ec87f1111a 0x2b4c02e45d98e4e))) (q (q (w 0x13dc1d4843c9153 0x17660b887270bb2 0x210a393c99510c1 0x14f42ec48438446) (w 0x1eec12282968bb3 0x18b214bc8391046 0xb1c27543ed87da 0x1a3445d8681166e)) (q (w 0x20e405682e31632 0x261c46e81fe858f 0x20e450680410446 0x13ae02e87f110be) (w 0x13aa316c0411085 0x176427e851102f6 0x25c655810882f7 0x20e441184eb13e2))))) (q (q (q (q (w 0x144444687f110be 0x141457a484389fa 0x5ec4214a358a06 0x5ee07a8c590bb2) (w 0x210e0a687010fe5 0x176427e880702f5 0x119419b844e9477 0x369472686ab07fa)) (q (w 0x25c35280ab014e 0x1fc4411829701ee 0x189c2ea86cf0c4a 0x42451d88391a1a) (w 0x13f40b885110336 0x31640bd83c10bb2 0xdc45d6417b81ea 0x1a5438484931632))) (q (q (w 0x68c37886e50156 0x13b427f85db1c16 0x1eec3078cfd0972 0x144442f84eb058e) (w 0x3d4215817b02e2 0x68e2ec889f1072 0xb1e20a809f159d 0x2dc05386710aa5)) (q (w 0x13ae3f4893d0e22 0x27641f085db01dd 0x13aa077cb110a62 0x3bc019866b0ada) (w 0x28341118b110a62 0x201c2768dcf00ba 0x11dc0d183c1058e 0x1fc4446817b02e2)))) (q (q (q (w 0x227c41c80f50856 0x17bc08e40ef8bb2 0x33d434680ad05c6 0x25c43d8108823b) (w 0x7b44f88461010e 0x22340bd817110be 0x20e407a842b0fe2 0x208a0d1c0ef1046)) (q (w 0x64437642c7823a 0x11846d280ab11d2 0x105456780870a1a 0x119419b8e2889d7) (w 0x29c72686ab0d8a 0x25c35280ab0166 0x13ac31286cf0212 0xb1c3dd80f70baa))) (q (q (w 0x3bc41181a30782 0x3d43f8842b1072 0x5ec2ec84770a22 0xd7c08440ef82e2) (w 0x18e40558e4c81ef 0x5ee0a4875082e3 0x18720d1c0a70c71 0x217a163c1a30122)) (q (w 0xcde44687f1113a 0x20bc3f08d8b0ecd 0x239443044eb81ea 0x2112338c0410cd7) (w 0x222408446ab99ea 0xd44651890e8d8b 0x24ac3e084050076 0x16a439485d50d9e)))))) (q (q (q (q (q (w 0x211a1a8c6f509ce 0x2cfc24946ed85c6 0x172388c0ab015a 0x21c4ab420d841a) (w 0xcdc461882300ba 0x201e2ea862501ea 0x9ec309c61310f9 0x24c32c4845900e)) (q (w 0xb0431e81bc8cb3 0xb8430d86110cbe 0x389c4de8091003e 0x1964084830b1046) (w 0x230c05d892b0066 0x3d444687f110fa 0x189467a868d1a1a 0x18620dec3c10baa))) (q (q (w 0xb0605d87b910e6 0x3a64049839b13c1 0x6f4422439b9a5e 0x3fa0dec8390a8a) (w 0x1ec43dc8659807a 0x8ac5a582df0c32 0x200c4f8871b044e 0x174084899b1046)) (q (w 0x223442f83370ede 0x1b9441c88990fe2 0x1b3c35e862519ea 0x197e68686270baa) (w 0x99c21a80f30ff9 0x38d429184870972 0x1de43dd882305ba 0x1bb471386290066)))) (q (q (q (w 0x15a40d580ff064a 0xe342ae85670e22 0x1c64312865f087a 0x13ec41c8cf50baa) (w 0x142a079c4770a8a 0x3bc0794267845a 0x9ec40340f3837a 0x6f43098838837b)) (q (w 0x20e41a8887c837b 0x7a41bf83a10126 0x373c4e7805d0212 0x1ca42ea86db0c4a) (w 0x6f407980f50b52 0x11411487f886a3 0x279471381b10372 0x208c05d892b0122))) (q (q (w 0x1fc443e889f1186 0x33d434680f5111a 0xd4441c85d50c4a 0x6f607981bd0782) (w 0x161c30884030ec1 0xd464cd805c8453 0x1744cd89ab0211 0x3bc44c81ed066e)) (q (w 0x12bc16386e086ff 0x109c08e8583174a 0x7b441184ef16be 0x1fc444c889f10be) (w 0xdfc41c8cf50dca 0x3cc2e4870b0bd2 0xb1e0de847701de 0xec16f8d1f0739))))) (q (q (q (q (w 0x267c6fd8e070a9e 0x227c506876709de 0x29a444687f11132 0x373c41c805d0b52) (w 0x11dc07785c90e16 0x313c19a437f8782 0xcc0fa81088807 0x18e407f86a5010e)) (q (w 0x169c1fe84910156 0xa5c27782450972 0x189444c889f1046 0x189c2d487290baa) (w 0xb1c1bf88391a1a 0x3ce0de80ef01e6 0x25544c4859d0de5 0xb94346868f0d02))) (q (q (w 0x85c3fe865e837b 0x2de424f805d1046 0x223413988e513ae 0x3cc0778839114e) (w 0x15c42a742978a8a 0x2b9c3cc41b18362 0x2974163c7710ad6 0x22343f88899113e)) (q (w 0x63c67a873f0e32 0x229c1728b791166 0x3bc41c8cf50d1a 0x1fda079c29701e6) (w 0x18e436b80790482 0xfac23e8b5e852f 0x10d605d887c86ff 0xb842fb450b9072)))) (q (q (q (w 0x28344cf822305be 0x2c6a291c88d00ba 0x30244088045045a 0x7cc6e7882312e6) (w 0x217c1c680a70a46 0x223405980b70dfe 0x189467a83710fe2 0x4242ea86cf0d7a)) (q (w 0x12e46d2888907fa 0x226445387110f76 0x142c41c80ad0156 0xd7a285c0f301de) (w 0x25c07b4523813e 0x26c405040f7810e 0x363c31c441d883a 0x11845b9454f8212))) (q (q (w 0x84a2b8c03311ae 0x5fc636829b04a2 0xcdc02e859d813e 0x15c642f83eb0ae2) (w 0x10441a4845313a1 0x153c2b881931642 0x153e481880288a7 0x114c4118e2f0f35)) (q (w 0x20e428580f310fa 0x17de019859c88a7 0x172309c29f1229 0x10540c9465f8d52) (w 0x10540c985708d03 0x15c46c781088ae3 0x114c28580f30c72 0x114c1a1863888a7)))))))) (q (q (q (q (q (q (q (w 0x118441043438a16 0x12402e44539c16 0x15c63098b4a8a17 0x172309c1d902a5) (w 0x10d42b846a98ffa 0x10d61a1883905ca 0x127c52a846112b5 0x1a346b088388ddb)) (q (w 0x10d41a1871199ea 0xe640128384886b 0x148a1c2c4d707a2 0x3ec1c243998156) (w 0x1af442f83cf0666 0xf4644c87f10baa 0x139c4ae83a31021 0xcc24c84d9183a))) (q (q (w 0xf441c684b10926 0x2dc05584770a8a 0x22342ea86250166 0x136440843a38fe2) (w 0xf3c2c88e6701f6 0x189467a86e510be 0x1fc444685d50d9e 0x283410c43d19132)) (q (w 0xff41e8884100ba 0xe8c27c87a10d96 0x2dc055827b08ee 0xe646868b790212) (w 0x86644685e905ca 0x17d21ccc66700b9 0x8621d1c5070a0a 0x20e421a80f301de)))) (q (q (q (w 0x74436342198686 0xb14578825f031e 0x22ec4ac868d0dca 0x39c712836b0c7e) (w 0xf463f8888d05ca 0xdc402e80411531 0x58419588ad0b3a 0x29dc5be845f019a)) (q (w 0x9ec1e8808706be 0x217a066c41501ea 0x92a066c0cd0d02 0x24c12f81d10746) (w 0x1b5c314818f0e7e 0x2de467a8b4b0c72 0xb9410c80cd0212 0xd0c079827b1072))) (q (q (w 0x1f43e340cd886a 0x1c4203ec57d097e 0xc2a066c343019a 0xffc34740f380ae) (w 0x2ac01984b082c3 0x92e3528c090433 0xa4644c829110f9 0x1834066c53d0199)) (q (w 0x19b44ee87e88617 0xf462a7892a8687 0xcf6370833d095d 0x28d21ffc1c302b1) (w 0x6f458c44359bae 0x20a44308e6305ca 0x117e2b283eb037b 0xffa187c22b061d))))) (q (q (q (q (w 0x20d468c820f055a 0x14ec2ca8b6d042e 0x214a1ffc1810a62 0xb9441641bd837a) (w 0x1a346d08b191c2a 0x117c0de8cf5132a 0x218412286f2837b 0x34341f586271052)) (q (w 0x20ea22fcbe50aca 0x135e41684af9c2a 0x21fc3f983d11049 0x116c4aa8cc087a3) (w 0x120404381310dca 0x127c67c89bd0212 0xb0226cc0bb1b66 0x2d2c11582270542))) (q (q (w 0x1f9c40b89bd1006 0x10d41e882e509b2 0xb9426c42c189ae 0x135c160885310c2) (w 0x6f618581bd08be 0x2182160c3eb1051 0x159416083eb0fba 0x38448c894e87a3)) (q (w 0x38625780bb0e4e 0xd4c1ad8b6d0c0d 0x1aaa22fc69b0c9e 0x384416887f05ca) (w 0x386066860d07a2 0xf4616083eb145d 0x39ea187c2a3061d 0x1844382815302a2)))) (q (q (q (w 0x76605a80a903b2 0x76450e8145099d 0x274c4c48137061e 0x1b9c34a864712aa) (w 0x120437886e50dd6 0x20ec414880f093e 0x766288882f0fc2 0x1d140848179103d)) (q (w 0x21c1728db3093e 0x3d401888251026 0x376452340318176 0x7640188e150903) (w 0x27c2018c60d07a2 0x331c41688730fce 0x6f40188853102e 0xe12018c0e1019a))) (q (q (w 0x183441d40e18d7a 0xd420dec2c11c2a 0x27f20ecc1bd1182 0x6f405d81d90dda) (w 0x161c09b861083b3 0x25741bc862509ba 0xb0441a85d50dea 0xe1641787e11052)) (q (w 0x1f020ecc1d90199 0xe6c364861d1022 0x260424d80210126 0x249c74c8a471256) (w 0x1b3c2a281bd0176 0x1ca465185d50db6 0x1f021cdc4050b52 0x1a8c40889c50662)))))) (q (q (q (q (q (w 0x126c01080930c3a 0x3a64523892b1302 0xe6c1c280bb124e 0x1b6c39481e91946) (w 0x10142ea85a90d9e 0xc406681d90212 0xf2c1a9860a83b3 0x2dc059846908da)) (q (w 0x15c411582270da6 0x2de4459859108be 0x1f9c306887f05ca 0x1bd44ae842710e6) (w 0x1dbc2a285d50d7a 0x1c64372868d0a8a 0x175436786bd19ea 0x183443f43318fce))) (q (q (w 0x22cc2988bc8870b 0xe6e172872d1bee 0xdf21c2c3850199 0xe121bec10908ca) (w 0x118419888790736 0x214c67a86f50d1a 0x76441688770aca 0x3320ecc0cd0062)) (q (w 0x17dc49541bd837a 0xb940b08af08663 0x2304111860d10c2 0x27ca0b0c33100ba) (w 0xfac2ea8a4712d6 0x12746d988910fe6 0x1e2a198c60d124e 0x5840848331024a)))) (q (q (q (w 0x5860ec80cd037a 0x5fc2ce800f1849 0x3ec070417f813e 0x17542b883330126) (w 0x21fc084897f05ca 0x20b42a2860d02fe 0x21cc429889d00ba 0x21fa070c8770fce)) (q (w 0x21cc416860d13ea 0x33407088790fce 0xc601881d902c2 0x386160860d09ad) (w 0x153a0b0c6ed10c1 0x133441288910fe6 0x18340b080bb1256 0x18344c841618176))) (q (q (w 0x4246d985d50c4a 0x11aa0b0c0e102c2 0x1af40438d650a9e 0x1bd42ea89f108c2) (w 0x21cc2b28853102e 0x33407081610fce 0x61465440318062 0x23842308b8682c3)) (q (w 0x17411187e90de2 0x5fe3f0882f1336 0x3d40bf8d8b06a1 0xcac488417f8582) (w 0x6f64a28d2107fe 0x88c72787e90e45 0x5fc41586f483b3 0x3954507417f8582))))) (q (q (q (q (w 0x2d3c457888b00ba 0x26da198c82909ee 0x32cc4c185e10026 0xba40de88db0b5e) (w 0x183441d88290302 0x6f606682c10662 0x6f402e8d8b03b1 0xcc441a860d1076)) (q (w 0x20bc3f082c102fe 0x5fe01880cd01ea 0x165444883430e45 0x6f6020822315b6) (w 0x76629883eb06a2 0x582174c033092d 0x766185817f03b2 0x1fcc418822b0ca1))) (q (q (w 0xb9416f82e10576 0x15141858b19146a 0x1c64346817f0a22 0x26542d4872919ea) (w 0xdd41d385508577 0xb9415e86df1142 0x2d7c51a846308ca 0x11dc30689f31632)) (q (w 0x33d438c86e50d1a 0xaec0848995015a 0x3340ec85c90e16 0x209a0ecc17f0062) (w 0x27f215dc4a50b7a 0x33d43468b1905ca 0x7660bf80cd03b2 0x237c34280130b8d)))) (q (q (q (w 0x23441744331830a 0x395411789b90b5e 0x32cc12881590836 0xba629d85e11a32) (w 0xba44db800f1409 0x3432174c3310302 0x88c0de85030686 0xba402e804107d6)) (q (w 0x5fc0ec80cd0616 0x27d443042e98062 0x216c42a87e30c1a 0x5fc0ec833105d2) (w 0x3ec2b8417f819a 0x220444d82e5078e 0x7662d48a690cae 0xdf2174c81107cd))) (q (q (w 0x1af43678a691336 0x16a402e84270dca 0x257437a8cf50baa 0x11dc41982c109d6) (w 0x266c316805c8663 0xd0e018817f0662 0x175435e875f097d 0xdf66cb89c486eb)) (q (w 0xfac51a883d110d 0xccc67a87190dca 0x16441d182e8870b 0xf430e838505ca) (w 0x1b941998ba306ea 0x17543678cf50e7e 0x16a4534865706fa 0x11dc19883430212))))))) (q (w 0x12fa198c17f0062 0x22431c43439bde 0xb7c170831902a6 0x267c3c5803b0552) (w 0x266c02e87671bf6 0x33d434687e310aa 0x899052 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312449737668424247267662166745110),(1,14161666199),(2,4612167953618517098513),(3,1135009922716500082),(4,986406528108871734),(5,109407246106646),(12,12215115830),(13,1277980),(20,450409994475814941),(21,623992508823287644078219903008),(23,1049437680969285774),(24,981897980946939935),(26,8154429270511809306781),(27,74961001586313288967913504),(34,23575750736072334194630666),(35,87421510402193),(39,745505),(40,113809185431598),(46,1425454),(47,1121499123901980838),(48,932333094467485729),(49,12148154512),(50,16711803063),(51,118210050777247),(54,842273747042017394),(55,69520835506133846121111594),(56,3925385788800751343889395161376254756064059415),(57,995415378846400626),(58,1121524412870746278),(62,122514779394514645811241173380281888104470),(64,102816686727282),(65,2914837791066583990303),(68,532376483435436688988036136991),(70,3800277003004343951382),(80,14228750536),(82,581898317464849825274986209434),(83,1842004685469507611),(84,14020966716625668972576),(87,247615816508504847537469120541),(88,6899906540717217112215),(94,1824007880823816219),(95,6369444173129812637842476311650351),(96,16980066362),(97,27202970916779489044348938),(102,16644522015),(105,1117006519592149162),(107,1139531116678127770),(108,8670987648570161209459),(109,56523849355593576647745559),(110,7870322672225898957079418149060642),(111,788225053955506321),(112,9187460446688303857696),(113,1441245343005392928),(114,3758350353),(115,1288047087694594070),(116,12415631392),(117,3689560502618242146321),(118,544750443698991235197847158899),(119,136354945515551),(121,118211393020079),(123,8080367521303252688919),(124,14832836817),(126,1288047087694561294),(127,1288047087694594062),(128,136901748514988),(129,856757880895007686586643243027),(130,113808983597131),(131,71032915284528045936205938),(132,1753174),(133,101167352111263),(140,117661637238967),(141,136354072338461),(142,265742616732360733),(143,10604478497),(144,827014676889565655717609332750),(145,55497297295264351977437296352259489815),(146,50033617788953),(147,61484056442545548688442607980019204146),(148,977399330868158510),(150,579412159892778200177200848918),(151,16644276257),(152,119309226369078),(153,986405979695562867),(154,1067473522573025395),(155,10551947481160811274251),(156,9335038901779036323954),(157,981902929555538035),(161,8080493622094966546455),(162,8671010108833265868823),(168,1657522581810946093),(169,14905419600110310195234),(170,95667175751712),(172,12081004712),(174,136903762043084),(175,2129905574750980839403272060272671),(176,127558852731063),(179,255045873156951779398740230154),(182,1657393389530579023),(183,30829305680793253087166474),(184,8080070268882895757334),(188,1058472920454709362),(189,166029410254883),(190,193519952724000),(191,8523323605843913736223),(198,472934040799199271),(200,120410952818802),(201,118211594543287),(203,127006882013353),(204,15503999127),(205,1117019716349255887),(208,69823841746828046554751146),(209,15089702383366273490966),(210,136350046224417),(211,16644907145),(212,136351656042528),(216,13356005718149585920045),(221,10994520702001000833034),(222,623953214822976507510538895391),(223,10994736881380184383498),(224,102815948431406),(230,76170370343979360073662511),(236,41875347274550575077606069557426118671),(237,1058466323385409711),(239,136354945843246),(240,7600454922966447415318),(241,6491148554827686996450446789574682),(242,1058470170803470504),(244,1666451723256750181),(246,136353266991136),(247,9298217483319410770074),(248,9298217483318403924109),(250,118211392749710),(254,24696889392),(258,981904030208155763),(262,792727002435403815),(265,833264898855452814),(268,1058466322847064079),(272,3813583975953095399874167421898407295639011343),(274,118211392954527),(276,156546505979483799592708013790430352367626),(281,193520221224992),(282,139103053611165),(283,15975272211790069760031),(286,1040449725315334286),(292,11289668611578937106450),(293,708172734943746073946409402399),(294,4206118886174890352650),(295,8634062633025789968498),(296,100617462112370),(297,102816485367922),(298,102816619585650),(299,986403230916870298),(300,100067639189619),(301,986402131404865678),(306,202318528995345),(307,6174474257),(309,115461137539186),(310,102816619552927),(311,9298140915529950658592),(312,8338914727845095194738),(313,68725651234848),(314,136354945687598),(315,1139531115805270173),(316,127558852731055),(323,1950089428668399638),(326,396360201676382240),(327,1121499123834839191),(328,846825948758500336892750979094),(329,69823362131476081516896302),(330,11409670193),(331,19109822904841900322993826641530314778),(332,1135036313882026191),(344,9297870640721590616094),(345,842273747646120104),(346,120410080493651),(347,129207784546347),(349,309520375144770344676802043938),(352,113262180573242),(355,61147023372256888549072250156943163424),(356,71032915316054894205812850),(358,136351656050720),(359,851283145722814619),(371,2176968032515577339926),(372,67792960517181003908560911346530779167),(373,12415533088),(379,1139535512979595432),(380,118208171557009),(383,12282290222),(384,136351992635535),(388,37783175023969513712836634),(389,16980066335),(391,175925551767584),(392,569514684466311547505743290383),(393,1058448727105191982),(394,118211392749583),(395,118211392823446),(397,932332544577454225),(400,69823399137573463825432678),(402,24696946705),(403,6899906535768945041562),(404,136901748514997),(408,62266542723170781479829535),(410,1468220762757857351),(411,1117005960439922719),(412,968374535870193809),(413,76472638732920062094139546),(414,8275530155530470405597851094843406),(416,1040449725651321031),(417,7600450414419017719822),(418,1040418382992457758),(424,968376186747904046),(428,9298212942333501833246),(430,981897974370271261),(431,986406526230118514),(432,52895744001403356337938458),(433,136903627808882),(434,1058466323519627465),(435,986399382491603098),(436,6936818041063652671602),(437,18136064199188913963876374),(438,69823841881953629843873951),(439,11812397102),(442,391856600438267918),(445,1017933926738837618),(447,479173073694522138952706270993588471193627),(448,113261912195126),(449,17614299410440977953203345825040949275),(456,8634062632476034154611),(460,101167351906350),(461,792356888744470835226753851424),(462,2211005499581924213504224828604426),(463,927827291051130908),(464,65890700316498841330507798),(465,208915598712892),(466,1441184319908610073),(468,127008761307311),(469,113813212414094),(470,121510666289355),(471,166029410222094),(472,138548129792049),(474,11806956639301738651680),(475,106394770266964405961097232),(477,8080516178031825715357),(478,51509958094007308731010578846201298954),(483,2535548814761367306961288754880534),(486,1504246261309063182),(487,5030607096387571513239377558102038),(489,8523413676186657874035),(491,6752305564330484818070),(494,8670956116774760177821),(498,711647909720096798),(500,1585314902959194137),(502,968317352741691409),(507,175934545469472),(508,1630431714076123171),(509,309519468192151197979343462434),(512,284756435391235138336973930506),(513,2028453909628634261218054658916386),(515,7600878292668978028559),(517,12470404365078758055954),(518,37783138202546107224178720),(520,118211795902578),(521,1121520566727778418),(522,120410953375858),(524,7932942225992777457819),(526,7933054828629254611086),(528,12765561280206480253002),(533,16644292641),(534,11806627855084101566494),(535,12987642854858415595552),(536,1504313881341321286),(537,940943845724080294949532033122),(538,827471),(539,9335110971468507898056),(540,1058472918575366190),(541,11807051182453622693920),(542,8670987648569691291822),(545,1761313),(546,421967084667289578646179748031015021772834),(548,7140255032426715748167334367002711),(549,623987673119585815857245446166),(550,8276094731445308154164325199904790),(551,1540278906820018198),(552,1585335794150318160),(553,12987494234415069519904),(554,1040455773166665935),(556,8782565635006407006921444039057430),(559,534985032062155693550524029840168015487052),(564,58488567363348641111710952743778910233),(568,563013182521401386),(569,14564376781),(570,102816619053134),(572,968389379277144214),(574,3724613747799608054975243769990684050920300571),(575,1558296054712647754),(576,76166901838111923350274079),(577,193520221225040),(578,1121525514999652527),(579,1067469673812541582),(580,55497419007054343473973257905663180870),(581,1116995523670524058),(586,986403780672307293),(593,1032495794575179479080858001434),(595,1837523629790265373),(597,936862531476611143),(600,1058466322848104590),(601,581898015011997952938223976562),(602,4125806660891960694058131874778857705832775714),(603,247724370401951767),(605,1135026962529181728),(606,50583642456090),(607,17594266599438),(608,14508844000472858901004302),(609,247724369865023502),(610,193519952330769),(611,127005338452127),(612,109417084888092659004588074),(613,1540278906819895321),(616,579418204928276658377718153248),(617,12765628834750780792858),(618,1585335794418319377),(619,9298140900128331350048),(621,76170370253894177144438814),(622,117269752556261899925921871),(623,7261870192064704909931283600498710),(624,355810211233259546),(625,6368924221690545846916723656425482),(626,68722698223645),(627,6174736416),(628,414379548256632864),(629,7600896259788017762335),(632,194620672491619),(633,194621209362531),(634,194621209395299),(635,129208120270962),(636,15705358563),(637,15436898419),(638,15705333875),(639,1040451924875731058),(644,76473229046743719797670030),(645,9731956782),(646,127008090284239),(647,1121523315238363340),(649,50033148035101),(650,1040449723436286066),(652,68457574507641892452781292502227615754),(654,4243233078741328805926),(659,6714970653592272502815),(661,916146359274931756155043266610),(667,1621353597059530792),(671,481935193277063238),(672,15052993574142812094489),(673,136355079848104),(675,4612136397083970347034),(677,25841274978329),(679,247611886318976961277103169551),(682,788217906391629969),(684,130305953980587),(690,119860592590929),(696,6751778579393078878234),(699,37480722275694266527842348),(700,282276625233717865230715060255),(702,30790016974870),(703,8744810645413869043827),(704,138554371817644),(705,13355924648407215857675),(706,138554371571884),(707,409868250168680467),(710,68723436412945),(711,36225803781362843976263949142540419103),(712,1585335793613381664),(715,8338910223695779127410),(716,1558357079889764378),(717,1134957139782271000),(719,573056111261534617207921430499201758068770),(722,63779392602162),(724,420),(725,134705409581170),(726,134704335839346),(727,124808731189362),(728,134155586912370),(729,134155586650226),(730,61479127524810860449049741262502297618),(731,788217356501598353),(735,1675403390463148084),(736,112443752373284640605503538),(737,117661570121786),(738,3691380761),(740,416),(741,517972787999858726),(742,76473265944736565080514675),(743,1135041810500321395),(744,517972787932479526),(746,428),(747,136351657107488),(748,1117021915707818015),(749,16644751449),(750,1414163272303001611),(753,1058472920455176306),(754,113811266068649),(757,2150183024433192946639856491315210),(759,18136064266755552825303066),(761,7707625168855826912316079257256008),(764,18438295717155610491609113),(765,9298212968724599095344),(767,9334903784442890092658),(768,424),(770,1139532214310420634),(771,827043686533867342118183862342),(773,123624987840968476691021842),(776,213857293451274),(777,247615512838131851835461591067),(778,179772432990218),(779,218255339962378),(780,14315123789751604543522),(781,222653386473482),(782,224852409729034),(783,15089887040847405711394),(784,3449143),(785,129207784546474),(786,3514655),(787,3547451),(788,32989308600346),(789,3186959),(791,129205167054999),(792,71032472517629884062892174),(793,1058459725644292241),(794,102816485294234),(795,1139531114798727325),(796,17594266632214),(797,8357263911403962489591339656953888),(798,175925618925600),(800,34758831188952051725107226),(802,74955503988154381854113816),(803,3547423),(804,193519952322577),(805,14647165183078376472610),(806,14794739135668052885538),(808,503638508409663170661393010583121042931746),(809,986406529787338927),(810,55497297285360226941985524556241297431),(811,1612415116274950179),(812,10551893412126692425739),(813,3186987),(815,118211392749614),(816,3350827),(817,1504253408134668358),(818,411078048925822023393198867443441444667426),(820,463901001343385614),(821,9298086797557765627936),(822,3547439),(823,3186995),(824,76169926960018225027604495),(826,3383607),(827,1121523314097201198),(828,9298217483321558515866),(829,3547447),(831,3350841),(833,11437373169657520209951),(835,15503999119),(836,126458199326809),(837,136355885244595),(842,3547457),(843,1526775254897754184),(844,118211460325521),(846,747805852612901954708832616486),(847,3318087),(848,1824012830304206920),(849,1837523629186318408),(850,10551929453568162258970),(851,1396207697397170198),(852,113811735838766),(854,1072111387911765720222245584913),(855,9298212975317508284491),(856,409845160357314579),(858,76170997623369657875005612),(859,1058466873409683661),(860,481941791085092943),(861,1121523315976626377),(862,3514703),(864,38219483505852614703060040131673325599),(865,68724778598429),(866,990912324880449622),(870,47525012598428574313958704545582546975),(871,3514711),(874,118761685827751),(875,32989308665882),(876,9334894775044209459368),(877,3514715),(878,1135024764311175200),(881,1441184320109936669),(886,7932662951678455308314),(887,130872971697813208642543630),(890,5906235424),(892,113811735707807),(893,1053945129088696474),(894,129208120172658),(895,1504258906229694538),(896,68723436568618),(897,10604380193),(899,247605539200129040543652315146),(900,3383659),(901,3416427),(902,3481963),(903,136901748514985),(905,164379270201354),(907,4026990623),(909,6368961373795883984928796530057262),(910,1612398074918617126),(911,68726658039856),(912,8782565638935489725668479102959648),(914,4612203964823819771929),(916,3449203),(917,136127403725285994049282505562781470867474),(918,68726658236496),(920,120906233110587044828446770),(923,486432744248049696),(924,103915862737067),(925,113811266068646),(926,12618090910408098897945),(928,63779392733266),(929,32038231518424479794610186),(931,13356005718149586182223),(932,127005405601937),(933,83016886444082),(934,1441182120482701337),(935,1139531114798792861),(936,166029410254886),(937,10994750418568285085706),(938,1288059732078305294),(939,32342455257719094366240786),(941,100948589850123809736286222),(943,12322816897838418681870),(944,1747451636638908488),(947,3689560502618242146318),(949,41874860328361451500134634384653664288),(951,3925396716716939080327383437443261832722907167),(952,1012672735015357640706493792288),(953,37782953631507184999530530),(955,309519770349819125342000234528),(961,2140029502325308669962),(964,1824026575273435208),(966,1017928977057505394),(969,50180385232885341968731617219062284306),(972,1837537374155546696),(975,9297870667658014490654),(976,1017933926604423282),(977,11806974655894640771104),(980,14942074387581001416719),(982,97024377391581003019190294),(984,14351814606019314769930),(985,30225322453892447099748362),(988,1751932692922097691),(990,30225064149929771279728650),(1000,1121520566459342962),(1003,87421509443607),(1010,9187460451637516640371),(1015,8782530964222715566986650928168974),(1018,522480784801194034),(1020,16616546745664767841152858179516882954),(1021,1121520564580032626),(1023,68727262249052),(1024,75263971167721363864731762),(1026,68726658187306),(1028,1139547610090455154),(1029,30226429398166602210934808),(1030,8375664079363223412878),(1032,1837523629521952844),(1034,129208187412594),(1037,8782565635006407011434389515264029),(1040,120411020517490),(1043,3689727161644320432162),(1045,117660227149882),(1051,1099002568590942322),(1054,1010265461218737063577163915293),(1055,37782621630646255477915682),(1057,138542424866851),(1060,136349106012192),(1061,788217355561451536),(1062,96723363439837989776392222),(1063,12987327562194717425696),(1067,14026506272),(1070,846779546565165170),(1073,136353267023904),(1074,842274297670320242),(1075,1121511768487010418),(1076,102265185058849),(1078,391843406298734606),(1080,138552827412569),(1082,711647912136015902),(1085,986407080079573106),(1089,7896026205543435853850),(1092,990912328974418034),(1095,30226244885683268952932362),(1097,7342497225312352008643822783447050),(1099,1017933376915914866),(1102,3689704624953277808671),(1105,119861197004915),(1106,981902930159517811),(1108,127007486197806),(1109,7383589410300383433029353218596896),(1110,990912328974811250),(1112,183623744045126),(1113,1441220604195176480),(1114,1053944578527313966),(1115,113813011112078),(1116,16644177969),(1118,842273747041992818),(1119,4026925088),(1122,1058459725644046478),(1123,932357836364963985),(1124,1360130521329647633),(1125,2066251526631850197006),(1126,12684034080),(1127,138549069316129),(1128,13825605713),(1129,481918149437308975),(1130,6936818044912748806259),(1131,14497276047),(1132,4243016879570600337430),(1133,8080619703639388446734),(1134,3383599),(1135,1058473471284396146),(1137,8486484160886587252763),(1138,68723436544032),(1139,1396198901304148006),(1140,3246987262537337356310),(1141,1058448728716075162),(1142,563008783400951850),(1143,517972787932512298),(1144,26391433527334),(1145,126453501706321),(1146,86871082934302),(1147,3481959),(1148,117661569327182),(1149,7505070978810781986970028349177906),(1150,842273197286178931),(1151,2029358041783033077782),(1152,31738066301526758991953954),(1154,1058466873409683663),(1155,70730646661362233630933022),(1156,102816619290738),(1157,1020173817310049494199494262816),(1158,874015892652067958760598134798),(1161,118208171581585),(1163,2515288693821595256373964144181282),(1165,950373332574011551),(1166,124806650757288),(1167,109413957820530),(1168,1058448728514674830),(1169,309515236398254119927551426594),(1170,11142297321521979711530),(1172,1657381842778980369),(1174,2535548816574497763955100742844441),(1175,8523287577596651708530),(1176,11142315338119512449038),(1177,127558852591791),(1178,968374535870169230),(1179,1441220604195176496),(1180,1558314196654440474),(1181,463901001410535438),(1183,32039412254177977467813898),(1184,355810211233259542),(1185,76169189527141825707958298),(1186,1044962122311065775),(1187,968390482211733654),(1188,932341340871843994),(1189,3514721),(1190,8670811988390866919538),(1191,4612095889977903546400),(1192,3481935),(1193,255041945181199821217651351566),(1194,3383643),(1196,3416379),(1198,6174670880),(1199,58830448975883),(1200,1040449725382910154),(1201,93695994163116321102151711),(1202,1139531116141191322),(1203,3481903),(1204,2213825487468333629454),(1206,8486466093160757583943),(1207,128649974718551),(1208,1058449279075868826),(1209,12617969311018801094687),(1210,842268248410013742),(1211,119852807692343),(1212,1058448728111824942),(1213,1950152650922614810),(1214,3449175),(1215,4665493985154719288114523450630166),(1216,50032946708506),(1218,562982392705581081),(1219,124523122911914651120058400),(1220,3416445),(1221,932341891634380959),(1222,708172733762614003680923615263),(1223,479134189820521082345635279412354424627210),(1225,102258474164279),(1227,16980033593),(1228,986391133402873998),(1230,70730646877534465519370282),(1231,4026916896),(1232,932341340804694166),(1233,70730646787462470421659686),(1234,13577515286163439878174),(1235,4665494005708967104870681561120800),(1236,3383631),(1238,3416411),(1239,911156513674562002119505051682),(1241,7261682063565781206096727329161263),(1242,183623744045070),(1245,138550948626493),(1246,517946946456313882),(1247,109412078534798),(1248,68727262240860),(1249,14630469665),(1250,1035941170838700064),(1251,8633787858466026315806),(1252,100954456576844269422960727),(1253,1135011021960126620),(1254,927843783725760544),(1255,981902930159788147),(1257,3481969),(1258,138554371612844),(1259,37783175091530654948974624),(1260,127007553347726),(1261,68725382578205),(1263,1053962173465280654),(1265,1053962723422486682),(1266,4243233054552609906714),(1267,8486484158686758821927),(1268,1121523315976298665),(1269,1950076232918024206),(1270,102816753819802),(1271,470998320466051795553780915749505871372314),(1272,247611886318976961277103169558),(1273,5906227232),(1274,37783138202546107157069856),(1275,76170370127775239931953182),(1276,9298140884733759062046),(1277,6862832853051513225232),(1279,6973639401789924311054),(1280,9150639029331210911831),(1281,1117021357025607722),(1282,1053944579131490446),(1283,1135009372893020214),(1284,16643465271),(1285,11031603344631304355874),(1288,9298086841544740175902),(1289,11812593834),(1290,1022603762376443580140264611857),(1291,990912328639144095),(1292,70729023455975085982531616),(1293,145657470278598398939005237911994838999050),(1295,111829918476946136319320103),(1296,13208332681418425950255),(1297,33),(1298,1058466322848465038),(1299,262473513392659557448776220682),(1300,8375664084311025746090),(1301,59485062437019639940397353020015870024),(1302,747790745615525795312550936623),(1304,96218408665131),(1305,4243016879569996300310),(1306,24696889423),(1307,127008090218582),(1308,16979836958),(1311,2029367053930090143766),(1314,126450682765367),(1317,96218677321870),(1319,8634058125027579388063),(1322,68725584363552),(1324,13208337187768711716937),(1326,1711436585058926652),(1329,113810661957786),(1331,1657393389530382384),(1332,3449191),(1334,968389380955103382),(1337,936862535503962271),(1338,118761685573782),(1340,120410617782426),(1344,932356186829086879),(1347,11437499272096421175334),(1349,247615514129579597174357114890),(1351,1035858154019414040),(1352,1035859254067978279),(1353,1139539913509036205),(1359,138548934844507),(1360,6715263390866586460175),(1367,109413152407694),(1369,68725584314442),(1372,1441220603993653277),(1373,127558852665510),(1376,1630371791766306890),(1380,12765628834200219279389),(1381,96768432914478),(1383,1040449725517127830),(1384,15089999657227509891106),(1388,1139539913509298381),(1395,202317388111945),(1398,986376289995956366),(1399,986375740105826446),(1400,1441220604195110944),(1403,117659959279639),(1406,96768164479022),(1407,10551893412126692392977),(1409,175938503934007),(1410,824256598410469415),(1411,8523382168583667310797),(1413,1058472916629209118),(1417,87421510402081),(1418,16980033590),(1421,226504563097632),(1422,14497276114),(1424,118761685901495),(1425,1441288232414609440),(1426,1058460275534569670),(1427,118211594543306),(1429,1585317101915709472),(1430,176477790994464),(1440,202317387915311),(1443,936862535235526815),(1445,4026990624),(1446,1277985),(1452,1135036313881903306),(1455,193520221151264),(1457,65889777844154731103141898),(1460,100616052662414),(1465,3246987262537337356302),(1468,68723436552224),(1469,468418345470132256),(1479,8670987648019868377263),(1482,936862535504150543),(1484,1378133375638200343),(1488,104580127104908851625443387),(1489,12618090908207934595091),(1490,1630361895557636173),(1492,112443752373284640605765714),(1499,127008090284182),(1502,8486430102296889712670),(1504,3758489632),(1506,1121530463204868153),(1510,12987642854850228256800),(1511,127008090284191),(1513,8670987640872774353070),(1515,12214255649),(1516,118209245339802),(1517,130872972157180921396854798),(1522,113261912137782),(1523,130307833036971),(1526,129758144053347),(1527,1062978719843696715),(1528,136901412487222),(1531,130306826453197),(1533,32989040082969),(1535,76473708738656327737770163),(1536,119857237147681),(1538,287),(1539,1842027226665984034),(1540,10551929453568162258958),(1542,114363101986891),(1543,113810125045910),(1544,1040428282691272873),(1545,837769590141607959),(1550,68726725247035),(1551,9297978718315480530976),(1556,11878760480),(1560,481917599077490714),(1561,986391685037899935),(1562,138553096110173),(1563,8634112154473641828406),(1567,91819959640206),(1568,1053929182612791326),(1570,127008761053359),(1571,96768768680081),(1572,6899893027718170812446),(1577,86865244250142),(1578,100066161795102),(1579,6174736409),(1580,1294369),(1583,1135026963468754974),(1585,8634112156672665083962),(1587,1053962173465305230),(1589,7600878300365559554063),(1590,118209782366383),(1592,120410617364573),(1593,13208386729564038815782),(1595,7464540823129261119710281981100076),(1596,96768767614991),(1597,9298194954321929101383),(1598,12349530255),(1599,4612167954170353516576),(1601,936862535235526801),(1602,8707921672960638042284),(1603,114363102257303),(1604,1135036313881641130),(1606,13355924648408021327914),(1611,7859263338288086687922),(1613,990912328102273181),(1617,203417369329699),(1618,113811198918822),(1619,136899801874462),(1621,127008761372847),(1622,1062978719843836079),(1623,1135036313881764015),(1624,120410617364555),(1628,842268247806033966),(1630,129207314809039),(1631,11437499272096421175318),(1633,1711436585058926621),(1635,981884780364947479),(1636,8486430115490425069607),(1637,1035883993079472151),(1638,118761685925911),(1639,8485749997727039873047),(1641,1441220603389673501),(1643,1117019163639275559),(1647,10671570977),(1648,175925887361056),(1649,1441184869798633497),(1651,11437373171306787553299),(1656,1135007169977245719),(1658,413),(1659,623987673857896962906264961040),(1662,1117019716348993711),(1664,12482723873),(1666,102815075917981),(1669,9298140884735168348190),(1670,432),(1677,108211921663782136115421222),(1679,1612345298024603689),(1682,129206173704365),(1683,11585037196439035723823),(1684,6369414462570566893675908771987500),(1685,111829881547431942942285874),(1687,517964540790104090),(1688,1135020366264647741),(1690,12765664862997775466522),(1692,1117021358166696035),(1697,896344759403038889784344436766),(1699,16644489273),(1700,113260301500449),(1701,138546787065911),(1704,936862535234707471),(1706,127008761258153),(1710,1135026962529230864),(1711,414374600185864224),(1714,8043744286519219970071),(1715,1468229559589126215),(1716,12765664863547799822362),(1724,117661569327185),(1726,123616354661145993307029538),(1727,111829881506892948957519927),(1728,1135035763588415581),(1730,108203104088588605979025455),(1731,1117021362930966571),(1732,708177872841491411418101317646),(1737,1135020366264770638),(1738,136354274590752),(1739,126450683027543),(1740,1135035762783133774),(1742,114857251076358489888112700),(1744,9298140900131283918875),(1746,1139531116342124698),(1748,120410617757789),(1749,202317388120111),(1756,108861315989585),(1757,128657222615129),(1759,100616052662417),(1762,1179681),(1763,109412029908202684592807978),(1764,128652524994609),(1770,8458388797232750554108603306311706),(1774,113260301525022),(1775,119856431841313),(1776,119857371365409),(1777,6979977264),(1779,15704342561),(1780,175925887434799),(1782,228704593240096),(1784,8486322008206566809616),(1785,1040450275608232111),(1787,68727262240828),(1788,391843406298734618),(1789,3758481440),(1790,199018785882147),(1791,68726658138172),(1792,1585335794418778144),(1793,1445673074652561430),(1795,58830449360938),(1796,193520220766225),(1797,193519952715808),(1798,127007485976746),(1800,486447589735653418),(1801,1116992768984735767),(1802,68725584298016),(1806,34759975013199154105229334),(1807,68724845707293),(1811,517946396431958042),(1816,1139531115805499549),(1817,986407080080007323),(1818,1058466322848489614),(1821,11141234737),(1823,100954604150796859099545614),(1824,12683968544),(1825,68726658031664),(1827,126454441230369),(1828,111230473617514606793392158),(1830,8080367507011749019670),(1831,1657393389530382383),(1838,15089887043596923052066),(1839,86871082672158),(1840,4026794001),(1841,1135026966689980494),(1842,113254932602928),(1846,13577938674013013082160),(1848,1058455326389821582),(1849,1035883995227152407),(1850,8486322015906839584791),(1851,95667175784480),(1854,52174349017582079009859655311515041832),(1855,202317387915281),(1856,202317387923503),(1858,16644177953),(1859,1116981228944457744),(1860,1053962173465026702),(1861,8634058125026035843231),(1862,91277847448039477437923375),(1864,14905446625006609326090),(1865,47834259308566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539051 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c405b80b30089 0xc2c43082e50b1a 0x20a43f181f30686 0x22619880890212) (w 0x1743b3860d0ce1 0x215441487e30112 0x114c044c0cd0662 0xaa667a86e50062)) (q (w 0x198c049860b1021 0x403889f28633 0x20bc41982c10666 0x175435e8cf50dca) (w 0x1c62d48a690cae 0x76419983190001 0x27cc5af8a350c1a 0x195c038837507d6))) (q (q (w 0x1af453482a90212 0x17542d486e50e32 0x2240bf847719ea 0x8420bfc0cd0062) (w 0xa7c39081ab18fa 0x22cc10b822700ba 0x21841728b7911ca 0x33d4686868d0616)) (q (w 0x2240bf88551052 0x1f431c408984f6 0x10041f1883c80fb 0x3a4c01e82210c3a) (w 0x302435284651746 0x203c3608333012e 0x20bc3f088331052 0x189467a86e501ea)))) (q (q (q (w 0x17020bfc5d50d9e 0xa8439a872b0a02 0x1a0c0d180b30316 0x91404b86a512c6) (w 0x1ca431085d50c4a 0x1ddc45041a38b52 0x1c0444d41d9910a 0x2184392878a8423)) (q (w 0xb941d183c68443 0x33d439f80970346 0x29c32c861c8347 0xccc2c888111746) (w 0x207440c88250d82 0x1b9407a86570346 0x1754367862519ea 0x22fa154c5a914d2))) (q (q (w 0xc6667a87190c76 0xcc61168a15130d 0x18942a780a701fd 0x109c19e40a78baa) (w 0x27cc5af854f014e 0x47467a86e5086a 0x28429c8278814f 0x1bc4056897a823b)) (q (w 0xee45af87a50ac6 0xd64098499006a 0x440248a3106d5 0x124c0558bb7010e) (w 0x103c08e838b006a 0x1d8c41282e5163a 0x1f7c0988be50662 0x13f4288880f1026))))) (q (q (q (q (w 0x25a41ad818c8023 0x1040de822302be 0x32aa01ac2e5087e 0x2f9401a805d0022) (w 0x204c40787df104a 0x224288830b0062 0x85c3a44011819a 0x1d9418c803580ba)) (q (w 0x14443f082c109d6 0x2f14173404987da 0x116c22b80870a42 0x8cc1c58da8815b) (w 0xff4056846102ba 0x9142d185a70b72 0x16a43948cf50dca 0x20a2056c4fd09da))) (q (q (w 0x172024c0ad0092 0x12427580ad9956 0x12600880cd0062 0x275c08ec7f3014d) (w 0x57e23b8545086a 0x2274053839b03b1 0x10d41f58cf50d1a 0x1fb440287f2814f)) (q (w 0x29a0a7c14b029e 0x57c4f9814f08c2 0xc2c00884770092 0x20a2024c0cd0062) (w 0xc2c00880490442 0xf1c2c886548023 0x1f7c412838117ca 0x1b944098819101e)))) (q (q (q (w 0x1262ea86bd19ea 0xc6403e8e5d1021 0x20ec16086c30b22 0x33d4372882f0fc2) (w 0x5240d1407d812e 0x16a4310807d12c6 0x112053c09703c2 0x2cc172815f9cc2)) (q (w 0x1f8c4308671031b 0x1a9400e80a71052 0x175431280491812 0x11dc28880110212) (w 0x4618580890062 0xd3c36b80ab0149 0x207c155846d0482 0x89c33e86d308d2))) (q (q (w 0x63c1cd87a50932 0x2de42c884a508be 0x2f9417286c304e6 0x4c44128381140e) (w 0x204c40c880f0fbe 0x1c64372868d08ee 0x10fc2ea86bd19ea 0x22c573880a8347)) (q (w 0x2ac2ae86390ad2 0x1c6458e80a5091a 0x296230843f19ea 0x6f6213892d1015) (w 0x14cc39680a51069 0x126421381bd069e 0x16441878b5f0f4e 0x20ec4e682c10d86)))))) (q (q (q (q (q (w 0x1a3441787e11066 0x68c21f8cf50dca 0xe6c4eb40a589f6 0x474110ccf50d1a) (w 0xfac21a89f308c2 0x2960d18477014a 0x9cc5bc830f058d 0x20a43f1886113ae)) (q (w 0x68c052885910aa 0x29667a87190d1a 0x2184664801d0319 0x258c60486a50fc6) (w 0x4240bf80490552 0x16a43128621014a 0x33418580110baa 0x23a2008c0890062))) (q (q (w 0x1e1c53c808b0156 0xb04410846102ba 0x153a052c009082a 0x1c6446d814f146a) (w 0x13dc306841519ea 0x21844fa885a823b 0x29408e88550fc6 0x24138860d09ee)) (q (w 0x33400880890062 0x4243068048814b 0x153c0a588428093 0x25c25f807d146a) (w 0x113203eccf50e32 0xb9c5bc82731cba 0x215441487e310c2 0x1b94367860d00fa)))) (q (q (q (w 0x25c0b88cf50baa 0x144405281090092 0x334044803108ee 0x4240a180008093) (w 0x207440987df0012 0x5240b7400188ee 0x38042b2407d8316 0x166c66340a582fa)) (q (w 0x103c1a0411d88c2 0xa2a0a1c45b08ba 0x91465f80b300fa 0x5be58d881080fb) (w 0x1444286846f0641 0x1bc466389ea82ff 0x5f65b9817d0176 0x220a0c5c9311bcd))) (q (q (w 0x86c3d9418d8156 0xff424a41a3843e 0xaf41b885a714ba 0x30dc2388ac1057e) (w 0xf7a10dc0ab103a 0x14d43de421f955e 0x168c093807b04d2 0x1ca453482c50b4e)) (q (w 0x21c68686270b52 0x102c2548696824f 0xaf421283bd14ba 0x11c429585a70362) (w 0x188439f824509de 0x172438585a90e52 0x21cc3f380b3016e 0x1c642b58ae70176))))) (q (q (q (q (w 0x1bb444d40b399ea 0x474093423390ee 0x74c0dc85a30a0e 0x26f41228e2709de) (w 0x18e404585a90e52 0x49e1b888ee823b 0x52c00f81d30e85 0x6e64de8e270122)) (q (w 0x9064a08cc90515 0x215415f81a31249 0xcc258824110b2 0x2dc07b84bf1282) (w 0x19b42d486210156 0x24143c540f79a1a 0x105423084e70932 0x21c045810910f6))) (q (q (w 0x3dc27086390d4a 0x28207bc5d50c4a 0xa2a0d1ce350966 0x16a431084bf18f2) (w 0x38241aa84a68483 0x187406189a318e6 0x28141238163008a 0x1f844178477025a)) (q (w 0x16a45348cf50dca 0xcc631895f03e6 0xf044198835097e 0x20b403886c48187) (w 0x27cc5af837f0932 0x1b943f0882f1052 0x175435e862519ea 0x185419a40718156)))) (q (q (q (w 0x1d5a096c0970122 0x18841458247047e 0x97c12642a98b52 0x8fc3ab851c849b) (w 0x26cc1458535048e 0x203c419882f02d6 0x16a45348621106a 0xa2c126828884bf)) (q (w 0x3a42126c01d02d6 0x24ec01181d10c36 0xaf604880fb0cd2 0xf407f80251369) (w 0x39c12680fc804b 0x289201ec6470cf6 0x164284404b8096 0x281207ec38d1236))) (q (q (w 0x2aca126c059187e 0x135444d42bf880a 0x321a162c16b1be2 0xb1e02c8113085e) (w 0x20b43b284d51075 0x1d7426a87da8617 0xecc45643218f9a 0x1222198cb07070e)) (q (w 0xfac5af8333146a 0x27ca19ac46508c6 0xb0426b433d8bb6 0xd0e6ee8d0a8683) (w 0xd3e22983350211 0x1af42a285130236 0x2d7c1f58cf50e32 0x44a08dc5d51296))))))) (q (q (q (q (q (q (w 0x7b21b5c1990d0e 0x30d45af43758bb6 0x205a1bec5d51296 0x18c453943859c2a) (w 0x5fa1d3c38d00b2 0x29cc02e43b38fca 0xef627885a68773 0x21fa1e3cddd0de9)) (q (w 0x381a1e5c79d0e7a 0x1ca42d383fd1962 0x15a45f743d18b52 0xf9e047878687c7) (w 0x1720b9c17300b9 0x71c02e41c38386 0x15e02b805c838f 0x1720c1c18300b9))) (q (q (w 0x24cc02e417582ea 0x14e029805c87db 0x722107c20f00b9 0x7cc0e541c983e6) (w 0x85610a805c8397 0x1720c0c18100b9 0x82c02e404d809a 0x826104805c8417)) (q (w 0x17202cc05900b9 0x5dc02e4207840e 0x8c6118805c82ef 0x172117c22f00b9) (w 0x231c02e43ff9502 0x106e525805c8817 0x2f4a217c1f30e71 0x18cc02e443583e6)))) (q (q (q (w 0x11a6406805c88bf 0x172112c22500b9 0x304402e446b949e 0x11be509805c88db) (w 0x172244cb8f00b9 0x312402e448d9242 0x125e636805c892b 0x17224ec9a100b9)) (q (w 0x2d1c02e410b8216 0x12be643805c894f 0x172259c94500b9 0x33f402e44cd9452) (w 0x13660f98c84899f 0x10f2275cca500b9 0xda402e443d83e6 0x13c64f4805c86d3))) (q (q (w 0x172284c1f30df5 0x37cc02e45138e92 0x9e613c805c8a47 0x172295c55500b9) (w 0x23ac02e453d92e2 0x15564c5805c8a9f 0x1722b8c94900b9 0x2a4c02e459b995a)) (q (w 0x2c6058805c8b3b 0x1722e3ce0d00b9 0x194c02e42cf859e 0x17962f2805c8bc3) (w 0x1722fac1f31ced 0x39c402e45f7988e 0x186e4a6805c8c2b 0x1720aac1f302a9))))) (q (q (q (q (w 0x3a2c02e41f3988a 0xf5e1eb805c8c5b 0x1721e9c3d300b9 0x9b402e4631995e) (w 0x18ce39d805c84db 0x172317c62f00b9 0x122c02e41a18342 0xc06180805c8917)) (q (w 0x172069c0d300b9 0x2f6402e41db83b6 0xd861b0805c8c77 0x172017c02f00b9) (w 0x131c02e43a98752 0x19e033805c898f 0x172242c48500b9 0x37c02e4107820e))) (q (q (w 0x16de2db805c81bf 0x172109c21300b9 0x212c02e463f8d9a 0x30e061805c8c9f) (w 0x17207ec0fd00b9 0x320c02e42418482 0x936126805c8ca7 0x17210fc21f00b9)) (q (w 0x3cc02e42c7858e 0x1761d3805c81e7 0x1e1a1d3c4430211 0x195641684050996) (w 0x19662768d7f09ed 0x198e2308467146d 0x1f622dac5b50585 0x543194667819a)))) (q (q (q (w 0xee41ff80fd00d6 0x2b641c6843d00ba 0x85c57e405d89f6 0x2a1c5e0816301fb) (w 0x2824334cd0d0cf6 0x15a4192467180b2 0x6ac315855f0086 0x24ec49280dd003e)) (q (w 0x19c4111863d02d6 0x33d438c868d0782 0x22640278d0d0cda 0x20e43f8888d10fa) (w 0x13ec33380cd00ba 0x8b4026877880bb 0x15da2afcbc10cd2 0x378c2c982e10a66))) (q (q (w 0x157c33ec71b117e 0x6a40f6895d084e 0x2264446854504f6 0x33d438c885f07d6) (w 0x182a340cd0d0c4e 0xa441b98811012a 0xdc413b887d0892 0xe9c09786ff0666)) (q (w 0x1b9435e86cf0d02 0x226467a83eb0baa 0x20e43f8888d10be 0x1762f4866700ba) (w 0x8b4743836f0225 0x1645e086e3042e 0x288c5048cf50d1a 0x10a148c8390cce)))))) (q (q (q (q (q (w 0x18ac38a88ab064a 0xb840d980dd0c96 0x1a3438c8b1b0cda 0x24ec47882a30542) (w 0x37ec67a8d0d133e 0x1fc41e080cd0446 0xa4466b8a23111a 0x6ce13d88391132)) (q (w 0x176a148c2e30035 0xc963dd87791226 0x212429981dd0aed 0x16c11689291cfe) (w 0x1c6408d8427064a 0x151467a81ed12ba 0x6cc44c885f07d6 0x288c33385e900ba))) (q (q (w 0x17613d81a880b7 0x12c202dc05b0c1d 0x85208dc059018e 0x339c30841b382c6) (w 0xc960dc80fe83bb 0x20b423280b5131d 0x7401984b10742 0x1a9460480970156)) (q (w 0x1b943f0882f0f8a 0xf04686864719ea 0xf9c14444498212 0x2f0410b8afd02c6) (w 0x261a1f3cd0d0cf6 0x183402d45778e36 0x249400f85ea8c97 0x17ae3f088331276)))) (q (q (q (w 0x141e28385010b45 0x74c0df80790e25 0xa14144801f0296 0x5ac49d8925150e) (w 0xb7c0b286508d03 0x1fac12282e1150e 0x88c6f486811066 0x88c3408de88d0b)) (q (w 0x8b402687648d03 0x17aa1f3cbc107ce 0x88c4cf830f0542 0x33d4346882f1bf6) (w 0x7722f5cd0d0cda 0x6b4328861902d6 0xa842ee82c30296 0xe9c34283050546))) (q (q (w 0x209a0eec2450a0e 0x14426b841d083e 0xbb43b281db08be 0x1f8438b8bc101ca) (w 0x11244c9883b105e 0x39632587c50022 0x42411689130ec9 0x2ae41f38bc10f4e)) (q (w 0x264c20eccf50d1a 0x192c41d80e5083f 0x18643dc832481cb 0x2f0417381d705be) (w 0x141c68686470e2e 0x352c12285a90e52 0x1ddc3ed87f3061e 0x16a434687290a0e))))) (q (q (q (q (w 0x914325854519ea 0x1ddc6a541d781ca 0x1514173c0590cd2 0x1ca428381d70c96) (w 0xc9607282450b52 0x19a4116804d0ef5 0x2d7c213867d1782 0x226c43083eb13e6)) (q (w 0x1ca428383250eee 0x16a437287190c4e 0x192c2a28cf51a1a 0x3960eb80e5048a) (w 0x1fcc6c4803b0ff1 0x239418782e10fb6 0x191c67a868d19c2 0x23943ed41d79a1a))) (q (q (w 0x1a34472843a864b 0x17ac325844999ea 0xf8a072c0e50a8a 0x1c045598c1d0356) (w 0x101418480bb18be 0x91446783a71bc2 0xc261fe848e8177 0x15c41b0c0ab06c1)) (q (w 0x3921f1c11700b2 0x1a340ee40e59446 0x189c33d866d19ea 0x7762d487291a1a) (w 0x184437b84090779 0x18e21dec61f0c32 0x1f6c6c48da10372 0x191c39485070eee)))) (q (q (q (w 0x6e61228d0d0b52 0x37467385dd0c21 0x19a6548828a81bb 0x92e0ed824b0211) (w 0x108233ec5d50c4a 0xf6c2f9877306e2 0xf841f983f10152 0x14470a8a55093e)) (q (w 0x39433e830b105a 0x252c36d882f0fc2 0x1cfc325883b0baa 0x2a667a868d061e) (w 0x38435284530211 0x252c054882900e2 0x16c3e285d50c4a 0x92c3ed407181ca))) (q (q (w 0x12fa054cd0d0c8e 0x12a10cc5ef0432 0x8643e9842d0e3a 0xa8473e827d04fe) (w 0x2de445983a3031e 0xa6427680a905ca 0x33d439f868d0a8a 0x16a45348d0d0c4e)) (q (w 0x1f6c240887e8153 0x740af42198c96 0x22cc17284bf0bde 0x90c4fb8cf50d1a) (w 0xa8473e814d04fe 0x2de445983a3031e 0xf04054821905ca 0x1a34038864b0a8a)))))))) (q (q (q (q (q (q (q (w 0x34343138cf50e7e 0x57e1a789f28153 0x1b942a2889b10c2 0x175435e8cf50e32) (w 0x27c4022424b88ee 0x12fc39f83a30b1a 0x1a3445985ef016e 0x9fc0a682e519ea)) (q (w 0x189c1508e7d0486 0x22cc5bc818f1a1a 0x33d439f83a30d1a 0x1134084424385ca) (w 0x1f24603827308a6 0x39f40a6827f0486 0x22cc1d1818f0542 0x151412582e516f2))) (q (q (w 0x33d439f86e50d1a 0x17543678d0d0c4e 0x90e0188342831f 0x39432580a9031e) (w 0x301c226407180e2 0x1f14609803c8153 0x3434072827b1066 0x239410c418f80e2)) (q (w 0x1c40c7832501ee 0x1c6072864b04f6 0x22fc10b801515f9 0x16408d8a251376) (w 0x20cc0af882881ef 0x33d438c86e50a8a 0x46e23b85d50d7a 0x1bdc27a851b0f29)))) (q (q (q (w 0x15141fd8c070b12 0xb941d185a914d2 0x53413e8cf50e7e 0xe8c15182a11cfa) (w 0xb944c28b791166 0x151407b824b0236 0x1a3403880e50c96 0x34343138cf50e7e)) (q (w 0x192c20f883a81ef 0x50425d411b80e2 0xa4084801b058e 0x1fcc448887f044a) (w 0x298a0afccf50dca 0x2bf40d586290156 0xb945bc82170aaa 0x192c02c811b02be))) (q (q (w 0x357208dc0f700e2 0x1e7448985c5045a 0x2d7c4f98c3510e2 0x57e67a86e510c2) (w 0x13d428d8e1510ed 0x301c2c585890dee 0x2de42d48a6907f6 0x33d439f82e50746)) (q (w 0xa8473e814d04fa 0x2de445983a30546 0x46c070815f05ca 0x1a3439f862701ee) (w 0x192c2a28cf51a1a 0x16e03880e500b6 0x151402d84490bd5 0x134576405b8c96))))) (q (q (q (q (w 0x1c608b8dc5169a 0x16a027c04f10fd 0x141c173405b9446 0x3862d48729048a) (w 0x1b44152808f050d 0x20ec12283cb0f3a 0x1ca4283876a81cb 0x187a07bc2450b52)) (q (w 0xe9454382e102d2 0x1a342a082a517f6 0x141c686867b19ea 0x1e7412285a90e52) (w 0x17143ce411b90fe 0x17e4671414d96f2 0x1a343ed879d054a 0x26ec5fd416999ea))) (q (q (w 0x20e433887d8831f 0x1f6210cc05b0bb2 0x157a13fc05b0bb2 0x151442f87f10aee) (w 0x189c67a87d90a22 0x16a439485071a1a 0x176410c8839048a 0x524222421980b6)) (q (w 0x2a1c17082df0312 0x343433d8b4b1782 0x9142d487290a0e 0x1341b0852a8313) (w 0x9fc68081171d0a 0xb842cf42198432 0x267c2d482a30542 0x1fc44468dfb11ca)))) (q (q (q (w 0x86402d85110a8a 0x1fba13fc839048a 0x1b5c713830703f6 0x141c0a48b130156) (w 0x1ca40438095150e 0x34342d4857d0cf6 0x24da143c245074e 0x1a5433d8627017e)) (q (w 0x6b41de40bf85ca 0x1ca416185dd035b 0xc1415182a10c4e 0x9141438d0d0b52) (w 0xe9c41c87f1111a 0x14442a287d904fe 0x86610c805b0bb2 0x1f6a13fc0c706cd))) (q (q (w 0xb1e6868287017e 0x864173c4f703bd 0xd866fd830780b6 0xd9e1708917135d) (w 0x33d44cf87191636 0xa84111888d0fe2 0x151441c83610546 0x16c18385e90a22)) (q (w 0x20e447288a6860f 0x16c10c830705ce 0x76c00842199446 0xb9e306821883b7) (w 0x14443e280a71051 0x1942183c2e700b6 0xb840c487f30546 0x91428382c30eee)))))) (q (q (q (q (q (w 0x16c2888545060e 0x1ca4686862705ce 0x301c40843618b52 0x20a416083190b22) (w 0x1f84417883b139a 0x7ca1deccf50dca 0x2ac4dd85b70472 0xef41228e270586)) (q (w 0xa6423b851106c2 0x13c40ac825d0356 0x424173805b1912 0x97610c8d0d0c4e) (w 0x2b412e807118b1 0x16c173858509b2 0x36421a80ac84bb 0x2b602d825d0716))) (q (q (w 0x36622181db0f89 0x389c2d380ab0569 0x76e2d48729048a 0x1e1c06c82a50839) (w 0x6ac2ad81db1076 0x36622184ed05ce 0x115a12ec0110f89 0x16e41fe85e70a42)) (q (w 0x32fc2d185a7053e 0x343433d84ed048a 0xa5215ac5a90e52 0xb0412e831900a6) (w 0x36415a87e11052 0x143c22180ad0a22 0x8640ae8143010e 0x88c18c40d980b6)))) (q (q (q (w 0x1f8441482c106c3 0x21c06c82b50797 0x110c287815d0286 0x2b402d82190a22) (w 0x50e1c688a881b3 0x21a4183442180b6 0x1ddc05387da860f 0x16c288854501ee)) (q (w 0xc1c122850705ce 0x76a053c5a90e52 0x76e27681ab0ab6 0x111c01981b30515) (w 0x158c1b888b1136a 0x169c0538d4903b6 0x19ec23b8307048a 0x1ca42ea86bd1a1a))) (q (q (w 0x29e27684210b52 0x14441de82a107cd 0x131a0d9c2e700b6 0x29c03881b303b6) (w 0x158a053c05b0842 0xef61c681b38392 0x10021f3c0490649 0xcb474087bf0ae6)) (q (w 0x22c41f58041007e 0xf9c4678d49136a 0x169c283856306e2 0x16c183824503b6) (w 0x1c64276847705ce 0x1ca42ea86bd19ea 0x1104705403f8b52 0x33d4372866b1162))))) (q (q (q (q (w 0x9142d385d50d7a 0x16d2183c5a90e52 0xa1c18282a10546 0x16a43948d0d0c4e) (w 0x169c2048307048a 0x158c1b885c3048a 0x29c1de803f0392 0x13b417385a90e52)) (q (w 0x36401fc109015a 0x972053c2e70b0a 0xe2c45440d990d2 0x1e9a0e4c05b014e) (w 0x20a412e86c304fe 0x110c17381db1076 0x2b42b181c9007e 0xfe053838b063a))) (q (q (w 0x169c12284c704b9 0xff402d85a90e52 0x2fdc2ab8443160e 0x16c01f813513aa) (w 0x29c05684ed05ce 0x29c1c581b2807f 0x2d0441441b3807e 0x1c6439485a7048a)) (q (w 0x2c1c1fe8cf50b52 0x15a409a89d517ee 0xb9c02d803f0366 0xfe05380ad09da) (w 0x29e41d82bf1059 0x2b617385450371 0x386173854501c2 0xea432c83e31bc1)))) (q (q (q (w 0x16a4394805b01c2 0xfc2ea86cf0caa 0x86402d850f0212 0x57466682b481c3) (w 0x91427685a707fa 0x21fa09ac5a90e52 0x4d408484050eee 0x16c2a284ed0b4e)) (q (w 0x16a4394850705ce 0xb9c35a8219048a 0x384173803f0682 0x2ec32c8de0826b) (w 0x1a1c08840bb874e 0x15840d58e270156 0x19644e141b3871e 0x16a439480bb0366))) (q (q (w 0xb9c2c2803f00b6 0x4d468083a7022e 0x264c13340e181c2 0x20ec4168765093e) (w 0xcc1f0817c826b 0x14341d9896108c2 0x5f610c805b04f6 0x38422f80ad0269)) (q (w 0x179a0d9c2e7007e 0x18c0ce85cf08e6 0x14842928afd0472 0xecc1ff845f0aba) (w 0xe241918059090e 0xfc17382190366 0x117c6e2805b01c2 0x1fcc4c3419d81c2))))))) (q (q (q (q (q (q (w 0x1ca428387770e36 0x16a407b81890c4e 0x3de1228cf51a1a 0x16c28885450682) (w 0x1ca405d41b385ce 0xb9c02d80bb8b52 0x16dc05586d68373 0x21fc60082e51bbe)) (q (w 0x13c15b87008393 0x16a439481c90cb2 0x34040dc8245074e 0x16c070819d0366) (w 0x37ea027c03f05ce 0xa8425a40e19326 0x1fcc6fd899f061e 0x67647282450a0e))) (q (q (w 0x33d42d4868d0e52 0x38428885450373 0x21a20e4c2e700b6 0x2ee173805b0176) (w 0x4341ef80870015 0x34bc05380ab06e2 0x4fc24f840513f6 0x45c1e0883b105a)) (q (w 0x6b2005c0f5074e 0xa8c16185dd0296 0x141c16383050542 0x34342d486270e52) (w 0x2c086c245074e 0x15140e480bb01ea 0x2e173805b0a22 0x14442a2819d0681)))) (q (q (q (w 0x33d434682e700b6 0x67600585a90e52 0x1c1434e81650a6d 0x119440886a10cc2) (w 0x120c6f183730aea 0x88c24f8b4108a2 0x20b441482c1014e 0x7a407a810d1076)) (q (w 0x67422183a70176 0x1b9438c866d0e52 0x2c67a8d0d0b52 0x16c2888545009e) (w 0x136a01fc03f05ce 0x163c3e2404f82fa 0x8bc22f85550a1e 0x144413d882d026a))) (q (q (w 0xf04173821900b6 0x29e210803f0386 0x16402883d5009d 0xd1c1d9850f164a) (w 0x1084173821900b6 0x1084056404f814e 0x239c24e40ad814e 0x190434680ab0cea)) (q (w 0xb9410b816315e2 0x1640728555042a 0x9140278109015a 0xb9c0e18421014e) (w 0x17b450f404f807e 0x1ca432d89af0d3a 0x16a430c87190cda 0xa841518cf51a1a))))) (q (q (q (q (w 0x20ec6fd8223133e 0x14442a287e1105e 0x13b40dc82e700b6 0x1514027800b087a) (w 0x73c173805b0a22 0x16dc3b2400b807e 0x1e9c111822d018e 0xb04361825d0632)) (q (w 0xfe3f0883b1052 0x1acc35183530c0d 0xfac1b080f6809f 0x3da053c7f310c2) (w 0x29c47285110a8a 0x2c288803f0a8a 0x6ca01fc05b05ce 0x288c005803f033a))) (q (q (w 0xfe27b83a88017 0x1a8a053c05b0016 0x119415183f115a2 0x15e470a899f08c6) (w 0x29c2f181090896 0x1f84417883b105a 0x183427b8299028a 0x29e02d82190016)) (q (w 0xfc472889103ad 0x13dc3068299014e 0x2c2a283450432 0x15141a2804900b6) (w 0x26ba053c05b0016 0xfcc38c84630ee6 0x295417682f10546 0x267c6fd8e1519ea)))) (q (q (q (w 0x1f8441d882d0446 0x16c10c860d0a22 0x2c6c16f8366815b 0x88c4cf8dfb061e) (w 0x1c6434687f31122 0x2b405dc8e519ea 0xa6401f86fd0212 0x13dc30685110a8a)) (q (w 0x2b6005805b0432 0x1af436781230151 0xc644ae82a10dca 0x107467a85d513e6) (w 0x20ec41787e10a22 0x2a602d82190c1a 0xb0405486fd0211 0x2c05380ad1052))) (q (q (w 0x21c470540a980b6 0x7ca072c6e510c2 0x39407bcb79042e 0x9ec30684f7020e) (w 0x3dc0af40e599ea 0x2a430684f701ca 0x29c005805b0432 0x2ec1e540a7815a)) (q (w 0x14442a280ad014e 0x29e02d82190c1a 0x16c27b836b18b2 0x2e05381170016) (w 0x1f1404b80c30d49 0x4240058d0d0c8e 0xc0ae845680b7 0x29e32f83490bc2)))))) (q (q (q (q (q (w 0x16e02d80a98cce 0x248a056c60d0ccd 0x16f40d880bb95ce 0x241c3ed8c4104e6) (w 0x1702061c7d3138e 0x1cbc3fc84ef0362 0x1ee405b807d0542 0x25c60486a50d06)) (q (w 0x1c2c686867b0c8e 0x1ca412285070b92 0x53c18780c30b52 0x1c2c67a87190d1a) (w 0x1ca412285070b92 0x2b4061c1d90b52 0x2c054810900b6 0x27cc230822080b7))) (q (q (w 0x443e48ddd0fb6 0x3641228507015a 0x199c2d4872900b6 0x2b04028810480b7) (w 0x183441d830b09ae 0x33d43728c63106a 0x199c00585c90e16 0x2cc6d040a980b6)) (q (w 0x2c0a7827b023a 0x2cc47182328167 0x2cc06181088167 0x2a402d800b03b2) (w 0x2a405689f9015a 0x2b412140a980b6 0x16e62c805b0152 0x13410f82950bf5)))) (q (q (q (w 0x2b043b281ab06e2 0x30441d826508e2 0x1c644198c63106a 0x2c2e4870b19ea) (w 0xa444de40a980b6 0x1274059c0ab018e 0x22d40b1828b010e 0x9140058d0d0cf6)) (q (w 0x265c65f40c380b2 0x389c055849d010e 0x9ec061862d0356 0x30e0058d0d0cf6) (w 0x169c1fe80b30921 0x365412285a90e52 0x30c44f889909de 0x1834005805b0152))) (q (q (w 0x89c16f87bc8167 0x2f045a5814900f6 0x343433d8a87197e 0x16a439482450a0e) (w 0x39667a868d061e 0x21f4405832f0a7d 0xfac2c180e5054a 0x33d4372885f1c16)) (q (w 0x168c2d384250a0e 0x2e9412285a90e52 0x226427785c90e16 0x183444f88631402) (w 0x16c00580c30166 0x31c4a140b38152 0x21c35340c38156 0x2c02c849d116a))))) (q (q (q (q (w 0x1b946388b5e81cb 0x13bc2d383fd19ea 0x3de12285a90e52 0x15ac13985bd0175) (w 0x168c07b88610362 0x1724385871909de 0x16a439482450a0e 0x2ee67a868d061e)) (q (w 0x5b407bc2271201 0x216444d89870542 0x53c05d8189138a 0x3940ec8cf50e32) (w 0x16c0618d0d0cf6 0x2a400580b3048a 0x2ac009849c8177 0x18b40d589df1c4e))) (q (q (w 0x2a402d800b00b2 0x46c43040c38176 0x2ac2db40e59136 0x9cc6ae89bd186a) (w 0x53c072826505ca 0x76402d8cf50e32 0x2c05980bb0186 0x2ac51940a98152)) (q (w 0x45c0898111010e 0x13446881208167 0x1af447d80b30066 0x110c2d487290baa) (w 0x34041268071048a 0x2c02d80a9022e 0x1934123873080b7 0x1d440e980718eae)))) (q (q (q (w 0x5ac29a8ce10542 0x318c4d988351bf6 0x9ec3f0882f1066 0x34343368cf50d1a) (w 0x2c2d4872914d2 0x2c3cb40a980b6 0x16c67a868d0e9a 0x3a341818a868177)) (q (w 0x30e12288d302d6 0x2ec061860d1131 0x343433d866d0152 0x1d02054c5e900b6) (w 0x111c3ab85a704c2 0x288429a80950ea2 0x26cc41a825f02d6 0x9ec417883318c6))) (q (q (w 0x1ca45348d0d0cda 0x39602d800b0b52 0x3942f481dd00b5 0x39d2082c0a9074e) (w 0x30c46c80ab0fae 0x39408281b513ca 0x19b413d80a9074e 0x2a602d8d0d0cf6)) (q (w 0xf8401983d91051 0xebc19583710792 0x5ac5108ac11c9e 0x20cc63188351076) (w 0x34343368cf50e32 0x172438585a914d2 0x396054805b0016 0x9140da80c30421))))))))) (q (q (q (q (q (q (q (q (w 0x5ac06e83a68187 0x225405d80bf05ca 0x141c06187ed1142 0x16c05480e5048a) (w 0x19b433d86270e52 0x16e0058d0d0b52 0x25c35280b700f9 0x1444504818880fb)) (q (w 0x14426287588153 0x1aec286817f08c2 0x42403e877e8177 0x30430680a880fb) (w 0x3bc3ec40bf80b6 0x3712061c05b0c1a 0x2ce05980dd809a 0x2fe05f8d010186))) (q (q (w 0x2c27e83a901b1 0xd6c3cc40c380b6 0x3be024805a81cb 0x2de472480f71c15) (w 0x3bc3ed87bf0f92 0x1c64372805b0a22 0x3be150800b19ea 0x13f407780bb00f9)) (q (w 0x19ec3238cf50dca 0xa9405f800b1a1a 0x30c05485110312 0x20ec20f807d80b6) (w 0x2ac31d40a9817e 0xa943ce82e5137a 0xa2a05dc5110312 0x58c019864f0ebe)))) (q (q (q (w 0x8b40d5820f1596 0x1e745bc8701042e 0x175435e8d0d0cf6 0x4240c482a5048a) (w 0x2fc02d85110176 0x316402dc0a900fa 0x1f40598d0080fb 0x52c0bd405b80b6)) (q (w 0x15ac17889ae80fb 0x2ce070805a8153 0x17602d860d00b9 0x91428389d71141) (w 0x10ea05dc5a90e52 0x17405d81b50e02 0x33d434680b3048a 0x340402ec00b00b6))) (q (q (w 0x2540b287bc8167 0x23643a882df05c2 0x6d44f288d3003a 0x141c3368de70316) (w 0x343412285a90e52 0x2cc11183a70016 0x16c686866d00fa 0x10a42df405b80ba)) (q (w 0x1cb202ec9c109ce 0x20fc1f986f506b6 0xbb4568873500ba 0xc3c41787e1081a) (w 0x20d441d8cf50d1a 0x256060805b0016 0x2ce1a383ab0a1d 0xa841788719135d))))) (q (q (q (q (w 0x88c6fd899f19ea 0x20fc2f984e68177 0xfcc1f882a30e7e 0x1c7c6fd899f19ea) (w 0x115205fc56b0446 0x143c286832306da 0x25668080948183 0xe41f785490799)) (q (w 0x1712061c8c91cfe 0xcbc3bc880b045a 0x126c3dd853f1226 0x218c01483eb1656) (w 0x1fc40f6887d10be 0x9c4112888d1132 0x227c67a86e50212 0x33413d84f90fb2))) (q (q (w 0xa6005805b012a 0x354743822d1645 0x1eec1718b0281c3 0x9ec12680e101df) (w 0x2c3ec8cf50d1a 0x3a4a070c095019a 0x126409183710612 0x218c1f583330dfe)) (q (w 0x1fc40f6885f1392 0xa4070888d1132 0xa600585d50d7a 0x227c070c2231459) (w 0xa40058d0d0cda 0x4bc5768a008053 0x2c21580dd049a 0x3de01483a7022e)))) (q (q (q (w 0x3dc686866d01c1 0xa600580291bce 0x3bc48988b91645 0x38667a868d04f6) (w 0x254070827506e9 0xe72070c6670052 0x30c4501895f017a 0x54c37b827d09e6)) (q (w 0x187c4c38751135e 0x22346c382a105c2 0x37ec4cf889f061e 0x1c64336807d0446) (w 0x38467a8d0d0d1a 0x144404a805b0016 0x60c45a40bd8052 0x2f40148c5901ba))) (q (q (w 0x323443e40e18016 0xdc401082770086 0x1bdc31584f30aa6 0xb7c170861f0c32) (w 0x349a021c7f1111a 0x5940218de904fa 0x88c3a8813f1262 0x3840da842b025e)) (q (w 0x1a3433686270e16 0x25467a8d0d0b92 0x16c0148511019a 0x183400580bd1bce) (w 0x25407a81688053 0x289c27140438052 0x189c0a7822713ea 0xb941d18b791a1a)))))) (q (q (q (q (q (w 0x22cc15182a10e7e 0x2dc05eccf50d1a 0x10c17288b30bde 0x33d4346809500b6) (w 0x1f6a05bc00b0052 0x38601480b7044a 0x132c1f48423104d 0x1e744388c57074a)) (q (w 0x2540708109029a 0x1b3c67a86e50d1a 0xa444887f30baa 0x244c1d8814c81c3) (w 0x16c13d827106fa 0x1f6c00584f9012a 0xa40708861016e 0x38443089f310e2))) (q (q (w 0x9f468d40b78052 0x17742c486f7112a 0x2f41fd8c0713ea 0x29a46868627029e) (w 0xb941d18b790b52 0x1a3445982a10e7e 0x25402d80b719ea 0x63a05bc00b0052)) (q (w 0x1dec438879d1226 0x21844f98987045a 0x33d402187db01c2 0x144401480950fe6) (w 0x27d43cb4043816e 0x33d439f83a3029e 0xa402d898505ca 0x2e04a80430016)))) (q (q (q (w 0x88c014814d0129 0xcc261400b8016 0xd1c3ce87db0756 0x2a014c0c10a1e) (w 0x1f3c4fa400b9446 0x10e3ed87d50f7e 0x9ca02dc1831575 0x203c4128817093e)) (q (w 0x2c41140958016 0x1aa41eb84ea816f 0x199c00c809905fe 0x2c00c40bd8016) (w 0x3be306829881c3 0x2f4077860d0129 0x19405e40ef89f6 0x2f2077c0ef01eb))) (q (q (w 0x347c14b40f78c1a 0x25450382e50436 0x1f7c3e180f7104a 0x1cfc61b881f1032) (w 0x2c407881d19ea 0x1c2c2d4872914d2 0x2c00c80ef0b92 0x8b40b7864881df)) (q (w 0x41637288910ef6 0x68a077c0f501dd 0x16341c687630816 0x1f0c40780ef012a) (w 0x286400580f7104a 0x2c07b882501de 0x1442c68762812b 0x1f0c07b8825012a))))) (q (q (q (q (w 0x1db204ac00b101e 0x252077c87904ca 0x19407080bd00ca 0xaec6fb4095817a) (w 0xb945bc82730736 0x33d4346860d104a 0x20643ef8143103e 0x163c40b41078262)) (q (w 0x4c43e1850d020e 0x2f41e0800b101e 0x2f403280950a22 0x2f605e806501c2) (w 0x2c3b183f50055 0x3dc50c88248057 0x2c04a80bd007e 0x3745b4403f81ea))) (q (q (w 0xfc5eb811718b2 0xb8c0f1403f8016 0x28943dd8839002a 0x303c055838d04ee) (w 0x34343138cf50d1a 0x2dc33380990c1e 0x1bd41fa8e86812b 0x25406880d50bb6)) (q (w 0x26418b8c0f0226 0x199c02a80b70cce 0x45c37c8666812b 0x6a204ac0b7012a) (w 0x2f601f800b17ae 0x1d42068c3e10955 0x30c411d8dfb160a 0x34343368839036a)))) (q (q (q (w 0x303c0558099113e 0x25401f86670132 0x1be43ec4095817a 0x33405e8095022e) (w 0x2544728bf0812b 0xfc0058bd7101e 0x329a01fc09500ca 0x98c054409591ca)) (q (w 0x2c00887c28153 0x19846944011807e 0x8ac113804f0c3e 0x25444ac84270952) (w 0x1bd44ae8b791c2a 0xb941f586010b92 0x1efc3e787c90fb6 0x151401f825d0112))) (q (q (w 0x2027c011015a 0x2c3e180310092 0x1b941a74001807e 0x33d44f989d312a2) (w 0x1f2423b85450c02 0xd0c58587d3007e 0x13c000803f0112 0x22451c4031815a)) (q (w 0x2241928011007e 0xfc01880d90022 0x1f1404a86668093 0xc402480010112) (w 0x1dc40724031807e 0x1f3c3df89f30562 0x1cdc11587db07d6 0x1f6c62082e518fe))))))) (q (q (q (q (q (q (w 0xfac3ea825d015a 0xfc01880890f92 0xfc04440118022 0x1f64000c0110002) (w 0x12430680428093 0x4401880010f8a 0x4601f885e8003 0x2dc1a88031867a)) (q (w 0x1261c288248087 0x2094015891309a1 0xae000803f0016 0xd44027c0e10001) (w 0x385419a8d968113 0x1bd41f488f90f3a 0x1af467a87190dca 0x2bbc6c940958baa))) (q (q (w 0x2184139804d1cc6 0xfc1f582c111a2 0xed4415404d8002 0x13437a809510e2) (w 0x42401f8cf50d1a 0x10c2a2860d0112 0x23e437a40ad809e 0x183402640b7807e)) (q (w 0x1360218089016e 0x390c3cc822b0ee1 0x119430680950f3a 0x27cc5af8a3507d2) (w 0x29a402683eb0cae 0x33d42d486e50e32 0x13f4044810907a6 0x10c000803f015a)))) (q (q (q (w 0x11840f64043809e 0xa7c14d801508ba 0x13c01f809d1bf6 0x226021804d8002) (w 0x183409d80c71375 0xa6c49a809d002a 0x267c5ed829f0066 0x10c68682231bf6)) (q (w 0x224000804f013a 0xff45d088288113 0x25544a5845b16be 0x13a4346869308c2) (w 0xfc61a89bb19c2 0xb8432240958446 0x654131883908ce 0x37ec4cf89f31bc6))) (q (q (w 0x424005801107d6 0x10c11180890023 0x88c3f88318815b 0x183433540b787d6) (w 0x10c05ec03f1052 0x14d433f82aa819b 0x378c1f483191022 0x98c58d83eb13e6)) (q (w 0x1c640fe8dfb133e 0x33406ac22319ea 0x34344a5866d00fa 0x22408480ad0baa) (w 0x2f6a021c0430016 0xc2a044c0330446 0x114c3068c350672 0x4021882916be))))) (q (q (q (q (w 0x2b601f8cf50dca 0x42c14e82510425 0x417f809900a6 0x2fc2027c043009e) (w 0x88c40b81a9129e 0x2c4078be50012 0x1340274009807e 0x26ec24c84e8809b)) (q (w 0x118406384f90d6e 0xd7c5368801128e 0x274306841510f6 0x1ab433540c786c6) (w 0xce467b80ad1a1a 0xfc306809d012a 0x10c004804d018e 0x2602782230002))) (q (q (w 0x1f406a40318062 0x1754686894b0cda 0xc405e80ad8016 0x2602780090212) (w 0x13437e860d0055 0x3ba015c0430012 0x1c8c71f830b129e 0xe45ed86bf0de2)) (q (w 0x183404a833919ee 0x13fc0bc80bd07d6 0x134111802b013a 0x2401f804f0002) (w 0x88c00880018086 0x2f40274009809e 0x408480ad0012 0x350c3e64001809e)))) (q (q (q (w 0x4662c80008013 0xae6e281171b7d 0x4008800b17ae 0x1eac4ed88608003) (w 0x462ed8e4c8017 0x1e8a018c2b90001 0x467a868d1a8e 0x13ec3188637023e)) (q (w 0x34a01cc001038e 0x21ba01fc001038e 0x217c4f98453066a 0x11dc31b811f007e) (w 0x1c6437281c70a8a 0x4300895119ea 0x85c08f88be8087 0xb6c16e82cf0192))) (q (q (w 0x13600081c705a6 0x183c01c80431131 0xe3402b821e8073 0x2342021c001038e) (w 0x1c6415985930462 0x410b8cf5009a 0x16742b4820f071a 0x166c17f86310ace)) (q (w 0x401c81c709f6 0x9542ff860e809b 0xe4026885d0c36 0x121201cc001038e) (w 0x136000803909f6 0x142c16e8e610ed1 0x13e00083130a7a 0x3416e8c29041d)))))) (q (q (q (q (q (w 0x40e383130a7a 0x6c272824a801b 0x3423780c9042e 0x10c01c860d038e) (w 0xc4a006c001009a 0x47c38180c90a16 0x1822006c001001a 0x36944b2868b0afe)) (q (w 0x32417e874f0972 0xc22e40398002 0x1264273846108ae 0x2d2c16e82d50b9a) (w 0x406b833b1a8e 0xdc4477889e8087 0x15fc02188990266 0x10e00081ab12ca))) (q (q (w 0x7d4026c5d706dd 0x1a94411409580ae 0x25408487d9013b 0x343432380430156) (w 0x15645ff4043801a 0x38c43a784b91b4a 0x25600080c905fa 0xdc411d86050925)) (q (w 0x2b60008e0707a2 0x2b405ec4ef1131 0xf2406d85d0815b 0x1f6441180ff0c72) (w 0x4686864710be 0xb4444c84ef1c0e 0x40d580ad0156 0x10e0068043113e)))) (q (q (q (w 0x10c08f80390129 0x34c0004039801a 0xbbc63b88988087 0x208c14a82a1117e) (w 0x2d7c1f584270602 0x6c071885f13e6 0xe431b811f0086 0x33d438c86e50d1a)) (q (w 0xe63078001001a 0x3024055803304b5 0x11c41b888250d4a 0x1ed204ac10911de) (w 0x2b623888590d86 0x18e45d487b10e5d 0x124c24780ab07fa 0x12642138e0706e2))) (q (q (w 0x27cc5af802509de 0x20943f988611136 0x34343238cf50dca 0x16a4394860112a2) (w 0x2056c0ad018f 0x36ec0b840cd91fa 0x302442740d3812e 0x22dc24c803300a2)) (q (w 0xdc412d40d58926 0x366306803881af 0x207c05380d30211 0x35c2a840d38faa) (w 0x226c604856b0066 0x34343238095103a 0x35e08486010e1a 0x36e3e984710fb5))))) (q (q (q (q (w 0x2540558e750c71 0x191c053810901ae 0x34c06d81ab1a1a 0x3640d58039001a) (w 0x391c23888ce812b 0x3406c80951bce 0x94c00040958356 0x35e17a800081a7)) (q (w 0x206ec1c50001 0x32400040e1838e 0x32e06580008193 0x2071c2d10001) (w 0xb4c00040c5818a 0x3d616b800081cb 0x207bc2d90001 0xbf4000410785aa))) (q (q (w 0x43616d80008217 0x92208dc031037d 0xc40dd411d8062 0x48e12a80008243) (w 0x2097c1c10001 0xbec00041358596 0x4fe3c680008277 0x2040c0810001)) (q (w 0x7bc000414388d2 0x5363fd8000828b 0x20a7c0310f05 0x1224000415f9866) (w 0x5a60188b9882cb 0x20b7c48d0001 0x27b4000417992ea 0x5f624a800082f7)))) (q (q (q (w 0x20bfc2b30001 0xc43834189864e 0x63e42e80008317 0x1a720cec8650001) (w 0x219c00041a38062 0x6c62668000835b 0x20d9c03116c5 0xda400041b59972)) (q (w 0x6ee68280008373 0x20dfc5090001 0x22f400041c19936 0x71646a80008387) (w 0x20e3c53d0001 0x285c00041c98a9e 0x75e1dd8000839f 0x20ecc4190001))) (q (q (w 0x166c00041db87ba 0x78e4bc800083bb 0x20f7c7a30001 0x11d400040b18162) (w 0x8663a780008423 0x210dc2f70001 0xc440d42218e1e 0x17e02f8000844b)) (q (w 0x2113c28f0001 0x247c000422b9212 0x91649780008487 0x2123c6150001) (w 0x18c400042498c36 0x1d603a80008497 0x2126c26d0001 0x46400042518b2e)))))))) (q (q (q (q (q (q (w 0x94e31780008233 0x212ac4330001 0x122c00041a18342 0x97e31a800084bb) (w 0x2133c3010001 0xc43a940ed81da 0x19e033800084db 0x2138c2930001)) (q (w 0x121400042738652 0x9ee21c800084ef 0x2080c1010001 0x2664000406d80da) (w 0xa1e718800084ff 0x1162147c3130001 0xc42bc42918062 0xa5e4c680008527))) (q (q (w 0x2155c6d90001 0xc44494001800e 0xac601882bc800f 0x10c2018c0310079) (w 0x1edc0de81c1065e 0x18344508e1f0b22 0x27cc5af83eb0932 0x2254442830f0ede)) (q (w 0x207c3f687d510b6 0x33d4372868d08ee 0x1754367860112a2 0xf604a8039001a) (w 0x2d7c1b884990381 0x31c2b5899d0aa2 0x1c3467a86e5015a 0x36406d80ad8c02)))) (q (q (q (w 0x2540d5800d007a 0xdc414388ce807b 0x47c72388ef08e2 0x340d5803d1bce) (w 0x25620d8158807b 0x22fa063ce610ec5 0x169a06cc1d103a6 0x24403c807b186e)) (q (w 0x7c06c814e80f3 0x36606480cc80f7 0x36e12f81790129 0x1a9460480ab0066) (w 0x1e942568cc282f3 0x4240bc8825103e 0x33d439f80d9014e 0xf43068d0d0c8e))) (q (q (w 0x87a06cc00d0072 0x1d74560805106e2 0x1f6c3ea826509de 0x33d438c80d90fa6) (w 0xf430686010e1a 0x216a06cc00d0072 0x70645087b70d86 0x18340e0807b0159)) (q (w 0x343432380ff0192 0x334055863900f2 0x32450885a90e52 0xf430680d9019a) (w 0x95201ec00d0072 0x391c46780c909de 0x183401e8de7023e 0x180439f870d0072))))) (q (q (q (q (w 0x182201cc00d19ea 0x25946d28be70b5a 0x32408582190972 0x20dc2fe8888807b) (w 0xc3c6be822480f7 0x25c0b887bb1022 0x208c67a868d1a1a 0x1544280856d0ade)) (q (w 0x3541b88dfd1c0e 0x259409c807b0212 0x34343238cf50dca 0x42203dc6010e1a) (w 0x2ac071837b013a 0x6ac27c889f00f6 0x1f646868647007a 0xf6307800d0072))) (q (q (w 0x36e40018c7112b9 0xe1c050833f002e 0x23d43cf407b84b6 0x104c03d80c9031a) (w 0x5d40cf82310c1a 0x56402b80a70bca 0x3427c803d029a 0x93a01ec12f0072)) (q (w 0xf3a03dc37b01c6 0x11dc41187d9012e 0x8c42fb409d8212 0xf403d809c815b) (w 0x35600684f90072 0x36644a833510b5 0x154428b83c910b1 0xa4406c856b04aa)))) (q (q (q (w 0x278c1fe8e9318f6 0x1a9460481e10156 0x1c643728477012e 0x34343238cf50e7e) (w 0x366300870d12a2 0x10345af8465107d 0x204c412881f0702 0x20fa09cc7df1032)) (q (w 0x39242068b5f0a66 0x1f243e987db0faa 0x4e406c87bf0f9e 0x6ac67a87190dca) (w 0x5640c3807b0212 0x13e4097860d029a 0xe4006803d01aa 0xf43068042807b))) (q (q (w 0x36602b80da81ab 0x1d8a09cc03d0085 0x15c1328095036a 0x269204ac825103e) (w 0x15c0be8c41052a 0x5e404a417d8fb6 0x343438c864702fa 0x534053810919ea)) (q (w 0xe400684f90272 0x217a04ac0d5007a 0x183467a86e508a6 0x29c306809c814f) (w 0x83204ec0950072 0x27cc00540a78066 0x93c064882108c2 0x27404a8039001a)))))) (w 0x17 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,138550747037810),(1,14161666199),(2,4612167953618517098513),(3,896300930824261719804348612618),(4,896344759403309138747805261854),(5,69521315270119448375574560),(6,1058472370967396398),(8,74961481453866282106748950),(12,12215115830),(13,1277980),(18,12323713114164265476107),(20,623997043955466818996756996144),(21,12282224673),(23,1049437680767713326),(24,1072090532207275337998464704534),(26,127003324194862),(27,74961001586313288967913504),(28,8486488662290950152238),(30,69521315121494613358395424),(31,136355214123054),(33,136353334771758),(34,23575750736072334194630666),(35,87421510402193),(36,9298140897929308061728),(37,1058466322848465041),(38,1116992773279825952),(39,8670897540834357788704),(40,113809185431598),(41,10671480878),(43,13892706350),(44,113810124955694),(45,127558852665390),(46,112434713423648128202342432),(47,136901547188390),(48,932333094467485729),(49,12148154512),(50,16711803063),(51,14429708334),(54,100616723734642),(55,69520835506133846121111594),(56,33798608166027108118653916651565026572798368481314),(57,995415378846400626),(58,136904835522726),(60,916146359717950851494646571027),(61,70730499362183653157593202),(62,20267261987),(64,12349530226),(65,2914837791066583990303),(68,15975704609037249536032),(70,3800277003004343951382),(74,69521315234090651356610592),(78,76473044579287586249752608),(80,14228750536),(82,12987489725868378095648),(83,792726995992895503),(84,911161651793965471962231078946),(86,11342585902),(87,247615816508504847537469120541),(88,824257148502597678),(89,1121523315238363278),(91,1116948787982884896),(93,37782916819074484688666656),(94,1117019159143473251),(95,309519468155257707632565436448),(96,1121523315238363295),(97,111233499189733038693408785),(98,10671595675),(99,819734301045604384),(100,14698127515),(101,14698143899),(102,100066967896179),(104,932323193627697223),(105,12148170866),(107,12685058205),(108,113810863243310),(109,93468824289326),(110,15772000427),(111,779216205164716078),(112,15771983918),(113,12013887643),(114,12617924778),(115,1288047087694594070),(116,12415631392),(117,3689560502618242146321),(118,66497856874319423049252979),(119,13577857600419466813530),(121,118211393019950),(122,12617859226),(123,103366039781530),(124,14832836817),(126,91268994965550),(127,1288047087694594062),(128,16711606444),(129,856757880895007686586643243027),(130,1020185912102561638364213411871),(131,12617924762),(132,1753174),(133,16980091037),(134,11946770586),(140,14362992823),(141,1342130966025822218),(142,1378131176279400466),(143,10604478497),(144,1342097980676988938),(145,12282388594),(146,50033617788953),(147,914293953456300074),(148,977399330868158510),(150,193140409412957761349448032266),(151,11611234350),(152,119309226369078),(153,986405979695562867),(154,12685041835),(155,10551947481160811274251),(157,16980091053),(159,124258908299378),(161,1022413883913125934),(162,1135036313881624730),(166,136904365744242),(167,207189775000682506),(168,1657522581810946093),(169,14905419600110310195234),(170,79168595681312),(172,12081004712),(174,136903762043084),(175,120409141100703),(176,127558852731063),(178,1058470171877425198),(179,255045873156951779398740230154),(180,168229104672791),(182,1657393389530579023),(183,129203757498414),(184,8080070268882895757334),(185,100616656707630),(186,11342766126),(187,127004935774254),(189,12416622746),(191,100617327837352),(192,127005875298350),(193,15503515694),(196,824252201572737178),(197,30225064158939170161885194),(199,103366375325810),(200,120410952818802),(201,118211594543287),(203,127006882013353),(204,15503999127),(205,1117019716349255887),(206,101167352037490),(208,8523418179786486661166),(209,91284894117780385517895718),(210,136350046224417),(211,16644907145),(212,136351656042528),(214,136903292002418),(216,1022418831782789166),(217,8043185755498802724874),(220,846769099258085422),(221,10738720925),(222,170157800696901015641406099523307556847648),(223,128654807089199),(225,100616723710066),(226,846776797584769139),(227,129205233991726),(228,129204562903086),(229,128654404575279),(230,76170370343979360073662511),(231,120960977617055),(235,986388935117963421),(236,968375087236636827),(237,1058466322848481437),(238,129758144512046),(239,136354945843246),(240,7600454922966447415318),(241,129203958825006),(242,1058470170803470504),(244,1666451723256750181),(246,136353266991136),(247,1441281077133295648),(248,9298217483318403924109),(249,127008761053230),(250,118211392749710),(254,24696889392),(258,981904030208155763),(259,97318255845422),(260,97317987409966),(261,94019452526638),(263,96768433111086),(264,12281856078),(265,833264898251276334),(266,93469629595694),(269,139103456174248),(271,932356184949768238),(272,16711606441),(275,136901480046743),(276,156546505979483799592708013790430352367626),(277,12282093682),(279,97318390079534),(280,97318121644078),(281,623991301078208245861194129434),(282,139103053611165),(283,15975272211790069760031),(286,1040449725315334286),(288,53194765430097064021450774),(289,13356163186),(290,1040440377856041074),(291,129205972090926),(292,1058446529088340014),(293,138554237534254),(294,12282224686),(295,8634062633025789968498),(296,1017933376915955826),(297,15771820078),(298,114861309292472126491418722),(299,986403230916870298),(300,100067639189619),(302,136350851612718),(303,12148097178),(307,16644169774),(309,115461137539186),(310,1342132619454013450),(311,9298140915529950658592),(312,8523359626942741372974),(313,16711606453),(314,136354945687598),(315,136904970092590),(316,127558852730926),(317,129208119345198),(319,120407194779790),(326,396360201676382240),(327,129202952192046),(328,1072090531616979522691956727830),(329,34457595844717575797997599),(330,11409670193),(331,86446866464004036719018015),(332,1135036313882026191),(340,2332742053813524014039424399884310),(341,1139511322582794408),(344,262474420197709230964178378775),(354,58491143551263848137853888474871291936),(356,71032915316054894205812850),(358,136351656050720),(372,67792960517181003908560911346530779167),(373,12415533088),(380,118208171557009),(383,12282290222),(391,175925551767584),(392,569514684466311547505743290383),(394,118211392749583),(396,3763496122440868970528),(397,932332544577454225),(400,106394770266972106837458974),(408,8523382168583600185458),(411,1117005960439922719),(414,136353803788320),(417,9298140911128681906206),(428,9298212942333501833246),(430,981897974370271261),(431,986406526230118514),(433,136903627808882),(434,1058466323519627465),(439,11812397102),(445,1017933926738837618),(447,479173073694522138952706270993588471193627),(449,17614299410440977953203345825040949275),(456,8634062632476034154611),(460,101167351906350),(463,927827291051130908),(464,65890700316498841330507798),(467,704545),(468,127008761307182),(470,121510666289355),(471,166029410222094),(475,106394770266964405961097232),(476,936862535503831086),(483,927828390562758686),(498,711647909720096798),(500,1585314902959194137),(502,127558852591662),(507,175934545469472),(508,1630431714076123171),(513,2028453909628634261218054658916386),(515,7600878292668978028559),(518,37783138202546107224178720),(520,118211795902578),(522,120410953375858),(533,16644292641),(535,103915862712367),(539,9335110971468507898056),(545,1761313),(551,1540278906820018198),(565,8634058125027579256878),(566,1040428282355720238),(567,11812552750),(568,563013182521401386),(572,968389379277144214),(574,3724613747799608054975243769990684050920300571),(575,1558296054712647754),(587,118209782366254),(590,932332544376094766),(593,1032495794575179479080858001434),(595,936862535235395630),(599,114363102060590),(600,1058466322848104590),(601,1044962122311065646),(603,247724370401951767),(605,1135026962529181728),(606,50583642456090),(607,17594266599438),(608,14508844000472858901004302),(609,247724369865023502),(611,127005002817582),(612,109417084888092659004588074),(615,1117019716348993582),(617,12765628834750780792858),(618,1585335794418319377),(622,117269752556261899925921871),(623,7261870192064704909931283600498710),(624,355810211233259546),(626,68722698223645),(627,6174736416),(629,113810863341614),(632,1121523315976249390),(635,129208120270962),(636,15705358563),(637,15436898419),(638,15705333875),(645,9731956782),(646,127008090284239),(647,1121523315238363340),(649,127005405356078),(650,1040449723436286066),(652,68457574507641892452781292502227615754),(654,4243233078741328805926),(657,1040450275608231982),(659,6714970653592272502815),(673,136355079848104),(675,4612136397083970347034),(677,25841274978329),(682,932341891298746414),(690,119860592590929),(696,932333094467485742),(704,138554371817644),(707,409868250168680467),(712,1585335793613381664),(716,1558357079889764378),(722,63779392602162),(724,420),(725,134705409581170),(727,124808731189362),(728,134155586912370),(729,134155586650226),(731,716158662750642222),(736,112443752373284640605503538),(739,127007485935662),(740,416),(741,517972787999858726),(744,517972787932479526),(746,428),(747,136351657107488),(749,16644751449),(761,7707625168855826912316079257256008),(762,79168864116768),(768,424),(773,123624987840968476691021842),(776,213857293451274),(777,247615512838131851835461591067),(779,218255339962378),(780,14315123789751604543522),(782,224852409729034),(784,3449143),(785,129207784546474),(786,3514655),(790,8634058125025700208686),(793,113811265994798),(796,17594266632214),(798,175925618925600),(799,47525012598428574313729000620870074399),(803,3547423),(804,193519952322577),(809,936862535235280942),(813,3186987),(815,118211392749614),(816,3350827),(817,127007485272089),(818,411078048925822023393198867443441444667426),(820,93700236779143086119182358),(822,3547439),(823,3186995),(827,1121523314097201198),(828,9298217483321558515866),(829,3547447),(832,6491138687271034080913202864381999),(835,15503999119),(836,126458199326809),(842,3547457),(844,118211460325521),(847,3318087),(849,1837523629186318408),(850,10551929453568162258970),(855,9298212975317508284491),(856,409845160357314579),(860,481941791085092943),(862,3514703),(871,3514711),(874,118761685827751),(877,3514715),(878,1135024764311175200),(886,7932662951678455308314),(887,130872971697813208642543630),(890,5906235424),(897,10604380193),(900,3383659),(901,3416427),(902,3481963),(905,164379270201354),(911,68726658039856),(916,3449203),(931,13356005718149586182223),(933,83016886444082),(934,1441182120482701337),(936,166029410254886),(938,1288059732078305294),(939,32342455257719094366240786),(941,100948589850123809736286222),(944,1747451636638908488),(947,3689560502618242146318),(964,1824026575273435208),(969,50180385232885341968731617219062284306),(972,1837537374155546696),(976,1017933926604423282),(980,14942074387581001416719),(982,97024377391581003019190294),(1000,1121520566459342962),(1018,522480784801194034),(1023,68727262249052),(1028,1139547610090455154),(1029,30226429398166602210934808),(1032,1837523629521952844),(1034,129208187412594),(1055,37782621630646255477915682),(1060,136349106012192),(1062,96723363439837989776392222),(1067,14026506272),(1078,391843406298734606),(1080,138552827412569),(1082,711647912136015902),(1095,30226244885683268952932362),(1099,1017933376915914866),(1102,3689704624953277808671),(1105,119861197004915),(1106,981902930159517811),(1110,990912328974811250),(1115,113813011112078),(1119,4026925088),(1122,1058459725644046478),(1125,2066251526631850197006),(1126,12684034080),(1128,13825605713),(1131,14497276047),(1134,3383599),(1135,1058473471284396146),(1142,563008783400951850),(1144,26391433527334),(1145,126453501706321),(1146,86871082934302),(1147,3481959),(1148,117661569327182),(1149,7505070978810781986970028349177906),(1151,2029358041783033077782),(1157,1020173817310049494199494262816),(1158,874015892652067958760598134798),(1161,118208171581585),(1166,124806650757288),(1170,11142297321521979711530),(1180,1558314196654440474),(1181,463901001410535438),(1183,32039412254177977467813898),(1184,355810211233259542),(1189,3514721),(1193,255041945181199821217651351566),(1198,6174670880),(1203,3481903),(1206,8486466093160757583943),(1207,128649974718551),(1209,12617969311018801094687),(1211,119852807692343),(1214,3449175),(1215,4665493985154719288114523450630166),(1216,50032946708506),(1220,3416445),(1230,70730646877534465519370282),(1231,4026916896),(1235,4665494005708967104870681561120800),(1236,3383631),(1238,3416411),(1239,911156513674562002119505051682),(1247,109412078534798),(1248,68727262240860),(1251,8633787858466026315806),(1253,1135011021960126620),(1255,981902930159788147),(1257,3481969),(1260,127007553347726),(1263,1053962173465280654),(1265,1053962723422486682),(1267,8486484158686758821927),(1271,470998320466051795553780915749505871372314),(1273,5906227232),(1279,6973639401789924311054),(1280,9150639029331210911831),(1284,16643465271),(1285,11031603344631304355874),(1288,9298086841544740175902),(1293,145657470278598398939005237911994838999050),(1297,33),(1301,59485062437019639940397353020015870024),(1306,24696889423),(1308,16979836958),(1311,2029367053930090143766),(1314,126450682765367),(1322,68725584363552),(1324,13208337187768711716937),(1329,113810661957786),(1331,1657393389530382384),(1332,3449191),(1338,118761685573782),(1349,247615514129579597174357114890),(1351,1035858154019414040),(1359,138548934844507),(1360,6715263390866586460175),(1369,68725584314442),(1376,1630371791766306890),(1380,12765628834200219279389),(1383,1040449725517127830),(1384,15089999657227509891106),(1395,202317388111945),(1403,117659959279639),(1406,96768164479022),(1407,10551893412126692392977),(1413,1058472916629209118),(1418,16980033590),(1421,226504563097632),(1422,14497276114),(1424,118761685901495),(1425,1441288232414609440),(1427,118211594543306),(1429,1585317101915709472),(1430,176477790994464),(1445,4026990624),(1446,1277985),(1452,1135036313881903306),(1455,193520221151264),(1469,468418345470132256),(1482,936862535504150543),(1489,12618090908207934595091),(1499,127008090284182),(1502,8486430102296889712670),(1504,3758489632),(1510,12987642854850228256800),(1511,127008090284191),(1515,12214255649),(1522,113261912137782),(1526,129758144053347),(1538,287),(1540,10551929453568162258958),(1542,114363101986891),(1543,113810125045910),(1551,9297978718315480530976),(1562,138553096110173),(1563,8634112154473641828406),(1568,1053929182612791326),(1577,86865244250142),(1578,100066161795102),(1580,1294369),(1583,1135026963468754974),(1587,1053962173465305230),(1589,7600878300365559554063),(1598,12349530255),(1606,13355924648408021327914),(1611,7859263338288086687922),(1617,203417369329699),(1630,129207314809039),(1635,981884780364947479),(1637,1035883993079472151),(1639,8485749997727039873047),(1641,1441220603389673501),(1643,1117019163639275559),(1647,10671570977),(1648,175925887361056),(1656,1135007169977245719),(1658,413),(1669,9298140884735168348190),(1670,432),(1679,1612345298024603689),(1682,129206173704365),(1685,111829881547431942942285874),(1687,517964540790104090),(1688,1135020366264647741),(1690,12765664862997775466522),(1692,1117021358166696035),(1699,16644489273),(1700,113260301500449),(1704,936862535234707471),(1706,127008761258153),(1710,1135026962529230864),(1711,414374600185864224),(1714,8043744286519219970071),(1715,1468229559589126215),(1716,12765664863547799822362),(1724,117661569327185),(1728,1135035763588415581),(1730,108203104088588605979025455),(1740,1135035762783133774),(1742,114857251076358489888112700),(1749,202317388120111),(1762,1179681),(1763,109412029908202684592807978),(1764,128652524994609),(1770,8458388797232750554108603306311706),(1774,113260301525022),(1776,119857371365409),(1777,6979977264),(1779,15704342561),(1782,228704593240096),(1788,391843406298734618),(1789,3758481440),(1791,68726658138172),(1792,1585335794418778144),(1793,1445673074652561430),(1796,193520220766225),(1797,193519952715808),(1800,486447589735653418),(1801,1116992768984735767),(1802,68725584298016),(1806,34759975013199154105229334),(1807,68724845707293),(1817,986407080080007323),(1818,1058466322848489614),(1821,11141234737),(1824,12683968544),(1825,68726658031664),(1827,126454441230369),(1830,8080367507011749019670),(1831,1657393389530382383),(1839,86871082672158),(1841,1135026966689980494),(1842,113254932602928),(1846,13577938674013013082160),(1849,1035883995227152407),(1860,1053962173465026702),(1865,47834259308566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539051 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c60480a70515 0x1f52053c67b0c8e 0x1efc3e787db081a 0x2094206881e81ab) (w 0x35405387df1032 0x43416e823b07ee 0x151c3d240a781ea 0x4e63ef8819104a)) (q (w 0x32409c86a51421 0x1a3408480a70156 0x2c686864719ea 0x3401e8095013a) (w 0x462005cc590072 0x2f42d3403981e6 0x278c24b83fd0476 0xf62d487290722))) (q (q (w 0x21c31c85db078d 0x2ac0718497053a 0xf617f889f007a 0xf4108807b0679) (w 0x2c006803909f2 0x1ee09d82aa807b 0xb7404f80e90535 0xf9204ac0f50722)) (q (w 0x191c019850b01fe 0x29e10a809d9a1a 0x29c14f8c7d0429 0x25617f80950156) (w 0x844091837b0679 0x13e401e8039012a 0x17a006c00d0016 0x40201ec2af02e6)))) (q (q (q (w 0x2c0068095825e 0x37c46886dc817b 0x40417f849700f6 0xf40eb80e5007a) (w 0x2c00680bd00ca 0x2d2c14f839880f7 0x37e11380f505ba 0xe6417f829f014d)) (q (w 0x89c05e80df0156 0x3164005800d00f6 0x1f3c2a387da8017 0x36352801b0f7e) (w 0x226203dc0970481 0x3409c40a79a72 0x772006cd0d0c8e 0x2f627d81c70c06))) (q (q (w 0x37e02b8e890c65 0x175c074c00b017a 0x42c11a80ec81e7 0x319c0798117023e) (w 0x2c05e80e9040e 0x2b2443e40438086 0x42c3ec87bb10be 0x2f644f85d50db6)) (q (w 0x424411807b0fb1 0x5410286d480f7 0x8ec03d88a315fa 0x13ec0b280bd020e) (w 0x562eb800b0086 0x35247238dc71bc1 0x1c340d580151bce 0x13ec02181650c02))))) (q (q (q (q (w 0x2f407a40158016 0x2c0218165002a 0x209200ac60f09f6 0x3d2021c81d08e2) (w 0x1284057407b85ba 0x223416e810b0f76 0x11ec22740af8fe2 0x42470480970d4a)) (q (w 0x6e405683490ef2 0x1b94367832b015e 0x33d42ea89df0c8e 0x99c411887d1a1a) (w 0x6e2057c0e10fb2 0x47c381810b015a 0x2f400580ae817b 0x5d40ac4015802a))) (q (q (w 0x97c07a84eb0276 0x286c31c4015802a 0x21f4012837f16be 0x1f6441181ed10be) (w 0x1b9435e888d0fe2 0x33d42ea889f0c8e 0x38400a800b1a1a 0x391c35c8de0815f)) (q (w 0x2bc1d38de71a92 0x97407080150016 0x1441ed40158c1e 0x2f651a8854815f) (w 0x422024cbe50091 0x18e4043865f1c26 0x10ac00a80ab0fb2 0x13ac1048e8881d3)))) (q (q (q (w 0x29d408440ed88de 0xa5c0b78461010e 0x99c41181ed0c72 0x2ac68686470fb2) (w 0x286a079c0e9002a 0x21f431c8b5f004a 0x1f6441181ed10be 0x1c6435e80bd0fe2)) (q (w 0x175444f86470dca 0x3cc0748d0d19ea 0x10ac00580150156 0x12fc04b80c6802b) (w 0x1b6c69a8d64818f 0x3a608485d50c72 0x3a4c20287e70a31 0x277c06f832b042e))) (q (q (w 0xe84019801d08ca 0x191c67a80971812 0x16a439481e91a1a 0x26044088648803b) (w 0x24c3ef80450c3a 0x1a9407f80211aca 0x191c08480e901ce 0x7a467a86e51a1a)) (q (w 0x11f2010c5a90e52 0xfac4f98b5f07f2 0x33d43728d0d0c8e 0x180438685d50d7a) (w 0x3a667a8719017a 0x52079c35d073d 0x387c0d9410b8c1a 0x12fc3b6807707ea)))))) (q (q (q (q (q (w 0x87c019805101fe 0x2b040d5802706e2 0x21e443f84ef08e2 0x1c34686864710ee) (w 0x9e27d824b0c02 0x11c46ff81d3029d 0xff45598ca3127e 0x127c1f8846108b6)) (q (w 0x21c3ce8e1514aa 0x191c1e084bf0eaa 0x2d42d487291a1a 0xd244ef40778172) (w 0x13ec12580770066 0x1a644794077804e 0x4e644d8e1507c2 0xdc41f080af0ec5))) (q (q (w 0x20945608e1509aa 0x4e403b881f186e 0x18043868cf50dca 0x1de01384fb0496) (w 0x1dc07386ed19e1 0x1de0138d0d0c8e 0x4741bb866f0ec1 0x1684232846304c2)) (q (w 0x209460f8d2b1582 0x7405a881f186e 0x7a401089a7080a 0xf0401380770212) (w 0x16a439486010e1a 0x303200ec4fb0496 0x271c1f0854d00a2 0x342c3ea8c410642)))) (q (q (q (w 0x33d437287d30fb6 0x13ec12586010e1a 0x76085800b003a 0x35941b889390c7d) (w 0xcc0fa821f0212 0x26b4323808701fe 0x3842e48d0d0c72 0x14412386528043)) (q (w 0x317c685887507c2 0x38406c80ab0042 0x2c72010c10b0016 0x1f4432f80030252) (w 0x21fc05680ee804f 0x412028ccf50e32 0x2d405c80ad0c3a 0x42441287f30d4a))) (q (q (w 0x144686864719ea 0x5240fe8a8a80ef 0xa4410b8e93072e 0xf6c06f832b0726) (w 0x25c604803313be 0x33d438c8d0d0c8e 0xfc42b585f2815f 0x2ba06cc819103e)) (q (w 0x119406c86a50172 0x385452a849f07c2 0x2624323805100ee 0x9c08485c91a1a) (w 0x13e40a6812f02b2 0xfcc4c485f2804f 0x31042e484e707e2 0x1f3c62f87db1a16))))) (q (q (q (q (w 0x7401080ed004e 0x5608580150016 0x94003c587000d 0x218435784ef003b) (w 0x92c43f889b1142 0x1af4686864709f6 0x86300870d0baa 0x7443b0865b0241)) (q (w 0x15ac72184a515ce 0x16445af802508e2 0x214c439887710f2 0x1c643728d0d0c8e) (w 0x962ea86bd19ea 0xfac013cd991339 0x62c29a8a2a80a3 0x13bc0e982690b76))) (q (q (w 0x366442d8d9d0ffe 0x2f407483f110b2 0x1cfc38c84fb0496 0x385430088f719ea) (w 0x1bb403bc0b9093e 0xf1402240af887e 0x302405a80b908fe 0x2bc08489ef080a)) (q (w 0xfd41ab80510296 0x2940128e15093e 0x191c37286db0042 0x343467a85d50092) (w 0x8627d83430496 0x202c14083530a3d 0x2cac1bf849b0c72 0x226c43089f316be)))) (q (q (q (w 0x343432387f310fe 0x23dc2ea86bd0dca 0x33d438c80bd0c02 0x6f41ad8a58808b) (w 0x1f9c43b859116be 0x180447b86e510a6 0x2f46868695061e 0x13a028ccf50e32)) (q (w 0x385437683eb0156 0xa9402280a500a2 0x33d434a86e503de 0x10fc12584ed1a1a) (w 0x2c08580150092 0x4246028296808b 0x42c0058049008a 0x14d40de4045802a))) (q (q (w 0x16442b5816d15ce 0x21e443f89f316be 0x1b9442987e710ee 0x33d438c80bd087e) (w 0x161c30884dc809f 0x1abc4f9813716be 0x191c3f988a110c2 0x1c6405e86e51a1a)) (q (w 0x36642f9405199ea 0xd5c1f580a587e2 0x1447008e15093e 0x1c6437280bd009e) (w 0x214a027ccf50e7e 0x127c05240af92fe 0x2f402880e91c2a 0x2bc67a873f0e32))))))) (q (q (q (q (q (q (w 0x1a9404b81e108ca 0x3434323804f0212 0x841a180450092 0x3164005810b002a) (w 0x8627d8164802b 0x228435784ef000d 0x4dc300870d1136 0x52003cd0d0c8e)) (q (w 0x13ec0b280398072 0x86c30740458016 0x9240c783c102ca 0x2c07080450422) (w 0xde400e4045802a 0x3434323885f014e 0x180438685d50d7a 0x7644f87d910fa))) (q (q (w 0x13e42d8d8116bd 0x114005842b0039 0x125c128401d8072 0x11427c801d0246) (w 0x3da00ec0150016 0x1160d582dd0156 0x82c0ac82ad00bd 0x182a028c03d025e)) (q (w 0x2cac19982e90206 0x21e442d886b07d6 0x343432387ed112a 0x1b6c36786bd0dca) (w 0x33d438c80bd0baa 0x96012887e814b 0x9c3768ae700ed 0x1c6421f88611b32)))) (q (q (q (w 0x1d1c003407799ea 0x180438684ef00ee 0x33d4372804f004a 0x21640748232800f) (w 0x1e1a18025000e 0x8ec6ce80451ad1 0x214447d8e63004e 0x161c1fc8610804f)) (q (w 0xde409b8b5f09ba 0x1ca405e802713e6 0x1c6439f86db0e1a 0x29401286470dca) (w 0x175430085a9000e 0x18341a18d0d19ea 0x13ec13b80390016 0xa52003cc59003a))) (q (q (w 0x1f3407f830d0066 0x1b9c34a86470946 0xb7461a8b5f0de2 0x1b4000801b0156) (w 0x38430681c9031e 0x37b2000c1230422 0x2ac16e8c351baa 0x2540e1818f00da)) (q (w 0x13e4404813f07fa 0xf04091800b0002 0x5400e80070422 0x384066400198b2) (w 0x32c00840078196 0x32c084849d010e 0x32c1c8800100ce 0x2e0008067000e))))) (q (q (q (q (w 0x2c08b85710721 0x403380cb000e 0x8e40358112800f 0x91c0f184a704a6) (w 0x842aa805903d6 0x2e27d80e103ba 0x42443e84a11a5d 0x1274062801b0156)) (q (w 0x1c005846b0026 0x422008c00100ce 0x44033800b1402 0xa3a003c001000e) (w 0x13424e400b80a6 0x176a008c0010196 0x400881ed00ce 0x45c02981108023))) (q (q (w 0x40658011002b 0x34941d686088023 0x34c2d5891d0af6 0x226200ec21b01ca) (w 0x180422088f70a3e 0x21f44538a55097a 0x78c0b1801d186a 0x594276805302de)) (q (w 0x2ac062846f007e 0x19c08480e10016 0x7600880070002 0x127427c80e3112d) (w 0x18b423580670026 0x40038011003a 0x8ec4668106800f 0x14c08a8d470e96)))) (q (q (q (w 0x134a010c0011046 0x227c42f87bb0942 0x8405580c510fa 0x1c00885d50db6) (w 0x2d32003c001003a 0x1c008c1170376 0x93400040078002 0x215c2574007800e)) (q (w 0x127400184910932 0x2a00ec0010196 0x23e2005c0010196 0x4247498e4d12da) (w 0x9fc1fe80870043 0x74005805313c6 0x2e00080cb00ce 0x1274147801308d5))) (q (q (w 0x16dc54f401380b2 0x35e4468856509ce 0x33d4372860d179a 0x19c08480070026) (w 0x2572009c00b0002 0x129c1f0860d186a 0x1a00ec059048e 0x49c1dc40258c1a)) (q (w 0x34bc1f0887710f2 0x6ac033810912ba 0x9461a88970c5a 0x7427c862d01c6) (w 0x2ac005800700ce 0x760008013018a 0x19c003860d04dd 0x400980c50016)))))) (q (q (q (q (q (w 0x60008011003a 0x3842003c1e708dd 0x1f6c3e487cd1882 0x10c40f400b8faa) (w 0x3fc35284068027 0x96064811e803b 0x9e09780ad02b1 0xb7401cc1ab01e9)) (q (w 0x8c4117817e807f 0x2bf411881a48087 0x13613a8000808b 0x13e45f803301f9) (w 0x16627e81df0001 0x37243b488ed0ed9 0xd4424406b8ef6 0x408382dd117e))) (q (q (w 0x1dd412a806a806b 0x99c022406b8ef6 0x47c06b815902ee 0xd4000812f020e) (w 0x38402c4035821a 0xd340cb836e808b 0xdc08440598a2a 0x9c02c81a511a2)) (q (w 0x11406981b904ea 0xde01a8001026a 0x1c07a4059819a 0x3c0cb4007806e) (w 0x1c0ac80db08da 0x402c803501a6 0xcc00b4007806e 0x18e4312808701fe)))) (q (q (q (w 0xd340d387d90baa 0x1c055818304f2 0x37e43ec40358002 0x2ac01a81091046) (w 0x13b444b4035800e 0x379c6f08d49191a 0x134300870d0886 0x1c01280e30356)) (q (w 0x1e0708045006a 0x60c10a850b0e05 0x1e0038001006a 0x3d40f381b118f9) (w 0x13f40b780e1041e 0x40038181099e 0x14b42988b7a806b 0x3c14f870311a2))) (q (q (w 0x13ac01a80b10536 0x83c0d082170086 0x60427e80e102de 0xd60008007099e) (w 0x6740bd822b0425 0x945e040378302 0x9ac2a1831f082e 0x84c71d82450a5a)) (q (w 0x125c01b822b0486 0xd4091819d053e 0x1e00080070302 0x85c67a87191cd9) (w 0x34084402581c2 0x14a42988024806b 0x18340c183a903e6 0x1c00080e109fa))))) (q (q (q (q (w 0x1f34002875c804b 0x163ed8e5f0faa 0x8e403181e70389 0x83c285800f0cee) (w 0x40128183042a 0x13c0634025800e 0x41c16e80d505ba 0x357201bc1090b5e)) (q (w 0x189404b8e6315fe 0x142ea804912ba 0xdc4f1400591a2 0x2b41a68109000a) (w 0x13c433b81770696 0x1c306812f02b2 0xde000802504f6 0x83c33b81e71239))) (q (q (w 0x36c0c1800f0d0e 0x4003803701ea 0x1c29d805a806f 0x32400640438002) (w 0x2b41a68109000a 0x4bc0ac86770086 0x9413d80070c1a 0x1601b80ab0002)) (q (w 0x3600285c70001 0x10e32189d30b29 0x424021801d06b1 0x234429885df11ae) (w 0x85c007850b07da 0x340c1846f042a 0x183401b80ab000a 0x4012827b000e)))) (q (q (q (w 0x142c0138214800b 0x1438180010306 0x5c0348062800b 0x15c31989d90006) (w 0x6e2006c1830696 0x31c08440179c82 0x397c1f685df11ae 0x50c2898033001e)) (q (w 0x6e416e8017042e 0x534000815704be 0x3e0128007000a 0x1c2407380090991) (w 0x165439187190c8e 0xb41df808707c2 0x14e42ef80a1176e 0x9e420880730a62))) (q (q (w 0x85c1ca80070c1a 0x8da004c0010a26 0x2c6868049053e 0x2e0848417192e) (w 0x242ef80630a45 0x3940d5800b04f2 0x160406980d70192 0x534276860d02b6)) (q (w 0x9ec007800d0156 0x40038005035a 0x105401a4009804a 0x3c0558009019e) (w 0x1c3068005035a 0x272a002cc59004a 0x260e481c70312 0x2427e80750965)))))))) (q (q (q (q (q (q (q (w 0x70c306803d041e 0x17c156821300a2 0x1400080070302 0xa7c62c809c8013) (w 0xab410980090156 0x140c0800700be 0xc24e40058002 0x409784c6800f)) (q (w 0x445914009800a 0x50c67a868d042e 0x426381df00a6 0x24138400b800a) (w 0x3e000800500ce 0x56433b8053137d 0x4bc00280010016 0x762898000802f))) (q (q (w 0x33d439f822d00d5 0x85c00e86010e1a 0x7400a88be803b 0x6e4276800705ba) (w 0x5c0ab814d035a 0x9ec005860d0356 0x131c0028001001e 0x2572003c0050002)) (q (w 0xbc6e2805b11a2 0x32c61a8009004e 0x4005860d018a 0x26002800700a6) (w 0x2d3425e85650db9 0x240d683fd001a 0x32c61a80ab00ce 0x1400380c5001e)))) (q (q (q (w 0x131c000800b0c1a 0x1412680050002 0x1616289e68003 0xc42003c1a90001) (w 0x88c3a881ff124a 0x259c66b87508013 0x2e0d580010c02 0x3625f82b101fd)) (q (w 0x2c000807b133d 0x3e306800b8856 0x74c00aca0b0345 0x7601c8924802f) (w 0x960ea8a0b04d9 0x18e4178861310ed 0x2425b889b0532 0xc3c4cf88f1124a))) (q (q (w 0x7f46fd82a10d1a 0x1f467a87190446 0xe4004c60112ce 0x9e27d899f05ba) (w 0xfc41b8822908fd 0x2d6470a849f07e6 0x31ac14c88c5102e 0x1d9c3b180330076)) (q (w 0x1f7c40c882501d6 0x175436d84fb004e 0xb632d811a804f 0xbc41768619003e) (w 0x267c18787510402 0x1f0c3ed816b0446 0x9c3df87cf0fa6 0x33d4300868d12ce))))) (q (q (q (q (w 0x2a444d401f8a8a 0x1f416e801d112a 0x1c64111899f1bf6 0x76300896719ea) (w 0x174401980d118d5 0x1d9c7278ac103f6 0x209461b8013103e 0x743ef8819103a)) (q (w 0x33d438c85c90e16 0x9e5ca87c8803b 0xf841e1820106e2 0x393c1118ac10656) (w 0x1f6c0b589c70ba2 0x743e987c30faa 0x1804385871912ce 0x7600f85c919ea))) (q (q (w 0x7e11f82a10509 0x3e000800f0039 0x4ac3e98c530d01 0x33d43468bd70a8a) (w 0x16a4310860112ce 0xf846a8401d8002 0x2b04100832b177a 0x5ac2e88e4f0446)) (q (w 0x1f4c3ea87db138e 0x259c306801d0256 0x33d4300870b0e32 0x2f5c1d380010b92) (w 0x1d5a005c00b001e 0x1e410e85cb0a06 0x189425f893b001a 0x188400f87290baa)))) (q (q (q (w 0x1e4a006c14b0b52 0x1862007c07d111a 0x5c3a8401d805a 0x88c4cf863d0546) (w 0x227409682a8802f 0x140c0db814b0a6a 0x180447b8d8506aa 0x72016c16b0ba2)) (q (w 0x7f40e9802d0076 0x1f41518751001a 0x1a34111899f0c7a 0x18044b38cf50e32) (w 0x5ac478400d82d6 0x18044b381fe803b 0x8c389811a805b 0xcc2588c6a8047))) (q (q (w 0x137c227402f8002 0xc3c1768024806b 0x226c4cf80bb0012 0x1a342a287eb1102) (w 0xa64452400999ea 0x1a940848639010e 0x9605585d50c4a 0x3384111830f0f25)) (q (w 0x9442a87e3003e 0x24401d800902d6 0x13ec270863901fe 0x1754312800b0156) (w 0x18044b38cf50d1a 0x2600085a90c42 0x88c18782f10029 0x1f6c0b5801f19c2)))))) (q (q (q (q (q (w 0x243df87cf0fa6 0x259c67a868d0a8a 0x42d486210c02 0x205c2cc8b588013) (w 0x31ac5508299118a 0x1f0c41287670066 0x1b6c00487df1032 0x2ac27d80010baa)) (q (w 0xa043c940098016 0x3384111830f0542 0x1fac44080158c7a 0x88c187800e804b) (w 0x5ac306899f003e 0x259c67a868d004a 0x2442d486210c02 0x2ac00080090c72))) (q (q (w 0x7c00b400f8016 0x1a344b38621004b 0x151467a86010b52 0x1f4c0b587cf0f7e) (w 0x22007c001001e 0x18e2004c00f162a 0x4b2007c0ab1996 0xde6c285d10a66)) (q (w 0x3c0b5801f0019 0x242d486210016 0xf84013400d8002 0x393c49d83710792) (w 0x174419582231582 0x1f544e387db02d6 0x33d438c800d0fa6 0x400486010e1a)))) (q (q (q (w 0x3e0b58036801b 0x1f400788850049 0x22c01d879502d6 0x2ac31c84e101fe) (w 0x191c3368cf50d1a 0x16a45348d0d0cf6 0x654038400f8002 0x361439481f71782)) (q (w 0x14740d785a914d2 0x343433d816b003e 0x5ac686866d075e 0x1efc3e787d5138e) (w 0x342f4800f0fa6 0x3600480010016 0x267c0b482630b81 0x1ca467a868d0c7a))) (q (q (w 0x1ccc3398c370b52 0x1ca431c80790f52 0x2c05580ff0b52 0x240008d0d0c8e) (w 0x17a400687c30fbe 0x347c1318792801f 0x18f44cf822303f6 0x19b467a868d0026)) (q (w 0x30dc2d48a691a1a 0x3c40e88190fbe 0x1f0c31c80ff00f2 0x16a43238729001a) (w 0x2c00480ab1a1a 0x215400a40098002 0x21c0488109047a 0x10401986390d4a))))) (q (q (q (q (w 0x1f43238cf50d1a 0x66a005cd0d0cda 0x5440a9400d8166 0x7e4144400f8e0a) (w 0x36343800c8027 0x1a00ac4b70401 0x88c00a401f8c1a 0x468684bf0cda)) (q (w 0x964368108802b 0x10245d18d6712e5 0x7f4007869f0f52 0x1b3c336871900fa) (w 0x343467a82a30542 0x88c6fd899f0baa 0xb3433d8012801f 0x168a009ca091a1a))) (q (q (w 0x80413e81ab17da 0x267c2b485ed005a 0x19b405d82231bf6 0x9e2d487291a1a) (w 0x400a87bf0fb6 0xde004801f0a22 0x80410181d10045 0x9f403f85a48047)) (q (w 0x17b40a980170f52 0x19b42ba82a30542 0x2ec6fd899f0d2a 0x21542888d0d0016) (w 0x10443080410fc6 0x42a28037003e 0xbc448540378012 0x1efc2888ce10446)))) (q (q (q (w 0x1c6400087c90fb6 0x7c67a8d0d0d2a 0x2ea01bc0370012 0x1043f188611b32) (w 0x7c0048511002a 0x2ea00ac0370002 0x2401cc5111882 0x1f6c01b87bf0002)) (q (w 0x8a00ac015003e 0x13b41fe85a70506 0x1f4084800d159e 0x21c048809701fe) (w 0x12fc312866d0e52 0x42ea8d0d0b52 0x3401240238a8a 0x4a006c02309fa))) (q (q (w 0x2400a80010166 0xf0400740138066 0x3ec00981090002 0x3428880010016) (w 0x23d2005c009002a 0x295437a87cd0096 0x361a3850d08c2 0x9c0ed8033116d)) (q (w 0x1a543df8511109a 0x7c3ed80011a1a 0x541c6800b0012 0x5c13e87f4801f) (w 0x33846fd82ed0bda 0x343433686950176 0x343e5800f0f9a 0x1efc00a85110002))))))) (q (q (q (q (q (q (w 0x2400f87db0f9e 0xe2006c5450016 0x1f6c00680090f7e 0x2e000801f0016) (w 0x440c87df0ecd 0x2c3e1800118d6 0xbc06487a4801b 0x1f7c3e1876719a6)) (q (w 0x468686951032 0x118c1c1847e801f 0x10141ab83f11a5e 0x205c70a849f14aa) (w 0xf0440c87c3001e 0x143408485d50db6 0x20940988009001a 0x362a2801f0016))) (q (q (w 0x88c31e80a9133d 0x33d438c8d0d0d2a 0x20943ef8511001f 0x7c000800d103e) (w 0x2da004c00b0012 0x442f860d0a22 0x1d40b0400b8c1a 0x61402f400d830a)) (q (w 0x240008dfb053e 0x2502005c00b0c1e 0x4e0208d0d0dde 0x400ac22310be) (w 0x9611180128047 0x363ec800d0011 0x188c0ae8e33071d 0x4040f280dd028a)))) (q (q (q (w 0x13ec306822104e6 0x22013c0090016 0x18e2011c0270046 0x197405586170126) (w 0x6ac0e9811b01ea 0x1d9c0b1803b11e2 0x4c0fe805f10a2 0x267c111829f05ba)) (q (w 0x33d438c85451bf6 0x4686866d00fa 0x2009c0230012 0x28e4009c013066e) (w 0x14d41ad883e8047 0x267c4f98de312ba 0x1efc6ee80230fb6 0x2c3e987c90f9e))) (q (q (w 0x4e00080130446 0x4004860d0029 0x267c38c80a8802b 0x216c011ccf51bf6) (w 0x27042dd86a2804f 0xfcc68f883f15a2 0x1c7c2778b1b14d2 0x33d42d48dfb133e)) (q (w 0x21543f1886110b6 0x2c111802510b2 0x5400980010012 0x183472187da8017) (w 0x1f543ec80010446 0x2e009800b0f92 0x36aa009c00900ca 0x204200ac5030a0a))))) (q (q (q (q (w 0x17c413684e70cc2 0x21ac4d786650ae6 0x88c13180a905e2 0x34343368dfb133e) (w 0x467a8719002a 0xd9421b8298804b 0x64c59089cf081e 0x1d9a017c4fb0232)) (q (w 0x464446809f062a 0x4686866d00fa 0x4e00980090016 0x240058119001a) (w 0x24005802f001b 0x14cc0d78402805f 0xde28d851f0ea2 0xdc0b1805f0fb1))) (q (q (w 0xa7c3e787bf087e 0x267c13181191a3e 0x19b44e383c11bf6 0x1f4c2d48a691a1a) (w 0x4c01787d5001a 0x26004800b0002 0x2e01681ab0199 0x17d2004cc590011)) (q (w 0x3612c810705ba 0x4e0d580330059 0xb608482f90011 0x1d343d68e1d10fd) (w 0x1e7443883eb011e 0x10fc11184e510c2 0x6c0a081ba805f 0x2400c8001005e)))) (q (q (q (w 0x72a00dc02d0c1a 0x118437a402d82b6 0x12ea017c009179e 0x4540cc855b0266) (w 0xbc08480cd0026 0x4111860d0012 0x32009c01b11a2 0x6c00980cd005a)) (q (w 0x6ac037400d8002 0x3400d8223019a 0x2d7c698400d8002 0x30d42ea894b133e) (w 0x32c00dc0c50027 0x24000800d005b 0x22408a400d8c1a 0x240008d0d0132))) (q (q (w 0x1834016800d005f 0x332006c0090002 0xf7c29784fd0ab6 0x241a58a6300aa) (w 0x334c3be402d801a 0xde31e82a50f3a 0x88c0aa801d1489 0x6ac00c80370282)) (q (w 0x18346868695019a 0x401680550222 0x229200ec00d0012 0xbcc3d7402d8136) (w 0x30d4697899f10fe 0x3401681090c1a 0x7406580c50156 0x3403280010012)))))) (q (q (q (q (q (w 0xcc111800a801b 0x2400081170222 0x3145a6400b801a 0x74015800a803b) (w 0x6a4005c00d0012 0x6ac0af400d8002 0x19b467081ff05ba 0xbc006402d8d2a)) (q (w 0xe617581d8805f 0x88c01c85db01e5 0x32c062800d0002 0x2e0058009005e) (w 0x32c00589cf0231 0x44004800d005e 0x137c3c240098012 0x393447c868908ce))) (q (q (w 0x343433d81090042 0xd2005c5a914d2 0x45c030400d8666 0x316400f401d803a) (w 0x6ac05581c2803f 0x1f6402080831196 0x411180090422 0xbe14f80808043)) (q (w 0x7c62c80090042 0xa94409401f8c1a 0x37ec00040218f16 0x149a01ccc59006b) (w 0x315401080010446 0x3432010cc590072 0x343ca40318062 0x25f43108001054a)))) (q (q (q (w 0xbc01a400d94d2 0x840048c59005f 0xe61528dfa8043 0xd201ec77f0f86) (w 0x119c37a4035854a 0x32c04d835e8083 0x43401989fe8087 0x1160008115020e)) (q (w 0x10bc0a381f101e1 0x2140a2804701ba 0x11e402285af01a6 0x18341b18443021e) (w 0x10c03980010446 0x26c00d80090042 0x10c30684430002 0x562021c0090042))) (q (q (w 0xe2c06e80a11aaa 0x19e40a2814d0f42 0x2022c00909ee 0x337c005c0cb0016) (w 0x11e04380210196 0xfac005875b1c15 0xb437886bf0212 0xcc00081170446)) (q (w 0x11c065810f04fe 0x1eb43a6400b8042 0x204c47c808f027a 0x32c022800b0f16) (w 0x10c30681090002 0x14ec40a402d8042 0x13dc0a680dd02b2 0x18f2022c4f70592))))) (q (q (q (q (w 0x34343748695001a 0xfac0008049179a 0x254c739400d9446 0x45c01983eb0092) (w 0x34043810f022a 0x3601080010446 0x4a023c8f90399 0x11c00680c5169a)) (q (w 0x424306802d008a 0x401080090086 0x4c51180068027 0x244c06183b68027) (w 0x23744d489d31296 0x1a443498d81186a 0x110c31e8d5f0d1a 0x32c127402d87d6))) (q (q (w 0x25dc70a879c8087 0x110c1f5802d054a 0x183400c80431cca 0x4c00080210446) (w 0x299c412402d8012 0x1bac15289d3103e 0x88c23383e9051a 0x1e0418c404387d6)) (q (w 0x10e11183eb0086 0x10c3f1802710c1 0x6c00640278446 0x183401385110016) (w 0x400980210022 0x216a005c02d0212 0x21543f18861017e 0x4430680190016)))) (q (q (q (w 0x4c00080210012 0x351c0088dfa8017 0x2e01080010016 0x2c0158009005e) (w 0x2434700400b8042 0x1e443c0878f001b 0xcc400080290986 0x2cc01980090a1e)) (q (w 0x2092008c50d08c2 0x1f7c40c8817001a 0xf0410880010022 0xcc004850f0662) (w 0x3628684610166 0x1f0c62f8b2d0e99 0x1184111800d0efe 0x4287850d0662))) (q (q (w 0x2400583c10422 0x13dc14c400d803e 0x21c43c080228023 0x14444b782230cc6) (w 0xa9414940138212 0x5c200dc0010012 0x2400881090026 0x3457b803d0002)) (q (w 0x2c00f83c10422 0x2ea009c0010012 0x1e043ce87970ad6 0x223a010c0010036) (w 0xd5c23185730076 0x2ec25f8e150d62 0x1e043ce878f14aa 0x6e000801b0f22))))))))) (q (q (q (q (q (w 0x6c3c28125102d 0x2bdc08485111616 0x84400f800d0026 0x4e004800b0782) (w 0x8401d80251049 0x19b403e803d097e 0x42457b80131a1a 0xf041088001001a)) (q (w 0x144400f80090016 0x4e20a8b26801b 0x95c01b80ab1c05 0xe3465e800103b6) (w 0x13042618a8e8037 0x6c71a80330446 0x10200dc00b0002 0x32f400d878507c2))) (q (q (w 0xe340098af70212 0x7c00483c10422 0x1f4a00dc00b001a 0x6c3bf87c3011a) (w 0x8441c6801315ee 0x400580090782 0x3e44564013801a 0xd240c8838707b2)) (q (w 0x2420a8b1d02ba 0x401880208037 0x1e2402e40218012 0x36ac0a987350a66) (w 0x1c6415382f115a2 0x33d46fd854b133e 0x207440f88250ad6 0x843ef88190f0a)))) (q (q (q (w 0x6c0848af7007a 0xf0410880010026 0x3400f80090016 0xe401887948027) (w 0x1e4a00dc0090002 0xec15382f102ce 0x37ec4cf86b10cda 0x209468684bf0a96)) (q (w 0x20643c2881d102e 0x4111801b0fbe 0x24415187928037 0x307a010c263199e) (w 0x1f401087850146 0x331c38c866d002a 0x33d46868dfb133e 0x2c1e082110036))) (q (q (w 0xf400082230012 0x2c1e082110002 0x4c006801f0012 0x2c1e08211000e) (w 0x237a006cc590012 0x8ec0b185b30ba6 0x41118a3f11fe 0x4e047800909ee)) (q (w 0x15cc1518ad11021 0x2ec6fd899f14aa 0x1e443c0879d0f1e 0x144400080110026) (w 0x4600481090c1a 0x1e043ce800f0f2d 0x18342888011006a 0x3400c80010182))))) (q (q (q (q (w 0x2400583c10422 0x2c1e08211000e 0x154258400f8012 0xa8400b40118196) (w 0x31418d8155000a 0x19b401b801500fa 0x343434686e50e32 0x84400c854519ea)) (q (w 0x3c00080090782 0x1834005800d0022 0x20944e0881e8023 0x34346fd867b0cd2) (w 0x16c40e785b90932 0x303c11d80870006 0xf0410880cb037e 0x183400484f90002))) (q (q (w 0x2c006800f0022 0x17d401f88f08007 0x31418d80050446 0x241e08211006e) (w 0xc67a86e50d1a 0x4005800d0c1a 0x1e6406c4005801e 0x36ac5688c1f0a66)) (q (w 0x152c2b5840d1c9e 0x207440b8825103e 0x5403e80050f0a 0x343438c873f0cda) (w 0x41e0821119ea 0x3c30680030012 0x84400380110016 0x74004800b0782)))) (w 0xb001a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h60 h61 h67 h69 h76 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539051 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4026,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1154 u31 31) u55 55),Z2067,(R u128 Z3217 128)⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1349,(R Z2299 u61 61),Z3589⟩,⟨(R Z749 u31 31),(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨Z961,Z1874,(R Z2801 u120 120),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4047,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1190 32),(R u34 Z2119 34),Z3333⟩,⟨⟨(R (R Z561 u73 73) u76 76),Z4161,(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,(R u32 Z1395 32),(R u48 Z2333 48),Z3639⟩,⟨Z782,(R u98 Z1737 98),Z2623,Z3831⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨Z320,Z4083,Z320,Z320⟩,Z1242,Z2172,Z3463⟩,⟨Z639,(R Z1468 u31 31),(R Z2377 u112 112),Z3697⟩,⟨Z805,Z1780,(R Z2696 u120 120),Z3874⟩,⟨Z1051,Z1958,(R Z2991 u60 60),Z3963⟩⟩,⟨⟨⟨Z378,Z4113,Z378,Z378⟩,(R u18 Z1297 18),Z2223,Z3525⟩,⟨Z701,(R u32 Z1502 32),(R u48 Z2450 48),Z3749⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1827 98),(R Z2749 u119 119),Z3900⟩,⟨(R u82 Z1107 82),Z2011,(R u128 Z3115 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4031,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1161,Z2080,(R Z3228 u125 125)⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,(R (R Z1366 u31 31) u59 59),Z2309,Z3596⟩,⟨Z755,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨(R u18 Z971 18),Z1881,(R u56 Z2872 56),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,(R u32 Z1199 32),(R u34 Z2131 34),Z3341⟩,⟨Z590,(R u32 Z1411 32),(R u48 Z2343 48),Z3649⟩,⟨(R u48 Z786 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨Z1021,Z1929,Z2946,Z3947⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4093,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1256,(R Z2191 u59 59),Z3488⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3718⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1790 67),Z2710,Z3879⟩,⟨(R (R Z1070 u69 69) u81 81),Z1971,Z2997,Z3969⟩⟩,⟨⟨⟨Z398,Z4118,Z398,Z398⟩,(R u18 Z1306 18),(R u48 Z2236 48),Z3540⟩,⟨Z713,Z1510,(R (R u48 Z2459 48) u64 64),Z3760⟩,⟨Z926,(R u98 Z1838 98),Z2753,Z3906⟩,⟨(R u82 Z1114 82),(R u56 Z2017 56),Z3177,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4036,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1179 u95 95) u119 119),Z2093,Z3317⟩,⟨⟨Z524,Z4151,Z524,Z524⟩,Z1381,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2594,Z3809⟩,⟨(R u18 Z983 18),(R (R Z1901 u69 69) u97 97),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4058,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1214,(R u98 Z2148 98),Z3397⟩,⟨Z628,(R (R Z1441 u76 76) u96 96),Z2361,Z3665⟩,⟨(R u48 Z790 48),Z1754,Z2647,Z3847⟩,⟨Z1032,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z336,Z4103,Z336,Z336⟩,Z1265,Z2198,Z3495⟩,⟨(R (R Z669 u69 69) u73 73),Z1490,(R u63 Z2394 63),Z3724⟩,⟨(R u18 Z890 18),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u18 Z1077 18),(R Z1984 u55 55),Z3017,Z3974⟩⟩,⟨⟨⟨Z402,Z4123,Z402,Z402⟩,(R u82 Z1323 82),Z2257,Z3559⟩,⟨Z722,(R u32 Z1515 32),Z2511,Z3764⟩,⟨(R Z941 u3 3),Z1852,Z2762,Z3911⟩,⟨(R u82 Z1121 82),(R u56 (R u48 Z2025 48) 56),Z3197,(R Z4013 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4042,Z159,Z159⟩,(R u32 Z1184 32),(R (R Z2114 u73 73) u97 97),Z3323⟩,⟨⟨(R u67 Z555 67),(R Z4156 u60 60),(R u67 Z555 67),(R u67 Z555 67)⟩,(R Z1391 u123 123),Z2329,Z3632⟩,⟨Z778,(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),Z2920,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z310,(R Z4063 u60 60),Z310,Z310⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2157 98),Z3445⟩,⟨Z633,Z1447,Z2365,Z3683⟩,⟨(R u32 Z794 32),(R Z1770 u3 3),Z2681,Z3861⟩,⟨Z1043,(R u98 Z1948 98),Z2965,Z3958⟩⟩,⟨⟨⟨Z346,Z4108,Z346,Z346⟩,(R (R Z1285 u73 73) u81 81),(R Z2218 u111 111),Z3505⟩,⟨Z685,(R Z1498 u125 125),(R u63 Z2401 63),Z3737⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),Z2736,(R Z3895 u76 76)⟩,⟨(R u18 Z1088 18),(R Z2006 u111 111),Z3111,(R Z3979 u60 60)⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,Z2281,Z3577⟩,⟨Z729,Z1534,(R (R Z2537 u81 81) u97 97),Z3784⟩,⟨(R u67 Z951 67),Z1866,Z2787,(R Z3916 u60 60)⟩,⟨Z1135,Z2044,(R (R Z3201 u61 61) u64 64),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4027,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1155 u31 31) u55 55),Z2070,(R u128 Z3218 128)⟩,⟨⟨(R Z484 u2 2),Z4142,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1355,(R Z2300 u61 61),Z3591⟩,⟨(R Z750 u31 31),(R u32 Z1617 32),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R u67 Z962 67),Z1875,(R Z2802 u120 120),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4048 u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u34 Z2122 34),Z3335⟩,⟨⟨Z575,(R Z4165 u60 60),Z575,Z575⟩,(R u32 Z1399 32),Z2339,Z3641⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),Z2630,Z3832⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4087,(R Z322 u3 3),(R Z322 u3 3)⟩,Z1247,Z2174,Z3464⟩,⟨Z643,(R (R Z1469 u31 31) u61 61),(R Z2378 u112 112),Z3703⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R u67 Z1781 67),(R Z2699 u120 120),Z3875⟩,⟨Z1053,Z1959,Z2992,Z3964⟩⟩,⟨⟨⟨Z379,Z4114,Z379,Z379⟩,(R u18 Z1299 18),(R u48 Z2224 48),Z3536⟩,⟨Z704,(R u32 Z1503 32),(R u48 Z2453 48),Z3756⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3901⟩,⟨(R u82 Z1108 82),(R u48 Z2013 48),(R u128 Z3116 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4032 u60 60),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1167,Z2086,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z518,Z4148,Z518,Z518⟩,(R (R Z1367 u31 31) u59 59),Z2311,Z3613⟩,⟨Z761,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨(R u18 Z972 18),Z1886,(R u56 Z2875 56),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,(R u56 (R u32 Z1200 32) 56),(R u34 Z2132 34),Z3382⟩,⟨Z618,(R Z1418 u60 60),(R u48 Z2344 48),Z3651⟩,⟨(R u48 (R u32 Z787 32) 48),Z1746,(R Z2644 u123 123),Z3839⟩,⟨Z1023,(R u98 Z1932 98),Z2947,Z3949⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4097,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1259,(R Z2193 u59 59),Z3489⟩,⟨Z660,Z1478,(R u63 (R u48 Z2388 48) 63),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1791 67),Z2719,Z3880⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z1979 u55 55),Z2998,Z3970⟩⟩,⟨⟨⟨Z399,Z4119,Z399,Z399⟩,(R u82 Z1316 82),(R u48 Z2241 48),Z3542⟩,⟨Z718,(R u32 Z1512 32),(R (R u48 Z2460 48) u64 64),Z3761⟩,⟨Z935,(R u98 Z1839 98),(R u56 Z2755 56),Z3907⟩,⟨(R u82 Z1115 82),(R u56 (R u48 Z2019 48) 56),Z3194,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4038,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1180 u95 95) u119 119),Z2096,Z3318⟩,⟨⟨Z525,Z4152,Z525,Z525⟩,(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2597,Z3810⟩,⟨(R u18 Z984 18),(R (R Z1903 u69 69) u97 97),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2151 98),Z3399⟩,⟨Z630,(R (R Z1443 u76 76) u96 96),Z2362,Z3670⟩,⟨(R u32 Z791 32),Z1763,(R u56 Z2653 56),Z3848⟩,⟨Z1037,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4104,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1268,Z2200,Z3496⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3726⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u18 Z1081 18),Z1985,(R u128 Z3108 128),Z3975⟩⟩,⟨⟨⟨Z403,Z4125,Z403,Z403⟩,(R u82 Z1325 82),(R (R Z2271 u76 76) u112 112),Z3560⟩,⟨Z723,(R u32 Z1516 32),Z2512,Z3765⟩,⟨Z948,Z1854,(R u56 Z2767 56),Z3912⟩,⟨Z1129,(R u56 (R u48 Z2028 48) 56),(R (R Z3198 u61 61) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z4043,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u56 Z1186 56),(R (R Z2115 u73 73) u97 97),Z3325⟩,⟨⟨(R u67 Z556 67),Z4157,(R u67 Z556 67),(R u67 Z556 67)⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2330 48),Z3633⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z2921,(R (R Z3938 u60 60) u76 76)⟩⟩,⟨⟨⟨Z314,Z4064,Z314,Z314⟩,Z1235,(R u98 Z2160 98),Z3456⟩,⟨Z634,Z1453,Z2374,Z3684⟩,⟨(R u48 Z795 48),Z1777,Z2682,Z3866⟩,⟨Z1044,(R u98 Z1949 98),Z2971,(R Z3959 u60 60)⟩⟩,⟨⟨⟨Z353,Z4109,Z353,Z353⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2219 u111 111) u123 123),Z3517⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),(R u63 Z2402 63),Z3739⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2745,Z3896⟩,⟨(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),Z3112,Z3980⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,Z2283,Z3579⟩,⟨Z735,Z1535,(R (R Z2538 u81 81) u97 97),Z3787⟩,⟨Z952,Z1867,Z2788,Z3917⟩,⟨Z1141,(R (R Z2063 u112 112) u120 120),(R u128 Z3214 128),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4028,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1156,Z2076,(R u128 Z3219 128)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z4143,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3593⟩,⟨Z751,(R u32 Z1618 32),(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u67 Z963 67),Z1877,(R Z2805 u120 120),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4049,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u56 Z1192 56),(R u34 Z2125 34),Z3337⟩,⟨⟨Z584,Z4166,Z584,Z584⟩,(R u32 Z1400 32),(R u48 Z2341 48),Z3642⟩,⟨(R u48 Z784 48),(R u98 Z1740 98),Z2636,Z3833⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4088,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1248,Z2179,Z3465⟩,⟨Z647,(R (R Z1470 u31 31) u61 61),(R Z2379 u112 112),Z3706⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R u67 Z1782 67),Z2700,Z3877⟩,⟨Z1058,Z1962,Z2994,Z3965⟩⟩,⟨⟨⟨Z395,Z4116,Z395,Z395⟩,(R u18 Z1302 18),(R u48 Z2228 48),Z3538⟩,⟨Z705,(R u32 Z1504 32),(R (R u48 Z2456 48) u64 64),Z3758⟩,⟨Z922,(R u98 Z1836 98),(R Z2751 u125 125),Z3902⟩,⟨(R u82 Z1109 82),(R u56 Z2014 56),Z3117,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4033,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R Z1176 u95 95),Z2089,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z519,(R Z4149 u60 60),Z519,Z519⟩,Z1369,Z2320,Z3614⟩,⟨(R Z772 u111 111),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R u18 Z974 18),Z1892,(R u56 Z2878 56),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,(R u56 (R u32 Z1202 32) 56),(R u34 Z2134 34),Z3385⟩,⟨Z621,Z1424,(R u48 Z2345 48),Z3661⟩,⟨Z788,Z1751,(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨Z1025,(R u98 Z1936 98),Z2948,Z3950⟩⟩,⟨⟨⟨Z334,(R Z4099 u60 60),Z334,Z334⟩,Z1260,(R Z2195 u59 59),Z3491⟩,⟨(R (R Z665 u69 69) u73 73),Z1479,(R u63 (R u48 Z2390 48) 63),Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1792 67),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z1982 u55 55),Z3015,Z3971⟩⟩,⟨⟨⟨Z400,Z4121,Z400,Z400⟩,(R u82 Z1319 82),(R Z2247 u60 60),Z3543⟩,⟨Z720,(R u32 Z1513 32),Z2488,Z3762⟩,⟨(R Z938 u3 3),(R u98 Z1841 98),(R u56 Z2756 56),Z3908⟩,⟨(R u82 Z1119 82),(R u48 Z2020 48),Z3195,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4039,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1181 u95 95) u119 119),Z2102,Z3319⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,(R (R Z1389 u95 95) u123 123),(R Z2327 u125 125),Z3619⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2598,Z3813⟩,⟨(R u18 Z985 18),(R (R Z1904 u69 69) u97 97),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z308,Z4060,Z308,Z308⟩,(R (R Z1232 u96 96) u120 120),(R u98 Z2152 98),Z3412⟩,⟨Z631,(R (R Z1445 u76 76) u96 96),Z2363,Z3671⟩,⟨(R u48 Z792 48),(R Z1768 u3 3),(R u56 Z2654 56),Z3849⟩,⟨Z1038,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4106,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1274,Z2211,Z3498⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3733⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2732,Z3885⟩,⟨(R u18 Z1083 18),Z1988,(R u128 Z3109 128),Z3976⟩⟩,⟨⟨⟨Z404,Z4126,Z404,Z404⟩,(R u82 Z1329 82),(R (R Z2275 u76 76) u112 112),Z3572⟩,⟨Z724,Z1532,Z2513,Z3773⟩,⟨(R u67 Z949 67),Z1855,(R u56 Z2768 56),Z3913⟩,⟨Z1130,(R u56 (R u48 Z2031 48) 56),(R (R Z3199 u61 61) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1187 32),(R (R Z2116 u73 73) u97 97),Z3327⟩,⟨⟨Z557,Z4159,Z557,Z557⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2331 48),Z3635⟩,⟨(R u32 Z780 32),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),Z2922,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z315,Z4079,Z315,Z315⟩,Z1236,(R u98 Z2161 98),Z3460⟩,⟨Z637,Z1455,Z2375,Z3686⟩,⟨(R u48 (R u32 Z796 32) 48),Z1778,(R Z2694 u120 120),Z3868⟩,⟨Z1046,(R u98 Z1950 98),Z2972,Z3960⟩⟩,⟨⟨⟨Z361,Z4111,Z361,Z361⟩,Z1288,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z695,Z1500,(R u48 Z2446 48),Z3741⟩,⟨(R u82 Z912 82),(R u34 Z1814 34),(R (R Z2747 u119 119) u125 125),Z3897⟩,⟨(R u18 Z1094 18),(R (R Z2009 u111 111) u119 119),Z3113,Z3981⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z4131 u60 60),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1343,Z2285,Z3582⟩,⟨(R Z747 u31 31),Z1536,(R (R Z2539 u81 81) u97 97),Z3789⟩,⟨(R u67 Z953 67),Z1868,Z2789,(R Z3918 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2064,(R u128 Z3215 128),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4029,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1158,Z2077,Z3222⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,(R (R Z1364 u31 31) u59 59),Z2307,Z3594⟩,⟨Z752,(R u32 Z1620 32),(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨Z970,Z1880,(R u56 Z2871 56),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u56 (R u32 Z1197 32) 56),(R u34 Z2128 34),Z3339⟩,⟨⟨Z587,(R Z4167 u60 60),Z587,Z587⟩,(R u32 Z1406 32),(R u48 Z2342 48),Z3644⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4091,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1251,Z2185,Z3467⟩,⟨Z648,(R (R Z1471 u31 31) u61 61),(R Z2381 u112 112),Z3716⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1789,Z2706,Z3878⟩,⟨Z1064,Z1965,Z2995,Z3967⟩⟩,⟨⟨⟨Z396,Z4117,Z396,Z396⟩,(R u18 Z1303 18),(R u48 Z2230 48),Z3539⟩,⟨Z706,Z1507,(R (R u48 Z2458 48) u64 64),Z3759⟩,⟨Z924,(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),Z3904⟩,⟨(R u82 Z1113 82),(R u48 Z2016 48),(R Z3121 u123 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4034,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1177 u95 95) u119 119),Z2091,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z522,(R Z4150 u60 60),Z522,Z522⟩,Z1370,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨(R (R Z773 u95 95) u111 111),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨(R u18 Z981 18),(R (R Z1900 u69 69) u97 97),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4057,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1211,(R u98 Z2145 98),Z3395⟩,⟨Z622,Z1429,Z2354,Z3663⟩,⟨(R u32 Z789 32),Z1752,(R (R Z2646 u119 119) u123 123),Z3842⟩,⟨Z1027,(R u98 Z1937 98),Z2958,Z3951⟩⟩,⟨⟨⟨Z335,Z4101,Z335,Z335⟩,Z1262,(R Z2196 u59 59),Z3493⟩,⟨(R (R Z666 u69 69) u73 73),Z1481,(R u63 (R u48 Z2392 48) 63),Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨Z1076,(R Z1983 u55 55),Z3016,Z3973⟩⟩,⟨⟨⟨Z401,(R Z4122 u60 60),Z401,Z401⟩,(R u82 Z1322 82),Z2252,Z3553⟩,⟨Z721,(R u32 Z1514 32),Z2499,Z3763⟩,⟨(R Z940 u3 3),Z1850,(R u56 Z2757 56),Z3910⟩,⟨(R u82 Z1120 82),(R u56 Z2021 56),Z3196,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4040,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1182,(R (R Z2112 u73 73) u97 97),Z3321⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),Z2610,Z3823⟩,⟨(R u82 Z997 82),Z1905,Z2912,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z309,Z4062,Z309,Z309⟩,(R (R Z1233 u96 96) u120 120),(R u98 Z2154 98),Z3439⟩,⟨Z632,(R (R Z1446 u76 76) u96 96),Z2364,Z3680⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1769 u3 3),(R Z2671 u60 60),Z3854⟩,⟨Z1039,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4107,(R u67 Z345 67),(R u67 Z345 67)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨Z679,(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3735⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2733,Z3886⟩,⟨(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),(R u128 Z3110 128),Z3978⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1334 82),Z2276,Z3575⟩,⟨Z725,Z1533,Z2525,Z3774⟩,⟨Z950,Z1860,Z2778,Z3915⟩,⟨Z1132,Z2041,(R (R Z3200 u61 61) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4045,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1189 56),Z2117,Z3328⟩,⟨⟨(R u67 Z558 67),(R Z4160 u60 60),(R u67 Z558 67),(R u67 Z558 67)⟩,Z1394,(R u48 Z2332 48),Z3637⟩,⟨(R u48 Z781 48),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R u82 Z1008 82),(R u34 Z1912 34),Z2932,Z3940⟩⟩,⟨⟨⟨Z316,Z4081,Z316,Z316⟩,Z1239,Z2170,Z3462⟩,⟨Z638,Z1464,(R Z2376 u112 112),Z3688⟩,⟨(R u48 (R u32 Z797 32) 48),(R u67 Z1779 67),(R Z2695 u120 120),Z3873⟩,⟨Z1048,Z1955,(R Z2989 u60 60),Z3961⟩⟩,⟨⟨⟨Z377,(R Z4112 u60 60),Z377,Z377⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨Z700,(R u32 Z1501 32),(R u48 Z2448 48),Z3745⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3898⟩,⟨(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),(R u128 Z3114 128),Z3983⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4132,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1344,(R Z2297 u61 61),Z3587⟩,⟨(R Z748 u31 31),(R Z1548 u96 96),Z2541,Z3791⟩,⟨(R u67 Z960 67),Z1872,(R Z2800 u120 120),(R Z3919 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2065,(R u128 Z3216 128),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
