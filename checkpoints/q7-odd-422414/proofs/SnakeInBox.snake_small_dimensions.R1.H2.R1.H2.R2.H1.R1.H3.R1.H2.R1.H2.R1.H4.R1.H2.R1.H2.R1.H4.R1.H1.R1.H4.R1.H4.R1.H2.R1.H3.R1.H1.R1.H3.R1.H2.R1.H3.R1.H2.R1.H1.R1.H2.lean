import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2577915 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6862972516324592599178) (lf 16443482325) (lf 3162411)) (node (lf 11745239183) (lf 102816485367955) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 17044376608779) (lf 1135011022429913244) (lf 59930565173323) (lf 85772107743256)) (node (lf 86871888822416) (lf 7315497035) (lf 112434676543674628493180980) (lf 16912449571))) (node (node (lf 4764852231) (lf 15906250925) (lf 53332287332377) (lf 3506487)) (node (lf 11879456911) (lf 9002857885867424759956) (lf 139103053652125) (lf 3375473)) (node (lf 87421711769739) (lf 11953940565911115726914) (lf 68726792478765) (lf 10940022812)) (node (lf 1417379) (lf 114362766901390) (lf 1711436585126035516) (lf 13087752250))) (node (node (lf 756688309946753158) (lf 96768768655502) (lf 52233044189211) (lf 3547567)) (node (lf 7748434236364146507923) (lf 103916399648939) (lf 15101305049) (lf 3539321)) (node (lf 8043492070650799079562) (lf 5973286983) (lf 9298240007368016167116) (lf 10603724830)) (node (lf 96218610196615) (lf 15101206729) (lf 3350935) (lf 16107044928))) (node (node (lf 13624500363) (lf 132503030849709) (lf 120960977617050) (lf 3293523)) (node (lf 10256524826167014998022) (lf 33539064438813) (lf 7047241767) (lf 85771570872336)) (node (lf 1288081172555022350) (lf 1663051) (lf 132506990543024) (lf 1335360)) (node (lf 1400875) (lf 14295916691) (lf 3490073) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 16912449637) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 14564352199) (lf 3408175)) (node (lf 96217938911367) (lf 4094074931) (lf 123709890977949) (lf 3457383)) (node (lf 32437539397643) (lf 175926223011888) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 123155772539024) (lf 7315628109) (lf 7852597337) (lf 11677491246))) (node (node (lf 9597689991) (lf 26941189349391) (lf 5973286937) (lf 3440955)) (node (lf 3422724115) (lf 170427658059798) (lf 6510338139) (lf 3539313)) (node (lf 120407060603027) (lf 1745097) (lf 110016824881924623630630988) (lf 13087506460)) (node (lf 1876137) (lf 1712209) (lf 139104597278908) (lf 15369453626))) (node (node (lf 1812062219) (lf 26941189365777) (lf 50033349713947) (lf 3260741)) (node (lf 86321931657363) (lf 103366643826858) (lf 7718396003) (lf 3391869)) (node (lf 10478164998020038606868) (lf 5436416009) (lf 1974385) (lf 123155906297886)) (node (lf 1384489) (lf 15101206673) (lf 3514795) (lf 14631329882))) (node (node (lf 17043571204107) (lf 797232803100295312) (lf 53332555817045) (lf 3359067)) (node (lf 10671546515) (lf 68723839311925) (lf 196819158614054) (lf 95667175669776)) (node (lf 10671546511) (lf 12175328511995280900106) (lf 63228563054643) (lf 14631067738)) (node (lf 58827026554891) (lf 1744981) (lf 3391773) (lf 128657491050586)))) (node (node (node (node (lf 1335443) (lf 138554169589866) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 1777815) (lf 3211569)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 121510733389981) (lf 3441003)) (node (lf 50029859659795) (lf 614467) (lf 129758144512202) (lf 123155503644696)) (node (lf 417827) (lf 14832771277) (lf 25233784920) (lf 11677769774))) (node (node (lf 11208351879) (lf 1360113478899384334) (lf 15101272265) (lf 3277117)) (node (lf 5570453523) (lf 33539064487979) (lf 1843297) (lf 3342709)) (node (lf 102815008776339) (lf 1876181) (lf 139104396091627) (lf 128653330300956)) (node (lf 1026919682631073954) (lf 62128917192777) (lf 3187075) (lf 138550948364346))) (node (node (lf 5033385995) (lf 62126769446959) (lf 12765561280206010400794) (lf 3211591)) (node (lf 1237015) (lf 102816283967642) (lf 827491) (lf 3359103)) (node (lf 14832345237) (lf 14564270279) (lf 1657386792527921232) (lf 131951999451166)) (node (lf 11879653543) (lf 132506252353681) (lf 3211535) (lf 1597541))) (node (node (lf 25840603750411) (lf 7717953587) (lf 68725718605909) (lf 3211615)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 860233) (lf 119856431841296)) (node (lf 15100797085) (lf 15772377291) (lf 1666395090623021106) (lf 1335397)) (node (lf 90068884532266470469812234) (lf 7852466261) (lf 3490079) (lf 15033213024)))) (node (node (node (lf 1006706695) (lf 11879686315) (lf 1630359) (lf 3359031)) (node (lf 82209907429028706310520840) (lf 12685090997) (lf 139103322218701) (lf 3244397)) (node (lf 50031738707987) (lf 1663171) (lf 1941613) (lf 131951596797976)) (node (lf 1466531) (lf 14027415695) (lf 68726792364093) (lf 11677876270))) (node (node (lf 13356032135) (lf 96218744414351) (lf 123709622395033) (lf 3440961)) (node (lf 14161207443) (lf 1414163272303001642) (lf 1585320401457348696) (lf 3424633)) (node (lf 120409073901723) (lf 1646791) (lf 139104127639725) (lf 10603487262)) (node (lf 335911) (lf 12396716465226405969936) (lf 3260675) (lf 15033172032))) (node (node (lf 11476787339) (lf 35737416572945) (lf 121510733373595) (lf 3244363)) (node (lf 2080579607) (lf 35738222026781) (lf 1876195) (lf 3473791)) (node (lf 17044242358287) (lf 15638077641) (lf 132507057856689) (lf 11678277678)) (node (lf 15637815465) (lf 63227623530515) (lf 3178773) (lf 16107044931))) (node (node (lf 9731956875) (lf 7718002739) (lf 53332555767837) (lf 3440993)) (node (lf 10268893321) (lf 139100906021021) (lf 132506789159081) (lf 128652524994576)) (node (lf 10537345169) (lf 8634058123378647646346) (lf 7852679221) (lf 16107044899)) (node (lf 102816082649227) (lf 14832804051) (lf 3227941) (lf 15033319520))))) (node (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 8633859947400709554314) (lf 14832803989) (lf 3309867)) (node (lf 96217938911371) (lf 102266662445218) (lf 123709890978005) (lf 3359079)) (node (lf 32437673631771) (lf 1135011022429847708) (lf 59930565173291) (lf 86871619387416)) (node (lf 1008893188419813520) (lf 5167996941) (lf 139104664330421) (lf 16912769148))) (node (node (lf 2617434119) (lf 15906349229) (lf 5973385241) (lf 3522871)) (node (lf 14027202705) (lf 20804157478) (lf 8265136760400524181660) (lf 3441009)) (node (lf 102815008792731) (lf 1679555) (lf 59930564993069) (lf 95667980976156)) (node (lf 1482915) (lf 13960298638) (lf 139104127525053) (lf 119859250413626))) (node (node (lf 900812294115631238) (lf 96218677297294) (lf 51133398278219) (lf 3178821)) (node (lf 15944596496403) (lf 103916399583387) (lf 15101305041) (lf 3187075)) (node (lf 8043618171440365453450) (lf 7047028807) (lf 8855504637150434525356) (lf 10603749406)) (node (lf 95668787273890) (lf 16174948553) (lf 3416479) (lf 933952))) (node (node (lf 15944059559947) (lf 97318524493969) (lf 120960977551514) (lf 3342675)) (node (lf 10268893331) (lf 68723570860077) (lf 196819561496646) (lf 86871082516496)) (node (lf 10551960965571011592206) (lf 58829040082955) (lf 132506722107568) (lf 1597475)) (node (lf 58827026571307) (lf 120410819158163) (lf 3522841) (lf 123159932829786)))) (node (node (node (node (lf 1204363) (lf 16913309820) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 1777875) (lf 3440943)) (node (lf 10671480967) (lf 7852171315) (lf 139103053766869) (lf 3539303)) (node (lf 50029725442059) (lf 21475369008) (lf 1630362445917274154) (lf 10201071640)) (node (lf 1335331) (lf 14027432139) (lf 206715971502168) (lf 13087653934))) (node (node (lf 10134560903) (lf 26941189316623) (lf 12691792317210304249880) (lf 3473723)) (node (lf 3422740499) (lf 12416614552) (lf 6510338079) (lf 3359091)) (node (lf 102814874558603) (lf 1876169) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 1482925) (lf 62128917192781) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 2885804043) (lf 35737416622121) (lf 12765570287955625001034) (lf 3293509)) (node (lf 117108525670547) (lf 103366643826842) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 10478164998020038606860) (lf 7047159881) (lf 62129722695761) (lf 10604027934)) (node (lf 3288670247) (lf 16174948497) (lf 3547567) (lf 15033172035))) (node (node (lf 25839664226315) (lf 1080961228892078224) (lf 53332555817037) (lf 3391835)) (node (lf 10671546503) (lf 35738221912093) (lf 1908841) (lf 102264245534736)) (node (lf 87421510402190) (lf 14698520779) (lf 1666395641519816786) (lf 15033172003)) (node (lf 58827831861259) (lf 5973385299) (lf 3359007) (lf 131956025983066)))) (node (node (node (node (lf 1597587) (lf 16107061360) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 1728711) (lf 3162419)) (node (lf 1187857) (lf 12685058227) (lf 139103053766813) (lf 3457387)) (node (lf 32437673615371) (lf 680003) (lf 129758144512170) (lf 10201374744)) (node (lf 811043) (lf 15906513101) (lf 2072701) (lf 15369355310))) (node (node (lf 13355835527) (lf 1360112928808026126) (lf 15101272217) (lf 3350935)) (node (lf 10403094675) (lf 33539064487963) (lf 53332690051161) (lf 3252619)) (node (lf 120407194820755) (lf 1026937276964864194) (lf 132507057873101) (lf 131951865233436)) (node (lf 1368103) (lf 53331750363153) (lf 3195139) (lf 548928))) (node (node (lf 5033517067) (lf 62125695688721) (lf 12765570287405265141786) (lf 3260743)) (node (lf 17044108140563) (lf 1548349) (lf 860261) (lf 3383707)) (node (lf 14832607389) (lf 15638012103) (lf 1657386792527921200) (lf 10604134430)) (node (lf 11342766217) (lf 8855446076609772716176) (lf 3244303) (lf 1876163))) (node (node (lf 25840603750407) (lf 63225878454323) (lf 68725718605901) (lf 3318163)) (node (lf 1261056275853262868) (lf 103916399665309) (lf 860201) (lf 123154966773776)) (node (lf 10671562897) (lf 14698504331) (lf 2007157) (lf 1876131)) (node (lf 102816082665643) (lf 7852499029) (lf 3522847) (lf 15369764960)))) (node (node (node (lf 2617319431) (lf 12684992683) (lf 118761350283414) (lf 3408183)) (node (lf 10035389090457605750796) (lf 16443187381) (lf 123709890863261) (lf 3309933)) (node (lf 50031738707979) (lf 1728707) (lf 68727060930667) (lf 10201481240)) (node (lf 1859747) (lf 14027382927) (lf 1711436585663037532) (lf 138550143057966))) (node (node (lf 7305658333200028598407) (lf 792729753094504590) (lf 1008925627771322520) (lf 3473729)) (node (lf 12013756563) (lf 1414163272303001626) (lf 1585320401457348688) (lf 3449251)) (node (lf 120409073868947) (lf 13490512007) (lf 130307900154029) (lf 10940039198)) (node (lf 3154436103) (lf 15101206733) (lf 3285391) (lf 827456))) (node (node (lf 13624270987) (lf 62126769446953) (lf 120410684874907) (lf 3211601)) (node (lf 1677910023) (lf 68723839311931) (lf 1908965) (lf 3506559)) (node (lf 1288046537603203086) (lf 14027399305) (lf 132507057660081) (lf 12482723875)) (node (lf 15637881001) (lf 63228026183699) (lf 3277077) (lf 16107724912))) (node (node (lf 87420906365063) (lf 7717937171) (lf 68725987057741) (lf 3490145)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 131957033566376) (lf 131951059927056)) (node (lf 15100780697) (lf 1679437) (lf 68727329415221) (lf 16107462768)) (node (lf 129205167055019) (lf 16443416787) (lf 3260709) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 933989) (lf 1204359) (lf 1204359)) (lf 8633913990596238000266) (lf 16443416725) (lf 3375405)) (node (lf 10671480971) (lf 98968060313746) (lf 123709890977997) (lf 3408231)) (node (lf 50029859676187) (lf 1135011022027194524) (lf 59930564976683) (lf 10200834072)) (node (lf 123155906789528) (lf 6241787981) (lf 138554908639412) (lf 102266258800686))) (node (node (lf 4764917767) (lf 1433647) (lf 6510288969) (lf 3359035)) (node (lf 1204243) (lf 20804157462) (lf 9298154428528259072156) (lf 3457393)) (node (lf 120407194837147) (lf 1745091) (lf 68727060930637) (lf 102265050841116)) (node (lf 1417385) (lf 13960265870) (lf 139104597410012) (lf 123157785346106))) (node (node (lf 900812294652559497) (lf 1450033) (lf 51133398212635) (lf 3195205)) (node (lf 29139004497941) (lf 102816351084699) (lf 15101272273) (lf 3219847)) (node (lf 1286173) (lf 5973352521) (lf 9298226494919463764140) (lf 13087522846)) (node (lf 92370185240710) (lf 14027399313) (lf 3449251) (lf 16912449600))) (node (node (lf 24740957921293) (lf 132503030849705) (lf 120410617757850) (lf 3277145)) (node (lf 10671562903) (lf 68723570860061) (lf 196819561496614) (lf 9663963152)) (node (lf 10671579287) (lf 58829979607051) (lf 64329148555315) (lf 1597603)) (node (lf 58827831877675) (lf 14698569875) (lf 3244315) (lf 14630559834)))) (node (node (node (node (lf 1335435) (lf 131957099724906) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 1777863) (lf 3457327)) (node (lf 11745222791) (lf 4094074901) (lf 121510733455517) (lf 3359083)) (node (lf 50031738724379) (lf 175926223011888) (lf 1630361895557480490) (lf 13087473688)) (node (lf 319523) (lf 14832738507) (lf 25233883240) (lf 119858445107246))) (node (node (lf 13355786375) (lf 1360113478899417126) (lf 15101272277) (lf 3506491)) (node (lf 5570224147) (lf 12416516248) (lf 6376087583) (lf 3391859)) (node (lf 120407060603019) (lf 1745101) (lf 110016824868412175078228012) (lf 123155772080156)) (node (lf 1876141) (lf 53331750395921) (lf 3129438) (lf 131953878499386))) (node (node (lf 5033287691) (lf 26941189333009) (lf 12765570287955625000986) (lf 3342661)) (node (lf 99516339658901) (lf 103366643761306) (lf 125359560868002) (lf 3441021)) (node (lf 12684861595) (lf 7047028745) (lf 62129722695729) (lf 15369224222)) (node (lf 3288670217) (lf 132506252353741) (lf 3383707) (lf 15033983072))) (node (node (lf 17043571204103) (lf 1466419) (lf 68725987057755) (lf 3490139)) (node (lf 711652314142883974) (lf 68723839311917) (lf 925801) (lf 9664200720)) (node (lf 10671595673) (lf 15772262603) (lf 1666395641519816754) (lf 15033720928)) (node (lf 90067113590792198824411146) (lf 7852433491) (lf 3440927) (lf 14630666330)))) (node (node (node (node (lf 873787397950750854) (lf 138554572243056) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234829) (lf 14161600663) (lf 3277107)) (node (lf 26939175854093) (lf 12148170901) (lf 139103322218709) (lf 3539307)) (node (lf 50029859659787) (lf 811075) (lf 129758144315562) (lf 15369175064)) (node (lf 1368227) (lf 15906611405) (lf 68727329366109) (lf 128654538260526))) (node (node (lf 11208417415) (lf 97318524510351) (lf 14564270233) (lf 3375425)) (node (lf 10403111059) (lf 33539064422427) (lf 53332690051153) (lf 3375481)) (node (lf 102815008776331) (lf 1630279) (lf 132507057873069) (lf 10469916700)) (node (lf 3154452519) (lf 62127843385361) (lf 3219847) (lf 1597504))) (node (node (lf 11476770955) (lf 35737416605713) (lf 121510733439179) (lf 3342663)) (node (lf 1677910035) (lf 35738222026805) (lf 893029) (lf 3408255)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 1657386792527724592) (lf 138549069316126)) (node (lf 15637749927) (lf 1728595) (lf 3375377) (lf 15704342595))) (node (node (lf 9961376916589078724614) (lf 63225475784723) (lf 68725718605853) (lf 3375457)) (node (lf 1261056275853262856) (lf 139100906021045) (lf 7584161865) (lf 9664503824)) (node (lf 15100797081) (lf 15772246155) (lf 8389566579) (lf 15704342563)) (node (lf 129204361732267) (lf 6241820693) (lf 3178789) (lf 128657893703776)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 1777753) (lf 3424567)) (node (lf 10035389090457605734408) (lf 12685058197) (lf 139103322218653) (lf 3342701)) (node (lf 85232590957988797898440714) (lf 1859779) (lf 62129722712141) (lf 138548666662936)) (node (lf 10773348927599370633250) (lf 13624729743) (lf 1711436585663037500) (lf 12482773050))) (node (node (lf 13745036271623) (lf 96768768688294) (lf 1794139) (lf 3506497)) (node (lf 14161240211) (lf 1414163272302936090) (lf 1585320401457315920) (lf 3473785)) (node (lf 120409073868939) (lf 1630343) (lf 139104396091597) (lf 95668115193886)) (node (lf 385063) (lf 16174948557) (lf 3293443) (lf 1876032))) (node (node (lf 11476885643) (lf 62126769446929) (lf 120960977617098) (lf 3162451)) (node (lf 2080563219) (lf 33539064504349) (lf 1941733) (lf 3539327)) (node (lf 1288081172555055126) (lf 15638143177) (lf 132506990739664) (lf 12483584058)) (node (lf 15637749897) (lf 12470404363979179180050) (lf 3277079) (lf 933955))) (node (node (lf 9731956871) (lf 63225878437907) (lf 53332555702301) (lf 3514795)) (node (lf 1269787) (lf 139100905906333) (lf 128108407095464) (lf 9664610320)) (node (lf 15100780689) (lf 5436448843) (lf 8389566549) (lf 933923)) (node (lf 129204361715851) (lf 14832836821) (lf 3309861) (lf 15704342629))))) (node (node (node (node (node (lf 1335431) (lf 1876082) (lf 1335431) (lf 1335431)) (lf 8633913991695749628042) (lf 9003002018649834406036) (lf 3359023)) (node (lf 11745222795) (lf 1482805) (lf 139103322218715) (lf 3424615)) (node (lf 32437539397651) (lf 21475369020) (lf 1630362445917470794) (lf 95667712540696)) (node (lf 123155906789520) (lf 7315529805) (lf 134705476960436) (lf 11677466670))) (node (node (lf 4765048839) (lf 26941189349415) (lf 6510288921) (lf 3391803)) (node (lf 1812111379) (lf 20804059158) (lf 9298167940976408625308) (lf 3482023)) (node (lf 102814874558611) (lf 1679561) (lf 68727060930605) (lf 10469507100)) (node (lf 1482921) (lf 13557612686) (lf 139104597409980) (lf 12483076154))) (node (node (lf 1138699) (lf 35737416622125) (lf 52232909905995) (lf 3227973)) (node (lf 10182981059645553156114) (lf 846779546229620890) (lf 123709823844560) (lf 3375485)) (node (lf 10478020865789331144716) (lf 7047094345) (lf 9298240007367613317292) (lf 119857371365406)) (node (lf 95668720124038) (lf 16175079633) (lf 3482023) (lf 14630469699))) (node (node (lf 1171471) (lf 132503030849681) (lf 1810525) (lf 3342681)) (node (lf 10268893319) (lf 35738221977629) (lf 196819561267238) (lf 10939924496)) (node (lf 10671579279) (lf 12175256454401242972170) (lf 64329148424243) (lf 14630469667)) (node (lf 58827831894059) (lf 981901281160872082) (lf 3375389) (lf 15369715802)))) (node (node (node (node (lf 1597579) (lf 15704408170) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 14564253847) (lf 3522863)) (node (lf 11745353871) (lf 7852236853) (lf 139103053766861) (lf 3391851)) (node (lf 32437673615379) (lf 581699) (lf 130307900137643) (lf 119856968712216)) (node (lf 352291) (lf 15906480331) (lf 25233883224) (lf 123156980039726))) (node (node (lf 10134610055) (lf 1360113478899417102) (lf 14564368537) (lf 3522875)) (node (lf 3422773267) (lf 1531963) (lf 1576312652513886238) (lf 3424627)) (node (lf 120409073885339) (lf 1876173) (lf 110016824881924623227781164) (lf 15369207836)) (node (lf 1876149) (lf 62127843418129) (lf 3162371) (lf 12483182650))) (node (node (lf 2885902347) (lf 35737416622097) (lf 12765570287955624935450) (lf 3162439)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 1876069) (lf 3539325)) (node (lf 14832345243) (lf 14027399367) (lf 62129454063665) (lf 128653464518686)) (node (lf 7046832169) (lf 132506252353737) (lf 3326217) (lf 1876035))) (node (node (lf 25840603766799) (lf 3959857203) (lf 53332555816989) (lf 3293533)) (node (lf 1253401) (lf 68723839311901) (lf 7584161865) (lf 13087408144)) (node (lf 10671595665) (lf 129207314784459) (lf 1666395641519685682) (lf 1876003)) (node (lf 90068884478223274941366282) (lf 6241853525) (lf 3473695) (lf 138553095848026)))) (node (node (node (node (lf 1105927) (lf 16912449650) (lf 1105927) (lf 1105927)) (lf 90673421238059478307651596) (lf 1728663) (lf 3309875)) (node (lf 10035244958226898321416) (lf 16443154611) (lf 123709890928797) (lf 3178861)) (node (lf 50031738740763) (lf 1630403) (lf 129207784521898) (lf 128653061865496)) (node (lf 1400995) (lf 14027415751) (lf 68727329366077) (lf 131953073193006))) (node (node (lf 13355901063) (lf 97318524477583) (lf 123709622493337) (lf 3408193)) (node (lf 12013723795) (lf 32439015923739) (lf 53332555800657) (lf 3408249)) (node (lf 120407194820747) (lf 1468213065706651654) (lf 139104127639757) (lf 138548935098396)) (node (lf 3154452519) (lf 62128917192721) (lf 3227907) (lf 14630469696))) (node (node (lf 10403045515) (lf 62126769446957) (lf 121510733439131) (lf 3162443)) (node (lf 17044108140551) (lf 35738222026797) (lf 958565) (lf 3441023)) (node (lf 1302559) (lf 14564335817) (lf 1657386792259289136) (lf 11677319203)) (node (lf 11879653513) (lf 63228026200147) (lf 3457297) (lf 15705071722))) (node (node (lf 9961448974183116652550) (lf 3959840787) (lf 68725987057749) (lf 3408225)) (node (lf 10268893333) (lf 139100906021037) (lf 7584161833) (lf 15369109520)) (node (lf 15100797073) (lf 129207314768011) (lf 7852679253) (lf 15704809578)) (node (lf 129205167038635) (lf 7852433429) (lf 3195173) (lf 131956428636256)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 6510288981) (lf 3473719)) (node (lf 9731956873) (lf 16443220149) (lf 139103053717661) (lf 3285391)) (node (lf 87421711769747) (lf 630857) (lf 68726792478797) (lf 86871887822876)) (node (lf 1384611) (lf 13960298694) (lf 1711436585662906428) (lf 12482797626))) (node (node (lf 9740205152083657170950) (lf 96768768688270) (lf 52233044189259) (lf 3522881)) (node (lf 14161436819) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3506553)) (node (lf 6862900449933387776138) (lf 1646665) (lf 139104396091565) (lf 102265185058846)) (node (lf 319495) (lf 14027432081) (lf 3326211) (lf 15704342592))) (node (node (lf 13624369291) (lf 91882494582086001678942224) (lf 990912328639266970) (lf 3277139)) (node (lf 2080563207) (lf 68723570860085) (lf 2007269) (lf 83572547584016)) (node (lf 1288081172555055118) (lf 8560262142083443769480) (lf 132506990739632) (lf 524323)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 3375385) (lf 1597554))) (node (node (lf 10671497359) (lf 92487031319405306755432466) (lf 68725987057693) (lf 3539297)) (node (lf 17044376608787) (lf 851282596235411612) (lf 1925227) (lf 138548129792016)) (node (lf 15100747921) (lf 6241755211) (lf 8389566517) (lf 1335410)) (node (lf 129205167022219) (lf 16443449557) (lf 3326245) (lf 15705350250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206637982530f1d 0x1e1a40dc4d50a59 0x1bb240ec25304ba 0x207640e86e904a2) (w 0x207e187831509c5 0x20860c6819309c9 0xe8a411c3570665 0x155a412c3a7069e)) (q (w 0x1b4c3414827903a 0x20ae36985ea9053 0x20be0ae882d8c6a 0x18d2418c6bb0c15) (w 0x109c38c48338da6 0xefc1d148358fee 0x18fe2e5863e906f 0x1aec35c48398616))) (q (q (w 0x1a8a41ec6391077 0xc2a41fc6b90d76 0x45c3d2484184ba 0x10ee1ab843a9087) (w 0x181a21ac4350665 0x1aec33c48458da6 0x212625e88478d72 0x16b2425c4ed0b15)) (q (w 0x1ad2426c5cd0da2 0x1b4c368484f8da6 0x214e2d6867510a3 0x20a435a4855897a) (w 0x215e276884b09c6 0x19d442cc6d30c49 0x192c33985fc90b7 0x18e242ec321033a)))) (q (q (q (w 0x171c344485f8d76 0x1ad2431c4e910c3 0x21962d6885190a2 0x1862433c8330c0d) (w 0xdc422e484f909e 0xc6418e851090d3 0x21b61c5882290d7 0x1b44437c6d30d41)) (q (w 0xefc1e2833290e3 0x21ce423858e877f 0x21d61cc835b0075 0x1a6243bc5cb0be5) (w 0xc8429686470d66 0x21e60fd82428a5b 0xb3243dc1bd0459 0x2114350487d83c2))) (q (q (w 0x2206128830a90ff 0x11bc39948838f1e 0x1b6c2d648858fd6 0x16b42e586dc8db7) (w 0x1a9c2f745f38be6 0xb6439945ef8c1a 0x222619a83a4910f 0x222e39e81fb0e7d)) (q (w 0x57a446c3b70979 0x13b4413488f822e 0x12a42558746904f 0x1f8c25687489123) (w 0x18d418548919122 0x184e36186129127 0x167244ac35309f9 0xcca44bc57f05be))))) (q (q (q (q (w 0x16c28a4899877a 0x17bc0af489b847e 0x227606c81608bdf 0x227e10d821d0b4d) (w 0x1f12450c8590c69 0x228e3db87b9090e 0x1cc2452c5310ab9 0x1442453c72b06e2)) (q (w 0xbe43ce48a98a62 0x1b2c33b48ab8f8a 0x173436346778d92 0x22be33e867a915b) (w 0x18da458c5c50c39 0xc24459c6c90d96 0x4a40968014916b 0x22e63698668916f))) (q (q (w 0x172431648bb8cea 0x22fe3658626917b 0x5245ec8bd0cd9 0x52460c7c90ed2) (w 0x52461c7830fc2 0x52462c7b50ec2 0x52463c76d0f9a 0xcca464c7a10eba)) (q (w 0xf9400a48cb8782 0x232e24288ca919b 0xcca36bc6d70b59 0x118a467c499092a) (w 0x10d2468c48f06d6 0x23c3c6442f885e 0x234e04288c0886b 0x8c446ac5c70c19)))) (q (q (q (w 0x21446348d78c76 0x236e047878e91b3 0xe9a466c8cd08c9 0xeec19948dd8832) (w 0x4fa470c7bd11bf 0x52471c00f0026 0x239619987738ee6 0x239e18c831b08b9)) (q (w 0x23a63f984a90fcd 0x23ae3fd84a90fdd 0xa9a476c6d30c31 0x163a477c58f109e) (w 0x23b431a48f1907a 0x188247ac2a711e7 0x23de2f882a70b92 0x23e626e84df0b49))) (q (q (w 0x17b247dc86f0bd5 0x23dc0ad48fd9162 0x155c2e586a891ef 0x240635386d891ff) (w 0x8c4306c5ad0c1a 0x24162e5860e9207 0x1b22483c48f0665 0x17242f849098d96)) (q (w 0x172433d84ba8be3 0x19ee24183328b93 0x1852485c08f047d 0x18562fd827f0b76) (w 0x169a486c6430641 0x6c2487c4dd09be 0x17fa488c80b0f06 0x118a2e0c19d0b82)))))) (q (q (q (q (q (w 0x4e40b545ff86e6 0x245604288c49227 0x4e409a81311181 0x24660fd823c922f) (w 0x246e09a81310029 0xc3248ec1fb0a29 0x5aa186c7b911ea 0x21cc25f491f811e)) (q (w 0x248635a858e90e7 0x56a491c6cb0cd5 0xce41d2492591fa 0x1872494c8cf124f) (w 0x16c04848319062 0x1172495c3a5073e 0xb6439b492d86e6 0x20cc368492f85b6))) (q (q (w 0x1eba368c5ad0612 0x1e6a498c73505b2 0x139a499c72305de 0x1e2c00a493589da) (w 0x13243a749378eb2 0x1fd249dc7531273 0x12ac3fc893d8992 0x11fc25f493f9276)) (q (w 0x25063a4871f0eaa 0x250e3a684ab0fe5 0x25163b684ab0e75 0x251e39681050fc5) (w 0x252604381f9047d 0x15842af835909f9 0x25362f981609297 0x253e1ab835d0ac5)))) (q (q (q (w 0x1f8a4a8c5c70d49 0x254e39687fb08ea 0x255610d82230a29 0x255e26e83930a8d) (w 0x2566194832d07a5 0x1a324adc4ed0aa1 0x257e35a895d8da6 0x15444b0c83f0b21)) (q (w 0xaaa4b1c51b09da 0xc2a155c2ad034e 0x235c18542ad849e 0xf5423248d7849e) (w 0xf5420d496586c2 0xa124b4c33512cf 0x25ae16482cd0176 0x1aba43fc87f0aa5))) (q (q (w 0x15b4314896d8d76 0x25be17282790576 0x8f41c9821d0a89 0x1fdc3c785630abe) (w 0x13ac27681b3037a 0x1ad430d858d0546 0x1aac35685cd0b86 0x1fd426487f30ada)) (q (w 0xde24b8c7fb0aea 0x25ce1d283a70716 0x1a324bac41d0835 0x257c2c6486f90de) (w 0x25de28d84ed0a12 0x157a369c6d30d55 0xcf41d249798a32 0xc1c419868c92f7))))) (q (q (q (q (w 0x25f620983a69067 0xea4bfc89108ca 0x235c378403b867a 0x1edc21a807f037a) (w 0xc1a4c0c0670952 0x26162cf89839166 0x262623f898785de 0x106a4c5c1bd11ad)) (q (w 0x11941b5839d085e 0x1b8a4c6c3e501c6 0x23403e873d1316 0x146c4ad498f80ce) (w 0x17343a886a11323 0x15ac19986ab0786 0x106c1d483d507be 0x15d419e80e7074a))) (q (q (w 0x264e3a2842f0ea6 0xb424c7c4ab131d 0x9b413c873f025e 0x1aac286856d03c2) (w 0x163c35a85cd0d1a 0xdac4c98703084e 0x15d419e83a706c2 0x1b1a4cac4ab0ea6)) (q (w 0x166c283899792ba 0xe941e187510a36 0x119c24683330672 0xdac00a83e508c2) (w 0x22dc4bf836106e6 0x25144a18891132a 0x12ac3a985750e8a 0x9e4168873e932b)))) (q (q (q (w 0x14342b681e104da 0x1ad42e6868d0d56 0x263438184270b1e 0x1d141b08373002a) (w 0x1d424ccc4ab0ea6 0xea419983c31322 0x24aa4c8c7450722 0x173435089910826)) (q (w 0x543558079010e 0xf541f283df0ad6 0x22dc4cc846508c6 0x12ac3a985750e8a) (w 0x267636986a09337 0xf541ef89910ad6 0x15d42328463073e 0x15843a849918ea6))) (q (q (w 0x141c12282530a32 0x267e303868d0462 0xd7c4d0c3df0665 0x163420e84eb0836) (w 0x267c2e686b50b1e 0x1d141b0836b0732 0x1b2c30d499f80ce 0xa8c4d2c6ad1347)) (q (w 0x26a613c856d134f 0x267c4c8812f0e7e 0xbc39e86e3037a 0xcf4046807d0052) (w 0x250c44889951336 0x12ac3a98575128a 0x78413682c88053 0x167c11982a305a6))))))) (q (q (q (q (q (q (w 0x170c36386090c36 0x265635586ad0b9a 0x11741fe8391094d 0x26542b583d50836) (w 0xcf4017813f073e 0x224402b8091000a 0x11924cac1bd00ce 0x1aaa4c8c9910826)) (q (w 0xb942b6859f115a 0x265439e48ad84f2 0x15c00a808d00fa 0x1cfc09d8745128a) (w 0x1d543a9871f115a 0xcf41d349959122 0x4f44cfc0151337 0x22444c8813b132a))) (q (q (w 0x1cfc3a289451286 0x1d4c2ba871f115a 0x109c43949918eaa 0x264c1d287030752) (w 0x12ac3a98575067a 0x4ec4cc487388fe 0x4942534993800a 0xc8c19288e708ca)) (q (w 0x22b2192c3190636 0xff420d499588fe 0xdac1ce84a71333 0x4cc1f2846508c2) (w 0x1ad42c844a781d2 0x3ac07480149357 0x11940b58373135b 0x225626d8894935f)))) (q (q (q (w 0x1ada4d8c4dd0a89 0x16342cd89b39212 0x5ac20b89ae936b 0x6f4120878e935f) (w 0x228415d49b78366 0x20c415149b9860e 0x20c613c81e70466 0xb444ddc21b0405)) (q (w 0x22c48d89bd8596 0x1644dd49bf810a 0x26fa4ddc2cb05a2 0x16ba4e0c76d0f9a) (w 0x42fa89c38d86 0x78c0f489c5833a 0x1bcc4c587b8938f 0x4ec463807d1393))) (q (q (w 0x26ec02b89c11122 0x1db43fc88310f4a 0x2706136822500ce 0x10844e5c5770b1d) (w 0x7a428683630642 0x16cc2ee800101c2 0x16c42da85bb0c86 0xcdc32786510ca6)) (q (w 0x134c1878343004a 0x1a1c15384e509d2 0x171435a868f0c3a 0x182430585cd0b86) (w 0x38626484ab0c0e 0xd8e39f807f0dd5 0x4e448b807b0de1 0x4ec03e801480f7))))) (q (q (q (q (w 0x22444a287450dc6 0xd8c168805700f6 0x271a03dc4ab0952 0x8943a18091002e) (w 0x644168805702ce 0x1d2a210c1e104da 0x10843b887d1137e 0x24c46b824d0f3a)) (q (w 0x8cc11881e100f6 0x20c413d827101c2 0x9b40c8822500ce 0x235c3e1407b8956) (w 0x1ec3a9807f0dfa 0x1ee03389c10956 0x9e43a789bf0f55 0x1f5c3bb880f0956))) (q (q (w 0x9b4112807b0fea 0x386213858e80f7 0x8c412289710ff1 0xa8c30e85c50c16) (w 0x158a210c06700f6 0x15e40ce45bb8732 0xf7432e85b10bea 0xc4c26b83ed039e)) (q (w 0x13242b8856d09ca 0xa1405283070f86 0xb340cc82d30526 0x18d4045891705a2) (w 0x170c35686190b9a 0x187c2e386890c36 0x8c410481e1031e 0x182c11984210952)))) (q (q (q (w 0x1ec151861d0b8a 0x235c3df45dd80ce 0x194e033807f0df2 0x17741b188d70f39) (w 0x182c119865303ce 0x1ec151861d0b8a 0x177621084ab00ce 0x24ec3a985750ad9)) (q (w 0x108425585dd0eaa 0xa8c30d85c30d5a 0x264c3ce407b80f6 0x11fc4c488ad1322) (w 0xa42ba80150e3e 0x1cf43a9808d010e 0x12ac3aa874f0e8a 0x10864a289431122))) (q (q (w 0x2dc2cf82d30595 0x10742e6841b0d8e 0x36415388ef0c32 0x11943888467073a) (w 0x1f3409d898d08c2 0x17761f287f90aea 0x1e92329c6cb0d59 0x21c46385dd1352)) (q (w 0x1d243fc8575011a 0x24fc21087fb0f1e 0x177603d88911286 0x9b42c7884f0545) (w 0x54438380c1084e 0xf94253898d08c2 0x542ba813301d2 0x1e643c987590f36)))))) (q (q (q (q (q (w 0x214192808f0116 0x177446d84a9086a 0x1b4c35a407b80f6 0x109c136858f0ada) (w 0x11840a887070182 0x3a41f284a7131a 0x5426485750266 0x1e643c987590f36)) (q (w 0xc94047808b0f2a 0x236c2548435010a 0x15b44d282a482a3 0x15142b087f6894f) (w 0x78411a821b12ee 0x9e43d282cb05a2 0xe6406c84a704da 0x2634232871106d6))) (q (q (w 0x15d43fa87cd1286 0x231c1f287f90ff6 0x1e3c3a48087011a 0x544448893f0842) (w 0x1e922eec07b037a 0x22dc09d872d12de 0x21c46385dd01fa 0x1e3c3fc8575011a)) (q (w 0x24fc21087cd0ff6 0x6f40a88891128a 0x79c119407b80f6 0x15b44d282a882a3) (w 0x1c0c4c680148843 0x21c4a189450e8a 0x15d43aa45dd811e 0x8bc43383088e87)))) (q (q (q (w 0x16c42d78000909f 0x24ee45f868490cf 0x25be2e6868d0a15 0x51c2fa80c310cd) (w 0x93404a806b033a 0x1ae11682330492 0x182204ac2190409 0x90c3c7424d8d96)) (q (w 0x90c04a824092e3 0x6540cb824292ef 0x1f024bbc9771323 0x264e3df87c512c6) (w 0xb6c18388a10579 0x26962ba89889143 0x26a645087af0e4a 0xb644dfc8330a19))) (q (q (w 0x205c39b87b10992 0x264e4c989a91022 0x1fec3fa89630fed 0x25410e894b1326) (w 0x62204ac1e1040a 0x70404a823f0146 0x107421d833112ee 0xd8422d83a90836)) (q (w 0x5419e83a7074a 0x4dc09c8133024a 0x26444d7816501fa 0x70a04ac32500f6) (w 0x15d44ca443b832a 0x1dfc390875d0992 0x230c46380150eee 0xec1ad8044932b))))) (q (q (q (q (w 0x258c3cb435b8876 0x79c4b187ac9353 0x269439849639352 0x264c4b1880f0f7e) (w 0x1e944b188a09353 0x258e4d487f50f72 0x1ec43cd81e71325 0x10744b187fb1022)) (q (w 0x116c1d483cb0836 0xe9c1d2818906c2 0x4944ca80eb067a 0x3f409b81390266) (w 0x258e04a832500f6 0x15d43ae82790841 0x1d6416881bd0992 0x6643c187770efe))) (q (q (w 0x5ac4d780d1032e 0xc9403d809512c6 0x201c4d2880a812b 0x10bc3de87f30e5e) (w 0xe9c1b5845b0836 0x4cc0928995067a 0x3940b581370272 0x256192807b012a)) (q (w 0xb42210c06108c9 0xe9c460826d00c2 0x106407580e9094e 0x1fb4091816b01a2) (w 0x3f431482ba8f07 0x344357816b0b8a 0x9e416d84a70ada 0x262439587830f46)))) (q (q (q (w 0x1fb426485750f6e 0x1ee23c1c4a90fd2 0x110415d496385b6 0x1b1c31489630b3e) (w 0x1aac35785cd0b8a 0xa12220c2790ada 0xb3416880e90526 0x143409181e102d6)) (q (w 0x1e943b6843f12a6 0x1fd426485750882 0x23ac3c187f90fc6 0x129a21fc07b012a) (w 0x264e3fc816b01a2 0xe9c1d283bd06f1 0x264c48d8135067a 0x10fc2cd851b0fee))) (q (q (w 0x17342e286c70d22 0x1f342b686ab0d5e 0x15d422087a50eda 0x1fe43f187f50992) (w 0x1ec04a88eb0f06 0x4d419e8972887f 0x18446349739236 0x106407580e9074e)) (q (w 0x9b44b9816b05a2 0x15d422087a5087e 0x1fd43fc87e30992 0x23ac3c187cd0eda) (w 0x143204ac07b012a 0x7842cf843f932e 0x110616582d105a6 0x167c28682d310f9)))))))) (q (q (q (q (q (q (q (w 0x17342e286c70d22 0x9b42b686ab0d5e 0x119423383610882 0x146c3fb444188c2) (w 0xccc34883c30a0e 0x1abc1b0836b0b8a 0xf7c2b583a7074a 0x15d43e683d50826)) (q (w 0x10742c747838ff2 0x90c037878e90fb 0x25ce068803502b6 0x23bc03781b312e1) (w 0x10bc38880d902b6 0x1f344b9841b083a 0x6f415348ef867a 0xd4121878f12e3))) (q (q (w 0x187443e841b01a2 0x17b42e685c50d6a 0xf2c37988ef0bd6 0x141c0f0851b0fee) (w 0xe943fc85750a1a 0x17ae19e83a706c2 0x26dc122830b0f71 0x21f420d80d1054e)) (q (w 0x170c31a86b50c36 0x17ac346868f0b9a 0x231c19e83a706d6 0x110407e813b027a) (w 0x17ae3c187f90aea 0x17b619e80350835 0x1e3c45b812d12ee 0xafc17281e70e5a)))) (q (q (q (w 0x1fd43e680fd0576 0x23be3fc87a504f2 0x118423389630b3d 0x25ce1b583a692c7) (w 0x18a44b1887d11dd 0x17342e286b50d8e 0x9e42b686ab0d5e 0x15d43c185eb0f4a)) (q (w 0x1fec3fa87f90e92 0x25144a1889100f6 0x12fa2f5c095127e 0x1c7c2e2847f0cf2) (w 0xea42c780290d72 0x15d420e840d074a 0x167a014c4ab0ea6 0xb2438f82d308fe))) (q (q (w 0x9e439f8441025e 0x1cf233cc4ab04da 0x1e0e0d981bd0486 0x13a406883350835) (w 0x1e0c30d86850552 0x19e42b686ad0b86 0x19e625587530aea 0x1c7c09d82e50e7d)) (q (w 0x119c45b80150b3e 0x25fc22e833d00ba 0x7842868361074e 0x224434886cd0cf2) (w 0x1d4c2ba8745128a 0x21ca014c0290956 0x1c7c19e83a706d6 0x4ec097813d002a))))) (q (q (q (q (w 0x15b413c873f0882 0x224401485c50d5e 0x15d43a289451286 0x1d42014c4ab0ea6) (w 0x1a441e185070a36 0xd841b585c50666 0x15ac1d383a50d5e 0xa41ea841307be)) (q (w 0x1d3c3a287530aea 0x24fc2f584ab0eaa 0x1ec04a88911286 0x22dc04682008053) (w 0x118c4a0807b825e 0x166c23384b50966 0x1d542ba86750d8e 0x144410e85190ea6))) (q (q (w 0x22441b8851700b2 0x25142558745099a 0x1ea04ac0291286 0xf0c199407b80b2) (w 0xe541cf85470967 0x1194231841307be 0xbc05a8014896b 0x19e613c82be8bd7)) (q (w 0x222c342c1bd0465 0x173430386250cf2 0x7843a98067012a 0x145c10e84b501fa) (w 0xdc44a284cd0a22 0x250c25587450052 0x172c31740959122 0x18be36786790b97)))) (q (q (q (w 0x119c09d859b0e7e 0x104c19e845d002a 0x3f404a805d074e 0x146410e81e1096a) (w 0x1d4c28885170aea 0x1d543a28371099a 0xa44488943128a 0x15d42cf40958956)) (q (w 0xc94099899e8f07 0xb943954873812a 0x1464460859d023e 0xe9c288833d0aea) (w 0x23a447587c9099a 0x254254802910e6 0x11fc172859e90e7 0xcf443e841a91df))) (q (q (w 0x1cac08f88c101d6 0x15d42b783d511de 0x9e404a84a911d6 0x18942e686c70d6a) (w 0xdc431485c50d5e 0x65c014805d10e6 0x21ce31285cd0d8e 0x21cc0b580d10549)) (q (w 0x170c30d8279012a 0x1a1421a48738c4e 0x22c46648ef80ce 0x65c01488cd86e2) (w 0x23bc4a0c32500b2 0x189c2e1860910e6 0x258e04a84a903c2 0x258c099808b0029)))))) (q (q (q (q (q (w 0x23bc1928059032e 0x189c2e1860910e6 0x21ce04a84a903c2 0x524a0c9410129) (w 0x3ac07484170842 0x254192894102d6 0xb6c3db4421832e 0x12a421088eb1283)) (q (w 0x21cc33c82b901fa 0x266a439c1e104f2 0x4cc00a83710116 0xa4192842100ba) (w 0x1eda210c197012a 0x15d4091872b1312 0x26040b549638952 0x5aa4c4c0e512ff))) (q (q (w 0x23bc153899381a2 0x1ad42e686070c32 0x258c4c4870f01c2 0x15d40fd878d037a) (w 0x21cc21088eb0f46 0x78404a84a90052 0x21cc21087ec90e7 0x133428b44218952)) (q (w 0x21ce403877f06e2 0x21ca477c1bd09d1 0x12a401487ed064a 0x1332439c421012a) (w 0x1b1a4cac19b09b2 0x145a4cbc2bb10b2 0xc944ca899f86e2 0xc9621080950052)))) (q (q (q (w 0x173431289410575 0x1e8c13c80fd0d8e 0x16724d2c4a912c6 0x258c3d189a51282) (w 0x26b44bf84a90aea 0x144c28b851906ea 0x23ac3e48769099a 0x1084439832511d2)) (q (w 0x25601484a9012a 0x1e92192c5c70c3d 0x1086136827905a2 0x19c03f89c911b5) (w 0x254448887382d6 0x23641ba83a691d7 0x106407580e9135a 0x145a4a0c76d0f9a))) (q (q (w 0x167a4b1c05d00be 0x1cb44cbc2e5132e 0x9e4463811f12a6 0x1db43e6891b0f4a) (w 0x269607e88910ff6 0x254c13c81230f49 0x106c1ea84510ade 0x19a435586b710fa)) (q (w 0x1b1c36485cd0b86 0x269419e80fd0fc6 0x23ac3e6899512c6 0x1fec2ba88911282) (w 0xa41b080950ff2 0x78428c85128cd3 0x1ee416d88a10b3a 0x19a407e81230f4a))))) (q (q (q (q (w 0x258c4d2833d074e 0x250447587cd132a 0x1fec2ba80291122 0x1ee2355c0950ff2) (w 0x254c396859f05de 0xcf41d386690d56 0x1f344ca8963134a 0xa4448894111d6)) (q (w 0x2543fc87fb0aea 0x23ac4b189a50116 0x26543fc85751282 0x1fec3e680291122) (w 0xdc41d34669812a 0x21f62ba87f88d57 0x119c3d2862f0b35 0x104c463845d0276))) (q (q (w 0x1fec43e80fd067a 0x145c0f089630ff2 0x19a41b885110a32 0xa404a87cd132a) (w 0xf7c4cc845c8c5f 0xe4c4ab83c30666 0x18bc1d3839f0bd6 0xdc428b8511043a)) (q (w 0x1f34014899512c6 0x19a404a87f30eda 0x144410e84b48c5f 0x12d64ca83710a2e) (w 0x12d2210c4210ff1 0x1f343f986690c5e 0x145a014c0950052 0x155a04ac05900b6)))) (q (q (q (w 0x164225ac3b704a6 0x14c4289462f89da 0x21f62e3863a8cd3 0x1faa439c94110e5) (w 0x26b44bf48a18ac6 0xdd443984a90ed2 0x2242439c31906e2 0x15cc2d248eb86e2)) (q (w 0x6cc0f0824292ff 0x18944ccc2a3057e 0xb644dc49a58c32 0x1cb413c87b91353) (w 0x3f409c81250f4a 0x23ac43989b78ff2 0x16ac20084a29373 0x14c412e87f69383))) (q (q (w 0x53c0b785ab0de6 0xc2c183872d05a6 0x3f401487b91352 0x273631a88eb10e6) (w 0x1e3c4e7c1fb047d 0x27461858245049e 0x75e0e881d70075 0x1ee24e9c4ed0aa5)) (q (w 0x18d40b386f313a2 0x220a4e8c8eb10e6 0x28c3dc87f7139e 0xcf41d289d10796) (w 0x59c3b683191236 0x220e31a88eb10e6 0x220c3d282791399 0x6f43c748838ff2))))))) (q (q (q (q (q (q (w 0x186413c89a50546 0x6f443c878e939b 0xbd40d849d18366 0x144c16481d70a72) (w 0x1a924eac1fb139e 0x21f618586a590fa 0x1fdc3dc82510aaa 0xa428985190a62)) (q (w 0xb0c4e085a693af 0x27543c789d70a1e 0xea44e882a304da 0x246c091833d074a) (w 0x173430c89cd0f4a 0x265401481671106 0x26b43fc87f301fa 0xc64439805f0eda))) (q (q (w 0x220e4dc836d11d6 0x16a24dcc3710ed1 0xaec4e0c57305a6 0x170c35a862701c2) (w 0x273630c861b0b9a 0x173431a830b0f6d 0x7ec3d18279134a 0x1e341208243048a)) (q (w 0x274625481b3037a 0x22824b0c9610aad 0x16441d483b709d6 0x119c33a86b5097e) (w 0xa8c30c89cd0b9a 0x228621384a904f2 0x21d41e981e10cd1 0xe940e1822d0146)))) (q (q (q (w 0x275419e81d70f1a 0x9b413c87a3122e 0x173430386190546 0x2654122830b0c6a) (w 0x59c4e888e906da 0x26b43f687b701fa 0x21cc02f89b90632 0x220c254802911d6)) (q (w 0x14c42d241c386e2 0xfe41fd895913ab 0xe94217841b07ce 0x4c4091833d0312) (w 0x1caa4ebc167122e 0x22844d4870f02da 0x1bc44eb87a304f2 0x59c4e888e906da))) (q (q (w 0x26b43f687b701fa 0x21cc02f89b90632 0x220c254802911d6 0x26a2450c1c306e2) (w 0x9444b049b984f2 0xea41e587eb09da 0x273c19e878d074a 0x109c4dc87a3122e)) (q (w 0x5cc0b7870f0e56 0x1fb43db81c31142 0x220c25480fd06e2 0x70e475887302ce) (w 0x21ce4d780851199 0x220e38184ab0e21 0x1332450c2790ae1 0x1e8a266c19b063a))))) (q (q (q (q (w 0x3f448b872b1372 0x10641e9816b02de 0xe9c1d1833d0672 0x12a43f687b71302) (w 0x144429b85311122 0xa40e188e9099a 0x1e944dc872c919b 0xcf4463891b023e)) (q (w 0x3f40b3805d074e 0x133428b81971122 0x1fe43e681c311d2 0x1bca475c8cd0f72) (w 0x19c46d807f1316 0x22444a088eb02d6 0xf4a466c8cd0f72 0x23ae1d383a30672))) (q (q (w 0x21cc4ca81970a2d 0x59c439c4650636 0x241a4a0c8cd0386 0x258622e89078916) (w 0x4cc245848f11c9 0x21cc19e845d026e 0xe8c18b834f0826 0x70c0148941074e)) (q (w 0x21fc1174873919a 0x61a40cc78f1032 0x541f2846500f6 0x25144668819011a) (w 0x19c29c851903c2 0x13b43e6851700b2 0x133428885310fee 0x21cc01481c31286)))) (q (q (q (w 0x4ec1f2846480f7 0x1f410080151033 0x1f3403d887f8102 0x144429c8945119a) (w 0x133428b80590052 0x1ee0e188731286 0x177243fc05910fd 0x222c046867901fa)) (q (w 0x164421386850e7a 0x171430386250d72 0x154435086a30b9a 0x13b443f86e3076e) (w 0x12ac3a287530ea2 0x2514466806700f6 0x14e428c851703c2 0x250c26685110a62))) (q (q (w 0x1ee43980290386 0xce422e848b0665 0x1ec1d383170826 0x250c26685110a6e) (w 0x23340e1802910e6 0x12ac4c7874080f7 0x231c25587448387 0x106a2eec945002a)) (q (w 0xce41cf887386ae 0x161c44f487f8666 0xffc2c3488b8356 0x106c0d5889f119b) (w 0xf9409d80b5040a 0x1d3c4df87409283 0x260603d893f0956 0x26043fa89bf1145)))))) (q (q (q (q (q (w 0x24fc21e859305a6 0x2606448802900f6 0x1e3c06c81bd0619 0x124c0c2430d8e92) (w 0x250c009898d0052 0x17741f2813b08c2 0x23cc15241859122 0x22dc230498f860e)) (q (w 0x249415248b78926 0x38c20d492581b2 0x24924dfc013085e 0x1e9439682790206) (w 0x60a4e8c7f90e92 0x22444a288b70102 0x6f441849d78052 0x27644eb873c93b3))) (q (q (w 0x12ac3a787530e7e 0x6144df888313a2 0x250c03d836b073a 0x4c1f288b700ce) (w 0xa444889450bba 0x122c247887e830b 0x614232845d016a 0xa42ee801307ca)) (q (w 0x208a0c2c9431122 0x11741cf848b091e 0x1cfc4ec873c90ff 0x2744255874f0ea6) (w 0xa4c10182cc93a3 0x27444de82850356 0x1ec01484590926 0x16a24e8c9451122)))) (q (q (q (w 0x25ae164896b052e 0x1ee20e1c1c30e91 0x1e3c379830d049e 0x1f416981c30956) (w 0x87410149d7811a 0x275c4edc5ab12d6 0x220c4e8894500f6 0xcf443f836b085e)) (q (w 0x23401489430012 0x102c0338185000a 0x9e449249d79122 0x70c25587f90f4a) (w 0x274423080fd13ae 0x21fc1b5842f1106 0x250c44880290816 0xcf4004800500ce))) (q (q (w 0x1ab20e1c185011a 0x79c2b88685049a 0x1cfc39e824d84f2 0x1e3a43fc74f0ea6) (w 0x1fd43fc87a5049a 0x93649f887f0956 0x21fe0de89a70ae1 0x72417a82f70361)) (q (w 0x24960f089c70592 0x15ac4bfc51912fd 0x1a3c3568509134f 0x249434286090b86) (w 0x9c413d89bb08ae 0x1fe43c7887f04da 0x1dac3e587f10fea 0x250c44880290956))))) (q (q (q (q (w 0x93400b893f128a 0xcf40e1841b07aa 0x19c0c2808d005e 0x222c10141c380f6) (w 0x1f2e46b87408d5b 0x70c371873d037a 0x19c0c2807d011a 0x70e17a8284830b)) (q (w 0x93443fc9bb059a 0x21c02d846507aa 0x614005805700b2 0x224403d802900ce) (w 0x70c4b54185928a 0x116c22a89bd0d5a 0xf941ef83a706e6 0x21cc1d2424d8826))) (q (q (w 0x122c05b83330672 0x119423082850632 0x150a439c8d105a2 0x161c19985a50786) (w 0x12ac3e586e2924b 0x1cf23e5c1bd1392 0x141a4b5c78f0956 0x12ac3a787411066)) (q (w 0x1d2403786f29067 0x150c1e587cb1066 0xd8449f85a50a32 0xe9444883a706d6) (w 0x1ec4a18185067a 0x38418647cb8052 0x139427581df048a 0x17342e386b50d12)))) (q (q (q (w 0x220c15586190c3e 0x39c01a802b054e 0x15cc1ff841b01a2 0xdac22c89250f96) (w 0x2419e83a7074a 0x80c439813b0bba 0xb4c17a82f70362 0x9344b581bd127e)) (q (w 0x22444a18945030a 0x16a2015c02900f6 0xc3623381df8ae6 0x122c3e5c13b08c1) (w 0xce419e83330bba 0xa41d183a506d6 0x20ce0c289431122 0x26fc20d80e70bb9))) (q (q (w 0x22441b58397085e 0xcf42ee48739286 0x224423283a70276 0x122c3564883830a) (w 0x276a356c461059a 0xac44186ad08b2 0x250c4a28185049a 0xae014807b1122)) (q (w 0xac09e837308c9 0x224403d8029049a 0xae0c289451286 0x104c19c89071259) (w 0x9360078373074e 0x117418b8339120d 0x12ac3a746ad874e 0xf140c148838fea))))))))) (q (q (q (q (q (q (q (q (w 0xccc19c83a510e6 0xc64126848b0926 0x250c0c286ad06d6 0x1a4a0c1c8910052) (w 0x272631588738d4e 0x27460f386790a1a 0x1cfa4ebc7f90f4a 0x275c255875313a2)) (q (w 0xd840c1846101fa 0x250c44880290d5a 0x1ec4418185127e 0x2492015c02b12d6) (w 0x21d421d81a5034e 0x17741b584550666 0xf941ef83a7074a 0xac18d84170826))) (q (q (w 0x250c0c2824d00f6 0x1692015c0291122 0x24942a185ab053e 0x16920c1c3330786) (w 0x222c2c3823f0442 0x60e1d281830356 0xc6420983df08aa 0xce40c1443b86d6)) (q (w 0x88411f41838666 0x87c11f4875843a 0x21d42d588838436 0x25dc1618242924b) (w 0x106c05a85dd006a 0x1ec2d585a507fe 0xa44a18185049a 0x24fe44884610056)))) (q (q (q (w 0xd42d483ff0835 0x250410285dd0586 0x150c2ad823f0482 0x9344a28397127e) (w 0xdac0c1843b08c2 0x1ec4a183191122 0xa40c2802b124a 0x17760e8823e8307)) (q (w 0x25dc102893f838a 0x60c1d28833067a 0xc641268945124a 0x250c0c2802b0876) (w 0x60e014807b1122 0x90c0e880350389 0xa5c2c34833847e 0x260416585a71283))) (q (q (w 0x7844458543040a 0x21b41e1841b1066 0x11641998339074a 0xdac21d81830916) (w 0x251403d831906c2 0x22444a18185049a 0x1ab2015c02b0052 0x61401583a70826)) (q (w 0xae01488911286 0x4dc09987730d59 0x10640b58413062e 0x12a43b44183867a) (w 0x26e43db41858eda 0x230408f843b8e56 0x1fb43d180fd0056 0x48421d47698952))))) (q (q (q (q (w 0x12a43f687a30ed2 0x5ac0c2891b01fa 0x10ee18b802b0832 0x1da64bb805d0485) (w 0x13a415183250d11 0x1db63b4878e864b 0x9e419281b3037a 0x1fd43fc87a50992)) (q (w 0x60c0c2891b0876 0xc5c03d8029067a 0xac20c816b066a 0x169414f85868307) (w 0xcb41c6838f0b56 0x1ec01488e906f2 0x10ee49d8678864b 0x13240de81e709d2))) (q (q (w 0x1dfc4c887590eba 0xcf448b80150eee 0x3f419a807b0952 0x60c02f83250266) (w 0xac20c816b062e 0xe44eb876c8ee7 0x1fd43fc88c70992 0xc9409987730272)) (q (w 0x3f40c1836100be 0x1ec18b841902d6 0x26dc01541838056 0x18ac13c82ba8edb) (w 0x1a4c11f85c70f0a 0x150c28382050ab6 0x169416985190446 0x106c43683ff0b52)))) (q (q (q (w 0x3f403d800701d6 0xa447c802b0272 0x116422d83a506d6 0x60c1b0805f064a) (w 0x544c889368c57 0x17c19281330c56 0x271c035462b8056 0xa9c15185790156)) (q (w 0x1ad4304861b0b1e 0x17342e181c90bce 0x1a3434786eb06b6 0x88c2a185070796) (w 0x16a42d282d30a32 0x10bc43683ff0e12 0x26b400b841b083a 0x1d6c3d3879f002a))) (q (q (w 0x6f44e8875d0e4a 0x3f403d862b044a 0xac09281330272 0xe941b5802911f2) (w 0x17c192845908b6 0x1e52035c18306c2 0x8142ad81bd047e 0x273411185430546)) (q (w 0xffc38b85a90b4a 0x9e420d842f10da 0x179e3bb87ab135a 0x4e407e807b00d6) (w 0xdac01488f90056 0x116422d876d074a 0x13240c1805f064a 0x4e407e807b0bce)))))) (q (q (q (q (q (w 0xdac01488f90056 0x116422d876d074a 0x1ae0c1805f064a 0x79c28589c90579) (w 0x8142ad823f0f32 0xb4c28c82230a86 0x21b41ff85a90b4a 0x1dfc3d789ad0836)) (q (w 0x4e407e807b101e 0xdac01488f90056 0xc9422c845b074a 0x1ac0c1836100be) (w 0x141c233897e80d7 0x1ad434784bf01c2 0x186c2e685c30cea 0x6f41d482a70c32))) (q (q (w 0x1e341d284c9084e 0xa43f487ed0e1e 0x26bc254818300f6 0x20cc07280d106c2) (w 0x3ac074801500c2 0xc96015806b02d6 0x169c3d281c305a1 0x141c286851903ce)) (q (w 0x186c2b985c30d1e 0x1e3c26482a5094e 0xc943fa87f90842 0xa400a80611066) (w 0x3a4068836100f6 0x1ac015816b01d6 0xc96365868e8387 0x79c153850d0c36)))) (q (q (q (w 0x132449b875d037a 0x1ddc3bf899105a2 0x70c00681970332 0x5ac06880e901d6) (w 0xac03d836100d6 0xe9a035c183074e 0x60c03581c38632 0x60e1e183a480d7)) (q (w 0x143435786bb0d21 0x172c15c45e78ad6 0x171430e82a28c37 0x1bdc46b87bc8c57) (w 0x1fc0c48989131a 0xac009806b00ce 0x1a3601482cd05f2 0x241c3d6894f0835))) (q (q (w 0x11942308253073a 0x1e8c3d4836307ca 0x1ac0ab80290d1a 0x6f401580e90026) (w 0x1e8a1b1c4a9048a 0x12a41b18133122e 0xc1a1b1c0050056 0xa8c3dc861d10be)) (q (w 0x246c166842105a6 0x6f411883630f4a 0x44002806b00ce 0x521b1c02b0026) (w 0x1086035802b010a 0x6143ae813905a1 0x234a0c2c02b0332 0x1a4604588d90952))))) (q (q (q (q (w 0xac3d0808b0841 0x21fa210c18500d6 0xa434884210272 0x614035802b00f6) (w 0x1bdc4c587bc8843 0x19c03f8189131a 0x1a4e015801300d6 0x9b4357c1bd0545)) (q (w 0x614035807b1376 0xd8c30585c50c3a 0x141a0c2c2250842 0xd842ae875d8a32) (w 0xf9423283990f5a 0x13943d184eb09da 0x1ebc0de84a90992 0x1a3c03581850f4a))) (q (q (w 0x171434386090b86 0x89421083630c16 0x1e8c25487a486c7 0xd8c347c1330262) (w 0x89401581e70842 0x158c406476d83c2 0x8c41db82450ee7 0x171433a860b097e)) (q (w 0xd7430c861d0b9a 0x109c13c841b0546 0xe641ce8467120e 0x119423087170f56) (w 0x4cc1f2898d0d1a 0x1fc4d680150df2 0x6f43f480850116 0x1ddc3ff880f0952)))) (q (q (q (w 0x7843b687f50fae 0x19c015807b0052 0x22dc34944bf80d6 0x4c01480050022) (w 0x27643fc468d87ca 0x12a44ec87ec8d27 0x1a4e03580670d26 0x1a4c3fa84a90fd1)) (q (w 0x1fb2346c07b0d1a 0x189c33c87f90952 0x4cc34286090b86 0x19c015868d01fa) (w 0x1eaa25fc4bf00d6 0x1a3c03d8363030a 0x16aa0c2c02b097e 0x87444583638802))) (q (q (w 0x80c0d6821b113e 0xa40058011030a 0xa120c2c22500f6 0x80c09c89bb0356) (w 0x81e0cb8059040e 0x12fe18c831b08c9 0x1ac348801502ce 0xac035808b0056)) (q (w 0x1ac042802a8c4f 0x1ddc4ec877e8d1b 0x81c210868d0c4e 0x1ec11281850d22) (w 0x1ee03580670056 0x190c0c2c6c30cb9 0x263445b8188840f 0x24dc3c9813307ca))))))) (q (q (q (q (q (q (w 0x23c03f87590f16 0x12a421a80850116 0xac014807b11b6 0x1b0c32b402980d6) (w 0xc841b386430057 0x1ee24188ca80d7 0x24da210c3c7098d 0x90221ac08b011e)) (q (w 0x158c3e04627848a 0x197612984eb0caf 0x1a363cb824f0df5 0x1a32347c22504a2) (w 0x146c2d0468d903a 0x1a4e0f082d08d23 0x2694351881d0aa5 0x1ad435c85cd0b8a))) (q (q (w 0x16ac2b985190b1a 0x130c49447598b52 0xb943e284ed0eb2 0xa408682bb05a6) (w 0x1f023acc7bd0f6a 0x2f400a476d8aba 0x146c2aa485f80be 0x1aee35d868690db)) (q (w 0x21fe3da83c111c1 0xce4199848508c5 0xe8a445c39f07be 0x21fc445889180ae) (w 0x1ed41f283df118a 0x1214199488b8f7a 0x22de241845c913f 0x2372465c2e50e4d)))) (q (q (q (w 0x10ea469c0e9122a 0x8fc273879d03c2 0x74427680fd1236 0x71c0e287c302d6) (w 0x1ed420d83350736 0x1f0446981b30ec2 0x12b43a0842d078e 0x17b443f88b70f6e)) (q (w 0xcca21dc87f085a 0x10ec01445ed87fa 0x234e04783a28877 0x22dc199848508b9) (w 0x1d0419c84ad0f6e 0x1ed40e388d3073e 0x10ec01487610f7a 0xc401c83a0916f))) (q (q (w 0x10ee21d88b711af 0x245245bc339073d 0x1d044be88d98116 0xf7c1f087b7095a) (w 0x12b43a048db8876 0x222c0e387b711a6 0x10ec3b0887f11ae 0x18a221dc02911b6)) (q (w 0x1f0c33c82790c56 0x5ac07e891b0f3a 0x8fc0f08061135a 0x10ec0d987610f6a) (w 0x10b424184c68c53 0x1edc315c36b0666 0x1d0425584ad0f72 0x71c0e281d10c52))))) (q (q (q (q (w 0x1ef43da83970672 0x74601c843b0ec2 0x742314c93f038d 0xd7a0e8c43b073a) (w 0x74401484310732 0x7140e981d50876 0x23c3a041d38ec2 0x1edc1cc862a8cf3)) (q (w 0x1ed425584ad0f72 0x74c33c843b0f7a 0x5aa0e3c761038e 0x10b420d41d38266) (w 0x1ee41d2887f07c2 0x26b40e987b70952 0x1d8400a81c703a2 0x2d4230462b8f6a))) (q (q (w 0x21fc21684830836 0x1ee43db83e5074a 0x18ac3a084ab095a 0x1d8400a81c703a2) (w 0x184314462b8f6a 0x1d840e3843b0c56 0x18a60d5826a838f 0xa8c27285650b19)) (q (w 0x171430c86830d72 0x18ae35086a30b9a 0x273a33cc7c30366 0x19e44138557048a) (w 0x1d040b581710286 0x1edc1bc84ed095a 0x10b43e0841b07be 0x1ed443f83c70792)))) (q (q (q (w 0xc4002800303a2 0xe2c1d481c7006a 0x154a21dc0290876 0x140e11684e50a06) (w 0xc40e8843b0749 0x13141d241c7838e 0x19ec26341d18836 0xdac20683970672)) (q (w 0xe94216887e8877 0x1ef43da843b0836 0x15d44cb443b8052 0x119c46782790f8a) (w 0xce448d84c70f3a 0x74419e840d072e 0x5ac07e81710e4e 0x10ec3db84ad0e82))) (q (q (w 0xa43b087bd0f6a 0x6f431541d18f86 0x75c1208787104e 0x5d442f803b008a) (w 0x13b4256874102d6 0xf241ef87c10f6e 0xea41e0887f078e 0x71c3b087b5074a)) (q (w 0x74420987c30052 0x15840ec84fc8077 0x10c419940458aba 0xd4419941d1885a) (w 0x17342ba892083af 0xa8c2d286190f8a 0x26f4140826d119a 0x1f0c0de88310f3a)))))) (q (q (q (q (q (w 0x1efc3c387610f7a 0xdb42638167083a 0x16c033838d071e 0x1d0404788d90732) (w 0x14a221dc03b095a 0x85c04d84ed070e 0xcdc032824909ce 0x17d434b8651033a)) (q (w 0x16bc2d985b10b6a 0x42c13880db0002 0x1a1c22882a3054e 0x1754302866b0c3a) (w 0x182c2e685c30b8a 0x1a140e486070c12 0xb4c17a81e10362 0x1ef416582d105ee))) (q (q (w 0x1eec3d9875f0ec2 0x26e2c981bd0f86 0x114415189a30cd5 0x26c3ce810d04f2) (w 0x1c9c252870b067e 0x2fc0b881750666 0x119c1fc83d510be 0x6f40e884c70836)) (q (w 0x10ec1bc84ff0f86 0x23643c386ed014a 0x1d04047807f0116 0x1ef43da87b7095a) (w 0x16c03383610ec2 0x26e01d8399073a 0x115410bc1d10835 0xe743de87b50493)))) (q (q (q (w 0x10ee04d836b0076 0xdac21d81d1098d 0xe643de87b50136 0x1db201dc0290076) (w 0xe34124409b8a32 0x102c43f84c68493 0xa401d845d07be 0xf8443f839e8877)) (q (w 0x12a43dc83a711b2 0x1edc25687410076 0xeec1cf45298876 0x12a43dc8529042e) (w 0x1ef43da843b0f6e 0xfe410b45298076 0xe443de87b510fe 0x16be1fc8332842f))) (q (q (w 0xe7c29482170051 0x13b404d42178076 0x1b1c2c6859b09d6 0x102422e409b8d6a) (w 0x16c6241889e8a53 0x8c427382450cb9 0x26a2dac6070d06 0x6f42ba85b50b9a)) (q (w 0xce446787c30f8a 0x119c19a87bd0f6a 0xb94165879c8137 0x26c37645b585a6) (w 0x19c469807f0f0e 0xee10b803b0746 0x12b419c85b10f6d 0x1ef43da803b0e82))))) (q (q (q (q (w 0x1034263403b842e 0x155a01dc2170076 0x173435088270c4e 0x1c9c13c87590c4a) (w 0x246c0b884ed0f3a 0xcf40b587c10f86 0x1d041cd83c9078e 0x1ed421d87b7095a)) (q (w 0xea410b81c70ec2 0xee01d84c30076 0xa204dc39b02d5 0x13243df403b8076) (w 0xe6e4d38506842f 0x1a8430586890a05 0x187c2e685c50b8e 0x13b415386190c3a))) (q (q (w 0x26b221dc253037a 0x1bc28b874106ea 0x181c116823103c2 0x94c41386a10b9a) (w 0xf241e386ed0f82 0x2654014803b0ec2 0xea40de82250f6a 0x1d0425687b68a07)) (q (w 0xe941cf816906e2 0x140e01d84190a06 0x110439388ad0f39 0x228c24484590aea) (w 0x12c401d841708ce 0x1edc3e184c90052 0x1bb421d87c08883 0x131c2e1c3c9078e)))) (q (q (q (w 0x104401480d10882 0x171628187bf0076 0x171422e84c3073d 0x105c20c80290f6e) (w 0x170c1d245c58076 0x12b43a089ad010a 0x3443b087b50b8a 0x1efc01d84190052)) (q (w 0x1841d345038a06 0x1ed44d680831066 0x1e1c01d84190ec2 0x21c2f545c38a06) (w 0x6022e2c3a708ca 0x1da4462812f01ce 0x11841e48399016a 0xdcc3df8441098e))) (q (q (w 0x12b43db85c506e2 0x140c3c385c30e82 0xa420c84170822 0xec0e387610f6a) (w 0x71e1e088de8077 0x10461e4807f0741 0xe7a20bc08f074d 0x23fc3074441878e)) (q (w 0x19c0de823109da 0x94c1cf83a70752 0x105c49b84410fb6 0x4c18b84110dde) (w 0x104618c8009001e 0xc8400089c30c85 0x9bc13b89c48a07 0x67e0cf801484ef)))))))) (q (q (q (q (q (q (w 0x16921e7c3cf0665 0xdc41cf43ff87fe 0x171624385a88b87 0x6722e3c5a90f35) (w 0xe3423045cd8c2a 0x21442c745eb88ca 0x181e2ba86058b5a 0x1b52305c8530971)) (q (w 0x16b4225860f9246 0xa9447e81608c2b 0x187617783068c33 0x151230fc8f1060d) (w 0xadc2b84545872a 0x103c20342b78a1a 0x146c2834415882a 0x189e08b815c8c4b))) (q (q (w 0x10de21c84370665 0x91421cc4eb0ac5 0xf3a315c30b0b22 0x8842a243cd879a) (w 0xb221e7c5630aba 0x16422a2c297053e 0x190e27684271092 0x22422eec5dd0485)) (q (w 0x22ec25c465d80be 0x14dc288466b889a 0x19ee03f83a48cf3 0x1a0e27783b10aa1) (w 0x1c8a343c6d50b59 0x11b4237879b05f2 0x171e23685c70d73 0x171a3acc46d0c15)))) (q (q (q (w 0x1b2c36a45c788ce 0x166c364c5ad0d92 0x193632683208dab 0x1a223b0c6c70b39) (w 0x13b427185ad1202 0x2140b546898f2e 0x20c62e586dc8edb 0x1542419c5ad057e)) (q (w 0x188a41fc84b107e 0xa9436e86238c82 0xcc1cf48498b5a 0xb9415d40338746) (w 0x214e432884a90a3 0x217e1ca8393098d 0x138a432c8710b59 0x191c190487189da))) (q (q (w 0x21fe49983068c8f 0x113a445c117057d 0x192c1904891822e 0x14b6108852c8c97) (w 0x19b2103c2070641 0x20c42d6466d8cfa 0x214e42987969063 0x1132418c8310575)) (q (w 0x21a2307c5ad0c1e 0xf2441348bb8906 0xc744ca48cd8752 0x161e26f858691af) (w 0xf9a142c1990509 0x65c10043e78636 0x8160cb82048403 0x712101c1970405))))) (q (q (q (q (w 0x137c2c241c5832a 0xa0e0cc82828b0b 0x150a1bcc31906f1 0x136c27d454389ba) (w 0x151e26e854689f7 0x13f22a0c4dd0a81 0x21421a44fd89b6 0x236626f8940886b)) (q (w 0x16020f7c18f03dd 0xc441b4458189ae 0xd9e188836686d3 0x9fa0f8c18f03e1) (w 0x1354297427f8322 0x14ae26a852a8a5f 0x7b21eec31307b9 0xc3c19b41ed831e))) (q (q (w 0x132e0c984ca866f 0x189a44ec4ab1139 0xbbc2da4627895a 0x236e0c789c68b6b) (w 0x1d62124c3190491 0x12a433547598952 0x16f62de80008cd7 0x22dfc5bf0001)) (q (w 0x16dc00045b38b66 0x62dc80008b6f 0x6722dcc5f50339 0x17e40ce45f58bee) (w 0x17e62fd819c8bef 0xc820cec5fd0339 0x192419045fb8c8a 0x12be33884ae8643)))) (q (q (q (w 0x16b22fec6dd0b59 0x1b2c2f445ad8db2 0x175e35385d68bd3 0x178a2f0c67d0bc1) (w 0x1b0c32745e38c82 0x180636186008c83 0x17d22d9c6c50b65 0x1b142fd45f58d8a)) (q (w 0x16de35985b68bf7 0x191a2fbc6b30bed 0x1a7c00046458d66 0x17e634f85f88003) (w 0x1982190c69f0641 0x19cc33746478ce6 0x16f633985bc8c93 0x173a325c6730c95))) (q (q (w 0x18cc2df45cf8c66 0x6560ca80148b7f 0x520d1c1a30029 0x62c00a419b8336) (w 0x65e0cb80148317 0x520ccc1990029 0x1dc400a41a18342 0x193e39d80148c67)) (q (w 0x52330c77f0029 0x1c8400a466f8ef6 0x19ce3bb80148ce3 0x6c200ac6e70029) (w 0x340d84007800e 0x4600881b0801b 0x132a0d8c7650361 0x2252265c4d1062a)))))) (q (q (q (q (q (w 0xfec46c467d83aa 0x66e18e819a8d3f 0x18ca0c5c7630315 0x1f4c0d846338fa2) (w 0x193e3a2864e8363 0x19ba330c7df0cc1 0x1ca4338466f8fb6 0x19ce3eb86728ce3)) (q (w 0xe7a00ac6ef0029 0x13f42b146a7866a 0x1ace4d88221034a 0x43442846c3808a) (w 0x3400381988d8b 0x1b6616c83068d97 0x217236ec3950ac1 0x18d2373c4f109e6))) (q (q (w 0x16f430b46ef909a 0x1cee29e80448e43 0xde23b1c15f0e79 0x16e1d2839f00b6) (w 0x15742b182211361 0x189443985ac8ecb 0x150a3b8c7950f2e 0x17023bbc5a90446)) (q (w 0x164101477b85da 0x1f46377830a8eff 0x1f4e185883d0b21 0x1f5e36d85f102b9) (w 0x1b043c3863f10fd 0x125c3cb84ed0b1a 0x12543cd87990aea 0x21463c587930666)))) (q (q (q (w 0x187243fc5190da9 0x1e1c28c859b1166 0x119c2618851008a 0x1e642ba84970e46) (w 0x1e4c19984950f36 0x1bbc18348518f16 0x22ce28c8560912b 0x112c2b585010b35)) (q (w 0x159c22645019212 0x16a2362c59f0d8a 0x57439e48d987f6 0x238610e854691bf) (w 0x652474c5110a2e 0x192c34d48f18062 0x189247fc2130a56 0x15d4264884b12be))) (q (q (w 0x222603388889097 0x116c32e8033126d 0x214e2ba88528cbb 0x1e1c466881d10f9) (w 0x26fc073893690fb 0xf2443e8796919b 0xccc21684c70842 0x2146428878b0f26)) (q (w 0x1496293852510b9 0x187a43ec2450aad 0x21942a8490185b6 0x1dde3bb85a490cb) (w 0x802474c37111d1 0x43436249158586 0x1a942ab46c588ea 0xa7c2d546a58616))))) (q (q (w 0xa7e14f8586922f 0xb2a48dc3950089 0xa7c2d5492184da 0x834297429f8b4a) (w 0x16aa494c50d0a0e 0xcca35cc4670d72 0x1a7224fc49f0942 0x22843c244a18b82)) (q (w 0xffe1fe83fe9277 0xadc229493f853e 0x250e27b858c9283 0x14aa4a2c51b0b35) (w 0x14ae2cd859f0426 0x257e1a9834f0ab9 0xd662b083590abd 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(20,1835103),(21,3187019),(25,13960298631),(29,778304),(34,1085497267870892232),(45,1053962173532438726),(53,247615211787412703327658983434),(61,8412728729038447321282),(74,129207784038539),(77,941361734198968470),(112,206715971444761),(168,11142315338119445266446),(193,132504641650830),(194,3187027),(197,80273610948643),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,14905419600110310195234),(207,873791246241448070),(208,873793445264703622),(209,873797843311214726),(216,107214464712872),(225,13289152654),(226,11275657350),(227,1026944424327389378),(232,1026944424662892738),(233,986375739636080782),(235,8412692695292619317442),(239,139102986403957),(246,10994520702001000833034),(247,10994736874783114616842),(248,10994736881380184383498),(256,837765199746654346),(257,1053937981860438154),(258,1053944578930204810),(259,12507342888122402275394),(267,128650578780224),(292,68917073748282960053321878),(294,1139536064748306571),(315,2028404386283890317982686632820742),(319,11289920815357093109778),(321,12483723443),(322,12081062034),(335,139104060408020),(341,1515672),(342,175926222905361),(347,7505387856700126030729720984199195),(390,139100838338653),(400,14794739153262386675778),(402,3416427),(411,179225227747334),(428,132506990485680),(429,517511530893232829659740225671),(433,1139545411738575036),(435,1486237360156401674),(436,1486246156249423882),(444,1053962173263995018),(461,7505387898412235848170025041674314),(479,1026937277300359313),(486,8892357587952331268290),(487,76171219020335037466517712),(494,1522266157712302098),(499,119860996235410),(511,139104060383445),(520,15101091999),(522,9003002016999626956948),(523,111063963394207),(528,132506252443864),(535,1026940025743884441),(538,87420973473838),(539,8412728726838417309849),(540,132505111232617),(541,508965584919248913),(543,1715930288477519914),(544,132506252296390),(591,9335079443521531822237),(592,13466573562360965169186),(595,522480785270652950),(599,1765463836863447070),(601,8892357580805304320194),(602,13577312602189237444625),(607,14698438810),(613,194621209395299),(614,1868003),(637,16108036264),(638,15638003880),(640,567652471836953652352421959925243681923154),(641,2028448957264014187361744988487686),(658,20771479616325677961960456857401491490),(660,990912329109029063),(661,940944446718682437742161002572),(662,2515288693821595292415957181939761),(663,13429788193594314162220),(672,1135039063399416012),(673,1080994218401956012),(674,134702725243050),(675,1135039063399170220),(704,13724936101522781667380),(706,16913440948),(707,16443408564),(726,3473502),(727,8412710709141372993730),(728,8412728729038447247554),(729,14499438098204019736582),(730,801725404456394781),(731,14647012050793696149510),(732,14315123789751604543522),(733,1085495067169652879),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,129207314809030),(738,1139544861244612796),(739,73751374862455614747664430),(740,1932097572764876880),(741,3547451),(742,2312442300355490579888528234397714),(743,3350793),(747,3481873),(750,96218677321870),(752,3514649),(753,3547417),(755,35063092001900240965287978),(756,3416349),(757,120410617782426),(758,8412710712439907877058),(759,1364642366220353550),(760,3514655),(761,2351198),(762,14499591230488700059682),(763,14647165183078376472610),(764,14794739135668052885538),(765,14499591248083033849922),(766,3539038),(767,120960977158283),(768,3186987),(770,7785398360),(771,68727195025496),(773,53332622934104),(774,2482270),(775,423388948615282714),(777,3186995),(778,423388948615282762),(780,423365854844076046),(781,1950091627960090666),(782,175930249584669),(783,63777580523580),(785,3547447),(786,13356005721448725102666),(787,1288079525166702614),(788,1080963428250878096),(789,13873392827815451885633),(791,25233858648),(793,80273610948709),(799,3547457),(800,3187015),(801,508960090515701785),(802,14647165200672710262850),(803,3318099),(804,3318109),(805,14942313105852063088706),(806,15052993570294320398402),(807,711649014735487006),(809,3416435),(811,1044949474571321408),(814,66196474086744443153694766),(816,80273610948722),(820,1139543212648317098),(821,3579082731499056414746),(822,3514715),(823,1080944184179867760),(824,702641815480746012),(825,1053922586415644778),(827,3121505),(828,1139539913509281994),(829,114362498146449),(830,15637995687),(833,1657386792527863881),(834,166029410254862),(835,3407966),(836,8855220835598125809710),(838,1080959577744744497),(839,1080943079768596527),(840,14020088508102268911676),(841,102816283836459),(847,16443400371),(850,508963937866752048),(851,13960298567),(853,129207314727054),(854,9335079442422691348622),(855,20804157487),(857,76171219033846934517940424),(860,626468993401625645455355109422),(861,3449191),(865,76171219020332837100945608),(866,63145348290970495287153816260596686877),(868,3121246),(869,68915929865480813025755282),(872,51681409073200),(873,3383667),(874,563013732344250460),(875,3440734),(876,175926223003677),(877,3506270),(878,1085489020191482032),(883,259997634494815537700442308642),(887,2629726),(912,11326598117525976858630),(925,9335137994165515296968),(929,1134993975368638494),(940,68725987041368),(942,1630433364417462346),(944,1855551773738893372),(945,86444616281004058173718542),(946,9298244509318241714380),(948,8633913992245169840270),(950,87421510402187),(952,594281947437459929245023813678),(953,8634121175970641477738),(955,9335151511563212128460),(957,1012672734756945604285477224482),(959,1053937981860438159),(961,1711436585595797564),(997,990912328639144083),(1000,6308765744),(1001,57180510756912),(1003,51679127093270),(1036,120410080764051),(1037,13429788191944845393964),(1038,95667176218673),(1039,24025825347),(1040,24025825315),(1041,8412692695292954902722),(1042,13557637262),(1043,1657420330048561232),(1044,3383655),(1045,3383583),(1046,2629919),(1047,1445707159513022486),(1048,423371354281492506),(1049,423370803921633306),(1050,1080987066072694873),(1051,112713499025550),(1052,29058670640),(1053,3449209),(1054,3088705),(1055,4280153591239116783696),(1056,175929444278289),(1057,8264979067335235330075),(1058,3383599),(1059,3088737),(1060,6308642838),(1061,4612203994514123849802),(1062,3383390),(1063,2398346971951317467150),(1064,1013422079767593006),(1065,72541969206828583055196206),(1066,53332622901328),(1067,522479685759336518),(1068,3383611),(1069,2892091),(1070,2028448957264014187371642338213922),(1071,130307229155533),(1072,3481959),(1073,233652798144550),(1074,508966138500857936),(1075,14351864145614343323654),(1076,129207382008018),(1077,15839617219),(1078,13577366650333239574576),(1079,3023211),(1080,196820165476422),(1081,3481963),(1082,130303873360014),(1083,3547423),(1084,1058448728514674830),(1085,166029477404714),(1086,1657421977235554384),(1087,1067421838948941916),(1088,175929444278319),(1089,103915594293390),(1090,8855419025868775497821),(1091,8855139778499468304443),(1092,13959225359),(1093,11584965138294637936671),(1094,12987016787982040104977),(1095,10551960998558575091726),(1096,104575551798932479471476767),(1097,27649384496),(1098,6308765756),(1099,1711436585125765173),(1100,8892357580805304287426),(1101,8707921645472109117579),(1102,1288082821822488590),(1103,68917073748282960657318082),(1104,1666395090623021115),(1105,995363693812990016),(1106,1139543212648366288),(1107,914316493377454108),(1108,1139543212648317130),(1109,851266649557827642),(1110,37783212025550101717409821),(1111,3514721),(1112,3449143),(1113,132505111232621),(1114,209461327659056),(1115,13960298697),(1116,3383643),(1117,1058469622188777682),(1118,2842939),(1119,3416379),(1120,981864992377716826),(1121,1134987379708313724),(1122,80273610948672),(1123,1008886590141939808),(1124,837749804301860922),(1125,702630265642000443),(1126,4624909386111603211085165754400814),(1127,9335079445721964413122),(1128,139102919434394),(1129,114362766712991),(1130,3481903),(1131,227),(1132,1139531666299707580),(1133,2170465435547780508135207559380998),(1134,13557227662),(1135,86444616281004058173718550),(1136,1135039063399170219),(1137,878304192523108507),(1138,64080595611984007657504902),(1139,14765744323),(1140,9298240006267967594700),(1141,8855446073860858970254),(1142,3383607),(1143,196819158614063),(1144,873790146729861258),(1145,2629943),(1146,21542256662),(1147,171153830015320078),(1148,16980418780),(1149,3023135),(1150,2547999),(1151,2271899778577775247328590166507581),(1152,563013731001835579),(1153,423364756406321166),(1154,3547439),(1155,9335079443522806939842),(1156,3416445),(1157,96768768688287),(1158,14315123807345938333762),(1159,16980418748),(1160,1135006073687965820),(1161,986391133402873998),(1162,6973652980766849851530),(1163,1139545411738632373),(1164,1058448728581857446),(1165,8892357585753039544520),(1166,1062978718233223343),(1167,96217939001494),(1168,103366643630131),(1169,3416411),(1170,1139531663749259406),(1171,13960290446),(1172,901329760961728956335557017674),(1173,7674737343057508827270),(1174,120960977617035),(1175,1134992872366907451),(1176,837755300248821821),(1177,9297942725251046023214),(1178,196820165247014),(1179,783706608773414958),(1180,1053929181941620766),(1181,111832501286838182271926318),(1182,1053965465825337440),(1183,139104060408025),(1184,503678057627796674783938580335646133010491),(1185,206715971575849),(1186,14020088509751939129436),(1187,8265123215508995563547),(1188,102816149790859),(1189,1085497267870630056),(1190,51679127060494),(1191,132505715417264),(1192,3481969),(1193,9298167939323382202461),(1194,129206173802669),(1195,1135039063399211180),(1196,1080987070167130256),(1197,202317723697232),(1198,3383659),(1199,132506990485703),(1200,76472970792326687528386754),(1201,129207784136843),(1202,120406858686539),(1203,118760544583763),(1204,118757322809415),(1206,3449203),(1207,1860046026913169450),(1208,20804132886),(1209,120410282180750),(1210,115462009700441),(1211,8633913992245169733770),(1212,132506721845357),(1213,13959807111),(1217,25569009724),(1218,563013731270271036),(1219,563013731270271005),(1221,35737282158606),(1223,35738154844182),(1225,87421510336535),(1228,94912114609282094211678234),(1229,13557153927),(1230,3039601),(1231,129207784661162),(1232,8412701701942118252738),(1236,292766414727782426),(1237,27649704024),(1240,1135037413930401964),(1241,3121529),(1242,563013732344332380),(1244,517949695235170330),(1247,8412661165696778182803),(1248,139102985822269),(1250,2028404384168011861222355525255174),(1253,206715904262229),(1255,1058448728581857422),(1257,202317723697200),(1258,1139544862318485724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577915,get4 s2577915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ae2d283fb053d 0x15b42b580b107b9 0x34407288de8163 0x155c1c4852c91bf) (w 0x1182296c4ed0aa2 0xfec10d8377122a 0xa7c2d585110a26 0x14b43cb853113aa)) (q (w 0x119c3c4879109fe 0x141a48ac8d70f36 0x14aa4bec38906fe 0x2c2295c64b0d36) (w 0x86c100497f840e 0x260623085ab0586 0x241c4af88cd0835 0x23363c9878b1302))) (q (q (w 0x23341ef8455053d 0x1444289836f06ee 0x2512466c53111ae 0x172436d49458aea) (w 0x260609782ca8b93 0xb344c4c2930509 0x22924c8c2d1131b 0x24da1abc35706ba)) (q (w 0x6721aec0e701c6 0x7dc2a3499584ae 0x181a4cbc5170a22 0x15e44ca49a3883a) (w 0x272c302830b0c96 0x1e1c4d584f709ea 0x21343ab87890f22 0x17f431f86d71076)))) (q (q (q (w 0x14f414f4995883a 0x15cc16985c4934b 0x18144e08306934f 0x12442468332935b) (w 0x145c1ca88e0891b 0xd841cd44918a22 0xe6e230846307aa 0x802470c5330a21)) (q (w 0x144428b853b00ba 0xff41c888228a77 0x26be299855c9047 0x255629c89550b55) (w 0x19e24dbc2db060d 0xbdc2d5436f86de 0x2ec14246798a72 0x7b24ddc2c9059a))) (q (q (w 0x16aa4dec5b90c02 0x9a217ec53905fa 0xcb442849c38432 0xf3445249c78652) (w 0x7ac1ed85be9393 0x1ae432687851282 0x1e243c8846b08d2 0x141c28c850d0eae)) (q (w 0x11bc17e8722939b 0xb5c2dc42fd88ce 0x275e1d4856293a3 0x5724d7c3cd135d) (w 0xe3c22e49d981b2 0xe4419949db872a 0x277e29f85a693bb 0x1b124f0c3610d4d))))) (q (q (q (q (w 0x14c03546c585ca 0x19c21a876280d7 0x1d8e10e8200886b 0x97e12f85f50c21) (w 0x184603e8079126d 0xae486802b06d1 0xda620083fb10d1 0x15b24f1c0fd0869)) (q (w 0xa7a2bdc57b04e2 0xe8a4f2c3330a6e 0xdb447049e780b2 0x118c1f289e291c3) (w 0x19724f1c37110d2 0x21a4231865d817a 0x211c25c49e986e2 0x19441d585fa908f))) (q (q (w 0x1ad4317879693d7 0x17ec32849ed909a 0x12ec4f5833693df 0x27c6305878e93d7) (w 0x27ce12b825b0b81 0xeac32687870616 0x1d5c3c487910976 0x19d435a858d0af2)) (q (w 0x107c212884d0c6a 0x12ea4fac79709da 0x1b1c2cd852b070e 0x15243c487910cea) (w 0xce41cb80448a57 0x15d4426852a93ef 0x1852295c79b09fe 0xd744fb841b07aa)))) (q (q (q (w 0x14443c6836106ea 0x10742958531119a 0x109c383841f084a 0x1e3c3cc89f113ea) (w 0x27aa1aec793099a 0x1a2427684e5004e 0x13243c487910f2e 0x1b5c35d884d0cea)) (q (w 0x1336305841f084a 0x14ae27981b909c9 0x158c122830b0f0d 0x163427584bb0752) (w 0x133435a86750c6a 0x2643744615909a 0xe7c1d383cb00ce 0xd841be83830412))) (q (q (w 0x148c01f85070a12 0x19542fd85f50b9e 0xcd401383370ca2 0x15e42c484e309ca) (w 0x109c266852b0c2a 0xc943058425083e 0x1b5c34385d50d76 0xd743ca84c9109a)) (q (w 0x1e3c3ab87890f22 0xd841d1403f8f32 0xd761c685ec8133 0xe0e07e813b0869) (w 0x24dc266c3750745 0xf141d2833b0c22 0xdb441b43c58c22 0x1e2c1e286110666)))))) (q (q (q (q (q (w 0x9c19b43c58f26 0xe3c2ae452389ca 0x12ce1de84b28b9f 0xcca2eac3c3116d) (w 0xffe298835707fe 0x1aca2f6c33900b5 0x173c3b245f5871e 0x17d62fa80448b9f)) (q (w 0x15c22d7c38d0b5d 0x1a0c035461584da 0x1dc419289510a12 0x1e4426486870b5a) (w 0x1e543cb851b0f12 0x235c29d88e880d7 0x1ac1b88463025e 0x1c8c23d847708ce))) (q (q (w 0x1e6c236878d08fe 0x1ae3cc878f007e 0x21a41de83c31341 0x119c3c9878b13d2) (w 0x1e3c01f846d0f1a 0x2c41a382068a77 0x194c25e85750b16 0x213434386750d6a)) (q (w 0x11dc3c487910992 0x1e3c01f846d08f6 0x25fa103c7950f36 0x1a1c3298575084a) (w 0x1e243c882070992 0xfc236847b08ee 0x81e3ca879b0f1e 0x81a1f1c3e308c1)))) (q (q (q (w 0x1e6c3cc806b0a76 0x81e13c898e80d7 0x80229dc585080d 0x1a0e288851306ea) (w 0xbf629882fd0d72 0x1a741ed80270b7d 0x25040f584e509c6 0x8343c284eb0a5e)) (q (w 0x141c28686b90aba 0xe7c02d83610a7a 0x11ac2c987570f12 0x1e5426485490f1a) (w 0x105408f80c08d3b 0x32c2b9826d0122 0x15ac2b8800b07c2 0x110c04983a3086a))) (q (q (w 0xccc1dc8361088a 0x146429e865b0a0e 0x13ac1a3855d0bf6 0xcd419c833d09c6) (w 0x1aec25e83a90d3a 0x17c433683250ca6 0x1b6c34386d70cea 0xbf43ca84c9109a)) (q (w 0x1e2c46b89ed0a92 0x11ac3c487910f26 0x11bc391879908d2 0x119c035878f0f1a) (w 0x10942964091807e 0x1e5c42686a1096e 0x1e4427f88d705fa 0x1e3423485930f12))))) (q (q (q (q (w 0x1a22049c03f0f1e 0x13b427240cb8992 0x24343208337004e 0x1e443cb80cb0682) (w 0xfc234846b0f12 0x1b5c35d84c90f1e 0x58403689cc8197 0x39446f873d088a)) (q (w 0x171c49d42fd81a2 0xbf420d83d507f6 0xccc21284270e0e 0xf2c1de83c30dd2) (w 0x1e343c9878b0d3a 0xbf63ca84c9083a 0x16242b584431251 0x138c1a5864b0d36))) (q (q (w 0x32c2a482fd066a 0x19b419286530d76 0x1b6c34386d70be2 0x24404987950992) (w 0x1ac2c987890f22 0x1e343cc846908d6 0x2692048c78f007e 0x4cc39e4093865a)) (q (w 0x19c07e843502be 0x152c2ae87968197 0x146419a84e309d6 0x32c28383a9074a) (w 0x17c419286bb097a 0x1b6c34386d70cea 0xd843ca84c9109a 0x1e3c22e846110d2)))) (q (q (q (w 0x1e64048803f08ce 0xe6c1d4865c85fb 0x19d41928653097a 0x1e54264884d0d0e) (w 0xe9c43b83828697 0x258c209867f0402 0xea42318517097a 0x1e3c4f4837112aa)) (q (w 0x1ac048803f08ce 0xbf41a582fd11ae 0x1ac01f84670f1e 0x278a17ec7990122) (w 0xcfc475891511f6 0x16a41b48333078a 0x2f429882010586 0x118c28b851112c6))) (q (q (w 0x21a41b8836f12aa 0x164c23387930f16 0x12dc46b806b0122 0xfc17e83ef0f1e) (w 0x162429184e280d7 0x243432081850162 0x25f43c48791084a 0x1b5c19286530d76)) (q (w 0x1ac3ca84c90d0e 0x1e64048843d0f1e 0xfe01f82fd07de 0xc2a035c32d0a85) (w 0x18d425e85910a9e 0x1b5c42688af1076 0x197422e40918db6 0x155a0c2c36b11a2))))))) (q (q (q (q (q (q (w 0x5f401f42fd89da 0xdbe2ba861e8697 0x71c26389a30f31 0x1e2c3c9803f138e) (w 0x71c49343838f36 0x21443c58793138e 0xf9c20d439b807e 0xee64958005005e)) (q (w 0xfc4e381c70672 0x5c41cd878b0f26 0x126c24488510982 0xd2e1a5803f0706) (w 0x271c0e3804510a5 0x10743c58793007e 0xfc218857510fe 0x1c8c3cd878d08ea))) (q (q (w 0x25143ca43838696 0x1e5c34389090a22 0x1c8c3cd878d08ea 0x12941c688d710be) (w 0x71c1c184c70696 0xfc3c58793138e 0x129442f8327008a 0x71c1c184c70696)) (q (w 0xfc3c58793138e 0xe0e45e82bc8697 0x102422f85f30195 0x12141b5839f0746) (w 0xfc4e381c703a2 0x32e1a5878b0f26 0x3440b4894d0e79 0xe941cf824900ce)))) (q (q (q (w 0x1e4c4e381c70672 0xfc24288510f16 0x71c1a580cb098e 0x1e2c3c9803f138e) (w 0xd2e21884c68197 0x2792065c0cb0f31 0xef6218839b919e 0x32c3c58793138e)) (q (w 0xdec4ca43c5807e 0xdee3cb803f10a2 0xdec193835100b5 0xfc4e381c7078a) (w 0xdee3cc878b0f26 0x1e4c42888cf0125 0xf1601f80cb0f16 0xc9c1a8835700b5))) (q (q (w 0x271c0e3837b078a 0x32c3c58793007e 0x4140bb873c86af 0x19b4185844f103a) (w 0x17f436d87870c7e 0x1e3419c839f06c2 0x127439188cf08ce 0x271c0e38357098e)) (q (w 0x32c01f878b0f26 0x2844e1437b8f2e 0x158446b83a50a26 0x272429884f906a6) (w 0x71c1ab84c7119e 0x1e2c3c980cb138e 0x12642f6837b007e 0x71c1ab84c7119e))))) (q (q (q (q (w 0x32c3c58793138e 0x6140e84357807e 0x32c1ab8487098e 0x1e2c3c989c7038e) (w 0x36430c403f807e 0x6162e582bc8197 0x10821abc623054d 0x15f4292437b890e)) (q (w 0x7f428a43c58afe 0x10d60fd82d0882b 0x110e19e845b074d 0x117e27a84f70a49) (w 0xc1a234c1ff05a1 0x92c2dc44b785d2 0x4542de44f5848e 0x125c19944f78222))) (q (q (w 0x126e26384978936 0xc1a291c3870a5d 0x92c0ce452585aa 0x4e4232454b848e) (w 0x15fe14982d08afb 0x156c1d245c7859a 0x186641c86ce8be7 0x16aa32dc12f0599)) (q (w 0x7ec166465d85f2 0x1a7646b85168d13 0x1ace2ee81c50485 0x227a35cc2930b51) (w 0x2f422e475787fa 0x14cc0e8477188c6 0x1e1e04783a48f0b 0xe9c3c5c38b06f1)))) (q (q (q (w 0xe340eb478f8f0e 0x9020ebc3a3074a 0x13b43e947918102 0x7123e9c2510f2b) (w 0x2ec164483783aa 0x12b40af4853859a 0x6cc121487f820a 0xcf403e83a4913f)) (q (w 0x23364838460917b 0x154246fc2790ad9 0x146428448eb933a 0x17de2fb865891f7) (w 0x1966286886f0aad 0x24560d282611295 0x22661cf85d51131 0xc120e9c0e903a5))) (q (q (w 0xb644c749278526 0x24ae47a830a9253 0x277249bc0b70331 0x24ee232846307f2) (w 0x1acc0e281a50409 0x2506359805d12ee 0xc1a3c5c78b0749 0x20ec2c648f591ea)) (q (w 0x263e0fc899092ff 0x6560cb81950485 0x265618b8319082d 0x26761d180610d65) (w 0x14424d0c1bd0461 0x13a23b1c5170ec6 0xd3c49d49a3866a 0x15aa1a7c3a70746)))))) (q (q (q (q (q (w 0x18042dc456b8992 0xc3c4f783368c03 0xce41c883d29277 0x8b21e9c3a70746) (w 0x9e415149a5920a 0xc5426889c49393 0xb4416d88c8939b 0x277649b81971186)) (q (w 0x15c24f1c9b30b19 0xc94329850d12ca 0x182626486850c12 0x151a4b2c3070075) (w 0x79c30449e58446 0x2e40b5460984f2 0xcec0c140b98266 0xcee1a983a48307))) (q (q (w 0x23324f4c3c30eca 0x12fc194848b11b2 0x9bc16f82b88917 0x24a613c892891b3) (w 0x18e03180651389 0x145a032c4c90ad9 0x1cb24f5c513071e 0x27be3fd89ed85de)) (q (w 0x1eb43a881030e65 0x27d623f84b893e3 0x12924fbc5350a25 0xb324fcc4c7029e) (w 0x27964f5851313ca 0xb6c30dc61b0bf9 0x7b42de860293f7 0x34003866083db)))) (q (q (q (w 0x1c46449fd900e 0x7124ffc7a9001a 0x280611f823d0062 0x15c4784a0383e6) (w 0x27fa478c23f047a 0x214c47849ff8022 0xfe41f34a05859a 0x34327445788ae)) (q (w 0x1d34008874d000e 0x11d445a8690940f 0x10042c348b585de 0x3400888c49413) (w 0x26c2505c7bd000e 0x28362af85630726 0x2312423c8470b1d 0x1192507c131026a))) (q (q (w 0xa641644a11817e 0x285617b89ba9427 0x24521b1c3630b0d 0x220c1664a178a7e) (w 0xa44509488383e6 0xd8e1b185848523 0x284e236846f0e6d 0x1c9250cc3b70c85)) (q (w 0x157a50dc7a508de 0x2240b54a1d8a62 0x11fc3f74a1f81d6 0x1bf2509ca130e56) (w 0x1fb2510c6ff0aea 0xe542a14a238aea 0x289e0fd8516944b 0x28a619383290949))))) (q (q (q (q (w 0x1d3a4a9ca1312a5 0x28942d44a138a36 0xd41204a258b4e 0x9845034a2b805e) (w 0x241c2514a0784ca 0x100424f8391119e 0x27de0fa89f68947 0x1f603c807d0c9d)) (q (w 0x28b612080590409 0x196a517c25113a5 0x19042dc465b85f2 0x14c448b89d48c83) (w 0x169c25185aa922f 0x28c61e684c68947 0x1182519c3250a11 0x146c4324a35825e))) (q (q (w 0x28de0f3850890cb 0x16aa51cc46d0e8d 0xdc41d14a3b88ce 0xc040d58302947b) (w 0x132443185ac8603 0x218e043899c8607 0x90244dc1fd1135 0x27a24cec1d903aa)) (q (w 0xde441249e9864e 0x7e449b4a3f864e 0x254a520c2cb059a 0x16fa521c46708c2) (w 0xcca522c64d00e2 0x2f422b4a478b06 0x1046208802888af 0xd72308c0810c21)))) (q (q (q (w 0xc6c2d7435d8632 0x1f603f807c8b5f 0x1b2a448c4ad1121 0x6b450b46cb8022) (w 0x223e256888e942f 0xaa4e6c1931399 0xc431402b8622 0x75e1fe81d690c7)) (q (w 0x122a0f6c18f03d9 0x134c22f448b8662 0xf1626a83c488bf 0x1b2a373c4d30dcd) (w 0x208c0eb46cb8362 0x24560d6891483af 0x1e3a4c7c00b131d 0x97445a478f811e))) (q (q (w 0x292610e8542916b 0x1de2db85d300ed 0x174e02f845906f1 0x1ec24ffc7a913fd) (w 0x19c4c94a4b930e 0x293626484e49327 0x26c2527c371069d 0x13742af4a51864e)) (q (w 0x294427e4a5389b6 0x2956045818294a3 0x295e04680870c9d 0x151e28989eb0a8d) (w 0xe7a52cc0110329 0x294c4a54a5b881a 0x297605a81409297 0x297e120867d0749)))))))) (q (q (q (q (q (q (q (w 0x277a530c0b50595 0x24ea4efc53f06c6 0x15d44054a638846 0x15d44fe4a65900e) (w 0x1c00680111186 0x440cd4a6794ca 0x29a626c8007001a 0x29ae40a85751025)) (q (w 0x18c2536c20b1379 0xdac0e845f98bf2 0x29be05f82ca8c63 0x214c166805f0281) (w 0x29ce276858c94e3 0x284609d8a110595 0x265a53ac1fb1409 0x29de18e83190646))) (q (q (w 0x52406180c500c5 0x3fc2df40c38296 0x254443640c58202 0x5264f9864c81ff) (w 0x16a20a5c3630b4d 0x161a1b1c69f08ae 0x1ae512814b00d6 0x144a0a5c5190aa5)) (q (w 0x1b8a2c3c5470442 0x2944506469f84a6 0x29e61b0846494a3 0x23c2364c6c90f05) (w 0x9e41524a7b8276 0x29fe17a82ca94fb 0xb4c0f0843f0f05 0x22b438482cb05a2)))) (q (q (q (w 0xdcc01789370aea 0xe941b0824908b2 0x12243808467073e 0x1c6c26484870e3a) (w 0xccc19c85c30e2e 0x121438687150906 0x261c38042498052 0x1c6c38581710aea)) (q (w 0x12b438184670052 0x1c1a21fc2490e1e 0xe943c380671316 0xce40bb86df0e16) (w 0x1c0c21f871d119e 0x1c54124870f095a 0xa426180290e1a 0x10fe26180288493))) (q (q (w 0x65a456c1f310a5 0x1caa540c011000e 0x2302541c1170206 0x2a1633888c708de) (w 0x340088007118d 0xc4102823e918f 0x45c38f4a878006 0x4143924a89821a)) (q (w 0x231e3f988c69517 0x17f24fec01113f9 0x40c4ec49a5934a 0x52e122814a951b) (w 0x7ba547c2510611 0x7be15c82bb009e 0x2a4607180e7032d 0x2076347881d0f81))))) (q (q (q (q (w 0x9021c1c383089d 0x11dc3254a938382 0x1dee174877a952b 0x7c2358c9f30d61) (w 0x11dc3264a978096 0xddc28b4a9988f6 0x8b454b823086ef 0x2a5623d8a94952f)) (q (w 0x26254dc0811479 0x11b425d409980ce 0x2a7e1b88770953b 0x2a8620f84251275) (w 0xe8a019c3710065 0x219a551c07906e6 0x143c1d141138226 0x6160c285fc954b))) (q (q (w 0x25e2255c4ab1129 0xdb428a497989d6 0x15c2299c533154f 0x6cc11d4aa987ba) (w 0x2a761db8a9c9557 0x522556c0df10cd 0xd6448341498756 0x2ac60188836955f)) (q (w 0x2752559c1c7098d 0x86c17f4ab58ae6 0x2ae617085b8956f 0x15844a783950665) (w 0x8cc0ac82a89577 0x43e0878112957b 0x6ec0da81138b72 0xae446c8abd05c6)))) (q (q (q (w 0x172c31189051066 0x37455648d98bfa 0x186e0f3861a955b 0x2af603980710b79) (w 0x2aea55fc5310ac1 0x107426343fd87fa 0x2b061e385629577 0x145c04a805d069d)) (q (w 0xa6c14c85a6812b 0x16441f885808533 0x1284297429b8b1a 0x26604c850a87e3) (w 0x18ea0efc49d03bd 0x15d439b40ff81fe 0x1d643db44a18e6a 0x1c8413f45818f8a))) (q (q (w 0xb4410d83048e43 0x179408e4ac38596 0x234120411d8b6e 0x8ac120803e8b6f) (w 0x179612280670366 0x2be0c880af0e41 0xbc2390c2590615 0x6cc43c42f18bf2)) (q (w 0x2b1604682428bf3 0x2a02563c2510da1 0x2a9a540c1b1001a 0xbd446345378a6e) (w 0x6f448148c785ee 0xdf40398a449207 0x113c43f83db07d6 0x248c1a28877089a)))))) (q (q (q (q (q (w 0x1a1c2e485fd0c16 0x27f21f5c10508de 0x13ac4eb444d900e 0x1bfc23686f093af) (w 0x28e651c875493fb 0x291639982ef1029 0x2a9e39981050fd5 0x1932564c8670d2d)) (q (w 0x3ea23cc47d08f2 0x45c3eb447d9522 0x2b360ec82689597 0x23fa567c5f110fd) (w 0x23fe2cd859f070e 0x1724491837d089d 0x502568c46b0d0e 0x2a620a0c003000a))) (q (q (w 0x2b342ae4ad38ef6 0xb643704acd8ac2 0x2b5e12887d095ab 0x20c256cc5750ff5) (w 0x443374adb84f2 0x217256ec00d000e 0x2b7e3bc88010fb2 0xe82570c8ab0e4d)) (q (w 0xaa2571c3a900ce 0x79c4454ae584da 0x2b9e23787269117 0x2a02574c12b1189) (w 0x6f452642198432 0x2bb653987ac95d7 0x203234fc69f0ea1 0x1d52577c7ad03ce)))) (q (q (q (w 0x282a578c7b1111e 0x200c56e42fb85f6 0x2bce213870895bb 0x1fba57ac5310d05) (w 0x45c3f74af195e2 0x181c4094af78f62 0x21344d54af9902a 0x1e8a57dc4ed1357)) (q (w 0x13b425a4a1b9436 0x20345358064896b 0x65c28b4afd9026 0x17be2f7822e95ff) (w 0x2c0637083b70e65 0x295a2e9c38d0ba5 0x89440e4a57811e 0x26be19789ae903b))) (q (q (w 0x2a72530c0b714c1 0x6ac4ef4a9d8952 0x26f60c789bc93bf 0xfc2536c18f14d9) (w 0x64413b43f189aa 0xfae25483ea84ef 0xff2191c323135d 0x87454043fd94a6)) (q (w 0x16a40498a468953 0x1fd24d7c1af120e 0x194c2804a478a36 0x121c26345019246) (w 0x1fec4a986c89607 0x88c2a34b058ff2 0x7ec53b8a04960f 0x2946528894a9613))))) (q (q (q (q (w 0x16842ce84750941 0x1982511c59d1446 0x2bec57c4b0b8ee2 0x2c3e1da864a961b) (w 0x24ea588c2890dcd 0x29ca589c4e5004e 0x24ea58acadd14ce 0x195419b4b178aee)) (q (w 0x2c3e1d78b0e9633 0x2c6e17281030575 0x25da516ca2d0479 0xcd44384b1d8366) (w 0x2c860cb8546963f 0x14541d1822112ad 0x7f41ba8087047e 0xdc424887708443))) (q (q (w 0x2c964ca81949647 0x2ba6393812715d1 0x2c9e19c88d10665 0xb2c0f082d3109d) (w 0x48c338484f85a2 0x1e42664b298262 0x2cb61b887629657 0xdda14dc6b10535)) (q (w 0x2b9c3db437783fa 0x2b9e24984608d63 0x23ea377c6ef0559 0x1844f348fb83c2) (w 0x1f0c18187be93cf 0x1cee39d8332965f 0x2bd4334821b13bd 0xcbc1c780448437)))) (q (q (q (w 0x2bd602d839f064e 0x26b248ac5351229 0x2aba4d6c84d0c6a 0xa5c35c4aaf8b46) (w 0xd441aa80fa8d73 0xd564738afe86a3 0x268a42dc85b0579 0xf2c59549a39052)) (q (w 0x2a8e1e58aa295ff 0xc1b888d70ec5 0x1e6c499836e8ec7 0x298c2c8436f8f32) (w 0x18e4414883b09c6 0x21041d783b50c6a 0xed6276825d0d4a 0x24ce3f784ad0ea9))) (q (q (w 0x1d363a684ad0fcd 0x2c92525ca4b0e49 0x24bc4c24a63811e 0x12b44604a4b9496) (w 0x12b43a84b258c9e 0x12b439e4b2b8fd6 0x13b4352473d8f1a 0xa446784c68f1b)) (q (w 0x210456a86ea9663 0x212c3a84ad5860e 0x12b43f64b338ea6 0x2cce595884b1666) (w 0x2cd63f484ad0e9d 0xd7a59bc4ad0de1 0x1d4a020c4fb0082 0x215a59cc7ed095a))))))) (q (q (q (q (q (q (w 0x1324425885793c2 0x278640387ff14ca 0x2cee18b8319073d 0x202c532851b107d) (w 0x2c9241fc4ed0ffe 0x1542592c00f0026 0x15aa437c50710de 0x1a7a475c51b11d6)) (q (w 0x1a7e5958253166e 0x17fa1f1c13307c5 0x10c439d4b37826e 0x14a4220473b885a) (w 0x136c2e745298052 0x136c36145f58bea 0xf1c39d46c38eca 0x1141ca86c2967b))) (q (q (w 0x292a1cacaf50672 0x13742ae4b3f8aea 0x2cf45984b4189b6 0x2d0e01483c71682) (w 0x13325a2c2ef0c3d 0xf943e544cd810a 0x7441c9893e968f 0x260e4c1859c8727)) (q (w 0x74449f840b13b5 0x160c55b440b8052 0x16a41698964956f 0x18fc41d858d0ae6) (w 0x16aa4b2c6a90d46 0x2d2e2898b498586 0x18c25a6c8410075 0x20fc40146318632)))) (q (q (q (w 0x2d3e0de892a907f 0xa42948b410c61 0x200c4f0880a8a53 0x2786014841d0c62) (w 0x2d4622e8409073d 0x2d42294c52913c2 0xa429488f90c62 0x170c20488688a53)) (q (w 0x14a601484c70a52 0x74426c88e9107d 0x2d3a4f0c029083a 0xd44bb88510d1a) (w 0x4fc0bd803b01da 0x4fe05a80d10052 0x23de0de806f11ed 0x21dc000806902b5))) (q (q (w 0x14341ee86950cbe 0x1e5c12181e10bce 0x1324253827b11ee 0x1d443bc87d90df6) (w 0x13244374001901a 0x254443e415b8a36 0x163442886bd0482 0x56c3a786f911ee)) (q (w 0x56e2ba802909da 0x200c00083e9038d 0xf1c1d4857502b6 0xa41dd83c10792) (w 0x78412286588003 0x10ec42882430482 0x205437f84c909da 0xf1c1d480011022))))) (q (q (q (q (w 0xa41dd83c10792 0x1a840f0896e8003 0x146c42885510486 0x13b440788170876) (w 0xd400088130dfa 0xf1c1d480ed002e 0xa41dd83c10792 0x14ec472400181a2)) (q (w 0x407380f70346 0xe641cb841b016a 0x118422e80fd06c2 0x27841e0843d125a) (w 0xf1c47383a90776 0x23aa000c0290a52 0x201c53287ff09da 0xf7c0e388031016))) (q (q (w 0xea4473800107aa 0x60148529078e 0x23a41ef84d9038d 0x41dd83c710d2) (w 0x601488e70a52 0x1acc276868d0d49 0x39c548803b0cde 0xea409f8a350302)) (q (w 0xf0445d892d0792 0x2d41cc83bb078e 0xe4c22e83970836 0x23e40e383df08c2) (w 0x239c01485290002 0x134c0de8a6c8003 0x13a42ce850700a6 0x142413c827109c6)))) (q (q (q (w 0x19419a85190a56 0x242457a80450992 0x1adc414895d0da6 0x1074218858f0d6a) (w 0x15d43a680290842 0xd60008b351672 0x2cac2ba88571665 0xd455d8b390992)) (q (w 0xd60008b350052 0x13b42a8897f0d45 0xea41e38b2b0a36 0x15d40148b35006a) (w 0x74201ac0011672 0x1e12076c31906da 0x3b42208045062e 0x296a07bc4210862))) (q (q (w 0x1d3409fc02901da 0x1e8c256873e82b7 0xa40ad84c686db 0x56e0008933006a) (w 0x9040d989c906d9 0x14441cc851303f6 0x1464122869f0e7a 0x188c4a885510aae)) (q (w 0x235c2c686c10d7a 0xd41d483c909da 0x2cac59c89330aea 0x4014815b078e) (w 0x2cf418b8af4806b 0xc2c01d415b8052 0x14340f0823d048a 0xcd439e839f06c2)))))) (q (q (q (q (q (w 0x139443881b3037a 0x1ad431f882912ba 0x2cac31784ed0d82 0x131c20e84c902b6) (w 0xa401a8b390e9a 0x2c920adc001166a 0x2a440c0443b8012 0xdb44a4865d047a)) (q (w 0x1464122873d0836 0x6cc0de833504f2 0x21c403285510aae 0x20a4369895109ca) (w 0xfec2c686b50d7a 0xf241d487770ae6 0xd41dd81d1038e 0x2cd4264874d0876))) (q (q (w 0xf1c59584ed1672 0x56e000802902b6 0xa4263842d0779 0x14644b28550877b) (w 0x235c1d48511094f 0xef41e38b2b09da 0x1d3401a843b02b6 0x1692256c0010052)) (q (w 0xf1c59584ed094e 0x10ec1de83a90052 0x401a815b0e9a 0x9144e7873c894f) (w 0xa9c2ab836d037a 0x344311895114fa 0x163420d86c10d7a 0xe5c253857307f6)))) (q (q (q (w 0x2ce427684ad0732 0xf1c59581c70752 0xd40ad83bd0726 0x4014874d0876) (w 0x166c30c803a8003 0x158c2ae82450a32 0x1b3441d858d09d6 0x130401440358b36)) (q (w 0x23d21dec00102b7 0x15d42da8799037a 0x129e01d8a4b0942 0x205c39b89290f61) (w 0x88c10e82cd094e 0x204050856114a2 0x121c233803b0302 0x88e01480010912))) (q (q (w 0xb444ee820713fd 0xec0d186610342 0x116411189bf1522 0x121c2e185cf09f2) (w 0xe94017893701a2 0xef419c84550836 0x2d0419985d506e6 0xa40008483090a)) (q (w 0x26cc4a242239676 0x202c40387ff162a 0x6bc0d481ad1006 0x2044304879a895b) (w 0xb3425387b1102e 0x69c0d283050406 0x20404f835f09f6 0x12b419984890302))))) (q (q (q (q (w 0x120c2428467090e 0x19c00084590052 0xe94017893701a2 0x27e1cf83731676) (w 0x3e40cf84fb06bd 0xbc04f841b137e 0x11541b983a50836 0x120c1998339073e)) (q (w 0x121c46b88e9095a 0xef459d822308ce 0x130c0008029090a 0xe52017c0010052) (w 0x1d340008029078e 0xce4467409f805e 0xa41e3809f15ea 0xbc21d874d0002))) (q (q (w 0x15d44f18944813f 0x3e6276800108ce 0x24cc46784990bd9 0x1d34000802901f2) (w 0x130c0178b350876 0x4014809f1656 0x145a04fc02f1672 0x15d401a40f994e2)) (q (w 0x233c02289330a32 0x1d341e3800108ce 0xd601780290876 0x143c0fb81fb1599) (w 0x261416d836d059a 0x15d40a9817d0076 0x119c49989f91452 0x1d340e883c70002)))) (q (q (q (w 0x175419480290876 0x2841dc419f805e 0x67c55f8669046a 0xd41948339074a) (w 0xa41e388e103a2 0x235c59c843b0e9a 0x2a243954035805e 0x67e13c82bf05ca)) (q (w 0x6f434288891269 0x67c1b681fb0e7a 0x166c28c851303c2 0x172c41489090f06) (w 0x1b0435a86b7120a 0x15d41ae849b0b1a 0xa446789330922 0x10ec3a6800108ce))) (q (q (w 0x67e0178b2b09da 0xc2c4f281fb0d19 0x261416d863f06da 0x5f42c6803b0d82) (w 0x24cc51489f90aea 0xca4193800108ce 0x7de01780290862 0x18fc111c8810075)) (q (w 0x15bc068896686bb 0x29c21afc27914fa 0xee60fd85130b46 0xd7439e835f06da) (w 0x1b0435a86230da6 0x13b40178b390b1a 0xd7e0008029093a 0x88e47686350445))))))))) (q (q (q (q (q (q (q (q (w 0xbc59581bd1392 0x154c1c38556877b 0x1994333832113e6 0xec0c080ef0856) (w 0x1b04410881f0c5e 0xcfc258868b0d52 0x15dc26b8001093a 0x13b40fb835f0af2)) (q (w 0x1cf40408b2b073e 0xe940148431077a 0x27c01a819f0672 0x3be0178b3911ae) (w 0x3bc31f8ad50075 0xdb41de873d0102 0x7dc24e8339074a 0xd459584ed033e))) (q (q (w 0xbc59c88d7013e 0xa8a077c0010052 0x1a2c27285650446 0xbc59581bd06ba) (w 0x6041dc873c8303 0x7dc24e835f01de 0x67c2188339073e 0x235c59c80010052)) (q (w 0x27c01a8b2b09da 0x401484c3005e 0x29ac522861e8003 0xa4000803b02e2) (w 0x18bc41e8ad4805f 0xec0bb8171005e 0x1eb201ac0290002 0x5c440987331372)))) (q (q (q (w 0x27e01480010076 0x3be21688f90735 0x202c5328b450e5d 0x67e13882a28303) (w 0x202c3978a65130d 0x88e581802883ef 0x200a1aec4110001 0x1cbc37b88b51682)) (q (w 0xd7e3f387ff1016 0x29ac40788b50fd9 0xdb625085751442 0xe6e28d84ed1369) (w 0x26141778a450e62 0x6fc272436d86da 0x132431a83b51052 0x1bfc40a884109da))) (q (q (w 0xdb440b88091022 0x5c423383950492 0x40ba803b02ee 0x103457a43958052) (w 0x1bfc42586fc8773 0x234c42083610df2 0x1f4c360836f0c7e 0x10741dc802f0c5e)) (q (w 0x5dc01d8395098e 0xbe000802902e2 0x5c40bb835f0075 0xbe01780010052) (w 0x19c31a89a30741 0x1e5c0de898b055a 0x24fa1afc00111a6 0x1bec264835f071e))))) (q (q (q (q (w 0xec0bb8813101a 0x1e521afc0290002 0x4c44a0436f8d1a 0xcf42078195123e) (w 0x4047878710c6 0xd7c1b7838f86ba 0x7440bb803b1686 0xa44678b31083a)) (q (w 0xd7e017835d0002 0xed40df80db1255 0x1c5437b803b04ba 0x4014817502ee) (w 0xe56264836f899e 0x1ffc4038b431006 0xbe1ae802f06be 0x20543f5847506d9))) (q (q (w 0x143c359435f8e66 0x23c3c388d3067a 0xbbc511436d8002 0x5ac09887b0876b) (w 0x262c07489c900ce 0x440b88c3037a 0x166c1da84a0877b 0x18dc4768909077a)) (q (w 0x1b821dac2ad0c6a 0xef651086ff130e 0x419e80eb0835 0xdb442883b5081f) (w 0x114199851907f2 0x2cc41de84cd1236 0x40b8817706ba 0xec01484c708ce)))) (q (q (q (w 0x24bc3d8436d805e 0x6fc25083c50186 0x207c2c689d309a2 0x254443889351042) (w 0x18ec41485e91076 0x10a431a86370c72 0xd456a84ed04ba 0x5c40bb83bd013e)) (q (w 0x2a040e480290002 0xc0407e80bb0542 0x10640fa81fb02d6 0x1e1c3598195066a) (w 0x5c4266835d011e 0xa400081750556 0x78443d40358076 0x235c1da85190a26))) (q (q (w 0x21441858635108a 0x100c20080350d1a 0x16bc1c6840f0666 0x13341de836d0922) (w 0xec0bb817108ce 0x131c00081750492 0x2cc401788d70052 0x21ec3c9403586ba)) (q (w 0xbfc42281e103f6 0x9742d386350a26 0x1bdc56e84a51082 0xcbc19884dd1682) (w 0x6bc0d484df035a 0x5c40bb88d7006a 0x401484c70076 0x5dc0004035805e)))))) (q (q (q (q (q (w 0x2d3437b40bb8052 0x18bc360863f0176 0x6a40d68b4115ba 0xd420e813f035e) (w 0x684590402f805e 0x12240fb85b0806b 0x88c263803b08ce 0x2ee017835d0052)) (q (w 0x118c20481670741 0x18c43ab800108ba 0x2ec017835d0052 0x9a42b18802805f) (w 0x1ffc1c784c906de 0x5dc26d81ad0352 0x60407780290002 0x56c40381710076))) (q (q (w 0xa405d841d005e 0x672017c35d0002 0xbdc54040bb8a56 0x19a427c82cb14fe) (w 0x30e19588a50436 0x219a077c98b0f2d 0x8540858097007a 0x213c40d84510e46)) (q (w 0x2434341869b095e 0x146426a8b0f0bf6 0x208440f83af0846 0x13b43c6862f13a6) (w 0x55c01484b101de 0x20a445c84ff0002 0x254431c883b0c6a 0xf6185863b0bae)))) (q (q (q (w 0x211401e89a10dd1 0x10418581a50c6a 0x2fc05280c30d1a 0x164c46b83d507ce) (w 0x5a40b38a290836 0x5dc1b080670116 0xec233824902e2 0x1e1c02d839f074a)) (q (w 0xc9c2188339098e 0x40ba833f0652 0x261201ec02f0052 0x1e32020c2ef0aea) (w 0x66c01a409784ba 0x106c22a84c6806b 0x41cf83a502d2 0xce40148431007a))) (q (q (w 0xbbc348402f805e 0x30e3578796807b 0x3be01783a9012d 0x2102085c43f005d) (w 0xbc1d4825d01fe 0x40ba802881ff 0x198c3698aa8827f 0x1f1c3b385bf0c6a)) (q (w 0x36c0868109060e 0x24a44dc82d901aa 0xf8420d415b84f2 0xf241e3835e8303) (w 0xef20fac02f0052 0xf241d481f5012e 0x1b820fbc02f0052 0x3bc37886ff08ea))))) (q (q (q (q (w 0x40b881f503ee 0x7d601780290792 0xea420e883f03a1 0xbc01483c70776) (w 0x56e264815a83ef 0x204c40687330f5a 0x40b8802f078e 0x88e27682158052)) (q (w 0x1bf4370815b0dd5 0x88c352825d0df2 0x5c401783c90752 0x56e10a80290002) (w 0x19ba10ac10d1371 0x1432111c131026a 0x194223826d0d26 0x13244ae86d30ad6))) (q (q (w 0xb4c520891e8493 0x18d41568307138e 0x56c20782230492 0x13140e383e907f6) (w 0x7d43bb857311f2 0x203440983bb0986 0x1c643f583c90df6 0xa41e3800102ea)) (q (w 0x2d2412442a1805e 0x1ad428c808f047e 0x16342a882450d1a 0x1bc4276878d12ca) (w 0x407786f90dfa 0x1ddc2b983c90752 0xa401783bb078e 0x71c1f482a102b6)))) (q (q (q (w 0x130c0fa88f906ba 0x1b7a077c029005e 0xd7415080ef012e 0xf241d4800102ea) (w 0x25e01d802f0052 0x16c2077c1f90d65 0xbc01483c106ba 0x2cdc1f1866e82b7)) (q (w 0xccc0e883df081e 0xf1c1dd80010fb6 0x56c01780290782 0x19cc07f801483eb) (w 0x7dc01d840f1186 0xf7c59b81f50792 0xeec473833307c6 0x56c01780290782))) (q (q (w 0x106a07fc001012e 0xe5c07f840b02ca 0xccc1ef845d08c2 0x25c000815b11ce) (w 0xbc01483c10776 0x200c1ca844c812f 0x6bc0d481ad0ffe 0xbc01483c7012e)) (q (w 0x193408485be812f 0xe2406a80db1352 0x81c39784230852 0x5c448089851306) (w 0x1dbc26780010052 0x201c13c82db0f9e 0xb440ff819681ab 0x27a07fc0971312))))))) (q (q (q (q (q (q (w 0xc2c31d89510aaa 0x1acc28a868d0a32 0x50c0b3805d06ea 0xf1c04b83a901fa) (w 0xec0b8802f0792 0x2cfa0adc0290002 0x1984461867108ea 0x3445a741f59182)) (q (w 0x8840b588510d1a 0xf1c1dd8097010a 0xec01783c10792 0x56c0fa80290002) (w 0xa4000803b02e2 0x1ea406a871482b7 0x255a06ac80b14ca 0xe5c2c285110356))) (q (q (w 0x2cc05e841b080e 0xf1c04b814302ca 0x131400081710986 0x5aa059c029005e) (w 0x106a05ec0eb0116 0x56c07483e10136 0xbc2628001017a 0x258c059415b8052)) (q (w 0xcca059c09702b6 0xd7446b80b301aa 0xa41e083bb0076 0x85433840b3805e) (w 0x35646088c90cc2 0x25c05988d711d1 0xbc01483c70776 0x407481808167)))) (q (q (q (w 0x7ec2c389ce82b7 0xf040de88508303 0xeec4cb83990302 0xf1c04b80b311ae) (w 0x6820fac029005e 0x4c40b281a506b6 0x8b40f089e50a8e 0xc2c31a884503ea)) (q (w 0xdd40c088510d1a 0xeec46b89970732 0xf1c53b83c10792 0x25c01780290076) (w 0x2ce09f80010166 0x2b5431d895112b5 0x5c4000409f813e 0xea404f41818052))) (q (q (w 0x5c401783c9078e 0x144428c80290002 0x258c0a1815b072e 0x5c40e388d701fa) (w 0xbc1c9803b0002 0x2cc085809711f2 0x2adc289409f8052 0x25c05985a50b56)) (q (w 0xdd40ad80d48287 0x40b881c7072e 0x25c47c83930076 0x42c01480b3005e) (w 0x40b488dc81ab 0x247c042820082d3 0x35428b816902d6 0x27c05e81430a72))))) (q (q (q (q (w 0xbc0b881c711ae 0x2cc04b810b11f2 0x2ca04fc0290002 0x209a06ac0971696) (w 0xf1c1d48223032a 0x4c401780290792 0x3c438c41438002 0x9c4031809d028e)) (q (w 0x204c0618b4f04f6 0x1f6440086fb0e66 0x214434685550ef2 0x5c00381c90bba) (w 0x17a44a885d70286 0x18d431b863b11da 0x16a416982f5060e 0x145c1cb841b07f6))) (q (q (w 0xf041e483c70752 0xe4c01d8171038e 0x258c07e8679027e 0xbc1dd816502ce) (w 0x35428c800111f2 0x25c01480b311ae 0x143c4cd81968077 0x59c09880d50076)) (q (w 0x25c46b800112c6 0x3fc1cb815a8077 0x235c01782cd0a2e 0x18e00080bd012e) (w 0x65c074809b02b5 0xec05e806303fe 0x41c981c7013e 0x25c08588f9005e)))) (q (q (q (w 0xee1ae80290166 0xe413582410ec5 0xbfc35581a70346 0x71c1b485c502ce) (w 0x239c59b88f90272 0x6043b8846312aa 0xf2401d8371090e 0xbc04b80b3078e)) (q (w 0x2134000c0290002 0xc1c06c882e8053 0x1834119402f8002 0x1b7201dc001037a) (w 0x6e415340638722 0x26e5098750812f 0x212204eca470fed 0x14c41ac409f8002))) (q (q (w 0x35654482ba8167 0x1f02078c0010c15 0x2743fd40ff910e 0x42e0fc8196813b) (w 0xc1c12282d31409 0x4307413f8616 0x14c425180448287 0x19c5554147921e)) (q (w 0xc2c0b082a7048a 0x431f88770c46 0x5a6000884682b7 0x5820aec00102b9) (w 0x425e41618002 0x65600084b88303 0x58a0afc00102bd 0x444641638002)))))) (q (q (q (q (q (w 0x7de000844e83eb 0x12ea100c0010895 0x422942078002 0x886000894c842b) (w 0x190a111c0010c0d 0x430242498002 0xaae00085fc8543 0x1a1a17bc0010dad)) (q (w 0x436d42ff8002 0xd6e00085ac8603 0x1f5a1aec0011065 0x4362435f8002) (w 0xfe000803e86db 0x27ea1b7c00110a9 0x4432438f8002 0xc0e00083028723))) (q (q (w 0x1f421c9c0011431 0x42e443958002 0xebe00089d88743 0x1b221dac0010da9) (w 0x441843bb8002 0xe0e0008382877b 0x186a1e0c0011519 0x436843c58002)) (q (w 0xf8e00088d887c3 0x22521fcc0011349 0x448144038002 0x102600085e4880f) (w 0x612205c00115a1 0x456b41858002 0x32e00080ca881f 0x2b6a208c001158d)))) (q (q (q (w 0x42f744238002 0x10c60008b0c8853 0x2be221dc00115f5 0x4582443f8002) (w 0x112e00089f4888f 0x1402226c0011355 0x4377444f8002 0x114e0008b2e88a3)) (q (w 0x2b2a048c0010121 0x44d644558002 0x117656783008003 0x12fa1c1c10d0705) (w 0x2ac411f447591c6 0x189c545423f847a 0x7ec07c448382ba 0x205c177873481f3))) (q (q (w 0x124612e86fc890b 0x140a250c10302bd 0x5721fac3f5014e 0x29e06980f3014e) (w 0x58c252c8770555 0x11a609a846882c7 0xd72253c1fb0bb9 0x21c0cc44ad83ce)) (q (w 0x1e2c1d344af958a 0x12ee2ba87c48973 0x7e444185dd0019 0x130622b841a897b) (w 0x133607580e91189 0x136e08b810515c1 0x296227dcac90a5d 0x26ea006c00d000e))))) (q (q (q (q (w 0x79427d42918522 0x83415e44fb83d6 0x126404945018426 0x5360a685aa8933) (w 0x5600780130029 0x139a281c06f02bd 0x1b643964515837a 0xba294c7b90f4a)) (q (w 0xbe3dc8711128e 0x14e6298886b0945 0x15b429dc96d05ed 0x15760fd813e8a8f) (w 0xeba2b5c95106b5 0xf2c2b0456f820a 0x16b61b884648b0b 0xd6a2d7c46d0329))) (q (q (w 0xa43b045b590e6 0x2fc14245c98a36 0x175e1db82068b9f 0xa9c14480ab0b99) (w 0x18fc31183070546 0xe54155825b04ae 0x179623781f68b9b 0x169a2b4c5690429)) (q (w 0x3122a2c2f50a8a 0x3160af816101be 0x27122f3c38d073d 0xaf4025801d03ca) (w 0xc042f8835f02be 0x18aa2f4c2ff117e 0x10822f6c6350d6a 0x12940af45ef83a2)))) (q (q (q (w 0x17f623f83a08bf7 0x712302c33d0f1d 0x181e1028977034a 0x1792304c0e9123d) (w 0x14c414f45e5821a 0x83c14689c48c17 0x29c07981cd0032 0x7360b080f50616)) (q (w 0x2472146c5750769 0x4ac33743b58a62 0x734183412b824e 0x14362da850c839b) (w 0x1eb22dac3950e81 0x2632306c7eb022e 0x252a0ffc46903fe 0xd72234c1a50a7e))) (q (q (w 0x944116453f84f2 0x29f447989b6845b 0xaec16a85b88c1f 0x9dc04f8159155a) (w 0xc1a13bc2ab0b96 0xaee0e582a30562 0x12cc483836913a9 0xdc404a43698786)) (q (w 0x6ae0d58a14812b 0x76655f81d91149 0x19a230cc243007d 0x270c55f461b91ae) (w 0xb3230dc61b03b2 0x14e230fc2f90246 0x5aa29ccabf0166 0x208c1fe462b94c2)))))))) (q (q (q (q (q (q (q (w 0x18be13086ca87fb 0x21b22a3c4c90a8d 0x26c2a9463b84a2 0x1eda04dc7510eaa) (w 0x1943f4464389b6 0x28e43a440658fda 0x19764f687b88cb3 0x144a32fc2ef0dc1)) (q (w 0x1324519466583f6 0x20ec17b467985fe 0x1296252888e8d07 0x70a343c55b04d5) (w 0xe2c1d241c3862e 0x2041d2438b874e 0x1a461e38b408d17 0x151e3df85470f85))) (q (q (w 0x24a142c6b90509 0x6ac2a14093891e 0xcf44b9448f9492 0xf7c4664543811a) (w 0xcf420d46938652 0x12a626e84a88d2b 0x260234fc881007d 0xcb419146a385f2)) (q (w 0x1a9609a8b288647 0x1a4a1feca5307f9 0x2d041e743318662 0x1165a08044879f) (w 0x2c9a251c90f0945 0xf1c07b4693862e 0x360d8800c81ef 0x12f20d8c48f0a81)))) (q (q (q (w 0x2c0ff448f826a 0x12f60c784fa83ff 0x13ee1e4807f0745 0x123a04ac00f0129) (w 0x234549448f8106 0x12400f80ae8a83 0x1abe06e827e8d53 0x252a1dfc3bf1179)) (q (w 0x1ae4365421d843a 0x1af620483948d6f 0x29ca362ca730fed 0xe4c37146838d06) (w 0xe4e3a487030ea2 0x1b8a364c8af0601 0x302366c75104ba 0xbbc3d846d181c6))) (q (q (w 0x18ba369c92f0e4a 0x12bc121462f84ca 0x1b56033803a895f 0x12a628884a90a2d) (w 0x25c236bc3c713cd 0x231236dc16b01a2 0x1f1236ec1370266 0x28c2fe8a87124a)) (q (w 0x105c1d284590752 0x25dc39381890072 0x23c09c81250dba 0x131434a46e98f72) (w 0xe41d281650dd2 0x287c09c808f12ee 0x1ee44ba836e898b 0xe941d484c502ea))))) (q (q (q (q (w 0x4e404789770072 0x81a0b2ca1f02ca 0x1ee417281e110b6 0x119c03d87c50486) (w 0x20944b083a90072 0xdc451e86ab10d2 0x23c3de87b502ca 0x1c9c09c879d01fa)) (q (w 0x23120b2ca1f024a 0x596047816503a6 0x23c05c8a1f1189 0x110c0b240b982ca) (w 0x59604786dd026e 0x59405c8373069d 0x2e604787bd0f6a 0xafc16d8279102d))) (q (q (w 0x6f430c4165857a 0x1240e641d38366 0x1c7c16c80d4839b 0xaf636683e081ab) (w 0x1e1c134821f13bd 0x9a61e381d9157e 0x1efa172c0030971 0xbf43e044438616)) (q (w 0x414544872485fb 0x1ed43de88ce898b 0x1cbc39488ce8d2b 0x13143d146dd893a) (w 0x157434f44c59506 0x1a7e386870b0e32 0x1d02374c1e70309 0xc8c0e842bd857a)))) (q (q (q (w 0xc8e58984e283a3 0x7ec18e83190a2d 0x80237bc55d0ddf 0xe1c283472387aa) (w 0x13243d5438786fa 0x1acc01c82e48e57 0x21ea172c08f0486 0x17e43ce472f83ce)) (q (w 0x189c15385f980ce 0xaac43b8623113a 0x472313c70b01b2 0xa9c53e801f0092) (w 0x188c44e815d014e 0x163c36088770bc6 0x22943e285750896 0x1d7c3d981810752))) (q (q (w 0x17e2053c0d9084e 0x188c44e82a714fa 0x184208ec0d910ee 0xdc451e86ed0ee2) (w 0x13ac05387c103ea 0x6542c883a908ce 0x47433f86c10302 0x109c11286270f6e)) (q (w 0xd241fa40a78e16 0xa9c00f8071023b 0x22740ae80f501e6 0xaac43b85e30c46) (w 0x1eec0c08195070a 0x364213875f0f66 0x1c2c053803f0d92 0x38c07388c4814f)))))) (q (q (q (q (q (w 0x7d6264850c81c7 0xec225c91f007d 0xaac31182a28b1f 0x9b448f803f037a) (w 0x19c2c781e105a2 0x180c0f8458f82d6 0x45427b811703e3 0xec20381630412)) (q (w 0x13ac276865682c7 0x17e607b87b889ef 0x18461e483c71039 0x1844313c36f0f71) (w 0xf1c31346118752 0x25441d4861105fa 0x13dc22642fd86b6 0xe940338407048a))) (q (q (w 0x1ee217ec33505fa 0xf2c1e487c10492 0x1b6c50788bd0752 0x1f02124c1730e16) (w 0x209c23386b10bf2 0xde41b083a903ee 0xe9c1d2866d12a2 0xcf4180835b0716)) (q (w 0x4e450781230f6e 0x92436d80fd026a 0x8943de82ab0c46 0x1334507858e8493) (w 0x21612480850116 0x784168826d0545 0xaac01d86230493 0x272227bc067037a)))) (q (q (q (w 0x1e742c7c2ab0c46 0x18460de87c30bf3 0x3f42fd44f789ee 0x13de3a0806709ee) (w 0xc042f8815f0e81 0xfac57445fb81fa 0x364385817f0f72 0x1d7c3d987bb06be)) (q (w 0x1bb407e87c30f6e 0x17ee3a085fb00de 0x6f42fd89c90f39 0x17ee3e182ab0c46) (w 0xb4c455846d0775 0x1c9c151826d0596 0x1c2c0bf87b907d6 0x1bb4155862301b2))) (q (q (w 0x1edc2c7879d00de 0x1ecc3af87c3037a 0x188c0de82a70f76 0x92401d43eb8556) (w 0x6f42fd83eb0c22 0x92615586230e82 0x3f421789670429 0x34406c89910e16)) (q (w 0x184401d816303c2 0x1d7c3d987b50f7a 0x106a0b1c3010cda 0x39c217846b0e46) (w 0x29c17e83411276 0xfa43e087b9126a 0x1bb41df83cb0792 0xd8427f816300de))))) (q (q (q (q (w 0xe2c1d383a506f2 0xc0028017067a 0xd6c33688610492 0x1ed43de87b70602) (w 0x1d040de87c30f76 0x13b4575401789ee 0xf2c3df87c101cf 0x58e19e88bd0d56)) (q (w 0x13b41d283cb0f81 0x1f0c1818aeb066a 0x4ec4624249837a 0x1efc5278963165a) (w 0x1ed43de81630492 0x58e11287c311ae 0xe9c2af83610eb9 0x1324575833509d6))) (q (q (w 0x20744cf87bf08a6 0xec20381e1048a 0x21cc0b186ed00de 0x235c00b835b10c2) (w 0x13dc3a081bd0f86 0x5c04285f8802f 0x155a00bc7c3037a 0x17dc1b340858ad6)) (q (w 0x58e26a83810426 0x1ada124c24f1071 0x1a341ca42fd91f2 0xefe2598af486cf) (w 0x3ba1bac3750829 0x18a2077c003010e 0x15d434141a7834e 0x105612e839487d7)))) (q (q (q (w 0x15fa26acb070a25 0x123e520848f03f2 0x8fa27bc1a51405 0x1b4087421d843a) (w 0x1f0a036c16102ba 0x44a248c17d0922 0xbbc20141138a4a 0x13542c38b088a4b)) (q (w 0x15fe46b856b83f6 0x2cb22c3c4270e35 0x21cc04c458f812a 0x2c2a04cc35b0442) (w 0x1b9a2fbc3710066 0x1134147820f07e6 0xe1420183950542 0x1df436481950302))) (q (q (w 0x1c6c21387c30fba 0x1f0c228879887e7 0x103c40945f98dfa 0x18461ca87c28bf7) (w 0x20ac38d856f0fd9 0xd4c560456f8ea6 0x28f42e185b10142 0x5dc1e887df0ade)) (q (w 0x1fe40be8735100e 0x288a2b7c5f907e6 0x18dc2b789090bee 0x1cd430e82ef0c6a) (w 0x2afc40b87c302fa 0x184412285610a32 0xfcc3fc8aff07a2 0x1f0c3cc85fb0bf2))))))) (q (q (q (q (q (w 0xab40bb86fc87a3 0x1e64155863f0f86 0x2622b7c3f30ff2 0x146406c82210452) (w 0xe5440982450b0a 0x92437e83c9081e 0x203c155856f0ea6 0x1c6c1f987f907a2)) (q (w 0x1bf204cc7c30f32 0x1f0c3cc82ad02fe 0x92601486350132 0xf263cc840f0f85) (w 0x4441af80ad0429 0x1452088c3010cda 0xe9419a87990872 0x1aec30882450796))) (q (q (w 0xf261e4881305ee 0x1df41738aad09e9 0x1f0c3cc88050fba 0x5e439a81010956) (w 0xaac41c80990ff2 0xf24033815f0442 0xc042f887c30492 0x1bf422887c28203)) (q (w 0x262080c7990202 0x266080875302e6 0x1f0c04c84510df9 0xc35940998f32) (w 0xa6a041c08303fa 0xb5418588050efa 0x29d40a586648203 0x1f7c27681010f5e)))) (q (q (q (w 0x123a080c2d30132 0x52e04c87df100e 0x1f0a0bcc3090f85 0x3441af41fd87c2) (w 0x92609a875301fa 0x2b9214dc9490131 0x7f21e4c1b301a2 0x90c1e482c705a6)) (q (w 0x52c3a9822100ce 0xaac311829b048a 0x92404c81f901a2 0xb4c20187c28297) (w 0x198405a80991482 0x57205ac7df0296 0x52e3ee81610d52 0x28ac0fec2450729))) (q (q (w 0x2d605a87c30132 0x5e2121c0fd1241 0x2abc4ea4179848a 0xd6425185608493) (w 0x6ae0f981aa8537 0x173406c814b0549 0xb6417381770ea6 0x5fc248871b0e6a)) (q (w 0x97445885f10dfa 0x1df41ca82f70602 0x18425c414b900a 0x78411d42c7874e) (w 0xf262b98a728477 0x13b42a885190b4a 0xa435082f71076 0xe421e8c3a108ce))))) (q (q (q (w 0x203c1e8881709da 0x67416f87ae8723 0x1674169820f14ea 0x20143be81cf0a9a) (w 0x117a16fc0990fbe 0x15fc3d781ef04de 0x1df42aa85990a4e 0x1a8404c82250fba)) (q (w 0x152417f88bf0052 0xb7a1e8c81709fe 0xa436383d10b12 0x180c1c8836f07de) (w 0x20141d087dd152a 0x9bc0f742df902e 0x264112857f0f5e 0x7be17f88bf09fe))) (q (w 0x16540f789430b81 0x15442ab85990422 0x2a5454c860305be 0x20ec40287dd0efa) (w 0xe8401486a105ee 0x109440b83910a92 0x1ef86de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102985584705),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,107212048482320),(11,524335),(20,413),(21,32040223946946570214768650),(23,67707889381480482344501279),(25,129207314808967),(26,76171182131329593450250374),(29,3154460686),(30,114852565058373786924490781),(31,1425454),(32,563013181514457117),(34,132506990543048),(45,1053962173532438726),(49,132505983885488),(50,13651644576712425685042),(53,9335133493863080427692),(54,963203791195364248658964037649),(59,163421989087055435124835434502),(61,8412728729038447321282),(62,80274080784414),(65,129204361617547),(66,62129386946608),(72,62128917250113),(73,139104395944141),(74,1058471271926030475),(75,20804083734),(76,1425522),(77,911200040096166688525549699102),(78,9298240005718076661856),(79,409622),(83,8670654325015278256159),(87,282270278373146871828672757766),(88,111838108835827811588194388),(89,1139543212648112304),(90,12550594674),(92,120408268595264),(93,122114716100248164981112866),(94,10671571079),(97,1396247837558046770),(98,123623216890462264161968142),(101,27489871273998),(106,777474102996887604790609461278),(112,206715971444761),(113,84122774093888),(115,1612351896101412911),(118,1058471271858905291),(119,12550791307),(120,6510313560),(123,1085496718115217628),(124,581900130816564151434351984796),(127,1080949679992578107),(128,62481180520977847714227510171360829501),(133,7158178969948368552070),(135,117570471193471488694116358),(136,50032745373715),(137,435578046347548528560927475474117926543366),(142,136128400686889749762659555718424179056646),(149,8855279414832968810608),(159,11806790008317905551425),(160,981871590655615111),(161,50583642456090),(163,9335137998013269033148),(164,153824247165813226898073070772647151149090),(165,1013372595904979005),(166,1139540462862049435),(168,11142315338119445266446),(173,15975668591230112227350),(174,157232243359766),(175,157232243359758),(176,157232243326990),(177,269898132162440588308129267722),(178,11585690221133783449626),(180,63778184724568),(188,175933739647036),(192,193520556769360),(193,132504641192071),(194,32989308600346),(197,80273610948643),(202,193520556802136),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,14905419600110310195234),(207,170432020258854),(208,873793445264703622),(209,873797843311214726),(211,131953543487632),(213,139100771705005),(216,1080994218401956027),(225,1597582),(226,11275657350),(227,1026944424327389378),(230,29233222134314316329596799642261261485462576611343),(232,72846451646456524242100418),(233,11409670183),(235,1026942225639555214),(236,1139543212648169641),(239,1139534413400612981),(246,163425616307353245215308726278),(247,9297951709363778101328),(248,14905446625006609326090),(250,63229099851818),(251,1558296054712582170),(254,1450049),(255,1058448727440834699),(256,1558296054712647754),(257,1053937981860438154),(258,1053944578930204810),(259,193520556802128),(266,1558295504352788506),(267,128650578780224),(268,1026919682966642856),(269,9335137998015013798062),(270,8892380079009949917352),(272,2080555022),(273,8389550168),(278,11142342363015744405542),(285,792729752825872427),(287,128104917229738),(289,103366642786331),(292,5132053817309495511269981197672624),(294,1139536064748306571),(303,2271877479334687806636249575604240),(308,76473450479738444083093648),(315,136123914217843325402955460236212481114118),(319,11289920815357093109778),(321,12483723443),(322,139102986330258),(326,68727195140188),(328,103366643884202),(332,139104060121269),(333,9335137998562622144688),(335,139104060408020),(336,950360),(341,432),(342,175926222905361),(347,7505387856700126030729720984199195),(349,96725502843262448559284265),(350,1080950781651681310),(355,1053962172861079694),(370,1053962171317567647),(376,2515266397298923014271456770277404),(379,420),(381,9334903776195881705536),(382,1139531664017686696),(383,416),(384,428),(385,63229099819046),(390,139100838338653),(400,14794739153262386675778),(401,108202698228690487167516744),(402,3416427),(408,1139531116543754394),(411,179225227747334),(413,128107064926350),(421,123709823779017),(423,8412701696993644462222),(424,7416487435122425118868),(426,581900130890490747562029564038),(427,29058449430),(428,132506990485680),(429,424),(430,32438948806682),(431,2080587798),(433,1139526716819398811),(435,131953073455169),(436,76473450479740094760231106),(438,940939013525403965817992208413),(439,6510280784),(442,129758144094347),(443,1058470171944280203),(444,1053962173263995018),(445,1139543211977171160),(449,27808651491857247890653213),(451,1630361895557537869),(453,13758939278),(455,562985691509047338),(456,1053904992551575632),(457,8855446048568736088094),(458,532528),(461,563013732679901276),(464,6510313552),(471,157232243359769),(474,9335137998013403193519),(476,1085496167688249552),(477,68727195009084),(478,32989308665882),(479,72846414734948479882805442),(480,1288061931101593625),(482,481918149437308975),(484,25234940017),(486,8892357587952331268290),(487,9298244509318241820880),(489,8855446083206707806350),(494,1522266157712302098),(496,4362567728),(497,2535548808413768843696288055967775),(499,119860996235410),(501,8389550193),(504,307042983687456028022492430370),(506,16617236399593237087901235419493253126),(508,26391433527334),(510,1085489020795371696),(511,76473450479740094625972418),(513,532540),(515,3221610510),(516,3288653839),(517,53332421484570),(519,7583834159),(520,62126769537071),(522,7583834129),(523,111063963394207),(528,132506252443864),(529,63225945612314),(532,1771099123350428139534),(535,1026940025743884441),(536,16913399896),(538,1058448728716075162),(539,8412728726838417309849),(541,925784),(543,138554572144728),(544,132506252296390),(545,175937564786736),(547,9298167939323382202428),(549,87421510402094),(550,852056),(551,1032479775976032704315389599826),(552,4362461201),(553,128647558594598),(554,50031738740758),(555,14832787611),(558,50029859676174),(564,139104395591853),(570,986395533261389980),(572,123314123386407213708361757),(574,534848736662707607055363031176),(577,10552375365460568563734),(578,1134992875655274557),(581,1139531116543705242),(582,8412710713539151020189),(587,8412728729037172129949),(588,139104395993293),(589,68917073725758914401157277),(591,9335079443521531822237),(592,1288061931101593614),(593,9335115465721481019580),(594,50031738740750),(595,1058448728514699406),(596,1058470170803470504),(597,53330676514847),(598,481917599077490714),(599,7158142941151282643090),(601,1085492868750647490),(602,1657386791789256721),(603,175930249584693),(604,1053962172860842122),(605,138546317779008),(606,20605305834445075151186452002658992134),(607,14698438810),(608,995414278193504406),(610,8043618172539943247899),(613,194621209395299),(614,87421308977216),(618,9298240006267967348906),(621,6973427756248078737435),(634,117269494144196338226946082),(635,102816149790893),(637,123708615418001),(638,15638003880),(640,1414190210337841178),(641,1288055334031802385),(646,58830449360938),(657,13429788193594314203180),(658,8389140509),(660,1441275038544396384),(661,24025776169),(662,61147003104703472063191119724500549698),(663,13429788193594314162220),(665,132506923409578),(667,139103993176234),(668,9335137998015148032176),(669,371),(671,63225878364186),(672,96768768680071),(673,120410281992327),(674,1139540460647653546),(675,128650645602354),(677,122105197422654854925770786),(686,11806974659751723786305),(692,104576326593708772664172570),(693,9298240006267967332527),(701,1666400589322141749),(702,986403780672577695),(704,1135026959375073344),(706,132506990280849),(707,83570534916185),(711,8670996659618042036398),(726,129207314825370),(727,1585335794821455960),(728,8412728729038447247554),(729,14499438098204019736582),(730,10603593758),(731,96768768655495),(732,14315123789751604543522),(733,1085495067169652879),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,129207314809030),(738,1139544861244612796),(739,102816485294234),(740,563013732679901244),(741,3547451),(743,14161445043),(745,128657693171867),(746,16174891209),(747,1585329197751697425),(750,96218677321870),(752,3514649),(753,3547417),(754,12765583798203610259485),(755,121509995192518),(756,145657469730896578290034604044681771958290),(757,120410617782426),(758,1855615551587156033),(759,8892357587952868098242),(760,3514655),(761,1085497815613186190),(762,9298244509316631060680),(766,68725986951197),(767,120960977158283),(768,11031603344631304355874),(770,8634058107432775794823),(771,70729023424475179238113414),(772,96217939001491),(773,1139543212648267988),(774,8855419042361449373723),(775,563013179702468630),(777,3186995),(778,1666430276136091730),(780,93469629595694),(781,9335137998013805740176),(782,175930249584669),(783,1139513521471742109),(785,3547447),(786,13356005721448725102666),(789,6936818032266620067982),(791,8892357563211104788655),(792,1026944424797216971),(793,80273610948709),(797,111225787599529898595065903),(799,3547457),(800,12064621012759039246370),(801,8043631664640953671707),(802,14647165200672710262850),(803,3318099),(804,3318109),(805,14942313105852063088706),(806,15052993570294320398402),(807,711649014735487006),(809,3416435),(812,9298167939323516395550),(813,1139531114798727325),(814,1008892086827352125),(815,5756032738067560767504),(818,1062978719843836079),(820,1139543212648317098),(821,3579082731499056414746),(822,3514715),(823,1080944184179867760),(824,702641815480746012),(825,1053922586415644778),(827,3121505),(828,63229167231018),(829,114362498146449),(830,15637995687),(833,950385),(834,166029410254862),(835,8744698040578771058832),(836,1058449279075868826),(837,114362498277521),(839,1080943079768596527),(840,16175112417),(841,9335079442422825541786),(842,1139534415615557696),(846,15772237994),(847,11806997200289848819736),(849,1139531114798792861),(850,842260551895662620),(851,13960298567),(853,129207314727054),(854,9335079442422691348622),(855,92487031319405306755407895),(856,981870487184056384),(857,96218677100678),(860,139102986346675),(861,3449191),(862,4362395663),(865,9298244509316631068872),(866,1693485416319975520),(869,1026919683100868776),(870,8855148803290908991518),(872,7748434236364347834515),(873,1135009371148263485),(874,9596952618),(875,132506252042379),(876,175926223003677),(878,1139534415615557660),(883,31737402160198258094604322),(884,481918149437284378),(887,129205704024239),(891,1441281085925613633),(912,175926222856209),(917,1053944575104409658),(919,1360145915297792047),(925,76473450448213247966970050),(929,1134993975368638494),(940,68725987041368),(946,9298244509318241714380),(948,8633913992245169840270),(950,87421510402187),(952,120960977551507),(953,8634121175970641477738),(955,9335151511563212128460),(957,123617277192009961460531234),(959,1053937981860438159),(961,1711436585595797564),(963,114362498277535),(968,96768768655505),(997,990912328639144083),(1036,120410080764051),(1038,131951059410991),(1042,13557637262),(1045,3383583),(1046,2629919),(1050,1080987066072694873),(1051,15637733510),(1053,3449209),(1054,3088705),(1057,8264979067335235330075),(1065,103366643761299),(1068,3383611),(1070,2028448957264014187371642338213922),(1071,130307229155533),(1072,3481959),(1073,13960077451),(1075,14351864145614343323654),(1077,15839617219),(1080,196820165476422),(1081,3481963),(1082,130303873360014),(1083,3547423),(1084,1058448728514674830),(1085,166029477404714),(1087,1288079523287638030),(1088,175929444278319),(1089,842269349196808334),(1090,8855419025868775497821),(1093,94904624852840169098043423),(1096,12765561280205473407007),(1097,27649384496),(1099,1711436585125765173),(1100,8892357580804834508994),(1101,1062978716488294539),(1102,1288082821822488590),(1103,96218677100583),(1104,1666395090623021115),(1105,995363693812990016),(1106,1139543212648366288),(1107,914316493377454108),(1108,1139543212648317130),(1110,846779546028318867),(1111,3514721),(1112,3449143),(1113,132505111232621),(1115,13960298697),(1116,3383643),(1120,981864992377716826),(1121,1134987379708313724),(1123,9335061411529963667552),(1125,702630265642000443),(1126,76472970792326687394119834),(1127,9335079445721964413122),(1128,139102919434394),(1130,3481903),(1131,227),(1133,2170465435547780508135207559380998),(1134,13557227662),(1135,1666395641519816763),(1136,132506923581645),(1139,14765744323),(1142,3383607),(1143,196819158614063),(1144,7158129430352400441490),(1148,16980418780),(1149,1630433368712503394),(1150,2547999),(1151,517249969260297448407461202620828797698114),(1154,3547439),(1156,3416445),(1157,96768768688287),(1158,14315123807345938333762),(1160,1135006073687965820),(1161,986391133402873998),(1162,132506923163821),(1163,1139543212648267957),(1164,1058448728581857446),(1167,96217939001494),(1168,103366643630131),(1169,3416411),(1171,1135011021960085660),(1176,837755300248821821),(1178,196820165247014),(1179,873796744135131270),(1180,1053929181941620766),(1182,1053965465825337440),(1184,8633913992244431536262),(1186,14020088509202183315548),(1191,132505715417264),(1192,3481969),(1193,1135030266030686301),(1196,1080987070167130256),(1199,132506990485703),(1200,76472970792326687528386754),(1204,118757322809415),(1205,139104060408019),(1206,3449203),(1211,8633913992245169733770),(1212,132502963200105),(1213,13959807111),(1214,1630361895557636173),(1217,563013732344012860),(1223,102816082509963),(1224,102815746965650),(1225,87421509361679),(1226,13087662239),(1228,94912114609282094211678234),(1229,13557153927),(1230,128104850071694),(1231,129207784661162),(1235,1139534415480660029),(1239,76473450407667105881620661),(1240,1135037413930401964),(1243,175930249584699),(1245,103366643843242),(1246,247605539200129040543652315146),(1247,8412661165696778182803),(1248,139102985822269),(1252,170432020308006),(1253,206715904262229),(1254,29922832695026112912244742),(1255,1058448728581857422),(1256,960671696029296940649682370594),(1257,202317723697200),(1258,1139544862318485724),(1259,132502963167313),(1261,130306826453197),(1263,139104395690157),(1268,1135039612953632910),(1269,129207784546474),(1271,9298167905234494955581),(1272,8855274911783164182555),(1273,123616834470152191827386402),(1275,1085496717980590253),(1278,9298140877039728304144),(1280,96768768688296),(1282,7158183480145401471146),(1283,8892141388779454971934),(1284,16443482292),(1285,98967590600768),(1286,9298244509318241452204),(1287,842260551895662656),(1288,986399381686542483),(1291,139104395583661),(1293,8265123232005697019962),(1294,1139543212648366256),(1295,96217939001479),(1298,9335151511563211866284),(1299,1058470170803527855),(1302,8633913992795529773222),(1303,1657386792527601711),(1304,72846193360509896266252482),(1306,990912328639144093),(1307,13355929156955920621615),(1308,9298140884736309698590),(1309,139104060145757),(1310,129207314808974),(1311,1053962173062168714),(1313,9298167934925336166493),(1318,1612351895698735142),(1319,8670996655768073355406),(1320,9298244509314483323048),(1321,16175112368),(1322,132504641331335),(1323,96217066496030),(1326,8043492070650799120522),(1327,1049453074199208078),(1328,103366643605651),(1329,788217355763269766),(1331,1135006073687965813),(1332,124806650757288),(1333,138554572185712),(1335,950362888018804883),(1337,25233883249),(1338,8670843516337842946223),(1340,120410617364555),(1341,66195846802871445708161179),(1342,170432020307990),(1346,67707889381477186628796509),(1351,1441214007528095791),(1352,873792346222944394),(1354,122408351372412926619615298),(1355,747805852612901954708832616486),(1356,123315045737123898500644930),(1357,1058466322915385489),(1358,12987070839973862924305),(1359,129207382007955),(1360,3689785712839133552646),(1361,132505849176203),(1362,1067482318263115918),(1363,8855419025868774957083),(1365,792729753094307879),(1366,14351864145615215845386),(1367,626470506071744914045481230512),(1369,8412728728488490205378),(1370,1139543212648267893),(1372,960671695881713977011655163933),(1374,122406174417886809864421391),(1375,1139543212648169648),(1376,132506722246832),(1377,9298001285247925452954),(1385,20771215915288153484462613428554760226),(1388,1135030259252355168),(1390,1080962878159519856),(1391,594245071879327059109264850984),(1393,111063962624015),(1395,1139531116342124698),(1397,1612351895698735151),(1398,1693485413769838650),(1399,8855491099955487432747),(1400,86447494243346119557873678),(1401,837753100084912186),(1402,1085496167688175814),(1403,9298140900131283918875),(1406,13651725653608265285682),(1408,8855139796093801996316),(1416,259992798496344135259270774818),(1419,35365323425266605568352262),(1420,224305204486150),(1421,11585118260681968443421),(1422,8633913992243559088167),(1423,196825936961634),(1425,9298240006267967594643),(1437,1704131),(1440,16175112400),(1443,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8440287dd0a59 0x10942c984ff0052 0xe841f7839103de 0x26dc3d741ef86de) (w 0x9be04c87df0aba 0xb7e01486350f86 0x76c202847d0cd1 0x77444d829f11ae)) (q (w 0x2cc4ea858709fa 0xb7c40b8a1d0a62 0xdbc20e80990fbe 0x7bc40983a108ce) (w 0xc1c4e0858c83b7 0xa8a0eec4eb0f86 0x142c270837f1622 0xac415142df8a12))) (q (q (w 0x8f450281b30f5e 0x15cc2c682df03c2 0xc1c169820f0b52 0x1f7c3ee877d072a) (w 0xbdc458883b0132 0xd6c43980290c6a 0x157c28c87c308ce 0x18d417b883b03ba)) (q (w 0xe841f784670052 0x7bc40981db101e 0x1dec20141db86de 0x26dc35782a283bb) (w 0x12dc0ee80970372 0xbdc45888050efa 0x1d4c3e180290c6a 0x2a5454c816d0c2e)))) (q (q (q (w 0x1cd421384250e36 0x1f740ed88170bfa 0x7f41d0836f100a 0xcd449a40978f86) (w 0x1e441d281b303b7 0x2641db86fd0102 0x8e450041ef8752 0x2640ea867d074a)) (q (w 0x1aec0f788130ac6 0x75604b83a905ee 0x8e61b083a90d4d 0x8f40f0850b09ce) (w 0xd6c439809903aa 0x2afc40785610a32 0x7bc409856309d6 0x25c1d482f70d76))) (q (q (w 0x21720eac395048a 0x83c1a2841f051e 0x20ec183844d0b1a 0xb7e014863505ee) (w 0x8f40f0850b06fa 0x13ac0ea81b30396 0x2afc2b18519101e 0x1df40f788130ac2)) (q (w 0x1aec04c88050fba 0xea41ad887305ee 0x7561ca8245012e 0x2641db868b0df9) (w 0x20404c41ef8752 0x192c20f80f0847b 0xecc1d6819d152a 0x18d425b872104aa))))) (q (q (q (q (w 0x73c273437d8052 0x6cc183820f04be 0x1aec112823d0482 0x2642a4824505ee) (w 0x1bf40148635096e 0xe540ea881706fa 0x1df43ee8805012e 0x57c02581ec847b)) (q (w 0x3742cb82430a16 0x163415182a701be 0x5bc0e781cb0ea6 0x1ebc169820f04be) (w 0x18744db83070e6a 0x1f743be826f101e 0x20ec04c8225100a 0xd6c43982f71162))) (q (q (w 0x18d425b83010be2 0x8f411c86fd0052 0x1f743be854906fa 0x205c1ca8097100a) (w 0x6cc27341d583aa 0x1bf419a80810482 0x204c1db854f03de 0x2641ca824503aa)) (q (w 0x1f0c04b82f70d76 0xcf404683a6812f 0x297c2b141d586e2 0xc441b85ba83db) (w 0xc648c89cf144e 0xd7c20182b3013d 0x233c24b848483df 0x25c3fc87df100e)))) (q (q (q (w 0x204c20a86fc8473 0xb4c121423d8f86 0xf04183809f0f5e 0x1cd438d80d9075e) (w 0x5dc0be817f0ea6 0xa431a80970ff2 0x8f2121c2ab10ee 0x1fe43e18243078e)) (q (w 0x5e4459423d812e 0x233c11c88170b42 0x1fe43ef880708ce 0x10742f64179812e) (w 0x18d43638179098e 0x25c3fc823d0052 0xf43e141798f86 0x1cd440b80290d8e))) (q (q (w 0x131c24d8467119e 0x25c3fc87df100e 0x5e4409823d101e 0xebc0e68160807b) (w 0x5fc3a9871b01b2 0x21dc12e86fd02ee 0xaac1ca86350bbe 0xf420e87c30052)) (q (w 0x1fe440287dd0efa 0xf60bc8813012e 0x25c3fc814b0805 0x115c53783e68297) (w 0xd4c518841b090e 0x24c42b1894f016a 0xe54201824505a6 0xca40a58813079a)))))) (q (q (q (q (q (w 0x1f7c04b87f9007a 0x12741a540b5900e 0x52c40983cd016a 0x25c3fc803d0652) (w 0x294205ac8070fbe 0x13e41ca8245043a 0x204c1e680b50eca 0x2643ef88070296)) (q (w 0xca419380970ff2 0xcea01ec7c3007a 0x2afc33488a5046a 0x9bc0808402812f) (w 0x18d435086b50f86 0x26601e88d70052 0xb4c1378539102d 0xe542018635048a))) (q (q (w 0xf440387c30052 0x8fa01ec0991026 0x14f402240998ab2 0x43439340b5864e) (w 0x4361b082b68203 0x2b9c24983d508c6 0x9d41ec85708297 0x1a5c34c88670c8a)) (q (w 0x73c2a6852f07e2 0xd0c02680210422 0x2414526823307f2 0x194c1ad88610556) (w 0x1324286838105fe 0x7362ba85c882f3 0x1c64276841d0899 0x8441e6873a8423)))) (q (q (q (w 0x84638a870d085a 0xf210ec41d0541 0x1c7410e82398aea 0x7f41ac42118422) (w 0x14641778701092e 0x1c54233859b0b3e 0x1b1c210871d0e1a 0x8e438582110052)) (q (w 0x914560421d8e3a 0x1c0c0828428847b 0x9a40f082450e0e 0x2cc04b80670142) (w 0x2bd41d285310a26 0x127438787010672 0xf3451888cf090e 0x8443868715043a))) (q (q (w 0x1254210409791ae 0x25e108821d012e 0x1c640bb84150dbd 0x29ca050c70b012e) (w 0x1ad4380871d03be 0xa416982d905b6 0xc220efc70b0846 0x289433382d313e6)) (q (w 0xfc1a081ab0856 0x1c5c2648aeb09c6 0x1c2c25887130e0a 0xd6c430843b09da) (w 0x15e42b982ab0c7e 0x29cc2ba871d0aee 0x25c38c82f71076 0xaac31f869f007a))))) (q (q (q (q (w 0x269c38e4211812e 0x26dc539870f0806 0x77c31a86b5022e 0xf410887090052) (w 0x1c0c38580970e32 0x100c38540978142 0x48408f81968143 0x4860f383e2823f)) (q (w 0x3ec1a8802d0085 0xd841d3402d8836 0x25e06c80968087 0xe8a07dc48708c1) (w 0xc6422041df878e 0xd4c1df4211862e 0x209210ec4fd0652 0x90e4cf8371046a))) (q (q (w 0x217a134c0d10835 0x19c359426f8772 0xace10f8a0084eb 0x1f0215bc5a3168d) (w 0x7363e287bf039a 0xbbe3a086cd0b69 0x1f02184c4ed1019 0x21c43d6432790e2)) (q (w 0xa8418680f08677 0x3fc3d642a1884e 0xc36001860481ff 0x287c09c808910f2) (w 0x287c09c830c8697 0x21d40518686861b 0xc344e786650f0e 0x235c1a580390382)))) (q (q (q (w 0x4d453140898112 0x298a186c0890262 0xc3448f40898112 0x100a044c08901d2) (w 0x15d42c6434b85a6 0xc344c7808886a3 0xb6e16d859c8113 0x28da186c3030f55)) (q (w 0x29321acc74f1272 0x2bac3d5437f89da 0x5261d881488723 0x27a1d7c2790a8d) (w 0x9e425643b384f2 0xf0623683a0877f 0x87e4ef821f08d1 0xc1a080c1010f6d))) (q (q (w 0xe521e6c58d107a 0xa4c14143d18a96 0x1b4c46587c48527 0xf8e24388f887b3) (w 0x6a40d783951415 0x200c5298245035a 0x299c17b883b14e6 0xf9e0d781ad0352)) (q (w 0x16a1f7c089007d 0x132443883350986 0xbdc35d88f9065e 0xf8c3ff86911006) (w 0x104401f432f87ce 0x200c3d486651416 0xd840f086910706 0x6bc19784a90a26))))))) (q (q (q (q (q (q (w 0x1b740d681a909b2 0x137c2d382d30656 0x1f9c47c846709ba 0xcae01e83e707c6) (w 0x137426f834b0b4d 0x6b40d781a91416 0xe0e28d8678865f 0x6a41978a670d05)) (q (w 0x2d0440181af035a 0x13cc2c643e38752 0x20ec212864d03ba 0xbdc1b7847708f6) (w 0x1dbc2678a670742 0x244419587f30f9e 0x6bc0d48a0b065e 0x28d20d4c3e3035a))) (q (q (w 0x5241d041ad8912 0xf64369879c8293 0x28e41cd8754835f 0xf7c0e383a48657) (w 0x1d020e3c1a90636 0x1cba197c751081e 0x1bcc3d287f704a6 0xaac1d089050fea)) (q (w 0xf660de83028737 0xcca1f1c1bd07f1 0x6a446743338352 0xfce0d4842e87cf) (w 0x9321fcc1a90d59 0x6a44df424d8352 0x10ae0d484368853 0x1a008c1a90021)))) (q (q (q (w 0x6a41ff40078352 0x10b60d4848c87ff 0x75a217c1a9093d 0x6a41a741d78352) (w 0x10de0d486ca869f 0x233221cc1a912c1 0x6a403d44418352 0x117e0d484b280f7)) (q (w 0x2262234c1a9155d 0x6a4349447d8352 0x12360d48630890b 0x3b207bc1a901ed) (w 0x6a42d840ed8352 0x360d4800c891f 0xda210cc1a90431 0x6a404a43698352))) (q (q (w 0x7460d481d0812b 0x293a248c1a90c5d 0x6a455944958352 0x126e0d4858e892f) (w 0x872124c1a90491 0x6a429c421d8352 0x6a60d485ee893f 0xf1443382dd1571)) (q (w 0xefc13c8109020e 0x3d2083c1b50376 0x4261c280f3023a 0xc1c12282d3093d) (w 0x2ad41e6411d8616 0x2cc27582d3085e 0x6d6298855f093e 0x14ec18983151141))))) (q (q (q (q (w 0x1eca189c03d0377 0x2642b18245072a 0xc4c3cf81fb0cca 0x156c018431391ae) (w 0x1e7a018c8d70cca 0xf418980310376 0x6ee430835a8063 0xc43c481bd09d2)) (q (w 0x157a018c315061e 0x1aec27184eb03fa 0x141c28c830f05ee 0x1f5418a835b10e6) (w 0xc63d983110062 0xc5418781bb10e1 0x1432018c0310fb2 0xd7a0fec4ff042e))) (q (q (w 0xc3e388874901b2 0xc4627189690ae1 0xc4e0af882d0615 0xdc41d3841307f1) (w 0x21e425381c4862b 0xccc1ef8438838b 0x220c2e3800c878b 0x166a1e6c1fb094e)) (q (w 0xfe623685af0cee 0x11bc0a4c0310291 0x10be12b825b05e2 0x78415882c90f59) (w 0x1fda237c26d05a6 0x1fac0bb81f7110a 0x1240b780ff1226 0xec00e8867009a)))) (q (q (q (w 0x248c1b3807f08de 0xa9c06880ab05fe 0x30c14484f5037a 0x200420182f71162) (w 0xc43bc8225072a 0x8cc027815e86cf 0xd9c1978aad157a 0x2ac14484f50a96)) (q (w 0x23542f880c3054e 0xc0420183951162 0x8940de82f706b6 0x30e01887791002) (w 0x13c427183410b15 0xd061ea802c865f 0x5721b3c2650ac5 0x100a237c2a511fa))) (q (q (w 0x2722254c7c101fe 0x12c43385b90372 0xb741af84a101be 0x14fc2f888b105c2) (w 0x9e418082f7077a 0x3f44008779014a 0x4ec3d681330ea2 0xf401881290e66)) (q (w 0x1fdc41a8168814b 0x5a657388148253 0x146414985a715f9 0x194c23283610a0e) (w 0xd6c17f84c910e6 0x16b4406803d04da 0x61a149c0bf014a 0x2040a9830501f6)))))) (q (q (q (q (q (w 0x2b7448f89bb0bba 0x4a419c842882a7 0x10439981ad085a 0x2942f5803d0026) (w 0x205453587cb08ce 0x1f2c0a982c10b4e 0x17ac2d681b10502 0x140058937014a)) (q (w 0x4c05f82930f82 0x22b40f982b28083 0x1061498041034a 0x1f0402080c3007d) (w 0x4a637b803e8083 0x1d444f8812102d1 0xc43d688010ef2 0x20541c787c08243))) (q (q (w 0x54e05283e515ce 0x41c0a889930551 0xefc09081530e66 0xbdc46a88b104f2) (w 0x1de401f8aef06b6 0x16b4406803d1002 0xc43d680a507ca 0x41c0528608820f)) (q (w 0x3441d987ac8243 0x3643074151807a 0xa4c14b828282a7 0x3240a9871882d3) (w 0xf43e081510182 0x5a409087510f5a 0x2941f28ae7102a 0x78413a84a08193)))) (q (q (q (w 0x9e4180835d0be2 0x3244f887330f5a 0xf400281210ea2 0x100c3e040c9820e) (w 0x32405282cb05a6 0x1041408a08814b 0xf9406487cb014a 0x296264880c8083)) (q (w 0x1f04064c81d0729 0x4860de89c8820f 0x5461558623007e 0x3f435981e10a7d) (w 0x140a8891f011e 0x41a0a8c0e9007a 0x3a4098816b00fe 0x5443d68089007e))) (q (q (w 0x41e228803e8113 0x54604f834b1241 0x1eb4306827908dd 0x54c093815082a7) (w 0x204c0bd80970f82 0x54602080890ea2 0x1d440a88aa706bd 0x7120a9c0410112)) (q (w 0x41c22e84a900ce 0x1402087eb0f82 0x54439980890ea2 0xcd435e8302820f) (w 0x203422e80670972 0x1fac37d81070f82 0x2c02081510e66 0x25c0bf80890ea2))))) (q (q (q (q (w 0x41e044875102a6 0xc446d41519026 0x5a601885bc82a7 0x14b20c3c0310b7d) (w 0xc419041a58062 0x9d6018864a835b 0x1932141c0311219 0xc443342938062)) (q (w 0xace01885b2852f 0x2a6216ec0310dcd 0xc455e42e18062 0xd2e0188aac8643) (w 0x11e2087c031021d 0xc447f438f8062 0x2be01880ae8767 0xfd223cc0310979))) (q (q (w 0xc42f443f58062 0x9de01882768943 0x1da062c0310189 0xc408940778062) (w 0x1b6018806c8227 0x5e216fc03105bd 0xc41be41798062 0x12b60188ad286fb)) (q (w 0xaaa018c0310211 0xb72084c1bd06ae 0x21c337435785da 0x12f60ab84c48967) (w 0x1e72261c1030309 0x2544a044c58846 0xc07788d7069e 0xe0438373001e)))) (q (q (q (w 0x21e0078373069d 0x17fc247807b116d 0xe6a267c373001e 0x11f41cf83a91322) (w 0xf7c02c80790016 0x119c00788d7012a 0x21c267837308c6 0x11942098003007e)) (q (w 0xdcc34e400b86e6 0x1d5202ec00b00ba 0x1e63a4871f0bfa 0x1e428183d90df1) (w 0xf7c21c83010be2 0xcd41d4845f007a 0xe9c0ef88250746 0x3f41b9800f1546))) (q (q (w 0x2c09b8057025a 0x21e001803f00ba 0x61c2778b190605 0x1eb43ad8391037a) (w 0x9344084095877e 0x1eac39882791636 0x57c00e80dd012a 0xd7c2f885cb0d76)) (q (w 0xf418082ab05ee 0x15c09680fd008e 0x1740438003007e 0xf202bc00b027a) (w 0x15c3a7873f077e 0x3f4001803f00ba 0x2c001c137027a 0x2c54f83548017)))))))) (q (q (q (q (q (q (q (w 0x15e3b8800b0336 0x272c13d82970505 0x6ec526405d854a 0x6423583f4810f) (w 0x3cc0ca81810692 0x18842f088af01ea 0x32c152846f0092 0x454018404981b2)) (q (w 0x22740ca81810032 0x17c445780f502ba 0x19aa00cc0d90bc2 0x9fc08a846b0ace) (w 0x176c3098297035a 0x2a41fb80c70bb2 0x3d4079834d0036 0x174057401b8516))) (q (q (w 0x45400f846b068e 0x57444e81950302 0x177c2f1882b0cfe 0x1644153828b0036) (w 0x6435f862101c2 0x6621380d90092 0x6e019837100ad 0x19e2018c2110fb5)) (q (w 0x11b4146403382f2 0xec03381c28093 0x19c1d34057807e 0x65c0f0805680bb) (w 0x57c07e84be80af 0x25618085f10c9e 0x2a60cb8057132a 0x11242228575089d)))) (q (q (q (w 0x19cc0af84c90a1a 0x230425287a10dde 0xc0417f85f10152 0x265432781e11186) (w 0x2a602b8197007a 0x143416584490c29 0x19c426480fd05f2 0x1bbc43f867302be)) (q (w 0xbdc3d085f112da 0x78446084a50602 0x15c01e89950c9e 0x265404a80a9032e) (w 0xc5c02e8057032e 0x19e202bc1970632 0x124c23a40958a32 0x3f40af40a991ce))) (q (q (w 0x31e270856c815f 0x119c23689170f61 0xa4c1b2818681c3 0x102c0fb801d07b6) (w 0x41422e835f0286 0x2079c3010cda 0x45c3ce400188ce 0x72c12f40f58f6e)) (q (w 0xe5415182d505ae 0xacc3284105860e 0x4b60d982a8822b 0x108a09bc977007d) (w 0x41c337413d835e 0x60631f82aa820f 0xa4a0c3c081007d 0x99c01f419b8b82))))) (q (q (q (q (w 0x17c22d8378835b 0xdbc4eb844c8377 0x15d42d488108387 0x2722108c4670ae6) (w 0x11ac17880b109c2 0x17043238275071e 0x31c15140b1833a 0x73c25680b104e2)) (q (w 0x1ff43ba82110b1a 0xbfc32980290d6a 0x107c21282ab0c46 0x2c610782d30f7e) (w 0x1634275854f0ee5 0x13920e7c3a9048a 0xaac31182a30aca 0x8462c482f70d76))) (q (q (w 0xb7c1d681bd04bd 0x15e40a482110396 0x2c41d081cf0b12 0x1efc2218403041e) (w 0x18d43fe8775083e 0xc0a058c0290d6a 0x143200fc01f0042 0xfa028c04f00a2)) (q (w 0x220c01f414983e6 0x7ce253803e839f 0x1d02000c00101e1 0xfa053c7b9014e) (w 0xf3401f413f827e 0x9362ae873e8423 0xfa028c05102bd 0x210c3f1427f944e)))) (q (q (q (w 0xc6402b85168517 0x2443a842a58026 0x98427b42df8e82 0xd1e1d8836e84c3) (w 0xd260148635136d 0x8ce0c7818d0465 0x9363a289b70499 0x1ec2082c2790209)) (q (w 0x179c02d434d8446 0xd961a585b886ab 0x5fc04b817d0905 0xe6e12e889286e7) (w 0x12ca1d1c0910f49 0xfec22043b1811a 0x127c05983330492 0x11fc1dd40b38126))) (q (q (w 0x9263d88725035e 0x121c45181af0f05 0x12c421e84670912 0x1e044048104879b) (w 0x6341168778820b 0xf6616c84c2845b 0x15b21edc1810239 0xa2617885790512)) (q (w 0x7da1fac2d3060d 0xfde3d184bd1436 0xa6406683410401 0x1c240068a9101c2) (w 0x641328267046a 0x22e41fb8145036a 0x1d6c3d2811d0c6a 0x27dc33487a30f4e)))))) (q (q (q (q (q (w 0xffc1b0821b06ea 0xdc4470853110d6 0x47200cc8d71152 0x12f415f88590c6a) (w 0xca41cb8044819b 0x119c1ea860b0836 0x574448821501a2 0xafc31685f10cda)) (q (w 0xd8433481e1022e 0x2384298886b07fe 0x85613c88d71152 0x6e40df810f13a1) (w 0xa8c15f82b9050e 0x8d44768859001a 0x4740da863504ca 0x33410a87670fca))) (q (q (w 0x7841b8801904f2 0x19a44fb88a910d6 0x6646b85310436 0x1e9c50d80f30e49) (w 0x3363d187a50eb6 0x109406681450511 0x91410781c3083e 0x164c1ca852b060e)) (q (w 0x1eac3d2875b0f4e 0x1aec155863f0e56 0x33600c82f712da 0xd84079c5d50789) (w 0xb4c14d85190a0e 0x24c1ca8307048a 0xbfc31f8325019a 0x1e843d5872b0556)))) (q (q (q (w 0x44423c40cd8032 0x129400e850d0a0e 0x141c448838908aa 0x6e611d803e8223) (w 0x1294445853f00ce 0xaac2e58279022e 0x13242c48310842b 0x1074058821500ca)) (q (w 0x34415181c30366 0x22c435d896d048a 0x9e417b839503de 0x1da032c0cd0032) (w 0x7ac31a82770e42 0xa400f80dd03ca 0x129422a853f077e 0xa2c3fa876b0fe2))) (q (q (w 0x33400c80650fc6 0x142c0f589cc803f 0x146407983610a0e 0x72c14d80b101ba) (w 0xb5c00081ef0046 0xa8c12282d305aa 0xc9413c8395060e 0xbdc17f86351162)) (q (w 0x55c05480930052 0x19600c80cd003e 0x1cb2049c3d50219 0x2a607e81030296) (w 0x8141228aab007d 0x87c1ca83bf1392 0xc94054815f00ce 0xbfc2f888b112da))))) (q (q (q (q (w 0x24f43fa830105ee 0x33400f800b00ca 0x15e421740198032 0xe541838aed083e) (w 0xa431a86b50746 0x1d6c3d287ad0f46 0x642c9801f8f4e 0x43c3f285b880cb)) (q (w 0x8ac0dc40cd822e 0x3340af853f00ce 0x6cc0c680230396 0x9140f782d505ae) (w 0x9e41ca83070546 0xc042f880290c6a 0x8e03282f71162 0x19647688591331))) (q (q (w 0x154437583a91535 0x146401486a10736 0x13b424d83710a22 0x6401188d70f5a) (w 0xec44cd866e819b 0x3ce1b8800b0082 0x6c04084931601 0x13b42a883a9147a)) (q (w 0x14640f083d901e6 0x126c1b885110a2e 0x235c06680290d42 0x6a066c0190046) (w 0xf641d4872d0926 0x145c28c81e10aa2 0x13b435083710a22 0x3343d287f70052)))) (q (q (q (w 0x6e011801911ae 0x2c4066c4c90621 0x3ce04880d1083a 0x95c1478641066d) (w 0xc1c5768425004e 0xcec1bf852b072a 0x1eac3d6872b0746 0x1ad431a87a70eb6)) (q (w 0x43617b86bb0052 0xfc4e4808d1639 0x22c402080c30cde 0x58a020c00b05ee) (w 0x6dc28682d500e2 0x9e407981ee8297 0x1aec086804109da 0x6400d82f712da))) (q (q (w 0x52c20840418046 0xa43508a2f03ce 0x6cc033800b026e 0x1fdc054837f02be) (w 0x24f43fa87a50ed6 0xc94011843d0082 0xbfc2f886bb12da 0x6400d830105ee)) (q (w 0x1e944db87fa8033 0x107c21283b28037 0x1b1c23683c10eb2 0x13cc25640238052) (w 0x1094183858d051a 0xdc4288834d0a32 0x1ec42ba80230f46 0x13fc46b87a70eb6))))))) (q (q (q (q (q (q (w 0x8e01486b50c6a 0xb5c02582bb06c9 0xe54183816505aa 0x20243c08af108aa) (w 0x18d40ab87ef15ee 0x22c418085f10052 0x10615585cb05ee 0x12e0148635136e)) (q (w 0xb5406f810f0b71 0x29f40b2872104aa 0x20243c08105060e 0x2a42ba82da8153) (w 0x145c1ca851903c2 0x126c1b882250a22 0x18d446b80230096 0xbdc45880290d8e))) (q (q (w 0x18d400d82ab0b96 0x6e2a480190052 0x8e3d683eb0f61 0x126c00581d50069) (w 0x235c3f080411646 0x6401183490046 0xe1c1d0401b8036 0xbb4256841f05ba)) (q (w 0xc1c295834d0b1a 0x1aec19284b7065e 0xbdc17f863f0d6a 0x1cac15585750052) (w 0x1e9c3ad87ab0f62 0x85433183dc8047 0x6cc06e83ed0b82 0x15c42b682d505ae)))) (q (q (q (w 0x27242958245013e 0x25b41ca8279060e 0xbdc31f86230d76 0x1e0440882ab0992) (w 0x6400d80231012 0x6400d80230692 0x1e941a487fa8037 0x57a00cc0190036)) (q (w 0x34c089816900d2 0x16e412f806d01ae 0x5f437f401b833a 0x8a01ac2590047) (w 0xe5401a801b08a2 0xb5416b817b0e3a 0x20243d88549035e 0x17c401486350f02))) (q (q (w 0x29f200dc4030602 0xf6c00d4035812e 0xce41aa40418032 0x10ac210837b07ce) (w 0x1e84025c3c7016a 0x56c36b820480db 0x1b450b82ab012e 0x21c113867880db)) (q (w 0x2b042c284eb0a32 0xfc22886eb048a 0x643d5839500da 0x1ca4025406d8082) (w 0x5fc370404b82f6 0xbdc45880348153 0x6416c804b006b 0x18d4183806d0082))))) (q (q (q (q (w 0x6e00c801b0052 0x1bac2e283730f45 0xb4c57684150ae6 0x6c00c87ad0806) (w 0xc042f880290d6a 0x3fc20a80a88083 0xc1c16c803502f6 0x18d400d80190082)) (q (w 0x105401140358052 0x641838815035e 0x6c01a80290c6a 0xe1c28e85508037) (w 0x9142758ac08047 0x1ad400c83950b1a 0x6600d80290aea 0xd242ba86830f59))) (q (q (w 0x1eda00cc01b0032 0x16ac23388910486 0x14c43da849f028e 0xbea00dc8a906c2) (w 0x40c059872704ca 0xb4c0c280fd01ea 0x19a448a81e10036 0x1e743da88d70436)) (q (w 0x6e00c83010cda 0xd607e846301e9 0xd2020c467098a 0x83428081fd06c2) (w 0x228c2d5404b8f3a 0x3d4243803480db 0x2ac13984a08153 0x3ea059c35f077a)))) (q (q (q (w 0x3f407a80a90126 0x2b40b480ba816b 0x151c2b8801d0af2 0x82c158835f02be) (w 0x141c33c8053056a 0x17c43ce87bb0ebe 0xbdc4b686bb0602 0x1efc10b82ff064a)) (q (w 0x1c9c249829e815b 0x3f407a81030916 0x9d434d40bb8f3a 0xe1c1a28523083e) (w 0x28ec069c3a101e2 0xb4c05685190426 0xc943e285490f76 0x2b63df821705fe))) (q (q (w 0x107c141834b14f9 0xe840788387068a 0xbdc45887bb0ebe 0xc9428380530f3a) (w 0xd84020867905fe 0x85c17f83250a0e 0x124c39340418f7e 0x140402580f50206)) (q (w 0xfa414f404b8f3a 0x1e7408b81030902 0x11e2029c4670f8a 0xef40af801d04fa) (w 0x1924029835f030a 0x34c4be852f0d36 0x2b402085190096 0x17c42a4879d0f76)))))) (q (q (q (q (q (w 0xc9415585cb0602 0x6c3df821705fe 0x77a020c0190f8a 0xd8415a815f00ce) (w 0xc042f885070cf2 0x1efc10b82ff064a 0x14e03687c48097 0x14c088836103bd)) (q (w 0x146405d815f00ce 0x15243ce82d30096 0xc94180866d0be2 0x6c3df821705fe) (w 0x6402087b90f8a 0x25b405a879c8097 0x1b617f832505ee 0x19c279889f010d))) (q (q (w 0x57c059803f03c2 0x12c03686e9030a 0x85c3df80410f72 0x1d7c18085f10036) (w 0x643e2879d0f76 0x19c25287b68037 0x2a82020c3a50b86 0xe841b785510712)) (q (w 0xcd401380410752 0x13b43dd832709ca 0x1aec01486a10f82 0x126a013c7b905ee) (w 0x3f407a84950102 0x15a41ae404b8f6a 0xdc40f087b701ea 0x1e74288851306c2)))) (q (q (q (w 0x57a036c3010cda 0xcd402589350812 0xea41db80410dda 0x1b428c89d30aa2) (w 0x1e7446b87b9004e 0xa435087c109da 0xbdc35d83010be2 0x102013c0190036)) (q (w 0xea400c879d066a 0x12e120803e8083 0x17c40af80670456 0x2b60d982450602) (w 0x2b407a83710151 0x274c2a88041126a 0xa435087c109da 0x9c00d82f70d76))) (q (q (w 0x25aa020c0190f8a 0x3f407a80fb090e 0x1341c0802a8153 0x50c448833f07ae) (w 0x14c2d584670d2a 0xc0433687c50f76 0x144a015c5190962 0xac169818503c2)) (q (w 0x10428c80a902be 0x1e7446b84ff004e 0x6418085f10f8a 0x2b9c0498034804f) (w 0x3d408187270926 0xbdc4b6879d01fa 0x7f2015c2ff064a 0x186201ac0670086))))) (q (q (q (q (w 0xcd401a81e103ce 0x17c4015815f00ce 0x13b427281b30602 0x1e7410b82f70d76) (w 0x9c10b83270f7e 0x6c3e082f70d76 0x1b200dc0190f8a 0x237c3ce40278a32)) (q (w 0xae17b896d0aea 0x11dc17182dd0b19 0xa342ce889708f6 0x1ad42ba879d0ebe) (w 0xac01380290d8e 0x9e00c801b11ae 0x3d41e6837108c5 0xae01486c701fa))) (q (q (w 0xdb4393817b012d 0xa4363879d0f6e 0xd7c15585cb0cda 0xf1c51e40358602) (w 0xac0af8067006a 0x17c400d80270f72 0x1f02013c0190602 0x6c2ba802714e6)) (q (w 0x9e00c80290d6a 0xeba015c47705b9 0x1e7400d8575004e 0x11200cc03d0032) (w 0x6e29888a506a6 0x170a013c3e7092d 0x77a01ac3690036 0x1061e389e90bea)))) (q (q (q (w 0x18d425b832107a1 0x99c2c240538052 0x24e033815e80db 0x2a618f83850349) (w 0xc2a056c217064d 0xd2440840b384b6 0x1ddc4ed85a4816b 0x15b42b8857307aa)) (q (w 0x88401089348177 0xc8a010c0df037e 0x1aec01040d7883e 0x2a41d0402185ee) (w 0x10941a340a98756 0xf2c04081ec81e7 0x37408a83368103 0x9c40a940f581be))) (q (q (w 0x884154807304f6 0x7c2039c2f71162 0x101c027820902d2 0x37406f81590076) (w 0xa435080a8809f 0x2400782a48153 0xacc2e840ff863a 0xe8200ec01d00ea)) (q (w 0xea454f807588ce 0x1f635585c300fa 0x13240de817911dd 0xc9417b86bb06b2) (w 0x79c39c874b05fe 0xc52081c73f0b26 0x41646b849b011e 0x1432086c4c90175))))))))) (q (q (q (q (q (q (q (q (w 0x25b42b883d514f2 0x9144bc410f85ee 0x79c3978aeb0cf2 0x2724063858c8223) (w 0x31e01e82790aea 0x9e453e80d10621 0x1aec15586231272 0x237a089c2f712da)) (q (w 0x45639f89390e86 0xfa08bc1fb007d 0x70401f408d811a 0x51e132803e8287) (w 0xfa0a5c2250405 0x8dc01f415783f2 0x23e047803e82b3 0xfa0adc235007d))) (q (q (w 0x105c01f416384c6 0x5e62ee803e82cb 0xfa0bdc6b3007d 0x1e4401f417f90c6) (w 0x6364c7803e830b 0xfa0d2c995007d 0x281c01f41b7940a 0x6fe478803e8373)) (q (w 0xfa0e0ca57007d 0x267401f41cb8f0e 0x79653d803e83ab 0x86a0f3c2250efd) (w 0xddc01f41eb844a 0x7c611f803e83df 0xfa006c00d007d 0x1a2401f40f981f2)))) (q (q (q (w 0x7ee21a803e83f3 0xfa101c90b007d 0x29d401f42098cca 0x8361da803e8417) (w 0xfa109c55d007d 0x150c01f4215939e 0x89e2a0803e8437 0xfa05cc0b9007d)) (q (w 0x124401f422b895e 0x896112861a846b 0xfa11bc2e5007d 0x15ac01f40ef81de) (w 0x8fe2db803e8477 0xfa0d5c1ab007d 0x7b401f40998132 0x42e085803e83db))) (q (q (w 0xfa120c261007d 0x298c01f40838106 0x9563b4803e8487 0xfa12dca2d007d) (w 0xd9c01f41c5838a 0x936126803e84bf 0xfa130c607007d 0x1a2c01f40818102)) (q (w 0x1b6036803e84c7 0x67201fc065007d 0x2a413a8257051e 0xc2c059858d060e) (w 0x18d435a841f084a 0x1d2c39c80290876 0x164c3a884ed0e82 0x19627f80190e92))))) (q (q (q (q (w 0x19400c83db0e81 0x2a61a4875480cb 0x6403287410e7e 0x19ec0de81da80cb) (w 0xedc12286ed0406 0x14642a885530752 0x27a0edc4ed0a26 0xaa204fc44b01a2)) (q (w 0x6f425a803b003a 0x3f408d8119013e 0x1aec0ed81e10a7e 0xaac17b86a10c46) (w 0x1f043db82790052 0x643ce875f0f72 0x12a00ec8d700ca 0xa8c0d981bd011e))) (q (q (w 0xaac1ca8623048a 0x19400f809f84f2 0x1940828593003a 0x6cc122804a803b) (w 0x188c4e4801f872a 0x532082c08f0556 0x17940fb872708ce 0x3f415f862d0cda)) (q (w 0x13343db82790896 0xd4298879d0f72 0x3840ca411981fe 0x5b40a38af30432) (w 0x47431e88af036a 0x38607f80350f46 0x39408dc0fd0895 0x38450d818903ee)))) (q (q (q (w 0x14c403687a50f46 0x18d445c80ff006a 0x19a40f08119023a 0x7ac04188a906c2) (w 0xd6032801d11ae 0x29f401f80d10235 0x18d4476803504f2 0x78408c808f023a)) (q (w 0x20c45483610cd2 0x19400e88d703d6 0x2bcc0b986ea803b 0x1e94014843b0736) (w 0xf201ac79d0f5a 0x6c0e5401d803a 0xfe16983e08037 0x109c37681730e15))) (q (q (w 0x2e43db8581153a 0xea41e0406d8f8a 0xcd403e867b0f6e 0x6f425a84e70dda) (w 0x2184014867500da 0x1f141ad84ed12a2 0x7404f87b90f82 0xf403280350032)) (q (w 0x188c4b680c680db 0xa415582f70d6a 0x7403ec79d0f8a 0x13f4287855e8107) (w 0x295401c814302ca 0xa9c068844b023e 0x6bc101804b0366 0xaac20182450c46)))))) (q (q (q (q (q (w 0x20c036801d072a 0x27e032808f034a 0xcd434084cb11dd 0xb541d285c11392) (w 0x91c12586230d76 0xbdc20183cb00fe 0x6f437f83950556 0x1ec43c0880908a2)) (q (w 0x100c0b781ae80ff 0x1fc1a484510dd6 0x7403284ff013e 0x1baa00ec08300da) (w 0x5f438f406582de 0x1d0420182ef05b2 0x74054874107b6 0x1b600c87410e7e))) (q (q (w 0x97403fc1770dd5 0xe5431a811d0f5a 0x6a041c79d0052 0x20c00e401b878e) (w 0x7840e9408380da 0x40401e89c90a7e 0x188c0b880b9011e 0x5dc370409f8556)) (q (w 0x5c4399825d0153 0x7404f83950db2 0xa431a808300da 0x6e036801d0036) (w 0x12a2041c1b30c31 0x27e0b88017081e 0x7404f88d703d5 0x6ba00dc01b00da)))) (q (q (q (w 0x1f404fc40302e2 0x6e00d806d003a 0x1d0200ec1ad0101 0xb7c3a4406d8172) (w 0xf1c0bb822480fb 0x31e00c873e8103 0x44a070c1330895 0x1f43a8841d09da)) (q (w 0x1f600d80190e7e 0x4344534035806a 0x108c0b282d908b2 0x90c07e81250072) (w 0xaa406880e10896 0x2e400581370366 0x25b41558623087a 0x23c13c801b05ee))) (q (q (w 0x3f420c844a8173 0x8dc0f082c70a7e 0x2e600d808f0172 0x4f2070c03500fa) (w 0x4b2072c0fd024a 0x2c225813701a2 0x2e072801b011e 0x9e403e82ab0c46)) (q (w 0x33a072c0e1006a 0x25641e98155034e 0x5fc03080550096 0xaa413081b301d2) (w 0x5b40b780d1006e 0x3f416981af0896 0x784163853f0572 0x172c311808f046e))))) (q (q (q (q (w 0x9e403e801b0556 0xd607280e1006a 0x31c0bb84150dd5 0xde3d6879d006a) (w 0x2e400d80190e9d 0x25b424380bb0992 0x9e401a801b05ee 0x64036404b806e)) (q (w 0x15b400c874280ab 0x1b617b896d0992 0x12c02a80b504f2 0x188c00580370036) (w 0x12c01b82790556 0x12e00c87408017 0xbbc3a3817d01a9 0x172c05c804b0032))) (q (q (w 0x9e400580350556 0x15d41d7400b806e 0x1b405a404b8f8a 0x6c00582790096) (w 0x2c025809f006e 0x2e01b80350036 0x1eb201ac0190229 0xbdc35d839109da)) (q (w 0x188c090800b0036 0x8b2005c00b0556 0x2c01e4037831e 0x23c12a844a8017) (w 0x272453e81b301a2 0x6c15586230f3a 0x12e01e80190e82 0x1aec15589050221)))) (q (q (q (w 0x12c3ce800b05ee 0xf4025c01b0f7e 0xa4c1d683a080ab 0x1c9439085c1071e) (w 0x5cc0b682710dd6 0x2bcc20f84250546 0x83c12d81c30366 0x100c31a8623048a)) (q (w 0x87c01482ab072a 0x1d6c00d800b00aa 0x1e9400c873f0f4e 0x11c102820280db) (w 0x5d438480db052e 0x5dc37582590b72 0xa8c153827b04e2 0x914107825b0366))) (q (q (w 0xaac1ca84030c46 0x1d6c0058055043e 0x6439f801b0f4e 0x91412d404780da) (w 0x6c15183950366 0xaac3118055043e 0xf4005804704f2 0x64081874e808f)) (q (w 0x1b601e80470036 0x1e9c17881bd033d 0x100c2c981210eb6 0x92c12382ab0c46) (w 0x51402a8047072a 0x54c069867880fb 0x17042788025071e 0xe4418680ab04e2))))))) (q (q (q (q (q (q (w 0x1e9c3d5872b0e4a 0x272415382a30eb6 0x2c2a4801b037a 0xbdc35d82ab0c46) (w 0x92c12382ff064a 0x164c03e8529072a 0x15402380290c6a 0x1fc036400b807a)) (q (w 0x5c4054407d8016 0x1144036807d0db2 0x11c00580290c6a 0x5b4124400b80aa) (w 0x2c1a687a515e6 0x15625d8546808f 0x4540238279020a 0x2c17b896d0032))) (q (q (w 0x19412440478036 0x2c3ce87a5055a 0x6408a80470242 0xaac31180290c6a) (w 0x6c00582f712da 0x21dc03480508033 0x2c01a40478556 0x6e17b896d0036)) (q (w 0x6400d800b013d 0x1892005c03d0096 0x1f043df87c5042e 0x6e157800a8033) (w 0x2c4c880af0c9d 0xd415b8852806b 0x7bc10481c500ce 0x12e005811711ae)))) (q (q (q (w 0x79412289d30f81 0x8ec02580051322 0x235c1048519022e 0xaac35088770016) (w 0x18d4109404b8052 0x12e025800b0052 0x2c1b888d704fd 0xea406b836e80a3)) (q (w 0xd8419a8023073e 0x7f419380f309da 0x1eec3e087b9042e 0x218401486a10f7e) (w 0x1aa032c35b10e6 0xbe435184930d72 0x7d437c40698016 0xea41cf826306c2))) (q (q (w 0xa7c23383a10bae 0x234419881b1090a 0x1b600580290cea 0xe9c0d88459053d) (w 0x160c19e808d0436 0x4ec512806b00ae 0x2c0ab81490586 0xe0417383f080fb)) (q (w 0x19e418382eb0a1a 0x1ccc40680a50a56 0x218401486350ef2 0x8c58b407f86b6) (w 0x24f4362802109c6 0x1d243f887f509da 0xccc19f807f00da 0x1a403e88d10662))))) (q (q (q (q (w 0x218401486b50d42 0x5242c9835b10e6 0x2c02581e100ca 0x195403380c48047) (w 0x3cc1bf833703a6 0x85c39383270042 0x1d7c3e087410f72 0x218415588770f7e)) (q (w 0xa431a813f06b6 0x8c32d80698016 0x15a011c00b0096 0xcd41d38819011a) (w 0x1324286887106c2 0x55c0f0835b10c2 0xc241a8406d8016 0x23e01486b51022))) (q (q (w 0x14ac176851f15bd 0x107c2128679096e 0x1fdc40a80a5060e 0x194047806d087e) (w 0xd6c43080290c6a 0x27433c406d83c2 0x27e18381cc813b 0x214c11581b306fd)) (q (w 0x18d404f82d30592 0x23c1ad88610052 0x2c011804b00da 0x2a409f87c08153) (w 0x12c03680290c6a 0x1d52011c00b0046 0x2743fa404b8706 0x276140800a80db)))) (q (q (q (w 0x2a054c2f50015 0x45c00540ab85e6 0x2d609d800a815f 0x2a05cc12f0015) (w 0x4d400540bb8272 0x31e162800a818b 0x2a067c1230015 0x49c00540d38262)) (q (w 0x35e164800a81ab 0x2a06dc2cd0015 0xb2c00540e1859e 0x3ce17c800a81cb) (w 0x2a07fc2d10015 0x55c00541018292 0x416160800a8207 0x2a086c2c30015))) (q (q (w 0x214c00541118f96 0x4560c6800a8227 0x2a08bc1b70015 0x73c0054119941e) (w 0x47651a800a8237 0x26f208fca610015 0x284400541218036 0x49600d8a968247)) (q (w 0xbc2093c1e50015 0x231c005412d8036 0x4c6352800a825f 0x2a099c13f0015) (w 0xa4400541359586 0x4e64dd800a826f 0x2a07cc0f90015 0x7ec005413b83f2)))))) (q (q (q (q (q (w 0x4fe2a2800a827b 0x2a0a1c61f0015 0x824005412b8256 0x526105800a828b) (w 0x2a0a6c20d0015 0x7fc005415583e6 0x5960d8800a82af 0x2a0b6cb470015)) (q (w 0x854005416f8afa 0x5fe315800a82eb 0x2a0c4c9910015 0x3bc00541298252) (w 0x63611d800a81df 0x2a0cac1ab0015 0x42c00541a58b8e 0x6ae120800a8217))) (q (q (w 0x2a0d6c3ef0015 0x71400541af9032 0x2e108800a8363 0x3200dc01b009d) (w 0x13e08d800d82f2 0x11a2011c0230079 0x2a4008816d028e 0x13e412f411b8356)) (q (w 0x440b6842d0786 0x2ae08581ab0156 0x1b4407884270141 0x4d414e83e51486) (w 0x42c08d82d30156 0x1d2050c02301ca 0xf7c1d284610752 0x51c1134075867a)))) (q (q (q (w 0xdac03a83328157 0x1d60468183069e 0x1ee2050c0230142 0xb4c050811b8806) (w 0x9a41af40a181ca 0xea41b78079083a 0xcf419983a507be 0x2340c1808d0436)) (q (w 0x27bc08d41358046 0x1c4d781350f72 0x6ac04680ab0306 0x2d402b80078046) (w 0x3f408680b90206 0xe5c0f640a18142 0x8d41fe841b073a 0x2fc04e81230222))) (q (q (w 0x40c011810b126e 0x31c03a80a1020a 0x43a03ac0230142 0x78403a87f5127a) (w 0x284063826d015e 0xe6412f4075807a 0x44006846503e2 0x69407f80bf046a)) (q (w 0xc4a008c1ab0312 0x340dc8a0b00ce 0x68a050c147048a 0x6ac05080a9026a) (w 0x2d400180b901fa 0x8c03a8011024e 0x662055c2d30236 0x2d405580d7000e))))) (q (q (q (q (w 0x4407e80b90006 0x1c62003c0750046 0xe4c065802f0122 0x106c214841d014e) (w 0x9b41ce85cf016e 0x19c0c382d301e6 0x4f428b81a50312 0x2bc4f5800b0276)) (q (w 0xfd4072401191ae 0x1aa011c2ab0c7e 0x1d6082802f813a 0x78403281010046) (w 0x24608580070022 0x8fc053c0390971 0x45404880ab811a 0x42a048c0070022))) (q (q (w 0x39419e8101005e 0x78403283e105a6 0x2440ad84b9048a 0xbe08a80070022) (w 0xbc06d80f300d1 0x1bfa008c0070022 0x42a017c9fd128a 0x58c19e8437013a)) (q (w 0xbc0c381850972 0x2bf41cd82a30366 0xc1c16980e504da 0x188c31f808f00ca) (w 0x25b401486c70556 0x40c080800705ee 0x440c681e100da 0xe1c1ab406991ae)))) (q (q (q (w 0xf04138858d083e 0x2bf421f80a5102a 0x1ad43bc87eb14d6 0x25b41ad88730052) (w 0x18fc047830705ee 0x9b4072406d8556 0x61c04182a28123 0xe6c070802f04da)) (q (w 0x18fc183806d05a6 0xa436382ab0c46 0xbe46b818d011e 0x643e285050091) (w 0x21cc01780650f6e 0x235c0c6835b011e 0x6456c86c48033 0x36a00cc0290d6a))) (q (q (w 0x1a400c402f85a6 0x1da008c0070022 0x7dc1af804d01ba 0x8426d85d710fe) (w 0x1d7c3a086b10e4e 0x19d415588770f6e 0xc1c180866d0052 0x18fc2c982d301e6)) (q (w 0xcf425c40198556 0x46008803c8043 0x6431f83070f81 0x289200cc2d30556) (w 0x1ad408681010792 0x2aa026c0af0052 0x1fc1ca812b048a 0x2bc0f080ef009a)))))))) (q (q (q (q (q (q (w 0x78400380650b26 0x12e2026c0af0022 0x57c03384c9163e 0xd6c43082ab10ee) (w 0x1de3a1832a80d3 0x1a603b80ef00d1 0x134047806500da 0x440f080fd000e)) (q (w 0x98a026c03d015e 0x68c0d380390146 0x35c08981390456 0x63407780190292) (w 0x564053403991ae 0x4e408b822b0346 0x3bc00c80d70226 0x1a403687c08033))) (q (q (w 0x1c01c8019011e 0xf4026801101fa 0x130414280d68033 0xfcc002833d025e) (w 0x2bc29b81b102aa 0xe5420489348073 0xe425c87b9066a 0x2184068815f00ce)) (q (w 0xd6c187835f10ee 0x1d2407e80070556 0x8e4362403981de 0xe43fd80290d6a) (w 0x4600c87f70022 0x58407e80670015 0xe640ec401982ba 0x53409f8a69001a)))) (q (q (q (w 0xe605786690a62 0x166c2c6847b0055 0xbb417489091076 0x4a44c186370c72) (w 0x1d9c3f787b70aea 0x106c1ce800a8057 0x8040fb83d501fa 0x173c214404d86c2)) (q (w 0x4f40d28189073a 0x17ca032c0af0016 0x230c0df8067067a 0x19407e80d502be) (w 0x1c741f9804d12a6 0x22e400c80d101b2 0x1f1409486351056 0x132032c0af0a66))) (q (q (w 0x21dc45c801901a2 0x166c20e86cf0d8e 0x1942ba846d07f2 0x144c28b85190056) (w 0x6ac01c80ef11ae 0x1c008803d015e 0x1d0431f824c8033 0x1d0c28c859b0d9e)) (q (w 0x1d5405788d70a26 0x28e401e81ab0072 0x440d580390032 0x11c416e4019800e) (w 0x20ec2cd858d08e6 0x18e417682e91212 0x1ee409489830c6e 0x235c28985750a32))))) (q (q (q (q (w 0x6ac01c87fb0ed6 0x6401e80af0fc6 0xa6a00cc0070022 0xb4c0f0802b812a) (w 0x18fc25582450266 0x1fa43db82ab072a 0xe8407986b08073 0x175402283a90946)) (q (w 0x7f433c83610a32 0xac05840458f7e 0x12ac000824505a6 0x60f08045072a) (w 0x2a426d80930019 0x38c016402b8b26 0xa54385815903ae 0x51c1b1822b05fa))) (q (q (w 0x4e41508113026e 0xac08b80db01ae 0x7407782ab10ee 0x604099402d8356) (w 0x601c8001005a 0x91409988fb0535 0xe5431f887305a6 0x24e4155835b0806)) (q (w 0x1c000874f0e82 0x601e80110032 0x78428c86790079 0x18fc12281330536) (w 0x46c155839505a6 0x6400087b90fea 0xb841d040018022 0x1c841be877b065e)))) (q (q (q (w 0xe5418384c90aea 0x1fa43f787b70de2 0xaac31f87670fca 0xd6c43080290d6a) (w 0x148428f819a805b 0x14ac1388425083e 0x1543e285810cf2 0x1eec3af87bf042e)) (q (w 0x4b201cc35b10c2 0x15d4147845d0f02 0x7242c6806709ae 0x283452884eb03aa) (w 0xc1c122820f008b 0x18fc0f08039072a 0xb401486b50556 0x482026c1ab003a))) (q (q (w 0x9c402480470a42 0x1f1437680390a56 0x1eec3df821700aa 0x4cc016835b10c2) (w 0x74155863f009a 0x6ac0f88a0c803b 0xa4c0ee8740805b 0x147c295832f083e)) (q (w 0x1d0c49c85af0b36 0x1d3c3a38a390eaa 0x1b1c43087390e96 0xd6c00e86750d6a) (w 0x6400080110052 0xf200ec03d000e 0xe541768245008a 0x1fec3f181ab0236)))))) (q (q (q (w 0x1d2401486b50f72 0x640038001003a 0x1d52000c1ad0022 0x47c16983bb0442) (w 0xe9420d806701a2 0x119c03d848f0672 0x6bc0b680fb091a 0x1e085800107ca)) (q (w 0x173c20180fb00a9 0x4e407f82d304da 0x1440008007034a 0x71c03d8460800f) (w 0x1c046833d074a 0x69402740078002 0x1e003803c8023 0x662d180ed098d))) (w 0x63411a81f11581 0x5140d283990032 0x2c09e813b0a2e 0x5c8d7015e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033974830),(1,14698111115),(3,986394981626495022),(5,129207717019694),(6,810742502336348206),(8,93468824289326),(10,107212048482320),(11,524335),(12,76473302905785855078129853),(13,3910921431502689624087),(15,78069688025127),(16,1053962169102712967),(17,11946639425),(19,9335065929974675996866),(20,413),(21,5801395601432347566082566142672927),(22,9298244509314483306542),(23,11409768509),(24,15101091952),(25,2515303549404298113320173177192482),(26,86444468707080061974528014),(27,1360219033223684131),(29,3154460686),(30,114),(31,12684107824),(32,1135039612953829518),(33,13288718411),(37,76168156324825016960368670),(40,15772377134),(41,309515235365123851912655028239),(43,94018043199622),(45,1053962173532438726),(46,13557612559),(49,132505983885488),(53,9335133493863080427692),(57,2332742053813228848118197135859734),(58,76473413581721406524448915),(60,9298167906338033238046),(62,76473413581743396689764398),(64,9335137998014946467887),(66,62129386946608),(67,63229100097574),(68,131952066846832),(70,9597673518),(71,1135039063197114474),(72,12617728051),(75,123705258926103),(76,1085497817961938990),(77,911200040096166688525549699102),(79,11807051246237310148668),(80,596741507128358065512420589594),(82,1080992561147805795),(84,16980091061),(86,13208949749337186418752),(87,15771983918),(89,175929444278313),(90,14698111123),(93,14698143899),(94,10671571079),(97,131948912058415),(98,10671579275),(100,131951059542063),(102,916183835901705955752220098610),(103,10671595675),(105,10671579283),(107,12617924778),(109,12617859226),(112,103366039781530),(114,12617924762),(115,1612351896101412911),(118,129207717535947),(119,1138734),(120,6510313560),(122,2656650920881496973322),(123,132506923573468),(124,71032730812568864195575854),(127,11946770586),(128,11611234350),(129,11476754478),(130,12685041835),(131,8855450541172038983792),(132,385046),(133,873792345753042990),(134,12684976283),(140,87421577379904),(142,120960977617053),(146,91284894117780385517895718),(147,8080547699380926505006),(152,87421577379868),(156,12617941162),(160,981871590655615111),(161,139099630723229),(162,129758144512046),(163,132503030800430),(165,1053936882281431087),(168,131956496031856),(169,264949393471234821048244518918),(171,129203287834763),(173,97318255845422),(175,157232243359758),(178,131957302051020),(180,1823976541990764550),(183,120410617757855),(186,129204428587054),(188,93469830922286),(189,93468018917422),(191,846764151456030862),(195,9731956782),(196,11409768594),(197,80273610948643),(198,1135039063265132590),(202,16979959854),(203,873792345753075846),(204,873796743799586950),(206,14905419600110310195234),(207,170432020258854),(208,873793445264703622),(209,873797843311214726),(210,12148097178),(212,1085491220020035778),(213,16174653486),(214,1302574),(216,129202146820142),(221,1053958324973297819),(224,80273945772062),(227,1013430326843195534),(232,8892389116998886039746),(239,132506252296334),(243,1053936882281472047),(251,1558296054712582170),(259,193520556802128),(267,128650578780224),(270,8892384613948544532648),(272,2080555022),(273,8389550168),(278,11142914320168420458531),(281,166029410197518),(286,132506722246705),(311,72846525442438368597770445),(322,139102986330258),(341,432),(350,1080950781651681310),(355,1053962172861079694),(375,131951999713310),(379,420),(384,428),(385,63229099819046),(400,14942074387581001416719),(407,1693550280258109513),(409,116561924391106),(421,1751918948825358346),(424,206716575572072),(429,424),(431,2080587798),(434,247603725516224686324409622538),(444,1053962173263995018),(447,1612351896101412902),(453,13758939278),(458,532528),(464,6510313552),(476,1085496167688249552),(480,68725987041360),(487,9298244509318241820880),(497,3221610538),(499,1139534415615557826),(513,532540),(515,3221610510),(519,7583834159),(528,132506252443864),(536,16913399896),(547,9298167939323382202428),(552,4362461201),(553,128647558594598),(555,14832787611),(559,132505379938498),(587,1013430876934668482),(588,139104395993293),(591,1139543212648005808),(604,1053962172860842122),(618,9298240006267967348906),(634,117269494144196338226946082),(637,123708615418001),(641,1288055334031802385),(646,58830449360938),(658,8389140509),(661,24025776169),(677,122105197422654854925770786),(701,1666400589322141749),(706,132506990280849),(745,128657693171867),(760,3514655),(768,11031603344631304355874),(785,3547447),(786,13356005721448725102666),(793,80273610948709),(797,111225787599529898595065903),(799,3547457),(801,8043631664640953671707),(812,9298167939323516395550),(814,1008892086827352125),(815,5756032738067560767504),(820,1139543212648317098),(822,3514715),(825,1053922586415644778),(834,166029410254862),(839,1080943079768596527),(861,3449191),(865,9298244509316631068872),(874,9596952618),(950,87421510402187),(955,9335151511563212128460),(1038,131951059410991),(1050,1080987066072694873),(1072,3481959),(1081,3481963),(1083,3547423),(1085,166029477404714),(1088,175929444278319),(1090,8855419025868775497821),(1108,1139543212648317130),(1111,3514721),(1112,3449143),(1121,1134987379708313724),(1130,3481903),(1131,227),(1134,13557227662),(1136,132506923581645),(1143,196819158614063),(1154,3547439),(1171,1135011021960085660),(1179,873796744135131270),(1180,1053929181941620766),(1193,1135030266030686301),(1199,132506990485703),(1206,3449203),(1213,13959807111),(1231,129207784661162),(1240,1135037413930401964),(1263,139104395690157),(1298,9335151511563211866284),(1311,1053962173062168714),(1326,8043492070650799120522),(1346,67707889381477186628796509),(1351,1441214007528095791),(1362,1067482318263115918),(1393,111063962624015),(1397,1612351895698735151),(1402,1085496167688175814),(1437,1704131)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x16ac20281050181 0x125c19681650eee 0xf9c2098419081a 0x760818a3f058e) (w 0x164c07280230c85 0x19c0c382ef02be 0x2c18085f1003a 0x2c03a80070002)) (q (w 0xf9a00ec0010202 0x12640d4805b0672 0xcf41634023878e 0x740858039811a) (w 0x4003800b0046 0x116025874e803b 0x18d407282d3013d 0xdfa023c00b0052))) (q (q (w 0x2b2024c35b10c2 0xb1c19a8049003e 0x7e047835b10c2 0x10c420e84ed0199) (w 0x11c1368937011e 0x74081810b02a2 0xbdc4b6835b10c2 0x2c01c80010016)) (q (w 0x26c201cc001000e 0x1040ad856104de 0x1c0058039078e 0x7600e81010002) (w 0xb4c183802b0f6d 0x27a015c19501b6 0xbe0148635005e 0xb4c0c3802b0579)))) (q (q (q (w 0x7401780db0022 0xc042f880290c6a 0x4600380010016 0xae000800b0045) (w 0x107411183950f89 0xf1c10e83cf0842 0xb60168245028e 0x2c00e80110056)) (q (w 0x1e01e80070002 0x106a005c0af00f9 0x25c219833d038e 0x1d42008c35f01a2) (w 0x2c008801d808a 0x405a810b011a 0x2bc0f0800701fa 0x28fc20680268017))) (q (q (w 0x9e08180af0972 0x19c0c3815f05dd 0x1ac2c180270057 0x40407e8001144a) (w 0xc042f88007021a 0x41a013c00b015e 0x19c25c833d003e 0x40c07e800102be)) (q (w 0x7405783010be2 0x784003800b004e 0x2344bd400b815e 0x56c03186c2803b) (w 0xee402083390842 0x42c05a802315ea 0x400583c7003a 0x702005c007015e))))) (q (q (q (q (w 0x17c4006806702be 0x1c05a80fd0602 0x121c14280d70152 0x2c05a8001032a) (w 0x440bd400d800e 0xc042f8815f00ce 0x1d44276809a8023 0x4601486a10022)) (q (w 0x104050808d0345 0x49c12280110356 0x2d400180fd0002 0x34003800b00a2) (w 0x5040be826a8007 0x360d8817902ea 0x64263849d01f1 0x654076800d0732))) (q (q (w 0x235c0a28517031a 0xe7452e841a801b 0x3dc0bd8457029e 0xf1c04c801d03a2) (w 0x428b8145001a 0x5ea006c0ef11ae 0x17c401580ef0042 0x8c00040118602)) (q (w 0x40068011005a 0xc005800701fa 0xb4c0484001807a 0x60d680008007) (w 0x1e3fd865d088d 0x2e110801b02bd 0x1efa006c0170001 0x1804092401181ce)))) (q (q (q (w 0xa8c13d83208033 0x6e3ba87fd0a96 0xc0c28683350085 0x21ec033801b0992) (w 0x67c1ad88d50076 0x54a00dc2f71162 0x37c125808709a6 0x884203800b01ba)) (q (w 0x22c40cf83010be2 0xe5200ec18f05ee 0x6c00e801f8452 0x1c41a584f48037) (w 0xe54005819f054e 0x17c43c088090f8a 0x6f417b88b10602 0x17c4119800a803b))) (q (q (w 0x2e1ad88d50602 0x5c18380030545 0x18d417b88b1037a 0x1ca001c0010052) (w 0xcc0f481e306ca 0x204426483030a56 0xd6c43087811012 0xbdc45881bd033e)) (q (w 0x14ac269819c8043 0x78c2648aeb02d2 0x2c06e80df03d2 0x235411082330076) (w 0x6f40cf835b10c2 0x3d2011c2f71162 0x9e10b8453065e 0x9c02984d30b19)))))) (q (q (q (q (q (w 0x218401486b501ba 0x1c42ba81bd06b6 0xa9c15181910046 0x6f417b88b10042) (w 0x8e1a180f48043 0x9e1ad88d5045d 0xae2c283cb1549 0x4e2016c6030249)) (q (w 0x1bd4029402f89aa 0x14a01cc06f0dca 0xcd4477819309a2 0x5c01c83cb074a) (w 0x13fc0058067003a 0xd7c06e835b10c2 0x2e00180fd0002 0x7dc23381a90cb1))) (q (q (w 0x145c4cf83610e8e 0x235c470800301fa 0x19c01586e28073 0xf8c01d8245049e) (w 0x19b4000803903c2 0x2e00587410602 0xc8417682510059 0x3401b84030186)) (q (w 0xd6c46a84ff003a 0x17c40af835f01ba 0x40de80fd0602 0x6200ec00b0006) (w 0x2a3c12880b305da 0x1d043a881bd033e 0x7439c874b0eaa 0x2354014863509fe)))) (q (q (q (w 0x2c17b88b106b6 0x19c013400b8002 0x117c4af83a50033 0xe3420082450666) (w 0x4342d585a7093e 0x19a429888a903c2 0x30a00ec8d70002 0x2c00e8017081e)) (q (w 0x3d2005c0030002 0x9e575830309de 0x294477802309c9 0x6f41ad88610ef2) (w 0x400580208047 0x15b413d81528043 0x15ec01d85750a56 0xd6c43082f712da))) (q (q (w 0xde408e80788057 0xf1c02f85d30376 0x94153402d8752 0xbdc3a588b10056) (w 0xe92015c1bd0606 0x19c1d3838b005a 0xcd43aa89390056 0xae0de874f0606)) (q (w 0x18ec203836115c5 0xac3a882510c4a 0x6f418183350e82 0x843a789390eaa) (w 0x21cc01486a10006 0x86000800b06b6 0x1efa015c0330605 0x1b9200dc1bd0036))))) (q (q (q (q (w 0xd0c1d280f50796 0x6c5758303066a 0x6e0de835b10c2 0xb60c7822d0ebd) (w 0x1efa013c1bd004d 0x8c01680271102 0x57c03380710036 0x18d407e835f0a06)) (q (w 0xaac43b89050052 0x6e00082f70d76 0x7e0de801f0055 0xa9c13d802502d1) (w 0x7c118854b0546 0xaac3118905033e 0x6f4181802b03d2 0x1d2c3a78741003f))) (q (q (w 0x842c9801b0e72 0x2e00580010006 0x6200dc1970311 0x6606d817f03c2) (w 0x8602b819901c1 0x1db4011c0d10211 0x2241288018804b 0x100c16980250042)) (q (w 0x2f4006800b0002 0x5cc41a400d8016 0x1fdc44280c901e2 0x2ec0678017081e) (w 0x360058001001a 0x8600581570035 0x6c02c802302d5 0x6e00580010312)))) (q (q (q (w 0x407586d502d5 0x2c002818903c2 0x6601f8018800b 0x79c3b6806111b9) (w 0xb4c4ef80db0296 0x19ca011c017060e 0x149400f88c3003a 0x4c408c86330316)) (q (w 0x34c062800d0002 0x1a00fc00b0006 0x22bc00e8953040e 0xe9418083790752) (w 0x22c19e838b074e 0x2ec06780c5003e 0xe006800b0006 0x5c040868f0031))) (q (q (w 0x2c00181770002 0xbc29a8926800f 0x69407f81390a26 0x340f08684801b) (w 0x41558905000e 0x3a40b5806711ae 0xc0b880210016 0x5dc00540078016)) (q (w 0x197c37f400d8006 0xd443e2401d8806 0x76228801c803f 0x22440e80190021) (w 0xaac31f81770046 0x101a00cc2f70d76 0x442758089047a 0x1aec00c801d003e))))))) (q (q (q (q (w 0x19c01482f70d6a 0x4074816b02e2 0x2c0018177000e 0x35a002c0050036) (w 0x6840cb81a3060a 0x34c06780c50332 0x5a003c00b000a 0x5dc008c81d072a)) (q (w 0x2c00180010102 0x40068010802f 0x59c1bc81de8003 0x2ec06280030932) (w 0x5c000800b000a 0x1c045897a800b 0x41e380050016 0x24000c03d0006))) (q (q (w 0x1618d80008007 0x2003c3170001 0x4c0004009801e 0x3618c80008017) (w 0x24001800b00ad 0xc042f88034801f 0x46004800f0016 0x50c3f040138006)) (q (w 0x1740094017950a 0xe82009c00d000e 0x5bc3e483c1002e 0xc004800f0f9a) (w 0x3400280010016 0x141d48b3a800b 0x2b8c04240058002 0x13b400a8253080e)))) (q (w 0x4c002803109f6 0xc000800d000e 0x1c1d34001835a 0x40088067001a) (w 0x6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h28 h31 h51 h55 h60 h61 h64 h80 h95 h96 h103 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have good : Claims4 f s2577915 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1070,(R u98 Z2160 98),Z3517⟩,⟨(R u103 Z336 103),Z1267,Z2354,Z3774⟩,⟨Z620,(R Z1549 u96 96),Z2706,Z3918⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 Z1911 34),Z2990,Z4015⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1115 82),Z2236,Z3578⟩,⟨(R u80 Z387 80),Z1337,Z2375,Z3826⟩,⟨Z646,(R u34 (R Z1729 u2 2) 34),Z2762,Z3942⟩,⟨(R u82 Z902 82),(R (R u103 Z2006 103) u111 111),(R (R Z3201 u61 61) u64 64),Z4052⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1180 u95 95) u119 119),Z2280,Z3620⟩,⟨Z455,Z1478,(R u80 Z2474 80),Z3864⟩,⟨Z666,(R u34 Z1801 34),Z2800,(R Z3966 u96 96)⟩,⟨Z949,(R u103 Z2042 103),Z3328,(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨(R Z534 u43 43),Z1508,(R u51 Z2598 51),Z3896⟩,⟨(R (R Z749 u16 16) u31 31),Z1852,(R (R Z2909 u119 119) u128 128),(R Z3988 u96 96)⟩,⟨Z1023,(R u107 Z2094 107),Z3437,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1077 18),(R u107 Z2198 107),Z3538⟩,⟨Z343,(R u18 Z1293 18),Z2359,Z3789⟩,⟨Z626,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1922 34),(R u60 Z3085 60),Z4020⟩⟩,⟨⟨(R u65 Z115 65),Z1132,(R u60 Z2243 60),Z3593⟩,⟨(R u1 Z414 1),(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 Z2385 63),Z3832⟩,⟨Z651,(R u98 Z1736 98),Z2774,Z3948⟩,⟨(R u82 Z909 82),Z2011,(R (R Z3226 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R u1 Z205 1),Z1185,Z2294,Z3637⟩,⟨Z486,(R (R Z1495 u95 95) u125 125),(R u51 Z2499 51),Z3874⟩,⟨(R Z694 u16 16),(R u34 Z1812 34),Z2859,Z3972⟩,⟨Z970,(R u103 Z2046 103),Z3337,Z4084⟩⟩,⟨⟨Z302,(R Z1229 u96 96),Z2330,Z3733⟩,⟨(R u107 Z551 107),Z1513,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3900⟩,⟨(R u80 Z755 80),(R Z1875 u39 39),Z2932,Z3998⟩,⟨Z1039,Z2117,Z3452,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),(R u123 (R u107 Z2206 107) 123),Z3546⟩,⟨Z347,(R u82 Z1316 82),Z2364,Z3805⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3931⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4026⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1154 u31 31) u55 55),(R u107 Z2254 107),Z3602⟩,⟨(R u1 Z426 1),Z1452,Z2435,Z3849⟩,⟨Z656,(R u98 Z1742 98),Z2781,Z3956⟩,⟨(R u82 (R Z916 u66 66) 82),Z2028,Z3318,Z4064⟩⟩,⟨⟨(R u1 Z212 1),Z1191,(R Z2301 u61 61),Z3644⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨(R u80 Z710 80),(R u98 Z1827 98),(R (R Z2880 u55 55) u64 64),Z3977⟩,⟨(R u82 Z997 82),Z2057,Z3384,Z4089⟩⟩,⟨⟨Z314,(R u27 Z1239 27),Z2335,Z3752⟩,⟨Z567,Z1525,(R u60 (R u51 Z2655 51) 60),Z3908⟩,⟨(R u80 Z807 80),(R u103 Z1892 103),(R (R Z2938 u59 59) u61 61),Z4003⟩,⟨Z1048,(R u34 Z2131 34),Z3465,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1103 82),(R u123 (R u107 Z2216 107) 123),Z3572⟩,⟨Z376,(R u82 Z1325 82),Z2369,Z3813⟩,⟨Z637,(R u98 (R u65 Z1692 65) 98),Z2753,Z3936⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1988 103),Z3197,(R Z4031 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1167,Z2267,Z3616⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),(R (R Z2458 u16 16) u64 64),Z3860⟩,⟨Z660,(R u107 (R u103 Z1777 103) 107),Z2788,Z3961⟩,⟨(R u51 (R u27 Z926 27) 51),(R Z2034 u39 39),Z3323,(R Z4070 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1199,Z2311,Z3665⟩,⟨(R u27 Z518 27),Z1503,(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨Z735,(R u98 Z1837 98),Z2898,Z3982⟩,⟨(R u82 Z1009 82),Z2074,Z3412,Z4095⟩⟩,⟨⟨(R u103 Z330 103),(R u27 Z1248 27),Z2342,Z3760⟩,⟨(R u80 Z596 80),Z1536,Z2692,Z3913⟩,⟨(R u80 Z814 80),Z1903,(R u60 Z2969 60),Z4009⟩,⟨Z1063,(R u98 Z2148 98),Z3491,(R Z4138 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1072,(R u98 Z2161 98),Z3524⟩,⟨Z340,(R (R Z1283 u91 91) u121 121),Z2356,Z3784⟩,⟨Z621,(R Z1550 u96 96),Z2707,Z3919⟩,⟨(R u80 Z825 80),(R u34 Z1912 34),Z3010,Z4016⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1120 82),(R u60 Z2239 60),Z3579⟩,⟨(R u80 Z399 80),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2377,Z3828⟩,⟨Z647,(R u98 Z1731 98),Z2763,Z3943⟩,⟨(R u82 Z903 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3223,Z4055⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1181 u95 95) u119 119),Z2281,Z3632⟩,⟨Z460,Z1481,(R u80 Z2476 80),Z3866⟩,⟨Z669,(R u34 Z1802 34),Z2802,Z3967⟩,⟨(R (R Z965 u91 91) u115 115),(R u103 Z2043 103),Z3331,(R (R Z4076 u96 96) u121 121)⟩⟩,⟨⟨Z249,Z1214,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨(R u107 Z542 107),Z1509,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3897⟩,⟨(R Z750 u31 31),Z1862,(R (R Z2910 u119 119) u128 128),Z3990⟩,⟨Z1027,Z2097,Z3439,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),(R u123 (R u107 Z2199 107) 123),Z3539⟩,⟨(R u103 Z344 103),(R u18 Z1297 18),Z2361,Z3792⟩,⟨Z627,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),(R Z3925 u96 96)⟩,⟨Z830,(R u98 Z1932 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4021⟩⟩,⟨⟨(R u65 Z116 65),Z1135,(R Z2245 u43 43),Z3594⟩,⟨(R u1 Z420 1),(R (R (R Z1443 u91 91) u96 96) u124 124),(R u63 Z2392 63),Z3833⟩,⟨Z652,(R u98 Z1737 98),Z2776,Z3951⟩,⟨(R u82 Z910 82),Z2025,(R (R Z3227 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u1 Z206 1),Z1187,(R Z2297 u61 61),Z3639⟩,⟨Z492,(R (R Z1496 u95 95) u125 125),Z2513,Z3875⟩,⟨(R Z695 u16 16),(R u34 Z1813 34),Z2871,Z3973⟩,⟨(R u18 Z971 18),(R u103 Z2047 103),Z3339,Z4085⟩⟩,⟨⟨Z303,(R Z1234 u96 96),Z2331,Z3735⟩,⟨(R u107 Z556 107),Z1514,Z2647,Z3902⟩,⟨(R (R Z776 u95 95) u111 111),(R u103 Z1880 103),(R (R Z2933 u59 59) u61 61),Z3999⟩,⟨Z1043,(R u34 Z2119 34),Z3460,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4162 u121 121),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1094 18),(R u123 (R u107 Z2210 107) 123),Z3553⟩,⟨Z353,(R u82 Z1319 82),Z2365,Z3806⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),Z3177,Z4027⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1155 u31 31) u55 55),(R u107 Z2256 107),Z3613⟩,⟨(R u65 Z437 65),Z1453,Z2436,Z3854⟩,⟨Z657,(R u98 (R Z1745 u66 66) 98),Z2782,Z3957⟩,⟨Z917,Z2029,Z3319,(R Z4065 u96 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1192,(R Z2302 u61 61),Z3647⟩,⟨Z513,Z1500,(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨(R u80 Z713 80),(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64),(R Z3978 u121 121)⟩,⟨(R u82 Z999 82),Z2063,Z3385,Z4090⟩⟩,⟨⟨Z317,Z1242,Z2337,Z3756⟩,⟨(R (R Z588 u16 16) u28 28),Z1532,(R u60 (R u51 Z2656 51) 60),Z3909⟩,⟨(R u80 Z808 80),(R u103 Z1893 103),Z2965,Z4004⟩,⟨Z1051,(R u34 Z2134 34),Z3467,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1107 82),(R (R u107 Z2218 107) u111 111),Z3574⟩,⟨(R Z377 u16 16),(R u82 Z1329 82),Z2370,Z3816⟩,⟨Z638,(R u98 (R u65 Z1694 65) 98),Z2755,(R Z3937 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1991 103),(R (R Z3198 u61 61) u64 64),Z4033⟩⟩,⟨⟨Z139,(R Z1176 u95 95),(R Z2275 u124 124),Z3617⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),(R (R Z2459 u16 16) u64 64),Z3861⟩,⟨Z663,(R u103 Z1779 103),Z2789,Z3962⟩,⟨(R u27 Z934 27),(R u103 Z2039 103),Z3324,(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1200,Z2320,Z3690⟩,⟨(R u27 Z520 27),Z1504,(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1838 98),Z2901,Z3985⟩,⟨(R u82 Z1011 82),Z2083,Z3417,Z4096⟩⟩,⟨⟨Z331,(R u27 Z1251 27),Z2343,Z3762⟩,⟨Z615,Z1545,(R (R Z2695 u115 115) u124 124),Z3914⟩,⟨(R u80 Z816 80),Z1905,Z2972,Z4010⟩,⟨Z1064,(R u98 Z2151 98),Z3493,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4147 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1074,(R u98 Z2163 98),Z3527⟩,⟨(R u103 Z341 103),(R (R Z1285 u91 91) u121 121),Z2357,Z3786⟩,⟨Z622,(R Z1552 u96 96),Z2710,Z3920⟩,⟨(R (R u80 Z826 80) u96 96),(R u34 Z1916 34),(R (R Z3013 u121 121) u124 124),Z4018⟩⟩,⟨⟨(R u1 Z103 1),Z1129,(R u60 Z2240 60),Z3589⟩,⟨Z406,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2380,Z3829⟩,⟨Z648,(R u98 Z1732 98),Z2767,Z3945⟩,⟨(R u82 Z906 82),(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4056⟩⟩,⟨⟨(R Z193 u66 66),Z1182,Z2285,Z3633⟩,⟨Z471,Z1490,(R u80 Z2479 80),Z3868⟩,⟨Z671,(R u34 Z1810 34),Z2804,Z3968⟩,⟨(R (R Z967 u91 91) u115 115),(R u103 Z2044 103),Z3333,(R Z4078 u96 96)⟩⟩,⟨⟨Z261,Z1215,(R (R Z2328 u111 111) u125 125),Z3729⟩,⟨(R u107 Z545 107),Z1510,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3898⟩,⟨(R u80 Z751 80),Z1872,Z2921,Z3992⟩,⟨Z1032,(R u107 Z2103 107),Z3445,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),(R u123 (R u107 Z2204 107) 123),Z3540⟩,⟨(R u103 Z345 103),(R u18 Z1305 18),Z2362,Z3801⟩,⟨Z628,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2726 u55 55) u61 61),Z3927⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4024⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1151 u31 31) u55 55),(R u107 Z2250 107),Z3595⟩,⟨(R u1 Z421 1),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u63 Z2398 63),Z3835⟩,⟨Z653,(R u98 Z1739 98),Z2778,Z3952⟩,⟨(R u82 Z912 82),Z2026,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4061⟩⟩,⟨⟨(R u1 Z207 1),Z1188,(R Z2299 u61 61),Z3641⟩,⟨Z497,(R (R Z1497 u95 95) u125 125),(R (R Z2538 u115 115) u121 121),Z3876⟩,⟨(R u80 Z700 80),(R u34 Z1815 34),Z2872,Z3974⟩,⟨(R u18 Z982 18),Z2051,Z3341,Z4086⟩⟩,⟨⟨Z305,Z1235,Z2332,Z3739⟩,⟨(R Z559 u91 91),Z1515,(R u60 (R u51 Z2652 51) 60),(R Z3903 u96 96)⟩,⟨(R u80 Z804 80),(R u103 Z1881 103),(R (R Z2934 u59 59) u61 61),Z4000⟩,⟨Z1044,(R u34 Z2125 34),Z3463,(R Z4130 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4164,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1095 18),(R u107 Z2211 107),Z3559⟩,⟨Z356,(R u82 Z1322 82),Z2367,Z3809⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),Z3194,Z4029⟩⟩,⟨⟨(R u65 Z128 65),Z1158,(R u107 Z2258 107),Z3614⟩,⟨(R u65 Z443 65),Z1455,Z2437,Z3858⟩,⟨Z658,Z1746,Z2783,(R Z3958 u121 121)⟩,⟨(R u27 Z922 27),Z2030,Z3320,(R Z4066 u96 96)⟩⟩,⟨⟨(R u65 Z226 65),Z1196,Z2307,Z3651⟩,⟨(R u27 Z515 27),Z1501,(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z722,(R u98 Z1829 98),(R (R Z2883 u55 55) u64 64),Z3980⟩,⟨(R u82 Z1000 82),Z2064,Z3392,Z4093⟩⟩,⟨⟨(R Z322 u39 39),Z1245,Z2339,Z3758⟩,⟨(R (R Z590 u16 16) u28 28),Z1533,(R u60 Z2664 60),Z3910⟩,⟨(R u80 Z810 80),(R u103 Z1894 103),(R u60 Z2966 60),Z4007⟩,⟨Z1053,(R u34 Z2135 34),Z3488,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),Z2223,Z3575⟩,⟨(R Z379 u16 16),(R u82 Z1331 82),Z2371,Z3817⟩,⟨Z643,(R u98 (R u65 Z1695 65) 98),Z2756,Z3939⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1997 103),(R (R Z3199 u61 61) u64 64),(R Z4050 u96 96)⟩⟩,⟨⟨Z146,(R (R Z1177 u95 95) u119 119),Z2276,Z3618⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),(R (R Z2460 u16 16) u64 64),Z3862⟩,⟨Z664,(R u107 (R u103 Z1790 103) 107),Z2793,Z3963⟩,⟨(R u51 (R u27 Z935 27) 51),(R u103 Z2040 103),Z3325,(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1202,(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨(R u27 Z524 27),Z1506,(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),Z3986⟩,⟨(R u82 Z1012 82),(R Z2086 u43 43),Z3427,(R Z4097 u121 121)⟩⟩,⟨⟨(R u103 Z333 103),Z1254,Z2344,Z3763⟩,⟨Z618,Z1546,(R (R Z2697 u115 115) u124 124),(R Z3915 u121 121)⟩,⟨(R u80 Z818 80),(R u34 Z1906 34),(R u60 Z2977 60),(R Z4011 u121 121)⟩,⟨Z1065,(R u98 Z2154 98),Z3495,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1075,Z2166,Z3536⟩,⟨(R u103 Z342 103),Z1288,Z2358,Z3787⟩,⟨Z624,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3922⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1917 34),(R (R Z3015 u121 121) u124 124),(R Z4019 u96 96)⟩⟩,⟨⟨(R u1 Z104 1),Z1130,(R u60 Z2242 60),Z3591⟩,⟨(R u1 Z411 1),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2381,Z3830⟩,⟨Z650,(R u98 Z1735 98),Z2768,(R Z3946 u96 96)⟩,⟨(R u82 Z907 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z4057⟩⟩,⟨⟨Z194,Z1184,Z2287,Z3635⟩,⟨(R Z484 u2 2),(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3873⟩,⟨(R Z692 u16 16),(R u34 Z1811 34),Z2805,Z3971⟩,⟨(R (R Z969 u91 91) u115 115),(R u103 Z2045 103),Z3335,Z4083⟩⟩,⟨⟨Z300,Z1218,Z2329,Z3732⟩,⟨(R u107 Z547 107),Z1512,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3899⟩,⟨(R u80 Z752 80),(R Z1874 u39 39),Z2922,Z3997⟩,⟨Z1038,(R Z2115 u121 121),Z3451,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4159 u121 121),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),(R u107 Z2205 107),Z3543⟩,⟨(R u103 Z346 103),(R u18 Z1306 18),Z2363,Z3803⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2736,Z3930⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4025⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1153 u31 31) u55 55),(R u107 Z2253 107),Z3596⟩,⟨(R u1 Z423 1),Z1447,(R (R Z2404 u39 39) u43 43),Z3837⟩,⟨Z654,(R u98 Z1740 98),Z2779,Z3954⟩,⟨(R u82 Z914 82),Z2027,Z3317,(R Z4062 u121 121)⟩⟩,⟨⟨(R u1 Z211 1),Z1190,(R Z2300 u61 61),Z3642⟩,⟨(R Z509 u66 66),(R Z1498 u125 125),Z2541,Z3879⟩,⟨(R u80 Z701 80),(R u98 Z1826 98),Z2878,Z3976⟩,⟨(R u18 Z983 18),Z2054,Z3359,Z4088⟩⟩,⟨⟨Z308,(R u27 Z1236 27),Z2333,Z3747⟩,⟨Z565,Z1516,(R u51 Z2653 51),Z3905⟩,⟨(R u80 Z805 80),Z1886,(R (R Z2935 u59 59) u61 61),Z4002⟩,⟨Z1046,(R u34 Z2128 34),Z3464,Z4132⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4166 u121 121),Z88,Z88⟩,Z1100,(R u123 (R u107 Z2212 107) 123),Z3560⟩,⟨(R Z374 u16 16),(R u82 Z1323 82),Z2368,Z3810⟩,⟨Z634,(R u98 (R u65 Z1689 65) 98),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1985 103),Z3195,Z4030⟩⟩,⟨⟨(R u65 Z129 65),Z1161,Z2262,Z3615⟩,⟨(R u65 Z446 65),Z1464,Z2446,Z3859⟩,⟨Z659,(R (R Z1768 u39 39) u43 43),Z2787,Z3960⟩,⟨(R u51 Z924 51),Z2031,Z3321,(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1197,Z2309,Z3661⟩,⟨Z517,Z1502,(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z724,(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),Z3981⟩,⟨(R u82 Z1008 82),Z2070,Z3395,Z4094⟩⟩,⟨⟨(R Z323 u39 39),(R u27 Z1247 27),Z2341,Z3759⟩,⟨(R u80 Z592 80),Z1535,(R u60 Z2665 60),Z3911⟩,⟨(R u80 Z812 80),Z1898,(R u60 Z2968 60),Z4008⟩,⟨Z1058,(R u34 Z2137 34),Z3489,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),(R u60 Z2235 60),Z3577⟩,⟨(R u80 Z384 80),(R u82 Z1332 82),Z2374,Z3823⟩,⟨Z645,(R u34 Z1719 34),Z2761,Z3940⟩,⟨(R u82 Z901 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1179 u95 95) u119 119),Z2278,Z3619⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),(R (R Z2461 u16 16) u64 64),Z3863⟩,⟨Z665,Z1799,Z2794,Z3965⟩,⟨(R u51 (R u27 Z937 27) 51),(R u103 Z2041 103),Z3327,(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1205,(R Z2324 u111 111),Z3703⟩,⟨(R u27 Z529 27),Z1507,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R (R Z748 u16 16) u31 31),Z1850,(R (R Z2907 u119 119) u128 128),(R Z3987 u96 96)⟩,⟨Z1021,(R u107 Z2091 107),Z3432,(R Z4098 u121 121)⟩⟩,⟨⟨(R u103 Z335 103),Z1260,Z2345,Z3764⟩,⟨Z619,(R Z1547 u96 96),Z2700,Z3917⟩,⟨(R u80 Z821 80),(R u34 Z1910 34),(R u60 Z2978 60),(R Z4012 u121 121)⟩,⟨Z1069,(R u98 Z2157 98),Z3496,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
