import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1745101) (lf 1117020816129196200) (lf 117660227125306)) (node (lf 47832446984199) (lf 1712209) (lf 1925307) (lf 47832446984199)) (node (lf 7046766631) (lf 52232641470487) (lf 3293509) (lf 7046766631)) (node (lf 63225878470707) (lf 123709890977949) (lf 3473789) (lf 63225878470707))) (node (node (lf 900812294115631238) (lf 1035945575462789254) (lf 7584194637) (lf 128657222615126)) (node (lf 972861642219094152) (lf 132506252353743) (lf 8658034801) (lf 972861642219094152)) (node (lf 102816082665643) (lf 53332287348809) (lf 3490139) (lf 102816082665643)) (node (lf 1396149973036711974) (lf 53332690018385) (lf 136349106503696) (lf 1396149973036711974))) (node (node (lf 5301985297) (lf 120410416455883) (lf 1085497268139327664) (lf 133056342933606)) (node (lf 85837127663781805736280084) (lf 63227757748243) (lf 3490073) (lf 85837127663781805736280084)) (node (lf 12684992653) (lf 119311441666201) (lf 3506535) (lf 12684992653)) (node (lf 2039977) (lf 194621209362531) (lf 113260167282716) (lf 2039977))) (node (node (lf 10403111059) (lf 14027432077) (lf 8121131061) (lf 10403111059)) (node (lf 12081004712) (lf 6241853525) (lf 3359031) (lf 12081004712)) (node (lf 11879702701) (lf 121510733439131) (lf 3473779) (lf 11879702701)) (node (lf 4094124061) (lf 1908841) (lf 1884262) (lf 4094124061)))) (node (node (node (lf 9799024774) (lf 47834057990151) (lf 1630362445917470794) (lf 128655343566906)) (node (lf 118209782145171) (lf 53331750412305) (lf 7852630077) (lf 118209782145171)) (node (lf 15637749927) (lf 12617996332616565440534) (lf 3359055) (lf 15637749927)) (node (lf 102816619585683) (lf 123709890863261) (lf 3383707) (lf 102816619585683))) (node (node (lf 5033517067) (lf 14564270279) (lf 130307833036972) (lf 123159932829786)) (node (lf 50031738707979) (lf 123709085556881) (lf 3195139) (lf 50031738707979)) (node (lf 129205167055019) (lf 66526963769429) (lf 3408225) (lf 129205167055019)) (node (lf 12282388647) (lf 106390194929471084095537184) (lf 113259898847256) (lf 12282388647))) (node (node (lf 3288604689) (lf 120410416439435) (lf 1666395641519816786) (lf 136355146301546)) (node (lf 990895282651873428) (lf 133605092925651) (lf 3522845) (lf 990895282651873428)) (node (lf 34637770743847) (lf 136904298930377) (lf 3457387) (lf 34637770743847)) (node (lf 33539064422427) (lf 1892455) (lf 126454307012636) (lf 33539064422427))) (node (node (lf 1220629) (lf 1695823) (lf 136355885252788) (lf 1220629)) (node (lf 30239724199943) (lf 14832804051) (lf 3506487) (lf 30239724199943)) (node (lf 16174686383) (lf 990912328639266970) (lf 3375481) (lf 16174686383)) (node (lf 12685107357) (lf 66527500755017) (lf 2031736) (lf 12685107357)))) (node (node (node (lf 13355786375) (lf 113812943986823) (lf 15906726059) (lf 119860592590926)) (node (lf 963870385950048390) (lf 53331750363153) (lf 1711438234393477180) (lf 963870385950048390)) (node (lf 1908905) (lf 118211661586583) (lf 3162451) (lf 1908905)) (node (lf 1089973376486105234) (lf 995415378645057692) (lf 3506559) (lf 1089973376486105234))) (node (node (lf 13624369291) (lf 15638077641) (lf 13577380161132188991536) (lf 136354072559706)) (node (lf 102814874558603) (lf 8265082710607389065360) (lf 3416479) (lf 102814874558603)) (node (lf 4094009387) (lf 66526426767385) (lf 3539297) (lf 4094009387)) (node (lf 1499317) (lf 123709890961617) (lf 126454038577176) (lf 1499317))) (node (node (lf 114361021636748) (lf 5436448843) (lf 16443662547) (lf 114361021636748)) (node (lf 53328528777241) (lf 1089990970954121427) (lf 3309861) (lf 53328528777241)) (node (lf 11812593834) (lf 1794139) (lf 3441009) (lf 11812593834)) (node (lf 11584834533905444192282) (lf 1612345848116297766) (lf 136349911810076) (lf 11584834533905444192282))) (node (node (lf 46732801187861) (lf 12322848423588720623686) (lf 1693423836756607064) (lf 46732801187861)) (node (lf 127005338443943) (lf 16443482325) (lf 3440955) (lf 127005338443943)) (node (lf 16174686377) (lf 6510321755) (lf 3473785) (lf 16174686377)) (node (lf 4228341815) (lf 136905372803303) (lf 133052584837166) (lf 4228341815)))) (node (node (node (lf 13745036271623) (lf 118211393151111) (lf 7584194667) (lf 136353267253326)) (node (lf 10330573015638421454868) (lf 114912858316945) (lf 210015311609918) (lf 10330573015638421454868)) (node (lf 58827831894059) (lf 118761685827734) (lf 3490135) (lf 58827831894059)) (node (lf 1548469) (lf 6376087639) (lf 119856431841296) (lf 1548469))) (node (node (lf 112711552966797) (lf 58829979623499) (lf 132506990739664) (lf 133055940280416)) (node (lf 981886983751221386) (lf 50033618231379) (lf 3547567) (lf 981886983751221386)) (node (lf 15906218155) (lf 123709622509769) (lf 3359079) (lf 15906218155)) (node (lf 2039991) (lf 15101264080) (lf 136349643374616) (lf 2039991))) (node (node (lf 3422773267) (lf 14832738507) (lf 8121131123) (lf 3422773267)) (node (lf 160532187676712) (lf 1089990970954113170) (lf 3359023) (lf 160532187676712)) (node (lf 62125695688749) (lf 12765570287955624935450) (lf 3539313) (lf 62125695688749)) (node (lf 846779546229620890) (lf 127558852821190) (lf 1687630) (lf 846779546229620890))) (node (node (lf 954862087250813074) (lf 114363102478534) (lf 1990891) (lf 954862087250813074)) (node (lf 127005875298439) (lf 48934106587207) (lf 3350935) (lf 127005875298439)) (node (lf 32439284441139) (lf 6510321693) (lf 3375485) (lf 32439284441139)) (node (lf 1540272) (lf 136905372803273) (lf 126456051843126) (lf 1540272))))) (node (node (node (node (lf 1138823) (lf 14228750536) (lf 1117024664621220008) (lf 119859250413626)) (node (lf 118207768879251) (lf 53331750412365) (lf 1794235) (lf 118207768879251)) (node (lf 7046832169) (lf 12617996333166656897094) (lf 3342661) (lf 7046832169)) (node (lf 63225610002451) (lf 121510733455517) (lf 3506557) (lf 63225610002451))) (node (node (lf 900812294652502150) (lf 5973286983) (lf 7584194605) (lf 131955757547606)) (node (lf 1269787) (lf 123709085573265) (lf 8658034785) (lf 1269787)) (node (lf 96218878664843) (lf 66526963769431) (lf 3539291) (lf 96218878664843)) (node (lf 1396149973036711958) (lf 53332555800657) (lf 85772107743256) (lf 1396149973036711958))) (node (node (lf 5301985291) (lf 129206509478091) (lf 1990771) (lf 136354877866086)) (node (lf 85837127663781805736280076) (lf 12470404365078758055954) (lf 3244315) (lf 85837127663781805736280076)) (node (lf 15906349229) (lf 136903762043033) (lf 3359083) (lf 15906349229)) (node (lf 2039961) (lf 15705358563) (lf 117658213859356) (lf 2039961))) (node (node (lf 14161207443) (lf 15906611405) (lf 136905641320661) (lf 14161207443)) (node (lf 1368103) (lf 7852466261) (lf 3408183) (lf 1368103)) (node (lf 132503030849709) (lf 14832853195) (lf 3506547) (lf 132503030849709)) (node (lf 4094074909) (lf 66528037642343) (lf 1917034) (lf 4094074909)))) (node (node (node (lf 188423) (lf 12027736550504451858438) (lf 1630362445917470762) (lf 131953878499386)) (node (lf 118209782145159) (lf 62127843434513) (lf 1711438234930479196) (lf 118209782145159)) (node (lf 1450153) (lf 119311441748167) (lf 3408207) (lf 1450153)) (node (lf 133602945163411) (lf 1008927827197329612) (lf 3408255) (lf 133602945163411))) (node (node (lf 10403029131) (lf 15638012103) (lf 131957301805228) (lf 126458467762266)) (node (lf 10404368996933625331722) (lf 132506252353737) (lf 3293443) (lf 10404368996933625331722)) (node (lf 129204361715851) (lf 66526426865689) (lf 3473761) (lf 129204361715851)) (node (lf 12282388631) (lf 106390194929471084095471648) (lf 117657945423896) (lf 12282388631))) (node (node (lf 5436088337) (lf 129206509461643) (lf 1666395641519816754) (lf 133057014022256)) (node (lf 990895282651873420) (lf 133605361377491) (lf 3178789) (lf 990895282651873420)) (node (lf 11142112670088899674150) (lf 123709622395033) (lf 3539307) (lf 11142112670088899674150)) (node (lf 11584834534455804051498) (lf 57731273482279) (lf 128653330300956) (lf 11584834534455804051498))) (node (node (lf 15944596496403) (lf 5436465223) (lf 2039929) (lf 15944596496403)) (node (lf 56628540203047) (lf 14295916693) (lf 3522871) (lf 56628540203047)) (node (lf 11879686289) (lf 1810525) (lf 3408249) (lf 11879686289)) (node (lf 12685058205) (lf 66527500754985) (lf 126455514972206) (lf 12685058205)))) (node (node (node (lf 11208417415) (lf 127008023060679) (lf 15772442827) (lf 126457662455886)) (node (lf 1253401) (lf 62128917192721) (lf 1056863) (lf 1253401)) (node (lf 1400875) (lf 118761685926086) (lf 3359063) (lf 1400875)) (node (lf 1482805) (lf 6510338139) (lf 3539327) (lf 1482805))) (node (node (lf 1155085) (lf 14027399305) (lf 13577380161132188794928) (lf 126458870415456)) (node (lf 120407060603019) (lf 8855378520966094717072) (lf 3449251) (lf 120407060603019)) (node (lf 4094042157) (lf 123709622509781) (lf 3162467) (lf 4094042157)) (node (lf 16711606453) (lf 123709823844560) (lf 128653061865496) (lf 16711606453))) (node (node (lf 114361021636744) (lf 6241755211) (lf 16309313747) (lf 114361021636744)) (node (lf 53328528777233) (lf 981902380739747986) (lf 3326245) (lf 53328528777233)) (node (lf 11812593830) (lf 52233044189267) (lf 3457393) (lf 11812593830)) (node (lf 12685107379) (lf 1612345848116068390) (lf 1425454) (lf 12685107379))) (node (node (lf 86321931657363) (lf 114912858300615) (lf 1693423836756508760) (lf 86321931657363)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 3473723) (lf 100617059360903)) (node (lf 16174686353) (lf 6241869853) (lf 3539321) (lf 16174686353)) (node (lf 4228341807) (lf 132506789404873) (lf 136351119769646) (lf 4228341807)))) (node (node (node (lf 22541666230281) (lf 127007486173319) (lf 62129722712109) (lf 119861129461846)) (node (lf 10330573015638421454856) (lf 123709085573321) (lf 1056889) (lf 10330573015638421454856)) (node (lf 58827026554891) (lf 118211594469526) (lf 3359067) (lf 58827026554891)) (node (lf 1482901) (lf 6376087631) (lf 126453501706256) (lf 1482901))) (node (node (lf 774704907479523466) (lf 58829979639883) (lf 132506990739632) (lf 136354475212896)) (node (lf 33537319477275) (lf 63227757764691) (lf 3383707) (lf 33537319477275)) (node (lf 12685025453) (lf 136904298930391) (lf 3408231) (lf 12685025453)) (node (lf 1482905) (lf 1859683) (lf 1277980) (lf 1482905))) (node (node (lf 5570256915) (lf 15906480331) (lf 66528306159669) (lf 5570256915)) (node (lf 1417385) (lf 1744981) (lf 3457327) (lf 1417385)) (node (lf 62125695688745) (lf 12765570287405265141786) (lf 3359091) (lf 62125695688745)) (node (lf 1548349) (lf 127558852821158) (lf 1753174) (lf 1548349))) (node (node (lf 1237015) (lf 13960339658) (lf 1990875) (lf 1237015)) (node (lf 819750800968704134) (lf 52232775721031) (lf 3547567) (lf 819750800968704134)) (node (lf 63225610018867) (lf 6241755165) (lf 3391869) (lf 63225610018867)) (node (lf 178126521466952) (lf 136905372803241) (lf 128655075131446) (lf 178126521466952))))) (node (node (node (node (lf 1204359) (lf 1630279) (lf 1925227) (lf 123157785346106)) (node (lf 118207768879239) (lf 53331750412361) (lf 133056612221114) (lf 118207768879239)) (node (lf 11879653543) (lf 12617996333166656897046) (lf 3162439) (lf 11879653543)) (node (lf 11289920813158069854226) (lf 121510733389981) (lf 3539325) (lf 11289920813158069854226))) (node (node (lf 221195) (lf 5973352521) (lf 132507057873101) (lf 133055269191766)) (node (lf 50031738724379) (lf 132505178595473) (lf 8657969249) (lf 50031738724379)) (node (lf 129204361732267) (lf 53332287348761) (lf 3318163) (lf 129204361732267)) (node (lf 1396149973036613654) (lf 53332555800609) (lf 1245208) (lf 1396149973036613654))) (node (node (lf 1216014781417340934) (lf 113813212455051) (lf 64329148555347) (lf 131957099724906)) (node (lf 846763051944411276) (lf 12470512451469814947858) (lf 3293467) (lf 846763051944411276)) (node (lf 1433647) (lf 136904298930389) (lf 3391851) (lf 1433647)) (node (lf 1116992775226982552) (lf 16242229475) (lf 119857237147676) (lf 1116992775226982552))) (node (node (lf 12013756563) (lf 14832738445) (lf 136905641320629) (lf 12013756563)) (node (lf 30239724216359) (lf 7852499029) (lf 3424567) (lf 30239724216359)) (node (lf 11879702697) (lf 14698569931) (lf 3539315) (lf 11879702697)) (node (lf 12685107381) (lf 62129454243913) (lf 1966192) (lf 12685107381)))) (node (node (node (lf 319495) (lf 118211393167559) (lf 1630362445917274154) (lf 133053390143546)) (node (lf 819738705199775878) (lf 62127843418129) (lf 1711438234930479164) (lf 819738705199775878)) (node (lf 15637815465) (lf 119311441748119) (lf 3457359) (lf 15637815465)) (node (lf 837769598330101906) (lf 1008927827197329564) (lf 3441023) (lf 837769598330101906))) (node (node (lf 13624254603) (lf 13490512009) (lf 62129722695761) (lf 128657491050586)) (node (lf 102814874558611) (lf 123709085524113) (lf 3326211) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 66526963769417) (lf 3490145) (lf 1053944578930204810)) (node (lf 12282290327) (lf 106390194929471083827036192) (lf 119856968712216) (lf 12282290327))) (node (node (lf 5436219409) (lf 1053962173263995018) (lf 1666395641519685682) (lf 136355548954736)) (node (lf 990895282651824268) (lf 120410953375891) (lf 3195173) (lf 990895282651824268)) (node (lf 97318524510375) (lf 136904298930329) (lf 3375473) (lf 97318524510375)) (node (lf 11584834534455804051482) (lf 57731273252903) (lf 131951865233436) (lf 11584834534455804051482))) (node (node (lf 29139004497941) (lf 52232104534087) (lf 13872528070710125199448) (lf 29139004497941)) (node (lf 10847144912192706764806) (lf 14832836821) (lf 3359035) (lf 10847144912192706764806)) (node (lf 16174686381) (lf 53332555817045) (lf 3424633) (lf 16174686381)) (node (lf 12684992669) (lf 66528037642313) (lf 128654538260526) (lf 12684992669)))) (node (node (node (lf 13355901063) (lf 118210990497927) (lf 1062978719843958954) (lf 131955220676686)) (node (lf 48929945346069) (lf 123709085573325) (lf 1056831) (lf 48929945346069)) (node (lf 58827026571307) (lf 972895731106496662) (lf 3408215) (lf 58827026571307)) (node (lf 4094074931) (lf 6510338135) (lf 1179664) (lf 4094074931))) (node (node (lf 86321394720907) (lf 15638143177) (lf 13577380161131920359472) (lf 128657893703776)) (node (lf 120409073868947) (lf 8855446076609772716176) (lf 3482023) (lf 120409073868947)) (node (lf 11879686315) (lf 136903762043093) (lf 3309923) (lf 11879686315)) (node (lf 1499305) (lf 15101296856) (lf 131951596797976) (lf 1499305))) (node (node (lf 1812127763) (lf 7315628109) (lf 1099011914909499570) (lf 1812127763)) (node (lf 53328528744465) (lf 1089988771796639890) (lf 3326247) (lf 53328528744465)) (node (lf 11745444006) (lf 12765570287955625001034) (lf 3482023) (lf 11745444006)) (node (lf 12685107371) (lf 1612345298024710182) (lf 1490998) (lf 12685107371))) (node (node (lf 117108525670547) (lf 114363102478534) (lf 16712016089) (lf 117108525670547)) (node (lf 127005875364007) (lf 1761367) (lf 3506491) (lf 127005875364007)) (node (lf 8855234388183685070992) (lf 6510321749) (lf 3187075) (lf 8855234388183685070992)) (node (lf 4228309039) (lf 132506789404841) (lf 113261912113206) (lf 4228309039)))) (node (node (node (lf 40133852274697) (lf 127008023044231) (lf 7315742797) (lf 123159664394326)) (node (lf 10268893333) (lf 132505178595529) (lf 1056881) (lf 10268893333)) (node (lf 58827831861259) (lf 1777753) (lf 3391835) (lf 58827831861259)) (node (lf 2007221) (lf 6376054863) (lf 128652524994576) (lf 2007221))) (node (node (lf 918828891648401546) (lf 58829174300683) (lf 132506990543024) (lf 128658296356966)) (node (lf 33537051025429) (lf 63228026216531) (lf 3211535) (lf 33537051025429)) (node (lf 11879686285) (lf 123709622509721) (lf 3424615) (lf 11879686285)) (node (lf 2039989) (lf 63229100089443) (lf 100066027552796) (lf 2039989))) (node (node (lf 5570453523) (lf 14832771277) (lf 7852679221) (lf 5570453523)) (node (lf 1482921) (lf 5973385299) (lf 3522863) (lf 1482921)) (node (lf 62125695688721) (lf 121510733439179) (lf 3391859) (lf 62125695688721)) (node (lf 4094124085) (lf 127558852591782) (lf 1785946) (lf 4094124085))) (node (node (lf 47832447000599) (lf 13960339654) (lf 1990843) (lf 47832447000599)) (node (lf 1035927981128999046) (lf 52232775720983) (lf 3178821) (lf 1035927981128999046)) (node (lf 63225878454323) (lf 123709890978005) (lf 3416479) (lf 63225878454323)) (node (lf 1679561) (lf 136904835670185) (lf 131953610063926) (lf 1679561))))) (node (node (node (node (lf 1204363) (lf 56630687948871) (lf 59930564976683) (lf 126456320278586)) (node (lf 118209782161559) (lf 62128917192783) (lf 7852630109) (lf 118209782161559)) (node (lf 1384615) (lf 12617996333166656798742) (lf 3244363) (lf 1384615)) (node (lf 102816485367955) (lf 123709890928797) (lf 3359103) (lf 102816485367955))) (node (node (lf 614411) (lf 14027399367) (lf 132507057873069) (lf 136353804124246)) (node (lf 50031738707987) (lf 132506252353741) (lf 3162371) (lf 50031738707987)) (node (lf 102816082649227) (lf 66526426882073) (lf 3375457) (lf 102816082649227)) (node (lf 11437260579116744491030) (lf 106390194929471084095537232) (lf 102264782405656) (lf 11437260579116744491030))) (node (node (lf 1187857) (lf 129207314800843) (lf 64329148424243) (lf 133056611369066)) (node (lf 990878240020267148) (lf 120410953392339) (lf 3490077) (lf 990878240020267148)) (node (lf 26941189349415) (lf 123709622493337) (lf 3441003) (lf 26941189349415)) (node (lf 1531963) (lf 16242262243) (lf 123155772080156) (lf 1531963))) (node (node (lf 14161240211) (lf 8707854109071898132620) (lf 134706416484532) (lf 14161240211)) (node (lf 56628540153895) (lf 14564368595) (lf 3473719) (lf 56628540153895)) (node (lf 11879702673) (lf 14698504347) (lf 3252619) (lf 11879702673)) (node (lf 12685107373) (lf 62129454243881) (lf 1982578) (lf 12685107373)))) (node (node (node (lf 581639) (lf 127007486189767) (lf 1630361895557480490) (lf 136351925076026)) (node (lf 963853893275631750) (lf 62128917192777) (lf 1711438234930348092) (lf 963853893275631750)) (node (lf 1384585) (lf 119311441649815) (lf 3490127) (lf 1384585)) (node (lf 1089971177462849682) (lf 1008927827197264028) (lf 3473791) (lf 1089971177462849682))) (node (node (lf 11476885643) (lf 14564335817) (lf 13577380161132188991568) (lf 131956025983066)) (node (lf 120407060603027) (lf 132506252353681) (lf 3350935) (lf 120407060603027)) (node (lf 1417261) (lf 66526963769369) (lf 3514795) (lf 1417261)) (node (lf 100617260679318) (lf 106390194929469984315408416) (lf 123155503644696) (lf 100617260679318))) (node (node (lf 96766755176584) (lf 1679437) (lf 1666395090623021106) (lf 136355683172466)) (node (lf 18143888220177) (lf 133605092909203) (lf 3227941) (lf 18143888220177)) (node (lf 96768768688294) (lf 9150562459341049888920) (lf 3408241) (lf 96768768688294)) (node (lf 11584834534455803985946) (lf 1612345848116297798) (lf 133051376877596) (lf 11584834534455803985946))) (node (node (lf 46731190542357) (lf 5302214727) (lf 1693423836756607080) (lf 46731190542357)) (node (lf 100617059377319) (lf 14564368533) (lf 3391803) (lf 100617059377319)) (node (lf 11879653521) (lf 53332555817037) (lf 3449251) (lf 11879653521)) (node (lf 851282596235411612) (lf 66528037642281) (lf 131953073193006) (lf 851282596235411612)))) (node (node (node (lf 13356032135) (lf 127008023109831) (lf 1941613) (lf 133054732320846)) (node (lf 48930482233367) (lf 132505178595533) (lf 778303) (lf 48930482233367)) (node (lf 58827831877675) (lf 118761685926038) (lf 3424599) (lf 58827831877675)) (node (lf 1482931) (lf 6510338127) (lf 102264245534736) (lf 1482931))) (node (node (lf 95118293049483) (lf 1663051) (lf 132506789224625) (lf 131956428636256)) (node (lf 120409073868939) (lf 1728595) (lf 3514795) (lf 120409073868939)) (node (lf 12684992683) (lf 119311441764505) (lf 3342691) (lf 12684992683)) (node (lf 1499289) (lf 15101296848) (lf 133051108442136) (lf 1499289))) (node (node (lf 5570224147) (lf 14027432139) (lf 2007157) (lf 5570224147)) (node (lf 368681) (lf 1089990970819895442) (lf 3162411) (lf 368681)) (node (lf 1450033) (lf 12765570287955625000986) (lf 3506545) (lf 1450033)) (node (lf 12550758555) (lf 128108608413863) (lf 1523770) (lf 12550758555))) (node (node (lf 117108525703317) (lf 114363102478534) (lf 136905574121688) (lf 117108525703317)) (node (lf 127005338427527) (lf 52232775721043) (lf 3522875) (lf 127005338427527)) (node (lf 1466419) (lf 6510321741) (lf 3219847) (lf 1466419)) (node (lf 1548465) (lf 136904835915977) (lf 119858981978166) (lf 1548465)))) (node (node (node (lf 110511187370119) (lf 1035941177416278150) (lf 7315742765) (lf 126458199326806)) (node (lf 14563877013) (lf 114912858284177) (lf 1056865) (lf 14563877013)) (node (lf 10994520702001000833034) (lf 53332287348821) (lf 3440987) (lf 10994520702001000833034)) (node (lf 1499191) (lf 1843297) (lf 131951059927056) (lf 1499191))) (node (node (lf 3154255883) (lf 12175256455500821782538) (lf 132506722107568) (lf 131956831289446)) (node (lf 51131384569883) (lf 50033618214931) (lf 3375385) (lf 51131384569883)) (node (lf 15906250925) (lf 136903762043081) (lf 3457383) (lf 15906250925)) (node (lf 1384601) (lf 194620672491619) (lf 102265050841116) (lf 1384601))) (node (node (lf 10134659219) (lf 15906513101) (lf 8121131093) (lf 10134659219)) (node (lf 1482925) (lf 6241820755) (lf 3162419) (lf 1482925)) (node (lf 62125695672337) (lf 14832853203) (lf 3424627) (lf 62125695672337)) (node (lf 4094124077) (lf 127008761233574) (lf 1835104) (lf 4094124077))) (node (node (lf 47832446984211) (lf 13893189830) (lf 1925339) (lf 47832446984211)) (node (lf 3288670247) (lf 52232641470535) (lf 3227973) (lf 3288670247)) (node (lf 32439284424723) (lf 123709890977997) (lf 3441021) (lf 32439284424723)) (node (lf 1745097) (lf 1080992019110232232) (lf 113262180548666) (lf 1745097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80a328c2cb0625 0x89c13d4653845e 0x162429c465584fe 0x18cc1f1863a8caf) (w 0x196e19785b08cb3 0x193431b832f0b69 0x190c32d86328cbb 0x197e2b7856c8cb7)) (q (w 0x19862b6856f0aa1 0x1362331c3410405 0xf8c23644d98b12 0x12ec2c384988ccb) (w 0x19a62c485688ccf 0x15b6259856d08e1 0x161a335c5890a4d 0x1264293866d8b12))) (q (q (w 0x15a2338c3ad0cdf 0xf8c33283cf0cae 0x13b62c484ec8ce7 0x19d631f82930b35) (w 0x19de2f282930b29 0x364280852509a1 0x12d429f467983f6 0x15a233ec3d50cf7)) (q (w 0x19fe24c866d8cda 0x100a334c66909c1 0x86413f46818212 0x1a1612b86528d07) (w 0x95c13e468784fa 0x1a2e2c4854c8d13 0xa7c101468d8b0e 0x3ac0a5468f8532)))) (q (q (q (w 0x52c26c854c8d23 0x16462c8849889b3 0x1a4e24c84b90b25 0x1a562e981290bad) (w 0x9fa34bc0850631 0x92413f46878d0e 0x177c1c985dc8d33 0x132c2ba84de8d37)) (q (w 0x9d20c2c0d9030a 0x67423444df848a 0x11840ee848c88d3 0xfbc218469d8936) (w 0x8bc18c469f82b6 0x1a2c29c46a1844e 0x19842184539885e 0x10641f186a388e6))) (q (q (w 0xa5c10146a58936 0x542353c227043e 0x65c0c646a982c6 0x1aae07a83da831b) (w 0x1ab62bd857d0a51 0x15e2357c2a10771 0x14bc29646b18976 0x14362aa850c8d67)) (q (w 0x143a35ac2ab0771 0x12cc272450f8a5e 0x13961cc85dc8967 0x146a35bc1f10bad) (w 0x12dc27a451b8b12 0x13be2be84ee8d73 0x15e235cc6b90a41 0x12bc28146bb8a36))))) (q (q (q (q (w 0x1afe14d82028d7b 0x1afa360c21704e9 0x163424c46bf86fe 0x1a4e34984ea8b1b) (w 0x136a331c3370cc5 0xa5410144db896a 0x17641ce85da8d87 0x13862c484e08d8b)) (q (w 0x145a25bc4b709d1 0x162428945178ade 0x12e426e45138ad2 0x1b1e091815089bb) (w 0x15ea364c16103f1 0x13f40fd46cb8afa 0x174c0fa85d48d9b 0x36425784d28d9f))) (q (q (w 0x134e1ca85de895f 0x54a356c6ad075d 0x162428446d181ea 0x1b4e2be851c8a13) (w 0x1b561ab85158a2a 0x9f236bc21704f9 0x126c31d46d9841a 0x5b40fc46db893e)) (q (w 0x9d412c82028dbb 0x175a36fc295076e 0x1b8e2e986e183e6 0x552272c4e50bb5) (w 0xaf431546e581ea 0xf8c1e946e78c82 0x134e26985da8dd3 0x179c375c3bd0bc5)))) (q (q (q (w 0x10ec11884008ddb 0x8d421f46ef887a 0x12d42a946f1845e 0x171c1b986288aa7) (w 0x10ae12f842a8de7 0x1bd60ff82010569 0x15a437bc5890a85 0x10bc33084728df3)) (q (w 0x78408c81ce8df7 0x36c06f81c48dfb 0x157e2b7855e8dff 0x150e218868b0a85) (w 0x10a22c4c5890ab5 0x97e21f843b04be 0x86413e468b8222 0x1c0e16383148e03))) (q (q (w 0x1024382c6f70af1 0x1c262c4854c8e0f 0x1574385c57d09c5 0x123c358855a8e1b) (w 0x124c0c081e10896 0x1c3e0cc81ee8d63 0x124c20c83e30df5 0x1c46365856a8df7)) (q (w 0x129a389c12102a1 0x426584a78aea 0x45408d871581b2 0x1c5e1978470822b) (w 0x157238cc4590bd1 0x16242b4471b8afa 0x68a38fc44b0e3b 0x1c3624b844b0e1a)))))) (q (q (q (q (q (w 0x138c23882fd0345 0x157425d84b10ad2 0xbf624b84930ab6 0xbdc0d1866908e1) (w 0x124c17e844d0602 0x38c1ea42fd892e 0x15742be853a8603 0x12ee11b84088963)) (q (w 0xeba2adc56d0afd 0x1b2c2a7455d865e 0x1c8622c844c8adb 0x17ca391c1350259) (w 0x1c32392c60f0232 0xa74101470d8302 0x12e625c84f68e4f 0x123a27bc459091d))) (q (q (w 0x1ca6249837903c2 0x15e2395c0eb07a9 0xde4245472d89da 0x12d625a84e68e5f) (w 0x1cc6149815d0869 0x1762399c3e308e5 0x91c39ac5df072e 0x20c18a47378d36)) (q (w 0x15542a443158cc6 0x542279c4f30a93 0x54209dc1370276 0x12d429f4555820a) (w 0x14fe0c081cc896b 0x151239cc1190819 0x13cc20545458afa 0xa7413e44f3839e)))) (q (q (q (w 0x1cf625c81ca8e77 0x13f4288c5750a21 0x1d060fd82c30e7f 0xee435fc37d0d7d) (w 0xeca3a2c3b50e87 0x124c39947478542 0x1d2620c84908e67 0x80a107c20f04f9)) (q (w 0xc6c18b820d0666 0xce410683188e97 0x1d3e20c84328e9b 0x9fa29ec56f0a79) (w 0xdfc101456f842e 0x1d4e17682028ea3 0x1d5612e86a1062e 0x5423abc20d04e9))) (q (q (w 0x4342004759805e 0x80a3adc439087a 0xc6a3aec3330672 0xa8421e475f8432) (w 0x1d8e1a482028ec3 0xc6228ec70b0a39 0xba4101470b8eba 0x11dc0ce84668ecb)) (q (w 0x1d9e1be8750833b 0x13ca3b4c32708e1 0xd7413b44f3892e 0x80c14d820d0626) (w 0x90413b435d86fa 0x1dae018827a84ef 0x1db623b811107fd 0x1c1e24987070921))))) (q (q (q (q (w 0x9f23b7c5490819 0xf2c21847718452 0x1dd614d86c28ee7 0x13f23bbc19903f1) (w 0x129e0fd8001094e 0x1bc035801d0032 0x6606780990136 0x1ae01b81ed0189)) (q (w 0x1be18b82e90769 0xed227ec2ab0405 0xd3c3bcc3b904ba 0xed23bdc1fd0402) (w 0x170a3bec3b7045e 0xe3a2e1c61b014a 0xeb21c6c38d0402 0x14bc2ab438f8526))) (q (q (w 0x1dfe12382748aaf 0x11c23c0c2a9076d 0x1164336c4990cda 0x1e1633783a88f07) (w 0xd543c3c6d30b15 0x14740d147898932 0x7c415e818106ae 0x1e2e13184288a3b)) (q (w 0xbce188830f05e5 0x10fa3c6c4190811 0xae4253478f87e2 0xd1c10142b9857e) (w 0xd143b142bf8696 0x13f615384fc8ec7 0x10fc21c813f0f15 0x1e4e10b831a8f23)))) (q (q (q (w 0x5523cac37106b1 0x8dc13d45558aaa 0x43e08780208f2f 0x68a296c5570a59) (w 0x12dc28c45578d26 0x10ba349c1a3096f 0x162c24c4799850e 0x1e762bd857d0f37)) (q (w 0xdc43c2479f8916 0x15ec2be858a8f43 0x140e28181fa8af7 0xf3a2bec2a104f5) (w 0x19ac1d345398a72 0x14bc28c45878b0e 0x162e25c85928a33 0x10ba335c49903a2))) (q (q (w 0x1e8e1f186650cc2 0x10ba275c4fb09d5 0x5418b47a58502 0xa0413a47a78626) (w 0x15ec24647a9840a 0x7840e6457b8932 0x1e9c10f83128f57 0x1ebe18e83128f5b)) (q (w 0xeca3d8c33b0ed9 0x1a3424c47b38676 0x1ed61f183ce8d1b 0xf7a27fc4ff03f5) (w 0x1a041ef421b8436 0xfc423b468187b2 0x1ee6125827a8f6f 0x9ea3cbc2810f2d))))))) (q (q (q (q (q (q (w 0xa041db47bb8486 0x9e610282788f7b 0x1352280c50103f5 0x126226ac1fb0d7a) (w 0xa5c13d458f8b1e 0x1efe19d87ac8d7b 0x7ea2c3c5870931 0x14bc29041fb8e7e)) (q (w 0x7342c584988a43 0x19be33783aa8b17 0x1cfe24c878706ad 0x1e1e1db82ed0771) (w 0xc4a3e0c20704e1 0xfc421c47c3842e 0x199625086648f8b 0x1e5238bc4a30e2d))) (q (q (w 0x128434f47958726 0x19ce25086728d3f 0x1e821c7c4a5071d 0x7f436f47a18726) (w 0x12ae25580008dbf 0x2256c4ad0001 0x132c06c40018952 0x132e26680d88953)) (q (w 0x362266c4cf01b1 0x164c24c40d989a2 0x130629784c08933 0x1322263c52f098d) (w 0x15d429944c989f6 0x13462ba8504899f 0x226bc57509ad 0x15dc26540018aee)))) (q (q (q (w 0x13362b384cc8997 0x131227dc56709fd 0x149425544c58a4a 0x13fe29285008957) (w 0x1bf2256c4f90959 0x127c3d041f383e6 0x14061cc851c89f3 0x142a282c23b0f81)) (q (w 0x100421f450b8da6 0x1476214813f01b6 0x2943d545258eb6 0x14ce122827a8a5f) (w 0x1e222b3c6d30f35 0x11d43c845758476 0xfa41f586788aef 0x164e346843287d3))) (q (q (w 0x144e23885130609 0x68a37ec24104f5 0x4fc214478989d6 0xd623d0c439087e) (w 0xdcc05284910d76 0x118c3db46bb83c2 0x1eae0f681f888c7 0x10ba3e0c2c90f85)) (q (w 0x96413d468d8d1a 0x12b429b47c78766 0x1f261c48780895b 0xf723e5c16d01c1) (w 0x164a3e6c3e101c6 0xadc18245938832 0x55c0ed81f88f9f 0x144e03e85128fa3))))) (q (q (q (q (w 0xf3c1aa85210a81 0x3822a0c23b040e 0x11ba3e9c1bd0382 0x88413e47d58cbe) (w 0x14bc22383568faf 0x1f4182448f891e 0x12b625683be8fb3 0xef433286f90f19)) (q (w 0xb1c3d646f988b2 0x108c21086788fb7 0x5b40f381f88fbb 0xdcc052848e8fbf) (w 0x1f861a283b4891f 0x82a0fdc1fb0589 0x38c1ed420b801e 0xa1c2c342c587c2))) (q (q (w 0x1f8e1dd844e8b0f 0xefa3f2c3ef08dd 0x122a3f3c46f07c6 0xadc18947e98832) (w 0xb5a3f5c355040a 0x1fb618c831300c6 0x1fbe10983f307b1 0x9c23f8c17303f1)) (q (w 0x87434b420b8416 0x1fce0b9843e8d2f 0x826104800b060d 0x112c224805d0585) (w 0x954129840880bb 0x95622c87e884a7 0x1fa61ef822b07b5 0xeda10ac2150405)))) (q (q (q (w 0x8d43d047f589fa 0x1fe620b84408fef 0x1fee3fa83330769 0x1ff60ff82270fd9) (w 0x1ffe0ff82130fd9 0xfce0fe83f30f41 0xe0e1c283830405 0x3ea1c2c14100a1)) (q (w 0x20061ed83d9002e 0x6460d781970321 0x80a342c2e70d09 0x672401c33f066a) (w 0xfc43db880585e2 0xbb412e8652900f 0x7fc1fc819c8ca7 0x109621284389013))) (q (q (w 0x672405c10b01c1 0x47a406c1ff0462 0x112208fc4a909ae 0x119a26bc58d0abe) (w 0x109206ec3ff01ba 0xa0421e442589fa 0x202e213880a88cf 0x123a13cc23704f1)) (q (w 0x14cc101448f83c2 0x2046123827a901f 0x9fa409c21707b1 0xc943ec4815846e) (w 0x14b629684328fb3 0x205e0ff820d0fd9 0x39e1f580e707a1 0x11ca1f5c2590ea5)))))) (q (q (q (q (q (w 0x1ec3e747538f9a 0x1f3e11582748f9b 0x20661678089062d 0x9ea40dc25b0871) (w 0x90c13a481d84b6 0x1c9e14b8726903f 0x80a0d5c1ab08a9 0xa743ab46bd8d7a)) (q (w 0x1d5e085843e853b 0x14723a9c7530349 0x1d6c13d825b84b6 0x206e40d87a08a3b) (w 0x9f212dc25b0eb5 0x9643b24821854a 0x20961b2827e9047 0x9041e783e10f41))) (q (q (w 0x209e13e827b040a 0x86a414c11d081d 0xb9c16b40f981f2 0xc6403187c28437) (w 0x1843c9482b842e 0x8d4340482d80ce 0x15a4236482f87b2 0x158e28c85629063)) (q (w 0xc12419c20f0405 0xaf41814835857a 0x20e633f8472906f 0x144e22c82bd0a25) (w 0x1d7241dc6b9039d 0x12e40e7483d8dfa 0x210627581a4907f 0x210e10182630871)))) (q (q (q (w 0x12d60d184b5079d 0xe3a422c2950ec5 0x1f721c7c2930a5a 0xd5a296c46108be) (w 0x79c3e94847814a 0xe161c280e09093 0x212e00980630011 0x1242426c32f09f1)) (q (w 0xb9c343484f83c2 0x21463af82190632 0x214e1f683ef0fb9 0x80a42ac0590309) (w 0x55242bc389070e 0x1b5242cc55501fa 0x1d4236ac837057a 0x1c8c0aa475185da))) (q (q (w 0x10943b1483782a6 0x3c41ed4425868a 0x119e20b846690b7 0xeda12bc2570499) (w 0x5ac3d5485d8546 0x7b40f580e090bf 0x218608480fc83d7 0xf2078c0f1029d)) (q (w 0x218e06380c90282 0x382432c0a503e5 0x21a60dd8867837e 0x174a391c72302a5) (w 0x15bc269486b82aa 0x34c2dd486d8e6a 0x21c63aa827a90df 0x17a434086f90bc1))))) (q (q (q (q (w 0x9cc189831d1006 0xb1c2f28735046e 0x179c2f184d30406 0x1a6c23f847b078e) (w 0x21b43d185e090e7 0xc7440185e90e32 0x1e8e14084d30926 0xde435881b90ba9)) (q (w 0x18400480b30b76 0x1db422b82f106d2 0x1bb429c83e30bd2 0xc5c3e182050bc2) (w 0x21cc34187a30626 0x175c2f185e70832 0xb1c241847f08f6 0xa7c15282030bca))) (q (q (w 0x134c24982810532 0xa662ef869b0e6a 0xa7e1b480610011 0x14e23d1c27b0e69) (w 0xef438c86730742 0xe862f483e30926 0x102a3d1c2990f45 0x106408c87490e0a)) (q (w 0x175c2f186ed03c2 0x124c241847f08f6 0x1cb43a447058d36 0x21aa436c1e103e6) (w 0x103c43081130232 0x14ec18b85450112 0x1e8441385d7066a 0x11ec376848304b6)))) (q (q (q (w 0x85c10685e10406 0x178c120823704fa 0x1c0400482cd0e6e 0x1cd43d182490532) (w 0x22439c4d30d36 0x21d626980890116 0x174c241872310b1 0xf542ea80e301d6)) (q (w 0x151c18b853d10ea 0x1bb41d0878d066a 0x80c166847b0bce 0x86410685e10012) (w 0x177c2698205042e 0x1a6c1248241046e 0x21cc2f284190e6a 0xcd63d187370bc6))) (q (q (w 0xa6419a827d0e69 0x134c341829e8533 0x1c3214fc69b0e6a 0x179c37685d70e32) (w 0x21d42ea847b0906 0x200c18d807b0d36 0x1cd434c84d30626 0x194c14f43358d36)) (q (w 0xcd412082750d32 0x1cd426983130636 0x1b2c3a443358d36 0xa5c1d785e50a52) (w 0x1ab43a442978502 0x105c13343a18526 0x1b2c06184910066 0x124c29885290992)))))))) (q (q (q (q (q (q (q (w 0x99c09e803a8067 0x404266403b887a 0xf541e784fb00e2 0x132432b85070182) (w 0x45c2c28579047e 0x1c1c2798491023a 0xebc148803b082e 0x9a412782970066)) (q (w 0x34c1bc83a10bca 0x124c2ca85bb03c2 0x6bc32b83008067 0x1ac439485d50af2) (w 0xde401988030e32 0x175c2f386ed0b76 0x11ec0518065015e 0x1a6c1a883690906))) (q (q (w 0x8142f182990bbe 0xc7439a82190012 0x21c42698335061e 0x1cd42698335061e) (w 0x11dc1f084b48067 0x60435884570e32 0x179c37684830bae 0xdac1c1847b0b76)) (q (w 0x1ec43a829f0baa 0x1a6c24b8033062e 0x1cd419a820d040a 0x70c046403389a6) (w 0x1b2c39487190372 0x201423b403b8a76 0xa042ae85a480e3 0x160c3c880870d66)))) (q (q (q (w 0x1ac439485e50baa 0x1c42f4871907c6 0xc3c01d83cf07c2 0xdac10c82050926) (w 0x8341c185bb01a6 0x177c34d84d30e6a 0x1bb42f382990b2a 0x11ec24185d710e2)) (q (w 0x1cd419a8033000e 0xbca043c69b09a6 0x1ca403480c388ae 0x1a9c26385790182) (w 0x7cc2f284f509da 0x38c0aa85d30e0a 0x8141e4803b07aa 0x179c39a84d30432))) (q (q (w 0x120c2eb81e108f6 0xa642ca80d30d36 0x1ca201dc5df06f2 0x14a440186cb0e32) (w 0xc5c18e83af052e 0x78406983790076 0x179c37685bb0502 0x2cc3b5802f0bae)) (q (w 0xda4241847b0146 0x124c0198007010e 0x177c34d873509a6 0xcd42f182990b2a) (w 0x17c06187288067 0x200c29d83170d96 0x10642f2825b104e 0xf241bc81e10e0e))))) (q (q (q (q (w 0x9041018273046e 0x604225403b841a 0x16ec03a886280bf 0xd8c2eb86ed0076) (w 0x24241847b06ce 0xcc12082490406 0x134c19a8219041a 0xa642ef869b0e6a)) (q (w 0x3743b640338bc6 0x1c24217403b833a 0x17a438c83e30892 0xc2c34340698926) (w 0xf2439a803b00eb 0x178c20c8069058e 0x177c14c85950526 0xb2c2f386ed0bca))) (q (q (w 0xcc15b84d30d36 0xcfc4068274810f 0x10640348087041a 0x177c39a85e50526) (w 0xadc2f182990b2a 0x134c16586ed0bce 0x1a6019869b06ca 0xd94034829d0d79)) (q (w 0x1a6c01982c70e6a 0x12c4224403389a6 0x1a6c23f803280d3 0x80c3f7882e8067) (w 0x1cdc12083c71006 0x1cd401985e1042e 0x1a6c26982c70596 0xcc2b785e0810f)))) (q (q (q (w 0x212c18c40c38e6a 0x21042b940d38626 0x1ec43a846d0baa 0x200c3c985e90e32) (w 0x38c069831d010e 0xf1c1ec83df07c2 0x85c24b84930bce 0x1cdc26980330bc2)) (q (w 0x1cd434d82490482 0x134c061869b08f6 0x21e09c81508067 0x30e06d81630ddd) (w 0x1122069c16902a1 0x102a06ec6650e3a 0x152421883d1028e 0x160424985530cf6))) (q (q (w 0x45e10d83188203 0xc6208ec25704f9 0x12320a3c27d0d0a 0x42407d4163883e) (w 0x1d6a07dc3d907be 0xb9c18c41f3903a 0xf7a11fc2190ebe 0x85c07d4257842e)) (q (w 0x45e08b831a81f7 0x1132133c3bd0891 0x97415a42978302 0xa7e38d844c8533) (w 0x68215ac4dd0295 0x51c3c942cb8302 0x1d20a3c2170ade 0x85c1ee407585ce)))))) (q (q (q (q (q (w 0xc0635086d885e7 0x1cea19ac7110919 0xfc41ed42118422 0x5e40ee81ca867f) (w 0xe1c3ba417983e2 0x156c12a41f18772 0xe8612c824c86cf 0x12321d7c22b0441)) (q (w 0x8a411043d98832 0x11361de844a8443 0x167a21cc3f90871 0x1042ca44b18082) (w 0x174c263c5d9096b 0x13b6252879889a7 0x382279c73d0931 0x13ee0b284f582c2))) (q (q (w 0x382283c6b70ba9 0x14c60df81bb0e26 0x141c29881b70d9d 0x6ec27a4531836e) (w 0x14c629884f5837e 0x14ee0ec847d031d 0x14c60db85310d9d 0xd842adc2e905ad)) (q (w 0x157638f846e86c3 0xf8c24a833508dd 0x7c05043358832 0x42c08381528b07) (w 0x1a0e11d86ba8b0b 0x17fa342c4fd087d 0x41c07e46998082 0x12bc29b83c081fb)))) (q (q (q (w 0x9c611d82708783 0xe241db82610199 0x20ac23a881284c3 0xdc41bc85c48a6f) (w 0x166402086108b8b 0x1a6e22c86468b33 0xe4208bc47d022d 0x144a350c3b50ef2)) (q (w 0x144e1938497092a 0x552353c3bd0bf1 0x14c42d246ad81ee 0x1ade0ea85548d63) (w 0x31406482650079 0x7f40ff839084cb 0x17162e286f28d77 0x1b3a35ec6bb0ef9))) (q (q (w 0x79c0f280e10d6e 0x2b413246f383f2 0x12042f14265800e 0x17741b982548e0b) (w 0x1b2c24084830bc6 0x120c3fe47078ad6 0x20ac1dc87790566 0xc9c1f185db0bc2)) (q (w 0x11c423785df063a 0x9942dd87070e2e 0x17a423e85e70e32 0x5840b381bd0336) (w 0x178a132c1e502d2 0x125413247078832 0x3840b485e50d62 0x1b3c379816102ca))))) (q (q (q (q (w 0xc741b5836684cb 0x116424a83b9076e 0x53c094825e86cf 0xa2c13d85d88de7) (w 0x103421982370502 0x15e42c086f70aa6 0x10cc33084708e13 0xd9c1da8281063a)) (q (w 0xe3a330c419092a 0x19821c7c32f01aa 0x179c38c825506d6 0x177c089870908fa) (w 0x17a42f18419071e 0x5840b280e1037a 0x59c2ca81690bca 0x125c35881570d9e))) (q (q (w 0x1e9c0464709892a 0x176c1b0870d862e 0xd9c28986610762 0x11f42ee85e70e32) (w 0x177c38481d90906 0x12542f18419071e 0x9943588093092e 0x59c2ca81570baa)) (q (w 0x17a40cb81690bca 0x59407081e5037a 0x99624086cf02c2 0x79c0f286b701c1) (w 0x996367826503f2 0x120423e83c707b5 0xaa41568202871f 0x105423c83c48a27)))) (q (q (q (w 0xac610082b0878b 0x10c220ac2870755 0x13f41f9466187c6 0xfc421d43f383fe) (w 0x1ade09b81508d63 0xd62367c23b0bb9 0xbc435047098476 0x1a41e74711876a)) (q (w 0x1fb4002821e80d3 0x1064346421f85ae 0x8d420143cf893a 0x102a346c4750222) (w 0xdc42ee471d8232 0x1c8e24185d68e3f 0x19e2394c36b0f79 0x163a00dc01d0036))) (q (q (w 0x169a00ec3bd0cfa 0x100a33ec60f064e 0x71c28347358462 0x1cee0a186ee8e6f) (w 0x16ba39ec35f0625 0x18ea2d7c323064e 0x16e62d785b9064a 0x16ae30e832f0b55)) (q (w 0x189a3b5c32f0b49 0x1eb22dcc5b90b56 0x542115c3130456 0xafc35a4125824a) (w 0x5c43e5479983fa 0xa8415784c68f47 0x1fb60de80e08f7b 0x113a3f7c4790bcd))))))) (q (q (q (q (q (q (w 0x158e15e88350ac6 0x434401c10902a5 0x20761fd825e900b 0x9ea420c22d0041) (w 0x1e04263486387d6 0x5ac0b780e090e3 0xedc199877490e7 0x21de3ae83b890eb)) (q (w 0x16aa1b0c06706c1 0x12743a745ab8b5e 0x13de24d84f68b5f 0x20d23a4c49d0e91) (w 0xe6c282474f8732 0x1ff611787fc8a0b 0x1b7a20ac4a50829 0x127443646df8402))) (q (q (w 0x207606d881c906b 0x8223c1c49b0f05 0x12942c34209873a 0x1f9625087e48b0f) (w 0x1f622a0c39d0a81 0x120c08b4395872a 0x10561cb8414822f 0x161a12ac4a104a9)) (q (w 0xe6c2ba4397872e 0x161e1cc86d48aeb 0xf4236ac0f30321 0xf5c43047d9877a) (w 0x11ec2ee486d802e 0x21ee0d880e090f3 0x10440a8487d836a 0x21fe0fe84288823)))) (q (q (q (w 0x10021e9c20707a5 0x1fa4201487f90fe 0x4ec0fc47e987b6 0x3bc0d880e11103) (w 0x71c371873702a6 0x220e0e386e281df 0x20da442c1e109ed 0x58443d483788fe)) (q (w 0x3bc441888782ca 0xf8c32740ef8e6e 0x11e41e147378c82 0x222622c86249107) (w 0x21f2445c1210d51 0x175c132888d8fbe 0x12041e3488f81de 0xd9c14085ae9123))) (q (q (w 0x224e1c4875c86cf 0x6c407081610e25 0x22562e98713836a 0x18c244bc4590c95) (w 0x47a44cc5d106e6 0x1f4c2f441318262 0xffc11887ce9137 0x1f3e1f1846e87ff)) (q (w 0x175a132c2650a0d 0x15b42d7489d8902 0x7a40fc456d8e92 0x7a405681d8913f) (w 0x228e09a81f89143 0x175a452c28100a1 0x12542ae48a788fa 0x7e40ab83668abb))))) (q (q (q (q (w 0x154c12a83710bbe 0x17942b585710d96 0xd841da4367911e 0x6a40d681d9062e) (w 0x176c2ef85e10fd2 0xc74193832f07c6 0x17741b3847108de 0x120c2f183c70e32)) (q (w 0x125423e85e70902 0x223c2f285310b4a 0x3840f381b90bd2 0x228c07785d70362) (w 0x175c0d880e103ce 0x6a613281b501de 0x15021b0c15d0b29 0x21fc12f4367857a))) (q (q (w 0x126c3ce84f68a63 0x21fe150843e8a83 0x1762451c16501e1 0x11e42f148a9840e) (w 0x1232456c5e71157 0x127422c83e30202 0x6040d141018832 0xdf41bf8832915f)) (q (w 0xd9e1de83669067 0x165a458c3f11001 0x1d943d346998d32 0x22ce03d83168ecb) (w 0x334064802b0079 0xb2e07782ca807b 0x176245ac0a50b75 0x128c1d348b78736)))) (q (q (q (w 0xad424c48b9865e 0x22ee152843e856b 0x1946113822f0ca1 0x22f6077849d0b1d) (w 0x69a2c5c0ef0b15 0xaf414b417f82fe 0x22fe20c871c852f 0x7e2460c16703f1)) (q (w 0xa2c2c948c382d6 0x20ec1ac48c5893a 0x231e07187e89077 0x13fa33fc67f08dd) (w 0xdd428148c986ea 0xddc46448cb86ee 0x116423083c09193 0x52c00680ec919b))) (q (q (w 0xd4c16f874081db 0xb7e2a4840a8297 0x212a1a9c3710755 0x92413d47418492) (w 0x233e07786669097 0x4e6358813904bd 0x234620c82df1179 0x139241fc83f0931)) (q (w 0xee2123c6c5048e 0xe1c28948d38546 0x101c1ac48d5876a 0x7b407044078922) (w 0x7e40f6886691af 0x38c0a748678376 0x219e27a886691b3 0xa4e24e829306a5)))))) (q (q (q (q (q (w 0x13921a9c295057d 0x4f406248db88f6 0x237e2dc866c91bb 0x237a3f0c7e10fe9) (w 0xbbc06648df8066 0x14fe077853e85df 0xed41db83470a25 0x162e0c0858a91c3)) (q (w 0xa6632a829904f5 0x80a471c41d07d1 0x10f437888e584c6 0x22ee0b988ba91cf) (w 0x13ca474c0e50341 0x14b2279c0ef0232 0x1d8c35a452d82b6 0x1dd43b183b891d7))) (q (q (w 0x1d8a476c3870712 0x23be1db83b90712 0x3641df845b0895 0xbb447348f18a6a) (w 0x23ce18e83b291cf 0x234247ac1190395 0xef422748f7877a 0x1ce611d873891f3)) (q (w 0x23ba47dc7630769 0x38247ec38709fa 0x6d40f588ff9186 0x11642e749018362) (w 0x240e090825e8b9f 0x1692482c49d0c6d 0xa1c338490780fa 0x184405285c09213)))) (q (q (q (w 0x1b4c12883589217 0xd661b7879b0cde 0x2e600180050171 0x22486c077018d) (w 0x1922057c0b3015e 0x214c21a47258e4a 0x24461ee85e0921f 0x15d21e9c0eb07a5)) (q (w 0x113a17cc27105f2 0x12aa489c181057a 0x129a255c0a70152 0x50c21d42bb8576) (w 0x129e09a80e08877 0x177a3ecc0eb0fb1 0x1f3c3244915893e 0x183a48bc63d0c8a))) (q (q (w 0x2466303860b0f9e 0x179248dc16b098d 0x2194318436186c2 0x247630786490ba2) (w 0x247e30581190c89 0x230a437c86f0b29 0x3442dd48c383ce 0xde42e840d18b4a)) (q (w 0x213642685e89243 0x165406ac0d50b49 0x24963d580e09247 0x1e0c2f349278b96) (w 0x23760f688dc9253 0x24ae0d6831107bd 0xe2a496c82f0631 0x114c340492f84ba))))) (q (q (q (q (w 0xc063c982170602 0xda2209c4130add 0x1e0c32540b38166 0x24b610b892c9263) (w 0x1f0c3ff87410d81 0x204c41786810e6a 0x19323a0c7e9042e 0x190c324872511ee)) (q (w 0x193247bc60f0c9e 0x85c18c49319262 0x24d61f188389267 0x21e249bc2170d0d) (w 0x17a449481a909f2 0x1652494c1a90372 0x24a406880d51202 0x6e42f440938126))) (q (q (w 0x24e049832f01ab 0x36c0b883f504bd 0xad41dd88c687eb 0x10ca463c11911a2) (w 0xf8c39848d1921e 0x191444b844c8e63 0x106434d490f8c96 0xf6622c83d88d37)) (q (w 0x24a631f86410c7a 0x169249cc4190f3d 0x184a049c093036e 0x10ec0fc46138082) (w 0x8cc011443b82da 0x1b72011c04f00a2 0x504011404f83da 0x168402086188467)))) (q (q (q (w 0x73607781cc8dbb 0x7420e7c0ef039d 0x3bc0e541d181de 0x14be077852e8397) (w 0x1cba138c39b04e1 0x1284330472f893e 0xa4e1c982928cc3 0x20ea1c9c4a10e61)) (q (w 0x3bc335473181de 0x20ee077883e8cd7 0x402247c0ef091d 0xe7417c4101877a) (w 0xe7624d88d085f3 0x22ba408c811104d 0x7d4474482781de 0xe6e1cd8708907f))) (q (q (w 0x2032384c0ef11e9 0xe642b1422f845e 0x158e24e85928733 0x18fa158c1ff0561) (w 0x18d22c9c64d121e 0x1c64336480d8832 0x22be2f485e70352 0x176c468c3270b49)) (q (w 0x1782457c5e9115e 0x5241e848a99152 0x1bdc33383bd0816 0x1064330854d0cae) (w 0x28c0bb81d88293 0x23d63c3834e91d3 0xdcc2df490f8772 0x154c1ce493b8c06))))))))) (q (q (q (q (q (q (q (q (w 0x1bc447a493d917a 0x110411a890e8de3 0x62445048f58772 0xe1c17783b48313) (w 0x22860da80e085df 0x18ec31c85c50a81 0x22be0db88ae927f 0x25060f381e501c1)) (q (w 0xee24a1c0930bbd 0xdfc2898945857e 0x21ea4a3c8e106fa 0x252e0fc894982da) (w 0xd1e1da83470fe9 0xabc0b986f10771 0x1dc63b8890e8de3 0x18aa3fac1b9115d))) (q (q (w 0x22be183874f040e 0x20e431a88c70cb1 0x16e430280ef08f2 0x16e60ab863b0c6e) (w 0x1034076825109a9 0x3bc20c81190b5e 0x1e3411c84fe81db 0x122c0f188cd01b2)) (q (w 0x16fc37b86cb0e92 0xbbc2a6854f1276 0xa043ba85af05b6 0xee20f1c6030832) (w 0x17fc0f182398ee2 0x3bc304860f0082 0x1a8c1f783ed08f6 0x183c30484190d4a)))) (q (q (q (w 0x165c300867d0c16 0x19e20f1c47901de 0x117c1f783ed051a 0x1da4239856308c2) (w 0x182c33e85970c12 0x15a430085a70c1e 0x117c07642ef8cce 0x19b41f783e307da)) (q (w 0x1514333854d1072 0x13562c784db0f36 0xc741dc82810ac5 0x1dcc45f44db89aa) (w 0xad426d86430832 0x1514333854d0232 0xc9c49a44db8f36 0x136c32485b30c7a))) (q (q (w 0x188420c866089b7 0x153426d86270c3e 0x1a741e044db8cce 0xf0620c88bf0d3e) (w 0x3641ce828d09fd 0x118422f83ef07da 0x16cc19387691072 0x231c32486210b3a)) (q (w 0x15a42a6819f09b6 0xa3617785e50cce 0x5ac09e81e308f2 0x16e40ab887b025e) (w 0x6d40fc81b708fa 0x6ba0f1c0930fea 0x78a177c4550f9a 0x18120f1c1b51296))))) (q (q (q (q (w 0x19121cec63509e6 0x243a2cbc60b09e6 0x24ec35e856d0502 0x16760fb81e28adb) (w 0x18140ed847b0ad9 0x6dc304860b0126 0x1ddc0da80e103da 0x1fd40f1859d08fa)) (q (w 0x16e637188388adb 0x1d2406c825309fd 0x1514230845f119a 0x199c3cd866d0af2) (w 0x16e41f183ed0dc2 0x19f4097856d02b6 0x183c30580e10c12 0x1ddc0ed81450c02))) (q (q (w 0x167423e81b7036a 0x13522b6c7f503c6 0xa3431d86350b56 0x1a92146c0ef033e) (w 0x18cc31d86350b56 0x24f226dc0ef09b6 0x1da4230845f114a 0x15341e086210b66)) (q (w 0x151433385790ad2 0x136c1e480ef0f36 0x24c0cf828d0bd2 0x21ec0a0812f0886) (w 0x1fd423e856d036a 0x17940f1859d036e 0x73c34e8854851b 0x136e20c84f30232)))) (q (q (q (w 0x214c27f837b109d 0x117c41c80d907da 0x16cc3b4832708c2 0x15a426d8621124e) (w 0x1e6c27786670af2 0x56c0ac85e901de 0x1ddc0ed8443033e 0x1fd40f181b7036a)) (q (w 0x20e4081818482b3 0x4bc193846100b2 0x3842da8769039e 0x1934311891f0b2e) (w 0x15a4277828d02b2 0x15b407786670f36 0x1ddc0ed8443033e 0x167423e81b7036a))) (q (q (w 0x20d202cc7f503c6 0x11e402c4159814a 0xa8434c40598fea 0x3840a188f5055e) (w 0x18140d881b703ee 0x6d423e81e30126 0xbba0adc7f500b2 0x5dc22b82b501c6)) (q (w 0x16ac1ce88df0232 0x145c31d861d0c6a 0x1bba0c2c0ef0b1a 0x11e43bd873b0852) (w 0x6dc02c81b50fea 0x20ea0fbc1e303ee 0x20e4081846110aa 0x61446f8119025e)))))) (q (q (q (q (q (w 0x18d407085ab073a 0x67c1e181f70c76 0x78c0ed84430126 0x1fd423c81b508fa) (w 0x6dc0d8815b01de 0x13c43285c68207 0x61631a80e10c52 0x16642e182f91215)) (q (w 0x163c28681191076 0xc9c2d941f781de 0xed41b581f70c42 0x24741f08839063a) (w 0xa84070804f0876 0xfcc378890f0502 0x13bc081847b030a 0x11f40ed80930f36))) (q (q (w 0x1fd402c8479036a 0x6dc0d8815b01de 0x294315405983c6 0xef406e41038b92) (w 0x20e43c1873681bb 0x187c19385b082b7 0x78e0f08928830b 0x7de2d188850b6d)) (q (w 0x2282146c5310ddd 0xbbe3bb81f903ce 0x225217cc1110fd1 0x21bc2ef439d80b2) (w 0x7e409d81ee8853 0x228222fc8870eee 0x221c3bb81f903da 0x1642e9839d08be)))) (q (q (q (w 0xe760ad893080b3 0x76c3a48729085d 0x15c40fc86cb0aa6 0x1a9423981570ad6) (w 0x1b4222fc3e30832 0x11ec44c44db910e 0x7b4364450d909e 0x97c401828c8a63)) (q (w 0x18d432c81488adb 0x18e431b86330c76 0x18fc0ca83e88293 0x122c2b1841d0b26) (w 0x11642a0846f122e 0x234c0ba85e7025e 0x1a8416d82e90f5a 0xa041b584830d7a))) (q (q (w 0x1c6c18e83b9076a 0x1e6c1ce85690af2 0x52402c81a90cce 0x17a40da81570126) (w 0xb6e3ea855082eb 0xf8c20c84590862 0x17cc2f585f10bda 0x1ff410145978bde)) (q (w 0xee41da83870702 0x1e413045998ef2 0x38409a82030312 0x6d42cc83330672) (w 0x5d40a481e90362 0x1640ab85970126 0x18dc1ec863480f3 0xf8c2f041358c72))))) (q (q (q (q (w 0x10c434d846e8293 0x199c2b4854d0292 0x1e603c82ee8293 0x18ec22c86590cfd) (w 0x1e20bac6390c6e 0x6dc389847d0902 0x181c0f185c880f3 0x1b8c0a485e48313)) (q (w 0x55c0d8807909f6 0x52444388f68293 0x94427f414980f2 0xcc408c80d9081a) (w 0x191c306869f085e 0x1164230869b0b6e 0x78e1f1846f05c6 0xcac0be88e30e39))) (q (q (w 0x164c305846f077a 0x192c44b86450b6a 0x4bc2cc818903c6 0x151438d831d01c2) (w 0x5d42a685690af2 0x1b8c333879b073a 0x1e402c85d30126 0x78e0da81b70362)) (q (w 0x198407f8029023d 0x154c1e884090816 0x15c40ca86570dee 0x4bc48c855d0ad2) (w 0xf8c20c83bd066a 0x182430380e108b2 0x3fe077860d0c16 0xcbc14083b902e9)))) (q (q (q (w 0x116434d85b7085e 0x11bc1ce831d0a9a 0x6dc1f186670ad2 0x6d40f1814501fe) (w 0x62208fc0790362 0x199c2bc865b0b32 0xdec3cf4189863a 0x16641f485cd083a)) (q (w 0x1974237832b02fa 0x19142da85930c16 0x62408f864b112e 0x1c6c18e80e1025e) (w 0x199c3cd839d0ad2 0x1640f1814501fe 0x6d40db81b100f2 0xb9422e867881ff))) (q (q (w 0x784427848d04a6 0x47c3d585d0823f 0xef420c83e707ca 0x15244678579025e) (w 0x23641e8411f917a 0x15242058113023e 0x22f420c83bd0cf6 0x183c32488f701c2)) (q (w 0x3fc327864d0c86 0x1e40d881b50292 0x124423d893a81ff 0xdcc23d862a823f) (w 0xee4406412f909e 0x198421a831d0502 0x199c2a683e3126a 0xcac06b80ec8293))))))) (q (q (q (q (q (q (w 0x16c426a83c10662 0x15140a486070c7a 0x1e6c26e854d0af2 0x1b8c04984990cce) (w 0x1e40cf84fb0ba6 0x6dc0d880ff0886 0x7b408f40d782ae 0x35c07f81f903b6)) (q (w 0x6d40d880e10832 0xee430240ed80f2 0x11cc140831d065e 0x15fc2a9865f085e) (w 0x1e42d380ed0b02 0x3b620c83e3036e 0x76c3a488d70b89 0xa0423d81f90772))) (q (q (w 0x24d41e78579063a 0x3fc07680ef0cce 0xf8c06b81b50362 0x14bc0bb845481db) (w 0x7b41c885cb0592 0x18b40fc8779076a 0x11bc31a845708f6 0x12e42b4831d065e)) (q (w 0x3bc24c8667126a 0x3b430485b301c2 0x3fc03c83c300b2 0x35c0da81b70362) (w 0x24942e440ed87c6 0x10643338579025e 0x3b4303863d01de 0x6d40d880ff00f2)))) (q (q (q (w 0x174206bc5e501ae 0xf2c15a40ed8a1a 0x10c42e98725117e 0x7b40fc815702c2) (w 0x3b40d881b501c2 0x199c2a985490af2 0x106430780ef117a 0x35c321864d0c92)) (q (w 0x11ba06bc07901fe 0x24ec27b40ed8b9e 0x5840fc847f03b6 0x15ac33386cb0dc6) (w 0x38422c89190ad2 0x14b421740ff8c1a 0x47e1f1846f086a 0x19042e481e10a81))) (q (q (w 0xdac0fb8331023e 0x5d41dc83b50502 0xe7418e81b70126 0x3bc33385790ad2) (w 0x6d407f88bd0aa6 0x4be03c80d70362 0x174c092c1610249 0x6c406b80e1025e)) (q (w 0xdac2a0412f836a 0x17341da81e10293 0xc74097865d0c96 0x35c07f80ef073a) (w 0x1e40da81b70362 0xee4140811e81ff 0xc74198854d0ad2 0x3fa08fc9350cce))))) (q (q (q (q (w 0x47a07fc0d708f2 0x38429885d30dc6 0x47e30385a70c0a 0x56c0ba831d0b31) (w 0x3fc049811f01de 0x6dc0d8805900f2 0x35c23c85e5036a 0x4243a040798bd2)) (q (w 0x35e4098257125a 0x18140f0879d0269 0x78449f40ff8b8e 0x35a084c5c70c0a) (w 0x42208fc4c70826 0x131a07fc0ff08fe 0x562084c3c701ae 0x178c2dd85dd06e6))) (q (q (w 0x35c269412f8bae 0x16403c8481078e 0x4d446180e0826b 0x15ea09ac1b50362) (w 0x16ec20c871903c2 0x17942eb85e30bce 0x144c3ae806e82b3 0x22c011406f8552)) (q (w 0x562011c05100de 0x1c2a037c1350dc6 0x85c1ee86df035a 0x3fc35e8403098e) (w 0x504011415988fe 0x6c4070816b03f2 0x3fc0ac81b5036e 0x174c371809300de)))) (q (q (q (w 0x1e402c81b5026a 0x1be09785e48047 0x85c1ee81ad0601 0x11ec03785d28127) (w 0x8e011847908fa 0x53c0ea81370e1d 0x8c07a888703f2 0x42402c402380f2)) (q (w 0x174c08f80790ba6 0x21ea037c05900f2 0x8c0da806f10be 0x24c39a86d680df) (w 0x1e402c81b5098e 0x8c03789010ba6 0x8e2f4807909b6 0x5243fd406f911a))) (q (q (w 0x175c2dd85e703c2 0x1644a18023111e 0x13c43e405980de 0x21ea02cc0590046) (w 0x1642f4406f809e 0x1ef436b84c680b3 0x24e1b9888480f3 0xee41db817311cd)) (q (w 0x20ea03cc7bd00f2 0x17740f08119116a 0x174c2eb85bb0bc6 0x16423e847908f6) (w 0x16601181b500de 0x6d437780870ad9 0x6d4377841102d2 0x1b44011805902d2)))))) (q (q (q (q (q (w 0x8e011805902d2 0x16942dd80cf0b29 0x1be45a85dc80b3 0xf1413d813f0855) (w 0x21e095824b02a2 0x185a07fc31d1165 0xaf447c4109840e 0xc1c0848640823f)) (q (w 0x15d42f141098e9e 0x1c9c13e412b8bb2 0x178c1cd85d8825f 0x52616082ba826b) (w 0x20da0acc2a51095 0x3ce07980030906 0x1d8a0adc7450065 0x10642a141758482))) (q (q (w 0x17720c4c493117e 0x84412d419f916e 0x6b6019857d0542 0x178c2dd81e10201) (w 0x4062f385d708fe 0xe0442e83610311 0x179c1f183bd0202 0x17a42eb85e50bc2)) (q (w 0xcc23f85e30372 0x174c0dc81ad0d8a 0x3e423d86c508fe 0x1b1423f847b078e) (w 0xbec03440f381e6 0x120c079406985ee 0x3e63ae803281e7 0xcc07c829504ed)))) (q (q (q (w 0x3cc04582190632 0xc6416382148203 0x626019875d0f4e 0x1b542e988710065) (w 0xcc080818906fe 0x11ec079808b000a 0x40627280f38906 0x67c080808b10a1)) (q (w 0xb5c3af408b81e6 0x9f2079c005047e 0xcc16487750622 0xc3c26f875c8203) (w 0x22400480330772 0x3820c4c19f0116 0x6aa0d6c4fb0d8e 0x1dd43ae83b505e2))) (q (q (w 0xf0c0808189052a 0x1394019819f08f2 0xb243a5410188f6 0x11a20c4c2950eea) (w 0x206422a833b0666 0x62e019818b059e 0x1d2a0d5c2c9101d 0x62c00481ab0a66)) (q (w 0x22c0c484790786 0x139401981010e9a 0x40623d819f08f6 0x17842f386f90bc9) (w 0xbfc2c482668317 0x1a433286730ad2 0xf8c2f386ed0e32 0x1eba034c5e30bd2))))) (q (q (q (q (w 0x99c2368205056e 0x195c2c4865f0f6a 0xef424985790afe 0x6c612a81ab87c6) (w 0x3720dbc2b704cd 0xc7419d85e908b2 0x11640d840dd8066 0x78e19c88168363)) (q (w 0x1e920dbc1b70625 0x8dc2b8827b0aa6 0x124c18e86f90cca 0x18940ad83e30832) (w 0x178c2f480691112 0x40436285e10bca 0x20f4019406988fe 0x7de13c867282b7))) (q (q (w 0xcc199877502b5 0x5442e9415b80d2 0xcc1bf835c8423 0x1a40ad8033076a) (w 0x2bc0f085c082b7 0x9b411b83690bfe 0x37433986f9056e 0x37622c83bd063a)) (q (w 0x15341028589036d 0xecc140842f0a72 0x6ac1b5848d01ba 0xef422c81b10832) (w 0x178c2f385e907c6 0x1a40ad85e10bca 0x40404580330926 0x1a60dc847f0906)))) (q (q (q (w 0x137c18d80890011 0x3760cf84e50116 0xc2c133881f0bc5 0x56e0cf84e5056e) (w 0x19cc1de87bb0bc5 0x16240ad80dd040a 0x1dd422c846d0ad2 0x124c18e83330eba)) (q (w 0x179c0cf84e50066 0xca06ec5e107c6 0x4042f280dd076a 0xec443140dd80d2) (w 0x208c13d415b8066 0x3740ad83b88357 0x13940cf803303c6 0x3b20dbc10100d2))) (q (q (w 0x197c2eb84f703c2 0x10d42a785510d96 0x2404385d306c2 0xba41c383170112) (w 0x6dc14082a30eea 0x6c42f1848102b6 0x124c1f180dd06d6 0x78c2f385e50bc2)) (q (w 0xcc08084e5033e 0x1a606a808b00d2 0x1fda043c22f0565 0xedc13d8751048e) (w 0xcc15086fd0d5e 0x37603480d589ca 0x8343ad82630a49 0xce428e40ed84fa)))))))) (q (q (q (q (q (q (q (w 0x1a401982a10676 0x80a080c47f01ba 0xdfc1be8363053a 0x1a401981010e8e) (w 0x7cc3ae410181ba 0xcc150833b0672 0x3b20adc0dd00d2 0x1d1c06e82a10372)) (q (w 0x6de019806902b6 0xc5c04487b90011 0x6dc23c81e30356 0x374080815b0e8e) (w 0x1a401982a10116 0xca06ec6c50113 0x8ac3c84101876e 0xdfc3ae847f06be))) (q (q (w 0xcc034819f0202 0x1f6a0adc0dd0112 0x2240cf84fd0eba 0x56c15382ab01ba) (w 0x402034c03300d2 0x1b1427280331066 0x20ac004408980d2 0x22436b806881bb)) (q (w 0x80c109873c82b7 0xdfc1be875d0357 0x22403480330202 0x174a044c15b033e) (w 0x1a407a815b8f7a 0x56a0dbc0890066 0x6dc1ed843702a6 0x67c034847f078e)))) (q (q (q (w 0x11ec04480330542 0x22401982a1033e 0x174c34686aa836f 0xed41998513098e) (w 0x1a4019847f078e 0x67c36281b70112 0x6aa0f9c19f08f6 0x7cc1d8837f06fa)) (q (w 0x1a401986c5033e 0x24ac3e141ab8112 0x7cc20983c683e7 0x1a410b875d0632) (w 0xcc04481ab052a 0x125c26c85ae83e7 0x84c08c85d68427 0x174c071821386c2))) (q (q (w 0xbc04786e50322 0xa04034808b000e 0x22401981ab0546 0x174a047c1b70bca) (w 0x6bc07180f50426 0x23c004806100ca 0x20bc173827306d2 0xa040458845057e)) (q (w 0x139414a82a300d2 0x2243ba81b70bca 0xf1c1da81ab0066 0x1394241847f0bc6) (w 0x156a030c03303e6 0x1a441587c30d7e 0x19604480330762 0xcc03286bf09c9))))) (q (q (q (q (w 0x18603081ab0112 0x1a43ba875d0f81 0xcc04481ab052a 0x18603088db00c2) (w 0x1fec01940658baa 0xb1421740698d8a 0x158427585530342 0x125c24987210aca)) (q (w 0x15c1f6814a8113 0x154c4138255085e 0x15ac2b884eb0d96 0x116404484710ae6) (w 0xcec3ae85e9049e 0xcc24983b5063a 0x1940c086c505ea 0x1a42f284190502))) (q (q (w 0x120c2eb83c70202 0x22623f85e30bce 0xc7419d86fb0bd1 0x179404485e1076a) (w 0x178c080828100d2 0x1a6362803308fe 0xcc19987750065 0x17a40c082fc8113)) (q (w 0x21142ea85e70e32 0x40404485db0bae 0x120c03480610066 0x179a030c033076a) (w 0x3ac098406988b2 0xf5424684090052 0x39c205818102f6 0xef42268205082e)))) (q (q (q (w 0x24dc2f0827d0eb6 0x195c37b85890d96 0xce423885690ad6 0x124c3a3831d0666) (w 0x1940cf84e50066 0x178c2f385e908b2 0x7dc0c5402980c2 0xef42f28459033e)) (q (w 0x35c47985e70bc2 0x67c27280330052 0xf1c03085e30bd2 0xf8c16d842e8053) (w 0x179406b84190bc2 0xf1c01482810542 0x139401984930bc6 0x179c2f48459033e))) (q (q (w 0x90c3ae402980c2 0x22438080dc8113 0x22e01986c10496 0x1394019808904f5) (w 0xa401983b3033e 0x3e4272402980c2 0xcc0148295076a 0xed2014c061033e)) (q (w 0x139401980290676 0x241c2ed402980c2 0x22623d802880c3 0x13941998937033d) (w 0x67c28e80330112 0xcc27287b30672 0x197c3a9408f8112 0x152c2a3807b09d6)))))) (q (q (q (q (q (w 0xeec229878d0f26 0x1b0410b882f046e 0x37618e84970926 0x38c07581530ba5) (w 0x3e613a82050dd2 0x103408981190421 0x195c37b80f9046e 0x1ccc352856902ae)) (q (w 0x179420c80dd0bc2 0x67c23e85d7011e 0x17a418e85e30052 0x19427280330f66) (w 0x23e01983b30112 0x23c14a875d0769 0x224272819f0066 0xca014c02908f2))) (q (q (w 0xcc1bf875d0772 0xec439e40898052 0xdf41bf8203044e 0x22604480330052) (w 0x122c20c80d50bc9 0x178c238856b0d96 0x124c18e82290efe 0x80c36286bf06d6)) (q (w 0xcc014837d06fe 0x1d0c014408f8112 0x23c01980890d8a 0xd8c1ff406980d2) (w 0x6741fb880907fa 0x80c03485e90ec6 0x1b14014837d06fe 0x1a623d80890066)))) (q (q (q (w 0xcc15086d701d9 0x1a40cf84e50052 0x35c0d885e08113 0x178c1e380890bca) (w 0x67c2f385e906d6 0x23e034802909ca 0x96413186c10eb5 0x3543c3820281ab)) (q (w 0xcc01484e50542 0x74206ac069033e 0x19942b984b900de 0x6041dc8069063a) (w 0x12041e285d70226 0x19412c82630712 0x1784019802908b2 0x1e1c01940dd8bca))) (q (q (w 0x17a404580dd0406 0x67c0f1808f01aa 0x1a42f3803309ca 0x11bc33488268117) (w 0x178424083e30bae 0xba43aa87c300f6 0x179404583b10eea 0x78c22c808f01aa)) (q (w 0x139401480330926 0x179c2f48065033e 0x117c2f0408b80d2 0x124c18e83eb0d82) (w 0x178c27285e9033e 0xcc01480890bca 0x1b6401983b900d2 0x226034819f09ca))))) (q (q (q (q (w 0x10bc0bb87890ab1 0x17841e183e308aa 0xbc403d87c30832 0x1dd40c485e50592) (w 0x22414083b10542 0xcc24b84930bc6 0x17a4032819f0052 0x19603484e50116)) (q (w 0x19603284790115 0xcc032833b0771 0x1db2044c06909ca 0x1dd417482f10f86) (w 0xcec04482a10536 0x1a4272819f00ca 0x16a2014c0330052 0x1b400d4033864e))) (q (q (w 0x207200dc0990136 0x22c41f883db020a 0x118c16487be80cb 0xbc422a40698676) (w 0x1f0c3d8406d85d2 0x22619d82e905e2 0x1c3a045c12710b1 0x199a047c1f90dfe)) (q (w 0x1144189409b8052 0x356118822708ee 0x179420c849d0d05 0x17742ec85e30b76) (w 0x126c2b340dd8052 0x178c2f488b50736 0x3bc23c85dd0bb2 0x127432640ed8052)))) (q (q (q (w 0xa401180f98936 0x41624e86148203 0x1a423e80ed0bad 0x3b6285839a80d3) (w 0x1a842eb806901b9 0x11f423c836b0d76 0xe1c27e83b880d3 0x1772098c069024f)) (q (w 0x3e415b812b8256 0x11e411380d50626 0xee442b847d0a0e 0x4c6098806906d6) (w 0x144c15980d50201 0x4c41c483870772 0x24ba034c069024e 0x1fac13840d58562))) (q (q (w 0xa411d85090a36 0x49e49185de8203 0x10f4098c16909a5 0x3541c6804f0f16) (w 0x38206ac47900d2 0x1ddc12f814b8222 0x62e23c817310be 0x356034838d01aa)) (q (w 0x1d220c8c2870bc9 0x15e4219819d8fa2 0x4040cfc4190a9a 0x127c2f28101850e) (w 0xa1c333819e8357 0x127c07781ab0c5e 0x17642ef85e30052 0x1a406a847906d6))))))) (q (q (q (q (q (q (w 0x3840b8843c8357 0x40430541af8f16 0x17fc304849f01aa 0x1a40d586050c06) (w 0x1a623e847906d6 0xa405281e10e61 0x7243a440d58476 0x14842bc840d0736)) (q (w 0x22f42c886670a92 0xa420c849d01de 0x100403c85d28203 0x1e44473817102d2) (w 0x11e41d8833b0672 0x37203cc5df00d2 0x1e42ef833910ae 0x40203cc06908f2))) (q (q (w 0x127c3c240dd8476 0x4c447341018052 0xe2c12e838d0316 0x1a41768079073e) (w 0x62e0ce85ae8263 0x14ac29485530d96 0xa42f28287074e 0x6741cb8644833b)) (q (w 0x1764077831d06d6 0x11e403c8131093e 0x1a623e85d700d2 0x1eda011c0290045) (w 0x109c070407988ca 0x3be21f843d07f6 0xee2098c1c3024d 0xa4467419d855a)))) (q (q (q (w 0x6c638385e48357 0x1ce20dbc0290cdd 0x8ec3c641c98832 0x1cc04180a083a3) (w 0x6460c885d880e7 0xf7a0f1c8c1024d 0x179207bc21d01ee 0x1eb20f9c5e303a2)) (q (w 0x17820fbc2e905da 0x3ac2fe421381d6 0x127c48242158c7e 0x876014858c842f) (w 0x178a113c0290e7d 0x7dc10f42318d9e 0x14ba0fbc0690f5a 0x1ffa049c0930e5a))) (q (q (w 0xc0a10fc8571126 0xa41d6423f8052 0x90e01483a88483 0xd52123c02906ad) (w 0xa41d5424b8052 0x95601483a684a3 0xc2212cc029060d 0xa4182425b8052)) (q (w 0x9b6014835a84cf 0x155a139c0290f05 0xa433642758052 0x9e6014849884ef) (w 0x164214ac0290f35 0xa42c7429d8052 0x82e014820a8547 0x123a153c0290cd5))))) (q (q (q (q (w 0xa433842a98052 0xac601488468557 0x7215ac029079d 0xa426b401d8052) (w 0xafe014879e8577 0x22e2162c0290a81 0xa446242c98052 0xb6e0148406859f)) (q (w 0x158a171c02909e5 0xa41ac42ef8052 0xbee014883a85ef 0x24d217ec0290b15) (w 0xa449c42ff8052 0xc0e01488ae8603 0x422182c0291071 0xa448441098052))) (q (q (w 0xc1e3b381f68053 0x1752184c51904b1 0x5d413d406180c2 0x1a4c13341758542) (w 0x10ec070431b892a 0x206c13d432b837a 0xdcc076432f87e2 0x175c2dd8271116a)) (q (w 0x178c2ec88a90bba 0x9ec00183a081db 0x3b42ed43318fae 0x11f423c87110f6e) (w 0x13c03482810bce 0x179c3f086af0772 0x11ec0de81c101c2 0x11e42bb40ed8bce)))) (q (q (q (w 0x1f8407683b10bce 0x186c1e985f681db 0x12e429743358c56 0x1bb41cc43558a46) (w 0xd601a80c686af 0x1dd2063c381043d 0xee2044c29b0112 0x4fc3c7421f91ce)) (q (w 0x1acc12a413f8f8a 0xd662518323053a 0x15e21adc1bb01c1 0xd2c0ce435d8136) (w 0xdee289805086c7 0x9fa153c119054d 0x1da208ec017023a 0xaf4113437d88b2))) (q (q (w 0xe2e290839a870f 0x96a18dc1810635 0x146412d438d857a 0xd761ae848c8723) (w 0xa8a14fc29f0529 0x215c1a343998ede 0x6ec29d439b8f32 0xe861b88242873b)) (q (w 0xd721d3c5490545 0x20021aec419093a 0x12041c783c7020e 0xea6287829c871f) (w 0x1f4a1d5c09b0ad1 0x8ec1cc43ad8fbe 0xece1b881b68733 0x17a21e2c90302a1)))))) (q (q (q (q (q (w 0x8ec13643cb8936 0x17742f185e7057a 0xea4282423b8bb2 0x42e08584a684db) (w 0xde40db43cf83f2 0xc2414e43d1893e 0x116415f4309840e 0xae615c823e857f)) (q (w 0x9ec13e822907d5 0xe3e23e838e8453 0xeda1d3c3a7081d 0x50c3c542298452) (w 0xf5624e829c87a7 0x239a114c2290d5d 0xa1c17743d98ca6 0x215c3e488fa850f))) (q (q (w 0x17940d8843087bb 0xde01b80ca87bf 0x962065c71f0bbd 0xc9619283e980fa) (w 0x9fa1fbc1b90045 0x6e407c43fd8d12 0x252447343ff87ee 0x1b6c15086af076e)) (q (w 0xfde1fb83ff0372 0x8a114c2a10451 0x6d41fb43ff8db6 0x100624d861887ef) (w 0xfde1fb81b90046 0x100e2f285af0bc5 0x83a121c3230485 0x7d4348420f8536)))) (q (q (q (w 0xe8624f83a083eb 0xdf206ac37301a9 0x1274180437d8936 0x4ae0d4812a8603) (w 0x6a0cfc49d033d 0x1f4c07c401b819e 0xbfe25082fe819f 0xa215fc49b057d)) (q (w 0x6ec1e74029894a 0x58e0ef8162880f 0x1682204c94b01f1 0x504070440f8936) (w 0x5cc3f880510eee 0xffc07c81b5055e 0xffe020840e80a3 0x10409b86a90ba5))) (q (q (w 0x6d443e840f0812 0x14607c805107ee 0x8a0dac1611101 0x126c307402380a2) (w 0xfde24e85cc80a3 0x8a204c49d0961 0x21342ef40238372 0x3c20dcc5a50bba)) (q (w 0x6da078c85b021a 0x17a2086c2650196 0xbea132c5e10f9e 0xeac13242fb916a) (w 0x1ce33180728823 0x49a086c10d0bbd 0x12dc12d44138376 0x194c421441d834e))))) (q (q (q (q (w 0x834097442785da 0x1d241b98878825f 0xa5438c86cb0bce 0xf2c0d485e306ba) (w 0x1a542aa442b8bca 0x41c08886f30856 0x59c2dd80e10382 0x5140f281e903ce)) (q (w 0xc22083c1db038e 0x71e2ed8061064e 0x79647782ad07b9 0x71a083c1071181) (w 0x23520e3c5a50352 0xab63e488770eba 0x1de419d8331076d 0x17540c085d70906))) (q (q (w 0x1eec1ab85dc8613 0xcec0ba80610bb6 0x110c2f0831d069a 0x5d43dd830882eb) (w 0x5d607681fd0f8e 0x8c0ba87630d5d 0x4fc3e94175865e 0x17741b380ec8613)) (q (w 0x109c1bf85db07c2 0x178c3b183490676 0xee41b585e10bb2 0x5d60ba8309076e) (w 0x201a184c0ed0795 0xb12197c3f1084e 0x1b4c16d43318352 0x26c14a82fb0af2)))) (w 0x175c0f082fb916a 0xdac0d4830908fa 0x215c2dd87670bba 0x1abc8ab0886)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(12,693273021171880193123770572810),(13,5679292591859628260814357327429649),(14,38689869460746876463071270),(17,183),(20,4169401058206027333664),(25,7600743172038122463310),(26,8117274542246028517515),(27,8117414164280441520267),(29,75264561576132710451806408),(30,66498447197157976588845200),(39,16174653597),(40,136351925149754),(44,85772108693537),(46,916177787583101432530488442964),(47,13651113095330338922551),(48,117659959230487),(50,75264524655623515695136942),(52,1094496220117393614),(53,779209057533853835),(54,1094498969097773234),(55,119857236893723),(56,1121529363693281496),(57,7933018772341022417032),(58,119311441748175),(60,9187573055923462799541),(67,75264561576121164908560528),(68,75264487721597473333584079),(69,8486344547104015343750),(71,9150422830157999079576),(73,4464630029826597994525),(77,27717009470),(87,120407060603014),(89,8117553796212875042955),(92,119859250946183),(97,9150670557827942441133),(99,8929264586899236511901),(101,15034171485),(103,16107536513),(104,85772108308513),(105,16174669994),(106,3948013102774603825181),(107,74962330121229603585056975),(108,222104838832168),(110,4169446096402129739835),(115,13208413748962376736809),(118,136905372737650),(119,9187564045424129376432),(120,1040455770481967273),(121,8929206034605582499975),(123,1040455773166362759),(124,16644964481),(125,69823804979453883109982342),(126,126456052375686),(127,118211593576471),(128,436899747295903776),(129,8486484144393913065499),(130,131955220815950),(131,12550791313),(132,846824135369716858559388114966),(133,12081045675),(134,8265123229804794609696),(135,109960827576454),(138,32340684347767820887670790),(139,968382784086392978),(142,8634058125025498710151),(143,111829881547431942942285874),(146,15772016813),(147,123155504037921),(149,8634058124473125273682),(151,1085485721925050569),(152,136904231223329),(154,12766200854575686836250),(156,75264524655624065786445995),(157,12685009069),(159,1121528813870252205),(163,127008023109782),(164,34759827421229969580310534),(165,15637840044),(172,1085487920612253835),(173,132506252353710),(177,14020102020550418194477),(186,1121528814071718096),(188,1414162722278776874),(191,93694038682141518159069203),(194,8486466127797655748697),(196,8966131047950527881366),(197,14021182882811719942224),(198,102266796662930),(200,131955220553809),(206,123709555286161),(207,1855545176065015888),(212,63),(213,27717009467),(214,98967791927435),(215,8892384607350803562668),(216,16108044397),(218,1433773),(219,4722803382616404246560),(220,9150593986733437075488),(227,64684246648843011349078095),(228,109411956121219791879364655),(229,1414163272303001642),(230,1414163272303001626),(231,1414163272302936090),(232,13355951674954057736271),(241,1008909682369298465),(242,136904298438801),(245,12684951709),(248,1013431426690441373),(249,13356523701925722153039),(250,11142297321521979711530),(251,69521389070625237620080840),(253,34457559077345613054541842),(260,1540279456911450119),(261,827042477460455760500823244872),(263,127008694198473),(264,11812552750),(265,126447528566823),(266,8855473083357954695207),(267,16107962497),(269,1089990971155439762),(270,28186771518),(271,1085491220087177392),(272,1035947225669755014),(275,4722780864068645797914),(276,16175079631),(277,8597218685024632193230),(279,136905439715529),(280,128657490829387),(281,57128239009920278980599942),(284,9150598488137800474776),(285,104581012674759272432328730),(287,1540279456911474758),(288,12987084341976047943712),(289,106390195037559124419862560),(291,1558296054712647706),(293,1558296054712647754),(296,12987084341976316379168),(297,1630361895557636173),(298,12987084341976316444752),(299,1040455773166624934),(300,1540279456911376406),(301,1540278906820018198),(303,1085496168627437740),(304,1013422628717961364),(306,13873068562589598777457),(307,1540279456911474710),(310,316944992623171196288982704190),(312,12322906976431257542726),(313,66528171720766),(314,576494840855281686),(315,576527280542253118),(316,28992077886),(323,4169446099150103363632),(326,74962293200719305290121384),(329,12987016787981838319633),(330,27918336062),(331,111829918476942290041921591),(332,8855446083207043825808),(334,28723642430),(335,4722888963653842223154),(337,28455206974),(339,4722848400468722704410),(340,940939013525417476616874319901),(341,4722803380417380991008),(342,123709487816849),(344,12765561280206010277917),(346,508965588744929342),(348,6936809416135599331503817682403334),(349,4722888963654916128830),(351,544998784078938174),(354,544998783004950588),(356,12987052816778924785689),(357,1396179110363324454),(359,4169446089253357748241),(365,7708172342584394489531290641326106),(367,1914089222441812010),(369,4722848401019082522671),(375,508965587134169136),(377,1044962121573064870),(379,38689205305888334693007386),(380,9150666052579115155622),(381,386275981831283926873619791931),(382,4722884429816101527578),(383,544997684231733310),(384,522479686363349054),(385,846820508149126327687409426454),(386,576527279736946750),(387,69521536658088626178605256),(388,132506251698290),(394,7933045819780329840787),(397,319423289999960846737145782294),(402,12618009843414642122777),(405,136905372795048),(407,9187568552323835470024),(408,66528171753532),(410,7261672156419722481872720093634607),(415,1121528813870399654),(419,132506252443801),(425,1013429227197423769),(426,1562799102436458525),(427,1094507215703482568),(428,4464548965584940433470),(429,11544101017),(430,522479686363103292),(432,131951059410991),(433,123708548259985),(445,1013426476203253900),(446,1693419988063019033),(449,121510733349021),(450,7674696813960605532305),(451,38689869393186286123597850),(453,15827788350986566361114),(454,12618090910408099020822),(455,1044962119693811886),(456,1932092074401251350),(457,111225640025575111036100625),(458,12618009843415447429145),(459,4169401060405654708286),(460,38689611206323248063561770),(461,132506251927705),(462,56826413423919739589304466),(464,1585320401255989280),(467,4722848421910810181674),(468,22482518078),(469,25301090366),(470,16712081595),(471,1049465171377447046),(473,4722803382066648432672),(480,517290349550164463064450039035320150122540),(482,8892384613396708196527),(485,2031745),(487,12617941163),(488,436893148481060893),(489,130307833176253),(490,28723519550),(492,132505983983792),(495,13577884630812250144816),(500,12617969311017995788313),(501,121510599155912),(505,1085496168560730313),(506,132506856513705),(507,131951865372700),(510,13893214406),(511,1116971881082773551),(512,136353267327054),(513,1657456619971805232),(515,12617867417),(516,1080943084063809583),(519,136349106577424),(520,9150620958850762547262),(521,123157450194977),(522,12987016787981905813536),(526,215426352397781691466688806934),(530,9187564045425740357849),(532,123155772473377),(540,1121528814205796553),(541,16175136941),(563,132502963200081),(596,213308745809960),(597,1824007880823758854),(598,3911169165215450349574),(599,224853617901608),(601,3449143),(602,9664323631),(604,3547451),(605,1630414672786972770),(608,3514649),(610,3318043),(611,13825605679),(612,3547421),(613,216057524879400),(614,218256548134952),(615,3187043),(616,3187015),(617,13825851536),(622,3547439),(624,3383607),(629,3547447),(630,13577312604388730871887),(631,3416379),(634,11879702681),(636,436899197540089888),(637,12081045679),(638,132506252378321),(639,222656742391880),(640,284754017687187866719820660758),(641,224306009833544),(647,3514703),(648,3187027),(649,123709286916241),(650,2842967),(651,3449175),(652,3514711),(656,3514715),(664,11745468573),(667,9187519004480523329683),(669,56826413423925238221193362),(670,3449191),(671,11585073225236054728730),(674,3416427),(676,3481963),(687,3449203),(695,127008023109834),(705,7969898747490334834823),(706,1433769),(707,34760011924706101771681818),(727,1657386792460615728),(777,1035941170838364177),(808,1094495120404390089),(809,14832836817),(810,13893189833),(813,9150621011629736509529),(814,9150666047626010296409),(815,3449209),(817,119311441690777),(826,8855473062466563088465),(827,131951059804241),(829,3481959),(832,9150666051479267770566),(834,1085495068646342832),(835,119311240388806),(837,1085496164869308585),(839,116562259992721),(843,1040450275608043655),(848,1013429777423040668),(851,8486321992267675230262),(854,127005338452103),(855,132506252411087),(856,1121528814205984944),(857,3514721),(858,132506252411081),(859,103915661418669),(860,2842939),(861,121510666248348),(862,123709689503900),(863,1013431426891784399),(864,1040449725382910154),(865,1013426478418354376),(867,96768768712843),(870,213310893555784),(873,3416411),(875,127008023118031),(877,16644833409),(878,1117005966950203439),(883,8929260079443331440723),(884,13208413754460270542886),(885,128650578813027),(886,133056611278947),(890,1080987070167130256),(895,136351657074840),(896,118211460325511),(897,8080646800016091431062),(898,1532010),(900,11585037196439035723823),(902,7969961829223346929810),(906,1918659564040838266886),(907,1693419988130209817),(908,16643956851),(909,3416435),(910,13355929156955920621615),(911,14630527069),(912,1666398390298755122),(913,1794106),(915,132505379938511),(917,13208332681418425950255),(919,1711431637323751453),(925,74962293182682366792278184),(930,123709756735695),(932,1711429987989159996),(935,12618090910408166268950),(939,132506722107561),(940,96768768565387),(941,9150670557827942711496),(942,123709622509772),(944,1085497267669557424),(945,136904298930380),(946,8154433776310325674119),(947,123709890977992),(949,83571004678233),(954,123709286916303),(955,1482928),(956,15101264077),(958,15101296841),(960,123709823754385),(963,15101239504),(966,1630365194696540234),(968,1085496168627806416),(969,1040449725517127830),(970,1558298803491651610),(971,13892198475),(972,132506252288153),(976,1085496168627699916),(977,16174710961),(980,113813010128967),(984,75264635363109005894017224),(989,129206576603341),(993,1040450275608510671),(997,132503232192680),(999,13872528070710125273191),(1001,2039980),(1004,108203104088588605979025455),(1006,4169455099202062680104),(1007,16174768301),(1008,136905372737756),(1009,1666456664415027250),(1010,1693419988130340905),(1011,931037904200553343609918537827),(1014,16711516328),(1015,1925234),(1016,16174776465),(1017,132506722107537),(1020,1085495067505197165),(1021,132506252443863),(1022,1089990971021205705),(1024,8560329705972183711912),(1026,15637799081),(1027,9187568552323835470040),(1028,1121529364297220297),(1029,1085497818096238769),(1032,108207753172555520635887714),(1034,13893156939),(1040,132505044304017),(1041,121510196502728),(1042,120410684907718),(1043,1396179110363324438),(1044,13355924648406880313355),(1045,1040450275608486035),(1046,1040449725315375251),(1048,15200693644017212915800),(1055,1396146124410445865),(1056,896308694488260742),(1058,1121520016837714127),(1060,16711655611),(1063,14020102016151365050397),(1064,118211392749703),(1065,4464621032526035189812),(1067,123709890822301),(1068,1035927981598785670),(1070,123709823770769),(1071,11611119761),(1072,1049465169229701254),(1075,11745337497),(1076,1409177),(1077,11409866798),(1078,128106460790951),(1079,85771571437601),(1081,12081045649),(1082,1013430877001801935),(1083,123709488234700),(1087,1085495068646301872),(1089,16309338339),(1093,132503701938349),(1096,16242204859),(1101,1409144),(1102,1925178),(1103,12550799517),(1105,127005338452137),(1107,1990714),(1108,126457662332999),(1109,1990762),(1110,933994),(1114,85768014356507),(1117,132506722099345),(1120,12617900177),(1121,12550774929),(1124,222657614946376),(1125,224306882388040),(1128,83571004612695),(1129,123709555335313),(1134,797232252337733780),(1136,123709823328401),(1138,130306960687304),(1140,846779545691775003),(1141,1121528813467566281),(1142,1121520017106133149),(1143,136904298856605),(1144,8195009592078595304595239553302568),(1150,1121528813467705501),(1151,103366173982865),(1158,8117526745474831425676),(1160,127556637737062),(1161,111829881506892948957519927),(1162,1835137),(1165,113261577347119),(1168,1116978477548707933),(1177,1040450275608486038),(1184,12685107368),(1186,123709018439833),(1187,123709756219537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c2bc884f114d 0xd5c2f281b1093a 0x16ec1b581a908f2 0x11140e8435790ae) (w 0x12742ee85d90256 0x14dc38643678bc6 0xadc15e85db0676 0xad43d4825a87bb)) (q (w 0x1f0c1f085db00c2 0x262038c1a900e2 0x26618e833b00c2 0xba416b882b05a1) (w 0x2f411b809900e2 0xf74123824b0176 0x1d240e185a506ce 0x15e436985450a32))) (q (q (w 0xa5414e8719097e 0x178c1e383010136 0x1d9c2ee836b0352 0xd5c2f388570b76) (w 0x1c62f2849d0046 0x22d415886b90a7d 0x604049409983c2 0x1b4c154889c8127)) (q (w 0x26c2bc85e7052a 0x9e425c87670bba 0x2f62f2849d0352 0x1c442b85bb06ae) (w 0xdac19885e680e3 0x1c41ab832f0bd2 0x11bc1f0838e846f 0x7e40b4809b0ad2)))) (q (q (q (w 0x8dc0ed85e90352 0xf2c38c80930bae 0x179c038832f0bd2 0x177401185d506ae) (w 0x1c642b85bb0ece 0x24e15f84170eb5 0x6a40fc81db0589 0x56c04942378bd2)) (q (w 0xdac0d4823702d2 0x24e2f385e900e2 0x6a404984110bc9 0x179c38c83cb00e2) (w 0x15e43a487048127 0x6a42f2849d0136 0x215c05e85ba82b7 0xe1c474811e817b))) (q (q (w 0x115c08987b10bb6 0x6c437683010816 0x56c0ed80bd0bc6 0x151438d82a90bae) (w 0xa5429085790972 0x12741ea809b04f2 0x17741b581a90bca 0x179c42b85bb0ece)) (q (w 0x2f604980710bc2 0x47e19d86af060d 0xaf404c83ad0bad 0x17741b5811f0bb6) (w 0x1c442b85bb0ece 0x8c2ea80930bce 0x26623c8093817a 0x9b445540bd82ea))))) (q (q (q (q (w 0x2f414082a10bb2 0x17740d4811f0bb6 0xc2403885e10ece 0x229a05ec0930886) (w 0x1b4c04c8135116a 0x17741b581a9052a 0x110c18488570ece 0x23943ad40998126)) (q (w 0x1c404c82a10f0e 0xd5c0494071817a 0xac428a825a8133 0x22a41c640bd857a) (w 0x17a208fc5dd0bce 0x1fc0bf415b91a2 0x5d61fa87ca80ff 0x5fe30483bd0c0d))) (q (q (w 0xaaa11bc6a70bf5 0x4640fa42d18646 0x1a1440587a083eb 0x7fc27e81fd0872) (w 0x20241fc847708ca 0xdc41ac41fd8692 0xb9e17380a085af 0xed2132c71904c9)) (q (w 0x2242184c8ed108a 0x1464133433188fa 0xb9e17582e684cf 0xf6a045c0030115) (w 0x10b415f42f985f2 0xd5e04d852704aa 0xb0a1acc2730ba1 0x16f439081a300ae)))) (q (q (q (w 0x4cc2578023032a 0x1741df835d05de 0x9e410e84eb0abe 0x15a423787cf07de) (w 0x1b3429a85110136 0xcb41d188cb1192 0xdd41bb83590646 0x174422c84a106e2)) (q (w 0x65447840578b8e 0x11bc3e783ef10a6 0x13fc21184590942 0xb1415f855f0842) (w 0x116418084a1043a 0xcb404d856900bb 0x171c2e884a10652 0xd5c418413380ae))) (q (q (w 0x171c02b81330136 0x15e2e884590942 0xeac22c84a108e1 0x11ba099c5d10942) (w 0x1f9a161c4a107da 0x12843f284a9099e 0xb7414f82bb032a 0x15a421182c300ba)) (q (w 0x4cc04d82c5057e 0x174422c84a10602 0xed418e827280bb 0x174402e805706d6) (w 0xedc1a983b480af 0x4ce15e831a80bb 0x21420cac2b50bc9 0x95e12b80fb0026)))))) (q (q (q (q (q (w 0x96a15ac3fb0ead 0x132428b80c1012a 0x161c12385230a3e 0xbc423b4095857a) (w 0x52a060c3b50d42 0x52e1e287770fbe 0xaee0d4849f0765 0x54435b81bd079d)) (q (w 0x1b5c11c42c38fa6 0x1e043b142398376 0x7a43f842ef876a 0xdfc47587668637) (w 0x87c1db43298fc2 0x52e0b4814a843f 0x4e21a9c32707d1 0xc7417f413987e2))) (q (q (w 0xd66244844a86af 0x179a1abc1a906ad 0x784162436788f6 0xdc622c835c858b) (w 0x4ba1bac47d0bcd 0x220c036412f83fe 0x7fe1d4827080db 0x9c603486510ecd)) (q (w 0x174a043c25d010d 0xdbc36640d381a6 0xa0c12a425d86da 0x1f42fe436d86de) (w 0xc9c318436f8b6a 0x96412d82bd0b5a 0x46424f8604871b 0x126c36e43a98bc6)))) (q (q (q (w 0x3843ad82390757 0x98c21e817102e6 0x1f7c3ae84fd0ff6 0xcec19c833301f2) (w 0xd3c11a87908473 0x6bc1d882ed0376 0x6be1d880f90fbe 0x11d40118145071d)) (q (w 0x12fa11ac239035e 0xfdc00c81a509c2 0x16d42cf836f042a 0x1e8c01184950bfa) (w 0x178c08d824f0712 0x6bc1a685db063a 0xbb410188730472 0x127411c81af0692))) (q (q (w 0x11040674019846a 0x640fc81e707a6 0x8e40d783b108ea 0x6611c81af037a) (w 0x33c15082af0755 0x37e06f83b7037a 0x38408dc1710d15 0x38207cc0f90fbe)) (q (w 0x1b0c1db41718fbe 0x10241a28349020a 0x7040b880e11186 0x6600c80df01f2) (w 0xffa020c0410801 0x1abc4a084010fe2 0x643ef811b0fda 0xc1c138832e8033))))) (q (q (q (q (w 0x41624e85e481bf 0x46e011849d0bf9 0x121200cc0190209 0x6be07681718886) (w 0x14424e860b0652 0x662f181190032 0xea410b83ad0db5 0x12cc16540198032)) (q (w 0x3ac0c081cb09e2 0x1ddc39d80e083cf 0x8561e481bf0386 0x8c0e286ff0d15) (w 0x3543b085f4838b 0xca40a185bd0bee 0x178c0f380e103d6 0x8c0e280ed0382))) (q (q (w 0x6640ed89150032 0xca40d780508033 0x85448a801900a2 0x3561ec87e080a3) (w 0x1020d7c84900a1 0x2504207811110fe 0x10648a8051035e 0x166c30980d50d5d)) (q (w 0x3b422183c700ca 0x51448a80410046 0x3e40f740418796 0xabc1c2405181b6) (w 0x10648a80410eee 0x1043bb81c100a1 0x190c00c860e80a3 0xfd424d81c1037e)))) (q (q (q (w 0x7e402881e90082 0x640b687d28033 0x640b983fe8083 0x8a420040198082) (w 0x6648a80410032 0x1062ee88b50269 0xdba028c49d0c5d 0x41206ac023093a)) (q (w 0x127430540198032 0x81c15e841c81b7 0x302076c49500fa 0xcd412c83e1063a) (w 0x1f8433d851911fa 0x3b40d384e709d2 0x11fc24a80eb040e 0x1f400c84790bce))) (q (q (w 0x91a060c0230bb6 0xdac2e4810306aa 0x1b9c0fe87e110ae 0xac42e040ed8c56) (w 0x1f84290836b11fa 0x69c30884e9057a 0x60407680eb0182 0x179c23f849500fa)) (q (w 0x3062ed801908f2 0x7842c380970129 0x23f42de80a5017a 0x17e43f0820706d6) (w 0x11fc06085f50bee 0x176c00c84790bce 0x6424085d70046 0x109440387e0812b))))))) (q (q (q (q (q (q (w 0x2f600c847907e2 0xa8435787bb0ec5 0x25605e8019012a 0x1abc35a81f70769) (w 0x11fc05e80950676 0x8cc0fc40958032 0x33c043876502d6 0xee40e08089045e)) (q (w 0x22619d83b50ef2 0x76c0e680a500a1 0xfdc27181f909de 0x33c42b81a302d6) (w 0x1de41dc822f0566 0x46c0c08495076a 0x2941fb40bd8bce 0x3b6099811a8183))) (q (q (w 0xdac47680c10a01 0x46c2f383b5017a 0xc7407640bd80a2 0x176c06a8051017a) (w 0x179c04a80db0112 0x64240847f08f2 0xabc10f40198b4a 0x641e5405182e6)) (q (w 0x640e183ca8033 0x1d3c2ed4019922a 0x34a044c31d0676 0x6410840958032) (w 0x2540b080ce817b 0x25600c85d3017a 0xf2c0fc81370fa5 0x642e98169012a)))) (q (q (q (w 0x25613c8019820a 0x1e609f807901c1 0x2ca05ec43b04bd 0x17a2059c2490706) (w 0x11542f340c18ed6 0x35622183c6819f 0x90206dc443031d 0x110c16a40ed8032)) (q (w 0x40e22182d881f3 0x1242082c0190865 0x6412841118032 0x4ce00c82548237) (w 0x9d209fc0190869 0x6404d418f8032 0x68e00c82768137 0xa520d7c0190439))) (q (q (w 0x6414e41c58032 0x79e00c82a2839b 0x8ba0fbc0190551 0x110c3fe41fd8886) (w 0x6ae00c81aa842b 0xea10bc0190555 0x6400e403b8886 0x6de00c81b6803b)) (q (w 0xb8a10ec01905b5 0x6417b421f8032 0x8ce00c82fc845f 0xc1206bc44301ad) (w 0x6442742358032 0x42622181088473 0x179a079c44301e5 0x1a42f341898312))))) (q (q (q (q (w 0x89e00c822680d3 0xe1a095c0190255 0x641d342418032 0x94600c8398848f) (w 0x9b211dc4430475 0x6412142558032 0x96600c83de8487 0xa7a10dc4430435)) (q (w 0x640b142638032 0x71e00c81c682c7 0xa9a136c01905f5 0x110c04942758032) (w 0x43600c810c8127 0x99208fc443023d 0x110c06342658032 0x9de00c82d0818f))) (q (q (w 0x7fa036c06d0bcd 0x9c42f341ff8032 0x21e221808684e3 0x179a00cc01906d9) (w 0x26c2bc407980f2 0xdcc1c581cc84f3 0x8740e742958352 0x296052837303c2)) (q (w 0xb7a0e7c181031d 0x97a10ec1e7077a 0x8c0b4815310c2 0x53409c429d8006) (w 0x19dc0824139867e 0x1c7214fc5e50bbe 0xa862f085e30dd6 0x9d211bc181046d)))) (q (q (q (w 0xde416242758302 0x8141dd86808547 0xed20e8c1ff03a2 0xa6c43b42a790ea) (w 0xa9e15388570712 0x23ba0f8c1f10769 0xe0403442a98612 0x7c41a588568557)) (q (w 0xaf413142af80ba 0xb4619182fe8563 0x13e216ac0d10bbd 0xe440e642d98352) (w 0x9e613c874885b7 0xb2a16fc4190439 0x18404442cb81d6 0xb8e4a280588113))) (q (q (w 0x18c04880151049 0x12240e542ed8046 0x9fc3f7824c8397 0x8c04880150006) (w 0xbb416982010206 0xd8414f401580c6 0x54188827e80c7 0x1c7c180410386ca)) (q (w 0x1c7c40a824a8403 0x17742ef8311056e 0x6a408181cd0a42 0x208c1da4103802a) (w 0xc3413e827f0536 0x5608180150622 0x3e616980f906cd 0xe72081c85f06b5)))))) (q (q (q (q (q (w 0x21a2125c1e9080e 0x8c3e188590246 0x1a1a13ec0150006 0x9f414dc30f066e) (w 0x182c374860e84fb 0x3ac0d381810386 0x14f425985e10baa 0xa62169c023035e)) (q (w 0x4f40b580cd02da 0x5ae0fc809d10d2 0xb4c3f783c3019d 0x21a2067c023031a) (w 0xa9c0b582d383da 0x8c0018091011a 0x80c178890c82d7 0xc4c102820d019e))) (q (q (w 0x1f0c0d480230496 0xb4122803100f6 0x5ac046827d0ba6 0x8c0018091002a) (w 0x1dc16980c4819f 0xb4067812f0406 0x2340b58031048a 0xa6c01180030122)) (q (w 0x8c001808d0122 0x2340358868805b 0x23404e80230006 0x542035c0230006) (w 0xbc01684d309ea 0x8c001808d00d6 0xc04681bf0206 0x1f40d2402d8046)))) (q (q (q (w 0x1ddc2c280e080d7 0x5440da812c80ef 0xf341f089108123 0xd4c11a80e3040a) (w 0x25427585a500d6 0x56c0d481cd0a32 0x882035c46b0bb6 0x6f40ba409d8616)) (q (w 0x14c403b40cf8d62 0x1f0c00a89328207 0x4b432986c0825b 0x6a413b85e8825f) (w 0x5ae0d481cc82b7 0x26a04ac1a90129 0x6a410b409b8352 0x97411181fe82eb))) (q (q (w 0x35a0dac1a90746 0x63a0e6c12d0686 0x6a4080418f8352 0x7fe0d482408203) (w 0x3ee07d82b70fc5 0x692106c083062d 0x6a40d041a58352 0x69e0d481a68343)) (q (w 0x68a10bc1a904e5 0x6a41cb41a38352 0x6be0d481ae8443 0x79a0e2c1a90389) (w 0x6a400e41e78352 0x6de0d481b6803b 0x8ba111c1a9059d 0x6a417f422f8352))))) (q (q (q (q (w 0x9160d483008483 0xa211ac1a90469 0x6a411340298352 0x92e0d482be844f) (w 0x91a12ec1a906b9 0x6a412842478352 0x9ce0d483d484a3 0x95213ec1a907a1)) (q (w 0x6a413142558352 0x9b60d4826c84c7 0x6e203fc1a900fd 0x6a416b41b98352) (w 0x6560d481948537 0xa1a02bc1a900ad 0x6a413b42878352 0xafe0d4837084ef))) (q (q (w 0xb42151c1a90545 0x6a416f42cf8352 0x7460d481d085a3 0xb12100c1a90401) (w 0x6a416d42c58352 0x73e0d481ce85af 0x87213cc1a904f1 0x6a4158421d8352)) (q (w 0xb6003802c8353 0x1f820c6c0230319 0x8c04742b191fa 0x4b410d8792811f) (w 0xb6e15b82d68437 0x15bc001802f10b1 0xa72017c0230492 0x8c42c812308fe)))) (q (q (q (w 0x48e00182490ade 0xa7612481670531 0x4fc1f283e70fb9 0xb8432e865b020a) (w 0x64c20981b701da 0x55c27d81bb0bbe 0x26c2a6816b0d66 0xb1c04e868f0076)) (q (w 0xc091829d06d2 0x9ec140865504fe 0x924017856f06ce 0x1dd41638368813b) (w 0x92413d86550ece 0x27407e815281db 0x15bc001802f01da 0xb9a017c0230492))) (q (q (w 0x1534201409d821e 0x1d640ab81690136 0x92413d828108fe 0x1ddc08181ee81db) (w 0xda207ec1671182 0x1c37a829901f2 0x3b4017824904f6 0x59c36380fc821f)) (q (w 0xb6a07ec483021e 0x1d9c02e836900c2 0x9fc102865501fa 0xbc2ed824901da) (w 0x21b412f402f8046 0xbc0b481530d8e 0x92423f827f0046 0x17841c985e8805f)))))))) (q (q (q (q (q (q (q (w 0x16ba076c5e50b2a 0x17942f183610cee 0x18416b85da81fb 0xda402e82c7056e) (w 0x195401187670eea 0x92413f820504f6 0x98c11b817e821f 0xec2af87190892)) (q (w 0xb1c03a8727035e 0x9ec241847f0ade 0x8c1b382490caa 0x274030403b856e) (w 0x3e42ed82b705ae 0x1c00180150076 0x92432a827f040a 0x6dc2ef40038046))) (q (q (w 0xda4059836b0852 0x9ec140810f0006 0x178a001c2490caa 0xa0404d85e5033e) (w 0x9241b4836b04f6 0x1e23f800302b2 0x178c2ef83a5033d 0xb1c2ed823f0bca)) (q (w 0x9ec10282810d1e 0x5ac04d851904fe 0x11fc00181590492 0x248200ac007056e) (w 0x177c0db82770386 0x176c12d8061006a 0x5ac17582c70a32 0x9ec10282810d1e)))) (q (q (q (w 0xc011824904fe 0x541af8007056e 0xb8a001c10f000e 0x1e1c086bf06fe) (w 0x177c00ac27d0b75 0x175c13a8366806b 0x11fc2ea85e30077 0x28c01785d30046)) (q (w 0x99a001c003016e 0x68c0c7816b088e 0x47c2ed402f80fa 0x1f611e882880eb) (w 0x27614087f90221 0x49c027c04f10d1 0x6ba07cc39f0167 0x219c437410f8cbe))) (q (q (w 0x642088c1f902ce 0xd9c06582c90fe2 0xe7c093809b0a4e 0x47e2f480c1042e) (w 0x176411083670e3d 0xb22091c5e50182 0xf841b380cb013a 0x8d409185270af2)) (q (w 0x76c0f5816f0136 0x17a40608217023e 0x2761cf812701a2 0x9041f088bb0bc9) (w 0x51c2f0811f846a 0x17a4060839f024e 0x38c1794123813a 0x13ac1f085e1034a))))) (q (q (q (q (w 0x1ec04a8235023e 0x3041cf81270246 0x8c2ea809d0bd2 0x38e42f87d2813b) (w 0xe7c04e80d1024e 0x37c043409d8b4a 0xf5c0a7408783fa 0xbc417484770626)) (q (w 0xbbc469819d060e 0x4dc0a0833b06f6 0x6640b381ef011e 0x23e08382ad1182) (w 0xaac063810f04c9 0x17940cd8261007a 0x5940b487d301c2 0xf6153853103f2))) (q (q (w 0x25e10b8097039d 0x17842ee81d11159 0xa042f2824106ce 0xed41db87fb063a) (w 0x25c2a482ab0efa 0x175c0e085e903ce 0x176401e81e903d6 0x17540478059054e)) (q (w 0x2742ef85a50046 0xab404e85de811f 0x1d7404c8780812f 0x67404c409d8672) (w 0xb5404ec09d076a 0xa9c2634097812e 0x174c04b812700b2 0x854155408f811e)))) (q (q (q (w 0xe041dc82a710ae 0x173204bc33d076a 0x1aec04c405780ae 0x25c19e83b5018f) (w 0xb1439140d1811e 0x1c04380570bd2 0xed41b583b901a2 0x21e0478097067a)) (q (w 0xed404387990131 0x632043c08f067a 0x4b4041806d06ea 0xed413881890eea) (w 0x23c043833d0772 0x6fc047406d813a 0x21c0f581f8810f 0x21c0dd8872810f))) (q (q (w 0x3fc4134087811e 0x6fc47f4097842e 0x9b42ee40d1811e 0x175c3f783670bc6) (w 0x175c15185bb06f2 0x70c07085e91186 0x3440ed808f037e 0x21c2dd806d0bbe)) (q (w 0x23a043c08f0376 0xb400440d18376 0x21c214808f0106 0xb4c214402d80da) (w 0x2e409e889e8107 0x210418a40df90d2 0x6fc070803900e6 0xac06f800900ce)))))) (q (q (q (q (q (w 0x10a404780c9019a 0xb4c068806d010e 0x23c03680870852 0x19e05784288057) (w 0x1b40438083011d 0x44381820280e7 0xe433180a1003e 0x334033808510d2)) (q (w 0x23c01580730192 0x7e03680870852 0xae1a080850b05 0x20c0fc88dd10d1) (w 0x23c1c1802b00ce 0x7c03680870852 0xd0411683188057 0xe40df80208073))) (q (q (w 0x860168087011e 0x1b4043808303f1 0x1b42ef4039811e 0x149c33a813280cf) (w 0xdac097809b0482 0x1cc10b806880e7 0xe43e580670bca 0xc741a083eb0bd2)) (q (w 0x8405081bf0386 0x344043808f005a 0x6c2010c02b003e 0xdac034824b0902) (w 0xc643298700805b 0x17a401680850432 0x5b406280b90386 0x21a40f6802b027a)))) (q (q (q (w 0x1b40438429003e 0x7b40fc808f0042 0x21c047842910d2 0x2cc214401f80da) (w 0x10a2010c06d010e 0x70c047402b81f2 0x131c09680ec805b 0x27c016809b0a9a)) (q (w 0x38429885d30042 0x344047801f037e 0x177c03680870852 0x42c0aa401f80da) (w 0x76c15f402182a6 0xe618e812c805b 0xd9a033c06f0465 0x4e40a8406d842e))) (q (q (w 0x5a4161407382d2 0x34007801c8107 0x21609085d2801b 0x8ba043c26f0f19) (w 0xefc29a84ff0956 0x23e0e2871b1226 0x6da04fc28f02e9 0xe42ed40a18cee)) (q (w 0xa0c1bb811a8073 0x1e615a8078815f 0x1d9a059c22b08ed 0x186205cc3b5033a) (w 0x1cc03240338066 0xeda039c02301aa 0x3163a28767108a 0x2e417783490ecd))))) (q (q (q (q (w 0xedc3be82b28193 0x34607581a4819b 0x87a04fc32d013d 0x174a06fc17d03ba) (w 0x6041b340ed81a2 0x219c07181b881f3 0x11400084bc81ff 0x2a4005c00b0003)) (q (w 0x9a402a85d70bba 0x3fc0764107808e 0x41c04a84eb0bc2 0x3b62eb847f00de) (w 0x41e04084ad1225 0x176c3c980f301f5 0x6041e4807b020e 0x69c074800080f7))) (q (q (w 0x2a407f85d300f6 0x11fc2ee806f014e 0x101407688ad0302 0x157c04a84eb0046) (w 0x9a402385d7035e 0x2460b3809080f7 0x9a401280550015 0x112076c04700ab)) (q (w 0x39407484cb097a 0x13ac38481a703be 0x3e425c811902f2 0x175c2e98095004a) (w 0x2440768269008e 0x692022c5e30006 0x174c02a800101d2 0x1bc05380a901fe)))) (q (q (q (w 0x13ac03d80450bba 0x9a402385d7012a 0x4343cb87948003 0x177c0b585210046) (w 0x423f80458bba 0x105c06781b0808f 0x178c000803a80ab 0x11c00180910ba6)) (q (w 0x16140cc81ac8007 0xee2e980911182 0x600080030089 0x6dc14088110ced) (w 0xe2f081af0a7a 0xdac24384bb06d1 0x112c22782b70006 0x6bc2af85e1077a))) (q (q (w 0x1692001c1c50a8a 0xa8c38b85bb10ce 0x40a022c5e90e32 0xa7c01a804782ae) (w 0x11403986770362 0x15a42a685d30006 0x6042f185df0136 0xef41ac40038bae)) (q (w 0x2aa037c5e10542 0x36402d84c5007e 0x13ac2f4883f0e42 0x78406f81af0abe) (w 0x12e40c0870903be 0x18a01fc5d7012a 0x1bc01f807300aa 0x12e40c080030e12))))))) (q (q (q (q (q (q (w 0x157c04d854d012a 0xd440e28545035e 0x28c2f185950bae 0x40412180388007) (w 0xd9a01cc16b0d66 0xe000847f0006 0x7e40b087d30089 0x9d411985d303b6)) (q (w 0xc1b3809b0ad2 0x175c2ef847f0bc6 0x5a43bb80ee8007 0xa4c15d85e50502) (w 0x5ac35985d3008a 0x17742eb809b0ad2 0xb2c2f0403f8b2a 0x204047405b8bae))) (q (q (w 0x4b42ed818f063e 0xc74148805b0792 0x60401f83a10576 0x254275816b0d66) (w 0xc2ee85df0bae 0x1fbc20280010b2a 0x16ec0b48102807f 0x174c06580a50142)) (q (w 0x25425c816b0a42 0x177c2eb809b0af2 0x7d202dc5e30bba 0x1e42f4404d809a) (w 0xa0402685e10072 0xe8415d80a1063a 0x178c0b8805b0196 0x177c2ee8595007e)))) (q (q (q (w 0x13740b586b30bae 0x60018001012a 0x1752001c16900ed 0x1692000c0230002) (w 0xa8c38b85bb009e 0x6ac2b485e90e32 0x177c0c8810c8073 0x11fc000803f8046)) (q (w 0x7dc07185ba809b 0x148425c85790b2a 0x25404d80390512 0x17742ec810d02d6) (w 0x1342ef80230bae 0x56a026c00108fe 0x25c2ed404f8322 0x116439081a9056e))) (q (q (w 0x157c04a84eb0302 0xfc4195405b835e 0xb3410640638382 0x116c20d84ae80e7) (w 0x112c17084ed0a06 0xf8c04f80e704a6 0x6043758029082a 0x17642f085e50bd2)) (q (w 0x15340b586b30bae 0x6bc2af853d0136 0x42f181c50a8a 0x340a44077809a) (w 0xadc05985db0642 0x94c225844f08ae 0x1054375831d00fa 0x17842f281810052))))) (q (q (q (q (w 0x5ac35985d70bb2 0x7142a281af0abe 0x13400085e300ee 0xdc43440778bbe) (w 0x76c05f80a30b76 0x1142e9870904ea 0x25425c80730012 0xdac0c0809b0ad2)) (q (w 0x134410540378d2e 0x143c2ee8231036a 0xc74060803702d6 0x17a40148415013e) (w 0x1acc2ec85e50322 0x175c17a83c902d6 0x402685e300ee 0xa402785da8053))) (q (q (w 0x11c14340298002 0x1f4a01ac5e3006a 0x1c240ed81f91236 0x12e42f180350ba6) (w 0x6442eb8181012a 0x401485d90bca 0x174a014c5df009a 0xe42ef40038006)) (q (w 0x1bc38440358bae 0x175c0c080830ba6 0x12e42af8545006a 0x178c04a81af038a) (w 0xdc0318034806f 0x87a014c029009a 0x6bc2af818100de 0x1fba01ac1c50a8a)))) (q (q (q (w 0x90c2f440378052 0x29c2ca81fb01c6 0x4d4112828905ba 0xaec16c80410256) (w 0x2bc1b385dd0e3e 0x17640b585210d66 0x401b85df0bae 0x601185d50052)) (q (w 0x872014c3790471 0x5a40a881130396 0x1bac0c085d30896 0x25425c85e1006a) (w 0xba01ac1af0abe 0x1c6402f4037864e 0xe62eb85e10dd6 0x1161b381af0abe))) (q (q (w 0x2942dd835703e1 0x17842f485e30bba 0x5ac29085d70bca 0x26c2bc80950972) (w 0xd2c0e34045808a 0xee42ca8099013a 0x654140828b076e 0x17a42f185d907c6)) (q (w 0x11401185e50bc2 0x11e03387ee808b 0xaa42dd81e108fe 0x174c09287d2809b) (w 0x7dc2dd81e5098e 0x1343f7847f0bba 0x12e413985210bae 0x179404d8579012a)))))) (q (q (q (q (q (w 0x16ec0f08046809b 0xdac3be80c4808f 0x16ec05282390bba 0x18400d404f8552) (w 0x93c18e833b05ca 0x3341da825d0b76 0x7041b581db03d6 0x55c0af818b03f2)) (q (w 0x8c2ca82230516 0x6e2ec85a50bca 0xbbc064836b0081 0x70c027801b03ca) (w 0x13042eb81b10bc6 0x25425c816b0a42 0x13404d85790a9a 0x71c03487fa8037))) (q (q (w 0x177405285bb0736 0xe411485d906ce 0x148425c85790abe 0x5ac04a809b035e) (w 0x175c2f085e90bc6 0xca406340398046 0x1772020c2b10fc2 0x17a42eb847f00b6)) (q (w 0xc74036404d8fde 0xb40fc404f8e8a 0xb6111815706ce 0x169418e802f06cd) (w 0x2744a380b90bb6 0x13c2ec802d0b2a 0xb62f185e90bca 0x16ec15782a700d5)))) (q (q (q (w 0x7ac01e402f814a 0x228c03583330a26 0x44c43383b5076e 0x9442e985bb06d6) (w 0x6c40e480a501ba 0xb42ee802f0bb2 0x178c2f485e50bae 0x25425c816b0a42)) (q (w 0x7142a2809b0af2 0xbe09485d2805b 0x174a01ec1690ba5 0x5342e9404f81ea) (w 0x17e0b085d280b7 0x2002031c13b0ba5 0x21642e94067828a 0x1b606185d280d3))) (q (q (w 0x174a037c4fb0ba5 0x5140324073900a 0x1de0f185d280cb 0x174a03cc0f70ba5) (w 0x3c42e9407b8d5a 0x2060a2825680fb 0x174a041c08b0ba5 0x52c2e9408b9116)) (q (w 0x24643385d2811f 0x174a010c0210ba5 0x4442e940979146 0x28600f85da813f) (w 0x242057c719052d 0xaf41ca85a50596 0x177402387ef0142 0x13ac2f085d708fe))))) (q (q (q (q (w 0x177c0d78517012a 0xb3c2f240b38002 0x405085e10bbe 0xd42eb40b98bd2) (w 0x2cc05c83670bc6 0x177c01d802a806b 0x27c0a1806c8057 0xeba001c5df0006)) (q (w 0x208445d80530022 0x55c0248595054a 0x178400f802b03ea 0x2cc04a84dd0bc6) (w 0x2e4008c0010bae 0xa1402182b88057 0x6412a82090006 0xac2ec88a9038e))) (q (q (w 0xc8c05c80350bba 0x177c00f80230bd2 0x26c29385e30bc2 0x405081af0a2e) (w 0xec09840038166 0x9c00580d08033 0x1fc0ae8419081a 0x64075811903ea)) (q (w 0x13742f185e104d2 0x7142a2809509d6 0x405085d70166 0x1692005c5e50006) (w 0x22a419280198386 0x145c2ef800b0057 0xc00080a1035e 0x145c001802b0022)))) (q (q (q (w 0x405085df035e 0x28419182168007 0xb540f680768017 0x462f481c30fa6) (w 0x1fbc00085df0016 0x29404885ba8017 0x85c1b385dd00d6 0x12e404d85790646)) (q (w 0x440e286d3012a 0x4050801f0bae 0x2e00585df0bc6 0x2a4053855f020d) (w 0xaf411381af031e 0x28423f85dd0196 0x60420283c90002 0x4600187ef0bae))) (q (q (w 0xb0426180250155 0x37c0b18721099a 0x26c2bc83510e32 0x962f481af0abe) (w 0x2ec01280af0bb9 0x60413a821f107e 0x157c04a84eb0bc6 0xd9c012c0a1035e)) (q (w 0x400585d70022 0xf040ef87488057 0x1fcc1f08234806b 0xec02585948077) (w 0xa6c14080350bca 0x9401585dd0196 0xc1e485e90646 0x15342f185df0bae))))))))) (q (q (q (q (q (q (w 0x7142a2809b0af2 0x405080110016 0x19407180fc8003 0x1c7401483bb0b76) (w 0x178c2ef802300aa 0x26c2bc854d0bae 0x4400581c50a8a 0x8c2ea80030002)) (q (w 0x1c640d185e88003 0xed419d80888007 0x11c47781fd0126 0x8c0e1847f0bba) (w 0x1fbc0b585190bae 0x112005c04d0002 0x46000800b0072 0x44005802d0001))) (q (q (w 0xfcc04c8346804b 0x440058001004a 0x1c43fd806a8053 0x941f980290bd2) (w 0x2e00880010016 0x104005801b0001 0x8c2ea800b0002 0x2e0d980208003)) (q (w 0x4630880330211 0x6e1b1809911c1 0xe3418182070309 0x120400040118022) (w 0x9624180008043 0x2014c1870001 0x2dc000402b805e 0xbe05a8000805b)))) (q (q (q (w 0x2019c0b10001 0x7a4000403583ae 0xee05680008073 0x2021c1d90001) (w 0x754000404586ea 0x1260428000808f 0x2025c1d30001 0x14ec000404d822e)) (q (w 0x1b64a0800080a7 0x2038c8c30001 0x20c00040778636 0x20e045800080ff) (w 0x2042c08f0001 0x1cc12f40018662 0x22601e828c80e7 0x21aa045c7190401))) (q (q (w 0x1cc044408f823a 0x20c3e94073807a 0xcc01d80088107 0x178416885e28113) (w 0x24601081130bca 0x242037c1bb00dd 0x1ce010804900e6 0x1fe03f808f00d1)) (q (w 0x1342ed80610021 0x844009801700de 0x1fc034800510d6 0x5ac28c80730bd2) (w 0x1602280250042 0x1f4a008c02100fd 0x5e00280138092 0x17642ee86eb03e5))))) (q (q (q (q (w 0x5c00840498bc2 0x79c2a48049004a 0x1404180250042 0xbe2002c023008a) (w 0x1402381f900b6 0x46022802101aa 0x10c000807d00d9 0x7e200bc0050022)) (q (w 0x12601480e100be 0x12c024819701b5 0x440028097002e 0xac0428011808a) (w 0x5c0698010802f 0x17741b981fe8023 0xae01a8010802f 0xb4004c07b0011))) (q (q (w 0xac0088005005e 0xec0198008805b 0x2400b80568013 0x28c00280d70bb6) (w 0x8406a802b0022 0x2242dd4009805a 0x8ec2ed829500f2 0x14842f185dd0bb2)) (q (w 0x354016800902d6 0x4405180050042 0xf401582108013 0x2601180450012) (w 0x5c2ed40118026 0x86c0e6808c8027 0x14c03180e0802f 0x14008800100fa)))) (q (q (q (w 0x842000c009037a 0x35403e80e100be 0xae00880050042 0xac01481990085) (w 0x224000c0110002 0x5e41680168053 0xa400b80130b75 0x1401080d5004a)) (q (w 0x4d2009c0010146 0x14842ee85bb06e6 0x22401080a302d6 0x60008013004a) (w 0x2009c1c300b1 0x114002801100f6 0x2a000c0090106 0x140048001009e))) (q (q (w 0x161b985dc8003 0x682004c047079d 0x2e0d784b30426 0x9e2008c07101c1) (w 0x76c2dd85e3000a 0x1752002c5e50072 0x1402181770016 0x40048021004a)) (q (w 0x260bd81a0800b 0x3420f80270e29 0x452005c21d048e 0x240c1800b001e) (w 0x3ac073872b0896 0x1c642f485e30dd6 0x12cc0f3867b0bc2 0x2600081af0abe)))))) (q (q (q (q (q (w 0x1f641f087a30179 0x79c33d80210bc6 0x1400085d50bc2 0x140de8008800b) (w 0x177a002c5d50042 0x941264009813a 0x81413f83fd0062 0x1407585e3003a)) (q (w 0x1600085e10042 0x9ac00480770029 0x4075801d096a 0x2c04385e48017) (w 0x142ec88a90bb6 0x7437581e70a92 0x178407580210bc6 0x1692002c5d50002))) (q (q (w 0xfa005c01b06fa 0x226a006c39f004a 0x242ed80710016 0x26c2b4800d0bbe) (w 0x9f2004c001098e 0x26c2bc872f08ce 0x3402885de801b 0x1c640b980770b76)) (q (w 0x354263800900ca 0x2600280010042 0x62006c09300b9 0x14642ef808b072a) (w 0x3e2ee82bd02d6 0xf8442e836104b1 0x70410780670126 0xdac02e401581aa)))) (q (q (q (w 0x1c642f4824500d6 0x1794012800f002a 0x2406a80810bb6 0x178c04d854d000a) (w 0x68a007c0010042 0xfcc00640158646 0xdc2d280150bbe 0x3c03287190bd2)) (q (w 0x8406a80810bb6 0x175400280010012 0x4421440058046 0x3606480128013) (w 0x260de81c10011 0x2600480e30261 0x242f483230005 0xbba001c0a10bbe))) (q (q (w 0x3402c86bd0126 0x2600280030386 0x84154805500e9 0x941b08281020a) (w 0x153400480e311de 0x1840b5809b0a32 0x8c02081c30bca 0x40028003003e)) (q (w 0x1c35d80928013 0x2c263805d055e 0x26c01b85690b4a 0xc01185d50142) (w 0x242f48001000a 0x8a 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h55 h59 h61 h62 h79 h80 h92 h95 h96 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1739 98),(R Z2697 u114 114),Z4054⟩,⟨Z532,Z2011,(R u127 (R u125 Z3165 125) 127),Z532⟩,⟨(R u18 Z974 18),Z2183,Z3639,(R u18 Z974 18)⟩,⟨Z1248,Z2359,Z3877,Z1248⟩⟩,⟨⟨(R Z190 u66 66),(R Z1796 u97 97),(R u62 Z2767 62),Z4119⟩,⟨(R Z613 u80 80),Z2045,(R u63 Z3269 63),(R Z613 u80 80)⟩,⟨Z1051,Z2228,Z3739,Z1051⟩,⟨(R (R Z1363 u28 28) u59 59),Z2440,Z3916,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z310 7),Z1880,(R Z2911 u128 128),Z4155⟩,⟨Z694,Z2080,Z3437,Z694⟩,⟨(R u82 Z1119 82),Z2258,Z3791,(R u82 Z1119 82)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3949,(R u96 (R u92 Z1438 92) 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1944 98),(R u62 Z2978 62),(R u65 Z443 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2128 34),Z3572,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1210 96),Z2309,Z3839,(R u96 Z1210 96)⟩,⟨(R u62 Z1510 62),Z2647,(R (R Z3975 u15 15) u79 79),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1764,(R (R Z2721 u55 55) u61 61),Z4060⟩,⟨Z554,Z2020,(R u62 Z3195 62),Z554⟩,⟨(R u82 Z1000 82),(R Z2196 u59 59),Z3680,(R u82 Z1000 82)⟩,⟨Z1273,Z2370,Z3881,Z1273⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1827 98),(R (R Z2804 u114 114) u126 126),Z4124⟩,⟨Z638,Z2052,Z3319,Z638⟩,⟨Z1064,Z2235,Z3759,Z1064⟩,⟨(R u92 Z1369 92),Z2458,Z3928,(R u92 Z1369 92)⟩⟩,⟨⟨(R u7 Z361 7),Z1893,(R (R Z2933 u59 59) u61 61),Z4160⟩,⟨(R Z720 u80 80),Z2093,Z3458,(R Z720 u80 80)⟩,⟨Z1140,Z2266,Z3806,Z1140⟩,⟨Z1455,Z2594,Z3955,Z1455⟩⟩,⟨⟨Z459,Z1958,(R (R Z3017 u114 114) u126 126),Z459⟩,⟨Z934,(R u98 Z2148 98),Z3578,Z934⟩,⟨(R u96 Z1217 96),(R Z2324 u111 111),Z3858,(R u96 Z1217 96)⟩,⟨(R u96 Z1529 96),Z2655,(R (R Z3979 u15 15) u79 79),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1779,(R u125 Z2735 125),Z4104⟩,⟨(R Z564 u79 79),Z2029,(R u62 (R Z3201 u61 61) 62),(R Z564 u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2211,Z3697,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R Z1286 u81 81),(R Z2380 u126 126),Z3885,(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1837 98),(R Z2881 u55 55),Z4131⟩,⟨Z652,Z2059,Z3331,Z652⟩,⟨(R u18 Z1081 18),Z2243,Z3764,(R u18 Z1081 18)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2472,Z3934,(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u34 Z1906 34),(R u125 Z2944 125),(R (R Z403 u71 71) u80 80)⟩,⟨Z790,(R Z2111 u97 97),Z3495,Z790⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2276,Z3828,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R Z1473 u61 61),(R (R Z2616 u55 55) u59 59),Z3959,(R Z1473 u61 61)⟩⟩,⟨⟨Z478,(R Z1979 u55 55),(R (R Z3094 u28 28) u59 59),Z478⟩,⟨Z950,(R u98 Z2160 98),Z3593,Z950⟩,⟨(R u96 Z1226 96),(R u62 Z2332 62),Z3862,(R u96 Z1226 96)⟩,⟨(R u63 Z1566 63),Z2678,Z4031,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨Z146,Z1790,(R u62 Z2755 62),Z4112⟩,⟨(R Z588 u28 28),Z2041,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z588 u28 28)⟩,⟨Z1038,(R (R Z2221 u111 111) u123 123),Z3722,Z1038⟩,⟨(R u92 (R u82 Z1325 82) 92),(R u63 Z2394 63),Z3908,(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨Z293,Z1860,(R (R Z2906 u119 119) u128 128),Z4138⟩,⟨(R Z670 u79 79),Z2065,Z3339,(R Z670 u79 79)⟩,⟨(R u82 Z1109 82),Z2254,Z3784,(R u82 Z1109 82)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3938,(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1936 98),(R u62 Z2966 62),(R u1 Z423 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2116 u97 97),Z3536,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1186,(R Z2300 u61 61),Z3832,Z1186⟩,⟨(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),(R (R Z3969 u15 15) u79 79),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z2007 u71 71) u119 119),(R u127 (R u125 Z3161 125) 127),(R Z509 u66 66)⟩,⟨Z963,Z2172,Z3613,Z963⟩,⟨Z1236,(R u62 Z2345 62),Z3873,Z1236⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2690,Z4044,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z4055⟩,⟨Z542,Z2013,(R u127 (R u125 Z3166 125) 127),Z542⟩,⟨(R u18 Z983 18),(R Z2191 u59 59),Z3641,(R u18 Z983 18)⟩,⟨Z1251,Z2362,Z3878,Z1251⟩⟩,⟨⟨(R Z191 u66 66),(R u34 Z1801 34),(R u62 Z2768 62),Z4120⟩,⟨Z618,Z2046,(R u63 Z3270 63),Z618⟩,⟨Z1052,Z2229,Z3741,Z1052⟩,⟨(R (R Z1364 u28 28) u59 59),Z2446,Z3918,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z316 7),Z1881,Z2912,Z4156⟩,⟨Z695,(R Z2086 u33 33),Z3445,Z695⟩,⟨(R u82 Z1120 82),Z2259,Z3801,(R u82 Z1120 82)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3950,(R u96 (R u92 Z1439 92) 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1948 98),Z2994,(R u65 Z447 65)⟩,⟨Z917,(R u34 Z2131 34),Z3574,Z917⟩,⟨Z1212,(R u125 Z2310 125),Z3840,Z1212⟩,⟨(R u62 Z1519 62),Z2652,(R (R Z3976 u15 15) u79 79),(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1770 u33 33),(R (R Z2722 u55 55) u61 61),Z4061⟩,⟨Z558,Z2021,(R u62 (R Z3198 u61 61) 62),Z558⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2198,Z3682,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1277,(R Z2376 u126 126),Z3882,Z1277⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1828 98),(R (R Z2805 u114 114) u126 126),Z4127⟩,⟨(R Z640 u15 15),Z2054,Z3325,(R Z640 u15 15)⟩,⟨Z1065,Z2239,Z3761,Z1065⟩,⟨(R u92 Z1370 92),Z2459,Z3929,(R u92 Z1370 92)⟩⟩,⟨⟨(R u7 Z362 7),Z1894,(R (R Z2934 u59 59) u61 61),Z4162⟩,⟨(R Z721 u80 80),Z2102,Z3488,(R Z721 u80 80)⟩,⟨(R Z1151 u55 55),Z2267,Z3809,(R Z1151 u55 55)⟩,⟨(R Z1469 u61 61),Z2598,Z3956,(R Z1469 u61 61)⟩⟩,⟨⟨Z460,(R u7 Z1965 7),Z3071,Z460⟩,⟨Z935,(R u98 Z2152 98),Z3579,Z935⟩,⟨(R u96 Z1222 96),Z2329,Z3859,(R u96 Z1222 96)⟩,⟨(R u96 Z1538 96),Z2656,Z4028,(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1780,(R u125 Z2743 125),Z4108⟩,⟨Z565,Z2031,(R u63 Z3235 63),Z565⟩,⟨Z1023,(R (R Z2217 u111 111) u123 123),Z3716,Z1023⟩,⟨Z1288,(R u63 Z2385 63),Z3886,Z1288⟩⟩,⟨⟨Z247,(R u98 Z1838 98),(R Z2883 u55 55),Z4135⟩,⟨Z653,Z2060,Z3333,Z653⟩,⟨(R u18 Z1087 18),Z2250,Z3765,(R u18 Z1087 18)⟩,⟨(R u92 Z1424 92),(R (R Z2482 u111 111) u128 128),Z3935,(R u92 Z1424 92)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u34 Z1910 34),(R u125 Z2955 125),(R (R Z404 u71 71) u80 80)⟩,⟨Z792,(R Z2112 u97 97),Z3496,Z792⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2277,Z3829,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u125 Z1480 125),(R (R Z2619 u55 55) u59 59),(R (R Z3963 u15 15) u79 79),(R u125 Z1480 125)⟩⟩,⟨⟨Z486,Z1985,(R (R Z3096 u28 28) u59 59),Z486⟩,⟨Z960,Z2166,Z3594,Z960⟩,⟨(R u96 Z1228 96),(R u62 Z2339 62),Z3864,(R u96 Z1228 96)⟩,⟨(R u63 Z1568 63),Z2679,Z4032,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨Z158,Z1791,Z2757,Z4114⟩,⟨(R Z590 u28 28),Z2042,(R u63 (R u62 Z3265 62) 63),(R Z590 u28 28)⟩,⟨Z1039,(R (R Z2222 u111 111) u123 123),Z3733,Z1039⟩,⟨(R u92 (R u82 Z1328 82) 92),(R u63 Z2396 63),Z3912,(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R Z294 u66 66),Z1866,(R (R Z2907 u119 119) u128 128),Z4139⟩,⟨Z674,Z2067,Z3341,Z674⟩,⟨(R u82 Z1113 82),Z2255,Z3786,(R u82 Z1113 82)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2488,(R (R Z3940 u15 15) u79 79),(R u96 (R u92 Z1432 92) 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1937 98),Z2969,(R u1 Z424 1)⟩,⟨(R u82 Z906 82),Z2117,Z3540,(R u82 Z906 82)⟩,⟨Z1189,(R Z2302 u61 61),Z3833,Z1189⟩,⟨Z1500,(R (R Z2642 u119 119) u123 123),(R (R Z3970 u15 15) u79 79),Z1500⟩⟩,⟨⟨Z512,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u127 (R u125 Z3162 125) 127),Z512⟩,⟨(R Z964 u81 81),Z2175,Z3620,(R Z964 u81 81)⟩,⟨Z1239,(R u62 Z2349 62),Z3874,Z1239⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z4045,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1746,Z2700,Z4056⟩,⟨Z547,Z2016,(R (R u125 Z3175 125) u126 126),Z547⟩,⟨(R u82 Z997 82),(R Z2193 u59 59),Z3642,(R u82 Z997 82)⟩,⟨(R Z1259 u17 17),Z2364,Z3879,(R Z1259 u17 17)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u34 Z1810 34),Z2782,Z4121⟩,⟨Z628,Z2047,(R u63 Z3272 63),Z628⟩,⟨Z1053,Z2230,Z3756,Z1053⟩,⟨(R (R Z1366 u28 28) u59 59),Z2448,(R (R Z3919 u15 15) u79 79),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1882,Z2920,Z4158⟩,⟨(R Z718 u80 80),(R Z2088 u33 33),Z3447,(R Z718 u80 80)⟩,⟨Z1129,Z2261,Z3803,Z1129⟩,⟨(R u92 Z1444 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3951,(R u92 Z1444 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1949 98),Z2995,(R u65 Z449 65)⟩,⟨Z922,(R u34 Z2134 34),Z3575,Z922⟩,⟨(R u96 Z1213 96),(R u125 Z2319 125),Z3841,(R u96 Z1213 96)⟩,⟨(R u96 Z1527 96),Z2653,(R (R Z3977 u15 15) u79 79),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1777,(R (R Z2724 u55 55) u61 61),Z4062⟩,⟨(R Z559 u79 79),Z2027,(R u62 (R Z3199 u61 61) 62),(R Z559 u79 79)⟩,⟨(R u82 Z1009 82),Z2200,Z3684,(R u82 Z1009 82)⟩,⟨(R Z1282 u81 81),(R Z2378 u126 126),Z3883,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1829 98),Z2871,Z4128⟩,⟨Z650,Z2055,Z3327,Z650⟩,⟨(R Z1074 u81 81),Z2240,Z3762,(R Z1074 u81 81)⟩,⟨(R u92 Z1375 92),Z2460,Z3930,(R u92 Z1375 92)⟩⟩,⟨⟨(R u7 Z363 7),(R Z1903 u97 97),(R (R Z2935 u59 59) u61 61),Z4163⟩,⟨(R Z723 u80 80),Z2103,Z3489,(R Z723 u80 80)⟩,⟨Z1156,Z2268,Z3826,Z1156⟩,⟨(R Z1470 u61 61),Z2604,Z3957,(R Z1470 u61 61)⟩⟩,⟨⟨Z471,Z1969,(R Z3092 u59 59),Z471⟩,⟨(R Z941 u17 17),(R u98 Z2154 98),Z3589,(R Z941 u17 17)⟩,⟨(R u96 Z1223 96),Z2330,Z3860,(R u96 Z1223 96)⟩,⟨(R u96 Z1540 96),Z2664,Z4029,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1781,(R Z2749 u119 119),Z4110⟩,⟨Z569,Z2039,(R u63 Z3236 63),Z569⟩,⟨Z1027,(R Z2218 u111 111),Z3718,Z1027⟩,⟨(R u18 Z1293 18),(R u63 Z2388 63),(R (R Z3897 u15 15) u79 79),(R u18 Z1293 18)⟩⟩,⟨⟨Z275,(R u98 Z1839 98),(R Z2884 u55 55),Z4136⟩,⟨Z663,Z2063,Z3335,Z663⟩,⟨(R u82 Z1103 82),Z2252,Z3773,(R u82 Z1103 82)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3936,(R u96 (R u92 Z1425 92) 96)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1922 34),(R Z2962 u123 123),(R u1 Z417 1)⟩,⟨Z795,(R Z2114 u97 97),Z3506,Z795⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2297 u61 61),Z3830,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u125 Z1482 125),(R (R Z2620 u55 55) u59 59),(R (R Z3964 u15 15) u79 79),(R u125 Z1482 125)⟩⟩,⟨⟨Z492,(R (R Z2005 u111 111) u119 119),(R u92 Z3117 92),Z492⟩,⟨Z961,Z2170,Z3595,Z961⟩,⟨Z1231,(R u62 Z2341 62),Z3866,Z1231⟩,⟨(R u63 Z1571 63),Z2680,Z4038,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨Z159,Z1792,(R u62 Z2761 62),Z4115⟩,⟨(R u92 Z594 92),Z2043,(R u63 (R u62 Z3266 62) 63),(R u92 Z594 92)⟩,⟨Z1043,Z2223,Z3735,Z1043⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u63 Z2399 63),Z3913,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R Z296 u66 66),Z1868,(R (R Z2909 u119 119) u128 128),Z4153⟩,⟨Z677,Z2076,Z3384,Z677⟩,⟨(R u82 Z1114 82),Z2256,Z3787,(R u82 Z1114 82)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2499,Z3944,(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1942 98),(R u62 Z2972 62),(R u1 Z426 1)⟩,⟨(R u82 Z907 82),(R u34 Z2119 34),Z3543,(R u82 Z907 82)⟩,⟨Z1192,Z2307,Z3835,Z1192⟩,⟨(R u62 Z1507 62),(R (R Z2645 u119 119) u123 123),(R (R Z3971 u15 15) u79 79),(R u62 Z1507 62)⟩⟩,⟨⟨Z522,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u127 (R u125 Z3163 125) 127),Z522⟩,⟨(R Z967 u81 81),Z2177,Z3632,(R Z967 u81 81)⟩,⟨Z1242,Z2356,Z3875,Z1242⟩,⟨(R u98 Z1735 98),Z2693,Z4046,(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1763,Z2710,Z4059⟩,⟨Z548,Z2019,(R u62 Z3194 62),Z548⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2195 u59 59),Z3665,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1267,Z2368,Z3880,Z1267⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u98 Z1826 98),Z2783,Z4122⟩,⟨Z637,Z2051,Z3317,Z637⟩,⟨Z1063,Z2233,Z3758,Z1063⟩,⟨(R Z1367 u59 59),Z2456,Z3924,(R Z1367 u59 59)⟩⟩,⟨⟨Z353,Z1892,Z2922,Z4159⟩,⟨(R Z719 u80 80),Z2091,Z3456,(R Z719 u80 80)⟩,⟨Z1130,Z2262,Z3805,Z1130⟩,⟨Z1447,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3952,Z1447⟩⟩,⟨⟨(R u65 Z450 65),Z1955,(R (R Z3016 u114 114) u126 126),(R u65 Z450 65)⟩,⟨Z926,(R u98 Z2145 98),Z3577,Z926⟩,⟨(R u96 Z1216 96),(R u125 Z2322 125),Z3854,(R u96 Z1216 96)⟩,⟨(R u96 Z1528 96),Z2654,(R (R Z3978 u15 15) u79 79),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1778,(R (R Z2726 u55 55) u61 61),Z4063⟩,⟨(R Z560 u79 79),Z2028,(R u62 (R Z3200 u61 61) 62),(R Z560 u79 79)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2205,Z3686,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R Z1285 u81 81),(R Z2379 u126 126),Z3884,(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1836 98),(R Z2880 u55 55),Z4129⟩,⟨Z651,Z2057,Z3328,Z651⟩,⟨Z1076,Z2242,Z3763,Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),Z2461,Z3931,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1905,(R (R Z2938 u59 59) u61 61),Z4165⟩,⟨Z788,Z2106,Z3491,Z788⟩,⟨(R (R Z1177 u95 95) u119 119),Z2273,Z3827,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1471 u61 61),(R (R Z2615 u55 55) u59 59),Z3958,(R Z1471 u61 61)⟩⟩,⟨⟨Z472,(R u7 Z1971 7),(R (R Z3093 u28 28) u59 59),Z472⟩,⟨Z948,(R u98 Z2158 98),Z3591,Z948⟩,⟨(R u96 Z1225 96),Z2331,Z3861,(R u96 Z1225 96)⟩,⟨(R Z1551 u126 126),Z2665,Z4030,(R Z1551 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1789,Z2753,Z4111⟩,⟨Z572,Z2040,(R u63 Z3246 63),Z572⟩,⟨Z1032,(R (R Z2219 u111 111) u123 123),Z3719,Z1032⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u63 Z2390 63),Z3902,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨Z281,Z1852,Z2904,Z4137⟩,⟨Z664,Z2064,Z3337,Z664⟩,⟨(R u82 Z1107 82),Z2253,Z3774,(R u82 Z1107 82)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3937,(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1932 98),Z2965,(R u1 Z421 1)⟩,⟨(R u18 Z890 18),(R Z2115 u97 97),Z3517,(R u18 Z890 18)⟩,⟨Z1182,(R Z2299 u61 61),Z3831,Z1182⟩,⟨(R u125 Z1493 125),Z2630,(R (R Z3965 u15 15) u79 79),(R u125 Z1493 125)⟩⟩,⟨⟨Z498,(R (R Z2006 u71 71) u111 111),(R (R Z3118 u123 123) u128 128),Z498⟩,⟨Z962,Z2171,Z3596,Z962⟩,⟨Z1235,(R u62 Z2343 62),Z3868,Z1235⟩,⟨(R u96 (R u92 Z1643 92) 96),Z2681,Z4040,(R u96 (R u92 Z1643 92) 96)⟩⟩⟩,⟨⟨⟨Z176,(R Z1795 u97 97),(R u62 Z2762 62),Z4118⟩,⟨(R u92 Z607 92),Z2044,(R u63 (R u62 Z3267 62) 63),(R u92 Z607 92)⟩,⟨(R Z1044 u17 17),Z2224,Z3737,(R Z1044 u17 17)⟩,⟨Z1341,Z2435,Z3914,Z1341⟩⟩,⟨⟨(R u7 Z303 7),(R Z1874 u33 33),(R (R Z2910 u119 119) u128 128),Z4154⟩,⟨Z681,Z2077,Z3432,Z681⟩,⟨(R u82 Z1115 82),Z2257,Z3789,(R u82 Z1115 82)⟩,⟨(R u96 (R u92 Z1437 92) 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3945,(R u96 (R u92 Z1437 92) 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1943 98),(R u62 Z2977 62),(R u65 Z434 65)⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3553,(R u82 Z910 82)⟩,⟨Z1198,(R u125 Z2308 125),Z3837,Z1198⟩,⟨(R u62 Z1509 62),(R (R Z2646 u119 119) u123 123),(R (R Z3972 u15 15) u79 79),(R u62 Z1509 62)⟩⟩,⟨⟨Z528,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z528⟩,⟨(R u18 Z971 18),Z2181,Z3635,(R u18 Z971 18)⟩,⟨Z1247,Z2357,Z3876,Z1247⟩,⟨(R u98 Z1736 98),(R Z2696 u114 114),Z4053,(R u98 Z1736 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
