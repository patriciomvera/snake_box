import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133052584837166) (lf 90119) (lf 90119)) (lf 1433647) (lf 1761367) (lf 68727329235005)) (node (node (lf 3154239495) (lf 126458870415456) (lf 3154239495) (lf 3154239495)) (lf 31339772813337) (lf 14832853203) (lf 3211569)) (node (lf 12282159251) (lf 5839069255) (lf 893029) (lf 3473761)) (node (lf 10335993998) (lf 1504253957957533710) (lf 13577380161132188991568) (lf 119856431841296))) (node (node (node (lf 2617434119) (lf 12482797626) (lf 2617434119) (lf 2617434119)) (lf 62125695688749) (lf 1777753) (lf 3162371)) (node (node (lf 114910844559497) (lf 15436054630) (lf 114910844559497) (lf 114910844559497)) (lf 11584834534455804051498) (lf 68725987057693) (lf 3440955)) (node (lf 101715094462613) (lf 5973286983) (lf 127008761233574) (lf 3178861)) (node (lf 1368103) (lf 123709085556881) (lf 1666395641519816754) (lf 117657945423896))) (node (node (node (lf 13490069641) (lf 15033983072) (lf 13490069641) (lf 13490069641)) (lf 32439284424723) (lf 103972048137830297449857048) (lf 3490065)) (node (lf 12013707411) (lf 68723570745373) (lf 6510338135) (lf 3293511)) (node (lf 50031738707979) (lf 7181279307) (lf 16175145161) (lf 3277173)) (node (lf 1908903) (lf 63228026183699) (lf 68727329415253) (lf 117658213859356))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 1499191) (lf 8265118743802991411352) (lf 3260709)) (node (lf 116558702747794) (lf 614467) (lf 123709823844560) (lf 3408215)) (node (lf 33537051025421) (lf 100344827939109294114947084) (lf 62129722712141) (lf 3473789)) (node (lf 90068884478223274941366282) (lf 7852433491) (lf 136905641238745) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 11142112670088899674126) (lf 12617996333166656897046) (lf 14020102025498824769596)) (node (node (lf 11745222795) (lf 136354475212896) (lf 11745222795) (lf 11745222795)) (lf 1405154423445291032) (lf 990912328639266970) (lf 3391797)) (node (lf 14429905047) (lf 6912925767) (lf 57731273482279) (lf 3260771)) (node (lf 10335993998) (lf 7583965261) (lf 13577380161131920359472) (lf 128652524994576))) (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 1450159) (lf 53332287348809) (lf 3293443)) (node (node (lf 936845489248256136) (lf 15704490090) (lf 936845489248256136) (lf 936845489248256136)) (lf 12685107379) (lf 123709890977997) (lf 3244349)) (node (lf 119309428007049) (lf 7047159881) (lf 66527500755017) (lf 3285391)) (node (lf 10846928735012479320070) (lf 132506252353681) (lf 16443662547) (lf 126454038577176))) (node (node (node (lf 2885804043) (lf 15704342595) (lf 2885804043) (lf 2885804043)) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3162391)) (node (lf 14161207443) (lf 4228341815) (lf 778327) (lf 3359055)) (node (lf 14698127515) (lf 99740291233316286277107722) (lf 59930564976683) (lf 3375481)) (node (lf 1515657) (lf 120410953392339) (lf 112434528969722038816768052) (lf 126454307012636))) (node (node (node (lf 9887797121271134814221) (lf 133055269191766) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 30239992635415) (lf 9150593986187708924056) (lf 3260711)) (node (lf 30238247673863) (lf 1663171) (lf 123709823844560) (lf 3539287)) (node (lf 121506572230805) (lf 14832771277) (lf 68727060930637) (lf 3408255)) (node (lf 129204361715851) (lf 7852433429) (lf 136905574121656) (lf 16241279011)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 97318524477583) (lf 119311441748119) (lf 778303)) (node (node (lf 44532435656719) (lf 16107044965) (lf 44532435656719) (lf 44532435656719)) (lf 1515673) (lf 68725987057755) (lf 3424567)) (node (lf 48929945346069) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 3457383)) (node (lf 53328528744465) (lf 7584096337) (lf 132506990739632) (lf 9664692240))) (node (node (node (lf 11208417415) (lf 131953878499386) (lf 11208417415) (lf 11208417415)) (lf 1450129) (lf 66526426882073) (lf 3482023)) (node (node (lf 1812127763) (lf 136355683172466) (lf 1812127763) (lf 1812127763)) (lf 12550758555) (lf 123709890928797) (lf 3547567)) (node (lf 972878684850667656) (lf 15638012103) (lf 13282196226605860028488) (lf 3457393)) (node (lf 15503646887) (lf 50033618231379) (lf 16309313747) (lf 136349643374616))) (node (node (node (lf 5033517067) (lf 16241279043) (lf 5033517067) (lf 5033517067)) (lf 133053122240658) (lf 119311441666201) (lf 3490073)) (node (lf 15944596496403) (lf 12685090993) (lf 53332555735073) (lf 3490127)) (node (lf 14698111123) (lf 1053954476615417994) (lf 1630362445917274154) (lf 3473785)) (node (lf 25841543503883) (lf 120410953375891) (lf 16645005524) (lf 136349911810076))) (node (node (node (lf 112159850864778) (lf 14630559834) (lf 112159850864778) (lf 112159850864778)) (lf 11437260579116744491030) (lf 51133398278171) (lf 3309867)) (node (lf 47832446984199) (lf 1646787) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 121508719730829) (lf 14832738445) (lf 132507057873101) (lf 3539327)) (node (lf 128655344099466) (lf 16443416787) (lf 1990891) (lf 13087653934)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 96768768655502) (lf 972895731106496662) (lf 8658067553)) (node (node (lf 97316511015053) (lf 128658296356966) (lf 97316511015053) (lf 97316511015053)) (lf 33539064487979) (lf 68725718605901) (lf 3211577)) (node (lf 31337759285257) (lf 963880284776317062) (lf 127558852821190) (lf 3342697)) (node (lf 352291) (lf 62128917192777) (lf 1990771) (lf 100065759117336))) (node (node (node (lf 40133852209159) (lf 14362001475) (lf 40133852209159) (lf 40133852209159)) (lf 32439284441139) (lf 66526963769417) (lf 3424519)) (node (lf 5570256915) (lf 68723570860085) (lf 1008927827197329564) (lf 3260741)) (node (lf 32437539397643) (lf 15638143177) (lf 136904835915977) (lf 3391859)) (node (lf 1035927981531652230) (lf 63227623530515) (lf 2007157) (lf 100066027552796))) (node (node (node (lf 10403045515) (lf 1015875) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 136904298930377) (lf 3244321)) (node (lf 86321931657363) (lf 1540272) (lf 106390194929471084095471648) (lf 3293523)) (node (lf 8043618171440365453450) (lf 7315497035) (lf 15772442795) (lf 3375485)) (node (lf 58827831894059) (lf 8929206032956583854226) (lf 13872528070710125199448) (lf 12482723875))) (node (node (node (lf 1140973579) (lf 133055537627226) (lf 1140973579) (lf 1140973579)) (lf 101167352135830) (lf 12765570287955625001034) (lf 3440943)) (node (lf 10268893319) (lf 1745097) (lf 133056343859394) (lf 3318163)) (node (lf 990895282651873420) (lf 5436399631) (lf 1974385) (lf 100065222246416)) (node (lf 4094042157) (lf 14564368533) (lf 1925307) (lf 11677769774))))) (node (node (node (node (node (lf 286727) (lf 136351119769646) (lf 286727) (lf 286727)) (lf 26941189316623) (lf 48934106587207) (lf 68726792364093)) (node (node (lf 9731956875) (lf 128657893703776) (lf 9731956875) (lf 9731956875)) (lf 66524279136309) (lf 121510733439131) (lf 3162419)) (node (lf 14429642899) (lf 6912811079) (lf 958565) (lf 3490145)) (node (lf 1261718) (lf 1504253957554880526) (lf 13577380161132188991536) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 13087752250) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 53332287348821) (lf 3187075)) (node (node (lf 792713258540826760) (lf 131957099724906) (lf 792713258540826760) (lf 792713258540826760)) (lf 11584834534455804051482) (lf 68725718556701) (lf 3473723)) (node (lf 119307280507029) (lf 7047028807) (lf 1908841) (lf 3244397)) (node (lf 30239724199943) (lf 132505178579089) (lf 1666395641519685682) (lf 119856968712216))) (node (node (node (lf 1138699) (lf 1597541) (lf 1138699) (lf 1138699)) (lf 63225878470707) (lf 123709622509781) (lf 3522833)) (node (lf 14161191059) (lf 11658617006051033448476) (lf 794719) (lf 3424585)) (node (lf 10537361555) (lf 7181393995) (lf 1925227) (lf 3309941)) (node (lf 1515697) (lf 102157552558725185994768402) (lf 68727329415221) (lf 119857237147676))) (node (node (node (lf 15944059559947) (lf 126458199326806) (lf 15944059559947) (lf 15944059559947)) (lf 34638441930803) (lf 9150593986187843240088) (lf 3309861)) (node (lf 1237015) (lf 680003) (lf 15101296856) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 14027432139) (lf 62129722712109) (lf 3539325)) (node (lf 90068884532266470469812234) (lf 6241853525) (lf 136905641107641) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 11142112670088899641358) (lf 12617996333166656798742) (lf 14020102025498287898684)) (node (node (lf 11745222791) (lf 15033401440) (lf 11745222791) (lf 11745222791)) (lf 1515703) (lf 1810525) (lf 3506485)) (node (lf 118209782145159) (lf 5839052807) (lf 57731273252903) (lf 3309923)) (node (lf 18143888220177) (lf 5436448785) (lf 132507057856689) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 66526963769431) (lf 3326211)) (node (node (lf 936845489248239752) (lf 133057014022256) (lf 936845489248239752) (lf 936845489248239752)) (lf 103916399583387) (lf 123709890977949) (lf 3326269)) (node (lf 828746454143238280) (lf 99135754527527676485877768) (lf 66528037642313) (lf 3375473)) (node (lf 10847144907794593103878) (lf 1008921229187940496) (lf 16443662515) (lf 128653061865496))) (node (node (node (lf 5033287691) (lf 15705071722) (lf 5033287691) (lf 5033287691)) (lf 133603213631667) (lf 136904298930391) (lf 3277079)) (node (lf 12013756563) (lf 4228341807) (lf 1843297) (lf 3408207)) (node (lf 120407060603019) (lf 129207314784459) (lf 58830516477995) (lf 3408249)) (node (lf 1908921) (lf 133605092925651) (lf 112434676557187076642734132) (lf 128653330300956))) (node (node (node (lf 86321394720907) (lf 136353804124246) (lf 86321394720907) (lf 86321394720907)) (lf 11437260579666835947558) (lf 1794139) (lf 3309863)) (node (lf 47830433718279) (lf 1728707) (lf 1859683) (lf 3178841)) (node (lf 103914386186381) (lf 15906513101) (lf 68727060930605) (lf 3441023)) (node (lf 102266259726474) (lf 102762974726248130400632852) (lf 136905573990584) (lf 100067235512366)))) (node (node (node (node (lf 106662426919046) (lf 12214640694) (lf 106662426919046) (lf 106662426919046)) (lf 792729753094504590) (lf 119311441649815) (lf 210015311609918)) (node (node (lf 44533509529617) (lf 16241279077) (lf 44533509529617) (lf 44533509529617)) (lf 2039993) (lf 53332555816989) (lf 3473719)) (node (lf 31338296188951) (lf 127008023060679) (lf 1612345298024710182) (lf 3506535)) (node (lf 1297054836503805968) (lf 6510223377) (lf 132506990543024) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 133053390143546) (lf 13355901063) (lf 13355901063)) (lf 1974449) (lf 66526963769429) (lf 3514795)) (node (node (lf 3422740499) (lf 16241361010) (lf 3422740499) (lf 3422740499)) (lf 846779546229620890) (lf 123709890863261) (lf 3178821)) (node (lf 972878684850651272) (lf 14564335817) (lf 136905372803303) (lf 3482023)) (node (lf 127005875364007) (lf 63227757764691) (lf 16309313715) (lf 10201563160))) (node (node (node (lf 80396297311661228071944203) (lf 16241942642) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 133053390676114) (lf 136903762043033) (lf 3522841)) (node (lf 29139004497941) (lf 12617973936) (lf 53332287299617) (lf 3539279)) (node (lf 12550627467) (lf 1679437) (lf 1630361895557480490) (lf 3539321)) (node (lf 58827026571307) (lf 133605092909203) (lf 2039929) (lf 10469998620))) (node (node (node (lf 112160656171146) (lf 126458467762266) (lf 112160656171146) (lf 112160656171146)) (lf 101717107957911) (lf 51133398212635) (lf 3326251)) (node (lf 10256632912558071889926) (lf 1679555) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 846763051944411276) (lf 8707854109071898132620) (lf 16108069098) (lf 83572547584016)) (node (lf 1053944579064422538) (lf 14295916693) (lf 1990875) (lf 117659421818926)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 118761685926038) (lf 8658034801)) (node (node (lf 114908697059469) (lf 131956831289446) (lf 114908697059469) (lf 114908697059469)) (lf 33539064487963) (lf 68725718605853) (lf 3309881)) (node (lf 84628054252200188107210772) (lf 1035937878814244998) (lf 127558852821158) (lf 3391851)) (node (lf 417827) (lf 62127843385361) (lf 64329148555347) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 63225610018867) (lf 53332287234073) (lf 3490059)) (node (lf 5570453523) (lf 68723570860077) (lf 1008927827197264028) (lf 3293509)) (node (lf 50029725442059) (lf 14564270217) (lf 16712016103) (lf 3424627)) (node (lf 1450151) (lf 63228026216531) (lf 68727597867123) (lf 102265050841116))) (node (node (node (lf 11476787339) (lf 1597564) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 123709622395033) (lf 3178789)) (node (lf 117108525670547) (lf 1507504) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 1286173) (lf 6241787981) (lf 1062978719843958954) (lf 3391869)) (node (lf 58827026554891) (lf 1744981) (lf 13872528070710125199416) (lf 1597475))) (node (node (node (lf 1140973575) (lf 136354072559706) (lf 1140973575) (lf 1140973575)) (lf 101167352037526) (lf 12765570287955625000986) (lf 3457327)) (node (lf 12282175639) (lf 1745101) (lf 133056612294850) (lf 3375457)) (node (lf 990895282651824268) (lf 5033746447) (lf 62129722695761) (lf 102264245534736)) (node (lf 7315267629) (lf 16443482325) (lf 1794235) (lf 126455514972206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677958190) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 25841409253391) (lf 48934106488855) (lf 14020102025498824900700)) (node (node (lf 9731956871) (lf 131956428636256) (lf 9731956871) (lf 9731956871)) (lf 66524279136281) (lf 14832853147) (lf 3277107)) (node (lf 12282159239) (lf 4899528711) (lf 1892455) (lf 3514795)) (node (lf 1261710) (lf 1712209) (lf 13577312604388730732592) (lf 9664503824))) (node (node (node (lf 79187223900077411688054791) (lf 117660227125306) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62125695672337) (lf 66526426882133) (lf 3260675)) (node (node (lf 936828446616682632) (lf 133056611369066) (lf 936828446616682632) (lf 936828446616682632)) (lf 11584834534455803985946) (lf 68725718491165) (lf 3506491)) (node (lf 101715094462601) (lf 5973352521) (lf 66528037642343) (lf 3309933)) (node (lf 56628540203047) (lf 132506252353737) (lf 1666395090623021106) (lf 123155503644696))) (node (node (node (lf 1006739467) (lf 15435874371) (lf 1006739467) (lf 1006739467)) (lf 63225610002451) (lf 136903762043093) (lf 3178773)) (node (lf 10403111059) (lf 12685107357) (lf 6376087639) (lf 3244363)) (node (lf 10537361547) (lf 6107521035) (lf 59930565173323) (lf 3342709)) (node (lf 1450121) (lf 102158438002440724053245970) (lf 68727597867093) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 128657222615126) (lf 24740957921293) (lf 24740957921293)) (lf 31339772796951) (lf 9150562459341049888920) (lf 3326245)) (node (lf 30238247673875) (lf 811075) (lf 15101296848) (lf 3473751)) (node (lf 85837127663781805736280076) (lf 14832738507) (lf 68726792478797) (lf 3359103)) (node (lf 102816082649227) (lf 7852466261) (lf 136904835801273) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 11142112669538808283150) (lf 12617996332616565440534) (lf 1056863)) (node (node (lf 783705509597364358) (lf 15435874405) (lf 783705509597364358) (lf 783705509597364358)) (lf 12416639129) (lf 53332555817045) (lf 3359031)) (node (lf 7896026202252887867526) (lf 6912794631) (lf 1612345848116297798) (lf 3342691)) (node (lf 53328528777241) (lf 6510223433) (lf 132506789224625) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 53332287348761) (lf 3350935)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 12685107371) (lf 121510733455517) (lf 3309887)) (node (lf 972861642219094152) (lf 14027399367) (lf 13282160193960349040712) (lf 3408241)) (node (lf 15503581351) (lf 1080978823225868432) (lf 134706483716275) (lf 131951596797976))) (node (node (node (lf 2885902347) (lf 16107044931) (lf 2885902347) (lf 2885902347)) (lf 133602945163411) (lf 123709622509721) (lf 3375385)) (node (lf 14161240211) (lf 4228309039) (lf 53332555800657) (lf 3440975)) (node (lf 120409073885339) (lf 120410282221707) (lf 1630362445917470794) (lf 3424633)) (node (lf 1400875) (lf 118211795902611) (lf 136905641320661) (lf 131951865233436))) (node (node (node (lf 112710479093899) (lf 14362312790) (lf 112710479093899) (lf 112710479093899)) (lf 11437260579666835947542) (lf 52233044189267) (lf 3162411)) (node (lf 47832447000599) (lf 1859779) (lf 63229100089443) (lf 3359067)) (node (lf 121508719730843) (lf 14027432077) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 128655344124075) (lf 14564368595) (lf 136904768684216) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 118211661586583) (lf 8658067577)) (node (node (lf 82209907429036952849072140) (lf 16643981413) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16711622809) (lf 68725718605909) (lf 3506487)) (node (lf 48930482233367) (lf 118210990497927) (lf 128108608643271) (lf 3211625)) (node (lf 1297089471455658000) (lf 7583965201) (lf 132506722107568) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 53332287332377) (lf 3547567)) (node (node (lf 5570224147) (lf 16644014200) (lf 5570224147) (lf 5570224147)) (lf 1548349) (lf 1008927827197329612) (lf 3195205)) (node (lf 1269787) (lf 15638077641) (lf 132506789404873) (lf 3506545)) (node (lf 127005338427527) (lf 47834460741651) (lf 16309182643) (lf 10469269532))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (lf 3825639475) (lf 136904298930389) (lf 3522845)) (node (lf 46731190542357) (lf 12617973936) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 14698111115) (lf 5436448843) (lf 15906726115) (lf 3187075)) (node (lf 58827831877675) (lf 8043744303020015894674) (lf 66528306077785) (lf 11677319203))) (node (node (node (lf 1171471) (lf 128657491050586) (lf 1171471) (lf 1171471)) (lf 101717107859607) (lf 52232909905947) (lf 3359023)) (node (lf 10256777027746147745798) (lf 1745091) (lf 133606435250403) (lf 3490139)) (node (lf 990878240020267148) (lf 5436432455) (lf 15906717900) (lf 85771570872336)) (node (lf 3288703019) (lf 14832836821) (lf 1990843) (lf 119858445107246)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 118761685827734) (lf 8658034785)) (node (node (lf 114910844559503) (lf 133056342933606) (lf 114910844559503) (lf 114910844559503)) (lf 33539064422427) (lf 68725987057749) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 1646665) (lf 1044962122311188646) (lf 3457387)) (node (lf 811043) (lf 62128917192721) (lf 64329148424243) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 14630469699) (lf 84122371432583) (lf 84122371432583)) (lf 63225878454323) (lf 66526963769369) (lf 3326221)) (node (lf 10134659219) (lf 68723570860061) (lf 995415378645057692) (lf 3342661)) (node (lf 50031738724379) (lf 1663051) (lf 136905372803273) (lf 3506547)) (node (lf 1515687) (lf 50033618214931) (lf 66528306159701) (lf 10469531676))) (node (node (node (lf 13624270987) (lf 119861129461846) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 136904298930329) (lf 3195173)) (node (lf 117108525703317) (lf 12617973936) (lf 123709890961617) (lf 3375445)) (node (lf 33537319477275) (lf 7315529805) (lf 1941613) (lf 3416479)) (node (lf 58827831861259) (lf 5973385299) (lf 13872528070710125068344) (lf 14362001443))) (node (node (node (lf 3154255887) (lf 14630748250) (lf 3154255887) (lf 3154255887)) (lf 100617260679318) (lf 12765570287955624935450) (lf 3506479)) (node (lf 14429659287) (lf 116561924391106) (lf 827491) (lf 3408225)) (node (lf 10403111055) (lf 1504253957957566534) (lf 62129722695729) (lf 13087408144)) (node (lf 4094009357) (lf 14832803989) (lf 133056612221114) (lf 128654538260526))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 11142112670088899674150) (lf 12617996333166656897094) (lf 14020102025498824900668)) (node (node (lf 11745239183) (lf 133055940280416) (lf 11745239183) (lf 11745239183)) (lf 66524279119897) (lf 14698569883) (lf 3309875)) (node (lf 14429642887) (lf 56630687899719) (lf 57731273482311) (lf 3162467)) (node (lf 1228942) (lf 6510223437) (lf 13577380161132188794928) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 119859250413626) (lf 9597689991) (lf 9597689991)) (lf 1369155862660481040) (lf 48934106603545) (lf 3285391)) (node (node (lf 936845489248256140) (lf 136355146301546) (lf 936845489248256140) (lf 936845489248256140)) (lf 11584834533905444192282) (lf 123709890978005) (lf 3522875)) (node (lf 119309428007061) (lf 7047094345) (lf 62129454243913) (lf 3342701)) (node (lf 56628540137479) (lf 123709085524113) (lf 16443662563) (lf 10201374744))) (node (node (node (lf 1812062219) (lf 15436636262) (lf 1812062219) (lf 1812062219)) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3293461)) (node (lf 12013723795) (lf 12685099164) (lf 778331) (lf 3539277)) (node (lf 12550643867) (lf 7181262859) (lf 59930565173291) (lf 3252619)) (node (lf 1908913) (lf 102158438020455122562727954) (lf 68727597867061) (lf 10469810204))) (node (node (node (lf 42333143965709) (lf 131955757547606) (lf 42333143965709) (lf 42333143965709)) (lf 31339772698647) (lf 9150593986187843141784) (lf 3162407)) (node (lf 47830433718291) (lf 1630403) (lf 15101264080) (lf 3490135)) (node (lf 103914386186389) (lf 15906480331) (lf 68726792478765) (lf 3383707)) (node (lf 129205167055019) (lf 7852499029) (lf 136905574121688) (lf 16107044899)))) (node (node (node (node (lf 1597579) (lf 119858981978166) (lf 1597579) (lf 1597579)) (lf 97318524510351) (lf 119311441748167) (lf 1056831)) (node (node (lf 1187857) (lf 15704342629) (lf 1187857) (lf 1187857)) (lf 16711622839) (lf 53332555817037) (lf 3408183)) (node (lf 1253401) (lf 56630687883271) (lf 1612345848116297766) (lf 3424615)) (node (lf 53328528777233) (lf 7583965257) (lf 132506990739664) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 128655343566906) (lf 13355835527) (lf 13355835527)) (lf 16174686383) (lf 66526426882121) (lf 3449251)) (node (node (lf 3422724115) (lf 16107143280) (lf 3422724115) (lf 3422724115)) (lf 12685107355) (lf 121510733389981) (lf 3350935)) (node (lf 972878684850667668) (lf 14564270279) (lf 13282196222757368004680) (lf 3441009)) (node (lf 12282290311) (lf 1728595) (lf 134706483585203) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 16107724912) (lf 5033385995) (lf 5033385995)) (lf 102266796662930) (lf 136903762043081) (lf 3408153)) (node (lf 14161436819) (lf 1432179320012849198) (lf 53332555800609) (lf 3457359)) (node (lf 12550627475) (lf 981896882577490058) (lf 1630362445917470762) (lf 3449251)) (node (lf 32438747504683) (lf 133605361377491) (lf 16443654356) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 123159932829786) (lf 112710479126669) (lf 112710479126669)) (lf 11437260579666835849238) (lf 52233044189211) (lf 3244331)) (node (lf 47832446984211) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 121508719730837) (lf 15906611405) (lf 110016824881924623227781164) (lf 3506559)) (node (lf 128654538793098) (lf 14832804051) (lf 1121530463204868280) (lf 11677491246)))) (node (node (node (node (lf 1006706695) (lf 128655075131446) (lf 1006706695) (lf 1006706695)) (lf 96768768688270) (lf 118761685926086) (lf 8658067569)) (node (node (lf 82209907429036952849072136) (lf 1015909) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1531963) (lf 51133398294557) (lf 3522871)) (node (lf 48932092846103) (lf 127008023044231) (lf 127008828350631) (lf 3309929)) (node (lf 319523) (lf 62128917192781) (lf 1085497268139327664) (lf 95667712540696))) (node (node (node (lf 13745036271623) (lf 12483264570) (lf 13745036271623) (lf 13745036271623)) (lf 1466419) (lf 66526426865689) (lf 3383707)) (node (lf 3422773267) (lf 33539064504349) (lf 8265136760400524181660) (lf 3227973)) (node (lf 50029725442067) (lf 14027399305) (lf 16175145191) (lf 3359091)) (node (lf 127005875298439) (lf 63228026200147) (lf 1099011914909499570) (lf 95667980976156))) (node (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (lf 4094074931) (lf 123709622493337) (lf 3178785)) (node (lf 10182981059645553156114) (lf 1540280) (lf 106390194929471084095537184) (lf 3277139)) (node (lf 14698373275) (lf 6241755211) (lf 15906726059) (lf 3219847)) (node (lf 32438747488267) (lf 8929188018558074372242) (lf 66528306077753) (lf 12214255651))) (node (node (node (lf 25839664226315) (lf 131956025983066) (lf 25839664226315) (lf 25839664226315)) (lf 101167352135846) (lf 50033349713947) (lf 3408175)) (node (lf 10268893331) (lf 1679561) (lf 128658297348290) (lf 3539291)) (node (lf 990895282651873428) (lf 5436432399) (lf 16108069068) (lf 95667175669776)) (node (lf 7315234859) (lf 16443449557) (lf 1925339) (lf 123156980039726)))) (node (node (node (node (lf 4764852231) (lf 12214829110) (lf 4764852231) (lf 4764852231)) (lf 26941189365777) (lf 118211594469526) (lf 8657969249)) (node (node (lf 114910844559501) (lf 136354877866086) (lf 114910844559501) (lf 114910844559501)) (lf 32439015923739) (lf 68725987057741) (lf 3391803)) (node (lf 84122774184073) (lf 5436416071) (lf 127558852591782) (lf 3506539)) (node (lf 1315106070263595042) (lf 132506252353741) (lf 1666395641519816786) (lf 13087473688))) (node (node (node (lf 10268778631) (lf 14631329882) (lf 10268778631) (lf 10268778631)) (lf 63225475784723) (lf 66526426767385) (lf 3375377)) (node (lf 10403094675) (lf 68723570810909) (lf 6510338139) (lf 3211591)) (node (lf 50031738707987) (lf 6107537483) (lf 16712081641) (lf 3178869)) (node (lf 1368201) (lf 63227757748243) (lf 66528306159669) (lf 13087506460))) (node (node (node (lf 11476885643) (lf 123159664394326) (lf 11476885643) (lf 11476885643)) (lf 93091568025198314593337364) (lf 9150593986187843240136) (lf 3227941)) (node (lf 116558434312338) (lf 581699) (lf 123709823844560) (lf 3359063)) (node (lf 51129505521691) (lf 7315628109) (lf 68727060930667) (lf 3441021)) (node (lf 90067113590792198824411146) (lf 6241820755) (lf 13872528070709319761976) (lf 14630469667))) (node (node (node (lf 3154239499) (lf 15033213024) (lf 3154239499) (lf 3154239499)) (lf 1515577) (lf 12765570287405265141786) (lf 3522863)) (node (lf 118207768879239) (lf 1630279) (lf 860261) (lf 3440993)) (node (lf 10335993998) (lf 1504253957957566478) (lf 62129454063665) (lf 117657408552976)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 68727329366109) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fda45bc3cf082d 0xdf245cc7830446 0x143245dc3910986 0x143a45ec2df05ca) (w 0xbf245fc197033a 0x1d3c33c48c18666 0x231621e87a89187 0x22b4442843d0f59)) (q (w 0x227c4628880918f 0x23263a7874c918b 0x1cbe3a6874f0e5d 0xbf2465c4f50a31) (w 0x1d9c33a48cd88a2 0x233e29285d88ceb 0x234631b87650c25 0x1bea469c7670e91))) (q (q (w 0x1d9c3b248d58ece 0x236630986fb11af 0x1d9c34e48db89b6 0x237631887108d3b) (w 0x235c3a448df8a26 0x1a32470c61311af 0x9fc13c48d391a6 0x23961b188c091c7)) (q (w 0x1d94473c7670e55 0x23ae309858911d3 0x81a320c7050c81 0x19d439548ed834a) (w 0x21dc24987cc91df 0x23ce3b7861291e3 0x23d630986350ee1 0x23de1ce819109b5)))) (q (q (q (w 0x82247cc0ff0839 0x1d5434148fb83b2 0x171c15c86068d07 0xccc20e48fd8c2a) (w 0x1cbc2c148ff865a 0x18542af85250bbe 0x240e29985909203 0x1bf2482c45b09cd)) (q (w 0x61a483c75b0eba 0x3f40c1490981fa 0x2032486c7f31217 0x243e0c180fb01fa) (w 0x4a488c83b0025 0x1fac40589138112 0x216c4898804922b 0x245e31b87589227))) (q (q (w 0x1b3a48cc7050e05 0x8cc16d491b8e66 0x247e1d284e6923b 0x19f4368c7050da1) (w 0x248631786908cfb 0x1bec376c7670dd9 0x1a9631986a49247 0x1bd2492c75d0d3d)) (q (w 0x20fc00946a58d4a 0x24a63768758924f 0x4a495c85b0025 0x208c009492d9082) (w 0x24c60a18145125f 0x1af2499c2c705ad 0x24d633282ef0c5a 0x1a5a3b5c76b0c25))))) (q (q (q (q (w 0x111c46648f591ea 0x131c264885c919b 0x24e6318867a926f 0x24ee26184c910bd) (w 0x4a49ec27f04dd 0x1a5249fc15102aa 0x1d3c37146338c66 0x1b7e3b386de8dc7)) (q (w 0x202c00949418e92 0x19ec399876c9287 0x2516105867b8c26 0x251e14680fb0255) (w 0x82c33fc6350cfd 0x1b8c36646e98dd2 0x252e1c0840b1293 0x2044406842b1039))) (q (q (w 0x253e36f86fa929b 0x17a24a8c75d0eb5 0x8a43f94953838e 0x924313868492ab) (w 0x8a440246278cc2 0x255e35982ee8cc3 0x198640f82cd0cc1 0x18b60cf862d0cc9)) (q (w 0x60a332c0890309 0x256e0a7895981ee 0x55c0a9814f124d 0xb9c175841e92bb) (w 0x2586492868e92bf 0x259613889638546 0x60a48bc9170d91 0x1d9c364496782a2)))) (q (q (q (w 0x1bbe3ae86ee92d3 0x25ae23d86e18dc2 0x25b6433853310c5 0x25be30c86151111) (w 0x17b2461c8c30d21 0x185c3d64971838e 0x11744b849738f66 0x3824bac28d05b6)) (q (w 0x5be05e83fd02de 0x25de099813109c6 0x25e605f816701c1 0x251c4bb818307f2) (w 0x25de14682d701f6 0x22744bdc3bb10e5 0xb9c176852092fb 0x2606292851092ff))) (q (q (w 0x4a4c1c7f10025 0x5a4070498592be 0x220a4c3c0bf07fa 0x1c143b7498989da) (w 0xccc19c85948edf 0x1cc631887309317 0x26363f9842b1005 0x1f14445849b10dd)) (q (w 0x26461b58576931f 0x264e2c0872f0bbd 0x265615e81d90549 0x21ba39dc74f0e75) (w 0x1d9c39b4997898e 0x16441b585748e6f 0x26660e587678b2a 0x266e40781a510e5)))))) (q (q (q (q (q (w 0x267639c875d0d1d 0x1d7a4cfc7490bbd 0x1d363a686090c5e 0x41c4d0c1030025) (w 0x157c29289929347 0x25443a549938c1a 0x269e2ed8605134b 0x196c4d4c7550c41)) (q (w 0x76c4d5c19f000a 0x16f42ee49ad83a6 0x26be21e85dc8b7b 0x1d2239cc75d0e71) (w 0x267413649b18e6e 0x17724d9c6110b42 0x8324dac26d11a6 0x267413849b783b2))) (q (q (w 0x181a4cec6110b42 0xfe407049b9856a 0x188c31080049377 0x188e4a8872c8c43) (w 0x177a4dec5bb0b45 0x19da4dfc26f11a6 0xb524e0c69f0eba 0x200a4e1c233058e)) (q (w 0x221a4e2c83503b2 0x130c40849c78986 0x272e261888a9393 0x9ba4cbc4c3132d) (w 0x90c15349cd834a 0x69410649cf8c22 0x18d631a86a693a3 0x622353c285135d)))) (q (q (q (w 0x69428949af81c6 0x275634e875893a7 0x1b224ebc5250bbd 0x258413546c991ce) (w 0x276614287a091cf 0x6124edc2430b49 0x27424eec05f00b6 0x258415049d18c22)) (q (w 0x1c76399871c93bf 0x6ec10b49e18d46 0x279612182a293c7 0x1c6a4f3c1d90aa1) (w 0x130c496471b8eba 0xa944f0854e93d3 0x27ae11880a293c3 0x8224f6c6350541))) (q (q (w 0x15742c748ef91de 0x1b563aa86d493df 0x148c2ef49f18d66 0x27d610e858693e7) (w 0x182a4fbc1a104dd 0x157c2c349f98abe 0x1c3e3a7870e93f7 0x107a4fec4a905f9)) (q (w 0xbf24ffc031006a 0xda447f841b07ea 0x280e0a881889403 0x81c28785470b05) (w 0x163c0e385928a8f 0x110c22482fc940b 0x230e4618206940f 0x116417e4a0984de))))) (q (q (q (q (w 0x26c64d885dc9417 0xbf2506c36309c9 0x173c2f34a0f87de 0x284e25389fc9423) (w 0x177250ac0cd0305 0x18444f04a178862 0x25864b0826c93c3 0x148c2f64a198542)) (q (w 0x19e438885469437 0x18dc31786310e56 0x9bc34686910d26 0x184430682850a4a) (w 0x72c2f54547834a 0x88c2a3462f8bce 0x18c60f4821a8a8f 0x82231bc71d0aa1))) (q (q (w 0x9e2346c6a31272 0x4a348c27d037a 0x131c49347118f3e 0x273c1218960943b) (w 0x1d6430549618c22 0x288611880a6943f 0x26a43594a238106 0xdc4d4c2ef000a)) (q (w 0x47406a80d10076 0x26aa06ac18b0236 0x21ea512c2390482 0xb1425e4a27898e) (w 0x28ae1f784e29453 0x33450e4a2d8836 0x28c60e182d6945f 0xe9417e4a3385b2)))) (q (q (q (w 0x28de0418184946b 0x1e8a51cc4c7101d 0xda42714a3b898e 0xbec2328a3d89ce) (w 0x3140c34a3f85ee 0x13244884a41830a 0x291614582d69487 0x138a49ac935033d)) (q (w 0xb6a523c4e50666 0x132441d4a4992a6 0x293626488649497 0x1fca527c4c90efd) (w 0x13244334a518992 0x295619a84e694a7 0x69430888c304e1 0x1fcc26287f49187))) (q (q (w 0x10602082fc94af 0x12ea52cc32f0631 0x136a25cc4b905f6 0x1c1439a44bb873a) (w 0x189e313819e94b7 0x177252ec3a109c9 0x16ec46bc61311ae 0x298646c84d694bf)) (q (w 0x11e4531c6ef0ed1 0x18642488a658c26 0xd144d44a67897e 0xcb428f4a69867e) (w 0x112c20d4a6b866a 0x29be1b7857494db 0x1532538c2330b21 0x14cc2ca4a738abe))))))) (q (q (q (q (q (q (w 0x102c4a784da94eb 0xef41d889a894ef 0x116c22b82fc94f3 0x282e22a8a0a94f7) (w 0x163a51ac39f1469 0xdac2ad4a7d94de 0x29fe19988e505fa 0x86a540c49108f9)) (q (w 0x248c26b49e393c6 0x1c1439e4a8388f6 0x1c0a39ec6f50b3e 0xe642c0470394b6) (w 0xe442c34a5b8a4e 0x2a1e0a48184950b 0x9b2544c39109b1 0x20c0bf48f591ea))) (q (q (w 0x18ce31986e69517 0x1ccc3b6c76d0c25 0x1cce1c186cf8d9e 0x136a546c3910b01) (w 0x8c416d4a8f871a 0x184c3b786e69523 0x2a4e184840b0edf 0x298254ac7690c25)) (q (w 0x12444024a978942 0x2a6e2488a609533 0x1da254ec2c505ad 0x184c3b4c75b0eba) (w 0xbba550c605153f 0x1d6430346bd8d7a 0x2a9609280a29547 0x1d963b288d509a9)))) (q (q (q (w 0x182a373c7050dcd 0xdf23b4c6130ed2 0x18d43b848d5870a 0x105a553c613054e) (w 0x1fc449f4aa98636 0x233c3978580927f 0x1cbe3fd87ff0a4a 0x23d234bc6b10d2d)) (q (w 0x1eda555c0ed050a 0xaf43b44aad857a 0x105c019841a955f 0x2ace15e82a29563) (w 0xb6a55ac27f05b5 0x1d6c3054ab78396 0x1a5c1384ab98eba 0x2aa65588aa89577))) (q (q (w 0x233a55ec44b0c5d 0x248c26c48e191c2 0x2afe18484069247 0x1aca474c8e90c25) (w 0x1ace17787070eaa 0x9da560c5250a19 0x6f42f64ac38516 0x146a562c53b0a36)) (q (w 0x1352563c53b0362 0x1adc1774ac98722 0x1d7437e8ac88d6f 0x188c302475b8eb6) (w 0xd418c4acb8b02 0x148c566c5190a36 0x14640e08520959f 0x1a7c3ae8a9495a3))))) (q (q (q (q (w 0x179a569c2a50d3f 0x1fc44d14ad58a66 0x2b662258aa895af 0x17b256dc6171009) (w 0xe142724add8382 0x13a61c284e895bf 0x253e205894f09a9 0x143235dc6bb05dd)) (q (w 0x1d9430945318a62 0x27c64f882ee8ecb 0x1ffa37ac7050de9 0x1fb2570c7fb11c2) (w 0x110c5544ae38592 0x2b9e34f82a295cb 0x11ea574c8d909b1 0x139a531c61314c6))) (q (q (w 0xdf2575c4e507ea 0xc2445d4aed8612 0x2bbe09a81829177 0x60c578c059030d) (w 0x2bd614787ea95e7 0x17aa57bc2ff0701 0xbb427c4af9851e 0xf5617583d489f3)) (q (w 0xf6218cc2e70631 0xba41a743d985d6 0xf5e17583d6869f 0xd4218dc2e70635) (w 0xba4472435185d2 0x29661738a5891cb 0x233a0f0c19903c1 0x13fc29648cf8c36)))) (q (q (q (w 0xc4616f83108a5b 0x78a1a4c2e10691 0x13fc29741e38332 0x172e28185ca8a5f) (w 0x9222e4c5030b91 0x66c12342498336 0x6a60cb81a8848f 0x15b22b7c5010add)) (q (w 0xb8c1e3456d8a02 0xf0e17183c2878f 0x77a1e2c2e30789 0x65c0d541df8332) (w 0x13c60ce84f08357 0x13ca277c19d09dd 0x187435344f3833a 0x18c604486308d4f))) (q (q (w 0x23da540c4bf1501 0x187c25d48f78c3e 0x28064af8a008977 0x259257dc4b109c5) (w 0x6644d649658592 0x29de2608a76935b 0x2a6a534c2e114d1 0xb8c53c4a9b897e)) (q (w 0x253e260894e94f3 0x12541c4bf1505 0x18ac00246298c52 0x1631280048c57) (w 0x14a012c6390049 0x196c0cf40538c76 0x18e632e819e8c4b 0x67a31dc65f033d)))))) (q (q (q (q (q (w 0x1a2412f419f8cc6 0x97e345825e8cb7 0xbba167c6ad059d 0x1ae4177465d8d6a) (w 0xcae361832a85df 0xfaa1b0c6c706c1 0x1dc430943eb8dba 0x196e3ae865a8c27)) (q (w 0xcaa012c74f0049 0x1c14328432b8e9e 0x14e38280528ca3 0x194a321c6b10c85) (w 0x1ac432a46538d62 0x197e3aa87068cab 0x199a324c7550c91 0x1d5433646638eaa))) (q (q (w 0x18e63ab86388ccf 0x18ea32ec7570cb9 0x1d1c35b463b8e8e 0x1a2639487088cdb) (w 0x12334c7290cd1 0x1ca417740058e52 0x191e37c864685df 0x1b62345c6f90d81)) (q (w 0x1be431446ad8df2 0x1ac637c86ba8c53 0x19ca31ec6af0c79 0x1abc35546738d5e) (w 0x18ae357862a8d57 0x13ba278c2e509e1 0xb9427944ef85ca 0x13c627e84f089e7)))) (q (q (q (w 0x13ca277c4fd09dd 0xbb400944f389fa 0x1ad63ed80128d5f 0x4a35bc8430025) (w 0x214c00946b9908e 0x1b0642780128d77 0x4a361c7bf0025 0x212c00946c790ae)) (q (w 0x1b763be80128db3 0x2a6a37cc2cb1329 0x109435847058c32 0x1c2c2794707885e) (w 0x1ca61a18aec8e13 0x14942c0855f1009 0x1b2a3a3c5f10ffa 0x1ca423e874f8dde))) (q (q (w 0x17c43fe83850686 0x12c43db813d09ce 0x9ea3aac48b07ea 0x164009802d0516) (w 0x102c07181870306 0xc2439486cd0dc6 0x1fac2108385049a 0x1fc416484e309ca)) (q (w 0x1d5e3f685f10ffa 0x1ca23aecadf0e8d 0x15d45024771870a 0x1d743ff8771132b) (w 0x1d5c3b6891b0e62 0x1fc417e88030eaa 0x1fb42f887fd0fea 0x1d563fd87f314ae))))) (q (q (q (q (w 0x2aca3abc2c915e9 0x12c43db875d827a 0x246c492877109be 0x17ac3ab876d152a) (w 0x1fcc52b875508aa 0x1fd43f882fd0ff6 0x201411b85f10ffa 0x4243f547558fda)) (q (w 0x2b943aa4a9b8592 0x13dc2fa85b705fa 0x9b23aac5f10fe2 0x3b409e82bd12c6) (w 0x106c25887f30f6e 0x1e5c06080c707fe 0xa5413f87eb049e 0x200c22a85eb051e))) (q (q (w 0x1fb43aa860f0c2a 0x16dc2fa8237100a 0x1fd43f882fd09ee 0xfec27140c18be2) (w 0xbf406083f707ff 0xfb451540c18fe2 0x17cc3f882fd0182 0x1d560e282da8183)) (q (w 0xc6a4b1c28d12ee 0x2a6c0c3841f005e 0xb243f5896308ca 0xbec2fa8a3d0fda) (w 0x32450a4a2b8182 0x260c016827c942b 0xb240c180590fd6 0x17d42da87ed030e)))) (q (q (q (w 0x28ac50a83d50822 0x28560608a3d05f6 0x17d43f687571491 0x1d1c3ff4a15942a) (w 0x13943a3c385073e 0x24943ae87b70966 0x131c3b68a950e62 0x17d440287ed046e)) (q (w 0x3043f884f70b6e 0x1fec50a85f10fea 0x2b9624584e49457 0x1eda576c4c70fe9) (w 0x122c259847b027a 0x1bd43a384e515eb 0x200c3b688f30e62 0x17d43f684c7075e))) (q (q (w 0x3043fd88031456 0x13923a3ca150fea 0x1edc2598a2b8ee2 0x2a5448d89250eba) (w 0x112c3f98a570eda 0x8dc40287ed147a 0x13dc3fd85b70bea 0x1ff43fa80c10fe2)) (q (w 0x13de3a38a150be2 0x299257ec6ef1529 0x1a443f54a658686 0x23cc373840901da) (w 0xf543cb80c9019e 0x112c22e87f314ae 0x13dc1d7862f0842 0x285406082fb0e8e)))))))) (q (q (q (q (q (q (q (w 0x29f42f2893289ef 0x28f4272839f0966 0x18543ff8803073e 0x1d1e2fa88050c2e) (w 0x13da50aca3d0181 0x13de2f880c10e8e 0x1d1e1cf84c715c1 0x13dc06082fb0ba1)) (q (w 0x2bfe015810c95c3 0x1fac16d81bb04ed 0x1822580c7ed0592 0x122c2598aad955a) (w 0x1d6448d8a2b1607 0x295c58088d10eda 0x285422585e30fe6 0x20142fa85ab0fda))) (q (q (w 0x1fd406087fb15c2 0x13dc2dc85f10ffa 0x28ae4748586942b 0x201252bc29d0aa1) (w 0x24ca570c8030c2a 0x13942598a3d0bc6 0x185c3ff839f0bea 0x28540608ae1100a)) (q (w 0x250420440c189ee 0x17cc06044f78bba 0xe7c56d87fe8183 0xb140a381769283) (w 0x2b8609a8184942b 0xdfc23e8b0580ea 0x1db4479891b0dea 0x15d42c74b078686)))) (q (q (q (w 0x29cc38e876c8aeb 0x1e5a584c7fd0ffe 0x38c07d84090862 0x1d403c818714f2) (w 0xdfc3bb830b0602 0x1fac1c283a906fa 0x1fcc54a82c909ce 0x200c3f687d50ff2)) (q (w 0x2c361c284e69617 0x2c2c20b82ff06fa 0x157c2b287ff15aa 0x246c37187590c16) (w 0x1bcc37886ef0dda 0x1edc15e813d08fa 0xfd425883ef07f6 0x2c2e1a187ed0916))) (q (q (w 0x4f4305892908f9 0xb6a587c2bd0936 0x8740c3851f04ea 0x161c17f80750a46) (w 0x1cb41be837f0b02 0x1c7e38f871b0da2 0xbc396c033030d 0x29cc2758ad114b2)) (q (w 0x1fb416487eb0e3e 0x2b4238fc7ff0abe 0x13ac1be8b1185fe 0x2c4e4798b090da2) (w 0x2b7c57d84430e3e 0x1ffc2af8b0f0f6e 0x1fd458583430fda 0xbf42fa88050be6))))) (q (q (q (q (w 0x17c43fe80c10fe2 0x2c562e68ad48e3f 0x2c5e18583011351 0xdf41bf80d1008a) (w 0x195448d816302ca 0x62c23e86f70de6 0x11615e849b027a 0x1640a181b70025)) (q (w 0x2c660c3818304fa 0x5140c2805502e9 0x41408086ae9637 0x2b3258cc5b31632) (w 0x2c7658d8b190a6e 0x1edc58785650089 0xe141d48777163a 0x1fc416484e50fd6))) (q (q (w 0x3043ea87ef0ff2 0xd0c2fa87ed100a 0x17c43fe85f30fea 0x126453c40458fe6) (w 0x61409a847d08fe 0xc2c180807500f2 0xea41be837f0eee 0x1f543fc84e5070a)) (q (w 0x23cc37786d1163b 0x1fcc3cb8045152a 0x138c22183f908ae 0x1ff41a18b0b0e3e) (w 0xbf41ed80c10be2 0x1fd42fa88050fe2 0x17cc3fa84c70be6 0x1c7e4748580808b)))) (q (q (q (w 0x37a567c4eb159d 0x2c2e0c18175017a 0xa3c08281b704f5 0x1fb44c182c90fd6) (w 0x2c2c0a381450286 0x1b3c1bf4b1f88ba 0x2c8e2598a5c9643 0x161c592c6230c0d)) (q (w 0x2ca614882d6964f 0x2cae29181a10a3d 0xc0453c4b2d85fe 0x102409a89ae965f) (w 0x1e41808a7908fe 0xdfc1be8075003e 0xd0c37786d10dce 0xe843bb8a9511e6))) (q (q (w 0xd4c3ea87f9070a 0x562598c4210ffa 0x1d40c34b338012 0x17c41a187fc966b) (w 0x42407d8a3e966f 0x9fc4f98a7c9673 0x1bc413c87ff1192 0x2c3c23e824d0abe)) (q (w 0xda459b87b702b2 0x1ff4235848b0966 0x108440188050be2 0x4d40c38059147a) (w 0xb243f58b390306 0x27ce2fa80450fda 0xbc0ac8b1915a1 0x27cc52e808d0012)))))) (q (q (q (q (q (w 0x2ce40c3818300b2 0x3043f882c90fd6 0x17d43f6846b008a 0x1ffc2af876893e7) (w 0x2bf423e47698ffa 0x122c4f98b371633 0x1fb425987b7027a 0x2c4a59bc0450bea)) (q (w 0x3041c2839f0686 0x20142f887fd008a 0x27ce59b84e513e6 0x936126810104f1) (w 0xda41b68b1f058d 0x12cc1634b1385f6 0xa3c16b8b1309ca 0x1fb41648a3d0fd6))) (q (q (w 0x112c59887f29627 0x3044f98b13147a 0x2c4e2f880450bea 0x2c3a58fc53314f9) (w 0x2c7c3ff855f0686 0x1ff427284b30f6e 0x1fb44f98b13100a 0x11406085f10bea)) (q (w 0x27ce2af8a2a808b 0x114515c5f30fe9 0x2c4e18b841e808b 0x11602285f315d9) (w 0x200c598c4551629 0x201430b86150ffe 0x30402287f105fa 0x185458f8802966f)))) (q (q (q (w 0x17c456d88050ffe 0x11459b89410182 0x11459b894109ca 0x30655487f2808b) (w 0x8744a0c2b505b1 0x2cde4a8860895b7 0x2cee03d830d0701 0x11e259ec3c114d1)) (q (w 0x131c1dd87710e9e 0x24a423d47718686 0x11ec3708408967f 0x181448b837c9683) (w 0x182248bc55f0686 0x38c2064b43953e 0x13ac568818305fe 0xeec23d859f026a))) (q (q (w 0x13de07684f6968b 0x1cd25a3c27f05ad 0xd0c2c084790dea 0x11e437a87129693) (w 0x13b41a183090a1a 0x15742c947138ffa 0x2d3610e8ab49697 0x1cc446485890bb6)) (q (w 0xaf430487610ebe 0x157c3fe85f90fda 0x16ec3fd85251596 0x2c4448b4b4f8ffe) (w 0x16ec3f887fd09f6 0x245e3ff88011006 0xaf409e8b3f0c11 0x1bb439b8b44967f))))) (q (q (q (q (w 0x157c30287590dbe 0x2cfc3f685f90ffa 0x1ffc40185bb0776 0x1d6454d88d0968b) (w 0x2d463f682bd0c12 0x1fcc20d89170bf2 0x122c1c28b4f168a 0x11440088030b76)) (q (w 0x1ff42fc87ec968b 0x182430282bd0abe 0x2bb45a284e696a7 0x12c43db83ef07ea) (w 0xbf440284a70fea 0x1d7c3024b458fe2 0x167c502873b0aba 0x17e43fe84ed0ee2))) (q (q (w 0x16ec1dd8b3f0fda 0x1fec02288011006 0xfbc1fa848b0182 0x129c3fa84b10f6e) (w 0x2d143f882fd100a 0x159435882ce8183 0x176c302830104c6 0x23243ac837d0b46)) (q (w 0x1bc4376891b0e76 0x2c1c29184790de6 0x1fc41c28acd0686 0xeec59f87ef0ff2) (w 0x200424585bb0fe6 0x15143024263808a 0x1cdc4a884790b3e 0x16ec3a4874b0dda)))) (q (q (q (w 0x13ec13184e6859f 0x2cfc3f685f90ffa 0x122c1ed87f30776 0x1fd425887b707ea) (w 0x200440185bb094e 0x1fc417e8805008a 0x2a6c3f640c18182 0x1dc62dd8b5084c7)) (q (w 0xb6403a821d0129 0x5740b082b5030a 0x254423e8609026a 0x1b4c36586430dde) (w 0xe141d4877706fa 0x1ff427383430916 0x106c17f87710bf2 0xfd424580c1082e))) (q (q (w 0x1fd425887b707de 0x200440185bb094e 0x1fc417e8805008a 0xbf42538aed168a) (w 0x1d5c3f640958fe2 0x11ec3778a950183 0xeec0b0c7ed027a 0x122c1c28b488c87)) (q (w 0x17e43fe84e70abe 0x201424587ff0c86 0x1c4a321c3bb0f6e 0x2b543fd81610bf2) (w 0x122c3f983bb0c86 0x129c3fa84b10f6e 0x148c2f580451002 0xfd41fd80950bce))))))) (q (q (q (q (q (q (w 0x11ea0b0c7f105fa 0x190e304875d0b3a 0x2a543ac89250dde 0x1c4e09e82bd11a2) (w 0xdf23abc7ed0182 0xd0c58685810d92 0x1d5c2fc87fd0abe 0x1edc02288010ffe)) (q (w 0xbfc2f385230bd6 0x2b5456c4757882e 0xfbc24581610eae 0x129c3fa84b1100a) (w 0xbf41fa83fb012a 0xbf42538aed0fe2 0x27c16c40958fe2 0x260a04fc2c502f2))) (q (q (w 0x1fea0b0c1050202 0x2b343fd475795a2 0x2d160768408960f 0x23f429581f91269) (w 0x1d642c085870c0e 0x157c3974b498e56 0x148c583472f8b76 0x2d460168012960f)) (q (w 0x177227bc28509ed 0xc04534474d8e9a 0x167a5abc30b16ab 0x1ac438b4b598b72) (w 0x2d76315871896b7 0x2b3e2cf8acf0bb1 0x7fc2b686b10e49 0x1cbe39787fe8adb)))) (q (q (q (w 0x61a5afc3ad09bd 0x3144c14b61810a 0x1d5a5b1c41b1562 0x2ada3abc2ff0612) (w 0x110c5284b65838e 0x201424d877096cf 0x25427147718bf2 0x2dae24d8b3e96d3)) (q (w 0x101c2cf84eb0ead 0x17743a486df0e6e 0x200c1d68a9104fe 0xc040738a688eaf) (w 0x101c2048b1d0616 0x1d244b486df0dda 0x1d5c48e827f0bba 0xeec1ed87d50ff2))) (q (q (w 0x115c3cb809509ca 0x1fc417e84430fe6 0x20042dd8b690842 0x18223abc803008a) (w 0x61a58ec2d7056a 0x2dbe03a8b6d81c6 0x24d23abc7571009 0x16225b8c56b0ad2)) (q (w 0x9fc2eb82db043a 0x176439587490bbe 0x38c0c14b738e92 0xb5a5bbc13516eb) (w 0x2d945664b79856a 0x1cbe40187f10e5e 0x17745bdc27f1239 0x13b411b85a096fb))))) (q (q (q (q (w 0x163456687fb1602 0x11440087f105b6 0xe045b7840a9603 0x61c0aa808c96df) (w 0x14840db82750306 0x2dbc17f83090ff6 0x25a436f87371602 0x1cbc1d48b7d0e92)) (q (w 0xe143f982c90fd6 0x11440085bb0fda 0x159c49a42759006 0x1fec30385290aca) (w 0x148c16b8acd056a 0x1d6413f82870bb2 0x9d446888d70e92 0x1f543f787f90fe2))) (q (q (w 0x200c02288010b76 0x17ec3fe84fb100a 0x13943ab87f50bee 0x1084022809507b6) (w 0x2da422b87970886 0x1fd213ac7f105fa 0x2d9c271472f8bf6 0x9d404a87f105fa)) (q (w 0x1d5e2af858084eb 0x138a580c3af0835 0x1fc417e8b6788aa 0x190a04ac275012a) (w 0x252321c49b027a 0x1cf423c4b69947a 0x2df614682d68e7b 0x2dfe0c1812302e9)))) (q (q (q (w 0x1cf42ec84ed160d 0x1ff427d8343059e 0xeec5b587ed0bf2 0x20042dd87f10fe6) (w 0x32c47185dc859f 0x1d7c3f581591192 0x61c58182c900b2 0x17e43b887ed0306)) (q (w 0x12cc3db85bb0fea 0x148c53e87fe8e7b 0x23243ac85d916a6 0x238e24586f10dda) (w 0x1ddc3a9865301a9 0x260c1428a230bba 0x2ce408381030fd6 0x4d409d818301c6))) (q (q (w 0x1ff41a188e308fa 0xb3c22687970e7a 0x12cc1b483710f6e 0x1f543f787f90916) (w 0x10843fa809506a6 0x11440085bb16d2 0xbfc20f473d9006 0x2cfc03a83af0702)) (q (w 0x1dc44b487ed030e 0x2d4c48b87590bf2 0x16ec24d82cf169e 0x1dc63ff88031002) (w 0x1fb416489630fd5 0x238c0a38b7e91c7 0x245e017841e91c7 0x98c4c18b03830e)))))) (q (q (q (q (q (w 0x50c0a3814507b2 0x1edc4718a3f1616 0xe141b6839f0ee2 0xbec022873d09ca) (w 0x2da421087f5012a 0x148c2c7473d900a 0x254413f8b1c8ee3 0x238e2dd8a9514be)) (q (w 0x1fc43f983bb159d 0x232439d84210e8e 0x11440080950ed6 0x12cc16787b68e8f) (w 0x2543a384e50916 0x11440085bb0842 0x1d1e24588e2859f 0x181c24a856b1269))) (q (q (w 0x14ac16b82b50c12 0x2dcc4a8827f050e 0x1ffc54a88d114be 0x1d1c2728385073e) (w 0x16ec167844d0f2e 0xd4c3ea87ef0ff2 0x1144008803012a 0x1fd439e88050842)) (q (w 0xebc20b42cf96d2 0x1d1e4f883c48e7b 0x101c23c837509a9 0x23cc37186ef1232) (w 0xc42471c76b152a 0xe443b24311803e 0x27c629685d88ecb 0x2b3e20d80fd0f2d)))) (q (q (q (w 0x106a583c3bb11c5 0x2ce61d78b1d81fa 0x2cfe09a80750301 0x17c43fe8b3914c9) (w 0x1c9e31687269673 0xdfc1be86bf0621 0x1afe21c84cd0cba 0x2d3e23f8b770811)) (q (w 0x13ba5b5c3851409 0x96c2d085db0a4a 0x1ac4385819f04ae 0x1814304856b0ad2) (w 0x23244a884390866 0x1dac54a87650e76 0x157c3024b7f8b76 0x12442dd8b7f1703))) (q (q (w 0x200c4028a9512a2 0x2dfe3fc87ef0faa 0x11e439ec2ff0e79 0x105c06483d89707) (w 0xad45944b85883a 0x20142dd8609170f 0x10f43cb8a9512a2 0x148c4f74b899006)) (q (w 0x20142dd85d90c0a 0x2a544a8876b1192 0x23cc48c84d5070a 0x2dfc3ff88031712) (w 0x2e2611a82d896ff 0x2dfa5c5c4ef0b41 0x8d42c94b7f9532 0x2e3e07e841c971b))))) (q (q (q (q (w 0x2ce25c8c5f10ff9 0x2dfc400898d0842 0x2ce6401843d0f2e 0xc461bf831106f9) (w 0x1d9247cc31711f1 0x8d42ca4b939672 0x2e5e2f88800972b 0x15741f086051009)) (q (w 0x2e41c683870e8e 0x254448c847d09aa 0x299454a88f30dde 0x1fe45cb87fd0686) (w 0x2e5a5ccc4010fde 0x1dc42ec4b9b96fe 0xe341c3874707c2 0x11f426a80b9070a))) (q (q (w 0x23cc46486ef1232 0xd0c532876b152a 0x10045cc8b9b0ffa 0x2dfc40187ef0ff2) (w 0x1dc65c987ff1672 0xc2c205801b0705 0x154c18484f09727 0x11c0268b998706)) (q (w 0x255c3858b930c42 0x13541c683870d62 0x1c6c368891908fa 0x2a5447986e30dde) (w 0x2e5c3fe83430ed6 0x1fcc47183bd0762 0x1f543f787f90ee2 0x1dc654c8b3916fe)))) (q (q (q (w 0x177c00b82670351 0x14a419583810a22 0x1fe433482ef071a 0x5e464870f0fde) (w 0x181c195c27f16f1 0x1b5c1e385bb14be 0x1574402849f002e 0x23cc3688a9512a2)) (q (w 0x101c20580b507be 0x19a6184876b0dc6 0x2ce61ad835706f9 0xdf4025801b0c55) (w 0x2d45b5801b8702 0xc244c6840b080e 0x1af43f787d50fe6 0x20142dd85d90a52))) (q (q (w 0x2ce400b86d7078e 0x102c1ef80b50cd2 0x1b8c46486d1080e 0x1fe4184876b11e6) (w 0x1fcc3b888030fde 0x5240c04017931a 0xf1c00d86da8cd3 0xf1e203840b016a)) (q (w 0x1fd45bfc5f31001 0x1dac46489f09737 0x38c03a8668973b 0x197438a8b9c8cd3) (w 0x102c33483808cbb 0x1edc32e838d0602 0x2014250849f0b76 0x200c3f787f91736))))))))) (q (q (q (q (q (q (q (q (w 0x26343f987710fea 0x1dac37180170af2 0x201200bc8f30da2 0x181a00bc017093a) (w 0x67c2b5858703f2 0x1c2c27785a104aa 0x297c2ec852b0d62 0x1dac464873b0b76)) (q (w 0x1db43988a9512a2 0x16042ff85d88cd3 0x150c3348b968e2b 0x2e5e3ea87ef0ff2) (w 0x2d2412d81f90585 0x2d262dd8a5f0c0e 0x7d40cf88fd03bd 0x13c4584854f068e))) (q (q (w 0x1ff42af85871692 0x1f543f787f9172e 0x2a544a8871b11a2 0x1c2c3ff876d0e62) (w 0x1ac433786a90a4a 0x127438a852b0cda 0x1fbc3fc84a1093e 0x1db4398876b1192)) (q (w 0x5c40287ff0722 0xf0a00bc803131a 0x1c562d0859f0176 0x200c5bf8b7b14bd) (w 0xb6a5bdc7710fea 0xe4c3bb8b97846a 0x12c1a44b9b84fe 0x141c276838106fa)))) (q (q (q (w 0x1b1436a8b9b0e2a 0x1764294866d12ae 0x1fbc3fc8a5f0b76 0x1b443b588c90e76) (w 0x1ffc24e849f11e6 0x1fe41c683910cba 0x16ec24e849f0fde 0x1aa45a485868693)) (q (w 0x14ac334866d0abe 0xd245bd87ff119e 0x17cc40085bb0bb2 0x1fe4250849f093a) (w 0x1fd440187d50fde 0x234400b84010ee2 0x2a544a8876b1192 0xd26402876d0e62))) (q (q (w 0x181a294c10b1625 0x13b435f8545170e 0x1fbc3fc85f70ffa 0x16ec24f84330802) (w 0x15163fa843d0f2e 0x1c5232ec5f70ff9 0x1cec4a886d10a8a 0x1b543b58a9511e6)) (q (w 0x1fe424f85bb12ae 0x10cc21c84010fde 0x5c4018349100a 0xd5c2a640178ee2) (w 0x5c400434986be 0x5e3b887f50be6 0xb7615a823505b9 0xb722a2c62d0e31))))) (q (q (q (q (w 0x254446b860904fe 0x16ec5bf42dd952a 0xe4c3bb880505ba 0x1ffc479891909aa) (w 0x1fd400b88030eca 0x241c26b42dd8ee2 0x17dc3fa46698c12 0x10f459487968d53)) (q (w 0x25442dd8609056a 0x2b3a35fc801152a 0x1afc1e78421087a 0x1dc43fa898d002e) (w 0x5e402880305ba 0x146a16ec5bb1701 0x2e5235fc5210662 0xc5c20e46c58a46))) (q (q (w 0xc5618a82fc8e33 0x13923b8c0cb04f1 0xa6c3044acf946a 0x1bbc4a885a308f6) (w 0x122c3b58a950e76 0x1fc417d8ace8537 0x2ca600b87f71627 0x2ab624584ab1559)) (q (w 0x137c5a4c3390ae9 0x1fdc5948275074a 0xb6213ac5f7002e 0x181c15a8adf13ea) (w 0x1fdc13a87ff0abe 0x201440085bb002e 0x1cc454a89511006 0x9d62fb87fd0eda)))) (q (q (q (w 0x1fdc54a8951155a 0x201440085bb002e 0xa6c52349f59006 0x27d43fa83bb059e) (w 0x1fdc40188010b76 0x1fb43f98805002e 0xa6a4fac5f30537 0x2d242734aad8be2)) (q (w 0xbe43f88a3505ee 0x5c3fb829b008a 0x295c23e4b29955a 0x1ff43b483430abe) (w 0x1fd43f68805155a 0x2a5438d86ef13ea 0x291a4facb290ffe 0xa6c02289f50916))) (q (q (w 0x165a14dc0170fee 0x2c4c04a49f58aba 0x1fd41dd8a6494af 0x1ff452b848b0952) (w 0x5c3fb80950bf2 0xa6a52bc8010fe6 0x17ec14d4aad8bf2 0x29942458ace9627)) (q (w 0x1ff458987f50776 0x1fc452b82f9155a 0xa6c3f980170fee 0x17d414d4a579002) (w 0xb3a52bca57155b 0xa6c00b87f70bf6 0x2ca62fc87fc9627 0x2c4c523848b05ba)))))) (q (q (q (q (q (w 0x254414d80170fee 0x200452b87ff152a 0x102a14dc803100a 0x2ab414d4a578612) (w 0x17c42af87fc8537 0x2c4e46587fa955b 0xb5c098816f0265 0x2d262b4858082df)) (q (w 0x110c2714b7b8712 0xe7c04a4b7f959e 0x2e125c3c4df074a 0x247a5cdc2f9065a) (w 0x2e7e1678b9d8892 0x2e8617c83131709 0x15d25d1cb9b09cd 0xa6a29ac2f70a6a))) (q (q (w 0x5c3fb87f116fe 0x2e942548b9e974b 0x5c3fb829b012a 0x5c3fb829b173a) (w 0x1fdc13a82ce973b 0x12a41674275802e 0x5c3fb809504ea 0x5c52387f684eb)) (q (w 0xb7432e42cf84ea 0x2a544a882cf0916 0x20044018b9d0ffe 0x9d42248ba3100a) (w 0x9d600b87f70536 0x29a45b984370f2d 0x1f543fc813f121a 0x28a416c42cf826a)))) (q (q (q (w 0x162410e82cf0fda 0x1cc423d84791676 0x1db446886ef0da2 0x122c2928a9511e6) (w 0x29943fe42cf8fea 0x1fd416787fb1196 0x1ddc20b83af079e 0xe1419a83a7065a)) (q (w 0x247c273848b0ffe 0xbdc200880309c6 0x114224831d05f2 0x5c3fb829b04ea) (w 0x9d60718a56802f 0x9da14dc13b14f1 0x12b417e42cf8496 0xa545cb44af895e))) (q (q (w 0x63c0c687770f2e 0x28a608387188cbb 0x1dda52bc3311421 0x2b5c3cb80830322) (w 0x1fcc0c1890d030a 0x2cee5ad852e95af 0x136c194849d093e 0x1cc448c858109b2)) (q (w 0xe442af876d11e6 0x17fc2a643298ffe 0x2844207848896b7 0x15d456682fb06ce) (w 0x14cc28c85350b1e 0xfc4244436789f6 0x108419e8ad51422 0x246c48c84db06fa))))) (q (q (q (q (w 0xe14299876d11e6 0xd417f893f06ce 0x5c299851b0a32 0xfc63f884fb0fee) (w 0xaf426c89070c15 0xfc419445758942 0x174c3f787f90a0a 0x20143fe87f7002e)) (q (w 0x260c08187f28653 0x14c401580830612 0x1ac438b8183030a 0xe343f787f9093a) (w 0xe4c3bb83870722 0x1fcc216879687e3 0x20c4c1810301ee 0x241e0c181850056))) (q (q (w 0x5c2e983f114c2 0x1ddc3b5870f100a 0x15745c643f18726 0x1edc25082bd0c16) (w 0x1ffc3bb83f10292 0x20141c283910726 0x2c2a5ceca9512a2 0x24342448b9f87e6)) (q (w 0xc2419e80551636 0xac1c0837f011a 0x60c0c2890700ea 0x12843db833d8292) (w 0x24645ce84d909b6 0x13b43b688f31236 0x17ec3f683290ff6 0x1ff43fb87f51002)))) (q (q (q (w 0x2a4a194c8050d52 0xd9c0c187fb01c6 0x19743db814915ae 0xe1426983910ffe) (w 0xe021b3c7f1002e 0xbfc0c28a9380ea 0x14cc3db85190292 0x1d40c24b9d8cba)) (q (w 0xd41c0893f1747 0x148c28d851905fe 0x2e743ff855f0b02 0x1db45cec91b0e62) (w 0xc245b74ba5802e 0xcf60a4833d15ae 0x128432e82bd0ed1 0x1b8c48d833d0f6e))) (q (q (w 0x2e943fd876b0eda 0xca42fd87ed06ce 0x1fdc3fa8017100a 0x1aa43fe87f109f6) (w 0xcf6129827c8653 0x1fca0dbc105036e 0xd4289841d0612 0x1fac082827d0342)) (q (w 0x1ffa1b3c2370486 0x1da61c28391163e 0x23cc48c8b9d09b1 0x1da400b87fd0eda) (w 0x1da6402848b002e 0x1fb43db83671565 0x4d40ab893f0292 0x29841f8842106cf))))))) (q (q (q (q (q (q (w 0x1dac387880509b2 0x23cc48c8a95124a 0x2b5c13a818287e3 0x1ffc32e87b70292) (w 0x2a4a13ac4d30722 0xd9c56b81850612 0xfc413a84d50842 0x1c3c492891b1232)) (q (w 0x2a543b688f30dc6 0x1da43fd84ed0ed6 0x122c3fe8017100a 0x1fc435484fb0652) (w 0x9d63fa87f71002 0x62420e807515ed 0xd9e0e185908653 0xfc6227844505f9))) (q (q (w 0x111624e842309a9 0x113e28c832f1599 0x284232ec29505b5 0x14cc56a86a987f6) (w 0xfd41b488c08ed3 0xbe429e8a109183 0x2a4e2b8858e927f 0x17b229cc5391421)) (q (w 0x8f42d04ab3852a 0x19cc31681df0b86 0x1812339c7d50ff2 0x19cc35e849d0b82) (w 0x296c2a7858703ea 0xe442af83470682 0x1fbc3fc87ff1612 0x23443ac872b09da)))) (q (q (q (w 0x2a5438d876b0e76 0x2d6c38a41f58ffa 0x19ce298830906ea 0x6a60d486290cd5) (w 0x19ae17c83351421 0x139a52dc4e304e9 0x12a404a8af78cd6 0x5c13a87f514b6)) (q (w 0x1dac39d859e94b7 0x16042918518963f 0xbfc184855f0ff6 0xe1451a8b6f0ffe) (w 0x11543f8842109ca 0x1b9c36888d10e56 0x112c3f987fd11e6 0x13ec2548805002e))) (q (q (w 0x1fd43f88a0b0bee 0x9d613a801714b6 0xc2c1c8801b0819 0x2dc56a8a690ffe) (w 0x13bc2cf85a50b72 0x1af41dd87d50a0a 0x1fe419f86b10e16 0x1bd439d847b0fde)) (q (w 0x1dac53386d10dce 0x2c1c214842311e6 0x150c40080170776 0x1fdc13a88050922) (w 0xd9c2aa8ac494b7 0x2d8a5adc5330bda 0x4d40a2847b075e 0x1bd43db84d915ae))))) (q (q (q (q (w 0x234447987130df6 0x2004389c7f30922 0x2d6c3ff839104ea 0x1fdc402801714b6) (w 0x103252dc5f90fda 0xeec184847b16ee 0x9d447986f50dce 0x241c3824b5b9002)) (q (w 0xebc23d813515ae 0x1ffc3bb893f1552 0x1fc438983910726 0x200447986f5002e) (w 0x12443fd8b5b0fe6 0x1fb452d8275100a 0x2e1a389c7f70bf2 0x1bd42fc87ed15ea))) (q (q (w 0x1c4c49f809511e6 0x9d440083bb002e 0xbe417d8094920f 0x1034059801a94b7) (w 0x1c2c38686b10602 0x9a41a281a895eb 0x14441be80b30042 0x2bd42778309081a)) (q (w 0x16042ff859f0b46 0x1fe4245849509d2 0x2dec1dd87d50fde 0x296c29c8b688043) (w 0x10320d4c713002e 0x6a43fd830916ea 0x1cec010847b026a 0x1b4437386f50e1e)))) (q (q (q (w 0x2344479876b0e56 0x241c50887ff0a46 0x1c4c52d80170a86 0x9d440083bb100a) (w 0x28441988b688043 0x1fcc52d846b170a 0x9d438980170042 0x157c2cd8aca8043)) (q (w 0xd0c3ff8b090722 0x200413a849114ca 0x15944d441a98ffa 0x15341868303009a) (w 0x1fec276850d0aa6 0x1c6c54081a90a66 0xedc1e086f50e1e 0x2994479876b152a))) (q (q (w 0x5c3ea87ef0ff2 0x12443fe83431002 0x1ffa0d4c52304ea 0x18142ae855f06ce) (w 0x1d642f385ed0b72 0x12443fe801711a2 0x1fdc40281a904ea 0x122c27443678042)) (q (w 0x29942cd860489d3 0x1cac3ac858109d2 0xd0c40088d11612 0x1ffc2af836704ea) (w 0x148c29980210ffa 0xd9c52d80171422 0x2e143f944e9900a 0x284229cc2ff0612)))))) (q (q (q (q (q (w 0x1c3c29c850d0a46 0x13a43fd84ed0ed6 0x843fe880108d6 0xd9c52d801704ea) (w 0xd9e1db8b3c8043 0x16942e080b714d1 0x2e52274c3670b3e 0x1c140c887770746)) (q (w 0x14cc1f884530f2e 0x1d9458387ff0fe6 0x108440080170fe2 0x201413a84910042) (w 0xc040778a688747 0xe8e1d187f68a73 0xfc43bb85711719 0x1ffc3f983850726))) (q (q (w 0x12443b28b0709aa 0x8421080170fe2 0x9d446886fb0fee 0x2afa2cdc8051002) (w 0x6a440247138776 0x165a0d4c7f70b36 0x6441c28777046a 0x12440fa870509aa)) (q (w 0x1e5c46886fb0fee 0x1b9c38987f308a6 0x8400b842111e6 0x13b42a6855d0352) (w 0x1fec4008a950e36 0x166c3fe83430746 0x1aca0d4c80504ea 0x16942d184ef0b82)))) (q (q (q (w 0xc043f58279046e 0x102420380e301da 0x1dac373873b0e26 0x1fbc3fc85e511e6) (w 0x1fc450583530842 0x1fcc1dd845d0f2e 0x8400b81a90896 0x13a20fac2751002)) (q (w 0x11e423d80eb0602 0x1bd439d8409080e 0xeec479876b0dce 0x13a651a8a928747) (w 0xc045348aef08fd 0x101c07180e701d6 0x1b9c37a84950812 0x113c27588f30746))) (q (q (w 0x1fc421087d50ff2 0x1fcc1dd845d0f2e 0x8400b81a90896 0x150c0fa82751002) (w 0xe8e3b7871283eb 0x20122cdc73b0ed5 0x1fcc1d187fb03ea 0x8421081a90896)) (q (w 0x7d600b880104ea 0x23cc37386f5169d 0xeec0fa87fd0686 0x10840d4844b0fe6) (w 0x5c40082750042 0x6a619985348043 0x2b5a0fac48b0c15 0x1c1437a8a81026a))))) (q (q (q (q (w 0x17c43fe834311e6 0x10843fb80210802 0x17962f8802084eb 0x134023870b1731) (w 0xe341c38a790d62 0x1c6c26a8b931502 0x1bec36886e70dea 0xd0c46888f3152a)) (q (w 0x238c1d885e50ffa 0x1fe424882750fe6 0x842cc87d50fde 0x9d651584210fee) (w 0x2012359c3910ead 0x27ba13ac02104ea 0x1d6426a8605070a 0x2344389c4910df6))) (q (q (w 0x1ffc2998ad50b72 0x124413a80170eca 0x1acc5c8476f8fee 0x23443ff872b11c7) (w 0x8400b85230a66 0xc841be49078fee 0xf7405c8747071a 0xd0c53285651502)) (q (w 0x16e430285f10ffa 0x1d6436886f50bce 0x1fbc3fc88d111e6 0x9d400b80210b32) (w 0x241c3b787f70922 0x29941d78aa88edf 0x238c3ff49ef8ffa 0x2014468872b0fee)))) (q (q (q (w 0x27ba471c0210a46 0x1fc4471853d0be2 0x124413a80170042 0x20143b787f30fee) (w 0x16e455686048edf 0x8413a876f0bce 0x1d643fb8491002e 0x1d1a471c80511a2)) (q (w 0x13541be83dd0642 0xe140e185968643 0x159454080b90642 0x17943fe834314ca) (w 0x18142ae88e30ffe 0x1dbc2f385ed0b72 0x1bec3ac86d10dea 0x1fbc3fc88d111e6))) (q (q (w 0x9d400b80210b32 0xc863fb88050922 0xe1c023801d1351 0xe0c1d883bd071a) (w 0xd0c53287291502 0x23cc37a86d10922 0xc242888b910612 0x241c3b587fb0e1e)) (q (w 0x1f543f787f90a46 0x5a3b7c7f70042 0x235213ac2750bce 0x1574389858f0806) (w 0x1ffc24887590c0a 0x1ff41a18a650abe 0x9d42dc86050bca 0x234447987590da2)))))))) (q (q (q (q (q (q (q (w 0xc843b787f70922 0x9d60108a2b100a 0xc8617f83091625 0x2952389c1c30b29) (w 0x8413a804508b2 0x17943fe476f802e 0x23443ac86050abe 0x11643b785e70b72)) (q (w 0x5c13a8021008a 0x1c4c2f645e5900a 0x17943ff8a350a7a 0x11422c8a5b0fe2) (w 0x179600b82750042 0x11642f2848b09c5 0x5c0108275008a 0x8632f8624802f))) (q (q (w 0xbf213ac2bd0c85 0x6443cb45e58ae2 0x169412c85ca8c87 0x10b45a247138b3e) (w 0x23562dc85ee8edf 0x1822381c7030b0d 0xbe425b48e38b76 0x241e14782d6896f)) (q (w 0x1d0e35887430b91 0x106a4f7c5230a3d 0xbec22f43d387a6 0x1840c24a2b85ee) (w 0x29564fa860a80c3 0x136a549c53714e1 0xc9c2864aad8856 0x2b2e1f683d8957f)))) (q (q (q (w 0x2aca56bc7490bb1 0xeec2044ab38a76 0x23364668b8e95eb 0x101a583c1430301) (w 0x4040c14b098776 0x16ec1dd84f69627 0x1a9635282a489ef 0xb5a59ec23704ed)) (q (w 0x8cc2ca4b458526 0x2d6e14985ec969f 0xfec17e4b638a7e 0x1fdc30c880496d3) (w 0x185429f880296df 0x2d3c00b86170ffe 0x201400b86170ffe 0x2e1e14982da969f))) (q (q (w 0x2d3c30a88030b1a 0x5c40286170ffe 0x11541ff85e68b1b 0x163400b86151006) (w 0x185c3ff8b4f146a 0x5c5b787f1100a 0xffe0e382da802f 0x163617e836f0b1d)) (q (w 0x173a508c5f31421 0xb525a7c5eb07f6 0x16e45a94b6f843a 0x254400b860f0bd2) (w 0x2d4e40284a1100a 0x17a45c6c3f70b9d 0xe7438184ba971f 0x1c0e2fc82c68977))))) (q (q (q (q (w 0x9dc13d810104a5 0xb245ccc7eb1723 0x2d4c37e4b9d8fda 0x1edc250818f09ae) (w 0x8c43bb8b9d058a 0x5c30782db0376 0x2d4e3ff88050842 0x19a6250818f0cd1)) (q (w 0x1ff2593c60f164d 0x6442af8a770642 0x3ec3f98797164e 0x1fac13d8a9b01c6) (w 0x1edc16287ed0592 0x8c43bb839d0cd2 0x16e416d821d0376 0xb5c15a8b530bd2))) (q (q (w 0x20143ff80170c1e 0xa4c5b284210fee 0xb240dd8b988643 0x1822334c2c50fda) (w 0x19a43db84a10eb6 0x5c30788010b76 0xb6c21085f1056a 0x3ec32184ba8cd3)) (q (w 0x8c43f5827b0eee 0xb143f682c90376 0x190e10e80170c1e 0x182c3b087311509) (w 0x157c32187b70942 0xb6c10e86690ffa 0xad421080170c1e 0x1ffc40187f705ae)))) (q (q (q (w 0x19a60e182d88c87 0x1fb4164828b0fd5 0x16ec3a64a77858a 0x1d6c305474d8c1e) (w 0x20042f887fd0abe 0x29dc3db84a10e9a 0x5c3078669056a 0x2a123adc27f0842)) (q (w 0x14ac2e385c516e2 0x1cc446485df0bba 0x1fbc3fc87010dfe 0x29de00b860f0faa) (w 0x2a1600b860f1591 0x29dc305857d0bbd 0x1bf437f89511192 0x1d6c32146ff950a))) (q (q (w 0x20143ff83211006 0x17145b843218fee 0x14ac2c446438b8e 0x200c321860f0732) (w 0x182430585b90bd6 0x1c0437e873112a2 0x183c3ea87ef0ff2 0xb5c15a82db043a)) (q (w 0x5c3078ac9002e 0x37c1f984888dfb 0xac4c18b1b00ba 0x1fac0c18b1301f6) (w 0x1fb41648a870292 0x12843fa87b7058a 0xb6a380c48b0922 0x714098475b92e2)))))) (q (q (q (q (q (w 0x263421e879701fa 0x1c0437e875b1006 0x1ffc00b82db05ae 0x25c609e847a8dfb) (w 0xc843fb86fd1009 0x200c53b8ac88dfb 0x183c16c821d0526 0x200a53bc27f002e)) (q (w 0x29dc15a82930dfe 0x1bfe13f80170c1e 0x5c37f87010cd1 0xfcc07046ff8ffe) (w 0xbc0138419025a 0x61c0a381531306 0x1fb407e890d12b6 0x1e5c14687eb0592))) (q (q (w 0x200c4c6843d0856 0x1bf400b86ff0526 0xa3619087f7100a 0xc8601880c90025) (w 0x1641f9c1431285 0x1bfe100808c8dfb 0x253421e80fd0f31 0x182a380c4cb103a)) (q (w 0xd0c23e490d857a 0x26361c984d8929b 0xfca53bc52b16e1 0x10f453043f3828a) (w 0x12cc25882fc950b 0x2b261c987789537 0x25ae58483bb12d5 0x86a4fec3f513f9)))) (q (q (q (w 0x7c410a4b2783e2 0x11542748a0a96a7 0x2e760d6851a9733 0x154a5d2c1470309) (w 0x1b7c4cf4ba78686 0x54c0a789429753 0x118c17c84669757 0x119e14882da88c7)) (q (w 0x2fc0bd4bad8462 0xbc20e4baf82f2 0x6b410a4bb1830e 0x2ed61b78a049767) (w 0x2b263f580871591 0x206a5dbc07102e9 0x2eee40b8bb98be2 0x1de25dec13d0df1))) (q (q (w 0x27e25dfc819072a 0x2f0615e86f913aa 0x1682354c6a90bcd 0xc8420e4bc38486) (w 0x6844df4321882e 0x26fe28c85210a46 0x23ba5e2c67f0411 0x20a2477c9fb03b2)) (q (w 0x40c4b34bc78bf6 0x24ec4f489971793 0x280a5e5c0890116 0x17dc5934a038206) (w 0x5544f4815713fe 0x2f2c49d89971406 0x272a4ffc997090e 0x210425787c5057a))))) (q (q (q (q (w 0x7344e744af932e 0x2f2c4ff81849397 0x27fe565841c939f 0x4a5e5c1071259) (w 0x17c5934bcd818e 0x159c3034bcf8436 0x41c0aa89e897a3 0x265c5018187030a)) (q (w 0xcbc18d4a039276 0x2f5620f841b17a7 0x27a25ebc225033d 0x2f664cb815502a2) (w 0x9ea5edc3510911 0x40c4934bdd8366 0x7644414bdf820e 0x2f8e083818697c3))) (q (q (w 0x20a2504c6111411 0x2f862fd85f717c2 0x2f1a473c8e70545 0x27041504bc78486) (w 0x12bc24449c18412 0x249420a83130542 0x824440867715a2 0x273c3fb86111186)) (q (w 0x24ec08489c901c6 0xad413f8a18882b 0x105410e82d905b6 0x20a42fb8be109f6) (w 0x17cc4e38bc70bf6 0x40c4e489e900ba 0x60c0718109020e 0x1fdc42089970c22)))) (q (q (q (w 0x280c03a893b139e 0xbc243841e882b 0x280c20a8bd902fa 0x60a20ac9971276) (w 0x130c20a44af8206 0x1e840818710882b 0x24ee0d08a6a9187 0x9e24cbc1a50d71)) (q (w 0xcf40de89c784a6 0x273e111877a9393 0x168a4f4c2430b45 0x19fc1034a038e72) (w 0x29ae121826a9433 0x2f1e17284fd1355 0x17aa5ecc07d0415 0xbc5e94be184fe))) (q (q (w 0x14825e9c41f0836 0x27025f2c02d005e 0xfd420d49c18c22 0x40448843cd879a) (w 0x340864be7820a 0x68459e4be9800e 0x19fc31a82070542 0x9dc0828bcc967b)) (q (w 0x26943034beb84f6 0x2fb60d28880934b 0xa825f7c5330a35 0x2fc616482390572) (w 0x2fce43c85bb10f9 0x181a2f2c98b0bc9 0x1944d54bf58abe 0x3440b1406380c6))))))) (q (q (q (q (q (w 0x13b42d04065826e 0x2fe6184838097ef 0x8325fdc3950b11 0x6944a2467b8cf6) (w 0x2fb65f68810928b 0x16025fec3950f05 0xe441bf4bff8c2e 0x2a3630f8a8c9803)) (q (w 0x11f24f6c9ed0c25 0x184430784931246 0x19c631486709247 0x17ec4934c0383be) (w 0x301e164892e980b 0x3e4604c08b030d 0x301e60389429817 0x303641382c9101d))) (q (q (w 0x2b8a607c15112b1 0x1d3c1bf4ae3859a 0x2d42608c61108fa 0x2d4610b821500b2) (w 0x942609c1530025 0x305615982518bea 0x120e24183ef07b1 0xd0c4fd86c906fd)) (q (w 0x26942ed4c17872a 0x183c60b49a58c1e 0x14944d24c178c22 0xab410a4c198abe) (w 0xd0c1c989229837 0x307e158821a983b 0xc62610c0fb0305 0x32c5894c238d7e)))) (q (q (q (w 0x13d428d4c2584fa 0x30a60de8214984f 0xfbc1ea4c2b8386 0x30b62fc881687ab) (w 0x84a617c5fb101d 0x1f4a109c1c3037a 0x209a618c4910926 0x20bc3bd87bb183a)) (q (w 0x4d40a981551867 0x53c0a88c32986b 0x30744ae4c33826a 0x1b7436c86c3125e) (w 0x307609a8c351866 0x20a40a9814f1259 0x14a62948bd29867 0x61a5e9c08b0431))) (q (q (w 0x88c25d4c35805a 0x61a61bc6110c1e 0x6f413e4c398212 0x32e08489850196) (w 0x1e4a61dc2fb0755 0x1e8a61ec7d1087a 0x32a61fc87b087a 0x1652065c10915e2)) (q (w 0x32c0c14af1946a 0x16d429440cb8212 0x2413e833d030e 0x42461a81090196) (w 0x22460340cb8196 0x124c3dd433d8116 0x17c10945299052 0x6140818107180e))))) (q (q (q (q (w 0x32c16587eb030e 0x25a41bf4c078592 0x310616382d8986b 0x40c0c186fd0452) (w 0x1fac603808b122a 0x1bf616480cb0596 0x35248ac1bd0431 0x1ac45eb4c0781d2)) (q (w 0x18b438684f097af 0x31161a1837c9887 0x12ba623c34306fd 0xb1c19e8c498286) (w 0x8a40de82d90432 0x32c37e880715c6 0x13941b6817a8197 0x17c0f846fd8966))) (q (q (w 0xb62109c1850426 0x1b7411682170556 0x614081810702a6 0x12ba155c0cb030e) (w 0x22436e44af829e 0xaac625c08b010e 0x2612155c0cb095e 0xe4c26d4c4d8212)) (q (w 0x83c15682d8989f 0x3144158818498a3 0x12f42724c518196 0xbc417a82f3075a) (w 0x4c2fc8c1d125a 0x85c361822f0316 0x54c0ab81470e22 0xa440c38185020e)))) (w 0x3144155808f052e 0x60ec0cb095e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(11,95663820357678),(13,8296332500252484392701897606357010),(16,1598832846787936290),(18,127242025229758921382625287),(32,954875284208885897),(34,1094498417932353582),(41,129660024460957366941220875),(48,13624262795),(49,2028404384167642876792489273040902),(50,703177750965524787600633831443),(74,8301953677456122576942),(79,8117508747569197695121),(96,9187316319954550644782),(101,118209983750207),(106,3122240455364105195389349438561857214248787978),(176,824254399454986286),(183,995414277253963912),(207,1819509228529090594),(212,1085496168560664777),(213,1324114368627269638),(219,8929264565456209068167),(239,10994520702001000833034),(240,10994736874783114616842),(241,10994736881380184383498),(250,14020520861914041778236),(265,1053944579802652814),(291,11289920813158069854226),(292,11289920815357093109778),(294,133603012305043),(296,102816552476818),(303,129359342613637189834522644),(305,7932937716893443678254),(314,517286693199637728055689100903967705489437),(326,1080987067548942382),(333,16617195862012035563948715911860674566),(341,968375636454793232),(359,1094477526137757862),(366,940873120095347694268727517276),(375,14794739153262386675778),(392,827042477460491792596444201032),(394,7933054826979652026503),(396,117661167575174),(397,126457260597382),(400,7969961822627082592394),(404,100953275899619970961358928),(405,499769),(414,6863008546769201127487),(420,1630361895557636173),(423,119860459298954),(424,128656552321162),(432,130567973429475023482601484),(435,284756435538809090376894529542),(465,316947410474823938545774420030),(481,12470404365078758055954),(482,12470512451469814947858),(483,3813882065134348640283395988509286813479223330),(486,995413729444282515),(489,1094493471136465043),(490,995415378779332754),(491,1089988771796639890),(492,1089990970819895442),(501,124523639479311455545344020),(504,1121515618656944322),(505,819741454247182390),(511,1908920),(522,1835103),(546,871548477895258300936702566480),(551,8560329705974532849858),(561,1117015867454570648),(563,1441945),(577,1089992620019769490),(599,14429937811),(603,8265136760399987286172),(604,123160135155868),(605,2596428236360868531539409442701329),(628,72846451646454874102145218),(631,194620672491619),(632,194621209362531),(633,194621209395299),(635,21270183533375360018037615293094092825),(636,16242229475),(660,8264979100320718872634),(662,1621357445551800392),(663,1621361843598311496),(664,7302553858654636807934968194465862),(666,1085496168560591049),(668,16617195862012337758505639367315480582),(674,1625854444552159266),(675,20106865613482366968483541180318138385),(694,2271899778577775247328590166507581),(695,13429788193594314162220),(698,2596457946921811380661609713369117),(710,72846340916443688849703106),(717,203967997657150),(734,113643749955256794804297784),(740,13724918087124272185396),(741,13724936103172250435636),(754,72846525446937569775861936),(777,237503102304318),(784,14351864145614343323654),(785,3121521),(786,1747451634491162658),(787,282280554242613596177798807570),(788,14942159955973048975366),(789,15089733908562725388294),(790,1842027226665943074),(791,16712106200),(792,129204361674891),(793,2810167),(794,3547451),(795,1914089222441615402),(796,1769969632628015138),(797,1787984031137497122),(798,3350797),(800,3514641),(801,2535600817311215543855833514786850),(803,3318037),(804,3186967),(808,3514649),(809,3547417),(810,3547421),(813,126034796609696959604080660),(814,16711549081),(815,3187043),(816,100067437412415),(817,3186983),(818,11745312907),(819,3186987),(820,1540281),(821,1121529362619441353),(822,14647165200672710262850),(824,11031450212346624032774),(825,1247046469598402444111371694857565554346160134192789567782743683244104),(826,3383599),(829,38689094494803009225408526),(830,2744623),(831,3547439),(833,3186995),(836,3285347),(837,3318087),(838,11621728016005348016142),(840,12282380438),(843,3547447),(846,3383611),(847,173181672079422),(850,12802319643320634392602),(851,13872496542762679066649),(852,1121529363693281496),(853,3350845),(854,3318099),(855,124804368777350),(856,14942313105852063088706),(857,111225898334040836727963745),(858,80273610948643),(859,80273610948709),(860,1035908187906162790),(861,1089951383434608754),(862,15052993570294320398402),(863,127008761258150),(864,1080944184179867760),(865,702641815480746012),(866,132505110978665),(867,1116972981198831736),(868,3023183),(871,184176788357182),(872,3514703),(874,3187027),(876,1053922586415644778),(878,657604719695413264),(879,3383639),(880,2842967),(881,3449175),(883,3514711),(884,12654745684133082873870),(886,3383643),(887,3416411),(890,3514715),(892,94905289007684416478355482),(894,1013422628717961364),(895,648596970684858415),(896,9150404798711757217846),(897,15772131484),(898,4612122917624927993888),(899,122408203798455938494070850),(900,222109000089699),(903,3449191),(904,684627416971264024),(905,921139219441970303187357958226),(906,916177787583101432530488442964),(908,1040450275608019079),(909,3416427),(910,3481963),(911,38689795678274732618809406),(915,1643868843061641250),(916,100949254004975754705297488),(918,13355827335),(919,102816014876718),(920,3481969),(921,4722789861921246396430),(923,3383667),(924,3416435),(925,3449203),(926,118761684885575),(929,2434178864865468816033824912195636),(931,2312442308819152052944432278290450),(934,309521584070553927758970847288),(935,2842959),(938,1507465),(939,111225898334040836727963728),(941,16711876792),(942,94905288935628472513347613),(946,38689795628729639025442878),(947,132506856521904),(948,9187568552323835470040),(949,230906032537662),(950,233105055793214),(951,103366736668787293322403865),(952,828762947153215635),(1115,1094495120471548102),(1116,8264925050529462878257),(1117,12322934004627232448586),(1118,196819561537603),(1119,196819561537571),(1120,121510599205058),(1121,5608490317826732245016),(1122,9150621011629736509529),(1123,9150666047626010296409),(1124,3449209),(1125,1094503917638443206),(1126,968386083359834265),(1127,13872496542763753201752),(1128,227057741840446),(1129,3088695),(1130,1121523865061097589),(1131,38690090862203211029659704),(1132,194072393007166),(1133,38689205319405182097276960),(1134,3481959),(1135,1914086473058533414),(1136,316949224343254281396377288766),(1137,114852675792889122835365948),(1138,119311240405195),(1139,153522700935649406041897353242),(1140,202868486029374),(1141,38689795660254835611516976),(1142,91277699689437103546294314),(1143,21270183513565901021192847237761589262),(1144,8855419025868775497821),(1145,235304079048766),(1146,38689094494807957900247062),(1147,106389641527148872540037137),(1148,1040450275608043655),(1149,91277847263391892245962766),(1150,14020088512500382261301),(1151,118211527385238),(1152,309521583996834513706558095408),(1153,1121528814205984944),(1154,123709018415257),(1155,16711647415),(1156,14429659278),(1157,14429667481),(1158,114852675792881974466011165),(1159,84672663699510),(1160,963850593868234838),(1161,657604169671082030),(1162,101716638163086),(1163,968389378673074311),(1164,3514721),(1165,3481935),(1166,1974456),(1167,132506252411081),(1168,3449143),(1169,240187873635572358946872336410),(1170,3416379),(1171,981864992377716826),(1172,3121499),(1173,80273610948732),(1174,1008886590141939808),(1175,837749804301860922),(1176,837755852756664378),(1177,12483756188),(1178,247613398103517356856889933858),(1179,14631485535),(1180,3481903),(1181,127007620407335),(1182,11437814525719537303574),(1183,1121529364297220297),(1184,1441853),(1185,819735405792378934),(1186,316943783365179566349508534286),(1187,100615582810248),(1188,2810191),(1189,28413003779757911230824462),(1190,12765628835850359627802),(1191,316941969902780279295553617942),(1192,3416445),(1193,136905573728433),(1194,117659623145518),(1195,14315123807345938333762),(1196,10336018579),(1197,12550611091),(1198,102814740168794),(1199,14430003350),(1200,284754923200821343185946230806),(1201,15100993689),(1202,18136064257745605194104854),(1203,14698070163),(1204,3383631),(1205,284754622187009192525403045914),(1206,9187528005075795230806),(1207,136354475286653),(1208,104575551798932480008347677),(1209,131951596937240),(1210,136904298651801),(1211,123707340300424),(1212,116560917389461),(1213,8486484121853924925523),(1214,8929260079443331440723),(1215,15503745190),(1216,13208413754460270542886),(1217,783706608773414958),(1218,968356393055764614),(1219,14832328853),(1220,8634085096041432768608),(1221,132505715417264),(1222,106390194929471084095078417),(1223,1008926173768187997),(1224,16108069073),(1225,2535600816102068336287974356025400),(1226,132506856325324),(1227,69518621698681120282239015),(1228,132506856136880),(1229,8486484158686758821927),(1230,287236849347511855016967454742),(1231,15200693644016407478328),(1232,968380582647120006),(1233,118210520342666),(1234,309521584107519482296520900664),(1235,316950433453554850310979813432),(1236,2028448957264014187361744988487686),(1237,247607957051759257103510880262),(1238,264949393987766175309473398790),(1239,10335928343),(1240,13688060629973029552184),(1241,287236849347511855567058911254),(1242,2596448045819016551326959614181398),(1243,91277847263391892178780174),(1244,14020376746725965987948),(1245,119307481817234),(1246,13651153631026661179442),(1247,38386042693122816755359914631568482326),(1248,235226743528457478738983337998),(1249,132503634903196),(1250,9150422825756194070571),(1251,8929061902373465800850),(1252,1089973376687194258),(1253,94906986144187786790887450),(1254,93695551328666912121282582),(1255,6862837375892594237487),(1256,91277699838055891182370830),(1257,13208332681418425950255),(1258,3121467),(1259,113643749955255696299327544),(1260,7895891077217273716791),(1261,13651108582383788974135),(1262,1400971),(1263,11474154070013546741802),(1264,267427390867306544109615136794),(1265,11745443982),(1266,94904919870141509616984090),(1267,13355929156954310008879),(1268,13651113095329265180727),(1269,79724123619464),(1270,38689094494810157191938090),(1271,127006881923177),(1272,7627077366491404415415201427030088),(1273,316950433158366405036788400176),(1274,1085495067505197165),(1275,11437733460926311882774),(1276,114852675792884724251983932),(1277,111225898334040836727767088),(1278,8302030249098034610370),(1279,73148055835491134084399250),(1280,995413729243439254),(1281,1878064824006098994),(1282,16175169744),(1283,1013429227600052418),(1284,235225534455054903770786086934),(1285,1121520016837673154),(1286,123709823754443),(1287,995411529817456834),(1288,1121523865262686420),(1289,1013431426891710658),(1290,120958829699220),(1291,113643749955257344492765209),(1292,15975159617400802197542),(1293,136903694680169),(1294,981864992377716831),(1295,15200693646215699202108),(1296,114358941237388),(1297,114358941221003),(1298,2028404386284037923462672724082694),(1299,136354072559711),(1300,127008090284167),(1301,1117015867454570701),(1302,1013428677844312214),(1303,8043730760880152952927),(1304,1540273),(1305,188),(1306,1085491219483205826),(1307,10335953035),(1308,119858982019126),(1309,119856968753176),(1310,15101264077),(1311,1117016417008984216),(1312,1204366),(1313,963850593868234847),(1314,1540279),(1315,15101296841),(1316,16712106168),(1317,14362894431),(1318,128657222615135),(1319,117657408626704),(1320,117659421892654),(1321,131955757547615),(1322,7707912406611942490279523723739196),(1323,9187568538578664890567),(1324,119311374540934),(1325,1013427025824710702),(1326,123709823754385),(1327,316950433453550339013697060920),(1328,38689205319407381657403424),(1329,38689094629935189986885658),(1330,38689574254288856049926206),(1331,4612122917624525439038),(1332,247615514018863101733507317766),(1333,93695994050526330485137446),(1334,1121520016703504534),(1335,15906717917),(1336,16175169768),(1337,13356005721448725102666),(1338,1121528813870252208),(1339,20771641885508748347590385332159676450),(1340,2028466291749516060052333485178886),(1341,1013429226861772953),(1342,1085496168627806416),(1343,71032730808078462130602154),(1344,12765709902292852490266),(1345,316941969902793790644325449754),(1346,316949223642192432153032392729),(1347,14698127502),(1348,106390195001530327535157280),(1349,84672462856331),(1350,1657386792527921249),(1351,106390194929471083826978848),(1352,1507473),(1353,16175169767),(1354,228707009282110),(1355,316950432568012044583183843357),(1356,783679667718283310),(1357,1013431425616593053),(1358,12550865053),(1359,209465555796030),(1360,38690238436163497690366014),(1361,15200693646216236204092),(1362,55919313100224310939861132),(1363,38689094494809606832078874),(1364,8486475169637500256450),(1365,316949223531480426020239458329),(1366,871548477747684348347026112544),(1367,316950432973840416403817455645),(1368,118761685926023),(1369,136904701575321),(1370,1441849),(1371,1908912),(1372,15385161086952794718268),(1373,15975159621249294188566),(1374,136905574064343),(1375,13208332681419164295238),(1376,13208413754460270772294),(1377,12282380454),(1378,136904701657304),(1379,136904701657271),(1380,6715258910908740976686),(1381,1089990971155439762),(1382,8560329705974331408578),(1383,1085491220020101314),(1384,15503999174),(1385,38689094494810157191872538),(1386,1121530463808970968),(1387,15200693644017212915800),(1388,75264118786712700272050370),(1389,499761),(1390,136903694680231),(1391,15101296721),(1392,1163291),(1393,102266258841655),(1394,15101198429),(1395,38689094494810157191938074),(1396,38689205319407381120532512),(1397,15101239504),(1398,119858445148206),(1399,1228827),(1400,8892375602350840627376),(1401,1228939),(1402,103367400751576146292432918),(1403,1121529363223478473),(1404,136905573990583),(1405,123709555384477),(1406,190773858123838),(1407,7896026202252887867535),(1408,118761685434451),(1409,118211594076295),(1410,221199),(1411,86321730314382),(1412,103367400751576146292432966),(1413,8117522241875204046988),(1414,15101263953),(1415,316950432973840415854866948125),(1416,15503999047),(1417,12282183827),(1418,9187573055923462799573),(1419,2028456387322249135360833805762570),(1420,38689094629935189450014746),(1421,120956816359563),(1422,118761685926041),(1423,38689906390261073732845630),(1424,4722789865220049715214),(1425,123708816728209),(1426,13614273655877214765116),(1427,8633913992245169733770),(1428,102816015007790),(1429,127006881423399),(1430,127000640020519),(1431,2028466291749516060051783729364998),(1432,9187573055923462873301),(1433,8043618171440365387911),(1434,1228815),(1435,15385161086953331589180),(1436,1504253958830006342),(1437,297137347494842347175700660290),(1438,8782738975626274227393163868626986),(1439,10066550799),(1440,232760536037206414168659542038),(1441,38690238436155800974508092),(1442,2039996),(1443,1540153),(1444,111225898334040836526440525),(1445,132505111232621),(1446,466993),(1447,1121529362955043000),(1448,7158129430352400441490),(1449,8633913992795529724042),(1450,2028466291749552949036331521163270),(1451,247615514129584100224161562642),(1452,1666466560019808338),(1453,16712007896),(1454,13318846477486608433158),(1455,72543851202621598749753488),(1456,10067517575),(1457,16712081624),(1458,233),(1459,136904298954965),(1460,1103503418432487618),(1461,16175169617),(1462,1163287),(1463,12617973809),(1464,2535581007852255610590876081225762),(1465,124524082331787358938792016),(1466,1261591),(1467,221207),(1468,1507389),(1469,13577380167729594302541),(1470,12617965721),(1471,1085491220020125890),(1472,114852675792886373922201692),(1473,856719797112265680849350508615),(1474,8929206035155875692742),(1475,2039984),(1476,16174776465),(1477,111838699131638170830815282),(1478,16443654361),(1479,1121529363693248696),(1480,1089973376754573478),(1481,103375480425478781741383687),(1482,132506722107537),(1483,16174743697),(1484,75264524660127665011499202),(1485,8929206035155875668169),(1486,127558852821167),(1487,66498705311953524133896332),(1488,8929264583050610270409),(1489,1261583),(1490,12550643854),(1491,1630361895557619754),(1492,12655042961844489355320),(1493,842273196279382070),(1494,1253521),(1495,990895282651816076),(1496,118761685434503),(1497,127005405601962),(1498,132505983910093),(1499,66498447057536491931697290),(1500,129204831010870),(1501,100063209406518),(1502,94905289007702009469853725),(1503,1080963975791386678),(1504,2596457948433337581042625440620570),(1505,13651113095330338922551),(1506,15975159617400802197518),(1507,29922832695022814377361414),(1508,14698602643),(1509,8265109701964690702432),(1510,873796744135131270),(1511,8633913992245169840270),(1512,114852675792886373519163437),(1513,96768768655495),(1514,1035946125889290374),(1515,18777373889419200718953646369133576209),(1516,11142112670088899641361),(1517,70730278001252019729547402),(1518,1040432681274695830),(1519,981902926401323098),(1520,136905573990457),(1521,14429569159),(1522,127008760782983),(1523,963870935705796694),(1524,963870386017198219),(1525,873799495061913738),(1526,8486511180284925698087),(1527,1121528813870399654),(1528,11585118260682304167978),(1529,1089990964712218714),(1530,114852675792886373922201660),(1531,13651113095330943262770),(1532,12322888963682485272590),(1533,13577380161131920097297),(1534,1008885488952279121),(1535,13577366650333306880080),(1536,12322934001328496132110),(1537,1338782648789837784812605715595270),(1538,842253403929231450),(1539,25577393810342749760629556947743772732714110763015),(1540,11745280135),(1541,11745304711),(1542,981886985562701887),(1543,14698094739),(1544,27808651518886542504574990),(1545,873801142450143366),(1546,6936818044912077586578),(1547,309519165923762275976738906126),(1548,2535600817008984079946625629782072),(1549,851283145722814630),(1550,968375636455440447),(1551,842269348727054478),(1552,12282183833),(1553,8523413693230698774662),(1554,100616455241875),(1555,1094503917638443174),(1556,101716638163114),(1557,12416573610),(1558,102816551878710),(1559,102816551747638),(1560,85768417288283),(1561,1008891537675518010),(1562,1860038328519835662),(1563,279807093454690238819551412241),(1564,14429905038),(1565,1008923428546740368),(1566,9150287705671201398812),(1567,9150566928848098377817),(1568,12483690652),(1569,34458149445222360280301602),(1570,12322906978081263190086),(1571,12322906978081263190030),(1572,14429692051),(1573,96217066496016),(1574,968374534997622918),(1575,106390194929471083826642961),(1576,968375636455678015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c0be895f1825 0x304e06584af183a 0x8741178c170d81 0x24ac36c8bdf1852) (w 0x314415585f90bf6 0x3074044808b00ea 0x304c0c180cb095e 0x10f454c874c8557)) (q (w 0x20143fa88010fee 0xa4413f88030f2e 0x2144c24a99856a 0xf62609c1090106) (w 0x157c61b4c1d8bea 0x10741f68c1c986f 0x61c0178c1d883e 0x31462fd84af020e))) (q (q (w 0x314e3fa82cd101d 0x31564c182cd1285 0x315e3fb82cd1021 0x30c43e184a110f9) (w 0x1e442dd878c98b3 0x31762dd887898b7 0x11262fcc4d18a9 0x1d32630c28d0892)) (q (w 0x200c400874d8936 0x32a631c7b7100a 0x28f425e4c5198a2 0x319e52d8c6589c6) (w 0x207440f874d1035 0x1d3663182cd0f72 0x20642718a6f14e1 0x1c042dd8c1918ae)))) (q (q (q (w 0x207c40d8817102a 0x2a6260cc421103a 0x108460c82cd18ce 0x72c0de851b0e9a) (w 0x9fc30782b5058a 0x17d42fc84fb0526 0x4242fd8c53001e 0x314462f81530306)) (q (w 0x305415580cb095e 0x60c0c2810900b6 0x12bc6288c5f02a6 0x13da155c0cb0556) (w 0x13de21886110c1e 0x1ffa54cc6111681 0x1fca5a0c819059a 0x2a6260cc80d059a))) (q (q (w 0x1edc632849b0842 0x20142358135028e 0x10b462b860f14b6 0x201424d81351532) (w 0x314a628c1470f6e 0x13b440a4c578bf6 0x319e184881498bf 0xad413f85f50e99)) (q (w 0xa4c40e8431058a 0x306414887990cd2 0x318a3a6cc570556 0xb1440184310bea) (w 0x9fc33482b50526 0xb343cb82ab1832 0xb3439782910e9a 0xc2c59746698e9a))))) (q (q (q (q (w 0x1de460b8c2c8e5f 0x8c40c280751682 0xb6c10e86610466 0x1d362fd8c530cd2) (w 0xb343bb8c171651 0x2d040c280750e9a 0x87433082330462 0x17ec629866905b6)) (q (w 0x1f5c1b38bb88e9b 0x292440e4b299026 0x18242dc86431493 0x1bb439887590b0e) (w 0x183c594847b0de6 0x204c3eb88090c22 0xb6c10e8c17102e 0x2d043bc83951822))) (q (q (w 0x2052594c18700ea 0x2922181c3030a3e 0x18242c485b90a56 0x1b2c4b489510e56) (w 0xe5459483030702 0x183c3dc87790936 0x2d0416d821d0c22 0x1622181c18700ea)) (q (w 0x25a439a83810646 0xec04b863f0c82 0x19061ca86110c1e 0x29e44008c611831) (w 0x1f543fc861106ce 0x29a2365c33f068a 0x1940b1860907d2 0x1bdc37686550eb2)))) (q (q (q (w 0x62c32086cb08f6 0x3194608812b0f2e 0x126c52d839501c2 0x1f543db828d0eee) (w 0xbc18182cd0ff2 0x1844307818700ea 0x198410e801518a6 0x3042181cb4105b6)) (q (w 0x126c1de83b114d2 0x1f543db879718a2 0x314c0a381350ff2 0x53c62a801502ae) (w 0x1de21f4c74d02a6 0x195453480650316 0x11ec54c86f7084e 0x30441a2833f14f2))) (q (q (w 0x204c3dc87990936 0x18441f482cd0fae 0x3e40718661002a 0x314c18181071832) (w 0x7141198231038e 0x55c15a82db0376 0x31543348135028e 0x1963a68153029e)) (q (w 0xfa6166807d0ef1 0x19c1b0865502c9 0xec453c8a690ad2 0x126c03c818b077a) (w 0x1edc3bb879718a2 0x1941f487f90faa 0x38c5a08661002a 0xc0c0838c1901f2)))))) (q (q (q (q (q (w 0x8cc11881c718a6 0xad416d81bb038a 0x19a409a814702ae 0x1d340a9814f18aa) (w 0x1ddc166877880cb 0x2d041ca806480cf 0xb6c11880670466 0x62c32040658cd2)) (q (w 0xb3403e87b90f32 0x1141dd880086c3 0xd84146879718a2 0x8743088065063a) (w 0x306407c80e31682 0x71c6298303020e 0xad40dd81c50466 0x315409a814702ae))) (q (q (w 0x19c3a68153029e 0x19633482db0462 0xfc09889bb0255 0x19416b406781f2) (w 0xcfc53c40658cd2 0x7140954303868a 0xd860a98184867f 0x30aa1f4c22905b5)) (q (w 0x8a416d82d9055a 0x1084273406580ca 0x1986045821a8c83 0x12f2334c1bd05b5) (w 0xb62365c2f705f2 0x31644c74735841e 0x263e3658a468e9b 0x138a334c6690429)))) (q (q (q (w 0x1d9a4ddc48b0842 0x1902524c21503ce 0x13ec28d4a99870a 0xbf2594c5f90bea) (w 0x8625a0c3a1074e 0x13e25dcc02b0062 0x17a2608c55b0be2 0xfdc56e4c178382)) (q (w 0x30ea56ecc170b9e 0x16c0f84c2d85f2 0x70c0de8c2b0432 0xbc451a85349877) (w 0xd0c590453585f2 0x28d426f4b21898e 0x314e14985e898a3 0x315654a86ef1299))) (q (q (w 0xf645c280090635 0x185c2af871e98af 0x31860ec854e8e3f 0x82a631c53b0a35) (w 0x187445a4c698cfa 0x9da4b7c96f1116 0x237c3b64c6b851e 0x4f458c48df89da)) (q (w 0x10c43cd4b198596 0x10c43cc4c6d906a 0xcd45ad4c6f903a 0xfec3174c7189ce) (w 0x138c63882fd18e7 0x1d6a638c80b147a 0x2044216880d0196 0xc8263ac42118e2))))) (q (q (q (q (w 0xa5c63a4321806a 0x32c1f44c758592 0x1e6463a8c6f101a 0xb2416582970fd6) (w 0x31d614785ec8197 0x31de21584310f49 0x31dc3d8842d1111 0x217c21e87a098f3)) (q (w 0x31f614582da98f7 0x32060658c7f8452 0x2da2612c1011849 0x139c51e84e3066a) (w 0x16bc067825296d3 0x94e1848510819f 0x144617c82fb0759 0x16be63c8c7b10d5))) (q (q (w 0x9e2641c3431151 0x1222642c41b019e 0x2aa21a6c4a9069a 0x1eaa198c4170662) (w 0x221a643c883085a 0x852644c7af085a 0xc6c20e4c8b80b6 0x1fcc08488fe991b)) (q (w 0xcd463a88030862 0x296c51e84e705fa 0x3212647c7f10842 0x1fcc0608af90212) (w 0x1fdc21e842d1006 0x32c6408797191e 0xb2c30782970842 0x3ec3aa81308183)))) (q (q (q (w 0x32e14884210fd6 0x32c3aac29107d1 0x30606082c90596 0x247a065cc8b0431) (w 0x1792640c2f714f6 0x17b43b385e907ee 0x2e4415482768bcb 0x322e29f8766990b)) (q (w 0x323e21085ed0b5d 0x13fc16f83011675 0x324e14a8a9c9923 0x139a64ac3911031) (w 0x11244fe4c97940e 0x132451c880d1933 0x250a64dc4151016 0x13ea64ec0f701f2))) (q (q (w 0x33424144fb85da 0x2f9e0848be68907 0x327263bcc7718f5 0x185c4fd4c7b81f6) (w 0x238e30a88e293f7 0x2bd24fcc61713f1 0x3e45b04af5898a 0x1ca62638728993b)) (q (w 0x2e6a222c4c10889 0x10541464b9b8666 0x2f1e0ce8bc6851b 0x1d1a544c61f1511) (w 0x240db474785c6 0x1d0e2818742836f 0xe8a359c61f0d65 0x185c5e043a3898e))))))) (q (q (q (q (q (q (w 0x300e0cc8c029783 0x2382648c3091921 0x185452f48e18c36 0x2e4e2648b9294bf) (w 0x2dc23b2c61f0ec9 0x187c25d4b718a02 0x29de27f8a768977 0x2dca321c5010c85)) (q (w 0xb2c59e4b738c36 0x111630c8444967b 0x1dba5bdc61716f5 0x1314584476f8982) (w 0x30062618c009613 0x2a2260ec5fb1839 0x186c16e4a898986 0x19e004806685bb))) (q (q (w 0x29923b2c4c30ec9 0x18642ba4a65898e 0x25ae262896a8aeb 0xe02477c61711dd) (w 0x1304184839300fa 0x245e0158916993f 0x102c60680e312cd 0xe0436686e31612)) (q (w 0x16ec40f46cd8c22 0x8bc16d827f0bba 0xb2c3f580c10c1e 0x27bc2c449678592) (w 0x2e1c307821d0422 0xc2440a82ff0e56 0x30403a833d0d9a 0xb2414b82cb0fd6)))) (q (q (q (w 0x14642aa84fa8423 0x206411785330b22 0xbfc18488150422 0xcf403a80c10d9a) (w 0x166416482cb0fd6 0x112c6384211852e 0x8461648211101a 0x147a638c2ab07d1)) (q (w 0x20645b98523035a 0xbfc184881512ce 0x2074638880d0d9a 0x1d43a480c10422) (w 0xb2c3f58297067a 0x1d543cc42118592 0x184430784db0322 0x1fac04387790182))) (q (q (w 0x207a366c2c90596 0x161c2f888170abe 0x183c10e822f1032 0xb6c2f88c3a92cf) (w 0x2044108881b12ce 0xb2416587eb0d9a 0x84614b86fb0e56 0x86414880310219)) (q (w 0x31416d82ab05b6 0x1fac1148187030a 0x844366c2c90596 0x245648a82da8423) (w 0xbfc0e581bd0a3d 0xaac4068309102a 0x8444b486110702 0x1b3403a82db0592))))) (q (q (q (q (w 0xb2416587eb0452 0x259e2fb8c3a8423 0x205a4d7c075135d 0x13b42874ca18bee) (w 0x2cce0038b328a1f 0x2efe116822f177d 0x328e16d81cb0b29 0x2efc3bc83951032)) (q (w 0x8441c286cd010e 0x84616482cb0fd6 0xe4c3c842c998fa 0x2efe1c987748d9b) (w 0x139a57cca0b15f1 0xd8c1a74ca59416 0x32a618488a0994f 0x2c4a655c02b04f5))) (q (q (w 0x17c5a84cad8286 0x15662ac84fa995f 0xc242928ba90815 0xa225d4c6110c1e) (w 0x2b7a34cc6390d32 0x149445a4adf8916 0x1dc45894cb19142 0x5140c247718202)) (q (w 0x61a65ac0891967 0x124c3c04cb7810e 0xbec1f78b5e9973 0x1ec04b4b5f85f2) (w 0x15142974cbb806e 0x32f627d85188a8b 0x11419781b10a3d 0x27f265fc38509ce)))) (q (q (q (w 0x13ec28c85fd065e 0x32fc0db8983001e 0x161c1c284e709ca 0x157c4fc87610e62) (w 0x183c164821d0ffa 0xa5c16b82b50ee2 0xb2c108828b100a 0xcbe0dd8c84836f)) (q (w 0xb5c16481b70be2 0x2e420dbc2110516 0xa5c49947618376 0xa323fec2110516) (w 0x2c6c0b049838596 0x6dc13d80df0916 0x7140e381bb12ee 0x1ff410882c90ee2))) (q (q (w 0x183c4c18a5b0ffe 0x8cc108828b0596 0x8cc16441618592 0xc3c1838a78836f) (w 0x12ec491894f06b2 0x183c1ce84931506 0xb2410e80c10c22 0x5843fd87f90faa)) (q (w 0x112183c13d0596 0x62c18387f7131e 0x3ec02187f30f2e 0x9ec5f580e304c6) (w 0x8c40dd87771722 0x6dc3fa87ff0fe2 0x1edc14b82110592 0xc244a543078596)))))) (q (q (q (q (q (w 0x1fcc0c28075072a 0x2fac0718263028a 0x8c40dd877704f6 0x1fec0608611060e) (w 0x5840db87ff0fe2 0xa5c16582110592 0xa32060c2110516 0x2320b0c2cb036e)) (q (w 0x25dc5858cab00aa 0x6ec2558149150e 0xb5c1638231038a 0x3040b08a5b0516) (w 0xa5c16482110c1e 0xaf447140c18596 0x227429288b082c3 0x226429288a6836f))) (q (q (w 0x98e61185208423 0x224165c1550309 0x24445f3895e860f 0x8a416444bb8016) (w 0x190c30540c18182 0x21b23bbc6090593 0x167a3dbc8690b76 0x12cc503459f8776)) (q (w 0x1fc62928bfa8fab 0x67a1cdc39b16e1 0xe543c647f78582 0x22bc2dd88aa8ff3) (w 0x1f3c24d88788ff7 0x248e32a87628ffb 0x20324a5c5bb1039 0x14942ed494f98de)))) (q (q (q (w 0x34406980629307 0x27ea031c16502c6 0x32aa068c9f90c46 0xccc2f64165805a) (w 0xe540684623866a 0x185454f88e281a3 0x2a0e5c78c7494b7 0x144a54fc2291765)) (q (w 0xc241e34b8f8612 0x308e3ac8776878f 0x14ec2f48b8d0bd9 0x7140b74c6f8526) (w 0x2a7a642c2db09c6 0x90c1364cab83ce 0x304032879a997f 0x1e7c50384169983))) (q (q (w 0xbf419684810f42 0x1e7c20a84a9094e 0x1052661c4c91476 0x281c6618cc589ce) (w 0x1e7c20a8a3b0952 0x230a661c4c90f42 0x1dea461c401020e 0x3043f64cc780fa)) (q (w 0xd0c43747ed802e 0x30416688069993 0x6840e682149997 0x2c5078ab0999b) (w 0x201c0ec8816941f 0x3346071841a999f 0x221c3d7861d1509 0x63c36e4a85882a))))) (q (q (q (q (w 0x6343b94cd38d86 0x15c0384cd5831e 0x236a0bbc17b02ee 0x304535417b8c3a) (w 0x1c005832094d7 0x31162638c448643 0xa92623cc47102d 0x19f41bf468d8d1a)) (q (w 0x2864309467d8412 0x20740d2889e9433 0xcb419988b699af 0x30430b876c916f) (w 0x2b9e0608ae699b3 0x60a66dc3f70ba1 0x9041384cdd8056 0x140c12e819e99bf))) (q (q (w 0x27a61dd89e884bb 0x1a5c2ed850914d5 0x30446886130e92 0xc241a188988a13) (w 0x2262670c38106fe 0x23ec40b8ce3834a 0x157c6304ce58416 0x33a611682d899cf)) (q (w 0x33ae30b839513e5 0x2cda352c6a508f9 0xbf418e8a950c86 0x29c424584b110ce) (w 0x7ac05e8087176e 0x6140158be91222 0x20ec3ee88390306 0x18542ae82970182)))) (q (q (q (w 0x33b624e86b0966f 0x33be0c281451221 0x13825a4c3971691 0x1af2270c48b0842) (w 0x2a3a678c49f093a 0x127c6764a8f8872 0x16ec2e38c4299db 0x14641968acc99e7)) (q (w 0x33d6141862c959b 0x175e2c185d70c0d 0x2f0a67bc14312b1 0x6125e1c8690f6e) (w 0x2f9418c4cf9810e 0x13625f2c6bf0a42 0x51451b4cfb8922 0x33fe36a871499fb))) (q (q (w 0x17aa680c0c111a1 0xe4446d45eb88ba 0x318e0d68c629a07 0x341627184b11681) (w 0x2c8c53d8d0789ce 0x2c1e07b8b069a13 0x342e07181a104e1 0x3436305854908f9)) (q (w 0x105443585af02f5 0xc4593417b90be 0x185c1ce8cfa8063 0x343e071896499f7) (w 0x5ee42f839302f5 0x24dc4688b37143d 0x2f40ba848b0956 0x287e51f818300e2)))))))) (q (q (q (q (q (q (q (w 0x1dfc488814302f6 0x21ac043808b0c2a 0x30ac0e580cb0432 0xb6c06081bd0526) (w 0x119c62082d9056a 0x217a0bdc8250452 0x24440c88143143e 0x21c04586150efe)) (q (w 0x72c065821910d6 0x3040de82931856 0x1e8416c82b505b6 0x8a416c8467058e) (w 0x25c20bdc82502f6 0xf842e54a1f8926 0x2cde5b38ace8b97 0x2d024f2c0c113c9))) (q (q (w 0x2d9e27184e508ae 0x21b2688c24315cd 0x124c574417b82f6 0x8a45c34d138182) (w 0x25b45988af09a2b 0x2cc6431883b10ce 0x2c438681d70c55 0x279427782a10346)) (q (w 0x2f0c1218a6b197e 0x3043ee883910d2 0x262c1b782fc8163 0x13c46304d178b26) (w 0x9aa68dc5671a33 0x160a4efc0c113be 0x9745c54d1d8abe 0x8740d28b3084bb)))) (q (q (q (w 0x2892598c209041a 0x2e2e0e781d70346 0xc64017803302fd 0x4d427a86bf0a42) (w 0xad42b3860a82ff 0x4fc31082d90c4a 0x20e442e84910282 0x17cc30c87dd10c2)) (q (w 0x87442f817f10ca 0x5fc4a082a482ff 0x6840d281a310c6 0x304104820d043a) (w 0x10e426a417f97e2 0x2a040258a248d7f 0x2a1c103885d0346 0xaec16c87c1043a))) (q (q (w 0xa9c15282b5057a 0x20e40bf8075160a 0x23cc37a87dd10c2 0x19fc54a8951124a) (w 0x217c30c84150c26 0x17c4432417f8182 0x20944a0c1d9054f 0x20340bf817b0fe6)) (q (w 0x21b4412817b0fe6 0x23d40d180f482ff 0x87413f8649040e 0xaec16c82d70c4a) (w 0x24945f882a1056a 0x304309867f152a 0x19262fb885c81eb 0xa744328a5b0922))))) (q (q (q (q (w 0x218405c80f503b2 0x217c30c84150fba 0x13ba07ac0c10486 0x189413f865f0a12) (w 0x73c15a82b905ae 0x3d455389e503b2 0x1d245e185a30d4e 0x2a5446889250e72)) (q (w 0x5fc43487b70486 0x3043ee886110d6 0x20940bd87f3101a 0x21b442f8619082a) (w 0x14261198b8681eb 0x34864fc8d1f90ce 0xa945a2c2b51689 0x348e0608a95124a))) (q (q (w 0x1822692c2590c11 0x8cc4814d278922 0x182c4fc855d10ce 0x7644f64d2990c6) (w 0x26bc13849ed8182 0x68c4d549af8416 0x1a5c30485c3135e 0x2a54309893912a2)) (q (w 0x73c284886719b2 0x2e1c10e869f0542 0x21742488141027e 0x3043ee88611072) (w 0x17dc09a82430c32 0x21a412189ed10ca 0x2b9c20a885f0c32 0x90c42f8619082a)))) (q (q (q (w 0x3d40bf8b4510d2 0x5ec3f9880d104a 0x1c3468d40f590da 0x6940d1862b144a) (w 0x21940ec89ed041a 0x184c38d867f0be2 0x1f744308839152a 0x4fc0a085990182)) (q (w 0x21ac30a885d126e 0x17cc09a818500ea 0x82c5a6826e82ff 0x60c03a80e30b87) (w 0x2504152469f830a 0x18540bf8a95124a 0x5ec3f9886d10d6 0x5fe41280c1101a))) (q (q (w 0x82a4a0c27f04d9 0x30447349ab80ea 0xb6c071893c91cf 0x81c03a821d030e) (w 0x26be0d289d1127b 0x24da49ec93d0419 0x5fe0bf89d18be6 0x2d360c18149126d)) (q (w 0x24843b6826f01c6 0x154a68dc6791272 0x9b42788a250096 0x61c31280e30cbe) (w 0x81c03a81a50346 0x1c6c33f869711f6 0x7640608a950c26 0x17c443289d1040f)))))) (q (q (q (q (q (w 0xae45a382d9043a 0x18540bf82b50576 0x1f74430883910d6 0x1664412886d101a) (w 0x247a0bfc17b0fe6 0x336468f4d2b9416 0x4d41524d2d9272 0x1d43478185124a)) (q (w 0x764060820d127a 0x21742378d20927b 0x24944a882a50be6 0x76449e86771a5a) (w 0x3040d285f110ca 0x15440278a2488df 0x157c11089ed0e3a 0x824598861719b2))) (q (q (w 0x20e409a818500ea 0x68c06087dd10c2 0x21940ec8d2d127a 0x169c6294b318be2) (w 0x348c30b896d0a36 0x34b449e81a11662 0x218c2f8886503b2 0x11be43689d108de)) (q (w 0x218441c8207054d 0x274430b85990fba 0x87413f850910ce 0xaec15c82d905ae) (w 0x81e436846f056a 0x219c3bf822313f5 0x282c1c2839f0742 0x34a424584e309ca)))) (q (q (q (w 0x1a8c34e87310eb2 0x282a153c7f31076 0x11be27284e70966 0x1fcc406820702fd) (w 0x5fe07a882502f6 0x24e449089af1529 0xa8435186a1124a 0x4d434f42078182)) (q (w 0x3043098ae70d2e 0x343a351c1a50b4f 0x24da4d7c18715c2 0x76443286a30bee) (w 0x2ddc1384207840e 0x19e4492892113ca 0x69410386798cee 0x203443482430182))) (q (q (w 0x189432f84ee8d47 0x21a412185a693a3 0xf0a2d3c86d0c2a 0x11d405c83df0d5a) (w 0x13bc2d188e30e16 0x1a3c4ce873912a2 0x4d40c1869f01c6 0x61c10e89aa88eb)) (q (w 0x259413f80e305b6 0x169c49e847511ce 0x21a4121886d0182 0x2e45e344758f6e) (w 0x168c0eb81cf0506 0x1a5c15080b11786 0x184c57389250e72 0x90c06089ed152a))))) (q (q (q (q (w 0x1edc436861510d2 0x250416d40b18346 0x2704350821d1242 0x19222d3c0c10542) (w 0x13bc4d9469f827e 0x18a4312870b0506 0x75c0e7869f0c42 0x60c03a80e30b4e)) (q (w 0x218441c8135030a 0x169e43282430fba 0x168c471846d0c91 0x1a8434e873b0eb2) (w 0x90c43285a713ca 0x115c4ec446d90d2 0x219c2108a350bba 0x122c2af84e309ca))) (q (q (w 0x23243ac88e30c0e 0x76415086a10d3a 0x185412180c11076 0x30433c84748b4f) (w 0x2c223ac8690486 0x169c23a81a308da 0x185440688690d46 0x2c643587b710da)) (q (w 0x1d43098a87126d 0x346c535820b0d2e 0x2a9a236c0c1034a 0x13bc0ec88f516ee) (w 0x90c060859b1786 0x11d6436861510d2 0x76447d8b0512c1 0x26cc34984ef1272)))) (q (q (q (w 0x11d45a680e304da 0x874236862d0e1a 0xae45a382d90f82 0x2c415a82bd0576) (w 0x218443586150f6e 0x90c43680c10fba 0x19e2058c80d10d2 0x347a236c2430182)) (q (w 0x69423682070c2e 0x2034434824310da 0x20943f9817f0162 0x2e1a103c17b01ea) (w 0x26bc03a820b043a 0x11b612180c108da 0x1c2c0e7825d11e9 0x60c31482a101c6))) (q (q (w 0x1a7c0a086350e76 0x2b9c309876b026a 0x90c06087dd1072 0x217449b88650346) (w 0x81c23688650bee 0x3d40bf88690162 0x5ec3f9880d104a 0x76415382a084bb)) (q (w 0x90c43680c104ba 0x2c4103880d10d2 0x5ec3f980f502fe 0x1aa4271425d904a) (w 0x25b428d84fb1732 0x68412e861710ce 0x20ec103886308da 0x2c4406886910da))))))) (q (q (q (q (q (q (w 0x3d441287f302fe 0x5fc0588b4502f6 0x5ec3f9882501ea 0x16842e585a48163) (w 0x18b432f874509de 0x16fc2d040f58c4a 0x5ee385819f09de 0x13920bfc21d05b1)) (q (w 0xfd468b42078752 0xa9e119846684bb 0x17aa236c2b51465 0x7641504475852a) (w 0x32c5dc8bcc8b37 0x9de0d98bdd04ee 0x16922d3c4911511 0x32c5a945bf89da))) (q (q (w 0x17ae03e877e8b97 0x23aa324c7270add 0x1b6c1e246798a4a 0x1a7e04382168d3b) (w 0x279a2a0c54105f9 0x282c27146a18686 0x1ab627283a10d47 0x1b6e2588a3508dd)) (q (w 0x2412346c1d90d19 0x5240c14727874e 0x17962f285908e8b 0x1f76548828b0161) (w 0x239e3e785bb0fa5 0x26f2475c07d0411 0x1c1440749058776 0x22d4248887a927b)))) (q (q (q (w 0x25865a588ac9283 0x5a4b6ca891159 0x1d40d082030432 0xc244e94203843a) (w 0x1e3a4d5c70f133b 0x26364c684d70856 0x26be3e88bbf1559 0x128445a86cd1559)) (q (w 0x1e2a4c6c98d135e 0x22124d7c3930722 0x12445a149b38c2e 0x24f649e881e9383) (w 0x27660d2830911bd 0x1e024f3c07d0f19 0x2122556c7910922 0x2cc6171883d14ca))) (q (q (w 0x2d0e0d28c6917f1 0x17620f1c67103c5 0x17b2338c50309fe 0xd742b64b478a66) (w 0x14622b6c6050c12 0x5d25a5c2ed05ce 0x9ea256c4ad01ba 0x271445341bf837e)) (q (w 0xbb41738ad0938b 0x2d4e53b8588969b 0x1afa5dcc3091581 0xd9c23d46bf871a) (w 0x694129436788fa 0xfd41fe812c84a7 0x3c00886b89787 0x2f764608174978f))))) (q (q (q (q (w 0x1692545c1451515 0x24d2634c2430776 0x343e43887df107a 0x1f9c448884d1269) (w 0x22a42488874926b 0x346e0a086289a2f 0x346a0dfc1bf0261 0xecc4d4413f827e)) (q (w 0x347e0d2850e9a37 0x94a690cc9f0ef5 0x2ef443d4d238a4a 0x20d445388b50fa2) (w 0x187c30c88ae977b 0x20c40ec88a29a53 0x2ff403e88ee9a5b 0x273c4184d2f8f06))) (q (q (w 0x19466587ec939f 0x34ce184889a9a63 0x1dca69ac43d1069 0x13641c9878f087a) (w 0x32e45df4d3789ae 0x6443bf4cb98726 0x6443ba4d398f42 0x22d266accd50f26)) (q (w 0x1e6a69dc7b3087a 0x12843e84d359a6a 0x135c24886cc9a7b 0x124469d4d3f89b6) (w 0x10b44364d3b9a6e 0x34f445a4d418f66 0x34ee69d8d3e9a7b 0x2a0a69fc231170d)))) (q (q (q (w 0xa2c0dd81c7059e 0x13641c888c6859f 0x24726a1c4cb09ae 0x1f43c04d458516) (w 0x1e8c24887b29a8f 0x1f326a4caad0322 0x1d946a5c7ad031a 0x11f46a3837e9a9b)) (q (w 0x21ac3db86089a9f 0xff406f4d5190da 0x313a0bcc17302f2 0x34dc69d8aad187e) (w 0x313e17d8468987f 0x2a0a0a5c14b0911 0xe4c3c64a83851e 0x22bc52f88aa9a6f))) (q (q (w 0x20dc0ec88a89a77 0x34ee69d88ac9aa7 0x30d637d83931869 0x14944cfc8d1133d) (w 0x14a629488269aab 0x8cc6abc5370ecd 0xcc2098a589ab3 0x2d4e5a985869ab7)) (q (w 0x23a611188e917f5 0x14941ce82230b11 0x1d863b082da9abb 0x357e3bd89ed0f11) (w 0x358641689ed1131 0x358e41a89ed114d 0x22ac45187fb17ed 0x22642dd8bf497ef)))))) (q (q (q (q (q (w 0x2fd644d88a1113a 0x146a6b2c55f1541 0x2efa6b3c1b1038e 0x359a366c6cd0942) (w 0x6c416d8ac30b66 0x1eb421688668b67 0x1dd41ce87cc977f 0x35a64fc88769acf)) (q (w 0x17a2643cc8710c9 0x34b459e45ab8b56 0x184c3958d5d1062 0x64461b4b3d91a2) (w 0x1e6c41b882f1062 0x357c6b18b3d0182 0x323c2f885ab1ac2 0x2b0c13d82370212))) (q (q (w 0xad410e81c70376 0x16cc26582d705b6 0x10b441245ab923a 0x27740f545b38f36) (w 0x16ae2d58760923b 0x61c0a281650025 0x41400947618306 0x16aa3b0c24d0ec2)) (q (w 0x20c16545ab9522 0x186041806093bb 0x298259ecc131871 0x6ec32e4c139a9a) (w 0xbc417a81bf08be 0x9ec0b28013130a 0x60c0c38059049a 0x3ec4e341bf81f6)))) (q (q (q (w 0x16ac0df8933195a 0x16404641bf8996 0x271e02c81588b57 0x267a61bc1511625) (w 0x24bc36085250182 0x61a61cc6b90d8e 0x4242d5c1830b56 0x6fe14581be9a9b)) (q (w 0x230a6aec07d0f1d 0x30415148c381fa 0xa9606082a48547 0x1d72150c0c10541) (w 0x3c25d475d8182 0x23ee06088fa8977 0x287a5fcc4c917f1 0xbc46404a1f897e))) (q (q (w 0x32161488c849903 0x2a3a5a4c6171691 0x12fc67d4a8f8986 0x1a36060868c99f7) (w 0x151235fc61d0d7d 0xfb45af454589fe 0x23be06088ee96bf 0x1a92679c19d19e5)) (q (w 0x66c5c546a58182 0x251616689449717 0x2a9a324c5010c91 0x3046724aa78182) (w 0x13162628ce099cb 0x2702512c19b1449 0x30456949c18c32 0x276626489d895a7))))) (q (q (q (q (w 0x1cca13ac0c104e9 0x13044c64733898e 0x26360608d2e8983 0x18a5a9c61516a5) (w 0x184469840638316 0x12ee00884ba99c3 0x32fa274c2f309d1 0x18745474cbf8182)) (q (w 0x130e26186be951f 0x253235fc6191a4d 0x3042cd494d898e 0x19ae199866a8b37) (w 0x27ca679c50319e5 0x12fc4e049f38c2e 0x270616689d8897f 0xd9a4ecc2cd1685))) (q (q (w 0x13241e34367898e 0x22b45fb889a878f 0xb5c19782da9687 0x2fde16782da865f) (w 0xa2c0df85f5065d 0x349e04c82d8837f 0xbc4ff4d2f82f2 0x6443cd49ff922e)) (q (w 0xa2c1974d318ef6 0x4d45d188fa865f 0x35ae11188fa9ac3 0x1f2a6b6c23118f9) (w 0x27b45738d6f827a 0x1dc40b289849ae3 0x4240c1818700b2 0x35ce2af88828ee3)))) (q (q (q (w 0x16242e385c50735 0x220a1cdc5d90b06 0x1b245fc498d931a 0x148c68e46c997f6) (w 0x34b411187889a3b 0x5946194d7583b2 0x35e667e892c9aef 0x11962738aeb08c9)) (q (w 0x20ba6bdca3f075a 0x31b44124d7d93f6 0x360609e87d29aff 0x6146c1c05d0911) (w 0x32c26c3c1551b0b 0x139a658c99f14be 0x115c5674d8994f6 0x71c5414d8b89c6))) (q (q (w 0x2bd418488729507 0x13f46214d8d8816 0x363e2af8ce711fa 0x23ba6c8c39517f1) (w 0x27b441448ef872a 0x3444174d939106 0x212461140d1906e 0x27b446888a90fca)) (q (w 0x291c24580d10182 0x358c10e8d7b063a 0x8dc6c98d6d1abe 0xcbc2fa81bb1586) (w 0x3460df8a45056a 0x308e41889ed1145 0x364c611896301a1 0x6fc0dd8ac3046e))))))))) (q (q (q (q (q (q (q (q (w 0xcbc52285f5056a 0x1f41ca86c881a3 0x20c43bd882d0a4a 0x342364c825106a) (w 0x351463e832f0be2 0x219421887aa81a3 0x27b46b88874865f 0x1f2409e8872948b)) (q (w 0x209421588289587 0x267c65881b69847 0x218c21887a89963 0x228415e8bf49abf) (w 0x181c24d88e697eb 0x239e3038c5d0c16 0x28ca62ecc7f0519 0x34462e4d63858a))) (q (q (w 0x2542fd898e98bb 0x8a462e8a3f01a2 0x2544b18c5c812b 0x2541628a30812b) (w 0x8a43f6409598fa 0x34ea04ac0d1012a 0x25463e40d19962 0x2b7c2c040959a8a)) (q (w 0x254439882b513f2 0x8743a5875105b2 0x14942af89010bbe 0x258e13f83e89203) (w 0x9de114828b04ed 0x1d9c518c1c10b95 0x1dc404a4adf845e 0x22e444240958516)))) (q (q (q (w 0x226c11187868ee3 0x31f60dd82da98bb 0x2fd64168bf50f91 0x16da658c21d05b5) (w 0xeb42734d71846e 0x176c32185809b27 0x22f629288bd117e 0x11244c788b709cd)) (q (w 0x23be11188ee917f 0x28b24c6c98d1051 0xe844af8b41140e 0x365633f88fa945b) (w 0x5826cbc4211601 0x1bd44a641618936 0x2ee62768bb89b33 0x366e15a81cd0541))) (q (q (w 0x22b4433842b1109 0x308e61188349b3b 0x2fe26cfc3430cf9 0x2241b04da18722) (w 0x368e67e86c086c3 0x54c0a781470d85 0x54c0a786c09b4b 0x5445f389849b4f)) (q (w 0x1d3e3a78c449b53 0x16da668c42119a1 0x33f43634cdb99b6 0xbe41f68c8c9b57) (w 0x6742d24c8d87b2 0xeec2df4dad8336 0x32366468bd48b7f 0x6640cd8aa70fb1))))) (q (q (q (q (w 0x10040aa8da89b5f 0x36c60668bd49b53 0x2e9a6d9c3f51551 0xefc68d4db589da) (w 0x242f989c8877f 0x2d7c1eb49c9820a 0x27262fd89c896bf 0x18343fd89b11685)) (q (w 0x26c627d85208ff7 0xc5268dc9c9126d 0x281c558841d0796 0x9f218ac00b082a) (w 0x61c01689170b6a 0x61a13ecd1b0216 0x21ca558cd1b0216 0x244ff4db7898e))) (q (q (w 0x272413e8ab113ff 0x21da085cd1b0216 0x131c3c0427d898e 0x2ac62638bf29393) (w 0x24da55ec5cd1579 0x1a425f9c5f30212 0x24dc5f98bd50b6a 0x1b022dac10b0be6)) (q (w 0x105a348c00f0022 0x21aa5f9c2eb05ce 0x2d7c20a4d1b8992 0x55451b8d8516bf) (w 0x36162da810b1486 0x42c61b82cb1485 0x18343f88bf48597 0x25443958d1b14a6)))) (q (q (q (w 0x293447d86770cea 0x29442fb82230d92 0xb2c03a80890bf6 0x55451b84ab149e) (w 0x294c61b8a431b0a 0x16d408584150c1a 0x4246d481828597 0xb2e08582cb0ceb)) (q (w 0x139c33bc66b0759 0x28dc5af834d1416 0x1054521800f02aa 0xb2c2da810b186e) (w 0xf2452b831a869b 0x4242258bd5083a 0x42c20a82cb069a 0x33458942cb8b6a))) (q (q (w 0x24dc0848bd5191a 0xb2e08585b50596 0x105427284a91329 0x139420a434d926e) (w 0xb2c2fb834c8b6b 0x44521434d926e 0x361c52146c9801e 0x129c08583ed186e)) (q (w 0x138c1f6c415126e 0x1b241a68a35094e 0x1054165810b126e 0x1fc62638826869b) (w 0x281a527c4c710f9 0x12ec2da8cc5176a 0xd3420084150596 0x12ec503841c94a3)))))) (q (q (q (q (q (w 0xe941cf831b0212 0xb2c1a6840114a2 0x2b42165c10b082a 0x17dc27d84e714b2) (w 0x42c49b82cb0be6 0x13ec568431b882a 0x19d21a6c3cf081e 0xe543c043cf8216)) (q (w 0x6c4612440f898e 0x60c0c38059130a 0xb2c18d81090216 0x33402c8a1c8637) (w 0x26160c181870ceb 0x2872528c4c70f85 0x353402c81b3184a 0x110c5a08183030e))) (q (q (w 0x42418d810b082a 0x6ce16584010976 0x106c25dc10b1309 0xf3e1e781090366) (w 0xf5c52181550911 0x42c1f68c3711ca 0xfb61e789370636 0xfb44c2c4e30829)) (q (w 0xcb42fb8cbc87db 0x12a425382fd066a 0x1054364893707da 0xf3c18d82cb0216) (w 0x6cc271410b8be6 0x6ce0858415126e 0x24dc08484bb1401 0x42e18d81b30216)))) (q (q (q (w 0x6ce00680c517b5 0xb2e071827f197d 0x112c224885705f9 0x17741428cc28637) (w 0x1054306842114f6 0xfb64698cbe879f 0x23ba25dc60d134d 0x20d445686c980fa)) (q (w 0x22d4453878f1006 0x3c0088a1c9007 0x460348d38016 0x269e0838b608003) (w 0x2c2a521c1431615 0x147a52bc14500da 0x41c18b8187005a 0x2d7e0858c9a9627))) (q (q (w 0x212c42d8901178d 0x26fc4ca89fd0d22 0x60c07181070826 0x18342f9848509f6) (w 0x330c14284210c22 0x110c254831b089a 0x1822348c5f7082a 0x17743a5895108da)) (q (w 0x113466182850842 0x289c5588a4f0916 0x16d43068b5f0d22 0x131c43a49fd882a) (w 0x9f45e3c55f16c3 0xaf441080d497b7 0x194c25d86090a02 0x177c3a589510ea6))))) (q (q (q (q (w 0x183459844bb8c1a 0x140c06a4b318c22 0x38c13781970976 0x184400380430b56) (w 0x177c3a986970ca6 0x16aa25dc2850c1a 0x60a5fac0090206 0x56450e8c07820e)) (q (w 0x148c4e484bb17ea 0x9742c7822f046a 0x1134661848b0842 0x29441b7835316be) (w 0x10544698a070966 0x35426387de984b 0x68413786950ca2 0x184427f85230a3e))) (q (q (w 0x1a5c4fb4c8d94a2 0x177c25d87530436 0x27de14286110c1a 0x326e2928c8d1b6d) (w 0x61c071841313ee 0xa14210805f00b2 0x10544698a0706a6 0x272413e8b3114a2)) (q (w 0x326c25d49f78086 0x60c33280e30826 0xa14210804313ee 0x10544698a0706a6) (w 0x272413e8b3114a2 0x25445e386048977 0x9f430685dd0e96 0x1f6415e89de93ef)))) (q (q (q (w 0x18a4efc1990336 0x67c160860b1246 0x18340d589df0c86 0x18e2e38503050a) (w 0x67c32782c11571 0x18c00180010c86 0x14ac4ab86b10cc6 0x171428182850c1a)) (q (w 0x1d5c43a40038b8e 0x1d4439884c7081e 0x18e13e860d0bbe 0x60c10081350005) (w 0x2c4c50e810317ea 0x18c29185251b6e 0x281c1a989c90976 0x2cc4528841511a6))) (q (q (w 0x108414289f704fa 0x21d45e088268007 0x32dc09a8aed098e 0x269c50e81030306) (w 0x309413e80031446 0x122c4fe85f51662 0x293c513844d1986 0x281c2598a5106e2)) (q (w 0x2d7c348841511a6 0xaf43f841ab8b6a 0x17743a589510c12 0x6ac2f885f91562) (w 0xa1424584210c1a 0x293c2268cc3144e 0x234c50384b314a2 0x16d45af8691082a))))))) (q (q (q (q (q (q (w 0x29dc4fc87e48357 0x6ae0d58cc4881f 0x2c225dc0fd196d 0x284c27245b58992) (w 0x6ac49b864f9496 0x40c1e941ab882a 0x131e263887887a7 0x10540d5844909cd)) (q (w 0xc52348c9370cc7 0x21b218ac2f7020e 0x17cc34847578992 0x132626488689247) (w 0xbdc17883cf16bd 0xb742fb8a4c879f 0x18142ae858f14a6 0x16ec1e7874b12a2))) (q (q (w 0xce424589230992 0x10543068cc5148e 0x1d5c68d86910356 0x1be440341ab8cc6) (w 0x16d216ec8170f72 0x157c2a843cf8216 0x16d62fd83ce8993 0x14cc28d81bb1915)) (q (w 0x139c22589368c0b 0x193a331c1ab082a 0x6ac27384590896 0x25920d5c663082a) (w 0xaf40d085171ae2 0x17c2fe87f10436 0x1994044813502a6 0x2944527810b1472)))) (q (q (q (w 0x105c55483fb1536 0x28040818a1d01c6 0x283c46982fd07de 0xda420a84dd126e) (w 0x1f434645178356 0xfbc6ac8aa88c9f 0x137449b88d305fa 0x198e0d58369082a)) (q (w 0x4d40a98bc10fe1 0x198c1d6827d146e 0x2944527848b16c2 0x28040818a1d1536) (w 0x283c46982fd07de 0xda420a84dd126e 0x145e28b8aed0356 0x7646db893b1411))) (q (q (w 0xe9413e85470446 0x38c20a83a71392 0xa140d5893711fe 0x22fa2a3c10b1472) (w 0x151c57680891966 0x23343f88a1d1476 0xcb418a85f507a6 0x2d8449b85171736)) (q (w 0xda420a84dd11a6 0x105a18aca270356 0xcd419685e70b52 0xc5428b8b9b0a8f) (w 0x24dc0d5841509ba 0x24dc5bf8414862b 0x194412f451791a6 0x42e380d30472))))) (q (q (q (q (w 0x7740ea86211a1e 0x60c056813513c2 0xa1449b8bdf143a 0x1f7c15e810b1472) (w 0x3232000c83d12ae 0x42c51c80e30826 0x272450383530842 0x234c49b84431682)) (q (w 0x10c57984150356 0x255c32f84f10002 0x148c295883d1626 0x18c24d84a309fe) (w 0x1fc45ed815b0006 0x264c6db8a0706a6 0xa141c28b610842 0x272413e810b1472))) (q (q (w 0xc5427184431682 0x10540d588d3126e 0x28745b28b128003 0x294452b8b0b0286) (w 0x264c1b68db70002 0x138c2108443140e 0x105408782850bea 0x234c49b81ab070a)) (q (w 0x9f4513810b1472 0x16645b083150a2e 0xe22684e28003 0x24dc20a80011476) (w 0x27ea000c315149e 0x2544398860715b6 0x1774031c74b0ea2 0x183414289850842)))) (q (q (q (w 0x42c51c81ab070a 0x60c4ff867484bf 0x113407e8b1d1212 0x4558825f1476) (w 0x24dc20a8a4f17b6 0xc5428b827d144e 0x71c5d9400196c2 0xc20a425f973a)) (q (w 0x40c0838a1c8007 0xf2c56c427d926e 0x138a209c44b162a 0x105400085178896) (w 0x16da000c315126e 0x138a18ac3ef07f6 0x4340c345a99536 0x17cc00046519482))) (q (q (w 0xe945098b7e8cc7 0x1a460d584150ceb 0x22ba37cc1071761 0xa144da474b8d22) (w 0x38c46185bb0486 0x214c41189430842 0x3c5f9885712be 0x42c308860d0016)) (q (w 0x20f619684168eaf 0x105426e8a130902 0x55436044818356 0xd345688489062e) (w 0x23943d682850ff6 0x261400184210886 0x22ac41882430902 0x1d5c3488819115a)))))) (q (q (q (q (q (w 0x2f240d5810b0bf6 0x420a85f309f6 0x1a4442d874a8d23 0x55435d46918002) (w 0x2b441a683170912 0x1ebc1428901113a 0x183440d88b1114a 0x108400184fb0216)) (q (w 0x261422181ab11ca 0x2f242fd87570902 0x18a1a6c4150002 0x157c0d583850c1a) (w 0xad459289fa80c7 0x9fc16d82d7043a 0x18342af80630bba 0x1b62031c1ab070a))) (q (q (w 0x61c0c1891702aa 0x32fc2d180e3075e 0x1d4c3a486970e6e 0x1eac12182850bba) (w 0x16ec0318817105e 0x17ec5e4810b0c1a 0x41c58140638002 0x12240aa86c70b47)) (q (w 0x10440c1474b9792 0x18c3a58487890e 0x108422188e5069a 0x1d5c24089850006) (w 0x6ac20a8bc90bf6 0xe33186910002 0x12240aa85a31255 0x110c47284871792)))) (q (q (q (w 0xc42d8481130a 0xe00081ab082a 0x6ac50988b70cd5 0x18e20a844b17e6) (w 0xc225800109c6 0x600085b5082a 0x2001c84f05f9 0x2ddc4f2434d8be2)) (q (w 0x1d8c34b8635197e 0xd3415e84c711c6 0x28e4527848b14a2 0xd345cd44818216) (w 0x1fc414284811536 0x24dc4698a39144e 0x17dc0d584150216 0xa8a240ccc30002))) (q (q (w 0x1a3c0c28925026a 0x9f41d6826d0106 0x2b645008ad501c6 0x2f8452883ef057a) (w 0x90c5b48a9b05fa 0xd3426386a91736 0x24dc4698a390fe2 0x13740858611149e)) (q (w 0x9f60d58369082a 0x120413e8063079d 0x29fc09a89ca80c7 0x168407184eb0306) (w 0x1a5c31a8737197e 0x110c2ee87530e92 0x2ac412189850842 0x289c142834d098e))))) (q (q (q (q (w 0x40d584150c1a 0x234c49b8a3b00c6 0x42e3f8810b1472 0x34e06982390cb5) (w 0x105449b85170215 0x17dc000406380c6 0x18e00085f900c6 0x113458e89ff145d)) (q (w 0x60c0c38059069a 0x18c20a893701fa 0xf32000c0010bee 0x18e63281590206) (w 0x42e0c381070025 0x42c0be88ff05f9 0xda403184b10286 0x42e00088d080c7))) (q (q (w 0x6ae4538d5d0d19 0x9bc424888f1715 0x2b4c522892103b2 0x1de213ec0010ed6) (w 0x1e421a6c8170c9e 0x9f430a88a90c9e 0x11ea1e6c1ab069a 0xb846a3862b0d3a)) (q (w 0x9bc6a782090346 0x24e448d82990482 0x1db447a89210dde 0x46d7876b152a) (w 0x249416e881e8533 0xe142458a950532 0x367a14cc0010752 0x1e4443e8d5300fa)))) (q (q (q (w 0x1f421e7c0011152 0xf3414c8615057a 0xa661c283a9079e 0x209c417874f1299) (w 0x10561168b50879b 0x22d44568bc10fa1 0x2f0440c4481914e 0x121e40f88170f72)) (q (w 0x131e30d8615115d 0xaec3e387bd1449 0x253443e4517857a 0x145c47a45a39152) (w 0x9f600080c104fa 0x1eac3d68bc10f25 0xe04040827d050a 0x1db4377891b0b46))) (q (q (w 0x120424384c7152a 0x35641d68415002e 0x105c17f83cd0182 0xfbc07181091552) (w 0x1b2c63281871212 0x10c0a2805f00b2 0x17c42458063001a 0xda41c281350bea)) (q (w 0xbf2031c00109ce 0xda40318547157a 0x1abc18a406389ce 0x268c0c1427d979a) (w 0x360443e43cd80c6 0x12066b48874882b 0x19fc47d8d6f10e9 0x145e00083810da6)))))))) (q (q (q (q (q (q (q (w 0x1a342d1c2850f55 0xb5c15a834d0356 0xe1428b829904fe 0x185436741ab9996) (w 0xf3c0d588350702 0xc5428a8767043a 0x105c66582ff049e 0xfbc02284131552)) (q (w 0x42407e807507b6 0x19941c283ad01c6 0x28f40c1818518ca 0x166420086cb09ce) (w 0x10c00685f50be2 0x403183cd146e 0x120453288a2808b 0x273440f41ab917a))) (q (q (w 0xb6413f82b50356 0x131c10e8c5d05b6 0x33946be8d2c8357 0x24e40d583cf0412) (w 0x248438789510e62 0x1dac54a876d1192 0x1fb46658803098e 0x16c428c85470002)) (q (w 0xcd41968417075e 0x42451a83ad063a 0x199403a838501c6 0x32cc25984e70306) (w 0xf3451b80450962 0x17d42f8848b00c6 0xbc015841c808b 0x185430b88ac80c7)))) (q (q (q (w 0xa6600080950357 0xc562f88a6f1409 0x33f420d810304f9 0xda425a8c2d07de) (w 0x11425c86f9062a 0x1bb45c18c4484fb 0xc56000834312d2 0xd363f6807511dd)) (q (w 0x33f43328cb30f06 0x2214441892d028a 0x368c4d743cd8002 0x186457484138722) (w 0x17c41e986f9079a 0x122c00080c10bea 0x6443d644818972 0x33f40c1878b01fa))) (q (q (w 0x27e228bc6c1028a 0x1d642c3854795b6 0x1e022d8c55f0e56 0x33f46598665069a) (w 0x16c418a8927028a 0x1eaa1a6c0010df2 0x60c3c480fd0322 0xd3436c814519fa)) (q (w 0xf3430c84130a2e 0x17c42fa83d30df2 0xd3625c848b0902 0x1e444898223079d) (w 0x1be44958cfd1966 0xe442fa85f107a6 0x9f41a6888b115e 0xd3602284b90182))))) (q (q (q (q (w 0x20c41c883150b61 0x20bc41b861904fa 0x1141a68829104e 0x1162fa85f10916) (w 0x1bb41bf8b051299 0x9f6000834312d2 0x199408181070d85 0xc5609a813d0306)) (q (w 0x25341a6c00115f9 0x4f415e86a4879f 0x972209c3430002 0x145e26e84818466) (w 0xda424045b5808a 0x1141fa85b5096a 0x6ac060834c8b6b 0xc5618a894c869b))) (q (q (w 0x21dc3e1855f155d 0x183600081ab0182 0x7642af863719b1 0xc5409e87ed0f9a) (w 0xd343068343129a 0x131c62a43158002 0xc5443e88b5082a 0x182a18ac0010182)) (q (w 0x1d6411c85c5081e 0x2344573899f11ae 0xaf409e8817050a 0x1eac3e581ab0532) (w 0x22a443a88a3114e 0x406083151092 0x112c22684491536 0x27e214cc4210916)))) (q (q (q (w 0x1d642a8894d053a 0x23cc468871d0dea 0x157c30b80c119b2 0xad467443158002) (w 0x1a844fc8bfd0fda 0x1bb438e87590b62 0x42af86170de6 0x40c08383cc869b)) (q (w 0xd344a681350306 0x222c4378883110a 0x122c2da82990972 0xa6602285f50be2) (w 0x97218ac3430629 0xd362f88a7d038e 0x132c1fa84b506d2 0x2eb469f8468879b))) (q (q (w 0x2362207c4cb135e 0x108420784d50182 0x122c1e68d290002 0xa6426584b505ee) (w 0x27ea14cc04507ea 0x23041a643cd8a8e 0x185c13e85b0869b 0x10561188c40881f)) (q (w 0x2a6c20783950ef6 0x20dc418848b0892 0x20a41c8840e88d3 0x122c1a6883108d2) (w 0x17d44178837104e 0x11602282990be2 0x30e214cc285137d 0x250c1428299132a)))))) (q (q (q (q (q (w 0x113430a879f0212 0x38c06084dd0896 0x208c25a831b0842 0xbcc42d8bf312be) (w 0xb9c17a800f0022 0x17d402282ed0016 0x2a6a022c0010be2 0x7642094299923e)) (q (w 0xbdc17c84b4869b 0x1f461a84d8881f 0x19ea234c0010726 0x220a25ac001034a) (w 0x2ed22a3c00118aa 0xe9c27345b186d2 0x183604186d88b6b 0x18464fc89291299))) (q (q (w 0x1d6a327c0011a01 0x131c45a465b8526 0x19ee0008ae88cc7 0x2cf2348cd731109) (w 0x157c350469d995a 0x1aa61c888768d4b 0x29ca367cd3f0f0d 0xbdc25b46ed8686)) (q (w 0x1bce27586ec896f 0x1de20d5c1ab0cc5 0x242a331c787034a 0xe4445146f9828e) (w 0x41c183810686 0x1a46348888a8e6f 0x20623a5c3ef1b65 0x222a3a7c89b034a)))) (q (q (q (w 0x1d923a9cd291366 0x43b547578842 0x446c8d428eb7 0x1dae08586fa8ec7) (w 0x315a3f8c00114c5 0x1fee0228aa90e96 0x200e0b089d50eb9 0x22f654d87d51741)) (q (w 0x136a203c001080d 0x426b44db8002 0x22fe00088f689af 0x11ea23ec00108f9) (w 0x423c447b8002 0x136600084d888f3 0x102a26ac00109a9 0x4206440b8002))) (q (q (w 0x10260008408881b 0xdfa23fc00108fd 0x41c0437f8002 0xdf6000837c8703) (w 0x29821c1c0010705 0x452f48cd8002 0x234e00088f491a3 0x235a46cc0011555)) (q (w 0x430948d78002 0x23960008a948c27 0x1db2477c00111e5 0x4188476d8002) (w 0x6e000801a8623 0x9d2479c001154d 0x458742758002 0x23de0008b3891eb))))) (q (q (q (q (w 0x15d2194c0010651 0x400b45758002 0x236e00088da802f 0x25c2480c0011631) (w 0x438f49178002 0x237e00088de8e3f 0x2382491c001163d 0x462348e18002)) (q (w 0x19f6000867c9253 0x1fb249bc0011541 0x452d47ed8002 0x25960008ae69277) (w 0x33624b8c00119d5 0x468649858002 0x265600089ec9327 0x344a4d1c00113e5))) (q (q (w 0x450c49b38002 0x25160008944936b 0x80a4dfc00113b1 0x456942038002) (w 0x272e0008d429393 0x6fa4e6c0011a21 0x406841bf8002 0x27560008d5481a3)) (q (w 0x35924ecc0011a75 0x447449df8002 0x27860008d8c91d3 0x267a4f6c001187d) (w 0x454b499f8002 0x27de0008c1293e7 0x340a04ac0010129 0x433c49fd8002)))) (q (q (q (w 0x19e630c88b28003 0x102a500ca130ff5 0x8cc3b34a098dce 0x694374840a941f) (w 0x165a374c60f01da 0x20b250cc1c314de 0x85250ec7c9057a 0x13144324a278382)) (q (w 0x2fe442e44c58686 0x94c4074a2f90e6 0x137a51cc87310ba 0x18d43ae4a3b969e) (w 0xac4ff4a458dee 0x22f625588bc9497 0x10ec35e4a4d90a6 0xbfc1c04a4f886a))) (q (q (w 0x41c08186ba94a3 0x21e2529ccb3030e 0x128424887cf150e 0xd0c0ec867c94af) (w 0x297e12e84e694b7 0x1cac26c835f0b0d 0x13621afc3970df6 0x136a530c387091e)) (q (w 0x2e44d44a638722 0x50c35d40b987be 0x2a2c64e8a7d8306 0x21404186ba94ff) (w 0x1dae3b584d49517 0x12b41eb4a95870a 0x1874215876a895b 0x2514637889c8c3b))))))) (q (q (q (q (q (w 0x19e432e821d152f 0x21e2550c61d1162 0x22cc1eb84910296 0x2a842458b1b01ba) (w 0x3f4670881b10d2 0x200469b87af01f6 0x1d4044805d0322 0x3467e8cb30f1a)) (q (w 0x3e407b86ba81bb 0x295e52b88b29543 0x32245c487651155 0x3042658a5310d2) (w 0x2a9e0c281471066 0x2a9c4f5c16b13d5 0x1aec0c2802914ae 0x1ebc0c8878d1516))) (q (q (w 0x5ca52bc0dd1542 0x148c52a4aa79a4e 0xa144cf8759152a 0x1d94458810b1156) (w 0x22cc1188d3f0c32 0x20041668aa7056a 0x17dc0d94a55810e 0x1bc459849110f2)) (q (w 0x322452a848b02ea 0x314434881b030a 0x40c06480bd0202 0x1ebc0c8878d14ae) (w 0x32626580dd1542 0x37611a8aa5172d 0x19741c2861d1161 0x20cc0608231014e)))) (q (q (q (w 0x21e40a980570926 0x20c43489dd030a 0x1ebc3c680fd1542 0x3243e7818d031e) (w 0x1daa064c183014f 0x22cc21086190922 0x30469b82910262 0x1aec4198879004e)) (q (w 0x50c0a3814914fe 0x22aa098c18700b2 0xa445cb812f0eae 0x20cc43c80c10926) (w 0x2a2c0a780bf02a2 0x4c43e7818f0f1a 0x32605380c9030e 0x60c0a18a8b030d))) (q (q (w 0x6343c687cf0263 0x29c06487af0322 0x2641688172814f 0x2e2c11082088133) (w 0x1a5c11c826f0c76 0x261430988d31272 0x2aa064c2cd0c2e 0xea410381b382e2)) (q (w 0x22ac06488328eaf 0x22cc0e48757058a 0x40440d809905b2 0x21c5458801017a) (w 0x2144449807502fa 0x2a4413f80e30fd2 0xa44f58a328133 0x2640c28a410d76))))) (q (q (w 0x65467e86590262 0x23c0ad80a7110e 0x235c3ac82c88133 0xb1441980c10216) (w 0xa143f48851056a 0x28cc45887af1036 0x131c54d831d012a 0x11bc45888b30af2)) (w 0x221c272848b10a6 0x64c421014e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,38690090848697359413002288),(1,1080980472493310064),(2,14794586003383372562438),(11,11677450286),(13,1012735900393173226457181380626),(16,1598832846787936290),(18,127242025229758921382625287),(24,70729023424464184121835655),(32,954875284208885897),(34,133605495619799),(41,129660024460957366941220875),(48,13624287371),(49,118761685377159),(50,12550848575),(51,101165539991687),(74,16644497536),(76,1089957431218159649),(79,8117508747569197695121),(83,133048558166049),(88,117660227911766),(92,16617236416925606785221221818539524102),(96,516155),(100,599228570914390830059109621793),(101,96768768655499),(103,134704335896755),(104,5030636817228663644870905034162232),(105,8458052024947925037261734990290969),(106,3122240455364105195389349438561857214248787978),(110,8892019777293851410572),(122,503638508511097502809358322312611524608034),(133,27717009470),(152,1089957431553958002),(159,122407096840672632358789126),(165,8117553796212875042955),(176,114852565094406981922807837),(178,101167351849095),(183,995414277253963912),(187,8117486230120816607376),(188,6936682921528885657740),(189,67133518578307852735244229908848017442),(191,1540145),(207,1819509228529090594),(212,1085496168560664777),(213,16644964481),(217,66800826230520022209536136),(219,9150675058121249792105),(223,100613904670767),(239,10994520702001000833034),(240,10994736874783114616842),(241,2150098843603310626698781677142022),(250,14020520861914041778236),(257,34088149114895),(259,132506252443793),(264,9150639029324163661929),(265,1053944579802652814),(291,11289920813158069854226),(292,11289920815357093109778),(294,133603012305043),(296,102816552476818),(297,13208337187767973240879),(302,8892326058356624605360),(303,127008761045162),(305,1040455773099180166),(314,7708172398800220013494626989596701),(315,127006613627055),(318,1860045476150861904),(326,131956429144110),(332,8892344074954694213789),(333,16617195862012035563948715911860674566),(336,1414163272303001642),(337,1414163272303001626),(338,1414163272302936090),(339,1974425),(341,14429921343),(357,11437814574651831443511),(359,136901748514993),(366,6369256027706776000641441565368346),(375,14794739153262386675778),(385,247615514129579596624601300998),(387,14698274955),(392,100957333674372041076719688),(394,4612194984015327617083),(396,117661167575174),(397,8302012232500166361208),(400,118761685573767),(404,12323397936965328486480),(405,499769),(407,8634040080387332194393),(408,8597218685024632193218),(414,6863008546769201127487),(415,828759648484114580),(420,1630361895557636173),(422,37782879880570133010571293),(423,119860459298954),(424,128656552321162),(431,124524082295749764014538784),(432,12550791307),(435,7017998479299053705291418459914246),(446,183623811153990),(447,183623811153934),(448,183623811121166),(449,183623408467982),(461,4193041014238048305401689046729198082501918737),(465,38689869442725882091987006),(479,19109680895795185690677187267669344262),(481,12470404365078758055954),(482,12470512451469814947858),(483,465561775529117575924051373723523234676770),(486,114861530230040104836759632),(487,4722848418613416149018),(489,133605160050835),(490,995415378779332754),(491,1089988771796639890),(492,1089990970819895442),(500,1507503),(501,124523639479311455545344020),(502,13909362977973501091862),(504,1121515618656944322),(505,819741454247182390),(511,1908920),(515,1540279456911474758),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(519,123160135155913),(521,37782879880570133010530333),(522,12483526801),(546,12987070831177098764368),(551,8560329705974532849858),(561,1117015867454570648),(562,9150598488137800417432),(563,1441945),(564,38689205310390284046303249),(566,61),(567,1121520016233611421),(570,136905574064281),(572,1558296054712647754),(573,1558296054712647706),(574,1558296054712582170),(575,1558295504352788506),(576,1085489020795486402),(577,133055739748507),(579,4868357715826667050696222863384602),(598,4908885406506227821687221066547340),(599,14429937811),(602,38689426536200734379425806),(603,1008927827197239452),(604,123160135155868),(605,118209245290641),(607,4612208489316584243260),(608,871584746813756560256791142432),(609,1585333595798208585),(610,827014676889547573699134709774),(611,16107184249),(612,13356005721448724906026),(618,12987084341976316444752),(619,12987084341976316444704),(620,12987084341976316379168),(621,12987084341976047943712),(624,123709017530457),(628,8892389116998885998797),(631,194620672491619),(632,194621209362531),(633,194621209395299),(635,309521584070549423609587621913),(636,16242229475),(637,16242262243),(644,2040049),(647,13208386729564038815782),(648,131955691233424),(651,1085491220087251138),(660,8265123232005697019962),(662,1621357445551800392),(663,1621361843598311496),(664,7302553858654636807934968194465862),(666,1085496168560730313),(668,16617195862012337758505639367315480582),(672,1085495617529675970),(674,36271648864101102147436578),(675,579423642954255266904088756250),(684,16242204843),(694,4237315833064222388369022851401518292576829506),(695,13429788193594314162220),(698,37782916796570231252451357),(710,72846340916443688849703106),(717,11585037196439035723823),(719,13651113095330339184727),(721,8633760840166997958711),(723,12987070839973862924320),(724,1013428676837523613),(725,95667579125894),(727,1117015867252736089),(728,16175046861),(729,7896044216647773003834),(730,123709555286161),(734,113643749955256794804297784),(735,111829881547431942942285874),(737,767614100543960663900710682638),(740,13724918087124272185396),(741,1053944579198673062),(747,63145794043468081231188187460934246448),(754,9187564043773922443440),(757,963849490866233359),(770,1121528814071767266),(774,8633733831765856927850),(776,37783101309053563839152154),(777,28992077886),(782,4464548965584940433470),(784,14351864145614343323654),(785,136903225057464),(786,1747451634491162658),(787,282280554242613596177798807570),(788,14942159955973048975366),(789,15089733908562725388294),(790,1842027226665943074),(791,16712106200),(792,129204361674891),(793,2810167),(794,3547451),(795,1914089222441615402),(796,1769969632628015138),(797,1787984031137497122),(798,3350797),(800,15101198425),(801,309521584144435491191459954722),(803,3318037),(804,37480832969660159670714402),(807,27717009467),(808,963870386017124486),(809,3547417),(810,3547421),(813,2040024),(814,16711549081),(815,3187043),(816,96218677297287),(817,8486322008206566809616),(818,11745312907),(819,3186987),(820,11812593834),(821,136905439715529),(822,14647165200672710262850),(824,1693423836756484184),(825,1247046469598402444111371694857565554346160134192789567782743683244104),(826,8892344073855115600066),(827,9187568551772603121808),(828,133049564938337),(829,4722803382616404246560),(830,24181246789665060838260750),(831,3547439),(833,3186995),(836,3285347),(837,3318087),(838,32340979549718945017839630),(840,1080992568462647392),(843,3547447),(844,30225248662413102389936152),(846,118209782194321),(847,96768768688273),(848,13355929156955450859567),(849,1121520017038999746),(850,109412398870107955571154991),(851,13872496542762679066649),(852,1080983763846643793),(853,3350845),(854,1121520017038917777),(855,124804368777350),(856,14942313105852063088706),(857,13577366650333239771233),(858,80273610948643),(859,80273610948709),(860,1035908187906162790),(861,1089951383434608754),(862,15052993570294320398402),(863,14020088509750865256508),(864,1080944184179867760),(865,702641815480746012),(866,132505110978665),(867,1116972981198831736),(868,4612194984013112664081),(869,121510666248348),(870,702640713217318993),(871,136904633532432),(872,3514703),(874,3187027),(876,1053922586415644778),(877,9187564039927443767453),(878,657604719695413264),(879,3383639),(880,2842967),(881,3449175),(883,3514711),(884,21435890738124688206222996670974730254),(886,13356005721448725102683),(887,3416411),(889,13356465095208189386843),(890,3514715),(892,118210050629785),(894,1013422628717961364),(895,648596970684858415),(896,9150404798711757217846),(897,15772131484),(898,4612122917624927993888),(899,122408203798455938494070850),(900,222109000089699),(903,3449191),(904,684627416971264024),(905,921139219441970303187357958226),(906,916177787583101432530488442964),(908,1040450275608019079),(909,3416427),(910,3481963),(911,4612194984016132833342),(915,123708548259985),(916,12322906983029065572432),(918,13355827335),(919,247615514129579597174290006026),(920,3481969),(921,4722776351122364284942),(922,103365838463119),(923,100954161428872561898864654),(924,3416435),(925,3449203),(926,118761684885575),(929,297140974714950986839901093940),(930,14698127510),(931,282280555275775397087943393298),(933,8486497687635838435522),(934,123159933321309),(935,8855473083357954695207),(937,16107962497),(938,1433753),(941,28186771518),(942,11585118278274758623261),(944,8965991419317903925386),(945,614090800643112206592943570976),(946,508960090381549630),(947,132506856521904),(948,9187568552323835470040),(950,28455206974),(951,12618009843415447429145),(952,8855446057364291846193),(955,63140926257734355373512043279721922594),(987,1089988765688963158),(1002,8302030247998388715677),(1006,117660227608662),(1014,12483674158),(1016,4722780864068645797914),(1019,122106119917489475364864029),(1020,1089950282312196177),(1021,69521389070625237620031682),(1022,8929206002164486258781),(1025,37783396492986988307562525),(1054,972895731106586825),(1115,1094495120404390089),(1116,8264925050529462878257),(1117,12322934004627232448586),(1118,73148535495878545505796253),(1119,12987016787981636935697),(1120,121510599205058),(1121,118207634554904),(1122,9150621011629736509529),(1123,9150666047626010296409),(1124,3449209),(1125,1094503917638443206),(1126,4722803382616941117472),(1127,13872496542763753201752),(1128,4612231017210124419128),(1129,4722645736836559159318),(1130,1121523865061097589),(1131,4722911482202137542712),(1132,38690090731581227435180057),(1133,4722803380417380991008),(1134,3481959),(1135,38689869460746876463071270),(1136,4464634545523806371902),(1137,14020088512500852293692),(1138,27918336062),(1139,7707914878258862014830773967618108),(1140,4722875446806303858705),(1141,11142112670088899674129),(1142,91277699689437103546294314),(1143,28723642430),(1144,8855419025868775497821),(1145,576493191252230170),(1146,38690238400125353480118301),(1147,183624683593798),(1148,1040450275608043655),(1149,11142315338119512449038),(1150,14020088512500382261301),(1151,118211527385238),(1152,38689020838445948128845853),(1153,1121528814205984944),(1154,111830250545370408986271794),(1155,16711647415),(1156,14429659278),(1157,14429667481),(1158,114852675792881974466011165),(1159,84672663699510),(1160,963850593868234838),(1161,657604169671082030),(1162,11812593806),(1163,12765561280206010277917),(1164,3514721),(1165,3481935),(1166,12483674283),(1167,132506252411081),(1168,3449143),(1169,4722888963654916128830),(1170,3416379),(1171,981864992377716826),(1172,100953939833753197487767566),(1173,80273610948732),(1174,1008886590141939808),(1175,837749804301860922),(1176,837755852756664378),(1177,12483756188),(1178,72539681625894416395173932),(1179,4722929496601989447742),(1180,3481903),(1181,4612231017210392854588),(1182,65893172220737666826027040),(1183,1121529364297220297),(1184,1117012562409168989),(1185,819735405792378934),(1186,4722830383871055749134),(1187,100615582810248),(1188,2810191),(1189,9150404784419448447030),(1190,1558304301117038618),(1191,9150548930945954291766),(1192,3416445),(1193,136905573728433),(1194,117659623145518),(1195,14315123807345938333762),(1196,10336018579),(1197,12550611091),(1198,102814740168794),(1199,14430003350),(1200,9150521906047507890285),(1201,1433657),(1202,576493741612089370),(1203,120409007005871),(1204,3383631),(1205,34760011924706101771681818),(1206,106394622792077815088644128),(1207,16644833409),(1208,4612194984013313998865),(1209,131951596937240),(1210,136904298651801),(1211,123707340300424),(1212,116560917389461),(1213,8486484121853924925523),(1214,8929260079443331440723),(1215,15503745190),(1216,13208413754460270542886),(1217,113643749955257346237980728),(1218,233104854622267),(1219,14832328853),(1220,8634085096041432768608),(1221,132505715417264),(1222,4746638500612454566952378854408239),(1223,123709689503900),(1224,16108069073),(1225,63145347830456800377835441619514777626),(1226,4722848401019082522671),(1227,69518621698681120282239015),(1228,132506856136880),(1229,8486484158686758821927),(1230,13208332681419566800943),(1231,4722911475605067776056),(1232,968380582647120006),(1233,4612194984014522073136),(1234,309521584107519482296520900664),(1235,14429593735),(1236,2028448957264014187361744988487686),(1237,15532622434706970304559),(1238,264949393987766175309473398790),(1239,131951059804241),(1240,1089999768187879590),(1241,38689205305889983759122461),(1242,4722645732437975711782),(1243,91277847263391892178780174),(1244,14020376746725965987948),(1245,15100256345),(1246,13651153631026661179442),(1247,31133049948863736691679246),(1248,38689869460746877603864623),(1249,132503634903196),(1250,9150639005139001606187),(1251,8043618171440365453455),(1252,576493741612023834),(1253,871584749912845593437014818848),(1254,4722884429816101527578),(1255,8855274904080005603375),(1256,32040297805993101930889250),(1257,13208332681418425950255),(1258,38690090848697359949873208),(1259,113643749955255696299327544),(1260,74962330121164173380927544),(1261,13651108582383788974135),(1262,14698029195),(1263,38690238436166247341850686),(1264,103371644061172647422779414),(1265,11745443982),(1266,11585073225236054728730),(1267,1089950282311655439),(1268,111829918476942290041921591),(1270,871584749101188862991967985696),(1271,127006881923177),(1272,7627077366491404415415201427030088),(1273,38690238350584107506073629),(1274,1085495067505197165),(1275,594258372572334214981888966718),(1276,14020088508102268911676),(1277,13577366650333239574576),(1278,4722875442959758114848),(1279,8929206034601757237383),(1280,69521536658088626178556098),(1281,1878064824006098994),(1282,16175169744),(1283,1013429227600052418),(1284,1932092624492609558),(1285,1121520016837673154),(1286,123709823754443),(1287,16175153384),(1288,1121523865262686420),(1289,1013431426891710658),(1290,120958829699220),(1291,113643749955257344492765209),(1292,8892384613398990160057),(1293,136903694680169),(1294,8486340029207381065789),(1295,12765583798204147130397),(1296,114358941237388),(1297,114358941221003),(1298,247607957310063223078939344902),(1299,128104917229738),(1300,127008090284167),(1301,1117015867454570701),(1302,1013428127685329041),(1303,100953792421997815033102350),(1304,1053970418393022639),(1305,188),(1306,1085491219483205826),(1307,10335953035),(1308,886434589406704404525478527023),(1309,9187568543526735708344),(1310,15101264077),(1311,1117016417008984216),(1312,1204366),(1313,8117522241875069788300),(1314,12802603387139589029917),(1315,15101296841),(1316,8892375581457703624870),(1317,1089990971020664967),(1318,73148535495878545505493106),(1319,123314123386405014953541657),(1320,183631797157902),(1321,1089989317860900978),(1324,119311374540934),(1325,264946674421225919051377008654),(1326,123709823754385),(1327,8892344074954157342896),(1328,12987084341976249245728),(1329,12987084350772745011232),(1330,4722848418613416312894),(1331,4612122917624525439038),(1332,247615514018863101733507317766),(1333,11437499272096421175334),(1334,1121520016703504534),(1335,15906717917),(1336,16175169768),(1337,13356005721448725102666),(1338,1121528813870252208),(1339,2535600816102142132265419658395682),(1340,2028466291749516060052333485178886),(1341,1013429226861772953),(1342,8928931279289554354290),(1344,12765709902292852490266),(1345,136905439502513),(1346,599230684468377668925912498208),(1347,14698127502),(1348,1585329197751697440),(1349,1089951383904444530),(1350,1657386792527921249),(1351,1585333595798052896),(1352,1507473),(1353,16175169767),(1355,616567284299085985431790411790),(1356,15100223569),(1357,1013431425616593053),(1358,12550865053),(1359,15503581354),(1360,1089955232597753970),(1361,15200693646216236204092),(1364,8486475169637500256450),(1366,981863890114289680),(1369,136904701575321),(1370,1441849),(1371,1908912),(1373,15975159621249294188566),(1375,13208332681419164295238),(1376,13208413754460270772294),(1377,8486484144393913065499),(1378,136904701657304),(1379,136904701657271),(1380,6715258910908740976686),(1381,1089990971155439762),(1382,8560329705974331482306),(1383,1085491220020101314),(1384,15503999174),(1387,15200693644017212915800),(1390,136905439510695),(1391,132506856145071),(1392,1163291),(1393,102266258841655),(1394,15101198429),(1397,15101239504),(1399,1228827),(1400,8892375602350840627376),(1401,1228939),(1402,12618090910408166268950),(1403,1121529363223478473),(1404,9187577550725185028279),(1405,123709555384477),(1407,7896026202252887867535),(1408,118761685434451),(1410,221199),(1411,86321931640974),(1412,12618090910408166268998),(1413,8117522241875204046988),(1414,15101263953),(1416,15503999047),(1418,9187573055923462799573),(1419,2028456387322249135360833805762570),(1421,120956816359563),(1422,118761685926041),(1424,4722848418062922137614),(1425,123708816728209),(1427,8633913992245169733770),(1428,1044962120163614886),(1429,127006881423399),(1430,127000640020519),(1431,2028466291749516060051783729364998),(1433,981886983818403975),(1434,1228815),(1435,1121528813467697346),(1437,297137347494842347175700660290),(1439,10066550799),(1440,1013426478418247825),(1441,916150591401302634678472015922),(1442,2039869),(1443,1121528813870317752),(1444,13577366650333038387277),(1445,15571148995),(1446,1892547),(1447,1121529362955043000),(1449,61147023406922231373257586619848196130),(1450,2028466291749552949036331521163270),(1451,247615514129584100224161562642),(1452,1666466560019808338),(1453,16712007896),(1454,13318846477486608433158),(1457,16712081624),(1459,1013430875457790097),(1461,16175169617),(1462,1163287),(1463,12617973809),(1464,309519165997517732023196090402),(1465,15200662114420969373776),(1466,1261591),(1467,221207),(1468,1507389),(1469,1657393389933232205),(1470,12617965721),(1471,1085491220020125890),(1472,114852675792886373922201692),(1474,8929206035155875692742),(1475,2039984),(1476,16174776465),(1477,247607957310063223079140941863),(1478,16443654361),(1479,1612345298024849446),(1480,1089973376754573478),(1481,12619077197077225750535),(1482,132506722107537),(1483,16174743697),(1484,75264524660127665011499202),(1485,1089990971021205705),(1486,127558852821167),(1487,66498705311953524133896332),(1489,1261583),(1490,12550643854),(1491,1630361895557619754),(1492,299615645461891783584133873686),(1493,842273196279382070),(1494,1253521),(1495,990895282651816076),(1498,132505983910093),(1499,66498447057536491931697290),(1500,108203325485551235583762519),(1501,100063209406518),(1502,777501306706093033125370069039),(1503,8855401009271242760281),(1505,995412625906122888),(1506,15975159617400802197518),(1508,14698602643),(1509,8265109701964690702432),(1510,873796744135131270),(1511,8633913992245169840270),(1512,114852675792886373519163437),(1513,96768768655495),(1514,1035946125889290374),(1515,18777373889419200718953646369133576209),(1516,11142112670088899641361),(1518,65591937326901093029019788),(1519,981902926401323098),(1521,14429569159),(1522,1040455773099180175),(1523,100615448510550),(1524,963870386017198219),(1525,873799495061913738),(1526,8486511180284925698087),(1527,1121528813870399654),(1528,11585118260682304167978),(1529,14497276099),(1531,136901748523191),(1532,1504258906229702670),(1533,13577380161131920097297),(1534,1008885488952279121),(1535,13577366650333306880080),(1536,1504264404458881038),(1537,163425616307353245215308726278),(1538,842253403929231450),(1539,14429667463),(1540,11745280135),(1541,11745304711),(1542,981886985562701887),(1543,14698094739),(1544,1062978720112394410),(1546,6936818044912077586578),(1547,136905573728423),(1548,963870387493060671),(1549,851283145722814630),(1550,968382784086392978),(1551,842269348727054478),(1552,12282183833),(1553,9150593984536695742522),(1555,1094503917638443174),(1556,101716638163114),(1557,12416573610),(1558,123159598211216),(1559,102816551747638),(1560,85768417288283),(1561,1008891537675518010),(1563,14698340499),(1565,128655344214191),(1566,9150287705671201398812),(1568,12483690652),(1569,34458149445222360280301602),(1570,1504261105521393734),(1572,14429692051),(1573,96217066496016),(1574,968374534997622918),(1575,9150593986187239162008),(1576,8892344074404938547394),(1577,16712106216),(1580,119857237205085),(1581,1089950282781990928),(1583,8486321992267675230262),(1584,13355929156955920621615),(1585,136904701657263),(1586,1013429777423040668),(1587,1035927975692394550),(1588,111829881506892948957519927),(1589,136901480038566),(1590,9150422813659485626426),(1591,16712089831),(1592,14429839423),(1593,136904030486741),(1594,136904768684215),(1595,1008923974476701785),(1596,1117015863091470423),(1597,84122774093878),(1598,1507495),(1599,1499311),(1600,132506252288153),(1601,128651182694475),(1602,15101264025),(1603,8634085150470546735193),(1604,8929233021562488823895),(1605,136905372811440),(1607,8560298174177856389209),(1608,4427691503485559865415),(1609,136901748301977),(1610,1080963972637270070),(1611,1013428127618662594),(1612,8302030249098034733250),(1614,10268844167),(1615,12322888965331752443921),(1616,120408737923126),(1617,16174940336),(1618,1121520016233693378),(1619,119860794843274),(1620,126452159406151),(1621,129208119943343),(1622,12282208403),(1623,7158129430351393734795),(1624,1507377),(1625,10537255051),(1626,11745337483),(1627,11745280145),(1628,8043483056850581823569),(1629,82209907429036953385967623),(1631,11437499272096421175318),(1632,100065759191064),(1635,837748699420811279),(1636,1008926170479853643),(1638,96768767647783),(1639,8633913996085943459883),(1640,118211593576471),(1641,47153494062834282639663137),(1642,702645114417979425),(1643,9150620988537844391975),(1645,9150679559528766914738),(1646,10335936647),(1647,93694038682141518159069203),(1648,12215238719),(1649,8634112112688173015079),(1650,747786514375139103323181146126),(1651,109412398870107956040917039),(1652,12617900177),(1654,122408351372412926619615298),(1655,7895913608963064643670),(1656,123315045737123898500644930),(1657,4612231018310575874092),(1658,123617129618052973334986786),(1659,10537345171),(1660,11745312913),(1661,106390084321065885076029457),(1662,10537279627),(1663,963229180482502800010052812884),(1666,8302007725600795762833),(1667,1013428676434567313),(1668,1013416579323601041),(1669,11437733509854981972018),(1674,2039983),(1675,1053962166686457949),(1676,896375582583995310105178890287),(1678,111229772163813712088358960),(1679,108203104088588605979025455),(1680,827000166606372321211361738799),(1681,108203325476538537428312111),(1682,114852675792873176225456179),(1685,9187564039926302974146),(1686,8855491099955487432747),(1687,56825306493164631308247183),(1688,6862873421734660751393),(1689,1080990361923018823),(1690,9150422813660022513722),(1691,1089950282312065105),(1692,7895891089862395871265),(1694,1116978477548707933),(1695,2039953),(1696,963853891463290969),(1698,1974455),(1699,981863889644150799),(1700,8043465042452072341537),(1701,8855139800492855271457),(1704,940909392186893088302765359164),(1705,1053944575707963435),(1707,132506856513712),(1708,16175153383),(1709,14564253847),(1711,8486466127797655748697),(1712,11142315338119512449051),(1713,1532061),(1715,8855139796093801996316),(1717,91278068826982759924899854),(1718,1499281),(1722,594281947880267333963476230187),(1723,67706635124482312455847994),(1724,8264848490437457002592),(1725,74962256266689966742110352),(1727,9150548933144977547322),(1729,8117553796209653702795),(1732,1013424279059447961),(1733,1085491220019953817),(1735,4237634337359761803772718864011480146561564706),(1736,12322934004626560786446),(1737,8855450584057690783888),(1738,15975362285431414972430),(1739,118207567044691),(1740,1932103070188789786),(1741,1414234198319259698),(1742,9150666047630171045977),(1744,12322934004627232448526),(1746,102814740168732),(1747,1080966725309087856),(1749,9150292205975515480184),(1750,203417369329699),(1752,8486470633048497086598),(1754,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea080c3331af5 0x224045836d1486 0x4045298a070886 0x26405388871a2a) (w 0x214c06488c10af2 0x5f44ff86ba8203 0x2c2c0a181450292 0x294c503844306da)) (q (w 0x32446080a7110e 0x35ec44342c990a6 0x3241998579014e 0x3042164c2c90132) (w 0x1a3448e88a518de 0x37c41986fd056a 0x2c2c09a8143028e 0xd8c1b5836d13ce))) (q (q (w 0x29c4438a0b08aa 0x88c42980c91182 0x2643c681011002 0x2e2c13740c98592) (w 0x184c4e486970203 0xb2607680c111b2 0x6f41648bd3002d 0x185416d881b04fe)) (q (w 0x22cc35d82331a8a 0xad409a81430182 0x28540bb8bb71066 0x21a451f83f91636) (w 0x224c4298b7f159e 0x22ac28488b110a2 0x26405388870192 0x32445585170f5e)))) (q (q (q (w 0x326053888710a6 0x684285851f1139 0x279c1058bfb0702 0x21a20bbc78d0446) (w 0x6dc3218a4d142e 0x1fa4428858717f6 0x185c4298a9b063a 0x1dda164c8b11166)) (q (w 0xb2410e82d9056a 0x22c404a881b050a 0x1d640bb80171a2a 0x1b4433f872b0e92) (w 0x214447786130216 0xc74245878d0fd2 0x22cc30b88531536 0x2520bbc0a7110e))) (q (q (w 0x304419806518ea 0xcd4455861702ee 0xa641c288b3065a 0x32427184e71536) (w 0x29c44388530132 0x19441940998f5e 0xc1401240c98182 0x3c40d180810072)) (q (w 0x1b5431081e1078a 0x1d0c1a2873f0cce 0x9642b4856b0b92 0x182423e89c90176) (w 0x4f448b875d121a 0x17e44194025857a 0x1d641e688a5004a 0x1d6c37a86350e56))))) (q (q (q (q (w 0x32447786130216 0x21442e98af91036 0xf6c1d083850fd2 0x129c43c83fb0916) (w 0x1e344298b4109c6 0x1ebc04c87cf0316 0x190a012c0a7110e 0x3442ed8581087e)) (q (w 0x15e43f48851036e 0x1d2439588b1050a 0x57423e40398216 0xc2c53b830311ce) (w 0x2dcc20482590602 0x3b446c8a170816 0x1fa442888930862 0x1b9c14288790f9e))) (q (q (w 0x1d643a488ef0dea 0x80c5a940bb8216 0x9bc1c088330472 0x38c17f85f904da) (w 0x2ec4348a2d082e 0x1cac3ac83cd114a 0x184c08586d10d2e 0x206c064828511de)) (q (w 0xfbc01288b1012a 0x2144271848b094e 0x2d041ed83850fd2 0x1f3c0c5878d10a6) (w 0x29c44387af0132 0x8745948c40804b 0x9bc5b881a10b0e 0x1cac291852b0b8e)))) (q (q (q (w 0xe44cf88d70d2e 0x214442986130216 0xa1406480990fd2 0x22c43d780951036) (w 0x254434881b01da 0x9421084550886 0x214c1c28b4107b6 0x62c3c680a7110e)) (q (w 0x963d780990f9e 0x87435883890b0d 0xad416082d9033e 0x171c2e28b710c16) (w 0x235c39587590a56 0x324142810b133e 0x224c45880951036 0x11f201cc7e910a2))) (q (q (w 0xc2c1818a790276 0x1bd420584090602 0x32407688ef0dce 0x12a443c8d6d1036) (w 0x112c505886906a6 0x1394210848b0072 0x224c429802509ce 0x1e3405388870fd2)) (q (w 0x2643d787cf0316 0x185c45940259166 0x139a012c0250073 0x2ee1d482070902) (w 0x62c3c680251156 0x214c3d780990f9e 0x29ea012c0a7110e 0x214c27384e5176a)))))) (q (q (q (q (q (w 0x26601280a7110e 0x26451a84571909 0x94053888710a6 0x138c4c3812c8133) (w 0x48c2598b1a8277 0x5de64282c714f6 0x5da0dbc10b0eb1 0xa4416b88530bf2)) (q (w 0x9455080a7110e 0x1d640fa84e482ef 0x268c2af810b070a 0x8744598177114a) (w 0xa4416b82b505b6 0x3ec06480a7110e 0x264455861b004a 0x117464240999162))) (q (q (w 0x221c012809902ef 0x25e40954099814e 0x60c6428457038a 0xa4416d82d70132) (w 0x9601280a7110e 0x32ba04cc5f91149 0x68c51240a7801a 0x7d60ec88f283c3)) (q (w 0x18b2101ca510831 0x307c0c442c183f2 0xb262788ba68313 0x1fc2182c5bb142d) (w 0xeec23f436b8776 0x12060ee8a78878b 0x20c2285c4ed114d 0x14cc5a545178486)))) (q (q (q (w 0x7fc0fb82a48ccf 0x281c19c844e83ef 0xc24374433985fa 0x1ba65a084e48d1b) (w 0x18823a1cbf31075 0x4436e4757808e 0x2514403475d801e 0x11ea3b5cce5105a)) (q (w 0xeec20647778776 0x25e6398876c91cf 0xdfa4c3c6e70819 0x280c47244c5898a) (w 0x27fe21f836693d7 0x2192501c91b0ed9 0x6dc4fc4a178bf2 0x6de30b82d9056a))) (q (q (w 0x285c0db821d1345 0x219c245838510da 0x63405d885e836f 0xb143e082910f42) (w 0x20ec11a8b8905b6 0x297c1034a2d8fba 0x17d44344a438752 0x6dc271842111a2)) (q (w 0x19451b80730156 0x21ac0e4827f1ada 0x2e1c51f886d145a 0xb143e0818d10be) (w 0xb6c14887a105b2 0x28a0dbc7dd0462 0x53c0398911010a 0x217c51f81b702a6))))) (q (q (q (q (w 0x7243e087a1031a 0xb6416d82c50522 0x6de3ee8231170e 0x33ba31bc6370ed9) (w 0x1dfc0c787c1160e 0x1f760db885f1a72 0x2c4516c2c51829 0x244402c805b1842)) (q (w 0x63c3e08cf70fba 0x6dc42f8d390efe 0x251c0b38b7c8fbb 0x61c0a380270162) (w 0x1f043ee80f90306 0x1dfc42f818f1a72 0x25dc05847dd836e 0x61c0c18027028e))) (q (q (w 0x19a4a3c7dd01f2 0x251e4a380678522 0x29360a38cdd1749 0x2f9c0c3828b02c9) (w 0x62c3e08a4d0162 0x1dfc00389470f42 0x14445854165836e 0x11bc2f684dd0a23)) (q (w 0x32cc02c8055012a 0x32b443689110c2e 0x25dc3d0818b0f82 0x1f740db877f1076) (w 0x7146a2886702ca 0x59614582db038e 0x8cc4338971142d 0x62c3d08467043a)))) (q (q (q (w 0x28cc16287c110da 0x1dfc0b280b100ca 0x2a6c6c54165836e 0x124426b41b79902) (w 0x137604d8bdc8517 0x184229bc5370b29 0x1c743b646118936 0x185c0858aa28fbb)) (q (w 0x17d405849478abe 0x29461c889a292ef 0x17ae3f98a910bd5 0x2512529c61710d9) (w 0x2a443bf8a530446 0x17ae3f9880d0bd6 0x42c3ac8b791aa1 0x3064272848b18de))) (q (q (w 0x88c4d18a1694ab 0x295c548877e94af 0x25dc0588a55070a 0x1fcc60c85eb10c6) (w 0x21722f5c86d14a6 0x2a443bf8cfb0bf6 0x187c436810b0df6 0x59405885eb10be)) (q (w 0xe7426c45eb9832 0x29560de8b2894a7 0x1fcc60c817f1369 0x251252bc86d0c2e) (w 0xa442f54a7980fa 0x295468e886494ff 0x17ac41d80b10bf2 0x185c60c876d0e62))))))) (q (q (q (q (q (q (w 0x694431817f10da 0x295c0bfc7f3101a 0x91407489ac94ab 0x1a5c135826f0476) (w 0x17d4309886510d2 0x21840588a550bf2 0x1fcc60c880d1072 0x21b430b85eb04fe)) (q (w 0x5fe0bf8a7f0f42 0x122c21084e318ed 0x25dc434893b11a2 0xb445c3829110d6) (w 0x9fc60c817f056a 0x2c20bfc86d0bd6 0xbfc46f45eb8bf2 0x203603280b08f43))) (q (q (w 0x5fc1008955170d 0x1edc2f9885c82ff 0x1d644fc86070936 0x5fc435880d0216) (w 0x21b43e086170abe 0x219451982b5058a 0x8620bfc0b10bd6 0x306c16a45eb810e)) (q (w 0x79c3b381cb0382 0x17e43b3480d845e 0x2036406822f144e 0x20e60bf88670162) (w 0x27a4aac28511ad 0x128442e87c1029a 0x19ec245886d0922 0x59405883a910be)))) (q (q (q (w 0xe1460c817f10ce 0xd0c50b409f9072 0x1f41bf85fb10ba 0xe1447786d10efe) (w 0x1fcc60c80b1013e 0x1edc4dc409f9072 0x14fc0e5886b05aa 0x5362ae858b10da)) (q (w 0x162e0bf823310cd 0x162c2ca814d0b25 0x1d6404f817f10ce 0x27e41c8c190216) (w 0x21b430a850910d5 0x17d40bf8867013e 0xd0c31b409f8162 0x536248867a8163))) (q (q (w 0x201a0bfca1309c5 0x273a2c5c0c100ca 0x164e105820d1aea 0x18de21184290d79) (w 0x207430d89d71029 0x1ca650187288eff 0x1ede30c84a10cf5 0xc243f9ca0911dd)) (q (w 0x21ae1f981829073 0x24da4bbc08b17c5 0xe9450949b98b76 0x1bc4371840a93af) (w 0x21dc225847d10ce 0x122c4278a130356 0x11640d54a098842 0x4d41bc83771412))))) (q (q (q (q (w 0x61427284e701c6 0x282603a8385030e 0x285e427846f0355 0x2956273844b0355) (w 0x2064594868d1135 0x24cc10e82cf0ffe 0x2e1c0dd8229038e 0x1084433884f0526)) (q (w 0x11743d68a1714aa 0x28241c281ab09ce 0x284436542cf910a 0x2c0423d468d85f2) (w 0x22a424d87ca8fff 0x1f763ee85529413 0x2512508cabb0c25 0x90c4794a1780ea))) (q (q (w 0x1dcc142878e94ab 0x29fe1478bf694af 0x3b42058633197d 0x14244584a958862) (w 0x2a8e30b86151156 0x2a4055805500e5 0x2a602e8ca680e7 0x972552cc011115)) (q (w 0x2f14309425d9182 0x26264c48880954f 0x1a8a555c42d0ee5 0x239a351ca9b1646) (w 0x25e42c448e78612 0x20e44be8408955f 0x2ae65df88849563 0x9cc54182a905a9)))) (q (q (q (w 0x1b9c4f0424b8496 0x26bc5fe888484e7 0xb56464875a8553 0x2ae255dc22d05b5) (w 0xd343e24abd8722 0x20a443788831116 0x28d42c7434d8e9a 0x2b4e1ca83808b1f)) (q (w 0x10b456ac0ed0815 0x6fc4ba8d7695b3 0x3ec0c38c21012a 0x183c060829119c2) (w 0x2b6e1478a9081f7 0x9ea551caa31165 0x92e1478c6b0496 0x135a2a0c54115e1))) (q (q (w 0x10ac26d4ae78856 0x2bb64ee86d895d3 0x13a257ccc0f193a 0x110c18d44e985f6) (w 0x29e00780a68637 0x294a476c2cd11d9 0x18641454a538c3e 0x298e30f8a628517)) (q (w 0xc12209c49b0825 0x187c1af43058c2a 0x2aa65f98aa886bf 0xcc2227cb4b089d) (w 0xadc069433197e6 0xade17c874a81a7 0x296a3a5c1cb1431 0x2d2c5664a198182)))))) (q (q (q (q (q (w 0x2a561428a9494b7 0x27ca4efc61713bd 0x186c00049f38c32 0x1fee5f987fa8003) (w 0xefa05cc2e30171 0x2fcc50043bf85c6 0x34626380d09403 0x3ea1cdc61b0735)) (q (w 0xa4c0d540fb8402 0x275630d89d4898f 0x34a25ac2cd0969 0xbd415b40d38502) (w 0x26e630a89b8856f 0x34230fc61f13f9 0xaec5e840d18ba6 0x2b3609e87c493fb))) (q (q (w 0x21f257ec07d17f1 0x1e3a580c87b0c2a 0x28ba581c7910c2a 0x185441b44c5898a) (w 0x1540bc4a2f906a 0x2546a281aa82f3 0x1f4c30b87cc812b 0x2541478c7c961f)) (q (w 0x2c664a4840a9627 0x1f46548b1f9b22 0x185c3c8886d1142 0x2fe41848b1890db) (w 0xb3c433889b00fa 0x16b4563886d0f16 0x17a400b84210896 0x183c0e38c7f0cb6)))) (q (q (q (w 0x132c13d80e318d6 0x1d4c5c88adb05b6 0x2541478b130496 0x2c4e060883895b7) (w 0x2c6641888671136 0x1b9c1bf84770811 0x261447789651236 0xa3c58d876088ef)) (q (w 0x11dc4394761812a 0x1b241ca88990bee 0x20e4450878700fa 0x2542108907056a) (w 0x20ec54d876088ef 0x1fb44998d6d08ee 0x37c11b845918fe 0x2c644ba8455018e))) (q (q (w 0x71c2f485ad158e 0x9ec0718a8318d6 0x112c14782db0376 0x25453f865b0842) (w 0xc2458f40c795b6 0x1dec416882500fa 0x11dc06080c688ef 0x38c2d68ac71632)) (q (w 0x112c635827b0bd2 0x2a0c0e387ed0842 0x35b463f865b0376 0x2541478a7f05b6) (w 0x22e45ec40c795b6 0x93449644778f06 0x25414781af15ba 0x2b6c063828d037e))))) (q (q (q (q (w 0x210404a828f17d6 0x31c56d828d037e 0x157c2ba41af98fe 0x33c60b424d8722) (w 0x42413c827b17aa 0x6bc0038095051e 0x217c6478b12819f 0x6fc0e388291102)) (q (w 0x30840c1828d01c6 0xa3c0a282db0cca 0x6bc0638adb012a 0x280c6c840cf819e) (w 0x241c06782c68213 0x2e42067c09514fe 0x35b445c898d0be2 0xa340df88851116))) (q (q (w 0x92c0638adb051e 0x6bc0078277012a 0x351406781b1019e 0x33e11782da818f) (w 0x6be46d86cd1199 0x2a660885f70151 0x10b46a084910f45 0x6c620084db09b2)) (q (w 0x19ea0dfc1bb1aad 0x320c43e424b8722 0x220c34880b084ef 0x2a9213cc75310de) (w 0x1d1a13dc8af04ee 0x30045fe428d87ba 0xc24203428f86fe 0x16b612d87f68aeb)))) (q (q (q (w 0x18ce13886330819 0xefa366c7fd1165 0x23042c645278a4e 0x31c04f458d87ea) (w 0x205407687a88ec3 0x10222bac5750812 0x282c2f647ed875e 0x1ff61fa8c728fef)) (q (w 0x226a412c3911061 0xe34678485f937e 0x1a8a45cc4d709b6 0x3412351c46f074e) (w 0x241e5918c97140e 0x1636299858d0ed1 0x1dfa401c2431005 0x9fc0638291129e))) (q (q (w 0x1f411189be92eb 0x26fe5c28868931b 0xeec48b86e10819 0x245e1a1837e8dc3) (w 0x1ca53fc55f17fd 0x2d1a020c2310082 0x7644e4407388ba 0x14de11985369507)) (q (w 0x1532552c4ef1245 0x16fc44d4ac78e3a 0x219c45588771146 0x21745dc887295b7) (w 0x19256ec87b10ea 0x17cc0224b13818e 0x233465c88da9633 0x2c960768838963f)))))))) (q (q (q (q (q (q (q (w 0x1fe0eb807f0969 0x1532594c0ef19bd 0x106a1aac35506ba 0x20b21aec3cb088e) (w 0x205a223c82f09da 0x7644764b3198be 0x2ce654d84e491db 0x26aa59ec6d10705)) (q (w 0xe0c25a875b0a96 0x284a2a5c3091406 0xc344d449ab8e4e 0xf041db8ba7009a) (w 0x25341c18355063e 0xd0c48b8a6509da 0x1bd43b6871d1236 0x6ec481404d91de))) (q (q (w 0x2e2c4e4431f97de 0x70c578435592ca 0x14f42f6884705f2 0x124430e453d88b2) (w 0xe4c0c888da9207 0x52466e8a86968f 0x224c2cf88609697 0x167e28184fd10e2)) (q (w 0x1e043c789050f21 0x227c574888090c3 0x1b9c204486390c6 0x2ba6393817e920b) (w 0x26e25a8c1cb0a35 0x42c37d84d50af6 0x15e45488d6696bf 0x96c1604a9184fe)))) (q (q (q (w 0x5ea160c6070b0e 0x15ac53b825584aa 0x33b454882c10abe 0x23842ec852b19e2) (w 0x16ec3de87b50f8e 0x1d643a4872b093a 0x186c3ad873b0216 0x31c67a87b89523)) (q (w 0x33c4160856b16c3 0x1d645488439099a 0x1ed43e3810b0e56 0xb062dd861b0f7a) (w 0x1f1c3dd82bb16c1 0x23443e84a918f6a 0x9b405a83c296c3 0x31c12b87b9137a))) (q (q (w 0x251c4d181f90c5a 0x1a5c39d871509de 0x1d244c186130eb6 0x255c38586d50216) (w 0x10e42668cf119da 0x127c1608b610856 0x1ed43e38c31093a 0x1f442dd861b0f7a)) (q (w 0x95c0bd426d8f8a 0x186c2ed898314ee 0xb0a0bdc56b0b76 0x5ec12d8a91052e) (w 0x15a435e86b10d56 0x24ec4dc873b0ad6 0x1ef43da87c70eb6 0x5ee2dd89df0c36))))) (q (q (q (q (w 0x10cc21c810b0e92 0x9b43e287d10c36 0x42c5af8ad68583 0x186c3e2826d0582) (w 0x1f0a136c7d10b76 0x248c1db82c18bee 0x29dc316870d09de 0x24ec4dc825b0ad6)) (q (w 0x186c3de87b50f8e 0x17642dd89df0f96 0x16ec470861b0bba 0xb0e3e8861b05aa) (w 0xb562c4827f16dd 0x186c29583250bb6 0xb544c143c3856a 0x189432f84ef0a4a))) (q (q (w 0x1ed43e384e7070a 0x27ac49182570c36 0x15ac1e1817b07ba 0x26e43958749056a) (w 0xb0c210810b1276 0x1f442dd861b13be 0x1254160417b84da 0x1ed42af8a770f96)) (q (w 0xad45b742578f7a 0xa0c12b86070b0e 0xe1446885d904fe 0x122c27184e50842) (w 0x42c3ac87490e56 0x31c3dc85bb0c36 0x5ee3e8817b04da 0x95e08381030d8d)))) (q (q (q (w 0x9b61ca807d122d 0x1b72160c1351215 0x40c08388c30322 0xb5622584e68587) (w 0x1e221e1c83d1551 0x12441e643dd80fa 0x1c2c2e08aa4893f 0xd141a1862914d2)) (q (w 0x7944d08262899b 0xce290821b0066 0x614332808b125d 0x58c088840c83cb) (w 0x1bdc37886550dc6 0x4461dd896b08f6 0x33820b1cae30b15 0x21c48a45c1818e))) (q (q (w 0x13dc3cd4655845a 0x201c1558291013e 0x30406385f11066 0x30441a83e90bf2) (w 0x170468a85c10bf2 0x31941fd85e689ef 0xfa42e046ab89c6 0x1bc6117876687d3)) (q (w 0xfa42e084f71875 0x13de063806507d3 0x5322e0cab70ecd 0x275c64b414d8c32) (w 0x54c35d46f796fe 0x61c0c281070f7b 0x245652586ba907b 0x325c2728bb51155)))))) (q (q (q (q (q (w 0x1b4448b83850ff2 0x17ec43c8aa311de 0x1d454585f9114a 0x32442984af107a) (w 0x2c441c14983818e 0x152c1a186d1113a 0x13ec452880111de 0x31c40d85f90112)) (q (w 0x1f3a4d0c87900ea 0xd4c532894d0536 0x227419c848b0966 0xc2c27384e515d6) (w 0xe0c1c283010612 0x23bc36886f5122e 0x214c44987e90686 0x2a8c45284fb10f2))) (q (q (w 0x1d406380c90bf2 0xf3a064c98310d2 0xa6e43c8aa30d9a 0x2a9a19cc97916a5) (w 0x14ac5eb497993ce 0x33f462486ba93af 0xf843a34a91934e 0xa6c53289df026e)) (q (w 0x100454887cf0d9a 0x13dc2358aa31126 0xec453241379166 0x253214dc4f7092a) (w 0x4d455883e189c2 0x1d40c3818501c6 0x13c428283090706 0x21a414d86b10e16)))) (q (q (q (w 0xe241c787f9026e 0x224c42883430dda 0x1b9c368846b070a 0x1db438e88ef0dea) (w 0x4de4598aa309ee 0x22ca1c4c1b50cc1 0x20cc2fd887909ee 0x1386309838f8182)) (q (w 0x2a2c64e87bd0309 0x17ec4d0466192b6 0x2a8407e861510d2 0xe3c0c181851166) (w 0x221c4b784688e8f 0x22941a180c90d9a 0x21e455081870bf2 0x1d1c0ab814702a6))) (q (q (w 0x22c401286610f1a 0x285c0c240c99002 0x22ac44e81530c2e 0x22cc2848c6f0d76) (w 0x19744ad821d00ce 0x324c063881b1002 0x74400240678192 0x92411086850412)) (q (w 0x9bc05780190c4e 0x1a5c12c811b023a 0x23644aa867f0ca6 0x260c43484310c26) (w 0xe3c44988510fd2 0x22c41428801052e 0x19c3d780c71036 0x67c0e88620800b))))) (q (q (q (q (w 0x255c10480af0032 0x46c08e826f0d62 0xe641cb857f04b2 0x19fc329869707ce) (w 0x236c4698955133e 0x10f41428613119a 0x1fa44588005110e 0x206c1c7889310a2)) (q (w 0x200403387af018e 0x661c7824a800b 0x2be2578a8b1079 0x2bc4348c890c3d) (w 0x1622064c38f0996 0xf8c1af89451676 0x22fc111839d0876 0x744064878c83a3))) (q (q (w 0x42c48c87310032 0x224c42888ef0eda 0x1ebc063881b071e 0xf3404c40c98ba6) (w 0x122c27388b3070a 0x245a04cc8530d5a 0x21e42fc88a5026e 0x254404c8a0b0952)) (q (w 0x1db447286d10e62 0x214c356838f11de 0x31c54b881a8133 0x22ac400878d0446) (w 0x1406488870132 0x1640080671156 0x60c0ab8147163d 0x22c421e838f015e)))) (q (q (q (w 0x21a44c188870192 0x206c00280e301da 0x22ac03387af018e 0x9445580391002) (w 0xe625088b2800b 0x6401c8ba50f9d 0x6603a8679004a 0xe612482bf1a49)) (q (w 0xa042d685c90c11 0x1a1c01c88d311b2 0x12c31086290e7e 0x11ec23e83b1077a) (w 0x23bc47286f512a2 0xe3c44988510fd2 0x5436688b31546 0x38c3e7886910f2))) (q (q (w 0x4d40ab81530d76 0x29040c38ba51306 0x206c00c8887030a 0x19c3d78297018e) (w 0x1600280751156 0x22c200cc2c51711 0x8cc16c4039950a 0x10c45498ab08133)) (q (w 0x142430588b10aba 0xad416288b30d9a 0x31c40d80ed071e 0x1b8c4c188690132) (w 0xe3c47289510eb6 0x2be24888b28133 0xe2064cd3709b2 0x6416d86cd0526))))))) (q (q (q (q (q (q (w 0x26444380c9046a 0x21e44778919004a 0x1403387af071e 0x8cc2a040058bf6) (w 0x1655180048033 0x18a40fb870b1a31 0x4d44798241144a 0x68c03a8077030a)) (q (w 0x1fa44da88ed0412 0x31c40d889310a2 0x138431a867f03b2 0xe61c7876d0e3a) (w 0x22cc45886430bb9 0x108422e82670602 0x4ec1058ad30b0e 0x22ac01382230ff2))) (q (q (w 0x50c0a281b70d76 0x3b40c181870f5e 0x214c42887e901c6 0x1e34063881b071e) (w 0x1de19588d280cf 0x8241058b8b06aa 0x9ba04cc6130cfe 0xb6c15a827f06aa)) (q (w 0x26410e80c985b2 0x245204cc6130d2e 0x61c4348143028a 0x26407180670306) (w 0x31c40d889310a2 0x184c33f88ef0da2 0x1db4398875b1192 0x19e41989e7071e)))) (q (q (q (w 0x234c09f8281033d 0x82c0e7829f0346 0x4de309867f0412 0x82c17f8b2b1139) (w 0x1fe45698d910b12 0x2fa40db88ab0446 0x1e341c788530802 0x234c0f0826e83a3)) (q (w 0x87410f82db04fe 0x21a407e87af026e 0x38c015808d03a2 0x504570818300ea) (w 0x1a5c3988067026a 0x184c3b686d10cfe 0x224c42887e911de 0x21e4063881b071e))) (q (q (w 0x144198aa30f1a 0x2ccc2d540679002 0x279c04c80e30306 0x214403387cf027a) (w 0x31c40d838f1126 0x1455188791066 0x3a451240679002 0x224c42882910f5e)) (q (w 0x75c0e780c71036 0xb6c15a89c912ca 0x1f3c09e823105b2 0x32209bc8791066) (w 0x8c4064c6130d2e 0x224c428813703a3 0x4f4063881b071e 0x4de43c88330f9e))))) (q (q (q (q (w 0x742098c0e30261 0x31c40d889310a2 0x1392098c38f0262 0xb6c26e81c90366) (w 0x60c11880bd05b2 0x4d45708a8b1a0e 0x20cc42981370262 0x2a8c002880100ce)) (q (w 0x16e40e385ee80cf 0xa5416b82b50d7e 0x322421588b10cba 0x239438289510842) (w 0xa32098c887071e 0x26cc50f88cd071a 0x298437a88930926 0x4de1c788ef1232))) (q (q (w 0x34dc057c0af0cf5 0x6ce012838f1522 0x4dc1bb80b50131 0x124c48089b3143e) (w 0x940d987cf027a 0x31c40d889310a2 0x21a41c788ef0dea 0x9409888b2816b)) (q (w 0x2a8c0338887016a 0x14419880110f2 0x154256814a80cf 0x2a2c046890b00ba) (w 0x1f3c54381491696 0x19c60788b30942 0x196c45840b58916 0x108405a87af087a)))) (q (q (q (w 0x19e4012867b11b6 0x72c5ca40b5871e 0x34dc455823505b6 0x2d4098c3850722) (w 0x32045098d8a816b 0x22945518038826f 0xe63c682230bee 0x214c09b88ab16ce)) (q (w 0x1b242fb88a48367 0x1c9c01c41d18f1a 0x4dc45581b31426 0x147a01cc83310a6) (w 0x6f45a589070632 0x88c6588c410f1a 0x171c2e28339043a 0x2dcc4aa80d10a46))) (q (q (w 0x138c52383850842 0x22cc42887e909ca 0xe3c4298aa30216 0x31c40d88b1050a) (w 0x2d444380390f5e 0x22ac400800500ce 0x243432186088367 0x12ac18e87cf057a)) (q (w 0x22ac0d9848b1426 0x254445988510fd2 0xe3c4198aa311ca 0x2d444388b110a6) (w 0x25e20d9c00500ce 0x8d407688d90202 0x1bdc6208869043a 0x224c42884a90956)))))) (q (q (q (q (q (w 0x20cc55186130d2e 0x22c41428853071e 0x4063d780c71036 0xc2c296804f16b9) (w 0xdfc04c82410646 0x3b441c88d90fe6 0x108443489e7133e 0x138c5bf8207070a)) (q (w 0x6cc2bc810109ca 0x21443f488b1050a 0x2a8c47786d11126 0x221c01c87af1066) (w 0x214c0028067016a 0xe3c40080c71036 0x12a46958a128073 0x282c57b4101966e))) (q (q (w 0x6ce42984a91426 0x22ac0d986ad03a1 0x214c45980390202 0x19c05a88871066) (w 0x1af2002c801000a 0x233446d848d071a 0x23bc48c8a61149e 0x19e52f84e48073)) (q (w 0x2d6184842b0815 0x302c65a8aa114f9 0xa1413741b3800a 0x786114800483a3) (w 0x2b52120c0c71035 0x6cc3d742498862 0x19e41c780ae8367 0x10845ad40af804a)))) (q (q (q (w 0x22cc38f88db0a46 0xe3c0128679114a 0x22c421e81b28497 0x1edc3e7824b0367) (w 0x941c788db1166 0x2bc43c85f70cf2 0x12442fb8878815f 0x19e4012838f0cf6)) (q (w 0x2bc4558c8b1166 0x22cc3db87cf0366 0x19e4012838f11b6 0x2e72012c13103c2) (w 0xb6c0e58c2b0ab2 0xa62057c00503c2 0x148c3b3413184ba 0x21a20d9c99f01a2))) (q (q (w 0x197422587af164a 0xe3c21081b31162 0xb6c13f80af113a 0x6ce5518025110e) (w 0x27e44558ab70b21 0x6cc271848b14de 0x22cc551810b0eb2 0x221c1c782d9056a)) (q (w 0x6ce0f088a5004a 0x1fc2125c22f1315 0xdf40c28303026a 0x424368807500f6) (w 0x21e44df88ef0612 0x22741c788930fd2 0x17dc18e82f9015e 0x22ac1968333070a))))) (q (q (q (q (w 0x2a8c1d3878d074a 0x944438a470916 0x92c48f407b8366 0x92e0028025110e) (w 0x1ebc210828513a9 0x32944588d8909ce 0xbdc03d824b1156 0x94443838f10a6)) (q (w 0x310203dc0af113a 0x2a6c2c485f9043a 0x214c27384e3070a 0x1ec0d98025110e) (w 0x275408584210e56 0x22741c7861b0a4a 0x155c6154025815e 0x6cc16d81cb14e2))) (q (q (w 0x944558005045e 0xa143aa87ae804b 0x2e1a002c025000a 0x90400288b103c2) (w 0x960bc8184800b 0x19b411f83b90b49 0x192439087230c42 0x7c0fd857d0ade)) (q (w 0x8344da83230096 0x2374309867f0a1e 0xd6447287390eda 0x238a025c4ed0fba) (w 0x1e8a03dc15f02ba 0x238427b80af8bee 0x1ec400287b30b76 0x112c3d484210be2)))) (q (q (q (w 0x28d42b88a0482bb 0x1e7c503815d0f5a 0x193c3cd415d8886 0x18542ec87490bf2) (w 0x17c400287b30b76 0x148c22587b10842 0x57e3cf8a0709d2 0x15ac53b86b104a9)) (q (w 0xcac3048607092a 0x16ec3d3879d0f2a 0x1d6c39d810b0eb2 0x1764057852b0c36) (w 0x16ec468810b0e92 0x281c1a98421000a 0x57428285430f3e 0x1eb422587b10c36))) (q (q (w 0x2be3d985f102be 0x3040aec5f90f35 0x13dc3d140af815e 0x3043cd85fb0f66) (w 0x356c59a873282bf 0x1764291851905fe 0x18541a1810b0e92 0x13ec3d987a30b76)) (q (w 0x10842fa85fb000a 0x2bc3d5844b0f62 0x15742c7417982be 0x251c30385230f5a) (w 0x120d9c79f0bb2 0x8fe2dd81e18be6 0x1ec422184210366 0x42c3ac87490896))))))))) (q (q (q (q (q (q (q (q (w 0x6ce05787ab02be 0x13941b68baf01bd 0xad415e87930dfa 0x1e6c2218a070366) (w 0x11243cf8a1302f2 0x18543d940df8f66 0x37e22587b101be 0x1db417f891b1889)) (q (w 0x6ce30d839515a2 0x24ea120c79f16fd 0x1e4c002824b857a 0x9042458a9b008a) (w 0x112c3d884490f3e 0x37c0bc879b02be 0x1c7437942418f66 0x1dcc30a876d0366))) (q (q (w 0x157c47a8793120e 0x1ecc30a82410f5a 0x1e6c06f87a30686 0x112c3d8879f02f2) (w 0x37e0af80af0f56 0x29720bcc5bb128d 0xe543b985f3008a 0x1eac3cf8a070e3e)) (q (w 0x112c3d88525015e 0x1eb43d980df0f52 0x16ec3d941b382be 0x1eb4210815f11c2) (w 0x6cc002844b0f62 0x1a620d9c0df0f52 0x27f42d08243047a 0x42c3ad87590e76)))) (q (q (q (w 0x1ecc30a88d10b76 0x1e9c3ca800509da 0x8f606087b10f52 0x8f42f9804516fd) (w 0x1eac06f81b30f36 0x1084225879f015e 0x13b41a18ac6847b 0x143d1876d0aba)) (q (w 0x17d42fd815f140a 0x1ecc30a87ab0f52 0x29e43cb42418f62 0x31c3cc821d045e) (w 0x28d406f824084ab 0x8f43cf84430366 0x12057c44b015e 0x1ec42dd80df8bea))) (q (q (w 0x1dcc12a82da8367 0x1ea43d98615172e 0x1211ec27f0f62 0x38c2fa841d0f42) (w 0x1bc43cb81a504de 0x1d2411e85db0a46 0x57c309810b0d2e 0x185405780c70f32)) (q (w 0x6cc3d487ab0f62 0x1e4a0d9c5f90f66 0x122c30482bd0532 0x1d6427180af0f3e) (w 0x1ecc30a80af0216 0x6cc3cd80c10f62 0x31441e583c28367 0x16ec0028b1909be))))) (q (q (q (q (w 0x1ecc057879f0366 0x2bc27141b38f62 0x280458c893e847b 0x6ce0d980af047a) (w 0x311211ec0af09cd 0xaf40ae42419406 0xbfc12087ab1276 0x12c41f78793082e)) (q (w 0x1ec430a8b7f0916 0x1e7c51a8385015e 0x1ecc27b8005047a 0x5743b484e282bb) (w 0x1e8a0aec0af0366 0x1e7c11e815d0cea 0x17cc12087a282bb 0x57c2f886150f56))) (q (q (w 0xf2c3d8841705fe 0xe1451a815d162a 0x1e7c3d981b3047a 0x22dc509415d815e) (w 0x13b437641b3808a 0x277c2fc87aa847b 0x1ecc3d680050b76 0x57c0ae879f0366)) (q (w 0x1ec427384e30916 0x2bc32d4255815e 0x138a12ac25504b3 0x2bc3cf825d8366) (w 0xa361b4867684cf 0xcce30b82bd12c9 0x284c3d188030f65 0xbe457d879309c6)))) (q (q (q (w 0x31c3cc80af0f3e 0x9643d882550f36 0x23fc685851e86b3 0xeb21afc32d066a) (w 0xd645a0835f147a 0x1412186130d2e 0x1e6c0af80af0f3e 0x9643d8861b04aa)) (q (w 0x5743d680c70f32 0x976057879f04ba 0xf0c1d789bd0f65 0x1cec3cd80050486) (w 0x1e6412a82670eb6 0x9643d8861b018e 0x5743d6825d02be 0x2be05784e7015e))) (q (q (w 0x24ec4e6847113d5 0xa820aec5bb0486 0x4a0afca6b199a 0xdf212ac1450286) (w 0x103421484d30606 0x1b9c36883091072 0x3124388425991de 0x135212ec9a719fa)) (q (w 0x12133c48f070e 0x17dc4d843598be2 0x6840d282ff0f52 0x1a5c36882710702) (w 0x1e6c30988ef0486 0x1ecc00285fb0c32 0x38c3cb85f30726 0x1c4403a81830cca)))))) (q (q (q (q (q (w 0x2d2c5e48a870292 0x1e643d2825d0ee6 0x1c421afc0c71982 0x33544ee89a71792) (w 0x1eca1afc7a506be 0xf3c3d543778c32 0x1dc4e6438f8be2 0x1e641c780050486)) (q (w 0x38c3cd80c71982 0x6140c3813502a6 0x124c1bb87110106 0x1de4d387a50f46) (w 0xd0c4e683590f55 0x1e645c48901056a 0x80a1c7c13d018e 0x23bc4fb86d10842))) (q (q (w 0x1e5c1c787ad0722 0x60c03a8087019a 0x12bc081879b030e 0x33043c9849300ee) (w 0x1e8c3d28377018e 0xa143d4407786be 0x2062101ccd7034a 0x21ea1bbc7ad01da)) (q (w 0x10341dd87a30862 0x1424453438f8816 0xe5e45188a90c2a 0xe5e1cb86171151) (w 0x6145f4802b0119 0x4321dcc0c70306 0xee459985ab018a 0x185442b410d818e)))) (q (q (q (w 0x2ed45bf43c390b6 0x6ac1e18a07146a 0x26621e5c44b0886 0x217a1e7c1ab0466) (w 0xf9e40c878b00fa 0x21b440f80ed0f65 0xfbe063809f0c2e 0x27c1f782cf07cd)) (q (w 0xa4c1e743e7818e 0x245c2fd887c87df 0x2524204446992d2 0x1ac42a483b506fe) (w 0x15140cf89ad0b0a 0x25c06a803b0502 0x18fc326872b1976 0xe540c5835308d2))) (q (q (w 0x1e443fb80ed00fa 0x216442d881f0f66 0x6640638617112e 0x11a62e981db03a6) (w 0x24d425183b507d5 0x25c4d681190076 0x22440e9863f1976 0xee0c5807d109a)) (q (w 0x245c1dc815710ed 0x1e2c03e820112d2 0x354140803a812f 0xddc1a980970c9a) (w 0x20643d682cf0f16 0x22bc0018891109a 0x14142f485b908d2 0x2c3c0e3823107ce))))) (q (q (q (q (w 0x108426581db0332 0x117410e80c7013e 0xe5c284845508b2 0xb5c16282db0796) (w 0x8cc0d5400387de 0xe1f782db0006 0x163201dc2330b81 0x25e3a18a010366)) (q (w 0x6ac06ac4c7169d 0x1e4430b878a8233 0x17d408c84e28333 0x20c2001c0030076) (w 0x354c51786170a12 0xe1cb81d90006 0xc3a9850912dd 0x216c30b884e8007))) (q (q (w 0x1ecc30a87b08233 0x207c30a881c83b7 0xe5e5c381aa859f 0x203a167c0c7059d) (w 0x16642fe43b58826 0x228430a889e8797 0xb6c28483ce87cf 0x5640c243cf8466)) (q (w 0x22a430b88a287d7 0x9dc30b88768827 0x19f40a484130686 0x196c22583b900fa) (w 0x874237838502ee 0xc100860f05b6 0x6ac04787530232 0xe1e784c7079e)))) (q (q (q (w 0xee208cc5f309f5 0xb5c1638177055e 0x23c10083ef0006 0xf3c3a981ab0896) (w 0x11a651e8d928827 0x23c1e787530826 0x123422c868c891b 0x6ac3a982db038e)) (q (w 0xe1e783ef0006 0x1d4c001841309c5 0x29041f54003879e 0xc69f819887d7) (w 0x18ca001c3cf0356 0x183c07683090776 0xbc42258aa88333 0x66404f42f185d6))) (q (q (w 0x211c12181a505e2 0x2b44411883f000a 0x1e7c2fc85f70be2 0x31c17682e71016) (w 0x108435542f18006 0x1b6c51c840b0a46 0x1a5459b88dd0dce 0xc240cc82710d26)) (q (w 0x142fb860f034a 0x27c07680030be2 0x291423d4199818e 0x2a6c24587c91586) (w 0x21cc4be853d166e 0x17dc12181991142 0x27c00185f1000a 0x4540884199818e))))))) (q (q (q (q (q (q (w 0x4f437082bd12d6 0xc2424586db0f72 0x207c4078815166e 0x17c400285f70332) (w 0x446063809f0006 0x43429183a91729 0x103437288dd04a6 0x3b41dd83090db6)) (q (w 0x201c413882d166e 0x17e417882010222 0xc2f880050bee 0x2cda086c0c7013e) (w 0x17c42998b990ed2 0xbc408681118006 0x247c3fd84e2821b 0xbc4088810d0896))) (q (q (w 0x196a086c0030bee 0x35427141118896 0x2e1c2e7895281ab 0x43406a84550526) (w 0x25ca06ac0030be2 0x170a06ac0d50a12 0x436307867f0d2e 0x144f2824503c5)) (q (w 0x150c16f830b0be2 0x87c1c0819b059e 0xdfc105820d00a2 0x1a3c3698939124a) (w 0x4d4137810d0d26 0x183c04f83b901da 0x76c1678201018e 0x1f41c282db04fe)))) (q (q (q (w 0x8cc5218b0300ce 0x35400183c30356 0x2dfc098870280a3 0x8cc00183c300a2) (w 0x14615a80d50356 0x2dfc221851f1401 0x16941dd8b00821b 0x28bc00284eb0bf6)) (q (w 0xf9c15185f10a3a 0x27c1dc8309026a 0x1ce41c082ff021a 0x1a4c347891b124a) (w 0x31c307805104d6 0x9fc15a82cf0402 0xe1416d81cb037a 0x19c03e8a35074a))) (q (q (w 0x6ac1198a431606 0x14606a80030786 0x6941f385550a35 0x6f40e5859100a2) (w 0x8cc00182cf05b6 0x8cc16c80d50356 0x6aa001c0d50356 0xc0bb8003054e)) (q (w 0x210430c885a8007 0x178411985e480a3 0xc0288b630bc6 0xc3a9853f18a6) (w 0x5a001c00312de 0x14630780030452 0x19e0ee83470aa5 0xc00b80cf0355))))) (q (q (q (q (w 0x36c0ba40cf8c1e 0x310400982550262 0x29241e18af10116 0x1bc427480710432) (w 0x16541d481bd0196 0x5c11780cf0396 0x25bc0d5860f0006 0x14602883968007)) (q (w 0xe02885090005 0x20e2028c2310771 0xe544c640cf8006 0xb5c157805081ab) (w 0x1460e1810f0452 0xc4538b2110f5 0x29942ff892281b7 0x13dc3b6871d0a9a))) (q (q (w 0x902086c0030686 0x19bc186866d157e 0xd0c3ee81df1806 0x456001875b0e1e) (w 0x4540248b6b01b5 0x159c08683c1076e 0x1534456855d0aca 0x1db43ee871d047a)) (q (w 0x22d443d84f70686 0x17e445385fb09da 0x215444f85f5000a 0xc1008297112a) (w 0x150c27d825e8093 0x2582024c0490b32 0x36c0588385072a 0xc45385fb10f6)))) (q (q (q (w 0x2c4c03a820f039a 0x36e043878f0bf2 0x36c2fa80490009 0x2d9a024c5f9114e) (w 0x36e2268ae9008a 0x20da08ac1910e21 0x304606813187d2 0x66e03a84c48333)) (q (w 0x2aba0d5c00311dd 0x84445141db8006 0xeec2dd892283bf 0x15a449b41e38006) (w 0xdfa106c0030932 0x814508420f96ae 0xc1668a550486 0x87e03e86628423))) (q (q (w 0x61c09a80e30421 0x12108c075030a 0x13d4002423d8b6e 0xabe2cc84fa848b) (w 0x136a167c59907b1 0xc26b42f18006 0xede00185dc872f 0x17621e1c0030bbd)) (q (w 0xc2ed43cf8006 0xf5e2cc83d687b3 0x16021f3c0030b0d 0xc30543e98006) (w 0x104e001858287df 0x136223dc0030c0d 0xc26a448d8006 0x12b60018608891f)))))) (q (q (q (q (q (w 0x1622262c5cd0009 0x166427c44c78006 0x135600185bc89a7 0x234a26bc0031199) (w 0xc46c44d98006 0x137e465800489b7 0x235a085c0030215 0xc4f844e18006)) (q (w 0x13d6001861289d3 0x239227cc0030eb5 0xc3b644fb8006 0x147e0018a648a3b) (w 0x19aa13ac00304e9 0x16645cd45338b32 0xe8e00183a28a7b 0x236a29fc0030c9d))) (q (q (w 0x16642e745418006 0x120e2cc84828a8b 0x237a2a4c0031641 0xc49145558006) (w 0x15960018bfa8ab3 0x19ea2b4c59918b5 0x1664637456b8006 0x160600189368afb)) (q (w 0x1cca2c1c00312c9 0x16645c645858006 0x162600189928b0f 0x26d22c6c0031329) (w 0xc338458f8006 0x16b600189448b23 0x27222b6c0030ad9 0xc26045b78006)))) (q (q (q (w 0x16f600189c08983 0x27322e1c0031395 0x166406845cd8006 0x173e2cc89d881a3) (w 0x27b22ecc00311d1 0x16645a145db8006 0x177e001899e8bbb 0x27da2f0c0031219)) (q (w 0x336c00245e38006 0x17be2cc8a4a8bcb 0x12d2022c0450009 0xc3f844b58006) (w 0xf4e1e980048be3 0x1daa1b5c00306d5 0x166451d45f38006 0x17f60018a548beb))) (q (q (w 0x2c2303cc270009 0xc39440b18006 0x182e0018ae68c13 0x6c2307c0030fe5) (w 0x166456541b18006 0x6be00181ae8c27 0x42230ac00313d5 0x166456d41098006)) (q (w 0x186600187628c2f 0x7d230dcb190009 0xc5c041f58006 0x18ce00189548c4f) (w 0x1fa31fc0031171 0xc064407f8006 0x19260018a828193 0x151a1aac00306a9))))) (q (q (q (q (w 0xc43145478006 0x136001804c8c9f 0xce22a5c0030a95 0x16642cf43398006) (w 0xe600180388b3f 0x13321aec35d0009 0xc04c44cd8006 0x194e0018b468133)) (q (w 0x22f214dc0030535 0xc02546618b32 0x90600182408097 0x122ebc0030bad) (w 0x166414641b38366 0x576001815c851b 0x280a12cc00304b1 0xc13345998006))) (q (q (w 0x1606d80048007 0x151a06dc9ab16cd 0xd460e42678e9a 0xd608380090312) (w 0x62643784f71115 0x170201ac08b0069 0x13dc40f466b845e 0x245c602466d901e)) (q (w 0x1b040d583950da2 0x19425786dd0db2 0x61467c80750112 0x20342fc80c7006a) (w 0x19c608587588cdf 0x13dc24d8d990355 0x4d433bc92b0ceb 0x17e436c895d1b4a)))) (q (q (q (w 0x19bc0a7803502a6 0x19be37784fa806b 0x19de2fc86770db1 0xa9233ccc4d1285) (w 0x4f424d82bd0b12 0x19ee15e85cc8b13 0x7a604481e913c5 0x136233ec05f0cc9)) (q (w 0x9d43dc46858486 0x1a1e0aa8145101e 0x19f60f8867d03d9 0x1a36437842b10f5) (w 0x8bc06581c10ecd 0x17ec0f881ed0ae6 0x7b61568a328197 0x7b41e585570195))) (q (q (w 0x2c441340cb8aae 0x5c27b87f48163 0x4c441341ed900a 0x37c33e41318182) (w 0x143a065c5570196 0x71c51842ad8a4a 0x20b468f880689ef 0x269c6bc450f905e)) (q (w 0x20c430f88288aaf 0x206430f88108ae7 0x7d612181f48cfb 0x312467e89a71285) (w 0x327463d886a8d1f 0x269c3bc469399fa 0x162c25b865307e6 0x63426b44b79022)))))))) (q (q (q (q (q (q (w 0x12dc0a487b90d2b 0x112422888110f32 0x1146210848b0b16 0x207422986950f31) (w 0x201c40882bd1276 0x55c509881f0f72 0x1084245880b0292 0x24ea34cc4b9096f)) (q (w 0x207440f88d10656 0x122c2c5844b0d57 0x130c1b346bb8842 0xd9e0d586f51232) (w 0x17bc51086530ef1 0xd9c40e84530f32 0x204434c83f3002a 0xdc425b880f0d76))) (q (q (w 0x162c3eb881305fa 0x2304210848b026a 0x120c20d83f51016 0xd9e241841b08a2) (w 0x27c1b58485101d 0x122c09a858b06ce 0x201c125881e86cf 0x162c245881d0f72)) (q (w 0x121609e836a88a3 0x112c3cc86951021 0x122c22884b788a6 0x11463dc858b0842) (w 0x1ee4210848b096d 0x130e0c689f2896f 0x108424584b70d55 0x162c21084d6896f)))) (q (q (q (w 0x1a54250881e8d2b 0x2eac48546958f72 0x63c3cc8779134e 0x1a563dc8695031a) (w 0xe142fc8549102d 0x17ec2728075101e 0x61a2a4cbab030a 0x17ec34cc1070bde)) (q (w 0x12dc34a88110a92 0x114622884b78b16 0xf3c251828714ed 0x252c12588d108f6) (w 0x108440487d7057a 0x1d2440e858b0f72 0x128e403853f0eb2 0x110c5678819103e))) (q (q (w 0x12dc225844d015e 0x313a228c80b08a2 0x130c40f454985ee 0x1144408858b0842) (w 0x128412546958f72 0x114c40e881f0d77 0x114440886950f32 0x162c3dc84b7100e)) (q (w 0x303c4ee894288a3 0x63c3cc8779193a 0x283225bc18d08a7 0x1a564058a0b0952) (w 0x77400a8301077d 0x1a1c0a882a51286 0x1f5c4098489026a 0x201c15e8817075e))))) (q (q (q (q (w 0x17dc2fd86950f72 0x202c50583530952 0x18d437a810b0eb2 0x2bd4407840909ea) (w 0x108430781ab0dce 0x114404f881f0b16 0x130c22989f28d0f 0x2bd440786871022)) (q (w 0x6ac37387b90842 0x162c228809f103e 0x250c045801688a7 0x16409a815105ba) (w 0x17dc0c381830bf6 0x130e27a863505bb 0x203c24d8aef06d5 0x1ee422980e30986))) (q (q (w 0x162c228809f103e 0x126c16e880e88a7 0x1ee416b82b511c6 0x9fc27a86350eb2) (w 0x114c40e88d10216 0x38c210858b103e 0x205c0bc881885bb 0x126c40785f7026e)) (q (w 0x201a261c80b11c6 0x1aec03d836b185e 0x1ee421089f30942 0x162c40f810b0eb2) (w 0x114c40e8451013e 0x1a1e2fd880680f7 0x1d642614695857a 0x2bd440786950216)))) (q (q (q (w 0x27c0d586e705ba 0x1ec40887b908a2 0x10842c5881f103a 0x4e405c407b88a6) (w 0x18b429681f7061e 0x1ec3cc82870946 0x1af435888070e2e 0x238c23d84a50bf6)) (q (w 0x20243eb88130d2a 0x13d431a87590f72 0xc8c57a880f11a2 0x1d2440e83cf0c1e) (w 0xecc229894b0216 0x6ac37382dd0812 0x27c210858b103e 0x1254177407b88a2))) (q (q (w 0x3cc266864b08f2 0x2c244de80230166 0x1f5c40983bb15ea 0x113404f810f1012) (w 0x1bd43738a7b06a6 0x238427c873b0356 0x207c4a583cf0a56 0x10842c5810b0e92)) (q (w 0x202c03d81b71032 0xf5a059c45d103a 0x52424481750186 0xd8c1b680b3101e) (w 0x29ec22b8a9b1672 0x1ec405844d08b6 0xbf41b68b0a8167 0x2fa426e8bb68173)))))) (q (q (q (q (w 0x2e417d844307f2 0x291c27281850306 0x1c2061c1490956 0x5d40c080550136) (w 0x4d45aa83c48137 0x8c07180e70136 0x1b9c37a84070812 0xfe404f81ab0776)) (q (w 0x204c17d83db0886 0x1e642c584210fae 0x202c05980c3101e 0x13e2011c07b09ca) (w 0x27c04dcaf50dc6 0x2052079c0e3020e 0x27c1d181db13de 0xbc00b82230bde))) (q (q (w 0xe140c3808b005a 0x2b3c40c86e90ef2 0xfcc07984e50046 0x202c05980c3101e) (w 0x2e4210807b0b16 0x202c52384e50046 0x1aaa011c0b300f6 0x8c24588c108de)) (q (w 0x1ec2c584211016 0xb611585ea8047 0xcb420e40b3835a 0x3ce07e880b1182) (w 0x203a09ccc9d07e5 0x205c1e681e10936 0x42c395875906b2 0x2b3c01183851032)))) (q (q (w 0x162c4058a3d09ca 0x6063dc82fb103e 0x1de40c68bad0f31 0x1ee40c08811031e) (w 0x205c1b583588303 0xb7637d848e8457 0x171c3ac8a7707dd 0x126c270810b0bbe)) (q (w 0x9fc2fd82b5101e 0x1f5c16d8c4105b2 0xf6c40f858b1012 0x207421082071032) (w 0x202c35684e30dd2 0x2eb43cc818d1022 0x187c2310f72 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4464621029225822404656),(1,1585320401255989325),(2,8302003213752079622258),(11,11677450286),(12,1085491219483164866),(13,1012735900393173226457181380626),(16,1598832846787936290),(17,1013429225384730678),(18,6936682921528885657739),(22,11745411217),(24,70729023424464184121835655),(25,571996609616832883499799339150),(26,14429937839),(28,1010189298781438884200841478169),(29,1974506),(32,7822356348138549379217),(34,121510666362994),(36,1116995523670302840),(37,11327920130544305618217787722030965290764719144994),(38,19109822912281631034617064622697758734),(40,117660294979609),(41,129660024460957366941220875),(48,13624287371),(49,118761685377159),(50,12550848575),(51,1630361895557357579),(57,9187564043226247004313),(59,67707778701016043375304728),(61,977381185167450166),(63,463903200903553035),(74,2031799),(75,5050916746418433275954568686534742),(76,2028404387190879880142281521676302),(77,4243161012903638188054),(79,14362787926),(83,96768768565387),(84,8707921675161204768911),(87,123709487775768),(88,65893319844240297764012074),(89,15503581329),(90,12618117938603604238358),(92,544757698065646745701106008216),(93,132506252230801),(96,516155),(97,68010158004614959843221656),(99,183),(100,3569951698200114756318835157188630),(101,1941675),(103,463919145969762326),(104,72544035224150439612629048),(105,126034796605192810220724249),(106,4169428079252425007121),(109,1013430325701976209),(110,8892019777293851410572),(111,1532018),(121,66801084575022792263802934),(122,503638508511097502809358322312611524608034),(125,10268172335),(128,1121528813467689154),(132,4169428079252894523406),(133,3383358),(134,4612203991214985011282),(136,16711950551),(138,45944568216195854193926161),(140,15705333979),(152,14631256127),(155,1085491219952844953),(156,6715321993194193952822),(157,8302007695911230292104),(159,122407096840672632358789126),(165,8117553796212875042955),(166,4612122917624391122976),(174,309521584070549409865490980919),(175,52178486817342868605389232924977979442),(176,114852565094406981922807837),(177,102266796621887),(178,14362001441),(183,995414277253963912),(187,16711950489),(188,37783396492999086156791868),(189,74959156763271189135605788),(191,1013430327178756290),(192,8117490730421841215521),(196,123159932829759),(204,119859251167295),(205,100953940049995807583232080),(207,1819509228529090594),(212,1085496168560664777),(213,3506238),(215,5756032722675941490720),(216,106393515591103980252037152),(217,8302030246898474434674),(219,1085491218274820249),(223,132506856513703),(232,93696215411453014768295958),(237,508963937866727472),(239,9150666053128802877545),(240,1794162),(241,37783396492990838746046526),(242,837765748294303802),(244,15772016779),(246,14631157806),(250,4243233054552609906714),(251,1414190210337841178),(257,614087779435475878840921088039),(259,132506252443793),(262,4612208498112677388350),(263,55497297290311987246705499096362401806),(264,517946396431998991),(265,1053944579802652814),(271,8486322008206566809615),(277,450642214228708992697976143898),(286,1099002567986659442),(287,120404912840821),(288,481935193276989502),(290,129208120270962),(291,11289920813158069854226),(292,12618117929805699014681),(293,37783396492987538264776733),(294,37783101309056310470508573),(296,102816552476818),(297,13208337187767973240879),(298,106663165255814),(299,1117010915222438008),(300,17115838926879030924451627466664099846),(302,968360241749172248),(303,127008761045162),(305,1040455773099180166),(307,579423646274939418348473532442),(310,12322934006825852723217),(313,129665780637790831972638742),(314,940939013525403965817992208413),(315,128657491198027),(316,72544183262030416293904426),(317,100954161428942389410496526),(318,1860045476150861904),(325,12987070831177367224352),(326,9187559534127987425395),(327,12323433926726932578318),(332,8892344074954694213789),(333,563008783401017429),(336,1414163272303001642),(337,1414163272303001626),(338,1414163272302936090),(339,1974425),(340,131956428898385),(341,14429921343),(342,108203325485551235583762470),(343,15705333875),(347,126458670014677),(352,14429659163),(353,7932780074412939157537),(356,109420847483397314911625258),(357,11437814574651831443511),(359,981901281160478835),(362,136904298914000),(366,1855536378965327952),(375,14794739153262386675778),(376,1585320401054597152),(385,247615514129579596624601300998),(386,113643639274792352479641625),(387,14698274955),(391,8117387133336022335521),(392,100957333674372041076719688),(394,4612194984015327617083),(396,117661167575174),(397,1013429227600052344),(399,1121528814205984994),(400,118761685573767),(404,12323397936965328486480),(405,499769),(407,8634040080387332194393),(408,1049465171511795922),(409,4612194957624229470234),(412,20771641885501191638727455731442122786),(414,6863008546769201127487),(415,828759648484114580),(420,1630361895557636173),(422,70730425570687812417355823),(423,119860459298954),(424,128656552321162),(426,247607957346974727824092749850),(428,1925234),(430,968391028141899890),(431,8265127751547974066200),(432,12550791307),(435,8154280620934021668918),(437,4243165518152533000218),(443,8855256894083166822423),(446,183623811153990),(447,183623811153934),(448,183623811121166),(449,183623408467982),(452,127005338452103),(455,846825948315481241548315213846),(459,1585320401323098144),(461,511845826872498371281026572955744370704401),(465,4243215057748501389374),(474,539796867865386201510201081885),(475,1693419988130136120),(476,963865988104913040),(479,2332724718724998253256490438705158),(481,1693419987324829752),(482,12765664862997775466522),(483,465561775529117575924051373723523234676770),(485,128657491705971),(486,114861530230040104836759632),(487,1693419988130267224),(489,118761685409906),(490,995415378779332754),(492,1693419988130267192),(494,1053921484755820559),(496,104580385368306145383096346),(499,1657386792527724592),(500,1657386792527921232),(501,981886983818297482),(502,13909362977973501091862),(503,1711436585126035516),(504,1121515618656944322),(505,819741454247182390),(511,1908920),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(519,123160135155913),(521,1657386792527921200),(522,12483526801),(546,12987070831177098764368),(547,8634112156672665083962),(551,1044962122311344342),(561,1117015867454570648),(562,9150598488137800417432),(563,1441945),(564,1080987620124197008),(566,61),(567,1121520016233611421),(570,136905574064281),(571,6125842350033990642884360758747174),(572,1558296054712647754),(573,1711436585663037500),(574,1558296054712582170),(575,1558295504352788506),(576,145657470238023674397888280710453490106374),(577,121510196109427),(578,34760011924705550338056221),(579,4868357715826667050696222863384602),(582,1585320401323032608),(583,1585320401323098192),(591,940945655644488538823070539856),(598,1711436585662906428),(599,14429937811),(602,463901001343385614),(603,8080493612746903134237),(604,123160135155868),(605,118209245290641),(607,4612208489316584243260),(608,106394622413788640529014816),(610,136905641074802),(611,1657386792259289136),(612,13356005721448724906026),(614,11419263973348417458889449369625332929120574783494),(617,15436898419),(618,13872496542212319518776),(619,436899747295903776),(620,279253966913945622),(621,4464503913093844582425),(622,537329150581973754093730144399),(623,1058473471284658290),(624,544999332492329016),(628,931039717331005828323848421448),(631,194620672491619),(632,194621209362531),(633,194621209395299),(634,3539006),(635,128658498338991),(636,3440702),(637,3407934),(644,2040049),(645,9150638968851158327395),(647,7261682063565781206096727329161263),(648,594277717488507509180875276428),(651,8855274888140710928435),(654,3473470),(655,481935743771099198),(659,156548666258980209387730866219538066784262),(660,8265123232005697019962),(663,1621361843598311496),(664,7302553858654636807934968194465862),(665,136903225057395),(666,1085496168560730313),(667,16175128784),(668,16617195862012337758505639367315480582),(670,981902930294153331),(671,3383355),(672,436897547735777312),(674,16443408499),(675,70730425021196976469295130),(676,1117015867454496920),(677,32342566095817770724089870),(682,4243233078742872473638),(683,8265109705263225643104),(684,522480785270915134),(690,1657386792259026961),(692,648584874647511056),(693,436899746759032864),(694,517249969260297448407461202620828797698114),(695,13429788193594314162220),(697,72543814155940685725253664),(698,103371643899063401802555474),(702,16711999603),(704,563013732344234046),(705,32989308665882),(706,409868252719071246),(707,16443449459),(708,940939013525403961419945697309),(709,12214329398),(710,481918149437308975),(711,279249568330498086),(712,206716307021912),(713,6125881982250684735367682497757198),(716,2744382),(717,11585037196439035723823),(719,1666451723256750181),(721,8633760840166997958711),(723,12987070839973862924320),(724,1013428676837523613),(725,95667579125894),(726,463901001410535438),(727,1117015867252736089),(728,16175046861),(729,7896044216647773003834),(730,123709555286161),(731,32989308600346),(734,4243233078744013266991),(735,111829881547431942942285874),(736,16175153328),(737,106394622792095407274688544),(740,13724918087124272185396),(741,1053944579198673062),(742,517946946456313882),(743,74962255771237925121409080),(747,7708226811039945284971416212938800),(748,508963936658645009),(749,106394622693016218626695200),(750,916150591327488634579128811570),(751,544992735422562360),(752,14020088505352482938909),(753,72541305245629223711473726),(754,9150602993386829267058),(759,981902925864427635),(760,414381199000584218),(761,747786514375157185341655736334),(762,9187491977384731017331),(766,517946396431958042),(770,1121528814071767266),(771,1058473471284396146),(772,3948067152569081397310),(773,12987052816778924843040),(774,8633733831765856927850),(776,37783101309053012002709530),(777,981904029939548275),(778,522480784197009458),(779,7505085835300621971024521898885170),(780,74962255937862865265344544),(781,14832820338),(782,4464548965584940433470),(783,508960090112901152),(784,14351864145614343323654),(785,136903225057464),(786,1747451634491162658),(787,14020088509751939129436),(788,14942159955973048975366),(789,15089733908562725388294),(791,16712106200),(792,129204361674891),(793,4464634531777159290905),(794,3547451),(795,123314123386405015691821122),(796,1769969632628015138),(797,1787984031137497122),(798,3350797),(799,1010265462141132823407404531744),(800,15101198425),(801,309521584144435491191459954722),(803,3318037),(804,481918149437284378),(807,871584749544235018415329902624),(808,963870386017124486),(809,436897546527514641),(810,1433745),(813,2040024),(814,16711549081),(815,3187043),(816,69823768112991732306780275),(817,8486322008206566809616),(818,11745312907),(819,136905372786883),(820,11812593834),(821,16175153327),(822,119858981756982),(823,2842686),(824,3121214),(825,1247046469598402444111371694857565554346160134192789567782743683244104),(826,563008783400542234),(827,56522669137823859069919258),(828,968354193495605302),(829,4612203964823819755546),(830,72543814137926287215738912),(831,3547439),(833,3186995),(834,4243030392569445408790),(835,120408737529910),(836,3285347),(837,3318087),(838,9150593986729276547159),(839,968373985980063798),(840,1080992568462647392),(841,819741454113054774),(843,3547447),(844,119861196939379),(846,118209782194321),(847,96768768688273),(848,13355929156955450859567),(849,1121520015293784209),(850,109412398870107955571154991),(851,13872496542762679066649),(852,1080983763846643793),(854,1121520017038917777),(855,124804368777350),(856,14942313105852063088706),(857,13577366650333239771233),(858,80273610948643),(859,80273610948709),(860,1035908187906162790),(861,37783396492990287043846173),(864,1080944184179867760),(865,702641815480746012),(866,132505110978665),(867,1116972981198831736),(868,4612194984013112664081),(869,121510666248348),(871,136904633532432),(872,3514703),(874,3187027),(876,1053922586415644778),(877,9187564039927443767453),(878,657604719695413264),(879,3383639),(881,3449175),(883,3514711),(886,13356005721448725102683),(887,3416411),(890,3514715),(892,118210050629785),(895,648596970684858415),(896,9150404798711757217846),(898,4612122917624927993888),(899,122408203798455938494070850),(900,222109000089699),(903,3449191),(905,921139219441970303187357958226),(906,916177787583101432530488442964),(908,1040450275608019079),(909,3416427),(910,3481963),(911,4612194984016132833342),(915,123708548259985),(918,13355827335),(919,247615514129579597174290006026),(920,3481969),(922,103365838463119),(923,100954161428872561898864654),(924,3416435),(925,3449203),(926,118761684885575),(929,14497112150),(930,14698127510),(933,1085496167889502393),(934,123159933321309),(935,8855473083357954695207),(938,1433753),(939,117570471080877648846643206),(942,107212048482320),(944,1753174),(946,508960090381549630),(947,132506856521904),(951,12618009843415447429145),(952,8855446057364291846193),(955,12765664863547799822362),(959,931005871429744064899861381174),(1002,8302030247998388715677),(1014,1540347076943732758),(1022,16711917781),(1023,104580053358461655569883162),(1025,37783396492986988307603485),(1042,1080966171660525626),(1072,916150590515426508145647042576),(1117,12322934004627232448586),(1120,121510599205058),(1121,118207634554904),(1122,9150621011629736509529),(1123,9150666047626010296409),(1124,3449209),(1127,13872496542763753201752),(1128,4612231017210124419128),(1130,1121523865061097589),(1134,3481959),(1137,14020088512500852293692),(1139,12618090917005437362198),(1141,11142112670088899674129),(1142,91277847448039477437923375),(1144,8855419025868775497821),(1147,183624683593798),(1148,1040450275608043655),(1149,11142315338119512449038),(1150,14020088512500382261301),(1153,37783396411922196894187582),(1154,1932092624492707862),(1155,1013428126678753425),(1156,14429659278),(1157,14429667481),(1159,84672663699510),(1160,963850593868234838),(1161,657604169671082030),(1163,1504261105521393678),(1164,3514721),(1166,12483674283),(1168,3449143),(1171,981864992377716826),(1172,100953939833753197487767566),(1173,80273610948732),(1174,1008886590141939808),(1175,837749804301860922),(1176,837755852756664378),(1177,12483756188),(1181,4612231017210392854588),(1182,65893172220737666826027040),(1184,1117012562409168989),(1185,819735405792378934),(1189,9150404784419448447030),(1190,1558304301117038618),(1191,9150548930945954291766),(1192,3416445),(1195,14315123807345938333762),(1196,10336018579),(1197,12550611091),(1198,102814740168794),(1199,14430003350),(1201,1433657),(1203,120409007005871),(1206,106394622792077815088644128),(1208,4612194984013313998865),(1210,113648177664781276815433782),(1211,14429839495),(1213,8486484121853924925523),(1215,15503745190),(1216,13208413754460270542886),(1218,233104854622267),(1219,1932092074401251350),(1220,8634112177563386011744),(1223,123709689503900),(1224,16108069073),(1227,69518621698681120282239015),(1228,132506856136880),(1229,8486484158686758821927),(1230,13208332681419566800943),(1233,4612194984014522073136),(1234,309521584107519482296520900664),(1235,14429593735),(1236,2028448957264014187361744988487686),(1238,264949393987766175309473398790),(1239,131951059804241),(1243,91277847263391892178780174),(1244,4612231017211466842174),(1245,15100256345),(1246,13651153631026661179442),(1249,132503634903196),(1250,9150639005139001606187),(1251,8043618171440365453455),(1255,8855274904080005603375),(1256,32040297805993101930889250),(1257,13208332681418425950255),(1258,4464621029226359275576),(1259,164715443065075300034506961113726002151441),(1261,13651108582383788974135),(1262,14698029195),(1264,103371644061172647422779414),(1265,11745443982),(1268,111829918476942290041921591),(1271,127006881923177),(1274,1085495067505197165),(1276,14020088508102268911676),(1277,13577366650333239574576),(1279,470970902724739800522338860973214102921222),(1280,8486515705333084250312),(1283,1013429227600052418),(1284,1053928081825964123),(1285,1121520016837673154),(1287,16175153384),(1289,1013431426891710658),(1290,120958829699220),(1292,32342123342433154566053902),(1293,136903694680169),(1294,8486340029207381065789),(1295,12765583798204147130397),(1297,114358941221003),(1298,247607957310063223078939344902),(1299,128104917229738),(1300,127008090284167),(1301,1117015867454570701),(1302,6899902032168579448978),(1305,188),(1306,1085491219483205826),(1307,10335953035),(1310,15101264077),(1311,1117016417008984216),(1315,15101296841),(1318,12550643847),(1320,4612194984015662923824),(1321,12987016787981905428497),(1323,9150269686871960772624),(1324,119311374540934),(1325,1044962122311319761),(1326,123709823754385),(1329,1585329197751664672),(1331,4612122917624525439038),(1332,247615514018863101733507317766),(1333,11437499272096421175334),(1334,1121520016703504534),(1336,16175169768),(1337,13356005721448725102666),(1338,1121528813870252208),(1339,2535600816102142132265419658395682),(1341,1013429226861772953),(1343,13577366650333239771216),(1344,12765709902292852490266),(1347,14698127502),(1348,1585329197751697440),(1350,1657386792527921249),(1351,1585333595798052896),(1354,36574249186331140179812377),(1356,15100223569),(1357,1013431425616593053),(1358,12550865053),(1359,15503581354),(1364,1035946675981140168),(1365,5608458770086332391440),(1366,981863890114289680),(1369,136904701575321),(1370,1441849),(1372,8855446079355061403737),(1373,12349464721),(1374,72543814282076662012780625),(1376,13208413754460270772294),(1377,8486484144393913065499),(1378,136904701657304),(1380,6715258910908740976686),(1382,8264843959346414444571),(1383,1085491220020101314),(1384,15503999174),(1385,1504264402646474766),(1388,12618009843414642122777),(1390,7261716727097430492021553269448794),(1391,132506856145071),(1392,1163291),(1394,15101198429),(1397,15101239504),(1398,8634062595088545005674),(1399,1228827),(1401,1228939),(1402,12618090910408166268950),(1404,1053962719596781674),(1406,12322888959833724542993),(1407,7896026202252887867535),(1410,221199),(1411,86321931640974),(1412,12618090910408166268998),(1413,8117522241875204046988),(1414,15101263953),(1416,15503999047),(1417,1531967),(1419,2028456387322249135360833805762570),(1421,120956816359563),(1422,118761685926041),(1425,123708816728209),(1427,8633913992245169733770),(1428,93694961032858202682998803),(1429,127006881423399),(1430,127000640020519),(1431,2028466291749516060051783729364998),(1432,8634112154473641828406),(1433,981886983818403975),(1434,1228815),(1436,1013424278791012509),(1438,235850210787342),(1439,10066550799),(1440,1013426478418247825),(1442,2039869),(1444,13577366650333038387277),(1445,14698127495),(1446,1892547),(1448,127008761127078),(1449,61147023406922231373257586619848196130),(1452,1666466560019808338),(1453,16712007896),(1457,16712081624),(1459,1013430875457790097),(1462,1163287),(1464,309519165997517732023196090402),(1465,15200662114420969373776),(1466,1261591),(1467,221207),(1469,1657393389933232205),(1471,1085491220020125890),(1475,2039984),(1476,16174776465),(1479,1612345298024849446),(1481,12619077197077225750535),(1483,16174743697),(1487,66498705311953524133896332),(1489,1261583),(1490,12550643854),(1491,1630361895557619754),(1492,299615645461891783584133873686),(1494,1253521),(1499,66498447057536491931697290),(1500,108203325485551235583762519),(1501,100063209406518),(1502,777501306706093033125370069039),(1503,8855401009271242760281),(1505,995412625906122888),(1506,15975159617400802197518),(1508,14698602643),(1509,8265109701964690702432),(1510,873796744135131270),(1511,8633913992245169840270),(1519,981902926401323098),(1521,14429569159),(1522,1040455773099180175),(1523,100615448510550),(1524,963870386017198219),(1526,8486511180284925698087),(1528,11585118260682304167978),(1529,14497276099),(1532,1504258906229702670),(1536,1504264404458881038),(1539,14429667463),(1540,11745280135),(1541,11745304711),(1543,14698094739),(1544,1062978720112394410),(1553,9150593984536695742522),(1556,101716638163114),(1558,123159598211216),(1560,85768417288283),(1561,1008891537675518010),(1563,14698340499),(1565,128655344214191),(1566,9150287705671201398812),(1568,12483690652),(1569,34458149445222360280301602),(1570,1504261105521393734),(1572,14429692051),(1573,96217066496016),(1574,968374534997622918),(1580,119857237205085),(1584,13355929156955920621615),(1585,136904701657263),(1586,1013429777423040668),(1587,1035927975692394550),(1588,111829881506892948957519927),(1590,9150422813659485626426),(1592,14429839423),(1596,1117015863091470423),(1597,84122774093878),(1602,15101264025),(1603,8634085150470546735193),(1605,136905372811440),(1608,4427691503485559865415),(1609,136901748301977),(1610,1080963972637270070),(1611,1013428127618662594),(1612,8302030249098034733250),(1614,10268844167),(1615,12322888965331752443921),(1616,120408737923126),(1617,16174940336),(1618,1121520016233693378),(1620,126452159406151),(1621,129208119943343),(1622,12282208403),(1625,10537255051),(1626,11745337483),(1627,11745280145),(1631,11437499272096421175318),(1635,837748699420811279),(1636,1008926170479853643),(1639,8633913996085943459883),(1640,118211593576471),(1641,47153494062834282639663137),(1642,702645114417979425),(1643,9150620988537844391975),(1648,12215238719),(1649,8634112112688173015079),(1650,747786514375139103323181146126),(1651,109412398870107956040917039),(1652,12617900177),(1654,122408351372412926619615298),(1657,4612231018310575874092),(1658,123617129618052973334986786),(1659,10537345171),(1660,11745312913),(1661,106390084321065885076029457),(1662,10537279627),(1663,963229180482502800010052812884),(1667,1013428676434567313),(1668,1013416579323601041),(1674,2039983),(1675,1053962166686457949),(1680,827000166606372321211361738799),(1681,108203325476538537428312111),(1686,8855491099955487432747),(1687,56825306493164631308247183),(1688,6862873421734660751393),(1689,1080990361923018823),(1690,9150422813660022513722),(1694,1116978477548707933),(1695,2039953),(1696,963853891463290969),(1699,981863889644150799),(1700,8043465042452072341537),(1701,8855139800492855271457),(1707,132506856513712),(1708,16175153383),(1709,14564253847),(1711,8486466127797655748697),(1712,11142315338119512449051),(1713,1532061),(1717,91278068826982759924899854),(1725,74962256266689966742110352),(1727,9150548933144977547322),(1729,8117553796209653702795),(1732,1013424279059447961),(1733,1085491220019953817),(1735,4237634337359761803772718864011480146561564706),(1738,15975362285431414972430),(1739,118207567044691),(1741,1414234198319259698),(1742,9150666047630171045977),(1744,12322934004627232448526),(1746,102814740168732),(1747,1080966725309087856),(1749,9150292205975515480184),(1750,203417369329699),(1752,8486470633048497086598),(1754,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e644088a7b09c5 0xc3c3bc818b031e 0x6060c087b91016 0x60440884b70971) (w 0xa44099430f8f72 0xff423380a10647 0x1c9c6c48a7b05fa 0x4a405540a19016)) (q (w 0xdc451e823105b6 0xc3c0c080a106d2 0x4f41ac84868143 0x8b402887eb100e) (w 0x203c3cc848b046a 0x12a451e8023008a 0x1ee418780a10302 0x8c0228a3f170e))) (q (q (w 0xc3c0c084a9147a 0x190c1f740518142 0x2dcc27087590a56 0x24ec0d9894f0216) (w 0x2bac1c283a91032 0x202c40487d7097a 0x604245881f0b16 0xad413f8051061e)) (q (w 0x2845c3881d05b2 0xe9c02040a185b6 0x202c0508a13094e 0x8c4028830f0302) (w 0x162c33a822a8083 0x4d4484809f0916 0x31ec0aa880f103e 0x1de40c58799030e)))) (q (q (q (w 0x1ee40c081850082 0x1024397840a80a3 0x10c04485ab01c6 0x10e3eb8813000e) (w 0x4d4245894d1775 0x1bd40218c7b0306 0x203c04f81ab0dce 0x12a42108023089a)) (q (w 0x202c6c484e706a6 0x1de40c587990b16 0x1ee40c0830f0082 0x2304642404380a2) (w 0x1de40c587990086 0x1ee40c0880b0082 0x31ec0954041861e 0x10409c81848087))) (q (q (w 0x20c042894280a3 0x10a094c0d90143 0x14409480510106 0x2562094c2910082) (w 0xf402080a107e6 0x10a01ec0510252 0x1042338b1b038a 0xcdc19140438522)) (q (w 0x230401e83ad00a3 0x4a602183691016 0x4a40db80510755 0x202c460803d0082) (w 0x3622028c04306d2 0x15f426f41298966 0x1b2452c8815102e 0x2064099881d0212))))) (q (q (q (q (w 0x8cc0e381c50c3a 0xb141488467100e 0x242c03a805502e6 0x51465987eb121e) (w 0x207c2c58007196a 0x4a440883930916 0x202c020804300a2 0x117a099c03d0ef2)) (q (w 0x2f0c14a8367008a 0x9c207812b025a 0x250c0c181870e8a 0x4a467b813318f6) (w 0x104405804300a2 0x240c38c809e8087 0xaa40008811102a 0x8cc40e84e31032))) (q (q (w 0xb6414a8127043a 0x250c01e858b05ae 0x10c0b4816701b2 0x1d14407881f0306) (w 0x203a028c04118f6 0x2acc2fb894b097e 0x1b2440a881706b2 0x8cc40888190212)) (q (w 0xb6c15a84e3100e 0x48416b816f153a 0x60c487811f0246 0x32d40a287eb00fa) (w 0x10440f858b00a2 0xf6021803d0ef2 0x1faa021c80b1671 0xd6405988170d4a)))) (q (q (q (w 0xb6c407880712ea 0xf440f80c3142a 0x20645a083f90046 0x1c7408587490752) (w 0x241c351858b0a3a 0x10a028c0411016 0x8c40208051148e 0x36606f880680a3)) (q (w 0x8c405581711465 0x14454d88c10676 0xfba028c0411016 0x42c27086430eb2) (w 0xfd418e80191032 0x1f5c2458a9b0966 0x207c2c5880b1012 0x6640e84210082))) (q (q (w 0xf343bf8607102d 0x1d643a4872b103e 0x2ac53888188157 0x108440f83ef0aba) (w 0x1d6427283850046 0x1fac1ac8cce823f 0x4d415281cd042a 0x13d458d8635176e)) (q (w 0x162c1cf8acf07f2 0xb1440381bd0046 0x9fc5c3801909ca 0x10416c82b505b6) (w 0x23f44eb41219016 0x205c2af8a7f13f6 0x126424a877f0c0e 0x1cac3a48759023e)))))) (q (q (q (q (q (w 0x108440487d71026 0x104061880f0046 0xe1440e881f1016 0x2064085803d09ca) (w 0x2e1c40380190242 0xb1413f81bd0396 0x162c16c82db056a 0x207a00cc0410ef2)) (q (w 0x201c3f58bbb0d92 0x8c51982c50452 0x6411988190082 0x16a200cc0510ef2) (w 0xd6427380518a66 0x47e02080191016 0x162c08f8971102d 0x341c3bc821d103e))) (q (q (w 0x47e00c880b0082 0x138c08f86db1031 0x47e00c80411016 0x24ec11480450771) (w 0x12ac51982b502da 0x341c271881d0916 0x207c2c5880b023e 0x47e00c803d0082)) (q (w 0x1144a7810b0155 0xb6c49d827f037a 0xe1419a82d9056a 0x139c2458a9b0956) (w 0x207c2c5880b09c6 0x6440e803d0082 0xa6427140ab823e 0x2aa090c0411016)))) (q (q (q (w 0x47c0908819170e 0x8844fd40198032 0x205c1f78d8f09a2 0x1c74303852b0c86) (w 0x177c270872b0eb2 0x1fac085851d11a2 0x1f5c4ea88150166 0x16bc40f858b1012)) (q (w 0x9fc15a881d0d1e 0x201c16d81cb037a 0x8c469f8a33058a 0x6440881910ef2) (w 0x2ae020803d0f32 0x20541c28903078d 0x17144cc86070b2a 0x6ac27086d10dce))) (q (q (w 0x207c2c588090fae 0x207434785af013e 0x2ac40c81bd04fe 0x8c469f82db0396) (w 0x204402081910ef2 0x234401e87990032 0xb6c2d7881d04fe 0x1de4118868f1a7e)) (q (w 0x162c00c88110322 0xf43cc8041103e 0x2e940a384dc8033 0x202c6838b4107f2) (w 0x20542928b72807b 0x1062c5810b103a 0x1bb417f84eb15a1 0x78440740ab8482))))) (q (q (q (q (w 0xd6440b80ab023f 0x207c4c2871d0082 0x201c40c80230b16 0x253c1c283a9007a) (w 0x341c48386a31a12 0x2cfc23e403d9016 0x38c0758a690706 0xc2406783b1077a)) (q (w 0x1e643eb88130aea 0x6ac37a86e70da2 0x2062055c8150b16 0x253c05583150352) (w 0x207c1ac8817013e 0x119418e84ab101e 0x8c01e84e50916 0x342448386a31a0e))) (q (q (w 0x341c01180d91016 0x5042c1403d9016 0x19143418621048e 0x46c2e3803701ae) (w 0x20243eb84e1023a 0xde085864d0032 0x2d4c1cd857b0bad 0xb6c10e82331032)) (q (w 0x1f5c01b827f050e 0x1d24395815b1012 0x46a01bc10b0eb2 0x67c13f864701ae) (w 0xad415c82bb05ae 0x10241d883bd006e 0x643eb88130136 0x1b9c085864d02b6)))) (q (q (q (w 0x8c1ac40378356 0x14d4633809e8157 0x139459c88190faa 0x24a41c18385072a) (w 0x205c1a181ab0da2 0x202c40780ab0b16 0x202c061803d0ef2 0x2ac01883f281af)) (q (w 0x61c0c28cb3174a 0x35c03a807d0fd6 0xda018c03d0ef2 0xfcc083809f129e) (w 0x201c0c3818501c6 0x1de42c58075174a 0x12ac407881d007a 0xde3cc84e3103e))) (q (q (w 0x137c20480e70999 0xc2c08480410606 0x1f5c409809f129e 0xdfc37387991012) (w 0x162c0d586d10702 0x10429e80448083 0x162c0d586d11252 0xcb41c2803d0ef2)) (q (w 0x12ac4078335063a 0x12c451a8819103e 0x139c40584e31536 0x137c40a4037806e) (w 0x250a020c9290212 0x302c65a80ab960e 0x35e03a807d0fd6 0xdac4de80b70999))))))) (q (q (q (q (q (q (w 0x424020830b0776 0x27c06b837f0702 0xdc368873b01e6 0x203c40c81ab09f2) (w 0xcb451a831d066a 0x2a6c25584b1070a 0x138c273881f0916 0x202c40487d71026)) (q (w 0x207401e87790b16 0x1061ac8928806f 0x78440781ab0da2 0x116c021838501ae) (w 0x162c01b80230062 0x102a018c03d0ef2 0x61c0718409165e 0x1b9c020807500f2))) (q (q (w 0x1f5c40981ab0da2 0x27c1f980150b16 0x23041a9836d1616 0x11742258a0b08aa) (w 0xe1401e87790842 0x784407803108de 0x9f43ac40379016 0xe141ac88170c4e)) (q (w 0x784407881f0916 0x179c2dc86db1032 0x11bc2718a9b066a 0xde01880371016) (w 0x11bc01b802300a1 0x131a018c80b0062 0x12ac02240379436 0x20a4294856a807b)))) (q (q (q (w 0x10e46e851c8083 0x2202028c07d0b59 0xeec30a407991da 0x35e566886e816f) (w 0x3663e8813d10f5 0x20a2073c09111f5 0xb0c49640eb9a62 0x2f2a079cbe3030e)) (q (w 0x62c3d141098206 0x136208dc7810f86 0x72416d411d84fe 0x61402b82310146) (w 0x47416d41218106 0x47606082430462 0x269c4ee8bc91259 0x1eec0c7877a8247))) (q (q (w 0x4a62268b1c824f 0x1ac4096c71709d1 0x127446483cf064e 0x135c27c854106b6) (w 0x1414302881d1296 0x108400c88091026 0xabc40c80231022 0x641c285408267)) (q (w 0x4e601188110842 0xc2429885f71661 0x13e43878813102a 0x15041c68391013e) (w 0x8c40884210032 0x5b611a8a7482d3 0xfc42e9813902d2 0x2064382880f1016))))) (q (q (q (q (w 0x1c5c1c987790722 0x2024409838d0d62 0x150426b835b093a 0x8c40884210032) (w 0x96c1444139903e 0x1a6c38b84e902f2 0x23441e783270d62 0x2024409849d1296)) (q (w 0xd6c01188110842 0x3043434169903a 0x19b4382881e82df 0x108440780231022) (w 0x1a4c3bc41718032 0x8c40885410726 0x60603d80190842 0x2d2c2088d830cf1))) (q (q (w 0x118c6248a870306 0x4e424581490302 0x1ec00c842109ae 0x5bc0b880231022) (w 0x13b40b4413982e2 0x1b5c38a8549021e 0x23241e7832705de 0xd4c4098541103a)) (q (w 0x127427c873b1012 0x2044382894b09ae 0x28ac20080190842 0x203c65080230272) (w 0x10842a480fb0e0a 0x4e401188110032 0x187a07dc81f0fd6 0x8c40884210032)))) (q (q (q (w 0x17dc0998b3082d3 0x8c4088705101e 0x5a400c8421103e 0x4cc339881482df) (w 0x1c3c07d85d3102e 0x13ec38d84f90e76 0x1b5c676871702de 0x1c140b4838d05de)) (q (w 0x135c24e88130a82 0x8c40880190842 0x202409c8353103e 0xd2c2b8837281f7) (w 0xe4c3bc806f01f6 0x122c1c281691032 0x1c1426b8541101e 0x204403d80190842))) (q (q (w 0x3ee40f81390046 0x19b4099c5fb02c5 0xe4c2a040fb81f6 0x5be4bb80fa82d3) (w 0x5bc65a8c490cf1 0x2aa0b7c0fb00f6 0x150465a8c0b1592 0x64210816f08c2)) (q (w 0xbdc011881100f6 0x162c100813905f6 0x62413c402381f6 0x3ee166866c8157) (w 0x1ecc45a8a95106d 0x6433e4139903e 0x21ec14288d082df 0x5c6076809b10fa)))))) (q (q (q (q (q (w 0x16ec46882650c29 0x1ecc3d883bb0136 0x32fa0c0c7990f46 0x626408882901da) (w 0x57a0d4c73b09f1 0xfc095415f8486 0x20a42d98572807f 0x7265558782838b)) (q (w 0x2222115c3bb0edd 0xd0c36c42319282 0x4d40a7895d078a 0x6d401942478cde) (w 0xd8415782470016 0x61c0638065013e 0x98a019c5f9030a 0x32ac0d681b5855e))) (q (q (w 0xaba019c0330116 0x17ec0f641ad8bf2 0x792019c033048f 0x554497425b981e) (w 0x126c3bb427982a2 0xdac300861484fb 0xa1e12183bb0b9a 0x57a144c67113f1)) (q (w 0xb620afc27f056a 0x1d448442a5858a 0xc3e4c381aa8573 0x203c3dc849314a5) (w 0xc8e40888190ef2 0x112193c2431379 0x15c453842cf859e 0xcd60e582331332)))) (q (q (q (w 0x163c27a821f1789 0x6449e8810843f 0x60607d818102e2 0xbec17b8a9b159d) (w 0x19fc47542f785e6 0x5c3c181d909ea 0x220c10e822f046a 0x74217dc8290182)) (q (w 0x4d432441d181da 0x30ec16d4337856a 0xbee17d85c08677 0x1e940f08189013d) (w 0x24b46648c0f1792 0x2240458087051e 0x24840d586d100ea 0x20a4060888309f2))) (q (q (w 0x29c0f882168313 0x1e0c4b8888a814f 0x2214053821d045a 0x220c41482fb0182) (w 0x55c133886e814f 0x4d40638065028e 0x6260c48884842f 0x31c10b82fb014e)) (q (w 0x31c17d8188814f 0xa3c2fd8cc88313 0x19ac0d588850da2 0x1d4043818900ca) (w 0x29c0c280c71106 0xad42eb40a792c6 0x9fc16d82d7043a 0xdd4078840a8313))))) (q (q (q (q (w 0xe342f8847d0606 0x6ac37a86e709a2 0x83e1078380842f 0x276a133c5431ab1) (w 0x2122147c2e305ca 0xa3a171c26706b2 0x30417181a98352 0xb8e2fc8820851f)) (q (w 0x99e1338849051e 0x6a617181a906b1 0x10e0d280430a25 0x6a60d480c105c5) (w 0xb34021428f8cd6 0x99c422828f0fde 0x2162021c2e505be 0x984032426794e6))) (q (q (w 0x99a147c0c11042 0x6a4424851d0e3a 0x10c42682e505c2 0x31c4044043851e) (w 0x6b406f40438086 0x41c081892a8353 0x31244d38daa835b 0xa3e2278ac484cf)) (q (w 0x1aa2166ca5d140d 0xb7e26b85410926 0xb86117896705b5 0xb6c09885f71331) (w 0x4c60638065045e 0x338207dc0fb03d9 0x4ca098c0c70262 0x7b601a8133818e)))) (q (q (q (w 0x31c4848c0f0679 0x8b42b2877a85c7 0x4c40608831043a 0xf643a8873105b6) (w 0x20d42dd8525050a 0x31c40381311062 0xb96060882d0f36 0xbe41e483f71551)) (q (w 0x13dc2f442f98a8a 0x4cc63182ab05f2 0xbe62fb82af03da 0xc4c414842102fd) (w 0x232428c86a7076e 0x11ec4d2875f0a46 0x20d417285bb050a 0x20bc157855f05f2))) (q (q (w 0x4c441882b50bee 0xaac41180c7100e 0x4cc171879b106e 0xaac16b80c103da) (w 0x31c63881628267 0x5fc01a80fa82ff 0x58a07dc0c70266 0x4ce16d80c70452)) (q (w 0x20b436f8b110491 0x35fc1828ba90e92 0x20dc0988831106a 0x3ec04f879b01da) (w 0x4cc13f80c7100e 0x4cc14982af0182 0x3ee06381990bee 0x3ec12d8c0b04f1)))))))) (q (q (q (q (q (q (q (w 0x31c06081630332 0x662032c0c700ca 0x2c4c03280c703c2 0x30601a824680cb) (w 0x26a207dc0650b31 0x11e423f804711ee 0x10bc2128a690b0a 0x11e03280430776)) (q (w 0xe0c23f87570dd5 0x4c60218a690882 0x65c0ce8b8f0fc5 0x58e03281aa8267) (w 0x42a0bfc06509e9 0x1942a0419980ca 0x91e0218b1683db 0x136212dc06514cd))) (q (q (w 0x9a420642ab80ca 0x194a134c0650aaa 0xb8e3d688851572 0xb4e10a8d9b05a5) (w 0x60c071896309b1 0x30dc40c824302a2 0x1940f085fb1062 0xbe6046818485cb)) (q (w 0x6843a785f70369 0x60c5e480e304e2 0x13e449081510012 0x20c461b88190486) (w 0xb9400b81e10bf6 0x1b44107415180ca 0x2cd40dac0650356 0x1394226838510ce)))) (q (q (q (w 0x23c424b888509c6 0x22443f380ad0916 0x1f340a880f710ee 0x228a172c9590286) (w 0x6ac37a894d06b2 0x21dc0948867090a 0x369c41880cd026a 0x50c3e681510012)) (q (w 0x4a603282e512b2 0x10846ce8295025d 0xc16032836a825f 0xb7c085821705b9) (w 0x22443f38401025e 0x22143e6813510ee 0x1b4439b412f80ca 0x107c1ac81ab05fe))) (q (q (w 0x1940a880cd10ee 0x173415e88ae85bb 0x1d4097886705ba 0x2fc09a80f7030e) (w 0x5440048da71062 0x20644ac81430f9a 0x4a444282e5018e 0x23c46a583968253)) (q (w 0xb764428ab9025f 0x2a042db81ff0add 0x29a40a086a10e4a 0x91c4518d2d0d62) (w 0xd641d883010616 0x1dbc56c8af50006 0x22443f388851572 0x42c37d82970f5a))))) (q (q (q (q (w 0x1c740d586f50dce 0x98443383770a3a 0x34ca001c0650086 0xf0c0e882ff1656) (w 0x22b421882850492 0x33e400b80030d46 0x50c3d680ad0022 0x13d434b810b0e92)) (q (w 0x54443b81ab0dce 0x1940948c4910ce 0x50603282e28007 0x255c0ee865f0591) (w 0x6d4451838b048e 0x33c18083b106b2 0x1f9c57a840b0812 0x1c740d586e71122))) (q (q (w 0x19402188770a3a 0x6d41c2846e83bb 0x7742188427115a 0x1e2c0a0818500ea) (w 0x312443383770006 0x22443f380ad0022 0x54443b81290f5a 0x2062001c2610286)) (q (w 0x287a001c003195a 0x221416e812f1b2e 0x112097c7cd10ee 0xa141c284e50b9e) (w 0x108417f88ad0702 0x19420d841f14da 0x60c1f580cd00ea 0x3408181ab0da2)))) (q (q (q (w 0xc14b81290f5a 0x194063881902a2 0x139c1c281b48283 0x1e2c0ee8421084e) (w 0x1d404c8017010e 0x504433837707d6 0x22443f380ad001a 0x4f414b81290f5a)) (q (w 0x54443b80030f9a 0x10c03280c71032 0x221455c82de8283 0x1bd409741b580ca) (w 0x19408581ab0df6 0x22146a581b50206 0x54400187cd0282 0x12bc41840038252))) (q (q (w 0x26c06f410b8006 0x219c55c80c706ee 0x4a40a888770216 0x42e03280031062) (w 0x4be03281a503a1 0x50600180df1061 0x109c2738385041d 0x1b9c0a08af50842)) (q (w 0x38c43381ab0da2 0x6140c18075095e 0x21dc44887e7015a 0x53c09487ad02a2) (w 0x19408580031062 0x13145a083ac8007 0x11d42738a3d0c46 0x82a085c45d052a)))))) (q (q (q (q (q (w 0x194104412980ca 0x6ae032826e8283 0x9c20dac06504d5 0x10c4d641dd80ca) (w 0x82603284d683ff 0x1c12105c06511a1 0x19426d420f80ca 0x9860328764848f)) (q (w 0x13ea135c06509f1 0x19428e426f80ca 0xb26032851e84e3 0x18a216ec0430e0d) (w 0x10c31542df8086 0xb9602182ee85c7 0x255a177c0430d61 0x10c310430b8086))) (q (q (w 0x6e021801a8627 0xe8a19ec04316e1 0x19400b434b80ca 0xd4e0218a76802f) (w 0x1c7a1adc0430c85 0x1942aa436380ca 0xda6032855886cf 0x33b21b5c0650ad5)) (q (w 0x1942c043718086 0xdde032893a86e7 0x16121c1c06512e1 0x1944d1438b80ca) (w 0xe8e0218a248737 0x12fa1d3c0650b1d 0x10c2b643b180ca 0x4fe021813e8767)))) (q (q (q (w 0x2752068c06501a1 0x1942ec43b780ca 0xf1e0218b52877b 0x178a1e4c0650bbd) (w 0x19430f43d780ca 0x6032800087e3 0x18721f9c0650be1 0x1942c943f580ca)) (q (w 0xfe603289b887ef 0x18da067c065019d 0x19430443fd8086 0x102e0328476880f) (w 0x18620d7c065035d 0x194319440d80ca 0x109e0328b28884b 0x322217c0430c7d))) (q (q (w 0xd52064c04300ca 0x1942a343558086 0x194021804c8883 0x113e032854a809b) (w 0xce603280430671 0xe602180650071 0x76a228c0651205 0x1940bd41db80ca)) (q (w 0x10c032809882f7 0x114e03286528133 0x294212cc06504b1 0x1940ae445580ca) (w 0x836032820c82bb 0x10e02180650095 0x78a025c0650481 0x1940bc41e380ca))))) (q (q (q (q (w 0x87e032821e82f3 0x7120b4c06502d1 0x19435d41c580ca 0x92e032824a8483) (w 0x1a12187c065061d 0x19404d445b80ca 0x117603285728137 0xa220a6c0650299)) (q (w 0x1944db428980ca 0x2c603280b088bf 0x5c20b7c06502dd 0x194020417180ca) (w 0xa1e03282868083 0x85a0e8c06503a1 0x19405b421780ca 0x2de063824e80cb))) (q (q (w 0x1942127c2cf07a9 0x6fc0dc42cf818e 0x3600680248373 0x20a2012c9fb1169) (w 0x1a4444587c50bc2 0xf564cc89c2837f 0x1e2433183670f0d 0x118e1f888ae88c3)) (q (w 0xff207dc0fb04f5 0x3bc202801b11ee 0x14bc17787168037 0x9ee26383e70ac2) (w 0xaac0b1859d1209 0xff614280ed084a 0x1ea2202c6e702c5 0x1b72232c7870322)))) (q (q (q (w 0xe4c1fa4115822a 0xfbc0e589f488df 0x8d416d82d9056a 0x123c1c283930ee6) (w 0x58c0cc89190eb2 0x1e8c24882610f5a 0x8bc65144758f66 0x11ee1ac81f088ef)) (q (w 0x4c17386af15a1 0x1b646da892688fb 0x1c740f585f90bf6 0x11f435c81cd04e2) (w 0xd6406f81f283d7 0x108c53441eb83d6 0x108e06f847a83e7 0x31344888b6d11cd))) (q (q (w 0x11ee0b186e700ea 0x11ec4a18ae10bf9 0x36d442581e7125e 0x73421182710e3a) (w 0x249c03a847d0d72 0x7c20f3c01303d6 0x79c211c5fb0bee 0xc2459e816283cf)) (q (w 0x11ec01a891088f7 0x79c23e86b90686 0x249c0f585f90db2 0xd6442541e78846) (w 0x61415a87348847 0x17f412181350542 0x7c41ac847b839a 0x250c497817f0c6a))))))) (q (q (q (q (q (q (w 0x79e0f581e7018e 0x11f63d68d330491 0x79a23fc5171031 0xd5c1b544858022) (w 0x58c368838706fe 0x121e15a85cc870f 0x310224bc359141d 0x128e66a849d846a)) (q (w 0x1e3c52b843d0791 0x10f414283c8894b 0x125c29184a504ce 0x31c00c81910946) (w 0x1d341eb449781be 0x1b021ebc4cb187a 0x26bc67e89a704c2 0x249a251cc49091e))) (q (q (w 0x33f44d3892b0922 0x1e3a252cc49155a 0x1294251843d04ce 0x6340c8849707ae) (w 0xf5e0f081990df6 0x1e3c2b4843d0849 0x128e2dd8424892f 0x33f4133892b087a)) (q (w 0x646248497134e 0x99e1eb8191018e 0x1f44142820b0fa5 0x6341eb8267187a) (w 0x772133c0c70032 0x44e1218a6b0226 0xaaa1ebcabb002d 0xcae12185cd0656)))) (q (q (q (w 0xb0a24bcd3f04cd 0x982161c1871966 0x1e2c32d8421155a 0x64413384970a12) (w 0x198c34b81dc894f 0x3ac2be817f0486 0x7840c180e30bf6 0x312c00b84a70292)) (q (w 0x125c66a8c490586 0x64426580c70032 0x1dc66a426784ce 0x11b41bb40778996) (w 0x125e3d887b31a92 0x352432d8421091d 0x66437d84970726 0x9743b984cb06be))) (q (q (w 0x105a24bc26700ee 0x15402c8b1b173e 0x18c1c0811505fe 0x11d40b184210da2) (w 0x1d424b80450726 0x312412e87730586 0x132c133835f00ee 0x45605787a480ef)) (q (w 0x2212133cc490aad 0x20a444182fb0d92 0xd7e2f783588587 0x5fc34b811306b1) (w 0xd7c161411397da 0x3cc04580171116 0x51c0a48145125a 0x1dc13387831892))))) (q (q (q (q (w 0x31c089801881e7 0x15f44444113802e 0xd6422d828506bf 0x6441482c30226) (w 0x99c3c18115018e 0x32d400b888b01c6 0x1dc07981830212 0x614084805b145a)) (q (w 0x31c62480f30306 0x28dc49640f380ee 0x269c14b84af1866 0x62c09087828227) (w 0x1dc08a80f30f8a 0xa5e1ac834c8243 0xa5c2e682bd1115 0x4240c38087002e))) (q (q (w 0x44c41480d70242 0x1f140c587830246 0x454063801901e6 0x128c41b40f380ee) (w 0x3941894109906a 0x17f419581d701d2 0x1084212831a8243 0xf411e84e30b72)) (q (w 0x2dc17586570242 0x24c40ca86b50d5e 0x56c62489071646 0x31c00c8135082a) (w 0x23c0798077022a 0x112c2f24121934e 0x48e02284e30822 0x24bc35780e3023a)))) (q (q (q (w 0x47608180b7134e 0x1b1c04e844b0be9 0xaac13f828505b6 0x24bc08e81e10486) (w 0x60c0c280e30206 0x45406380190242 0x2764d380f300ee 0x47625780c704a1)) (q (w 0x1b04363855d063d 0xa2447183ef0d72 0x1b6424d8759009a 0xb142fc86c30332) (w 0x4741598123056a 0x60c0c280751256 0x249c35786b50d6e 0x12bc10081eb0bf6))) (q (q (w 0x19dc493404d934e 0x369409a84af0bf6 0x3cc04e89a7009a 0x20d404089fe809b) (w 0xbfc2f383810212 0x156c20b82b70a2a 0x1b4437a83cd105e 0x20ac3ec872b0eb2)) (q (w 0x58c4188837104e 0x120c1fd832b0332 0x281c271848b008a 0xea41d089911682) (w 0x15c0718a23070a 0x61c09a815300be 0x18404189dd146e 0x31c00c804d001e)))))) (q (q (q (q (q (w 0x1360798077022a 0x17e3bd818b0f75 0x1dd4030c07d0131 0x2760c380e30f8e) (w 0x28cc06482d11265 0x62c064c78501c6 0x1640c3805f013a 0x31c00c8135028a)) (q (w 0x2760268077022a 0x78408d813d0191 0x2740c180c70032 0x1340ad805f0316) (w 0x295a064c077022a 0x90c155811d8222 0x56c0c5805f0192 0x1dc08a80c70032))) (q (q (w 0x2740c180e3009a 0x110c58540c981e6 0x47422d861b09c6 0x60c071877b0eea) (w 0x28641ac87ca823b 0x17c3e187cd0446 0x2dfc22183850172 0x186c2718a4709ca)) (q (w 0x3c03b811503c2 0x154064811d00ea 0x3cc026809d030a 0x1f4208ec0c70032) (w 0x90c15582850222 0x446063801900be 0x48622187d51615 0x139c255853d1535)))) (q (q (q (w 0x474088812109c6 0x13403b81150192 0x3cc0c180e3001e 0x15604e818500aa) (w 0x2763c5818b0f99 0x28ca064c285076d 0x62c3df4111858e 0x82c42d411d8efa)) (q (w 0x48c2e8823c8247 0x1084225831b050a 0xbac17a82f317e6 0x454063801905da) (w 0x3cc62480b700ee 0x171c2e283c6816f 0x75c1d141239062 0x18d415185b7039e))) (q (q (w 0x273c091419582fe 0x540ca88370fb2 0xad42c884250026 0x6643a4872b1466) (w 0x225400a81948247 0xad409186c7106a 0xe1405c8a33026a 0x281c3ea8b3905ee)) (q (w 0x108422184490896 0xddc12b40b99892 0x28cc20c82b5035a 0x28d4127832d051a) (w 0x12c454d803d0956 0x2e427184e70916 0x1540888c49016e 0x1dc08a80c70032))))) (q (q (q (q (w 0x1f4a02ac04d01e6 0x5ea05cc7910316 0x4462e983770936 0x88c21285c70671) (w 0x138c3da87750842 0x48e24584950936 0x1ed43ba8223078d 0x62c1ac8788832b)) (q (w 0x12b42e385c5032a 0x1d6439581230512 0x44406380190332 0xe1402284e48247) (w 0xad408d81110246 0x28cc16280b9013a 0x454026805501e6 0xddc05c411180ee))) (q (q (w 0x8dc15982b5058a 0x38c245805b0556 0x16ac5bf8045030a 0x804003800f02a6) (w 0x31c00c82850bf6 0x48e60382f880b7 0x10640cac4210415 0x804046817d005e)) (q (w 0x1b740c58da4805f 0x2e40178187020e 0x80409181470906 0x31c00c8285095e) (w 0x51c08e8b7f008a 0x454088805b0246 0x17ec026820100ee 0x1e3a017c0f300aa)))) (q (q (q (w 0xeb202dc7d10316 0x28f427386cb012e 0x100402d844b09c6 0x17ec0268077022a) (w 0xbe01780f300aa 0xb14526800d0119 0x8040178ba5028e 0x1d0a006c055009a)) (q (w 0xbe17984010636 0x1a7a026c0b70239 0x4400581e7045a 0x4540268055801e) (w 0x3400b803500ee 0x23610e8382809b 0x32d462489770025 0x14cc04b828c816f))) (q (q (w 0x92c0bd40978802 0x16c620822f013a 0x17c0d980b9012e 0x5c01a804d016e) (w 0x139c03b8115001a 0x25e07984e30916 0x44608d880302f5 0x2e464c809d008a)) (q (w 0xd402f84e508ee 0x6405b844b00b6 0x25c03b8115018e 0x3cc0068017009a) (w 0x1e240c587ca8237 0xd642fb8110823b 0x310410e839b023a 0xe141cf809d0172))))))))) (q (q (q (q (q (q (q (q (w 0x112c503805b0236 0x6405b805f012e 0x3cc03b8115018e 0x1340068017006a) (w 0x33a448382c680b7 0xd4026805b00bf 0x36079800d002e 0xf201ac2cd09c5)) (q (w 0x1f3201eca9b0a7a 0x32fa026c7d302f6 0x334465f405b956a 0x27442d040778416) (w 0x3fc148803e812f 0x27648c848e807f 0x220c4148d9502fd 0x119c148833e8173))) (q (q (w 0x2fe02c8013017e 0x24244af89a71216 0x2fb420540f381fa 0x3840b382d681ff) (w 0x242c004803f0522 0x242201fc0fd06ba 0x3f44af890b017e 0xfe006803f017f)) (q (w 0x18a05fc0bf0019 0x1f42088c27f032a 0x4d408888350cf6 0x113409d41119266) (w 0x1f4c3a285ee8237 0xfc3c8888b031e 0x2fc013811b134e 0x3448580fd1212)))) (q (q (q (w 0x4762f789088237 0x52449982950221 0x474484890b02ae 0x3401f80bf0236) (w 0x107a006c0c70032 0x17ca01fc41d0c26 0x70c10c40bf843a 0x30e06184e28223)) (q (w 0x46e255848905d2 0xf6503803d09c5 0x11340a2806d0241 0x242c5bf851080db) (w 0x48600186c0823b 0x325a0b3c135090d 0xb14697403d807a 0x12bc37c8147030a))) (q (q (w 0x8240f084a482f7 0x1b1c142843d08b6 0x250c047800d1a7e 0x269c624892f0d3a) (w 0x5f667e88c301c6 0x14c2db81fd00d1 0x18f417181d7068a 0xe1c01c80e901ca)) (q (w 0x3cc12e403982c6 0x56c00680990072 0x1adc34e8943011e 0x269c6248cfd0d6a) (w 0x1d40438927002e 0x60c0c381350292 0x312467e892f02fa 0x5ec1338039934e))))) (q (q (q (q (w 0x13440fc83ee80a7 0xbbc1f48413033e 0x1a62e28b4906b6 0xe641fa85ff07d1) (w 0x1d2414183cf00d2 0x6641e489510e56 0x2bb2034c42b04de 0xac30640f39696)) (q (w 0x5d405e818282f7 0x2e5c45182610916 0x50c265800d190e 0x984451417d975a) (w 0xb442458d570317 0x60c05e817302ea 0x50c067889902fa 0x59407684cb190e))) (q (q (w 0x1eac0638817001a 0x5ec0c240bd975a 0x345c24741738306 0x61a052c0a5070a) (w 0x1b6404280a50052 0x58c48c8173028a 0x3464380bd01e6 0x62a014cbad0996)) (q (w 0x5cc0b58b891a2e 0x342658c8701e6 0xf22052c029175a 0x229c05ec1a113de) (w 0x3b413f82930356 0x31c0bf8697102e 0x122c2448d1681e7 0x3cc5cb88a304c2)))) (q (q (q (w 0x50c1a880cf1132 0xa4035806f014a 0x2b643b782ff075e 0x321c07681630dce) (w 0x5942658bad0f56 0xa600680c7102e 0x38c02e87ed0295 0x2a1c5a587450db2)) (q (w 0xe74247848b1a2e 0x1b9c0b282a71146 0x33dc00681631232 0xa43c481910f56) (w 0x71c46a84ac80bb 0x229c32e82d7056a 0x174210842b099e 0x6443d581651152))) (q (q (w 0x1e24006826f12a2 0x6443d582910052 0x62a014c0290f12 0x1eac57c88750926) (w 0x1f2c0c78789031a 0x61c02b80dd0052 0x63c3c48083030a 0xa43e5818d0f56)) (q (w 0x58c10b809c80bb 0x1b6407b8183026a 0x223c3f28c9d00ba 0x34063881702ca) (w 0x1eac57c88750926 0x1f2c0c78789031a 0x34fc453405d8052 0x63c3c4805d0856)))))) (q (q (q (q (q (w 0x340b280290f96 0x17645183f10053 0x2eb43c4802902d1 0x197410e803680d7) (w 0x33436c4037852a 0x2c74485806300b2 0x229c21588651212 0x16603584210cb6)) (q (w 0x106a035c39106d5 0x2c9a037c3d10206 0x276003832100c6 0x27403783070db1) (w 0x132c2108c870bf6 0x17ec56f805d00b2 0xa410788a880bb 0x29602e8875013b))) (q (q (w 0x376453822f1915 0xa41c8814d1151 0x10f406e88a310ea 0x17405280590f56) (w 0x2960e08b5a80bb 0x1e24451838502d9 0x114c1f881ed1132 0x219464380ed019e)) (q (w 0x31c40b80290996 0x22a206ec0590f56 0x39408b82e3085e 0x90c53581dd01d2) (w 0x22640f081a500fe 0x205c014888f0fca 0x20bc02c87ab018e 0x1a5c0cc86fb0bf6)))) (q (q (q (w 0x3ce02e801702fe 0x3d208bc1190c09 0x2a340ed833d0442 0x9fc14085ed0a46) (w 0x7840718243197e 0x28a436c81550652 0x108421a843b00de 0x45c4518a630722)) (q (w 0x1ce434b80f30a0a 0x5fc37d872b0da2 0x1f940cc816304de 0x31c40b8029111e) (w 0x5c2e980590f56 0x17ec41780dd00ba 0x10845b188a280bb 0x1bec01482091512))) (q (q (w 0x17602e8d170332 0x174453843d0139 0x1a9a037c0590f56 0x22a40cc8749047e) (w 0x31c40b806f10ea 0x1643d5805d114e 0x7400f836680b3 0x203c1a58814803b)) (q (w 0x17623b8016803f 0x2782037c53f0df5 0x7c13580ed0dc6 0x308c1078836803f) (w 0x11fc30b409d904e 0x117206ec26f0e72 0xefc18740f39846 0x1a6292806881eb))))) (q (q (q (q (w 0x227c4538391080d 0x206208bc87b115a 0x201c3dc8817049a 0x13cc171870c8233) (w 0x5a62c888948297 0xa2a0b5c0750435 0x31120b6c8291846 0xdc409641738e7a)) (q (w 0x20d43058828825b 0x5ee305896c82eb 0x5f627f85011519 0x22d20c5c29f03b9) (w 0x65645388ad19ce 0x20bc4188179106d 0x110443741b3906a 0x2a3c21983b28383))) (q (q (w 0x16ec248814d041e 0x20ac41a8837104e 0x70e0cc87590df6 0x83c21984390765) (w 0x6643ac8491029a 0x7540fd854e83af 0x1f240db87a883ab 0x77c26388a2836f)) (q (w 0xe5c19283b283d7 0x6dc44041f9891a 0x7f621083b683f7 0x21ea10bc2dd0e11) (w 0x20da10cc89f11ce 0x179a11bc827029a 0xebc5ac423d8662 0x284a11fcaa90c5e)))) (q (q (q (w 0x1aa2126c4e30b6a 0x5a127c2f10516 0x1cc0854251814e 0x168c4534073852a) (w 0x21f42dd887a8217 0xfb4353425d8b42 0x1e8c43e85bb050a 0xa405c426790f6)) (q (w 0xff43cd40b991f6 0x15945968ad28503 0xa2e4e7877b0252 0x93435684591425) (w 0xa2e1458830852f 0xa7e2728a470759 0xb4a014c0291105 0xaac0ee827f0342))) (q (q (w 0x5fc31a826b1242 0x16602c88828547 0x12d20a5c19d0295 0x5920c5c1a50316) (w 0x20dc034c00d00d2 0xade14283c2833b 0x936210824d0ef5 0xb0e41688e7104d)) (q (w 0x74441a42cd880a 0x1dea168c1a50f36 0x310206ac82d01aa 0x32441a42d3845e) (w 0x32641688310f36 0x8d4103874b05b5 0x13c26442078752 0x67c34082df044e))))))) (q (q (q (q (q (q (w 0x1e2027cbf10c72 0x1e641482fb0ee2 0xad40c182cb05ad 0x90c0fa859b026a) (w 0x10e02189d2833f 0x22820ebc5bb03ad 0x694331874f19f6 0xb5c0b38182844f)) (q (w 0x29ac0ee827f01c6 0x5b441b41678486 0x1e402c416d904e 0xcdc16c4079802e) (w 0xe9c03a821d030a 0x7640bf867f08be 0x75c284881c83bb 0x15e44078813103e))) (q (q (w 0x7da165c0c70a86 0xaa20eac1d51ac2 0x7de206836b0976 0x95e12b8c090d8d) (w 0x5443608c0b0f59 0xb7e0d2816682a3 0x18a171c6b9125e 0x269c0c381af0842)) (q (w 0x2e1a0d7cb4b020e 0x36c40c142eb845e 0x1a5c34c82e30206 0x34d422e42f182fe) (w 0x59c1018cbe85ef 0x5fc34b80c705ee 0x24ac0a689268407 0x31642528c490726)))) (q (q (q (w 0xaa4052802c85f3 0x8241b581f70842 0x5a052c97705f2 0x17dc05281f785e2) (w 0x38c07e8202814b 0xbc641282368407 0x59c4cd8d3f044d 0x1a5c0b189190406)) (q (w 0x2bcc06382f102fe 0x17dc05281e9002e 0x209c4cd8166814b 0x80e0bf8697018e) (w 0xb415487550361 0x58c48c81670342 0xbc43b0817f0d2e 0x2282052c5f7014a))) (q (q (w 0x80c0d2874f0b4e 0x1a5c0b1891902ce 0xc4e06382f102fe 0x17dc18980a5002d) (w 0x7a44bb892c814b 0xc4c07f80168627 0x9d43e280531892 0x58c37a80c71116)) (q (w 0x1d640bf86350cfe 0x2fe207fc86f0332 0x11c03a8131064a 0x3c407680ef030e) (w 0xc241a583e501c6 0x1d841dd89e911ce 0x21bc442888101fe 0x29443f88290fc2))))) (q (q (q (q (w 0x1b4437386f50e76 0x11e2fb816304d6 0xb6c16c815f0385 0x15e42a1822f05d6) (w 0x2960bf86350d2e 0xcac01c81a51585 0x24640e185db02ce 0x5c0bf869702c6)) (q (w 0x2bcc07180fd0a12 0x15e42a180a503ee 0x3124189801681ff 0x9d40b387c517da) (w 0x1d6437a86970c6a 0x222c29f816302fe 0x31c07f882910de 0x335c0eb88a081ff))) (q (q (w 0x31c04e8167034a 0x1cec2cf817f0d2e 0x7ca098c20304d6 0x83c12d80f101de) (w 0x8dc41b82c3071a 0xeec6d681630dce 0x532077c26b0e76 0x69445086cf0726)) (q (w 0x80c09880ef02ce 0x1a5c39d80170b3e 0x150c0bf826b014a 0x29607f87610af2) (w 0xc241438b77061d 0x21bc440888b0776 0x3fc3b080a51052 0x9e2023c5f7008e)))) (q (q (q (w 0x4b2052c1831812 0x5d46118a8f0b76 0x1d844158837106a 0x6643a481631232) (w 0x170c0298c3081df 0x38c07e85db04ce 0x10843ff86a881ff 0x4d417c820906d6)) (q (w 0x246407f818315e6 0x1a6417881630dea 0x93c231412d8bee 0x4c60bd82310856) (w 0x4b43b0809d00de 0x1be023857d0bee 0x13bc3868cf500ed 0x168415d83af0ec2))) (q (q (w 0x16ec0ae89bd00ca 0x5fc34b82430a0a 0xd7c03bc26b0e76 0x20a43f0886f1116) (w 0x11c2a1806f10fe 0x10cc0fc406f8bee 0x21c443d887d0b76 0x1adc0eb892a813b)) (q (w 0x4d43ff412d8d8e 0x27409681030306 0x1bd417c82090842 0x6643ac81631232) (w 0x176c13f8b96813b 0x2bcc07180fd0556 0x58c48c8699013a 0x150c2bc81c30486)))))) (q (q (q (q (q (w 0x90c634825c813b 0x98c3968520825b 0x4b4275815f97ca 0x59c0d0809d0ec2) (w 0x9ac0e186970e76 0x17dc2bc854302fe 0x222204ec04700de 0x1f84437888b00ee)) (q (w 0x142404e887f1052 0x11c2a185f700de 0x6940528016808f 0x20d417b82ad01fa) (w 0x245a037c82d1062 0x209c41282f70572 0x38c09a832a813b 0x1aca0bacaf30cca))) (q (q (w 0x95c49586b90a4a 0x67c00b41c392ee 0x18d434b81c303af 0x70e0cc872b02fe) (w 0x1d4462818b03e9 0x61448580e3002e 0x70c0aa8af3060e 0x1bc12185dd07e2)) (q (w 0x1c3c0bf86971792 0x1be02c826b0e76 0x2fe469e8075150d 0xfc41c8842b0c9e) (w 0x3cc0bd82430bba 0x2464368806f0ec2 0x1be135873b02c6 0x2a2417c80090385)))) (q (q (q (w 0x90c07f85dd15e6 0x1bc09882f10ec2 0x1cec0b1891900b2 0x1c4a004c04704d6) (w 0x179c1d7852306c6 0x1c52037c5d3047a 0x1bc2dc836902e6 0xc2c17286d50e82)) (q (w 0xf8c1a4823f063a 0x11744128a890842 0x1b444158831088e 0x9ac39d81631232) (w 0x1be200826f0e36 0xfc407fc4210cb5 0xc0ba86c082ab 0x67c00b897702aa))) (q (q (w 0x5fc31a869700de 0x1be02380590012 0x23dc1a3801d01e9 0x368454484290036) (w 0x117441283091176 0x1b44415882d1062 0x1c3c09981631232 0x2fe413d401d84d6)) (q (w 0xb6c0c2821d00ea 0x32fc195827f026a 0x2a241f184290036 0x1b441f8839102fa) (w 0x5fc34b81631232 0x54200dc1990e56 0x34cc06e8ad9060e 0x740cf80170036))))) (q (q (q (q (w 0x174c03787610266 0x1b9c02c80c70012 0x5fc31a869702c6 0x26023826b0e1e) (w 0x764673804318c1 0x22044c4801717da 0x20a43f08885014e 0x1c3c02c80c710fe)) (q (w 0x24137871b04d6 0x23e413c4009808e 0x3cc04e84211216 0x146a00dc45d05ee) (w 0x59c00b81a109ee 0x18d434b82af033e 0x1b44004801b02fe 0x6e023805902c6))) (q (q (w 0x277403a828b002d 0x9e4497818503ca 0x24c45d1401d9792 0x744138041122e) (w 0x19fc0b186d11452 0x760cc872b02fe 0x108400e80370389 0x164418845d104a)) (q (w 0x61200ec1990e56 0xaa41c08075179e 0x684290802d05fe 0x1640cf8167002e) (w 0x1a5c0b186d1055e 0x6c00e817f0c6a 0x75a004c009008e 0x18d40048829014e)))) (q (q (q (w 0x11c02c817f0d2e 0x6e56f80168013 0x2f240f2897704f1 0xd2467f830a803b) (w 0x7b41b583e30baa 0x9bc38d826b0e76 0x153411a89f4805b 0xe141c983750ef6)) (q (w 0x143c4e98523005a 0x31c235801d002e 0x9bc38d826b0e1e 0x2a3c223882d1056) (w 0xb620081631232 0xbea01bc22f0cd1 0x2fc2cb4041846e 0x148c020838506f2))) (q (q (w 0xdc00b850f13a6 0x36d42a681cd0aba 0x31c01688270686 0x1c3c0bf867f00b2) (w 0xbec137871b04d6 0xb641a8447105a 0x5c07180a5104d 0x308c2de80b50696)) (q (w 0x20b441a802d0ec2 0xbec0b186e700b2 0x68411785ca805b 0x1060cf8167002e) (w 0x18d434b8059005a 0x242a016c50902fe 0xf2c3cd81af04f2 0x3bc41b85bb0d4e)))))))) (q (q (q (q (q (w 0xbec2828579106a 0x6643a4802d0a12 0x5fc34b86350082 0x26004804700b2) (w 0x87410f402d86b2 0x10e00481e08083 0x24240a2806305f1 0x1d3401c85db1216)) (q (w 0x24641f88a890842 0xb04540404782c6 0x21dc1078343118e 0x4c43b08047115e) (w 0x1640b186f51232 0xaa407f81ec808f 0x22bc2c487cc80c7 0x11c69f806280df))) (q (q (w 0x2aa023c02d0086 0x29c00b81d903c2 0x16400480471052 0x6940ee4047805a) (w 0x176a04ec01700c7 0x242201cc039054e 0x176a053c90b138e 0x10841e980a7093a)) (q (w 0x246401c8c590412 0x11c44cd403982c6 0x14dc0ee86490aea 0x82415a833b002e) (w 0x16bc5c48235070a 0x5b415385db0362 0x31c0b186e71232 0xe43b082fb00b2)))) (q (q (q (w 0x11c021850905f6 0x203a004c009005a 0x207c2fb802d829a 0x240638811192a) (w 0x20442fb82ca8073 0x2401c8359018e 0x60c14987008073 0x87440782db0292)) (q (w 0x206422a816f029a 0x4640638811192a 0x207c01c80591022 0x1de2021c0c70012) (w 0x7b413f8393172e 0x5240c187010416 0x31c40e82410f72 0x2a043808aee808f))) (q (q (w 0x11c4078343041e 0x31c0b186f50a12 0x2044403881f0086 0x31c004803900b2) (w 0x34fc380404383c2 0xe4c09a87790306 0xd0c107814d1502 0x58c37a8043101e)) (q (w 0xe440f80591022 0x4a2004c0c70012 0x1f2403e8223034a 0x20d201cc7cd0eea) (w 0x21f2021c79b056e 0x1e02023c7b30456 0x29e3c887750b12 0x76400b822f07a9))))) (q (q (q (q (w 0x2fe21883fc816b 0x1a5c0cf8ce302cd 0x143a077c17f0c6a 0x20c441688350a4a) (w 0x9ac38780c701de 0x3d61ca840681e7 0x19fc0ee83dd07ed 0x35fc06440ff82fe)) (q (w 0x229c12487aa8233 0x53609a8304828b 0x5563cd80ed0585 0x16ec1de824d119d) (w 0x20b441a80170a4a 0x5b6418801d106e 0x20c44168d231069 0x1594124877282df))) (q (q (w 0x5ce184847d0a4a 0x27a20b0c1611141 0xcb41d641758b76 0x113451e84e7083a) (w 0x2a641e4417b81fa 0x149414284c702fb 0x21ea0d7c1990e56 0x70e41a88b504ea)) (q (w 0x6bc416816110e5 0x134620821d0386 0x17c0bd8115016e 0x132c0f489770242) (w 0x5fc31a81630dea 0x20d20b0c1990eb2 0x7160b381ab050a 0x335c416815d1141)))) (q (q (q (w 0x28cc15a81c5034a 0x2bcc07180fd022a 0x58400b81f70406 0x5fc34b84cb018e) (w 0x25ec19388a081fb 0x30420aec82d113e 0x28fc23d8577069e 0x18d40f487550232)) (q (w 0xb7c0b7416182fe 0x1d840ae8161002e 0x1c3c0bf869701fa 0x17dc1ac826b0e76) (w 0x156a0b0c00901fb 0xba417981e70aee 0xbb4005800f0022 0x1b1a0b0c161038b))) (q (q (w 0x54436c86b91772 0x3cc00b83071816 0x303c087826b0e1e 0x7961ca836283af) (w 0x69407f41ed8a4a 0x1d840eb81e083eb 0x1b620fbc0db02f6 0x149436e892b03ca)) (w 0xc1c02f825712ee 0x3cc12180170bba 0x1d240f08bc902da 0x5b6135873b0332)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,544997684231667760),(1,16107331696),(2,8302003213752079622258),(4,15033909280),(6,1761313),(11,1425454),(12,12214255649),(13,132506856144942),(14,986406528377806906),(15,69521278227975674916429849),(16,1598832846787936290),(17,119309226369078),(18,111230325530100528883302448),(20,128657893703713),(22,65893172346843405402685472),(23,123709488128120),(24,123707273224246),(25,1040449174217056302),(26,1013430876867412113),(27,16174669994),(28,747788327763751478406345515036),(29,1974506),(30,8302016736099256778909),(31,8043748798918967836787),(32,8486322026355018293290),(33,931005869806295473476797415479),(34,121510666362994),(35,846816878936737813310948958263),(36,1116995523670302840),(37,58829979648070),(38,1117024659453141020),(39,2219288517288212249141791642619352510130030606447724855302),(40,463901001410535441),(41,123159732002961),(42,13087662225),(44,15705309290),(45,11437774022460217679894),(46,16174940206),(47,8302003213754294460561),(48,30225322453890246868385809),(49,481941788937347119),(50,522480784801194034),(51,1630361895557357579),(52,2535600816101920748825683094159393),(53,62128917282848),(54,68010084208637513869533323),(55,7708172398804352223777078184206395),(57,9187519003929357787250),(59,38383993979106152324436523007267495970),(60,6125867125762689632952119970234423),(61,977381185167450166),(63,463903200903553035),(70,797205861105491985),(74,2031799),(75,61479147849324632049013684909187104802),(76,30225322453890246868385806),(77,517963990832963606),(78,783685165947248695),(79,14362787926),(80,819735406262214710),(82,986390584720801850),(83,7708172398803540567055427149717520),(84,8707921675161204768911),(85,8855491120853322301482),(87,123709487775768),(88,8043618145048864440362),(89,15503581329),(90,72846414545763203625213995),(91,118210520539293),(92,6125867123947898378954145863573518),(93,132506252230801),(94,8523287541306391724071),(95,544998782669348889),(96,14429937710),(97,68010194907110306517065880),(99,183),(100,614090803521065521106322407479),(101,1941675),(103,56630755123222),(104,8855473049823051710520),(105,126034796605192810220724249),(106,569508638435058254529113284655),(107,8265123215508995792923),(108,9150566931048664883227),(109,1013430325701976209),(110,4868357730336064831845895062315120),(111,1532018),(115,747748125482682656079890096145),(117,8264979098125117898785),(119,8634112117636243841071),(121,614090803668837650773112709167),(122,4169446102449443758097),(125,8855491120853322530830),(126,614090803705731160366311227447),(127,72544183090852946040447014),(128,1121528813467689154),(132,74960263522864768336977945),(133,9150638986442740015159),(134,4612203991214985011282),(136,101716570980494),(137,1008924526581522528),(138,118207701319704),(139,614090803668837668365634642007),(140,614090803521191640591881420855),(141,68010157973083163704115352),(142,4564086919426385829802865595646092),(143,100063209275446),(144,131950657454192),(145,968369587732217994),(147,6862891436133170233377),(148,1360113478899384334),(150,916150590515295894410604535863),(151,93696215596118192817561625),(152,871584749913169902088208703520),(153,196828017123363),(155,1085491219952844953),(156,614074481251460154757665710150),(157,8302007695911230292104),(159,14942272559708702466054),(160,1360113478899417102),(162,846825948905777046959218540599),(165,4206335084793312657414),(166,698121170335785047),(168,8855423539915508285464),(170,6937153602760262602319494629507127),(174,7505105641131881851466907306876983),(175,127008761364646),(176,74962256311734758168518688),(177,428),(178,14362001441),(179,1396179110363324454),(180,206724829847640),(181,96218677297167),(182,337599989572097870914574874521993730646071),(183,7261716728910819077258486141607983),(184,74961444114485487694438425),(185,500952473472789026610620589206506287063088),(186,916113412467674390415538610231),(187,16711950489),(188,4612231017211802509372),(189,1080987620056703120),(190,1013376443591827512),(191,432),(192,5030592244736386583952564610064431),(196,114861530230044503286054969),(197,767553956373754371656273543182),(202,896343550698922489706462011439),(204,413),(205,100953940049995807583232080),(206,30907005353366918305271526392668110881),(207,94912114339046875116003375),(212,1859771),(213,1396146674501730326),(214,118207634555004),(215,68006541974352115221790745),(216,106393515591103980252037152),(217,74962256307206964520648762),(218,1396146674501828646),(219,72846267147471889801379864),(220,8892384585908045013126),(223,940906974040151021751469080668),(224,8634085152665811779610),(225,7708172398804647650946117236842525),(226,16108052675),(228,8264825971336050040848),(232,11437526309087280939033),(234,7343009794144497165333153146331181),(235,41210936227062728161617233975167344695),(237,62129386946608),(238,58827831894054),(239,9150666053128802877545),(240,1794162),(241,4612231017210795745367),(242,563012083009781777),(243,94018043199622),(244,15772016779),(245,911198831170347113478928072752),(246,4612231016111888195601),(249,16617317566374991582825625049872089094),(250,594281947880267358153403195439),(251,41210936227062728383126804192138829879),(253,72846267007809723415363608),(254,977347647177023544),(255,32342455257719094366060550),(257,69521278245990073559867439),(259,132506856464529),(261,563016481593032760),(262,563013732679770189),(264,517946396431998991),(265,1053944579802652814),(267,299615947804081201478028157004),(268,846825948758500339643409162262),(271,8486322008206633984042),(275,479157454129959766571711221738424886419488),(290,129208120270962),(291,544983387359035417),(292,12618117929805699014681),(293,4612231017210392829981),(295,106394327545096192712704032),(296,128657893621806),(297,13208337187767973240879),(298,106663165255814),(300,2089335806503787954629580826001414),(303,127008761045162),(304,62128917282904),(305,1040455773099180166),(308,6936868843000473018281953585455155),(309,420),(310,12322934006825852723217),(311,416),(312,424),(313,129665780637790831972638742),(314,940939013525403965817992208413),(315,128657491198027),(316,986390583378493498),(318,104576695600647841765367834),(320,460559638259936846350322712631),(323,37783175023969513712836634),(324,563012083009683516),(326,9187559534127987425395),(327,1121523866068074710),(331,1121520016971808913),(332,8892344074954694213789),(333,563008783401017429),(335,1080987620392665232),(336,1414163272303001642),(337,6494042076319836422166),(338,12550799517),(339,1974425),(340,131956428898385),(343,15705333875),(356,58830046847058),(358,69521278245990073358565398),(359,117657945882758),(360,6288161051612162266237256459542575),(361,132503634829468),(362,136904298914000),(366,14942407690241203429452),(368,132505849512111),(369,6288116485770526789270304882876463),(375,1824012830304206920),(381,1085496168090648672),(385,247615514129579596624601300998),(386,517964540790104090),(387,14698274955),(392,100957333674372041076719688),(394,4612194984015327617083),(396,117661167575174),(401,7140002459412134470337658932871200),(405,517946396431826966),(407,8634040080387332194393),(409,4612194957624229470234),(410,16174915769),(413,128655344140463),(414,37783101318056363772248098),(421,517970588104065111),(425,309521583996843522005055995938),(426,30225359365397192252907546),(428,1925234),(429,37783396502006285545832482),(432,12550791307),(433,563012083009781840),(435,517972787932479526),(437,53332488618016),(441,68727262249052),(446,183623811153990),(447,183623811153934),(448,183623811121166),(449,563012083009323025),(452,127005338452103),(453,50032745693198),(455,846825948315481241548315213846),(459,1585320401323098144),(461,563012083009585200),(465,30225322453892447099502598),(472,563013731606028348),(474,539796867865386201510201081885),(475,544997684231733304),(476,963865988104913040),(482,12765664862997775466522),(484,66527433523256),(486,114861530230040104836759632),(491,12349218862),(492,1693419988130267192),(496,104580385368306145383096346),(499,1657386792527724592),(501,981886983818297482),(505,50583642456090),(506,544988887400505424),(508,563016481593196636),(511,1908920),(515,481941791085092944),(516,1540279456911474710),(517,747783489994383623398969696294),(519,123160135155913),(529,13087162474),(530,544999332492271641),(531,11437373171306787553299),(546,12987070831177098764368),(551,3948067150367910387726),(552,4612231007314721300560),(560,579425458335449234233570484240),(562,8486186900221437157409),(563,1441945),(564,1080987620124197008),(566,61),(567,544988887400505361),(570,981868288160759832),(572,1558296054712647754),(573,11585343502240350429239),(576,145657470238023674397888280710453490106374),(577,121510196109427),(578,107213860454534),(582,1585320401323032608),(583,1585320401323098192),(590,132503634673809),(591,940945655644488538823070539856),(598,1711436585662906428),(599,14429937811),(608,106394622413788640529014816),(617,15436898419),(618,13872496542212319518776),(631,194620672491619),(632,194621209362531),(644,2040049),(645,9150638968851158327395),(659,156548666258980209387730866219538066784262),(665,136903225057395),(668,16617195862012337758505639367315480582),(671,3383355),(698,103371643899063401802555474),(702,16711999603),(707,16443449459),(708,940939013525403961419945697309),(710,481918149437308975),(719,1666451723256750181),(723,12987070839973862924320),(725,95667579125894),(726,463901001410535438),(727,1117015867252736089),(728,16175046861),(731,32989308600346),(734,4243233078744013266991),(735,111829881547431942942285874),(740,13724918087124272185396),(742,517946946456313882),(749,106394622693016218626695200),(750,916150591327488634579128811570),(752,14020088505352482938909),(761,747786514375157185341655736334),(770,1121528814071767266),(776,37783101309053012002709530),(786,1747451634491162658),(787,14020088509751939129436),(792,129204361674891),(794,3547451),(797,1787984031137497122),(800,15101198425),(804,481918149437284378),(810,1433745),(813,2040024),(814,16711549081),(815,3187043),(816,69823768112991732306780275),(819,136905372786883),(821,16175153327),(826,563008783400542234),(828,968354193495605302),(831,3547439),(836,3285347),(837,3318087),(838,9150593986729276547159),(843,3547447),(844,119861196939379),(848,13355929156955450859567),(849,1121520015293784209),(850,109412398870107955571154991),(852,1080983763846643793),(854,1121520017038917777),(857,13577366650333239771233),(860,1035908187906162790),(864,1080944184179867760),(865,702641815480746012),(866,132505110978665),(868,4612194984013112664081),(872,3514703),(876,1053922586415644778),(878,657604719695413264),(881,3449175),(883,3514711),(886,13356005721448725102683),(887,3416411),(890,3514715),(895,648596970684858415),(903,3449191),(909,3416427),(925,3449203),(934,123159933321309),(938,1433753),(942,107212048482320),(944,1753174),(947,132506856521904),(952,8855446057364291846193),(1002,8302030247998388715677),(1022,16711917781),(1042,1080966171660525626),(1072,916150590515426508145647042576),(1117,12322934004627232448586),(1134,3481959),(1139,12618090917005437362198),(1149,11142315338119512449038),(1155,1013428126678753425),(1157,14429667481),(1161,657604169671082030),(1164,3514721),(1166,12483674283),(1171,981864992377716826),(1173,80273610948732),(1174,1008886590141939808),(1175,837749804301860922),(1190,1558304301117038618),(1197,12550611091),(1198,102814740168794),(1211,14429839495),(1215,15503745190),(1216,13208413754460270542886),(1220,8634112177563386011744),(1223,123709689503900),(1224,16108069073),(1227,69518621698681120282239015),(1229,8486484158686758821927),(1230,13208332681419566800943),(1235,14429593735),(1245,15100256345),(1246,13651153631026661179442),(1250,9150639005139001606187),(1255,8855274904080005603375),(1264,103371644061172647422779414),(1265,11745443982),(1277,13577366650333239574576),(1280,8486515705333084250312),(1283,1013429227600052418),(1284,1053928081825964123),(1289,1013431426891710658),(1294,8486340029207381065789),(1299,128104917229738),(1305,188),(1307,10335953035),(1311,1117016417008984216),(1325,1044962122311319761),(1332,247615514018863101733507317766),(1336,16175169768),(1337,13356005721448725102666),(1347,14698127502),(1359,15503581354),(1373,12349464721),(1374,72543814282076662012780625),(1376,13208413754460270772294),(1384,15503999174),(1385,1504264402646474766),(1388,12618009843414642122777),(1390,7261716727097430492021553269448794),(1391,132506856145071),(1394,15101198429),(1401,1228939),(1402,12618090910408166268950),(1406,12322888959833724542993),(1407,7896026202252887867535),(1410,221199),(1412,12618090910408166268998),(1413,8117522241875204046988),(1414,15101263953),(1422,118761685926041),(1430,127000640020519),(1433,981886983818403975),(1434,1228815),(1442,2039869),(1446,1892547),(1448,127008761127078),(1459,1013430875457790097),(1462,1163287),(1465,15200662114420969373776),(1466,1261591),(1469,1657393389933232205),(1471,1085491220020125890),(1475,2039984),(1476,16174776465),(1481,12619077197077225750535),(1491,1630361895557619754),(1494,1253521),(1500,108203325485551235583762519),(1502,777501306706093033125370069039),(1503,8855401009271242760281),(1510,873796744135131270),(1519,981902926401323098),(1522,1040455773099180175),(1523,100615448510550),(1524,963870386017198219),(1526,8486511180284925698087),(1528,11585118260682304167978),(1532,1504258906229702670),(1536,1504264404458881038),(1540,11745280135),(1541,11745304711),(1543,14698094739),(1553,9150593984536695742522),(1556,101716638163114),(1558,123159598211216),(1568,12483690652),(1569,34458149445222360280301602),(1572,14429692051),(1580,119857237205085),(1584,13355929156955920621615),(1586,1013429777423040668),(1588,111829881506892948957519927),(1590,9150422813659485626426),(1596,1117015863091470423),(1602,15101264025),(1608,4427691503485559865415),(1609,136901748301977),(1610,1080963972637270070),(1611,1013428127618662594),(1614,10268844167),(1615,12322888965331752443921),(1618,1121520016233693378),(1620,126452159406151),(1626,11745337483),(1627,11745280145),(1631,11437499272096421175318),(1635,837748699420811279),(1641,47153494062834282639663137),(1643,9150620988537844391975),(1650,747786514375139103323181146126),(1657,4612231018310575874092),(1659,10537345171),(1660,11745312913),(1662,10537279627),(1667,1013428676434567313),(1668,1013416579323601041),(1674,2039983),(1680,827000166606372321211361738799),(1695,2039953),(1696,963853891463290969),(1699,981863889644150799),(1700,8043465042452072341537),(1708,16175153383),(1709,14564253847),(1711,8486466127797655748697),(1713,1532061),(1717,91278068826982759924899854),(1725,74962256266689966742110352),(1727,9150548933144977547322),(1732,1013424279059447961),(1733,1085491220019953817),(1735,4237634337359761803772718864011480146561564706),(1744,12322934004627232448526),(1746,102814740168732),(1750,203417369329699),(1754,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577046 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14341a085030a4d 0x29cc03385a10b4a 0x4e427685dd034e 0x1a5c063824302ce) (w 0x9bc38d873b02fe 0x514135870f0266 0x4e60b186e70612 0x22b445a83830f1d)) (q (w 0x4e40f0417382e6 0x7dc0b687610232 0xebc0a4811a82db 0x90c0bc89bd143a) (w 0x226445081e1105a 0x7dc0b6889b113e 0x46e063826b0e76 0xd400284831639))) (q (q (w 0x160bd844d1216 0x4940ac80570145 0x21c684822d01ee 0x15e65b8abb19f2) (w 0x229c454817510e9 0x4b441a40a3905e 0x37405184ed1772 0x2b02051c761018e)) (q (w 0xe541848b73042e 0x22a40ef878916f6 0x1cac44788a71146 0x20dc0f2877a81bb) (w 0x21f41ca804a81ef 0xeda025c7911952 0xd8c0c483850c82 0x1cac292804b0abe)))) (q (q (q (w 0x1f32092c1990eb2 0x22bc3608589196a 0x526001883110ee 0x49443d80f50f1d) (w 0x302c02b80dd0292 0x5fc31a81630dea 0x9ac38781990eb2 0x94a02bc0050ec2)) (q (w 0x5bc0d281dd03be 0x1c3c0518057002e 0x1d8408d826b0e76 0x1d5400b4057800a) (w 0x226445086a501bb 0x15c416889b10e6 0x15e08d826f0e36 0xa14068842108d1))) (q (q (w 0x2dc4c7804d0386 0x1bd4265811500be 0x1d640bf863502c6 0x28c0ae40f58332) (w 0x3cc00b80f50ec2 0x46c135873b0e1e 0x6bc01240a380ae 0x310410e81eb0292)) (q (w 0x58c37a8977016e 0x1d64395817f0c6a 0x132c02b81150332 0x28c02284e5070a) (w 0x7d400b40258236 0x10840648035004a 0x46c051804509c6 0x894679402580ae))))) (q (q (q (q (w 0x1e1c21286ed0736 0x227c43988991142 0x10841c280251136 0x114271803509ca) (w 0x9bc38d84cb022a 0x9605180570236 0x28e55d80870425 0x32d416d81f11851)) (q (w 0x35ec0b9898f043a 0x51408d872b0146 0x1d8402b81990612 0x2740b186e7004a) (w 0x58c3738309028a 0x15c01287610232 0x2e4c1808480813b 0x9242ba84990aa2))) (q (q (w 0x357c18a83430abe 0x21cc44c88a10f52 0x27444d888d113e 0x943b081190266) (w 0x1b9c368811b00ae 0x1c6c135870f02c6 0x5f2012c0c704de 0x14942af83630312)) (q (w 0x215c423885b1096 0x1cac3ac8025109e 0x15e00481610332 0x1463bd89cf00a1) (w 0x3b4030c13500c1 0x2763b083b9002e 0x28e351808707d5 0x112c16a828d09c5)))) (q (q (q (w 0x2a64c880a8816f 0x13941b783650ab5 0x68410d80a9194a 0x1d840aa816708f6) (w 0x7a40518177016e 0x18d434b81630dce 0x2a626985f702fe 0x34fc05b80d50ec1)) (q (w 0x5c0d281671062 0x3260bf86970152 0x356225804509c5 0xa1a064c0c906b1) (w 0x2dc3b083b9026a 0x9d43e486a302ee 0x18d40b186f50152 0x20b40cc875902fe))) (q (q (w 0x32445085f710e6 0x33a054c1c506b2 0x1d8407184e30842 0xf3400e80a50916) (w 0x1dec0288395002e 0x764188837105e 0x14606384ab0185 0x13941c2816b17f1)) (q (w 0x12a42998ca4814b 0x1d8423d80a51426 0x59c05b80170342 0x1a5c0b186d101de) (w 0xa5c00e817f0c6a 0x2a40cc872b0eb2 0x3b410e805a803b 0x22843c387a90706)))))) (q (q (q (q (q (w 0x1d84416889b1132 0x5dc0f080b7003a 0x2a40bf8697052e 0x32dc02f8be8803b) (w 0xdf202dc0c70146 0xd0c3768507072a 0x209c41780f70ef6 0x5a02fc831106e)) (q (w 0x12c45740a39a2a 0x61459982ce8097 0x17c0fa80a2814b 0x1c6c0b186d11a7e) (w 0x17e00e80a904de 0x226445086a50145 0x17c416889b10e6 0x2a4137871b003a))) (q (q (w 0x122c1ca83cc803b 0x15402fc29f0efa 0x216c4258063002e 0xbcc411884f108e) (w 0x6643958759003a 0x15e00480570152 0x30e453812f0f55 0x325c50383a51401)) (q (w 0x29c2064cb7f0b62 0xdc16d81cb0196 0x59c1ac40cb845e 0x3d60d282d101e7) (w 0x2bf43bd4119802e 0x16c46c4838501e6 0x1a5c3b081191b16 0x58c0bf80c90da2)))) (q (q (q (w 0x32c00b81a50176 0x1d840ae835881e7 0x9ac39d85f70192 0x32602b800901e6) (w 0x42c14280b50f35 0x8140c380e30356 0x87c2f989c500ea 0x5c620849d043a)) (q (w 0x19fc09b82e100a2 0x466063817f0d2e 0x20bc4a68b05089d 0x1f5414c411b904e) (w 0x331c2f9412596fe 0x127400b821d01de 0x11409282d31882 0x31c0bf867f16fe))) (q (q (w 0x77406140ef8232 0x5fc34b81a505a2 0xa9c07787610036 0x1e1c56f809c8187) (w 0x1f240878207024a 0x22844398589036e 0x30c416888d1132 0x1bd431a87590232)) (q (w 0x3240b1817f0332 0x108a04ec0570012 0x5c34b82e300c6 0x211c0f3803702fe) (w 0x2c00780111046 0x15c2848057013a 0x35fc140883480af 0xafc19e409d8ec2))))) (q (q (q (q (w 0x19841b984ad009a 0x10dc21f84e30916 0x20d408485bb0842 0x1d643ec8831106e) (w 0x1408a83590332 0x1b400940c98996 0x1984624803d09c6 0xe2c2958a6881df)) (q (w 0x108417f84d50792 0x106c20f889710fa 0x4c09080cd0666 0x60c5798075026a) (w 0x38c07480e5030e 0x1340e18285197e 0x90c0b3819701de 0x1434c81150192))) (q (q (w 0x1a5c0b186f50996 0x1d643a4817f0c6a 0x3261ac85f70332 0xb74105826515e9) (w 0x83403284ef0e16 0x20d441385bb03c6 0x58c3738831106e 0x39623d891c819b)) (q (w 0x59c27581a102bd 0x1d842cf80cd025a 0x9ac34b873b0192 0x17dc2a1850502fe) (w 0x22c00b40c986b2 0x33610a80168117 0x7ba074c22f002d 0x86c00b40ef8402)))) (q (q (q (w 0x45611480168213 0x5a044c089002d 0x18c400b4087810e 0x4ce6058016825f) (w 0x5a09bc213002d 0x8042d54145996e 0x55651380168293 0x102a0acccf9002d)) (q (w 0x8040dc415f8402 0x5ae12f801682c3 0x5a0b6c655002d 0x32d400b416f93c6) (w 0x126024801682e7 0x5a0bac2010771 0x7a400b40b38166 0x5f61c4801682f7))) (q (q (w 0x5a0d3c361002d 0x19ac00b41af8676 0x6e61008770836f 0x5a088c111002d) (w 0x302400b41c3953e 0x48e10081228397 0x1e202ac055002d 0xdc00b40798402)) (q (w 0x77e1518016806f 0x5a0a8c151002d 0x16c00b41e3860e 0x5e065801680b7) (w 0x32e005800f0909 0x4a20b2c00d02c9 0x572094c0930122 0x20c20aec167034a))))))) (q (q (q (q (q (q (w 0x1f644148835033a 0x3e463c419d9056 0x38c0628013019e 0x2fe403a8185030e) (w 0x62c04c40c582ca 0x13f40a580f10102 0x9ac387807f133a 0x5fc34b81a5084e)) (q (w 0x5fc34b815d00ff 0x5ba0a5c26b0e76 0x2fe406280750196 0x52c0bd816d0552) (w 0x58c3688543033a 0x31600481650bee 0x21cc450839108a1 0x576440889f1136))) (q (q (w 0x240b285f7018a 0x59403f8828818b 0xa9c07a407f8012 0x5940b6817f0d2e) (w 0x2c2a07ac0c50012 0xeac6168255081e 0x44402e80710116 0x32c06e81bd066a)) (q (w 0xdc16d82d9058e 0x114202ec0e902f6 0x52c69040718252 0x22e0b281630da2) (w 0x174045814b1051 0x240b285f701ea 0x1b1202ec0c50a86 0x9fc22883c9070a)))) (q (q (q (w 0x22e215823505b6 0x22c3c3839308a1 0x227c45085f710e6 0x594062805d1102) (w 0x3e413c405d8012 0x2b640c281870f36 0x20c46d0830900ea 0x28c02e408b9052)) (q (w 0x1c2c09f828680bb 0x6940d184ef1142 0x60a062c16718d2 0x20dc0718491029a) (w 0xeec6d680c5059a 0x1cec0bf86970406 0x1fa07ac35904d6 0x20a44408bed02ce))) (q (q (w 0x5fc34b8543018e 0x17dc02e80f500ba 0x17600481650a86 0xf5a03fc08b1059) (w 0x1192043c087026e 0x94403f81d70272 0x21c0b186e70da2 0x784004816500ba)) (q (w 0x1fe051805d0036 0x1f7c439806910ed 0x21c02582a908a2 0x16408b842b02d2) (w 0x1fc0cc874904a2 0x2402e801b02ca 0x67c416404b8146 0x5fc31a86970b7a))))) (q (q (q (q (w 0x12c004816503c2 0x672034c05d00b2 0x164025800900c6 0x18c3bd407f80ba) (w 0x22e0b186d1193e 0x240b2807f02b9 0x124408d407f80d2 0x1bbc0318827106e)) (q (w 0x159c67940f584de 0x76435083b1174e 0x20b444f88a110e6 0xbec5c482b501ea) (w 0x1a4137871b00fe 0x59402e80590096 0x1c43bd407f8012 0x18c41a8827106e))) (q (q (w 0x5940bf867f034a 0x24c0488ce480e3 0x2284439878708a2 0x1e4038882d113e) (w 0x1a40bf867f00fe 0x12c0048165018e 0x34fc034c05d00b2 0x764020865c80e3)) (q (w 0x31c045882d08ca 0x19fc038807902ca 0x12c004806902fe 0x24ba020c05d00b2) (w 0x49c0998cf702e6 0x98a025c82901d6 0x16bc23a405d8266 0x4b40c884eb00ba)))) (q (q (q (w 0x90c00685f710c2 0x59c0d0826b0e76 0xd640b2817f0d2e 0x2402080b30096) (w 0x1f1413e888a80bb 0x303c67b886f01ae 0x91c3d28133125a 0x684097805d1112)) (q (w 0x9bc34b86ef02ce 0x12c121816502fe 0x1041ac80090166 0x4540d7404b8146) (w 0xa82025c04b00bb 0xa0c04b81cf0576 0x9ac10586350e76 0x11ba034c24302fe))) (q (q (w 0x64c2788c610c06 0x18ec31286590cbe 0x9bc38d858d048e 0x5940bf863517e2) (w 0x124c4a6407183b2 0x1fe04980e680f3 0x82c57a826500c9 0x20d441b88270b76)) (q (w 0x19613586e31846 0xffa045c42d02e1 0x684275851b16a2 0x1cec0328167025a) (w 0x340bf826b0d2e 0xd642fb800902ca 0x15f41ac40658082 0x19602080650123)))))) (q (q (q (q (q (w 0xb5c15a8d590365 0x20d441b820b04fe 0x1a5c31a819f1846 0x164020800d02fe) (w 0x24e004804b00ca 0x2094414409783c2 0x20dc22880411ab2 0x20a4004816500ca)) (q (w 0x2ce41a8097104e 0x24ac36086a5124d 0x35e67e8cf7193a 0x340c18aff0309) (w 0x4d4236864881cf 0x13a073c0c701ce 0x2e407d80990442 0x50c001818500ea))) (q (q (w 0x5a407680e7015a 0x23c06b85af08ea 0x19fc0cc8749001a 0x9bc38d817f0c6a) (w 0x68c0cb81d9012e 0x1640b280b303ba 0xe025800900ca 0x75413b83a300e1)) (q (w 0x318403385530a02 0x5fc31a867f032a 0x13e0ec826f0e36 0x19e28d81c708cd) (w 0x19c2d78d49091d 0xc154804f09d6 0x24c0208505001a 0x68404b81990df6)))) (q (q (q (w 0x2cc0ee81a3032e 0x12c004806500b2 0x76404b80ab02b6 0x12c03280590166) (w 0xe03280411ab2 0x9844a6813d0f99 0x6fc21583f50d52 0x9bc37781990eb2)) (q (w 0x5fc31a8bbd0166 0x240b2806500b2 0x25c001874d0096 0x1fc24e80a68083) (w 0x1d3402082fb07ea 0x25c0598003177a 0x1d6433f86350dde 0x5940cc817f04de))) (q (q (w 0x24025806500b2 0xe041ab8c908007 0x1acc6008445079a 0x20a441b8831104a) (w 0x1bec28485d300b2 0x1b440cc87590e56 0x1940b2800302c6 0x67c0f040418012)) (q (w 0x2a1c03a8041009f 0x5fc31a869700b2 0xf32020c04b00ca 0x20c441287bb0942) (w 0x1040278829106e 0x1d64395850900b2 0x5fc31a86970332 0x10602580650006))))) (q (q (q (q (w 0x20dc4188825093d 0x1922027c829104e 0x87415a88fb160a 0x19fc14a865d05ae) (w 0x1b245df407182fe 0x352424781c91a82 0x2ac69f82a900e2 0x164006804f03b2)) (q (w 0x1d6439586fb0a12 0x12c03280030332 0xe020800902ca 0x106275812d0489) (w 0x31c00180190011 0x92459681d08007 0x20d43cd8c6d0086 0x10e17f80bc8013))) (q (q (w 0xd62025c0fd0005 0x9ac34b873b018a 0x20b43f1887302fe 0x12c2fb801701e6) (w 0xc2a1805702ca 0xc15380c8802f 0x8cc620404b802e 0xd64064809d024a)) (q (w 0x13e02580170006 0x362032c0e90199 0x38c1958cbf050a 0x49405786990292) (w 0x2db419540718006 0x5d4020813517ca 0x6840328071013e 0x12c02780e502ce)))) (q (q (q (w 0x1a5c31a873b0bee 0xd6405d817f04d6 0xc06380170192 0xc28480a8802f) (w 0x5e00b80910083 0x17dc0a5404b838a 0x211c0b2804b006e 0x208c065854300ae)) (q (w 0x1dc41f404b802e 0x12c1ac85f710b6 0x210c3ed854310ae 0x10602080171046) (w 0xd644bf81a102cd 0x208c0bf86970082 0x1d404c4017802e 0x10c467984248083))) (q (q (w 0x1a845d381fb0ace 0x21cc45081d90b12 0x6c416889f1132 0x132c01281190186) (w 0x58c37a81990eb2 0x9bc38d817f0c6a 0x15c0b28003002e 0x1d740f6884e8037)) (q (w 0x216c0318055006e 0x208c4258857108e 0x5c00d800b0196 0x351c6b587808037) (w 0x26ec105402590ee 0x273c1c1404b87f2 0x782027c8310ef6 0x1cac3ac81890096)))))))) (q (q (q (q (q (q (q (w 0x20bc418855f0332 0xc00b8837106a 0x33cc245837280af 0x5ac02781d316ce) (w 0x2c40e688350a0a 0x209c37684eb0abe 0x20c4001826f0e36 0xc42032c82f106e)) (q (w 0x3dc00483950a56 0x1b443a480870ef6 0x5fc34b81630dce 0x5c41781990a0a) (w 0xbba004c01b106a 0x10941068437087e 0x1e6c00481d319e6 0x13c4385868b00ca))) (q (q (w 0x209c05883430dda 0x157c0c4804b00ae 0x20dc41788351062 0x6643ac872b1056) (w 0x6c282826f0e36 0x1b72004c003002e 0x42448986d9011a 0x78c0a8817d019a)) (q (w 0x16ec201806880af 0x22a43c48ad3137a 0x84444788a71146 0x36c04f8057033e) (w 0x31c0878c0f000a 0x1cec31a81630da2 0x684121850504d6 0x5fc34b8167032e)))) (q (q (q (w 0xf64069835280af 0x42c125804b07be 0x15c028804d0f56 0x65c0cc874904de) (w 0x1cec12189bd1146 0x229c45485bb04d6 0x18d40b381c3033e 0x21d2025c17f0d2e)) (q (w 0x229c454804b00ee 0x65c0e1819f111e 0x18d434b80e502ce 0xc00b801b02fe) (w 0x1360f0804b8012 0x12b202bc01700b9 0x6643ac83f3053a 0x180c239835480bb))) (q (q (w 0x14ac181835b00ba 0x76c0a0837f07ce 0x68c111807d072a 0x66439580ff0f12) (w 0x5fc33f81630da2 0x5c45187e5111e 0x31c002809f175a 0x229c02b80090006)) (q (w 0x5c454804d10ea 0x92402181d0800b 0x58c373809f065e 0x10e3d5817f0d2e) (w 0x47415a813506a9 0x241c1b680ff1466 0x223c02b8009007a 0x42c021804509ca))))) (q (q (q (q (w 0x12c06388a7000a 0xc00b801b009a 0x28241ad85e080bb 0x109402e852b0f96) (w 0x11427184210792 0x143d5810b0086 0x229c45188751152 0x31c0cc87590fca)) (q (w 0x2400b801b0006 0x2e9a002c04d0096 0x3424033802509d6 0x1ba021c00303b2) (w 0x2eb401280a704da 0x1b440cc87590086 0x18d433f81630dea 0x134137871b02fe))) (q (q (w 0x6c00281dd0342 0x82012c00900ae 0x91c2b184f10472 0x21f43d986a1174e) (w 0x860ec88b5115e 0x1544110837b11f5 0x1e8c2af8d8f0492 0x10e0ec887710f6)) (q (w 0x1a845d385671885 0x5a40108bf10086 0x241c683809f0842 0x1b9c0cc87590e92) (w 0x5fc31a867f02c6 0x860ec826f0e36 0x11401e806d09c5 0x192409a81750246)))) (q (q (q (w 0x31c0108a33056a 0xd2010c1dd032e 0x1f405280a7008a 0x310410e88fb00ea) (w 0x15c00280250042 0x1d64004804b009a 0x19fc0b186f50332 0x1414001817f0c6a)) (q (w 0x6c00b8d590036 0x98a002c01b169a 0x296c572400982fa 0x1cac3ac8523079a) (w 0xabc05b819906c6 0x5c4178003000a 0x784418877b072a 0xc002801d052e))) (q (q (w 0x15f400e401b906e 0x1722010c003000a 0x1eec1448627057e 0xc35686a30916) (w 0x13c05140258ba6 0x13c43448741004a 0x9bc3ac871b0dda 0x35404f829b0332)) (q (w 0x20c400d88270042 0x31c00b8837105e 0xc002801d0a0a 0x77c0dd8be48037) (w 0x4d40768175030a 0x90c05b85cd013e 0x7840bb80c7055e 0x22a43d587cb057a)))))) (q (q (q (q (q (w 0x14400d801d002e 0xc002829702ee 0x3940d08008804b 0x1a5c31a8167033e) (w 0x5c15780b702fe 0x784004c003000a 0x1400e8297004a 0x102012c01b0006)) (q (w 0x1a8c3e580a5027a 0x21d4447801b00b6 0x7403987ab01da 0x8406a809f002e) (w 0x31c0018025000a 0x28c0308174806b 0x27c07680350f12 0x8403980d50f56))) (q (q (w 0x740638017111e 0x9400d8003000a 0x1a5c31a819e8043 0x34fc002403582fe) (w 0x4d45a285b6807b 0x35405181d902ea 0x8401e81770012 0xc00e801b004a)) (q (w 0x260028509000a 0x6e42782f300bd 0xd435281e1107d 0x213c42d801b00aa) (w 0x1d64395884b1046 0x24137871b0332 0xda00dc003002e 0x6c333884700c6)))) (q (q (q (w 0x2406588231096 0x207a002c017000a 0x1ec271848b0496 0x2606380310f72) (w 0x2074001880706b2 0x47a00bc0c7000a 0x18d4004881f0b12 0x58c0bf87590dea)) (q (w 0x207400b88170332 0xc01887b9100e 0x203a004c0c7000a 0x1bd431a82750bee) (w 0x14fc0b1817f0eb2 0xc01887b9100e 0xd640638005103e 0x138c2458288802f))) (q (q (w 0x6e063803100f6 0x784407813d0c21 0x1ee440382bd0036 0x205c40c881f0062) (w 0xc0638005002e 0x207c05a83b48037 0x5c40b801b0202 0x1ee440588070012)) (q (w 0xc06380050062 0x1624d82888007 0xa3a004c48b0299 0xeec16440178a76) (w 0x76016881e8037 0xc2410c8d5f13c1 0x2240c34021871e 0xb64738926804b))))) (q (q (q (q (w 0xe3c4f083091abd 0x1e8c47387a88063 0xde1398162806b 0xa01ec5fb0005) (w 0x55c00140418bf2 0x1160a980028087 0xa025c1470005 0x53c001404d8562)) (q (w 0x1461628002809f 0xa02ac2b30005 0x256c001405781be 0x1764ae800280b7) (w 0xa02fc4af0005 0x369400140619926 0x126024800280c7 0xa032cd630005))) (q (q (w 0x69c00140678182 0xce019800280d3 0xa036c2a50005 0x44c001406f8352) (w 0x1c6285889e8007 0x21da00ecc950039 0x5543b3407395ba 0x27c0db813080ef)) (q (w 0x19c02081990df6 0x16fc1dd826880f7 0x21bc441807d8612 0x1cec03d88111102) (w 0x10404f826b0dc6 0x334a03dc067007a 0x16c01281830096 0x11d407181450266)))) (q (q (q (w 0x27c00c808b006e 0x133c00d402580ce 0xa404f80250d1a 0xf4033804100f6) (w 0x220403e886e8037 0x9ac371873b0036 0x10403d80290032 0x15c033809f007a)) (q (w 0x18c33a805c8033 0x1e43e0401b826a 0x62012c86510ba 0x10b400f4019812a) (w 0x18e01686b88053 0x1e0201ac0290069 0x1e61c987a3193a 0x206200cc0a30031))) (q (q (w 0x207440b881f02f2 0x12406e803080f7 0x19c0c1818501c6 0x1b62004c4e30012) (w 0x60c0e5801b009e 0x102458480e31952 0x1cc1dd80090842 0x58c373809f00d2)) (q (w 0x19c020827111ba 0x6141c2819a8013 0x58c368806709ce 0x2400c40318082) (w 0x3a403b4009807a 0xda024c041009a 0x124018842116ea 0xf404f80190012))))))) (q (q (q (q (q (q (w 0x26051805700ce 0x38c082806317cd 0x2606380088033 0x15c00480670065) (w 0x266c1138bec8013 0xce2c385e88063 0x12611d82830369 0x6140c1802b0dfd)) (q (w 0x18e18b803e809b 0x24ac36085a71259 0x2af41274069924e 0x1b9c00e80470362) (w 0x220a00ec09f1232 0x2140c240478b7a 0x12440f9847880e7 0x3c41c6834b0776))) (q (q (w 0x1e643d487a30f66 0xa401a81b10f2a 0x58c48c86f50dce 0x204402388808053) (w 0x11e0b08262806b 0x1de04f85af0301 0x41c027804300c5 0xc14216807880c7)) (q (w 0x7042468397004a 0x960b189190dea 0x221444581b913f5 0x20c03586c080f3) (w 0x14c00181850e9a 0x1cac2ed80788007 0x15f40b181991232 0x2401e80030552)))) (q (q (q (w 0x3564485804100b2 0xf400140538082 0xa4c0e380328007 0x2212019cb870cb6) (w 0xc8c1b5803102be 0x19fc0b189190e9a 0xf403282a902fe 0x31c02980090006)) (q (w 0x20c4cb81aa8007 0x61413f80e30142 0x31c11a82db0306 0xc341e081fe8063) (w 0xd9c0248db5021a 0x22044c488891116 0x21fc408886f17da 0xc4019803d0bb6))) (q (q (w 0x246434b871b0006 0x14c0b1817f04de 0x10402c8009018e 0x1a2001c05f1216) (w 0x66437d8a37007a 0xdac0308c588093 0xaa403c801d0262 0x1cac37d81630092)) (q (w 0x164063809f0332 0xabc02380308093 0x24063817f0d2e 0x31c02380088063) (w 0x14242604047855e 0xc4023803500ca 0x66437d803d0092 0x240638003013e))))) (q (q (q (q (w 0x5c01a40318082 0x16c03b809f055e 0x5e004803d018e 0x5c00e86050051) (w 0x16c01e80770b3e 0x9ac39d8031015a 0xabc001809f02c6 0xe06380090082)) (q (w 0xc00380730099 0x11400940038012 0x1182003c003009e 0xdac01f82ff0726) (w 0x269c020874d0382 0x31c0048063020e 0x10c027804b026a 0x92009c0070006))) (q (q (w 0x1c009874d0082 0xc09a80430096 0x1dc69f804c8007 0x60c00680c717d2) (w 0x4e0dd8466800f 0xdc019842b0431 0x1c0098be5006a 0xabc01e81630dce)) (q (w 0x3406380090082 0x60c0c280e302ca 0x63c3c040078006 0x360b283050f86) (w 0x340c68c9d0f45 0xc1402e886f0f86 0x4d4021804b0e9a 0xe0018165000e)))) (q (q (q (w 0x108463287fd09c5 0xc645688021006e 0x27c0b186e7131e 0x1e8c05f887a800f) (w 0x14361400d901e 0x40c5ef81ad0db2 0x14405d80070242 0x3bc02a803d056a)) (q (w 0x31c0048a37179a 0x60c0c2802b01c6 0x1602082af0006 0x1a5c0d580d119ad) (w 0x1bb4456400782fe 0x42c45a887b00e2 0x356c5688007050a 0x38c03d84690842))) (q (q (w 0x31c137871b055e 0xad4028898f0076 0xf405780331466 0x10400180090306) (w 0x240028175000a 0xdc2108c84800b 0x31c04f82af17ca 0x242c0098041007a)) (q (w 0x60c0c280e3000a 0x6c49540058006 0x1e02780450db2 0xe43d1827d0f65) (w 0x27c2108023003e 0x263c06380b708d2 0x5fc33f81630dea 0x12c09a80090afa)))))) (q (q (q (q (w 0xc00280431a7e 0x14e458440098a12 0x138c21080230136 0xf141828dad0916) (w 0x1cec2cf800d0776 0x58c13586e70dea 0xbf41ed80c7013e 0xc4c78135147e)) (q (w 0x1c00a80090096 0x1a6400280430082 0x140218041000e 0x384148812a8013) (w 0x61c013813b08ae 0x24020800701f2 0x14027804b0006 0x16005800380ae))) (q (q (w 0xa003c2e70005 0x3c001400985ea 0x3600880028017 0xa007c7db0005) (w 0x1c56840119086 0x2464034400780de 0x14005803d02c6 0x38c12c4013801a)) (q (w 0x368403a8081030e 0x58c368801302ca 0x1c42386c11082 0x44007803d107e) (w 0x34002800b0006 0x9fc0fe8c64801f 0x2401e82db00da 0x16b41bc80008013)))) (q (q (q (w 0xbc4c08009043a 0x1c3c00786c11076 0x1c42381a504d6 0x3400580050006) (w 0x2fe42bf85ac8003 0x38c01680568013 0x94c0048075030e 0x1b4401e86c10002)) (q (w 0x9ac38781630dce 0x2c0068007108e 0x2fe2000c003000a 0xd2c2108b35161a) (w 0x202c41d80570032 0x1b4437380010cf2 0x1c423800f02c6 0x14005803d107e))) (q (q (w 0x33a000c003001a 0x564071813507c2 0xe54420875d028a 0x1b4437a88bb070a) (w 0x20ec0b18343080e 0x402080671096 0x1c423803d107e 0x3400180050d82)) (w 0x10401d40018016 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h61 h79 h80 h84 h95 h96 h123 h125 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4031,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1129,Z2170,Z3196⟩,⟨⟨(R u39 Z319 39),Z4135,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1397,(R u125 Z2308 125),Z3546⟩,⟨(R u79 Z550 79),(R u39 Z1751 39),(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R u39 Z1983 39) u55 55),(R Z2880 u55 55),Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1186,Z2223,Z3317⟩,⟨⟨Z398,(R Z4157 u126 126),Z398,Z398⟩,(R Z1469 u61 61),Z2345,Z3593⟩,⟨Z594,(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3810⟩,⟨Z917,Z2052,(R (R Z2934 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4086,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1247,Z2249,Z3397⟩,⟨(R u65 Z440 65),Z1520,(R u63 Z2388 63),Z3649⟩,⟨Z638,(R u39 Z1855 39),(R u84 Z2692 84),Z3847⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2083,Z2971,Z3950⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1341,Z2271,Z3493⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1666 1) 34),(R (R Z2483 u80 80) u111 111),Z3718⟩,⟨Z679,Z1929,Z2756,Z3877⟩,⟨Z1046,(R u34 Z2125 34),Z3111,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1153 u55 55),(R Z2193 u59 59),(R Z3200 u61 61)⟩,⟨⟨(R u79 Z340 79),Z4139,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1415 u20 20) u32 32),(R Z2324 u111 111),Z3564⟩,⟨(R u79 Z557 79),(R u39 Z1763 39),Z2598,Z3771⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z2014 39),(R Z2884 u55 55),Z3913⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 (R u84 Z1213 84) 96),Z2228,Z3325⟩,⟨⟨(R Z404 u80 80),(R Z4161 u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u125 Z1480 125),Z2357,Z3601⟩,⟨Z611,(R u34 Z1813 34),Z2655,Z3823⟩,⟨(R Z938 u20 20),Z2057,(R u125 Z2944 125),Z3934⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4093,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1260,Z2254,Z3422⟩,⟨(R u65 Z447 65),(R u63 Z1566 63),(R u63 (R u39 Z2399 39) 63),Z3680⟩,⟨(R u79 Z648 79),Z1877,Z2710,Z3858⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2091,Z2989,Z3955⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4121,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1355,Z2275,Z3503⟩,⟨Z520,(R u98 (R u65 Z1692 65) 98),(R (R Z2487 u80 80) u128 128),Z3724⟩,⟨Z704,(R u98 Z1942 98),Z2767,Z3882⟩,⟨Z1065,(R u34 Z2137 34),(R (R Z3119 u123 123) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1161,Z2200,(R u63 Z3246 63)⟩,⟨⟨Z362,Z4145,Z362,Z362⟩,(R u96 (R u84 Z1437 84) 96),Z2332,Z3575⟩,⟨Z569,Z1770,(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z795,(R u39 Z2019 39),(R (R Z2907 u119 119) u128 128),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 (R u84 Z1225 84) 96),Z2233,Z3335⟩,⟨⟨(R u1 Z417 1),Z4165,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u125 Z1493 125),Z2368,Z3620⟩,⟨(R Z616 u80 80),(R u98 Z1828 98),(R Z2673 u20 20),Z3829⟩,⟨(R u84 Z952 84),Z2065,(R u125 Z2955 125),Z3938⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4097,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1285 u81 81) u90 90),Z2258,Z3437⟩,⟨Z460,(R u96 Z1643 96),Z2450,Z3686⟩,⟨(R u79 Z657 79),(R Z1901 u103 103),(R (R Z2724 u55 55) u61 61),Z3862⟩,⟨Z1026,Z2103,(R (R (R Z3017 u90 90) u114 114) u126 126),Z3959⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4125,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R Z1367 u59 59),Z2283,Z3524⟩,⟨Z532,(R u98 Z1730 98),Z2512,Z3737⟩,⟨Z717,(R u98 Z1949 98),Z2782,Z3886⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2151 98),(R u127 (R u125 Z3161 125) 127),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),(R u63 Z3267 63)⟩,⟨⟨Z382,Z4153,Z382,Z382⟩,Z1452,Z2337,Z3582⟩,⟨Z579,(R Z1794 u103 103),(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,Z2912,Z3923⟩⟩,⟨⟨⟨Z150,Z4081,Z150,Z150⟩,Z1236,Z2240,Z3343⟩,⟨(R u1 Z424 1),Z1507,(R Z2378 u126 126),Z3637⟩,⟨Z626,(R u98 Z1839 98),Z2681,Z3835⟩,⟨(R Z969 u81 81),Z2074,Z2965,Z3944⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4101 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2266,Z3471⟩,⟨Z486,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2459,Z3704⟩,⟨Z669,(R u34 Z1911 34),(R u125 Z2744 125),Z3873⟩,⟨Z1038,Z2115,(R Z3092 u59 59),Z3985⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4130,(R u39 Z304 39),(R u39 Z304 39)⟩,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3539⟩,⟨(R u79 Z543 79),(R u98 Z1736 98),(R (R Z2538 u81 81) u114 114),Z3756⟩,⟨(R Z721 u80 80),(R u39 Z1965 39),Z2859,Z3901⟩,⟨(R u18 Z1087 18),(R u98 Z2158 98),(R u127 (R u125 Z3165 125) 127),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4032,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1135,Z2172,Z3197⟩,⟨⟨(R u79 Z328 79),Z4136,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1398,Z2309,Z3553⟩,⟨(R u79 Z551 79),(R u39 Z1752 39),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R u39 Z1984 39) u55 55),(R Z2881 u55 55),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,Z2224,Z3318⟩,⟨⟨(R Z400 u80 80),Z4158,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1470 u61 61),Z2348,Z3594⟩,⟨Z595,(R u34 Z1802 34),Z2647,Z3813⟩,⟨Z934,Z2053,(R (R Z2935 u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨Z194,Z4089,Z194,Z194⟩,Z1248,Z2250,Z3399⟩,⟨(R u65 Z441 65),(R Z1521 u32 32),(R u63 (R u39 Z2390 39) 63),Z3654⟩,⟨(R u79 Z645 79),(R u39 Z1866 39),Z2700,Z3848⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2086,Z2972,Z3951⟩⟩,⟨⟨⟨Z249,Z4118,Z249,Z249⟩,Z1342,Z2272,Z3495⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3719⟩,⟨Z694,(R u98 Z1932 98),Z2757,Z3879⟩,⟨Z1048,(R u34 Z2128 34),Z3113,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1154 u55 55),(R Z2195 u59 59),(R Z3201 u61 61)⟩,⟨⟨(R u79 Z343 79),(R Z4140 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 (R u84 Z1425 84) 96),Z2329,Z3569⟩,⟨Z558,(R u39 Z1764 39),Z2604,Z3773⟩,⟨Z788,(R u39 Z2015 39),Z2898,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u84 Z1214 84),Z2229,Z3327⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1481,Z2359,Z3604⟩,⟨(R Z612 u80 80),Z1824,Z2664,Z3826⟩,⟨(R Z940 u20 20),(R Z2059 u103 103),(R u125 Z2945 125),Z3935⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4094,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1274,Z2255,Z3427⟩,⟨(R u65 Z449 65),(R u63 Z1568 63),Z2435,Z3682⟩,⟨Z653,Z1886,Z2719,Z3859⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2093,Z2991,Z3956⟩⟩,⟨⟨⟨Z275,Z4122,Z275,Z275⟩,(R Z1363 u59 59),Z2276,Z3505⟩,⟨Z521,(R u98 (R u65 Z1694 65) 98),Z2488,Z3725⟩,⟨Z705,(R u98 Z1943 98),Z2768,Z3883⟩,⟨(R (R Z1070 u81 81) u86 86),Z2140,(R (R Z3120 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4042,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R Z1176 u95 95),Z2205,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z373,Z4147,Z373,Z373⟩,(R u96 (R u84 Z1438 84) 96),Z2333,Z3577⟩,⟨Z571,Z1780,(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R (R Z798 u15 15) u32 32),(R u39 Z2020 39),(R (R Z2909 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 (R u84 Z1226 84) 96),Z2235,Z3337⟩,⟨⟨(R u1 Z420 1),(R Z4166 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1494 u95 95),Z2370,Z3632⟩,⟨(R Z617 u80 80),(R u98 Z1836 98),Z2678,Z3830⟩,⟨Z961,Z2067,(R u125 Z2956 125),(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z218,Z4098,Z218,Z218⟩,(R (R Z1286 u81 81) u90 90),Z2259,Z3439⟩,⟨Z471,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2453,Z3688⟩,⟨(R u79 Z658 79),Z1905,(R (R Z2726 u55 55) u61 61),Z3864⟩,⟨Z1027,Z2106,Z3071,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4127,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1370,Z2285,Z3525⟩,⟨(R Z533 u15 15),(R u98 Z1731 98),Z2513,Z3738⟩,⟨(R Z718 u80 80),Z1955,(R (R (R Z2801 u86 86) u114 114) u126 126),Z3895⟩,⟨(R Z1075 u81 81),(R u98 Z2152 98),(R u127 (R u125 Z3162 125) 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨⟨Z383,Z4154,Z383,Z383⟩,Z1453,Z2339,Z3586⟩,⟨Z588,(R Z1795 u103 103),(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),Z2030,Z2920,Z3924⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,Z1239,Z2241,Z3368⟩,⟨(R u1 Z426 1),Z1509,(R Z2379 u126 126),Z3639⟩,⟨Z627,(R u98 Z1840 98),(R u84 Z2682 84),Z3837⟩,⟨(R u84 (R u82 Z997 82) 84),Z2076,Z2966,Z3945⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4102 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2267,Z3488⟩,⟨Z492,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2460,Z3706⟩,⟨Z671,(R u34 Z1916 34),(R Z2749 u119 119),Z3874⟩,⟨Z1039,Z2117,(R Z3093 u59 59),Z3990⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4131,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3540⟩,⟨(R u79 Z544 79),(R u98 Z1739 98),(R (R Z2539 u81 81) u114 114),Z3758⟩,⟨(R Z723 u80 80),(R u39 Z1971 39),Z2871,Z3902⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),(R u127 (R u125 Z3166 125) 127),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4033 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1141,Z2179,(R Z3198 u61 61)⟩,⟨⟨(R u79 Z331 79),Z4137,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1404,(R u125 Z2312 125),Z3559⟩,⟨(R u79 Z555 79),(R u39 Z1753 39),Z2594,Z3763⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2011,(R Z2882 u55 55),Z3910⟩⟩,⟨⟨⟨Z113,Z4054,Z113,Z113⟩,Z1198,Z2226,Z3323⟩,⟨⟨(R Z401 u80 80),Z4159,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1471 u61 61),Z2349,Z3595⟩,⟨Z599,(R u34 Z1810 34),Z2652,Z3816⟩,⟨Z935,Z2054,(R (R Z2938 u59 59) u61 61),Z3931⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4091,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1251,Z2252,Z3412⟩,⟨(R u65 Z443 65),(R u96 Z1529 96),(R u63 Z2394 63),Z3665⟩,⟨(R u79 Z646 79),(R u39 Z1867 39),Z2706,Z3849⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2088,Z2977,Z3952⟩⟩,⟨⟨⟨Z261,Z4119,Z261,Z261⟩,Z1344,Z2273,Z3496⟩,⟨Z515,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3721⟩,⟨Z695,(R u98 Z1936 98),Z2761,Z3880⟩,⟨Z1063,(R u34 Z2131 34),Z3117,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1155 u55 55),(R Z2196 u59 59),(R u63 Z3235 63)⟩,⟨⟨(R Z349 u103 103),Z4141,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u96 Z1426 96),Z2330,Z3572⟩,⟨Z562,(R u39 Z1765 39),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z790,(R u39 Z2016 39),Z2904,Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1216 96),Z2230,Z3328⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,(R u125 Z1482 125),Z2362,Z3611⟩,⟨(R Z613 u80 80),(R u98 Z1826 98),(R Z2670 u20 20),Z3827⟩,⟨(R u84 Z950 84),(R Z2060 u103 103),Z2947,Z3936⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4095,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1277,Z2256,Z3432⟩,⟨(R u65 Z450 65),(R u63 Z1571 63),Z2446,Z3683⟩,⟨Z654,Z1887,(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨Z1023,Z2094,Z2994,Z3957⟩⟩,⟨⟨⟨Z282,(R Z4123 u126 126),Z282,Z282⟩,(R Z1364 u59 59),Z2277,Z3517⟩,⟨Z522,(R u98 (R u65 Z1695 65) 98),Z2499,Z3733⟩,⟨Z707,(R u98 Z1944 98),Z2776,Z3884⟩,⟨(R (R Z1071 u81 81) u86 86),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),Z2211,(R u63 Z3265 63)⟩,⟨⟨Z377,Z4149,Z377,Z377⟩,(R u96 Z1439 96),Z2335,Z3578⟩,⟨Z572,Z1781,Z2623,Z3794⟩,⟨(R (R Z801 u15 15) u32 32),(R u39 Z2021 39),(R (R Z2910 u119 119) u128 128),Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1228 96),Z2236,Z3339⟩,⟨⟨(R u1 Z421 1),(R Z4167 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1500,(R Z2376 u126 126),Z3633⟩,⟨Z618,(R u98 Z1837 98),Z2679,Z3831⟩,⟨Z962,Z2068,(R u125 Z2957 125),Z3941⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1290 18),Z2261,Z3458⟩,⟨Z472,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2456,Z3697⟩,⟨(R u79 Z659 79),(R u34 Z1906 34),(R u125 Z2731 125),Z3866⟩,⟨Z1032,Z2112,Z3085,Z3981⟩⟩,⟨⟨⟨Z300,Z4128,Z300,Z300⟩,Z1375,Z2289,Z3536⟩,⟨(R Z534 u15 15),(R u98 Z1732 98),Z2525,Z3739⟩,⟨(R Z719 u80 80),(R u39 Z1959 39),(R (R (R Z2804 u86 86) u114 114) u126 126),Z3896⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),(R u127 (R u125 Z3163 125) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R (R Z2221 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨⟨Z389,Z4155,Z389,Z389⟩,Z1455,Z2341,Z3589⟩,⟨Z590,Z1799,(R Z2643 u119 119),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,Z2922,Z3926⟩⟩,⟨⟨⟨Z172,Z4083,Z172,Z172⟩,Z1242,Z2242,Z3380⟩,⟨(R u65 Z434 65),Z1510,(R Z2380 u126 126),Z3641⟩,⟨Z628,Z1852,Z2690,Z3840⟩,⟨(R u84 (R u82 Z998 82) 84),Z2077,Z2968,Z3947⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),Z2268,Z3489⟩,⟨Z498,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2472,Z3707⟩,⟨Z674,(R u34 Z1917 34),Z2753,Z3875⟩,⟨Z1043,(R u34 Z2119 34),(R Z3094 u59 59),Z3995⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z4132 u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3542⟩,⟨(R u79 Z545 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u79 Z761 79),(R (R u39 Z1979 39) u55 55),Z2872,Z3905⟩,⟨(R u18 Z1093 18),(R u98 Z2161 98),(R (R u125 Z3175 125) u126 126),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1151 u55 55),(R Z2191 u59 59),(R Z3199 u61 61)⟩,⟨⟨(R u79 Z334 79),Z4138,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1410,(R u125 Z2321 125),Z3560⟩,⟨(R u79 Z556 79),Z1754,Z2597,Z3765⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u39 Z2013 39),(R Z2883 u55 55),Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1208 u20 20) u32 32),Z2227,Z3324⟩,⟨⟨(R Z403 u80 80),Z4160,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1473 u61 61),Z2356,Z3596⟩,⟨Z607,(R u34 Z1811 34),Z2653,Z3817⟩,⟨Z937,Z2055,(R u125 Z2943 125),Z3932⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4092,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1259,Z2253,Z3418⟩,⟨(R u65 Z446 65),(R (R (R Z1551 u86 86) u90 90) u126 126),(R u63 (R u39 Z2396 39) 63),Z3679⟩,⟨(R u79 Z647 79),(R u39 Z1868 39),Z2707,Z3854⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2089,Z2978,Z3953⟩⟩,⟨⟨⟨Z262,Z4120,Z262,Z262⟩,Z1349,Z2274,Z3498⟩,⟨Z516,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3722⟩,⟨Z703,(R u98 Z1937 98),Z2762,Z3881⟩,⟨Z1064,(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4040,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1158,Z2198,(R u63 Z3236 63)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u96 Z1427 96),Z2331,Z3574⟩,⟨Z565,Z1766,(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z792,(R u39 Z2017 39),(R (R Z2906 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1217 96),Z2231,Z3333⟩,⟨⟨(R u1 Z414 1),(R Z4164 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u125 Z1483 125),Z2364,Z3613⟩,⟨(R Z614 u80 80),(R u98 Z1827 98),(R Z2671 u20 20),Z3828⟩,⟨(R u84 Z951 84),Z2064,Z2948,Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4096,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1282 u81 81) u90 90),Z2257,Z3433⟩,⟨(R u65 Z452 65),(R (R Z1574 u15 15) u32 32),Z2448,Z3684⟩,⟨(R u79 Z656 79),(R Z1900 u103 103),(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨Z1025,Z2102,(R (R (R Z3016 u90 90) u114 114) u126 126),Z3958⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,(R Z1366 u59 59),Z2280,Z3521⟩,⟨Z528,(R u34 (R Z1729 u2 2) 34),Z2511,Z3735⟩,⟨Z716,(R u98 Z1948 98),Z2779,Z3885⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2148 98),(R Z3123 u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4045,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨⟨Z378,(R Z4151 u126 126),Z378,Z378⟩,Z1447,Z2336,Z3579⟩,⟨Z575,Z1792,Z2636,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,(R Z2911 u128 128),Z3922⟩⟩,⟨⟨⟨Z146,(R Z4064 u126 126),Z146,Z146⟩,Z1235,Z2239,Z3341⟩,⟨(R u1 Z423 1),Z1506,Z2377,Z3635⟩,⟨Z625,(R u98 Z1838 98),(R u84 Z2680 84),Z3833⟩,⟨Z963,Z2070,(R Z2962 u123 123),Z3943⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1293 18),Z2262,Z3469⟩,⟨(R Z484 u2 2),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2458,Z3703⟩,⟨(R u79 Z660 79),(R u34 Z1910 34),(R u125 Z2735 125),Z3868⟩,⟨Z1037,Z2114,Z3086,Z3983⟩⟩,⟨⟨⟨Z303,Z4129,Z303,Z303⟩,(R (R Z1389 u95 95) u123 123),Z2294,Z3538⟩,⟨(R u79 Z539 79),(R u98 Z1735 98),(R (R Z2537 u81 81) u114 114),Z3741⟩,⟨(R Z720 u80 80),(R u39 Z1962 39),(R (R (R Z2805 u86 86) u114 114) u126 126),Z3900⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),(R u127 (R u125 Z3164 125) 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4049 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1185,(R (R Z2222 u111 111) u123 123),(R u63 Z3272 63)⟩,⟨⟨Z395,Z4156,Z395,Z395⟩,Z1464,Z2343,Z3591⟩,⟨Z593,(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3808⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2051,(R (R Z2933 u59 59) u61 61),Z3927⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4084,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1245,Z2243,Z3392⟩,⟨(R u65 Z437 65),Z1519,(R u63 Z2385 63),Z3644⟩,⟨Z637,(R u39 Z1854 39),(R u84 Z2691 84),Z3842⟩,⟨(R u84 (R u82 Z999 82) 84),Z2080,Z2969,Z3948⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4115,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1311,Z2270,Z3491⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1663 1) 34),(R (R Z2482 u111 111) u128 128),Z3716⟩,⟨Z675,(R u34 Z1922 34),Z2755,Z3876⟩,⟨Z1044,(R u34 Z2122 34),(R Z3096 u59 59),Z3997⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4133,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1394,(R Z2302 u61 61),Z3543⟩,⟨Z547,Z1746,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R u39 Z1982 39) u55 55),Z2878,Z3907⟩,⟨(R u18 Z1094 18),Z2166,Z3194,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
