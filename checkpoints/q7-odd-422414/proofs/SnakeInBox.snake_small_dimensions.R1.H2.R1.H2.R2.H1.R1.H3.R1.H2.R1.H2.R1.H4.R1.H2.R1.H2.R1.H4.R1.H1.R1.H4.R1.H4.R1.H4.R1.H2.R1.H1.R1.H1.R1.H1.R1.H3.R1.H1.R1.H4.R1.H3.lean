import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951865233436) (lf 90119) (lf 90119)) (lf 4094009387) (lf 14832804051) (lf 13872528070710125199416)) (node (node (lf 9731956875) (lf 15033983072) (lf 9731956875) (lf 9731956875)) (lf 11437260579666835947542) (lf 136903761928345) (lf 3178773)) (node (node (lf 10256632912558071889926) (lf 138554572243056) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 811075) (lf 6376087631) (lf 3490127)) (node (lf 121508719730837) (lf 7315497035) (lf 15772246187) (lf 3449251))) (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 52232641470535) (lf 1990875)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 136901614297241) (lf 12765570287955625000986) (lf 3309861)) (node (lf 7896026202252887867526) (lf 56630151028807) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 53328528777233) (lf 13893189830) (lf 131957302051020) (lf 3539327))) (node (node (node (lf 1812062219) (lf 12214362166) (lf 1812062219) (lf 1812062219)) (lf 1974449) (lf 53332287348821) (lf 16980484285)) (node (node (lf 5570224147) (lf 123159932829786) (lf 5570224147) (lf 5570224147)) (lf 12685107355) (lf 53332555816989) (lf 3359031)) (node (lf 972878684850667668) (lf 8486430125394151096454) (lf 127558852821190) (lf 3408231)) (node (lf 15503581351) (lf 7583932433) (lf 64329148555347) (lf 138548129792016))) (node (node (node (lf 15944059559947) (lf 117660227125306) (lf 15944059559947) (lf 15944059559947)) (lf 133602945163411) (lf 103972048137830297449857048) (lf 3187075)) (node (node (lf 46731190542357) (lf 15704342629) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021021) (lf 121510733389981) (lf 3326269)) (node (lf 120407060603019) (lf 58829979607051) (lf 136904835915977) (lf 3441009)) (node (lf 25841543503883) (lf 133605092925651) (lf 66528306159669) (lf 133051108442136)))) (node (node (node (node (lf 1204359) (lf 11677319203) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 16443449557) (lf 136905641107641)) (node (node (lf 113809185431687) (lf 15704342595) (lf 113809185431687) (lf 113809185431687)) (lf 101167352135830) (lf 9150562459341049888920) (lf 3293463)) (node (lf 10268893319) (lf 1859779) (lf 53332555800609) (lf 3342675)) (node (lf 990895282651873428) (lf 14832738507) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 10134610055) (lf 113261375242286) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 12617996333166656798742) (lf 1794235)) (node (node (lf 3288604689) (lf 133054732320846) (lf 3288604689) (lf 3288604689)) (lf 1531963) (lf 14832853195) (lf 3326251)) (node (lf 48932092846103) (lf 56630151012359) (lf 133056612294850) (lf 3318163)) (node (lf 352291) (lf 113813011087502) (lf 70926084186217) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 66526963769431) (lf 1139544861982818492)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 68725987057749) (lf 3506487)) (node (lf 32437539397651) (lf 7047028807) (lf 127008761233574) (lf 3228009)) (node (lf 127005875298439) (lf 7584096273) (lf 1666395641519685682) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 126456320278586) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 123709622509769) (lf 3293443)) (node (node (lf 117108525670547) (lf 16912449637) (lf 117108525670547) (lf 117108525670547)) (lf 4228341807) (lf 123709890863261) (lf 3195205)) (node (lf 14698111115) (lf 129206509478091) (lf 16175145161) (lf 3359091)) (node (lf 58827831894059) (lf 133605092909203) (lf 68727597867061) (lf 95667980976156)))) (node (node (node (node (lf 1597587) (lf 13825064995) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 9003002018649834406036) (lf 136905573990584)) (node (node (lf 11745222795) (lf 16241279043) (lf 11745222795) (lf 11745222795)) (lf 31339772813337) (lf 52233044189267) (lf 3522841)) (node (lf 118209782161559) (lf 1679555) (lf 15101296856) (lf 3473751)) (node (lf 10335993998) (lf 1062970472097464460) (lf 68727060930605) (lf 3506557))) (node (node (node (lf 13355901063) (lf 11677769774) (lf 13355901063) (lf 13355901063)) (lf 1369155862660481040) (lf 119311441649815) (lf 68727329366077)) (node (node (lf 792713258540826760) (lf 123159664394326) (lf 792713258540826760) (lf 792713258540826760)) (lf 11584834534455804051498) (lf 120410684874907) (lf 3440943)) (node (lf 101715094462613) (lf 118211393167559) (lf 958565) (lf 3473761)) (node (lf 1368103) (lf 6510207049) (lf 13577380161132188991536) (lf 117657408552976))) (node (node (node (lf 10403029131) (lf 128655075131446) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 66526963769429) (lf 210015311609918)) (node (node (lf 14161207443) (lf 15033213024) (lf 14161207443) (lf 14161207443)) (lf 68723570860077) (lf 105181121517887267174711324) (lf 3309881)) (node (lf 50031738707987) (lf 15638012103) (lf 66527500755017) (lf 3391851)) (node (lf 1908903) (lf 63228026200147) (lf 134706483716275) (lf 113259898847256))) (node (node (node (lf 112160656171146) (lf 136351925076026) (lf 112160656171146) (lf 112160656171146)) (lf 7852204085) (lf 119311441666201) (lf 3449251)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 12617973936) (lf 8265136760400524181660) (lf 3342661)) (node (lf 33537319477275) (lf 120410416439435) (lf 59930564976683) (lf 3178869)) (node (lf 102816082649227) (lf 8929206034056095482002) (lf 139104933028083) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 11142112670088899641358) (lf 48934106587159) (lf 2072811)) (node (node (lf 13892706439) (lf 16913031292) (lf 13892706439) (lf 13892706439)) (lf 1405189058262892568) (lf 51133398278171) (lf 3178789)) (node (lf 12282159239) (lf 1745101) (lf 1859683) (lf 3211609)) (node (lf 1228942) (lf 5302181903) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 133052584837166) (lf 84122371432583) (lf 84122371432583)) (lf 11879702673) (lf 118761685926038) (lf 14020102025498824769596)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 103916399648923) (lf 1810525) (lf 3162419)) (node (lf 119309428007061) (lf 118211393151111) (lf 1612345848116297798) (lf 3260771)) (node (lf 56628540137479) (lf 6510206993) (lf 16175169712) (lf 128652524994576))) (node (node (node (lf 13624270987) (lf 138550679928886) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 8658034801)) (node (node (lf 7748434236364146507923) (lf 133055940280416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11658617006051033448476) (lf 123709890977949) (lf 3473723)) (node (lf 12550643867) (lf 50033081294923) (lf 13282196226605860028488) (lf 3342701)) (node (lf 1515657) (lf 63228026183699) (lf 1099011914909499570) (lf 10201374744))) (node (node (node (lf 43433863553039) (lf 14362001475) (lf 43433863553039) (lf 43433863553039)) (lf 31339772796951) (lf 136903762026649) (lf 3383707)) (node (node (lf 47830433718279) (lf 136355146301546) (lf 47830433718279) (lf 47830433718279)) (lf 12617973936) (lf 6510338139) (lf 3162443)) (node (lf 86322065875085) (lf 8634058123378647646346) (lf 1630362445917274154) (lf 3252619)) (node (lf 128654538793098) (lf 7852433491) (lf 2039929) (lf 123155772080156))))) (node (node (node (node (node (lf 286727) (lf 133051376877596) (lf 286727) (lf 286727)) (lf 3020251149) (lf 16443416787) (lf 13872528070710125068344)) (node (node (lf 96216999387275) (lf 1597541) (lf 96216999387275) (lf 96216999387275)) (lf 11437260579666835849238) (lf 9150593986187843240136) (lf 3293461)) (node (node (lf 10256777027746147745798) (lf 136355683172466) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1630403) (lf 6376054863) (lf 3162451)) (node (lf 121508719730829) (lf 761933) (lf 1062978719843958954) (lf 3539321))) (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 52232641470487) (lf 1990843)) (node (node (lf 1140973581) (lf 126457662455886) (lf 1140973581) (lf 1140973581)) (lf 1515673) (lf 12765570287955624935450) (lf 3326245)) (node (lf 1253401) (lf 56630687899719) (lf 133606435250403) (lf 3490139)) (node (lf 53328528744465) (lf 113813011087502) (lf 138554371817676) (lf 83572547584016))) (node (node (node (lf 2885804043) (lf 13087719478) (lf 2885804043) (lf 2885804043)) (lf 16174686353) (lf 66526426882133) (lf 16980353213)) (node (node (lf 3422773267) (lf 14630559834) (lf 3422773267) (lf 3422773267)) (lf 102816351084699) (lf 68725718605909) (lf 3408183)) (node (lf 972878684850667656) (lf 8486466154191170060422) (lf 127558852821158) (lf 3424615)) (node (lf 15503646887) (lf 7584096329) (lf 64329148424243) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 119859250413626) (lf 24740957921293) (lf 24740957921293)) (lf 102266796662930) (lf 123709622509781) (lf 3195139)) (node (node (lf 10182981059645553156114) (lf 16107044965) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16980091037) (lf 139103322218709) (lf 3350935)) (node (lf 12550627475) (lf 99739700883462732043010058) (lf 16712016103) (lf 3457393)) (node (lf 58827026571307) (lf 118211795902611) (lf 68727329415253) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 12214255651) (lf 1597575) (lf 1597575)) (lf 4094009357) (lf 14564368533) (lf 136904835801273)) (node (node (lf 11745239183) (lf 15705071722) (lf 11745239183) (lf 11745239183)) (lf 101167352037526) (lf 9150593986187843141784) (lf 3375385)) (node (lf 12282175639) (lf 630857) (lf 6510321697) (lf 3359063)) (node (lf 990895282651873420) (lf 15906480331) (lf 68726792478797) (lf 3391869))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 26941189365777) (lf 12617996332616565440534) (lf 1135040162709586106)) (node (node (lf 97316511015053) (lf 136353267253326) (lf 97316511015053) (lf 97316511015053)) (lf 33539064487963) (lf 121510733373595) (lf 3457325)) (node (lf 84628054144109948558278664) (lf 56630687883271) (lf 827491) (lf 3375457)) (node (lf 417827) (lf 6510207053) (lf 7584194665) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 123157516910646) (lf 5033517067) (lf 5033517067)) (lf 63225610018867) (lf 53332287348761) (lf 1056863)) (node (node (lf 10403094675) (lf 133055537627226) (lf 10403094675) (lf 10403094675)) (lf 33539064504349) (lf 68725987057741) (lf 3522871)) (node (lf 50029725442067) (lf 729161) (lf 1908841) (lf 3309929)) (node (lf 1035927981531652230) (lf 1728595) (lf 1666395090623021106) (lf 102264782405656))) (node (node (node (lf 112710479093899) (lf 128655343566906) (lf 112710479093899) (lf 112710479093899)) (lf 4094074931) (lf 136904298930391) (lf 3326211)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 4228309039) (lf 139103322218653) (lf 3227973)) (node (lf 14698373275) (lf 129207314784459) (lf 1925227) (lf 3391859)) (node (lf 58827026554891) (lf 8043744303020015894674) (lf 112434528969722038816768052) (lf 100066027552796)))) (node (node (node (node (lf 106662426919046) (lf 14362001443) (lf 106662426919046) (lf 106662426919046)) (lf 25841409253391) (lf 1761367) (lf 136904768684216)) (node (node (lf 13892706443) (lf 16241942642) (lf 13892706443) (lf 13892706443)) (lf 66524279136309) (lf 52233044189259) (lf 3391773)) (node (lf 12282159251) (lf 1745091) (lf 1843420) (lf 3490135)) (node (lf 10335993998) (lf 1695823) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 1450159) (lf 118211661586583) (lf 68727329235005)) (node (node (lf 96766755192972) (lf 14362124374) (lf 96766755192972) (lf 96766755192972)) (lf 11584834534455804051482) (lf 14698569883) (lf 3457327)) (node (lf 119307280507029) (lf 127007486189767) (lf 1892455) (lf 3490145)) (node (lf 30239724199943) (lf 7583948873) (lf 132507057856689) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 131953610063926) (lf 13624254603) (lf 13624254603)) (lf 63225610002451) (lf 53332287332377) (lf 8658067577)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 68723570860061) (lf 123709890978005) (lf 3359035)) (node (lf 50031738707979) (lf 15638143177) (lf 66528037642313) (lf 3457387)) (node (lf 1515697) (lf 63228026216531) (lf 134706483585203) (lf 117657945423896))) (node (node (node (lf 1171471) (lf 138550948364346) (lf 1171471) (lf 1171471)) (lf 7852236853) (lf 136903762043033) (lf 3482023)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 1540280) (lf 9298167940976811344028) (lf 3162439)) (node (lf 51129505521691) (lf 129206509461643) (lf 58830516477995) (lf 3277173)) (node (lf 129205167055019) (lf 1744981) (lf 139104933028053) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 11142112669538808283150) (lf 52232775721031) (lf 2072795)) (node (node (lf 113811198697607) (lf 117661569302606) (lf 113811198697607) (lf 113811198697607)) (lf 1515703) (lf 52232909905947) (lf 3195173)) (node (lf 14429642887) (lf 116561924391106) (lf 63229100089443) (lf 3359067)) (node (lf 10335993998) (lf 43435743043599) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 10268778631) (lf 136351119769646) (lf 10268778631) (lf 10268778631)) (lf 16174686383) (lf 118761685827734) (lf 14020102025498287898684)) (node (node (lf 3422724115) (lf 133055269191766) (lf 3422724115) (lf 3422724115)) (lf 12685107379) (lf 53332555817045) (lf 3277107)) (node (lf 119309428007049) (lf 127007486173319) (lf 1612345848116297766) (lf 3309923)) (node (lf 10846928735012479320070) (lf 7583948817) (lf 16175136944) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 12482797626) (lf 11476885643) (lf 11476885643)) (lf 92487031319405306755432466) (lf 66526963769369) (lf 8658034785)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 11658900734476825231388) (lf 139103053766869) (lf 3506491)) (node (lf 14698127515) (lf 58829979623499) (lf 136905372803303) (lf 3285391)) (node (lf 1908921) (lf 102157552558725185994768402) (lf 2007157) (lf 126454038577176))) (node (node (node (lf 43433863536651) (lf 14362894422) (lf 43433863536651) (lf 43433863536651)) (lf 31339772698647) (lf 136904298930377) (lf 3490059)) (node (node (lf 47832447000599) (lf 138554169589866) (lf 47832447000599) (lf 47832447000599)) (lf 581699) (lf 6510338135) (lf 3244363)) (node (lf 103914386186389) (lf 1679437) (lf 1630361895557480490) (lf 3375481)) (node (lf 128655344099466) (lf 7852466261) (lf 66528306077785) (lf 10469810204))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349911810076) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 14295916693) (lf 13872528070709319761976)) (node (node (lf 113809185431691) (lf 15435874371) (lf 113809185431691) (lf 113809185431691)) (lf 11437260579116744491030) (lf 8265118743802991411352) (lf 3162391)) (node (node (lf 10268893331) (lf 138554706460786) (lf 10268893331) (lf 10268893331)) (lf 1663171) (lf 1843297) (lf 3277139)) (node (lf 846763051944411276) (lf 893005) (lf 1941613) (lf 3187075))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (lf 96768768655502) (lf 12617996333166656897094) (lf 1925339)) (node (node (lf 2214731791) (lf 128656685744206) (lf 2214731791) (lf 2214731791)) (lf 2039993) (lf 12765570287405265141786) (lf 3162407)) (node (lf 48929945346069) (lf 56630687948871) (lf 128658297348290) (lf 3539291)) (node (lf 1297089471455658000) (lf 13893189774) (lf 138554573168844) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 113261912113206) (lf 5033287691) (lf 5033287691)) (lf 16174686353) (lf 48934106603545) (lf 139104664395965)) (node (node (lf 5570256915) (lf 126458467762266) (lf 5570256915) (lf 5570256915)) (lf 12550758555) (lf 68725718605901) (lf 3424567)) (node (lf 972878684850651272) (lf 1646665) (lf 1044962122311188646) (lf 3457383)) (node (lf 100617059360903) (lf 6510157841) (lf 1666395641519816786) (lf 10200834072))) (node (node (node (lf 42333143965709) (lf 123157785346106) (lf 42333143965709) (lf 42333143965709)) (lf 133053122240658) (lf 136903762043093) (lf 3260675)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 138551150198940) (lf 123709890928797) (lf 3547567)) (node (lf 14698111123) (lf 99740291179273090748661770) (lf 136905372803273) (lf 3482023)) (node (lf 58827831877675) (lf 133605361377491) (lf 68727329415221) (lf 138548666662936)))) (node (node (node (node (lf 1204363) (lf 12482723875) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 16443482325) (lf 136905574121688)) (node (node (lf 13892722831) (lf 16107044931) (lf 13892722831) (lf 13892722831)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3408153)) (node (lf 14429659287) (lf 11953940565911115726914) (lf 106390194929471084095537184) (lf 3408215)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 13355835527) (lf 119858445107246) (lf 13355835527) (lf 13355835527)) (lf 62125695688749) (lf 119311441748167) (lf 2072701)) (node (node (lf 792713258540826760) (lf 138552290541646) (lf 792713258540826760) (lf 792713258540826760)) (lf 33539064422427) (lf 14832853147) (lf 3359023)) (node (lf 84628054252200188107210772) (lf 98530627489893313900199942) (lf 860261) (lf 3408225)) (node (lf 811043) (lf 7583948877) (lf 62129722695729) (lf 13087408144))) (node (node (node (lf 80396297311661228071944203) (lf 12214640694) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 63225878454323) (lf 66526426882121) (lf 1056831)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 68723570860085) (lf 68725987057693) (lf 3211577)) (node (lf 50029725442059) (lf 860233) (lf 66528037642343) (lf 3342697)) (node (lf 1450151) (lf 50033618231379) (lf 16443662563) (lf 10201096216))) (node (node (node (lf 112710479126669) (lf 131953878499386) (lf 112710479126669) (lf 112710479126669)) (lf 7852171315) (lf 123709622509721) (lf 3350935)) (node (node (lf 116558434312338) (lf 131956831289446) (lf 116558434312338) (lf 116558434312338)) (lf 12685090993) (lf 139103053652125) (lf 3260741)) (node (lf 8043618171440365453450) (lf 120410282221707) (lf 59930565173323) (lf 3424627)) (node (lf 58827831861259) (lf 8929188018558074372242) (lf 112434676543674628493180980) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 14630469667) (lf 1105927) (lf 1105927)) (lf 11142112670088899674150) (lf 52232775721043) (lf 1121530463204868280)) (node (node (lf 113811198697611) (lf 16644595832) (lf 113811198697611) (lf 113811198697611)) (lf 66524279136281) (lf 52233044189211) (lf 3522845)) (node (lf 14429642899) (lf 1679561) (lf 1843416) (lf 3539287)) (node (lf 1261718) (lf 5302214727) (lf 110016382146554406048989228) (lf 3359103))) (node (node (node (lf 13745036271623) (lf 128654538260526) (lf 13745036271623) (lf 13745036271623)) (lf 11879702673) (lf 118761685926086) (lf 14020102025498824900700)) (node (node (lf 96766755192968) (lf 126458199326806) (lf 96766755192968) (lf 96766755192968)) (lf 11584834534455803985946) (lf 14698504347) (lf 3522863)) (node (lf 101715094462601) (lf 127008023060679) (lf 57731273482279) (lf 3514795)) (node (lf 56628540203047) (lf 5302198289) (lf 16175169768) (lf 123154966773776))) (node (node (node (lf 10403045515) (lf 133053121708086) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 66526426865689) (lf 8658067569)) (node (node (lf 14161240211) (lf 128657893703776) (lf 14161240211) (lf 14161240211)) (lf 68723570810909) (lf 123709890977997) (lf 3391803)) (node (lf 10537361555) (lf 14564270217) (lf 13282160193960349040712) (lf 3244397)) (node (lf 1450121) (lf 50033618214931) (lf 16309313715) (lf 119856968712216))) (node (node (node (lf 25839664226315) (lf 13825065027) (lf 25839664226315) (lf 25839664226315)) (lf 93091568025198314593337364) (lf 136904298930389) (lf 3514795)) (node (node (lf 47830433718291) (lf 131957099724906) (lf 47830433718291) (lf 47830433718291)) (lf 1540272) (lf 9298167940976811278492) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 8043708269824413548682) (lf 1630362445917470794) (lf 3309941)) (node (lf 129204361715851) (lf 5973385299) (lf 138554908754132) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 16107044899) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 52232775720983) (lf 2072763)) (node (node (lf 13892968591) (lf 119860592590926) (lf 13892968591) (lf 13892968591)) (lf 12416639129) (lf 50033349713947) (lf 3227941)) (node (lf 14429905047) (lf 1630279) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 18143888220177) (lf 12322848423038629232654) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 1138699) (lf 138550143057966) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 118211594469526) (lf 16980549821)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (lf 103916399583387) (lf 53332555817037) (lf 3309875)) (node (lf 828746454143238280) (lf 127008023044231) (lf 1612345848116068390) (lf 3342691)) (node (lf 10847144907794593103878) (lf 7584096333) (lf 132506990739632) (lf 133050571571216))) (node (node (node (lf 13624369291) (lf 13087752250) (lf 13624369291) (lf 13624369291)) (lf 102816619585683) (lf 66526426767385) (lf 8657969249)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 12685107357) (lf 121510733455517) (lf 3522875)) (node (lf 102814874558611) (lf 58829979639883) (lf 132506789404873) (lf 3375473)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 68727597867123) (lf 128653061865496))) (node (node (node (lf 43433863536647) (lf 14630469699) (lf 43433863536647) (lf 43433863536647)) (lf 30239992635415) (lf 123709622395033) (lf 3326221)) (node (node (lf 47832446984211) (lf 133057014022256) (lf 47832446984211) (lf 47832446984211)) (lf 614467) (lf 6510338127) (lf 3342667)) (node (lf 121506572230805) (lf 630859) (lf 15906726115) (lf 3408249)) (node (lf 1053944579064422538) (lf 7852499029) (lf 66528306077753) (lf 126454307012636))))) (node (node (node (node (node (lf 1138823) (lf 138548935098396) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 14832836821) (lf 136905641238745)) (node (node (lf 9731956871) (lf 15436636262) (lf 9731956871) (lf 9731956871)) (lf 101167352135846) (lf 9150593986187843240088) (lf 3277079)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 1728707) (lf 6510321753) (lf 3293523)) (node (lf 990878240020267148) (lf 7315628109) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (lf 96218677297294) (lf 12617996333166656897046) (lf 1925307)) (node (node (lf 3288473615) (lf 131955220676686) (lf 3288473615) (lf 3288473615)) (lf 16711622809) (lf 121510733439131) (lf 3326247)) (node (lf 48930482233367) (lf 47834057990151) (lf 133056343859394) (lf 3244381)) (node (lf 319523) (lf 13893157006) (lf 1974385) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 117659958689846) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 53332287348809) (lf 139104127525053)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 846779546229620890) (lf 68725718605853) (lf 3473719)) (node (lf 1269787) (lf 598087) (lf 127558852591782) (lf 3211625)) (node (lf 127005338427527) (lf 7583899665) (lf 1666395641519816754) (lf 95667712540696))) (node (node (node (lf 9887797121271134814221) (lf 12483076154) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 133053390676114) (lf 119311441764505) (lf 3285391)) (node (node (lf 117108257235091) (lf 16643981413) (lf 117108257235091) (lf 117108257235091)) (lf 4228341815) (lf 139103322218701) (lf 3178821)) (node (lf 12550627467) (lf 120410416455883) (lf 16712081641) (lf 3539313)) (node (lf 32438747488267) (lf 120410953375891) (lf 68727597867093) (lf 10469269532)))) (node (node (node (node (lf 1597579) (lf 1597475) (lf 1597579) (lf 1597579)) (lf 90673421238059478307651596) (lf 14832803989) (lf 136905574121656)) (node (node (lf 113811198713999) (lf 16107724912) (lf 113811198713999) (lf 113811198713999)) (lf 1515577) (lf 1794139) (lf 3490073)) (node (lf 118207768879239) (lf 1646787) (lf 15101296856) (lf 3424599)) (node (lf 10403111055) (lf 14832738445) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 119311441748119) (lf 68727329366109)) (node (node (lf 79724123619464) (lf 119861129461846) (lf 79724123619464) (lf 79724123619464)) (lf 32439015923739) (lf 14698569931) (lf 3408175)) (node (lf 84628054252200188107210760) (lf 98531217785703672605851654) (lf 893029) (lf 3440993)) (node (lf 1315106070263595042) (lf 5302231057) (lf 7584161841) (lf 113259361976336))) (node (node (node (lf 9597722763) (lf 126456051843126) (lf 9597722763) (lf 9597722763)) (lf 32439284424723) (lf 66526426882073) (lf 778303)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (lf 33539064438813) (lf 68725718556701) (lf 3277113)) (node (lf 50031738724379) (lf 14564270279) (lf 62129454243913) (lf 3359083)) (node (lf 1515687) (lf 63227757764691) (lf 16443662515) (lf 13087473688))) (node (node (node (lf 112159850864778) (lf 133053390143546) (lf 112159850864778) (lf 112159850864778)) (lf 4094107701) (lf 136903762043081) (lf 3416479)) (node (node (lf 116558702747794) (lf 133056342933606) (lf 116558702747794) (lf 116558702747794)) (lf 12617973936) (lf 9298167940976811344076) (lf 3293509)) (node (lf 1286173) (lf 129207314800843) (lf 59930565173291) (lf 3506547)) (node (lf 90068884478223274941366282) (lf 8929206032956583854226) (lf 112434676557187076642734132) (lf 10469531676)))) (node (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (lf 11142112670088899674126) (lf 48934106587207) (lf 2072819)) (node (node (lf 11745222791) (lf 16912449603) (lf 11745222791) (lf 11745222791)) (lf 1405154423445291032) (lf 51133398278219) (lf 3178785)) (node (lf 118209782145171) (lf 1745097) (lf 15101296856) (lf 3178841)) (node (lf 1261710) (lf 5302214671) (lf 110016824881924623227781164) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 131953073193006) (lf 40133852274697) (lf 40133852274697)) (lf 16174686383) (lf 972895731106496662) (lf 14020102025498824900668)) (node (node (lf 96766755176584) (lf 128657222615126) (lf 96766755176584) (lf 96766755176584)) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3211569)) (node (lf 119309428007063) (lf 127008023109831) (lf 57731273252903) (lf 3162467)) (node (lf 56628003266567) (lf 7584096335) (lf 132506990739632) (lf 126453501706256))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 92484965266054652776169490) (lf 66526963769417) (lf 8658067553)) (node (node (lf 14161436819) (lf 131956428636256) (lf 14161436819) (lf 14161436819)) (lf 68723570745373) (lf 139103322218715) (lf 3440955)) (node (lf 10537361547) (lf 1663051) (lf 13282196222757368004680) (lf 3309933)) (node (lf 1908913) (lf 63227757748243) (lf 16309182643) (lf 123155503644696))) (node (node (node (lf 25839664226311) (lf 13826023502) (lf 25839664226311) (lf 25839664226311)) (lf 1499191) (lf 123709622493337) (lf 3547567)) (node (node (lf 30238247673863) (lf 133056611369066) (lf 30238247673863) (lf 30238247673863)) (lf 1507504) (lf 9298154428528259072156) (lf 3342663)) (node (lf 85837127663781805736280076) (lf 8634004080183119200394) (lf 1630362445917470762) (lf 3342709)) (node (lf 102266259726474) (lf 6241820755) (lf 138555110105300) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 16241279011) (lf 2617434119) (lf 2617434119)) (lf 792729753094504590) (lf 48934106488855) (lf 1990891)) (node (node (lf 7600842263877932630150) (lf 123159127523406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16711622839) (lf 12765570287955625001034) (lf 3260709)) (node (lf 118209782145159) (lf 47834058006599) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 53328528777241) (lf 113813078204559) (lf 139104396091597) (lf 3506559))) (node (node (node (lf 2885787659) (lf 102266795671606) (lf 2885787659) (lf 2885787659)) (lf 1450129) (lf 1777753) (lf 16980484317)) (node (node (lf 3422740499) (lf 138552827412566) (lf 3422740499) (lf 3422740499)) (lf 12685107371) (lf 68725987057755) (lf 3391797)) (node (lf 972861642219094152) (lf 7896134315035445444742) (lf 1612345298024710182) (lf 3359079)) (node (lf 12282355879) (lf 6510190609) (lf 1990771) (lf 136349106503696))) (node (node (node (lf 13624500363) (lf 113262180548666) (lf 13624500363) (lf 13624500363)) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3162371)) (node (node (lf 29139004497941) (lf 15435874405) (lf 29139004497941) (lf 29139004497941)) (lf 16980091067) (lf 139103053766861) (lf 3277117)) (node (lf 120407060603027) (lf 50033081278475) (lf 16175145191) (lf 3408241)) (node (lf 32438747504683) (lf 120410953392339) (lf 66528306159701) (lf 131951596797976))) (node (node (node (lf 9961593089371192508422) (lf 14631329882) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11437260579666835947558) (lf 136904298930329) (lf 3211535)) (node (node (lf 47832446984199) (lf 136355548954736) (lf 47832446984199) (lf 47832446984199)) (lf 680003) (lf 6376087639) (lf 3457359)) (node (lf 103914386186381) (lf 6241755211) (lf 15772442795) (lf 3424633)) (node (lf 3288703019) (lf 14564368595) (lf 13872528070710125199448) (lf 128653330300956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24263da822f105d 0x1ac239fc7970e7d 0x24363a1890b8f02 0x243e469854d11b5) (w 0x1f7a488c45b0fb5 0x244e47f88d708b6 0x2446478891111a5 0x1d8248ac7810efd)) (q (w 0xe9a3b0c77f0f02 0x148c2a049178052 0x246e238831a9233 0x1cba356c7970d59) (w 0x15342ff491d8f02 0x19e43ca8650923f 0x248e3cb877a9243 0x1e52492c0730749))) (q (q (w 0x194439587958f2e 0x1b4e3cb86d2924f 0x24a647683c90f6d 0x6bc37787290d41) (w 0x19cc3a2492b861a 0xa22497c53f125b 0x1e543bd4931839e 0x247c499c6510f2b)) (q (w 0x248e49186c0926b 0xa2249bc31d0741 0xcdc1d04939851e 0x24f61e487b89277) (w 0xe9249fc7970eb9 0x7cc113494180aa 0x25160da82149287 0x20024a3c3c90f7d)))) (q (q (q (w 0x19424a4c8c90982 0x4240cc494b8f3e 0x13e427d88ae929b 0x22c427f88c0929f) (w 0x7a410b494f929e 0x1ae63c286b892a3 0x254e0d782590d32 0x18da4aac11d0335)) (q (w 0x255e32985e9059a 0x153430287610b61 0x16d23b0c6530b0e 0x135c28949598b32) (w 0x257623e851492b7 0x6624afc47f0a29 0x4340ca4961821a 0x211a4b2c82b12c7))) (q (q (w 0x259e0ca810b021a 0x4a4b4c09d032d 0x274422496b90f6 0x244009496d9042) (w 0x1cca4b7c8211086 0x1d9437f47338e6a 0x25c612082f68dff 0x1b12380c7350e01)) (q (w 0x1e5c38d49738ce2 0x1b6a4bac72b0e37 0x1e3436a49778cea 0x25de4bb872292f3) (w 0x1e224bdc87f0025 0x2264009497d8e36 0x2606440801292ff 0x55c4c1c85d0025))))) (q (q (q (q (w 0xb94179498582aa 0x1e6e3cd8650930f 0xc6c4c4c4e70a25 0x262e28a847d08ee) (w 0x138e27384e30635 0x227248dc4671235 0x22ba4c6c82d013a 0x262a4c7c5010a06)) (q (w 0x22724c8c4ff10f6 0x1aca4c9c97b0126 0x24c44f49958ce6 0x24c00949979302) (w 0x13ec43d889b1333 0x140c458499b932e 0x266e4cd899d89fa 0x20ba356c6ad0f11))) (q (q (w 0xa0a4cfc89f013a 0x27441549a1851e 0x268e4cf84fb1136 0x269642384ff1091) (w 0x269e0b281690025 0x1b224d4c7970d81 0x1e0438746758cea 0x1c2e3cb870a9357)) (q (w 0x210c00949ad8ef6 0x26c63b2879c935f 0x864359c6510d66 0xa74085813c9367) (w 0x1ad633b86b4936b 0x26e638a89b78432 0x215a26fc4df0635 0x26ee42588470892)))) (q (q (q (w 0x66a4dec78d0f15 0x24c0cb49bf813a 0x1aea4e1c1671383 0x199e34f825b0cce) (w 0xc324e2c2331079 0xbac4e249c78dce 0x19b435149c590b2 0x2440cb466d835e)) (q (w 0x272608281948d47 0x13ec43049cb82c6 0x7c44c049cd90ca 0x24441449cf905e) (w 0x58c4bd49d18126 0x66a4e9c16b02ce 0x10f24eac1670122 0x1b0a4ebc303060e))) (q (q (w 0xa1415989d992f2 0x27760b2819493b7 0x1c344efc78d0e39 0x143a4f1c4a113c3) (w 0xcdc1d349e589c6 0x27a63a1853c93cf 0x27ae41e823b1201 0x27a24f6c4e30a25)) (q (w 0x156c45a49e98ce2 0x194c46d49ef9172 0x197446d49f18cae 0x242c36249f38cb2) (w 0x27d60eb86129217 0x2741d283890a25 0x1f9432a87de93ef 0xbdc23f89f493f3)))))) (q (q (q (q (q (w 0x60407749f5853a 0xc0c1a14181881e 0xc141c4831a93f7 0x6024fec5130742) (w 0x50c28881818192 0x5ec07749ff828a 0x6542058a018196 0xbcc08589b513fe)) (q (w 0xf4c46249ff853a 0x1522502c8ef1407 0x14f2503c3030612 0x209c0094a098a9a) (w 0x28364eb80129417 0x32c207817d01dd 0x284643b8012941f 0x1e7a509c51b11a9))) (q (q (w 0x196c47f479f8e6a 0x16ea4f9c9f311ae 0x19cc3b14a1586a6 0x20ac224883a8ec7) (w 0x237426388c0942f 0x1e5c3a74a198ff2 0xe9a50ec77b1437 0x152c2dd4a1f8676)) (q (w 0xb4c0f482b49443 0x152c2dd88d69447 0x1db63c0876c944b 0x1da23a7c93f0e9d) (w 0x16142db47978f2e 0x289e0ed85ba927f 0x15da514c339074d 0xf243d9474f8e9e)))) (q (q (q (w 0xc141d04a2b9192 0x2640094a2d8606 0x21240da88c4945f 0x28ce3c686c29463) (w 0x5540ca4a358ed6 0x28e63bd8604946f 0x1dfc31c86710f1d 0x46c08a80128eff)) (q (w 0x161c2dc88b89477 0xc41d34a3d8b0a 0x29064de877c947f 0x14fa521c6010c6a) (w 0x2302210c5cb0842 0x197a522c89f0a02 0x1434c8a478f0a 0x78c0f58a49835e))) (q (q (w 0x292e2ef860283d7 0x265a526c45b0c05 0x1e343b54a4f8132 0x171c51a828094a3) (w 0x10741404a538c9e 0x19bc3bd86c30c06 0x192c3b4876b0cf2 0x248c301441d8c9e)) (q (w 0x172421184150502 0x1076327864b083a 0x16d2211c1e90435 0x28d414247698b0a) (w 0x1d0252ac64f0b8e 0x18da3a0c76b0f1a 0x102c0774a578592 0x198432f80048817))))) (q (q (q (q (w 0x19860ad81968cbf 0x172252cc23b0b75 0x5944c04a5b8bba 0xa0c491860494bb) (w 0x29863c686ae94bf 0x7a441d46d58daa 0x13f44544a6390e2 0x13f44224a6591b2)) (q (w 0x13f446e4a679096 0x13f444e4a69915a 0xada522ca4509f2 0x86a535c64f04a2) (w 0x19dc36e4a6d836a 0x1b762ee86388cef 0x66a526c2951499 0x2641d24a6f81e2))) (q (q (w 0x29ce0da853e94e3 0x66253ac6d30f11 0x161431b4a778132 0x29ee1b783a494f3) (w 0x107253ec3bb11ad 0x29fe128841d8bba 0x2a0644f84fb1135 0x2a0e4ce894f06de)) (q (w 0x28e2542c3c9114d 0x15343024a878a9a 0x2a2e4ec827e9513 0x172a546c073042d) (w 0x15c0cb4a8f84a2 0x136c26f4a9180b6 0x220427e887689b7 0x2a064ce8a8089bf)))) (q (q (q (w 0x1daa536c64f14d9 0x27641584a9394c2 0x2a5e3b28752952b 0x7341114a998db2) (w 0x2a7612882b29537 0xad254fc1e90af1 0x1d4254cc5791532 0x2a8e3618aa18f1a)) (q (w 0x2a964c084fd1421 0xac2553c23f0159 0x29843a84aa98cee 0x1d46327857b042e) (w 0x210c5338093145d 0x265c27c8992945f 0x298652283930132 0x2192555c1b504fd))) (q (q (w 0x5940b1886309f2 0x2abe11485ba955b 0x2ac646984f91189 0x2ace46984fd1145) (w 0x1b9c381c7850e05 0x1dac3a18420956b 0x1abc358866f0ce2 0x1be2210c64f0436)) (q (w 0x1774456466f8f0a 0x26404e8a0a8df3 0x253604c894c8ed7 0x2a2255bc54b0c09) (w 0x6c41414a898c96 0x2aee2c3863a9573 0x65255ec02f0331 0xcc421d4abf8226))))))) (q (q (q (q (q (q (w 0x10042874ac188d2 0x1e043a14ac387fe 0x1e0619b83a88e87 0x10f2562c4d50635) (w 0xc6a563c02f0066 0x2741d24ac9880e 0x2b360b2819a9597 0x85429d856f0b61)) (q (w 0x16d40eb85b8959f 0x118c234831a95a3 0x2b5619c843c95a7 0xc6a56bc90b0429) (w 0x28cc38e4ad988f6 0x28ce123828c8e3b 0x183256dc4010635 0x134c5624add8bea))) (q (q (w 0x2b864db878295bf 0x10e4571c0d50329 0x2b9e069819495cb 0x113c3014ae9851a) (w 0x27641404aeb8bba 0x1452576c2b113b3 0x2bc626a8aef95a6 0x1d743588745159d)) (q (w 0x1b1c33c86710ce6 0x153414186c10d8a 0x6d4327864b052a 0x18340ed86108ce3) (w 0x19e60fa82268ce7 0xe82360ca970af1 0x1ab431d46c58606 0x192c0f48587042e)))) (q (q (q (w 0x2741d446ad8c9e 0x6d45708a88959f 0x13fc4b54a898c9e 0x24c41464ae192f6) (w 0x654579c0d31263 0x1f3c0094af58226 0x2be6235851495ef 0x193c535825113b1)) (q (w 0x29ae3c4863a93b3 0x20457dc23f0165 0x1452386e695fb 0xdc01a8a47861a) (w 0x4b409780e101ba 0x93c5244037833a 0x140446640e18492 0x10bc28a4aff9156))) (q (q (w 0x25ec2808a109603 0x2a261178a889607 0xbd4582c1d305e5 0x2c260408196960f) (w 0x2c2e42485011089 0x2c363e885010fa9 0xc5418c84890a29 0x227427f889a961f)) (q (w 0x152c3074b11931e 0x2c5606681989627 0x140c4b54b17832e 0xa6c1794b199422) (w 0x2c7623d85149637 0xc6c43d850310ed 0x2c7e28984d309aa 0x2c864528503116d))))) (q (q (q (q (w 0x2c8e3d885030f5d 0x2c9641485031055 0x2c9e45c8503114d 0x2ca643084ff10c5) (w 0x232446386711199 0x19c641687d5118a 0x2cae457814f0fe9 0x2b5e3278ad70509)) (q (w 0x2cb645a84ff1189 0x20b256bc1b515ad 0x1f52597c82b09fe 0x2322598c7d309fe) (w 0x2352599c8b909fe 0xcfa59ac8a509fa 0xc6427a4b37869e 0x24c0cc44f389e6))) (q (q (w 0x2ce61b783a089eb 0x180a333c667035d 0x17743cac6510f2a 0x2cf6493850c9677) (w 0x127c59fc9df0f31 0x195c25f8b418ca2 0x1c741404b4389f2 0xb9c1e982510942)) (q (w 0xd641af8a468e3b 0x2d1e2358438968b 0x172a5a4c38d0b45 0x10425a5c57b055e) (w 0x16da208c4330862 0x161c2ba4b4d8482 0x2d462ad85ba969f 0x2d4e1ea83cd148d)))) (q (q (q (w 0x2d5623e84770635 0x16d256cc47515b1 0x1d943904b579692 0xd742bd849f0ea6) (w 0x2d6619b843c8ea7 0x89a5adc4bf0945 0x1744a04a9b9536 0x12844ba850c9283)) (q (w 0x171439a876e92eb 0x1b8c37e476f8e46 0x2d7600283650cd6 0x1e9a5afc08d0331) (w 0x2040c84b618792 0x19d633a87128323 0x16ec41b4b638502 0x1c3c48e850c96cb))) (q (q (w 0x24761db88368e1f 0x2d9e0cf81570fd1 0x2da637883b10619 0x1c4a5b5c23f05ed) (w 0x19423cfc6510f3e 0x133459e4b6d8f32 0x20f417087e896df 0x2db2170c4bf0982)) (q (w 0x18d45b8c78b0f1a 0x2dd625f8b3c96e7 0x1e625bbc2dd05e5 0xc323ccc78b0f1a) (w 0x26c43a246f18de2 0x20dc2a685390ca2 0x39c23b81408e8b 0x1c4e39a871281cf)))))) (q (q (q (q (q (w 0x1e6632887990c75 0xadc4d8c6770f41 0x29d431d4b798ca2 0x1b2e37286ca96f7) (w 0x2df632882810f42 0x1fa25bfc0fb052a 0x209c4d34b8185a6 0x2e0e1698798934f)) (q (w 0x2e1621a80310871 0xea25c3c2d30565 0xa3c17b4b898062 0x16ec0ed82f69717) (w 0x18ea5c7c241171b 0x143a3c5c78d0f16 0xd0421a4b91887e 0x10fc21a4b93970a))) (q (q (w 0xe845388342972b 0x2e5e235850e8687 0x144a5ccc513105d 0x1e143734b9b871a) (w 0x14e2373c30d0e6e 0xa6c1434b9d8a9a 0x150c0e78612973f 0x70c2a14ba18ac6)) (q (w 0x1bac1864ba38ac6 0x2e9604683a48dd7 0x15042a18033067d 0x2ea60e88548974f) (w 0x156c3064bab8a82 0x28ee4138a3a975b 0x19545d7c6171079 0x2ece1b483429763)))) (q (q (q (w 0x144a5dac43f0a29 0x12e428b4bb78972 0x1bbe377830c9773 0x14e23cec79d0ca1) (w 0x41c3e34bbb8ab2 0x41e21f845b0872 0x1c8a55acab50619 0x26c432847238e6a)) (q (w 0x2ef649a88369363 0x20ca3a2c7451065 0xb9c4114bbd977a 0x2f0628a882e977f) (w 0x12825e1c9b10565 0x145259fc651167e 0x17fa5e2c513080e 0xcdc21a4bc78a96))) (q (q (w 0x2f2e2ad85b49793 0x652571c0d115c5 0x1540cc4bcd828e 0x20825e8c195179f) (w 0xa7c3084bd3853e 0x149e184852697ab 0xcfa1f5c30707d5 0xc1c1f7433f8606)) (q (w 0xdd6182837487df 0xfc21f6c30707d9 0xc0c1a043f1860e 0xde618283788683) (w 0x1daa1bbc30506ed 0xc0c59b476b8126 0x7be0d481ee966f 0x155248fc659123d))))) (q (q (q (q (w 0x14c42f645558a5a 0xd9617e83648bdb 0x155a1b1c2fd06c5 0x14b42ac45578a5a) (w 0x17be29885ee8ab3 0x96a2f5c5310bd5 0x6ac12c425b8356 0x95e0d5825684b3)) (q (w 0x165a0ddc1a70375 0x14bc2ca45978a5e 0xf6e17f83da8b2b 0x6f21eec2ff07b9) (w 0xbec19741bd834e 0xcb617d832c865f 0x147228fc1ad0a3d 0x6b4290451d835a))) (q (q (w 0x293632d8a4c8a43 0x2d6a33cc0910cf1 0x6ac4a94b5b89f2 0x2d7617e8b5c92a7) (w 0x7aa4edc2e713b5 0xbf45a241eb8352 0x2dd627c8b74968b 0x25d25a9c2ff16a5)) (q (w 0xc544fe497589f2 0x19a6334800497af 0x12335c66b0009 0x199400246638cc6) (w 0x13633d804c800b 0x6ba332c699035d 0x1a740d7467b8d36 0x1a6e34f81ae8d33)))) (q (q (q (w 0x83a0d7c6a1035d 0x1afc13a420f8d56 0x1a76374830c84eb 0x1942186c6ed0619) (w 0x1e3434946518f42 0x9d63c682748d27 0x1a3a107c765041d 0x1cd4026468f8e6a)) (q (w 0x1a463728690809b 0x1cda34ac6e50d29 0x1e14379469f8f0a 0x1a163c286848d43) (w 0x198a352c7850d49 0x1e1c33d46638f0e 0x1a763c3869c8cf7 0x1a62355c7790e91))) (q (q (w 0x1de437546998ef2 0x1b963ad87388d7f 0x1a6a002c75b0009 0x1d6c186469b8eb6) (w 0x1a0e3948682861b 0x1c1a344c7290d11 0x1ca433446e98e52 0x1bae39486ee8cd3)) (q (w 0x1a9a33ec6e30cf9 0x1b8c35446a78dc6 0x1b8637186e08d53 0x147a335c6e30cd5) (w 0xc0428e451f8602 0x148618085208a3b 0x147228fc52b0a3d 0x14ac290451d8a56)))))))) (q (q (q (q (q (q (q (w 0x1b8e18485248a43 0x4a376c3090025 0x220c00946ef901e 0x1c1e4ce89a28de7) (w 0x4a394c8870025 0x223c00947359126 0x1ce63f880128e6f 0x4a3a4c8950025)) (q (w 0x1eb4009475b9116 0x1de61748a228ecb 0x1c723c2c65716e9 0x110c375471d89fe) (w 0xe242874787889a 0x1e862d18ad08f1b 0x26764138bc50635 0x2e1a4d1c2e717a5))) (q (q (w 0x4744104a23829e 0x29d431b4b7585ce 0x2f660ea82f6970f 0xd025edc29d13fe) (w 0x66421e876b005a 0x9845ed848916ea 0x145441182e71042 0x209c29285d90c46)) (q (w 0x2f764ce83190c3e 0x2084505802b0519 0x664173819500aa 0x10bc31185d71046) (w 0xc645ee8ae307d6 0x183a571c99d0a2a 0x268c5eec2f703ae 0x2b8e57186231046)))) (q (q (q (w 0x1fa45efc4e90a25 0x2f865b689791446 0x1daa5f1c82d165e 0x10c40cc819501a6) (w 0x2f84280882913fa 0x2f8c28a82470632 0x188c123883d1046 0x209c29285d90c2e)) (q (w 0x2b8c30f882d133a 0x2f864c4883c8a4b 0x13a4250814f0fd1 0x252c39185130972) (w 0x10b43c64be38796 0xfa43b583a7074a 0x2f8c2808b2f1052 0x267429286231046))) (q (q (w 0x2db2292cae3105a 0xd745a0478d93be 0x2d5c305898695c7 0x20ec28a851309d2) (w 0x20f432a8653106e 0x267429286170c46 0x290448f45258c3e 0x2f8e2a8892a9683)) (q (w 0x267418c86170bed 0xa40904be58a4a 0xa1a5f3c197032a 0xb9c41082f7039a) (w 0x2e0431c4be99046 0x2fae25c84e91703 0x2fa449087890a26 0x14542358609165e))))) (q (q (q (q (w 0x20f431185cf1046 0x176c4ce8be50be2 0x34449845cf8a4a 0x2fa6156857897cb) (w 0x267441d865317c1 0x1454304898697db 0x17c4311851309d2 0x1af25f6c99d17da)) (q (w 0x2fb42e74bef8cd2 0x135428945258a4a 0x1496292899d0b9f 0x26b630189ad084d) (w 0x6225f6c3670685 0x2b425f8c2dd02b2 0x51c0cb4bf38b3e 0xde25fbc07317eb))) (q (q (w 0xe9c1d08bf980b2 0x2ff62d185b497f7 0x20dc5a78a970f39 0x25f42514bff906a) (w 0xb4c263814f0c76 0x300e01881989803 0x3016193831f148d 0x55c0cb804f030d)) (q (w 0x302628c8b4e980f 0x6540c380c901d9 0x302654b8c089817 0xd5c1ae893b1051) (w 0x1c263358708981b 0x151a607c2a305e5 0xc74608c54b0362 0x305618f8b529827)))) (q (q (q (w 0x262641e89891339 0x5b260bc3bb1051 0x2f6c5874c198012 0x149430f8835181a) (w 0x4740858b0e9837 0xa3c55b8b56983b 0x1c7c1448837122a 0x300425182610b0e)) (q (w 0x13a460d87e902da 0x187c41a848f0972 0x10fc41d8617107a 0x51c0cc80550a2a) (w 0xb9c4108c1d032a 0x144c311899d1046 0x20dc2c38798956f 0x157c5ab4799906a))) (q (q (w 0x2adc30f85250f32 0x13a43f482d30972 0x20f43118823133a 0x1e342514ab78c2e) (w 0x2ade55b85129803 0xbcc28984e905c9 0x208c1738821053e 0x307e2ad8b569837)) (q (w 0x13a43f482d30f32 0x308641e85130972 0x3082611c587106d 0x188c4118ab71836) (w 0x2674292861f0c2e 0x306e2da8836956f 0x267455b85cf1059 0x30860258362956f)))))) (q (q (q (q (q (w 0x10f2612c15b0fd1 0xe9c3b5811507d2 0x2cbc2808829066e 0xcf421e4b2f905a) (w 0x2adc3108b2e984f 0x307c41d4ab78a4a 0x2ec441e88370ca6 0x149430f882709c6)) (q (w 0xbd2292c513156e 0x2cbe1148ab78592 0x2d125d8c9bd0c71 0x161431a4c1f87b2) (w 0x25f64be84a09853 0xbca4d6c0fb1359 0x8a45c54c2b851e 0x53c4be8638985b))) (q (q (w 0x189c411497d85a6 0x18d41698587106a 0x15b431a4c2f8c72 0x1e5c4de849f0b8a) (w 0x17743bd877d0e36 0x24845ba88228adb 0x208c16986390f12 0x268c4114b758bba)) (q (w 0x288c2e184a09347 0x25e44ef8c318c72 0xb4c4908b6d0f12 0x170c31c4c33829e) (w 0x4640898a0a986b 0x30e63b58196986f 0x20ca61dc28f05e1 0x3ec2134c3d974e)))) (q (q (q (w 0x30f62a58c3c987f 0x26b2620c02b0025 0x1dfc30149ad852a 0x310e18f8b448eff) (w 0x1d5a622c6eb0e95 0x282a623c5950dd6 0x21c0cc4c4980b2 0x247c50e8b4e9897)) (q (w 0x66250ec5dd0a36 0x131c5ba4c4d8232 0x2dd630c8627107a 0x6624bec4c712f9) (w 0x163c4954c4f81e2 0x3c40ca4c518b22 0xbca62ac14718a7 0xf2c21c4c578592))) (q (q (w 0x131c0a78c3098b3 0x2f9606b8be49863 0xbca3b7c76f093d 0x8a417a4c5b853a) (w 0x17fc28d8c3c98bb 0x14a41ae856d0ede 0x25f44118627106a 0x20a4413882b07a6)) (q (w 0x180a2b6c8390bba 0x5b448a80d31272 0xb9c02a878f1042 0x208c0ca819917d6) (w 0x1774416862716ea 0x20da3b7c4e90fd2 0x17fc617854b16ae 0x1c7c38d89150f12))))) (q (q (q (q (w 0xda49cc4b90c5a 0x180c3d387830d22 0x2084505829515fa 0x3c460e811b022a) (w 0x128c0a3814d032a 0x1dbc41a835d1272 0x1fa42b6846d0f8e 0x20c425c84e9071e)) (q (w 0x26741bd8809104a 0x145421f882d1052 0x20ec29288390bba 0x1dbe016843c8adb) (w 0x26745f0856d0a25 0xa3c62b86388adb 0x17745b68b3b137a 0x20e4289843f0972))) (q (q (w 0x15b44c4883b0a4a 0x8142cb456d8a2a 0x16f249cc57b0aea 0x157c2da497d848a) (w 0x2ad655a83dc9313 0x277c2128395093d 0x2dd63cd8b6d1356 0x2f862a581b10a85)) (q (w 0x17042aac5550bfd 0x24e43cd89150a36 0x1a7435f87470eaa 0x2a841ae8ae307a2) (w 0x4343e3493996da 0x9143d34beb8872 0x30be1dc85b9183b 0x20d41ae851b0ae9)))) (q (q (q (w 0x2dd261ec5850b32 0x43421c4c5f87a6 0x2b8c631c3cb18c3 0x319e28c85ca98cb) (w 0x16e2634c66d0eb1 0x2d2c2524c6b848a 0x150c0e685ba9697 0x30f4419855f18db)) (q (w 0x14a45b68aa1123a 0x185c41c8619104e 0x129462a8426987b 0x247461e8c2e98df) (w 0xeac49c4c3d905a 0x30f441e49398762 0x31c62c38634987b 0xfba639c3cb0869))) (q (q (w 0x31d621d843501a2 0xb246074c77866a 0x16646174c798c72 0x18e4106859498f7) (w 0x20f42ee85958c6a 0xeac35f875518f6 0x26f441b88251062 0x20ec228845716da)) (q (w 0x116c3e38c65106a 0x20ec1db843f142e 0x31ee63d883c98fb 0x17fc31a854b0ed1) (w 0x245463d85dd18ff 0x31ee5b689bd0f36 0x18e4137858d035d 0x177459d86eb0c6a))))))) (q (q (q (q (q (q (w 0x20d4571893907a2 0x31f41d883ab18f6 0x20944188b6d137a 0xedc41b883b1012) (w 0x31ee12282f49273 0x67c3d387e905c6 0x14742e34c7d8346 0x12fc2478c3c9903)) (q (w 0x187c41a49399272 0x10fc22d87c718ca 0x187c41c4c3d9072 0x285a641c83518cb) (w 0x30f641d8939187a 0x152c642c2450b75 0x18d42cf883c990f 0x209c1f983f90636))) (q (q (w 0x11c46304c898b0a 0x18d441e8c7d0f8e 0xeac55a83f91912 0x26f425180c50762) (w 0x2db459e83cb13be 0x319441a835d15c6 0x104c41288310b0a 0x322e49c8c649913)) (q (w 0xfe42ff854b12f9 0xeac1dc8ab50f4e 0x277c25180c50762 0x2b8c3cd8b6d122a) (w 0x3224645883506ba 0x20ec41288310826 0xedc41b8c3d1272 0x10a400c839c92fb)))) (q (q (q (w 0xc9428f4c89864e 0x104023839d0af6 0x271c39d8c890cbe 0x128c1d883ab0dd6) (w 0x26ac4ef8aa10e02 0xd743cd8b6d1296 0xf541e68c65106a 0x20c44be882b16ea)) (q (w 0x30f449c8809104a 0x12fc5d7883892fb 0x6ea49cc93912fa 0xa3c62b41bb84f6) (w 0x2dd660e85bc92fb 0x15525d7c61b1059 0x13423a3c69d0e8e 0xbca268c6bf0e4e))) (q (q (w 0x31c1ed46bf85c6 0x1472393c5c70b8a 0x91417b4c1d8e76 0xa3c1dc87a7187b) (w 0x20e41db88371676 0x24e4416883b0c42 0x323630d883c9917 0x322e49c882d1916)) (q (w 0x282a613c11f184d 0xdfc2ba4c8f87ce 0x141c645437f870e 0x1aae3558754870f) (w 0x31aa3aac66d0e99 0x16146174c918b32 0x17745b689bd0c6a 0x1d5c2ca4c939072))))) (q (q (q (q (w 0x116c5f545958dd6 0xe1c64983e5087e 0x322c49c882d142e 0x31c38443879076) (w 0x6e42e285c70e4e 0x14e429f803d0bf6 0x44418e8a0b1042 0x41c21c8435170a)) (q (w 0x112421f8809104a 0x31e22d87c708a2 0xe1c41e8939175d 0x4462ee8c70820f) (w 0x652083c1071239 0xd442a1438782d6 0xd4c4ac43e58a92 0x24e606982888e13))) (q (q (w 0x18e24acc1071731 0x26f42e484a10556 0x1e6c5b6876d13be 0x13645c04beb8972) (w 0x2db44de89590972 0x20e42ee8107105e 0x144a5c0c83b107a 0x2e0441683d317d6)) (q (w 0x20bc41d88390bba 0x208c415883d020e 0x2e025f5c6211703 0xd4c5fe4c8b8c3e) (w 0x2e0429283150a2a 0x2e066458107105e 0x161c5f4cbe90945 0x322c41a879906ba)))) (q (q (q (w 0x2fac4168823107a 0x20dc5b68aa113be 0x41c4178bb71702 0x10fc14787949703) (w 0x18e4164851505e6 0x20e42ee89590972 0x20f4083882f1076 0x10925f5cb6d137a)) (q (w 0x188c5c04c8b864a 0x30a42da4b8197d6 0x50c0c0814497d7 0x11a428a414585e6) (w 0x31da2b6c56d0303 0x15745fe4c29862e 0x245463f455d862a 0x13542b64c77937a))) (q (q (w 0x2e041c9899d12b2 0x2e040c08107105e 0x2d122b6c107105e 0x109c2158443064e) (w 0x51c0a5819501e2 0x26ac4ef84a1093e 0x20c41e9879b16da 0x25661a2883b1012)) (q (w 0x20b44ac81811055 0x138c27584d70fd2 0x15b441385130972 0x185c41c8107105e) (w 0x5345a941078ada 0x97e12f82868adb 0x137627084dd0635 0x1e9a4acc35115b9)))))) (q (q (q (q (q (w 0x1f1c0408b818346 0x6544b281971476 0x16645e54c7f9056 0x15d2649c107123a) (w 0xa9417b4c958c5e 0x1e9c64cc245192f 0xedc41b81070772 0x20ac22587c69937)) (q (w 0x2045058115020a 0x32760ca81970052 0x65a64dcc9b105d 0x99c1464c9f80e6) (w 0x72608c81c91943 0x328e147843f0c21 0x10e4652c1151415 0x166c2da4b85970a))) (q (q (w 0x11bc232831a994f 0x11be2b0854088cb 0x15862a0834f174d 0x120624084790635) (w 0x2b725d3c2a705ed 0x159456e4ca9881a 0xa9c3094cab862e 0x323e6478434995b)) (q (w 0xc941ca8c950e4d 0x145464d4c959776 0x1e6c3b685c4995f 0x32ce2e78ad89963) (w 0x41c657882d104e 0x152c29e4caf9936 0x16d42be8ba0996b 0x20bc083891d0ab6)))) (q (q (q (w 0x128462a842a8afb 0x1c8c38983d3064a 0x32de41c8caf1296 0x51c63f8c9d0f09) (w 0x32ac5c983cb0942 0xedc1dc88370f4e 0x1c8c0838393104e 0x20cc65b882b1296)) (q (w 0x15f4657883d097e 0x26722bec619105e 0x15f264ec3170632 0x138c5cb457d8a2a) (w 0x11c2c58a46996f 0x15ec2ba83290642 0x156c419851b0a72 0x1d0c5508b5b123a))) (q (q (w 0x2db41e883d90e46 0x20c4571894b0f36 0x20e40838809104a 0x32bc25f883506ba) (w 0x156c48e4cb98a96 0x16142c38c1a9977 0x1e2430685db0c6a 0x12fc41a81071242)) (q (w 0x20bc41e8cb9195e 0x32ec0834c1b8afa 0x19aa65ec82f1977 0x208c5a581ed07b2) (w 0x12f425d861d0de2 0x15ec40488251062 0x32fc6398ae2997f 0xc9419483211056))))) (q (q (q (q (w 0x20cc28d8539063a 0x1d0c3b68aa1197a 0x252c3cd8b6d0e46 0x15f441a835d1072) (w 0x152c60d882f195e 0x2f4e1288bd298e7 0x183430985db0b8e 0x20cc28d861d1046)) (q (w 0x20e43cd876d1742 0x15f441a88270a52 0x306e63981071836 0x2ee457185c10c69) (w 0x20e44908bff0f12 0x161c60d8caf06ba 0x156c2be8835106e 0x306c64e810715ba))) (q (q (w 0x31d44154c73907a 0x2b7265ec31d064a 0x1d0c65e85390a96 0x31cc419851b0f36) (w 0x15f441a8839091e 0x306c64e8107195e 0xf4c5dc8ae298e7 0x20d46578c1b1072)) (q (w 0x30a465b4cc18afa 0x209c2478cc11056 0x41c60d8c73195e 0x2eec3558596996f) (w 0xd341c285ab040a 0x2a8429c85750af6 0x32f43cd8b6d0e86 0x18b465b88330a36)))) (q (q (q (w 0xd7460d8c9d18e6 0x17e4418857d106a 0x20e4657848f020e 0x1aae1e88c1e8afb) (w 0x172c2f180c31689 0x1e9a60dc6ab0b8a 0x1f1c3c281a3190a 0x20dc415855b08e6)) (q (w 0x20e408383b718be 0x32bc25f857d087e 0x307c649883c983f 0x7341db8b64983f) (w 0x209c60f85290a86 0x3f45a24b659976 0x2d944174c1f863e 0x1e9c2cd8c6a96cb))) (q (q (w 0x20dc41583b908ca 0x209c25f83b718be 0x20bc2be843f020e 0x20da62fc839195e) (w 0x31ce28683b718fa 0x317c63ec6191079 0x322e1e98c8a98bf 0xca41908cbf18e5)) (q (w 0xd7428d883d0a72 0x152c62f88351972 0x1c8c490872b105e 0x2a843cd876d0e86) (w 0x20ac23987c716da 0x20cc4a587131916 0x20e4657843f16ca 0x2dd2649c57d020e))))))))) (q (q (q (q (q (q (q (q (w 0x20bc48e87850346 0x322c41584730f8e 0x41c21f894b0e26 0x15d42c28c930afa) (w 0x20e45b68aa10a36 0x20d41ae8b651066 0x20ba48eccaf18be 0x1f1c490872b18e6)) (q (w 0x1c4c645882b08e6 0x10fc5b288331296 0x20f42be8839195e 0x32fa5bac107123a) (w 0x146c1ae83290642 0xec400d8cbe8643 0x2dd4190839d0a7e 0xd7428d891d107a))) (q (q (w 0x1db45508c5f106a 0x2db438087230e86 0x2d94419894b0f36 0xc8641c8caf105e) (w 0x172428e85e30dcd 0x208414482470b96 0x109407880fb063e 0x1c4c3b68c8b084e)) (q (w 0x20c4305894b0f36 0x2b641bd843f104a 0xf4c23f87c7104e 0x41c190846b1056) (w 0x178e65788390afa 0x128407c831f1835 0x1db42138425093e 0x252c3cd87130e46)))) (q (q (q (w 0x2f3425246e787a6 0x3d407c831f168a 0x130c213842501e2 0x252c37387130e46) (w 0x202441885610a32 0x1f1c413843f0726 0x11ac41583d308fe 0x20e42be81070642)) (q (w 0x3d62b585e3195e 0x1e6a2f1c79f1915 0x3d463e46e78eda 0x11ac41585e31066) (w 0x32bc2be843f0642 0x31ba07ac1071072 0xd744a587130e46 0x20ac1e980f5106a))) (q (q (w 0x15f421f832108d6 0x3d60838839195e 0x18ea190c29f0c25 0x1e245f5457d8972) (w 0x2c74292491d897e 0x3d608380f51936 0x2e92083c69f0cc9 0x2d96413846506d2)) (q (w 0x2d0c2128357126d 0x2e043e3493787a6 0x24dc415847316ca 0x10fc3c2894b0e26) (w 0x24de07a88291072 0x65a5b2c2d31861 0x2e060a38b75811a 0x24dc5f5c6251059))))) (q (q (q (q (w 0x5643f44937907a 0x18ac3c2819f18fe 0x1f1c209882d107a 0x306e49b843f08e6) (w 0x1c8c2138c550941 0xf4c618c94b0e26 0x306c637c82b18bf 0x306e4168839087e)) (q (w 0x30960cf8c2518fd 0x104c23987c7167a 0x2dac3d34c73887e 0x324e41787c70346) (w 0x2fb42ad8c570f31 0x209c64984790636 0xd4c30580f51052 0x31cc21f882f167a))) (q (q (w 0x20f441789371836 0x306e19b8540926f 0x2d9c0468a3b0331 0x2d9e0d18c7f0f4e) (w 0x104c23987c70f0a 0x3d44148c6f087e 0x56c5ba4c57887e 0x67c0d187e90f4e)) (q (w 0x324e2fa860e98e7 0x31cc3e38479054e 0x20b459e80f51052 0x10fc41c883d18ae) (w 0xe2c4d384b688f3 0xf2c2da8b5717fa 0x24dc23c4c57884a 0xd3c1a14479905e)))) (q (q (q (w 0x104c5b349378742 0x3d44148b3d16cf 0x10fc41784730f8e 0x2ebc21f883918de) (w 0xc2c197447988f2 0x2f43358b5d0dee 0x127c25080210092 0x2e12185c427084a)) (q (w 0x146c29c46f78796 0x24ec5c2c31d1066 0x2e1421a4baf8742 0x2d0c5c2c3cb1792) (w 0x28da64dcbaf06ae 0xe943b58caf822a 0x2d0a65bc0f51052 0x32dc1ab83730dee))) (q (q (w 0x208c37bcc330fd2 0x20d407a88290c4e 0x3d44148c9b1867 0x20e43cd87430a96) (w 0xce448b843a9937 0x326e64d883c922f 0x16d441b85871865 0x24843c486350b0a)) (q (w 0x326c30685db1072 0x17cc3394c33907a 0xd5c5c2849e8be7 0x2f4c4114b85975e) (w 0x20cc28d85c70c3a 0x18343098c1b0bb6 0x20d42948b850a96 0x3d441488270c32)))))) (q (q (q (q (q (w 0x1d0c4a587231866 0x2f4e41c879b0eda 0x30ce04480851415 0x2f4e23c8bd3105d) (w 0x326e4e3866f06c9 0x2094418856b06fa 0x159c3094cb98092 0x20841e482a1106e)) (q (w 0x197c04680ff0f4e 0xe9418e842b017a 0x20a440488250742 0x9b42f742a181ea) (w 0x271a65dc5c50b96 0x32e441a835b0542 0x111c07a88251062 0x112c3e387130882))) (q (q (w 0x1284024835718be 0xf4c4a58723093e 0x20bc5e9882b1072 0x112c61f42a188f2) (w 0x2f4e1508bea86b7 0x209c5e985291741 0x2ff46114bd388f2 0x2b742ed83190c6a)) (q (w 0x2b7641e88350c1a 0x14e41b8831d191d 0x2ebe48b851b175e 0xe841ab856717fd) (w 0x2b742a58539063a 0x146c07a8829107a 0x1e6c3a189210f12 0x189430d8839106a)))) (q (q (q (w 0xa845e9882d1066 0x31241d342a188f2 0x11e619b893b122e 0x2b762f2824b0b8d) (w 0xf2c21e80291949 0x1434395871b093e 0xdcc48d87c716ce 0x24ec1d3835706d2)) (q (w 0x3d44148827066e 0x841974bd3887e 0x31f25f5c427084a 0x2f4c6374bff8bba) (w 0x2f4e41c882f087e 0xcdc23c80d10875 0x285c62f44799792 0x2f4c23c8c239056))) (q (q (w 0x3d441482a1105e 0xf4c18544799072 0x11e623c882c8617 0x20e421f8bff1779) (w 0x208c37b883c97a7 0x3d441486270c32 0x28ec21d46f79072 0x2f4c37b8c2297ff)) (q (w 0xa8441d882f08f2 0x247223cc82d1072 0x1e6c4908915178e 0x1cb463b872e8def) (w 0x18d41c28594923b 0x26f422b84510b2b 0x20944188b6d0dee 0x20f42ee85a70ad6))))) (q (q (q (q (w 0x20b441c883b0c32 0x1894150882f08f2 0x306c19b8ba888f3 0x209c23c85290def) (w 0x20b25d4c0f51052 0x4446464bc798be 0x20d441b89210f12 0x2ff41bd874697a7)) (q (w 0x17fc1e7854b069a 0x1e3c3858915084a 0x303c16486390f12 0x24742868c730f8e) (w 0x20c430d883d0bba 0x2f4c2d38533104a 0x3d441483a1063a 0x308e41c882b178e))) (q (q (w 0x1f1a5e9cbd3178d 0x1df463989bd18f2 0x152c48e85ff0a1a 0x186c41e8bfd0bba) (w 0x308c1b38bd3123b 0x20ac5e380f51052 0x20bc5d48a171072 0x2ea623c82a11076)) (q (w 0x1a7401186f50659 0xf0c1de85df0a76 0x20dc3a28bbd0a9a 0x20cc07a88251062) (w 0x10f23a2c79b0e86 0x16424f8a3b0796 0x28ee1d083a706ae 0x152c5e3c2410b75)))) (q (q (q (w 0x20cc51d831d0a72 0x146c07a88290e8a 0x1e6c3a1894b0e46 0x1d16209883b1066) (w 0x2e142fd8c630b89 0x1d1421f845b0f8e 0x146c07a8829105a 0x1db43a1894b0e46)) (q (w 0x20e441d88330f36 0xdc448d8bfe8e8b 0x1f1c41383a106ce 0x31fa5c2c413184a) (w 0x2cf45c28339134e 0x269e20980f51052 0xf2c2e285fb175d 0x123c4d3843f018e))) (q (q (w 0x146c07a88290e8a 0x20cc3cd876d0e86 0x15da063c8391076 0x6bc2c485b103fe) (w 0xef42ef85e10dd6 0x20dc5de854d0786 0x146c40488251062 0x2db455089210eba)) (q (w 0xd9c48e41ff9066 0x12c52345fb8742 0x16142ba857706fa 0x7c2a585510b6a) (w 0x10a429c83cf07ae 0x17ec18e853f084a 0x285c62f882d03fe 0x209441880c71056))))))) (q (q (q (q (q (q (w 0x146c07a88291012 0x1e6c3a1894b0e26 0x20ec4198b6d1542 0x1bd2063c839106a) (w 0x2ea406345518d3a 0x31e150882f08f2 0x303a150c31709e1 0x41461c447985be)) (q (w 0x17ee30f80c689e3 0xbca3a2c31d0a71 0x1dd42f5491d853e 0xf3431a89a78dd6) (w 0x248461882cd0f12 0x16fc41288310f32 0x208c41b88350b0e 0x2e16310882d0c46))) (q (q (w 0xa9c17b81d71959 0x20ac5b387c708e6 0x20ec07a8829170a 0x249c28683bd0786) (w 0x31c417883d0bf6 0xe245644927906e 0x31c30b89269593 0x1c846048baa924f)) (q (w 0x20a419b8c0d1476 0x24aa51dc83701ea 0xb3416883bd0786 0x20ac6188799079a) (w 0x20dc40488251062 0x1d7462e85b096cf 0x15343cc89210592 0x161c5b38a3b1066)))) (q (q (q (w 0x187c411882d106a 0x20f441b86230c42 0x185c41780c7124e 0x152c2a34799818e) (w 0x9cc1fd89a6924f 0x18ec31a83bd134f 0xdcc1d24a3b8786 0xfa408b843896cf)) (q (w 0x18ec4d38634970b 0x24843c48a3a934f 0x20f42fd88350b0e 0x16fc41788251062) (w 0x185c3cc8837018e 0x10cc0cd45fb818e 0x30cc0a383570746 0xf2c1f484a1093e))) (q (q (w 0x20dc1e487a718c2 0x116c3e3894b0e46 0x20a421f85f9142e 0x17ec310882d01ea) (w 0x17ee063882f0f32 0x25c23ccc38b0b69 0x2ea62fd8a3b854a 0x68c3b581050f8d)) (q (w 0xc6c2b28bfc975f 0x2ffe1f4843897a7 0x16ea5d9c3151765 0x30363098c0983a6) (w 0xe9a5d4cba91075 0x2fe619b893b17f2 0x303e18a83190905 0x65a611c55f17f9))))) (q (q (q (q (w 0x30c61d48c2580ba 0x2fa43f48357196d 0x2b442c2863b05a6 0x1e245b68aa113be) (w 0x208c41688351242 0x2fa631186210c3e 0x20f22d1c38b0b45 0x5543f44be997d2)) (q (w 0xe940d0876b032a 0x16d4642838b0f4e 0x1e9c5d783a49867 0x16d46428c330716) (w 0x25040cb4baf8abe 0x2cf45d78c229867 0x17e450b80f51052 0x1e645fe4baf8c3e))) (q (q (w 0x168e2d18ad08f33 0x20a44138baf0686 0x2ff25d7c61f01ea 0x188430f8bfb06a2) (w 0x20bc5f48baf062a 0x3d441485fb018e 0x31e06386171752 0x18122fdc38915b5)) (q (w 0x1c6c18549339266 0xc2e286872b0e16 0x306a56dc6eb0ee9 0x152c5fe4ba98ab6) (w 0xc741b38539175f 0x12da5f4c3a7074a 0x1d1a611c43d073e 0x1d1e3bd85ff069a)))) (q (q (q (w 0x1dac08a83e71845 0x20da611c15b032e 0x1c4c62b4c3f8792 0xc7419d855b1296) (w 0x209c294855b0a82 0x56c5ba87a7187e 0x13343f48c231056 0x189407a88290972)) (q (w 0x20f406384bf105a 0xe7c0cd4c49905e 0x315e1e580f1096e 0x209c294855f0a81) (w 0x1092631c62518bf 0x318c18e842918ae 0x20ec2ee87470e16 0x209441885331892))) (q (q (w 0x2dd43d38c3f0b4e 0x1fa4611882b02b6 0x3d441484b9099a 0x13242658839105a) (w 0x20bc41e80c7097e 0xd5c0f6857a8e8f 0xc7419583a10cd6 0x7c0dd8b3a9893)) (q (w 0x312429f84291776 0x1dac353874b0172 0xf145f486f10dd6 0x1e6c3898aa10e86) (w 0x20cc28d894b16da 0x202441288310e8e 0x169c41a86291046 0x56c5ba87a7187e)))))) (q (q (q (q (q (w 0x13343f48c231056 0x189407a88290972 0x13242658839105a 0x20bc41e80c7097e) (w 0x1f1c27881948377 0x308c41581bb0896 0x56c07a88290972 0x13343f484bf105a)) (q (w 0x188441780c7107a 0x31c41e84bf105a 0x2341d341bb905e 0x1a9e1ff83ee89e3) (w 0xcdc21d80d11791 0x18642948baa8e8f 0x20a419b81bb104e 0x2d62611c82b01ea))) (q (q (w 0x6ea61fc0d5019a 0x8c29c4c498c32 0x15d465f85ab0a76 0x146c0ff8cbb092e) (w 0x252c39188330c5a 0x1d0c5b68a511542 0xf0c37587750f36 0x12ec4128831106e)) (q (w 0x7fe063882f097a 0x6ec0ff8c491069 0xf64011866a83ff 0x7b429d85390eb2) (w 0x208c2a585971696 0x15ec30e85b5040a 0x2fec1ab859f0aea 0x18b440488250742)))) (q (q (q (w 0x146c2d3882d097a 0x55406c4759906a 0x3a42ed82470822 0x1dac2e285cb07c6) (w 0xc6c1ab8497074a 0x16d42c2859f0aea 0xc7419885390a96 0x2a8452887430eb2)) (q (w 0x252c5b6879b0e46 0x7fc30c88350a36 0x20e44138c231066 0x20b426087e91056) (w 0x31c25c81bb105e 0x20ba06cc0f51052 0x36606c80c70a0e 0x2faa0ffc77b0bfd))) (q (q (w 0xf0c3cf89c70d42 0x3d44128831106e 0xf8e18e84f08663 0x2e92208c55b18d9) (w 0x1d665c084a506ae 0x55403780e90319 0x4aa074c76b0126 0x3ac3e380f9006a)) (q (w 0x6340a8866b01b6 0x17402984a5007a 0x3a41d2835706f2 0x26242cf86410636) (w 0x1d643d383c50de2 0x1c54386869113be 0x317c18e8333084a 0x2094418861d1046))))) (q (q (q (q (w 0x13043f484b91012 0x12f425d85330662 0xf4c4138c49018e 0x6ec06c8839105a) (w 0x14e07a8829105e 0x1bc465f83610cd5 0x172c0108323017e 0x2a845288427084a)) (q (w 0x252c5b687130e46 0x20d402988330a36 0x202441288311892 0x31c25d84bd0376) (w 0x20e406c83d3105e 0x158c6564053905a 0x20bc2838052817f 0x14e0dd861b018e))) (q (q (w 0x32ea06cc33308dd 0x185c02940db95b6 0x20bc063850b0376 0x31e1e9842680a7) (w 0x1092074c1550325 0x17745de40eb87a6 0x4ae289805281f3 0x6362ee83d31359)) (q (w 0x31920ddc921150d 0x55455f8821031a 0x10fc41e882d0ed6 0x20ac5aa87c71076) (w 0x13645fd8ad915a6 0x267428a834f074e 0x20a4029812b09d2 0x3aa095c82701ea)))) (q (q (q (w 0x2b4407c43318f3e 0x14c23583371076 0x3e621f80f51052 0xc7407c83311055) (w 0x10fc27b8bd7071a 0x14c64e85150a26 0x20f441680f51052 0x25dc15a40f98256)) (q (w 0x11be25483a08663 0x13544ce8759869e 0x3e407a882900a6 0x14c28a80530a26) (w 0x327427b851281f3 0x20e429283150256 0x20e4310805301f2 0x1dac0cc40f981f2))) (q (q (w 0x1e7e23d89ec8257 0x186407c4977904e 0x209c4f680f8950f 0xd3c5fd4adb80a6) (w 0x2a1c56d83151697 0xa1a07ac0f51052 0x1c245fd4a87848e 0x1452384c315069e)) (q (w 0x3e44ad805301ea 0xa94179405380a6 0x2b4407cc64101eb 0x20ec07c8c2e95b7) (w 0x20f432e88370cb6 0x103418d40f98cae 0x20bc07c8828977b 0x194c2b3883a81f3)))))))) (q (q (q (q (q (q (q (w 0x2f1c0298655106e 0x20f40298655106e 0x1e7e3cf85149847 0x20ec61180f9104e) (w 0xbda617c0530cb2 0x30bc41b4c4983ae 0x209c1a989ec985f 0x16d431f851298af)) (q (w 0x14c07c851518ae 0xad207ccc2f1846 0x2b6c41d463f8cee 0x20dc32b883d0cb6) (w 0x3ec38e4c2f8cba 0x315e61780528e3b 0x308c62b8977105d 0x138c62b8b9892ef))) (q (q (w 0x20ec32c88370e12 0x3e4029882712ee 0x14546118c57105e 0x20ea07ccc57105e) (w 0x25de41386531966 0x20bc4bb895b1079 0x3e607c805318ae 0x3e40298c2f1781)) (q (w 0x25de152861280a7 0xbc25ccc6690ee9 0x10242fa4bc18452 0x2d82617c60f1847) (w 0x44c1334b61847e 0xbda62bc2870516 0x317e417883716c2 0x74c17a4c63854a)))) (q (q (q (w 0x15dc0f2882298cb 0x1a7c336851f0c46 0x17a42f389c70de2 0x16c43018553077a) (w 0x1cbc50d8763122a 0x2094418872b0e62 0x1d842c3864d1012 0x4dc0cc47319072)) (q (w 0x20a43d387c7011a 0x14341db83c9033e 0xa6c41048098e66 0x20c616e882305ce) (w 0x1dfe32685dd0efd 0x161c31d88090f21 0x1dfc41c861f106a 0xb2441887e9099a))) (q (q (w 0x10fc029864d18ca 0x18123c8c837051e 0x317a2d6c63b0b5a 0x20f4631883b0f22) (w 0x179c6284791905e 0x101425b48098bd2 0x282c603805901da 0x65455f810b0052)) (q (w 0xb9c330815b1042 0x20b43f482dd1046 0x318e25c84bf099a 0x20d2636c14f0941) (w 0x177441c861f0e62 0x193439789150c06 0x24542d6473180a6 0x1cb43978731137a))))) (q (q (q (q (w 0x1f1a2d6c0530c9a 0x16b4286819f0546 0x20c43f482a51076 0x14c3268c650592) (w 0x318c63245ad851e 0x16b641b80530b5a 0x10dc09f840501dd 0x59c505802d004a)) (q (w 0x25944e5819902b2 0x20841738823021a 0x116c22487c7053a 0x16b4152883b142e) (w 0x20bc3c88c5f00a6 0x344009429d907a 0xee44224405805e 0x1cb61e487a88b5b))) (q (q (w 0x26ba397c3b71089 0x1e4602a873182aa 0x1ea2418c3bb10a5 0x259642288358776) (w 0x285e42983b71095 0x1cb262fc3b90f51 0x22c62f4c63811a 0x1cba637c82112da)) (q (w 0x4343e44c6398c6 0x141442b89bb08b6 0x31de169863a98e7 0x314263cc72f10a5) (w 0x55c3984c7d8aa6 0x212c39688528e63 0x13a4272831a8e5b 0x25d6260897498ff)))) (q (q (q (w 0xfaa646c1470569 0x144c4254c8f87fe 0x3ac1e989e2994b 0x2b162038ac493c7) (w 0x2b6265bc1fb044d 0x7042a14cb9994e 0x32f60ac81969977 0x28e265fc09d074d)) (q (w 0x58c4d74a398e16 0xc5c2454cc182ce 0xa8c17b4487890e 0x26ba661c23f0917) (w 0xb421d4cc59282 0x7041104cc78332 0x332e1c68ad09993 0x61a666c6571679))) (q (q (w 0x53c3bc4ccf80de 0x20d641a885299a3 0x16e2662c0cd1989 0xb2415a4cd38476) (w 0x1de453a8aba99ab 0x32a43064cd785a6 0x336612885c69953 0x171266dc5f50ce5)) (q (w 0x28d414147418e82 0x184c2ed828f0b8a 0x101421d4a358c1a 0x6c452f4405886a) (w 0x297e2a085490a96 0x267a66ec6b5042d 0x84404587b50776 0x277608a89dc933f)))))) (q (q (q (q (q (w 0x2745228091154a 0x1c1e04b82110e0e 0x2b3266fc1150329 0x189465b4acd822a) (w 0x2a940b58ac719c3 0x2a045228acd02d2 0x2b1e52284b30e0e 0x136c3fc82d314d1)) (q (w 0x338e522888109ba 0x2b1e3838ac7032d 0x33964c083711595 0x2b54673c6a70875) (w 0x46c4c04ce98672 0x4544e78a9a99d7 0x1c1c43282110236 0x188c67449cf929e))) (q (q (w 0x66c55681671302 0x2b1c383894f139e 0x33c00949cf90ca 0x219431489ce819f) (w 0x33966728ac6939f 0xbc5678a83196d 0x2a0e003811b0062 0x3394676c0cd032d)) (q (w 0x2b1c4e782a91506 0xaa46704ce58e0e 0xcc25a8ace99c3 0x5944c08ce199c2) (w 0x1c1c672819b02d2 0x32da672c9cf158e 0x662677c22700b6 0x163431b4cf18e0e)))) (q (q (q (w 0x65c02d8a9a99e7 0x2a0c08a898119eb 0xaa4672894f19e2 0x1c1e3838ac7139e) (w 0x65c08d81691549 0x2a045228acd0332 0x2b361a78340939f 0x1ed2672c43d0872)) (q (w 0x8045244cf78776 0x29662ad8a5899f3 0x29140b481651549 0xdde1bb84b699f7) (w 0x2b3a67ec969158d 0x273267fc303060a 0x33fc0b2801319c2 0x27467e816b02d2))) (q (q (w 0x12c45674ce1958e 0x2a0c670833915aa 0x5ac0b481650026 0x2b1c67f809d19fa) (w 0x28a604e8a288963 0x33c408a8cf512f5 0x27427d88af1452 0x1c1c27c84b1158e)) (q (w 0x1c1e0498c308963 0x28a608d811512f5 0x6640ca8c3f14c1 0x291419b87071452) (w 0x2bcc5304a83929e 0x253c08e8199032a 0x16ec54488c8958f 0xa940e981db119a))))) (q (q (q (q (w 0x25c44644a89851e 0x10e421f8a890792 0x28a43d9819501aa 0x1cc0498a61011a) (w 0x20b4460894f148a 0x21245418ab10962 0x335417a4a83958e 0x2b5636a82b49513)) (q (w 0x2a0c0cc8c331451 0x2602541c94f148a 0x46c08a89971866 0x13e45228393129e) (w 0x24245124af39506 0x24b410c853d0452 0x12c4417864f132a 0x30c60f488d4944b))) (q (q (w 0x2364164861f056a 0xa14147825105e6 0x289436386d90506 0x2ab406a843d063a) (w 0x1cc530808d028e 0x193c5798199032a 0x20bc0da894f148a 0x2bce2588a8309f2)) (q (w 0x236466ac61f11a9 0xacc15a825103d2 0x3386258882f0c9e 0x185c13f825111b1) (w 0xb4c17988dd051e 0x1b1c36c8ce10592 0x1fe421e831d144a 0x51c556815501aa)))) (q (q (q (w 0x6540398a61011a 0x6d457980f10332 0x20bc4a78a450c9e 0x28962588a8309f2) (w 0x2ab608a8c3f0329 0x2604579c11b0331 0xcdc3838aad14c2 0x2a0c27c894f148a)) (q (w 0x2b1c512884a929f 0x2a0c27c894f1562 0x289648788d6929f 0x65a522c16914b9) (w 0x293e1c98abf149e 0x293c52280991899 0x30c44324a4f929e 0x2986314862514bb))) (q (q (w 0x2192541ca8b0565 0xac2545c2510c52 0x12da36ac2170daa 0x10cc19a82b119c6) (w 0x234c3578bab12f2 0x20bc3278ad7042e 0x47453380f10962 0xa3c5764aad9502)) (q (w 0x8a417a82f70592 0x18945308529155a 0x2994545862910ca 0x299c55280590c42) (w 0x3c408e811b022a 0x22044a7864f032a 0x1cc54084b1105e 0x12cc21e4a67939e))))))) (q (q (q (q (q (q (w 0x12ce67d818f005a 0x253c54089cf14ce 0x2a2e312894e94cf 0x291401883a314cd) (w 0x12d40cc894f032e 0x1082552c94f032e 0xa02210c1b50a36 0x26544b98217185a)) (q (w 0xb4c15886d90dae 0x12dc26e87f9155b 0x234c5d5839f0666 0x236429482510842) (w 0x18a43108a6110ca 0x2204327861b11ba 0x293c42584b1105e 0x3c40398a8b11aa))) (q (q (w 0x65408a88b101a2 0x24c4c0894f148a 0x10865338aa50132 0x6d4536890b0509) (w 0xd4c2a3490b8c9e 0x1f4c08a8af6948b 0x47455f899a949f 0xcdc2a44a61831e)) (q (w 0x2a2e0b4819694cf 0x276c30d82d312fd 0x5ac39c898304a2 0x2a960cb8661028e) (w 0x59425a8b8912d5 0x2ac60cb819902d2 0x12dc26e8aad0fe9 0x22d45d5839f0666)))) (q (q (q (w 0x3c406882511216 0x59455f8195108e 0x2ac403980991336 0x22ec45f852903d2) (w 0x21ec41589cd116e 0x13ec258864f1502 0x188431286290842 0x1ca21cfc94f0c36)) (q (w 0x28bc128890b0dee 0x1bb403980f114c2 0x1d6c0f486210e6a 0x24c4c1876b0c4a) (w 0xe7c4ee86290132 0x24c04c8a0d129e 0x266e4a7839f13ba 0x266c1cf84b3129d))) (q (q (w 0x137455687f28967 0x2eac2198335096e 0x164128890b1566 0xa45308a11145e) (w 0x7a4259819501e2 0x2cd45328a690a52 0x266c26f882910be 0x13f4258864f00e6)) (q (w 0x188431286290842 0x253c1cf89dd0c36 0x10860da8728866b 0x26bc39a8337154a) (w 0x47408d8a0b0752 0x6640b484b501e2 0x277419a89cf032e 0x12c44a78621073e))))) (q (q (q (q (w 0x73c1338288866b 0xb4c5bd439f9942 0x12c63258cd1098e 0x1712259c1b71491) (w 0x8bc3d544b58a36 0x13f612885c889bf 0xcb617d85510659 0x8522a8ca510b91)) (q (w 0x94413f490b8d6a 0xc042958a48929f 0x273603c82189337 0x2b32322c6450be9) (w 0x273e21e8439005a 0x28be015802d0a91 0x25aa36ac64f0da9 0x482530c1190226))) (q (q (w 0x2a1a532c007001a 0x19dc10a82b10362 0x4640674a698d6a 0x18da540c28b050e) (w 0x6d44694a419482 0x2a962ad8542950f 0xb9c12482cd0561 0x414084897a955b)) (q (w 0x2ace28a83349563 0x2acc563cbdf16a9 0x662566c87f066a 0x3345704ad780e6) (w 0x6640cb83a70062 0x1de44634aed9622 0x654594861f028e 0x1b7455889cb1196)))) (q (q (q (w 0x1fdc5ee88cd161e 0x21fc1a7831b09d2 0x263c4c98515080e 0x176c5888aed0132) (w 0x190c46782c90c72 0x144c25c864b05e6 0x1b744654b35866a 0x2fec56c861f119a)) (q (w 0x25e44de8b3517ae 0x2bb403982190d5e 0x12e42038643119e 0x193c32585150a26) (w 0xbcc164887f1622 0x13fc19a82f70452 0x39e55880e6966b 0xa5446684750a29))) (q (q (w 0x39e19a80e71662 0x17d430385cd0a85 0x23343cf851517ba 0x11d643f8335052a) (w 0x262c56689cb130d 0xcd407384750faa 0x26450f40e790fe 0x1454564851288eb)) (q (w 0xcd41d283a70666 0x2ccc0ea85b8959b 0x32c463813d19ae 0x192c0ca861f028e) (w 0x21fc27188cf0972 0xcd44e58b290a26 0x2ca44668a7f1196 0x39c55889cb08fe)))))) (q (q (q (w 0x2cb423a8ae10362 0x233c5888b35036a 0x13a43fb838d09c6 0x144c43f84070636) (w 0xda53fc4ff066a 0x1b5436481e70d1e 0x187c46582510502 0x193c16986ad118e)) (q (w 0x8bc43e88151186 0x150c3038bdc96f7 0x2ca431386230a52 0x3ec5e58b3316f6) (w 0x1fdc53f8b310912 0x233c1bd84e9071a 0x6c407384e30636 0x2b3404687b300e6))) (w 0x6d4596847515c2 0x13fc588887f166a 0x144c20384b9087e 0xe7866a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(27,3122240455364105195389349438561857214248787978),(38,129660024460957366941220875),(41,95663820357678),(95,136904701575321),(99,103367400751576146292432918),(103,873796744135131270),(108,1121523315976560841),(109,503638508511097500995821946896978467684418),(112,2028404386284037923462672724082694),(115,36225864697921739843257596168062296111),(116,86321730314382),(117,103367400751576146292432966),(122,2039996),(124,977376782959755310),(131,1598832846787936290),(136,940873120095347694268727517276),(149,113809521000494),(162,995414277253963912),(192,15101255881),(198,21270183533375360018037615293094092825),(200,84672462856331),(215,1819509228529090594),(221,316949224232528776009641082936),(222,1324114368627269638),(228,8929264565456209068167),(245,264949393987766175309473398790),(247,10994736874783114616842),(255,15200693644017212915800),(263,128452353101016640017219596),(299,11289668611578937106450),(300,11289920813158069854226),(301,11289920815357093109778),(303,1094477526137757862),(314,126034796609696959604080660),(334,9298240000217162956846),(336,8265136760399987286172),(368,57128644842754463595454510),(389,95791477029214716358744270779437351454098361927614496),(390,14794739153262386675778),(400,136904768684215),(406,247614002861602096447494873094),(407,12027736546106405347334),(408,12802319643320634392602),(410,1835103),(415,963883583378350214),(416,1035941177416278150),(417,8486466158039662133442),(429,103366736668787293322403865),(433,12175256455500821782538),(434,12175328513094859710474),(442,981897982156300426),(443,579422437386256546727319519370),(444,1053962173263995018),(447,1630361895557636173),(451,14698373270),(463,1089973376687194258),(493,12470404365078758055954),(494,12470512451469814947858),(497,13892722759),(498,127008761258150),(501,981902380739747986),(502,1089988771796639890),(503,1089990970819895442),(504,1089990970954113170),(514,7969961822627082592394),(517,119307481817234),(520,136905372786914),(526,309521584070567438007627341874),(528,69518621698681120282239015),(529,91277847263391892178780174),(562,1121515618656944322),(567,121510733406406),(570,15503843463),(572,16980074649),(576,1121515617918664857),(579,1117015867454570648),(581,1441945),(600,309517654766505787482681237533),(601,17115838850114959986196219847254360074),(602,13651113095330943262802),(616,2515266406971510306941989988876316),(621,1139532216458084546),(622,995415927595483293),(623,6862837375892594237487),(625,1139534415615557826),(632,13893157009),(633,1135030266232520860),(634,13892763787),(638,13651113095329265180727),(654,194620672491619),(655,194621209362531),(656,194621209395299),(658,1094498417932353582),(659,16242229475),(680,1878064824006098994),(682,7627077366491404415415201427030088),(683,1621361843598311496),(684,1621361844068098120),(686,1135039612953878729),(688,70126220951343373106135234),(694,16617195862012035563948715911860674566),(702,14020520861914041778236),(714,517250467903347459517702984790224400875586),(715,13429788193594314162220),(721,138554640253131),(726,927841585306451985),(743,15101288653),(753,2596433186609757704566984049025086),(757,13724918087124272185396),(758,13724936101522781667380),(759,13724936103172250435636),(761,139104932790485),(765,995411529750347970),(799,15975159623998677270554),(802,1103514964445528253),(808,237503102304318),(815,14351864145614343323654),(816,14698127502),(817,14499438098204019736582),(818,1747451634491162658),(819,282280554242613596177798807570),(820,14942159955973048975366),(821,15089733908562725388294),(822,1842027226665943074),(823,3187019),(824,2765619114574625741187434081882521784356831254),(825,16712106200),(826,2810167),(827,3547451),(828,129204361674891),(829,1769969632628015138),(830,3350797),(833,3318037),(834,3186967),(836,3318039),(839,3514649),(840,3547417),(841,3416349),(842,3547421),(844,1787984031137497122),(845,1805998429646979106),(846,14499591248083033849922),(847,3187043),(848,3187015),(849,11745312907),(850,3186983),(851,1089990971155439762),(852,3350827),(853,2332724719933924086383570313297926),(854,20771479611372406942638275606601916430),(857,166584602312766),(858,3547439),(860,3186995),(863,16980050077),(864,1914089222441615402),(866,13893189827),(869,3547447),(873,3383611),(874,235226743528457478738983337998),(878,114852675792889122835365948),(880,3350845),(881,15705358563),(882,3285347),(883,203967997657150),(884,3318099),(885,14942313105852063088706),(886,124804368777350),(887,80273610948643),(888,15052993570294320398402),(889,80273610948709),(891,127008761372879),(892,9298086821201158496334),(895,3481935),(896,3514703),(897,3187027),(899,13893157003),(900,9335137988668561154249),(901,3383639),(903,103670111835338168452448288),(905,3514711),(909,3383643),(910,2332704912893443004169322554933273),(913,3514715),(915,916177787583101432530488442964),(916,1035908187906162790),(918,1080987068086222902),(919,927841586380546102),(920,819741454247182390),(921,3514721),(922,1089951383434608754),(923,1080944184179867760),(924,702641815480746012),(927,3383655),(928,1616856045618741330),(929,3449191),(930,1612398074985767010),(931,1040450275608486035),(932,1116972981198831736),(935,1661887643309064234),(936,264948790594866604011866636302),(937,264948790558054204299589312554),(938,1625854444552159266),(940,995415928736440521),(941,1053922586415644778),(944,309521583996834513706558095408),(945,3481969),(946,657604719695413264),(948,16175136877),(949,113809252540462),(950,3449203),(951,968389378673074311),(956,94905289007684416478355482),(959,309521584070553927758970847288),(960,1040449725315760270),(962,4612122917624927993888),(963,122408203798455938494070850),(965,15385161086952794718268),(966,190773858123838),(968,6715321993193522774070),(970,38690090862203211029659704),(971,3383667),(972,1135039612953886923),(973,230906032537662),(974,233105055793214),(975,139104932864194),(976,138554640253132),(1028,2535600817311215543855833514786850),(1048,1080963971429089297),(1050,1080963975791370294),(1156,8264925050529462878257),(1157,15975159617400802197542),(1158,2941231),(1159,9150621011627119288416),(1160,9150621011629736509529),(1161,9150666047626010296409),(1162,3449209),(1163,118761685901447),(1164,1094503917638443206),(1165,977399330331181209),(1166,16711647415),(1167,13872496542763753201752),(1168,227057741840446),(1169,3088695),(1170,13893189647),(1171,127006881923177),(1172,1080990364070625377),(1173,247613398103517356856889933858),(1174,3481959),(1175,1914086473058533414),(1176,12282380438),(1177,38690090808160015501213752),(1178,316949224343254281396377288766),(1179,8486479672687170502850),(1180,828762947153215635),(1181,127008023109834),(1182,1053921485226066017),(1183,132506721845357),(1184,13892804747),(1185,1058448728514674830),(1186,91277699689437103546294314),(1187,1116971880479072353),(1188,8855419025868775497821),(1189,235304079048766),(1190,13892788359),(1191,93695994050526330485137446),(1192,91277847263391892245962766),(1193,34458075451054643992690706),(1194,118209782169742),(1195,14020088512500382261301),(1196,76171514204260216671379655),(1197,16980386011),(1198,15101141145),(1199,16711950489),(1200,14429659278),(1201,14429667481),(1202,927841588461051958),(1203,84672663699510),(1204,13892968602),(1205,963850593868234838),(1206,819733752497750062),(1207,6715272446999947296814),(1208,1974456),(1209,3449143),(1210,316941969865886788396133883930),(1211,16712007896),(1212,3416379),(1213,981864992377716826),(1214,499769),(1215,1134987379708313724),(1216,1008886590141939808),(1217,837749804301860922),(1218,837755852756664378),(1219,138550948855964),(1220,16175169767),(1221,139103321997465),(1222,981863339888590894),(1223,119861129502799),(1224,9335065928871204085851),(1225,8043438020307035308110),(1226,3481903),(1227,8264798949191549976654),(1228,932351785292652678),(1229,29922832695022814377361414),(1230,1013422079767593006),(1231,1008902533395914848),(1232,11437814525719537303574),(1233,9187316319954550644782),(1234,981902378725531702),(1235,4237315833064303522959802078134545244209348674),(1236,3383607),(1237,3449175),(1238,2596448045819238029366478682644505),(1239,819735405792378934),(1240,173181672079422),(1241,38689094494803559316766734),(1242,100615582810248),(1243,15975159617400802164750),(1244,12654745684133082873870),(1245,9150593984536427307062),(1246,3416445),(1247,113811198787734),(1248,13892796555),(1249,13893066891),(1250,1135007173534777407),(1251,14315123807345938333762),(1252,10336018579),(1253,12550611091),(1254,91276814245717717129936913),(1255,8486470663288824971407),(1256,78624410157102),(1257,102814740168794),(1258,102816082477195),(1259,14430003350),(1260,284754923200821343185946230806),(1261,18136064257745605194104854),(1262,14698602643),(1263,3416411),(1264,2842967),(1265,284754622187009192525403045914),(1266,1139534415280013506),(1267,127008023109774),(1268,1896072624640409638),(1269,1135004421198839854),(1270,139103322046658),(1271,9187528005075795230806),(1272,136354475286653),(1273,136355549806721),(1274,136904298651801),(1275,123708951339183),(1276,1135039057694302232),(1277,1035945575462789254),(1278,1013426478284079302),(1279,123707340300424),(1280,116560917389461),(1281,8486484121853924925523),(1282,8929260079443331440723),(1283,15503745190),(1284,13208413754460270542886),(1285,783706608773414958),(1286,968356393055764614),(1287,14832328853),(1288,927821796849270862),(1289,8634085096041432768608),(1290,132505715417264),(1291,1080987068085690422),(1292,9298167939323382202461),(1293,3383659),(1294,309521584070648513799190675530),(1295,127007485706375),(1296,16174678121),(1297,94905288935628472513347613),(1298,9150666050929376960608),(1299,16174751920),(1300,981902926401323098),(1301,1080983767000817754),(1302,1695939),(1303,127008760782983),(1304,8486484158686758821927),(1305,100616455241779),(1306,41376927422658410936198717563786805270),(1307,10537320595),(1308,12655042961844489355320),(1309,2040049),(1310,7895999165808897777750),(1311,113809588076679),(1312,13909421561056567590972),(1313,316950433453554850310979813432),(1314,1040450824424702118),(1315,2028448957264014187361744988487686),(1316,247607957051759257103510880262),(1317,113643749955256794804297784),(1318,13872496542762679066649),(1319,5608490317826732245016),(1320,3416435),(1321,287236849347511855567058911254),(1322,287236849347511855016967454742),(1323,14020376746725965987948),(1324,136905372786863),(1325,13651153631026661179442),(1326,8634085135073625366571),(1327,38386042693122816755359914631568482326),(1328,963870935705796694),(1329,9150422825756194070571),(1330,963870386017198219),(1331,1040455773166624934),(1332,8782738975626274227393163868626986),(1333,15200693646215699202108),(1334,91277699838055891182370830),(1335,10335928343),(1336,13893189767),(1337,13208332681418425950255),(1338,3121467),(1339,13892763783),(1340,14020592919508079771708),(1341,129207314800782),(1342,1080987062314328081),(1344,873799495061913738),(1345,153522700935649406041897353242),(1346,1080977166776778769),(1347,8486511133003174240295),(1348,11585347945912835850266),(1349,14698004619),(1350,11142477469355365228586),(1351,13651108582383788974135),(1352,1400971),(1353,3039535),(1354,11474154070013546741802),(1355,3481963),(1356,267427389981714209783853432858),(1357,11745443982),(1358,94904919870141509616984090),(1359,13355929156954310008879),(1360,3416427),(1361,2974007),(1362,1121528813870399654),(1363,79724123619464),(1364,15975159623998677336106),(1365,93695551328666912121307183),(1366,11585118260682304167978),(1367,16175136817),(1368,981868841540862042),(1369,1769567),(1370,2312442308819152052944432278290450),(1371,1441853),(1372,11437733460926311882774),(1373,114852675792884724251983932),(1374,11208343687),(1375,12282183827),(1376,1013428127551529110),(1377,15101239507),(1378,8302030249098034610370),(1379,1013429226190381209),(1380,995414828285231298),(1381,13893189807),(1383,113813011087535),(1384,1974508),(1385,1013429227600052418),(1386,11179006164834193850394),(1387,1228815),(1388,1121520016837673154),(1389,16980582641),(1390,13651153627726985224245),(1391,1013431426891710658),(1392,8043744266731232739423),(1393,316944992291134308760995618878),(1394,118761685434515),(1395,12013715603),(1396,100616455241875),(1397,930969599781064652067789275161),(1398,981902376041529439),(1399,123709488201922),(1400,1013431426891833538),(1401,14429569159),(1402,1499283),(1403,684627416971264024),(1404,16711950551),(1405,9731948684),(1406,9731932299),(1407,1117012568180719711),(1408,123709488259223),(1409,8043708237934213775455),(1410,1540273),(1411,188),(1412,10335953035),(1413,981897980679020598),(1414,981897978665754648),(1415,1117016417008984216),(1416,119861130412127),(1417,136905573728361),(1418,10403078286),(1419,1204366),(1420,7896134285344537362527),(1421,1540279),(1422,16711950537),(1423,8302021239149262602335),(1424,1053959974374162527),(1425,963883579619401744),(1426,963883581632667694),(1427,1080981572138434655),(1428,981902378993967162),(1429,8043744272225300602907),(1430,1035947775424774239),(1431,499761),(1432,981902376712265752),(1433,1080983771698561119),(1434,539806541448798550623198240806),(1435,977398780709625990),(1436,129207314800838),(1437,316950433453550339013697060920),(1438,38689205319407381657403424),(1439,38689094629935189986885658),(1440,14056963983500848717912),(1441,4612122917624525439038),(1442,2028466290842674116885172300431366),(1443,1121520016703504534),(1444,138554371817693),(1445,8634058130525741744329),(1446,16175169768),(1447,13356005721448725102666),(1448,136905372786864),(1449,2028466291749516060052333485178886),(1450,1013429226861772953),(1451,1135039612953886941),(1452,1040449725517127830),(1453,12765709902292852490266),(1454,262466865186225991416331452422),(1455,13892763793),(1456,797232799140290606),(1457,12654745688531666354198),(1458,517286693199637728055689100903967705489437),(1459,129206508961931),(1460,123314123386402266375880770),(1461,1507473),(1462,228707009282110),(1463,316950432568012044583183843357),(1464,209465555796030),(1465,38690238436163497690366014),(1466,13892796561),(1467,12550865053),(1468,38689094494809606832078874),(1469,89686276168500196293869263313360770333863537688227102608289046542),(1470,38689094494807957900247062),(1471,316949223531480426020239458329),(1472,13892722715),(1473,316950432973840416403817455645),(1474,1094493471136735379),(1475,11622025295916583190588),(1477,1441849),(1478,1974448),(1479,241),(1480,15101296729),(1481,69521204589670402503540930),(1482,118211594469465),(1483,136904298954967),(1484,13761568335255637671942),(1485,15906644173),(1486,13208413754460270772294),(1487,12282380454),(1488,136904701657304),(1489,136904701657271),(1490,13893189777),(1491,16711549081),(1492,9187564043226314367183),(1493,15503999174),(1494,1121530463808970968),(1495,1135039612953657449),(1496,15385161086953331589180),(1497,8671005660219421860034),(1498,1843289),(1499,1843293),(1500,15101263965),(1501,7302553858654636807934968194465862),(1502,1103503418432487618),(1503,837765192430837806),(1504,12617973809),(1505,38689094494810157191938074),(1506,1843413),(1507,1974504),(1508,1040450275608510671),(1509,136905372827879),(1510,1228827),(1511,10403102859),(1512,1228939),(1513,76171514199766512648683714),(1514,136905573990583),(1515,1013426478284120262),(1516,1507465),(1517,15100993689),(1519,15101173917),(1520,127008760471591),(1521,20106703344301110340738612848971055138),(1522,14161469587),(1523,963870386151424146),(1524,7261726632733512537841696343122018),(1525,6937391252185562137352696987500616),(1526,69521315265629595798929602),(1527,11326598117525976858630),(1528,120958829699220),(1529,16980517069),(1530,1163291),(1531,221199),(1532,8634116677871190270156),(1533,1053962173465329862),(1534,1135039612953886924),(1535,1094493471136465043),(1536,38689094629935189450014746),(1537,13355827335),(1538,16617114724944771795730637837180223498),(1539,120956816359563),(1540,16175136953),(1541,8117522241875204046988),(1542,136905372795096),(1543,1117015867454570701),(1544,127006881423399),(1545,127000640020519),(1546,16617195862012035674647215093927985158),(1547,927837188333617169),(1548,8043618171440365387911),(1549,1044962122311327951),(1550,222108463186019),(1551,136128068501605072126751663333406916403206),(1552,12175256455500821782571),(1553,138554908754137),(1554,13624262795),(1555,1040449725516931207),(1556,8929264583050610270409),(1557,1540153),(1558,466993),(1559,9298280542513307263160),(1561,13892698251),(1562,940873120095320660024565923891),(1563,824254399454986286),(1564,113809789435950),(1565,12617908281),(1566,16174743697),(1567,1040449725315375251),(1568,873790146729861258),(1569,16617195862012337906097615151594356742),(1570,13318999627365622546498),(1571,2271899778577775247328590166507564),(1572,1908920),(1573,10067517575),(1575,1163287),(1576,2535581007852255610590876081225762),(1577,1261591),(1578,221207),(1579,1089973376754573478),(1580,118761685434451),(1581,12617965721),(1582,1540145),(1583,819734303528837174),(1584,118761685926041),(1585,819733754846912566),(1586,1540281),(1587,1666456664415027250),(1588,1643868843061641250),(1589,16175169681),(1590,104575551798932480008347677),(1591,819733753772818478),(1592,114852675792886373922201692),(1593,9150404798711757217846),(1594,8929206035155875692742),(1595,114852675792881974466011165),(1596,1080977172481187894),(1597,16174776465),(1598,20771641885508748347590385332159676450),(1599,1013431425616593053),(1600,111838699131638170830815282),(1601,95665162895406),(1602,16175136913),(1603,16174424169),(1604,846851935645522180025751257095),(1605,846785747288966696202599587919),(1606,11585253370320728317994),(1607,981904030141407378),(1608,139104396075153),(1609,9298280542513307222200),(1610,1247046469598402444111371694857565554346160134192789567782743683227720),(1611,2039984),(1612,16712081553),(1613,2150183031385254387290908018622474),(1614,123709353738286),(1615,1261583),(1616,8929061901822569136274),(1617,136905572950073),(1618,120958493655094),(1619,132506923630797),(1620,9298280542513307295960),(1621,9298280542513911234761),(1622,136904768684185),(1623,14429692051),(1624,38689906390261073732845630),(1625,1121520016971997378),(1626,1612416766616059942),(1627,8633913992245169733770),(1628,75264524660127665011499202),(1629,127558852821167),(1630,12550643854),(1631,13893157039),(1632,842273196279382070),(1633,1253521),(1634,7637771786870221488182),(1635,118761685434503),(1636,127005405601962),(1637,16175046861),(1638,37782510954696409776373792),(1639,66498447057536491931697290),(1640,94905289007702009469853725),(1641,16175169711),(1642,133605696028768),(1643,2596457948433337581042625440620570),(1644,13651113095330338922551),(1645,1135044011537137876),(1646,15975159617400802197518),(1647,14429667475),(1650,8486470663288824971398),(1651,73148055835491134084399250),(1652,73148055835488931839885447),(1653,8265109701964690702432),(1654,10134642830),(1655,8633913992245169840270),(1657,114852675792886373519163437),(1659,1008885488952279119),(1660,2028404386888390116771249403281414),(1663,13893132463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c407383331489 0x2c4459a81b5165a 0xa22073c3350a2a 0x2af2303c11315ce) (w 0x2a04303897b0132 0x21fc58880e71092 0x1e7c19a40e789fe 0x4640898ae0948b)) (q (w 0x232c2ee88ce94ff 0x2b9e0e7828c959b 0x264c0ca80d301ce 0x29fc0cc8099131e) (w 0x2ca2596c4ff1622 0x187c31388cb04a2 0x2b641c78afa966b 0x2c440468aec9713))) (q (q (w 0x232c20e88ce97bb 0x13fc30f8619166a 0x1fdc5bd8b32883b 0xdec2748ca701f6) (w 0x11fc56c860b1662 0x10744678b29119a 0x21fc19a86190c4e 0x12e421f828f09fe)) (q (w 0x2ca40a38cd6883b 0x2c3c55889cb032a 0x192c3fb84f7054a 0x2c4404c898f1326) (w 0x107446384070972 0x2bb403985150a26 0x269419a8bdd0f66 0x13fc46780e7165a)))) (q (q (q (w 0x3c419986708c17 0x2d5456c831b17f6 0x182c0aa84e9032a 0x84443f85a7045e) (w 0x2c4404c898f1326 0x1454289841d080e 0x2f743d98aed00e6 0x2cb44d2833509fe)) (q (w 0x76c5ab460b81ce 0x10743058b330ce3 0x2bb403985150a26 0xcd427f8bdd0f66) (w 0x182e0738b2d134a 0x182c2738b4b09c5 0x1cc28a8513083a 0xcd45ee87b315da))) (q (q (w 0x39c27f887f1622 0xcd2073cb2d134a 0xd444fd441d8a26 0x182e1a789fa86a3) (w 0x2c444c9c0931849 0x2c440738093074a 0x26960ab819681cf 0xe9c4a0803112f5)) (q (w 0x26340cc8197019a 0x2c44073898f09fe 0x89c161828c81cf 0x1840318a488587) (w 0x18e28d85c680c3 0x1eaa4c7c5650b69 0x2ca642f8aed8776 0x2cb61e483b70f5d))))) (q (q (q (q (w 0x86a599ccf7113d 0x6d44d946b38d66 0x2a1e543884a9367 0x3e2596cb2d19ed) (w 0x285c42240f99556 0x234c1db88ec942f 0x143259ac8a31557 0x2aa43284b7b899a)) (q (w 0x2f7611c87bc9553 0x662618c2e71305 0x33860848c4d812e 0x2122618cc31135d) (w 0x2722671c86305ce 0xbac5df4cf182ca 0x33d62dc8852977f 0x1cda67dc3bb10d9))) (q (q (w 0x310267eca11076e 0x3106111822100aa 0x217c680c3b90f55 0x99631182649a07) (w 0x10041f74d05858e 0x29043004401894e 0x129e2c3854d0c9a 0x882520c02b0331)) (q (w 0x58c0cd4d07857e 0x42c0ca4d09820a 0xf961f2833e9a17 0x74c686c1cf0441) (w 0x34461dc885e9a1f 0x66a689c3c910d9 0x73c10f4d15812e 0xee4542421f83a6)))) (q (q (q (w 0x20041e487a4950b 0x12fc26088069a2f 0x346e0b38d029a33 0x2842681c1631a05) (w 0x346c68187650772 0x59c0b189809a07 0xeec39b4d1b90ca 0x273e61389ce9a3b)) (q (w 0x662613c3691595 0x34c5734d1f823a 0x2322573c11d141a 0x1f0a690c89d076e) (w 0x1f52691c80508b6 0x2b9a692c8cd08b6 0x21b2573c11d179e 0x2b9c0ca4bcf9652))) (q (q (w 0x175c4e74ae7823a 0xa346508a770332 0x290408e8ae70012 0x30c24e7cae7023a) (w 0x1fb2573c0970122 0x3442693c8650982 0x16c10f4d11813a 0x65c08a811b1862)) (q (w 0x273c17488210332 0x16642db421f85ce 0xb9c0fd88311863 0x76c17a82e51a1a) (w 0x1ea40ca87910466 0x22c048896d022a 0x208410f809712de 0x87e17389cf05d2)))))) (q (q (q (q (q (w 0x73c1128d11177d 0x87c4e7883f177e 0x25be07b80368f23 0x2efc3c8823b1a25) (w 0x1e4610f89cf107e 0x3446336873d0a3d 0x34a628a846913d9 0x2b9a695c21f10ba)) (q (w 0xbd411282e5195e 0x20fc5df8233039e 0x219469589cf043e 0x2bba3c8c21f0f22) (w 0x16c1114ae797be 0x65c08a811b1306 0x1eac11c808b0332 0x87c41f8bbf0f22))) (q (q (w 0xaf417a421f939e 0x59c3b282390446 0x6640cb81150236 0x58c66f42bd843e) (w 0x22c04887648f23 0x87c3c882bd012e 0x273e1db87ba857b 0x283266fc3c911e9)) (q (w 0xafc17a4d2b823a 0xb140cb4d2d843a 0x13da696c21f1a5a 0xc4c18885130c3a) (w 0x4c67f8d031302 0x46c0b3816b02b2 0x2841548199032e 0x340e10f8791057a)))) (q (q (q (w 0xaf4686823b1a39 0x25c04e8a111a5a 0x87c3c88d030122 0x116c170877e857b) (w 0x20f44168839105e 0xa8c147883b0f8e 0x21c50642e18592 0xfba681c11d0102)) (q (w 0x10f421d83ff0c46 0x1e4408d8199005a 0xee43dc4d0d8c52 0x20b417588489a5b) (w 0x282c17589ae9a5f 0x20bc175884a9a63 0x1fdc26688ce9a67 0xee444e4d359a32))) (q (q (w 0x1be637c88a89a6f 0x34e63e085dd0f79 0x87a69dcd2b1a61 0x131c3bf4d3d8c3a) (w 0x20f441d88391a7f 0x343410f4d418fd2 0x216469f88549a1b 0x350417587eb10ae)) (q (w 0x214c5ab85109a7f 0x31cc2ee84a71a66 0x216442a8851109e 0xb82253c43f10ae) (w 0x10fc25382eb0a2a 0x76c0e785431a7e 0x34f414782c905ba 0x188c3138529054a))))) (q (q (q (q (w 0x4743148d2f001e 0x343469d8167032a 0x341415e821f0f22 0x6540cb811d00ae) (w 0x1e446868d3b02ce 0x63215ec21f057a 0x636227864f0c9a 0xb8642982eb106d)) (q (w 0x129e42382eb1055 0x31a686c6291a5d 0x146c427470f8e1e 0x34ee192884e9a67) (w 0xb2414786231a7d 0x215c22782df05ba 0xa8c3e48c65054a 0x343668682bd094e))) (q (q (w 0x20ec22786231a81 0xb2415282dd05be 0xaf4253828f18ca 0xa8c68682eb0f8e) (w 0x3194314882c98cb 0x212a632cd0d05d6 0x17940f54d0d8a2a 0x10ac2bb85c50656)) (q (w 0x1e243858a1b0f2e 0x161c55d83d30a36 0x214442a884f098e 0x2084420884d0fd6) (w 0x20ea195c64f0c9a 0xa740c68c9d1926 0xcac17587c71072 0x9040eb82e10a86)))) (q (q (q (w 0x73416482dd138a 0x187417b82f30a52 0x3c408286270c46 0x18a46978c650c9e) (w 0x1e4425380b90022 0x3052195c1951a62 0xa40cb49c5864e 0x25941704c15832a)) (q (w 0x90411f81970126 0x30541958c6505ee 0xbac60b87a692cb 0xb840cb809312ca) (w 0x319417b8241047e 0xb861608c150656 0xec0a1840b0279 0xb84179432b8212))) (q (q (w 0xf243d142e198ca 0xd7c1ac8b528817 0x3056162822692cb 0x4f260bc3b90fa1) (w 0x59c0cb4c6583aa 0x34be11982f69927 0xbdc17a82bf1a1d 0x65a15fc2e10466)) (q (w 0xbc4a142e182c6 0x1ee41dd88f49287 0x227c67b88d69a63 0x1e941dd88009a7b) (w 0x35061dc88d69a7f 0x2a144e7c9cf0f5d 0xbda6a1cd3d150b 0xc5c27b4d45839e))))))) (q (q (q (q (q (q (w 0x87417a4d47862a 0x286669a8a18843b 0x2e426a3cd470a25 0x14a42a14d498972) (w 0x8926a5c6270c46 0x149a6a6c029005e 0x7ea6a7c5830c3e 0x343c6a8c22500ae)) (q (w 0x16c26a9c1d3039e 0x73417c4d558a9a 0x156c2db42f9839e 0x355e2b385ba8b6f) (w 0x14e26acc35d0945 0x7a42bb47418e82 0xd4c1a789189ab7 0x35762b185429233))) (q (q (w 0x241a4d6c44f1359 0x27c64f888dd0cb6 0x1e726afc29f050d 0x3002497c51b125e) (w 0x1f2a600c2e9029e 0x1f226b0c871089e 0x184a6b1c857089e 0x211c10f8d659892)) (q (w 0x10fc28a884b0896 0x343210fc2e70552 0x1f2410f885708b6 0x1f5a10fc2e7087e) (w 0x236a686c449089e 0x343668687e30896 0x359e458845b0fa5 0x8cc6b4c29b05ed)))) (q (q (q (w 0x2ba26b6c21f1ad7 0x35c1334ae98226 0x32a428740d78ba6 0x34346b388bc84cf) (w 0x1f44225889a8ba7 0x10e406b82889953 0x3436506896a81af 0xdb626a836d096d)) (q (w 0x359e46a844b0fb9 0x35be3f0844b11b1 0x8826b8c3b70fbd 0x47406b4d7380ae) (w 0x20ec41589a317aa 0x2ed4417845b0896 0x10fc10f8d6d0f8e 0x50a06bc2e90552))) (q (q (w 0x10fc410810b17b2 0xb9c1748d2f0546 0x89206bc0d70546 0x2d5428a41439ae6) (w 0x315c15d8286843f 0xaee0e88224850f 0x58c68649a383ae 0x2f5608e895502ce)) (q (w 0x2f6618a83790749 0x28426b6c3b710ed 0x1bf26b9c01319fe 0xa9c5bb46a98d52) (w 0x2dde26c85128dfb 0x2b126bac4e9043d 0x2c2c4238d7788d2 0xcd442183930a06))))) (q (q (q (q (w 0x41408489ae9617 0x14a618485289af3 0x1912073c41301cd 0x3542004645881a) (w 0x298608e8a608803 0x17ea564c3051591 0x42c6bc45fb860e 0x26464c883349af3)) (q (w 0x2aea36ec6530db9 0x13fc0634abb8caa 0x35ee0848c4a818f 0xa72645c5011915) (w 0x6b44cd429d866a 0x2f5e18c8bd69337 0x72255ac2ff1569 0xbf464d41c98012))) (q (q (w 0x178e28085e29937 0x24d266bc65519ad 0x194c59d49358cb2 0x1d4e28087529677) (w 0x2fb2644c5031911 0x14bc6284bed862a 0x31f62968c7c98a3 0x12ca404c52f1011)) (q (w 0x14b45f144b3834e 0x29a61748a6897c7 0xd6a185c4f90615 0x13fc075435b89f6) (w 0x44632c811081d7 0x2b8a195c0090655 0x13fc4f14ae38a02 0x1dbe014876e89ff)))) (q (q (q (w 0x894151802f0241 0x33417b82bd05ee 0x29ba4f1c199032e 0x146c29d4d7d80e6) (w 0x30660038c189aff 0x89c02f858103f5 0x8ec41a405f874a 0x278e4f188358472)) (q (w 0xba4410805f108a 0x208202fc2e70552 0x278e17382e913c6 0xcc0cc8cc5032d) (w 0x17c4f18845074e 0x2e34429405f85ce 0x22c41a87a90776 0xba4410805f12da))) (q (q (w 0xb9e6b4805f85ce 0x1f0241ac7330a19 0x1fca4f1c8ad0772 0x8826c0c7a50772) (w 0x2b6428a4d839aa2 0x361e192853c9b0b 0x23ca6c4c3b90f6d 0x10ea6c5c8ad064a)) (q (w 0xa41454d8d8682 0x36460aa8abe9b1f 0x31025eccbd913f5 0x15fc2944c4180b6) (w 0x364e1dd87be8aff 0xee44554d959156 0x153451c84289b2f 0x28e6327864d064a)))))) (q (q (q (q (q (w 0x366650883bb0ec9 0x1b3633d86cd052d 0x241a6cdcac90a25 0x6626cec8f30a9a) (w 0x185c62b4d9f8116 0xaa402f82e7039a 0xd3c0e185469b43 0x2b126d1c5150a4a)) (q (w 0x14a42a0862b069e 0x368c0e48a0b001e 0xaa430385150a26 0xba402f829b1b42) (w 0xa1e0e682868393 0xbcc17381c90c3e 0x20da0e4c05f0536 0x20bc17482e716c2))) (q (q (w 0x7225b0c2e91417 0x9045b082e703ae 0x90417341c985ce 0x14946d08d4696c3) (w 0x1e9c62b83c9105e 0x2d8441b823f039a 0xba4154805f05ce 0x65c1dd89d08a4b)) (q (w 0x7343d38a8102ae 0x20dc4138525047e 0xba402f82e716c2 0x282a292c05f0536) (w 0x27a3d3c2e916c2 0x302c3b58d8f009e 0x56c33089ff157e 0x8fc0ea81cd09b2)))) (q (q (q (w 0x209e179895b05ca 0xb4c3bf87611905 0x136426b87e9107a 0xa7c41d85130972) (w 0x1e9c64e8827051e 0x35c5b088370a4a 0xaa4173822900be 0x17e17481c91066)) (q (w 0x35e08981190025 0x17e02f823305cd 0x1b7204dc09b147d 0x153448141c985a6) (w 0x153447c42e791de 0xf942a442e991d6 0x1496089893887cb 0x2c4b58a6113ad))) (q (q (w 0x230406388b08eff 0x202431d47a791b2 0x22ec2ee88be8fd3 0x20be1ae857a904f) (w 0x16ea2e2c3d30b89 0x13a456945698ad2 0x20f65db86389067 0x6ba49cc3c718a1)) (q (w 0xeec45449d185ae 0xf1c3754a0b8f7a 0x2d861dd88ac9503 0x1f02201c4030be9) (w 0x177447e4b6196c2 0x131c4654c839202 0x1a543c94c9d9006 0x36862ee88568f27))))) (q (q (q (q (w 0x2e726b1cd63108d 0x1b1449b4da38a36 0x24de2a686008d8b 0x5d406e80df00c1) (w 0x8f4111406182ee 0xb740ae82c681bb 0x19b41d686f082bb 0x363e0158d8e9b4b)) (q (w 0x1b726d3c1170511 0xc826d4c65316e2 0x157c2dd4321985e 0x33226d5c2410abf) (w 0x308c3094dad8466 0x36be15285630c1e 0xbdc28881d50289 0x36c60f98dac828b))) (q (q (w 0xa026d9c2a50c1d 0x1c041ce4db584a2 0xafc3e54db79296 0x2b5410b4db980be) (w 0x1ab43ee8d4f03ba 0x8bc3e582d3029e 0x1f7c57b87a30f22 0x2b440398093011a)) (q (w 0x24ec3278a71074a 0x13a43e18acb0f8e 0x11a45698ac9071a 0x1f3c3ea8b0d1662) (w 0x6d44db46ad8972 0x8bc2d887c90ece 0x1e8c2a68587157e 0x2343e387df15ee)))) (q (q (q (w 0x12ac1b880730132 0x1b141d38cbf16ae 0x193c329862d0fb6 0x140c3e88b390fba) (w 0xd5c56544ab8fa6 0x2b4c3a38af68ecf 0x24ec1d383890126 0x11d419a87cf066e)) (q (w 0xc6c199846e936f 0x26dc59884d309aa 0x1f8a237c3350f9e 0x2b641a783530956) (w 0x134c18d846f1566 0x135c3f284d50f9e 0x2bc419a446f866a 0x1452237c7cf08de))) (q (q (w 0x12ae19a846f0d5a 0x12ac3f2818109c5 0xcd43e7846f1662 0x13545698ab288df) (w 0x1f4c3e78335161a 0x11be23787d10a06 0x12ae209811b149d 0x211215dc09d0575)) (q (w 0x208a356c8a3036a 0x8524dbc05300be 0x183a527c5c71526 0x7a454c45f18be2) (w 0xbac41f4a9380be 0x2a8c13f4a9980be 0xbac28d81b51ab6 0xfe46224aa384a2)))))))) (q (q (q (q (q (q (q (w 0x171c1a485590702 0x14ec29f857b0b96 0x24b428d81e91546 0x1b0c52886c7152e) (w 0xbac0da825104fe 0x6c40ee82209547 0x2bc603c88a895ab 0x2c3641f81e910a1)) (q (w 0x2cf2598c0f10871 0x1f2c59cc65b08b6 0x1f82622c33510ca 0x2ce619a88d91672) (w 0x1ce44c084c112f5 0x1ce40d087649b77 0x6840cf87a29b7b 0x253e02f894e9b7f))) (q (q (w 0x302417986410b69 0x242e48586508c83 0x302642b81b511e1 0x143a6e0c383148d) (w 0x19543ce4dc389d6 0x10c67c4dc580be 0x2f0a021c219042a 0x25c1134bc380be)) (q (w 0x102620485f699f3 0xa126e3c0290329 0x17c05e8dc9849e 0x14c413881ae9b97) (w 0x13f61e984fc84e3 0x1b2c3008535129d 0x17c49086510ef6 0x37360da88ea8a6b)))) (q (q (q (w 0x373e10c895110a2 0x2d526e8c5871ab5 0x11b43fa84e910f6 0x375611c82f49ba7) (w 0x375e02f82bf10bd 0x2ec2198c3310945 0xc6c1a28b6d1012 0x2d3425c84e51172)) (q (w 0x7dc064808b199e 0x65c0148a6512d6 0x21ec4098879032a 0x194c2c282a900be) (w 0x2ec626486ea969b 0x37660cb815712d5 0x376e26584c90de1 0x3442265c4cb1761))) (q (q (w 0x150a5d8c5dd0bd2 0xa4c3364ddd9346 0x37860ac8b749bbf 0x17f62d885fd0c6d) (w 0x18c630086310b61 0x33626f1c1551391 0x287a6f2c8bb104e 0x22c0cb40898112)) (q (w 0x379e54b8576943f 0x1fd2517ca2f07c9 0xb2416e8abb099a 0x37ae0ab8b089bd3) (w 0x18426f6c05f1241 0x7046ae4def88fe 0x18fe31f86509be3 0x37ce11081d10b75))))) (q (q (q (q (w 0x2d6a6facbdf043d 0x51c0cd47678ece 0x4140744df781e2 0x37e61dc88b081d3) (w 0x37ee0d88c4f0505 0x15c631d85710945 0x37f645c83bb0f61 0x35460e08d511991)) (q (w 0x2aea6ffc2330915 0xb9417a4e01976e 0x38161dd889a9c07 0x276a703c02f196d) (w 0x2d345354e0981e2 0x12e426c8b111242 0x65403780c9030e 0x25ac0aa8df9161e))) (q (q (w 0x25c32987b11136 0x89445e808b013a 0xa9468781db0286 0xb2417b805f039e) (w 0x8cc2458e0305ea 0x22ba037c8610c5a 0xaac5be4a6b96ee 0x15a418d42ab80be)) (q (w 0x2d3627585128ad3 0x17ba6fcc4c118d9 0x54c5bc4e0b87f2 0x2a7602f8a9c9c1b) (w 0x5b2707c2511785 0x2cac54e4e1194ca 0x384e30b861b1176 0x22bc36d84c11069)))) (q (q (q (w 0x174c0cf861b1c26 0xb8c3fa848b0fa6 0x196c19a88610592 0x22fc11988bd1162) (w 0x8cc17a884700de 0x190c45f48358a26 0x8cc17a883500de 0x20d61198c9680df)) (q (w 0x27bc2dd406f80de 0x372c5e14e139172 0x17c32886cb049e 0x1cf40f3866a9b97) (w 0x147415881b3017a 0x9444a78db5153a 0x204c43c88bb1bca 0xe3418d4e1580be))) (q (q (w 0x356a70bc5b9142a 0x386e2c68e198a3e 0x22ec28c85db19b1 0x32e430f8ba10c1a) (w 0x1836423887b0ab6 0x2a5602f8a9504fd 0x384a138c2711901 0x85c10d8229036a)) (q (w 0x2f1470b85129903 0x79c0d980e099b3 0x163431d4e1383be 0x197c17a86650592) (w 0x22bc25f815302a2 0x195c40988b310f2 0x22c430f88b70c42 0x8a40d98a890452)))))) (q (q (q (q (q (w 0x2ab402f82170436 0x2d6c02280e09513 0x198410a88af0366 0xb4417a87f50452) (w 0xadc15a82c905a6 0x21e4544807317ee 0x252c39188131166 0x1ad45b689bd12f2)) (q (w 0x22c432b83350ca2 0x187c45b4a8980be 0x218470fc1e91c3b 0x211c544806f1056) (w 0x22fc430806f1056 0x2df40d981029513 0x8a41478685042a 0xb4417a82f30cca))) (q (q (w 0x25e455682b10592 0x17c32886b516da 0x388e31288ae9c43 0xab445b8da9097e) (w 0x22cc0628e2103d2 0x22c432b83351026 0x1472710c05f04a2 0x1994147869f0a6a)) (q (w 0x77c16482cd05e6 0x38845bc8a9d03d2 0x1dec6f285c9149a 0x2db4490897914a2) (w 0x2a2445d882704a2 0x17c40988b3117a 0x2184037882b108e 0x22fc4588657066a)))) (q (q (q (w 0x388651d88b88a6b 0xb2407a4e259576 0x2db44bc82b501eb 0x9b431c4e2780be) (w 0x38ae25f86389c53 0x2aec2c28bcb1171 0x2aa2716c8b50c76 0xa12554c05f03d2)) (q (w 0x29226bec2191afa 0x18e42f28d7d0366 0x19444ca89bd0d96 0x28ec45c8dc516da) (w 0x8a44d882b103be 0x12fc0a98151192e 0x204c4598879115e 0x51c128865700be))) (q (q (w 0x94455488b70c4a 0xcd445886571176 0x22c432b83351786 0x2a2407a88bb04a2) (w 0x20ac42388610a6a 0x386a29ac8bf00de 0x6cc33580e10e7a 0x7a4554821b036a)) (q (w 0x2a8435a861f116e 0x22cc43c8b6d0ca2 0x54c2df805f1026 0x187c5fd49b182a2) (w 0x139418d8515069e 0x3240828b0f199e 0x2c445ba809312d6 0x21ec4578b2b1362))))) (q (q (q (q (w 0xa403988bd0ca6 0x18840a38197032a 0x864616828289cb 0x65c0ca807301e2) (w 0x25e470f82b49363 0x22f432984e516da 0x1bc4158535117e 0x2a26430805f108e)) (q (w 0x8626bec28f0501 0x17c5414e1b80e6 0xbdc07889a09507 0x85403982290332) (w 0x29b60da8a6d1343 0x18ea4d0c9a10435 0x1b4c3c48a930926 0x124e02f81e9056a))) (q (q (w 0x25442898ac91249 0x22e4114855d0a2a 0x2c442498587147a 0xad436c8995115e) (w 0x22fc02f88b703d2 0x29b445a86210927 0x1b6436b899512e6 0x187c45b81e9056a)) (q (w 0x211c02f84e51512 0x1bc415853510c2 0x139645f88bd0ca6 0x5545888a7712d5) (w 0x6540cc805502b6 0x1e7414180f1124b 0x28f6358899512e6 0x147c07080450af5)))) (q (q (q (w 0x1994078869f0502 0x1cc0da81b30332 0x1ad43658951042a 0x17c5b686511542) (w 0x28f410a4a8983d2 0x55c23a896a947b 0x197a549c197162e 0x1d444b583610172)) (q (w 0x2a4c03980930132 0x1a7c4578b110a3e 0x6cc45a86650c42 0x7a45448a3d036a) (w 0x1fd4114861f116e 0xb441668c2b05ea 0x194c27282c905a6 0x204c4598879117a))) (q (q (w 0x218445f884700be 0x1396037882b0b7e 0x1d4628984d51b09 0x28f64ca8dc51c41) (w 0x1b0c0cb89791919 0x17c10d89a100e6 0x125471249a183d2 0x26f415a8621115e)) (q (w 0x26843578a3d12f2 0x6d430f88b703d2 0x124070449580be 0x8b45548a970af2) (w 0x320432a8dc50b0e 0x51c0cb8073042e 0x17c40988b310f2 0x7a451e89a10366))))))) (q (q (q (q (q (q (w 0x36ca549c61f116e 0x19544f785430b9a 0x26840d88a931c4e 0x187c45b81e9147a) (w 0x36122e6c495116a 0x10745958a3d89d2 0x173432586210926 0x21ec24a88b50c3e)) (q (w 0x2a2470e4493917e 0x16fc40988b310f2 0x28f420e44958caa 0xa3c51d88b9092a) (w 0xbd417987f50452 0xb2416982d1059a 0x124e45f887b0926 0x1b4c3c48bb71c59))) (q (q (w 0x211c24984e4892b 0x1bc41588610a6a 0x139651e85128927 0x2db22e6c2d30fea) (w 0x25e44ca897314da 0x17c15886d90dae 0x1b2c0a389b094db 0x2a2602f86511786)) (q (w 0x2fd47044a93836a 0x336428a4b2b8332 0x8a411788b91903 0x1cc04682190f62) (w 0x2a4c3128b111656 0x22dc0da805f10f6 0xa12536ca6d03d2 0x25e44b98a9d18aa)))) (q (q (q (w 0x29b4549c6af0d62 0x22ec128805f036a 0x9445444c8d908e 0x2a2645f86531176) (w 0x3141fb86e907b5 0x172436e873b0936 0x295452889bd0a3a 0x6544d880f10d86)) (q (w 0x8a470d449b828e 0xa3c07882f70332 0x268424d8a8313b6 0x94445f805f1512) (w 0x266a24dc8271176 0x79c0ef8293018a 0xac470a8de50b92 0x2f0c4bc8a510d96))) (q (q (w 0x17c5548b6d0ca2 0x22fc32988bb04a2 0xbda4d0c1b3104e 0x1b5c11489731afa) (w 0x26c602f82b10daa 0x5240a88a6b0fe9 0xa4c28e8a5293b7 0x197c33486650e76)) (q (w 0x26c40f381df13b6 0x65c0ca807301e2 0x204c4598879028e 0x124471149b184a2) (w 0x1db43c485c90dba 0x26c454e86d70da6 0x124645d8251116e 0x1e244d8cbb70db9))))) (q (q (q (q (w 0x17c0f482b10da6 0x2a4c24d4a5584a2 0x126e45d825100be 0x126c0d984911341) (w 0x211c45d8c8d14aa 0x22f441388bf0ca6 0x1dec5da86028923 0x126e0da894f1352)) (q (w 0x7a45be8c5516f1 0x17c3738de50a3a 0x22fc32988bb04a2 0x25445fb89d88dcf) (w 0x1b1c28e899503d2 0x2494078828114a6 0x126c336873d0dce 0x30ac17a87f50452))) (q (q (w 0xb2416982d1059a 0x22f432988270922 0x22fc02f88131166 0x124642388bb04a2) (w 0x126e128805f1525 0x126c53686551c41 0x22ec12888bf036a 0x20ac2498491108e)) (q (w 0x1b9e037853510c2 0x8644d0c229192d 0x17c24d8b2b00e6 0x9c45be449b84a2) (w 0xac4078873b03be 0x19dc3b681950cd2 0x1e6c0a389db02a6 0x204c43c8bc30ca2)))) (q (q (q (w 0x9c60d9825100be 0x23436a822f0f61 0x2c5c0b646d580e6 0x79c36a89a9832e) (w 0x172c1ec8669007a 0x19b40d7873d0a3a 0x18e445c85e50b22 0x1db43c4860d0c76)) (q (w 0x1fd451186d70da6 0x2c4420e84b9147a 0x22dc31288af04e2 0x21ec40988b310f2) (w 0x126c0d9825100be 0x22ec24886e7116a 0x218445f85350926 0x9c6037882b108e))) (q (q (w 0x9c40f484950561 0x22ec12888bf00be 0x124c24886e7108e 0x2184037882b0a6a) (w 0x14a465c826684e3 0x195445c89ef0a86 0x22d424d81b104e2 0x22ec45f887b0dce)) (q (w 0x20ac2498491108e 0x1734037853510c2 0x22fc29a84930922 0x1bc415886110f6) (w 0x9c661888b884cf 0x12462e38e0b0b95 0x19b434f87770a3a 0x79c70644938cca)))))) (q (q (q (q (q (w 0x177c06083db0cd2 0x2db452885c70b96 0x22ba1edc6e900be 0x37da24ac1530c36) (w 0x122c3e9449b80e6 0x8a424d8283052a 0x14d615a82150436 0x9c22e6c1b500be)) (q (w 0x14f4114854b0a9a 0x9c600c80210432 0x22e410c82291861 0x14fc2a5854d003a) (w 0x377c39e85210a76 0x77c07082710506 0x21e445b85cd03ce 0x6d402f88131166))) (q (q (w 0x17c0f48534803b 0xa4c1388a488a6b 0x9fc14281e703be 0x204c45988790562) (w 0x72138c1b500be 0x14d445b827104a2 0x25e435a86cb0e86 0x2db4328879b1b96)) (q (w 0x122a00ec05f036a 0x1f4c10c82718452 0x253c14282950936 0x171a29ac05f04a2) (w 0x1cec0d7851d0bc2 0x2df414786be8a7b 0x19a40a480bd0fea 0x77c29a81b30a7a)))) (q (q (q (w 0x2a7455482b103ce 0x1b2c30b88bb04a2 0x19444bc8a510d6a 0x22cc43c801d16da) (w 0x211c430805f1026 0xcd4133806f1056 0x7645888bd0cb6 0x2aa429ac619116d)) (q (w 0x99a2e6c8bb04a2 0x21842e6860d8c2e 0x1bc4158335108e 0x7456d88b90cba) (w 0x85200ec8b104ce 0x173602f820703be 0x1ad45bc849b0435 0x253a369c05f0ca2))) (q (q (w 0x196c32886cb1856 0x1b56164805f117a 0x10c36780f30531 0x6d410c80190d36) (w 0xa141478bc104de 0x1ad436585cd129e 0x2b6c45c865d0ca2 0x22ec12886d50bf2)) (q (w 0x22cc43c81b50c1a 0x211c430805f1026 0xcd4133806f1056 0x10e00e82c91162) (w 0x22ea14cca4d0205 0x7436a86cf8c2e 0x218442383351162 0x52416d46d584ce))))) (q (q (q (q (w 0x9cc52641498dbe 0x147439e81030cda 0x81c29e868907b6 0x21e424d80bd042e) (w 0x2db452888131166 0x1e6c48a86510d6a 0x196c02f825116f2 0x40c4be82aa8207)) (q (w 0x17c1288b790ad6 0x9cc14c41038cb6 0x197c10386870cca 0x126c05e8951000a) (w 0x204c45988791b6a 0x245432886cb0d6a 0x25f402f865b0f36 0x2de408188b7092a))) (q (q (w 0x22ec128805f0cb6 0x1cf42f0866c817b 0xf6c060851d0b92 0x17c5b68a510a7a) (w 0x40c6158b7c8207 0x79c0ef853d0cd2 0x22ec12880bd03d2 0x294436a81b30c2e)) (q (w 0x21e445e865b16da 0x218402f88131166 0x99c037882b108e 0x7416488b1066a) (w 0x94436740bd8086 0x7a42494103908e 0x9fc142826f0da6 0x294440988b30b9a)))) (q (q (q (w 0x194436586b516da 0x85a14cc65d00be 0xb6e02f849b18ba 0x19b416786bf0fe9) (w 0x155a1edc8131166 0x81c10685b1069a 0x1a6c0a4899a8aaf 0x1ddc24884950aae)) (q (w 0xa3c13783db0e9a 0x22cc5bc82db0556 0xb2431688471026 0x294456d88b90bf2) (w 0x24843ae86510d6a 0x52602f8b6d0206 0x19ac13780c11b69 0x171c2e4851d0e7a))) (q (q (w 0x79c0ef849304e6 0xa640d9814903d2 0x1b2c081860d1176 0x21e45b6865114a2) (w 0x218402f88131166 0x7419a862d108e 0x1bc41580430bf2 0x2f456d88b90cba)) (q (w 0x385a00ec8b104ce 0x40c4304043880e 0x2aa445b40bd84ce 0x5260f485348207) (w 0x17c1588b2f0429 0x1b0c4ca89790292 0x211c02f827f0d8e 0xd3c2a341499056))))))))) (q (q (q (q (q (q (q (q (w 0x144c271851506a6 0x5240d881b5116a 0x526415884710f6 0x52414a898b0fa5) (w 0x218443d88bd017a 0x74133806f108e 0x99c43d879e80df 0x37ba00ec06f003a)) (q (w 0x1c6422f406f854e 0x7a415840bd8d3a 0x99e28d85ca8293 0x17b214cc1d70be1) (w 0xaae300860507f6 0x15ea16dcc690b2d 0xf6e28d8b6d1542 0x315a22fc35d153d))) (q (q (w 0x286c6e84491837e 0x2dac14d801c8927 0x14d62248d96892b 0x21222abc3d314b5) (w 0x2fbc12d45cd8f0a 0x241c25f88cc8bdb 0x1a1e0248c9a8c1b 0x17b229ac5350a19)) (q (w 0x2a6a061c1ab0186 0xedc47e45ed812a 0x1a6e1db88f48d13 0xc9453946c7914a) (w 0x143422487be8d9f 0x13344f145358a6a 0x214a29ac5351b02 0x1ef2369c84f0ab6)))) (q (q (q (w 0x184236ac8a90772 0x195446b46118c8a 0x143425f8d368c8b 0x24041db88ac8dbf) (w 0x17362e688588dcf 0x24ba374c31d01d5 0x1eca38cc1b5064a 0x22223a6c7c1097e)) (q (w 0x1dde17f887d15c6 0x204e298852d0bfd 0x20ae18483030a81 0x2db44ef837d0945) (w 0xe4c5424847897a 0x276653188f890f3 0x2eaa343c37d0d0d 0x376a4edc3090606))) (q (q (w 0x1a2445449ef8762 0x28f61db886c9437 0x1aae25186ab0941 0x14fa524c1b51b0d) (w 0x443944a53864a 0x161c4534a55801e 0x28f442f4a63914a 0x6460ab8190947b)) (q (w 0x29ae12883d30b95 0x29b647d84bf118d 0x19a2541c3b71421 0xc745d54a8982a6) (w 0x2a260a88a889527 0x35fa54fc3ab16a5 0x2b6c47c4b2b836a 0x29225e0c8fb11ea))))) (q (q (q (q (w 0x33444664bef8a9a 0x21c447c8907100a 0x197432b89009863 0x21b40f488f498bb) (w 0x137e26f886c98d3 0x2a6615f8a99136d 0x251a646c3bb0f81 0x8fc17a49478892)) (q (w 0x35f619288ec99a3 0x36063e8845b1155 0x1e8a6c3c913076e 0x36041dc87bf08b6) (w 0x68c3d84d818a1a 0x68c3d24d978fa6 0x241a6d9cdbf0f86 0x278a6dfc7e508b6))) (q (q (w 0x36fa6e5c50d097e 0x22fa6dfcd81097e 0x372a6edc7e50896 0x8fc64b4dbf9b7e) (w 0x75c12f83209b97 0x143212fc29b039a 0x25c26c3c5051b0e 0x112c3ed4de58536)) (q (w 0x227403c87b29bdf 0x1f440cf87f29bef 0x1f5425f87e49c13 0x2002705c74d0346) (w 0xedc706c7df033e 0x103c0764e099c12 0x1d32076c1850316 0x349436f418b8792)))) (q (q (q (w 0x36046df874d119e 0x1b7e18c848c881f 0x23f20b0c161096d 0x23ea692c9011676) (w 0x23fa6c0c87303d2 0xcdc21d4d259a4a 0x40e08188609b7f 0x218a058c0510161)) (q (w 0x10c459b4d279a4e 0x2aa43dc4e158062 0x2aa44754e178f56 0x2aa447c4e1b90d2) (w 0x320c0314e1d90e2 0x2dca641c8fd11ea 0x75c2a14e1f8b0e 0x17562ea81c31c43))) (q (q (w 0x388e3ef844b1171 0x27026b3cd67116d 0x31a45344e2582ae 0x29a632883c910da) (w 0x385c534805f1a25 0x7345cf82470c3e 0xbcc17b82c90452 0x112c430497192e2)) (q (w 0x2a440fb4a698f96 0xbdc0e68c569523 0x2a2a4b8cb6b12e2 0x2046124e278102) (w 0x38267048b3c984b 0x21c2681cd031a3d 0x1540b64c45988a 0x38b60b28abe9a3f)))))) (q (q (q (q (q (w 0x1cdc2a6805f1265 0x38be39487491306 0x1ef24b8c29b12e1 0x4342554af195e2) (w 0xace02f82b28957 0xada15ac05f0569 0x17c15842b780be 0x288e02f8a228563)) (q (w 0x25423bfc00f0efd 0x104c5ea495180be 0x37e627c8df897ab 0x2eca5f6c31117d9) (w 0xa8c0a24bb38622 0x355632c8d54828b 0x2ec2623c52f188d 0x17c1984bb1835a))) (q (q (w 0x384e0d58e128663 0xb6a4d9c2eb1365 0x17c5bc42db8a5e 0x373e02f8dce96f3) (w 0x18fa070c1ab01c1 0x13e4387463f80be 0x1c3e281871889f3 0x2d92190c29f0641)) (q (w 0x14046db471980be 0x13ee27d853496cb 0x18229aca7b17d1 0x193c54c4061833a) (w 0x1dfe008877e9533 0x38aa5f4c05f1b69 0x14046ac4db58cae 0x52602f81489ab3)))) (q (q (q (w 0x1c3a5d8c5311761 0x1404355470f85d6 0x228c37c891e8d57 0x320c4764db7914e) (w 0xa1c17b4c8391fe 0x97c17b428785e6 0x25c431182869c57 0x2ac17a49718536)) (q (w 0xb467340ab81da 0x13043d240ed8ede 0x53c4ba4ce78f66 0x1eac0d187ca92eb) (w 0x51c64f89509c63 0x38ce1178950993f 0xe7a71ac23f1ad1 0x283271bc11d15ea))) (q (q (w 0x66402a86071b1e 0x2352303c11d032a 0x179c49c4e398b0e 0x24e62ff85b10bd2) (w 0x7a4634822f0f71 0x38f66c78d1a9c77 0x122271fcdeb1301 0xa1a244c515178a)) (q (w 0x358443042878536 0x390e0a788069c83 0x391643184c70fd9 0x12da723c055013d) (w 0x2cec6ce4e4980b2 0x135410f4d9d9266 0x75c1904e4b8a26 0x31c19288c48643))))) (q (q (q (q (w 0x391c0ca4e4d8852 0x2d2c2444e478332 0x161c6aa4b4b8a2a 0x255c2958d109c9f) (w 0x2d2a6e8c5871ba2 0x2aa44324b4b961e 0x26f47004e5191aa 0x21ac2c38d550ebe)) (q (w 0x24e23afc2c910e6 0x1f743ae877b089e 0x248447d881b1112 0x15343af805f1552) (w 0x387411481031c36 0x91c7288e351c2e 0xa1c31181cd173e 0x17544b88b1b0592))) (q (q (w 0x40e14381cd173e 0x17564368aa911e9 0x39442ea8bdb0205 0x25c40e68b9f048e) (w 0xa1c58d86230592 0x37946b482870c3e 0x22dc22787dc8207 0x9ac1ea89528bab)) (q (w 0x1ff40a788c48ebf 0x2e7e6c988fe92a7 0x40e14386170205 0xa1e430844910c9) (w 0x146c2c3874f1aa9 0x1f6c3f087e50e9f 0x22ec3a788b490c3 0x1d3e430844f117e)))) (q (q (q (w 0x21864998d9d05cd 0x367645a844f0fb5 0xa7270bc5dd0fc9 0xb74583429d9ad6) (w 0xa76081829c9c37 0x40c4ce86291a8d 0x2676119829d161e 0xa764ce8bdb0539)) (q (w 0x35a414e82dd1609 0xa7411989b6853b 0x2184692429d8206 0x379414e8d6890c3) (w 0x237422488be853b 0x2ade11c8ab6933b 0xbd44de82c91c01 0x1814114877d160b))) (q (q (w 0x34ba3b0c54d0ec2 0x7446c14bdb851e 0x394611d85bb1c3b 0xa7614d86070539) (w 0xcb2303c90911ad 0x1eda196c53b0046 0x1eda729c8ed045e 0xeec3dc4e558776)) (q (w 0xbda72cc8a51caf 0x17944954e5b839a 0x31dc31b837f07fa 0x133c31a437f85a6) (w 0xf0454044cf8bce 0x1d9468e8a109257 0x347635a89509503 0x72272ec43f18b1))))))) (q (q (q (q (q (q (w 0x91402141c9898e 0x124272fc5150a26 0x187414e44918536 0x1cdc54189809cc3) (w 0x26dc71b81029507 0x124414e86171cc2 0x40e14e86171cc2 0x23fc45c844911ad)) (q (w 0xa1e14388708923 0x369a71bce5911e9 0x58c55f4da784c2 0x324e0488c92957f) (w 0x24c612e81171261 0x4a042c08516cd 0x58c0ca4e5999fe 0x58c0ac87389cc3))) (q (q (w 0x58c39b4e6382ce 0x29845064e6582ce 0x44c4df4e6782ca 0x2cc621f8b309cd3) (w 0x10262ec86170811 0x3632735cdeb0e91 0xfbe1f7831707fe 0x36360d581ad0b95)) (q (w 0x99a06ec08301b9 0xfbc672426787a6 0x39b65f9831a87df 0x2fec1d0838b15a1) (w 0x104c0b48e669cdf 0x39c628d882e9ccf 0x2c440038a7f14ed 0x18845208ca09ce7)))) (q (q (q (w 0xfb2520c1190012 0xe1c52043ed9586 0x106c3a043878232 0xe1c7394415882a) (w 0x1dbc2eb828c8837 0x106c08f81990056 0x106c08f81988baf 0x231428088a28e83)) (q (w 0x29060048ce88edf 0x1d04076c00901d9 0x106c08f83870bae 0x232428088a6823f) (w 0x106e28087b2870f 0x175e37c85011599 0x1a8a37cc1691381 0x24c619474182d2))) (q (q (w 0x29fe5888a7f1587 0x24940498af502d9 0x29fc3118199032a 0xe82492c0e71622) (w 0x4744924a7f8862 0x279419a4acd8c42 0x11ac23185f693cb 0x9841f48b850bb2)) (q (w 0x25044aa4c33866a 0x1b8c6198d0d0126 0x39c08f86170c3e 0x25563108925159a) (w 0x33941f48bd11a19 0x47c56680e7124a 0x2e52492c62112aa 0x17fc4aac31d0796))))) (q (q (q (q (w 0x1e5c48a8b9d096a 0x192c3c4878f0e7e 0x1774088854d0a36 0x28741ab86c4896b) (w 0x4439b473f887e 0xc0c21a478f801e 0x140c4554797860e 0x1cfc39a4a1d917a)) (q (w 0x1cdc3a4875b0e52 0x1be419a850f12fe 0x186c312811f1c5a 0x10545a0473f924a) (w 0x161c31a854d0a36 0x1d6c39487350bba 0x25fc39b896b0e92 0xe940498e2d0c96))) (q (q (w 0x189439f84b90952 0x105630d8925023e 0x47439fce670329 0x105608f8415159b) (w 0x2c621f6c3ed0669 0x105408f8e2d1516 0x1d3c1dd8db69683 0x245450e8b21164e)) (q (w 0x42c0f489510d62 0x8bc5e7839f1642 0x2443148b250c4a 0x2c245918b4100e6) (w 0x2c9c7168b1902d2 0x105430d8925023e 0x1e2220ac11f159a 0xe9463b876b0926)))) (q (q (q (w 0x146c31484a91306 0x1ca439a87390b0e 0x192c4bf87370eb6 0xcd426c84b90c4a) (w 0x249408f841d0df2 0x3612249ce2d0c36 0x3c0b483ed06da 0x47c71683351632)) (q (w 0xdb62498415124a 0x10ec1ef89590681 0xdb408e846b19ca 0xcd430d84150926) (w 0x25aa1a0c925023e 0x39c561811f15ea 0x28321efc34106db 0xf7c08e811f15ea))) (q (q (w 0x24c5ea839e87db 0xf7c08e83ed001a 0xfba1cfc925023e 0x2c4408e8ce517ca) (w 0x47c4928341073e 0x118c2348e6c8683 0x2b441c687a0873f 0x1b141b785a287bf)) (q (w 0xd441d084a90a1e 0x2fb430d862517fa 0xfb61a08335023e 0x264430c8adb1695) (w 0x39c4578341066a 0xc545fe43ef87da 0x1056737835113f6 0x10742038d9109ed)))))) (q (q (q (q (q (w 0x124c1b98ae08927 0x10545d985150d8a 0xfb41a08335023e 0x2ecc6c243ed87de) (w 0x47408f873e87df 0xe7c4f2441587da 0x30cc315439f866a 0xe9404980131262)) (q (w 0x2b442cd838b0dc6 0xe7c20a811f15a6 0x1dfc19a811d1582 0xe2e1a083ed0826) (w 0x17ec1d28be51331 0x2b041c5850f0872 0xfb4209811d0efe 0xcd21c5c335023e))) (q (q (w 0xe7e1c58b1112b6 0xcd428984d50f41 0xd041cf86251622 0x218a1c5c38b1622) (w 0x22b21cfc85f0a02 0x31da1f6c8cf0a02 0x22743f9885f098e 0x2acc6658ad2882b)) (q (w 0xcd41a0877f083a 0xc6a1a0c38b0826 0x12a41d083030666 0xcd426984d50682) (w 0x24c5b3438b883a 0xdb61c5836c8927 0x14a428a8b371755 0x2c441a086210c4a)))) (q (q (q (w 0xdb619a811f06da 0x1d1c20286ed14cd 0xeec3d9438b866e 0x20b2254c501080b) (w 0x1eba269c8290a02 0x298c20a441b8836 0x28340e18ae8882b 0x47c0ca819900aa)) (q (w 0x47e1a0836d023a 0x70e3f985010fed 0xd0600680cd06ed 0xdb6078828f17d1) (w 0xdde182836915a5 0x2b44181859b15a5 0x168e28783770742 0xc6a2fdc5290ded))) (q (q (w 0x1ac62358469112a 0x2d54301829508dd 0x1cfe19a864b087e 0x1d1e49d838917f1) (w 0x290a3a7c92317d1 0x44581476b8c96 0x25ba3bfc00b001e 0x46c62540018002)) (q (w 0x6640158546905b 0x2112015c11b067a 0x2952491c11f1616 0x1e3c44588990ec2) (w 0x10c452f87a1158a 0x14a40ca80f10236 0x193c3258621095a 0x11bc14a84d7087e))))) (q (q (q (q (w 0x118c26a86b108da 0x2c1a3b0c625066a 0x1df44de86390592 0x11bc14a843f0c06) (w 0x175c1f684b908da 0x1d8457f877f09c6 0xcd420e864b1246 0x161c28088c68f1f)) (q (w 0xb4c42d8036924b 0x1a443b586390a5e 0x18143be89bd0f06 0x1ddc43a452f8c96) (w 0xda3b5c64f0c96 0xa0c0d3852f0a62 0x1c01e8e4701e2 0x1e0c36586910c9e))) (q (q (w 0x14be14a864b0c0a 0x1dde00481151c8d 0x2c0c43ac11b0329 0x106c297877702da) (w 0x16d411d82450a96 0x11bc25c843f0086 0xe341bd892308da 0x1dfc56984e90386)) (q (w 0x140440a4931866a 0x1a3c4de8037082a 0x6c414186c90d86 0x192c296854b0a8e) (w 0x2ae201bc1c30c9e 0x14bc3c182270d96 0xa54327864b0c0a 0x153401b876e8a8f)))) (q (q (q (w 0x3c42188547006f 0x10fc02d80550332 0x1dfc569837b052a 0xe1c3b581c3066a) (w 0x14ba2a3c03d0836 0x1a8c0788431006e 0x10fc01e8547032a 0x1dfc569837b052a)) (q (w 0xe1c3b581c3066a 0x249431a40378836 0x180c3be89bd082a 0x2a52297c3870c96) (w 0x6a40d5880d05a6 0x18ec3c980608a8f 0x151c40481af05ae 0x14c414a864b037a))) (q (q (w 0xb5c3c540618bd2 0x440481af0d1a 0x1bac35280610006 0xa543258553138e) (w 0x62f485e70a62 0x1df44de84a90829 0xe1c3864b0c0a 0x65410881470001)) (q (w 0xac58181150eee 0xc2a5854d0ede 0x2b4c1bd841b006e 0x1dac0e183350efe) (w 0x10fc14a852f070e 0x231c66b88628003 0x229466b885e8007 0x51c26980030a02)))))))) (q (q (q (q (q (q (q (w 0x2c0c08a81951b3e 0xe1c0008afd105a 0x1e3c311876b1262 0x2bfc236846f0972) (w 0x70c1c784e307da 0xcd43bf8ad309d2 0x620e89230ec2 0x26f431c82d3073d)) (q (w 0x189c2eb86030efa 0x10fc32580010c3e 0x11bc57f82950972 0x70c27183ed08da) (w 0xcd43bf8ad309d2 0x620e89230ec2 0xe63e8abb1035 0x144a000c0011565))) (q (q (w 0x2c7c19a402b95be 0x22b2000c0011622 0x113c3e840378a06 0x5b4069840880c3) (w 0x10b437181950126 0x27f449d8a7f074a 0x28b45598c7f1592 0x188c19a8bc50002)) (q (w 0x1d6a0dec3350a26 0x1ca44bf8737096a 0x24c31587910e6a 0xf7c56483a514e2) (w 0x145428985fb0972 0x6f60de8001066a 0xe9453880930e91 0x20ec25888710f22)))) (q (q (q (w 0x23fc56588050b0e 0x144c1ef8ac918fe 0x233448388f90a2a 0x45168335037a) (w 0x28b44f68334837b 0x2ffa0dec1bd0002 0x2a442c141c3822a 0x149c3138513071a)) (q (w 0xddc569893b1596 0xcd430f8001145a 0x144a0dec1bd1566 0x45168335158a) (w 0x25aa0decab3037a 0x2b241d28a710126 0xcd424485131396 0x47c00e8ab30002))) (q (q (w 0xaa0dec1bd01ce 0x6f40008335145a 0x6f623a80128003 0xcd400081811621) (w 0x40c08334870f 0x743138b4a8303 0x47c19a895d0302 0xe1e1c380e70002)) (q (w 0x22a201bc037117d 0x248a1cfc8bb0a06 0xfb618a830f0e7e 0x2c8220dc621070d) (w 0x16d459381110c4a 0x1df44de86350b0a 0x106c1cf85dd07da 0x2acc28983530972))))) (q (q (q (q (w 0xe1c00083350c96 0x256c0c08037143a 0x2aca01bc387066a 0xdc1c380010eb2) (w 0x20fa000c3350a26 0xde42887eb0ef2 0x15e2088c55b0ac1 0x189c00e41818b0e)) (q (w 0x188c6d78342870f 0x2b24522811f003a 0x144c43d8b1108f6 0xcd428a846b01ce) (w 0x11ac58f40e78002 0xcd4000851508f6 0x43a88334823f 0x39c08f8a2d01ce))) (q (q (w 0x39e0f88a9a8003 0x47e58b81210331 0x9d219ac11b198d 0x29da06fc0df0492) (w 0x449042758236 0x1fac66b8852873f 0x24021f6c85910a2 0x233a20dc6590ca6)) (q (w 0x107647d88ad1ab2 0x3562237ce43119d 0xa543ee44a98f1a 0xb4014843a8963) (w 0x194c32a88fe896b 0x1406000810309a7 0x2dc420a8655114d 0xf7a20ac00109a6)))) (q (q (q (w 0x2372281c61f0c2e 0x37ac541452f93c6 0x13cc0e183351a86 0xcd628a86170a06) (w 0x2372281c3b71201 0x37ac67b45478dce 0x1ce22ebc8d71302 0x65435181150236)) (q (w 0x1e322fdc147029e 0x192e6ac86358002 0x40a782d30661 0x904021433186ba) (w 0x22b2346c3350c9f 0x17c31a4415882a 0x17ec6ac463589a6 0x1fdc2c38b828bf7))) (q (q (w 0x4269805f1192 0x161c3608dc48d1f 0x53c4db880103d2 0x1a3c1ae8d590bf6) (w 0x12a22fdc0010c6a 0x233c483846f0836 0x17ee000805f0bf6 0x9242f380030c75)) (q (w 0x2f0c49987950f12 0x53c42882951242 0x1ffc269850105a6 0x231c47a88f90fba) (w 0x10542fd888911f6 0x11a463f800100be 0x10fc25c846b08da 0x35641568aba8007)))))) (q (q (q (q (q (w 0x2a5c39187890af2 0x17c6e2894b1242 0xab600085870caa 0x2aec5998ab7136d) (w 0x1c6c54b878908be 0x42c3889f0e42 0x45408d85d6882b 0x10546ac8147032a)) (q (w 0x230444f88d511ae 0x1a3400184f311ba 0x188c30f86170972 0xd741564003866a) (w 0x2d5c0eb8042855b 0x123220ac6170c3e 0x14145428cc31b96 0x14142778315082a))) (q (q (w 0xcd420386170006 0x12361db88648007 0x1eac280c23f1c05 0x21b42348c7f0776) (w 0x185c20a886d091a 0xcd4001885f0c46 0xa5452f40038c46 0xcd43d08e2e866b)) (q (w 0x1f3c08e89af052a 0x17c235846d0ca6 0x13bc358843f01e2 0x22643cb89d710ba) (w 0xc4c00780110622 0xc184800b0606 0x430b861f0c46 0x4760f483308007)))) (q (q (q (w 0xcc600081b50d65 0x444f84a911a9 0x1056040875a866b 0x3592254c0011bd9) (w 0x106c48344ef854a 0x17ee71c88d68baf 0x117a31acd911a05 0x372c3db468d8b0e)) (q (w 0x1a961ae8b4e8d1f 0xa8211ec23d0449 0x196447a42a1862a 0x196446446b391f2) (w 0x196c46a46c3919a 0xaa44db81e913b2 0x196447646e78002 0x19646c9471b91e2))) (q (q (w 0x1cfe23484e28e43 0x175a3acc46d0a29 0x6d43d444d389a6 0x5644b145d78f6e) (w 0x217c246886c8ec3 0x1dae1ae869a891b 0x22b44528a630aed 0x43b5839c8edf)) (q (w 0x1dde2fd88dc8ed7 0x214a3bec1f10025 0x23723bfc8ed036a 0x1e6a322cc5d0c8a) (w 0x459f47838002 0xa660e982988f17 0x288a3c6c59919a5 0x30a23c7c1c914ea))))) (q (q (q (q (w 0x10923c9cc7f1066 0x428644258002 0x128e00084a28a1b 0x127a250c0010941) (w 0x4214449f8002 0x10ae000842a8853 0x1292213c001084d 0x41ce44a58002)) (q (w 0x1e6e0008b3c873b 0x2df23d0c0011675 0x45bf483b8002 0x1e5600087949243) (w 0x2db2328c0010ca1 0x44a549238002 0x1e76000879c924b 0x2de2498c0011359))) (q (q (w 0x438c494b8002 0x14e00080528e33 0x3e24acc00117d5 0x460040f98002) (w 0x26460008c6c92df 0x32c2497c001125d 0x449a49998002 0x26b60008b72926b)) (q (w 0x36a24dbc001136d 0x45e149e38002 0x27f60008dc493cb 0x2aa22b8c0010ae1) (w 0x41ed4a0d8002 0x28760008ccc87b7 0x26ca485c0011215 0x442349b38002)))) (q (q (q (w 0x18fe000863e908f 0x383a521c0011b0d 0x44b84a458002 0x2186000886092e3) (w 0x34920ddc0010375 0x470f4a558002 0x29d60008e4c94bf 0x103a53fc00116f5)) (q (w 0x4499440f8002 0x2a560008b6e9267 0x40a554c0011c11 0x414e41038002) (w 0x30e0a680c28003 0x195c47e8adb1209 0x277c251429d8cba 0x2ade449879e9567))) (q (q (w 0x2ae628a864f0a25 0x159c4bb4ac19126 0x159c1528c2f158b 0x1e7c4824acd95b6) (w 0x2ba6389842895c3 0x2bd63268b63084d 0x3ec0da89b90851 0xb4c43449b98c9a)) (q (w 0x18442874afd8ffa 0x1c9433b8a228c23 0x2c0e30e88be95ff 0x2362076c02901d9) (w 0x13643c94b0b8772 0x114c22c86f08f27 0x46c08a87349623 0x97a58cc9a50332))))))) (q (q (q (q (q (w 0x14a42a44b1f85be 0x2c8e1e488d89643 0x35ec0ca81550e69 0x20439a41918322) (w 0x24c36a4b25810e 0x1cd2593cdeb134a 0x23ba599c109020a 0x197414a81bb0112)) (q (w 0x240a59bc3b71152 0x31ec47e8b371b96 0x22ec6b788550fc2 0x21bc02f85051632) (w 0x2a9a58cc19702b2 0x4640138b1902fe 0x1ef45928735032e 0x2c9c59987e10346))) (q (q (w 0x22a463d8688954f 0x24fc31d4b1996ea 0xa5449987890a96 0xedc481839f11fa) (w 0x241411f8dcb0cae 0xbac58c82c905c6 0x2dd4454808b1072 0x232c31283409633)) (q (w 0x1b41718905097e 0x2c6425c81870312 0x21545ba81971ade 0x32408980cd1176) (w 0x1ef4553811501a2 0x2c9c59987e10346 0x14457d41878a0a 0x2ccc028c081032e)))) (q (q (q (w 0x67c0d087e10f7a 0x6540c3c1871006 0x2a9e18e84288313 0x64439a80990da9) (w 0x6460cc805502aa 0x22a41518c3d0d11 0x200c0d087bd011a 0x61c0c481990322)) (q (w 0x55459281988313 0x67c3de8803032a 0x61c0c487e10346 0x144c0c180b6830f) (w 0x144c46c418983b2 0x1fa2344c1870323 0x17c1cf87950f12 0x224416482dd10de))) (q (q (w 0x1f8442a8295103e 0xd140818b071206 0x24142d3841b18fe 0x224c272890309d6) (w 0x61c46c85130972 0x2bee65f88a88fd3 0xa0a3f4c43f0fd1 0x193c3444b199c26)) (q (w 0x145444987e911fa 0x21ba327c18711b2 0x3692344c05f057e 0x179c628863b05ae) (w 0x1e543c485530bd2 0x1a2414a839f1266 0x2394481810310aa 0x128a3f4c81f1122))))) (q (q (q (q (w 0xc9c4b28b53029a 0x1c8c2148427063e 0x1a2407d89250e26 0x13544658e3510aa) (w 0x11ac56c88bb06f6 0x144c21f84b90fd2 0x207c47288930a2a 0x6743de818711b2)) (q (w 0x22a432787e11006 0x128c0a780c28fd3 0x10a4213832712ca 0x1e54389872304da) (w 0xa5407d8921124a 0x22ec46588550d12 0x135c4818103068a 0x10fc25c84e30e7e))) (q (q (w 0x224c28a85130f3e 0x236440f889111ca 0x193c40187e1030e 0x30e45487e9120a) (w 0x196432a8ae11205 0x1fa60c388d91126 0x23bc4f38a650379 0x215434482950376)) (q (w 0x1f8444989030206 0x2c5c0cc8b89087e 0x30c04685150a26 0x61c46c88930fd2) (w 0x193c401819d0f7a 0x191c2de40c38fc2 0x30c55c88fc8c8f 0x30e0c388d91126)))) (w 0x14542898ccb16a9 0x61c46c88930c9f 0x7e98186 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138555109597312),(1,1094496220117393614),(2,14794586003383372562438),(14,117660227911766),(21,123709756604610),(27,6369256027706776000641441565368346),(33,1085489020795371696),(38,129660024460957366941220875),(40,1187979),(41,11677450286),(47,516155),(48,7600743172038122463310),(49,13651113095330943262770),(55,136905574064281),(66,129206508986507),(68,127007485730951),(77,113811198763143),(85,56825306493164631308247183),(88,6493952051612128206984),(94,2434136767347830231678982132613144),(95,136904701575321),(97,133051108442145),(99,12618090910408166268950),(103,873796744135131270),(107,106664910053514),(108,1121523315976560841),(109,503638508511097500995821946896978467684418),(110,1085463728873414795),(111,8458052024947925037261734990290969),(112,247607957310063223078939344902),(115,102816082411659),(116,86321931640974),(117,12618090910408166268998),(118,1089990971020664967),(122,2039869),(124,767588415002580706571346960434),(129,16644497536),(131,1598832846787936290),(136,616566985868164853188513087682),(142,309517351981630540618521763869),(143,963870386017124486),(149,113809521000494),(161,96768768655499),(162,15101264025),(164,11585037196439035723823),(174,842270998262947987),(176,8117553796212875042955),(192,13356005721448724906026),(195,133048558166049),(196,8301886115215509266577),(197,9298140877040802078813),(198,309521584070549423609587621913),(200,133055671844960),(215,1819509228529090594),(221,38690090848697359949873208),(222,1040445326396375178),(225,133605160050835),(228,114852565094406981922807837),(245,264949393987766175309473398790),(247,10994736874783114616842),(255,15200693644017212915800),(263,128452353101016640017219596),(270,103365838463119),(271,123708749922457),(286,1085463728604979342),(299,11289668611578937106450),(300,11289920813158069854226),(301,11289920815357093109778),(303,1135044007845879985),(306,102816552476818),(307,111829881547431942942285874),(312,1253425),(314,14430101639),(323,9150593984536695742522),(332,139104933011633),(334,1121529356780191841),(336,1008927827197239452),(341,7627107077052457967525339045756980),(342,37783101309053563839307835),(344,1414163272303001642),(345,1414163272303001626),(346,1414163272302936090),(347,1414162721943142426),(349,128106997612719),(350,14429921343),(351,12550848575),(353,56524034363536096271450254),(365,37480832969660159670714402),(368,12550561934),(371,9150675058121249792105),(372,9150639029324163661929),(380,1540263),(389,11693295535792812055505823179131254668426733699104),(390,14794739153262386675778),(400,1135044011536867505),(405,101165539991687),(406,487301631484064890391735115939970007236679),(407,12027736546106405347334),(408,38689426536200734379425806),(410,4746638506656493238599231621021722),(415,963883583378350214),(416,579422437386256546727319494803),(417,8486466158039662133442),(424,1049465171377447046),(429,12618009843415447429145),(433,12175256455500821782538),(434,12175328513094859710474),(438,11437814574651831443511),(442,981897982156300426),(443,8670983143871089336523),(444,1053962173263995018),(447,2329664114369027575345126066646164347344324461027687415837),(451,129206979051606),(453,69823436044572409723961478),(462,1504245711217672206),(463,27717009470),(493,38689869460746876731506730),(494,12470512451469814947858),(495,138554640253149),(497,13892722759),(498,8523413693231168536710),(501,981902380739747986),(502,41875550224940676663520618621694238746),(503,75264303276676933331050690),(504,1089990970954113170),(512,133055739748507),(513,138554908754131),(514,981863891188006991),(516,9150679559528766914738),(517,684626315781611544),(519,58491143595840572172175143684769849376),(520,136905372786914),(522,8633733831765856927850),(525,138554572284025),(526,856730678146176996341057290266),(528,69518621698681120282239015),(529,91277847263391892178780174),(530,1540279456911474758),(531,1540279456911474710),(532,1540279456911376406),(533,1540278906820018198),(559,109411771653779054783848495),(562,1121515618656944322),(567,9298140883638609731611),(570,15503843463),(572,16980074649),(576,1121515617918664857),(579,1117015867454570648),(580,1117016417008943256),(581,1441945),(582,1080987069697179706),(584,9150666047630171045977),(585,15772278923),(586,117660227608662),(589,1812127759),(591,1558296054712647754),(592,1558296054712647706),(593,1558296054712582170),(594,1558295504352788506),(595,963870387493060671),(596,27717009467),(597,118207634554904),(600,8633760840166997958711),(601,2089335797133173826439968242941962),(602,118761685377159),(613,122408351372412926619615298),(615,114852675792889122365546525),(616,2515266406971510306941989988876316),(617,138555110064257),(621,1139532216458084546),(622,995415927595483293),(623,8855274904080005603375),(625,1139534415615557826),(626,136904298741917),(631,2040024),(632,13893157009),(633,1135030266232520860),(634,13892763787),(636,2596433184796295188168745448374294),(637,58491143595836943550005854831098126368),(638,111829918476942290041921591),(639,34760011924706101771681818),(640,138550948626577),(641,1135039055814991951),(646,12987084341976316444704),(654,194620672491619),(655,194621209362531),(656,194621209395299),(658,101167351947411),(659,16242229475),(660,16242262243),(663,1135030265225281660),(666,886441239347285044121161228386),(670,67133518578307852735244229908848017442),(675,1135039062526771324),(680,1878064824006098994),(682,7627077366491404415415201427030088),(683,111830250545370408986271794),(684,1621361844068098120),(686,1135039612953878729),(687,16175128752),(688,70126220951343373106135234),(692,1085484072120631472),(694,16617195862012035563948715911860674566),(696,63145347830456800377835441619514777626),(702,14020520861914041778236),(703,16242204843),(714,517250467903347459517702984790224400875586),(715,13429788193594314162220),(721,8892389113150259781839),(726,927841585306451985),(731,1121528814205984944),(738,13651113095330339184727),(742,623987672972052396215984635936),(743,15101288653),(745,1117015867252736089),(746,8634040080387332194393),(747,8486322008206566809616),(753,316947410474810426097557692478),(757,13724918087124272185396),(758,113811198918795),(759,13724936103172250435636),(760,1139547611231748280),(761,139104932790485),(765,8855491120847081283680),(766,63145794043468081231188187460934246448),(771,8855446057364291846193),(773,1035947225669755014),(774,9298276025712023183453),(776,9187568543526735552696),(792,62481180045575623294736281731837919280),(794,118209782194321),(799,576493741612023834),(800,16980517096),(802,138554573062273),(803,9335137996365410836656),(805,38689574245281106233901082),(807,132506252230809),(808,28992077886),(815,14351864145614343323654),(816,14698127502),(817,14499438098204019736582),(818,1747451634491162658),(819,282280554242613596177798807570),(820,14942159955973048975366),(821,15089733908562725388294),(822,1842027226665943074),(823,3187019),(824,1135039612953796793),(825,16712106200),(826,2810167),(827,3547451),(828,129204361674891),(829,1769969632628015138),(830,3350797),(833,3318037),(834,3186967),(835,32040223946947669726396443),(836,133053121708095),(838,896306371543924372040243961903),(839,136904633532432),(840,3547417),(841,3416349),(842,3547421),(844,1787984031137497122),(845,1080992560543703119),(846,14499591248083033849922),(847,3187043),(848,3187015),(849,11745312907),(850,109412398870107956041179215),(851,1089990971155439762),(852,2711851),(853,57491443542417847953778846112267059206),(854,8486430115490425069607),(856,8302012232500166361208),(857,1117024664687747178),(858,3547439),(860,3186995),(863,16980050077),(864,1914089222441615402),(865,1117024663614005338),(866,1035947225669820618),(867,1080992567254663265),(869,3547447),(870,30225248662413102389936152),(871,108202661326189092844003375),(873,9187527987483609186358),(874,1089984369185931361),(878,14020088512500852293692),(879,9150593986187239162008),(880,3350845),(881,15705358563),(882,3285347),(883,74962034901235487602073643),(884,12618469225971206258775),(885,14942313105852063088706),(886,124804368777350),(887,80273610948643),(888,15052993570294320398402),(889,80273610948709),(891,127008761372879),(892,14698537099),(894,136901748301977),(895,3481935),(896,3514703),(897,3187027),(899,13893157003),(900,9335137988668561154249),(901,3383639),(903,316947410622438421332469669935),(905,3514711),(908,7708172398800220013494626989596701),(909,1117024664419311718),(910,2332704912893443004169322554933273),(912,1116971881083052111),(913,3514715),(915,916177787583101432530488442964),(916,1035908187906162790),(918,1080987068086222902),(919,927841586380546102),(920,819741454247182390),(921,3514721),(922,1089951383434608754),(923,1080944184179867760),(924,702641815480746012),(927,9335065932723790733506),(928,14698274955),(929,3449191),(930,1612398074985767010),(931,8634116679520659103951),(932,1116972981198831736),(934,9298140877039728304144),(935,13909362977973501091862),(936,136904298946754),(937,32342381650910976496230442),(938,1625854444552159266),(940,15101255833),(941,1053922586415644778),(943,2312442310330420007918913458692140),(944,118210050629785),(945,3481969),(946,657604719695413264),(947,104579721136910600143331354),(948,16175136877),(949,827016490425324027076103684110),(950,3449203),(951,896344759624742151614636867626),(955,9298240005718076661856),(956,94905289007684416478355482),(958,7158178969948368552070),(959,8855473083357954695207),(960,1040449725315760270),(961,28186771518),(962,4612122917624927993888),(963,122408203798455938494070850),(965,4722780864068645797914),(966,139104396075183),(967,37783396492986988307562525),(968,14429937811),(969,73148535495878545505796253),(970,4722911482202137542712),(971,14497276099),(972,1135039612953886923),(973,4722803382616941117472),(974,28455206974),(975,139104932864194),(976,4612231017210124419128),(979,846824135148410040490903928854),(1012,133057081131041),(1028,309521584144435491191459954722),(1033,1693423836756484184),(1043,9298249001915302977622),(1045,15571148995),(1046,14429593735),(1047,13355924648408021327914),(1048,1080963971429089297),(1049,8302030247998388715677),(1050,2039983),(1053,4722645736836559159318),(1054,14020538876312551325756),(1059,4722803382066447106074),(1072,41875712504042078660114793303865016376),(1082,14429667463),(1084,131951059804239),(1156,8264925050529462878257),(1157,4722645732437975711782),(1158,2941231),(1159,9150621011627119288416),(1160,9150621011629736509529),(1161,9150666047626010296409),(1162,3449209),(1163,118761685901447),(1164,1094503917571219657),(1165,977399330331181209),(1166,16711647415),(1167,13872496542763753201752),(1168,38690090731581227435180057),(1169,27918336062),(1170,28723642430),(1171,127006881923177),(1172,1080990364070625377),(1173,14942371661443848749073),(1174,3481959),(1175,38689869460746876463071270),(1176,38690090862199362336251929),(1177,4722911475605067776056),(1178,4464634545523806371902),(1179,113643749955257346237980728),(1180,4193041014238048305401689046729198082501918737),(1181,127008023109834),(1182,1053921485226066017),(1183,132506721845357),(1184,13892804747),(1185,8670811983991209574535),(1186,91277699689437103546294314),(1187,9150233641035196211287),(1188,8855419025868775497821),(1189,576493191252230170),(1190,13892788359),(1191,11437499272096421175334),(1192,11142315338119512449038),(1193,8486484144393913065499),(1194,118203473354823),(1195,14020088512500382261301),(1196,846849518089030855946956030024),(1197,16980386011),(1198,15101141145),(1199,16711950489),(1200,14429659278),(1201,14429667481),(1202,2028466291749516073564784185065478),(1203,84672663699510),(1204,13892968602),(1205,963850593868234838),(1206,819733752497750062),(1207,38689020838445948128845853),(1208,100613904670767),(1209,3449143),(1210,316941969865886788397945847837),(1211,16712007896),(1212,3416379),(1213,981864992377716826),(1214,499769),(1215,1134987379708313724),(1216,1008886590141939808),(1217,837749804301860922),(1218,837755852756664378),(1219,138550948855964),(1220,16175169767),(1221,139103321997465),(1222,981863339888590894),(1223,136905372827849),(1224,12765561280206010277917),(1225,13893197963),(1226,3481903),(1227,8264798949191549976654),(1228,4722888963654916128830),(1229,3652689537965578338310),(1230,9298167937122211668057),(1231,1008902533395914848),(1232,2039857),(1233,15637799054),(1234,10537255051),(1235,4237315833064303522959802078134545244209348674),(1236,981886983818297482),(1237,3449175),(1238,4722929496601989447742),(1239,819735405792378934),(1240,14020538874663015440444),(1241,4722830383871055749134),(1242,100615582810248),(1243,12483674158),(1244,21435890738124688206222996670974730254),(1245,9150593984536427307062),(1246,3416445),(1247,113811198787734),(1248,13892796555),(1249,13893066891),(1250,2028466291749516073565333873770506),(1251,14315123807345938333762),(1252,10336018579),(1253,12550611091),(1254,91276814245717717129936913),(1255,1080977169931051024),(1256,122106119917489475364864029),(1257,102814740168794),(1258,102816082477195),(1259,14430003350),(1260,9150639005139001606187),(1261,1892547),(1262,14698602643),(1263,3416411),(1264,2842967),(1265,4612231017210392854588),(1266,576493741612089370),(1267,127008023109774),(1268,1896072624640409638),(1269,1135004421198839854),(1270,139103322046658),(1271,123315045737123898500702274),(1272,138555109933185),(1273,136355549806721),(1274,136904298651801),(1275,123708951339183),(1276,1135039057694302232),(1277,1035945575462789254),(1278,233104854622267),(1279,123707340300424),(1280,116560917389461),(1281,8486484121853924925523),(1282,8929260079443331440723),(1283,15503745190),(1284,13208413754460270542886),(1285,1089984369185931377),(1286,4722848401019082522671),(1287,14832328853),(1288,927821796849270862),(1289,8634085096041432768608),(1290,132505715417264),(1291,1080987069697146934),(1292,1135030266030686301),(1293,1090003065044353121),(1294,4612122918174683807776),(1295,11745312913),(1296,16174678121),(1297,11585118278274758623261),(1298,9150666050929376960608),(1299,16174751920),(1300,981902926401323098),(1301,1080983767000817754),(1302,1695939),(1303,8523413693231168536719),(1304,8486484158686758821927),(1305,100616455241779),(1306,41376927422658410936198717563786805270),(1307,10537320595),(1308,2454451367623817491130021256298518),(1309,2040049),(1310,1080977172749623354),(1311,113809588076679),(1312,8929206034605582499975),(1313,7140022271288023457899419850735648),(1314,4722884429816101527578),(1315,2028448957264014187361744988487686),(1316,108202698242195238399959087),(1317,113643749955256794804297784),(1318,13872496542762679066649),(1319,2353044269853599608671035514503206),(1320,3416435),(1321,13208332681419566997542),(1322,623996742129952822722539536440),(1323,14020376746725965987948),(1324,136905372786863),(1325,13651153631026661179442),(1326,8634085135073625366571),(1327,38690238436166247341850686),(1328,100615448510550),(1329,8855491110951476633678),(1330,963870386017198219),(1331,1040455773166624934),(1332,7896044216647773003834),(1333,111829881506892948957519927),(1334,9298212975316300472413),(1335,10335928343),(1336,13893189767),(1337,13208332681418425950255),(1338,846820508149126327687409426454),(1339,13892763783),(1340,14020592919508079771708),(1341,129207314800782),(1342,1080987062314328081),(1343,106390195055573522660458525),(1344,8855364977177836732550),(1345,8855446074956612452486),(1346,131955220938849),(1347,8486511180284925698087),(1348,122407096840672632358789126),(1349,14698004619),(1350,11142477469355365228586),(1351,13651108582383788974135),(1352,12483674283),(1353,15503999047),(1354,38690238350584107506073629),(1355,3481963),(1356,12215238719),(1357,11745443982),(1358,11585073225236054728730),(1359,16617317566374386972359879544117739526),(1360,3416427),(1361,163354646046384696539016463816118745096239),(1362,1121528813870399654),(1363,1540340479873966102),(1364,4868288383326301830103629057163326),(1365,1080990369439334479),(1366,11585118260682304167978),(1367,16175136817),(1368,981868841540862042),(1369,1878051628255887386),(1370,282280555275775397087943393298),(1371,1139547611164582002),(1372,16175079618),(1373,14020088508102268911676),(1374,11208343687),(1375,12550856851),(1376,133057082040434),(1377,1695883),(1378,16712081624),(1379,1013429226190381209),(1380,121510599155912),(1381,13893189807),(1382,16712089841),(1383,113813011087535),(1384,1974508),(1385,1013429227600052418),(1386,96768767647783),(1387,1228815),(1388,1121520016837673154),(1389,16980582641),(1390,13651153627726985224245),(1391,1013431426891710658),(1392,9187568543525258625138),(1393,38689574245281106435366974),(1394,118761685434515),(1395,123709488119965),(1396,1932092624492609558),(1397,930969599781064652067789275161),(1398,837748703112060986),(1399,123709488201922),(1400,8929151952371149299727),(1401,14429569159),(1402,319415129713762427550740922390),(1403,684627416971264024),(1404,16711950551),(1405,1089979973219795022),(1406,8486340029207381065789),(1407,12802603387139589029917),(1408,123709488259223),(1409,117660294545494),(1410,15385597964155337187435),(1411,188),(1412,10335953035),(1413,1089994262777028625),(1414,8633913996085943459883),(1415,1117016417008984216),(1416,123314123386405014953541657),(1417,136905573728361),(1418,10403078286),(1419,1204366),(1420,421966751670703562382599568316308165845014),(1421,1540279),(1422,16711950537),(1423,1121500223614935217),(1424,1089999768187879590),(1425,1089994262777307153),(1426,1089951383904444530),(1428,927843787484307514),(1429,108203104088588605979025455),(1430,1008919575893254223),(1431,499761),(1432,118211593576471),(1433,1089955232597753970),(1434,1080990369440186470),(1436,599230684468377668925912498208),(1441,4612122917624525439038),(1442,2028466290842674116885172300431366),(1443,1121520016703504534),(1444,138554371817693),(1445,74962034905763282190721176),(1446,16980385949),(1447,13356005721448725102666),(1448,136905372786864),(1449,2028466291749516060052333485178886),(1450,1013429226861772953),(1451,1135039612953886941),(1452,1040449725517127830),(1453,12765709902292852490266),(1454,262466865186225991416331452422),(1455,13892763793),(1456,1135020365459718257),(1458,38688983890914605919617038),(1459,129206508961931),(1460,123314123386402266375880770),(1461,1507473),(1466,13892796561),(1467,15101288605),(1472,13892722715),(1474,1094493471136735379),(1475,11622025295916583190588),(1477,1441849),(1478,1974448),(1479,241),(1480,15101296729),(1481,69521204589670402503540930),(1483,136904298954967),(1484,13761568335255637671942),(1485,15906644173),(1486,13208413754460270772294),(1487,1117024658647875663),(1488,136904701657304),(1489,136904701657271),(1490,13893189777),(1491,16711549081),(1492,9187564043226314367183),(1493,15503999174),(1494,1121530463808970968),(1495,1135039612953657449),(1496,4612231018310575874092),(1497,1058472370632253645),(1498,1843289),(1499,1843293),(1500,15101263965),(1501,7302553858654636807934968194465862),(1502,1103503418432487618),(1503,102266258841655),(1504,1053910490579599466),(1506,1843413),(1507,1974504),(1508,1040450275608510671),(1509,136905372827879),(1510,1228827),(1511,1080977172750008378),(1512,1228939),(1513,76171514199766512648683714),(1515,123708951339206),(1516,4746653365566915461945481910894726),(1517,1433657),(1518,1089968428347703312),(1519,15101173917),(1520,127008760471591),(1521,2454431560583041301546289728946210),(1523,963870386151424146),(1524,11437499272096421175318),(1526,1035948325181448397),(1527,886401642303803698614343491631),(1528,120958829699220),(1529,16980517069),(1530,1163291),(1531,221199),(1533,1053962173465329862),(1534,1135039612953886924),(1537,13355827335),(1538,16617114724944771795730637837180223498),(1539,120956816359563),(1540,9150620988537844391975),(1541,8117522241875204046988),(1542,136905372795096),(1543,1117015867454570701),(1544,127006881423399),(1545,127000640020519),(1546,842269348727054478),(1547,927825092631789585),(1548,981886983818403975),(1549,1044962122311327951),(1550,222108463186019),(1551,136128068501605072126751663333406916403206),(1552,12175256455500821782571),(1553,138554908754137),(1554,13624287371),(1555,129206509478063),(1557,1540153),(1558,466993),(1560,6369300612288459218998474782474287),(1562,940873120095320660024565923891),(1563,824254399454986286),(1564,113809789435950),(1565,12617908281),(1566,16174743697),(1567,1040449725315375251),(1568,7158129430351393734795),(1569,16617195862012337906097615151594356742),(1570,614085966194320428728758779936),(1571,277331515939597768003812868140),(1572,1908920),(1574,11745280135),(1575,1163287),(1576,309519165997517732023196090402),(1577,1261591),(1578,221207),(1579,1089973376754573478),(1580,118761685434451),(1581,12617965721),(1582,138554572284001),(1583,819734303528837174),(1584,118761685926041),(1585,819733754846912566),(1586,828759648484114580),(1587,1666456664415027250),(1588,8855491099955487432747),(1589,16175169681),(1591,819733753772818478),(1592,114852675792886373922201692),(1593,9150404798711757217846),(1594,8929206035155875692742),(1595,114852675792881974466011165),(1596,1080977172481187894),(1597,16174776465),(1598,2535600816102142132265419658395682),(1599,1013431425616593053),(1600,132506252230832),(1601,7505115550093248009750285254524978),(1602,16175136913),(1603,16174424169),(1604,103375480398456633684475911),(1605,103367400792108542938767439),(1606,1134986279256989775),(1607,981904030141407378),(1608,139104396075153),(1609,12550791307),(1610,1247046469598402444111371694857565554346160134192789567782743683227720),(1611,2039984),(1612,16712081553),(1613,262473514573395310948597170186),(1614,8929206002164486258781),(1615,11142315338119512449051),(1617,136905572950073),(1618,120958493655094),(1619,132506923630797),(1620,7896134288640320413774),(1621,9298280542513911234761),(1622,136904768684185),(1623,14429692051),(1625,1121520016971997378),(1626,1612416766616059942),(1627,8633913992245169733770),(1628,75264524660127665011499202),(1629,127558852821167),(1630,12550643854),(1631,13893157039),(1632,842273196279382070),(1633,1253521),(1634,7637771786870221488182),(1636,127005405601962),(1637,16175046861),(1639,66498447057536491931697290),(1640,1540241),(1642,133605696028768),(1644,1085491219818627248),(1645,1135044011537137876),(1646,15975159617400802197518),(1647,1080992560543703057),(1648,11745304711),(1649,981886985562701887),(1650,8486470663288824971398),(1651,8043483056850581823504),(1653,8265109701964690702432),(1654,10134642830),(1655,8633913992245169840270),(1656,14698094739),(1657,114852675792886373519163437),(1658,1062949579429642294),(1660,96218677297287),(1661,1080966170452377617),(1662,8855364977177434046561),(1663,13893132463),(1664,837748702038319162),(1666,6936818044912077586578),(1667,851283145722814630),(1668,102814606057614),(1669,12282183833),(1671,12416573610),(1672,34458149445222360280301602),(1673,1080966171660337169),(1674,96217603424391),(1675,1080949682140356636),(1676,1134992874514653275),(1677,1008891537675518010),(1678,15975362285431414972430),(1679,8043618171440365453455),(1680,1080983771161567322),(1681,9150287705671201398812),(1683,8265123232005697019962),(1684,139103322169538),(1685,968374534997622918),(1686,1053921484756230223),(1687,1507503),(1688,1080992563093913679),(1689,8486321992267675230262),(1690,1135026963334570077),(1691,981897974974726161),(1692,9298248963432396005392),(1693,8486321976872633163830),(1694,1080987069696835680),(1695,1080949682140209180),(1696,1080987063388069905),(1697,131956429406352),(1698,1441959),(1699,1135030815786868892),(1700,15100256345),(1701,1044962120163614886),(1702,96768768532615),(1703,1062978720112394410),(1704,1053969318881394863),(1705,128655344214191),(1706,13577348635934797389872),(1707,16712081584),(1708,12765628834750780792858),(1709,13355929156955920621615),(1710,136904701657254),(1711,136901480038566),(1712,9150422813659485626426),(1713,9150548930945954291766),(1715,8634085150470546735193),(1716,1499312),(1717,1499311),(1718,113262784815201),(1719,8929233021562488823895),(1720,1080947479962837016),(1721,788210208400785486),(1722,1013431425213636761),(1723,8302030249098034733250),(1724,84122774093878),(1725,10268844167),(1726,8855473044873370263623),(1727,13208386729564038815782),(1728,9298212957725321977899),(1729,1053944579198673062),(1730,136904298823874),(1732,1035907085978312783),(1733,9298194954321929101383),(1734,203417369329699),(1735,101167351849095),(1736,12282208403),(1738,1117005966950203505),(1739,7895891089862395871265),(1740,7600716163088030679153),(1741,123709622411464),(1742,8486466127797655748697),(1743,11745280145),(1744,9150404784419448447030),(1745,108203325485551235583762502),(1747,1094492919300546707),(1749,1974503),(1750,15503581354),(1751,138555177189607),(1752,129208119943343),(1753,702645114417979425),(1754,14020088509750865256508),(1756,100065759191064),(1757,67707889381477186628796509),(1758,47153494062834282639663137),(1759,1040450275608486038),(1760,2028471242602572963435951522136070),(1761,139103322177693),(1763,10335936647),(1764,93694038682141518159069203),(1765,2039953),(1766,8634112112688173015079),(1767,747786514375139103323181146126),(1768,4237634337359761803772718864011480146561564706),(1769,8302030247994227081244),(1770,12617900177),(1771,113261912113215),(1772,7895913608963064643670),(1773,9298122867041077305433),(1774,1040455770481934478),(1775,123617129618052973334986786),(1776,113812004118673),(1777,10537345171),(1778,1974455),(1779,1914089222441812010),(1780,7707845544853093525944491200749654),(1781,10537279627),(1783,8486186877131357364311),(1784,136904701657263),(1785,132502963740842),(1786,123708078530713),(1787,8043708236831480209423),(1788,12765583798204147130397),(1789,11437733504907179655223),(1790,1080981567977472079),(1791,1433753),(1792,14020538874662478503996),(1793,138550948790428),(1794,963883577538953233),(1795,70729023424464184121835655),(1797,76170370100764090078830625),(1798,8855139800492855271457),(1800,4422095188154644224748008728879250),(1801,247607957310063223079140941863),(1802,119310837670039),(1803,9297843626821280489496),(1804,896375582583995310105178890287),(1805,1532061),(1806,1053970418393022639),(1808,127008761061542),(1809,8855401009271242760281),(1810,13892821131),(1811,14698029195),(1812,114852675792873176225456179),(1813,1135044007845888183),(1814,14698340499),(1816,6862873421734660751393),(1817,91278068826982759924899854),(1818,1499281),(1819,1080992567254974570),(1821,594281947880267333963476230187),(1822,67706635124482312455847994),(1823,8264848490437457002592),(1824,9150548933144977547322),(1826,8043618171438351753274),(1827,927837190817448070),(1828,8117553796209653702795),(1829,123709756555417),(1831,111225787635561995961163824),(1832,132506856145071),(1833,8855473062466562695215),(1834,1035907086716551247),(1835,1053921485226065999),(1836,932341339932147846),(1837,1507495),(1838,118207567044691),(1839,132506252230801),(1840,12550586515),(1841,102814740168732),(1842,1080966725309087856),(1844,932345739924947091),(1845,9150292205975515480184),(1847,1085496167688167622),(1848,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe2888a0f027d 0x2d5409984e9180d 0x1e22099c14505ca 0x55c4c34a0f873e) (w 0x224c3138132964f 0x61c46c82a305e6 0x144a099c0c31666 0x161c1cf87890afa)) (q (w 0xb24482813311ee 0x61c46c82a305e6 0x1964061810b0d12 0x240c4c587e911fa) (w 0x30c0c388d91126 0x61c46c80c312be 0x754500813c8267 0x4cc0ca851508ee))) (q (q (w 0x236415182f705e6 0x138a061c0c3030e 0x34620413392ba 0x15f60d980e0830f) (w 0x240a3f4c1e91295 0x32fa14ec65b053a 0xcec65f4a01863a 0x2cee1e9878a966f)) (q (w 0x2d4a59ec3d30949 0x146c47c4b3f83da 0x156c65c8bac9683 0x2db607d842a96c7) (w 0x263c18d8bcb1765 0x2dbe128886c931f 0x293a5b8c7231ab1 0x293e32681b504a2)))) (q (q (q (w 0xad25b9c55b1055 0x15825bcc20d040a 0x2dee18d8ad306a6 0x2bd25bec4b9093d) (w 0xc944dc4b7f84a2 0x2e0e3cb887a9373 0x222a5c4c0410cbd 0x443b24b958c32)) (q (w 0x26cc41f4bad801e 0x12825d9cdcf10d2 0xf4c2154bc387a6 0xc8e19185389797) (w 0x7be1b286a903dd 0x10aa1b2c6551159 0x1b2c32846a98e26 0x2f96507863697ab))) (q (q (w 0x2da2a8c5511245 0x2c3c0ec8b0900e2 0x1fd40cf88b1192e 0xa8c3e982f505ba) (w 0x2fae24a823f05ee 0x1c44b580870159 0x2c3c5f5816702c6 0x1fd43e9819f1162)) (q (w 0xbdc16e82a303b2 0x125411f8c9705ea 0x2b6360879c80e3 0x6843fa80e91bb1) (w 0x1c44588d970f62 0x7416e8d0481d3 0x25ac02a80571a16 0x6843fa8de301d2))))) (q (q (q (q (w 0x1c44588d970f62 0x26d40bd8c5a81d3 0x6640ac8025003a 0x1fd40748109032a) (w 0x1ec445881a11b2e 0x374c28940e980e2 0x3a428a816f01d2 0x1b06151832a892b)) (q (w 0x371c65e4495892a 0xa6c6c749b582b2 0x26d400e8a610332 0x12543e9819d0fea) (w 0x125603887b1000e 0x22fc32a84e50205 0x1f4c0ce87f505c6 0x1c43d8887b13fe))) (q (q (w 0x7546f288b901d2 0x3a658d829b05ee 0x22e40cb80931c09 0x122c4b5824102ce) (w 0x1fd40ce87d31396 0x3a400e8b0705ba 0x1c624a80710f62 0x1e72074c4bf0a19)) (q (w 0x19545f24495952e 0x24b43ce47b18b0e 0x23453d47d38a76 0x27fe26084a2936b) (w 0x72530c0f11b3d 0x2edc4584a7b857e 0xe7c3c48de91576 0xb7c45f865514f6)))) (q (q (q (w 0xe1c45b8b070592 0x341c1784387803a 0x8ec2dd81db03a2 0x2c6e11d8df294f7) (w 0xe1c45c8a7b0039 0x2f9611d8d5694f7 0x295a5f5c2950f29 0x76c45e82f1104e)) (q (w 0x16142d988bf0ace 0xe1c12088b88b67 0x16ec2d985b8904f 0x1e241c388b9104e) (w 0x187453d84a7073e 0x7342a244a7803a 0x16ce0a384a28a8b 0x22f2413c39f0ef5))) (q (q (w 0x129c58186531476 0x188c1c388b9003a 0xd74056401d803a 0x17c15f883e815b) (w 0x129e1c483a0870f 0x86410d8e3b09bd 0x22fe0a784a2917b 0x24924ffc14f13fd)) (q (w 0x29ee1928a5795d2 0x652574cbb50851 0x25c5794b038e62 0x2ffe2ee89ac97f3) (w 0xe9c600c34f1591 0x26ac2144c29874a 0x11ac25188b90e3e 0x138c56f84d31192)))))) (q (q (q (q (q (w 0x30be21f84b9111e 0x135c3868ab30d85 0x11ec45c84d30852 0xe641cb8c2f08d2) (w 0x12e421f8c29114e 0x144c28a80f1028e 0x1c360398199032e 0xe9c2898c010a29)) (q (w 0x13942694ab3874a 0x3006289888f09d6 0x135c56f847b09a5 0x1cfc2694c2f911e) (w 0x144c28a888f08d6 0x1b144dc88a69867 0x20dc4298d4b11da 0x75c4c3822904be))) (q (q (w 0xa9464b81cd0466 0x30cc21f88b9111e 0x11fc3ef879f1802 0x14544478ad90712) (w 0x146c476425f8a26 0x14a445387530a82 0x23d45a5861d18d2 0x2d5425c88370c32)) (q (w 0x138c1a9834f09ce 0xf4c28a888f0a26 0x232445c861711fa 0x187443647539ad6) (w 0x23f41e98af504a2 0x214c14a80fb0c2e 0x139c5aa87df0ea6 0x232412f88ff09a6)))) (q (q (q (w 0x144c28a8c2f087e 0x1c344478c331172 0xb5c332425f91ae 0x316425042d785aa) (w 0x1d4e1c082da8e1b 0x630e84d30001 0x1ffa41bcc290a29 0x15ea4dcc8fb098e)) (q (w 0x1cc4d94495892a 0x30be128894a95eb 0x30ce3d182950f7d 0x263a620c29f1c55) (w 0x7a4485498f8b36 0x240a625c86f11ee 0x195432988fd1476 0x316e5bb88ca98b3))) (q (q (w 0x226a636ccdd0ca1 0x22a445288a304ce 0x284c4694ca1913a 0x32c622587a29427) (w 0x231a5e5c3251795 0x2814213406380c6 0x388c46b4cc794f6 0x310630e8c40999b)) (q (w 0x232253aca751139 0xfd464d44f989f2 0x33341db8ca899a7 0x73414c8c569953) (w 0x227c08e87f88533 0x219446088d511ba 0x196c432411d9432 0x21da373c9d90dce))))) (q (q (q (q (w 0x8e417b4cd7945a 0x33de07d842899d3 0x9dc15f4d038896 0x27458a89689a0f) (w 0x260c04d8198962b 0x27458a896900ba 0x341e5658d0700be 0x341e68382771bad)) (q (w 0xbac68382bf1045 0x4aa683c05f04ee 0x20840b38163186e 0x30e2095c05f1046) (w 0x4ac0ca88210226 0x38f2095cd071052 0x342c081897113ea 0xa8c54c810b0332))) (q (q (w 0x260a085c64d00be 0x363c02a891d0572 0x66414f852500be 0x1934081829f0512) (w 0x260c3cf8b268513 0x247417b8b1f10ba 0x149414481191a36 0x1934081829f00be)) (q (w 0x217c4e089828513 0x17c08c81131882 0x654144864d0206 0xe1c32689710512) (w 0xe1a095cd070256 0x250406b42899a0e 0x27467f81970332 0x25a206bc12b0512)))) (q (q (q (w 0xae667f8239030e 0x58c00981c50585 0xa2402f885f10ee 0x7160cd80d70256) (w 0xa3409581bf0511 0x71404b8a1104ba 0x4ac02f80d710be 0x217c09589d50512)) (q (w 0x217a0dfc05f01ae 0x44c508805f1926 0x4ac14481bf0232 0x10c430540d781ae) (w 0x40c14f8d2e8233 0xc0c18283a88257 0x40c14f8e5a837f 0x97614f8b6a838b))) (q (q (w 0xb2462b814919a9 0x1ddc5c3428990ca 0x91c4b8828911ba 0x315c30f82c91abe) (w 0x20f2144c103053e 0x283447d428d941e 0x176c144828d10e6 0x75c30f860f0be2)) (q (w 0x247417b82c918ae 0xa7c0e28d5f048e 0x24720e2c0530206 0x4ac0e2428985c6) (w 0xa6c72d412b81ae 0x315c62485f0838b 0x229a0e2c29b038a 0x2264272428d86ca))))))) (q (q (q (q (q (q (w 0x261c161cc010caa 0xa6c09581c50c8a 0xbcc321851286cb 0xd9426989f30536) (w 0x256c361412b8256 0xd9662c89048537 0x138a095cde50255 0x14544ad85130e12)) (q (w 0x149611d82f68863 0x37940958c410001 0xfa408b843c8003 0x11242864117866e) (w 0x17c604c819a8257 0x1ac2305ce270eb5 0x195c53f464388c6 0x61e00781868d63))) (q (q (w 0x3a2361c2eb1289 0x194c26740e98cae 0x1c265b98b62899f 0x2e4a411c65315d5) (w 0x28b41a148298f2e 0x158641585608687 0x35a415c3bb01ad 0x3441a0483d9472)) (q (w 0x37e16580de8683 0x2a52165c65514bd 0x1964318491d8cae 0x106e20d88608c63) (w 0x42a430c6591271 0xc408c410b8422 0x24e615284d28233 0xcc20ddc6590375)))) (q (q (q (w 0xa4406f433185d6 0x25163298bfe81bf 0x106a088cb730221 0x42468a441b8bf2) (w 0x27561688cf292e3 0x27ca4fac14f0ff1 0x97a507c1031bca 0x194c43947218e42)) (q (w 0x2edc6ac4a3990e2 0x297e4a886af13be 0x29fe40286591001 0x21c2390ce350e41) (w 0x40a54ac86d0cb2 0x283c2828de50e42 0xa7c14c41038002 0xa7c62082f70206))) (q (q (w 0x261a390c1030533 0x40c14f87211882 0x714081472182de 0x283e62e825e838b) (w 0x2bae40386551001 0x40c62081c50c89 0xa2471a8d3e838b 0xa2608187210002)) (q (w 0x97c390c6551919 0xa2412e85050002 0x29ea0e2c103038a 0x21b445c88ed00be) (w 0x10fc53d8e5484bb 0x97471a8dfd0002 0x75c30785d11746 0xa2c07883211abe))))) (q (q (q (q (w 0x11ac14f82f7039a 0x40c62084ef087e 0x2bb402f8001038a 0x3c42e88ba304ba) (w 0x11ac6af828b0c1e 0x73419081d7087e 0x310417b8e3509de 0x714081829f0002)) (q (w 0x2732081c1030532 0x35320e2c7b51212 0x21e4000425d8466 0x41c981031a7a) (w 0x66b482411c6a 0x234c46c8a130fa5 0xa260e6855e8207 0xa6665d81d71991))) (q (q (w 0x227c46a87770159 0x2ad214fc6451182 0x316062832187ea 0xfd644e84bf1159) (w 0x2742212c3250849 0x366c28a45d184de 0x10aa3e9cd47174a 0x143a33ac2850cea)) (q (w 0x1c2465c8b1d177a 0x2412384c55b194e 0x35f44534879993a 0x2bb62408cac939b) (w 0x1f6a58ec0010039 0x1094213884f01f6 0x27be4f7850c963f 0x9846d386090bb1)))) (q (q (q (w 0x45c3718409170a 0x45e5c2826107d2 0x24c2130c2510f1d 0x2784215440987a6) (w 0x368a304c3d31322 0x1fc4271478f864a 0x7a431f493189d6 0x2c9e1718b0693c3)) (q (w 0x23b25b1c6ff0f39 0x23f446488f504ce 0x1e3c4624b859172 0x2e1e46688c7115e) (w 0xe2a5c9c001057d 0x245c49d83a700b2 0xcb6196853880b3 0x32aa1c5c0fb14f5))) (q (q (w 0x1ec1984ba38b7e 0x3f46e4407b83ce 0xdf41c28574977b 0xe1618c898e86fb) (w 0xf861f084670871 0x21a2233c0f71335 0x21424c7c86b0a36 0x7a43614bff9a66)) (q (w 0x30de1a38b9c9803 0xe7261ccc7f0a25 0x1d0c3674c418e02 0xe7419887830ae6) (w 0x291a2b9c32516c6 0xf4441780470652 0xe741be834707b2 0xd74571851b1ab2)))))) (q (q (q (q (q (w 0x1c8c3ce8a970dfe 0x7342db4047924a 0x107c14145b7954a 0x148439e8ddf1266) (w 0x1b2c3ce892d0a76 0x384c31f453b8ca2 0x159460646ff93ca 0x177427e456588f6)) (q (w 0x6545ba8340948f 0x19821a0c15b0c4a 0x1d12552c15b1b8e 0x171445947458a96) (w 0x14c429588c311ca 0x1efc2ab87c08a63 0x393c47b45578f66 0x17164778903120a))) (q (q (w 0x109a459c029147d 0x195c5e04b638e26 0x2540734c0d8cb6 0x39e0ed8542812b) (w 0x345a62bc5ab1289 0x316614785a716d6 0x1faa62ec2690a79 0x1fb416880011bbe)) (q (w 0x201264ec7e70ff6 0x1fe462c85070f42 0x31f4135853c8a0f 0x177432c8601126e) (w 0xaa416c426b8b22 0x1b84135826f193a 0x16442c786f10dd6 0x1e0c4f189450eda)))) (q (q (q (w 0x19643f787e70ff6 0xe7c3bd85dd0596 0x201432c845108ae 0x7fa135c5070ff2) (w 0x141c135839f18ae 0x7fe40285dd0cb2 0x26641e886250fed 0x31f4336873d0a3a)) (q (w 0x278c4a2826f0b22 0x19643f787e70ff6 0x17fc2ee82cb0ffe 0x177449a86590c06) (w 0x2ed44028659104e 0x2edc0ff426b83fe 0xf4c5bf41ff84d6 0xb660a3896284d7))) (q (q (w 0x46c25581a30ec9 0x7345334507822a 0x1d1c48c8ac88a7b 0xc19b83a100b2) (w 0x19b64a087288c07 0x1ee2370c11516b1 0x1b82378c8a500f2 0x26404986ed07d2)) (q (w 0x37bc46946e193ce 0x1a8c04b89828e8f 0x49421547ef832e 0x1c7c34a89ab02ea) (w 0xf4c27f84a10e4a 0x5d65df8386824b 0x89234ac0011531 0x1c7e11c808b1a8a))))) (q (q (q (q (w 0x21b4392c82b0f55 0x61c11d88278472 0x17c0cb8b171306 0x66412e86951726) (w 0x8ec67d425d8d2a 0x740c687ca9233 0x21bc41f82bd0546 0x2e4c02f80010c3e)) (q (w 0x8ec415886c831b 0x1eac438818d05ee 0x2e4c02f825d0116 0x24643d5418d8d2a) (w 0x9740c68c970116 0x1a5406b805f1726 0x1a5411c8724831b 0x21b212ec2f700be))) (q (q (w 0x17c34a825d0a4a 0x1a540c68d5284bb 0x415f818d84ba 0x1c960b387348a4b) (w 0x20ae0cc81970236 0x59c48cc0ed0e69 0x1e44415819502d6 0x144c66588fc926f)) (q (w 0x1cd40498a0b15de 0x20ac59289370052 0xe7249bc8930f22 0xd7438088ef1526) (w 0x20e445489250ae6 0x244049852911ee 0x1cc00088550c4e 0x2b4447e45739196)))) (q (q (q (w 0x1e2431d8abb0b0a 0xb2431388f7073e 0x33c0ae82c710f2 0x24141b285730e6a) (w 0x224c0ca861d0052 0x24dc45d80010d12 0x35642b6880282bb 0x12e4274837b15c6)) (q (w 0x144c5e288ef16f6 0xc7c19283270a2a 0x24943808723073a 0x239440f88a906ba) (w 0x23dc29488cb1126 0x58c0fc815c8adb 0x27404980990e6a 0x189c30e83650ada))) (q (q (w 0x22ec03980010d12 0x21e4325415d926e 0x31b22b6c8cb06ca 0x8fc50549e795e2) (w 0x2e4420d4b7b8726 0xa9402989031992 0x2aec43784b908be 0xbd414782c905ba)) (q (w 0x2b40ee8b7b05ee 0x26f43ce8a970b0e 0x23f400086891246 0x248a5bfc365120a) (w 0xd940008689160a 0xccc2a24b05920a 0x144c2728c7f0b8a 0x2c1411485b10a96)))))))) (q (q (q (q (q (q (q (w 0x14a44498b7f1152 0x1e743b185870ad6 0x23f41b280010d12 0x1cd2199cc5b120a) (w 0x15164168deb195e 0xb2c0a583f91569 0x200c43c856d15c6 0xd9447284130a8a)) (q (w 0xb2e4828525091e 0x149426183cd15c5 0x2ad66a48d588b8b 0x65c0788147198e) (w 0xc941ce80730332 0x1bac39d851f0a66 0x282c16588bb0b8a 0xd7435283ad0766))) (q (q (w 0x123c47288910726 0x249439187130e02 0xd94292879d152e 0x71c67c42cb920a) (w 0xece0458a0a875b 0x1cd2344c0010d11 0x2152582c0970122 0x2ce44814b7f8002)) (q (w 0x2efe34486509723 0x2c946bd8725032d 0x18a42b947259396 0x2ccc08686531176) (w 0x18740ca8197120a 0x57458545738d12 0x1cd40cc8a771152 0x15cc0b581671666)))) (q (q (q (w 0x240c4e587250f7a 0x195457a81968ae7 0x1cd447e88ef02ce 0x1b044828a3b1b5e) (w 0xbcc4e5822905be 0x442a8839174e 0x15ce2b982a70dfa 0x1aec10b81e10009)) (q (w 0x5c333825b045a 0x4b409782830176 0x1ad434886cb04da 0x113c328892117d6) (w 0x224440f89371176 0x20e4154868911ca 0x442a8903052a 0x197a002c5730fc2))) (q (q (w 0x2ec00b81af03c2 0xa0c37589c7042e 0x16bc136812d025e 0x1b2c1fe83c3077a) (w 0x2fac49986b50d22 0xa54328879b1076 0x240c00288d908b6 0x1a244728891103e)) (q (w 0x15cc3f0800110aa 0x1e4441540059072 0x22a43de88bb011a 0x1e6c1db83c91ade) (w 0x20aa00bc6890a0a 0x22a205dc791164a 0x340c1db831d09e2 0x442a80bb1176))))) (q (q (q (q (w 0x1a243c189ab0fc2 0x23da05dc3c90f7a 0x1f4c45486270596 0x2b6426a84e71196) (w 0x224c28984e50a2a 0x23bc30e8dae83c3 0x8bc00088551366 0x78447e88390f7a)) (q (w 0x23f400280bb11b2 0x2ec46c40058ae6 0x1407d88bb126e 0x15cc3f0800110aa) (w 0x1874482400591fa 0x23f400286550177 0x18a446540058186 0x32f440141e18982))) (q (q (w 0xa74061801703c2 0x187443c401780e6 0x96c16a8e2883c3 0x17442f5863884b7) (w 0x96c41d89210522 0x197c33487710d7a 0x128c1e683d5008a 0x248c39189bd0942)) (q (w 0x2394448881f124a 0x187448283650d12 0x22ec465801503c2 0x59c39a80f11006) (w 0x32f449b814702d6 0x23640cb8b170332 0xaa40008855002e 0x1cc47e85730fc2)))) (q (q (q (w 0x2b8446c4005800a 0x196414e86551206 0x76405a40179126 0x31ea05ac08d05ee) (w 0x91405a41d985ba 0x242c2b7832c816b 0x16e42da82290a96 0x269c4778585036a)) (q (w 0x14a447b89051752 0x114c313861d1176 0x240c1e283bf1ade 0x2ce43cd8743137a) (w 0x239444887831246 0x1f8400088550d12 0x2d43de88d90726 0x96e00288390ae6))) (q (q (w 0x236412d84bf0175 0x2b0400240bb9196 0x96c06180ba84b7 0x96e12082f48177) (w 0x16142278989198d 0x78451d863b1206 0xb2416f82dd120a 0x442a80fb0d12)) (q (w 0x26ac49b88bb04b6 0x22a449189bd0f06 0xa945c8425b8d12 0x9140ec82f703c2) (w 0x30c12d88d90daa 0x15cc3f086890176 0x15a2002c629000a 0x18741b240bb8482)))))) (q (q (q (q (q (w 0x224c2184005800a 0x76614e88d906ca 0x78617b81db0c81 0x8a41228af114bd) (w 0x53c0ec81e11152 0x23641b28b4d1006 0x766465886f053a 0x20e40ec861911ed)) (q (w 0x240a0ecc00506ca 0x76447e8659156e 0x76614e88d906ca 0x19a45bc873b1c31) (w 0x51c4a5824f01c2 0x6cc0398075032e 0x207c4858c01042e 0x442a88e51122))) (q (q (w 0x2efc33b86b503d2 0x786344879d152e 0x3840d980770435 0xb2450689e102a6) (w 0x784114822b05ea 0x215434488e51122 0x2efc35a81e90002 0xccc338851284b7)) (q (w 0x27840a7880305c6 0x15ac17a82f70592 0x232c12d87bd047e 0x37d43f0425b90de) (w 0x442a889301f6 0xcce4be883a84db 0x85c10c8e130dfe 0xa0a1dfc6510d6a)))) (q (q (q (w 0xbdc164828f0dfe 0xefc114856985ea 0x24621dfc6510d96 0x66445d815502ae) (w 0xefc078826d032a 0x442a88e51122 0x22cc39a426d8d12 0x2bc458b8199134a)) (q (w 0x9b6437826d00e6 0x20ec5448291035d 0x8640ef82af0366 0x15ce32886b5042e) (w 0x8bc17b8a2711f9 0x2ccc3f085730452 0x2394448881f1c4a 0x1cc00088550d12))) (q (q (w 0x2fd40a3819501e2 0x104c6fa8a648b6b 0x15f414145d19126 0x8ac17b828f1076) (w 0x4343f085730452 0x16d404f85d11176 0x65403980f10052 0x9b40a3815317ea)) (q (w 0x224440f86510d96 0x442a868911ca 0x21bc0ec87bd1196 0x2d72136c839000a) (w 0xe0414182190032 0x18fc37f824f0096 0x288c4b78c77051e 0x241443c898705a6))))) (q (q (q (q (w 0x21544728891103e 0x200c0a7825b0002 0x1b2c35a88cb10de 0x248c4de86510cee) (w 0x23dc11486190d12 0x14136883904b6 0xb9212dc39303b2 0x86411788fd0862)) (q (w 0xa0c078819900e6 0xbdc164828f0dfe 0x224c472889105ea 0x200c0a7800110aa) (w 0x1b2c35a88cb10de 0x1ef412d86890ca2 0x9b441c800503b2 0x65460c8e4684b7))) (q (q (w 0x96c57883bf01e2 0x22441368803029e 0x442a868911ca 0x140ec88cb10de) (w 0x3dc070425b9072 0x239444882a30fc2 0x79c0ef800110aa 0xbdc164863f13ca)) (q (w 0x200c0a7823f05ea 0x15a2136c8cb10de 0xe0611f86510d96 0x1a24472889104da) (w 0x200c0a7800110aa 0xbda136c8cb10de 0x9b411f82f50312 0x144c0468c288313)))) (q (q (q (w 0x62412d426d8a2a 0x6260ec80051072 0x12641d38073077d 0x4ac52b8427063a) (w 0x224456d89030892 0x30c000885511ca 0x1a2449287330e26 0x15a615186be84b7)) (q (w 0x4ac3f084c11006 0x2b6c12d890301f6 0x1ccc061800110aa 0xe0212dc689124a) (w 0x6640cb80f1028e 0x23f459187bd011a 0x1a24472889104b6 0x21bc00088551072))) (q (q (w 0x23640ec88cb000a 0x185212dc8a90312 0xb246da85db03ae 0x240c5d382a705e6) (w 0x26f421f8d6f0892 0x236434489230f0a 0x764465825b120a 0x334a12dc0c30312)) (q (w 0x25bc0f381e90696 0xcc43cd88470f16 0x30fc40188ef0982 0x65439a81471bc6) (w 0x253408680730126 0x215434488e512c2 0xe0645480c30002 0x454401814f0e19))))))) (q (q (q (q (q (q (w 0x124c48b8735195e 0x10fc30c8905097e 0x1a2449287231176 0x1e1430c89048ae7) (w 0x23dc06186890ae6 0x13bc48145739152 0x15f63f0843f08b6 0x8a4361853d11dd)) (q (w 0x130440182e305ea 0x15f43c2879b120a 0x15cc2b581e90a52 0x215434486510d6a) (w 0xe0445480c30002 0x20e412d88cb1176 0x23640ec800510de 0xec4190425b8312))) (q (q (w 0x23942608df90f36 0x1a2449283ab0e46 0xe4c2a286d48643 0xe5c06083be8703) (w 0x13044b78df90642 0x30c1c08803029e 0x442a88e51122 0x22ec34489250e46)) (q (w 0xefc0a98a9e8187 0xd6c1d883270732 0x207c3f080fb1a06 0x442a88e51122) (w 0x30c34489250e26 0xa8c61e40c391b2 0xe4c1db86d511fa 0x62446c825b0186)))) (q (q (q (w 0x21bc41c88cb03b2 0x76c64240c3800a 0x1b5447e824505ee 0x392a0c4c393076e) (w 0x6240c841d99126 0x31dc40486388323 0x13641a2880305a6 0x23f40c884b915be)) (q (w 0x26f44828891103e 0x21bc4ad83651246 0x236448188930d12 0x64600280c30312) (w 0x3ec4908b1913cd 0x380c45d8229048a 0x224426a84d915de 0xd9432886cb11ca))) (q (q (w 0x224c344886f12b6 0x442a8903052a 0x7640c885130fc2 0x30c1c9818911b2) (w 0x224c3a88839000a 0x626061818911b2 0x7820c8c6250185 0x10a0ecc22f002e)) (q (w 0x145428981e10452 0x2e32021c89306ca 0x340c45d41e18452 0x23bc2a48a67063a) (w 0x7846258c010362 0x1e0c3ce89ab132a 0x1a2402188d9053a 0x14a4437800110aa))))) (q (q (q (q (w 0x22a40c8861b11ee 0x30c41c80050312 0x10c0ec88fc8087 0x21bc41c819111ee) (w 0x186c4824043800a 0x51c40189790ef2 0x5c0cb86611246 0x23f447b8689011a)) (q (w 0x21bc41c8191016a 0x62445480c3000a 0x1cd2002c0430f7a 0x30c4a68cf10df2) (w 0x62445480050fc2 0x1e6c25d8b68800b 0x320200bc3ab1622 0xd5c5ad40439126))) (q (q (w 0x30e04889a4816b 0x1ef20c4c0971285 0xedc1dc88fd047a 0xbc04d80051152) (w 0x295a0c8c005012e 0x3c400286891402 0x45445d8d6f053a 0x141459981910e6a)) (q (w 0xee450f87bc83b3 0x1cd40b181d91152 0x1b520c8c0050322 0xf245ee40dd81ba) (w 0x25400241d991fa 0x37450d823d8322 0x8f4002819103e2 0x64611d8b8c81bb)))) (q (q (q (w 0x7c60b386a30009 0x334314815d032d 0x7c439a80dd11b2 0x576676873481bb) (w 0x51c0b5856d15f5 0x1a2465e81970c3a 0xa401888f7000a 0x32da06ec0dd0c4e)) (q (w 0x14003802f0052 0x59402d873483e3 0x88a11ec005143e 0xeec041823d17ba) (w 0x20e45480051416 0x20c46c82cb1195 0x7c445488f7076e 0x287c505408381ba))) (q (q (w 0x7c40418735019a 0x3442041c0dd000a 0x79411182291aaa 0xd5c2bc8b4f03ba) (w 0x1d8c472881f074a 0x161c4ab89fd152e 0x2414344839f0f12 0x27400241f1800a)) (q (w 0x23dc04181f1047b 0x20e06e886f1206 0x5720f8c2950505 0x8f404d83a506e6) (w 0xa0a041c0050106 0x2dec11281b11716 0x1b2c078800110aa 0xecc00286890ca2)))))) (q (q (q (q (q (w 0x20e00280831152 0x57658b83b30009 0x96e32c868917a9 0xb2e0028007196d) (w 0x2c141658a8b0e69 0x6c40ae8619000a 0x1964041825b0506 0x240c3f0829501e2)) (q (w 0xb9a190c0dd0d12 0x2b8a173c54b0a86 0x1c0c18683dd0706 0x1dc43b983fb08ba) (w 0xb9c15586050c02 0x23dc16581210826 0x1a2447288910a52 0x6c43f089030cb2))) (q (q (w 0x1dec30c8005160a 0x92419088cb073e 0x96c1418281049e 0x22a4041815d0c5a) (w 0x37443780f10d12 0x1f8414a82770cb2 0x1940f7415d9206 0xad42518203007e)) (q (w 0x1a4c4bc89df02ee 0x1962278cf6807f 0x5de31683650c7d 0xb240f7c23305e9) (w 0x7620bbc00502ee 0x8f41d241d98476 0x7660ec80048407 0x7740f9817710dd)))) (q (q (q (w 0x22c1124177800a 0x96e0ec8c96847b 0x23f42dd808b1345 0x1445486d5076e) (w 0x298452b42ab83b2 0x23bc19b88bb0892 0x7442dd88fd1412 0x8941d381b1063a)) (q (w 0x1e0c3a18005011e 0x240c0ec8689053a 0x16ea12dc2ab04b6 0x1ef41e488fd0576) (w 0x140ec82ab04b6 0x96e11d800483b3 0x282c14ec33717ad 0x2364449823915de))) (q (q (w 0x23f445d800503b2 0x367c505425b84b6 0x343c2bf8cba8557 0x1412d82f703b6) (w 0xaee613800484b7 0x196415d80830555 0x20e00289030c32 0x54c2518c3910f1)) (q (w 0xf341ea8b4516a6 0x295c2138327063e 0x224c472881f01f6 0x26ac46581d911b2) (w 0x1a2449189df0f06 0x96e12d8b7f06ca 0x1f8412d8c271151 0x10fc041861908fe))))) (q (q (q (q (w 0xdec18a886f000a 0x20e0ec88d90c4a 0x96e0ec851511b1 0x224c6c240838106) (w 0x23f404181d911b2 0x2740ae81948557 0xaee697800482bb 0x241400281771a1d)) (q (w 0x5745fa41778576 0x96c5aa8177028e 0x76446c80051126 0x215415588fd0106) (w 0x20e31386190002 0x8ec0ec88d90086 0xf92021c083000a 0x3747304083813a))) (q (q (w 0x8840a18b0503f6 0x7040028043044a 0x2745594043800a 0x76446c83bb1152) (w 0x10c11d88fd17ba 0xe2c4544043800a 0x23644498cd881bb 0x50e002823b03b2)) (q (w 0x50c28784e31691 0x14449823b0b72 0x282a0a1c1d911b2 0x2aec1648dd50406) (w 0x24141b2839f0f12 0x224c25c84e31592 0x76446c80050d12 0x96c0a188fd11ee)))) (q (q (q (w 0x50e0ec88d90a26 0xd3c45d8cbf01b9 0x1a2428a8aef087e 0x1f8402188ef000a) (w 0x76446c8315043e 0x285206ec1431126 0x196447e815d8476 0x224c28a879f1206)) (q (w 0x76446c8365000a 0x145206ec14301ba 0x140ec88d902ba 0x10fc14a81ba8287) (w 0x240c10f85150fc2 0xc540a188fd1b0a 0x76446c86891126 0x96a0a1c04311de))) (q (q (w 0x23bc34481bb087e 0x30e470140438086 0x23640a188930c4e 0x1411d80dd03b2) (w 0x50c3c680048287 0x10e06e804311fa 0x1414a8dff0fc1 0x8cc00240438086)) (q (w 0x2dfc0218903192e 0x5cc0b886dc800b 0x186470b89348087 0x187c00240dd8fc6) (w 0x24ec3ed80dd0287 0x1f3c569843f06d2 0x3763e880d708d6 0x5765698b9b15a1))))))))) (q (q (q (q (q (q (q (q (w 0x30b42d841718f9e 0x1f7c2a685870376 0x194c1cf875d02e2 0x35c21f86170fca) (w 0x11ac3f187db0fba 0x24b461b832c82e3 0x153449a879d0bbe 0x10fc20987d90cb2)) (q (w 0x1f3c06b8ad306f6 0x5ce002846b0fc6 0x15dc137820117c5 0x1e2454b85ff0c6e) (w 0xe7c3ce83f70ef6 0x194c3d089451332 0x2b443f285850bba 0xdec3e687c517e6))) (q (q (w 0x5de3ed851b0fc6 0x146c0bb81730fbd 0x10fc3ed8171000a 0x1f3c06b8ad308d6) (w 0x2b4c3e8829d0fba 0x332c2d141718f9e 0x5cc06e87de82e7 0x1f3c56987d102e2)) (q (w 0x5c6001851281bb 0x5ce31280dd0726 0x14940bbc6250fa9 0x18643f285dd126a) (w 0x10fc0b987e3000a 0x2b420b9c46b0fb6 0x2b4c0b987df0b36 0x12a43e541738f9e)))) (q (q (q (w 0x194c2ff877b0c4e 0x1430c87e50bba 0x11ac3f1843f0c3e 0x1f3c5698ca70a96) (w 0x31f43758c5c83b3 0x18e431b84c30b22 0x1f643e687c512fa 0x1db41cf87890bba)) (q (w 0x5dc2a986590f06 0x1e841cf877b0bfe 0xdec21f80050bba 0x14cc2b587cf15a6) (w 0x11ac3f1865902e6 0x5ce30f81d90fbe 0x5ce0b986190fc9 0x5cc02f86270f95))) (q (q (w 0x1f9429287d482e7 0x17c3e5861d0c52 0x7664f687e482ef 0x80e23487cf13d9) (w 0xc7470a8ad716c9 0x1dec2ff854b0a82 0x1774329835d073e 0x1429487e50faa)) (q (w 0x10fc311861d0c52 0x1f741c9846b0fc6 0x96e0bb80dd02e6 0x18dc2a587690fbd) (w 0x1214ec5ff0f62 0xaee2ee82ab8c42 0x11ac3f1843f053a 0x5dc1cf87890ef6))))) (q (q (q (q (w 0x1f0a14ec1730fba 0x2b4c14e82d317be 0xa763e7825b0f96 0xa74165c61b0fc9) (w 0xa7432982ca853b 0x278a14ec46b0fc6 0x1f0c00282cb85a6 0x144c25c8c7f0c06)) (q (w 0x11ac3f184690f9e 0xa7412d87cb02ee 0x1ec212dc2030fca 0x18840b8429d8bba) (w 0x374190c39305cf 0x24d42ee81d8865b 0x1f3c234843f02ee 0x1423587e30fbe))) (q (q (w 0x5de12d87db065a 0x171c128824d0d99 0x1e0c3c4876d13aa 0x194c3d085dd073e) (w 0x1428d8bf30fca 0x1f8c3ed87d90f8a 0x5dc3e5832100be 0x5cc3ee80dd04b6)) (q (w 0x10fc23587cf15a6 0x1f1c03c89b282e7 0x43e482290476 0x16f41648a7883b3) (w 0x152c3d181d905e2 0x1e2414785ff187a 0x2e4c1cf87950ef6 0x96c3ed80dd087e)))) (q (q (q (w 0x1f94329817302ee 0x5ce23587e30406 0x17740bbc2e70009 0xe4c10187e502e6) (w 0x145423587e301ba 0x16619b805881bb 0x5ce32a82d313c9 0x278c52284990aa1)) (q (w 0x271a0ecc5dd04a2 0x2bda101c4bb097a 0x96e4168deb195e 0x19743f18adb0fbd) (w 0x189459042e78cb6 0x2bdc0498c168643 0x1e8c55289dd0cc2 0x2bda196c7d704b6))) (q (q (w 0x36cc713882d13ba 0x1f92196c7d7065a 0x1f1a173c65705ce 0x192c3e882b913c2) (w 0x185c3ee87e505a6 0xccc52243658c3e 0x1f241b2800504a2 0x3c43e580011b72)) (q (w 0x65c0cc814702ce 0x13041738af70102 0xcce41687d70faa 0xd7452281430fb9) (w 0x1f2463d896f0592 0x1f446b8814f0002 0x664045808d0f8e 0xccc3c881150f96)))))) (q (q (q (q (q (w 0x1f5c17387c30982 0x212a196c32d0faa 0x1f5a199c8530cba 0x112c20542e785ce) (w 0x3ec4294365999a 0x339c28643818fbe 0x3ec3d3438b8792 0x252427c43978fae)) (q (w 0x175a1d9c8d70702 0x29721eec77f0792 0x1b9c56d8c690cba 0x1974606440b936e) (w 0x126651d88f488ff 0x34a400e80fb04d5 0x23544458515087e 0x4428829508fe))) (q (q (w 0x12f44ad88c6897b 0x1225ec47f11aa 0x12f625e84c38c2e 0x360425e898b0fb9) (w 0x21ac24c89d90ca6 0x11fc46a888b0422 0x194c51d88f88933 0x23d424c861d11f6)) (q (w 0x1acc3cf88fa8933 0x235424c85a70caa 0x360224cc88b08fe 0x84420588650cae) (w 0x27a205c49903d2 0x6540cb8a650052 0x33409044bd8002 0x12f460c8e4709f3)))) (q (q (q (w 0x914323450f8002 0x2d541a9850f18f6 0x144c27384eb09c6 0x10c4694895b0a2a) (w 0x7a442e8211152a 0x7a442e879f0932 0x22521a9c61d0932 0x57429ec8990ca6)) (q (w 0x5761a9846b09a6 0x97a1efc3df09a5 0xa3212fc5050caa 0x352c48087210686) (w 0x8fc564825f1132 0xbdc51d81cd03ae 0xd4c0ae83df08f6 0x144c1a983df054a))) (q (q (w 0x1f0432a87ba82bb 0x216432a885284bf 0x57428a43df8002 0x11ee5da80c682bb) (w 0x28e432a8a3b10d9 0x7a41a9815d1b02 0x18744f8415d8932 0x187432243539476)) (q (w 0x5760ae840b06a6 0xd4e44c8655111d 0x215a205c6230009 0x126600088530cb2) (w 0x2caa23fc47f11a9 0x2c4c2a0c6c3121a 0x15b632a87e48a8b 0x25cc3618c2d129d))))) (q (q (q (q (w 0xac436c86d7132a 0x722b9c1b504a2 0x21920b8c00502e2 0x283a2bec86d0cba) (w 0xa3614683bb171e 0x15b22bfc6551191 0xf7c000838101f6 0x27cc0a7829a8adb)) (q (w 0xa3c2ed85448537 0xbf42d48aa3149e 0x14b4550857b0aee 0x1b0c28d85410d5e) (w 0x1974476452d8bf2 0x7342a1454191a6 0x210c3cf83328a8b 0x183a199cb8f0002))) (q (q (w 0x150c44345918c7a 0x325c2b98e5b03ae 0x5743cf885d054a 0x1419982df0592) (w 0x15ce58386170a52 0x6407980751335 0x86c2e3822b0522 0x176c10a894f050a)) (q (w 0x158c2a1860f0362 0xa94128815d0c9a 0x8ac14887528033 0x14b4551857b0aee) (w 0x1eec00c85410a36 0x57440e88e3111a 0x1d623f85f9171e 0x1ed429680190a81)))) (q (q (q (w 0x84403a865d1212 0x6623f8b8f02ba 0x5742a082710a59 0x122a03ac47f171e) (w 0xb9c03a85630a8a 0x2a5c4b9876d0032 0xac436c86d7132a 0x14a42b9857d04a2)) (q (w 0x2e3c0ae8617000a 0x2c1c16f82c90c5a 0x1c6a00ccdcb0666 0x6c40da82f71c42) (w 0x25cc5f48285051e 0x51c07882b70dae 0x193403981970332 0x9442df852902ba))) (q (q (w 0x1264261861d152a 0xbda03acb8f0032 0x6d4114871b01ce 0x265410d82170362) (w 0x12640ae864d0db2 0x6426185bf0a52 0xada03ac075171e 0x57453f80750536)) (q (w 0x130c30e8a9504a2 0x2d345c780190932 0x665c7801913e6 0x6426982c30c89) (w 0x6449c4075971e 0x64146415d971e 0x352c1a14215971e 0x134c2358ac9042a))))))) (q (q (q (q (q (q (w 0x75c72d864506a6 0x1d417982e505ee 0x145400c8b8f02ba 0x1d600c8b8f0c8a) (w 0xd4c03a83151b09 0x645c784d30c8a 0x2e3c00c86450a26 0x1d46e5825e80eb)) (q (w 0x665c7801909a6 0x1d6436865510e5 0x3ec19283d30ce9 0x11ac414415d8c9a) (w 0x7210ac307061e 0x9440da821502ba 0x144438cd70742 0x187c5d5885d10fe))) (q (q (w 0x210c3e786270c4a 0x41848303060a 0x1c4c574415d8032 0x6d419282850d92) (w 0x400e80fb0c9a 0x254c57f84a0842b 0x144c63f84b90ffa 0x23cc4628a050aca)) (q (w 0x13944c887f284bf 0xf4c28987230972 0x854142889d0d92 0x3ec128825f036a) (w 0x1430c86250c9a 0x400e80190c3e 0x13fc0938124842b 0x1fac0a7860905a6)))) (q (q (q (w 0x144c19284b909ca 0x21644228849109e 0x1430c8625042a 0x400e80190c3e) (w 0x2924643850e824b 0x13942158711125a 0x21a407d83d3064a 0x49441f886310be)) (q (w 0x1894313815d0422 0x7400c861f000a 0x1c2400c41258002 0x641f78124824f) (w 0x49657c815d024e 0x2baa093c57f119d 0x139416482b3029e 0xa3c38a82f30cee))) (q (q (w 0xf7c128826b018e 0x15b40938515087e 0x49403a8af9003a 0x189430c861f000a) (w 0x57400c80010c4e 0x28ec3cf89f880eb 0x6203ac15d00ea 0x2e5429e41258c32)) (q (w 0x2ae426941278ad6 0x186403a8019024e 0x262c26940758032 0x49e00c812700ea) (w 0x49c0aec2410915 0x1d603a895f00ea 0x1d451d86190c89 0x4944f840198032))))) (q (q (q (q (w 0x14a00cc0750032 0x1d6326801903de 0x10fc23580c70039 0x641198052824b) (w 0xb7c6a982f70c9a 0x64029861900ea 0x14f464040758c9a 0x1d4269823b13e2)) (q (w 0x325c326801900a6 0x193400c80530466 0xb0411f84bc8033 0x74c091823305e6) (w 0x2b8c317899880eb 0x14943ce8a970aea 0x30d2093c01906ba 0xe7c4f2878b0f12))) (q (q (w 0x68c57b41d38032 0x338c0c6887283df 0x10fc213418d80be 0x97e17488f4842b) (w 0x641e985dd1331 0x13142c789ac84d7 0x13740b042718032 0x2a340cb416186e2)) (q (w 0x1eaa146c2f50452 0x1e4356429b80f2 0x32d430942b38bae 0xb0e2ec80048583) (w 0x14a2173c5230009 0x6428642e98b7e 0xd4e00c86048667 0x18021b8c0190bfd)))) (q (q (q (w 0x16fc1f843df8032 0xfa61f4800487df 0x16c21f8c0190c75 0x6431c447f8032) (w 0x134e2df862a8933 0x292a26ec5bf0a4d 0x643cd44ff8032 0x143e00c883a8a1b)) (q (w 0x31d2291c0191241 0x641cf45278b7e 0x14a600c8794873f 0x1942296c0190aa9) (w 0x643c1453d8032 0x151600c89228a83 0x1e722aac0191249 0x6457145658032))) (q (q (w 0x15ce00c87188adb 0x178a2bec019134d 0x64254457f8032 0xc2e00c830a8953) (w 0x17d22d1c5bf19b5 0x16fc20045a98b7e 0x16c600c896e8803 0x26622dac019125d)) (q (w 0x16fc69c45b98032 0x16f62df8dae8b77 0x27922e8c0191359 0x645b245d98032) (w 0x178e2df8c228bbf 0x28322b8c0190ae1 0x641ed45f58032 0x17fe00c890a87b7)))))) (q (q (q (q (q (w 0x26ca300c0191025 0x642ca46038032 0x181600c88468b2b 0x13ea304c0190c7d) (w 0x6438744fb8032 0x185600c8a428c27 0x106a30bc0191489 0x16fc52a441b8b7e)) (q (w 0xdfe00c837e8c3f 0x103a310c01912e9 0x16fc641440f8032 0x18ae00c89328c47) (w 0x2aa2317c01918ed 0x16fc07646378032 0x18e62df8a4081db 0xcc2001c0030009))) (q (q (w 0x643c543318032 0x70e0e180048c77 0x2cea31ec5bf1599 0x645d9463f8032) (w 0x18462df86108c8b 0x30ba201c5bf0805 0x6453d46478032 0x125600c84948c97)) (q (w 0x4aa056c0190159 0x6452b412b8032 0x19462df8ca08c9b 0x40a329c5bf0d4d) (w 0x1542081c0190b7e 0x644ea45518032 0x195e2df8b848cab 0x31c232cc0190fd1)))) (q (q (q (w 0x645f5465b8032 0x199e00c89ee8cbb 0x12204c0190811 0x6403d4117822e) (w 0x19d600c89e080f7 0x12344c0190dfd 0x6419a46918dc2 0x11e00c8046866b)) (q (w 0x5a298c5bf0a61 0xf8400240178032 0xefe00c83be800b 0x14ea1f0c0190b89) (w 0x16fc3c9453b8032 0x17f600c85fc8b8b 0xc820ecc01903b1 0x641c543218b7e))) (q (q (w 0xe5e2df83968717 0x150200cc0190765 0x77432343b392e6 0x230429288dc8b7f) (w 0x1a8e1d886aa8d27 0x1a9e424852510b1 0x24404e87911501 0x6445fc8197143e)) (q (w 0x131c5b885548d57 0x18744bf45258a4a 0x274c73181470a4a 0x396450886270eb6) (w 0x1aac0b18bf902ce 0x1ace69589ae8d57 0xad21d9c3b30509 0x53c26382d30ae2))))) (q (q (q (q (w 0x1aee16986168ae3 0x7d604881f51535 0x2112360c2510a1d 0x146c6f346cd815a) (w 0x112446646d58aca 0x2b443146d79182 0x10ec58e40ad90be 0x1b3636688508db3)) (q (w 0x1542370c9bd07e1 0x19dc126814904e6 0x18746c146e78a7a 0x75c17846fd8c32) (w 0x52451882c90a86 0x14f433b88c705d2 0x2124128805f0c32 0x186c30e88630986))) (q (q (w 0x8cc37e42f18362 0xa3c0d882f100a6 0x2124128850f050a 0x17c261853d0d96) (w 0x1bfe30d861d10c6 0x1bfa381c0f10002 0x105c20f85cb1466 0x10fc18e843b163a)) (q (w 0x231428d81bb173a 0x232446382e901ce 0x15145288565125a 0x17c30c84c3119a) (w 0x1c0c30d861d10c6 0x15346bf4417851e 0x1c260008848883f 0xa3c20b81b1129e)))) (q (q (q (w 0x17c261853d0d96 0x105e30d861d10c6 0x14a387cbcd0cb1 0x2124128870f0382) (w 0x6c420f88c50002 0x159449688c9118e 0x17c30c84c3119a 0x1c0c30d861d10c6)) (q (w 0x1c3c37e80528e23 0x107c462854303ae 0x24b446488c705d2 0x17c30c88cd0aca) (w 0x1c44145884904a2 0x218c26184170e06 0x1b6238ac61b0c3a 0x172c21f8419063a))) (q (q (w 0x130c28d81bb173a 0x387417889b68833 0x1064462854303ae 0x1bfc128871504f6) (w 0x105c388828b1092 0x15144968a510e06 0x130c17488cd0aca 0x17c30c88c9118e)) (q (w 0xa2e30d861d10c6 0x1bf2178c0f10e1d 0x17c02981b10452 0x105e30d861d10c6) (w 0x66c4c6808b0809 0x17c02980f1028e 0x186c464861d10c6 0x3045cc85ee880b)))))))) (q (q (q (q (q (q (w 0x171c2e583f904e6 0x191c30b856f03da 0xbc420b847f080a 0x6c400f85430a96) (w 0xba4316894f0502 0x2324463881510fa 0x1b2c128828b0bf2 0x29442b287630a7a)) (q (w 0x17c30c84c30a8a 0x7e30d861d10c6 0x130c30c82e91be1 0x108c24d86588183) (w 0x231c13d80c1136e 0x14f435a82510c32 0x1874431805f0986 0x6c46ae40c18c36))) (q (q (w 0xba400f80c1050a 0x14f436582510516 0x218c02f86190986 0x387200fc61b0c3a) (w 0x152c595805303ae 0x24b414588c70c1e 0x231403185db0aca 0x15145288251003e)) (q (w 0x1874431805f0c32 0x2c72031c4c30c36 0x354c02940c1887a 0x18c147894f1462) (w 0x9dc29e86cb003e 0x218c02f86190986 0x186c384861b0c3a 0x21a4595883e803f)))) (q (q (q (w 0x12e4286406390d6 0xbdc0eb85908517 0x20b471f42f185e6 0x2194693850c87f3) (w 0x105e1288658880b 0x32bc6f5882d135d 0x35ec6bc8b028833 0x20b43d4449b9bd6)) (q (w 0x212c15083b90e62 0x15be0cf850c8543 0x1f24150815b0fd6 0xe1c23484711096) (w 0x1f22150c43f0972 0x278c42b84730ade 0x1fac41f884b05a6 0x56c0b58adf10b2))) (q (q (w 0x10fc25c884309b6 0x1ea4648885088d3 0x1c8c0d088531ab2 0x13cc2aa850d076e) (w 0x12e442281471096 0x1fac2348849087e 0x1e844be89e288e3 0x1b6642b859190b2)) (q (w 0x12e41c3846b09ce 0x1c8c35146fd887e 0x11c439880150aaa 0x11a442486fd1096) (w 0xe1c405884d0636 0x210c25c8845028e 0xa842008439080e 0xa8620088450872))))) (q (q (q (q (w 0x7431f84ad1091 0x12e40a383870542 0x91409b82f68543 0x68442987c90f52) (w 0xe1c28683b7033e 0x2d547084137887e 0x212c26b84e70e7e 0x211415080cd026e)) (q (w 0x4de25c88430fd6 0x24d2150c18f1851 0x214c31d8b9d0b82 0xc6c26d8bf31092) (w 0x12e4421831d069e 0x1d0c42b8407087e 0x302234c84f0a82 0x26bc0b288490c7e))) (q (q (w 0xe1c27a83a70132 0xa8420081470972 0x138c19b8c0e8183 0x3041a784690636) (w 0x101c4218147026e 0x1fac41f82cb10b2 0x3061c384b910ae 0x1f2209bc14f0c7d)) (q (w 0x212c286819f12ce 0x30416588590e7e 0x10fc25c884310ae 0x20fc3f583870826) (w 0x1f242b7884a8183 0x3041a7c47308d6 0x1fac1c3843f0972 0x10fc25c834e8183)))) (q (q (q (w 0x10fc145434f8fd6 0xa2e421873f1096 0xa2c0cf84790f91 0xa2e421873f1096) (w 0x1642234c19f1239 0x12e41a788570516 0x1432145c7eb087e 0x21621a7c387087e)) (q (w 0x1fac1a784cd0c3a 0x20b46608962869f 0x67c0d087c90f52 0xa2c65287eb069e) (w 0x144c060828b870e 0xd3e18a86de8183 0x1304238c61b1091 0x11a42868859095b))) (q (q (w 0x212c0cf8387087e 0xb2a26bc7eb0182 0x30f442944db899a 0x1ea44b082a318c6) (w 0x216425683330342 0x215c254872b09b6 0x212c26b87c908e6 0x10fc145883f0182)) (q (w 0x1faa060c3870fd6 0x389c4d7428b895a 0x1f243d48d7b19e2 0x12b60cf84738342) (w 0xe1c3f5843f0a1a 0x187441f44d78516 0xa2c26b8849026e 0x30400e83870fd6)))))) (q (q (q (q (q (w 0x20fc5db81368517 0xe1c3f588490c3a 0xa2c42580c1003a 0xa2e145884b12b6) (w 0x31c42488431965 0x10fc1c385550e26 0x247226bc0c1003a 0x135c425846908e6)) (q (w 0x1fac21f80c71092 0xa2c42c85550e26 0x11ce1c380c1003a 0x2e9c5af8245142d) (w 0x24743e481a10f52 0x1fac21f884b08d2 0x2f3431f44d790b2 0x2b642e78849098e))) (q (q (w 0x210c23980f109ae 0x7414588590fd6 0x26c2239c3870182 0xa3c3c482f30592) (w 0x11cc42b87a1073e 0x10fc1c3828b10b2 0x20fc314884889af 0x133426d80430c7e)) (q (w 0x1e243f5843f123a 0xe1c1458859073e 0x11cc42b80c1003a 0xb4c314883e8087) (w 0x10c26b884a8183 0x11ce4218ac68087 0x133606389ab0a81 0x12e427584e50db1)))) (q (q (q (w 0xe1c21f88430a26 0xd3c2d044d78086 0x192430c86410546 0x14a431585db0a96) (w 0x10fc17182f3051e 0x212c1db8cf489c7 0x8d411e44f589ae 0x334211ec1c1046b)) (q (w 0x1ea43f5856f85c6 0x130a2c8c1a3033e 0x212c27585150516 0x212a145c7c90b22) (w 0x330c3d481a10266 0xa2a099c28b1086 0x4ce09987eb0ad2 0x64c05780691af1))) (q (q (w 0x1fac0cf8ca48327 0x15bc66187c90266 0x68c15187c88517 0x4cc35f85131096) (w 0x32922b4c28b0f52 0x1ea42b487eb0342 0x1f22099c1330516 0x6843d4819f1986)) (q (w 0xa2e3f585131096 0x4cc42584ad09e5 0x87a256c7eb0516 0x4ec05b44f39086) (w 0xe3c28a823f05ee 0x4ee256828b09e6 0x20fc0a7814307d9 0x91411c80751042))))) (q (w 0xc42487c90972 0x13543e9851509ae 0x12b409d81330516 0xc5878c970fd6) (w 0x135428a87d309ae 0x4ec256828b0266 0xeb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,995415378846400626),(2,968391028141899890),(11,8275470735617547397922289581555737),(12,326708295049998853493360253717230616502304),(14,14362787926),(15,16980508762),(21,123709756604610),(27,6369256027706776000641441565368346),(31,4649849668905177246855952763819621033412083729),(33,977381185167450166),(35,156547669297411121435583051938136097832974),(38,129660024460957366941220875),(40,1187979),(41,11677450286),(44,1040450275608486082),(47,516155),(48,7600743172038122463310),(49,7261682063565781206096727329161263),(50,12618117929805699014681),(55,136905574064281),(56,14362001441),(58,7563984811124735787041),(61,3800385095994014294027),(65,69823804974932690222571654),(66,129206508986507),(68,127007485730951),(74,113812004266123),(77,113811198763143),(85,56825306493164631308247183),(86,539804123670811196266258055210),(88,6493952051612128206984),(90,12766061198457352970266),(93,132505379897538),(94,2434136767347830231678982132613144),(95,136904701575321),(96,8080493628140535857181),(97,11745337483),(98,282280555386464868729455443995),(99,12618090910408166268950),(103,873796744135131270),(107,639039),(108,1121523315976560841),(109,503638508511097500995821946896978467684418),(110,123709487775768),(111,126034796605192810220724249),(112,247607957310063223078939344902),(115,127008761127078),(116,12987070831177367224352),(117,12618090910408166268998),(118,981902925864427635),(122,2039869),(124,767588415002580706571346960434),(129,579425459884845125990410076198),(131,1598832846787936290),(133,10268172335),(136,75264524642109967430238414),(139,8634044614227690414194),(140,126458401448087),(142,5111746643766496111482519551737903),(143,963870386017124486),(146,846826250805483333048840445974),(147,37783175096033157212422223),(149,12987052816778924843040),(153,139100435169313),(155,34760011924705550338056221),(159,8302007695911230292104),(161,1925234),(162,15101264025),(164,11585037196439035723823),(174,1974425),(176,66196437188766992375718027),(184,8302016731149977403478),(185,4612194957624229470234),(186,102266796621887),(187,123709488218226),(192,13356005721448724906026),(195,96768768565387),(196,1058448728514551943),(197,9298140877040802078813),(198,1135026965348532287),(200,1974447),(201,47456020706179364760387638),(215,1819509228529090594),(221,4464621029226359275576),(222,1040445326396375178),(223,13893132430),(225,118761685409906),(226,50182900531478451346508692682512392230),(228,114852565094406981922807837),(233,309519769833269760531089547290),(236,309521584070549409865490980919),(240,1974321),(245,264949393987766175309473398790),(247,45944568216195854193926161),(248,93696215411453014768295958),(250,15772016779),(255,74959156763271189135605788),(257,117269494288334069109948482),(263,128452353101016640017219596),(266,1540350375411466262),(270,103365838463119),(271,123708749922457),(282,11745411217),(286,15503581329),(299,11289668611578937106450),(300,11289920813158069854226),(301,968360241749172248),(302,12483756095),(303,9150666053128802877545),(304,37783396492986988307603485),(306,102816552476818),(307,111829881547431942942285874),(309,37783396492990838746046526),(310,15101190289),(312,4612208498112677388350),(314,14430101639),(323,9150593984536695742522),(324,16175128743),(325,990891984049061921),(326,11142680181917071302698),(332,127008761045162),(333,6862837357200896548879),(334,37783396492999086156791868),(335,5111761502069503500065462410526762),(336,995414828553298071),(341,1794162),(342,37783101309053563839307835),(344,1414163272303001642),(345,69520835506133846053937167),(346,1414163272302936090),(347,1414162721943142426),(348,113811198713995),(349,120404912840821),(350,14429921343),(351,12550848575),(352,108208048306936699987476518),(353,1099002567986659442),(357,37783396492987538264776733),(363,14315236406131708674077),(364,14429659163),(365,37480832969660159670714402),(368,12550561934),(371,129208120270962),(372,15705333875),(376,16980582584),(380,1540263),(389,1282437145588709876344517400990511179273355296),(390,14794739153262386675778),(400,1040451923734741107),(401,13208337187768711700553),(405,101165539991687),(406,67707778701016043375304728),(407,12027736546106405347334),(408,463901001343385614),(409,1585320401323098144),(410,579423645831947342402778808346),(415,963883583378350214),(416,8117553792911320178833),(417,1035945575932575944),(423,1117015867454496920),(424,1049465171377447046),(425,1693419987324829752),(429,12618009843415447429145),(433,12175256455500821782538),(434,594278926598772041047759069271),(438,11437814574651831443511),(440,1693419988130267224),(442,981897982156300426),(443,8670983143871089336523),(444,1053962173263995018),(446,199018786078797),(447,284382826427598206187929266003379983789306850941616157),(448,8855256894083166822423),(450,75264524660117768198791362),(451,12214329398),(453,871575679870109442291643645984),(459,56829040619362911808916063675453464631),(462,1504245711217672206),(463,3383358),(470,127005338452103),(473,279253416822489110),(479,2028404387190879880142281521676302),(493,4243233078743140909098),(494,72544035498885960404688935),(495,1693419988130267192),(496,4612167953621134778447),(497,13892722759),(498,8523413693231168536710),(500,118211661160562),(501,981902380739747986),(503,981902380672106611),(504,1711436585126035516),(506,9298140911124588765262),(508,8265109705263225643104),(512,121510196109427),(513,138554908500083),(514,554663030919910765789324984352),(516,36574286205931623916429337),(517,1532018),(519,7140032177226632345236223594078240),(520,136905372786914),(522,8633733831765856927850),(523,4243233054552609906714),(524,968373985980063798),(525,623994323835055808988771237944),(526,856730678146176996341057290266),(527,108203325485551235583762470),(528,69518621698681120282239015),(529,91277847263391892178780174),(530,12618036865563303231567),(531,1540279456911474710),(532,1540279456911376406),(533,1540278906820018198),(536,1139543211977072834),(559,109411771653779054783848495),(562,1121515618656944322),(563,245128752427184551376015474698),(564,4612122915973915451417),(567,9298140883638609731611),(568,139100435464246),(569,8302012214354533097526),(570,15503843463),(572,16980074649),(573,12618586319561517883414),(575,1657386792527921200),(576,1121515617918664857),(579,1117015867454570648),(580,1117016417008943256),(581,1441945),(582,1080987069697179706),(584,9150666047630171045977),(585,15772278923),(586,481939041164967978),(588,1711436585662906428),(589,819741454113054774),(591,1558296054712647754),(592,1558296054712647706),(593,1558296054712582170),(594,1558295504352788506),(595,121509928083654),(596,3383355),(597,118207634554904),(598,1008906382558543905),(600,8633760840166997958711),(601,2089335797133173826439968242941962),(602,118761685377159),(606,7896134300738774040720),(609,2072690),(613,122408351372412926619615298),(614,4243161012903638188054),(615,14020088512500382474269),(616,2515266406971510306941989988876316),(617,1135035763589070963),(619,1013429225384730678),(621,37783396492990287043846173),(622,15436898419),(623,8855274904080005603375),(625,626472621544350782355237969982),(626,136904298741917),(631,2040024),(632,13893157009),(634,71334630063943008175906870),(636,7896026203902222459014),(637,7140032177226189398194071995605024),(638,111829918476942290041921591),(639,13872496542212319518776),(640,138550948626577),(641,1135039055814991951),(643,7932780074412939157537),(646,436899747295903776),(647,279253966913945622),(654,194620672491619),(655,194621209362531),(656,194621209395299),(657,4464503913093844582425),(658,4612167953620597448730),(659,8043753311868605218931),(660,544999332492329016),(662,931039717331005828323848421448),(663,1135030265225281660),(664,1666451723256750181),(666,886441239347285044121161228386),(669,11053877419088275192193349978912437587221630205986),(670,3539006),(672,3440702),(674,3407934),(675,1135039062526771324),(680,522480784197009458),(682,3506238),(683,7505115550092362133623752429551632),(684,1621361844068098120),(686,1135039612953878729),(687,16175128752),(688,8560329705974532849870),(690,3473470),(694,3948017612972844769342),(696,940939013525403961419945697309),(697,940939013525403965817992208413),(702,517249969341432039186687935647780430217282),(703,34760417753075723381891134),(714,63140865388219903370051416335550316610),(715,13429788193594314162220),(721,1135044009792274547),(724,138554908508275),(726,927841585306451985),(728,3394610777814538248221),(729,1558330689396105290),(730,4243233078742872473638),(731,1121528814205984994),(732,522480785270915134),(733,9297807598024261525520),(734,138555177099379),(735,770178762158825498),(738,69823768112991732306780275),(742,623987672972052396215984635936),(744,563013732344234046),(745,1117015867252736089),(746,8634040080387332194393),(747,8486322008206566809616),(748,32989308665882),(751,3357663246472329019406),(753,138554908549235),(757,13724918087124272185396),(758,113811198918795),(759,13724936103172250435636),(760,113809789468807),(761,139104932790485),(762,481918149437308975),(765,8855491120847081283680),(766,7708226811039945284971416212938800),(767,279249568330498086),(768,206716307021912),(769,463901001410535438),(770,436899196801892378),(771,8855446057364291846193),(772,32989308600346),(773,8634062595088545005674),(774,9298276025712023183453),(776,9187491977383455948915),(777,34760565381070958293868591),(778,871584749913088801011032358944),(779,517946946456313882),(783,623996742055602896474280017976),(784,29319808829438023770046493),(785,7505115550093174195750185911320626),(789,544992735422562360),(791,14020088505352482938909),(792,7627097172625338603273428251639856),(794,118209782194321),(795,594273484292761436827306098750),(796,8043748803866770071667),(797,414381199000584218),(798,16712081523),(799,4243165518152533000218),(801,1013429227600052344),(802,747786514375157185341655736334),(803,517946396431958042),(805,3800425643785434152982),(806,396364600662540310),(807,132506252230809),(808,7505070978810781986970028349177906),(809,981904029939548275),(810,14020088509751536082989),(811,7505085835300621971024521898885170),(812,481917599077490714),(813,14020088509751939129436),(814,4464634531777159290905),(815,14351864145614343323654),(816,14698127502),(817,14499438098204019736582),(818,1747451634491162658),(819,8276094665860160089353458796740640),(820,14942159955973048975366),(821,15089733908562725388294),(822,8486434604251209580646),(823,3187019),(824,1135039612953796793),(825,16712106200),(826,481918149437284378),(827,3547451),(828,129204361674891),(829,1769969632628015138),(830,3350797),(833,3318037),(834,3186967),(835,32040223946947669726396443),(836,247607957346974727824092749850),(838,896306371543924372040243961903),(839,136904633532432),(840,1040456322922438770),(841,1135030266030194751),(842,1425471),(844,1787984031137497122),(845,1080992560543703119),(846,14499591248083033849922),(847,3187043),(848,3187015),(850,109412398870107956041179215),(851,1135026965079121974),(852,1932092074401251350),(853,14429937839),(854,8486430115490425069607),(856,12987070831177165439005),(857,968354193495605302),(858,3547439),(860,3186995),(861,4612203964823819755546),(863,16980050077),(864,4243030392569445408790),(865,11142297321521979711530),(866,1035947225669820618),(867,1080992567254663265),(869,3547447),(870,579418204780369403677260562474),(871,108202661326189092844003375),(873,9187527987483609186358),(874,4243237584543737692202),(875,9150593986729276547159),(878,14020088512500852293692),(880,1878069771338743868),(881,15705358563),(882,3285347),(883,34760565286481620881547311),(884,12618469225971206258775),(885,14942313105852063088706),(886,124804368777350),(887,80273610948643),(888,8634004047191259602959),(889,80273610948709),(891,127008761372879),(892,14698537099),(896,3514703),(899,13893157003),(901,3383639),(902,104580053358461655569883162),(905,3514711),(910,2332704912893443004169322554933273),(911,1433745),(913,3514715),(915,916177787583101432530488442964),(916,1035908187906162790),(918,1080987068086222902),(919,927841586380546102),(920,819741454247182390),(921,3514721),(923,1080944184179867760),(924,702641815480746012),(928,14698274955),(929,3449191),(930,1612416773058781282),(931,8486511163792654278743),(932,1116972981198831736),(934,9298140877039728304144),(935,13909362977973501091862),(936,136904298946754),(938,1625854444552159266),(940,15101255833),(941,1053922586415644778),(943,2312442310330420007918913458692140),(944,118210050629785),(946,657604719695413264),(947,104579721136910600143331354),(949,827016490425324027076103684110),(950,3449203),(951,896344759624742151614636867626),(955,9298240005718076661856),(958,7158178969948368552070),(959,8855473083357954695207),(960,1040449725315760270),(962,4612122917624927993888),(963,122408203798455938494070850),(967,886401642377635721902182555727),(968,14429937811),(971,14497276099),(972,1135039612953886923),(975,139104932864194),(976,4612231017210124419128),(1001,9298172442926432616593),(1015,837765748294303802),(1028,309521584144435491191459954722),(1041,113643639274792352479641625),(1043,8855274922229799313466),(1046,14429593735),(1047,13355924648408021327914),(1048,1080963971429089297),(1049,8302030247998388715677),(1050,2039983),(1051,123709890879630),(1054,299615645461891783584133873686),(1072,511845826872498371281026572955744370704401),(1082,14429667463),(1113,13892771975),(1118,6125881982250684735367682497757198),(1119,12765561280205473407005),(1159,9150621011627119288416),(1160,9150621011629736509529),(1161,9150666047626010296409),(1162,3449209),(1165,977399330331181209),(1166,4612122915973915475997),(1167,13872496542763753201752),(1171,127006881923177),(1172,1080990364070625377),(1173,14942371661443848749073),(1174,3481959),(1176,1139534415615557660),(1181,127008023109834),(1182,1053921485226066017),(1183,132506721845357),(1184,13892804747),(1186,4612231017211466842174),(1187,9150233641035196211287),(1188,8855419025868775497821),(1190,13892788359),(1191,11437499272096421175334),(1192,11142315338119512449038),(1193,8486484144393913065499),(1194,118203473354823),(1196,846849518089030855946956030024),(1197,16980386011),(1198,15101141145),(1199,16711950489),(1200,14429659278),(1201,14429667481),(1202,2028466291749516073564784185065478),(1204,13892968602),(1205,963850593868234838),(1206,819733752497750062),(1208,96217603448967),(1209,3449143),(1211,16712007896),(1212,3416379),(1213,981864992377716826),(1214,499769),(1215,1134987379708313724),(1216,1008886590141939808),(1217,837749804301860922),(1218,837755852756664378),(1219,138550948855964),(1221,139103321997465),(1223,8634112156672665083962),(1224,12765561280206010277917),(1225,13893197963),(1226,3481903),(1227,8264798949191549976654),(1230,9298167937122211668057),(1231,1008902533395914848),(1232,2039857),(1234,10537255051),(1236,981886983818297482),(1237,3449175),(1239,819735405792378934),(1242,129207314800785),(1244,9298212941231439978587),(1245,9150593984536427307062),(1246,3416445),(1247,113811198787734),(1248,13892796555),(1249,13893066891),(1250,2028466291749516073565333873770506),(1251,14315123807345938333762),(1252,10336018579),(1253,12550611091),(1254,8855473096552094556231),(1255,1080977169931051024),(1256,122106119917489475364864029),(1257,102814740168794),(1259,14430003350),(1260,9150639005139001606187),(1261,1892547),(1262,14698602643),(1263,3416411),(1265,4612231017210392854588),(1268,1896072624640409638),(1269,1135004421198839854),(1274,8264843959346414444571),(1275,123708951339183),(1277,1035945575462789254),(1279,12765583798203610259485),(1281,8486484121853924925523),(1283,15503745190),(1284,13208413754460270542886),(1288,927821796849270862),(1289,8634112177563386011744),(1291,1080987069697146934),(1292,1135030266030686301),(1294,4612122918174683807776),(1295,11745312913),(1296,16174678121),(1297,11585118278274758623261),(1298,9150666050929376960608),(1299,16174751920),(1300,981902926401323098),(1301,1080983767000817754),(1302,1695939),(1303,8523413693231168536719),(1304,8486484158686758821927),(1306,41376927422658410936198717563786805270),(1307,10537320595),(1309,2040049),(1310,1080977172749623354),(1311,113809588076679),(1315,916113412467674390415538610231),(1316,108202698242195238399959087),(1318,13872496542762679066649),(1320,3416435),(1321,13208332681419566997542),(1324,136905372786863),(1325,13651153631026661179442),(1329,8855491110951476633678),(1330,963870386017198219),(1331,1040455773166624934),(1332,7896044216647773003834),(1333,111829881506892948957519927),(1334,9298212975316300472413),(1335,10335928343),(1336,13893189767),(1337,13208332681418425950255),(1338,6937153602761000305435512970862614),(1339,13892763783),(1342,1080987062314328081),(1345,8855446074956612452486),(1346,131955220938849),(1347,8486511180284925698087),(1348,122407096840672632358789126),(1351,13651108582383788974135),(1352,12483674283),(1353,15503999047),(1355,3481963),(1356,12215238719),(1357,11745443982),(1358,11585073225236054728730),(1360,3416427),(1362,14698127495),(1363,1540340479873966102),(1365,1080990369439334479),(1366,11585118260682304167978),(1367,16175136817),(1368,981868841540862042),(1370,104580384913433786791354394),(1372,16175079618),(1373,14020088508102268911676),(1374,11208343687),(1375,12550856851),(1377,1695883),(1378,16712081624),(1381,13893189807),(1383,113813011087535),(1384,1974508),(1385,1013429227600052418),(1386,96768767647783),(1389,16980582641),(1390,13651153627726985224245),(1391,1013431426891710658),(1394,118761685434515),(1395,123709488119965),(1398,1121523864255873177),(1399,123709488201922),(1401,14429569159),(1404,16711950551),(1406,8486340029207381065789),(1408,123709488259223),(1411,188),(1412,10335953035),(1414,8633913996085943459883),(1415,1117016417008984216),(1418,13892968595),(1421,16174669994),(1422,1753174),(1423,846820506821127387566534443087),(1427,2072733),(1428,927843787484307514),(1429,108203104088588605979025455),(1430,1008919575893254223),(1431,499761),(1432,118211593576471),(1434,1080990369440186470),(1435,127007485976711),(1438,12765664862997775466522),(1439,145657470238023674397888280710453490106374),(1440,9150638968851158327395),(1441,4612122917624525439038),(1442,2028466290842674116885172300431366),(1443,1121520016703504534),(1445,74962034905763282190721176),(1446,16980385949),(1447,13356005721448725102666),(1448,136905372786864),(1451,1135039612953886941),(1452,1040449725517127830),(1453,12765709902292852490266),(1454,262466865186225991416331452422),(1455,13892763793),(1456,1135020365459718257),(1457,1932092624492707862),(1459,129206508961931),(1461,1507473),(1462,12617964804669589348377),(1463,8855274888140710928435),(1465,136905372786883),(1466,13892796561),(1467,15101288605),(1468,1414190210337841178),(1470,1558366973212639306),(1472,13892722715),(1473,14497112150),(1475,59487983428382150590640564383324520527),(1476,117570471080877648846643206),(1477,1441849),(1479,241),(1481,1531967),(1483,136904298954967),(1487,1117024658647875663),(1488,136904701657304),(1489,9298280541962477576307),(1490,13893189777),(1491,16711549081),(1493,15503999174),(1494,107212048482320),(1495,1135039612953657449),(1496,4612231018310575874092),(1498,1843289),(1499,1843293),(1500,15101263965),(1501,7302553858654636807934968194465862),(1502,93694961032858202682998803),(1504,1053910490579599466),(1505,12765664863547799822362),(1506,1843413),(1507,1974504),(1508,1040450275608510671),(1509,103367400792108542871592982),(1510,1228827),(1511,1080977172750008378),(1512,1228939),(1513,76171514199766512648683714),(1515,123708951339206),(1516,4746653365566915461945481910894726),(1517,1433657),(1519,15101173917),(1520,127008760471591),(1521,2454431560583041301546289728946210),(1522,16712081583),(1523,963870386151424146),(1524,11437499272096421175318),(1526,1035948325181448397),(1527,886401642303803698614343491631),(1528,120958829699220),(1529,16980517069),(1530,1163291),(1531,221199),(1532,14429839495),(1533,1053962173465329862),(1534,1135039612953886924),(1535,8634112154473641828406),(1536,91277847448039477437923375),(1537,13355827335),(1538,16617114724944771795730637837180223498),(1539,120956816359563),(1540,9150620988537844391975),(1541,8117522241875204046988),(1543,1117015867454570701),(1544,127006881423399),(1545,127000640020519),(1546,842269348727054478),(1547,927825092631789585),(1548,981886983818403975),(1549,1044962122311327951),(1550,222108463186019),(1551,136128068501605072126751663333406916403206),(1552,12175256455500821782571),(1554,13624287371),(1556,121510599188622),(1557,1540153),(1560,6369300612288459218998474782474287),(1561,9150269686871960772624),(1564,123708481487005),(1565,12617908281),(1566,16174743697),(1567,1040449725315375251),(1568,1932087675817869326),(1569,16617195862012337906097615151594356742),(1570,614085966194320428728758779936),(1571,277331515939597768003812868140),(1572,1908920),(1574,11745280135),(1575,1163287),(1576,309519165997517732023196090402),(1577,1261591),(1578,221207),(1583,819734303528837174),(1584,118761685926041),(1586,828759648484114580),(1587,1666456664415027250),(1588,8855491099955487432747),(1589,16175169681),(1591,819733753772818478),(1593,9150404798711757217846),(1596,1080977172481187894),(1597,16174776465),(1598,2535600816102142132265419658395682),(1599,1013431425616593053),(1600,132506252230832),(1602,16175136913),(1603,16174424169),(1604,103375480398456633684475911),(1605,103367400792108542938767439),(1606,1134986279256989775),(1607,981904030141407378),(1609,12550791307),(1610,1247046469598402444111371694857565554346160134192789567782743683227720),(1611,2039984),(1612,16712081553),(1613,262473514573395310948597170186),(1615,11142315338119512449051),(1617,136905572950073),(1620,72543814282106352517783641),(1623,14429692051),(1624,5608458770086332391440),(1627,8633913992245169733770),(1630,12550643854),(1631,13893157039),(1632,842273196279382070),(1633,1253521),(1634,7637771786870221488182),(1637,16175046861),(1638,8855446079355061403737),(1639,66498447057536491931697290),(1641,2150183032896596138257680794451978),(1643,1597518),(1646,15975159617400802197518),(1647,1080992560543703057),(1648,11745304711),(1650,8486470663288824971398),(1652,12349464721),(1653,8265109701964690702432),(1655,8633913992245169840270),(1656,14698094739),(1662,8855364977177434046561),(1663,13893132463),(1664,837748702038319162),(1665,12618009843414642122777),(1666,6936818044912077586578),(1668,102814606057614),(1672,34458149445222360280301602),(1673,1080966171660337169),(1675,1080949682140356636),(1676,1134992874514653275),(1677,1008891537675518010),(1678,15975362285431414972430),(1679,8043618171440365453455),(1680,1080983771161567322),(1681,9150287705671201398812),(1683,8265123232005697019962),(1684,139103322169538),(1685,968374534997622918),(1686,1053921484756230223),(1688,1080992563093913679),(1690,1135026963334570077),(1691,981897974974726161),(1693,8486321976872633163830),(1696,1080987063388069905),(1697,131956429406352),(1699,1135030815786868892),(1700,15100256345),(1702,96768768532615),(1703,1062978720112394410),(1704,1053969318881394863),(1705,128655344214191),(1706,13577348635934797389872),(1708,12765628834750780792858),(1709,13355929156955920621615),(1712,9150422813659485626426),(1713,9150548930945954291766),(1715,8634085150470546735193),(1718,113262784815201),(1721,788210208400785486),(1722,1013431425213636761),(1723,8302030249098034733250),(1724,84122774093878),(1725,10268844167),(1730,136904298823874),(1732,1035907085978312783),(1733,9298194954321929101383),(1734,203417369329699),(1736,12282208403),(1738,1117005966950203505),(1740,7600716163088030679153),(1742,8486466127797655748697),(1743,11745280145),(1744,9150404784419448447030),(1749,1974503),(1750,15503581354),(1752,129208119943343),(1753,702645114417979425),(1757,67707889381477186628796509),(1758,47153494062834282639663137),(1759,1040450275608486038),(1760,2028471242602572963435951522136070),(1761,139103322177693),(1765,2039953),(1766,8634112112688173015079),(1767,747786514375139103323181146126),(1768,4237634337359761803772718864011480146561564706),(1770,12617900177),(1773,9298122867041077305433),(1774,1040455770481934478),(1775,123617129618052973334986786),(1776,113812004118673),(1777,10537345171),(1781,10537279627),(1786,123708078530713),(1787,8043708236831480209423),(1788,12765583798204147130397),(1789,11437733504907179655223),(1791,1433753),(1792,14020538874662478503996),(1793,138550948790428),(1795,70729023424464184121835655),(1797,76170370100764090078830625),(1798,8855139800492855271457),(1801,247607957310063223079140941863),(1802,119310837670039),(1805,1532061),(1810,13892821131),(1811,14698029195),(1814,14698340499),(1816,6862873421734660751393),(1817,91278068826982759924899854),(1819,1080992567254974570),(1824,9150548933144977547322),(1826,8043618171438351753274),(1827,927837190817448070),(1828,8117553796209653702795),(1829,123709756555417),(1832,132506856145071),(1833,8855473062466562695215),(1835,1053921485226065999),(1836,932341339932147846),(1838,118207567044691),(1839,132506252230801),(1841,102814740168732),(1842,1080966725309087856),(1844,932345739924947091),(1845,9150292205975515480184),(1847,1085496167688167622),(1848,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c0998bc509ed 0xaaa09dc075095a 0x216442b80c113c6 0x12e409d83870266) (w 0x1d46c287eb0516 0x214203ac4ad1086 0x211429280c18286 0x212428a82a109ae)) (q (w 0x65c6bc814702d2 0x1f2409988590332 0x12b403a87a9033a 0x10a209dc7eb0516) (w 0x21140788427138a 0xf404980911c8e 0xf6405884d000e 0xe3e25c8d590181))) (q (q (w 0x25346608143006d 0x51c1c7884512da 0x19dc01e8d79032a 0x155429e87130e46) (w 0x135c2368849003a 0x14541bd84d5087e 0x21641c38843043e 0x1ea40ce87c90266)) (q (w 0x1fac14584ad00ea 0x35e409e40378276 0xf40bc8192807b 0x1d601b80af00d2) (w 0x4ee0408087135d 0x5e603a80810079 0x1d40bc80e50275 0x272203ac2a3006e)))) (q (q (q (w 0xe401b813b0e62 0x1cc40cb417980ea 0x5e403a8039006e 0x301c0ea803c8073) (w 0xf615180370916 0x253439889c1135d 0x16b401b8de300eb 0xdc01e8d751096)) (q (w 0xf601c87a91086 0x4e412085171a85 0x5ec01c82f305ea 0x35e40ca803d02fa) (w 0x9044184139806e 0x55c0ca813105ee 0xe43d480370272 0x39403a8845007a))) (q (q (w 0x2c1a01cc037007a 0xd5411f80b70306 0xf6421851318fe 0x1e241f84075806e) (w 0x214c1cf85291012 0x13a420383450176 0x210440584b918fe 0x4cc42c83871086)) (q (w 0x144c42b843f006e 0xbdc164828f192e 0x1b8435740b785ea 0x29428989510972) (w 0x30409988590b0e 0xb74119883f1042 0xdc26b8b070592 0x2dc12088530452))))) (q (q (q (q (w 0x1d628a80750f52 0x154c404850b07e1 0xe7c31585290f12 0x21641c388411016) (w 0xb2442b84190ba6 0x372c58382f7051e 0x212c0d187a9047e 0xdc01c87c900ea)) (q (w 0x289c42940378266 0x1ea411f82f7006e 0x1f2403a884b0346 0x135c28a40378072) (w 0xf601e85148073 0x3c403ac4cd0815 0xe4c06b8159032a 0x9640a985d8816f))) (q (q (w 0x38c34086b90cbe 0x4bc09685e9006a 0xdc420880b0a52 0x17f201ac39f0d16) (w 0x90442988610b56 0xd414782f70452 0x1d740b788411016 0xd61cf87890ef6)) (q (w 0xa3c34180e30259 0xb3416882f3035e 0xf341ea80350592 0x202c42684cd084e) (w 0xe7c345816f006e 0x1cc201ac5550e26 0xd4078819514ee 0x358c00e87c910ae)))) (q (q (q (w 0x216201ac39301ae 0x2dc41f8035169a 0x358c00e803d0f52 0xd45bb8848806b) (w 0x50a01ac84315ce 0x34ec00e40b789ae 0x2d3442988330aba 0xe741dd85131872)) (q (w 0x21441ae85550e02 0x210c42480b7070e 0xd4422803d0f52 0x381c39840bb96ee) (w 0x65c4d28cbd016e 0x1cc03c88210332 0x211401e87a90176 0x139428a8473006a))) (q (q (w 0x136400140359086 0x2de4968564807b 0x234a05dc51f0929 0xf4c2a840c19802) (w 0x3964fa88c081c7 0x4b6402814f1199 0x21a203bc07716b9 0xfc2097c05f0c3a)) (q (w 0x1a7433d82d10b26 0xd24011832f0dea 0x4c605289508047 0x33aa099ce3110c9) (w 0x6743ea4139822a 0x2e2a0bcc7b30fee 0x27744c0417d847e 0x1fe20c1c82d1c4e)))))) (q (q (q (q (q (w 0x36cc3da87d7033a 0x1fb40d087aa8327 0x24ec2de84828483 0x2c342c386d5109e) (w 0xc6418a862510a2 0x18a426b88591042 0x24ec607425986ce 0x57c4d7428b8822)) (q (w 0x2fb42168161096e 0x29c431282e90516 0xc5427083670742 0xa2e26b80431086) (w 0x215c6d08baf06e1 0x18b421f884308ca 0x2c32197c541122a 0x1b141ab83db0c52))) (q (q (w 0x1894428884f065e 0x1d2c296428b8516 0x24541b8834d0dd6 0x14342a083830992) (w 0x14cc20888571b42 0x10fc01b8841109a 0xba442984d71096 0x214c312828b065f)) (q (w 0x2241a089ae8517 0xffc0b083c90f52 0x12e402188430636 0x10fc26b884b0a1a) (w 0x5861c980d7006e 0x1b542ba81ed06c5 0x20fc0b0884f17fe 0x21442c3848f0c52)))) (q (q (q (w 0x19bc2a28aa10c4a 0xe0c26483c3138e 0x35c21f80370a1a 0x213426b884b0726) (w 0x30842ba41619082 0x35c4278bff0daa 0x214c337858710a2 0xd1406c8bd3138e)) (q (w 0x210c420884d062e 0xba442888450c5a 0x2ffc04e853481b3 0x20845fe855b0da6) (w 0x3640b088530516 0x1d0c1c188450c4a 0x18b42a28aa10a82 0x1e14424850d0992))) (q (q (w 0xdc21f84d71096 0x2eec3128bfe81b3 0x1d0c426884f064a 0xec41db801d0a82) (w 0x2d420b0c4d71096 0x17e40b08317848a 0x1e14424884308ca 0xee43d483b710a6)) (q (w 0x3641d886eb0e96 0xe0c2648841109a 0x212c21f80370a1a 0xf3c26840d989ae) (w 0x21344278b1f1916 0x186417481111082 0xe4c1db83b110a6 0x212c021816f087e))))) (q (q (q (q (w 0x74240838309ae 0x44642c884308ca 0x58606c8adb10b1 0x186c00f86e917f5) (w 0x21241f180ea803f 0xf243d4801f0c4a 0x119400e816110a6 0x44442288591086)) (q (w 0x14342a089ab01b2 0xdc21f84d71096 0xf3c1fe85b8803f 0x4461a6832281b3) (w 0xf5c5f1865504ad 0x16e42e3837104d2 0x1bac6d087a10d7a 0x2ffc06c811109a2))) (q (q (w 0x2104405884d109e 0x14341c1804302de 0x135c425843f006e 0x15043b68743122a) (w 0x214442b8545137a 0xa7413782968223 0x1bac368874b0a5a 0x36843d08371069a)) (q (w 0x10fc420884d0992 0x215c1c184d71096 0x95e1e9895882c3 0x211412b86f70039) (w 0x167c63542698a66 0xedc1dc88530f52 0x80c42c86a104d2 0xba4420884d097e)))) (q (q (q (w 0x212c28685411356 0x9a601b843f09ae 0x121a137c61b10b1 0xba460d81610246) (w 0xdc4312854b10a2 0x14cc3c28da11092 0x10fc01b850d108a 0x150448a84d71096)) (q (w 0xa5e06b801f10ae 0x2164191c4e30085 0x212c42b850d0972 0x10fc01b80d709ae) (w 0xa5e06b801f052e 0x215c28684b90645 0xe1c3c28859003e 0x10fc42484d71096))) (q (q (w 0x18940884323806e 0xc8c2478393052e 0x126c3d44111803e 0x7408888450772) (w 0x135c42588431236 0x392435941118086 0x19840ca8aa5085e 0x56c0888487195e)) (q (w 0x10fc286801f0972 0x135c4258043006e 0x17ba00fc3870646 0x5442e485d904e6) (w 0x1dd4342810104aa 0x841a386eb138e 0x13341e980eb0976 0x15043b689ab0a1a))))))) (q (q (q (q (q (q (w 0x42c30e883f08e2 0x303c24285f90246 0x2104426843f003a 0xc5426b884b006e) (w 0x2164410837b0632 0x126c0214021803e 0x40600f84d7069e 0x1ea41e48bf310a5)) (q (w 0x7c26b884b0202 0x1db424b80da8203 0x150424a83c50976 0x21044268bff0a1a) (w 0x16b206dc851006e 0xba458680db0dee 0xdec30c81751042 0x13d206dc5f910b2))) (q (q (w 0xedc429859f0486 0x44600f84d71096 0x2c341348bff0929 0x7c1ab836910a2) (w 0x1b520a8c1751042 0x16142ce8851161a 0x54449d8391109e 0x211464c88530786)) (q (w 0x36c3d4806d0222 0x9bc4248101087e 0x10c276802102ea 0x212c00f882110b2) (w 0x8642c861d09ae 0xd3c091851b02c1 0xd3418687050e4e 0x213442b891506e2)))) (q (q (q (w 0x15043b6884106f6 0x1e146d0850d0992 0x104c01b843f1096 0x36e26b801f181e) (w 0x212406d862510a1 0x10fc1a7810b0f0a 0x7c26b884b006e 0x1cba06dc0211042)) (q (w 0x2124316801f04b2 0x10fc01b80210f0a 0x2ffa080c4d71096 0x1e144248625065e) (w 0x10fc01084d71096 0x213a085c101006e 0x17e4428832f192a 0x15043b6874301b6))) (q (q (w 0x1d2c08585451542 0xec418687050996 0x2084080828b108a 0x132442687851092) (w 0x212c01b843f0a1a 0x7c1bd802109ae 0x166c1c840db9082 0x1ea403680db06d6)) (q (w 0x214c14588450772 0x143442484b90202 0x10c01b843f0f0a 0x208400f84d71096) (w 0x18a40ba40db8042 0x8431680db0d4e 0x1aca06dcbf90043 0x10c06d80c3195e))))) (q (q (q (q (w 0x1cc40cd40db8042 0x30c6708c6f1af2 0x212c02180db090a 0x7c18c831509ae) (w 0x1d6a00fc0210422 0x35cc4bf80218a4a 0x34243138e6313a6 0x1a4c14f4043828e)) (q (w 0x40617586a681b7 0x233c46682950f41 0x1542085c0fb099a 0x13342ee87a104f2) (w 0x1f543f287e307a6 0x3ec5f441118f92 0x5863b6854082a3 0x9444a78ad50561))) (q (q (w 0x21b431088008487 0xee01d813c84b3 0xd6a134ccb10f69 0x183446d426f87a6) (w 0x20e0418ddc84e7 0x65a145c6a90aa9 0xb8409040438086 0x8940e381990086)) (q (w 0x187411980011926 0x70417480828087 0x10e02180971b62 0x14a041c3bb0f59) (w 0x10e02181c78d2a 0x260a14bccf10fdd 0x2f0a14fc16502d2 0x18cc2a842e1898e)))) (q (q (q (w 0x9441e986170c7e 0x2aec4de8544861b 0xc8e2368c60862b 0x90e14782c90485) (w 0xa2a197c3990c05 0x241a1a0c39301ae 0x2b7c6474345933a 0x4844ae85150a26)) (q (w 0x22cc58080d1060e 0x3c41a0434d8002 0x22cc09043418796 0xfaa090c00101a2) (w 0x4e21a7c31906ce 0xd56219834d0e0e 0x35c5148b4312fd 0x46c06883cb0726))) (q (q (w 0xd5c26183550e0e 0x12bc21784330a4e 0x264c1bc43558242 0x12bc1aa831906d3) (w 0x2d0c30c897e8633 0xdbc1b981391452 0x35c090811b0632 0xd3406883cb0726)) (q (w 0xfbc0a140d786ae 0x35c08680d106de 0x4341a783688243 0x12bc09080d101ae) (w 0x35e1288a5a81a3 0x10cc00e831d0681 0x34606883a10002 0x175c54383c90efd)))))) (q (q (q (q (q (w 0x1d6c0da85b48243 0xb0a18cc9af0e52 0x33721a0c1430dc6 0xace2ff853d0566) (w 0x42c01b85cd1095 0x7c2080c1010222 0x51c33a411181f6 0x354c17b41f18592)) (q (w 0x227c0458b2c869b 0x25cc6fd8cee869f 0x212c432805f0a82 0x26c53b43558002) (w 0x230450c83350137 0x18740ac816b1a36 0x51c00082a9057e 0xd544cf88d686d3))) (q (q (w 0x235a1aac369171e 0xd544b48b8f069e 0xd3e5ed8355032e 0xbcc11482c90bf9) (w 0x10a21aac28f05ee 0x128c4b2839501fe 0x1c4c28583b10c76 0x36fa1b4c5550e46)) (q (w 0x2a3a1b5cbc901a2 0x5860b082ff0602 0x50a17fc62710b5 0x14fa17fc2ff02c2) (w 0x216a05bc1b5016e 0xbfc1b7c05f1726 0x209417580b685ff 0xbec6d588850322)))) (q (q (q (w 0x17c0b040b78602 0x2d3c30e889682c3 0x189c4448565152e 0x2dc446830105fa) (w 0x58442d42eb86de 0x130c44b416185d6 0x22242b28a97169e 0xc0417e816105fe)) (q (w 0x2de1b780b7111a 0x21020b0c003172d 0x89205bc0b70002 0xddc49d4237846e) (w 0x13342ed8ca285d7 0x8da17dc5510a1e 0x4544bf41c18382 0x46c2f842378236))) (q (q (w 0x32bc4168e6a85fb 0x14340c5890085ff 0xc061b2818b8f0a 0xd9628684c11a41) (w 0xdbe11d8b771c05 0xdce00081911531 0x209a1bbc6ab0d29 0xaf417b837300be)) (q (w 0x5d215ec69506ee 0x325c1bbc0010466 0x354409743838c3a 0x390414a80fb107a) (w 0xe0c438848b0f96 0x21b40ba801d06ee 0xaf430e883f06e6 0x4be30c800100be))))) (q (q (q (q (w 0x21a43858a9300c9 0x3904411883d0ef6 0x21cc1b9886d10e2 0x743e580fb025e) (w 0xa3c000883f057a 0xa94174805f04ba 0x40c6862504ba 0x338414f425d825e)) (q (w 0x5d40c6825d052e 0xafc097800100be 0x29a4432405f8002 0x4155818c82eb) (w 0x17e0978b9300be 0x3702097c54d06a5 0x177c24f84a50082 0xf4c2268443168a))) (q (q (w 0x1c5a020c05f016e 0x11841ce84a51712 0x20620c6c0b7168a 0x9760d381ad14a6) (w 0x155214bc7471169 0x17c29e42bd80be 0xdce05b8c04857f 0xe7a1bbc05f1685)) (q (w 0x17c287438380be 0x16d413e842a870f 0x2654146427d80be 0x23d42fa82c90aca) (w 0x17c02981650c4a 0x31a4000885304a2 0x21b431282ab00a6 0x6c41d9428d80be)))) (q (q (q (w 0x26fc04e80f1196e 0xa340b28625001a 0x17c155886d04a2 0xe4602f8544871f) (w 0xa341c78e6910a5 0x23fa146c62902ca 0x2f6c287438f89ca 0x9440b2819501e2)) (q (w 0x18a44368e2d10a6 0x65a1cac05f0556 0xba41f24399813e 0xa140d8877f0c4a) (w 0x240ca89dd01e2 0x15044b9828d02ca 0x21b4716885304a2 0xe5402982ab0c52))) (q (q (w 0x144c46b428d80be 0x55414684b91292 0x50c47a43959392 0x4dc2aa87231ab2) (w 0x232445383231172 0x399443680d5028e 0x554400828d0012 0xc8e02f83951392)) (q (w 0xc34304814318d1 0xb4c14681471192 0x17c029805f10da 0x11b40e981c28767) (w 0x240416983b31172 0x441918b151316 0x21b40a3828d1192 0x55440080091cca)))))))) (q (q (q (q (q (q (q (w 0xe5400088531392 0x2d7c3dd41d380be 0xc8e46b88010342 0x12c0f483c519a5) (w 0xcc431d86050a1a 0x1cc04e80530b62 0x238c5af89610f76 0xf1602f88ed0726)) (q (w 0x23221e7c05f0a19 0x39944368147078a 0xe54400828d0012 0x5540e9832311ae) (w 0x22e44e48c3f020a 0x130a191c00110a6 0x2c541d989010c7e 0x39940a388c90646))) (q (q (w 0x554400828d0012 0xe5400088531392 0xa9c0a0432380be 0x18fa0a0c43f0922) (w 0xda41b243b380be 0x238c40e84130282 0x235c40081471192 0x1daa0a0c05f114e)) (q (w 0x50c2aa831d0e02 0xa3406a88c9087a 0x23d21b4c05f114e 0xb4c6ac89010c32) (w 0x17c2aa86170e46 0x1cc0a088b906d2 0x51c08288c90332 0x24732886d0196)))) (q (q (q (w 0x27240aa8801051a 0x235c1ca800110a6 0x50619188a703a6 0x74e4a48e0d0665) (w 0x333412c8abf0031 0x232445c83d311ae 0x1f7c3dd819d051a 0x145a00cc8010282)) (q (w 0x1b2425c8713042a 0x8561e98be90e3a 0x1c8c0928bb90941 0xb2454e86db0e26) (w 0xa3c14a82f311fe 0xf4c429814f042a 0x1bdc1e58c66842b 0x1e7c480425996b2))) (q (q (w 0x20040e98a2311ae 0x4a414a88ff195e 0x9643bf894f050a 0x5043ef801100a6) (w 0x1b2c1cf872b04a2 0x1514528853d0cee 0x17c14688c910a6 0x51c2df8a9a84b3)) (q (w 0x214c12c89bf013a 0x50c08b42598002 0x77c0f38466822f 0xa4419882850a7e) (w 0x14c07c80730efe 0x91c06989bf0336 0x70c0a087df0172 0x214c21e831d11da))))) (q (q (q (q (w 0x1594496853d0d96 0x9641f48b59022e 0x32bc0e940d380be 0x197447f8b4711ae) (w 0x1f7c06983410bb6 0x214c0e1843f0282 0x2d6408b839f0e56 0x17c146825907d2)) (q (w 0x24042b888f481a7 0x6207cc4c30286 0xe045af80f9042a 0x1c8c29e86770f12) (w 0x22e41cf88010aaa 0x414688c901a6 0x28dc02f81410fbe 0xd8434f80ba8033))) (q (q (w 0x8ac47a866501c2 0x6d40d982170286 0xa0414182491c26 0x214c471881d17d2) (w 0x17c29e86cb0d6a 0x68c18040bb816e 0x1afc47f84e511ae 0x1cc05d828f052a)) (q (w 0x1eec58a819700a6 0x23243ef801116ea 0x214c08a88b9051a 0x6407880cd0226) (w 0x74a05dc05f0282 0x14a069c8d7199a 0x26a458a8073077e 0x3405d8801029e)))) (q (q (q (w 0x214c07882a911c6 0xa3446480190226 0x165a00cc05f016e 0x1d5c5ad8609041a) (w 0x1bac5a2815308be 0xc9c1b988f518d2 0xeac0a183cd063e 0x33341ad8d03018e)) (q (w 0x1f7c471881d11ae 0x1c8c38988a70552 0xe042b28a970aaa 0x17c05b82771172) (w 0xc7460889cc8177 0xa5403283530222 0x2ec27288ff089e 0x2e40088a1f00a6))) (q (q (w 0x1dec0aa80190fbe 0x1c4c29e86cb073e 0x22e414688c90aaa 0x2ee02f8141195e) (w 0x7b434f851f105d 0x23d41d78373138e 0x192c18f83cd0286 0x20740638429084e)) (q (w 0x155438988a711c6 0x2dc4648565152e 0x113c1c740f980be 0x2ec3dd8d4101f2) (w 0x4465788b90702 0xa340a087df0172 0x2ee13b8019114e 0x2ee05d8d9110a5)))))) (q (q (q (q (q (w 0x34c0e98e5d1bf1 0x44e40088c911ae 0x144c00184e70c3d 0x10fc56988ff052a) (w 0x35402f8439168e 0x1f7c0088115032a 0x214c14680190282 0x2ed407c41178002)) (q (w 0xefc029808b0f76 0x22e41c089a900e6 0x238c05c800d022e 0x53c00c82a90282) (w 0xa3446480bb1002 0x2dc02f800110a6 0x235c6668364801b 0x1c8c089405380be))) (q (q (w 0x17c1cf85550e56 0x235c7068053022a 0x6405d8801001a 0x21b2006c141051a) (w 0x1d200cc00d0f22 0x22e466680010702 0x50414688c90032 0x6602f800d10da)) (q (w 0x14e02f81b50221 0x11ec006840b10d9 0x3c445c85550e26 0xa3446481950f22) (w 0x64006886d02c6 0x17c10c400d80be 0x1d602f82168033 0xa0a05dc05f0435)))) (q (q (q (w 0x17c13f40f980be 0x45e02f82848227 0x1e820a0c0b703d5 0x17c3c241df80be) (w 0x83602f852283d7 0x150210ac05f0a51 0x17c2b2421780be 0x86e02f856c8433)) (q (w 0x19a2115c0b70f0d 0x2dc3354259816e 0x9fe05b86ea84ef 0x198a140c0b70cbd) (w 0x2dc2be4283816e 0xa3605b8c50850b 0x31f2148c05f0afd 0x2dc1854323816e))) (q (q (w 0xd9605b88088617 0x12ca1b4c05f1469 0x17c2da4381816e 0xe5605b8c46871f) (w 0x278a1cfc05f0ba1 0x17c2ef43c580be 0x38605b80e087ab 0x17fa1edc05f1439)) (q (w 0x2dc2ca43e380be 0xfae02f860487d3 0x106a1f6c0b71511 0x17c0dd43ef80be) (w 0xdfe05b837e8377 0x24aa1fec05f0c55 0x17c48e43ff816e 0x106602f8636880f))))) (q (q (q (q (w 0x22f220dc05f0c75 0x17c4a2442b80be 0x10be02f864a885b 0x125205ec0b70179) (w 0x17c326443380be 0x71602f81c48887 0x1972081c05f0205 0x17c5de444d80be)) (q (w 0x119e05b866688c3 0x1a22238c05f1889 0x17c19a4473816e 0x17c05b8046866b) (w 0x2dc02f8016808f 0x7fe02f81fe802f 0xefe05b805f077d 0x76223dc05f0a75))) (q (q (w 0x17c13841d980be 0x80e05b820284e3 0xa72135c05f04d5 0x17c18c429d80be) (w 0xace02f82b28633 0xb2a240c05f09b5 0x17c23442cb80be 0xa2e02f828a88d3)) (q (w 0x1332241c05f0d81 0x17c202448580be 0x4de02f8136880b 0x1b5218ac05f0629) (w 0x17c211448780be 0x125602f86cc8847 0x1b9a056c05f0159 0x2dc011449b80be)))) (q (q (q (w 0x2de02f810a8047 0x362085c05f0619 0x17c08840d980be 0xbee02f82fa8223) (w 0xc020c5c05f0315 0x17c071430180be 0x38e000826280bf 0x331208fc001023d)) (q (w 0xa240e542639166 0xa261cb88b08397 0x219212ac2550cb1 0x1ddc46e87f90c5e) (w 0xe5e38982bc861b 0x1ee42eb838f0f6d 0x216416986088943 0x129658687eb107e))) (q (q (w 0xe1c15e85c316c5 0x12b614a80fb089a 0x84411c8c8d13d5 0x61c02e8acb115a) (w 0xb445bc83f080bb 0x1edc0d187da830f 0x7be0f78764895f 0x12ce45582950fa1)) (q (w 0xb241f881db127d 0x19920edc2f705ea 0x9140ed44bb8502 0xe0c3c483b90f46) (w 0x1f5425f83b70fbe 0x2af472c41db8fca 0xc0c3768baa8993 0x442144cb8026))))))) (q (q (q (q (q (q (w 0x13466278bca899b 0x18a43ad8e7112f5 0xcc426644d58c4e 0x7da0dfc1bf00e6) (w 0x2a5c0df8a1109aa 0x71c00981dd0432 0x7f20dfc4cb0e52 0x6fe0df81430816)) (q (w 0x2d120fbccd70025 0x50c0fd41fd8882 0x13444b544cd8816 0xaf438980731a56) (w 0x26bc5fa864689a3 0x222c0f9898309a2 0x133410c8a971ce2 0x132c39481f703ba))) (q (q (w 0x4c0df897b00e6 0x1336355896a83e7 0x1346314862503f5 0x310415e41f383e6) (w 0xd7426684d5864a 0x7cc0fb84cb0e52 0x25ec0df86270eb6 0xb2410e41f389a2)) (q (w 0x9440a382b1032e 0x50c0fbc1dd0c8e 0x260c15f867703f6 0x6fc0f98001135e) (w 0x1f7c4e6806483e7 0x150c2a583fc83f7 0xac65b78852843b 0x380a265c01103e5)))) (q (q (q (w 0x13466d984cd848a 0x1efc619845b07f9 0x116c14a83fc89af 0x2f1c2a584d705fe) (w 0x401b81a309a2 0x286420c44d18816 0x33f220cc5051a46 0x32bc5428deb105a)) (q (w 0x25fc25f897a89af 0x32bc3a68deb105a 0x134426b841889b3 0x106626182ab033e) (w 0x1efc2dd845b0899 0x135e2ee844c89a3 0x37ac17f897f08b6 0x32bc59384d1105a))) (q (q (w 0x10640d18001006e 0x8040f384ba89a3 0x51c0e386170c8e 0x3cc0cc81950116) (w 0x1fb45f480f101ee 0x201c36585e10c3a 0xa540ef82bf042a 0x348c3f387fb100a)) (q (w 0x67c20c84d11b66 0x3e2100c001006e 0xafc3fe86cb036a 0xae461281c70f02) (w 0xa5407881150e72 0x2014046882d16be 0x401b819f1b66 0x91c1a042b98402))))) (q (q (q (q (w 0x8541c386f70bb6 0x34422d82950906 0xbfc4c186ed01e2 0x32bc6f0882d16be) (w 0x141c53b42159c4a 0x389410a82ff8eca 0x401b81a3195e 0x71a100c2010572)) (q (w 0x25f41c342b999d2 0xbfa1a0c2510c2e 0x372c6d98caf1c4a 0x80217fc2010346) (w 0x82407044199b96 0xfc407c80750366 0x1ad43658153055e 0xafc1c383bf0f12))) (q (q (w 0xaac4bd84d90706 0x8fc17b828f0906 0x2ac16482e312fe 0x287c0788073038e) (w 0x37ac3798195032e 0x141a0a9c82d195e 0x273a11fc199134a 0x80420c82ff1476)) (q (w 0x76c3e842018346 0x14141968db283b7 0x389404c81ee85ff 0x96c3d1823f182e) (w 0x80610082ff195e 0xfe211fc0dd0fad 0x29dc4c042ff995e 0xcb66578e250272)))) (q (q (q (w 0xbfc3da8b8f14f9 0xfe6100832d113e 0x260220cc5bd11b5 0xaa43c88d1b1612) (w 0x1443da44d1905a 0x8fc1fc87f9033a 0x130c08e44db8402 0x186446e44e18286)) (q (w 0x105c30b88d505a6 0x2d7c04581c709c2 0x39426d81390332 0x1ed40c184d110ca) (w 0xdc1fc87f9033a 0x4e6100823f0002 0x60e43884d710e5 0x5b40088d290a01))) (q (q (w 0x105c312875a87f3 0xdc4ee829f0556 0x3cc14044d7828e 0x191c1a081e701ee) (w 0x10fc22686428503 0xf416185170bb6 0xc1434b8ba50502 0x1bbc37680e3060e)) (q (w 0x2b9c5ef8985034a 0x135c1fc816f195e 0x8fc0008037028e 0x20b405081390402) (w 0x6960018512807b 0x5f41c34281811a 0x260c078828104a2 0x18421fcc115105a)))))) (q (q (q (q (q (w 0xa54179874908d6 0xaac1288387051e 0x3c408a898307f2 0xdc01e8195032e) (w 0x4e4100823f0002 0x4132403d905a 0x16142db42658f22 0xfc439487370e92)) (q (w 0x1e2402383150dba 0x1ce41c1875b098e 0xa0416482dd0c4e 0x25fc5088265058e) (w 0x65c30e8073011a 0x25ec37686ef0de6 0x1e4410881bf0c52 0x189c01041bf905a))) (q (q (w 0x18744bf87d31422 0x51c3c8862912f6 0x20b40df8e6302b2 0x860288139007a) (w 0xf63d5819d0fd9 0x144c00182a10a29 0x664078803d0682 0x51c0ab805502d2)) (q (w 0x80411f8001006e 0x4e2028c1390042 0x1440cb809302ee 0x30cc3a887b282d3) (w 0x9441a08387029e 0x5bc0ce803d02d2 0x80411f8001006e 0x654078800f0042)))) (q (q (q (w 0x20120bbc13900a2 0x9441c3829515f2 0x6fe0008037007a 0x99623188331815) (w 0xa0621581b51ca5 0x5a40df82650a29 0x84100823f02ee 0x4e40ca80f1001e)) (q (w 0x13e0288197009e 0x1463dd819d1001 0x1efc61981bb0f6d 0xe2421f846b1276) (w 0x5a657785130a2a 0x1ff40bbc2950375 0x10fc235893b100a 0x2bbc28985150712))) (q (q (w 0x2ae40288169033a 0x80411f8001006e 0x2c1a0b4c0210272 0x3b404f41bf85ca) (w 0x14546bb89a90006 0x84409c81690a26 0x1fc2027c04f0042 0x13c0b4c7ad033a)) (q (w 0x13e0108201047e 0xa8659381df1131 0xa8416184c30bed 0x10fc2358643052a) (w 0xc1c18983110f2e 0x8fc00080370612 0x4e465780e30402 0x4e40278ae701c7))))) (q (q (q (q (w 0x1f040ce8806809f 0xf1426381fe8543 0x5e420582c38bf2 0xb7c15080510592) (w 0x840278b0705ba 0xa8216fc201047e 0xb1c16482dd078a 0x12e402b8387048e)) (q (w 0x144c001819701e2 0x270c0b38e471a52 0x18a41088007001e 0x15e0008037052a) (w 0x77a123c8750731 0xb421b8307887e 0xb6108809f031e 0x46c3b2819d1cc5))) (q (q (w 0x1004150802d0332 0x1e44108824702b2 0xb60008037052a 0x63e1c98cd71571) (w 0x34a4289802d0005 0x63c123815902d2 0x80411f82df00ae 0x13c31480210422)) (q (w 0x6743df402d8272 0x8fc57c804f900a 0xb409c80210402 0x2e0a010c13915ce) (w 0x8418880578c86 0x8609c8413005a 0xb6188841300ad 0x88a02bc0e302d1)))) (q (q (q (w 0x2c0f982390116 0x15c071c00f0022 0x71c3558201047e 0x145409c40578042) (w 0x5e413081fe82d3 0xa846bb80510006 0xf469485130322 0x2b9c235804f0d56)) (q (w 0x80411f8001006e 0x15c0b48ad313ee 0x13e09c8021038e 0x5a63dc819d0ffd) (w 0x37545738d2905c9 0x71c3558057009e 0x3752010c1390042 0x2002027cae705ca))) (q (q (w 0x2fa202bc80703fe 0xea09cc1df1662 0xbba01dc10f0546 0x43e151813d03aa) (w 0x23544328d1d057d 0x180c597861682f3 0x1bdc30e87291306 0x31920cec1c70dda)) (q (w 0x756065848b0546 0x154039894d0339 0x6764b1814712c2 0x27c15186bf0655) (w 0x15408681d5033a 0x401b896312c2 0x846ff84c30042 0x196430c875a833b))))))))) (q (q (q (q (q (q (q (q (w 0x7544c184c304a2 0x367c4168479038e 0x4340008037033a 0x258c0a3896100aa) (w 0x50c3ad419d8042 0x7fe15e87231ab2 0x75602a81d50025 0x25844eb882d12c6)) (q (w 0x2a1c0e24201821a 0x3bc0bd82f2838b 0x258c004803b0546 0x2582002c10d000a) (w 0x4344eb896303aa 0x43a002c021000a 0x1e446f180cb05ca 0x258402a810d0026))) (q (q (w 0x67408689d712c6 0xc1c25a40098042 0x1aec402403b851e 0x261c0a3803b10e2) (w 0x156236813e8077 0x29dc416819d0a5d 0x2584004802500aa 0x1560108963021a)) (q (w 0xea065c0ed12c1 0x5ac0ad8987054e 0x154065896112c6 0x840ce80050012) (w 0xff2002c001006e 0x194c21e40099442 0x57c25b40218876 0x10fc1b5403b87ce)))) (q (q (q (w 0x55c035826480ab 0x3439b406b88da 0x51c16486168197 0x65c16e80aa821f) (w 0x2ae3c8876102b2 0x18d44d780a102a5 0x4344168caf1306 0x51c0ff41539bd6)) (q (w 0x37ac657815b12f6 0x372c10a415f905a 0x130c26c815f1422 0x18d44d780a10682) (w 0x3c44168caf1306 0x56c0a38deb0956 0x82c033415382a6 0x79c1af804d0c12))) (q (q (w 0x3dc079867d04ee 0x5e15e83ab002e 0xefc00b820104b5 0x26bc050816f000a) (w 0x37ac37786f30c6a 0x25ec0e3882d195e 0x56c039808b1422 0x6540cc8b5f028e)) (q (w 0x32bc6f5898302a6 0x2ac17f8017905a 0x11ec4f48216809b 0x142c10383f080cf) (w 0xd9413f847f035e 0xdc41e185e7077a 0x26f43ae877b0526 0x11241c8838307fa))))) (q (q (q (q (w 0x54e11c893c8157 0x10520afcaa50c15 0x30f434d416f8052 0x5545ba88a502f7) (w 0xbb42af869a833b 0x6740ca80c9030a 0x2dd4452842f11d6 0x3ec2828d6702aa)) (q (w 0x4428800500e2 0x65a0c2ccc30fba 0x6620b7c19502de 0x1d6c04380af004e) (w 0x9e0c2816f02ae 0x23d41db83a31149 0x1c4c681831d187a 0x1c40008851057a))) (q (q (w 0x1b40af8379000a 0x9c034875b010e 0x8a034ccc30fba 0x29b41248537076e) (w 0x21ac1fe88f511f6 0x56447c8c7b0986 0xa941c380f902fe 0xf34034828f02de)) (q (w 0x206c0af88c7090a 0x3ec2828d6711c2 0xafc3658391137a 0xaf4389835b1a06) (w 0x4428800500e2 0x8e0138cc30fba 0x9e0d8892707f9 0xa3c15280f911f2)))) (q (q (q (w 0xafc365885101f6 0x10bc475817b0002 0x8c0aa8b75114a 0xaf43898d03063a) (w 0x330c3ee8d6701f6 0x442880710a0a 0x57466f4023800a 0x1ee40d187dd00d3)) (q (w 0x330c3ee40238046 0x1ffc0d087b9033e 0x1a43dc40238046 0x8e41a640699986) (w 0x23d41e487b900db 0x2be3148e510c52 0x7ac5e082950011 0x1f7400088510046))) (q (q (w 0x8ec47a88c700d2 0x37543dc83c911ea 0x23ec26087ff05c6 0x231c01181eb079e) (w 0x2f9447c4009815e 0x1f7422d86c7015f 0x25da0abc00900d2 0x54c112415f83a2)) (q (w 0x23d40ab809d02be 0x10fc22d88f9015e 0x2603487dd0012 0x2be37b82e90d21) (w 0x130c4a7828f05e1 0x23ac0da861d10d6 0x71c15f86cb10a2 0x54e00080af0012)))))) (q (q (q (q (q (w 0x10d4147831d0581 0x34607880d101f2 0xf2c20d868706ed 0x114c22c80d10872) (w 0x23ec53681eb087e 0x85c365874302a6 0x8c47088c7057e 0x6d41c980690fba)) (q (w 0x240e380af11d6 0x1d6a0a9c00110a2 0x10e421d83e70672 0x1d0c06841578df2) (w 0x55c15f82170d96 0x29c401d875a82af 0x11a41e787ff0972 0x55c21f846506ce))) (q (q (w 0x1a43ee80231116 0x71c05788eb036a 0x1be400088510012 0x186c47d403b82a6) (w 0xee0a9803b015f 0x23d456d85670f31 0xe8427887b90792 0xaf43898d03063a)) (q (w 0x445b87dd10a2 0x23d201dc0690076 0xedc47587b9062e 0x359c07d842f0772) (w 0x44288505116e 0xec45280690fba 0xedc2338bc082a7 0x3dc079812904ee)))) (q (q (q (w 0x1ec128894f022e 0x206c47582ab036a 0x4428802311c2 0x22942fc80690fba) (w 0xe0c395862910d6 0x71c01d82bf0d96 0xba415540098012 0x2294004869b0822)) (q (w 0x2b1447a40098076 0x8c1e783b7087e 0x231c260803b114a 0x13469640098012) (w 0x22940a980090ffe 0x23ea004c5050076 0x116c0118b2703d6 0x1a43ee800911f2))) (q (q (w 0xaec526403b8ffe 0x2c9c47d83830ef6 0x4428803b118e 0x1a43ee800911f2) (w 0x13041e7403b8ffe 0x23e422d8023118e 0x1a43ee803b0012 0x4a420380ae8253)) (q (w 0x2447c845b0046 0x2603487dd0076 0x21144248291109d 0x1a60c881c68077) (w 0xd1c12b86a10405 0xaf41e7871301d6 0x4a62428a74815f 0xec10b80fb1356))))) (q (q (q (q (w 0x54e52c81c68077 0x1cec13f83ed07d5 0xe445288a6b0a3a 0x57e0f5887282af) (w 0x195a0b7c863050e 0x5ee1c88a510562 0x2ee0d481a70175 0x22aa055c54d0155)) (q (w 0x4ac45541858436 0x9dc39e4191876e 0x1804473419d8a42 0x16617580588353) (w 0x2fea02ac0551639 0xa1c07441d1894e 0xdac14341d590ca 0x64447f41ff887e))) (q (q (w 0xb2433a41918256 0x80e15781168403 0x21ca103c2d11ba1 0x21c4435886d053a) (w 0x85619a88c08417 0x7ac1d8845107d1 0x218c42f85dd097e 0x1e24433887110e6)) (q (w 0x115c1f442238706 0x1e2425f81eb08a2 0x16342bb42478706 0x8242bb425783ca) (w 0x37d43ed41e583ca 0x2ed41fe42098ffa 0x9861be82da84b7 0x996199834b07d1)))) (q (q (q (w 0x233213bc20911a5 0x1fca13fc8f11796 0x3482150c8a50ae2 0xd3c0e342af81d2) (w 0x23742fd8d5a8563 0x11f456f42bb90ca 0xb6e25888f88583 0x2332030c0611155)) (q (w 0xb7e2e388cf0bba 0x177414a874f1499 0xbae46687d5119e 0xa82176cdf51695) (w 0xa864de89df12f2 0x5e2177c2e90821 0x77a0bcc9510046 0x1d743c4858706aa))) (q (q (w 0x256c21f838310e6 0x21b4312851510d6 0x12b43e542f190e2 0x8e01188d485ff) (w 0x3e2004c00911a9 0x30040da82291876 0x6760d6819c860f 0x10e42f984030ce5)) (q (w 0x1dfc1db86ac835b 0x6d410183308627 0x1405580708407 0x93416685f48157) (w 0x2d605a83a4859b 0x6b218bc0ab10e5 0xa5407c41ad81a2 0x12cc030812e8657))))))) (q (q (q (q (q (q (w 0x18645388a31156 0x217a097c29506a5 0xcd643488631796 0x4444384339872e) (w 0x380a1a3c1b50f96 0x5dc43843538476 0x5de434886d0f96 0xa8644e82a11159)) (q (w 0x144c17b84eb0ce1 0x2b9c176435b848a 0xa0c33f42ed89ca 0x1240c0407f80fe) (w 0x6bc35b82590462 0xae20c0caad0cf6 0x23c11c8225039e 0x79c323408f8422))) (q (q (w 0x6d40be80f8839f 0x71c5af80f110d2 0x2d4439408f811e 0x1c8c43288630c32) (w 0x2344da8b81057a 0x3e44598420816b 0x5f607886bf051e 0x28c455881110fa9)) (q (w 0xd040a14225919a 0x2d7c0788b81016a 0x7544b08470816b 0x21944318873097e) (w 0x218c0ff815e8463 0x354c15c415f90ca 0x25044c14283838e 0x3e40da88690112)))) (q (q (q (w 0xafc3658b6b051e 0x2dd406680f10506 0x2de408342b996be 0x10cc2bc852b0a3e) (w 0xf8c00d807f008a 0xbd4183822912a2 0x6ac124824f0592 0x105c0f486590cea)) (q (w 0xa0c5af80f10572 0x19dc36586b50726 0x2841c88aa1057e 0x6e05a80091702) (w 0x1ccc1e7812b00a9 0x13246774055857a 0x1fe4b4809d162a 0xa7c05ac8b314ed))) (q (q (w 0x2e3c30380c08357 0x10445f640c190ca 0x12e43f6800d199e 0x60c1e784070792) (w 0x277406487cb14d2 0x65c04c898319e2 0x1eac43981ab032a 0xbca0d5c2e90df2)) (q (w 0x51c164819506da 0x52612884170292 0x1b2c0a481ab10c9 0x71c00482bf0cee) (w 0xaac37c862500fe 0x21ca0d5c01b0c36 0x17b215cc8630ece 0x186402dc07f00b6))))) (q (q (q (q (w 0x3c41a088650572 0x25a404e81470332 0x91a15cc2bd0e46 0x2b944c142478bba) (w 0xafc365827501a2 0xdda068c2170e86 0x2c741a183d306ae 0x91c4388ba301a2)) (q (w 0x6d4249886d087e 0x21cc43483c901d2 0x1ccc43388630f56 0x3462b581c7057a) (w 0x1774526815d0fa9 0xc1e46688cf1456 0x3c4179810f0329 0x9444a78117051e))) (q (q (w 0xf742d38246821f 0x1dec00083071812 0x6d446f88f30706 0x45e15f86cb021e) (w 0x43c08b8a3b07b9 0xafc365800101a2 0x57a068c56b038e 0x378c4bd41178b7a)) (q (w 0xc1e71287d5129a 0x1542ee8d35149a 0xe0c3bd88cd119e 0x2c741a280ae8687) (w 0x8dc010434591d2 0x38941a28337195e 0x14cc1c98d35097e 0x2c742208156866f)))) (q (q (q (w 0x10fc1a588e706d6 0xd0c19b83cf00aa 0x69c0d985bd0a66 0x1b2c0688117021e) (w 0x15ac15c81c7057e 0x15600d81ab0c32 0x42c53583ed1839 0x6cc3fc832d163a)) (q (w 0x23740878573036a 0x15443288171182 0xaf4391856b0c32 0x1e2415f86770d96) (w 0x71c10b876d0706 0x21b202ac1ab0572 0x21a4438841f1cde 0x34456d8d1281a3))) (q (q (w 0x21a45398537063a 0x1d0c000898f00c6 0x71c0a487ab042e 0x34615f86cb0cee) (w 0xb8c58e82f914cd 0x219c1c98405015e 0x45e299886310ca 0x45c21f8ba103fd)) (q (w 0x52443282e901a2 0x19dc15c81c70012 0xe82068c2bf0d96 0x29cc2a5831d0f32) (w 0x45e4c7806310d2 0x21b408b841102bd 0x21943d580d10792 0x15400482e90292)))))) (q (q (q (q (q (w 0x1b2c00082b9038e 0x85c3a182bf0cee 0x19a02ac1ab0036 0x243c6aa86c3040a) (w 0xafc35a88d70c0e 0x23440e383830eba 0x19e46d88d3102e 0x28ac0c589470921)) (q (w 0x218c0ea887281a3 0x14c1838d3482af 0x75646288cd0256 0x38946f1894d12fd) (w 0x14c0f58d350fca 0xaf439984490256 0x50a0ffc2bf0d96 0x16c4b4420580aa))) (q (q (w 0x1cc140864480b7 0xae602a84c28503 0x8060a38201160d 0x10ac03981970462) (w 0xaf4399800107ba 0x71c00482bf0d6a 0x10fc0e1898285f3 0x21cc11880e90126)) (q (w 0x3002118c27510c6 0x19b44b141e183c2 0x3a421f89110386 0x8c40f088f3118a) (w 0xaf4399827505f2 0x71c00482bf0d6a 0x29c3df41e180b6 0x1ad40ff8c010662)))) (q (q (q (w 0x3a2053c1e9057e 0x29c47988f10892 0x78458e815703aa 0xafc36582bd0e66) (w 0x29e02d81c70012 0x3060e380c10011 0x24a2074c119074d 0x3a427741199476)) (q (w 0x71c21580730332 0x4640da8a3b01d3 0x16c0e380c1014e 0x1bda053c2bf0d6a) (w 0x7c417a41198d22 0xf8c0398229032e 0x7a415f86b50846 0x2c746d580d082af))) (q (q (w 0x15410280a70232 0x34615c801b0356 0xb44051c0a3041d 0x181c0f48dd112a2) (w 0x236c2fd81c711ae 0x23741a78b8f0f6a 0x8640af80d1102e 0xe0c3c482bf0d6a)) (q (w 0x14cc00483911542 0x15410282b9014e 0x2fa068c01b0356 0x28ac0c58301087e) (w 0x2fe08c8a3b163a 0x55c28c8be108fd 0x71c46b82bb0c0e 0x23741a78b8f0bf6))))) (q (q (q (q (w 0x29c06880bf10ca 0x15410280090572 0x2a841c1875d0356 0x396200dc01b0722) (w 0x29e58a805583ea 0x15658a8b3700a9 0x29c11d8d4d0331 0x2740e040bf813a)) (q (w 0x5945ba872c81a3 0x29c44d7415f8002 0xd5c37c800102be 0x2c341c88aa10af2) (w 0x161c37c807f038e 0x24429861b10b2 0x373a0afc0010c4a 0x1240228675165e))) (q (q (w 0x1a642c586fb06c6 0xb3424382570af6 0x1ad4405884d17fe 0x213c1c88aa1057e) (w 0x186c42c82ab0002 0x71c586848f0726 0x189441f86f900fe 0xc7419040458002)) (q (w 0x5940ca80f10886 0x2c744dd8475135e 0xaac177801f06d6 0x55c0af81b1008a) (w 0x189403f8009038e 0x400d883f0df2 0x2d7c1318b74808b 0xada024c0010e5a)))) (q (q (q (w 0x19dc126849b093a 0xfb412a415f857e 0x26ea0b2c1af0702 0xdac58e80af1742) (w 0x21341c9801f05d2 0x2be29980011096 0x21641238a3b10ad 0x169c424884d0c32)) (q (w 0x50c0c5c0010ad6 0x6ae00080491096 0x5940f28c9f16f1 0x19dc550836102be) (w 0xe4421981b70d6a 0x2ffc2438157057e 0x4427880b109a 0x9d40e186b282bf))) (q (q (w 0x6be51d89ba82cb 0x10fc3f58e2502ca 0x130c42c81eb0ae2 0xe0c39186770f12) (w 0x12442582bd057e 0x16c0e38b0d02be 0x20fc42481ab0012 0x57e00d80450002)) (q (w 0x156c1c28aed0f91 0x12fc18589bb0896 0xe4c2b5861910b2 0x124424884b1016) (w 0xdac58e8533008a 0x57c000801b003e 0x40af8849015e 0xf3a057c01b008a)))))))) (q (q (q (q (q (w 0x216425f884b035e 0x57c05784c30232 0x212c02288490092 0x43a00dc0010036) (w 0x1ca44c18045836a 0x2be0768af28093 0x4540ca80d519c9 0xafc36580af0092)) (q (w 0x34d41dc84d881db 0x3b40e3415f87ea 0x218c518810e81db 0x59615f86cb0002) (w 0x6ae0d882351a85 0x28f415f86cb021e 0xc4c08741af8036 0x451e82bf0d96))) (q (q (w 0x6dc0d781c6836f 0x2fe44c041af8036 0x7140e341b783ea 0x1fe40268caf036e) (w 0x430c88dd0ae6 0x19dc35a82bd0e46 0x23041c18789057e 0xd2c0c641c1913e)) (q (w 0x3fc07d80fd0082 0x2f2c192829107f6 0x70458e83d309fa 0x230446b88d3113e) (w 0x6bc4688865102e 0x1c0438987230eda 0x189400d82bd042e 0xbd412182228083)))) (q (q (q (w 0x15ac11d8be505ee 0x19dc36586190b4e 0x6d44a941af857e 0x103c0878341002e) (w 0x1b2c15e87330446 0x43451d81c7057e 0x6bc0768bd101e2 0x70630c85a70ad6)) (q (w 0x2a1c65781b7038d 0x19dc2b9810f0ff2 0xafc3c487230d96 0x230446e84a9057a) (w 0x186400081c110ca 0x302412388f2836f 0x40b7810f036a 0x1db429882bf0d96))) (q (q (w 0x7f20e0c165042e 0x7ac1bb80ff01fa 0x217c43983350762 0xf4c6c682bd0e26) (w 0x1a3a0e1c2170eda 0x43c0da86ad0772 0x14c40b281c10386 0x6bc365876d038e)) (q (w 0x15ac00082bf042e 0x18640db8b1d0b4e 0x42c62a828a835f 0x227c46e83d3064a) (w 0x6bc43288c111a6 0x10430c81b7163a 0x3462020c01b0c4a 0x103c1758615009a))))) (q (q (q (q (w 0x34820d7c0f1021a 0x57c1e7843f0e1a 0x1ccc0d78195028e 0x186451e82bd0e46) (w 0x140a0d7c6250036 0xfd41398449055e 0x12a439541918322 0x6bc58e816f0322)) (q (w 0x16f400d86250c32 0x4e20b7c0410c32 0x2c7428e873d1bbe 0x17c2e382d10796) (w 0x14cc2ee81d914b6 0x1db415f86cb04a2 0x237420c8139842e 0x234443288171182))) (q (q (w 0x1042b5861902de 0x1144132416f8c4a 0x230c46688cf0bba 0x1bcc123897e835f) (w 0x51c38641b78e92 0x6bc0db8115032a 0x1c8c0af83cf087e 0xe0c3c482bd0e66)) (q (w 0x103c1478c3c82bf 0x2f44078810d070e 0xaf439980af02be 0x15ac2d3822304a2) (w 0x29ac16f415f8c32 0x300c2a441af84a2 0x14640dbca2f07ca 0x6c40af8b1d035e)))) (q (q (q (w 0x88c365876d021e 0x169c2b582bf042e 0x5bc312801b0c32 0x4e446d415f8082) (w 0x219440b88c111ba 0x186451d815f11a2 0x1042b5862502de 0x17940f684ba8083)) (q (w 0x186c456876f04ae 0x19442e385cb07ae 0x944087851b0372 0x217c45188a11022) (w 0x85c3b682bf0d96 0x57e58e83911542 0x52408781ab038d 0xafc33b86cb0012))) (q (q (w 0x106020801b091a 0x1020b7ce51038d 0x6ae0a18041971e 0x130a0dcc2290565) (w 0x10415541c18082 0xa8400b8d428387 0x2d6a00bc39110be 0x7ac1ae891305b2)) (w 0x5c1db89011192 0x1c8c3998191163a 0xbc009057a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,995415378846400626),(2,1761313),(4,15705309290),(6,16107331696),(11,41875712499088504893288292078276321312),(12,1360113478899384334),(13,1008920129005109280),(14,14362787926),(15,119309226369078),(16,8043748798918967836787),(17,128657893703713),(19,8523287541306391724071),(21,123709756604610),(22,123709488128120),(26,123707273224246),(27,12214255649),(28,123707272880182),(29,569518312129322200471960215577),(30,6862891436130552782873),(31,4649849668905177246855952763819621033412083729),(32,8265015145611888353312),(33,1040449174217056302),(34,11437499296285878313007),(35,2332742054721878788405404268511246),(36,6288116485770526789270304882876463),(38,123159732002961),(39,76170628638935392300949649),(40,8855139796094808236057),(41,93696215596118192817561625),(42,129208120107183),(43,9298276037809067155484),(44,8671010169866900070594),(45,128656753508527),(46,1135003323767808124),(47,522480784801194034),(48,7626800101776549234997265286414391),(49,7261682063565781206096727329161263),(50,12618117929805699014681),(51,2765619113909889939889562432744493955433291814),(52,1974318),(53,68010084208637513869533323),(54,128655344132241),(55,136905574064281),(56,14362001441),(58,1360113478899417102),(59,17613853160288775210911162728781570058),(61,3800385095994014294027),(63,1053956124741853322),(65,107212048310351),(66,129206508986507),(68,127007485730951),(71,93700237454755054611808311),(74,113812004266123),(77,13892968583),(81,1052281676603528315021062971407),(83,129206509232262),(85,2535600816101920748825683094159393),(86,65894058065284569856688170),(87,119861196939379),(88,6493952051612128206984),(90,1695879),(91,623996741243946144036853047321),(93,166029410197518),(94,297135835857889432578000748568),(95,132506923425967),(96,6125867125762689632952119970234423),(97,11745337483),(98,282280555386464868729455443995),(99,12618090910408166268950),(101,131950657454192),(103,873796744135131270),(104,132506654990511),(105,871582331471207838678326116464),(107,111830250545370408382062647),(108,517967839459205205),(109,623994323983093688972834766890),(110,123709487775768),(111,126034796605192810220724249),(112,30225322453892447099502598),(113,13087662225),(114,8265123215508995792923),(115,127008761127078),(116,50183407755153832971918888444972105766),(117,12618090910408166268998),(118,4665494015684376323917607754162231),(122,2039869),(124,1396146674501730326),(128,41875712459469586383053874963440918575),(129,70730646958599258543751206),(131,1598832846787936290),(133,37783175023969513712836634),(135,1396179110363324454),(136,11437526309087280939033),(137,1396146674501828646),(139,3992176435210577874688896659963236571008131119),(140,127008023109746),(142,5111746643766496111482519551737903),(143,117657945882758),(144,72544035688058038629294119),(146,846826250805483333048840445974),(147,37783175096033157212422223),(148,846820508149536170096974290966),(149,12987052816778924843040),(150,9150566931048664883227),(151,13872496536165005320217),(152,91277847249875045982674961),(153,8264979098125117898785),(155,4243165518152532975645),(156,38383993979106152324436523007267495970),(157,819735406262214710),(159,8302007695911230292104),(160,32342455257719094366060550),(161,1925234),(162,15101264025),(164,94912114339046875116003375),(168,93695994163116321169399833),(169,136905372786734),(171,58827831894054),(174,1974425),(175,39881586526911833881514015707781251127),(176,9187491978484712587378),(178,69521278245990073559867439),(180,8633778867209890963481),(183,132506856144942),(184,8302016731149977403478),(185,4612194957624229470234),(186,8265105217606919069754),(187,614090803521065521106322407479),(188,6125867123947898378954145863573518),(189,4868357730336064831845895062315120),(190,51512716855810199723037528715969355823),(192,2219288517288212249141791642619352510130030606447724855302),(193,623996740063354523317495586841),(194,74961001415156162498355282),(195,114859537981668596111482906),(196,1058448728514551943),(197,72846451583343998460674080),(198,17377065107396725235215872413134773559489896203139951542550534),(199,16175079631),(200,58491143595847221928563082456961048608),(201,1008892088639684641),(206,4206335084793312657414),(210,1013429777355882610),(212,206724829847640),(213,8670978627625130844192),(214,487335862066475391563486729777570040438822),(215,7505115550092362003010017387044919),(219,1040455773099507878),(220,69520835506151994505420842),(221,544997684231733304),(222,1040445326396375178),(223,16912957596),(224,9335061414278674702368),(225,8265127740005383856160),(227,1425454),(228,114852565094406981922807837),(229,1085467577432727686),(231,4243016879570935824395),(232,1053963823470993606),(233,871582331249567652529100824664),(236,37783396492986988374745143),(237,9298140911128279785496),(239,563016481593032760),(245,563003285842886688),(247,45944568243219653464956961),(249,94018043199622),(250,15772016779),(251,11585343502240350429239),(253,6937178365188563638535128731017271),(254,136129065503743931046655107892832507150342),(256,85219332284463),(257,767553956373754371656273543182),(259,4237634337359761803772718864011481246878523426),(260,8486515690482025332760),(261,623996742056138865513679257658),(262,544983387359035417),(266,70730425570698803507068954),(267,420),(268,424),(269,481935743771099215),(270,8523413666837184577592),(271,123708749922457),(274,421991345715327032795353485264105259851823),(277,14942407690241203429452),(283,1135025313731919996),(286,15503581329),(287,118207701319704),(288,6862891436133170233377),(299,13356005718149585920045),(300,1823976541990764550),(301,123703179149368),(302,1612415116274950179),(303,9150666053128802877545),(304,7342539319505592289133805210796066),(307,111829881547431942942285874),(308,8264825971336050040848),(309,4612231017210795745367),(310,15101190289),(311,103367400765086945107173401),(312,563013732679770189),(314,14430101639),(315,8486376028315639316504),(318,6936868843000473018281953585455155),(319,6937198172229634782358807857717270),(320,50183225198610909086214803422796242991),(321,128655343886382),(322,63140865398124028221031242144504447048),(323,9150593984536695742522),(324,6937138747480824195424324179132471),(325,47834259308566),(326,37783101318056363772248098),(328,4243215057748501389391),(331,8486511197880870289497),(332,127008761045162),(333,6862837357200896548879),(334,4612231017211802509372),(335,986390583378493498),(336,1032518163724700995378880299067),(341,1794162),(342,37783101309053563839307835),(343,871582331249792817666055667744),(344,128657893621806),(345,69520835506133846121111594),(346,1414163272302936090),(349,60152678570769512752253165326329184303),(350,428),(351,432),(352,8302030249098034561177),(353,47152719195987749615919164),(357,4612231017210392829981),(363,14315236406131708674077),(365,9150638986442740015159),(368,104576695600647841765367834),(371,129208120270962),(372,15705333875),(374,8634089656272889069725),(376,74962256266692714581352506),(381,616528899539132577154924429334),(382,118211392782471),(383,460559638259936846350322712631),(390,7707939643711617854771332781965404),(394,563012083009683516),(395,343035532861659338089386875817615025258529),(396,4746653354684074017435684610555951),(401,309521583996843522005055995938),(405,11437526291493953937430),(407,3800385102591084068911),(408,463901001343385614),(409,1585320401323098144),(410,6937153602761000625204830342168598),(412,569518312129340214870402351126),(415,963883583378350214),(416,517946396431826966),(419,6288161051612162266237256459542575),(422,128655344140463),(423,128657894269024),(424,1049465171377447046),(425,1135039609732194460),(426,114861530230044503286054969),(429,1085496168157520017),(436,5050894460773731803735194545209366),(437,127008090284239),(439,9298244504369566793903),(441,2028456387322359838346022978994186),(442,981897982156300426),(443,563003285842837578),(444,1053962173263995018),(447,34714700491650171653799959228928220673556324040733),(449,413),(453,871575679870109442291643645984),(455,517972787932479526),(456,416),(458,33853944816845430664527916),(462,1504245711217672206),(463,68727262249052),(470,127005338452103),(473,517964540790104090),(479,30225322453890246868385806),(487,53332488683552),(490,409871001766641678),(493,563003285909995552),(495,1693419988130267192),(496,4612167953621134778447),(498,8523413693231168536710),(500,7707625169460437423101979533148232),(502,14942272559708702466054),(503,76171182108771461058199608),(510,66527433523256),(511,1824019978203594769),(516,36574286205931623916429337),(517,1532018),(519,7140032177226632345236223594078240),(520,136905372786914),(523,4243233054552609906714),(525,50583642456090),(526,856730678146176996341057290266),(527,108203325485551235583762470),(528,69518621698681120282239015),(530,12618036865563303231567),(531,1540279456911474710),(532,1540279456911376406),(533,747788327911460538984306098190),(534,563016481593196636),(535,463919145969901590),(536,1139543211977072834),(550,544999332492271641),(559,109411771653779054783848495),(560,11437373171306787553299),(567,9298140883638609731611),(569,30225359365397192252907546),(570,15503843463),(576,4612231017210728374301),(577,517946396499173398),(578,517963990832963606),(579,517973337956999210),(580,1117016417008943256),(581,1441945),(582,1080987069697179706),(585,15772278923),(586,70729761325728686972256298),(588,1711436585662906428),(591,1558296054712647754),(592,579425458335449234233570484240),(593,1558296054712582170),(594,623992508823287650673544781850),(598,4464630028179209642009),(599,8486186900221437157409),(601,9150512885651294593079),(606,7896134300738774040720),(609,2072690),(613,107213860454534),(614,1135039609732038801),(615,14020088512500382474269),(616,1008924526581522528),(617,1135035763589070963),(618,463918595677175822),(622,15436898419),(623,8855274904080005603375),(626,136904298741917),(631,2040024),(636,7896026203902222459014),(637,7140032177226189398194071995605024),(639,13872496542212319518776),(654,194620672491619),(655,194621209362531),(658,4612167953620597448730),(664,1666451723256750181),(675,1135039062526771324),(683,7505115550092362133623752429551632),(684,1621361844068098120),(686,1135039612953878729),(688,8560329705974532849870),(696,940939013525403961419945697309),(697,940939013525403965817992208413),(721,1135044009792274547),(724,138554908508275),(729,1558330689396105290),(734,138555177099379),(738,69823768112991732306780275),(745,1117015867252736089),(746,8634040080387332194393),(747,8486322008206566809616),(753,138554908549235),(757,13724918087124272185396),(760,113809789468807),(769,463901001410535438),(772,32989308600346),(777,34760565381070958293868591),(779,517946946456313882),(785,7505115550093174195750185911320626),(791,14020088505352482938909),(792,7627097172625338603273428251639856),(796,8043748803866770071667),(798,16712081523),(802,747786514375157185341655736334),(807,132506252230809),(812,481917599077490714),(813,14020088509751939129436),(826,481918149437284378),(827,3547451),(828,129204361674891),(838,896306371543924372040243961903),(847,3187043),(850,109412398870107956041179215),(853,14429937839),(854,8486430115490425069607),(856,12987070831177165439005),(857,968354193495605302),(858,3547439),(863,16980050077),(869,3547447),(871,108202661326189092844003375),(875,9150593986729276547159),(882,3285347),(888,8634004047191259602959),(891,127008761372879),(892,14698537099),(896,3514703),(905,3514711),(911,1433745),(913,3514715),(916,1035908187906162790),(918,1080987068086222902),(921,3514721),(923,1080944184179867760),(924,702641815480746012),(928,14698274955),(929,3449191),(930,1612416773058781282),(936,136904298946754),(938,1625854444552159266),(940,15101255833),(941,1053922586415644778),(943,2312442310330420007918913458692140),(950,3449203),(955,9298240005718076661856),(958,7158178969948368552070),(967,886401642377635721902182555727),(968,14429937811),(972,1135039612953886923),(975,139104932864194),(1001,9298172442926432616593),(1046,14429593735),(1047,13355924648408021327914),(1050,2039983),(1051,123709890879630),(1113,13892771975),(1119,12765561280205473407005),(1160,9150621011629736509529),(1161,9150666047626010296409),(1167,13872496542763753201752),(1172,1080990364070625377),(1174,3481959),(1176,1139534415615557660),(1184,13892804747),(1190,13892788359),(1192,11142315338119512449038),(1193,8486484144393913065499),(1194,118203473354823),(1197,16980386011),(1199,16711950489),(1200,14429659278),(1201,14429667481),(1204,13892968602),(1208,96217603448967),(1213,981864992377716826),(1215,1134987379708313724),(1216,1008886590141939808),(1217,837749804301860922),(1218,837755852756664378),(1221,139103321997465),(1224,12765561280206010277917),(1227,8264798949191549976654),(1232,2039857),(1234,10537255051),(1236,981886983818297482),(1237,3449175),(1244,9298212941231439978587),(1247,113811198787734),(1252,10336018579),(1253,12550611091),(1256,122106119917489475364864029),(1257,102814740168794),(1260,9150639005139001606187),(1261,1892547),(1262,14698602643),(1263,3416411),(1275,123708951339183),(1277,1035945575462789254),(1279,12765583798203610259485),(1281,8486484121853924925523),(1283,15503745190),(1284,13208413754460270542886),(1288,927821796849270862),(1289,8634112177563386011744),(1291,1080987069697146934),(1292,1135030266030686301),(1295,11745312913),(1297,11585118278274758623261),(1298,9150666050929376960608),(1300,981902926401323098),(1302,1695939),(1303,8523413693231168536719),(1304,8486484158686758821927),(1309,2040049),(1310,1080977172749623354),(1311,113809588076679),(1315,916113412467674390415538610231),(1316,108202698242195238399959087),(1325,13651153631026661179442),(1329,8855491110951476633678),(1330,963870386017198219),(1333,111829881506892948957519927),(1335,10335928343),(1339,13892763783),(1345,8855446074956612452486),(1346,131955220938849),(1347,8486511180284925698087),(1352,12483674283),(1357,11745443982),(1360,3416427),(1363,1540340479873966102),(1365,1080990369439334479),(1366,11585118260682304167978),(1367,16175136817),(1370,104580384913433786791354394),(1372,16175079618),(1373,14020088508102268911676),(1377,1695883),(1383,113813011087535),(1384,1974508),(1390,13651153627726985224245),(1395,123709488119965),(1399,123709488201922),(1404,16711950551),(1406,8486340029207381065789),(1411,188),(1412,10335953035),(1414,8633913996085943459883),(1415,1117016417008984216),(1421,16174669994),(1422,1753174),(1423,846820506821127387566534443087),(1428,927843787484307514),(1429,108203104088588605979025455),(1434,1080990369440186470),(1438,12765664862997775466522),(1439,145657470238023674397888280710453490106374),(1440,9150638968851158327395),(1442,2028466290842674116885172300431366),(1445,74962034905763282190721176),(1446,16980385949),(1451,1135039612953886941),(1453,12765709902292852490266),(1455,13892763793),(1456,1135020365459718257),(1459,129206508961931),(1461,1507473),(1462,12617964804669589348377),(1465,136905372786883),(1466,13892796561),(1467,15101288605),(1468,1414190210337841178),(1470,1558366973212639306),(1475,59487983428382150590640564383324520527),(1479,241),(1487,1117024658647875663),(1488,136904701657304),(1490,13893189777),(1491,16711549081),(1493,15503999174),(1494,107212048482320),(1496,4612231018310575874092),(1498,1843289),(1499,1843293),(1505,12765664863547799822362),(1509,103367400792108542871592982),(1510,1228827),(1511,1080977172750008378),(1512,1228939),(1515,123708951339206),(1516,4746653365566915461945481910894726),(1522,16712081583),(1523,963870386151424146),(1524,11437499272096421175318),(1527,886401642303803698614343491631),(1528,120958829699220),(1531,221199),(1532,14429839495),(1540,9150620988537844391975),(1545,127000640020519),(1546,842269348727054478),(1548,981886983818403975),(1551,136128068501605072126751663333406916403206),(1556,121510599188622),(1557,1540153),(1560,6369300612288459218998474782474287),(1566,16174743697),(1569,16617195862012337906097615151594356742),(1572,1908920),(1574,11745280135),(1575,1163287),(1577,1261591),(1583,819734303528837174),(1584,118761685926041),(1593,9150404798711757217846),(1596,1080977172481187894),(1597,16174776465),(1600,132506252230832),(1602,16175136913),(1603,16174424169),(1604,103375480398456633684475911),(1609,12550791307),(1611,2039984),(1613,262473514573395310948597170186),(1620,72543814282106352517783641),(1623,14429692051),(1631,13893157039),(1633,1253521),(1637,16175046861),(1643,1597518),(1648,11745304711),(1652,12349464721),(1656,14698094739),(1662,8855364977177434046561),(1663,13893132463),(1664,837748702038319162),(1666,6936818044912077586578),(1672,34458149445222360280301602),(1675,1080949682140356636),(1677,1008891537675518010),(1679,8043618171440365453455),(1680,1080983771161567322),(1683,8265123232005697019962),(1684,139103322169538),(1688,1080992563093913679),(1690,1135026963334570077),(1691,981897974974726161),(1697,131956429406352),(1699,1135030815786868892),(1700,15100256345),(1703,1062978720112394410),(1708,12765628834750780792858),(1712,9150422813659485626426),(1718,113262784815201),(1725,10268844167),(1730,136904298823874),(1732,1035907085978312783),(1733,9298194954321929101383),(1734,203417369329699),(1738,1117005966950203505),(1740,7600716163088030679153),(1742,8486466127797655748697),(1743,11745280145),(1749,1974503),(1750,15503581354),(1753,702645114417979425),(1757,67707889381477186628796509),(1758,47153494062834282639663137),(1761,139103322177693),(1765,2039953),(1766,8634112112688173015079),(1767,747786514375139103323181146126),(1768,4237634337359761803772718864011480146561564706),(1773,9298122867041077305433),(1777,10537345171),(1781,10537279627),(1786,123708078530713),(1787,8043708236831480209423),(1791,1433753),(1792,14020538874662478503996),(1793,138550948790428),(1797,76170370100764090078830625),(1802,119310837670039),(1805,1532061),(1810,13892821131),(1817,91278068826982759924899854),(1819,1080992567254974570),(1824,9150548933144977547322),(1826,8043618171438351753274),(1827,927837190817448070),(1829,123709756555417),(1832,132506856145071),(1833,8855473062466562695215),(1835,1053921485226065999),(1836,932341339932147846),(1839,132506252230801),(1841,102814740168732),(1847,1085496167688167622),(1848,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24040e2c5711001 0x7866e58d4283ab 0x6ac00d81c3002e 0xaac06d40178382) (w 0x21941a781c703d2 0x10400d81c1002e 0x55a00bc1ab0012 0x6ae0e38041836a)) (q (w 0x442f86ad02ad 0x70e150885e8383 0x7964b18d1f12c1 0x285a00bcb8f002d) (w 0x7b600080170036 0x442586250315 0x62e00b81ed0286 0x317a0f8c001142d))) (q (q (w 0x27fc3f582e318f6 0x1c8c30d884906ba 0x212c41f81f1057a 0x5c0c58009108a) (w 0x1ea20f8c0010036 0x77c14783b9187a 0x1fac0ad819518e6 0x7fe00088570902)) (q (w 0x7ac5ad8c731799 0x28ec0ff884906ba 0x7b400082bd0e46 0x212c41f81f110b2) (w 0x5c0c58009108a 0xaac0f6c0010036 0x6546e58c7283e3 0x2d6c1dc81470f52)))) (q (q (q (w 0x7c4424835d03d6 0x211442582bd0e46 0x7b426188590012 0x400b801b0316) (w 0x22045168d6c802f 0x52200dc017111e 0x62e15f86cb0cee 0x74a00dcb8f0035)) (q (w 0xa540a841d38716 0x24420a8c8cd0faa 0x620f6c43f06d6 0x1ff403c822f036a) (w 0x7c63f988010f4a 0x4be3e5812f10e1 0x7fe3f2826f119d 0x1f043d285710f65))) (q (q (w 0x7a41a981c6840b 0x88e42e898a841f 0x12b20ddcbb50375 0x30644b44231889e) (w 0x440244235814e 0x90e4c5894d001e 0x1b2c0a48dcd021d 0x5da123c2bf0cee)) (q (w 0x1b2c1218247176a 0x130c02d81c7057e 0x71c12382228487 0x356447542239bfe) (w 0x21c42a68062849b 0x4123886d10d2 0x24c2031c2170e86 0x144c1ae84b9117e))))) (q (q (q (q (w 0x217443f88771116 0x86c3ff4255861e 0x14446e184b9026e 0xf4c58f843f1c82) (w 0x2c740bd8061170e 0x256c11182551a52 0x1dec15e87230e26 0x410b87430706)) (q (w 0x1bc421542238486 0x90e15f86b502ae 0x1f720bbce4102ed 0x932131c8f900ca) (w 0x130a126c8c512a6 0x6c111c6190446 0x9be0a383b284cb 0x9ce3e580fb0669))) (q (q (w 0x222c12882671639 0x2174443887f005a 0x1db4261895b0f3e 0x9942fc8619042e) (w 0x2ed448f42658036 0x21cc43488710bba 0x2fbc42f42a190da 0xade436886910e2)) (q (w 0x7ec1dd80650f45 0x18c20fdcb9f064a 0xb0c2a682c91856 0x21b4439887109be) (w 0x23ca15cc1b5021e 0x21a447881c98392 0x1d743bd87890572 0x59415f83830d96)))) (q (q (q (w 0x29c3e98057038e 0x29a13ac27515ce 0x1f4c15c409b8136 0x6d408781771bea) (w 0x1dec3ae82bf0d96 0x23ca15cc1650706 0xae443488f1148e 0x71c13a8b1d02ca)) (q (w 0x50c04d82170eda 0x994312801b0137 0x153414a825a84eb 0x241c2b988cc84b7) (w 0x72446242b990e2 0x15c15c825b10d2 0x32c3ac823f15ce 0x1c8c28281f517f2))) (q (q (w 0x1e2415f8677057a 0xa5443841c98706 0x23ca166c10f01f2 0x6d4604886903b2) (w 0x8fc58382c9059a 0x5945e880f1021a 0x40e481c701da 0x3b615f86cb0a0a)) (q (w 0x23c450180d711e5 0xdd46a740d790d2 0x5dc58781f70b4a 0xafc33b81f51bfe) (w 0x71c02282b6821b 0x3b458e80d7021a 0x1db43a182bf0d96 0x9d4022c143042e)))))) (q (q (q (q (q (w 0x3b600d82650c4a 0x160a022c6250089 0xc1418881f30b4a 0xc24005800f0022) (w 0x3b613280ed021b 0x72603f8063038d 0x1f720ecc2c10a25 0x55c47c88f504b6)) (q (w 0x72415541f5836a 0x25044d441c98df2 0x1f4c140825b832e 0x71c15f86b51bea) (w 0x254213ac00100b6 0x161c0f48dd10146 0x23cc72987b70592 0x23b440c88f111d6))) (q (q (w 0xde45d281f5160e 0x2b9c7128177161e 0x71c0318275037e 0x1ad410c81c900b6) (w 0x2a841c18789057e 0x6d412140a38722 0x13c5fc8d98837f 0x9440e386230e82)) (q (w 0xaac4ee82a100c6 0x85c3b683830ef6 0x8e40e341c98146 0x2ddc70181fb03ea) (w 0x72458e817700c2 0xe0c3bd82bd0e26 0x2bf20e4ce4b0146 0x23cc155829d16ee)))) (q (q (q (w 0x72447688f111d6 0x4d4058816c8393 0x22c6fa8239020a 0x2c66cf8ce9143e) (w 0x23e447d8a47118d 0x6bc438413590d6 0x4d40af851b0f1e 0x4d658e800102f6)) (q (w 0x7d62c383550375 0xe0c3c4875d16c2 0x15c406188008473 0x21b446489010e6e) (w 0x8e46ca4243801a 0x33840588e370486 0xafc33b82bd0e46 0x2292058c3830f12))) (q (q (w 0x6d40ab825f1492 0x1d0c05881c7056e 0x1d6458e81c9042e 0x37fc0e340b18146) (w 0x228c47588f30d1a 0x2c443488ed118a 0x72405183911542 0xa545da83ee8163)) (q (w 0x8fc57380570572 0x19dc15e87230a0a 0x8e61c18789057e 0x8e458e813501ad) (w 0x28c10b876d0e86 0x69209ac0b10392 0x4d609a81c90146 0x28c030806d03f5))))) (q (q (q (q (w 0x2c7405883830ef6 0x6ac15e8713026a 0xaf4389832504c6 0x4d458e806102ee) (w 0xe0c3bd80a30162 0x322418f8b3e80db 0x19458f84c50af2 0x3674156835d0b0e)) (q (w 0x231447588f30fb6 0x1b447688df11e2 0x2c740bb806104ba 0x28c0e480b1026a) (w 0x1dec15e87130e02 0x2a8410b87430706 0x222a030c0010722 0x2254443889903ea))) (q (q (w 0x1d743c48061111e 0x99400d80ed0706 0x180c039825a80db 0x13940da810f09be) (w 0x28e15f86cb04da 0x21a447985730ff9 0x1c8c33b87890146 0x59415e82bf0706)) (q (w 0x18940a18235038e 0x1e41df40a389ca 0x12f40e380fb028e 0x22c4d440b1963a) (w 0xe242c1408b89ca 0x7dc6c28513071a 0x257c57c8b1d04e6 0xafc33b82bd0e26)))) (q (q (q (w 0x3b626e87510146 0x43c4368dcb1651 0x1b2c07681c7036a 0x28e0a180a3057e) (w 0x1c8c2b984e50ff9 0x1e2415f8677057a 0x1d4446288690706 0x4340a180a311e6)) (q (w 0x3b60af88a48147 0x16c15f86b501d1 0x23cc2b887fc81d3 0x6d4518886911d6) (w 0x16c3e981c701d2 0xaf4391800109ca 0xe0c3c482bf0cee 0x2992074c7510146))) (q (q (w 0x40458d9f009e 0x1ffc51188c6809f 0x153c1bf408b91f6 0x95c29c87f70b0e) (w 0x22c28d826716c2 0x3b40d3832509ca 0x43c58e817b0a62 0x1b2c0008af904a2)) (q (w 0xe0c3c482bf0cee 0x2f3c10b876d0e86 0x2a843a880e91b96 0x47a076c0a30722) (w 0x90a086c1971832 0x81408680970776 0x71c27281c31a62 0x2f3c0768161037e))))))) (q (q (q (q (q (q (w 0xaf43918dcb12be 0xe0c3c482bf0cee 0x3a43a880a30722 0x47e41a81c681db) (w 0x228c47588f30d1a 0x3b443488ed118a 0xe44550875101d2 0x20c43b40e98146)) (q (w 0x71c67f80e30107 0x223c443888b0082 0x1b405180e910ba 0x2b42036c01b04ca) (w 0x3ec3e540ed8b32 0x4d642f842f02ba 0x57e47c80530fb9 0x1b2c09a804102ba))) (q (q (w 0x4d672881c7057e 0x228c5a68bb70499 0xaf4391813510d2 0x256c218843f163a) (w 0x6c07685151a52 0x6ac445417780da 0x221c0f986191636 0x2c007801110ba)) (q (w 0x32020bbc06d02ee 0x8a4640417b8476 0x144c6658aee8357 0xd1c0878142837f) (w 0x193c0e381c9836a 0xafc0df86cb163a 0x35c0a141f582f6 0x1db431281bf163a)))) (q (q (q (w 0x1b400d81f5042e 0x83c3e541bf82ee 0x3c407c82db052a 0x276403982130332) (w 0x133411482b30c8a 0xdbc5bb81c71c06 0xafc36586b51c96 0x31820fdc001031e)) (q (w 0x7944b1846d01aa 0x91c14d864483cb 0x380c26681c70452 0xc57381c306a6) (w 0xafc35a83910a26 0xe0fd8001031e 0x6d41a3815702bd 0x5bc0afc2bf0d96))) (q (q (w 0xe0ae8003163a 0x2b9c3db8e510161 0x8243fe812306b6 0x23ac47988c50ae2) (w 0xc43488df1146 0x1c8c33b878903f6 0x63c15e82bf0706 0x5dc036801b037e)) (q (w 0x1040a1888a8163 0xafc0e386cb0092 0x217444381f31636 0x2c4005800f0022) (w 0x1b60368a3b00da 0xb0a058c2ff10e1 0x1a7c6fa805705ae 0x9ac204851d0f96))))) (q (q (q (q (w 0x21cc43888630bba 0x233a091c80d10da 0x15c15c81370596 0x4de2898df50972) (w 0x54416483ed0c2d 0x147439d8137160e 0x43c0d781a70366 0x1e243b685310246)) (q (w 0x85c39186cb0cee 0x2c7415e82bf0706 0x16430c8055038e 0x50c2b585330c4a) (w 0x2c7472080b08247 0x15c16a828c826f 0x12e42e2839f0932 0x10fc22a845d0a2e))) (q (q (w 0x21cc43881830bba 0x1e2430c880d10da 0x1d6411f81430706 0x1ac00941518a0a) (w 0x17146578aef0a2e 0xf542a98b4480d7 0x10fc18e84ff07fa 0x10f447488cf115a)) (q (w 0x32c06a81730872 0x2f4403981470026 0x3dc0798199032a 0xae414a8be901e2) (w 0x43c0d3806b00ae 0x2bc11f815104a2 0x186409185050eb2 0x19dc36582bd0e46)))) (q (q (q (w 0xe0c3c4877b057e 0x31a035c1430c4a 0x1cec11581df04f2 0x9ac138805f0a3a) (w 0x21cc43888630bba 0x35615e871310da 0x6da079c1f71521 0x6bc08785190362)) (q (w 0x1ac58e853101aa 0xafc10b86cb0eda 0x1894091856b0a66 0x71a035c6190286) (w 0x84404f4097812e 0x35611d81c6813f 0x71a07bc21103f1 0x8cc0e34151844e))) (q (q (w 0x24604881c682e7 0x71a04ec09d038d 0x19e40e34177959e 0x6fe65f81c6836f) (w 0x71a0f9ccff038d 0x30540e341f799c2 0x82611081c683f3 0x71a107c9bf038d)) (q (w 0x84472342139b3e 0x89e50f81c68443 0x71a115c969038d 0x8440e5423392e2) (w 0x8d614c81c68397 0x71a11cc71f038d 0x2540e3423b9536 0x30e06181c6812b)))))) (q (q (q (q (q (w 0x12f20c4c189038d 0x1df40e3423f8422 0x8f611e81c68487 0x71a123c3ad038d) (w 0x1aac0e3424d9cb2 0x96e64981c684af 0x71a12ec34d038d 0x36b40e3405d80ba)) (q (w 0x99662681c684bf 0x71a135c9f7038d 0x3440e340e381c6 0x30610880c081a3) (w 0x71a033c21100cd 0x1fc0e342119636 0x29e05381c680ff 0x71a138cbe5038d))) (q (q (w 0x2fc0e3405b80b6 0x15602a81c6817f 0x71a027c04f038d 0x3c265417b82f6) (w 0x1403841c78016 0x2a4052801880e3 0x5442c083a884e7 0x29c0cc802f0062)) (q (w 0x23c3d5402f813a 0x219415f86cb0792 0x378c7128982811f 0x23e047886c82a3) (w 0x5f41ab8dbb0945 0xe940a38105044a 0x2345ba8b5f010a 0x4a112c94d0002)))) (q (q (q (w 0x25346f182759c4a 0x6640828dbc8503 0x8a4301807316ce 0x253411282810916) (w 0x277c15f86cb145a 0x5b2112c0710722 0x2d7c04280cd02fa 0x36ca042c62516ea)) (q (w 0x19c1128b0705c6 0x43c312856b010a 0xafc365808f036a 0x19e00d8071005e) (w 0x1edc14081a10ff9 0x19c4698085095e 0xbc15f86cb145a 0x6d406b40678036))) (q (q (w 0x35e0a18085821e 0x85c365876d00ce 0x18940178071057e 0x21b2017c08f0036) (w 0x20344328871062e 0x120c261406790ce 0x1c43ed80fb052a 0x22b2047c8f110d2)) (q (w 0x229c45588110156 0x80c1df40ab9142 0x14ac0ce80ff00fa 0x85c3a1807b0d9e) (w 0xafc36581b508c2 0x1f6055889e80f7 0xafc365808500f5 0x350a042c2170eda))))) (q (q (q (q (w 0x19c03e80850472 0x1c430c86250ad6 0xbc59a802f0036 0x2cc0bf82e4805f) (w 0x2345ba824518f6 0x1efc02987a280fb 0x14e0da807104e6 0x43c0248de30481)) (q (w 0x124c029894d0286 0x1b2c35a81b500fa 0x186401780bf057e 0x35c43240538036) (w 0x85c365876d00a6 0x189405f8071057e 0x14e30c801b005e 0x25343fe8de30e51))) (q (q (w 0x234c3db84af0342 0x6c249807d00a6 0x227a029c619005e 0x6c038886500f6) (w 0x1b2c0ae81c880f7 0x6c0388239057e 0x9cc3d7407d805e 0x2340428d00811b)) (q (w 0x1c415f86b5036a 0x2194042889e811b 0x189403e8069011a 0xbc2b5801b00e2) (w 0xff203ec0530c32 0x91417b828f190e 0x23c44518d890892 0xbc029807d11a6)))) (q (q (q (w 0xbea017c01b00e2 0x47c017405387a6 0xbe6e5802e80fb 0x9044a68de30091) (w 0x50c249807d0266 0x6c15f86cb005e 0x1cec1f6810a805f 0x6d40d9851d11e6)) (q (w 0x2192046c10f14d6 0xf4c6c6808d005e 0x85c0b286cb0eda 0x15ac00d8071057e) (w 0x50c03e86250c32 0x12fc1378194805f 0x23419c887301e2 0x1b2c0b283d31b1a))) (q (q (w 0x50c10b876d057e 0x2a1c087807a8157 0x15ac000886511a6 0x1f401782bf0d96) (w 0x189403e802f0156 0x6c038856b0c32 0x16c1418d42805f 0x18a03dc02f02de)) (q (w 0x51c1558417022e 0x85c3a1800116ea 0xbc004807b0c36 0x184c0a4886880fb) (w 0xaac15f86770d96 0x6c038807d0382 0x1f6017800900f6 0x1ec01780630985)))))))) (q (q (q (q (q (q (q (w 0x5740af808e8157 0x1ec00d80710156 0x104033408f805e 0xbc004807b0036) (w 0x1ad4060892900cf 0x1ec017808f057e 0x25344c140ab80fa 0x57c02080b399e2)) (q (w 0x253439440bf8df2 0x1be405f84af19e2 0x1043d540bf80e2 0x57425740d78772) (w 0x2ac05f81c101ae 0x1f415f86b50182 0xbc004807b0036 0x18c0ae813680fb))) (q (q (w 0xafc33b86cb0292 0x81c33a40ab8986 0x21a440c88f111e6 0x1e24031806711da) (w 0x1ec1c88aa10706 0x18e047802f0012 0x321473788b306a1 0x2dd45af814700c6)) (q (w 0x1f4017801b000a 0x23c0338aaa80c7 0x1ec03181c1171e 0x1eaa031c02f0012) (w 0x1ad40da804104e6 0x2946e74067857e 0x19c43487b70152 0x415f86b500c6)))) (q (q (q (w 0xbc004807b0036 0x25340cf87ca80c7 0x19e432829f0fda 0x18a03ec1490555) (w 0x2cc099408f9b96 0x6e45d340a58df2 0x35c43484af03d2 0x542059c0010382)) (q (w 0x2fe0998241129a 0x1ff46f18e250e51 0x175c25781a1129a 0x2cc05f81570082) (w 0xafc35a808f0182 0x1ec00d800100c6 0x260a017c02f0012 0x9040fb8de30186))) (q (q (w 0xf92031c8650266 0x68c28c81db03ee 0x18643128557035e 0x85c3b68251000a) (w 0x1b2c08781b100aa 0x18c0a18071057e 0x1ee00d802f047a 0x3943fc82e111b9)) (q (w 0x33c46f186191182 0x8343eb81f71302 0x6c40db807b11b6 0xe4436589df021e) (w 0x18c1288071057e 0xbc0a1801b047a 0x54c02a8d4280c7 0x156017823d00c6))))) (q (q (q (q (w 0x5cc12e405b80b6 0xac411e8a8480c7 0x5bc02d802f00aa 0xb4455d405580aa) (w 0x2a4098405b9ba2 0x31c13c805e80f7 0x21cc43185dd03be 0x85c4d5828710e2)) (q (w 0x23e22580b680bf 0x2a62a180e71891 0x65412c8147039d 0x2a2059c0f101fa) (w 0x43c0d781b10a32 0x1b2c3b6861900be 0x1c400282bf042e 0xbc0a186250036))) (q (q (w 0x50c30c85bc80bf 0x17e017805f0153 0xd744c28a7710bd 0x51c1d98b3d1a4e) (w 0x218c24280f1032a 0x36ac10540c180e2 0x77c14782f30592 0x21c4060861b10e6)) (q (w 0x19dc4ef8149050e 0x1415f83910d96 0x15402f8009005e 0x35e26180c38036) (w 0x6f2061c0c30555 0x38945ba8b5f019a 0xbc00d8a3d017e 0xbc6d5886510ba)))) (q (q (q (w 0x67c66187ca81cb 0x219407282410fda 0x22400940e58036 0x2dd45af89db019a) (w 0x1cdc346897a819b 0x378c6bd8a1112fe 0x145f340e79bd6 0x602085c0010402)) (q (w 0x5e42a383bf045a 0x554006819700e6 0x6a407d810b0172 0x33407385d303b6) (w 0xbc00280a11bd6 0x19dc35a83830ef6 0x30c1c88aa1057e 0x55c0d981a703d2))) (q (q (w 0x2406b807101ca 0x28602a801b00be 0x1f02073c94d0025 0x6f400683c91576) (w 0xa045838e0b0592 0x1e240178e2513b6 0x17c00480d70706 0x350c05080c30036)) (q (w 0x174c10e40a18142 0x235c14083550a32 0x36c3bb82bb11ba 0x14050888111b6) (w 0xe0c3c4875d005e 0x7a406183911542 0x35c07281570362 0x6c02a805f0012)))))) (q (q (q (q (q (w 0x2d7c23a84f88143 0x2e3c05040db96ea 0x2dd44a080cc8143 0x8140d08d16819b) (w 0x35640a788008217 0x3340e18d21076e 0x1e24017830d0216 0x3941c889df0706)) (q (w 0x17c00482bf0cee 0x35c0508a190036 0x133410240cd8186 0x39405080cd00f6) (w 0x1ad433b89df0186 0xe0c15f83910f12 0x15402f800901ae 0x52405240a18036))) (q (q (w 0x1b2c00482ab16ea 0x15402f82bf0cee 0x28ec24640a58036 0x56c052807d0142) (w 0xafc33b86cb0012 0x19a061c05500be 0x2415580a50292 0x17c15f86770d96)) (q (w 0x19e061801b00aa 0x24033807d0919 0xafc33b86cb1476 0x19e02a805f0142) (w 0x52406082a702e9 0x2400284c30d7e 0x277c15f86770d96 0x15402f80a10722)))) (q (q (q (w 0x2fa03ec0670036 0x7ba052c8651b96 0x276c71280e708ea 0x1cc4d081788183) (w 0x372c0608155032e 0x29401782bf0d6a 0x15400d80a100be 0x96405c89808183)) (q (w 0xd842a4873b0676 0x23042bc85190a3e 0x6cc06087770576 0x55c0f481b1034e) (w 0x14cc71284d3014a 0x2a840178a3b0012 0x15402f80a10722 0x1f603e80670036))) (q (q (w 0xb244a88bf70ce9 0xa9c5d382f30452 0x782052c2bf0d6a 0x1f60508a3b00fa) (w 0x2d7c153808909f1 0x219405f8b6b16ea 0x6c05080050002 0x36c6d94089805e)) (q (w 0x2942618a19061a 0x1400080890292 0x1e240178a3b0012 0xafc33b86cb0706) (w 0x6c02a805f0142 0x472017c07d00ce 0x130c06981c3076e 0xbc0728149014a))))) (q (q (q (q (w 0x1b2c33b806700fa 0xe0c15f83910e56 0x17c00480a11476 0x6e00d800500aa) (w 0xbe28c81af05cd 0x6c4218037002d 0x6e4ad80178002 0x76416d81df11f1)) (q (w 0x222c28a8751087e 0x1bdc09b405591f6 0x217428a875103b2 0x1b2c33b80550292) (w 0xaac03f82e9057e 0x5c37c801b0c4a 0x16f4035401b80da 0x5c03681430c32))) (q (q (w 0x9ec0ef405f945a 0x21cc4318871018e 0x109a033c2bd0e26 0x1cec059825907ae) (w 0x19c0d781e70a3a 0x2ec00c80750366 0x8a4614806780e6 0x344289801d087e)) (q (w 0x16451d85151902 0x1db430c805f19ae 0xafc10b87130d6a 0x42b58143057a) (w 0x1b42998393002e 0x1bdc5a540598036 0xba400d898b0f3e 0x5c03680590986)))) (q (q (q (w 0x21740a4888a80bf 0x1b2c33b805f03e6 0x17e02c84c3057e 0x1f600d805909a6) (w 0xc541ff85e913a1 0x1fb472284cf0cb6 0x219c40680171bea 0x304c08840898b0e)) (q (w 0x1f2c6b0812f00ca 0x36ac43640a190e2 0x21cc43880a10112 0x21ac00b826d0f56) (w 0x7441428aa68113 0x3ec1e383c10a26 0x21b472287cb0b0e 0x17e451d84e512be))) (q (q (w 0x1e2438986cb0112 0xe0c15e82bf0ef6 0x21ac03e8119003a 0x443388730f56) (w 0x1b413680590036 0x10aa052c05f002e 0x11cc2c781e700ee 0xfc31786090946)) (q (w 0x26e4169814f049e 0x1e241c887ff0116 0x1ad415e87230706 0x23ec46382bf0cee) (w 0x23d43dc881b11c2 0x44418e8026807f 0xb6c13185d5004f 0xfc03bcdf50fba))))))) (q (q (q (q (q (q (w 0x17c136839311f2 0xafc36582bd0e26 0x29403e8119003a 0x1b402c80010036) (w 0x17403f40b3802e 0xb3c070405d8456 0x55c33a86590366 0x201c251836100ba)) (q (w 0x17c474846f119e 0x6c05282bd0e46 0x144c25c8df500b2 0x9ac10f405d802e) (w 0x71446440bb802e 0x55c61881a700b6 0x144c25c805d0176 0x1e2402f85331bea))) (q (q (w 0x19dc15e87230706 0x1f41c88aa1057e 0x1b402c801b014a 0x43202ec0b3002e) (w 0x2ce04e807f134a 0x1f408c805d1695 0x5c00d806d00b2 0x10a413d801880bb)) (q (w 0x152c18e807307fa 0x20dc618843f0452 0x32042898b5703a2 0x17417680d10a2a) (w 0x1ad415e871300be 0x46400e82bf0cee 0x164000801b00fa 0x32a00cc01700da)))) (q (q (q (w 0x2640498951045e 0x2cc086820500e6 0x28ec272895f007e 0x1c8c35a86770032) (w 0xe0c15e82bf0f12 0xe4c052807d0232 0x1b413680590036 0x66516805f002e)) (q (w 0x189430c8ab90135 0x28ec051401b802e 0x6e30c80170036 0x20dc21f822900cd) (w 0x34428a8c810a26 0xaf4389856b0246 0x85c3b682bf0d6a 0x6403886250c32))) (q (q (w 0x5c00d81430a66 0xf601e87ca807f 0x6c0a185bd007d 0x1f7200dca2d0c32) (w 0x2c40a488f9095a 0x1454059843f0986 0x144ad879f1316 0x6c15f86770d96)) (q (w 0xfe00c8071002e 0x5c0c780e900c1 0x5c17882aa80b3 0xe0c3c4877b0112) (w 0xafc36582bd0e26 0x6c01f805900e2 0x52402a405d8032 0x1b2c37c82ab00fe))))) (q (q (q (q (w 0xfc00b82bf0cee 0xf1c64d40558036 0xad41e6858f0096 0x53c4c8862f0946) (w 0x231c3ff89b905a6 0x23d403b88e111f6 0x1e241c987b911f2 0xaf439187130706)) (q (w 0x12e15f86770d96 0x37d4102807b0175 0xaf439183830f12 0x12c15f86770d6a) (w 0x164136805d00aa 0x14038801b007e 0x1545a580170032 0x6400d800500ba))) (q (q (w 0x12e00b818f002e 0x1f7a02ac1690fb9 0x8144a8822f00a2 0x2cc01e807300aa) (w 0x1d4451d895f021a 0xfc136804b09ca 0x1c8c1c18789000a 0xafc33b86b5057a)) (q (w 0x6600c80170036 0x5dc0208bab110d 0xc0c182885d1116 0x6600d80190612) (w 0x6e30c8017008a 0x1b2c3b6808d0285 0x206446282bf042e 0x18940bd81f510d2)))) (q (q (q (w 0x1b4038801b01da 0x1aa00dc0170ad6 0xf600d801702ba 0x12e422a845d07d1) (w 0x1f2c2ee85130306 0x15ac433887310e2 0x18641c187890b4e 0x6c00b814300d6)) (q (w 0x354104403f807a 0x2fa414a812c808b 0x2bc11080f10682 0x5c00c8ae701ba) (w 0x28bc62783408097 0x7411f802f028e 0x43c0d880450096 0x189401e803f01e6))) (q (q (w 0x85c36586770eda 0x50c30c8e5f057e 0x64000801b00d6 0x1e7c051401b802e) (w 0x5a017c0171476 0x310c5be403d95f2 0xc9c22282530a22 0xa2c2138053024a)) (q (w 0xf400e83d301f6 0x219c431885f0f96 0x5c00c8001101a 0xf615e87230e26) (w 0x6e00d80a9005d 0x160c18886190b49 0x6c18481c7060a 0x8443128084805f)))))) (q (q (q (q (q (w 0x221c038802f0c32 0x21740e3856b00da 0xbe00d801910ee 0x189444c813910fd) (w 0x225401781430c32 0x2174441880f0ad6 0x1240a1402f8036 0x2c30c80a304e2)) (q (w 0xafc3658011001e 0xbe017801b002e 0x50c50381b1021d 0x217415f86cb005e) (w 0x88c00b401b8036 0xfe03983be805f 0x4d40b780ab11d5 0x640178515087e))) (q (q (w 0x1c400280170036 0x186c12a402f80da 0x113c5d8844c8093 0x117c41782770b1a) (w 0x231447981e90ae2 0x21a447888eb1146 0x1840fd800302de 0xe0c3c480190a0a)) (q (w 0xafc33b82bd0e46 0x5c00d83911542 0xe017806d00e2 0x8445d683bb111d) (w 0x222c443804101c6 0x2c0e3885d10ee 0xe00d80190006 0x5c4c58d29026d)))) (q (q (q (w 0x97c001402f8986 0x1f74256801c8097 0x14544c58d29087e 0x3cc025814911f2) (w 0x415f86770d96 0xbe01780170036 0x23246fb8e330f65 0xbe01784c280a3)) (q (w 0x222c26181490095 0x1b2c01781c710ba 0xbe00d82bf0cee 0x12e2168d4903bd) (w 0x1d743c483550556 0x21ac43685870706 0x6c017887310e2 0x12e41cf4053802e))) (q (q (w 0x8d40f185131762 0x2b40ee88710a66 0x218c35285190b0e 0x5c1c88aa110be) (w 0x14c435887310da 0x6c001802f0032 0xf7c06f832280a7 0xb6c165804b07ee)) (q (w 0x392c5bb80570fba 0x69c1c1877b0722 0x1db41288a5b11ea 0x23e447d85dd042e) (w 0x19dc087825f0292 0x231a025c2bf0d96 0x23e447d804b0272 0x69c12f814911c2))))) (q (q (q (q (w 0x19dc36580f3021e 0x6c001802f057e 0xaac025c053002e 0x15e00c8e3680ab) (w 0x18a02cc1a50911 0x6c02b405d8036 0x9c03240579986 0xaf4389801d0baa)) (q (w 0x6943ee82bf0d96 0x23e402b82db004f 0x15400c804b0002 0x15e00b801b0006) (w 0x75202fcdf5002d 0x330c02882050776 0x1e2400c805f0386 0x1ad415e87230706))) (q (q (w 0xbc1c882bf0cee 0x17400d805700aa 0x125c213405180a6 0x298c07d805b0af2) (w 0x227445588ad114e 0x1c4c1c187890fa2 0x7a41c88aa1057a 0x147c124810680b7)) (q (w 0x117c417820d0b12 0x241c48088cf0fca 0xe6c4a8405f83d2 0x37440328579045a) (w 0x232446687d50b0e 0x1634688406183d2 0x2ab4030845f105e 0x10fc0d4805b00be)))) (q (q (q (w 0x1dec5738515003a 0xaf438983830f12 0x2a8415f86770d6a 0x69c00081e90722) (w 0x694086405b82ae 0x380c114895100e6 0x17402b805100b6 0x64029804b00aa)) (q (w 0x5c00d82bf0d6a 0x12e01780030a66 0x1cc1ce83af06e5 0x51c0a6814b032e) (w 0x741ae83e10a4a 0x37d40f288630fda 0xaf438080011c96 0x5c42f8867101a))) (q (q (w 0xbc2ae802a80a3 0x5c00d804b0006 0x134c05081708057 0x397c3d580510056) (w 0x1dec00c887310d6 0x1b2c15e87130706 0x5c0258001057e 0x146001801b005e)) (q (w 0xf341ac83b50729 0x264431781870946 0x23ec3ff87b9029e 0x6c40224053918e) (w 0x1b2c079810f0292 0x1d2022c2bf0cee 0x5bc0f480790356 0x79400e8053040a))))))))) (q (q (q (q (q (q (q (w 0x144c0e18e5f0972 0xe4400c8e4b1bea 0xaf439183830f12 0x415f86770d6a) (w 0xbc00b804b0b4e 0x9a029c0510036 0x231c47d82db0272 0x64470881b11f2)) (q (w 0xc02880530056 0x5c00d8001005e 0x9c0228058804f 0x157402880530056) (w 0x5c00d80190096 0xc4ed802f0006 0x9e00b879f0007 0xa015c24707c9))) (q (q (w 0x16a2017c0170ea2 0xf4289806f081a 0xbc01380170006 0x196c16a85ea807b) (w 0x139425c87ed062a 0x1dcc2fc80170a26 0x2a84352851f0dca 0xf841c183910f12)) (q (w 0x218c01e8161003a 0x21ac436885f005e 0x400d801910e6 0xc01380e90a66) (w 0x6c4015403d802e 0x19dc087814901e6 0xba457c82bf0d96 0x5c001801b0032)))) (q (q (q (w 0x19dc272808a8057 0xc0138251057e 0xbc00d803d002e 0x4340a7803e808b) (w 0xf402784e50ffe 0x1f7407d88c711c2 0x7400d802712be 0x64001804502c2)) (q (w 0x395c0008017005e 0x6c00c88a511ea 0x1166e58002807f 0x8fc0a380f50c11) (w 0xac0b0811f03d2 0xbc01f804512be 0x6401380e9007a 0xc51d8003002e))) (q (q (w 0x1c8c00c8048804f 0x5c00d8027057a 0xbe041888e8057 0x62c34682ab10fd) (w 0xac44c802f01c6 0x6443b885d111e 0x9c1c88aa11116 0x10410840198036)) (q (w 0x222c00c8b73110e 0xc01381c710ba 0x401c40038036 0xc00b81430033) (w 0x5c00c84c28037 0xb4c70040278006 0x20fc429802710b2 0x214400b80350fd6))))) (q (q (q (q (w 0x400d83830f12 0x2de43af40278006 0x125421286590cea 0x212421f8b0d029e) (w 0x256c28a816f003a 0x210c426883f1a52 0x214400b80350fd6 0xafc33b82bd0e26)) (q (w 0xae0018001108a 0x21642b882ab1091 0x64013818f0056 0xafc3c487230cee) (w 0x6c4288383057a 0x5c01a87eb107e 0xae0008003109e 0x342017c4c70629))) (q (q (w 0x21240a784c3094a 0x9c00d80190556 0x5c01a87eb0056 0x9e0008003107e) (w 0x53c01385251089 0x130c15588591092 0x20fc00d88510032 0x400180350fd6)) (q (w 0x15845d04003802e 0x1d542ac40178ac6 0x6e5ec83a68033 0x662013c7990749) (w 0x2f2c508402b8122 0x2f2c3ed403592f6 0x4a201cc7d10faa 0xa01ec2bd0e26)))) (q (q (q (w 0x1874001403f8552 0x234c3bb84868083 0x189c001404591aa 0x12e0b580028093) (w 0xa027c1670005 0xb14001405182b2 0x1560b1800280a7 0xa02bc2dd0005)) (q (w 0x18a40014059858e 0x176205800280b7 0xa02fc9cb0005 0x2fc4001406193a6) (w 0xfe01f8d1a80c7 0xa032c1f90005 0x1e4400140679a0a 0x1b6731800280d7))) (q (q (w 0xa037ce1b0005 0x6240014075812a 0x1e6121800280ef 0xa03dc2570005) (w 0x10c001407d84b6 0xe26880028087 0x232203fcb4111e1 0x2f2041c89d170e)) (q (w 0xddc1bd83d307a2 0xe9a042c35706f2 0x9e28d80270e8a 0x83a044c4c10765) (w 0x6c019803100ca 0x22e04e8075037e 0x23603d805b0092 0x7402080690321)))))) (q (q (q (q (q (w 0x25603d83830e56 0xc9413383d304f9 0x230446a809b913e 0x1db404a884b11a6) (w 0x7404682171356 0x25603d805b0092 0x36f2045c07b0115 0x17c015819500a2)) (q (w 0x76c078821303ee 0x7401b808f007a 0xae03d80490116 0x112428483d30309) (w 0x74020802b0dae 0x12404a808b0046 0x2302015c05b00f6 0x1db401588d30136))) (q (q (w 0xdc04582171356 0x16c02480950046 0x8e02e807b003a 0x29a015c4c11ab1) (w 0x284201bc08b00ee 0x51c03680610a4a 0x662036c055009e 0x8a01bc09d006e)) (q (w 0xac3fa40238002 0xae45b88af1136 0x1de44e80890fe5 0x1240df80310035) (w 0x1ec04e8075041e 0xc6225803a8037 0x8ec04880350e51 0x3c401c810500f2)))) (q (q (q (w 0x1c4c00e8031032a 0x16c00d807b057a 0xc401c407580ba 0x66c078805d0073) (w 0x1d438980970466 0x1ec00e801b057a 0x274032401b80b6 0x15412681bf0066)) (q (w 0x2f0a019c01b009e 0x1440a380611b76 0xe2032c055009e 0x1c4c13280f10212) (w 0xcc15e872300ca 0x1ec00e805b0036 0x1f546bd87b28037 0x6c02e40338772))) (q (q (w 0xd2c06c818c8037 0x1c8c07f80fb01fa 0x284c145821b0e02 0xf4c14888d5057a) (w 0x205c468884b0092 0x234c44f83251182 0x16c00d808d00ba 0x8c2fc807b003a)) (q (w 0xa74429401b8002 0x8e42b885110b2 0x1d6a032cbb50079 0x654132806d00aa) (w 0x109c07580f11b16 0x20c1e98515087e 0x74020807d006e 0x86449682bd0e26))))) (q (q (q (q (w 0x16c00d807b0092 0x14e0298210806f 0x145421f8c530079 0x6c045803700a6) (w 0x1ec02d8049003a 0x18200dc11f00ba 0x400d40378766 0x6c03d80428037)) (q (w 0x178c307401b80ba 0x92c14981128087 0xcc40f1801880a7 0x171c12981408033) (w 0x2b7419880190bba 0xe3c1a482170eda 0x8644968b2b036a 0x152c55786028033))) (q (q (w 0x1d610c892d1656 0x27a03cc5af0c05 0x1f60cb81950052 0x65a041c33d0041) (w 0x32a41574087810e 0x1ccc3898c7903fe 0x184c46a4089803a 0x23608d86388117)) (q (w 0xf4c25f81fd093d 0x1f9407f83b10522 0x1f243e887db0faa 0x1c4c01880390f8a) (w 0x234a018c2bd0e46 0xe644f884b0116 0x402045c1cb07c9 0x17c2047c01d0ba6)))) (q (q (q (w 0x20a048c099147e 0x20e08d80550096 0xecc03b844b0065 0x1c8c10a83330056) (w 0x33f2015c2bd0e66 0x350c00181970102 0x10a019cdab0007 0x325c27782a503ae)) (q (w 0x20421080f88087 0x65c14780f10276 0x412282f7032a 0x206020804280ef) (w 0x49c19483d90281 0x23741c780531ce2 0x2a1c4698a1311b6 0x234444f884b1182))) (q (q (w 0x1dc040805b081e 0x1b2c55080030082 0xaf415f83910e66 0x2400d80010066) (w 0xe03589630092 0xce6a18b091505 0x1b2c174808b00ed 0x1de00d8001057e)) (q (w 0xba4000808b0035 0x1bc51d84fa8103 0xcc03b80810072 0x741c1872b0082) (w 0x12400d80010006 0xba400b80388067 0x10402f808f003a 0x5e00d805b0002))))))) (q (q (q (q (q (q (w 0x5c04484110061 0x17c02d808f0a62 0x85c3b680330172 0xc020801d057a) (w 0x400d804905d2 0x1c043807c8007 0x4a001c01b0006 0xc003c055009e)) (q (w 0x128420d8d36802f 0x8421c831d0796 0x107410a83db087e 0x20b402480411432) (w 0x20c08d82bd0e46 0x1440a380010036 0x5c001804b00aa 0x2864024802a8043))) (q (q (w 0x14400b80210082 0xe00181470096 0x10fc49481ad0b45 0x1b2c15e873303a6) (w 0x5e10b8743057e 0x2aec0ee82c900cd 0x5c46e804511ae 0x48450c83830f12)) (q (w 0x5e00080090e5a 0x244c1e4841f0f7d 0x40a010c1d303da 0x48400b8021144a) (w 0x85c3a182bd0e66 0x10402d80010012 0x258c00d82e90dee 0xbf413a8b750092)))) (q (q (q (w 0x8631e80178006 0x9c18e80930631 0x1d0c1e781ed1cde 0x9e17486f7042e) (w 0x236c3eb8a6f0655 0x9c4258997150e 0x9d450c80170042 0x2415f86cb0726)) (q (w 0xba437b804100b6 0x258c17e80010036 0x5e03580030092 0xc6420d8955079d) (w 0x51c030803f1b76 0x12c02a8051009e 0x12404682e90dee 0x400d80170096))) (q (q (w 0x2b0c00940178006 0x32010c0030027 0xa5c3e483c900ea 0x241e7844b04d2) (w 0x174a004c001003a 0x361e7843f1742 0x23043eb83d316d9 0x3240ca40279096)) (q (w 0xae25c8d3500c6 0x2eac18e8027001a 0xaf438982e90082 0x400b801d0092) (w 0x3602d80211392 0x111c1d280850fa9 0x4ac0398ddb0896 0x1cac0208009079e))))) (q (q (q (q (w 0x85c3b685310706 0xda2004c001003a 0xf4c21f85d301f6 0x230414487d70a96) (w 0x212c5438a130206 0x9e00e82bd0e26 0x34013802b0011 0x401089c900b6)) (q (w 0x6c0248b750082 0x24400180171586 0xdc00e40098006 0x14450c81470002) (w 0x5c02080090096 0x1f5422586b0801b 0x1cac46088cf0fee 0x344a683830766))) (q (q (w 0x51c02580511432 0x5c020801d0012 0x1f2001c0010006 0x4532808f1b96) (w 0x260ca80050082 0x22aa006c1cd0915 0xf4021844904fe 0x240068a2f0072)) (q (w 0xba402d82bd0e26 0x104000801b0092 0x65c0788071000a 0x64a002c003032a) (w 0x36f44cb400980de 0x2dd4004810500de 0xa400283931586 0x160018195032e)))) (q (q (q (w 0xecc3fb81a10f65 0x35ec3ea400980e2 0x23043fb8009033e 0x14450c83b300c2) (w 0x10400281470096 0x192001c00300e2 0x746a3833f1756 0x1f5411888cc800b)) (q (w 0xbc39c40099092 0x45451482370eb6 0x15c72f80050196 0x3dc02c805b0592) (w 0x2dd458480cf0082 0xa407880010036 0xba40018195032e 0xfbc60440058092))) (q (q (w 0x5e15f86cb01f2 0x233403f86a511fd 0xa5416d84b3120e 0x10fc70a8bab002e) (w 0xba407880230a2a 0x2e3c00083911542 0x3740218b070592 0x4c0ca805b0082)) (q (w 0x65c014801b022a 0x5e0248003032a 0x16f44fd8bd71b09 0x2d2c00180411a8e) (w 0x5c11f806f00b6 0xa400d8049000a 0x160018195032e 0x28bc01e843f0289)))))) (q (q (q (q (q (w 0x4c000801d05d2 0x258c006804900b6 0x3c4014800500be 0x160018195032e) (w 0x13c3ad806d12fd 0xb843f2400d80aa 0x7c01d81f10faa 0x2be428a801d087e)) (q (w 0x1ad415e87230002 0x51c00d85bd057e 0x12c0208dcb00a2 0x4e51d8003000a) (w 0x12140758c1f0fa1 0x145c21f801f016e 0x2cf41d98d8d0972 0x1db4298800907a6))) (q (q (w 0xaf410b87130e46 0xc6c1f98001003a 0xc6a38147161e 0x3400a801300a2) (w 0x1402580410092 0x104024800d015e 0x4f2000c0050096 0x4fc23b80ef0546)) (q (w 0x340848199004a 0xc00080410092 0x6002805500a2 0x405a80070009) (w 0xe184800180ba 0x2002c00b0001 0x3c00040078606 0x2e00880008013)))) (q (q (q (w 0x2006c3050001 0x220c000400f901e 0x240058a828023 0x1c5d54013800a) (w 0xa3c0dd40038006 0x8a4197401585ee 0x21ec0168a09002a 0x1d0c009873710ee)) (q (w 0xc44381b5042e 0x2c00480050002 0x3c401a805c802b 0x292403c80730332) (w 0x16c39b8877002a 0x85c3a182bd0e26 0x240058003110e 0xa4200ac001000a))) (q (q (w 0x1acc43d805d176a 0x221c43b8013002a 0x2402d887f0006 0x4e000800b000a) (w 0x3c40a38ab5085d 0x22045d68213044e 0xaf439183b70776 0x12403d888b10f6)) (q (w 0x221c02d887f0026 0x1443b87370006 0x4e004800b0002 0x86c25180c5079d) (w 0x1344438dbb008e 0x1c8c038887b0006 0xee45d683ab0762 0x16c43f835d057a))))) (q (q (q (q (w 0x220443b80491116 0x14004800f0022 0x226200ac0010016 0x16c43f81eb0082) (w 0x5e00088810892 0x142c10d83d300b9 0x221c5b98895002e 0x21fc1ae801509aa)) (q (w 0x124445887700b6 0x5600088810026 0x51c0288dbb1ab1 0x21fc00a8073032e) (w 0x222c15e872300b6 0x1400488770092 0x15d200ac0010016 0x146c029801904c2))) (q (q (w 0x2a8415f86cb0b4e 0xca400a802d0722 0x16c43f835d073a 0x6d443b82bd0e02) (w 0xc443833103c6 0x4c024888b0d66 0x240008011001e 0x540d280050016)) (q (w 0x2edc10d400380b6 0xc43d805d07a6 0x124445805b10fe 0xe000801510ee) (w 0x144c0cb84b90b65 0x1c8c00a800300e6 0x16c43f835d057a 0x4024888b10ee)))) (q (w 0x341d0801300d2 0xe 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h84 h95 h96 h111 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3957,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1081 18),(R u98 Z2148 98),(R Z3093 u59 59)⟩,⟨⟨(R u79 Z328 79),Z4086,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1364 u59 59),Z2269,Z3412⟩,⟨⟨(R Z533 u15 15),Z4164,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u34 (R u1 Z1669 1) 34),(R u63 Z2396 63),Z3686⟩,⟨Z716,(R u34 Z1911 34),(R u125 Z2746 125),Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1177 u95 95) u119 119),Z2181,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,Z1430,(R Z2299 u61 61),Z3495⟩,⟨Z562,Z1752,Z2513,Z3738⟩,⟨Z792,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2802 u86 86) u114 114),Z3886⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4036,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 (R u84 Z1226 84) 96),Z2224,(R u125 Z3212 125)⟩,⟨⟨(R u1 Z421 1),Z4124,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u125 Z1483 125),Z2333,Z3572⟩,⟨(R Z614 u80 80),Z1795,(R (R Z2641 u119 119) u123 123),Z3786⟩,⟨(R u84 Z950 84),(R u40 Z2027 40),Z2920,Z3917⟩⟩,⟨⟨⟨Z249,Z4054,Z249,Z249⟩,Z1277,Z2249,Z3318⟩,⟨⟨Z472,Z4143,Z472,Z472⟩,Z1536,Z2364,Z3604⟩,⟨Z653,Z1872,Z2681,Z3828⟩,⟨Z1026,Z2093,Z2969,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u98 Z2157 98),Z3113⟩,⟨⟨Z333,Z4093,Z333,Z333⟩,(R (R Z1390 u95 95) u123 123),Z2273,Z3428⟩,⟨(R u79 Z543 79),(R u98 (R u65 Z1695 65) 98),Z2448,Z3706⟩,⟨(R Z720 u80 80),(R u98 Z1936 98),Z2757,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R Z2195 u59 59),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u40 Z373 40),Z4111,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1447,(R u125 Z2310 125),Z3525⟩,⟨Z575,Z1765,(R (R Z2539 u81 81) u114 114),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),Z2870,Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,Z2229,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1500,Z2341,Z3578⟩,⟨Z624,(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3795⟩,⟨Z963,(R u40 Z2031 40),(R (R Z2935 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨Z275,Z4059,Z275,Z275⟩,(R u18 Z1290 18),Z2254,Z3325⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,(R u63 Z1568 63),Z2370,Z3633⟩,⟨(R u79 Z659 79),Z1881,(R u84 Z2692 84),Z3833⟩,⟨Z1038,Z2106,Z2978,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2166,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4097,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1397,Z2277,Z3439⟩,⟨Z548,(R u98 Z1731 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3721⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1955 u104 104),Z2768,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1208 u20 20) u32 32),Z2205,Z3195⟩,⟨⟨(R Z402 u104 104),Z4115,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1469 u61 61),Z2320,Z3539⟩,⟨Z594,Z1777,(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨Z917,(R u40 Z2016 40),(R Z2881 u55 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4045,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,Z2235,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z447 65),Z4133,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1509,Z2354,Z3586⟩,⟨Z637,(R u98 Z1828 98),Z2655,Z3803⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2070,Z2947,Z3928⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4063,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u18 Z1303 18),Z2258,Z3333⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2377,Z3641⟩,⟨Z674,Z1893,Z2710,Z3842⟩,⟨Z1063,Z2116,Z2992,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1154 u55 55),Z2174,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u79 Z344 79),Z4102,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1420 u20 20) u32 32),Z2283,Z3488⟩,⟨(R u79 Z555 79),(R u98 Z1739 98),Z2488,Z3726⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u40 Z1965 40),Z2781,Z3882⟩⟩,⟨⟨⟨Z172,Z4031,Z172,Z172⟩,(R u96 Z1216 96),(R (R Z2219 u111 111) u123 123),(R Z3200 u61 61)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1479,Z2329,Z3553⟩,⟨Z607,Z1790,(R (R Z2615 u55 55) u59 59),Z3771⟩,⟨Z937,(R u40 Z2020 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4049,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,Z2241,(R u63 Z3269 63)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R Z1521 u32 32),Z2359,Z3594⟩,⟨(R u79 Z647 79),Z1854,(R Z2673 u20 20),Z3817⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2083,(R Z2962 u123 123),Z3932⟩⟩,⟨⟨⟨Z310,Z4081,Z310,Z310⟩,Z1344,Z2265,Z3341⟩,⟨⟨Z521,Z4160,Z521,Z521⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u63 Z2385 63),Z3661⟩,⟨Z702,Z1903,(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2125 34),Z3071,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3958,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1082 18),(R u98 Z2151 98),(R Z3094 u59 59)⟩,⟨⟨Z329,Z4089,Z329,Z329⟩,(R Z1366 u59 59),Z2270,Z3418⟩,⟨⟨(R Z534 u15 15),Z4165,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u98 (R u65 Z1689 65) 98),(R u63 Z2399 63),Z3697⟩,⟨Z717,(R u40 (R u34 Z1916 34) 40),(R Z2749 u119 119),Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),Z2183,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u40 Z357 40),Z4108,(R u40 Z357 40),(R u40 Z357 40)⟩,(R u96 (R u84 Z1437 84) 96),(R Z2300 u61 61),Z3496⟩,⟨Z565,Z1754,Z2525,Z3739⟩,⟨Z795,(R (R Z2006 u104 104) u111 111),(R (R Z2804 u86 86) u114 114),Z3895⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4037,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u84 Z1227 84),Z2226,(R u125 Z3213 125)⟩,⟨⟨(R u1 Z423 1),Z4125,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1490,Z2335,Z3574⟩,⟨(R Z616 u80 80),Z1796,(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨(R u84 Z952 84),(R u40 Z2028 40),Z2922,Z3918⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,(R (R Z1282 u81 81) u90 90),Z2250,Z3319⟩,⟨⟨(R Z484 u2 2),Z4145,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u96 Z1542 96),Z2367,Z3613⟩,⟨(R u79 Z656 79),Z1874,(R u84 Z2682 84),Z3829⟩,⟨Z1027,Z2094,Z2971,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1093 18),(R u98 Z2158 98),Z3117⟩,⟨⟨(R u79 Z334 79),Z4094,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1392 u95 95) u123 123),Z2274,Z3432⟩,⟨(R u79 Z544 79),(R u34 Z1719 34),(R u40 Z2450 40),Z3716⟩,⟨(R Z721 u80 80),(R u98 Z1937 98),Z2761,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1185,(R Z2196 u59 59),(R u125 Z3175 125)⟩,⟨⟨Z382,Z4112,Z382,Z382⟩,Z1453,Z2311,Z3531⟩,⟨Z587,Z1766,(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2013 40),(R u40 Z2871 40),Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4041,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1239,Z2230,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1506,Z2343,Z3579⟩,⟨Z625,(R u40 (R u34 Z1810 34) 40),Z2647,Z3799⟩,⟨(R Z969 u81 81),Z2064,(R (R Z2938 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨Z282,Z4060,Z282,Z282⟩,(R u18 Z1293 18),Z2255,Z3327⟩,⟨⟨Z498,Z4153,Z498,Z498⟩,(R u63 Z1571 63),Z2371,Z3635⟩,⟨(R u79 Z660 79),Z1886,Z2700,Z3835⟩,⟨Z1039,Z2112,Z2989,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3995,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1141,Z2170,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z341 79),Z4098,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1398,Z2278,Z3452⟩,⟨(R u79 Z550 79),(R u98 Z1732 98),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3722⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1958,Z2773,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 (R u84 Z1213 84) 96),Z2211,Z3196⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4116,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R Z1470 u61 61),(R u125 Z2321 125),Z3540⟩,⟨Z595,Z1778,Z2594,Z3762⟩,⟨Z934,(R u40 Z2017 40),Z2898,Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1251,Z2236,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1510,Z2356,Z3589⟩,⟨Z638,(R u98 Z1839 98),Z2664,Z3806⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2076,Z2948,Z3929⟩⟩,⟨⟨⟨Z300,Z4064,Z300,Z300⟩,(R u18 Z1306 18),Z2259,Z3335⟩,⟨⟨Z515,Z4157,Z515,Z515⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2378,Z3642⟩,⟨Z675,Z1894,Z2719,Z3847⟩,⟨Z1064,Z2117,Z3003,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1155 u55 55),Z2175,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,(R u96 (R u84 Z1425 84) 96),Z2289,Z3489⟩,⟨(R u79 Z556 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2499,Z3733⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1971,Z2782,Z3883⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4032,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u96 Z1217 96),(R (R Z2221 u111 111) u123 123),(R Z3201 u61 61)⟩,⟨⟨(R u1 Z414 1),Z4121,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u125 Z1480 125),Z2330,Z3559⟩,⟨Z611,Z1791,(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨(R Z938 u20 20),(R u40 Z2021 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4051,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1260,Z2242,(R u63 Z3270 63)⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,(R Z1526 u32 32),Z2361,Z3595⟩,⟨(R u79 Z648 79),Z1860,Z2678,Z3823⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2086,Z2965,Z3934⟩⟩,⟨⟨⟨Z316,Z4082,Z316,Z316⟩,Z1349,Z2266,Z3368⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2388 63),Z3665⟩,⟨Z703,Z1905,(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2131 34),Z3085,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3959,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),(R u98 Z2152 98),(R Z3096 u59 59)⟩,⟨⟨Z330,Z4091,Z330,Z330⟩,(R Z1367 u59 59),Z2271,Z3422⟩,⟨⟨(R u79 Z539 79),Z4166,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u98 (R u65 Z1692 65) 98),Z2435,Z3703⟩,⟨(R Z718 u80 80),(R u40 (R u34 Z1917 34) 40),Z2753,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u40 Z362 40),Z4109,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u96 (R u84 Z1438 84) 96),(R Z2302 u61 61),Z3498⟩,⟨Z569,Z1763,(R (R Z2537 u81 81) u114 114),Z3741⟩,⟨(R (R Z801 u15 15) u32 32),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2805 u86 86) u114 114),Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4038,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1228 96),Z2227,Z3222⟩,⟨⟨(R u1 Z424 1),Z4127,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u125 Z1493 125),Z2337,Z3575⟩,⟨(R Z617 u80 80),Z1799,(R Z2643 u119 119),Z3789⟩,⟨Z960,(R u40 Z2029 40),(R (R Z2933 u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨Z262,Z4056,Z262,Z262⟩,(R (R Z1285 u81 81) u90 90),Z2252,Z3323⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R (R Z1551 u86 86) u90 90),Z2368,Z3620⟩,⟨(R u79 Z657 79),Z1875,Z2690,Z3830⟩,⟨Z1032,Z2102,Z2972,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3985,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z335 79),Z4095,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1393 u95 95) u123 123),Z2275,Z3433⟩,⟨(R u79 Z545 79),(R u34 (R Z1729 u2 2) 34),Z2458,Z3718⟩,⟨Z722,(R u98 Z1948 98),Z2762,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1186,Z2198,Z3177⟩,⟨⟨(R Z400 u80 80),Z4113,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1455,(R u125 Z2312 125),Z3536⟩,⟨Z588,Z1768,(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2014 40),Z2872,Z3905⟩⟩,⟨⟨⟨Z218,Z4042,Z218,Z218⟩,Z1242,Z2231,(R u63 Z3236 63)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1507,Z2345,Z3582⟩,⟨Z627,(R u40 (R u34 Z1811 34) 40),Z2652,Z3800⟩,⟨(R u84 (R u82 Z997 82) 84),Z2065,(R u125 Z2943 125),Z3926⟩⟩,⟨⟨⟨Z288,Z4061,Z288,Z288⟩,(R u18 Z1297 18),Z2256,Z3328⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4154,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R u96 Z1643 96),Z2375,Z3637⟩,⟨Z669,Z1887,Z2706,Z3837⟩,⟨Z1043,Z2114,Z2990,Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R Z1151 u55 55),Z2171,(R Z3123 u128 128)⟩,⟨⟨Z342,Z4100,Z342,Z342⟩,Z1404,Z2280,Z3458⟩,⟨(R u79 Z551 79),(R u98 Z1735 98),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3724⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 Z1959 40),Z2776,Z3880⟩⟩,⟨⟨⟨Z146,Z4029,Z146,Z146⟩,(R u84 Z1214 84),(R (R Z2217 u111 111) u123 123),(R Z3198 u61 61)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4118,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R Z1471 u61 61),(R u125 Z2322 125),Z3543⟩,⟨Z599,Z1780,Z2598,Z3763⟩,⟨Z935,(R u40 Z2018 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3909⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4047,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,Z2239,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1519,Z2357,Z3591⟩,⟨(R u79 Z645 79),(R u98 Z1840 98),(R Z2670 u20 20),Z3813⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2077,(R u125 Z2956 125),Z3930⟩⟩,⟨⟨⟨Z303,Z4079,Z303,Z303⟩,Z1311,Z2261,Z3337⟩,⟨⟨Z516,Z4158,Z516,Z516⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2379,Z3644⟩,⟨Z694,Z1900,(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨Z1065,(R u34 Z2119 34),(R (R Z3016 u90 90) u114 114),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4009,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,Z2177,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u79 Z346 79),Z4104,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 Z1426 96),Z2294,Z3491⟩,⟨(R u79 Z557 79),Z1746,Z2511,Z3735⟩,⟨Z788,(R Z1984 u55 55),Z2787,Z3884⟩⟩,⟨⟨⟨Z194,Z4033,Z194,Z194⟩,Z1218,(R (R Z2222 u111 111) u123 123),(R u125 Z3210 125)⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1481,Z2331,Z3560⟩,⟨(R Z612 u80 80),Z1792,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R Z940 u20 20),(R u40 Z2025 40),(R (R Z2911 u104 104) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4052,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1273,Z2243,(R u63 Z3272 63)⟩,⟨⟨Z460,Z4140,Z460,Z460⟩,(R u96 Z1529 96),Z2362,Z3596⟩,⟨Z650,Z1866,Z2679,Z3826⟩,⟨Z1023,Z2088,Z2966,Z3935⟩⟩,⟨⟨⟨Z319,Z4083,Z319,Z319⟩,Z1355,Z2267,Z3380⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2390 63),Z3670⟩,⟨Z704,(R u40 (R u34 Z1906 34) 40),(R u125 Z2731 125),Z3859⟩,⟨(R Z1075 u81 81),(R u34 Z2134 34),Z3086,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3960,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),(R u98 Z2154 98),Z3111⟩,⟨⟨(R u79 Z331 79),Z4092,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1389 u95 95) u123 123),Z2272,Z3427⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,(R u98 (R u65 Z1694 65) 98),(R u40 Z2446 40),Z3704⟩,⟨(R Z719 u80 80),(R u34 Z1922 34),Z2755,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u40 Z363 40),Z4110,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u96 Z1439 96),Z2309,Z3506⟩,⟨Z572,Z1764,(R (R Z2538 u81 81) u114 114),Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2859,Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4039,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,Z2228,Z3223⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1494 u95 95),Z2339,Z3577⟩,⟨Z618,(R u40 (R u34 Z1800 34) 40),(R (R Z2645 u119 119) u123 123),Z3794⟩,⟨Z962,(R u40 Z2030 40),(R (R Z2934 u59 59) u61 61),Z3922⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4057,(R Z273 u2 2),(R Z273 u2 2)⟩,(R (R Z1286 u81 81) u90 90),Z2253,Z3324⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u63 Z1566 63),Z2369,Z3632⟩,⟨(R u79 Z658 79),Z1880,(R u84 Z2691 84),Z3832⟩,⟨Z1037,Z2103,Z2977,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3990,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1100,(R u98 Z2161 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z336,Z4096,Z336,Z336⟩,Z1394,Z2276,Z3437⟩,⟨Z547,(R u98 Z1730 98),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3719⟩,⟨(R u79 Z761 79),(R u98 Z1949 98),Z2767,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,Z2200,Z3194⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4114,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1464,(R u125 Z2319 125),Z3538⟩,⟨Z590,Z1769,(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u40 Z2015 40),(R u40 Z2878 40),Z3906⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1247,Z2233,(R u63 Z3246 63)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1508,Z2348,Z3585⟩,⟨Z628,(R u98 Z1827 98),Z2653,Z3801⟩,⟨(R u84 (R u82 Z998 82) 84),Z2067,(R u125 Z2945 125),Z3927⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4062,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u18 Z1299 18),Z2257,Z3331⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4155,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2376,Z3639⟩,⟨Z671,Z1892,Z2707,Z3840⟩,⟨Z1046,Z2115,Z2991,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1153 u55 55),Z2172,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u79 Z343 79),Z4101,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1415 u20 20) u32 32),Z2281,Z3469⟩,⟨Z554,(R u98 Z1736 98),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3725⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u40 Z1962 40),Z2779,Z3881⟩⟩,⟨⟨⟨Z159,Z4030,Z159,Z159⟩,(R u84 Z1215 84),(R Z2218 u111 111),(R Z3199 u61 61)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4119,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R Z1473 u61 61),(R Z2324 u111 111),Z3546⟩,⟨Z601,Z1789,Z2604,Z3765⟩,⟨Z936,(R u40 Z2019 40),(R (R Z2907 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1256,Z2240,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),Z4137,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1520,Z2358,Z3593⟩,⟨(R u79 Z646 79),Z1852,(R Z2671 u20 20),Z3816⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2080,(R u125 Z2957 125),Z3931⟩⟩,⟨⟨⟨Z306,Z4080,Z306,Z306⟩,Z1341,Z2262,Z3339⟩,⟨⟨Z520,Z4159,Z520,Z520⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2380,Z3651⟩,⟨Z695,Z1901,(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2122 34),(R (R Z3017 u90 90) u114 114),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1176 u95 95),Z2179,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z349,Z4105,Z349,Z349⟩,(R u96 Z1427 96),(R Z2297 u61 61),Z3493⟩,⟨Z558,Z1751,Z2512,Z3737⟩,⟨Z790,Z1997,Z2793,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4034,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 (R u84 Z1225 84) 96),Z2223,(R u125 Z3211 125)⟩,⟨⟨(R u1 Z420 1),Z4123,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u125 Z1482 125),Z2332,Z3564⟩,⟨(R Z613 u80 80),Z1794,(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨(R u84 Z948 84),(R u40 Z2026 40),Z2912,Z3916⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4053,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1274,Z2247,Z3317⟩,⟨⟨Z471,Z4141,Z471,Z471⟩,(R u96 Z1530 96),Z2363,Z3602⟩,⟨Z651,Z1867,(R u84 Z2680 84),Z3827⟩,⟨Z1025,Z2091,Z2968,Z3936⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4084,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1363 u59 59),Z2268,Z3384⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2394 63),Z3684⟩,⟨Z705,(R u34 Z1910 34),(R u125 Z2744 125),Z3860⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),(R Z3092 u59 59),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
