import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119858445107246) (lf 90119) (lf 90119)) (lf 401455) (lf 118211795902611) (lf 139104664527069)) (node (node (lf 43433863553039) (lf 126458199326806) (lf 43433863553039) (lf 43433863553039)) (lf 1515577) (lf 12765570287955625001034) (lf 3424567)) (node (lf 12550627475) (lf 581699) (lf 128108608643271) (lf 3457387)) (node (lf 7046897705) (lf 99739700883462732043010058) (lf 202317388120144) (lf 12214255640))) (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 63225610002451) (lf 14564368595) (lf 3326211)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 101717040857256) (lf 51133398294557) (lf 3547567)) (node (lf 10335993998) (lf 1745101) (lf 136904835915945) (lf 3539315)) (node (lf 58827831894059) (lf 6241755211) (lf 134156727894194) (lf 11677319196))) (node (node (node (lf 40133852274697) (lf 138550948364346) (lf 40133852274697) (lf 40133852274697)) (lf 3825639475) (lf 12617969311018801217558) (lf 3375389)) (node (lf 14228553877) (lf 102816351084699) (lf 14832836817) (lf 3490127)) (node (lf 1876137) (lf 127008023060679) (lf 15906726059) (lf 3441021)) (node (lf 1417261) (lf 52232104501263) (lf 139104933028083) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 1499191) (lf 48934106505241) (lf 3309867)) (node (lf 31337759301653) (lf 8389107757) (lf 860261) (lf 3244383)) (node (lf 100617059377319) (lf 7047159881) (lf 139104127639757) (lf 548880)) (node (lf 25841409253391) (lf 5436465169) (lf 1693419988130136120) (lf 15435874339)))) (node (node (node (node (lf 9518817198302440800262) (lf 128654538260526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 401449) (lf 120410953375891) (lf 139104597409980)) (node (node (lf 11745222791) (lf 138552827412566) (lf 11745222791) (lf 11745222791)) (lf 3825655849) (lf 12765570287405265141786) (lf 3391803)) (node (lf 14698373275) (lf 1630403) (lf 15503777959) (lf 3285391)) (node (lf 15637749927) (lf 129207314784459) (lf 1990771) (lf 13825064984))) (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3482023)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 14832853205) (lf 3293509)) (node (lf 811043) (lf 1630279) (lf 1049465172316979368) (lf 3252619)) (node (lf 90068884478223274941366282) (lf 7315496973) (lf 68727597867123) (lf 1597468))) (node (node (node (lf 13423149193) (lf 14362894422) (lf 13423149193) (lf 13423149193)) (lf 4094107701) (lf 119311441748119) (lf 3227941)) (node (lf 30238247673863) (lf 846779546229620890) (lf 14765719760) (lf 3391829)) (node (lf 1026919682631073954) (lf 118211393151111) (lf 15772246187) (lf 3408255)) (node (lf 4094042157) (lf 12322848423588720590862) (lf 139104664576181) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 117661569302606) (lf 13624500363) (lf 13624500363)) (lf 1396146674501828630) (lf 14564384981) (lf 3440943)) (node (lf 10330428896601853558792) (lf 103916332548268) (lf 1908965) (lf 3309923)) (node (lf 100617059360903) (lf 14564335817) (lf 1135037413930598572) (lf 14630469648)) (node (lf 1360112928808026126) (lf 14027448521) (lf 136904835801273) (lf 16241279011)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 11879678120) (lf 8043744303020015894674) (lf 3129438)) (node (node (lf 9346855575561) (lf 128657491050586) (lf 9346855575561) (lf 9346855575561)) (lf 66524279136281) (lf 120410684874907) (lf 3522875)) (node (lf 10478020865789331144716) (lf 630857) (lf 7047274569) (lf 3457393)) (node (lf 15637881001) (lf 129207314768011) (lf 1666395641519816786) (lf 1875992))) (node (node (node (lf 11208351879) (lf 117660227125306) (lf 11208351879) (lf 11208351879)) (lf 133603213615283) (lf 52232775721043) (lf 3227913)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 32439015923739) (lf 139103053766861) (lf 3342663)) (node (lf 1859747) (lf 56630687948871) (lf 59930564976683) (lf 3449251)) (node (lf 129205167038635) (lf 14832771277) (lf 68727329415221) (lf 827420))) (node (node (node (lf 5033287691) (lf 1876035) (lf 5033287691) (lf 5033287691)) (lf 93091568025198314593337364) (lf 118761685926038) (lf 3162407)) (node (lf 12282159251) (lf 4094124077) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 56628540153895) (lf 8486430125394151096454) (lf 7315742797) (lf 3539327)) (node (lf 12684992683) (lf 14027448519) (lf 9298262528114529304756) (lf 13825064995))) (node (node (node (lf 42333143965709) (lf 126457662455886) (lf 42333143965709) (lf 42333143965709)) (lf 101717107957911) (lf 136903762043081) (lf 3162419)) (node (lf 1269787) (lf 4094107697) (lf 57731273482279) (lf 3424615)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 1925295) (lf 15704342544)) (node (lf 11745452175) (lf 63228026200147) (lf 136904768684216) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 32439150206995) (lf 7852433491) (lf 3227907)) (node (node (lf 10035389090457605750796) (lf 15435874405) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8120639529) (lf 120960977551514) (lf 3440961)) (node (lf 1269911) (lf 1745091) (lf 8121032777) (lf 3391859)) (node (lf 32438747504683) (lf 8634058123378647646346) (lf 134706483716307) (lf 16643981336))) (node (node (node (lf 13356032135) (lf 126456320278586) (lf 13356032135) (lf 13356032135)) (lf 133603213598867) (lf 52232641470487) (lf 3490065)) (node (node (lf 46732801122323) (lf 138554169589866) (lf 46732801122323) (lf 46732801122323)) (lf 1414162721943142426) (lf 6376087639) (lf 3342667)) (node (lf 1417379) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 3219847)) (node (lf 6862972516324592599178) (lf 8707854109071898132620) (lf 68727329169461) (lf 16241279004))) (node (node (node (lf 9597722763) (lf 15704342595) (lf 9597722763) (lf 9597722763)) (lf 12685090997) (lf 1777753) (lf 3457321)) (node (lf 14429642887) (lf 68723570860061) (lf 8929260084949279064226) (lf 3440987)) (node (lf 56628540137479) (lf 5973286983) (lf 8389501005) (lf 1335312)) (node (lf 15906349229) (lf 936862535504150670) (lf 66528306077753) (lf 14630469667))) (node (node (node (lf 25839664226315) (lf 138552290541646) (lf 25839664226315) (lf 25839664226315)) (lf 101167352135830) (lf 1794139) (lf 3391797)) (node (lf 50029725442059) (lf 21475328048) (lf 1612345848116297766) (lf 3342697)) (node (lf 3825541159) (lf 58829979639883) (lf 128658297176238) (lf 229400)) (node (lf 3288719405) (lf 63228026183699) (lf 1711436585663037532) (lf 11677491246))))) (node (node (node (node (node (lf 548871) (lf 11677769774) (lf 548871) (lf 548871)) (lf 3288719377) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 9961448974183116652550) (lf 128657222615126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 3825655861) (lf 12765570287955625000986) (lf 3473719)) (node (lf 14698111123) (lf 614467) (lf 15638257863) (lf 3506539)) (node (lf 89464347826477860678582280) (lf 99740291233316286277107722) (lf 202317388120112) (lf 12482723864))) (node (node (node (lf 2617368583) (lf 128655075131446) (lf 2617368583) (lf 2617368583)) (lf 63225878437907) (lf 14832804051) (lf 3350935)) (node (node (lf 3422773267) (lf 16242221170) (lf 3422773267) (lf 3422773267)) (lf 136351858475188) (lf 68725718605853) (lf 3178821)) (node (lf 319523) (lf 1876173) (lf 136904835670185) (lf 3277173)) (node (lf 58827026554891) (lf 6241787981) (lf 134156727763122) (lf 12214255644))) (node (node (node (lf 9740205152083657170950) (lf 13825065027) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094074931) (lf 12617996333166656798742) (lf 3391773)) (node (lf 1237015) (lf 103366643826858) (lf 1810649) (lf 3539279)) (node (lf 1482925) (lf 118210990497927) (lf 130307900334251) (lf 3539325)) (node (lf 3288703019) (lf 12322848423588720623686) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (lf 31339772698647) (lf 66526426882073) (lf 3391789)) (node (lf 31337759301641) (lf 8389107741) (lf 893029) (lf 3318163)) (node (lf 96218610196615) (lf 14027399367) (lf 139104127639725) (lf 1597456)) (node (lf 1360113478899417126) (lf 5436448785) (lf 1693419987324829752) (lf 15436374118)))) (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 401425) (lf 133605092909203) (lf 139104597278908)) (node (node (lf 13892706439) (lf 14630559834) (lf 13892706439) (lf 13892706439)) (lf 3825655833) (lf 121510733439179) (lf 3440955)) (node (lf 120409073868947) (lf 1663171) (lf 1044962122311188646) (lf 3375473)) (node (lf 12416589993) (lf 120410282221707) (lf 64329148555347) (lf 14362001432))) (node (node (node (lf 10134560903) (lf 12482797626) (lf 10134560903) (lf 10134560903)) (lf 102816619602099) (lf 14564368533) (lf 3514795)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 33539064487979) (lf 14832853197) (lf 3342661)) (node (lf 1368227) (lf 47834058006599) (lf 1117020815994978472) (lf 3375481)) (node (lf 90068884532266470469812234) (lf 14027432139) (lf 66528306159701) (lf 13825064988))) (node (node (node (lf 1138699) (lf 14630469699) (lf 1138699) (lf 1138699)) (lf 7852204085) (lf 119311441649815) (lf 3260709)) (node (lf 47832447000599) (lf 102816283967642) (lf 1859683) (lf 3359063)) (node (lf 1368103) (lf 127008023044231) (lf 1062978719843958954) (lf 3441023)) (node (lf 7315365933) (lf 12322848423038629232654) (lf 139104933028053) (lf 548899))) (node (node (node (lf 7453250302387237781643) (lf 119860592590926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146674501730326) (lf 136903762043093) (lf 3457327)) (node (lf 10330573028832560988180) (lf 138551150198964) (lf 1941733) (lf 3342691)) (node (lf 127005875364007) (lf 15638077641) (lf 1067481769849749676) (lf 827408)) (node (lf 11879702695) (lf 114912791199944) (lf 136905574121688) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 8929188018558074372242) (lf 3162371)) (node (node (lf 44531361898509) (lf 133055537627226) (lf 44531361898509) (lf 44531361898509)) (lf 3825639449) (lf 120960977617098) (lf 3350935)) (node (lf 10478164998020038606868) (lf 11953940565911115726914) (lf 7047274537) (lf 3482023)) (node (lf 15637749897) (lf 8634058124478226456770) (lf 1666395641519816754) (lf 15435874328))) (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (lf 102816619585683) (lf 52232775721031) (lf 3293455)) (node (node (lf 14161436819) (lf 138553901154406) (lf 14161436819) (lf 14161436819)) (lf 1414163272303001642) (lf 16980353237) (lf 3162443)) (node (lf 434217) (lf 47834057990151) (lf 58830516477995) (lf 3473785)) (node (lf 102816082649227) (lf 15906513101) (lf 68727597867093) (lf 1875996))) (node (node (node (lf 2885902347) (lf 1876163) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 972895731106496662) (lf 3211559)) (node (lf 14429642899) (lf 4094124061) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 30239724199943) (lf 8486466154191170060422) (lf 7315742765) (lf 196624)) (node (lf 15906218155) (lf 113813078204559) (lf 9298276040562678857908) (lf 13825761358))) (node (node (node (lf 11543879818) (lf 128656685744206) (lf 11543879818) (lf 11543879818)) (lf 101717107859607) (lf 16711885013) (lf 3195187)) (node (lf 32437539397651) (lf 175925887434800) (lf 57731273252903) (lf 3457383)) (node (lf 8486322021408760414342) (lf 1663051) (lf 1892559) (lf 16241278992)) (node (lf 11745419407) (lf 63228026216531) (lf 2072701) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 119858981978166) (lf 1597587) (lf 1597587)) (lf 63225878454323) (lf 7852466261) (lf 3260675)) (node (node (lf 10035389090457605750792) (lf 15436914790) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8120639513) (lf 120410617757850) (lf 3473729)) (node (lf 1269903) (lf 1679561) (lf 8121032745) (lf 3424627)) (node (lf 58827026571307) (lf 8634058124478159274122) (lf 134706483585203) (lf 16912449560))) (node (node (node (lf 7305658333200028598407) (lf 128655343566906) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6863008549520194945170) (lf 52232641372183) (lf 3522833)) (node (node (lf 29139004497941) (lf 136355683172466) (lf 29139004497941) (lf 29139004497941)) (lf 103916399648939) (lf 6376087631) (lf 3359055)) (node (lf 1482915) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 3375485)) (node (lf 8633859947400709554314) (lf 1695823) (lf 112434528969722038816768052) (lf 16643981340))) (node (node (node (lf 10403029131) (lf 15705071722) (lf 10403029131) (lf 10403029131)) (lf 16443187381) (lf 66526426882133) (lf 3162411)) (node (lf 14429905047) (lf 4094074909) (lf 8929278099347788546210) (lf 3473755)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 8389500973) (lf 11677319184)) (node (lf 8707709976289488486540) (lf 1712209) (lf 66527500640313) (lf 14631067738))) (node (node (node (lf 43431850270731) (lf 119861129461846) (lf 43431850270731) (lf 43431850270731)) (lf 828762948696850582) (lf 52233044189259) (lf 3424565)) (node (lf 50031738724379) (lf 21475295280) (lf 1612345848116068390) (lf 3359083)) (node (lf 2751782921) (lf 50033081278475) (lf 7315726417) (lf 286744)) (node (lf 3288719401) (lf 102157552558725185994768402) (lf 1711436585663037500) (lf 13087653934))))) (node (node (node (node (node (lf 548875) (lf 15369355310) (lf 548875) (lf 548875)) (lf 401453) (lf 120410819158163) (lf 139104127525053)) (node (node (lf 11745222795) (lf 133055269191766) (lf 11745222795) (lf 11745222795)) (lf 31339772813337) (lf 12765570287955624935450) (lf 3522871)) (node (lf 12550627467) (lf 680003) (lf 15504007367) (lf 3539307)) (node (lf 12416524455) (lf 120410416455883) (lf 202317387923504) (lf 548888))) (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3416479)) (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 136351858475176) (lf 68725718556701) (lf 3195205)) (node (lf 352291) (lf 1876181) (lf 1117020816129425608) (lf 3309941)) (node (lf 58827831861259) (lf 7315529805) (lf 133605831098546) (lf 12482723868))) (node (node (node (lf 11275411590) (lf 13826023502) (lf 11275411590) (lf 11275411590)) (lf 3557187605) (lf 12617996332616565440534) (lf 3178789)) (node (lf 30238247673875) (lf 103366643826842) (lf 1810641) (lf 3162451)) (node (lf 1876141) (lf 127007083520135) (lf 15772442827) (lf 3359103)) (node (lf 4094009387) (lf 12322785372643846045710) (lf 136905641320629) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (lf 30239992635415) (lf 66526426865689) (lf 3359023)) (node (lf 48932092846103) (lf 139100906021045) (lf 958565) (lf 3514795)) (node (lf 100616656707719) (lf 14564270279) (lf 139104127393965) (lf 13825064976)) (node (lf 1360113478899417102) (lf 5436416017) (lf 136905641238713) (lf 15704342563)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 11879694508) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 13892968591) (lf 15369715802) (lf 13892968591) (lf 13892968591)) (lf 8120639543) (lf 121510733439131) (lf 3473723)) (node (lf 120409073868939) (lf 1728707) (lf 1908841) (lf 3408241)) (node (lf 11879653513) (lf 129207314800843) (lf 64329148555315) (lf 14630469656))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (lf 100617462112403) (lf 16443482325) (lf 3547567)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 33539064487963) (lf 16980353243) (lf 3162439)) (node (lf 1400995) (lf 56630151028807) (lf 1925227) (lf 3408249)) (node (lf 102816082665643) (lf 14832738507) (lf 66528306159669) (lf 14362001436))) (node (node (node (lf 1812062219) (lf 14631329882) (lf 1812062219) (lf 1812062219)) (lf 7852236853) (lf 118211661586583) (lf 3309861)) (node (lf 47832446984211) (lf 1548349) (lf 63229100089443) (lf 3424599)) (node (lf 30239724216359) (lf 8486466157489772093634) (lf 1941613) (lf 3473791)) (node (lf 90673421238059478307651596) (lf 114912858300615) (lf 139104933028021) (lf 1335363))) (node (node (node (lf 15944059559947) (lf 13825253454) (lf 15944059559947) (lf 15944059559947)) (lf 1396146124410372118) (lf 14564384969) (lf 3506479)) (node (lf 10330573028832560988168) (lf 138551150198956) (lf 2007269) (lf 3359079)) (node (lf 127005875298439) (lf 14027399305) (lf 1925351) (lf 1875984)) (node (lf 96218744414351) (lf 1728595) (lf 136905574121656) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (lf 32439284441139) (lf 8929206032956583854226) (lf 3187075)) (node (node (lf 44531361882121) (lf 136354072559706) (lf 44531361882121) (lf 44531361882121)) (lf 8120639541) (lf 990912328639266970) (lf 3375425)) (node (lf 10478164998020038606860) (lf 1646787) (lf 66527500754985) (lf 3539313)) (node (lf 8560118009301034123400) (lf 8043708269824413548682) (lf 1666395641519685682) (lf 15704342552))) (node (node (node (lf 11208417415) (lf 12483076154) (lf 11208417415) (lf 11208417415)) (lf 133603213631667) (lf 52232775720983) (lf 3375377)) (node (node (lf 7748434236364146507923) (lf 133056611369066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1414163272303001626) (lf 16980353229) (lf 3244363)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 1630362445917470794) (lf 3539321)) (node (lf 129205167055019) (lf 15906611405) (lf 68727597867061) (lf 15435874332))) (node (node (node (lf 5033385995) (lf 15435874371) (lf 5033385995) (lf 5033385995)) (lf 12685058227) (lf 118761685827734) (lf 3309863)) (node (lf 118209782145171) (lf 8389107771) (lf 133606435250403) (lf 3359067)) (node (lf 56628540203047) (lf 8486466157489704943750) (lf 68726792478765) (lf 229392)) (node (lf 12685025453) (lf 13893197967) (lf 2039929) (lf 14362001443))) (node (node (node (lf 13691363466) (lf 133054732320846) (lf 13691363466) (lf 13691363466)) (lf 100617327796375) (lf 16711885001) (lf 3277107)) (node (lf 50029725442067) (lf 175925887434800) (lf 56631493189671) (lf 3506535)) (node (lf 1384489) (lf 50033081294923) (lf 1892527) (lf 16643981328)) (node (lf 792729753094504590) (lf 50033618214931) (lf 68727329366109) (lf 100067235512366)))) (node (node (node (node (lf 873787397950750854) (lf 12214640694) (lf 873787397950750854) (lf 873787397950750854)) (lf 32439284424723) (lf 7852499029) (lf 3285391)) (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 136901614297269) (lf 1810525) (lf 3506497)) (node (lf 1237135) (lf 1745097) (lf 108807751456828358694338600) (lf 3473779)) (node (lf 58827831877675) (lf 1679437) (lf 133605898215603) (lf 286748))) (node (node (node (lf 13745036271623) (lf 133053390143546) (lf 13745036271623) (lf 13745036271623)) (lf 8929043885775664726162) (lf 12617996333166656897094) (lf 3424537)) (node (node (lf 46731190542357) (lf 138554706460786) (lf 46731190542357) (lf 46731190542357)) (lf 103916399648923) (lf 6376054863) (lf 3440975)) (node (lf 1417385) (lf 118211393167559) (lf 15906726115) (lf 3391869)) (node (lf 8633913990596238000266) (lf 43435743043599) (lf 112434676543674628493180980) (lf 16912449564))) (node (node (node (lf 13624254603) (lf 16241279043) (lf 13624254603) (lf 13624254603)) (lf 12685058197) (lf 48934106603545) (lf 3195179)) (node (lf 118209782145159) (lf 8389107765) (lf 1876069) (lf 3490139)) (node (lf 88859811084653856798556166) (lf 5973352521) (lf 7315497005) (lf 12214255632)) (node (lf 1433647) (lf 5436465229) (lf 1693419988130267224) (lf 1876003))) (node (node (node (lf 25839664226311) (lf 14362124374) (lf 25839664226311) (lf 25839664226311)) (lf 101167352037526) (lf 51133398278219) (lf 3359031)) (node (lf 50031738707987) (lf 175925887434800) (lf 1612345298024710182) (lf 3391851)) (node (lf 7046766631) (lf 58829174300683) (lf 7315726385) (lf 1335320)) (node (lf 3288719401) (lf 120410953392339) (lf 1711436585662906428) (lf 113261375242286))))) (node (node (node (node (node (lf 548883) (lf 126455514972206) (lf 548883) (lf 548883)) (lf 3288670225) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 13892706443) (lf 136353804124246) (lf 13892706443) (lf 13892706443)) (lf 66524279136309) (lf 12765561280206010400794) (lf 3359035)) (node (lf 14698111115) (lf 811075) (lf 15504007335) (lf 3244397)) (node (lf 11342766217) (lf 113813212455051) (lf 202317119488048) (lf 1597464))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 92487031301390908245950482) (lf 14832836821) (lf 3449251)) (node (node (lf 5570453523) (lf 16644874360) (lf 5570453523) (lf 5570453523)) (lf 136351858458792) (lf 68725718491165) (lf 3227973)) (node (lf 417827) (lf 1026937276964864194) (lf 1117020816129425576) (lf 3342709)) (node (lf 90067113590792198824411146) (lf 7315628109) (lf 2007157) (lf 548892))) (node (node (node (lf 13422895238) (lf 14362001475) (lf 13422895238) (lf 13422895238)) (lf 7852171315) (lf 119311441748167) (lf 3195173)) (node (lf 47830433718291) (lf 103366643761306) (lf 1777873) (lf 3342675)) (node (lf 1876149) (lf 127008023109831) (lf 15772442795) (lf 3383707)) (node (lf 7315234859) (lf 12322848423588720623630) (lf 139104664576213) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 16913031292) (lf 13624369291) (lf 13624369291)) (lf 1396146674501828646) (lf 66526426767385) (lf 3408175)) (node (lf 48932092846089) (lf 139100906021037) (lf 1876195) (lf 3162467)) (node (lf 127005875314855) (lf 15638012103) (lf 1135037413930598604) (lf 14362001424)) (node (lf 1360113478899384334) (lf 14027448525) (lf 136905641107641) (lf 15704809578)))) (node (node (node (node (lf 1335431) (lf 138550143057966) (lf 1335431) (lf 1335431)) (lf 11879694504) (lf 8929206034056162730178) (lf 1139544861982818492)) (node (node (lf 927837190347636870) (lf 126458467762266) (lf 927837190347636870) (lf 927837190347636870)) (lf 66524279136297) (lf 121510733373595) (lf 3506491)) (node (lf 981886983751221386) (lf 1859779) (lf 8121032807) (lf 3441009)) (node (lf 15637815465) (lf 120410416439435) (lf 63228563054643) (lf 827416))) (node (node (node (lf 10134610055) (lf 113262180548666) (lf 10134610055) (lf 10134610055)) (lf 133602945179827) (lf 1761367) (lf 3383707)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 33539064422427) (lf 139103053766869) (lf 3211591)) (node (lf 1466531) (lf 56630687899719) (lf 59930565173291) (lf 3424633)) (node (lf 102815948431499) (lf 15906480331) (lf 68727329415253) (lf 14630469660))) (node (node (node (lf 2885804043) (lf 827459) (lf 2885804043) (lf 2885804043)) (lf 7852171285) (lf 118761685926086) (lf 3326245)) (node (lf 47832446984199) (lf 4094124085) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 8389501035) (lf 3506559)) (node (lf 11879686315) (lf 14027448523) (lf 9150688575524852891828) (lf 1597603))) (node (node (node (lf 24740957921293) (lf 15369617486) (lf 24740957921293) (lf 24740957921293)) (lf 101717107957927) (lf 16711885015) (lf 3522863)) (node (lf 10330573028832560971784) (lf 138551150149804) (lf 1892455) (lf 3408231)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 1925327) (lf 15435874320)) (node (lf 11745452199) (lf 50033618231379) (lf 136905573990584) (lf 16644333688)))) (node (node (node (node (lf 1597579) (lf 113261912113206) (lf 1597579) (lf 1597579)) (lf 63225610018867) (lf 8929206034056095482002) (lf 3195139)) (node (node (lf 10035244958226898321416) (lf 138553095848026) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3825541145) (lf 120960977617050) (lf 3408193)) (node (lf 10478164998020038557708) (lf 1679555) (lf 57731273269289) (lf 3359091)) (node (lf 1400875) (lf 8634004080183119200394) (lf 1666395090623021106) (lf 16241279000))) (node (node (node (lf 13355901063) (lf 15369453626) (lf 13355901063) (lf 13355901063)) (lf 133602945163411) (lf 52232641470535) (lf 3457297)) (node (node (lf 15944596496403) (lf 136355146301546) (lf 15944596496403) (lf 15944596496403)) (lf 1414163272302936090) (lf 1135028616763703500) (lf 3293515)) (node (lf 1384611) (lf 56630687883271) (lf 1630362445917470762) (lf 3187075)) (node (lf 129205167022219) (lf 14832738445) (lf 66528305913909) (lf 15704342556))) (node (node (node (lf 5033517067) (lf 15436636262) (lf 5033517067) (lf 5033517067)) (lf 16443154611) (lf 118211594469526) (lf 3424553)) (node (lf 12282159239) (lf 68723570860085) (lf 8634112179769926238370) (lf 3391835)) (node (lf 56628003266567) (lf 1646665) (lf 59930564993069) (lf 286736)) (node (lf 15906250925) (lf 13893165199) (lf 66528306077785) (lf 14362632278))) (node (node (node (lf 1171471) (lf 136353267253326) (lf 1171471) (lf 1171471)) (lf 101167352135846) (lf 1117012018962530504) (lf 3309875)) (node (lf 32437539397643) (lf 21475328056) (lf 1612345848116297798) (lf 3539303)) (node (lf 3288670247) (lf 58829979623499) (lf 1695919) (lf 16912449552)) (node (lf 1450033) (lf 63227757748243) (lf 68727329366077) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 63225878470707) (lf 102762974726248130400632852) (lf 3293443)) (node (node (lf 3422740499) (lf 15705350250) (lf 3422740499) (lf 3422740499)) (lf 136901614297257) (lf 68725718605909) (lf 3522881)) (node (lf 10403111055) (lf 1876169) (lf 136904835915977) (lf 3506547)) (node (lf 32438747488267) (lf 5436448843) (lf 134156727894226) (lf 1335324))) (node (node (node (lf 22541666230281) (lf 136351925076026) (lf 22541666230281) (lf 22541666230281)) (lf 8929061900174174208146) (lf 12617996333166656897046) (lf 3490073)) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (lf 103916399583387) (lf 1576312102422495310) (lf 3457359)) (node (lf 1482921) (lf 113812943986823) (lf 15906726091) (lf 3416479)) (node (lf 8633913991695749628042) (lf 52232104534031) (lf 112434676557187076642734132) (lf 11677319203))) (node (node (node (lf 10403045515) (lf 16241942642) (lf 10403045515) (lf 10403045515)) (lf 16443220149) (lf 66526426882121) (lf 3244331)) (node (lf 963870385950048390) (lf 4094009373) (lf 827491) (lf 3539291)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 110016824868412175078228012) (lf 12482723856)) (node (lf 26941189349415) (lf 5436465225) (lf 1693419988130267192) (lf 1876131))) (node (node (node (lf 43431850270727) (lf 15369683030) (lf 43431850270727) (lf 43431850270727)) (lf 100617260679318) (lf 52232909840411) (lf 3408183)) (node (lf 50031738707979) (lf 1597507) (lf 15638257891) (lf 3441003)) (node (lf 3825606697) (lf 58829979607051) (lf 7047094321) (lf 11677319192)) (node (lf 3288719377) (lf 133605092925651) (lf 1711436585126035516) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6a460c407089d 0x13da461c20b0402 0x13e2462c301060e 0x1dd2463c1230252) (w 0x230c2c348c98416 0x1bb63a386ec9197 0xb12466c7470d29 0x18b434f48cf8152)) (q (w 0x234e398872e91a3 0x1cc438748d58d32 0x82c17d48d78e5e 0x236e3a3866491b3) (w 0x184246ec50f0bb9 0x18ae31588df8e9e 0x238631787450c21 0x1d1c39548e38e56))) (q (q (w 0x239e376872a91cb 0x1932474c7470d0d 0xc4c09a86a90dc6 0x23b647185e091d7) (w 0x13f4477c6290de5 0x23ce0c2827891e3 0x199247ac8e311b9 0x239433e4665919a)) (q (w 0x23de1c6849291cb 0x124a47cc28104f1 0x1d1c38548fb880e 0x161c47fc74511fb) (w 0x1c1a480c50f0c22 0x4d42af86490e52 0x18e637286388abf 0xb1a383c15503c5)))) (q (q (q (w 0x1c2a481c0f1032e 0x8d4161490591b6 0x242610082fa920f 0x9fa485c69905f5) (w 0x143c465490d8296 0x24460d081e4921f 0x72489c5db0b0d 0x223a48ac12f0472)) (q (w 0x19c248bc87b068e 0x4d411386450e6e 0x246606d81208ce3 0xbd248dc28d04cd) (w 0x96c2e9491d85aa 0x7f428d8582923f 0xd8c1b4845483fb 0x178c46b85829243))) (q (q (w 0x24962a7850f1247 0x8ea284c50908a9 0x74c304492784a6 0x23a434a492983a2) (w 0x24b617b82b31257 0x24be314866b03cd 0x72498c5c10b45 0x1afa499c8490fae)) (q (w 0x1b9436049358e26 0x1a02336c66d0d83 0x1cfc34b49378c4e 0x24ee17c89398e7a) (w 0x1a2249ec7470da9 0x1f6c00e493f8e7e 0x12e444447db909a 0x219c00e4941912e))))) (q (q (q (q (w 0x1f2400e49438fe6 0x1d2c30847c9905a 0x12d42598326928b 0x12c41c28498928f) (w 0x12ec25e887a9293 0x1f6c043886a9297 0x253e314866a929b 0x1822497c92f0d35)) (q (w 0x51c27584ed05d2 0x236c39d4951828a 0x25561f3832692a7 0x255e40c84b91035) (w 0x256643f84b91119 0x723efc7df0039 0x124a4adc103020e 0x19f24aec30b061a))) (q (q (w 0x23542f0495f8e8e 0x258e4af869492c3 0x84c15a496584d6 0x13ac276860692cf) (w 0x25ae39886cc92d3 0x1c524b6c7470d95 0x1a7e34f85870c5a 0x1a52369c62d0da5)) (q (w 0x25c617c896f91c2 0x1f1640a87c50039 0x19ac4b9c7130e99 0x25d60f3866b8c22) (w 0x1af2337c62d0cdd 0xa3444346bd92d6 0xc9a4bcc81912ef 0x1cfc39e497b8962)))) (q (q (q (w 0x25fe0c4814892fb 0x1a5431786870569 0x1b2a4c1c2f91303 0x187433a46cb919a) (w 0x52230ec64b0452 0xc4a3ebc87f0fae 0x13b430449858d46 0x1fcc0a4498789d6)) (q (w 0x188c32747f39156 0x17042f74623826a 0x13b42e2897e8c9f 0x25fe09585ef0be2) (w 0xb2a4c4c4ed0b41 0x424090498b80c2 0x263e2048450931b 0x2646095812f04fd))) (q (q (w 0x42408281010fb5 0x265604281209327 0xc3422b4997820a 0x40400e49998612) (w 0x234090499b820a 0x267e2e085a0933b 0xbe24d0c2130589 0x1d1c35d49a3925e)) (q (w 0x269e39f86d6934b 0x110a4d4c5c10bd5 0xd4a369c6850da6 0xe3c24943538612) (w 0x22bc1f9888e9357 0xb5416987bc935b 0x26c61718970935f 0x26ce41c82d30f69)))))) (q (q (q (q (q (w 0x26d63dc82d31079 0x26de3d082e3101d 0x26e63db82e31171 0x724ddc50f09f5) (w 0x724dec7c10ff6 0x724c8c9991322 0x167a3e9c8450fa6 0x11424dfc4e709da)) (q (w 0x4ac0b849c18802 0x1d3e372874e9387 0x271627484ed0bd9 0x1c424e3c23304f1) (w 0x1d1c37d49c98c52 0xada4e5c72b0df7 0xada4e6c62f0d0e 0xa8a4e7c2d90342))) (q (q (w 0xbea151c2a5027e 0x24bc17d42a583fe 0x1cc438d49d183fe 0x1c5a345c68b0e37) (w 0x8cc16249d38e8e 0x275e49c82f693ab 0x5544e849d98bfa 0x277637d873a93b7)) (q (w 0x274c38549df8a6a 0x17f4313874093c3 0x964162472f8e5e 0x25f4396474184a6) (w 0x27962ef85f913c7 0xbda4f3c69505ed 0x7440dd49819302 0x266c4f4c2c50596)))) (q (q (q (w 0x184a4f5c0870116 0x2432289ed8e6e 0x66c0d189ef826a 0x16ae2d585e093e3) (w 0x1caa4f9c73f0e31 0x10d413449f593a6 0x1894395867f0bc2 0x19fe38b87190c5e)) (q (w 0x10c413488e50bc1 0x19fe33f85950872 0x1bba472c23313d5 0x22da38cc7190e7e) (w 0x199417c49eb851a 0x7fc16a89f783ca 0x1854309800893f3 0x18564be870c8c27))) (q (q (w 0x279a4fdc5a90b29 0x279e135867d0c5e 0x27f6344873f0ccd 0x27fe145828d0f31) (w 0x2032500c92b056d 0x1fd2501c83f0342 0x42424b4a05851a 0x18b63168690940f)) (q (w 0x482504c5a90bf9 0x55427e4a0b8186 0x4c427384d8941b 0x283e2a685fa89b3) (w 0x19fe10f85a90cfd 0x178a508c28d05f5 0x23f435d4a138a1e 0x23f6314869a8d77))))) (q (q (q (q (w 0x260250ac5a70c0d 0x23f4388498185a6 0x182a47ec2fb0e23 0x28662d38a17859a) (w 0x218a50dc21f1301 0x12bc4bd4a1d851a 0x173a50fc49312f7 0x258c1344a218852)) (q (w 0x182a512c2f71447 0x153450a4a2784ae 0xb1a514c591142b 0x42c24b4a2b891a) (w 0x28be3898700945b 0x1834303825f0b9d 0x28ce10f82b49463 0x1bf251ac54d0c0d))) (q (q (w 0x169c30446fd8e7e 0x28e62128412946f 0x28ee166854d0c19 0x79251ec62d0565) (w 0x4241654905920a 0xc2c186849a947f 0x1b1639b86c49483 0x1aca521c50d09ed)) (q (w 0x16a443c46b38e6e 0x22c04689bc948b 0x29262628498948f 0xb2c4f4c12d13d1) (w 0x293623185e29497 0x1c2a527c54f0bfd 0xbbc1624a5192da 0x22c01a812094a7)))) (q (q (q (w 0xcf4234832694ab 0x115252bc45708a2 0x126a52cc46d067a 0x153c2c24a5b880e) (w 0x297e39886f094bb 0x1262479c8f31385 0x12ac1934a618956 0x2996255849294c7)) (q (w 0x299e01a803908ad 0xf62534c427064d 0x1152535c0310072 0xd942284a6d8072) (w 0x29c61d6849694df 0x842539c1030241 0x14bc2c142118286 0x1322297c1e309f2))) (q (q (w 0x11b41934a75879e 0xd2422b4a7788d2 0xeac1b1832694f3 0x125a53dc4c908aa) (w 0xc9a53ec327084e 0x4f41534a7f88ea 0x2a0e53b84549503 0x16a42f089f50b29)) (q (w 0x18bc38b859093eb 0x2a1621183268e2f 0x17ac2f8825b0ba1 0x78c2788536950f) (w 0x1c2c33387010b06 0x1a3431786250c52 0x153c15b86870d12 0xba2312c1a105b2))))))) (q (q (q (q (q (q (w 0x12a4531466784aa 0x1a3623185e08d0f 0x4f410647018b52 0xf34227420d841e) (w 0xf365148534841f 0x28a628685a70bd5 0x2a26140850d0be1 0x1c2c33486f30a5d)) (q (w 0x1a0c31786270c52 0x143c135867d0d02 0xa82297c1550522 0x644294462784a6) (w 0x14ba314c5eb0bde 0x277c2ff46698406 0x1a0e51785388d03 0x160a4efc1190931))) (q (q (w 0x80c3124a8b89e2 0x25561f48954951b 0x215c3fd8a8d10b5 0x219c2b985770ade) (w 0x424256882d0f52 0x1d8c24d849301e2 0x7944a985fe951b 0x218a4a9c1a10a9e)) (q (w 0x11bc40a87870cd2 0x215c42d80c301b6 0x15cc2b78999089e 0x1d8c2bb89bd0612) (w 0x6c42684b91092 0x24ca334c011002e 0x9fa547c7db0972 0x1df400e4a9191e6)))) (q (q (q (w 0xc34334477d8f0e 0x21bc25d888c8cd3 0x18bc39d85fe9527 0x244f686a2952b) (w 0x10401e86a38626 0x3ac07680bd016e 0x15d42b884d693db 0x85410e89ee952f)) (q (w 0x180c12f85d29533 0x21dc25d88949537 0x4de09b801c953b 0x2a7e3ed84bb0fa5) (w 0x2a862f584ed150d 0x2a8e40d84bb102d 0x2a963c484bb0f19 0x9fa553c4cb0b41))) (q (q (w 0x12e44344aa9846a 0x181a555c94b10d6 0x2ab619384290ad6 0x2abe43f84bd10dd) (w 0x2ac63e984bd1265 0x1832559c2350595 0x10a43034ab5859a 0x212425e8844956f)) (q (w 0x21cc25e88829573 0x1d9c25e87649577 0x1ff425e87fe957b 0x20c425c8832957f) (w 0x21ec07d87ac9583 0x22bc0aa880a9587 0x19f4134826b043e 0x18be17d86950c5e))))) (q (q (q (q (w 0xc2c1868a8d0cd1 0x220425c888e8cd3 0x1ffc25c88008cfb 0x1e2c25c878c951b) (w 0x11ec23f8114958b 0x2b1e2c285390126 0x2b263fa828b0efd 0x2b2414581550f25)) (q (w 0x17fa564c26904da 0xbba565c54f0946 0x135a566c60304be 0x2b406f44d789ce) (w 0x2b4624d8a5b159f 0x11421a7c365069d 0xe2424c4ad3880e 0x167a56bc4b115ab))) (q (q (w 0x100c24b8ad9885a 0x1e84169898295b7 0x1f043fd899b0fee 0x12b4305499b81e2) (w 0x148c23885ea95bb 0x17ac0c885ee95bf 0x29be537845695c3 0x258e134896305f5)) (q (w 0x126a30ec61d0269 0x8d42d24a7194e2 0x2b962d488ec95c7 0x1204573c9a70e91) (w 0xdec3514ae98c22 0x11bc228437586ea 0x124c033839695d7 0xb8c17b4aed892e)))) (q (q (q (w 0x95c2cd85ce95df 0x25864b082f695e3 0x165a579c1090589 0x1b52158c53b0562) (w 0x14d254ac481152a 0xfbc3514af58a9e 0x11cc53f4af787ea 0x95c12f82c294ff)) (q (w 0xc9c1fe839495f3 0xd1c22b4afb8616 0x2bfe14d85e295fb 0x8d42d04b018efe) (w 0x2c1610985a29607 0x2aca583c2c50fed 0x1d3c3684b09836e 0x1d24308474f8c22))) (q (q (w 0x1cf439f87489617 0x2c362fc873d8c22 0x1b72355c6ab0625 0x25cc379462b8c56) (w 0x143c4b9c4f70c22 0x2c461ed84c8961f 0x143c27b88e70bc5 0x21c0904b13900e)) (q (w 0x2c5e49c85fe962b 0x1c4c58cc74d0c21 0x2c7629e859e9637 0x1322368c6e50da1) (w 0x128c3d04b1f87d6 0x10a42168b1e9643 0x15bc58e8b238642 0x2c9e1ed83c2964b)))))) (q (q (q (q (q (w 0x184415c862d0ea1 0x1f043fd895a9653 0x237446b858092b7 0x1a12595c8070a1e) (w 0x9a43a886858d42 0xb643d04b2d8c22 0x113c01b8450965f 0x2c8e2b78b229663)) (q (w 0x1dfa599c3310ff9 0xb6415a4b3588c6 0x2cc41a8844e966f 0x2cee23786289673) (w 0x17e259ec46f0991 0x1d143a3873b1642 0x12ec40785a70c22 0x15842b787fd163a))) (q (q (w 0x2c9440287fb064e 0xd44e14b1d8a9a 0x200259fc27704f2 0xed41d78b1d0926) (w 0x20143fd8b25064e 0x2c962128628963b 0x2d061da83b30991 0x2d0e1ff846f064e)) (q (w 0x1ffc5a2c74f0879 0x11645a24b4787da 0xfb41da83b30992 0x2d262b78abf0ffe) (w 0x2c961938a7f1649 0x1ffc2b78b331691 0x2d161988b449667 0x2c745a18b331649)))) (q (q (q (w 0x2cce40388050ff6 0xa445a1c8e30bc5 0xf843ad4b498fea 0x1d1c38585811697) (w 0x200425d86110e8a 0x11dc406850f080e 0x15342b784c90ffa 0xecc1da8321163a)) (q (w 0x23fe47f8610969b 0x2d3e38588c30b05 0x2cce4038b331699 0x108c5a6c56f163d) (w 0x201459983270842 0x13da58ecb1d0ff6 0x2b413c4b338a1e 0x171411785a096a3))) (q (q (w 0x1a9e353831296a7 0x1a26344873f1615 0x15b458e4b55856e 0x2d5e2e08606963b) (w 0x1fec237856f1671 0x29961c48a6496b3 0x12d45ab4b5b9002 0x6242944b5d901e)) (q (w 0x232a5b0c5f116bf 0xfbc01083750a22 0x1c2c21e844307ea 0x1cc436687450e8e) (w 0x1afc1e483c30e96 0xfd6198874d0e26 0x18a4366c5a70bf9 0x2d2c1fa8459136e))))) (q (q (q (q (w 0x201440187bf0ff2 0x1d143a3873b0be6 0x2afc59088070c22 0x2d643ff856f0ffa) (w 0x20143fd832716b6 0x20143fd832716ba 0x132c27b43f5963a 0x1aa635483128e9b)) (q (w 0x167a5a5c29b0efd 0x237427b85a70996 0x1d1c398872b0de2 0x1bc628787450e96) (w 0x167c2d282570ba5 0x203414d8b128e97 0x20142f9874b0996 0x115c06d8b489627))) (q (q (w 0x143c25d8b130652 0x1dfc5ad8807101a 0x15bc3fe8b3908b2 0xfd440287fb064e) (w 0x1ff419889729627 0x203428784b90ade 0x17cc3a584cb100e 0x2c4c3ff880507ea)) (q (w 0x20143fd832716b6 0x116447185dc92e7 0x15bc3fe8b390976 0x2c744a386070b4e) (w 0x203428788050ff6 0x25cc407880707ea 0x287e1c48a1e9627 0x2034378c6f10c21)))) (q (q (q (w 0xcc43ff880d166a 0x1ffc546856f0ffa 0x203c50f88011626 0x1fec193880712e6) (w 0x2ce21fac3f5100a 0x1b9436e497388de 0x201453f86288dbb 0xfd42e183210ff6)) (q (w 0x2c4e086849a943f 0x1b5235fcb1b0d7d 0x23d440346d5919a 0xfaa58dcb35119b) (w 0x2d662648b498642 0xfd2591cb2307e9 0xcc43784b5b88d2 0x1164403856f0ffa))) (q (q (w 0x287c4068b5b0ffe 0x1ffc1988b0e8de3 0x2d6e4068b0f900e 0x2d6a5aec4b30c0d) (w 0x15bc3fe859f0996 0x287c3fd856f1672 0xad2378c6f11646 0x11a459c46898d12)) (q (w 0x15bc3fd8abf143f 0x201a1fac3f50de2 0x12a447b46f19666 0x2b9c2414b23951a) (w 0x2d6e07d8ae78c22 0xf0a5b1c9470c0d 0xd1c2274b658662 0xfd62b683f496cf)))))))) (q (q (q (q (q (q (q (w 0x10845b4c423163d 0x2dae1fa856f0642 0x1ff440084bb161d 0x3c45734b0f8ade) (w 0x1ff440084bb16db 0xb2c5ad87f696df 0x200425d87a116de 0x15bc24e83ed0ffa)) (q (w 0x1fec5b583270956 0xfd42ce8547100a 0x2dc606c845496df 0x1d143a3870b121d) (w 0x12ec26483db0c22 0xa4413c87f496e7 0x1d1c39585e30502 0x11243bf86110e8a))) (q (q (w 0x12ec5878b7308b2 0x132c2b787fd1002 0x201c28783f50b3a 0x2cd421e4b0f96de) (w 0x1bc437987130d9e 0x101c3ff8abf0662 0x1ff440383ed161e 0x1bce1fa84cb0ade)) (q (w 0xcc42b78abf168d 0x18a459d84590ffe 0x20142cc86f3101a 0x15bc3fe880707ea) (w 0x9fc0c281708de7 0x23c090417184f2 0x2b45a3c0b1161f 0x2dac208800d0026)))) (q (q (q (w 0x2dae2b783f50ff6 0xbda5b7c29b12c1 0x1fdc4db8235140a 0x1a5436b848301f6) (w 0x1d143a487470e7e 0x12d43d0849d0c22 0x166c59d880d0daf 0x1fec1ff832707da)) (q (w 0x17f23a4c801100a 0x1d1c39d8b75936e 0x5c25bbc80f0e8a 0x5c622a827f0072) (w 0x12d424e8b770c21 0x20143fd83ff064e 0x2dac3a485a10b4e 0x15bc3fe88010976))) (q (q (w 0x2bfa3a4c6f307ea 0x18443a287470e56 0x143c5b984590efe 0x201c2cd8b3b101a) (w 0x2bfe40288010976 0xbea5bbc3290791 0x230c3bf8b798516 0x1f040b88b7b8fea)) (q (w 0x5c63a287470d2a 0x1a540b880db16f5 0x12ec30887450e8e 0x5c62b787fd1002) (w 0x11bc3a2c8cd1019 0x16842d3817108b2 0x12ec5b5874915fe 0x15bc3fe83f51002))))) (q (q (q (q (w 0x2ca43fb41718de6 0x3c40cb82130582 0x9e401a82768e8f 0x26dc15b87f68e93) (w 0x1a842e086910212 0x184458d8751101a 0x16840cb85a701e2 0x12ac2a584990e8e)) (q (w 0x1ffc55f83270712 0x20140b884070806 0x15bc1fa8b1d0ff6 0xf6c48741718de6) (w 0x136618784d88d23 0x8fa26bc13109ad 0x4ac0b7423f825e 0x1046186841082df))) (q (q (w 0x17422e7c4ed0b9d 0x4c426d45d189da 0xd56184835489b7 0x8f21a6c3090699) (w 0xc3420a423d825e 0x6e609681b8882b 0x6ea0dec12d0379 0xc2c1ca41bb825a)) (q (w 0x103e186840e872b 0x105a209c30d0825 0x4ac0b94417861a 0xd46184835082e7) (w 0x247a11dc12f0475 0x13b42e946f389da 0x6fe09681be8ba7 0x15aa1ccc30b0731)))) (q (q (q (w 0xc2c1cb456b89d6 0xe4e1858392872f 0x149a1cdc30b0735 0x13a4292452789d2) (w 0x14a627485288a4b 0x159a295c4e90a55 0x13ac2b4456789d6 0x1d1e09789268ad3)) (q (w 0x28e23e0c087148d 0x13b451048cd861a 0x247e0988a96921f 0x2bc21a7c309069d) (w 0x10b454d492789da 0x6a609281a89443 0xcea2dec4e50b79 0xc0c1c1433b8602))) (q (q (w 0xe0618183808707 0x14720d5c1250355 0x13942df451d89c2 0x16ee27285ba8b7f) (w 0x89a114c1270451 0x49c1124227824e 0x56e091815a844b 0x69a1fdc30507f5)) (q (w 0x48c0af41a7824a 0x576091815c82bf 0x134219cc3010671 0x4a426744d18252) (w 0x134e09484d2899f 0x295a338c1270ce1 0x4944f84a399332 0xdd6181837493e3)))))) (q (q (q (q (q (w 0x2392523c30515ed 0x187c00448e58032 0x188631080088c3f 0x2230bc6170011) (w 0x186c00446198c32 0x186e32281348013 0x4d2322c6470269 0x192c09a46478c92)) (q (w 0x4d632681348c93 0x60a325c6590305 0x198c0e641838cae 0x193633c8250839b) (w 0xc4a128c67b04a1 0x1b2420f43138d4a 0x12fe37084be883f 0x190a308c7510c21))) (q (q (w 0x1cfc0e646438e7e 0x193639f864c839b 0x18f220fc73f083d 0x1cc40c1463d8e62) (w 0x94639882508307 0x192a31bc7130c6d 0x1b9431f464b8e26 0x18ee350863a8c7f)) (q (w 0x1ab232bc7370dcd 0x1cdc32846598e6e 0x196e39b865a8ca3 0x1972331c7390ce5) (w 0x1ce430b465d8e72 0x191639c86448c2f 0x18c2189c7390625 0x1ca430c46318e52)))) (q (q (q (w 0x191e39486468c33 0x22339c7290d4d 0x1c2432440098e12 0x18ce37186328c93) (w 0x187a33cc6e30d6d 0x1b8c354461f8dc6 0x188634986208cf7 0x72095c12b0039)) (q (w 0x4c400e413b8276 0x4b6096801c8263 0x72097c12f0039 0x1f3400e41398272) (w 0x1a863f1801c8d27 0x72352c7eb0039 0x1fbc00e46a78f3e 0x1ab63f3801c8d53))) (q (q (w 0x52200ec7590039 0x540a4400f801e 0x6600c8148802b 0x13420a4c7cf0291) (w 0xc1c26744d1860e 0x134e18384d2899f 0x133a268c4df09a1 0x137c26944cf89be)) (q (w 0x1ade42987de89a7 0x136a364c30f09ad 0x139c48f44db89ce 0x1b8e21289268dc3) (w 0x4c2372c4ed1441 0xbfc3494131861e 0x526429814885ff 0x1a92349c8570d41))))) (q (q (q (q (w 0x1ea435346a190be 0x1a9e43186a88d4b 0x72354c85b0d59 0x234472401d8ec6) (w 0x117c22d867a8d5b 0x1c261d684c88dcf 0x2c0213dc27b0fe9 0x15b40b8471388b2)) (q (w 0x153c59a8b2a82e3 0x2d92394c3db1012 0x1ca43ff473186f2 0x113c1e88b388e53) (w 0x1324407880d0e52 0x10a42e385c3085a 0x1fec26b859f0b4e 0x2d8c407472982e2))) (q (q (w 0x143c2c0854d0a9e 0x5c440488050ff6 0x2724592880d0e6f 0x201419384251632) (w 0x13241ed88070ff6 0x108c1ff8421151a 0x1fec40283270e52 0x1ce607d8b368e53)) (q (w 0x5c43fd84d70b3d 0x2bb42148a748e7f 0x100c254859f0926 0x135c40283270e52) (w 0x4ba394c1710ff6 0x1cda3a8c015001e 0x1ce43d0473787b6 0x13223accb0b127e)))) (q (q (q (w 0x2c644e487370dae 0x230c4cd81208daf 0x11341a487fd0f82 0x1f0426483ad07b2) (w 0x1b5c25d87fd07ce 0x1b5e059821307da 0x2bbc17b8a17101d 0x18444688a050f42)) (q (w 0x1e7e16982f68e6f 0x1fdc3d087cd8536 0x18444688737046a 0xa6c492880e8e6f) (w 0xf641d788c316c6 0x1cdc25d87fd0f82 0x111c26384c30efe 0x2cc20886d708b2))) (q (q (w 0x1fec26b88050b42 0x1ca419081711012 0x203439f88071002 0x1cde1bc8ae88daf) (w 0x16823e7c8050c51 0x11bc3efc4110166 0x135c36b873f0f9e 0x5c439483210ff6)) (q (w 0xf9c5b987fc8daf 0x20143a584b50992 0x23aa39fc80d0642 0x135c39f435d86ba) (w 0x5c439488070ff6 0x1f3e1f385788e7f 0x1dfc461829b05f5 0x201c46e873511a2))))))) (q (q (q (q (q (q (w 0x1f8e40685a708b2 0x1cfe40086d70e7e 0x2b223f3c9e311b9 0x238454684510186) (w 0x1ce43fb82350fea 0x1d0c39d86850c5a 0x84c2e0880f1002 0x1cfc3fd84d70b4a)) (q (w 0x17f23f5c1710dae 0x12743d087eb05c6 0x1cfc2e0880f0b4e 0x1afc39847eb8dae) (w 0x1ff459c84bb0ffe 0x1fac26483db07ce 0x1fec4048801100e 0x14d235fc1710e52))) (q (q (w 0x291c09a837f0aaa 0x56427a832f0cf6 0x110c1f78179050a 0x32c21f8b2d04da) (w 0x1b4434282350fea 0x237c30887f70dfa 0x2a343bf87591616 0x1afc22c846f0ffe)) (q (w 0x1fe440185a50426 0x201c3fd84d70f7e 0x20244008729073a 0x1cfc2e0880f02e2) (w 0x2cbc2fe42858dae 0x1940dd432f893a 0xb14161814307df 0x13d64a386e50ba6)))) (q (q (q (w 0x1afe00680ad1521 0x292a39fc1d105dd 0x13d23acc0130162 0xf6227ac7fb100a) (w 0x102c3e086f10652 0x12ec54685330ffa 0x1bb447082b7090e 0x1d0c39d862d127a)) (q (w 0x1fdc19780fb05b2 0xec43d0880f09ea 0x1fec24e83ad128e 0x20244008321100a) (w 0x166c1f685a702e2 0x1f3c264432f901a 0xa140b8832f09eb 0xbe2197c7290dae))) (q (q (w 0x1d0c46186f191a2 0x127440789b70bfa 0x1fae47f85848f9f 0x13d23f7c7110b09) (w 0x1ca419785c10f9e 0xcbe36b85a702e2 0x1f3e19787e30dad 0x10fc06586bf0fe9)) (q (w 0x10443bf88df0da2 0x1f3c23787ff151a 0xfb42cd832f08b2 0x1b5c3948321050a) (w 0xb345b7877e850b 0x2014406874b0c1a 0xad2197c59f0b4e 0x24fc08487f705aa))))) (q (q (q (q (w 0x2cf44078abf1616 0x132422c832f0b82 0x84c1c283af0756 0x167c2d2849301e2) (w 0xc843fd84d714e2 0xe2c24c432f8956 0x13223e7c1090daf 0x12ac27a47e388ee)) (q (w 0xf9c5a287fc89eb 0x247e3e083d891cb 0xca419887fd070a 0x2396472874f087a) (w 0x84c065827f0fe9 0x23a44b682b50882 0xb4c53582f90d2a 0xca41a987a10fee))) (q (q (w 0x3c408481191186 0xe143e0849907b2 0x1dfc4728abf07ce 0x10343ff84f508b2) (w 0x201c19783ed080e 0x1ca414284ab02e2 0xcbe3428268850b 0x169227ac42315b1)) (q (w 0x2bd2394c5a1084a 0xde4472cb19145e 0x266e2b987fc924f 0x2004265880f124e) (w 0x2d9c3fe49279012 0x249c4f1c4bb151a 0x12cc21184f51002 0x69a493c4270952)))) (q (q (q (w 0x2bd44074a0581fa 0x28bc29a854d16ba 0x285e1bc84cb1632 0x285c21483bb16b1) (w 0x20241dd8aed1002 0x1fec4028327124e 0x202250bc171050a 0x82c2c248e591ca)) (q (w 0x266a52bc70b1443 0x2d6250bc285142e 0x285c2cf89270852 0x1fec4028327050a) (w 0x285e142857302e2 0x26143308a050c25 0xcac0e383a70cf6 0x1204244804f0666))) (q (q (w 0xf1c1e185350a76 0x237c49a8a2f0dba 0x1efc3fc88031632 0x108458f466186f2) (w 0x20141938927142e 0x28160b882850ff6 0x285e30581d90ad5 0x15cc5024a9796ba)) (q (w 0x3d43d04a05850a 0x1ba4199804d0c3e 0x13441e383c30912 0x237c33089350dba) (w 0xde43df87f91632 0xffc57688008cc3 0x1fec3fe8abf0976 0x5c44938a050ae6)))))) (q (q (q (q (q (w 0x1fec4028327050a 0x28164618584924f 0xb843114a9b87b6 0x35c068813085c3) (w 0x2b6647f85809593 0xbea574c9c90b09 0x2b42084af192de 0x134431086ea95ef)) (q (w 0xf843f782f895ff 0x1d6c46182e30fdf 0x2c060b888090a9e 0x1e8258dc6150bf5) (w 0x2c06142899b1602 0x2c7617d88d50bc5 0x5400c800f1379 0x2cbe1f685a29657))) (q (q (w 0x198424084a10f41 0x9403d832b148e 0x269c36083c70786 0x1ff458588df06f2) (w 0x13241ed83e70eb6 0x20241ce87bf1006 0x13bc2c48477096a 0x249c0b88321050a)) (q (w 0x1ee580880f0ffe 0x16142b983e10ff9 0x230c17c869b1392 0x182c2a682cd0eb6) (w 0xa1403d85c116ae 0x249c580880f096a 0x5c606d845480f7 0xb34330c8c312e1)))) (q (q (q (w 0x2cde006810e948f 0xa6c5a2c8c315e1 0x2cf25acc77f101a 0x1ec5ac8b570766) (w 0x249c580880f096a 0x6760ce88ea80f7 0x9e2553c213154d 0x23e2580c23701a2)) (q (w 0x153c3f548f98426 0x115c1a589bc8fd7 0xe025b2c1190206 0x1e8202bc53700ae) (w 0x19825b5c29b15de 0xfb424b4b73936e 0x8d44f48ab296f7 0x2df61d5849293d3))) (q (q (w 0x17045bfca470c15 0x20042558b5916e6 0x266a03dc92700f6 0x2afa4cdc8010976) (w 0xd2c22b4b818ae6 0x124c1c58b649707 0x12ac5c0840714e2 0xa14493807b1336)) (q (w 0x1fc19a83c880f7 0xdd61fc8374866b 0x1d0c4688b4b05ed 0x202c2d489b70bfa) (w 0x1274259880f00f6 0x1fec4028327101a 0x266e4f18800924f 0xc9c21684270c51))))) (q (q (q (q (w 0x278e49387fb100a 0x2a562a783791529 0x15b42b988090ffa 0x2d2e40783f3136e) (w 0x2d2c3ff8503089d 0x109c24e89e30bd6 0x200421684230966 0x1fec40283270952)) (q (w 0x278e493807b1016 0x278c546899b1675 0x10b421184a9084e 0x249c3fd8805064e) (w 0x266e36e86f4924f 0xbf24f1c96f05ed 0x2d963a18b4b91a2 0x17f25c0c4250c15))) (q (q (w 0x16a425182e31276 0x203a5c3c8c3170b 0x2e1c330854d156a 0x1c2c49387a11536) (w 0x132403d880b11c2 0x2a6a55ac80d124e 0x1a5438582f91476 0x178251dc8c311c2)) (q (w 0x16a425182e30e5e 0x234c50988068e5f 0xbf42b586990ada 0x182c30382cd03b2) (w 0xa6c461872f101e 0xb344f14b878f42 0x10a45c3877e9713 0x20141938ab508b2)))) (q (q (q (w 0x202c40689270ff6 0x169c2c84ab580f6 0x2e2e2b68806970f 0x133446e89cb15e9) (w 0x42424c49cb8b52 0x2dae4b78b6a971b 0x114459880a91379 0x2e3e249849700ce)) (q (w 0x28ec5b94b9187fa 0x2b7251dc9270992 0xa6c5b5880f1712 0x200451d84290efe) (w 0x1fec4028327156a 0xa6c47e4a3b901a 0x13243bf86911186 0x2dae2b98806956b))) (q (q (w 0x200425d87fd156a 0x2e265c88abe956b 0x1a6c4e4869116d5 0x1d6c3bf829b11b2) (w 0x1a462648ab51712 0x1bec4078a350a69 0x25842c686950b52 0xa6c169898105ee)) (q (w 0xdcc03d880b101a 0x42440487f70f42 0x125c591877f01e2 0x10a45468abf0926) (w 0x1a4422c84690842 0x1fec40283271476 0x203a348c80d124e 0x15644754a358b52))))))))) (q (q (q (q (q (q (q (q (w 0xb544b04a3b8ab6 0xb8c5b74ab58536 0x11cc4938b4c9647 0x1a443fd8805064e) (w 0x2c7e2398b1e969b 0x2dae3fd8805064e 0x1ffc52b83f30e2d 0x18a422784cd0b4e)) (q (w 0xf442a78807164a 0x2dac26483db0ae6 0x11cc493807b1016 0x1a443fd8805064e) (w 0x2d3440488010eb6 0x285e50b86068e2f 0x1c5c4078a578b96 0x20141938927169a))) (q (q (w 0x124a38bc6910ff6 0x2c7c2b983cf164a 0x11cc49387170992 0x1fec40283270d22) (w 0xdcc07884988d23 0x249e16a89708e2f 0x2b2a58fc69f05f5 0xbe2592c2e31276)) (q (w 0x2cc35f469f8d3e 0x2c2c4be8b748d7f 0x2dae12f85ce969b 0x1b624d0c0f11341) (w 0xcc22b46d98e36 0x181c5b5860c96df 0x2caa5bac3b316d7 0x109c55b4b2b900a)))) (q (q (q (w 0x3c407d8b06956f 0x2ade55b8b6a9713 0x10525c8c54f0bf1 0x2e4e22a844f015a) (w 0xccc22180210795 0x2e562e485a08667 0xfea5cbc3ed0b3d 0x2e662c98591014e)) (q (w 0xf241e180510705 0x2e0e06e8b829737 0x14d25cec32908a9 0x2e3a5cfc3a70742) (w 0x188c37c4b8f880e 0x2e861a0844e8df3 0x2e8e16582e70375 0x2e96305859b0589))) (q (q (w 0x11525d3c25f0ba5 0x95411e4ba98696 0xb2c5d6c2c71757 0x2ec61a18326975f) (w 0x16825d9c21304d1 0xbea2e4c5c90462 0x2c42094bb58d2a 0xe245328bb78932)) (q (w 0x9e25dcc3210956 0x3c44b34bbb815e 0x24724b3c4970b46 0x10f25dec2090532) (w 0x2cc3ac4bbf8662 0x2f0632b84d08eb3 0xbd25e1c2050269 0x16cc51d82990412))))) (q (q (q (q (w 0x2f162ff85fd0b6a 0x2f1e1ee85590b01 0x2f2618e83631725 0x2f2e18e83411725) (w 0x2f3618d831d096d 0x2f0a5e7c3ed0b29 0x23b417d867b0b5a 0xa6c28d85190b56)) (q (w 0x1efc3fc8803169e 0x23444a288d311c2 0x15f417d4b4f8c22 0x11645a7829b0e26) (w 0x23444a288d30efe 0x272450247138c22 0xe5c24c4a059632 0x104c00980b1169f))) (q (q (w 0x82c2c34bc395da 0x2f4e11a827697a3 0x28664768a1905ed 0x6a25eac5a70bd9) (w 0x2ea25ebc6470cbe 0xd0c5b84bd981b2 0x2bee1c88afb137a 0x26125edc367150d)) (q (w 0x1152359cb9b0d66 0x102457d4bdd8686 0x201424b849915ae 0xfb41b983cc95f7) (w 0x8fa1e6c4970932 0x2f7e13f827d04a6 0x17ba5f0c0d702da 0x1dc5bb4be388b2)))) (q (q (q (w 0xc9a5bbc12108aa 0x6e2235c47108d6 0x3745d44be580ca 0x2fa62168a8697cf) (w 0xbda5dbcbb70925 0xb5417c4beb85aa 0x614139816e97db 0x2fbe22a850b006a)) (q (w 0x2fc62e6829d0bd9 0x2fce2b182e70c19 0x2fd62e682e50c15 0x158430682bf0a95) (w 0x8f25fbc38915ae 0x2fe616182c7015e 0x2a1a5fdc56d09b1 0x2eda5fec31d06d6))) (q (q (w 0x1a441e1831d06e6 0x2ffe3ff8bb90662 0x69e30d865b034d 0x2ea40e884d90a95) (w 0x4244ad811905d2 0x18342e683891772 0x2d642b08ad70c0e 0x30064008b73095a)) (q (w 0x237c3608bff1715 0x2dcc25684c907b6 0x46457d4bff9002 0x30043488bff1242) (w 0x2dcc25684c90776 0x2ea42bc4afb9002 0x12645db811912b6 0x13241dd83210756)))))) (q (q (q (q (q (w 0x2bec4008b73095a 0x251438d859092b7 0x2fbc40384cd1753 0x2f0c2f585f10b4e) (w 0xc741b5836307da 0x136c4ad869115da 0x12b42648afb1012 0x202c1dd87fb16e6)) (q (w 0x18324adc80116b2 0x2dcc5db83af148e 0x29fc239846f0956 0x20143fd880112b6) (w 0x8cc13f495b96b2 0x2ffe12f85d095f7 0x1484600c29f0be1 0xc7419086909807))) (q (q (w 0x1aac22e877e980b 0x301e3fc880307be 0x301c1e480770241 0x9c31080c301e2) (w 0x10f422284fb013a 0x1542b688070662 0x2f1c59084830902 0x1b0436886dd14be)) (q (w 0x238446f89450e16 0x1fe44028a870a1a 0x203c6028b590f7e 0x1564ad880b07e6) (w 0x2761d583ad1679 0x2f1e294813f0ba1 0x2e4c1b3856d1676 0x201402a87ff150e)))) (q (q (q (w 0x30145ac895b08f2 0x1dfc06587f480ab 0x17342f7829d180f 0x1a442918b2a9813) (w 0x9ea605c5610ac6 0x17942ca821304ca 0x9960a580c30b4e 0x120449483730a95)) (q (w 0x181c570849d1656 0xfcc6048c0b04ca 0x301a132c50d09f6 0xdcc244427b853e) (w 0x1e843fb854b01f6 0x158c3068bf303a2 0x120c5c487a0980f 0x2cac603849d0c06))) (q (q (w 0x169c2ca821304f6 0xfcc60485eb0be2 0x297c38d844504ca 0x237c4a286d10dba) (w 0x15b440384d90662 0x2d64405895b07e6 0x1c2c5e8426580aa 0x2cf41ed875b11c2)) (q (w 0x1fec2868367128e 0x11e45c98055100a 0x9943ff8c0512b6 0xa045a2405596b2) (w 0x15602a8b590be2 0x2c8439b858b0bf1 0x202c47088e50e76 0x20242a7895b06f2))))) (q (q (q (q (w 0x1ffa132c80f00aa 0x9ee19483311726 0x9944a38b111195 0x238438587fb100a) (w 0x162e5ac850d0a3e 0xbdc16682ad160d 0x12242ca80f10426 0xa042f585a707e6)) (q (w 0x1b7447086950be2 0x202c46f89450e36 0x20244ad83790b16 0x2cf2156cb5900aa) (w 0x2fbc4a38329164e 0x1b0415687ff1796 0x136c23c880511be 0x15440483790ff6))) (q (q (w 0x162c2f8826512b6 0x15ec29a426596b2 0x297c37e83c309ee 0x237c4a28b0b0d82) (w 0x99440384cd04f6 0x1544048379180a 0x156405895b08f2 0xd3a132c3f106e9)) (q (w 0xfcc5df427b806e 0x1ffc5c582ad8e9e 0x256c02a845908de 0x1a8a1bacb591016) (w 0xcac3d080f90942 0x10fc21e8489018e 0x1b0436886dd0666 0x20241bc873711be)))) (q (q (q (w 0x1ffc3bf83f306ea 0x116453f846f073a 0x1fec405895b00aa 0x1efc3fc8803100a) (w 0xd9c227405596b2 0x6c4161433387ea 0x10342d24375846a 0xfd60ec860a87e3)) (q (w 0x12861da83af0925 0x11aa2c5c4b116ad 0xc9a3a7c4070942 0x8d416243b18762) (w 0x171411885a29197 0x11ac3a7858a91cb 0x1d3e08482c68b17 0x202426b8b970e6d))) (q (q (w 0x9c459687f492b7 0xcc45c54b078426 0x1f7e3ef859e964f 0x1e84470869515dd) (w 0x11d42f78281101e 0x2cae5ac805500f6 0x203c59585a71699 0x2d1611a8b3e9657)) (q (w 0x2002583c0c3160d 0x2c86595880f1642 0xe9c35984a50f41 0x200c46f8a050d82) (w 0x11e440783570ff2 0x1324593852d07b6 0x12745908b8f0ffe 0x15403d84751656))))))) (q (q (q (q (q (q (w 0x153c50246b396b2 0x13241ed86b31012 0x11d44078b2b093a 0x1ace5ac805500f6) (w 0x5c62f5836702e1 0x1ec23a86b30b82 0xb2a502cb5900aa 0x3c407d87f70a8e)) (q (w 0x1b7410984830b42 0x28143fa88df165a 0xccc22a83ed0186 0x1e842f7828106ce) (w 0xdac26484ad1002 0x1ec23a85c10bd6 0xcce3598b5900aa 0x5dc26986570c35))) (q (q (w 0x13ec27b82df05b6 0x1a5452f82f705f6 0x1ffc19888e1128a 0x16243df88030666) (w 0x201c2f782810a1a 0x17042f587a10a3e 0x2d6402a807b08ea 0x20044ad852d0d66)) (q (w 0xdac3fd84c9095a 0x1acc2e085eb0a3e 0x2d6402a807b08ea 0x17ac1b584c9093a) (w 0x1ec23a86b30b82 0x2eda02acb5900aa 0x23da199c8f70842 0xebc30346b38842)))) (q (q (q (w 0x256e1c28bb691ef 0x281618e85cb0c51 0x17aa52bca57064d 0x15845b54b2186d6) (w 0xcf45c94b27864e 0x109c3594b2b863a 0x2d3618986ae8d67 0x2d6610282090c45)) (q (w 0x145628a815109f1 0x16ea120c2410ce1 0x29a25c4c67b0e4a 0x1b742424b8b875a) (w 0x15c57a4b8f91be 0x102c06a845080af 0x2efe2058450972f 0x1682542c3ad1509))) (q (q (w 0xf4c24a4bd18426 0x101424b4bef88ae 0x301e10f8a24880b 0x1052604c1a50a75) (w 0x2b45b34c0b8842 0x2bf2606c34708aa 0x1c7a57ec0b10152 0x169c2ca4c0f8da2)) (q (w 0x1f0608187c09823 0x1d162d385c10e89 0x1fda609c3210ad5 0x252407882bd0d12) (w 0xb340ec82130ad6 0x1ff4303860b0b42 0x305626b874500aa 0x10f260bc3f3087d))))) (q (q (q (q (w 0x16a44b04c1987e6 0xcf4205844e9837 0x256e255895a983b 0x29fc23784ab176d) (w 0x101c19e844e983f 0x16442d38b7e9843 0x2024403871b099a 0xfcc2b78573128a)) (q (w 0x11d423789470ffe 0x1fec40280550ffa 0x251c5934b7f96e6 0xe74389880c964f) (w 0x9da389c80b0d22 0xa442cb87f50426 0x11b43ff877f07e6 0x178c0a582810e26))) (q (q (w 0x234c266850f09f2 0x20244038a5f0e36 0x20342b78573128a 0x202c02a87fd16fe) (w 0xb12389c4591002 0x3ec10987f7148e 0xfcc241859701e2 0x1ffc36e871b099a)) (q (w 0x237c4a28809100e 0x20042b785731656 0x1e844058947093a 0x30144aa87130992) (w 0x1543fe87fb100a 0x1d143ef471396e6 0x11b42b7857309ae 0x1543fe87fb08b2)))) (q (q (q (w 0x1c4c03d8b73180a 0xa045838a588f43 0x17042f787df0b42 0x1c4c03d8b73180a) (w 0x1fec2b984d70f42 0x291e02a87fd0ade 0xfb42408373123d 0x247e19e8c1d089e)) (q (w 0x1ffc3ef8b350e89 0x203446f86dd123e 0x15bc2b984d7148e 0x25543d084c9093a) (w 0x201402a87fd180a 0x1ec5b988010ff6 0x173c56e44d78e26 0x2dac2b5814303b2))) (q (q (w 0xf62389c4ad14fe 0x2edc24984470f82 0x132438983851292 0x2dcc26b84ad0ade) (w 0x1fec4028c0512aa 0x3052389c0550ffa 0x15bc22c87130ae6 0x2dcc26b84ad0992)) (q (w 0x1543fe8c0512aa 0x17ba02ac8050ff6 0x1b0438144d78b9a 0x1d161f38a7e8e27) (w 0x120a3d0c4290ba1 0x2b409547c181f6 0xd2422a491f806a 0x186c32d81aa9293)))))) (q (q (q (q (q (w 0x291e0d982c68cb7 0x25c2583c19703c9 0xf4c24d4b3585a6 0x209a1e9c40908ae) (w 0xb4c17c4b738536 0x3056032812c96ff 0x20a260ec96f1239 0xb642ff4c2385c6)) (q (w 0x146428d8a3a984b 0x30a62ac8584984f 0x2972615c1b70595 0xa4c17b47118e22) (w 0x42424d4c2d859e 0xb1c12a82ca985f 0x6400a87c49863 0x308c3d14c33903e))) (q (q (w 0x3c6194c23896a 0x10a4210859e9867 0x30de2108410986b 0x298a199c38d0665) (w 0x2c42494427884e 0x108457b4a638932 0x41408087c495ef 0x30ce40f8c329873)) (q (w 0x2c7261dc2390589 0x30f61008b1d8a1e 0x239e2f188e709f5 0x30fe0ea81d70c19) (w 0x310611885c50b41 0x310e16380af0585 0x125a197c0c3065d 0x2fa42f5497b92f6)))) (q (q (q (w 0x2a1c5e3862897d3 0x31162a68536978f 0x8f2623c7190b21 0x247c22a4c4984ae) (w 0x1c642c9491f889e 0x13e40ef85368e33 0x27244778a2f0b06 0x312e33781e483bf)) (q (w 0x241652e81a11209 0x29f24fcc1a113f1 0x34c5394a7d94e2 0x313e50082f8989b) (w 0xbba512c28b1449 0x314e0ea8c5184aa 0xb2a62ac2d31449 0xa2c4b14c5784ea))) (q (q (w 0x25964b282fa92c7 0x4ba62ccc0b08a9 0x108c1d84c5b8156 0x8ea1d8c49b0932) (w 0x31762d2859f04ae 0x317e169828b13cd 0x1144630c36506a1 0x31962048c6388ae)) (q (w 0x1692633c4070b49 0x31a6203859f04ae 0x1692635c1c513dd 0x31b62038c690476) (w 0x2fb2637c1b3175d 0x279a638c20b0e22 0xa2c4b249e793fe 0x31d64fe82b698e7))))) (q (q (q (q (w 0xd2453c842108a9 0x7944fe82b298ef 0x1e2c069877c93fb 0x31ee1a0832698f3) (w 0x9e263ec3ed0b2d 0x270c09f8185047e 0x24ec5274c7f97be 0x13342c84c8185c6)) (q (w 0x1a2e34585949907 0x27c2642c21f0b29 0x321e0f181e700fa 0x14342d38b1b0b05) (w 0x229a58dc5f10bde 0x2d3419c4c89938a 0x27cc2ca4b4d8602 0x323633781e29917))) (q (q (w 0x192a647c21f04cd 0x15cc44d464b807e 0x324e145862e9923 0x78a5bcc20116f1) (w 0x137c4f74c958cca 0xd9c22a4c97860e 0x257c1334c9986de 0x14143644c9b8d2a)) (q (w 0x2b8412c82a0993b 0x180c5ff4c9f8bde 0x11440198c609943 0xed42a54c6188ae) (w 0x2e72651c3890932 0x32642924b9d88b2 0x329e22c8454994b 0x482654c1ff17d9)))) (q (q (q (w 0x167a655c103015a 0x3444994cad8b82 0x2e8c1624caf81ae 0x32c61ea849a9747) (w 0x84c46d8b070595 0x8045bc89630d2a 0x104c2118498960f 0x37a65acb131967)) (q (w 0x48265bc00b0026 0x35c62d4cb9995e 0x25ea65dc27d04ee 0x290418e84af1702) (w 0x85416b82b29703 0x32f60658c7285af 0x12e43b48ac503fe 0x33062b98aaa997f))) (q (q (w 0x32fc0aa8cc38cfa 0xb4c0ff89a2997f 0x48403b87690f5e 0x9e411980af1582) (w 0x15943064cc581a2 0x11cc53f85d1198f 0x22542f885ed0986 0x3326426850d0a1e)) (q (w 0xa5c14983f7190d 0x19bc4f988d90b2e 0x13e437b86ef11a2 0x15bc44884cd1992) (w 0xaf41158893001e 0x1da456281ff168a 0x19f413c8213021e 0x5b401a8a5502ca)))))))) (q (q (q (q (q (q (q (w 0x32ec0a58cc50fb6 0x2aac4ac8cbf1036 0x12e4426884b1116 0x34454743f783ba) (w 0x16a444b46ef81ae 0x15bc55546f79126 0x2a3e10f8c5494ab 0x225c52e8a551121)) (q (w 0x161c28685eb0b96 0xa0417d869b1392 0x1da40ff83db07ee 0x2aac25c884d12aa) (w 0xeb41cc4a5592b2 0x684560899314d6 0x1dc090856f1122 0x2aac0a581e703c6))) (q (q (w 0x290c2f54b458992 0x164c2cb85a7086e 0x2aa433e8893099a 0x2aac057810f0ae6) (w 0x1bbc13f82130972 0x8cc0d08ac0886f 0x1dc045894d03ca 0x2aac4a584370242)) (q (w 0x2d1413f89d30dda 0xbec34a88db14aa 0x1da40ff83f70502 0x12e465f881b0dde) (w 0x10dc2b78890886f 0x2b0221bc4b91556 0x684377827f0466 0x15bc0aa88911036)))) (q (q (q (w 0x7940a58cc10cfa 0x1a5446d8aab03ce 0xa043b481ff05f6 0x270a4a6c4b907ee) (w 0x484057827f0ae6 0x30c065881b053e 0x253403b807913da 0x1f644458aab001a)) (q (w 0x2b143d781dd1096 0x7fc17d86990c7a 0x11641fb82810ed2 0x256421b8a7f073a) (w 0x8924a6c4b9109a 0x13342cb8591048e 0x43c1548ae31126 0x206c30f86770242))) (q (q (w 0x30c21c80cb018e 0x212c3ec888b13da 0x12e43ed801f0f5e 0x1e40d181e49487) (w 0x15bc36488911486 0x30dc04585730cfa 0x29fc1ce894d0fb6 0x2aac4ac843708b2)) (q (w 0x274c46d8ac5109a 0xbec34c863d0d2a 0xa0425c876903fe 0x30f466141a387ee) (w 0x2b140d1889508c6 0x68e25c83f70502 0x1614309855d0c35 0xf8c01e80bb016e))))) (q (q (q (q (w 0xfde4f680ed01d6 0x66c03785530399 0x10de0ff81cd85be 0x15761c3835307b1) (w 0x2c4ac8a7f08ea 0x3a24a6caab010e 0x25431081e7004e 0x45c08980a30126)) (q (w 0x188c05d82db0c9a 0x1a5c321869511b6 0x7fc17d86990c7a 0x107c21c83f68127) (w 0x24c35580bd08ba 0x17ac26485a7093a 0x161454d83e3129a 0x213442587d91116))) (q (q (w 0x18f4562804b03ba 0x10dc34d89c90d32 0x2aac0d1856f1122 0x1da40ff82fb0d2e) (w 0x27b2049c4b90f5e 0x1f7a05ec4390862 0x2532074c5c116ba 0x320c2d385eb098e)) (q (w 0x250405e80e91126 0x24c2a685510a9e 0x22542b788910d92 0x19f428785130a22) (w 0x212c3ec888b1982 0x1ebc0d1804b109a 0x18f434a89d3158a 0x7fc14082fb0d32)))) (q (q (q (w 0x24e55584b90ed2 0x2f621d843313d9 0x13dc2b784cd1121 0x293444a43f79556) (w 0x224c2a7894101d2 0x15bc1fb88910d92 0xf8c05e8cc10cfa 0x24c2c185870a9a)) (q (w 0x12c42587d91116 0x2b143d78aab0346 0x18f446986950dda 0xbec34d89c90d32) (w 0x12e43b481ff0502 0xfdc07488928127 0x15442a780bd1282 0x160c29380bd8a9a))) (q (q (w 0x12c42587d91116 0x1a543768ac50f5e 0x1a6c4e486990c7a 0x1da40ff828105f6) (w 0x224404981910a1a 0x68c2b786c90972 0x24e66184ef1556 0x1f6444580bd0b05)) (q (w 0x1b2402584b91096 0x330433e856f1122 0x18f44e48a4d112a 0x1a6434d86ed11a6) (w 0x2aac0d182fb0d2a 0x1da40ff8ac50f5e 0xd4a05ec50d0972 0x76c00a40e986ce)))))) (q (q (q (q (q (w 0x148c30086030b9a 0x1a402e8327096e 0x17bc21683d9070e 0x21c4ac894d0992) (w 0x17600580e91556 0xb8c1c3c54f0bf5 0x1c3444b85a712fa 0x131c2c38a050c52)) (q (w 0x1741ed895507d2 0x25642b78891041a 0x14343d78aab109a 0x2f414d88950ae6) (w 0x2b1455581a303ba 0x24c25c876903fe 0x131c2b9894c80bb 0x68c25c884d0be2))) (q (q (w 0x17602e80931556 0x24e2b9850f0cf9 0x1a644698a4d1556 0xa6c3b481ff05f6) (w 0x2b1425c805d112a 0x2f61b2835280bb 0x17455585771519 0x68e160827e80bb)) (q (w 0x2c721fbc8d51425 0x27ba20fc29b08c6 0x44a036c06d00de 0x164a037c0f5016e) (w 0x17045814437899a 0x152c15d823a8873 0x181c30483ad04aa 0xaec2a5470d8ac2)))) (q (q (q (w 0xaee30386090916 0x1262302c6051455 0x1504302860b057a 0x17b43a382bb0a7e) (w 0xc9c235836f0fbe 0x167c059870d061a 0xaee61a85c10b42 0x51c0a082a11911)) (q (w 0x182215dc5d50576 0x13a43a8856305ce 0x2b842f5874704a6 0xc3405982bb0bde) (w 0xaee2e085a10b3e 0x161a302c3310791 0x19ac0f4470d87c2 0x19ae23787de83d3))) (q (q (w 0x13a4186832714c2 0x15242cf8c3506de 0x14a409f823b0582 0x16842cf80b306de) (w 0x25d60aa8974929b 0xdbc1938ca30cd5 0x13a42cf830d186a 0xec08281369457)) (q (w 0x1f7c22484470236 0x4fc11d8c35061a 0x4242d0859f0166 0x167c059813f0476) (w 0x28ac0c98b5f0b42 0x13a41b7894d0a52 0x109c56a8a7e8327 0x11bc3ef8aaf0212))))) (q (q (q (q (w 0x167c186856f08ea 0xe24530494d986a 0x32c369826c9457 0x1e4443f81550662) (w 0x1b4e40f889b10de 0x1b4c53f81091455 0x11d42b78571050a 0x253422c830d0426)) (q (w 0x2cc0c985ed0e8e 0x19ac2cf84070b42 0x17ba0c9c56d186a 0xa162d08ae10c4e) (w 0x28f430841938326 0x1a82369c2d50cd7 0x1d1e4518015001e 0x5ce0fa857502e5))) (q (q (w 0x10524a6c105058d 0x293a51ec48d0846 0x290e17184a316ca 0x1834304842d0b9d) (w 0x168439486f294ab 0x2b56059849a9583 0x2fe258ec2590585 0x108c2084b4585ce)) (q (w 0x29c4046839696bb 0xed42b54b658936 0x24a4643c60b0c12 0x32fe0e9856a9947) (w 0x328c190842d0c1a 0xfd61fa86069947 0x7d258ec2531639 0xa9a0c5c18b030a)))) (q (q (q (w 0x5ac0474cc388de 0x332637085a0998b 0x12da665c49d0991 0xf1a666cb3d1352) (w 0x15d46314ccf934a 0x334e06489ec99a3 0x335631186eb09a1 0x7266bc3790785)) (q (w 0x316266cc089010a 0xe5a66dca670072 0x48266ec49b14e2 0x313266fc0d90112) (w 0x337c096840916ca 0x6d40d981091482 0x313606d899096cb 0xb2a670c16904fd))) (q (q (w 0x10041934ce38166 0x339623784548803 0x482673c3af14ed 0x316c5874ce98066) (w 0x33a606c8ce8961f 0x21d2675c50b0af1 0x16a445a4ced948a 0x1ddc2d4877299df)) (q (w 0x33ce2e0860899e3 0xb0a67ac4cd1041 0x169c5974cf785ca 0x326e64d82f4965f) (w 0x17b42f7836f16bd 0x10a418e8b6096bf 0xd725b0cb5f0ba2 0x7240bf82490746))))))) (q (q (q (q (q (q (w 0x160c2fd85f90b02 0x33e6287858286bb 0x251c3064cfb8402 0x33fe2e6860699fb) (w 0x13da680c3790909 0x341a84c47988e 0x341620a8d039726 0x295a56cc54f15b1)) (q (w 0xdbc2954d07928e 0x89a0c8c5e90322 0x195433b815f0266 0xadc01180a30c3e) (w 0x23a40f181e50566 0x68417a869511b6 0x79402682b68267 0x1a54113c8db11d2))) (q (q (w 0x4ce0d082f50266 0x14da113c1a1044d 0x19b40f345e98342 0x342656082788cef) (w 0x106020803f11d5 0xbae175814305d9 0x2c62176c5730a51 0x2e3a478c4cd11e2)) (q (w 0x118c3c14b8f81f6 0x118c3c04d0b907e 0x118c3534d0d904e 0x5a401d4d0f8efa) (w 0x8fa688c08901ae 0x344e12b859b0166 0x13245a4c31d1691 0x4aa68acbe9150e)))) (q (q (q (w 0x24ca68bc103020e 0xe2c24a4d199322 0xd9c59c4d1b8956 0x1b242d24d1d889e) (w 0x9dc055823e9a3f 0x303c2cb4d2184fa 0x3462691c3f3182e 0x36c48c81050202)) (q (w 0x113c1b385f09a4b 0x271e06889c69a4f 0xb1416381b318b5 0x34ae23684269a53) (w 0x1b8226dc30f09b5 0x10bc02e46e1861e 0x2bde2248af680bb 0x28f2650c42d1941))) (q (q (w 0x36c6574a3d8162 0x2e2e1858b8a995f 0x1d42542c30d1509 0x12e460b47518032) (w 0x338606e8ce0982f 0x2f22398c4bb0e61 0x246465c4bc986d2 0x325e0948c969973)) (q (w 0x1ab2693c4711a4d 0x257457646ad8036 0x1d2e4df874a9a5b 0x2f82502c3251409) (w 0x13945c44be1801a 0xab625d82ac9713 0x2e021d8ca410761 0x27145af4b81864a))))) (q (q (q (q (w 0x28ee2718a3a96bf 0x2f0a613c4e1184d 0x11cc60f4bc392ba 0x29f65208a7c983f) (w 0x1d4253dc99914f5 0x12e460c47518292 0x11c62388b2a9833 0x2fda668c57719a1)) (q (w 0x4c63744b18962 0x1cde25d873697ef 0x3332521c20b1485 0x123c1cc4c6f88de) (w 0x174c2d04ccd80ce 0xbc5b74d2f8e52 0x34c60b48bde96df 0x2104699c2e313b1))) (q (q (w 0x282e03b8a0a9a6b 0x2cda69bc4cd09f1 0x15444754b378016 0xcc427d4d398aa6) (w 0x34f637584d29a77 0x9e269fc3ab0729 0x2bc11f4d4184aa 0x8fc00689c29a87)) (q (w 0x21e419888b2847f 0x351e1a884549a8b 0x293a6a4c02f04f9 0x5ac5af4d4b92fa) (w 0x34411b827e9a9b 0x9e412b8d429a9f 0x353413e4d438242 0x3546068812c9a9b)))) (q (q (q (w 0x354e459850f117d 0x2da618e832116d1 0x147203fc07f0135 0x141c2d0451d8df2) (w 0x35564e1827c8df3 0x355e65d81690255 0x35662f6825704f1 0x356e457850f1175)) (q (w 0x3576456850f116d 0x1a9a6afc2e90c15 0x229c00780150032 0x2eee0688bba9ac3) (w 0x26626b1c0d10241 0x35960088933195e 0x359e44285a91111 0xb0a6b4c3790a75))) (q (q (w 0xfbc1624d6b84de 0x35b611a8ac087df 0x2d322c8c3f30b21 0x16a44554b4d88ca) (w 0x1d1a6b7c8a71146 0x6435389430b52 0x35c66b7800f002a 0x159e2b3807503b5)) (q (w 0x4c26b5cd6b03e9 0x139c00780150032 0x35d611587509ae7 0x17426bbc0190255) (w 0xf8443a4d79884a 0x29fc2644d7b8ee6 0x16a44134d7d870a 0x343440c4d7f904a)))))) (q (q (q (q (q (w 0x36062168bc69a1b 0xb126c1c50f0bbd 0x169256ac10b15aa 0x2ec0364d858162) (w 0x2de08a8113016e 0x2cc2089c4070b3d 0xe445894115880e 0x293c30a8a5c9627)) (q (w 0x2fee5fd854a8c2b 0x9e26c3c0a90595 0x362611a8bd3006a 0xd40b28d7504f1) (w 0x26641b28a689b17 0x1c32534c45108ae 0x118c60b4d8d8a1a 0x295460985ce9b1f))) (q (q (w 0x27842c94c13990e 0x35260188d4893c3 0x36461b583690be1 0x165219fc33f07b1) (w 0x8ac2e84c0f981e 0x1c6427c4d93846a 0x365606a82788e33 0x17f26cbc73d1411)) (q (w 0x1cec597c483165e 0x366646f88e10dba 0x17c26cdc5b50269 0x28ea6cec5ed0f42) (w 0x87c1344d9f8b62 0xa7414f8d729b43 0x17442128b309b47 0xb9416245d18f42)))) (q (q (q (w 0x1940348a5a8f43 0x1e544618c809b4b 0x1de424e85770ade 0x36a6256879b1b4f) (w 0x122c6d5c11d07b1 0x2c926d7c44f1b5b 0x193c4ff4db18416 0x1e040aa89650502)) (q (w 0x29643bf80c301b6 0x11b42bb88c31656 0x369c3cd8947158a 0x1e4c3c387911b52) (w 0x82c34f4da78ae6 0x27fc4ec469f85c6 0x24e45044da985c6 0xb8c0ff879905f2))) (q (q (w 0x2143a9877f17d2 0xd9c226877d0242 0xc9c3bc849d0686 0x1e442558a770952) (w 0x1234256879b0f0e 0x2a9420387970812 0x369c3c484bd0f16 0x1e642d48da89b67)) (q (w 0x36de1f0869e9b6b 0x1d4c6da8a870a1a 0x36cc22a80db0f02 0x12a43bc84070f2e) (w 0x12ac53b84ad0f36 0x1e2c3c38791154a 0x12746d38789097a 0x36d61408d329b67))))) (q (q (q (q (w 0x17ac2f88db98b4e 0x44c370877e9b77 0xb8c4f3879702aa 0x1e646d485a70b52) (w 0x36c3c987811b76 0x11441a083670186 0x29dc3cd8db3089e 0x12b43c58779064e)) (q (w 0x2a9425e84a90956 0x1e1c3c88da70f12 0x36463c49e7893a 0x35c3be4c79885e) (w 0x24bc17a4da781a2 0x5400c877c9b53 0x36ce3c8800f0f22 0xae26ddc7590b45))) (q (q (w 0x124c07883ed0d16 0x199417a42b98932 0x3c096466583ca 0x3c3e9468b8032) (w 0x36f64378019002a 0x36fe4388155102d 0x20ea6e0c5c10bd9 0x20443a4dc3843e)) (q (w 0x371e00a801c9b8b 0x5400c800f0d25 0x643a34dc99136 0x79433683c68e8f) (w 0x323664686108cdb 0x372e41381551161 0x101c5388a69092d 0xd9c1b788c09b9b)))) (q (q (q (w 0xd8c1b488c09b9f 0x4bc1c78d1c9ba3 0x23042d185010156 0x2e2c21684f5022a) (w 0x373452d8dcf064e 0x101c24b8a711482 0x78c0278c6a9717 0x23f467d4c6b83ce)) (q (w 0x325417a4dcf8402 0x13e42d38aa69ba7 0x24dc52f85df1236 0x23f43864aa791a6) (w 0x375614d8c3c91fb 0x9b26ebc20105f1 0xfcc6424dd9843a 0x2f8e2d38be2990b))) (q (q (w 0x376e27684e90bd5 0xf1c19883791159 0x2c5c48e4ddd8792 0x377e2a785e8962f) (w 0x1d2a578c28d15e1 0xc66187830d0632 0x152c258857117c9 0x2f9611a85a28963)) (q (w 0x288e1458a2316f1 0x378637085470375 0x1faa540c1431501 0x249c4184de387c2) (w 0xb7616e82e09bcb 0x3462170cb590e4d 0xb842dd4de780c6 0x16246904de98496)))))))))) (w 0x16a42da8cd49bd7 0x37b628c86aa99ab 0x78c0f2802302bd 0x1bdf))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(32,16617053857904990317674203731435069449),(42,11677712430),(43,7343049354730749886066463599083596),(46,14630510679),(54,16616688715103144019930474951534026758),(55,85837127803408787347546131),(61,133604085973038),(63,82209907568657337390530567),(73,8043744300265196298335),(78,136903627743435),(91,3166841946425577600608726120151796729356886022),(94,1035947225669755014),(116,1049465171377447046),(137,1099011914909573335),(138,1094495120471548039),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,155186539809360768382819225098628385595426),(154,14905419600110310195234),(155,873791246241448070),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(173,10846928735012546469894),(174,10847144907794660253702),(175,10847144912192706764806),(183,819750800968704134),(184,9187577545778120958135),(185,55012618834602977764950150),(193,127243279689435022388150280),(197,833262149740863630),(200,15638143161),(201,9187577560622870315190),(206,145657470096019569166547312004427082432546),(209,6899906536318566621334),(211,2028384577127457100133599765872650),(212,10994736874783114616842),(213,10994736881380184383498),(220,837765199746654346),(221,1053937981860438154),(222,1053944578930204810),(223,1053944579064422538),(230,126034464514255488964337681),(239,128452353312716612721983535),(244,423364206314962958),(254,1657391190573965353),(262,1450158),(263,7969961829225159319755),(264,12148154536),(274,11289668611578937106450),(275,124825538748690652589318155),(276,11289920815357093109778),(285,837769598330101906),(286,1089971177462849682),(287,599232499111751435999570624679),(288,282280554205729115229634494482),(296,127243722429311588778786836),(306,2332724719933924086383570313297926),(317,977398780709626007),(322,9187577560622266253494),(337,16644513974),(338,175925618925585),(342,4243215057748501389391),(344,7505387856700126030729720984199195),(348,544759813427198308464242081834),(349,9335174031210683580598),(363,11585118260682304167978),(366,15089999657227509891106),(368,1679897640080646178),(373,16912982202),(374,128106997809320),(383,80273610948675),(393,14499591248083033849922),(396,138555110088899),(407,1950141655537868850),(409,73148683047312037668110543),(410,100949106390483070995275783),(412,12027664488512367419398),(413,12027736550504451858438),(415,7674777890850203615367),(422,1035945575865450695),(423,977398780709625990),(424,1035941177416278150),(425,1035945575462789254),(426,1035945575865442438),(430,4237642504136466479389822913818292476390613026),(442,8966176069101918019757),(448,12175256455500821782538),(449,12175328519691929477130),(451,1711436585663029308),(457,1053962173398221003),(458,981897982156300426),(459,1053955576194228362),(460,1053962173263995018),(461,1053962173398212746),(472,8412701700842472407194),(486,7505387898412236316570225952514146),(489,66196621656182437750923407),(503,70729097265498520043225259),(504,1094498968963268755),(506,139104597278893),(507,1445722007752343608),(509,12470404365078758055954),(512,68916704768357243050016915),(514,990912328840200339),(519,1089990970954121427),(520,981902380739747986),(521,1089988771796639890),(522,1089990970819895442),(523,1089990970954113170),(527,544992185599524889),(531,8412710713540291920066),(539,13651113095330943262770),(540,9335174031210079281335),(565,9187505488733838868674),(568,9187568539678377894089),(592,130306826453197),(600,5132034008455146133830219586699419),(607,1783477685281538126),(615,194620672491619),(616,194621209362531),(617,194621209395299),(619,1139547609419415733),(620,16242229475),(621,16242262243),(634,133605831188693),(644,1040450275608158358),(650,13208413748962376736809),(654,2434149150677748454006948261855266),(658,136355080093896),(659,136355080093864),(660,128108541313192),(661,136355079848104),(663,299613832073013721411117850646),(686,4665484110048478835620641764368518),(687,2515288693821595256373964144181282),(691,623992509487397469927956103306),(692,138554371817644),(693,130307833036972),(709,626472924476817990714052501698),(712,13651113095330339184727),(725,13872496542212319518776),(733,13724918087124272185396),(734,13724936101522781667380),(735,13724936103172250435636),(740,1139544311555645621),(743,1117027414004367540),(744,9298262528113656627335),(745,1135043461982617780),(756,13355929156955920621615),(770,100949106390486919353589774),(776,3539038),(777,14351864145614343323654),(778,4612167954170420625456),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,309517352387314778008820359194),(787,101717040849064),(788,9187577553475574890696),(789,2842718),(790,3547451),(791,599232498668484575047677509654),(792,3252489),(793,3318031),(795,3481873),(796,3514641),(797,3547409),(798,3449113),(799,3514649),(801,3416349),(802,14499591230488700059682),(803,14647165183078376472610),(804,14794739135668052885538),(805,1052280467530134745602920226833),(806,126034796609696959604080660),(807,1139547611231617208),(808,3186983),(811,3187043),(812,3187015),(813,2150183023526277184971203076702218),(814,3219755),(816,11677712444),(817,3219763),(818,2213861516815712469006),(819,103916332540076),(820,13893132383),(821,423371354281492522),(822,232756908816962640674497576974),(823,3547439),(824,282280554095039643588122443794),(825,14647165200672710262850),(827,1508732266602610702),(828,3318091),(829,14942313105852063088706),(830,1035947775424774239),(831,309521584070567438007828676663),(832,37782916841616125345742908),(833,1914089222441615402),(834,3547447),(835,1026942225773822146),(836,423371354281492506),(837,68915929865476964667949194),(838,13872496542762007986201),(840,112163609231406),(841,1035908187906162790),(847,563007133394903057),(848,1089951383434608754),(849,2028448957264014187361744988487686),(850,80273610948636),(851,1116972981198831736),(852,1053922586415644778),(853,15052993570294320398402),(854,8634008574435555172495),(857,1058466323519676623),(859,125903880405126),(861,3023183),(862,2810191),(863,1035943925054292115),(864,3514703),(866,3187027),(868,15705358563),(869,2810177),(870,1711502556964552764),(872,3514711),(873,563001634427650090),(874,2842945),(875,990912328303329419),(876,3039579),(878,3514715),(880,1859759),(881,136355885244595),(882,136355885326525),(883,122408203798455938494070850),(886,3383655),(887,8043744287073070301279),(888,29058629680),(889,1135043461982617785),(891,9298249004114326233178),(892,1099011915244781735),(893,3383659),(894,3416427),(896,113643639274792352479641625),(899,11142297321521979711530),(900,118761216123083),(902,1657381842778980369),(904,1445724207043969072),(905,2974031),(907,120960976511003),(908,35063091988392191935791142),(909,3449203),(916,133605831123122),(919,37783396492986990253768733),(920,100949254004974105169363023),(923,481935743771099215),(924,11585118278274758623261),(926,3121246),(927,138551150149803),(928,102816753819802),(930,9187505488733436240066),(931,8929251051358054056050),(932,101167352135815),(933,9298276039463033012434),(934,1612413468148555846),(935,120409141239978),(936,1026919683100868776),(940,1053958323832209555),(958,80273610948632),(975,175925820325917),(976,1139513522210095258),(992,104575551798932480008347677),(994,819735405792378934),(996,837749804301860922),(998,1441218405171699737),(999,990912328303599755),(1001,927821796849270862),(1003,963869287847886934),(1005,981864992377716826),(1007,9003105606939157643476),(1009,9150575970139932065992),(1011,1715937986267111512),(1013,563008783602286640),(1015,486432194492235793),(1017,1135006073687965820),(1120,1094495120471548102),(1121,1425457),(1122,196819561537603),(1123,196819561537571),(1124,16643981361),(1125,1094478076094898330),(1126,1103514963975757970),(1127,846779546229465235),(1128,3547457),(1129,3449209),(1130,3088705),(1131,3088753),(1132,21475295249),(1133,3383599),(1134,1693419988130259032),(1135,3506270),(1136,3383390),(1137,3088478),(1138,1121529911972421813),(1139,36573843430029008950460454),(1140,3383611),(1141,2028448957264014187371642338213922),(1142,544999332895195192),(1143,3481959),(1144,4243233078744483151910),(1145,69519986937908557633470598),(1146,544999333499224152),(1147,1139544860908953803),(1148,100615380738099),(1149,1094495670428688586),(1150,468417795714318353),(1151,3022942),(1152,544992186069549104),(1153,103366642720795),(1154,37782879826509344557883406),(1155,1094478076094898346),(1156,21475295279),(1157,28186181680),(1158,100617260548135),(1159,1117027414004408500),(1160,11142315338119512449038),(1161,13577348622738778431536),(1162,8965991420966902775942),(1163,8043712770668483002454),(1164,118209782169742),(1165,1396182408629731366),(1166,1441220604195176496),(1167,7969961822627082592394),(1168,118211527385238),(1169,4464598511777978187824),(1170,37783396456964790304571440),(1171,68725785452592),(1172,139104596893867),(1173,2629947),(1174,270248416993755178),(1175,1445681871819423758),(1176,1139547611231568050),(1177,963850593868234838),(1178,3481935),(1179,3449143),(1180,3121473),(1181,25568968752),(1182,3383643),(1183,3416379),(1184,1135026967227105375),(1185,1134987379708313724),(1186,3440734),(1187,1139536064882999490),(1188,972895730904776839),(1189,119861129502799),(1190,103366643761291),(1191,3481903),(1192,16980418746),(1193,309517351981490918034218803214),(1194,1026937277300465858),(1195,981902378725531702),(1196,125908712865887),(1197,8929210537655790067917),(1198,14765744323),(1199,3383607),(1200,544999332492312632),(1201,247725470517501974),(1202,252231818924048406),(1203,777500098112323837167787278395),(1204,16980418780),(1205,3449175),(1206,3383639),(1207,2629726),(1208,6308724784),(1209,75264118741673954950840514),(1210,3800452647788931833870),(1211,1117010361103884343),(1212,1117010367546572857),(1213,76472970792326687394119834),(1214,3416445),(1215,9187573042176412975271),(1216,265743167696117786),(1217,270248416591085594),(1218,14315123807345938333762),(1219,16980418748),(1220,133606032556210),(1221,842270997189091467),(1222,120409073827982),(1223,986407080079573139),(1224,7932924192900087103622),(1225,102814740168794),(1226,96217603424395),(1227,102816082477195),(1228,14430003350),(1229,2941275),(1230,113811198787734),(1231,1139547611231699122),(1232,103366642786331),(1233,270242369075724302),(1234,3383631),(1235,3416411),(1236,1139547611231748312),(1237,990912328639307915),(1238,8929260079443331440723),(1239,16911933499),(1240,68725785362461),(1241,126456320278589),(1242,133053390143549),(1243,138550142541870),(1244,138554169442365),(1245,1612355193964904486),(1246,783706608773414958),(1247,16309330130),(1248,972895731307430035),(1249,1035923583082487942),(1250,16711983288),(1251,102816686727315),(1252,3481969),(1253,37783396492995787353686090),(1254,1860019635412615194),(1255,94905289007684416478355482),(1256,252227420206276622),(1257,3383667),(1258,846779546565034131),(1259,25568968760),(1260,563013731270230072),(1261,3800281511003024400398),(1262,3121515),(1263,120960977551511),(1264,1661892041892446258),(1265,6308724792),(1266,37783396497499936804012088),(1267,14831837208),(1268,73450877460088965743984778),(1269,1117021357562339383),(1270,3122240455364105195389349438561857214248787978),(1271,2028404384168011861222355525255174),(1272,2170465435547780508135207559380998),(1273,3416435),(1274,37783396492985340583673906),(1275,270242369075757070),(1276,4612167936026263822350),(1277,13651153631026661179442),(1278,18136064235226508149735438),(1279,16643465271),(1280,1445688469694529562),(1281,9150422825756194070571),(1282,1139547610359202005),(1283,120960977617083),(1284,14020088512500852293692),(1285,10334953487),(1286,13208332681418425950255),(1287,1711498158918238268),(1288,175929981067312),(1289,1693419987257720888),(1290,139102985822317),(1291,1139544861848600780),(1292,96723400612530075793555512),(1293,4243016880121228533786),(1294,136352528539703),(1295,69521167687175055829696706),(1296,202317387923473),(1297,247725470450393110),(1298,270246217567641622),(1299,1139531664621740211),(1300,136903694131305),(1301,129207314784410),(1302,990912328639144083),(1303,3481963),(1304,76473708765686722736128212),(1305,11585073225236054728730),(1306,9297942706013082640430),(1307,139104060145781),(1308,8412683686994054316182),(1309,309517956149306867213540851746),(1310,133055739748507),(1311,120409074057386),(1312,14698438810),(1313,4612167953619053944849),(1314,9298086821201158496334),(1315,846779546028163211),(1316,120410550648986),(1317,8633918497494601515146),(1318,13872496536164938219545),(1319,1711436585058926652),(1320,3023191),(1321,9298001285247925584026),(1322,9335169527061367193780),(1323,626472924144776597936163848386),(1324,118211393167510),(1325,1094495120404332698),(1326,1657393389530382384),(1327,3449191),(1328,120410282213530),(1329,120960977551507),(1330,129207314825421),(1331,118211594215559),(1332,8412710711340798935190),(1333,936862535503896711),(1334,972895728220422279),(1335,118211594494102),(1336,120410617782426),(1337,120406590775438),(1338,120960776265931),(1339,1026940026482163906),(1340,968389382498336903),(1341,68916889258322026401718422),(1342,8412701705241055789210),(1343,1121521666105114818),(1344,16644513965),(1345,8412683683694915371158),(1346,1026942225236975816),(1347,76171514204269013838266580),(1348,136903694032953),(1349,13577290083641479004199),(1350,981902378188660782),(1351,4243016879569727856662),(1352,8486326530506415587462),(1353,125908712800351),(1354,309517352055422027111600873532),(1355,9335151508263737663692),(1356,16616688732438838669006218255830958086),(1357,202324166688876),(1358,1117012568180719711),(1359,8043708237934213775455),(1360,9298280542513307254996),(1361,981897980679020598),(1362,119860592631832),(1363,1042418959786412277014991396902),(1364,1094477526070509718),(1365,119861130412127),(1366,5132029054579147438046885275254956),(1367,125908444364895),(1368,7896134285344537362527),(1369,1094477526070542490),(1370,4612231017759880208409),(1371,9335169527061367455961),(1372,117661570195551),(1373,1053959974374162527),(1374,117661569376272),(1375,963883581632667694),(1376,9298276039463032791218),(1377,981902372282785819),(1378,119861129502744),(1379,33618574480070416732055623679628793575440900038671),(1380,124806851911818),(1381,14020088504802660024349),(1382,134705007009964),(1383,963886330949066886),(1384,73450324125320197769977990),(1385,1094495120471548054),(1386,986399381686542483),(1387,1139539913039519898),(1388,563008784273490000),(1389,1094498968963555482),(1390,139104597270716),(1391,1121530462063894697),(1392,136905573990569),(1393,1094498968359362743),(1394,4612231017210527285304),(1395,423388948615282714),(1396,233653469315120),(1397,136903627784342),(1398,70730278001252019864174786),(1399,175930249510941),(1400,66526762164272),(1401,120409141239986),(1402,1630371791766306890),(1403,119861331779735),(1404,134702725243050),(1405,842273746773524627),(1406,1040449725315375251),(1407,282281160218219458583758716934),(1408,133603012305043),(1409,1099011914909311159),(1410,134156727762995),(1411,56522963911882436165943310),(1412,8966176068551893532811),(1413,3407966),(1414,563013732344250460),(1415,62266837853094002950226054),(1416,14765719633),(1417,1058466323049701515),(1418,113809789468811),(1419,37782916774041237999517744),(1420,3473502),(1421,75263602093181566812913712),(1422,102816753819818),(1423,57179973812272),(1424,1121530462131069129),(1425,4612231017759879962649),(1426,563008783400697885),(1427,626472622208501129054197973186),(1428,423370803921633306),(1429,8929206035155875651785),(1430,423369154989801494),(1431,63145348115199028344674593087513133082),(1432,118761685926023),(1433,1612355193965133894),(1434,51681006321693),(1435,119859250946183),(1436,69521204589670402503540930),(1437,9187577553475574882504),(1438,136903963369680),(1439,8486331036855090659496),(1440,15906570445),(1441,544992735825428536),(1442,76473487157030168680571050),(1443,63778437826938865701699718),(1444,14295900366),(1445,238048294404144),(1446,20106601897586539520666268628722851846),(1447,70730278001249820706291850),(1448,950360688727310483),(1449,1121529913046130869),(1450,423371354281426970),(1451,1139547611231781084),(1452,1842027226665984034),(1453,3468402267056396263453),(1454,995415378779332754),(1455,1121530463070388391),(1456,623997044361362754161677336743),(1457,9335151509363786055874),(1458,986406528444915883),(1459,1040450275608510671),(1460,118761551716558),(1461,9335169527061367455956),(1462,698109625463693394),(1463,118211594018951),(1464,118761685827719),(1465,1116992766971658265),(1466,76473708765677925569274061),(1467,827009236169686802115452338255),(1468,175925551816729),(1469,120960977158227),(1470,990912328639324365),(1471,175925820260381),(1472,1139531116543705242),(1473,1040449725516931207),(1474,4612231017210325631005),(1475,1666466560019808338),(1476,297140974714950986839901093940),(1477,8966167083895043580058),(1478,120960977551547),(1479,3468402267055859392541),(1480,1711436585663029340),(1481,8929206035155875692742),(1482,1139544311555596466),(1483,1094493471136735379),(1484,916177787583101432530488442964),(1485,6775141880085588885621298107613254),(1486,118207567044679),(1487,1630361895557636173),(1488,1040450275608510665),(1489,76473192009122789901680778),(1490,76473524199153047258488986),(1491,1135043461982617789),(1492,522480785271013458),(1493,1089975025887764626),(1494,73146911988722182323912850),(1495,8929066404872709161106),(1496,68916704772860842610278535),(1497,1396214294534086678),(1498,27649310768),(1499,8929215044004330766538),(1500,1090000317138518221),(1501,101167351947411),(1502,1441220608355950633),(1503,1094493471136465043),(1504,213862662848611),(1505,599233709292125307270466224332),(1506,63144820480378256014618095235520495650),(1507,623997044361362754163825082568),(1508,1089990971021205705),(1509,8929264583050610270409),(1510,138553297944777),(1511,1666447868389384242),(1512,134156727894067),(1513,1094477526137757862),(1514,136904768422005),(1515,2150183021712667094620374800023562),(1516,127008090284167),(1517,623997044361353740367232049351),(1518,972895730502123655),(1519,8929061901822569136274),(1520,1089998115900416135),(1521,136901546647641),(1522,1099011913835569335),(1523,1040450275608289415),(1524,76171514204269013838307544),(1525,175930249535544),(1526,175930249535536),(1527,544759813907237043329574289551),(1528,1139547610493149365),(1529,1139539913106481325),(1530,1139547609687875765),(1531,8929066404873044705419),(1532,8929070911221921120426),(1533,1090000867967975594),(1534,76171514204266814009647305),(1535,1135041812513849533),(1536,1121523865061089449),(1537,1121523315305275561),(1538,14295613486),(1539,4243021385370190667798),(1540,13355924648406880313355),(1541,1089990971155439762),(1542,1040450275608486035),(1543,1544798451580682290),(1544,1666466560019677234),(1545,76473708765685620539818156),(1546,873792346357121158),(1547,12618090910408166268950),(1548,12618090910408166268998),(1549,4612231017210124402744),(1550,563001634427699248),(1551,75264561522083467676434626),(1552,8966104026902922125513),(1553,995408229805039670),(1554,14020088505352482938909),(1555,309521583849251543470790049826),(1556,1657393387718418480),(1557,1058448728715903115),(1558,175925820301337),(1559,120410617757883),(1560,102816485294234),(1561,819754099772031030),(1562,133605831155925),(1563,981904030141407378),(1564,842273196279382070),(1565,1094478076094660755),(1566,544992185666699311),(1567,139102986313901),(1568,1121529913046163637),(1569,103366643761299),(1570,1630433364417462314),(1571,35063091988392191936053318),(1572,1103514961828012178),(1573,1950085030084952078),(1574,968374534997622918),(1575,270248416456818714),(1576,138551150141612),(1577,138551150141617),(1578,2176963526166969524246),(1579,6899906535768877908119),(1580,73148055835491134084399250),(1581,873796744135131270),(1582,8966135548799832473746),(1583,2176963519569899757590),(1584,8486470663288824971407),(1585,8486470663288824971398),(1586,69521315270132641979064454),(1587,1094498968963571890),(1588,1094498968963571893),(1589,3367548648892260790728930442054176270729756678),(1590,73450582456316567458594962),(1591,616567590367932118753854750924),(1592,563008782662590481),(1593,247724370334785558),(1594,1364623676401860634),(1595,968391031765778567),(1596,118207634554904),(1597,69823878766432928203858114),(1598,1666447868322136114),(1599,599232499111764944048062873734),(1600,563008783467806749),(1601,13651113095330943262802),(1602,111829918476942290041921591),(1603,1139544861848338604),(1604,15369437304),(1605,1878064824006098994),(1606,423364756406353958),(1607,11437499272096421175334),(1608,15369625702),(1609,599232498668484574497451745302),(1610,1445681871819456550),(1611,29922832695026112912244742),(1612,128107534688406),(1613,2213861520664204541990),(1614,15705333959),(1615,1121530462130905270),(1616,134706416558269),(1617,1139539362880913579),(1618,1117020816129319062),(1619,118210788769881),(1620,1441220604195102737),(1621,120410684416142),(1622,1139547611231699154),(1623,100615448510550),(1624,986403781007851663),(1625,73148092724475682144600210),(1626,599229175598864247485581377675),(1627,117659959222411),(1628,824243403734728790),(1629,873799495061913738),(1630,391843407372533785),(1631,130307833036971),(1632,127008224493663),(1633,977399329055998120),(1634,69823066965553753801965702),(1635,1139531665762648237),(1636,1099011912761753775),(1637,14497218653),(1638,1053963822531436699),(1639,15237433987234829778958),(1640,968389380350853254),(1641,25577393810342749760629556947743772732714110763015),(1642,2535600817310809674953263623241762),(1643,100949253964441708053258310),(1644,96217066496016),(1645,73148055835466941607329927),(1646,8634062630277010899082),(1647,118209245298823),(1648,968374537145409671),(1649,950362337122140307),(1650,136903627686038),(1651,8744783630964809621698),(1652,118210855911559),(1653,70730720754632786724634790),(1654,9298248997517256466510),(1655,8929278042715825545322),(1656,1135040155125456912),(1657,1139547611231781052),(1658,8486321992267675230262),(1659,1139513522210095274),(1660,1657391190574424112),(1661,1657391190574424111),(1662,9335115476166841483452),(1663,1139547610761887925),(1664,104576031423286146071388186),(1665,4908912642396202648349302899409043),(1666,4908912642396202648349303235002568),(1667,76473745623141673478979778),(1668,76171477315281164491440278),(1669,1116994968142667834),(1670,1117010367546597430),(1671,9150242661980829327447),(1672,891813343278465159),(1673,134704335896755),(1674,76171514204269013838266574),(1675,986394982230483078),(1676,6752183951195412414550),(1677,986403780873633931),(1678,70428415467721786926940354),(1679,1094503367748239538),(1680,8929061902373466046630),(1681,284755831186615783449415794710),(1682,7932942225440269975638),(1683,1121514518809747640),(1684,58639839069350577686372486),(1685,8412710713540292042946),(1686,8634067138824709456076),(1687,9298276039463032750258),(1688,73146875099735434166681735),(1689,563013731270197277),(1690,76169189346985196162318365),(1691,13208386729564038815782),(1692,2211047596192684015254651919466530),(1693,13208337187767973437478),(1694,224308023345251),(1695,981899631557959818),(1696,851281496925184150),(1697,74055635513298410416554126),(1698,9298194954321929101383),(1699,69521204589668203077222534),(1700,101167351849095),(1701,1878069771271635004),(1702,9187577528183787217046),(1703,133602945056915),(1704,7158160953349493571718),(1705,1135043460975263849),(1706,69520023853914703256535174),(1707,7158165463547801387146),(1708,9187523484988258820246),(1709,1117025763930816617),(1710,1117021365884239977),(1711,9335151500564874297516),(1712,1116991675178483832),(1713,100615649910926),(1714,878302542450212950),(1715,9298249001915302977622),(1716,13355924648408021327914),(1717,465521978879489530049099808910),(1718,76171477315281164759933111),(1719,1135043461781430389),(1720,76171477310752275358351477),(1721,124806650757288),(1722,8412557571359201657000),(1723,564559297457987292910505246854),(1724,1135041812513841332),(1725,133054732320849),(1726,616563056453391205876421451970),(1727,9150675031733708955702),(1728,5111783788315420777692592915284168),(1729,1693419988130259000),(1730,1094498966211616915),(1731,842270998262898835),(1732,1094477526137757831),(1733,68915671629080378624761991),(1734,1657452761278971921),(1735,103367622207080622914215958),(1736,136903225057464),(1737,9298262511619103187123),(1738,968375087236792467),(1739,4612231017210527318076),(1740,601692660903777071975251804186),(1741,1000293335139089261252850286626),(1742,9298280542513306992820),(1743,2535590913186290664448345808109602),(1744,11437499272096421175318),(1745,1121521114201645228),(1746,1094495120404078731),(1747,100615448510488),(1748,2213861516815712436238),(1749,936862535504150679),(1750,66801232157986431163744407),(1751,547235694022723810578241470615),(1752,563008783400542225),(1753,98967590600728),(1754,833234658325659677),(1755,563007133327794193),(1756,1103483621920702493),(1757,73753441168057331587858579),(1758,927840490828922958),(1759,8486430115490425069607),(1760,1139547611231748280),(1761,8633913959255793655859),(1762,8929151935873978343439),(1763,68915413320611903080284176),(1764,1035926881885814886),(1765,9150620988537844391975),(1766,8966144560948835467414),(1767,544994935452401711),(1768,1094495120404390089),(1769,2213861516815712469030),(1770,544992185666625561),(1771,21475328047),(1772,11437247068317056942099),(1773,16711983320),(1774,6774904233074746505169469876854798),(1775,13356005718149585920047),(1776,124806113878154),(1777,4612167955269865046033),(1778,7896044201804164677680),(1779,61359737529393626364297302),(1780,297140974715023048830978760738),(1781,6863017558368784269427),(1782,123314898185690955624579138),(1783,747804643539490373091471999016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188a0aec02702b9 0x37ba143c28f050e 0x17ea147c61b0ca2 0x28bc29b49d793ae) (w 0xadc38b853a9bdf 0x267238bc8e90df6 0xad40618df181e2 0x87c4af88e91b42)) (q (w 0x37d6105870c9be7 0x169c1c34df78ece 0xbdc34b8cc912fa 0x220c41882d51092) (w 0xa2c3c543878ae2 0xe1e40c83871bf3 0x37ee2d287290821 0x220c66e84cd18f9))) (q (q (w 0x484042857118fb 0xad455580c301e2 0x274c4708df31b42 0xbdc34a895f11d2) (w 0x2064442821f05aa 0x20c440c8df91102 0x12121c3c3870aea 0x2cba6fec5ff0a62)) (q (w 0x256a597c97d134e 0x71c0d4495b8642 0x337424e852d0bfe 0x21449980b3092e) (w 0x4844ce865f0112 0x9a401380c30c32 0x1eb456180f304ce 0x84c0ee87d5108e)))) (q (q (q (w 0xad4159805301e2 0x1a5c4af88e912fa 0x1e2c14582f70d2a 0xb541c382131032) (w 0x28542c140279062 0x13220d4c50f0bbe 0x10642df438792aa 0x16fe328861a8833)) (q (w 0x197e26685751101 0x199a50ac255144d 0x169c5e7466783b2 0x2f3e56e8497144f) (w 0x2cd26ffc5c11991 0x199c5ab4b358416 0x82c0d488871bfe 0x21242ba88810ece))) (q (q (w 0x1a6446980271112 0xa2c17b869b1392 0x1eb416988190f16 0x31f444041a99062) (w 0x48404285750ae2 0x28cc06180f11586 0x221410f8df31b42 0x257c47489d30352)) (q (w 0x1e2c14582f70d2a 0x20c43d682d31032 0x1a644698d828353 0x1704443897905ee) (w 0x15d430588810b4e 0x1eb416980271112 0x2f3a333c1a91062 0x37cc5198aab01e2))))) (q (q (q (q (w 0x1a5447489d311c2 0x22146fc821f05ee 0x222440c81a90cce 0x20c43d682d3004e) (w 0x199e2e0860a8353 0x2cd25e7c21f0d11 0x12b43b385771556 0x9c44488310f5a)) (q (w 0x80449340278352 0x31f60ff87668353 0x24726f9c56d1101 0x13442f44dff992a) (w 0x187c30d86e90aaa 0xb5c10f821d0c26 0x23a437d82270566 0x37fc34a8153029a))) (q (q (w 0x15560d082d5123a 0x145c1e0c3c10671 0x1ac426984f909fa 0x187c310861b0dd2) (w 0x1bb413580210c26 0x87c10a821d12be 0x36a434a819f0332 0x307448e8dff1936)) (q (w 0x211c6fc815505aa 0x14b444487d510fa 0x134e40c8df318fa 0x155260ecdf91bfd) (w 0x31f460e81551bf2 0x211c26988830342 0x1ffc40c87d510fa 0x134e4188889004e)))) (q (q (q (w 0x67c0a9814d1531 0x68433545558332 0x188469e85148cd7 0x78a28ac21d1532) (w 0x135444181a118fa 0x164c20c8596983b 0x195c39384cf0833 0xaea69ec61b0c46)) (q (w 0xa44dd4df389aa 0x133c2d685929bff 0x8ea700c6e9026a 0x37fc1354e038166) (w 0x6644af86ed0a2a 0xbd46e98695033e 0x1f5443e884718fa 0x31f46e9451582aa))) (q (q (w 0x55428a8dff8342 0x381663e8c9a8a2b 0x554702821f0a29 0x381616987ac8a2b) (w 0x37fc44145158a2a 0x25e428a88810ada 0x206401387ff110e 0xefc1c04dff9062)) (q (w 0x17a429d855708fe 0x188437486b909a2 0x238415b8a990c3e 0x1a5447486fb044e) (w 0x87410f82f50cca 0x15b44418c7d044f 0x37fc0a9814d0aaa 0x22043ea887d108e)))))) (q (q (q (q (q (w 0x1ffc44389790a2a 0xefe4188819004e 0x155e440856d1105 0x68449645158a2a) (w 0x221c4bc83bf0a2a 0x20c440c80270ffe 0x20621dfc8311c0a 0x37cc44145159bf2)) (q (w 0x53444082270bd3 0x211c6e9815502a6 0x89e40c87d510fa 0x13f428b86b10781) (w 0x220454c862109f2 0x36a41358c1d0192 0x89c0cf81990aaa 0x84c10e899f0996))) (q (q (w 0x20643ea887d108e 0x2384376895f11b6 0x220210ec2f50d2a 0xacc0aa81a10bd2) (w 0x23a440c821d1936 0x14543c582f50d2a 0x31f426988311c0a 0x87601387ff077e)) (q (w 0xacc0aa81a10aad 0x1a544af88e9191e 0x87c3ff8c7d05e6 0x22146fc8e051032) (w 0x9c40c8831043a 0x15b426d850a804f 0xa7414f87d6843b 0xbce0d082b2844f)))) (q (q (q (w 0xadc15980a30481 0x2d7c12b8b608147 0x96c12c86088483 0xefe266859684af) (w 0x1734294836f0bdd 0x95464343c197e2 0x2422269c1430b9a 0x8bc5ca451592de)) (q (w 0x178c20d85bc8a2f 0x38144b845558bbe 0x17a62e68c868aaf 0x133458586fd0a75) (w 0x95412c82768ccb 0x24b610587668d63 0x17ea4b7cde51111 0x34c449949799452))) (q (q (w 0x9c0818107195e 0x2a6670282f89453 0x34821f8c23707e1 0x2b0c4e64b6182c2) (w 0x27360d082f90d2a 0x2b0e6e7829b0f15 0x256c2e58a7f070d 0x21fc5ab8607183b)) (q (w 0x273264dc4ad1092 0x15bc3ff88830402 0x374e04087669b53 0x25ba6f2c2d513ee) (w 0x15dc6d4496f925a 0x1d9a6d4c2d51556 0x21a44418a5d07c2 0x9426f9c5770ae2))))) (q (q (q (q (w 0xa4c2dc80bf0432 0x191c33986190086 0xf141c186b50c62 0x144c0ab84f30752) (w 0x26c04c85850a22 0x2041f08df503ce 0x269446d869905aa 0x1a6c31b89c90d2a)) (q (w 0x67c0cc876717da 0x15b443488811bca 0x21f442388830ade 0x37cc3ff84790faa) (w 0x36a45f6869b1392 0x379433984be8087 0x160c20e835f0746 0x293c52e81a10bf6))) (q (q (w 0x37cc3ff80430a9e 0x1a5c34d897d1392 0xb5443e884717da 0x25bc4968da908f2) (w 0x20c2021c8311112 0x27da04cc92d0aae 0x2fe4348dd31c0a 0x1ffc4418e051399)) (q (w 0x94655585770ade 0x1a6c28789c91bed 0xe0e54c88691102 0xe0a1d4c56f0ada) (w 0x28a1c1c5750aee 0x78c26685df029e 0x236c474871711a6 0x169c17c86950d32)))) (q (q (q (w 0x154c3068607059a 0x22042878ac30a9a 0x9c130887d0ae6 0x12b41c187ff0342) (w 0x2641d4888304a2 0x68405f88310086 0xea444183830ffe 0x2a2c0f140bf9062)) (q (w 0x1a6c46d87171392 0xe0e0d082f90d2a 0xe0a1d4cc1d15b9 0x2204441854d1c0a) (w 0x15cc2b78c9b0ffe 0xf321c1c4ad0aee 0xf364428a290cbe 0x17046e083f5044d))) (q (q (w 0x15c41e68882844f 0xf6c1b983c4879b 0x13cc50284c9176e 0x15b45dc888114fe) (w 0x374c48881e71106 0x143411383cd0ffe 0x1bec4e989c91bee 0x1a5434d88db134a)) (q (w 0xe0c4348e0505f2 0x94425680bf110e 0x9c418884910fe 0x10e49680990086) (w 0x2660d08c751221 0x2fe3dc85a90f79 0xbba113c08103c9 0xb34378425183aa))))))) (q (q (q (q (q (q (w 0xb1439f82ca8707 0xc041828444878b 0x81e10382fa879b 0x283225fc2e30f55) (w 0x16740c945578662 0x2f8c2ca45b98b36 0x18c665085ee8c33 0x18de47086950549)) (q (w 0x191e4ff8b730f01 0x1a2a32fc20112e1 0x1f7a345c149002a 0xb7c09a46f18b82) (w 0x242417c8299052a 0xfbc161473f8402 0x1d1e451874687df 0x24b60ff808113ed))) (q (q (w 0x1d724b7c3f30e6d 0x9da4e6c775051a 0x1cdc42c4a298256 0x1812545c3051096) (w 0x1a2233bc1550cee 0x3ec3d54a998426 0x13842ee4ac390d6 0xa0413e4b7389ca)) (q (w 0x2f8e0f382fb0296 0x1e8260ec1311bf5 0x371a3d0c0151aea 0x22fa63ac00f0032) (w 0x17ba64dc7bb05c6 0x4bc5144ca18b96 0x280e50188b69453 0x2e226d4c2d30ea9)))) (q (q (q (w 0x8045784dc786be 0x364e6c985ee9ba7 0x4c236ac6d50901 0x34ea6f2c6c902da) (w 0xcc427e4d3b82aa 0x37de2a788729be7 0x205c6ffc28d10ed 0x30cc1468d609c0b)) (q (w 0x3c00c86a49ac3 0x212c4754e07802a 0xf62704c88b0fb2 0x2bd2705c3db00ee) (w 0x55469b47138e26 0x22b46c188b69c1b 0x20e46c1883e9c1f 0x20bc48888729c23))) (q (q (w 0x114e22c84529c27 0x38561858391026d 0xcfa63ac76d18e9 0x2043b44e178732) (w 0x80c0f34e1990d6 0x21e270dc7691c32 0x37dc2ff4e1d9bee 0x359c2fe4e1f90f2)) (q (w 0x267a710c889110e 0xe46314e238ea2 0x1d2a712c27d08ae 0x68445c4e27986a) (w 0x5b468c4e299082 0xe463f4e2b97be 0x1152716c6bf17be 0x3c5484e2f868e))))) (q (q (q (q (w 0x3c6bb4e318ea2 0x167a0a4c0150292 0x35de2e0864f15ee 0x2d0a719c5c116bd) (w 0x10946964e358a1e 0x182c30685cf0aca 0x80c47f870c9c6f 0x9f401c89c291ff)) (q (w 0x2cfc11f8d209c73 0x33be2a78cee847f 0x381a690c54f1619 0x2c0874e078f66) (w 0xc2c1c78a289c77 0x28a40b68cba9c7b 0x41c4df8dcc9c7f 0x16742854e41880e))) (q (q (w 0x23c57e89909c87 0x18c047405f80be 0x38ac6068b4695fb 0x36c228842f17c2) (w 0x1dd40408876968f 0x37166e2877297c3 0x2e2a666c3ad1999 0x5c6b24b8b89d2)) (q (w 0x34962178d249acb 0x335a302c4bd0c09 0xa746ac4cd78976 0x233e05588ce9ab3) (w 0x2ff254bc4b3152d 0x9646a04bfd863e 0x1476270851c9a83 0x69a5b4c42116d1)))) (q (q (q (w 0x4a466a41a7824a 0x36ee11c8dba99ab 0x9026eec4b91bb9 0x6c6b24241938a) (w 0x340625d8d009acb 0x2ff254bc5c7152d 0x139466a4bfd86d2 0x2c5e16a8b1699ab)) (q (w 0x12c225cc4b91a45 0x18c65a44b18ac2 0x354606b8d509a47 0x38ae4388ced11b9) (w 0x104c2118321169d 0x336c6924b4f99ba 0x336e06d811b0212 0x2dbe5b7803318b1))) (q (q (w 0x20ba62cc4ad0991 0x167a722c75f07c2 0x133425c4e47861a 0x2fec2b783948973) (w 0x392607d87bc872b 0x392e5a18ae51aa5 0x305c726c331111d 0x153c67c4e4f8886)) (q (w 0x394e1f086049ca3 0x1dd44588be110ee 0x24161f089049cab 0x1e521e6c3cd108d) (w 0x223a72bc88308c6 0x237272cc7b501f6 0x4ba46bccf911ae 0x16a446b4e5b8466)))))) (q (q (q (q (q (w 0x392c6ad4e5d8a9e 0x118c3c94b439686 0x118c72e4e4b9102 0x20c4420883d1072) (w 0x19ea418c83b0f06 0x39c2ee4e5d87ca 0x18ec469809b0bbe 0xf8438687150e1e)) (q (w 0x397e06d82788c77 0x2e7c20e85b111d5 0x398616c8c250bf6 0x125a72ec3e31cb9) (w 0x29dc59c4e63880e 0x2d82732c40714ca 0x28ec1ae4b61827e 0x2416101890486bb))) (q (q (w 0x390e0c88e4304fd 0x21aa5d0cba1064d 0xf442644e678946 0x39ae05d864c9cd3) (w 0x1df24c7c0d5131d 0x1262736c6931baa 0x2be2737c38f020e 0x35b46978bd303de)) (q (w 0xc6411a86e11992 0x8d44798aa883df 0xe441c7857891e7 0x8cc06a8a909ce3) (w 0x1f9442c8a3a9ce7 0x4c46b68a288fcb 0x2cc5ef4e758632 0x180c24c4e7784fe)))) (q (q (q (w 0x1b240348b031bf6 0x39e658482c50596 0x39ee16382e70f41 0x1e8273cc2351cf1) (w 0x39e23d0ce7b035e 0xb344fb4e798026 0xb2c1628e7b832e 0xb14119812c9cfb)) (q (w 0x8d46fd4e7f858e 0x3a0e08086a49d03 0xbe2742c6bf092d 0x32bc4c84c95992a) (w 0xb842aa4e878206 0x177c17b82fb049a 0x2f7c13e85890502 0x26ec599814b09be))) (q (q (w 0x234c126c50f118e 0x1c2c38788d10dda 0x21448c42e18e2a 0x3a26068899c8e1f) (w 0x3a2e08081050d4d 0x351a746c33110e9 0x351e20a831d0842 0x22ba1dfc3f3077d)) (q (w 0x3a3660b84431d1a 0x81a6a3cd4718c5 0x1a5450c42078532 0x4c65a4a1991c2) (w 0x29043a78e7f00d2 0x291e5238e7e9d1f 0x39fe00983911969 0x2e8a748c0611231))))) (q (q (q (q (w 0x2cc5a84e93825e 0x3a5606d845096a3 0x3a1a74bc0630241 0x3612743c42f020e) (w 0x13346b44d85815e 0x3a3c748874e9d33 0xbdc47c82b49d23 0x2f9a347c69d0d1e)) (q (w 0x3306660869d88de 0x12f43d58981105d 0x9fc02182131d37 0x38fc06b8e9d8502) (w 0x1a7466081090ae6 0x44006800b02da 0x350c2f7469d81e2 0x159e17585669983))) (q (q (w 0x12b452b83e90991 0x330414e800f0ace 0x15bc0df801114fe 0x345ef81650016) (w 0x15dc06b808b041a 0x22ac31288368acf 0x1ecc44f82e90c12 0x51427588051136)) (q (w 0x256c2b3814709da 0x15dc34e80f11186 0x255453545678ade 0x169413f87290922) (w 0x1a742b786c90022 0x26bc25686668c4b 0x442660c983059a 0x116412780ef012a)))) (q (q (q (w 0x17b42f58b890502 0x10742d3850d0a22 0x17ec2c18a5d0746 0x25f431e89c9149e) (w 0x1a5c34c869b0c86 0x1754171854f05f2 0x93e1fa8d5e812b 0x18926afc5c1095a)) (q (w 0x15bc36485a109da 0x25442046258d3a 0x20ec3d287830ebe 0x84c660882b1072) (w 0x2d4c4618d5f0c4a 0x15bc36485670b12 0x15dc34e80f101ae 0xfc2898182812b))) (q (q (w 0x9e430f8281026a 0x86c111819f0332 0x260c64a86990426 0x1d9416981ff05f2) (w 0x1eac41787d110ea 0x1e24436884310e2 0x2f7c021814b097a 0x1a74078801f001a)) (q (w 0x86e04a8abf01ae 0x12442d38a0f0a95 0x27b2111c5a50b42 0x10cc21d8075073a) (w 0x132c29e84fd03b6 0x21e455d820d0446 0x65c0d0819f05d6 0xadc6de87891abe)))))))) (q (q (q (q (q (q (q (w 0x52c0b28281053a 0x9e447486ed12fa 0x1a5434b863f04fe 0x33045bf868f0426) (w 0x1f4416987651186 0x210c43887ab105e 0x86c02184bd10da 0x1a74078800b157e)) (q (w 0x20ba0cfc09501ae 0x10c10584bd1982 0x5a45ef827f0426 0x25406b819f157a) (w 0x77a04ac0f1001a 0x1a5c34d897d12f2 0x804171854f05f2 0x2520efc4cd033f))) (q (q (w 0x2d0467e40958212 0x2f7a10dc327178e 0xaf413f4223801a 0xd0c6ed821b0446) (w 0x45422a83fd0072 0x25406e846f08a2 0xcfa04ac69d0022 0x25542648947199a)) (q (w 0x29aa111c011140a 0x9e413f85e711ee 0x15946c58cba8877 0xaf4305860d0bce) (w 0x131c2618a7f0876 0x230c59288890446 0x256434e80110aee 0x15bc44187ad10f6)))) (q (q (q (w 0x2c377808b0086 0x88e04a805d1556 0x2aa420a84251675 0x376c01c8343166e) (w 0x374237845108aa 0x3434e80950446 0x309424e8498812b 0x8340ed854d0a7e)) (q (w 0x65c7098a2b00ea 0xb4c4fe88db12fa 0xbac43c86950d2e 0x7fc15287ab105e) (w 0x12f46af800f0426 0x9fc55f8aaf157a 0xa0414e829f17be 0xc4044808b0086))) (q (q (w 0x35c09080771a92 0x88e04a800d0016 0x9fc474821305e5 0x325417c814b0d2a) (w 0xe1453f443b8342 0x18966be84988acf 0x367a34eca750931 0x53c24e85fd0b5e)) (q (w 0x21d443c88710992 0x37d41ab8bfd1086 0x345428685290b06 0x2af45578a2b14fe) (w 0x2c5a746ef8246 0x15b437748f7801a 0x1d3c16682e711ee 0x25f44e481e5032e))))) (q (q (q (q (w 0x1a5434b869b11b6 0x2af400782fb13a2 0x2aa455f88c3155e 0x22c140829d053e) (w 0x1dc6a480310112 0x25400880d70242 0x27453042238446 0x376c1fe8343064e)) (q (w 0x374237845108aa 0x88e04a80110446 0x2c555808b1971 0x1bbe111805d012a) (w 0x11bc22a80331971 0x88c02e86ef01ba 0x1e2204ac00b012a 0x21c41058223883e))) (q (q (w 0x10c25e8877097a 0x10a377cabd012a 0x3a7471f48f79d36 0x2c07886ef02da) (w 0x1bbe06b8011001a 0x2b7430f8d9b10f1 0x14c079819902ea 0x27f415382e90b4e)) (q (w 0x8bc0ff896111ee 0x2afc23182d30426 0x1eac140827f17be 0xc404487891502) (w 0x1bbc09080771a92 0x21b4421882f0fa2 0x3402184bd10ee 0x2af406b8095003e)))) (q (q (q (w 0x1bbe169843a8333 0x125c4bccb690825 0x1d3c17784ad13fb 0x1a5446d81e5032e) (w 0x2aa455f82a503fe 0x22414087411502 0x48403b8d490062 0x25400681990212)) (q (w 0x2dfa0cccabd01ae 0x107c3ca4a019402 0x1de2507c8b7115a 0x26cc16987bb083e) (w 0x107c3c14a618876 0x283c530883f1072 0x42402188c314c3 0x230c20f4a758242))) (q (q (w 0x29d440688070efe 0x42402180950ade 0x35c0cc808b0242 0x6660cc85770ae6) (w 0x29d645f841f0f35 0x2dfc26687170d29 0x1c5e3dd88bb05a6 0x311a500c1a11401)) (q (w 0x3622218c4310866 0x2a041744c479ada 0x174c250860d1976 0x11a42368a77084e) (w 0x44c57189bf14ce 0x2c203811518d2 0x31a60cc80950022 0x2cc422a83fd1761)))))) (q (q (q (q (q (w 0xf62660c01114ee 0x115448c84c70922 0x3741a48a790116 0x42448c44918332) (w 0x340b4808917be 0x12442bc8d6d81ba 0x31a63648c690332 0x1ee26bec2e31835)) (q (w 0x1ef26cdc83d1302 0x27d46cfc8411302 0x7fc38b49f59b36 0x22c445b8a03101a) (w 0x1dca38bc775107e 0x22d445e8dc513f2 0xb8c3d24d9b907a 0x203c4db8c1a9b7b))) (q (q (w 0x64413e4e9b9016 0xd2c20384db0a16 0x31a40b68b8317ce 0x33020c8c19901ba) (w 0x31a62038a65137e 0x1d3c14082cd05e9 0x52c0cb8bdf04fa 0x234433781e703ca)) (q (w 0x143c0408df50e2a 0x201444d876d10de 0x124404a800d114e 0x6446348d6d1186) (w 0x260a402c19901ba 0xa6c4fa4983935e 0x27d64c1883f0f06 0x17840f3808119e1)))) (q (q (q (w 0x1a5446d8e9b1c56 0x230c17d869911a6 0x203404089d09c57 0xa04715877510ee) (w 0x11644fa821304f2 0x38b45ef84550296 0x2c9c078810907da 0xc6c1908a2b14ca)) (q (w 0x35b446188051982 0x254008800d0922 0x66406e819118d2 0x178a0c8c1910ada) (w 0x1bb446984f7169a 0xf8c1f286950d32 0x143c1058b1f11b2 0x221426681998536))) (q (q (w 0x34364867d1d02 0x254443894b003e 0x220c562876710fa 0x22c65c8b370ade) (w 0x64402e800b1556 0x12460c88aab0ae6 0x2cc422a83ff1761 0x38c2402c01114ee)) (q (w 0x2aa45408b9502ca 0x2cdc6c48235188e 0x25404585771232 0x252e24880dd0322) (w 0x6444facb371231 0x12ec4384b378922 0x2aa44fa4b4d911e 0x252c2bc81690112))))) (q (q (q (q (w 0x1b2424880dd0322 0x31dc20a8a789297 0x3742bc89f5801a 0x2dba5d8c1910922) (w 0x62c0074b6f801a 0x3384540822b0582 0x246459b8bb11aae 0x34005894b16de)) (q (w 0x3740c880950022 0x2c0c59b494b8922 0x13b4549808b13ea 0x3740c886c91296) (w 0x15845b1494b8922 0xe46534bb18636 0x2a94554829b187a 0x2a7424880dd166e))) (q (q (w 0x30f2634c191012a 0xcc140845508b2 0xc6c03d8c691a92 0x20142b78095153a) (w 0x31a60c8849101ba 0x5a40448aa9166d 0x6442b78b4d18d2 0x31a64a5849101ba)) (q (w 0x644634856f1525 0xc8420a4c699296 0x11642a68b31072a 0x234c4e48a1319f2) (w 0xb0417d86990d36 0x32ec13f88c30502 0x246459b8cdb0ae2 0x27d45b78a9d169a)))) (q (q (q (w 0x34005894b18d2 0x3740c880950022 0x12ec3b440958922 0x33b425d86f69297) (w 0x2c7218e3e8def 0xd2c0b680dd0022 0x6445f38469082a 0x124404a8b83001a)) (q (w 0xe3c04383d8812b 0xa9c23b813706ca 0x1aa20c8c25b0bce 0xbca1b2c9431722) (w 0x34d43d242f3935e 0x1aac03881168923 0x3cc3388621048a 0x78c15b807d029e))) (q (q (w 0x26bc714891105e6 0x22a443287f11172 0x22cc3bb880f0f7a 0x117424889af13b2) (w 0x23a446d80430882 0x1a5c321869512da 0x6bc559407185f6 0x12c00a81c100e2)) (q (w 0xd5c34b897d06ca 0xc9c19482fb053e 0x279c1ec88c30de6 0x127425684ab0916) (w 0x6442648119023a 0x254130828104b6 0x255406880c30b12 0x16842d386690e52))))))) (q (q (q (q (q (q (w 0x1c636485a507da 0x12b4261897f0ba5 0x345c09f813d0932 0x1c413b8e3d167e) (w 0x1ca40688669012a 0xbca038c6c90b42 0x22fc41f8ca91256 0x1b2c22040f38eea)) (q (w 0x45e14d846305f6 0x283c08b80f31019 0x130c1ec85ef0652 0xfb42cd84ad13ce) (w 0x126c24c88c312aa 0x41c1c7808715b6 0x8d409782710086 0x1b2404a80710426))) (q (q (w 0x1c606886690186 0xe3c0438a4907b1 0xc7c35b8353020e 0x3cc2bb807081e7) (w 0x260a038c09501a2 0x29044ae80f1095a 0x26f43e4812f0402 0x41c58a40f38426)) (q (w 0x23cc0798a90822f 0x1c42bb8117012a 0x1f4a038c6c907e2 0x3ce04a8caf097a) (w 0x25f443c8df70bf5 0x21dc34b8b531abe 0x20bc20f82d316fe 0x12f443887890f56)))) (q (q (q (w 0x1b2455e820b0086 0x6cc165414f80e2 0x15e42d085a7029e 0x1b241f880f3020e) (w 0x1b5c53f419180e2 0x107c43b85ef0986 0x12f42d388710f12 0x8d41388043029e)) (q (w 0x41c55e820b0322 0x1b241f880f3002e 0x15e20a7c071155e 0x41c4ca419180e2) (w 0x1c40a781911562 0x1c604a86c907e2 0x10cc3a6414f8ade 0xa0413889ed0b42))) (q (q (w 0x15642f585ef0a1a 0x18f42fe85ff0b4e 0x1a6453f86ed12fa 0x2fb443b86950d2e) (w 0x21e43d5841f135e 0x210c3e88871105e 0x10c10584bd10da 0x2af424e84ad13ce)) (q (w 0x41c51584991612 0x3cc00b804b0722 0x3ce55780c301a2 0x8dc0c8c5711521) (w 0x24e46124245812a 0x21e43d5854d17da 0x167425e854b105e 0x2a4424e84ad0086))))) (q (q (q (q (w 0x126458480611186 0x41c09089950936 0x3cc1228ab10722 0x1c604a8071029e) (w 0x28e409784ab1355 0x26fc04a80db1332 0x3ce20385a507e2 0x25407980db18c5)) (q (w 0x29dc74a40f3880e 0x3cc18786c914ca 0x1c60388407137e 0x1b240688e810085) (w 0x3ce02e8aab0ade 0x2542bb88f30085 0x3ce02e8aab01e6 0x2c7a0a7c5231801))) (q (q (w 0x3ca122c50f0536 0x1322179c07101b6 0x11a43794353928e 0x8dc20585a486cb) (w 0x5141748c8687e3 0x2c944204433928e 0x260c41987a51076 0x8bc2cd84c90866)) (q (w 0x2a4446184470426 0x26642bb856f07b2 0x19c0788d2514b2 0xfc468c80871232) (w 0x254038805d01e6 0x39a422a443385e6 0x1eea2e9c4c5098e 0x19c641f88b70dde)))) (q (q (q (w 0x20e44d9829b0265 0x1f8442a8793115a 0xee42a6867111ae 0x169c22c846f0986) (w 0x26fc2cf84511472 0x15bc219807b1186 0x19c02d85d30aee 0x346404389191a4a)) (q (w 0x162404a826107e2 0x3cc1798a5900ba 0xd942d1443380e2 0x8dc2058b971602) (w 0x174e2b786c886cb 0x36a43af44338866 0x265c338c2f711b2 0x1cd446886cb8af2))) (q (q (w 0x2a74552829b1426 0x34645a6845908de 0x1740798c630816 0x1c4219809505e6) (w 0x9f40c582a68ddf 0x1a5437689bb0296 0x145c54e829b0d96 0x26545e68c6f00ca)) (q (w 0x13242bc89e7010a 0x102c68c83ff169a 0xc6c194805d18c6 0x1bbc22a83511932) (w 0x1c407980950866 0x375403d46cb85e6 0x1164237846d153a 0x52c540827c8ddf)))))) (q (q (q (q (q (w 0x1bb430489bb05d2 0xbec67c86950a9a 0x31bc54e829b05c2 0x2f3418d8c990be6) (w 0x1154264832906a2 0x166c55288c30dde 0x15c44798a91045e 0x318c20583ff169a)) (q (w 0x10cc04a82f301e6 0x1152117c6cb00e2 0x8bc4908351098e 0x10cc04a82f301e6) (w 0x16740c8422f80e2 0x3cc631822f0d92 0x1c4219809505e6 0x3ce1198ba280e3))) (q (q (w 0x32d20c8c8cd142d 0x31fa117c013021a 0x32cc24d42f38aee 0x91422c8b108867) (w 0x6c2008a388b3b 0x11241c3440194b2 0xe1e4ae849307fa 0x1afa107c20f0925)) (q (w 0x43417946cb8aee 0x2541c783870932 0xe1e25689690026 0x15ac0a181d91c6d) (w 0x12b457683fd16d6 0x149c02283708ddf 0x1bce2378dda8a4f 0x320a394c38b0925)))) (q (q (q (w 0x11b4595473587da 0x177c1058cf08e9b 0x2336287829b048a 0x235e502895506a5) (w 0x113a495c3d1089d 0x2b724bfc30d0612 0x2adc0a181d9121e 0xccc2b54983895a)) (q (w 0x256c2568ab71306 0x301408c8a608667 0x25542bb869d1186 0x1c419980430992) (w 0x26ae256895d12d2 0x1a7625681090d39 0x26aa202c1030809 0x15bc03883330d3a))) (q (q (w 0x32e41e989908d3b 0x10bc06d8e87070e 0x1a741c3c071012a 0x13241e78bb687a7) (w 0x256c1e98a7f140a 0x25a44ae8071070e 0xebc5db4387895a 0x41c55843d38642)) (q (w 0x15aa34eca630866 0x2adc4c183d30a7e 0x1c425683870d3a 0x14fc5e14983812a) (w 0x13241d58b4916d6 0x12b41c3869d1306 0x21da29fc09500e2 0x26ae4438983897a))))) (q (q (q (q (w 0x126420480631321 0x36c7438c630242 0x40c5a88cdc93db 0xe2c3038ab10bce) (w 0x257453f8bb9075e 0x254256869d12d2 0x23c0688a729473 0xe442b88a499562)) (q (w 0x132450283ab1786 0x27b434e853f1472 0x1c404a84ad070e 0x14fe0d089f6870f) (w 0x4ec09b82a71451 0x40c7448e8493db 0x39bc4ae809513da 0x133421887e693ef))) (q (q (w 0x16a42a785f90a1e 0x1a9c35486930d42 0x32c2218c9431266 0x26bc29f45f98d7e) (w 0x118c14d88311d36 0x20fc17189528a7f 0x14fc45f880d0f76 0x230c3568043141e)) (q (w 0x3a24090807713ce 0xe1c2b780d10206 0x14fe4fb849d00e2 0x1f9e083838f0865) (w 0x15bc04a853f0862 0x27dc24e8071070e 0x263c2618bee8863 0x26740908d190d7e)))) (q (q (q (w 0x10bc06d8e87022e 0x27f2218c0950862 0x10c4558810700e2 0xeac3f1453f812a) (w 0x88c43b48318636 0x18ea111c4bd10e2 0x21a43c5850f1ace 0x82c1118881110e)) (q (w 0x40c0908077157a 0x10c41c3807101a2 0x10c1778e8e8c77 0x149c111813f027a) (w 0x1c426184c50416 0x41c55e8355070e 0x14fc25484ab064e 0x25431d8ab1002e))) (q (q (w 0x35521aac431155e 0x3a44628813d1502 0x27b43878c7f1522 0x3a1c6b28c630812) (w 0x10c41aa842f01b6 0xd561c38071012a 0x4dc4de819f1c0d 0x15dc53f81390276)) (q (w 0x133435b895b12ba 0x1a4c2b786a90d42 0xe1c03880951286 0x1f220cfce6f06aa) (w 0x1bec2198ddf0212 0x293c340873b06e6 0x153c2bb89bd05c6 0x1a94266856f0d52))))))))) (q (q (q (q (q (q (q (q (w 0x250c35486930d42 0x1f9c218c49d0ade 0xe1c0388095033e 0x3a242fc8120833f) (w 0x67e0cf80d10206 0x11bc08b898f1a31 0x2540cf842f01b6 0xb8c340419f86aa)) (q (w 0x21e43d584cd1bee 0x222229fc87110ea 0x12f41f087ad0d3e 0xdcc1c88abb0a7e) (w 0x41c24b8433093a 0x14fe5fe83ea8867 0x29fc68a850d0865 0x41c55e89791a36))) (q (q (w 0x10ce5578ab1002e 0x7cc66e8afb1ced 0x40c090808f0ae2 0x254219801301a2) (w 0x67c1aa838700e2 0xff45ed83508867 0x11bc6318ddb08aa 0xd540cf843301b6)) (q (w 0x67e0388095070e 0x2a34100859d1ba9 0x1f44d143558aee 0x664166815782ae) (w 0x4f43b385cf190e 0x4143d08201027e 0xd540218a8d0966 0x21f44ac83bb0aee)))) (q (q (q (w 0x22142b78883099a 0x2b14443867d00e2 0x2e121aac19f00ba 0x25043d687670416) (w 0x221443d888706aa 0xd560cf805d00e2 0x29fc23a84c70ab9 0xe1c0a788d6870f)) (q (w 0x1eb459288890f42 0x10c546810518fa 0x21ec4ac80950aee 0x21c2b788831092) (w 0x53e1aa819f00ba 0x230c02182331cf9 0x4847448077151a 0x404021435580ba))) (q (q (w 0x32bc04a893306aa 0x53e0cf814f00ba 0x2a441eb80af1231 0x254365857708ae) (w 0x26cc60d435581b6 0x26421c3c8b3115e 0x53c06d809506aa 0xf5e2128bc686ab)) (q (w 0x4c0438d2505e5 0x2540a780db06aa 0x2e74509414f80e2 0x1a54376850f09f6) (w 0x2462179c69911a6 0x1afc058827f03e6 0x36c6318d470166 0x1c40cf814f1556))))) (q (q (q (q (w 0x41c36b4071812a 0x25820cfca49029f 0x16a4591435585c6 0x21e443b87890f56) (w 0x10ce02184bd10ea 0x10cc02184631305 0x5c00d8ab08867 0x167606a8c648abb)) (q (w 0x17e641784bb1065 0x18ee44b84bb10f1 0x1eac41784a31849 0x804497468190d6) (w 0xc2c2b346b79212 0x1b2e2b980708acf 0x34408c858913f9 0xa6c169843b0266))) (q (q (w 0x1e243d58877105e 0x10c25e88430fa2 0x82c55584ef04c2 0x2aec2ba8abf157a) (w 0x25e221dc0710ada 0x20c41cb80691566 0x125c24c8b690eb2 0x15d42b6843b0212)) (q (w 0x67a21dcaab00e2 0x2aac03880950aea 0x132421d8a7f033f 0x1b2c04a855d155e) (w 0xa6c6fb8b168daf 0x12f443b882f10f2 0x1be435847e78086 0xb140d782ef159a)))) (q (q (q (w 0x15d411a89e91566 0x387a418c1090ada 0x12b424e8e21097a 0x3a3c166893b1556) (w 0x8043f381091062 0x2542ba856d157e 0x2aac256849d00e2 0x1f9e36b86cb13ce)) (q (w 0x1f443d582d30265 0x2afc25e84911086 0x169c14088c31576 0x15b42ba88310086) (w 0x2a1c2f585f10b12 0xc9c3f384750a3e 0x127425684ab0952 0x1c427782610dae))) (q (q (w 0x1b2c2ae8aaf1556 0x134402b4133812a 0x397433986e90d6a 0x272470f8a5d094e) (w 0x14642d986fb12fa 0x258434a86970d36 0x82c46c8c1b1246 0x2af414d846305c6)) (q (w 0x2aac23c87890f56 0x37dc55d884310da 0x28b202bc4bd10f2 0x1ca469644a78812) (w 0x2fb46de82f889a3 0x15d457e84988abb 0x4cc74389190ce7 0x1ad604a80710d96)))))) (q (q (q (q (q (w 0x1b5e24c898f1bcd 0x9f40a38141054d 0x11541a08509064e 0x1ad425584a90986) (w 0x10bc03880db1aca 0x23045f446b58266 0x12a419383410a3e 0x2cf44bf84ad0956)) (q (w 0x1c435a846f1bb6 0x17c73e46b58266 0x254692823500ee 0xba202fc0db00e2) (w 0x181c30585651a82 0x15a40e08e088acb 0x16470983b90976 0x1661ce807700c6))) (q (q (w 0x1a040e084bb1c11 0x16c1dc854d0ad2 0x2a7c02c891900ce 0x18ec1b285b30b6a) (w 0x25403d805f0aca 0x29dc1ce846d01b6 0x15b4549842f1aca 0x1a5c4be869511b6)) (q (w 0x146428d85e10b4e 0xbec34c88d30bc6 0x116403885751186 0x2a742648aa50536) (w 0x1b2c35a8133167a 0x19ec0cd813480b3 0x18e421887300bf 0xd9625d83e10ed1)))) (q (q (q (w 0x1f443fe806303c9 0x35ec2d585ad06ca 0x1534692858500ee 0x16437b8ab70aca) (w 0x2dcc2d3851b0a32 0x234c4e485e10bc6 0x1a5434c869b11b6 0x15d42b688c305f6)) (q (w 0xe7422c80db012a 0x1c42178d6514ee 0x1324552829b1526 0x1ad40998b3d153a) (w 0x16b403140598d96 0x371409284bb0b56 0x17840f381e31c36 0x178c28c851b16e6))) (q (q (w 0x1ff425d88008acb 0x1ca64a587648dd3 0x20ca340cdf70d01 0x12ec1f0889118e2) (w 0x1d645a346818d02 0x1f9e06d84510026 0x262a3feccc504fd 0x20c66928235020a)) (q (w 0x1ff246bc9390d01 0x105448c80130166 0x130c2288a3d0846 0x1ad406d8071012a) (w 0x1ff602c81330d96 0xa043a188d10ce1 0x1424418827d0d02 0x2e5c54f87290ada))))) (q (q (q (q (w 0x251c31d80950ffa 0x36c26184550682 0x1c4099842f1aca 0x1b2c35a80591526) (w 0x1eac25d87ae80b3 0x1a0657787548267 0x11bc53b83b3156d 0x29dc1ff8b668d6b)) (q (w 0x131436b46cb92aa 0x2547438919098e 0x1b5e21780db00b2 0x10523fec4c700b1) (w 0x15d42b687e71692 0x1b5c3fe845100b2 0x2a0a36bc07101b6 0x1b5c1f38c91068e))) (q (q (w 0x13bc21780db1aca 0x2f0a36bc05900e2 0x1a741d58b490ada 0x2aac02c8071012a) (w 0x15cc02c84c50dae 0x3a1c731469d80e2 0x142c13981208daf 0x17ac08385990ce6)) (q (w 0xdac1b18d911562 0x67c69683eb081a 0x1b5c263856d0876 0x1a7402c8071012a) (w 0x1c42b98059098a 0xbec46b863a833f 0x9f4689828116c6 0x15b4284820b04fe)))) (q (q (q (w 0x20c41938b410e52 0x24842288d1907fe 0x2aac3fe80db172e 0x1a7402c80951526) (w 0x1c40cf805d1aca 0x142a02cc0710ae6 0x2df457640718296 0x2dac5a086ee812b)) (q (w 0xae40cb8bfa833f 0x248215cc3ab1682 0x27ec1938721065e 0xae62d4821f0572) (w 0xcbe185838514ed 0xe16146815512c9 0x1643c082451041 0x1a761c7822e8877))) (q (q (w 0x24aa36bc20b163d 0x113a377c629084a 0xf461e88a17084a 0x297438a88d111b1) (w 0x83c04a47e78416 0x2574203846f167a 0x229c43183268ffb 0x1fd246bc46f08da)) (q (w 0x1e8c410882303be 0x1644148825104e 0x29dc610832683bf 0x25fa491c407137e) (w 0x122c1ec493b88de 0x254e19e89469297 0x20424adcd810c51 0xe1c458498393f2))))))) (q (q (q (q (q (q (w 0x1d744c187f4870f 0x20402c88291046 0x16440b875d0fea 0x1e046bf8b229307) (w 0x16441488270f46 0x1ed46be88b29317 0x46424a498f915e 0x268e186830b1332)) (q (w 0x1a844a189cb0d25 0xdcc1c586a70d52 0x20441f08c70937b 0x20a440b88230eba) (w 0x241604089049397 0x366c2d4821f1081 0x27a64c18e9b0bc2 0x1dd44068905107d))) (q (q (w 0x241643b88bf116e 0x27a46cd85a91b3d 0x234c4828e9b0bc2 0x260c4ff82fb0d32) (w 0x260e46180f10212 0xb1446985e31209 0xbec177823d0d32 0x14ac4ff813f027a)) (q (w 0xc4285898b0a1a 0x48420484470ce6 0x15e4461898314e2 0xc626d845900b2) (w 0x19ce50988d50ce1 0x1eec46aca1b107d 0xe1c33989059176 0x3c408489cb13fe)))) (q (q (q (w 0x2244de498380b2 0x29c409084990812 0x116401885751306 0x112408c8a7c8063) (w 0x20416980989307 0x208c3ae87f51022 0x161204cc8170f46 0x79c6e28c8f1c8a)) (q (w 0x202c64787f69317 0x14342c147f79316 0x27243fb814b0a16 0x1a5434d88db12be) (w 0x230c04c89ff05f6 0x26626d80590af2 0x1fde10583e10489 0x209c410875d0f02))) (q (q (w 0x20e24c5c059102e 0x26f645787b51436 0x234c4de8a131209 0x262c4ff86710d32) (w 0x3c408480990aea 0xebc2508499088e 0x260c0188a310a9a 0x268c234845914ee)) (q (w 0x17844b48d6e8063 0x358446c869911a6 0x5040a288a70eda 0x116402c8031028e) (w 0x115c64e8c5c8063 0x29f44c181090206 0x1640188407137e 0x18ec37b83548063))))) (q (q (q (q (w 0x5c00d8a9e8133 0x286c41749838022 0x18c56381e49347 0x16ac2d6886b10e6) (w 0x15946bd83650246 0x153437482cd0b0a 0x169c51885750c16 0x2dcc5a6851b0a32)) (q (w 0x272450985e30bc2 0x236c37d864311a6 0x1a5434b86990d36 0x116404c820b11b2) (w 0x1ca40998a9d08d2 0xe7402c8aa313fe 0xc4549898314ee 0x15960aa891a80c7))) (q (q (w 0x16142ff83651ccd 0x27a42a787e493d3 0x82c17185b30b6a 0x2f0429a47e58e52) (w 0x11ee20e847b130a 0x14d2000c00119a5 0x2dc23f80f915fe 0x21cc23d806f0002)) (q (w 0xd9442187d110d6 0x182c2a682cd0b0a 0x169c3f2863b16c6 0x17845b9851b0a32) (w 0x18f44e48a130bc6 0x1bec321897d11a6 0x1a5434b86990d36 0x18c2c4820b11b2)))) (q (q (q (w 0x27fc4c18a77073a 0x2a740998aa50e52 0x1640188aa31526 0x82c574403188b2) (w 0x33b4678869b07c2 0x263a031c96105ee 0x28ac73281090ce6 0x30f444d447b8646)) (q (w 0x15c423d8a770d22 0x11ee4ae84590ada 0x2c9c53b840714c9 0x22ea348c46912d2) (w 0x101c078810911aa 0x209c3dd8a651456 0x11a4348847b11ae 0x164018864712ba))) (q (q (w 0x1f962b68b4c88f7 0x236434c88d31426 0xa4401884590e52 0x2a7402c8aa3154a) (w 0xd543d9403188f6 0x22421aac8ab1ade 0x37dc2a7847b8976 0x27de545884291ab)) (q (w 0xc223dc47b10e5 0x16432340318986 0x2584677806293f3 0x16b469c49fd85c6) (w 0x14642f085ab0b0a 0x2c7c46989c90a36 0x23641f086990d36 0x22a43bb88790416)))))) (q (q (q (q (q (w 0x22f445c87f110ca 0x2e6445a4a2d93fa 0x195c362854f099e 0x175c287898513ae) (w 0x35ec2c04a3189c2 0x28e62ef8cef0b52 0x1c42518c8591461 0x1edc10588d907c2)) (q (w 0x1c463de87ab0eaa 0x132251ec119092d 0x35bc4ec4a498062 0x1ecc0898a6185c6) (w 0xc9c27384ed1156 0x292424e84ab0952 0x298e018897f13f2 0x298c256896906a5))) (q (q (w 0x33c2531c03112fe 0x275c2eb8ced1bea 0x28f4228406380c6 0x28ec10b8e6a947b) (w 0x146c42587d91126 0x177c23284670946 0xb8c37b80990bfa 0x1a64469869712fa)) (q (w 0x164551828d15de 0x13545e840998c76 0x25f446a85fe94cb 0x4cc1718aef0d2e) (w 0x2a7402c8aa3051a 0xc44c183530c76 0x292424e8a631526 0x36fc3258a3a94e7)))) (q (q (q (w 0xd9446388c50dd2 0x914287857108ce 0x15b45a6820b1426 0x1bb44be88d30bfe) (w 0x1a6434d85b30b6a 0x279c39486950d2e 0x2a8c1468aef13b2 0xb8c24e8a9d00b2)) (q (w 0xd4c31d8a490266 0x298c54980311306 0x1a1c3f1403194e6 0xc45578aab1572) (w 0x107e105841e8c97 0x12f402b8789157a 0x42458288f68fc7 0x10a424b864701e2))) (q (q (w 0x164264864b0806 0x2aac5578ab90d0e 0x169c53248f78062 0x82c4b08a250446) (w 0x2af417180cb08c6 0xa3425e87ab0f12 0x298e25e88789493 0x192c19084211a59)) (q (w 0x2aac55c86870992 0x1eaa325c031155e 0x12f443a88171346 0x3c40848647004e) (w 0x1642648421092e 0x118c3c449a39556 0x2ee44d1832694cb 0x2ae434388f70c96))))) (q (q (q (q (w 0xc60188aaf1556 0x1ed44568a430edd 0x30c0aa8455122e 0x192e21782691236) (w 0x1643238b911c1d 0x1e8c521875c91ef 0x84c325881b1046 0x234c47b85a70b42)) (q (w 0x1a5c34c895f12fa 0x1ec46182fb0d2a 0xc42b985770d92 0x16432384c3093a) (w 0x4bc09d8d2e8c97 0xe1406182f28277 0x15dc459880f02aa 0x20a414688d90ae6))) (q (q (w 0x192c3bb820b00b2 0x159403d42f38062 0x84c34a857712be 0x32443b685a111b2) (w 0x25fc4a384ed103e 0x1b2402c84c30c8e 0x1643238aee8acb 0x293c3a188d10c97)) (q (w 0x22fc45b87bb05c6 0x229a179c49d05e6 0xbcc4a385730aca 0x2b2a179c0310cd2) (w 0x223c45687b505c6 0xbec34b897d187a 0x15cc2bb807b1186 0x132432384590062)))) (q (q (q (w 0x354a2b2c05905e6 0x1a6446985e30ae6 0xc42b2877711b2 0xbcc264864708b2) (w 0x290c3ba456580b2 0x225445f88b70f76 0x159602c86470aca 0xaf404580871d25)) (q (w 0x102c223823b07b2 0x167c2d083af04aa 0x29dc02c8b630c16 0x25a42b986c90cd2) (w 0x44211dc5770992 0x3c405d80ef0122 0x19d409082cd0452 0x280c0d080090586))) (q (q (w 0x30c04f8213032e 0x99c0f1807700f2 0x372c00089db12ca 0x1eec3cc87751162) (w 0x209c3f68861114a 0x8ec2d385e11c1e 0x257c32188d30c7a 0x1a5434b869911b6)) (q (w 0x15dc03d88c305f6 0x25a42b98a77073a 0x132422c86470aca 0x1642c4866905e6) (w 0x290c44940098062 0x2fc2d48cf1116a 0x153c28789e48123 0x276417187b70f6a)))))))) (q (q (q (q (q (w 0x56427c40918122 0x133434a81990dda 0x1ddc45988d91aa6 0x22f445488291172) (w 0x12744f385730122 0x164323842f0776 0x30f42bb8e9a817f 0x132422c8573131e)) (q (w 0xc402c8647017e 0x27fc52140bf8012 0x22543dd877501df 0x22dc45f8059104e) (w 0x73409a40bf817e 0x146c2d585ad0cf6 0x1dbc45788070a32 0x178c3da88550fc2))) (q (q (w 0x234c2f08a1316e6 0x230c17d86970d32 0x22b46ea8808839b 0x27c20e6c1cd0f2a) (w 0x314114c2170a26 0x31cc0f1826709f2 0x22c46e58001099a 0x22ec3cc87bb0eea)) (q (w 0x1fb443088a5116e 0x257c376863d104e 0x1a640e6880d11b6 0x15dc46182fb0d2a) (w 0x29dc2b9839d0c8e 0x19a402c835308b2 0x605f80090062 0x6640ac80c918e5)))) (q (q (q (w 0x13743c8876d0416 0x2fe2668059103e 0x228c0ccc5731136 0x2400088a7113e) (w 0x6018842f0776 0x4ea004c0d3177d 0x24943c9413b8262 0xc20e6c7950f36)) (q (w 0x34cc3aa423b8ade 0x2179ccf10eee 0x2409d40018476 0x8ee06984008277) (w 0x207c45589ff14c1 0x12a434389230f66 0x3164264849d0956 0x4018866900b2))) (q (q (w 0x111c08d83d88803 0xcbc21384930932 0x100400080310cd2 0xeec05f889e865f) (w 0x1a442b9889b085e 0xa4426188a306aa 0x229c40f87910226 0x116419784e709da)) (q (w 0xc433480590802 0x5440c140018002 0x82c2338a3b007e 0x15cc33e8a130a1e) (w 0x234c2da85b30bfe 0x1a5c34c89d912fa 0xd4c444864b05c6 0x1eb442488870ece))))) (q (q (q (q (w 0x255c4ac87d5108e 0x1274000803100ba 0x13244f380590c8e 0x343c2b98e6c807f) (w 0x21242bb88630ff6 0xc400880170036 0x2f441aa40bf8002 0x32c23182e3144a)) (q (w 0x229c40f88ab0f66 0x1a1c27384ed10fe 0x279c01f8c59017e 0x402c84c90c8e) (w 0x1eb41fb864a807f 0x255c01f845912ee 0x19f402e888700b2 0x42b989410002))) (q (q (w 0xfdc17b40bf8062 0x25dc2e3860b059a 0x19f405f894708ee 0xfc22c80310ae6) (w 0x221c424895912ae 0x2fe02c800100ba 0x221c4bb872f0f59 0x21ec4ab803f08b2)) (q (w 0x17405f888500b2 0x15bc55640bf8002 0xc84214860b05ce 0x2fc4a0894708ee) (w 0x1744ac80271092 0xfc000803100b2 0x461a8476817f 0x15bc2b986c9007e)))) (q (q (q (w 0x19cc38b41838062 0x108424b8109070e 0x16426184770c8e 0x15bc2bb818308b2) (w 0xfc00080310ae6 0x10a450b4183817e 0x12b423b83210d66 0xfc00080310306)) (q (w 0x15cc3644001817e 0x2b6c0848c5c8063 0x224a01fc0590806 0x201205fc8750976) (w 0x60e18f831b01b2 0xcbe23683150276 0x6844968ac3056d 0x11fc29d435585a6))) (q (q (w 0x21b42d080b70996 0x78404082cd0c06 0x17e458382c51c32 0x190c0a6815306aa) (w 0x49c10988e90df6 0x288c34a869712ca 0x230c46c80c30232 0x115423d89f70dd2)) (w 0x2f2c1a0856d0aea 0x2aac23680591546 0x1ca40998bcd093a 0x16f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353402126431),(4,133605160050835),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(19,117660227911766),(24,15705333967),(31,8966135553749446443103),(32,16617053857904990317674203731435069449),(33,14362820694),(42,11677712430),(43,623992509856413385954104696919),(44,1499231),(46,14630510679),(47,145657470096019569166547280476480911769634),(49,7464550729071227255931052159893560),(54,16616688715103144019930474951534026758),(55,85837127803408787347546131),(56,1044962122311188519),(61,133604085973038),(63,82209907568657337390530567),(72,5111766453829882002470917978685496),(73,8043744300265196298335),(74,70730278001252020065517762),(76,5111766448993292843438901528076313),(78,136903627743435),(81,52174511276858908223245567086349860904),(91,571995099345087663433195126809),(94,1035947225669755014),(95,1089990970416447583),(116,1049465171377447046),(119,74958012984060627818618897),(121,626468388938756412872705859722),(137,1099011914909573335),(138,1094495120471548039),(139,120410416005259),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,119860592631836),(154,14905419600110310195234),(155,873791246241448070),(156,873793445264703622),(157,623996742166738281110864740486),(164,1026919682631073959),(167,120960977576075),(171,3800299521553243185159),(173,10846928735012546469894),(174,10847144907794660253719),(175,10847144912192706764806),(183,819750800968704134),(184,9187577545778120958135),(185,55012618834602977764950150),(193,133605092827271),(197,833262149740863630),(200,626470808524556240240024060050),(201,9187577560622870315190),(204,567039104368499261588697169998),(206,145657470096019569166547312004427082432546),(207,344406966300781603938085646908326355255490),(209,6899906536318566621334),(211,247605539200129040543652315146),(212,68725785452591),(213,10994736881380184383498),(220,837765199746654346),(221,1053937981860438154),(222,1053944578930204810),(223,1053944579064422538),(230,623992510446326372199454605336),(239,5111766453829881993490656691740726),(244,423364206314962958),(247,9298276039460415529135),(254,1657391190573965353),(259,175929980952593),(262,1450158),(263,66499000725604620499034319),(264,12148154536),(269,5050919223809927375648787015418044),(270,1089998668676251814),(273,9150621001730306531376),(274,11289668611578937106450),(275,11142189231282564972561),(276,1282438507216759772774820241396649708113510406),(279,8929210537655118815371),(285,1026938926433665171),(286,1089971177462849682),(287,599232499111769452597506064552),(288,76171514204267911373545639),(290,544992185129762841),(294,511844169292734466211267480253830867509318),(295,1139544860908798132),(296,138551150149809),(299,139104060121269),(306,2332724719933924086383570313297926),(317,977398780709626007),(322,9187577560622266253494),(323,123617129618052973334986786),(327,411078048925814595148352666896638757109794),(337,16644513974),(338,175925618925585),(342,4243215057748501389391),(344,7505387856700126030729720984199195),(348,99564828066996069331043672682593621396523466228713564468758904887),(349,9335174031210683580598),(363,11585118260682304167978),(366,15089999657227509891106),(368,7484669712755971476083919245074502),(373,16912982202),(374,128106997809320),(377,9298248950786065629200),(383,80273610948675),(393,14499591248083033849922),(396,138555110088899),(407,9298276039462294724746),(409,76473708765677376149045455),(410,100949106390483070995275783),(412,12027664488512367419398),(413,12027736550504451858438),(415,7674777890850203615367),(422,1035945575865450695),(423,977398780709625990),(424,1035941177416278150),(425,9335079440773289672898),(426,777492238728928285893882781713),(430,284383374490713565741235274140450503101979439223078946),(434,119853143433295),(442,8966176069101918019757),(448,12175256455500821782538),(449,29059686448),(450,4464575966839122026518),(457,1053962173398221003),(458,73148720008353628869181578),(459,1053955576194228362),(460,1053962173263995018),(461,1053962173398212746),(468,42041886285921169649914346473304637628),(472,8412701700842472407194),(479,111829881547431942942285874),(480,76473745605103084304244904),(482,1135009922515615898),(486,1540348726613663766),(488,5132029052161148215862786401099980),(489,8929291605748087439565),(491,5111783788315420777692592579698888),(503,8633923006042299809964),(504,1094498968694874259),(506,139104597278893),(509,12470404365078758055954),(514,120960977641619),(519,1089990970954121427),(520,981902380739747986),(521,1089988771796639890),(522,1089990970819895442),(523,1089990970954113170),(524,921139219441970303187357696050),(527,544992185599336465),(536,41875590779868153004158940763435122822),(537,623996742129835780815851347993),(539,13651113095330943262770),(540,9335174031210079281335),(541,8486047261693477044272),(553,968389381894357081),(565,9187505488733838868674),(568,9187568539678377894089),(573,1053962173397418079),(584,9297996746458153828408),(592,130306826453197),(595,990912328974688403),(600,626468692609219500911581560987),(604,284758551601751309691830812694),(607,113258086907965),(615,194620672491619),(616,8634067138824709456011),(617,1139547610627350707),(619,1139547609419415733),(620,16242229475),(621,16242262243),(634,133605831188693),(644,1040450275608158358),(650,6308692015),(651,1139544311555612853),(654,297137347494716228791800496162),(658,136355080093896),(659,614087780690106756606738104454),(660,128108541313192),(661,136355079848104),(663,299613832073013721411117850646),(671,9298280542511763669196),(682,931043344219167655751412285492),(683,108202661326189092844003375),(686,175934343716912),(687,2515288693821595256373964144181282),(691,9187505489833484738763),(692,138554371817644),(693,130307833036972),(709,626472924476817990714052501698),(712,13651113095330339184727),(718,69521315270132644193656966),(732,9187573052623585460403),(733,13724918087124272185396),(734,13724936101522781667380),(735,10884029392041627942946),(740,1139544311555645621),(743,1117027414004367540),(744,9298262528113656627335),(745,15436898511),(756,9335174026259726770348),(764,981897980947456058),(770,12322888959833724805134),(776,3539038),(777,14351864145614343323654),(778,4612167954170420625456),(779,14499438098204019736582),(780,111834825621627465345155122),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,616563056453391205876421378202),(787,101717040849064),(788,9187577553475574890696),(789,2842718),(790,3547451),(791,599232498668484575047677509654),(792,9187568541327712297144),(793,3318031),(795,51680804986897),(796,3514641),(797,1135026966690234463),(798,3449113),(799,3514649),(801,3416349),(802,14499591230488700059682),(803,16644489273),(804,14794739135668052885538),(805,1441288228589789213),(806,126034796609696959604080660),(807,1139547611231617208),(808,3186983),(811,3187043),(812,3187015),(813,2150183023526277184971203076702218),(814,3219755),(815,6308724783),(816,11677712444),(817,3219763),(818,4243233078744483184682),(819,1139547611231649980),(820,13893132383),(821,3948026603128125538351),(822,232756908816962640674497576974),(823,3547439),(824,21476360248),(827,2089320948200596116642836349575182),(828,3318091),(829,14942313105852063088706),(830,1035947775424774239),(831,309521584070567438007828676663),(832,175930249510928),(833,1914089222441615402),(834,3547447),(835,1026942225773822146),(836,423371354281492506),(837,1026919682631098536),(838,13872496542762007986201),(839,15791237168294584082458),(841,1035908187906162790),(846,8929210537655454359691),(847,563007133394903057),(848,1089951383434608754),(849,2028448957264014187361744988487686),(850,80273610948636),(851,1116972981198831736),(852,1053922586415644778),(853,15052993570294320398402),(854,8634008574435555172495),(856,103916131229862),(858,626470808303195313005045358786),(859,30789480005646),(861,3023183),(862,2810191),(863,1035943925054292115),(864,3514703),(866,3187027),(868,15705358563),(869,601708682971461244880112156866),(870,1711502556964552764),(872,3514711),(873,563001634427650090),(874,11843233084270147420234),(875,57179973812241),(876,3039579),(878,3514715),(880,1859759),(881,136355885244595),(882,136355885326525),(883,122408203798455938494070850),(884,981897980142149678),(886,3383655),(887,5050889512644078890354056552374472),(888,76473745663672971553325268),(889,16711983319),(891,76171255841751290015031391),(892,1099011915244781735),(893,3383659),(894,3416427),(896,113643639274792352479641625),(899,11142297321521979711530),(900,118761216123083),(902,1657381842778980369),(903,968374536943911051),(904,1135035762782699548),(905,1508774601827303498),(908,35063091988392191935791142),(909,3449203),(916,119860592631824),(920,100949254004974105169363023),(922,13651540937845836177511),(923,481935743771099215),(924,11585118278274758623261),(926,3121246),(927,122113314242275254405971997),(928,102816753819802),(930,9187505488733436240066),(931,1089970077414260850),(932,101167352135815),(933,9298276039463033012434),(934,1089990971021189321),(935,120409141239978),(936,1026919683100868776),(940,1053958323832209555),(958,80273610948632),(975,175925820325917),(976,76472970648196653763477643),(992,104575551798932480008347677),(994,819735405792378934),(996,837749804301860922),(998,1441218405171699737),(999,990912328303599755),(1001,927821796849270862),(1003,963869287847886934),(1005,981864992377716826),(1007,9003105606939157643476),(1009,76170960675831712152543319),(1010,1058465773024755807),(1011,563008782662565905),(1013,563008783602286640),(1015,486432194492235793),(1017,1135006073687965820),(1019,544992185062465553),(1022,9187573052074433929431),(1048,8966085996559346000006),(1120,1094495120471548102),(1121,1425457),(1122,196819561537603),(1123,196819561537571),(1124,16643981361),(1125,1094478076094898330),(1126,113648325292725929226403865),(1127,103366643605651),(1128,3547457),(1129,3449209),(1130,8634058124472924086367),(1131,977399330868134008),(1132,21475295249),(1133,3383599),(1134,1693419988130259032),(1135,3506270),(1136,3383390),(1137,3088478),(1138,1121529911972421813),(1139,36573843430029008950460454),(1140,3383611),(1141,2028448957264014187371642338213922),(1142,544999332895195192),(1143,3481959),(1144,4243233078744483151910),(1145,73450729886136376067539078),(1146,544999333499224152),(1148,100615380738099),(1149,1094495670428688586),(1150,468417795714318353),(1151,468426043595022353),(1152,544992186069549104),(1153,103366642720795),(1154,74962329877974189401890842),(1155,1094478076094898346),(1156,21475295279),(1157,28186181680),(1158,100617260548135),(1159,1117027414004408500),(1160,11142315338119512449038),(1161,13577348622738778431536),(1162,8965991420966902775942),(1164,118209782169742),(1166,1441220604195176496),(1167,7969961822627082592394),(1168,118211527385238),(1169,73450324183883489157415106),(1171,68725785452592),(1172,139104596893867),(1173,972895731106586831),(1174,355817359065563153),(1175,1445681871819423758),(1176,1139547611231568050),(1177,963850593868234838),(1178,3481935),(1179,3449143),(1180,3121473),(1181,16711868611),(1182,3383643),(1183,3416379),(1184,1135026967227105375),(1185,1134987379708313724),(1186,3440734),(1187,1139536064882999490),(1188,972895730904776839),(1189,66801232157986431163744398),(1190,103366643761291),(1191,3481903),(1192,16980418746),(1193,76472970801336635897733314),(1194,1026937277300465858),(1195,981902378725531702),(1196,125908712865887),(1197,623997044361362754164160659656),(1198,14765744323),(1199,3383607),(1200,544999332492312632),(1201,247725470517501974),(1202,252231818924048406),(1203,777500098112323837167787278395),(1204,16980418780),(1205,3449175),(1206,3383639),(1207,4243233072696968011855),(1208,6308724784),(1209,75264118741673954950840514),(1210,3800452647788931833870),(1212,1089988771729490066),(1213,76472970792326687394119834),(1214,3416445),(1215,14497276099),(1216,265743167696117786),(1217,119860593451103),(1218,14315123807345938333762),(1219,16980418748),(1220,133606032556210),(1221,1117019165250281526),(1222,120409073827982),(1223,76171255895747755023990840),(1224,7932924192900087103622),(1225,102814740168794),(1226,96217603424395),(1227,102816082477195),(1228,14430003350),(1229,2941275),(1230,113811198787734),(1231,1139547611231699122),(1232,103366642786331),(1234,3383631),(1235,3416411),(1236,1139547611231748312),(1237,1117010369157464159),(1238,8929260079443331440723),(1239,16911933499),(1240,68725785362461),(1241,126456320278589),(1242,133053390143549),(1243,138550142541870),(1244,138554169442365),(1245,1612355193964904486),(1246,73148498426684581005942810),(1247,16309330130),(1248,972895731307430035),(1249,1035923583082487942),(1250,16711983288),(1251,102816686727315),(1252,3481969),(1253,9298212968724600111158),(1254,136351656124432),(1255,94905289007684416478355482),(1256,252227420206276622),(1257,3383667),(1258,846779546565034131),(1259,563013732343971896),(1260,563013731270230072),(1261,3800281511003024400398),(1262,3121515),(1263,120960977551511),(1264,1661892041892446258),(1265,6308724792),(1267,14831837208),(1268,63145794266321769197955260628278312989),(1269,1117021357562339383),(1270,9150458859502760444038),(1271,2028404384168011861222355525255174),(1272,2170465435547780508135207559380998),(1273,3416435),(1274,8929206034605582499975),(1276,16643776569),(1277,13651153631026661179442),(1278,5111766453828996139918413336608797),(1279,16643465271),(1280,32340979549718945017864218),(1282,1139547610359202005),(1283,120960977617083),(1284,14020088512500852293692),(1285,10334953487),(1286,13208332681418425950255),(1287,9150639029323693744176),(1288,175929981067312),(1289,1693419987257720888),(1290,139102986346675),(1291,1139544861848600780),(1292,9335043359741817061432),(1293,4243016880121228533786),(1294,136352528539703),(1295,69521167687175055829696706),(1296,202317387923473),(1297,247725470450393110),(1299,1666466566462398514),(1300,7158165463545855164550),(1301,129207314784410),(1302,623994928445922378159896330269),(1303,3481963),(1304,2268274507756242765819174042777438074813434189359583035448),(1305,11585073225236054728730),(1306,9297942706013082640430),(1307,139104060145781),(1308,7627097207990588210008304214933560),(1309,309517956149306867213540851746),(1310,990912329042026706),(1311,120409074057386),(1312,14698438810),(1313,4612167953619053944849),(1314,9298086821201158496334),(1315,58639839069354977142194310),(1316,41210997076762583012030724762774462519),(1317,8633918497494601515146),(1318,13872496536164938219545),(1319,1711436585058926652),(1320,3023191),(1321,9298001285247925584026),(1322,9335169527061367193780),(1323,626472924144776597936163848386),(1324,118211393167510),(1325,1094495120404332698),(1326,1657393389530382384),(1327,3449191),(1329,1135020364117303383),(1330,927808049665204302),(1331,118211594215559),(1332,8412710711340798935190),(1333,936862535503896711),(1334,972895728220422279),(1335,118211594494102),(1336,120410617782426),(1338,9298275974033835745328),(1339,1026940026482163906),(1340,968389382498336903),(1341,68916889258322026401718422),(1343,1121521666105114818),(1344,16644513965),(1346,1026942225236975816),(1347,76171514204269013838266580),(1348,136903694032953),(1350,981902378188660782),(1351,4243016879569727856662),(1352,8486326530506415587462),(1353,125908712800351),(1354,309517352055422027111600873532),(1355,1139544312092729548),(1356,806196014372839450),(1357,202324166688876),(1358,1117012568180719711),(1359,8043708237934213775455),(1360,9298280542513307254996),(1361,981897980679020598),(1362,119860592631832),(1363,1042418959786412277014991396902),(1364,1094477526070509718),(1365,119861130412127),(1367,125908444364895),(1369,1094477526070542490),(1370,4612231017759880208409),(1371,9335169527061367455961),(1372,117661570195551),(1373,1053959974374162527),(1374,117661569376272),(1375,963883581632667694),(1376,9298276039463032791218),(1378,119861129502744),(1380,124806851911818),(1383,963886330949066886),(1384,73450324125320197769977990),(1385,1094495120471548054),(1386,986399381686542483),(1387,1139539913039519898),(1388,563008784273490000),(1389,1094498968963555482),(1391,1121530462063894697),(1392,136905573990569),(1393,1094498968359362743),(1394,4612231017210527285304),(1395,423388948615282714),(1397,136903627784342),(1399,175930249510941),(1400,66526762164272),(1401,120409141239986),(1402,1630371791766306890),(1403,119861331779735),(1404,134702725243050),(1405,842273746773524627),(1408,133603012305043),(1409,1099011914909311159),(1411,56522963911882436165943310),(1413,3407966),(1414,563013732344250460),(1415,62266837853094002950226054),(1416,14765719633),(1417,1058466323049701515),(1418,113809789468811),(1420,3473502),(1421,75263602093181566812913712),(1422,102816753819818),(1423,57179973812272),(1424,1121530462131069129),(1426,563008783400697885),(1427,626472622208501129054197973186),(1428,423370803921633306),(1430,423369154989801494),(1431,8458366497383650343857979038072858),(1432,118761685926023),(1433,1612355193965133894),(1434,51681006166033),(1436,69521204589670402503540930),(1437,9187577553475574882504),(1438,136903963369680),(1439,8486331036855090659496),(1441,623996742129907791674471022648),(1442,76473487157030168680571050),(1444,14295900366),(1445,238048294404144),(1446,1035947774887903327),(1447,599233709255209296722970951818),(1448,116010826260627),(1450,423371354281426970),(1451,1139547611231781084),(1452,1842027226665984034),(1453,3468402267056396263453),(1454,995415378779332754),(1455,1121530463070388391),(1456,8929061902373466005673),(1457,9335151509363786055874),(1458,986406528444915883),(1459,1040450275608510671),(1460,14295916750),(1462,698109625463693394),(1464,118761685827719),(1466,76473708765677925569274061),(1467,827009236169686802115452338255),(1468,175925551816729),(1469,120960977158227),(1472,1139531116543705242),(1475,1666466560019808338),(1476,297140974714950986839901093940),(1477,1094502817254269082),(1478,120960977551547),(1479,3468402267055859392541),(1480,1711436585663029340),(1481,8929206035155875692742),(1482,1139544311555596466),(1483,1094493471136735379),(1484,916177787583101432530488442964),(1485,6775141880085588885621298107613254),(1486,118207567044679),(1487,1630361895557636173),(1488,571997214891525551191091675330),(1489,76473192009122789901680778),(1490,76473524199153047258488986),(1491,1135043461982617789),(1492,522480785271013458),(1493,1089975025887764626),(1494,73146911988722182323912850),(1495,8929066404872709161106),(1496,9335151508814030282946),(1497,1396214294534086678),(1498,27649310768),(1499,8929215044004330766538),(1500,1090000317138518221),(1501,101167351947411),(1502,1441220608355950633),(1505,599233709292125307270466224332),(1506,63144820480378256014618095235520495650),(1507,623997044361362754163825082568),(1508,1089990971021205705),(1509,8929264583050610270409),(1510,138553297944777),(1511,4243174508307478405146),(1513,1094477526137757862),(1514,136904768422005),(1515,2150183021712667094620374800023562),(1516,127008090284167),(1518,972895730502123655),(1519,8929061901822569136274),(1520,1117005965338992655),(1521,96725208226832052948164622),(1522,1099011913835569335),(1523,1040450275608289415),(1524,76171514204269013838307544),(1525,175930249535544),(1526,175930249535536),(1528,1139547610493149365),(1529,1139539913106481325),(1530,1139547609687875765),(1531,8929066404873044705419),(1532,8929070911221921120426),(1533,1090000867967975594),(1534,1135044011537080521),(1535,1135041812513849533),(1537,1121523315305275561),(1539,4243021385370190667798),(1540,13355924648406880313355),(1541,1089990971155439762),(1542,1040450275608486035),(1543,1544798451580682290),(1544,1666466560019677234),(1545,76473708765685620539818156),(1546,873792346357121158),(1547,12618090910408166268950),(1548,12618090910408166268998),(1549,4612231017210124402744),(1550,73450287285873046319087750),(1551,75264561522083467676434626),(1553,995408229805039670),(1555,309521583849251543470790049826),(1556,1657393387718418480),(1557,1058448728715903115),(1558,175925820301337),(1559,120410617757883),(1560,102816485294234),(1561,819754099772031030),(1563,981904030141407378),(1564,842273196279382070),(1565,1094478076094660755),(1566,544992185666699311),(1567,139102986313901),(1568,1121529913046163637),(1569,103366643761299),(1570,1630433364417462314),(1571,76171477315281164759916679),(1572,1103514961828012178),(1573,1950085030084952078),(1574,968374534997622918),(1575,270248416456818714),(1576,138551150141612),(1577,138551150141617),(1578,2176963526166969524246),(1579,6899906535768877908119),(1580,139102919524560),(1581,873796744135131270),(1582,8966135548799832473746),(1583,2176963519569899757590),(1584,8486470663288824971407),(1585,8486470663288824971398),(1587,1094498968963571890),(1589,3367548648892260790728930442054176270729756678),(1590,73450582456316567458594962),(1592,563008782662590481),(1593,247724370334785558),(1594,98967590600720),(1596,118207634554904),(1597,69823878766432928203858114),(1599,599232499111764944048062873734),(1600,563008783467806749),(1601,13651113095330943262802),(1602,111829918476942290041921591),(1603,1139544861848338604),(1604,15369437304),(1605,1878064824006098994),(1606,423364756406353958),(1607,11437499272096421175334),(1608,15369625702),(1609,599232498668484574497451745302),(1610,270242369075757094),(1611,29922832695026112912244742),(1612,128107534688406),(1613,138555109081149),(1615,1121530462130905270),(1616,1139547609419653304),(1617,1139539362880913579),(1618,1117020816129319062),(1621,120410684416142),(1622,1139547611231699154),(1623,100615448510550),(1627,117659959222411),(1629,873799495061913738),(1630,391843407372533785),(1631,130307833036971),(1633,977399329055998120),(1635,1139531665762648237),(1636,1099011912761753775),(1637,14497218653),(1638,128657693171867),(1639,15237433987234829778958),(1640,968389380350853254),(1642,37783396502000237560561704),(1643,12322906976431257542726),(1644,96217066496016),(1645,73147945028910507017592978),(1646,8634062630277010899082),(1647,118209245298823),(1648,968374537145409671),(1649,950362337122140307),(1650,136903627686038),(1651,8744783630964809621698),(1652,118210855911559),(1653,70730720754632786724634790),(1654,9298248997517256466510),(1657,1139547611231781052),(1658,8486321992267675230262),(1659,1139513522210095274),(1660,1657391190574424112),(1661,1657391190574424111),(1662,9335115476166841483452),(1663,1139547610761887925),(1664,12765628834750780792858),(1665,4908912642396202648349302899409043),(1666,4908912642396202648349303235002568),(1667,76473745623141673478979778),(1668,76171477315281164491440278),(1669,1116994968142667834),(1670,1117010367546597430),(1671,9150242661980829327447),(1672,891813343278465159),(1676,6752183951195412414550),(1678,70428415467721786926940354),(1679,1094503367748239538),(1680,563013732277141596),(1681,599229175598796675348692066443),(1682,968376736503939206),(1683,1121514518809747640),(1684,58639839069350577686372486),(1685,8412710713540292042946),(1688,73146875099735434166681735),(1689,563013731270197277),(1691,13208386729564038815782),(1693,108202698242195238399959087),(1694,4125806661722910743014263376384913609589063714),(1695,981899631557959818),(1697,74055635513298410416554126),(1698,9298194954321929101383),(1699,599232500292500697545736077446),(1700,101167351849095),(1701,1878069771271635004),(1702,9187577528183787217046),(1703,133602945056915),(1704,873798944500670602),(1705,1135043460975263849),(1707,7158165463547801387146),(1708,1121523862846480534),(1709,1117025763930816617),(1710,1117021365884239977),(1711,9335174031209609511092),(1712,9150404814659709632569),(1713,100615649910926),(1714,13087727702),(1715,9298249001915302977622),(1716,13355924648408021327914),(1717,465521978879489530049099808910),(1719,1135043461781430389),(1720,76171477310752275358351477),(1721,124806650757288),(1722,8412557571359201657000),(1723,76473745663672971553079447),(1724,1135041812513841332),(1725,133054732320849),(1729,1693419988130259000),(1730,133605830647955),(1731,842270998262898835),(1732,1094477526137757831),(1733,68915671629080378624761991),(1734,1657452761278971921),(1735,103367622207080622914215958),(1736,136903225057464),(1737,623997043402050974995499638963),(1738,968375087236792467),(1739,4612231017210527318076),(1740,601692660903777071975251804186),(1742,9298280542513306992820),(1744,11437499272096421175318),(1745,1121521114201645228),(1746,1094495120404078731),(1747,100615448510488),(1749,936862535504150679),(1750,66801232157986431163744407),(1751,547235694022723810578241470615),(1752,563008783400542225),(1753,98967590600728),(1754,833234658325659677),(1755,563007133327794193),(1756,1103483621920702493),(1757,9003105611335123452051),(1759,8486430115490425069607),(1760,1139547611231748280),(1761,8633913959255793655859),(1762,1089984367172116495),(1763,2434178864865653283477311055216692),(1764,1035926881885814886),(1765,9150620988537844391975),(1766,8966144560948835467414),(1767,544994935452401711),(1768,1094495120404390089),(1769,66526762164271),(1771,21475328047),(1772,11437247068317056942099),(1773,16711983320),(1774,827014676888993628745944915982),(1776,124806113878154),(1777,4612167955269865046033),(1778,8634098644228005576842),(1780,297140974715023048830978760738),(1781,6863017558368784269427),(1782,123314898185690955624579138),(1783,1914089222441812010),(1784,113811198754843),(1785,13208332681419566997542),(1786,202317119479825),(1788,117653516001335),(1789,8966135553199758000274),(1790,63145347823023719496319548222385512474),(1791,1117005962520502327),(1792,549957784193497929607120731413282958934050),(1793,950361788171845811),(1794,1117005969499996217),(1796,539769061058762446553242501160),(1797,932356186828316687),(1798,108203104088588605979025455),(1800,113648177664765879021682744),(1802,8670956114573656211590),(1803,4746623651983399795855580090941575),(1804,981897974504611855),(1806,1135035762783133774),(1807,114857251076358489888112700),(1809,626472924476817994559859818664),(1810,69521167673662056447795350),(1811,9298276039463033053394),(1812,9298212957725321977899),(1815,1040450275608486038),(1817,9335174031210347692199),(1818,544992186069614648),(1820,69520577260745462375579798),(1821,981886983751221383),(1823,8523269561548874596490),(1824,1094495120403906699),(1827,134156727894211),(1828,1134975281925677083),(1829,1035945570160394329),(1830,8486484108109022879815),(1831,6937153602757642903437406078885910),(1832,13577366654731286274096),(1833,12322888959833657188366),(1834,100954456558823268072218671),(1835,1053959968669909081),(1836,1035947767908229147),(1837,7158178974346951868550),(1838,14942313105852398583825),(1839,118209849516210),(1840,2329664114094884505091516547099688827202001722914122252317),(1842,4929207435027467371293703472218306),(1845,1032477053826637493076628840473),(1848,1035948324442980491),(1849,69521167570066619963170950),(1850,623996742166607659126263726214),(1851,8929174493463661822102),(1852,626471110608410154864590667915),(1853,851274341038809102),(1854,6899884008966661201934),(1855,73148683042805687247913099),(1857,842258351731556380),(1859,986406528176316550),(1861,1116995522328051832),(1862,6937183316948720518830955654995990),(1863,599229175598801197092744413318),(1865,5132029044302060292531397067882630),(1867,111610766213259),(1868,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c309815904cd 0x1c9416685bd00de 0x153472e89850c12 0x177c67c84650b4e) (w 0x210c3e8886b1426 0x190c46989c910da 0x1a6c1b283e312be 0x91434a86970d32)) (q (w 0x12c10588d90a1e 0x16240048183153e 0x11b402c8aa306ae 0x17cc39481331556) (w 0x1ba42b8887280df 0x26ec5998dbf099a 0x91434a83650dda 0x2fc194820b11b2))) (q (q (w 0x2dc5a6806f1726 0x2a9424e8bcd0e52 0x2a7423689f90992 0x418e80591556) (w 0x3964165883880df 0x201c51184870426 0x2de02c8821111e 0x11942a9824711d5)) (q (w 0x33e44b185df07c6 0x200c28782451426 0x20243fa87f90f7e 0x272434c88d300b2) (w 0x55a0a6c2fb0d36 0x261409a861305b6 0x3d423285530cf6 0x121c5098dcf07c6)))) (q (q (q (w 0x206c41187a30876 0xe1440987c3103a 0x1a5449e8059029a 0x53617d869911a6) (w 0x209c4068dcb12c9 0xe143ad415780b2 0x2dc0ab814d0eba 0x12c0348695127a)) (q (w 0x5d409b837305f6 0xfb429383d91186 0x46408e849d13ce 0x132422781830186) (w 0xcf411d874d14b2 0xc7c18d831508da 0x15dc2b7857306ae 0x164000864700de))) (q (q (w 0x261403c8612816f 0x1d9c232855113b6 0x211c3ea8c3d1b9e 0x14bc06280c910fa) (w 0x19f44418a8d0402 0x2dc4ab8887158a 0x15cc2b785770c8e 0xd5c02c805d00de)) (q (w 0x82c30a406f8002 0x5366fa8878816f 0x60e1f082e30c29 0x202a0f0c2f30ee9) (w 0x37d470e423b946a 0x27241798cf90a1e 0x276a1b2c2fb0d36 0x82c12243858102))))) (q (q (q (q (w 0xf8e3fb8cec870f 0x82c43481831111 0x2aec55e87e30e22 0xfde53188888307) (w 0x10063d684bd0f55 0x21d2213cd4b0d2d 0x2b42214c885097a 0xd0408386c90a8a)) (q (w 0x23041978a690e96 0xc6c02c8407022a 0xcbe236831f063a 0x10ee3d58ced1a65) (w 0x16a411d8385115d 0x26dc1c287b48477 0xbcc11d89d905c6 0x175c4e48df48477))) (q (q (w 0x192c51689d90d36 0xbcc21d871105c6 0x11223bc0590c8e 0x11541b88035030e) (w 0x22cc28683410a16 0x82c1f08365163e 0xbcc26d847710f2 0xcbc24e80590c8e)) (q (w 0x1bc2368c590992 0x8ec21d40358002 0x21e46a98df4808b 0xbec34d89c9008a) (w 0x15b42b8898b1186 0x16432382f3006a 0x3164264832f093a 0xd6000806f08da)))) (q (q (q (w 0x22dc289856d1161 0x17fc5278df51476 0x16bc2d8897d1392 0x192c4ec86970d36) (w 0x22ec3ba87bb05c6 0x21dc3f68861117e 0x132424e832f006a 0x1bc1ab846d18b2)) (q (w 0xd602c80010c8e 0x2afc43483851101 0x15b42b882231316 0x16432381830416) (w 0x15a022cabd1356 0xf8440b88691492 0x17d41058a130b0a 0x1274264845912c2))) (q (q (w 0x26ac02c8647008a 0x1a6446982e3157a 0xfdc325869b1392 0x332a022c0350802) (w 0x10a460d8a0908b2 0x192c34b897d008a 0x16432383f705c6 0x11601a84011356)) (q (w 0x15b402bc2231101 0x178450985a7142e 0x82c46c869911a6 0x11644d580590c8e) (w 0x2af402284ad18b2 0x4037831b006a 0x113c6d684c8806b 0xcf4236806f14b2)))))) (q (q (q (q (q (w 0x1ed2022c001006a 0x1d5417187ad083e 0x82c53a418385c6 0x88e3bb81879166) (w 0x32c5478b071081 0x22243de88bd101e 0x293a11dc0591052 0x356c526432f85c6)) (q (w 0x1a642d48d6711a6 0x191c0c182f713b2 0x61c444436580b2 0x16432382f306ca) (w 0xbce17189d6830f 0x293a1b2ca0f1105 0x88c44441838306 0x127425689e70306))) (q (q (w 0x88e06589628307 0x284c0e688811042 0x169c2d08a170426 0x60c26484590bc2) (w 0x1b2403780010636 0x1a64469869712fa 0xd9402c864705f6 0x15cc2b785771186)) (q (w 0x55a000c045006a 0x221c41387990196 0x279a0abc0590c8e 0x263a0c1c49d030e) (w 0x60c26484591426 0x191c17d869911a6 0x230c0ab800100b2 0x11401a85730aee)))) (q (q (q (w 0x60c1998c588307 0x15dc46181570002 0x11401a806f0ae6 0x18a42b688d48003) (w 0x27644be85a70bfe 0xbdc24e8bcd0d2e 0xb8c145846f167a 0x2a9431d8aa31556)) (q (w 0x402c8a930266 0x23044bf8c7a806b 0xfdc6408aba808b 0x15d446180450802) (w 0x1d3c62e406f8ada 0x4dc17786c91b4a 0x1714150813d1c2a 0x349c08c85eb15a2))) (q (q (w 0x25fc4b98a691a3a 0x16420381150012 0x12ac2548ddb00de 0x276209bc49d0986) (w 0x17c42f582810b4e 0x15c46df8abe82af 0x205c4348e1f197a 0x234434f874307c2)) (q (w 0x55c286820b05f2 0x100455e83f705c6 0x279c6ed806f026e 0x127426184ab0952) (w 0x2ec075406f80b2 0x2e24065828b026f 0x210c40b878910d2 0x160c252835f07c2))))) (q (q (q (q (w 0x27242ff85fb14ba 0x1a6434d897d0c7a 0x2aec17c854f0d2e 0x1642b685751186) (w 0x60e20082e3157a 0x9c0c3c0811cf9 0x73655e805910d2 0x3ac07680bb0081)) (q (w 0x206425e88168083 0x12f43c540eb80b2 0x32c09b43338f12 0xf8442188691712) (w 0x17ec2c184a506be 0x82c2a78a4f14ba 0xb8c22c8abd0b12 0x1a6431e869712fa))) (q (q (w 0xa2c577869b1392 0x4de20080eb0666 0x9c25e8dbf1979 0x15c40848abf1186) (w 0xccc09b8abb1456 0x29fc1ce818301d6 0x132455783f708b2 0xd40378b3d12ba)) (q (w 0x42c485d500b2 0x25f45c887b6806b 0xbec4ec869705c6 0x208c59287a280df) (w 0x164037828b1036 0x2dc209bc9e7093a 0x41471441838692 0x30c4a181e30242)))) (q (q (q (w 0x25940c1807711b6 0xa940aa89db0d2a 0x20a43bb88b30516 0x18a403d85a7026e) (w 0x15cc2b785771186 0x2f3401a80590012 0x42618ddb13ce 0x15bc5218882826f)) (q (w 0x25043d687670516 0x4dc4ab887b0307 0x17401a805913ce 0x21ec0c18ac4826f) (w 0x17409b8b3d12ae 0x4de01a800100b2 0x12a425586691245 0xb8c2a78b1a8307))) (q (q (w 0xa0414588230f46 0x32f2037c05900de 0x22cc407836582aa 0x169c03788291112) (w 0x15cc46186c9050a 0x127426189e70306 0x4dc2bb856f00b2 0x2712037c0350002)) (q (w 0x60e0a381410542 0x208c3d189cf1021 0x1de44e7878286e3 0x11041b880cb0f2a) (w 0xdc602c88e912da 0xdc61b886950ab9 0x20a43cd83651165 0xfb4461832906e2))))))) (q (q (q (q (q (q (w 0x124c01383d90ae6 0x159c07881090236 0x116423a807b0c4a 0x1bc59e84c912ba) (w 0xd409b856f0aee 0xd602c80010306 0x18240a1853d0ad5 0x2b8464f82850542)) (q (w 0x16426184b50c9e 0x14346e0406f8b82 0x357c4e482590b06 0xbdc10581090d36) (w 0xebc166828b0932 0x3ac1998a7f0a9a 0x199c5558ab9157a 0x1bc59e84c916ae))) (q (q (w 0xd402c80010306 0x4de2b985d280df 0x170402c84c3050a 0xd9603780350002) (w 0x267a09bc1370fbd 0x4240188d5f04aa 0x4dc2b7895d0c4a 0x2cf4264866708e6)) (q (w 0xd42e0806f06ca 0xc600080590306 0x18a201ac8d50c75 0x25f42ff80350ada) (w 0x2bbc4ec86970b4e 0x127431d8bcd05c6 0xa2c0998a930986 0xd64f380591546)))) (q (q (q (w 0x29a42fc81191a51 0x320c21b83ed043e 0x260c549847b0af2 0x1a544e98b4d1556) (w 0x2a8c145872911b2 0x17e2037c9e700b2 0x323c10981970586 0x1ba40aa826703c6)) (q (w 0x236c4af806f0ae2 0x180c10588d90d2a 0xd9c5a685eb0b4e 0x251c5c98bcb0686) (w 0xa2c01a84b50966 0x1ca45518aab017e 0x130c02c8a931306 0x37d43b8403593ce))) (q (q (w 0xb8c5278e1f00df 0x4dc0a68776826f 0x1a5c34d897d1392 0x327a09bc7110ce2) (w 0xa2c09b414d97fe 0x4642bc8d291396 0x1a1c28f8c9901b2 0x14344f3849d12fe)) (q (w 0x12a40a6818317d2 0x1642618035095a 0xa2c21382f6826f 0xfdc0758abb05c6) (w 0x279c24e81370802 0x20ba09bc035095a 0x1d7212ac75f1bea 0x9521b2c8171bea))))) (q (q (q (q (w 0x258c3178213058a 0xbec34d89c906ca 0x1d721b8c8c300b2 0x20a440b87a31b6e) (w 0x4642b883710516 0x1a1c28f8c990186 0x2fa428689e712fe 0x12b4254814d0306)) (q (w 0xd409b80590986 0x28ec0a88cbc826f 0x210c3e8887110d2 0x1a7c4be83e10bfe) (w 0x16bc2d886970416 0xd5c28f89d905ee 0x10a434382e30516 0x100455e83f701d6))) (q (q (w 0x2fa428681371572 0x130c24e80590306 0x401a84ad13ce 0x2a3c41740358062) (w 0x16401384bd0196 0x7c4165413781d6 0x104c0598cab0eb2 0x2ee409b8109092e)) (q (w 0xccc214847314fe 0x2abc5558ab90802 0x401a8b3d0992 0x15cc4ad40358062) (w 0xc4334847106a6 0x40c184c3006a 0x27c114415180b2 0x99c4b284f900fa)))) (q (q (q (w 0x13340aa89db03c6 0x19f446d895f0dda 0x15dc2b986950ffe 0x15bc441820b11b2) (w 0x211c43e87670516 0x1640a88957110a 0x1744f380350062 0x296419e8dae82a3)) (q (w 0x130c01a86690d0e 0x164000818302a2 0x18bc2a7883a8453 0x9c06585830476) (w 0x21c08d843115aa 0x5341ec80770116 0x2f1c1b382290a1a 0xbec34d89c917d2))) (q (q (w 0x15bc2b981df0516 0x12b425480590306 0x42ea84c302a2 0x15dc46189e70062) (w 0x133457a4229806a 0x20ec41c883d1082 0x258c3178213058a 0xf5424781210186)) (q (w 0x1a5437d822906e6 0x230c0ef828b05f6 0x15bc0a685730aee 0xc400085d500b2) (w 0x12b44f384c3006a 0x21020a6c1510952 0x5463d2883b065e 0x66c10b85130269)))))) (q (q (q (q (q (w 0x78c13384f90c3e 0x236c4af86ed018a 0x1a5403e807912ca 0xbec4ed8155099a) (w 0x15cc4618a8d0cfa 0x21f442387d50aee 0x1744ab828b0ece 0x2b14442888300b2)) (q (w 0x2cf401a803100ba 0x2eda03cc001029a 0xd402c81830ace 0x5342648473167a) (w 0x15bc03c80310002 0xc62628001806a 0xd600083db070d 0xf6c39489ff0fcd))) (q (q (w 0x1e602c8aa30002 0x53600083db0fcd 0x77e23d80790c75 0x52c28480c312c9) (w 0x17e41738015032a 0x15d4374820d06aa 0x1645518a931556 0x82c58f850d0266)) (q (w 0x2a7c00083db0e52 0x23a412f8bd9008e 0x1a545a68cfd16c6 0x2446c80350766) (w 0x4263872907d6 0xa444c18a931556 0x16415180591546 0x2dd41f54229953a)))) (q (q (q (w 0xc411480011692 0x77e55281df08f6 0x2aac06980d9153d 0x1ca40a6847a8453) (w 0x1645518aa50516 0x170464f86668477 0x2a7c3ac8450867b 0xd4e555846f0452)) (q (w 0x1f44110821713dd 0x1f404082691086 0x8f42288e7d0186 0x4c0258105082a) (w 0x183437482e906a6 0xcf405f8bd90aea 0x1a544af84e11692 0x1a6c4e485850aa6))) (q (q (w 0x5d409e847b11b2 0xfac1d98cff0542 0x82c58f850d0be2 0xa2c00083db0e52) (w 0x8ec31d8aa3154a 0xc40ef8aab08de 0x1cd44b9407d80b2 0x17ac2d3807d169a)) (q (w 0x2c7c34a850d13a6 0xcf405f820b11b2 0x1ca4145823b0c76 0xf6c0ef846f154a) (w 0x260c23d8aab0002 0x1f601880591546 0x82c5a6807118e5 0x18ec50b8599006a))))) (q (q (q (q (w 0x113c0618aa500f2 0x11ec5558bc91242 0xc6c01880591546 0x1ca41b1836906d6) (w 0x1c654e800100fa 0xa0419e814d0c75 0x1ca40388d911792 0x11ec018807d06d2)) (q (w 0x1c600080591556 0x22da03cc0351159 0x2c7c6a9814d0122 0x16432381e10416) (w 0x1b2a03ec00107b6 0x41f384ef1922 0x1e445b40918cd2 0x82c58f8d53029a))) (q (q (w 0x164323800107b6 0x29dc1ff892a80f3 0x19a400083e712aa 0xa440a641df80e2) (w 0x207c44f88ab0eda 0x77e02c81df114e 0x1d4c323850f0dad 0xf6c02c87990f26)) (q (w 0x1c40ef80910002 0x1ddc25187548123 0x15cc03e80790ed2 0x1d4a03ec0710122) (w 0x1e343ca878101de 0x1f402c87790f36 0x2a5c4b4895480fb 0x26f2048c00107ce)))) (q (q (q (w 0x223c3da883901f6 0x1c41f383d081df 0x4263803100fa 0x1db401a879080fb) (w 0x1f44aa88a71922 0x1f603886690002 0xa341ed8093163d 0x1d9c105805912ae)) (q (w 0x221c038800100ba 0x1c203ec05d00fa 0xb8c3bc40938ae6 0x234446c82f90516) (w 0x41ed8a5d0e2a 0x24c37741df8416 0x19a46ed895507d2 0x4038807d08de))) (q (q (w 0x220c6d8887a8127 0x24c02e87ad0ece 0x784683888883c3 0x1f404989591092) (w 0x17403883e707d2 0x1a1c04a405d8002 0x46e884070632 0xd8c227407180ba)) (q (w 0x22d4638883c80fb 0x129451840938ee6 0x282428c85590a9e 0x11e451c89fd00c6) (w 0x18e38882e300ba 0x78645b81df0ee9 0xf6c4e5809300c6 0x25f434a89d30002)))))))) (q (q (q (q (q (q (q (w 0x272434c88d30d2e 0x191c388864b0d36 0x2eac165406380b2 0x10241cb80690e9e) (w 0x42424c84970756 0x402c84c500c6 0x22d2031c42f00ba 0x1d7a11dc773029a)) (q (w 0x297416a83538416 0x1ccc4be89c90bf6 0xf6c2d485e10e5a 0x1dd21b4c54f0002) (w 0x1643238369029a 0x18e038806286d3 0x188c10b82db1cd5 0x16142a985510d56))) (q (q (w 0x2c7c4e4851b0bae 0x82c23286970d36 0x1ddc51688d908ce 0x41ed87bd0f36) (w 0x22a443287f11172 0x164414828d117a 0x18e03188bf00e2 0x18c18f832307d5)) (q (w 0x1ad40cf40638002 0x25a404a840707fa 0x403184ad12ba 0x19a4343406380ba) (w 0x83a038c00107d2 0x19a41938a7707fa 0x1c400083e907ce 0x67e031805d00e3)))) (q (q (q (w 0x227c08981990e8d 0x5042768145114e 0xeec0cf814709ce 0x18e217805d00c6) (w 0x12b43438dd117f9 0x11bc4bf8ddb0002 0x125404e83ea8333 0x1c400084510232)) (q (w 0x67e23781991bb6 0x1d7c14582d5180d 0xeac4ef420f8ea6 0x67c1fe897f064e) (w 0x11bc6ed800117fa 0x18c02e81990ffa 0x85c2818454842f 0xff46ed8bc7150e))) (q (q (w 0x1ff40008bfd033e 0x18c237805d0332 0x6140c58cea833f 0xdac6c885cd0542) (w 0xe5c03483eb142e 0x4742268499013a 0x1ff426d80590232 0x25fc000819f012a)) (q (w 0x6642378ddb00e2 0x17c204ec05d00c6 0x4e41508bd90a52 0x181c12f82e9027a) (w 0xecc0a7810919fa 0x248453d8a570932 0x2545a48409013a 0x25fc0388199033e))))) (q (q (q (q (w 0x164031846f1bb6 0x2da031c05d0002 0x53455e407185c6 0x2aec07589ff013b) (w 0x15d455f40b780c6 0x392c0138109039a 0x1b8c16689610d1a 0x1534303860d0b4e)) (q (w 0x1a6c46989c90b0a 0x236401a820b0d32 0x16419989ff157a 0x2544d580eb07b6) (w 0x2ae400080b707ee 0x256018805d00c6 0x8ec1b4867f1075 0xa3402c8063004e))) (q (q (w 0x143c2ba876e816f 0x77c52e85811186 0x66600083db0a9e 0xb5420185a712cd) (w 0x395c41d89550bc2 0x234c4e48199113e 0x1a5434c869b11d2 0x404a80630ce2)) (q (w 0xa34018805d12ba 0x67e0ef87528333 0x664411814d0eb9 0x5320ccc0590c8e) (w 0x784413414d93fe 0x8ea0ccc0590332 0x2dc3238d0b0cfe 0x2de02c8063004e)))) (q (q (q (w 0x8ec68683691045 0x18c02c8647016e 0x53441340b78332 0x2dc3ba88b700b2) (w 0x1ddc2b98078816f 0x2dc3cd80b7012a 0x2de1e7849880f3 0xc402e80790212)) (q (w 0x368203cc001012a 0x1e043cb8783086a 0x53602c868d0bc2 0x234c0a68905104d) (w 0x9c34a869912be 0x3c408486470ce2 0x2442d3842512f6 0x25a44ae8a1712aa))) (q (q (w 0x2541f383e900f2 0x17400080590062 0x67c3ca407980c6 0x77c6e182228123) (w 0x244065820f0416 0x24602c8063004e 0x208c3ae8c711021 0xf6c02c80930122)) (q (w 0x32c54740918002 0x1e6c42088bd0f7a 0x18c01380911052 0x27455d409180b2) (w 0xfdc03180eb0516 0x18a2049c0630666 0x170c01f85eb09fe 0x131c4ae8955080a)))))) (q (q (q (q (q (w 0x41f4805d098a 0x6c62e403f80f2 0xfa04ac30f061a 0x24403c80590306) (w 0x32dc74b403f8126 0x131424c83ab072e 0x424031800100b2 0xc405b409180ba)) (q (w 0x401f81090122 0xcf4214403f80ba 0x1642638401026e 0xfc25680790002) (w 0x18e031833300ba 0x41f383e914ad 0x12b44ae807912d2 0x244031405d80ba))) (q (q (w 0x10a201fc03f00ba 0x17aa02ec401026e 0x41b58d911b72 0xfc01a87e480c7) (w 0x1e65528729153a 0x24605d82150c99 0x24470485110fc9 0x12942e282a102ea)) (q (w 0x17c42f584a30bea 0x1434614855b02ae 0xf6c34f820b13d2 0x2aac237803f0002) (w 0x1a5c4be87290266 0xb5417b869b1392 0x1645518aa50516 0x13bc67483508123)))) (q (q (q (w 0xfb43758597099e 0x212c22884550c42 0x32407880f70246 0x323c39c80c3018a) (w 0x2f2410f8c071436 0x23a44e98091017e 0xbdc099869512be 0x1e4237828b05aa)) (q (w 0x2a945558aa30bf2 0x14b400080590c76 0x45409d4091807e 0xe241c889bf14ee) (w 0xfc4ae88fb080e 0x3ac524803e8127 0x24c01383f71356 0x27602c80310122))) (q (q (w 0x22ba05bc56d007d 0x234c1ed88cd0572 0xfb416a82f70d32 0x131c51e80b707fa) (w 0x2ee01f895d0002 0x87c64784f10b2d 0x1dd445d87bb0d3e 0x2dc4c580bb1162)) (q (w 0x2441ed8a3d07da 0x131c04e84330062 0x1a544e9895f0002 0x16432382d505ee) (w 0x2e6446684ce8177 0xe9c4c286570d8a 0x119423389d311a6 0x1a5434c849113ae))))) (q (q (q (q (w 0xb8c57785a91836 0x20d441587a5107a 0x41ed80bb107e 0x24423c803f0a5a) (w 0x191c04e8433085e 0xf8c26740bb80b2 0xfb437585950b2e 0x1a5424b862113a6)) (q (w 0x31406480f101ee 0x87c6038a1b05ee 0x1ef442088bd05a6 0x20a43f888650eee) (w 0xfc29680bb117e 0x191c04e80310122 0x3dc31040bb80b2 0x31406489810d56))) (q (q (w 0x1ecc2328467074e 0x2ad44ec89d7180e 0xb5442887dd09ba 0x228c02c881f043e) (w 0x229c4558d6f106e 0x27402c86470176 0x3c45bd89fa8177 0x1de434a898113a6)) (q (w 0x1e6432382d505ee 0x1e5c02c8781043e 0x27405d879b0f06 0x28f204ec0310122) (w 0x10205dc40708de 0x188c25286ab06c2 0x14340be855b02ae 0x82c34f85851852)))) (q (q (q (w 0x272434c863d07b6 0x42638aef0d36 0x3ac1458401157a 0x315462f82150176) (w 0x210c43680eb0196 0x100416c84bd0fa2 0x12f441783330176 0x16405d83f7004e)) (q (w 0x9e04e80910062 0x2dc17583fd0435 0x42378bfd147a 0x2de02e804192ba) (w 0x13a455788d70bd5 0x17542768323064a 0x10405b83328177 0x24404e80270176))) (q (q (w 0x101c59c40278062 0x15a020c0011ba2 0x82c2b68035806a 0x24c19989ab157a) (w 0x15e01f80790062 0x18ec099809905e5 0x1bdc02c8aa30522 0x2fec0db822880f3)) (q (w 0x10541d583b308a2 0x260c549803f064e 0x2460008aab1792 0x15c55280791539) (w 0xb2c0db812c80f3 0x1d3c01f80591756 0x4490854901b2 0xc9c01f81091482))))))) (q (q (q (q (q (q (w 0x51411e8a528127 0x290402c8093028e 0xff401f81091456 0x42424c84970812) (w 0x6d44968abe8133 0x27ec10982cb032e 0x1a5423189d310d2 0x2af4171864b12c2)) (q (w 0x3ac148803f0802 0xfdc21489ab0b52 0x125c1f680990666 0x15c03c81090062) (w 0x128c70c4031804e 0x143417189d102ae 0x55458f81330e52 0x1ba4237828b0402))) (q (q (w 0x2a945558aa3169a 0x41ed80590c76 0xfc01885710ada 0x1a1c031840080af) (w 0x64a031c0bb093a 0x15242a282cb0b36 0xfdc03184970932 0x29045158a7f0082)) (q (w 0x2ec02c80570212 0xfc01380310ada 0x18a41eb89728083 0x2aac4c1846f17fa) (w 0xfc2b680bb0002 0x28ac29f800080af 0xc402080570212 0xfa013c03f004e)))) (q (q (q (w 0x9e01380318ade 0x3ba020c08b0241 0x91454e405782aa 0x15c419e8b4d1186) (w 0xfc1ed80590ada 0x131c2628aa5004e 0x15c37440638002 0x99c01f85710ada)) (q (w 0xb4c17b869512be 0x2a8c2fc821f0266 0x2a8c14580bf00b2 0x340c048405780b2) (w 0xfc2b68bc91692 0x15c00084c71556 0x399202bcaa500c6 0x25a44ae80011ba2))) (q (q (w 0x9c01f8057095a 0x230c01a89aa80c7 0x12b402c8571067a 0x4263833300ae) (w 0x9c2b68063157a 0x324c3e24035807e 0x12641c88c790f92 0x164061811901b2)) (q (w 0x166013803f095a 0xecc25881d117f5 0x2c9c1f583b10436 0x2d2435a892114f6) (w 0x12b44b4895d0002 0x1364013803f00ae 0x2b5c049849880c7 0x1024031811900b2))))) (q (q (q (q (w 0x15b451e8b491186 0x257400086b50ae2 0xfc02b84ad12d2 0x25e202cc035004e) (w 0x2edc24b854919c6 0x402e8b490212 0xfc0138057095a 0xc401a80590666)) (q (w 0x21e468088968003 0x392444b40279172 0xd61d683928063 0x115201fca4f1121) (w 0xd44019c033005e 0x15e06d891908aa 0x14e468082af149d 0x238451786dd0e76))) (q (q (w 0x42a78b1911be 0x17616a803e80b3 0x316a031c0810cd9 0xfb45ad407981b2) (w 0x2a646cc40919672 0x26607d80938002 0x1cda04ec001124d 0x5540f440b787da)) (q (w 0xa045f540bb8002 0x18ac01340bf8bde 0x31616a8e1e804f 0x162064c2d50125) (w 0x2e8202cc7b706f2 0x454a40eb937e 0x3ec02c80c481df 0x127458580c912fa)))) (q (q (q (w 0x38ec1a840598002 0x36c22a8bcd00ae 0x16439e805c80af 0x262062c001093a) (w 0x12743d5809985b2 0x1e8c0ac8c968193 0xcb402b84f709f6 0x3fc07e855b0b6a)) (q (w 0x17f45e2840b0a1e 0x2ce43da80930bfe 0x1e743d382d5177a 0x3245e6856d0f62) (w 0x234424e8099018a 0x297c585897d0c22 0x1eec00082a9128a 0x2e6a049c49d0132))) (q (q (w 0x4d44478679065a 0xf7c2ad85b50ada 0x2f142ff85fd0622 0x23444be86c1177a) (w 0x12743088b0b11be 0x1f64445884b0a5a 0x225400082d510d6 0x162049c093018a)) (q (w 0xb5436640598ada 0x376c24e8bcd0c52 0x404ccb0b12fa 0x2fa02cc09300b2) (w 0x18a205fc5fd0b4e 0x14042cf40c59bb6 0x15d402a40c98bd6 0x3de0008bed0402)))))) (q (q (q (q (q (w 0x10b4064c0c9089d 0x234407b40fd8846 0x12742b6805d0e86 0x4049809900b2) (w 0x15b4018802680b3 0x9e0008059093a 0x12745e680910f79 0x402c8027112e)) (q (w 0x20400e40278986 0x1661bc8af48063 0x439b87c10f6d 0x114406d8c5c80bb) (w 0x269c02e40918012 0x1da202ec0011616 0x24fc3d7889106aa 0x1d92049cb0b00ba))) (q (q (w 0x26600087ab166a 0xfb402a80010125 0x24e00080eb0aea 0x223c3b4850f1be9) (w 0x238402e870b112a 0x1b2404883ed0002 0x127415480990126 0x17601384b3096a)) (q (w 0x1692048c00111c1 0x24e2288c5d0156 0x184446886471211 0x9343dd40f78002) (w 0xfb424187c11cb2 0x36c22a84510652 0x23443958a5f01ee 0x18444708945134e)))) (q (q (q (w 0x12742b880551616 0x15b400485f30552 0x3fe000802700ba 0x1ebc16985710cc1) (w 0x17602e80ff0002 0xbd207fc0dd17b9 0x9c414241338402 0x147c64c86c90b42)) (q (w 0x17ac6ed864f128e 0x9c02e81378b82 0xa8429e82568277 0x53664c80db0576) (w 0x2b842f58ddb128e 0x17409d864f0b82 0x3ac364405d804e 0xc7418d859f0277))) (q (q (w 0x24e09d809282af 0x254409dc46d128d 0x9c02e82a90327 0x26fc05b889e804f) (w 0x191c17d405d90de 0x66649d8318816f 0xaa40138d650129 0x44b84027885e)) (q (w 0x1d2c2658058833f 0x1cec1f681b58df6 0x1e94171815101de 0x546417883b1082) (w 0x278a0e6c00113c5 0x326a0efc0010c8e 0x77c0008c231ba6 0x2f9c4188e7483c3))))) (q (q (q (q (w 0x1ec25b81e1172e 0x127401381510aea 0x1dda0f0c4c3179a 0x234417d820b0d02) (w 0x7bc00086470c22 0x9c0a881e10af2 0x12fc43c4151893a 0x113c2828b3883c3)) (q (w 0x54421184f508d2 0x374c4084151979a 0x9c2b8805700aa 0x130c59c840b0002) (w 0x287a0f4c56d179a 0x7a441f41ef8846 0x2da0f4c151004e 0x4308820f91a2))) (q (q (w 0x2aa453688f2842b 0x80410a821781b6 0x130c5e6857100f6 0x5460a8856d03d2) (w 0x25f40f4c0011615 0xb8c24e803f0437 0xfe0a888970f5e 0x1ec111c0010cbd)) (q (w 0x1ebc171803f0ae2 0xfe5e68151112e 0x1d7c038c3e100e1 0x20bc41d88410f4a) (w 0x8a60f089d882a3 0x1d541bc83e100c5 0x65c1148d330f6e 0x1694587828100d6)))) (q (q (q (w 0x141408e81190be2 0x113c22885a70a06 0x41008bd90192 0x1d941458a4280c7) (w 0x1eac4398789102e 0x1dc46c685ea80d7 0x12042fe83790b4e 0x1a6c49e897d1392)) (q (w 0xb8c17c86950d2e 0x2422064c2010002 0xde414582298daa 0x3243db87a30ef2) (w 0x18c03583ed0002 0x204667869480c7 0x1ddc1bc8b7907c2 0x21e445c88290f36))) (q (q (w 0x3462031c00100c6 0x1ae21780db1062 0x245ec815100c6 0x15d403d857508de) (w 0xd45e68027093a 0x11bc07e84b7076e 0x24e46eb4009807e 0xb8c197807b006b)) (q (w 0x225c3d788910aea 0x265e6849d0012 0xf12031c9a703d1 0xfb4000815116da) (w 0x3142cd85c512e6 0x1da2064c97308de 0x225c3d7889100e2 0x127400480c910d6))))))))) (q (q (q (q (q (q (q (q (w 0x2601f8bcd004e 0x32600081e10cbd 0x3f63b781550eb9 0x546171892d192a) (w 0x1ed43aa80810175 0x80406481510f46 0x15e10b80568193 0x5545bc8081125d)) (q (w 0x22cc414879b0eee 0x80402b80c910f2 0x15c40cb8bcd00f6 0xed406285990a96) (w 0x7bc2058a85096e 0x376c004856d12e6 0x265e6803f08de 0xb1411881ad0ea1))) (q (q (w 0x374554403f858e 0x1cdc41d405782da 0x2774527407b905e 0x169459889148193) (w 0x368c0b3827682a3 0xd452741ef846a 0x85e0d9812c806b 0x242211dc28d154d)) (q (w 0x1452122c23b0d32 0x127439b424d8002 0x24c1f6883b1066 0x20dc09d84b50966) (w 0x95e11d890a8127 0xa160aa850f0489 0x15c402a856d1072 0x4408883f051a)))) (q (q (q (w 0x2b7c0a685ea8523 0xa442e0814d8c9e 0x24c41b813b128e 0x24e0138009105e) (w 0x42ba8dd300a9 0x3d41bb86a28523 0xfb4241848101f2 0x5642d3841b0b3e)) (q (w 0x38d4287823b0bbe 0x269c14886c910e2 0xd5c4a28b0b11a6 0x21cc7028817128e) (w 0x21bc43588770f56 0x127443688430fa2 0x223207ac0010012 0x44a2405d80ba))) (q (q (w 0x1dc4109818681f3 0x1aa408282011446 0x386473e41878f2a 0x264c1008a230426) (w 0x2f640c387370f1a 0x1154061857500aa 0xfb420580010682 0x1744a3813b01d6)) (q (w 0x3d425984b5093a 0x1b7a0c3c0090126 0x3ac1f68481041e 0x208c1bc813b0402) (w 0x1540c3881b103e 0x12cc25a849d0aea 0x61e00080f50012 0x169434280c31765))))) (q (q (q (q (w 0x1cdc1f6861114d2 0x34a2107c001093a 0x2cc40a886e5020a 0x1dc20a8ca690b3e) (w 0x1dc428786d707c2 0x82c47e4291915a 0x223c3b482b98a1e 0x22da148c2910e6e)) (q (w 0xfb41488895041e 0x12d44ff857902a2 0x127402e813b0d92 0x4578405d8012) (w 0x3d402e809282a3 0x27241b2405d830e 0x209c410850f1632 0x176000818700ba))) (q (q (w 0x143c40b8dbf0489 0x24e43b8e0510e2 0x35840aa850f04ad 0x51444d88a70402) (w 0x3d64a381470282 0xcec0d5865d0d5d 0x7940e3815306f6 0x16140f383c70792)) (q (w 0x43b783e10102 0x6ae287823a830f 0x5540d58be103cd 0x236c4d289c9030e) (w 0xbec34a86990d36 0x15421789ff1186 0xa120c3c00106ae 0x61c44a888f051a)))) (q (q (q (w 0x24c296802701ea 0x1742b6857100aa 0x1d7207ac0010012 0x143c100864711fa) (w 0x24c07a88271042 0x1742b6857100aa 0x4573405d8002 0x3d623781368127)) (q (w 0x17209bcd731c45 0x251a07ac00901ea 0x139c2e0846f029a 0x2402e80f50576) (w 0x55c1f6807a80bb 0x1541f6822880f7 0x3ae000857501d6 0x169c07588e31c21))) (q (q (w 0xde43c1829b00f6 0x4417883b107e 0x12d42598193128e 0x20cc0048837093a) (w 0x3fc60a407b804e 0x251c09d88cb120e 0xfc458184ed0dca 0x15c5cb806a81d7)) (q (w 0x3ac27386c90276 0x1ee03d805d0012 0x3d64658065120d 0x115412a832905c1) (w 0x15b441c850f01b6 0x242f98193172e 0x9c02e807b107e 0x2e5c07f806a80f7)))))) (q (q (q (q (q (w 0x3ac27389470276 0x1ae02e807b0012 0x251a03dc2e706e9 0x20dc2e0819302e2) (w 0x24035805d004e 0xb9c0f78d7281d7 0x15c09880f505ca 0x17045f2840b0872)) (q (w 0x193c57b8278829b 0x534364807b1b46 0x170421c823517ca 0x2402e806b01d6) (w 0x23b406184528013 0xc2450e8001165a 0x5c00d8ae30f8a 0x169c2d282130022))) (q (q (w 0x218c187830d0b3e 0x20b40cc859f0b82 0x9c004830f061a 0x9e000843c8013) (w 0x120a02ec0010909 0x4240406b8002 0x536000844281d7 0x10fa0abc0010889)) (q (w 0x424441718002 0x64e00083c6830f 0xf0a0ccc0010791 0x41e541ab8002) (w 0x7be00089b0838f 0x2cb2107c00115c9 0x447642298002 0x91600086108477)))) (q (q (q (w 0x2c6212ac00111bd 0x459442578002 0xa460008334850b 0x152170c00116ed) (w 0x436940558002 0xbce0008b8e85d7 0x2b6218cc0010f81 0x4478432d8002)) (q (w 0xcd60008ba88667 0x19b219dc00111e9 0x458643418002 0xd560008d9686a3) (w 0x378a1b4c0010d11 0x46fe43718002 0xe16000866a86ef 0x6a21c3c0010fd5))) (q (q (w 0x459741a98002 0xe4600086648713 0x25d21c9c0011919 0x433b43978002) (w 0xec60008b54874f 0x2f3a1d9c0011ba5 0x45a143b78002 0xf1e0008e348787)) (q (w 0x23fa1e4c0011a41 0x472743cb8002 0xf3600083cc879f 0x3a321e8c0010c6d) (w 0x448043d58002 0x60008a1887af 0x391a1f1c0f1030d 0xcc40ab43e7861e))))) (q (q (q (q (w 0xde46ee888287ef 0x100631884c887ff 0x161c2c281cb0a39 0x10262ba8054880b) (w 0x1484601834f0a15 0x8b61168d94869f 0x252220dc0d51381 0x315c0fa441f81ba)) (q (w 0x14a2213c1b3021a 0x82c3b944299932 0x10c60bc81e2885b 0x10ce00686bf18c5) (w 0xa3a21ac1810a39 0x19bc5f1428f8862 0x414615443191a2 0x10f60d082848877))) (q (q (w 0x375a21fc2cd033d 0x88c405444185c6 0x111658881aa8887 0x361a229cd8919b5) (w 0x39e417744778466 0x64426844799196 0x64a0c8c2ef095a 0x15bc666447b8d76)) (q (w 0x114c13e447f87b2 0x5ca229c0d90202 0x5ce6288c53027a 0x12066bb858b0c9d) (w 0x61a241c3f30125 0x15dc106448587e6 0x321436c8318890f 0x122636e8d008633)))) (q (q (q (w 0x2f0a247c1091495 0x15c402a4491895a 0x125636c8c848927 0x103a252c97f1091) (w 0x6c00e440f9a0a 0x2445da44b1802e 0x12f608287a08977 0x55a25fc3f300d5)) (q (w 0x272412b44c587e6 0x12ec4e48912899f 0x82c0a844d184ae 0xe26251838889b3) (w 0x17ea278c6d102ad 0xb9c66344fb8436 0xffe1ff819289ff 0xfcc280cc8b03d1))) (q (q (w 0x1426424885f0a07 0x17c228ac93504ad 0x126a13dc27d04f6 0x1a0c12b438d871a) (w 0x149e51782568a33 0x8f227dc54f09f5 0x27c30e40b38166 0xbdc133826b0486)) (q (w 0x82410288d10d0a 0x255204fc4bb048a 0x14be264860b0b96 0xbea29cc1430bd1) (w 0x1a5440c820b1bf2 0x1caa29ec0910ece 0x12b45c6453f8122 0x14661bc85188a93))))))) (q (q (q (q (q (q (w 0x108c24680b10821 0x15760aa83928823 0x61a2b2c081072d 0x205c41183f306f2) (w 0x86c2ff456b9036 0x4ee09d8ab68b57 0x16b64138a131041 0x1aaa2d7c5150e61)) (q (w 0xec21eec3df07ba 0x67a2d8c0fb05a6 0x82c04e45b585a6 0x16ae16a85aa8b7b) (w 0xcd21a8c5a906a1 0x1eda2e1c3f3099a 0x14ea2e2c8b90946 0x6dc5d645278a4e))) (q (q (w 0x87c14245c78876 0x173610081e2850b 0x57c0bc817b01d9 0xc1c29a885881db) (w 0x7fc3b9415f8606 0x16ee20e85ba82f7 0x1cec16a85ab0bf6 0x11ec2c245d38122)) (q (w 0x42c3ac8cdc88f7 0x19c65d410b8026 0x25322f1c2c717f2 0xdbc6c945e9836e) (w 0x8d46ce8529063a 0xdbe13885750456 0x1f6c1f98619182d 0x3e44f9896b1482)))) (q (q (q (w 0x9c4061821303d2 0x8d411986a1025e 0x9122fcc119195e 0xefc43445ff9896) (w 0x21ac43a887310e2 0x104c21085ee8c23 0x80452e46159af2 0x131619884c48c33)) (q (w 0x18864aa87451409 0x3c4a384ff14ad 0x4410e85210a3e 0x13fe25a84fe8a43) (w 0x17e2267c4cf0b0d 0x10dc44845f981ae 0x12e440046259126 0x202c3ff8809100e))) (q (q (w 0x1eb40ff81ee8c53 0x10fc163462b9112 0x1a426383d88c5f 0x8040cf82cd058e) (w 0x2c05e8105010e 0x161a318c0db0bf2 0xf6c04882010e16 0x10042f146378a1a)) (q (w 0x8ac31b83d900d2 0x17c40748087002e 0x15dc314863101d3 0x84c11a80c304ea) (w 0x36c2fc800b04e2 0x9d413880e88803 0x8d406d85f90016 0x15dc02a840108b2))))) (q (q (q (q (w 0x29446fa40e98ae6 0x21c43b78c170803 0x1dc22f1c8af111e 0x23bc6fa84f7099a) (w 0xf3c19886cf1392 0x21ac25c88728c53 0x10041ea44b98c52 0x12e443a88930ee6)) (q (w 0x27846fa44018bc6 0x22044348767099a 0x12e620088851106 0x35a41498553034d) (w 0x272451782fd0b0a 0x164c390871d11a2 0x21ec3b384cd07c2 0x2214441888110d2))) (q (q (w 0xfcc31241a78f16 0xf3c43542fd8b2a 0xbf438f86d107aa 0xf5435e8730879f) (w 0x22d443a88931af6 0x303c60b43cf879e 0xf3c457888f135a 0xb3425c84e1034e)) (q (w 0x15e40fb81dd148e 0x8740238175032a 0x116423a85a7097a 0x17c42f68d9d04f6) (w 0x12c00b800b0552 0x3042023c9c5020a 0x116438585ef13a6 0x1dbc4d685e31bea)))) (q (q (q (w 0xdba025c8af10e2 0x6cc0fa818f097a 0x9c44e285f904ea 0x69e4f981e8831f) (w 0x8d410985a705fa 0x17bc22c8400843b 0x11c286804b043a 0x17e4115827501b6)) (q (w 0x8d4061827101d2 0x1aec398421d8426 0x224c3b98d7b1bea 0x12c10e88b510ea) (w 0x36c07480470a1a 0x30c13882750bf2 0x12e10982350456 0xb3410ec8c3033d))) (q (q (w 0x1d440d782c704f7 0x2c025834f0aea 0x3a44e2810509b6 0x9c413a85f901b6) (w 0x1ffa025c2350456 0x64c03b8081031e 0x37d41f0870b134a 0x21a443d876706f2)) (q (w 0x11c286804b1106 0x8ac11a821301d2 0x36c13a82710186 0x9ec2f440478bf2) (w 0x11e2fc80470ae2 0x185428f8687140d 0x39c41a784bd1b3a 0x9c41158233138a)))))) (q (q (q (q (q (w 0x136c00b800b04ea 0x1a7411781051cfe 0x17e4023823501b6 0x109c0ea81908097) (w 0x8bc34e838b0096 0x11c73f8e8f1a46 0x8cc11a80db020a 0x11e2fc800b0456)) (q (w 0x76a025c4250829 0x11cc65040e9835e 0xd9c23f87a0831f 0x6464e28d910a46) (w 0x217a0d7c2e30ea9 0xf840cc422f8906 0x9ee1af843484e3 0xd3e0c287410d15))) (q (q (w 0x9f21b7c0cb0299 0x2bec3e9438b94d6 0x2f20f9c08903e6 0x11c13e40bd8896) (w 0x102c06a8456879f 0xdc5544347868e 0x74446743d58072 0x35cc4c4440188ee)) (q (w 0x8d455981d1069e 0x2b8a1a7c259030a 0x109e0968131061a 0x2b8a21ac907119e) (w 0x11dc05684011bc2 0xd3c46544018026 0xd3e11a827904fe 0x3614370850711e5)))) (q (q (q (w 0x34200827f069e 0x4244354401846a 0x1a5c43c87ab0712 0xb346b982f500f6) (w 0x151c4838b1d0402 0x141c02a86c90ade 0x9e40c282810dc2 0xd3c078823504fe)) (q (w 0xe260848dfa85eb 0xb9c62385e708aa 0x3c1ea834f0802 0x6142d0825b09da) (w 0x112e11a827f04f2 0xa9a1c4c2350711 0x15e41c4841f0bce 0x5b4007844b06ea))) (q (q (w 0x9fc0c2834f0802 0x9e42d0825b09da 0x4140954375846a 0xd3c20083750713) (w 0xbd4571830d04fe 0x5a41c44375846a 0xbd4571830d06ea 0x100411a827f069e)) (q (w 0x35c06d8c1c85eb 0xb9c1e281050212 0xdd620082350286 0xf9c66486f91385) (w 0x97e09f825f0d62 0xe2616685750439 0x112e5598479084d 0x112c08281091839))))) (q (q (q (q (w 0x35c06d825f0712 0xbd41ba8401046a 0x3d406b843484bf 0x354212fc2f504be) (w 0x52c2e642f5908a 0x65c17a837584fe 0xb1403282450cde 0x93402a40658586)) (q (w 0x2cfc1c4c28105eb 0x4f402a80650ae6 0x29fc297849080cb 0x50c5a2444b895a) (w 0x285c37182ca88e7 0x125c24c87cf00d2 0x9da23bc10d095a 0x35c09043cf879e))) (q (q (w 0xf3a23cc1090112 0x136e0b284b9853e 0x10d2291c8cf0241 0x11a446b443581ea) (w 0x16560828e828aa7 0x39ca2f1c321152d 0x12ac0a745f9801a 0x12ae006859c829f)) (q (w 0x2ec22cec97f123d 0xed41e946158646 0x1896005883087a7 0x2ce2079c01301e5) (w 0x25fc68e462992fe 0x18de4c38cfc8c63 0x171a31dc12517ad 0x15dc0f945c78026)))) (q (q (q (w 0x2f601b80bc83e7 0xf0230ac3170c29 0x35421943c1853a 0x7ce04281f281ab) (w 0x7d21e1c5d50785 0x152219c08902c6 0x190e484863d8aee 0x192e17382e51ae5)) (q (w 0x12b409d8ce70931 0x61c2c78d688277 0x228c00486068caf 0x21ea32ec4ed09d6) (w 0xffe1ff81991c9a 0x21ec3b48e53111d 0x19860a583ce8cbf 0x26b2332c5151ca5))) (q (q (w 0xbf628089f305fa 0x20fa334c28b0399 0x1692335c7830536 0x1342336c40b0472) (w 0x7645ab44d18416 0xb8c42041d98cce 0x9a338c9af0f4a 0x254c22746738662)) (q (w 0x4e2227c42f094a 0x32c3c940ff81fe 0x19d633981711042 0x18ea33bca7f0be1) (w 0xad415980530386 0x70e1408e5e80a7 0xad607a81bb120d 0x347a31dcd8911e5)))))))) (q (q (q (q (q (w 0x19e611b840b068e 0xe9a2d6cd0d0b59 0x22da1d3c0810406 0x211233ec8231422) (w 0x213424e85730e6e 0x12941f9885b095a 0x33cc42f84ad109a 0x75c0a2832703aa)) (q (w 0x147c61f84b3096a 0x1a0618a85288cff 0x75c1f98a370669 0xb1c41c468383aa) (w 0x133424180f11cb2 0x12740e781d50d06 0x1a0e33f8c3f095a 0x3c407d82c71075))) (q (q (w 0x73c34187b70906 0x1a0e61f849d03aa 0x15dc385870d10d5 0x7dc3b4820d0122) (w 0x30fc25686830a1a 0x24d46bd8730841b 0x12b444983bb04ae 0x121c43a4683987e)) (q (w 0x33cc45788b50d06 0x19fc10681d503ae 0x1a0e5c98884841b 0xf3c109814b0e31) (w 0x13342d385e50586 0x2204441853d0c12 0x1a0c5c9850d0086 0x1a044a38367041a)))) (q (q (q (w 0x73c0a2813d0cfe 0x7540eb8cf30966 0xc62106cc3f095a 0x20bc3d5881707e6) (w 0xbcc408431990d6 0x95a179c7a31036 0x1a0669d867f91de 0x26b441c849501d5)) (q (w 0xc641798681111e 0x21d4340882481d7 0x10c02a80eb115e 0x15bc5c985e9047e) (w 0x147c1b38571072a 0xc2c2d385e5128e 0x8345fd860906e6 0x51409e81430a1a))) (q (q (w 0x12d4259849d039e 0x12b40ea81d719e6 0xa0425d40eb987e 0x3ac0fb85f1039f) (w 0x8360fb84ba81d7 0x20843ae80811ca5 0x3ac2e7860885e7 0x75c0ea8c3f0966)) (q (w 0x121c00441d58286 0x75661f84ad03aa 0x2cca18cc3790325 0x251a243c331099a) (w 0x251a24ac7b30f52 0x170457045e58a3e 0x1a260d088728d03 0x88a346c1a10761))))) (q (q (q (q (w 0xa2c3c6469185a6 0x1a7e24386928d2f 0x21d2351cdf50ee5 0x140e434886b0a06) (w 0x14ba357c3e11441 0x1424426452f94fe 0x14be281852f0a13 0xdb409c826f0075)) (q (w 0xfac18a8d9106c6 0x29fa09cc4c90236 0x14bc1dd81390a12 0x4f40258aeb097a) (w 0xfd42d384ff028a 0x11c16382131886 0xb9c30681d30586 0x295c53f80fe8097))) (q (q (w 0x12c4ae810d0896 0xfd427f81450b96 0x74c1638c4317e6 0x1612025c2e70c1a) (w 0x15dc5a440ff8402 0x95c4e48a9a8273 0xb9c306854d0272 0x12c48784c90b9e)) (q (w 0x11fa025c14307ea 0x4642f58a811c72 0x15dc09e84c30236 0x160c286804b0ae6) (w 0x180412b89c90402 0xb9c163857700aa 0x4e6025854d03a6 0x113c426822f1091)))) (q (q (q (w 0x3c409c84c112aa 0x74c62182c7082a 0x12cc24e82e7028a 0x215a09cc04b095a) (w 0x129442d885f0b86 0x8be2608955109a 0xd9c0c8839907b1 0xa0403b85f105da)) (q (w 0x234425689090862 0x6462bb80550402 0x179c00889c3079d 0xbb60a2813d14fe) (w 0x8bc09e81910489 0x12c25984ad0b4e 0x18242bb82ed028a 0xb9c0a1813914aa))) (q (q (w 0x1920c8c4ff0ae6 0x29542bb8191008e 0xeec17381430272 0x17a41ca40658ade) (w 0xb9c27f85630362 0x3a209cc04b095a 0x5c02d8a7f01d6 0x16e17384ff028a)) (q (w 0x3ac0f585e7079d 0xb1c02d807503b6 0x29543048579035a 0x4e417384ff0286) (w 0xe980ca 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139531660124684344),(4,1094496220117393614),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(19,1540279456911474758),(24,5387070839944347246607),(25,118761685377159),(26,563008783467905071),(31,73450656103665879947215002),(32,113809789468807),(33,14362820694),(34,601708682971479263127449272524),(35,1121499123834839191),(37,9335142493365686689965),(41,52174349017582079009859655311515041832),(42,1425454),(43,8966158069546815512711),(44,13356005718149586182223),(45,76473745632126330664607883),(46,1558296054712582170),(47,145657470096019569166547280476480911769634),(49,347),(50,9335142486218861109421),(53,1558296054712647706),(54,16616688715103144019930474951534026758),(55,1657453312847183951),(56,4612167954170353262609),(60,968380584526274698),(61,9335147005211651268781),(62,972895731106586825),(63,82209907568657337390530567),(72,413),(73,50583642456090),(74,133603750527158),(76,13825065019),(78,8389091376),(79,34458075469071241793814562),(81,52174511276858908223245567086349860904),(89,1089987120515678387),(91,175938504933424),(93,463901001343385614),(94,126458401448087),(95,940931153109909574209830879291),(98,1121530463070650568),(100,1634875391393628220),(106,8486470661088258408595),(116,76473487377732939170635949),(118,5963721700726446187940274256396294),(119,37782879880570134554337340),(121,76473192009125538680750227),(122,1094478076094898315),(123,16644489263),(124,420),(126,1035927973007777808),(127,202317387923503),(133,8634062628076712738963),(137,1099011914909573335),(138,1094495120471548039),(139,120410416005259),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,175925887434799),(154,14905419600110310195234),(155,76473745663674068514472104),(156,9335142501612023898285),(157,5132063721131782954265311001985178),(164,1026919682631073959),(166,1540279456911376406),(167,14698520715),(168,8120623152),(171,1540278906820018198),(173,10846928735012546469894),(174,10847144907794660253719),(175,199027308986435),(183,819750800968704134),(184,1540279456911474710),(185,623978908260229533159916683398),(189,133048557772847),(193,16711983286),(195,1558295504352788506),(197,833262149740863630),(199,139104932765880),(201,1504246261309063182),(204,1504246261309030414),(206,145657470096019569166547312004427082432546),(207,491568),(209,6899906536318566621334),(211,371),(212,8389091375),(213,1504246261309063238),(215,8389107728),(218,68626507063708111711061391167881699407),(220,837765199746654346),(221,1053937981860438154),(222,1053944578930204810),(223,1053944579064422538),(225,118209782366265),(227,1504245711217672206),(230,491576),(231,1515568),(234,1139529467410391213),(236,1139547611231649965),(239,16644489276),(240,138552290164797),(244,416),(247,8389001245),(249,6899906538516516036686),(254,1657391190573965353),(259,175929980952593),(262,1450040),(263,563016481593032760),(264,12148154536),(266,16644489264),(267,7158178969948368552070),(269,381),(270,1425468),(273,491567),(274,11289668611578937106450),(275,11142189231282564972561),(276,30790016974870),(278,968375087236817043),(285,66528238829624),(286,1089971177462849682),(287,599232499111769452597506064552),(288,76171514204267911373545639),(290,432),(294,458799),(295,1139544860908798132),(296,138551150149809),(298,428),(299,424),(303,133603213631566),(306,2332724719933924086383570313297926),(312,1504245710948802574),(317,297137347494756763937762803746),(322,517946396431958042),(323,123617129618052973334986786),(327,411078048925822023393198867443441444667426),(328,12322888955985366491143),(337,16644513974),(338,175925618925585),(342,4243215057748501389391),(344,7505387856700126030729720984199195),(346,73450877464594764998754476),(348,544992185062719505),(349,9335174031210683580598),(363,11585118260682304167978),(366,15089999657227509891106),(368,100953275899619970961244239),(373,68723436568618),(377,100953792259798408720990255),(378,1425464),(382,8458364038432407622417266235858994),(383,80273610948675),(393,14499591248083033849922),(396,12322906976431257542670),(406,68726658236496),(407,1711436585058926621),(409,517972787932479526),(410,63779392733266),(412,12027664488512367419398),(413,66528238952536),(414,9335174031209676865718),(415,7674777890850203615367),(416,24181431311148993462222862),(419,8966158069548157690003),(422,1035945575865450695),(423,1094477526070411414),(424,563016481593196636),(425,12482723889),(426,563016481593065532),(430,284383374490713565741235274140450503101979439223078946),(434,1657437924784668726),(436,32989308665882),(439,12617969311017995788313),(440,563008782595391505),(442,11142657677118979563562),(443,7708172341677700124820318760296474),(448,12175256455500821782538),(449,29059686448),(450,481918149437308975),(451,68726658039856),(452,1515694),(453,62871780481835524919836807),(454,1058466323049865370),(456,517972787932512298),(457,26391433527334),(459,463901001410535438),(460,1053962173263995018),(461,1053962173398212746),(467,31133049948876931300974609),(468,42041886285921169649914346473304637628),(472,32989308600346),(473,8120623151),(475,517946946456313882),(479,111829881547431942942285874),(480,9335174024060367970472),(481,9298249010711395762232),(482,1135009922515615898),(483,66527366414392),(484,68727262240860),(485,57179906629649),(486,188030850195478),(487,1121499123901980838),(488,3758481425),(489,1090001416650145997),(490,1094484123408851079),(491,66527366348848),(494,15052993570294656000066),(497,1558330689328922698),(499,16376553667),(503,8633923006042299809964),(504,1094498968694874259),(507,12618036865013211848726),(509,12470404365078758055954),(511,827014676889565655717609332750),(512,133603213631635),(514,61146921947822517541241761887934545954),(516,1892398),(519,599232500292505204447992463560),(520,121510397894811),(521,1089988771796639890),(522,1089990970819895442),(523,1089990970954113170),(524,921139219441970303187357696050),(525,972895731307700371),(527,972895730905047175),(531,73449143448125039587704966),(532,1049465171444301974),(534,16241279025),(536,15975704609030874193934),(537,792729753094529159),(538,8965964399369407094918),(539,13651113095330943262770),(540,9335174031210079281335),(541,129205167079563),(542,481917599077490714),(543,1548336),(544,175930249437213),(545,133052584837180),(546,12323415951908559994950),(553,7932942225992777425031),(565,9187505488733838868674),(568,9187568539678377894089),(569,9335142475223409205418),(571,9335169522662179823755),(572,986391135013691527),(573,3984857051327128535054),(576,5132066197314093011453614564507799),(577,517964540790104090),(578,12765664862997775466522),(579,108203325485547936780312655),(580,15827788350986566361114),(583,8634062617630748295306),(584,626470808524551736640463814860),(585,1925166),(586,139103053611036),(592,130306826453197),(594,14497112150),(595,990912328974688403),(597,8486488680436113793171),(600,13087326224),(604,1121499123834757286),(605,458800),(606,9335079424828693086347),(607,12765664863547799822362),(610,103367400792108542871592982),(615,6979977264),(616,66526426824721),(617,1139547610627350707),(619,1139547609419415733),(620,8120623121),(621,1121499123834757255),(632,1932092074401251350),(634,133605831188693),(637,68727262240828),(639,139101979762861),(640,63779392602162),(641,73148055830984780174442546),(650,335),(651,1139544311555612853),(652,486447589735653418),(654,297137347494716228791800496162),(656,344407132454281080377447724137577289400455),(657,846779544618819726),(658,136355080093896),(659,58830449360938),(660,128108541313192),(661,136355079848104),(668,1139547610627408053),(670,14362787926),(671,377),(676,139102919409851),(681,119311441690744),(682,931043344219167655751412285492),(683,108202661326189092844003375),(686,463901001410535466),(687,2515288693821595256373964144181282),(690,3800385093794521276433),(691,9187505489833484738763),(692,138554371817644),(693,7018293144695921571928420030791706),(709,626472924476817990714052501698),(712,13651113095330339184727),(714,102814740168732),(718,972895730300936330),(725,68726725247035),(726,113648177664781276613640246),(727,3948067152569081397327),(728,50031738830877),(730,3959816221),(732,9187573052623585460403),(733,13724918087124272259124),(734,8389091345),(735,10884029392041627942946),(737,4280162597888548626519),(738,1135035756072116315),(739,8929282580404407320715),(740,1139544311555645621),(742,166029410254886),(743,1117027414004367540),(744,9298262528113656627335),(745,112434713450673575331061812),(753,139104530284757),(754,76473745618639724729835714),(756,129205234262155),(764,8486470650642897944723),(767,26391433527310),(770,12322888959833724805134),(776,7505090787060779112545627602010162),(777,14351864145614343323654),(778,139104597401805),(779,14499438098204019736582),(780,1657393389530382383),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,76473745605127275305099458),(785,15089887040847405711394),(786,1094492919501873291),(787,101717040849064),(788,8486475169637500305608),(789,1135024759613284369),(790,3547451),(791,102815746965552),(792,8597218685024632193230),(793,3318031),(795,1139540461520175292),(796,3514641),(797,73450729886136926427529366),(798,1695790),(799,3514649),(801,21476532280),(802,14499591230488700059682),(803,16644489273),(804,14794739135668052885538),(805,1139535512979595432),(806,126034796609696959604080660),(807,1139547611231617208),(808,3186983),(811,60154584807748857885839356254906302490),(812,3187015),(813,2150183023526277184971203076702218),(814,9335083945472898482290),(815,100953792421997815033094158),(816,1121499123901980711),(817,3219763),(818,463918595676708878),(819,1139547611231649980),(820,4026982425),(821,136351924568121),(822,1094498968694907027),(823,3547439),(824,16912957501),(825,12618036865563303231567),(826,103371643899028217363316815),(827,9187523509178924023992),(828,8966171580347039801491),(829,14942313105852063088706),(830,11807033228536776048688),(831,359),(832,1139547611231617193),(833,73148055839995283467288662),(834,3547447),(835,1026942225773822146),(836,8634004010904221769771),(837,1026919682631098536),(838,481918149437284378),(839,15791237168294584082458),(840,3959808029),(841,1035908187906162790),(843,119852807692343),(846,8929210537655454359691),(847,59487618127104029553023029330584461391),(848,1089951383434608754),(849,1657457711430565967),(850,80273610948636),(851,1116972981198831736),(852,1053922586415644778),(853,15052993570294320398402),(854,8634008574435555172495),(855,202317387915281),(856,103916131229862),(859,30789480005646),(864,3514703),(868,15705358563),(872,3514711),(878,3514715),(880,1859759),(883,122408203798455938494070850),(886,3383655),(888,76473745663672971553325268),(889,16711983319),(892,1099011915244781735),(894,3416427),(896,113643639274792352479641625),(899,11142297321521979711530),(900,118761216123083),(903,968374536943911051),(905,1508774601827303498),(909,3449203),(920,100949254004974105169363023),(923,481935743771099215),(927,122113314242275254405971997),(931,1089970077414260850),(932,101167352135815),(933,9298276039463033012434),(935,120409141239978),(940,1053958323832209555),(958,80273610948632),(975,175925820325917),(976,76472970648196653763477643),(994,819735405792378934),(996,837749804301860922),(998,1441218405171699737),(999,990912328303599755),(1001,927821796849270862),(1003,963869287847886934),(1005,981864992377716826),(1007,9003105606939157643476),(1015,486432194492235793),(1017,1135006073687965820),(1120,1094495120471548102),(1121,1425457),(1122,196819561537603),(1123,196819561537571),(1124,16643981361),(1125,1094478076094898330),(1127,103366643605651),(1128,3547457),(1129,3449209),(1133,3383599),(1134,1693419988130259032),(1138,1121529911972421813),(1139,36573843430029008950460454),(1143,3481959),(1148,100615380738099),(1149,1094495670428688586),(1153,103366642720795),(1155,1094478076094898346),(1156,21475295279),(1158,100617260548135),(1160,11142315338119512449038),(1162,8965991420966902775942),(1164,118209782169742),(1166,1441220604195176496),(1172,139104596893867),(1176,1139547611231568050),(1177,963850593868234838),(1178,3481935),(1179,3449143),(1183,3416379),(1185,1134987379708313724),(1187,1139536064882999490),(1189,66801232157986431163744398),(1191,3481903),(1194,1026937277300465858),(1198,14765744323),(1199,3383607),(1203,777500098112323837167787278395),(1204,16980418780),(1205,3449175),(1207,4243233072696968011855),(1213,76472970792326687394119834),(1214,3416445),(1218,14315123807345938333762),(1219,16980418748),(1222,120409073827982),(1224,7932924192900087103622),(1225,102814740168794),(1226,96217603424395),(1227,102816082477195),(1228,14430003350),(1229,2941275),(1230,113811198787734),(1231,1139547611231699122),(1232,103366642786331),(1234,3383631),(1235,3416411),(1236,1139547611231748312),(1241,126456320278589),(1242,133053390143549),(1244,138554169442365),(1245,1612355193964904486),(1249,1035923583082487942),(1250,16711983288),(1251,102816686727315),(1252,3481969),(1254,136351656124432),(1258,846779546565034131),(1269,1117021357562339383),(1270,9150458859502760444038),(1272,2170465435547780508135207559380998),(1273,3416435),(1274,8929206034605582499975),(1280,32340979549718945017864218),(1283,120960977617083),(1285,10334953487),(1286,13208332681418425950255),(1289,1693419987257720888),(1290,139102986346675),(1291,1139544861848600780),(1293,4243016880121228533786),(1294,136352528539703),(1299,1666466566462398514),(1300,7158165463545855164550),(1301,129207314784410),(1303,3481963),(1305,11585073225236054728730),(1311,120409074057386),(1312,14698438810),(1314,9298086821201158496334),(1317,8633918497494601515146),(1319,1711436585058926652),(1322,9335169527061367193780),(1323,626472924144776597936163848386),(1324,118211393167510),(1325,1094495120404332698),(1326,1657393389530382384),(1327,3449191),(1330,927808049665204302),(1331,118211594215559),(1332,8412710711340798935190),(1335,118211594494102),(1336,120410617782426),(1339,1026940026482163906),(1340,968389382498336903),(1343,1121521666105114818),(1344,16644513965),(1348,136903694032953),(1352,8486326530506415587462),(1360,9298280542513307254996),(1364,1094477526070509718),(1369,1094477526070542490),(1376,9298276039463032791218),(1380,124806851911818),(1383,963886330949066886),(1385,1094495120471548054),(1389,1094498968963555482),(1392,136905573990569),(1393,1094498968359362743),(1397,136903627784342),(1399,175930249510941),(1401,120409141239986),(1402,1630371791766306890),(1404,134702725243050),(1408,133603012305043),(1409,1099011914909311159),(1417,1058466323049701515),(1418,113809789468811),(1424,1121530462131069129),(1427,626472622208501129054197973186),(1432,118761685926023),(1433,1612355193965133894),(1437,9187577553475574882504),(1438,136903963369680),(1439,8486331036855090659496),(1445,238048294404144),(1447,599233709255209296722970951818),(1448,116010826260627),(1451,1139547611231781084),(1452,1842027226665984034),(1454,995415378779332754),(1455,1121530463070388391),(1456,8929061902373466005673),(1457,9335151509363786055874),(1458,986406528444915883),(1459,1040450275608510671),(1460,14295916750),(1468,175925551816729),(1472,1139531116543705242),(1475,1666466560019808338),(1477,1094502817254269082),(1482,1139544311555596466),(1486,118207567044679),(1487,1630361895557636173),(1489,76473192009122789901680778),(1490,76473524199153047258488986),(1491,1135043461982617789),(1495,8929066404872709161106),(1499,8929215044004330766538),(1501,101167351947411),(1509,8929264583050610270409),(1513,1094477526137757862),(1514,136904768422005),(1516,127008090284167),(1519,8929061901822569136274),(1522,1099011913835569335),(1525,175930249535544),(1526,175930249535536),(1528,1139547610493149365),(1530,1139547609687875765),(1531,8929066404873044705419),(1532,8929070911221921120426),(1534,1135044011537080521),(1540,13355924648406880313355),(1541,1089990971155439762),(1542,1040450275608486035),(1545,76473708765685620539818156),(1547,12618090910408166268950),(1548,12618090910408166268998),(1551,75264561522083467676434626),(1555,309521583849251543470790049826),(1558,175925820301337),(1559,120410617757883),(1560,102816485294234),(1561,819754099772031030),(1563,981904030141407378),(1564,842273196279382070),(1565,1094478076094660755),(1566,544992185666699311),(1568,1121529913046163637),(1569,103366643761299),(1570,1630433364417462314),(1572,1103514961828012178),(1573,1950085030084952078),(1574,968374534997622918),(1575,270248416456818714),(1581,873796744135131270),(1584,8486470663288824971407),(1585,8486470663288824971398),(1587,1094498968963571890),(1589,3367548648892260790728930442054176270729756678),(1590,73450582456316567458594962),(1594,98967590600720),(1596,118207634554904),(1599,599232499111764944048062873734),(1603,1139544861848338604),(1604,15369437304),(1607,11437499272096421175334),(1610,270242369075757094),(1615,1121530462130905270),(1617,1139539362880913579),(1618,1117020816129319062),(1621,120410684416142),(1622,1139547611231699154),(1623,100615448510550),(1627,117659959222411),(1631,130307833036971),(1633,977399329055998120),(1636,1099011912761753775),(1640,968389380350853254),(1642,37783396502000237560561704),(1643,12322906976431257542726),(1644,96217066496016),(1646,8634062630277010899082),(1647,118209245298823),(1648,968374537145409671),(1649,950362337122140307),(1650,136903627686038),(1657,1139547611231781052),(1658,8486321992267675230262),(1659,1139513522210095274),(1660,1657391190574424112),(1661,1657391190574424111),(1664,12765628834750780792858),(1668,76171477315281164491440278),(1671,9150242661980829327447),(1672,891813343278465159),(1676,6752183951195412414550),(1682,968376736503939206),(1684,58639839069350577686372486),(1685,8412710713540292042946),(1688,73146875099735434166681735),(1691,13208386729564038815782),(1694,4125806661722910743014263376384913609589063714),(1695,981899631557959818),(1697,74055635513298410416554126),(1698,9298194954321929101383),(1699,599232500292500697545736077446),(1700,101167351849095),(1702,9187577528183787217046),(1703,133602945056915),(1704,873798944500670602),(1707,7158165463547801387146),(1708,1121523862846480534),(1709,1117025763930816617),(1710,1117021365884239977),(1712,9150404814659709632569),(1713,100615649910926),(1714,13087727702),(1717,465521978879489530049099808910),(1720,76171477310752275358351477),(1722,8412557571359201657000),(1725,133054732320849),(1729,1693419988130259000),(1730,133605830647955),(1732,1094477526137757831),(1733,68915671629080378624761991),(1735,103367622207080622914215958),(1736,136903225057464),(1742,9298280542513306992820),(1744,11437499272096421175318),(1745,1121521114201645228),(1747,100615448510488),(1749,936862535504150679),(1753,98967590600728),(1754,833234658325659677),(1757,9003105611335123452051),(1759,8486430115490425069607),(1762,1089984367172116495),(1763,2434178864865653283477311055216692),(1764,1035926881885814886),(1766,8966144560948835467414),(1771,21475328047),(1772,11437247068317056942099),(1773,16711983320),(1776,124806113878154),(1778,8634098644228005576842),(1780,297140974715023048830978760738),(1781,6863017558368784269427),(1782,123314898185690955624579138),(1783,1914089222441812010),(1784,113811198754843),(1785,13208332681419566997542),(1786,202317119479825),(1789,8966135553199758000274),(1791,1117005962520502327),(1792,549957784193497929607120731413282958934050),(1793,950361788171845811),(1794,1117005969499996217),(1797,932356186828316687),(1798,108203104088588605979025455),(1803,4746623651983399795855580090941575),(1804,981897974504611855),(1810,69521167673662056447795350),(1811,9298276039463033053394),(1815,1040450275608486038),(1817,9335174031210347692199),(1823,8523269561548874596490),(1824,1094495120403906699),(1832,13577366654731286274096),(1834,100954456558823268072218671),(1836,1035947767908229147),(1837,7158178974346951868550),(1839,118209849516210),(1840,2329664114094884505091516547099688827202001722914122252317),(1842,4929207435027467371293703472218306),(1851,8929174493463661822102),(1853,851274341038809102),(1859,986406528176316550),(1861,1116995522328051832),(1865,5132029044302060292531397067882630),(1868,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa43ed837908f5 0x3364044820b07c2 0x35346b5807703e6 0x310c16180470af2) (w 0x217c4b7884881d7 0x2134422819190b6 0x5145348a811aae 0x47c0fa41b1893a)) (q (w 0x3ac2bc81b104ea 0x3ae16382c31886 0x224443d8487111d 0x12f4075411f912a) (w 0x75c0e98c43082a 0x4f4074854d0c02 0x12cc17384ff028a 0x19409c804b095a))) (q (q (w 0x3ae53b8bca81d3 0x24a410985a70a05 0x120c07882c7058a 0x21144a380eb10d2) (w 0x13fc0a2886b10ea 0x6c6256849d05ce 0xfcc24189a10a01 0x12c2d3849d05ce)) (q (w 0x75c12687fe83af 0x29fc28f85f10502 0x12cc27f81430b9e 0x5144a380e90aea) (w 0x148454041d78096 0x38fc097826f068a 0x24a41618c43097a 0xb9c09e814303ae)))) (q (q (q (w 0x5144a3813901d2 0x240c68041d78096 0x12ec36e894f051e 0x80412a82db04ae) (w 0x1ee440588b50886 0x7040eb88a10fd2 0x13bc24e82e704c2 0x4e407481b10aea)) (q (w 0x29520e0c04b00ca 0x74c0b683450a42 0xb1c3d080f31d26 0x4e4173813d0286) (w 0x5144a380e90aea 0x38640f241d78096 0xd1429041eb832e 0x16c2f8812f04de))) (q (q (w 0x50c52a8a7f0a3e 0x3a409c82e709fe 0x75c0258145128e 0x1534357876880b7) (w 0x7ac1618c4300b6 0x80412b89c9129e 0x12b417381c11002 0x19407481b10aea)) (q (w 0x644426405b8096 0x6c4256849d00b6 0x12c032813901d2 0x4e62178d6480b7) (w 0x16c09c80eb128d 0x12b427f814501d2 0x2a046c4404b8096 0x10040e9842719e6))))) (q (q (q (q (w 0xb9c025890701ea 0x340058e3e8097 0x296c004405b8022 0x3ae14d877881d3) (w 0x14d209cc0cd1bb1 0x13e20c8c39f074a 0x4da0bcc18102f2 0x193c3408ddb04b2)) (q (w 0x10e417441378cce 0x6c628b81d90cce 0x70641d84cd1071 0x1c1a0ebccf51045) (w 0x76409b41eb8342 0x76606b8040826f 0xb8c3da41f38212 0xdc1c5422f9166))) (q (q (w 0x15dc461425987b2 0xb6e14084bb04df 0x2c18d836b1c2d 0x149426d852885d3) (w 0xba62b78d4905d2 0x222c450859110f9 0xba2176c4e509be 0xba60f982db0ae6)) (q (w 0x1eba1a2c62b0ecd 0xdae242889703de 0x22d217ec2fd03d1 0x22bc45d88bd1ca2) (w 0x27c4622860886db 0x165c2d383f9068a 0x5e416682490b26 0x220c1e88223099a)))) (q (q (q (w 0x1d9c440884710f6 0x28bc4778055003e 0x7a44f982ed04ae 0x97c0f985730aee) (w 0x19464341798776 0xeec12f8223059a 0x964017838a868b 0xe6407f83db005f)) (q (w 0x182c30483b50a9a 0xb346eb40ff8016 0x1c2c12288d101fe 0xefc3b840ff8122) (w 0x17b445f42598ede 0xf6c2c283d70bee 0xdac1178373005e 0x3fc0ec80f10446))) (q (q (w 0xba40bc82fd0b4e 0x1b74461805505b6 0x15dc048870b04aa 0xeec12f81f30ae6) (w 0x2fc40328746805f 0x1544373406589b6 0x22ec67d833b0e7e 0x22f41a285a700ca)) (q (w 0x221445a87b90882 0xbc3f4885d115e 0x914468805505d2 0x27cc17680910e16) (w 0x97c2b9857703d2 0x1d22017c1f30776 0x15bc16d802f0426 0x19606b827e805f)))))) (q (q (q (q (q (w 0x107a07fc00d1a61 0x43c0ec417988de 0xe2a087c00d0016 0x35c2b385770712) (w 0x5e4017810f098e 0x7ce10585b483b3 0xb6e41b876d0f66 0x7660bc802f03b2)) (q (w 0xa04256864f0751 0x67c25d82cd0ce2 0xbc087801104de 0x43e0ec8ddb02f2) (w 0x37ec05880ad069d 0xe320bcc23515c6 0x8420ecc0ad0152 0x3d43384211827e))) (q (q (w 0x389c59842e9859a 0xa642ed835c868b 0x90c700435d852a 0x177c6c1851b184e) (w 0x19ec1ae855b0b52 0x1c2c39d871b0ab2 0x24407c835506a2 0xf243d3879d0f62)) (q (w 0x3ac2f0436b8b52 0xe263dd853f0b52 0x1de21c5c4670ef1 0x1cac1c5836b08ca) (w 0xdae3dd83890122 0x13241ed84d10ea9 0x83c22c836b093a 0x1de21b5c7bb01d6)))) (q (q (q (w 0xc621c4c0eb0e02 0xf6c59e43198102 0xe5610587708717 0x1fa03ec07d0c51) (w 0x1c9c2e9403d807a 0xbac5ac858d00ff 0x28bc2a782d70a6e 0x13ec122862d04ae)) (q (w 0x2d6403f439f85aa 0xea61418bea80ff 0xe7c2c68dc70b05 0x272416b853705d6) (w 0x9143168257145e 0xe8c16a84fb083a 0x67216bc54f0b56 0xa241d182d706be))) (q (q (w 0x272448e83870b06 0x107412288d104ae 0x153c2d582d509f6 0x6ac2b98876833b) (w 0x53216bc6c10a66 0xfec30f81990042 0x2bd423e80a50702 0x144445882d70b2e)) (q (w 0x1fb4355835b06c2 0x1b4436088a510c2 0x27cc12b8a2f04aa 0xb5427d841d03d2) (w 0x20fc0d2854f0b56 0x1472010c6c70d72 0x841888b9f099a 0x16ac12b8a2f0afe))))) (q (q (q (q (w 0x20fc2a7807f16b2 0x8243f68205026a 0x15dc43b4021914a 0x28cc010832d07ba) (w 0x2d6403f8055043e 0x1fb40ce8201073e 0x91431688a510c2 0x16ac16a84fb083a)) (q (w 0xea441f88b70a9e 0x8641f824511a2 0xabc3ba820b033d 0x414350407f907e) (w 0x6666e285fe829b 0x28a0cecd5104fd 0x19840f140a385e2 0x202c16881c5107a))) (q (q (w 0x253c40581f9033e 0xa5c25d41a584ae 0xf4440541f983f6 0x221430280ec83f7) (w 0x30c06d865101ce 0x186c01e809b03ce 0x18fc360894f0862 0x95c12281a50c72)) (q (w 0xa4c41288bb04aa 0xa0414582970536 0x15bc43a8dc503f6 0x202c0ff88a10fd2) (w 0x15bc6bd87970ee6 0x6840518198807b 0x91431688a1107a 0xa2c41281a503f2)))) (q (q (q (w 0xf445a829b1176 0x26e3cb82811016 0x9143378dc503cd 0x26c1e7814b1016) (w 0x22ec14588250502 0x202c0bd87970536 0x28e15287728137 0x91446883bb0136)) (q (w 0x2344051409b9016 0xb1a051c80b048a 0xfbc0cb8233029a 0x22f40a5804b03c6) (w 0x1ee44da82e3079e 0x1dcc0ff819f059a 0xa6c41288bb021e 0x21d405182810516))) (q (q (w 0x91433787970136 0x15d401ec80b007a 0x28e1d2855e8137 0x356c048870b0d45) (w 0x2fdc1658875008e 0xf40d985750aee 0x19a441240e7820a 0x34a416680d10f2e)) (q (w 0x39c35080a9007a 0xfdc43a40e790be 0x15d42bb80a7115e 0x5dc12181c90c3a) (w 0x12ec1358269039a 0xf445087e90516 0x1a1412a86d10186 0x1e5c4128885048a))))))) (q (q (q (q (q (q (w 0xaa401e8d1101b2 0xae073802b006e 0xdba053c5770079 0x12c23940e788c6) (w 0x58425c40ed835a 0xb0c57c8d751826 0x10b425d414d990e 0x13ec12581cc82f7)) (q (w 0x1e5a0cccb5905ba 0x1dcc10584bb0516 0x224c3988682834b 0xf20e4c09b115e) (w 0x364431b41e38ae2 0x161414082cd0a9a 0xf6c42f84bb033e 0x7e621680910e16))) (q (q (w 0x1c2c0fc8d5b0d45 0x26c05388750122 0xa6c231800083f3 0x22bc28786a283f7) (w 0x90e05388750136 0x6ac4498373183d 0x11bc44283310e62 0x29c43a885f1146)) (q (w 0x15c445a809b115e 0xd9c0e4424b807a 0x13242f88947095a 0x63c2b888b50496) (w 0x5ec14082431176 0x7e401e885f1146 0x95436080910e16 0x35ea01ec0a710ea)))) (q (q (q (w 0xdb201ec03d014e 0x244385803d085a 0x16ec27d409b8136 0x6641788727149e) (w 0xf445e88a10fd2 0x3672053c0910e76 0x20f4286802b1ab2 0xa5c053809d0b06)) (q (w 0x24438582810526 0x22f42a781a5104a 0x1ee2015c5d5007a 0x26c3cb802b15de) (w 0x2440f18695116a 0x1262015c03d117a 0x15f41c9403d895a 0x26e12b88ef1a6e))) (q (q (w 0x160a053c56f0f11 0x2d8c2a6817b84de 0xcec04885a70e16 0x1e24287846d08b2) (w 0x11bc3cc87870f22 0x153c0bd418f8f26 0x1e6c048870b0a1e 0x1e4c3ca8789031e)) (q (w 0x1e242b9846f0f32 0x33ec02a40a7814e 0x1534048870b0ae2 0x16cc1ee417b8f32) (w 0x1e6c16e833b099e 0x1e143bd82cd0c1a 0xbe4100850f0f1e 0x30f414c824511a2))))) (q (q (q (q (w 0x5ec2b880550402 0x24237879908b2 0x11b473280a70776 0x29c1dd87910f0e) (w 0x16a419d417b8f26 0x1e440158b270f36 0x11640bd87990f0e 0x11bc3c9846908da)) (q (w 0xa1c6f6417b8ada 0xf2411d85dd093e 0x16428c819b19aa 0x1c2c2a781fd0e56) (w 0x16612b8a2f0122 0x153436183830c19 0xf84040847b0326 0x63e1bc87530402))) (q (q (w 0x42463c8dcd0275 0x251c0c7878d08ee 0x5ec2ba877f0f2a 0x11b43c88787014e) (w 0xecc3c0418f88de 0x666237879900ae 0x83c140805b0c8d 0x1f3c3be81990056)) (q (w 0x11b422c86870216 0x1e643c8878714ee 0x1dfc05383bb08de 0xf7c02f405b82f6) (w 0x146414a8299093e 0x8041078351070e 0x1124554405f8a9e 0x3d45d38be50df2)))) (q (q (q (w 0x15c11a84010efa 0x1643c0805f0056 0x63c3cd805b0f1a 0x1e143bd85750efe) (w 0x1e6423484590f1e 0x1e1c53b839d08de 0x5ec3ca80a70f22 0x101c4b3405789de)) (q (w 0x13ec2d385a90056 0x1a1c3c1846f0f32 0x18b423687910f0e 0x5ec3ca8057048a) (w 0x16602b878305aa 0x11bc09d840712f5 0x1a34204405b88da 0x17c169877880bf))) (q (q (w 0x5ec02b87830f2a 0x1643cd805b01e2 0x280202cc7910f0e 0x8043bc82d301f6) (w 0x15c3c185750efe 0x5ec3ca80590f1a 0xfb40da802a80af 0xcbc07783510e76)) (q (w 0x1662a784a305c6 0x1c2c02dcdf50ea5 0x1e6428780a70122 0x15e02b879308de) (w 0x34a202fc51519ad 0x2c4cb8105087e 0x95436082e0814f 0x2674077c78907c2)))))) (q (q (q (q (q (w 0x82c0538c7900ae 0x17a085c7870ea6 0xca43ca813b87c2 0x15dc22a85710f12) (w 0x31e408581090f1a 0x1e1c3a9820b014e 0x15943c440a780ae 0x1e0422a82010692)) (q (w 0x42e02b8bd90f26 0x114c0bdc2810499 0x1df4053877f0216 0x17e2085cc790202) (w 0xcc68c808f181a 0xe5c3c9418f885e 0x804006808f181a 0x63c3c080770efe))) (q (q (w 0x29c63c810b0242 0xcc3be418f80ae 0x15c0858121031e 0x3ba019c75318f2) (w 0x3be082811d010e 0x1e32085c2010c5d 0xd043cd83790a92 0x63e1f0808106e2)) (q (w 0x1e242b9855d0f25 0x1a40db8795031e 0x34943c0810b032e 0x2c082875301de) (w 0x29c3bf82010066 0x7cc3bc403380ae 0xce01987830ea6 0x15e09b85e51351)))) (q (q (q (w 0x1d4a053c4d90ea5 0xb5405f40ef8416 0x1b840898008817f 0xaec015410b8aee) (w 0x666633802a831f 0xaa0cdc4ad092d 0x12b44ae41a58b4a 0x132c2c781a4836b)) (q (w 0x11bc31441b787da 0xaa0e4c30d062a 0x168401541e39262 0x7f61f083a683f3) (w 0x14d439b85f50669 0x90e1bc8257145e 0x92e1f985a90669 0x5fc10f828300a5))) (q (q (w 0xc601887d280a7 0x36fa0bfc0c30451 0xaa137c0fd0102 0x8c40154287880e) (w 0xa962cf802a8463 0xaa157c5a30055 0x245401542bb89aa 0xb762cc802a85af)) (q (w 0x105211ec5890479 0x170401542e18b12 0xcb6201802a8623 0x105a197c5890825) (w 0x1034015433b8b12 0xd26205802a8683 0xaa1a8c59b0055 0x8e40154235846a))))) (q (q (q (q (w 0x8de11b802a8473 0xaa1adc5891541 0x1d2c015435f95b6 0xd9e5ab802a86c3) (w 0xaa1b6caa90055 0x2c04015436f8bc6 0xe0627a802a86e3 0xaa1c1c8c10055)) (q (w 0x16245db43878b16 0xe7e2c48bfc873b 0xaa1d1c7df0055 0x162423843a5974a) (w 0xea6636802a874f 0x2f7a1dac58918fd 0x10e401543c98b12 0xf7e620802a87bb))) (q (q (w 0xaa1fac58917ed 0x2b0401543f79876 0xfee4cf802a87f3 0xaa201ccc90055) (w 0x44c0154115822a 0x101e2c48d708227 0xaa205cb030055 0x2f4c015440d920e)) (q (w 0x10562c48d428827 0x174220bcb950055 0x1624609441f8b12 0x10e6472802a885b) (w 0xaa221cb8b0055 0x1724015444b9b9a 0x11966dd802a889f 0xaa233c6670055)))) (q (q (q (w 0x145c01544698c9e 0x11ce6fd802a88e3 0xaa120c5890481 0x16245fc44779a12) (w 0xf0e2c483c288f7 0xaa11fc589047d 0x38cc015447d9cca 0x127e720802a88ff)) (q (w 0xaa259c58916c1 0x16241e943f187e2 0x12e62c48e7687a7 0x351a260c58913e9) (w 0x189401544cb8b12 0x13562c4869c89a3 0xaa26ccd850055 0x23ec01540098012))) (q (q (w 0x3d607a802a89eb 0xaa01fc03f0055 0x114015407b80f6 0xcf619e802a808b) (w 0xaa04ac0950055 0x2acc01544f98b72 0x14262c48b4e8a07 0x103a248c5890921)) (q (w 0x1bc4015440f8b12 0x146e656802a8a2f 0xaa1f3c3e70055 0x162462444818902) (w 0x147e465802a8a3b 0xaa290c5890b8d 0x1624308425f84be 0x109e213802a8a4b)))))))) (q (q (q (q (q (q (q (w 0xaa1a7c34f0055 0x16245d74435886a 0x14be2c48c0a8a53 0xaa200c4010055) (w 0xf540154347868e 0x3a6074802a87ab 0xaa15ac2b50055 0x19e401545338d02)) (q (w 0x14de336802a8a6b 0xaa29fc63b0055 0x162417e42e985d2 0xbb62c482ec85fb) (w 0xaa07fc58901fd 0x2b4c0154137826e 0x2ce2c480b28a93 0xaa1a2c3450055))) (q (q (w 0x5e401541b18362 0x15666a7802a82f3 0x532076c58901d9 0x15c015414d8b12) (w 0xae085802a80af 0x27a085c20b0975 0x27e40d87d91116 0x7342e2837903c1)) (q (w 0x1b7404f806b030e 0x13fc53b406b84aa 0x1ac227865d0292 0xfb4297846f0c8e) (w 0xe40b1859d14ce 0x2c154814b02d2 0x1b840788011001a 0x337c08485710aee)))) (q (q (q (w 0x8ec46484ba80d7 0x7d416084030b4e 0x191c01d8049031a 0x1164237846d088e) (w 0x8340ca403b8022 0x191c1f584ff001e 0xd0c01682a3194a 0xec22a833d0992)) (q (w 0xb84004844f0cba 0x15d4370800d16d2 0x1ac66f81090aee 0x2322016c08901b2) (w 0x130c32384bb0002 0xb45988aeb08b2 0x261c0a6402d81b2 0x338402582bd0582))) (q (q (w 0x36466f802d06da 0xa9a016c06b0ae2 0x62c2148cc30bd6 0x338412982c1083e) (w 0x15d466f827d06da 0xb404480d900d6 0x844128847a8077 0x2da4170409f83ea)) (q (w 0xf0c1dc8552829b 0x116426184c70c8e 0x15a40a68b3115d6 0x3404f81ad00e6) (w 0x2c2bb839b0aea 0x36401d806b0ae2 0x337c084802d0112 0x1da402c875480d7))))) (q (q (q (q (w 0x78410587750eee 0x2da425d81cd1372 0x1da202cc647068a 0x26e40f08cd70416) (w 0x95436084bb039a 0xa2c286836480e7 0x1cc38582810be2 0xe2c22a83290122)) (q (w 0x1ac004805908de 0x364019802d0076 0x4242b885770dc2 0xde432b402d99be) (w 0x128c24482548077 0xfb4031818680b3 0x1f4c1bc80f1034a 0x15dc2b886a91326))) (q (q (w 0x414016812f0262 0x19a461c40638202 0x15dc26580db18f2 0x41416680630212) (w 0xb0c2ba802d0202 0xb40808217025e 0x19a463c4063820a 0xc3416182cd19a2)) (q (w 0x4146268c3900c6 0x8a2035c02d0202 0x1ce0618c790516 0x30e4035821319a2) (w 0x4046268063061a 0xea035c105005a 0x95c11486dd145e 0x30c63c828b04aa)))) (q (q (q (w 0x65c1608999034a 0x264c3e980f100d6 0x4c42bb85710d52 0x313461c8063061a) (w 0x18e0168101020a 0x149c26685750d25 0x18c1bc8529032e 0xb42bb87d304c2)) (q (w 0x1f6c5b2852880d7 0x984031802d00d6 0x4bc039899880d7 0xc3409640738426) (w 0x1ac03982cb034a 0x1ae016813100c6 0xb403585710d51 0x10ac12e80c080d7))) (q (q (w 0x177a039c451016a 0x338c668409f8b52 0x2d6069812103e2 0x1ae016806300d6) (w 0x2d601680630169 0x8e41fb834900e5 0x31343e2407381a6 0x53616681cc8183)) (q (w 0xb403580b50181 0x5cc301802a80d7 0x2140168287140e 0xb1c165870f07ea) (w 0xae031806b0366 0xb1c165808502e5 0x18c035870f0366 0x12040ef402d805a)))))) (q (q (q (q (q (w 0x197437080150316 0x30c41fa80170aee 0x265c04282cd0056 0xb1c01682e70e1e) (w 0x56031806b0366 0x128c16c8377056d 0x2654095402b81f6 0x37ba016ccdf1332)) (q (w 0x20e2031c257099a 0x34da035c83b0666 0x9ec2c140b58a1e 0x4fc1e041638b0a) (w 0x20e4706881082e7 0x1c8c20c418d9076 0x83610f843c832b 0x209c22c8647041d))) (q (q (w 0x20a43238000841f 0x130c22c8827041e 0x82c05b400188de 0x208a05bc0910d2a) (w 0x65c02881630722 0x11ec30f854d0ac2 0x1b409a80970c1a 0xa4c07182cd05be)) (q (w 0x5d410584bb033e 0x12d427f8bf51866 0x207405b85d514fe 0x205440f88130f86) (w 0xa4048870b0c6a 0x1e0406387a31832 0x206c12a86d1182e 0x146000853d08b2)))) (q (q (q (w 0xa5c070806d0221 0xb4c07d879f185a 0x1f0c40e80511022 0x24432086951026) (w 0x31c3d18c190052 0x9543688c170f02 0x429e84591036 0x7ec3c040298eba)) (q (w 0x12b4000853d104e 0x82c17c40518052 0xf4c30682cd0eba 0x205440f805114fe) (w 0x24434a8029095a 0x82c0f740018002 0xa641487a30eba 0x25ac07c40018002))) (q (q (w 0xa92036cc1700a3 0x1fc159409787da 0x2de14682f680ff 0x286a063c4950c1d) (w 0x22443db883b01f6 0x38e145879281c3 0x446134815d04cd 0x66426c80ab0895)) (q (w 0x36d433b40ab8752 0x12b43d1882906c2 0xd7c24b8a71093a 0x169c14388150886) (w 0x44e40f86c90226 0x207c0558287140d 0x1f145898112826b 0x29c42358115008a))))) (q (q (q (q (w 0x66411c8287102a 0x2aa022c81f0156 0xd82055c81f0212 0xa1c1c08045095a) (w 0x1b22022c1350156 0x29e41a1834b08fa 0xa1c40f881508ae 0x1f12055c0d9008a)) (q (w 0x125c03380ab0206 0x34ac033c28709ea 0x1f12055c815103e 0xe340ec8103820e) (w 0x1141438b670d92 0x44e0558549022a 0x151407480a90205 0x152408985050d92))) (q (q (w 0x19c05581150706 0x4141fa4045808a 0x2a61688d3c80cf 0xf42055c29b07a1) (w 0x13c412a40e98516 0x44e5a582448207 0x223208ac21b149d 0x12b44b4406d80da)) (q (w 0x117c1ae8d82826b 0x153c031415d88b6 0x127439b886e82eb 0x15c444f89690aee) (w 0x90c2bb886e8333 0x13341f981990fe6 0x15d444f87d71b92 0x5040a38571002a)))) (q (q (q (w 0x13b4205888d028a 0x30c036419989ce 0xd6c01784591522 0x90c10988a710de) (w 0x372426683bf0496 0xfcc3f984e9064a 0x1f5c07c871b111a 0x102c0a08147028a)) (q (w 0x1eca036c4e709da 0x15cc43787370946 0xfcc3f9819900da 0x51c0a287d7111a) (w 0x139c276840b0282 0x229c203815c80db 0x25f44e4845906b6 0x7a412b82ad11a6))) (q (q (w 0x15b44378dc901f2 0xc94036889f0ade 0x21443ee84e909ba 0x5143eb87f3111a) (w 0x13b42058141028e 0x154c1ad406d89ce 0x13a41928323114e 0x1ecc25182e306aa)) (q (w 0x51c0a087f300da 0x13b4205888d028a 0xa6c644406d89ce 0xb343c881cd0502) (w 0x13ac276806d0c12 0xb4c06388aa80db 0x13b418f82cd05aa 0x139c1d140c789d6))))))) (q (q (q (q (q (q (w 0x44a0aec32509da 0x7fc63a41138502 0x6660a28141028e 0x3582036c06d05b5) (w 0x5040a38281138a 0x5344c341d9828a 0x84606381cc841f 0x1e4210dc06d03b2)) (q (w 0x83c45542298e02 0x3e446981d90452 0x5740368183114e 0x5040a381450fae) (w 0x83e10d883682bb 0x5402a819902a1 0x229c40f820f0437 0x1b60ae806d0306))) (q (q (w 0x229c1468211106d 0x1bcc453821b0de6 0x35240308a2882bb 0xbbc15382330e9e) (w 0x42409a8919078a 0x214c0a28141028e 0x207c16d86f300da 0xb8c3d9415d82ba)) (q (w 0x60e09a87f3039a 0x514036826103b2 0x1b20ecc141028e 0x5140a081470306) (w 0xc945a8832e8307 0x139c276840b140e 0x1fcc0cc81ee841f 0x51c0a28141026a)))) (q (q (q (w 0x227a0ccc06d0f66 0x66402a8571022a 0x1ecc171820f093a 0x4d43f981830502) (w 0x51c0a2815d00da 0x1b60ec881f0282 0x1b441b80c7033d 0x1b41058c7480db)) (q (w 0x1b60a281470282 0x3fa063c0f11231 0x37426040ff81ba 0x97c26a833a826b) (w 0x1440b841418776 0x51614d81cc80a3 0x8f20a3c94b0991 0x14a452581bb0286))) (q (q (w 0xff44aa814682bb 0xe620a3c06d061a 0xbd20c1c3d90e12 0x15cc06281998c8e) (w 0x15dc210842507d2 0x766036830d12aa 0xfec29986270901 0xb841d684b70332)) (q (w 0x108c1ec81470d92 0x132408e85730aee 0x2b41868449089a 0x60a08ec06d03b2) (w 0x51e1ec84c90916 0xdc0a3845900a1 0x14f4567800b0116 0x7641f680c3023a))))) (q (q (q (q (w 0x19c410e40378ade 0x12b412f80518aee 0x13242118b5d065e 0xdc06d80ad0776) (w 0xe3c2b389ec823b 0x15cc05e8dab00da 0x2b4186811d186e 0x2f601b80db01ae)) (q (w 0xcec1b782e90439 0x343c0a08670823b 0x1b4416681711702 0x51e1f68255043a) (w 0xc340a3811d13d9 0x10c0a08cae823b 0x17ba0a0c0db015a 0x1084212811d039e))) (q (q (w 0xc344aa80550402 0x5042b7857700da 0x35c06d80bd0232 0xde05680c3006e) (w 0x22056c28104ed 0x9bc62540bd85c2 0xc9a08ec393048a 0x1b44a3414180da)) (q (w 0x60e0368b3a828f 0x620ccc06d14fd 0x1b4007401980da 0x7660368b62801f) (w 0x295a107c06d08d5 0x1b41c3421180da 0x8760368d748437 0x29a2114c06d1b15)))) (q (q (q (w 0x1b4225423380da 0x90e036868a8477 0xfa125c06d08f9 0x1b425e403f80da) (w 0x526036814884a3 0x15a12ec06d0c41 0x10746f4405780da 0x13ec08a81cd033e)) (q (w 0xa7411483ce80db 0x68429341158286 0x8a6183830300aa 0xdc71742679056) (w 0x14c5f6427b96ce 0x2162029c2d517d6 0xc0408142978ade 0x37c40c342a3860a))) (q (q (w 0x13f2154c3050606 0xc1c18081550cfe 0xb6e0e2865a856f 0x71c16fc0810ec1) (w 0x15cc4218257126a 0xc0c18082b710aa 0x15bc42142b78ff2 0x1b7406182a885c3)) (q (w 0xc1418082550206 0xc7e2bb82b685eb 0xc8e0d583e10ec1 0x15c40af4325926a) (w 0x28bc27b81ab0af6 0x3e412b8a5f126a 0xadc18383030602 0x15d418f884310aa)))))) (q (q (q (q (q (w 0x69c2cb42b7856e 0xc7e1918842834f 0x2bd2191c0fb0f4d 0x12b443282e90192) (w 0x204c1838303093a 0x313a064c859056e 0x20ac3d381a105a6 0x43642c80f1021a)) (q (w 0x1264034850304cd 0x204c0648201021a 0x15b442c87f9056e 0x20ac11a848e8193) (w 0x216415b88130452 0x3262ba80c90ada 0x1bd43608577063d 0xc1c18183011666))) (q (q (w 0xd9c2a6815e821b 0xc0c57a8865095a 0x20a0afc859060e 0x144c0ad86550c66) (w 0xc1c18084f709fa 0xf8415b80050006 0x297c36081ab038e 0x210c0af86ff0e06)) (q (w 0xc0408688610aee 0x32442a81dd0606 0xc9412b40058ae2 0x15bc42183030602) (w 0x149c0cb8a3e8107 0xc1c1818267046a 0x216400282b71026 0x12bc10840058106)))) (q (q (q (w 0x219438981aa8107 0x11bc59e813707b6 0x2418383030602 0x216412f80050776) (w 0x147a064c2b71026 0x4cc0c382cd01e2 0x1c1438188d10dba 0x368c025886515ea)) (q (w 0x141c3fc84130502 0x3240bc86c90dc2 0xc14183830310b2 0xadc40980051096) (w 0x43616681128193 0x4fc09e847f05dd 0x10340868b3f04ee 0x8d400281790a8e))) (q (q (w 0x15c43fc82010ada 0x43615b88130192 0xadc40982351cbd 0x9cc6724113821a) (w 0x15c42b689c30072 0x44c14f810d0192 0x9fa01cc2b71026 0x8d4086803901b6)) (q (w 0xd3a01cc2b71026 0x7a406189a707c6 0xc1418183010206 0x1442582b71026) (w 0x215415d88588193 0x23bc5178b3315ea 0x11dc07881870db6 0xc1c1818301069e))))) (q (q (q (q (w 0xadc4098235060a 0x212c432803910c2 0xb340a2410d800a 0x43406e84350f0a) (w 0xadc40980c9108e 0x204a064c03910c2 0x211a06ec2b701b6 0xc1418080dd0206)) (q (w 0x141c1b640dd8186 0x52417380f4821b 0x43429b847105fe 0x9e40c280c902da) (w 0x204c06e836d046a 0x1164222410d856e 0x143c37a88e70d82 0x2408688551666))) (q (q (w 0x1418383030602 0xdb40a5803910c2 0x8d406e82790502 0xe61dd82b71026) (w 0x103407a804b1bc1 0x1401c81790c96 0x8d413c81850192 0xadc40980dd06da)) (q (w 0xe615b881304be 0xe417a8267052d 0x210c42380051096 0x21e04388428193) (w 0x1c0c36e80c7030d 0x68417f853b010e 0xc0c17088590a6a 0xe44158305060e)))) (q (q (q (w 0x43c06480051096 0x21e42182b71026 0x1b743d382d30d1d 0x36c38782a901e2) (w 0x1442580391056 0xadc40980c91086 0x37604387f9018f 0xbfa07ac5710a69)) (q (w 0x21c3fc80f501ba 0x210c15b8813021e 0xe413340878192 0x31e0638843052e) (w 0xbfc11b83471521 0x204c06d808d0116 0x31c0648843056e 0x61c4cd8b328117))) (q (q (w 0x24642b980f110aa 0xc1418383030602 0x1442582b71026 0x21c43080c91086) (w 0xc8c42540878116 0xe601c882b000a 0xe40c383250db5 0x212c18283030602)) (q (w 0x69a002c087000a 0xe60028305060e 0xc04043c515038d 0x1e12045c2df0606) (w 0x1b44013824d01ca 0xc1418082a304aa 0x1e1414d824c811b 0x211c13d846f10c2))))))))) (q (q (q (q (q (q (q (q (w 0x1fe40458843011a 0x13f406d890c8117 0xe407c821314be 0x22c42a83070602) (w 0x2182046c2b71026 0x11642eb850d0bd6 0x169c52f8027118a 0x95419a80f90da2)) (q (w 0x1418283070602 0x234423808b10aa 0x89416881cc804f 0x176432986630c8a) (w 0x13f4462817d02b6 0xcd407c824714be 0x213c18383010072 0xc1400380030f96))) (q (q (w 0x1401381dd056e 0x9a001c86110aa 0x15d400140078aea 0x11bc1e64003804e) (w 0x143413f85eb0186 0x297c27e88c50296 0x3e436882130b4e 0x215412a8039066a)) (q (w 0xc141838301000e 0xadc4098003000a 0x45426d82428007 0x1e30084c8800b) (w 0x932013c4db001d 0x37d43af40399c0a 0x34420a408b8a1e 0x9e08a8026811b)))) (q (q (q (w 0x1f82063c36f0a2d 0x32609181291be6 0x3e007821d19ed 0xda206eca0b04d9) (w 0x39607d879f11f2 0xa9a07ac28b0f3d 0x27c2086c3fb082e 0xc4c241138006)) (q (w 0x4a60018312822b 0x185a099c0030c25 0xc63541458006 0xe0018e608293) (w 0x2d720afc0910d29 0xdc24d40bd817a 0x41e1c78107022e 0xbe208bc2d90761))) (q (q (w 0x4520b6c01d03fe 0x2e744dd41158266 0x7fc113417d878e 0x69e14081cc830f) (w 0x1c2c0c082cf0809 0x24426784bb033e 0x71e0e7827c8303 0x8463cd829b117d)) (q (w 0x237433985a7012d 0x8961be8c08812f 0x16dc05c82190c99 0x4a432282cf052a) (w 0x2e60ad8653028a 0x1462094c1330c35 0x15b40df41458a9e 0xb8c0b642198aea))))) (q (q (q (q (w 0x1a54352804b1286 0x8642ba80550122 0x15d42b681ba82db 0x15d40dd416d82da) (w 0x142a113c56d0286 0x6ec09e816f0a56 0xc54098856d0aea 0x5be0b6812d0612)) (q (w 0x3c4306849d00b9 0x292c36e837903a2 0x15d412a87d30376 0x15b43548cbf0ae6) (w 0x1f6c0b7851b047a 0x4b418b830d0262 0x30bc113821902da 0x864096830b061a))) (q (q (w 0x57428c899282df 0x250c354854f0fa6 0x337428c87da82bb 0x153c0ae81a50582) (w 0x15b42ba87d30d52 0x5b40b789430ae6 0xc3409881970432 0x55406e415d825a)) (q (w 0x37607c89370176 0x15dc35481450fa5 0x1f6c06e80550ae2 0x28742ef41459482) (w 0x169c048850f0e56 0x219c28d8863054a 0x69410982c1028a 0x57434984270f8a)))) (q (q (q (w 0x4b4098830d032e 0x5b62b78030828b 0x5b4354809b00c5 0x1a4c02a81550176) (w 0x26e0ba86a880c7 0x5140ae819700c5 0x1f4c0c3876280c7 0x253c4a1809b0ade)) (q (w 0x2054025869304ae 0x5740a2805500c6 0x48204dc197025a 0x1f6c26280c30346) (w 0x52c03b8c2f1aca 0x1f4c10085cd03ca 0x205404d81bb0ade 0x95c368894f00c6))) (q (q (w 0xc340cb805504aa 0x1a4c0a2812d0616 0x6d4426406382ba 0x5d4293886706f2) (w 0x15dc35487d3099a 0x65c0a280630ae2 0x18e0ae8693025a 0xde430684ad1099)) (q (w 0x13340ba852710ce 0x1f4c0ae8693032e 0xc5c65f86a90aee 0x15c40de81d1025a) (w 0xb4c24a409b80c6 0x18b443382b30c1a 0x84c18a824505d6 0x74404d830d034a)))))) (q (q (q (q (q (w 0x65c2b881bd197e 0x1f2409683170262 0x16c43ed409b80c6 0x219c30681b5092a) (w 0x4c40d2821305d6 0x2ee3e4830d062a 0x5166f582811211 0x87c14280f101b9)) (q (w 0x24434a81450f8a 0x4f40e889c30176 0x6fc0dc85410286 0x18c3e4809b00aa) (w 0x574349812d032e 0x6d408b894280c7 0x65c52080f10d4a 0xc2c1868c2f0f92))) (q (q (w 0xcc4043409b825a 0x96c12982ae810f 0x1e652080788177 0xc5c21785530949) (w 0x45e1b587bc81bb 0x152010c021117d 0x5160fb813d83ea 0x9aa03cc079147d)) (q (w 0x15841b3415d8516 0x180c2fe88b882db 0x5be166849d0b4e 0x8e01180250665) (w 0x19a2012c1ad00a9 0x84c0db417585aa 0x68e0aa855704da 0xbf20d2c2d1051d)))) (q (q (q (w 0x14a0d6c5a70426 0x7a449f80910d2a 0x1b20dbc1a900a7 0x2044411806d85aa) (w 0x4420dcc81d0f86 0x8040f341118b7e 0x13842718582837f 0xb3c104811083eb)) (q (w 0xb4c0ef421985a2 0x86405b42278f46 0x8a609185cc8433 0x1eea010c28d0041) (w 0xecc10c42478b6a 0x208410f8151051a 0x24434a88990fc2 0x28a10cc0f9126e))) (q (q (w 0xbc467c85870396 0x1e4c28782950532 0x28e14d878f0ef6 0x6460c885510b01) (w 0x1552129c3af142d 0x17ea12dc6230e4e 0x92a133c4e509c6 0xbea125c28714de)) (q (w 0x8b2139c2890412 0x83c09b422d853a 0xa7c259416d82da 0x146c2b886c8841f) (w 0x9ee31885ea84ef 0x86e14383110436 0x22e2142ca8909ed 0x22ca029c89d00a6))))) (q (q (q (q (w 0xfb45c3428985d6 0x31631480c5051f 0xfb450b84a10c0d 0xa562c985970b4e) (w 0x21da14bc1a10f6d 0x169c280429994ca 0x37fc14c8a128547 0x10da152c87110ee)) (q (w 0xaa64388877148a 0xabe1fd8e030a35 0x1da2159c3890f75 0xae3bb87550056) (w 0x1e5215bc3e10b5d 0x225a073c8b701ce 0x1ddc43c8d450276 0x5860b080548277))) (q (q (w 0x1520b4c16900a9 0x77404740898112 0x6ee0ee81ba811f 0x1520d9c1b300a9) (w 0x21402a416b82d6 0x7c60f88054810b 0x15e20f6c1ed00a9 0x1b8402a42bb83ba)) (q (w 0xb7e0ee875885b3 0x2a42170c1dd0769 0xfd402a42e983ba 0xbfe0ee8ba285eb) (w 0x152180cd1100a9 0x355c02a418b8316 0xc160ee84648607 0x17e211fc1dd047d)))) (q (q (q (w 0x774749430783ba 0xc564cb80548627 0x292a01fc03f00a9 0x77406a431783ba) (w 0x3ce0ee80f281ab 0x15218fc1dd07dd 0x11e402a43238866 0xad60ee82b4864b)) (q (w 0x1520eec1dd0a7d 0x85c02a40ed81da 0xb60168054842f 0x15200ac01500a9) (w 0x83c02a406780ce 0x9de13b8054841f 0xc6202ac0ff00a9 0xb3c12d40ff87c2))) (q (q (w 0x7343958209040a 0x546146809102a2 0x73212dc3b30925 0xae43af43198ce2) (w 0x1eea15cc839105e 0xc9e04886950f3e 0x96c41f82610c8e 0x17bc513863084b7)) (q (w 0x86c004432f8be2 0x33c0a4416d82da 0x1c1c1368139024a 0x13c16d413982aa) (w 0x1f1c41c83970e0e 0x4e43f08d3c809f 0x924027821f05a2 0x8041118273049a))))))) (q (q (q (q (q (q (w 0x1a1433780910d2a 0x4e607c871b048a 0x86e27284df0b25 0x13a124c28b0f05) (w 0x80411182730506 0x24434a8835049a 0xcba027c2450cde 0x4e4140853d08de)) (q (w 0x86c2ea8261049a 0x13c10f80f90e36 0x124c2f9852d0ade 0x5ec234413984b6) (w 0xc4404a86150332 0x96c13084930272 0x96e5bc879a8273 0x6a424980910d2a))) (q (q (w 0x4e42968493009e 0x1e6c3388668809f 0x13e2b6804e8273 0xb3c0bb81230221) (w 0x73425d8c8f05a2 0x1c6c10d82450d0a 0x160a088c21f01f2 0x2f5419a41778402)) (q (w 0x20cc12683f30502 0x9b60a384c88353 0x88c13982830151 0xd4c25d40a9849a) (w 0xc7404142498492 0x86610c88b08107 0x28410282cf0251 0x12ec0e6812302b2)))) (q (q (q (w 0x9143428c8f1b42 0x3e438d821f0436 0x286048869504e6 0x3d43db4123844a) (w 0x38c08840f58f2a 0xa5407a84cd01c7 0x1c6c0488695095a 0x92410f804f01f2)) (q (w 0x22cc2de876e81eb 0xaa401081228223 0x13342cb81e90dfa 0x87c02780f90e36) (w 0x89414580a08247 0x7a437e88790f36 0x3e438d84cd0b2e 0x3bc04e4129843e))) (q (q (w 0x14c088812902ea 0x92402780f50c7a 0x4a6237827a81eb 0x9ee02789eb01c1) (w 0x11bc197828101c1 0x32c3ca40e1809e 0x9ec070853d098a 0x98443988ad1122)) (q (w 0x1c6c10f82550da2 0xce2070c04f01f2 0x2840ac8359044a 0xa3405a8b33078e) (w 0x192432c87230832 0x7a437e8a5f0c36 0x24434a82730436 0x3e438d84cd0b2e))))) (q (q (q (q (w 0x56616882cf043e 0x4943ec8e990fa1 0x2dc03f83b684f7 0x91431680910d2a) (w 0x47c292407f843e 0x1fc0ac842f077e 0x297c130821904f6 0x7a437e80f90e36)) (q (w 0x28203fc21f009e 0x14941df82250d2e 0xfb42d381290a7a 0x98426685970b26) (w 0x7a437e80f90e36 0x1fc07180a1843e 0x92431e85f301c2 0x86203fc04f01ea))) (q (q (w 0x44205bc2610246 0x18f402980b70142 0x924027807f01ea 0x197c1f0825880a7) (w 0x8840ca407f87fe 0x71401181130c92 0x375c14181bf0b9a 0x9340aa850f0a26)) (q (w 0x20e40e0818d1076 0x1a5413087c7106a 0x297c122866f0122 0x14c02780f90e36) (w 0x2de402787948047 0x28602980910d2a 0x5540f582f1191d 0x26cc05bc21f070a)))) (q (q (q (w 0x8c10f80a1070a 0x14c12286850cde 0xf6441740238be6 0xdcc1de83db00ee) (w 0x2bd430c81bf0652 0x20ec4208155141a 0x24438588390382 0x3e452f82450cde)) (q (w 0x14c02781e90dfa 0x2dc14440e18046 0x384050821f0342 0x19bc34280530046) (w 0x14e2048023848a 0x1e0a050c1250451 0x14c048869516f2 0x386100867c816f))) (q (q (w 0x86c04886950151 0x28407c871b043e 0x1822054c2450cde 0x153409980a50546) (w 0x186c0b18153009a 0x9cc48485cd1222 0x24438586950402 0x28407c871b0436)) (q (w 0x8340d082450cde 0xe1416882cf059a 0x384026c3b3043e 0x296048869504c2) (w 0x2942ea804d0151 0x14c01184ef0be6 0x22e2011c0b7009e 0x1c6c10f821b036e)))))) (q (q (q (q (q (w 0xbac12d404d81f2 0x87c011804d0342 0x14c0488695016e 0x134c1574023809e) (w 0x8c027826107f6 0xf842988192809b 0x14e0c386af0102 0x1ec43ce850f02a1)) (q (w 0x7343cf83271366 0x102404886950c8e 0x98401185f30492 0x13420486c8814b) (w 0xc62052c04f014a 0x8602780a50042 0x99c3ca877b00d9 0x24439d82d502ea))) (q (q (w 0x294054c2490272 0x8c01085d5009e 0x2961d988628043 0x2de010826101ed) (w 0x119c071c2cd0445 0x3d602b8475028e 0x98402680950d92 0x13c01080b70046)) (q (w 0x8c2ea80a88043 0x86010804f016e 0x1212011ca15055d 0x1c6c12a86dd0562) (w 0xfcc0f486fd01f2 0x22e41ca809c809b 0x20e1908082809f 0x2563af866b0215)))) (q (q (q (w 0x11bc1d3825d04d9 0xb8204ec5d501ba 0x36c48c82e9015e 0x1f6c6c786a68153) (w 0x30c06b80d11b4e 0x9342da80ea815f 0x91a05bc0950402 0x2dc41f40eb8402)) (q (w 0x3ac05b863c8223 0x69205bc63d0222 0x88c126866f059e 0x1e8a075c201048a) (w 0xd040f141118d22 0x4bc0fc4113846e 0x43c08381130262 0x60a089c31107ce))) (q (q (w 0x146c1d1803714b2 0x48e188836f0d92 0x442089c1130ae6 0x1aa2088c63d0042) (w 0x6fc0d08077011a 0x37ac0a58b5f0b9a 0x43c083824d0502 0x914337811102e6)) (q (w 0x10a092c0b70c7a 0xaac03b82fd0152 0x2d7c2e681bf0b4e 0x88c1408deb0296) (w 0x4440b9810f049a 0x2dc31e82450cde 0x2eec6b140a9824a 0x934218828100ee))))) (q (q (q (q (w 0x49610080d1048a 0x44601081111021 0x62406d81a90085 0x37ac11f82e1020e) (w 0x70414081251452 0x15bc31e882d049a 0x43e05b8111021e 0x5cc087856f0151)) (q (w 0x2a602880b70222 0x44405b811300a1 0x3aa028c0a90ade 0x142054c2d3052e) (w 0x3a1c01640518ae6 0x5ac26580db0956 0x14402a80db0792 0x144344882e805b))) (q (q (w 0xa9c0de818a816f 0x2dc075410f9502 0x21b43e8882f0042 0x89c40840b780a2) (w 0x12ac01640eb8042 0x19ac15c411180a2 0x1e22089c051107e 0x16a092c87703f6)) (q (w 0x91a02dc50f03f6 0x16c09241299192 0x1f34077405b895a 0x1a543388117033e) (w 0x7ec3c941258122 0x4a409284ad00b6 0x44c048870b0086 0x16e02880eb0222)))) (q (q (q (w 0x12ec3cf820b0ea9 0x132c5a88281012a 0x3ac02a80db18c6 0x14402d824511a2) (w 0x20bc045883880ab 0x2e2045c051107e 0x72c1f2837f066e 0x161c0268b330322)) (q (w 0x133405a8cf9033e 0x21cc435820b040e 0x7a402880210eca 0x9144688a2f1392) (w 0x95c477850f118e 0x134243806e809b 0x23bc4e4850f0926 0x1e4a026c12904ae))) (q (q (w 0x1dbc10584bb0536 0x2724045804d1162 0x15402182ed04ae 0x13602d80f90e36) (w 0x285a02ac1f7038d 0x13241cf807d051e 0x1c6c23780c50636 0x2fc414405b81f2)) (q (w 0x1a5439d849d095a 0x20440eb809100b6 0x8423781110926 0x16fa02dc04d00a2) (w 0x67c0ad81cb0526 0xf8414886af0976 0x144c3c1875f0416 0x124c03581c109ee)))))))) (q (q (q (q (q (q (w 0x1f1c41a882f0662 0x24d44e480510042 0xa12035c25711de 0xcc4249879f03ae) (w 0x8400088170f46 0x234412b88ef00a2 0x14404c406f848a 0xc04046801c812b)) (q (w 0x12403b83e10bce 0x21c0d584c9069a 0xdcc1d5831b029e 0x93c041839d0922) (w 0x24d40b981b5095a 0xcc4249820f04ae 0xa024c0510086 0x1d543bb85110afa))) (q (q (w 0x81410584f70ed6 0x13c0cf84cd0412 0x32419880490ce2 0x1ac0378493012a) (w 0x95c51788ef0086 0x13402d80910e76 0x82c4d9819e8007 0xc02dc76f0093)) (q (w 0x67c105875c8007 0x20443d182d300d7 0x13143e9406f8042 0x5bc0ed40838fb6) (w 0x1c19981ed00ea 0x52c48c831b167a 0xca41b1849303aa 0x12e4058840f0bd6)))) (q (q (q (w 0x2bac214845506b6 0x4c11680190836 0x1cec237802d01b6 0x1e10780510122) (w 0x37d422c8a890975 0x20cc3af82ad0416 0x2443858051105e 0x1d5416980e48033)) (q (w 0x10542f6402d8ed2 0x12ec03b850d0502 0xb410586651bea 0x254048870b0d2a) (w 0x7cc3b440758032 0x1d406184c50f5e 0x1c0218019012a 0x13412a86d100de))) (q (q (w 0x12401640078006 0x20e4010882101b6 0x17a00cc24511a2 0x124c0c088ad0656) (w 0x10c3b7820b07c2 0x1f8441c85d50032 0x1c447805110e2 0x6c2001c04d0006)) (q (w 0x2ec0874007895a 0x3894630824b093e 0x11414380db1aca 0x660288021085e) (w 0x25c6fa84630ea5 0x1cac36881290a1e 0x24412a80951392 0x44c022c6c904ae))))) (q (q (q (q (w 0xc00c84930086 0x12b4011401980b6 0x840dc882907f6 0x1b43bb40238baa) (w 0xe543af87570ed6 0x1c338819f0416 0x8c16c84930baa 0xc00c849305b2)) (q (w 0x16d414d87ba800f 0xb4019820b0976 0x22c12288d101b6 0x3ac00382571392) (w 0x26cc72c83688033 0x10c23980450426 0x272404586c90032 0x1c001849304ae))) (q (q (w 0xbe4105802a8033 0x18b44688671009e 0x1b74048873b048a 0x614086402384aa) (w 0xdc42ac82370057 0x22c36480230032 0xc24982571392 0xfea00cc0eb000e)) (q (w 0x6e41b488290426 0x20443d182d30baa 0x1e8c36480fb0042 0x8440884931036) (w 0xb600c80070006 0x6c406383f10179 0x124c364827706de 0x82c011875e8087)))) (q (q (q (w 0x124c0218671033e 0x14401680070006 0x13cc1e540038032 0x9c427981e6800f) (w 0x20e43af8df50102 0x26ca00cc051105e 0x20413881e7000e 0x641698755012a)) (q (w 0x24d411182011392 0xe0018257129e 0x2a411140078812 0x95c4e4820103ea) (w 0x1d7c029883a8033 0x2842b680b70032 0x1b0400184ef0042 0x95c4a789c904aa))) (q (q (w 0x13143c94003800e 0x321a003c7890f1a 0x27ac04f40198a3a 0x208c45b88b91aba) (w 0x3372010c0910e56 0x30c416582f50166 0x8ac00140238006 0x10e1188002805b)) (q (w 0xa022c2e50005 0x424001404985ae 0x13e0828002809b 0xa028c2c10005) (w 0x404001405b857a 0x1b6161800280bf 0xa037c2c70005 0xb1400140758592)))))) (q (q (q (q (q (w 0x22e1658002810f 0xa046c2350005 0x6cc0014025804a 0x25e11c8002812b) (w 0xa04cc2e70005 0x264c001409f857e 0x2c635680028153 0xa059c36d0005)) (q (w 0x2fd400140b585be 0x2e61d28002816f 0xa05dcc390005 0x310c00140bd87ba) (w 0x3161ef8002817f 0xa064c2ff0005 0x87400140e593aa 0x3ee589800281d7))) (q (q (w 0xa080c8cf0005 0x103400141058816 0x43620980028213 0xa087c4390005) (w 0xc1c0014111860a 0x49618980028227 0xa094c3150005 0x3a2c0014131938e)) (q (w 0x4e62ca80028267 0xa01fc03f0005 0xc5c001414f878a 0x54e23d800282a3) (w 0xa0aac43b0005 0x3cc001415988a6 0x56e128800281e7 0xa0b1c31f0005)))) (q (q (q (w 0x1484001416b8a3e 0x5ce27f800282df 0xa0bac5e90005 0x30bc0014181894e) (w 0x61e12f8002830b 0xa0c4c64b0005 0xf3c001418b864a 0x11e0238002831b)) (q (w 0xa0c8c5230005 0x14a40014193869e 0x6865798002832b 0xa0d2c4010005) (w 0x12c00141a987aa 0x6ae15a80028097 0xa0d8c1dd0005 0xbc001417982f2))) (q (q (w 0x3b60768002805f 0xa0d9c4d10005 0x28fc001407b80f6 0x6de10b8002836b) (w 0xa039c0730005 0x19c0014015802a 0x6e672d800280cf 0xa002c0050005)) (q (w 0x26340014027804e 0x3e0078002837b 0x119a001c0790005 0x3a03cc05b091a) (w 0x5840c640998132 0x9040c64161853e 0x706166806c837f 0x205a0e2c2cd00dd))))) (q (q (q (q (w 0x71e410881b1d32 0x6605f801900d9 0x21a05fc11f10d5 0xa740c6411f8426) (w 0x58401281ed0486 0x9400281b682c3 0x35c0448120800b 0x20e0418692804b)) (q (w 0x2540b08d510379 0x11c09481b8812b 0x2560c58095036a 0x125a0b0c1310605) (w 0x12620c5c4a9065a 0x72e256860704a6 0x1e8c41482e305f1 0x71e0e3882283ab))) (q (q (w 0x146a0afc15f03a9 0x47a03cc3fb00f2 0x6b4643411f859a 0x1e40e541ad810e) (w 0x1e616c84930622 0x32aa0c1cb210305 0x8c66e850903e2 0x19c02680150c7a)) (q (w 0x77a033c4930047 0x3b40d681d7859a 0x19c00a84930a7a 0x4ec5778116835b) (w 0x14f432381ad0042 0x124c12288d10c7a 0x39a010c067002a 0xf6c1ff83bd06f2)))) (q (q (q (w 0x121424e84c9054a 0x84078856b0906 0x1b7436886c10a7a 0x2fc048872b04aa) (w 0x124c12b88ef0c7a 0xa92010c01500ce 0x1a7c3e940e78cea 0x39c00041ad8d52)) (q (w 0x2fc1f9802108b2 0x95c368872b11de 0x18f429e82550122 0x600a80670926) (w 0x12b40cd81d70171 0x32c05387988043 0x1cac29e85ad00cf 0xcc411740a78122))) (q (w 0x40c0b88299039a 0x841b083ed014e 0x1b240c582550da2 0x13431e84930c8e) (w 0x8600a853d0002 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019163639832622),(1,8080642271673492627594),(2,9187352347651857334318),(3,846820508149536170096906666006),(4,995415378846400626),(7,9334876754598251790471),(10,1761326),(12,76473192013628588418220147),(14,80273610948624),(16,1117019166123409454),(17,1053962721542692910),(18,100615649812526),(19,136901479989383),(20,16912924726),(21,9335070416529591165042),(22,12282405043),(23,117661637206151),(24,7600716159789226647567),(25,1761304),(26,563008783467905071),(27,14161666199),(28,1117005969499996207),(29,7343088965789655503642497999257626),(30,139102919409818),(31,846769099258085422),(32,113809789468807),(33,12148170866),(34,16980091061),(35,136901480046743),(36,873796743262683250),(37,16980041901),(38,1794203),(39,1269899),(40,12013887643),(41,111233499189733038693408785),(42,100617193570454),(43,9335174024612338483314),(44,4612167953620597448730),(45,12685041819),(46,1558296054712582170),(47,1269907),(49,94018043199622),(50,100617260679303),(51,136345280765975),(53,12214304822),(54,12617924778),(55,12617859226),(56,4612167954170353262609),(57,118207835955314),(58,103366039781530),(60,1139547609620168750),(61,1139539910623338610),(62,8486475169637500330190),(63,503673403058466311730403200496522970415118),(65,56829162313818115646042052900059537430),(66,9597706286),(67,12617924762),(68,9597673518),(69,11946770586),(70,12282388594),(71,927820147581829167),(72,413),(73,50583642456090),(74,1121516716759113774),(75,12013690994),(76,9334903782243329966215),(77,986382336437338246),(78,76473745605121778149613683),(79,12684976283),(80,20267261987),(81,111229661465332671828172857),(82,136352528523311),(83,9150621006134191259671),(84,10402971738),(85,66523607801873),(86,100617260679225),(87,846825948315620872931395919959),(88,1053956124540297359),(89,100616455241842),(90,128657021624367),(91,139104932823221),(93,100065961099318),(94,1139547610090496114),(96,968354193495605302),(98,136904365744242),(99,76473745623140574906990706),(100,9335106441476708581423),(106,8486470661088258187311),(110,14430003320),(112,11807033228536776048687),(113,1548335),(114,103366375194771),(116,30239724085265),(117,100617327837352),(118,139099831689262),(119,401432),(121,9335106444225487724591),(122,9335174024610861432879),(123,16644489263),(124,420),(125,129207314825355),(126,1035927973007777808),(127,12322906976431190171665),(128,12617703571),(130,134155586691186),(131,14698537099),(132,103366375325810),(133,458769),(134,101167352037490),(135,136903292002418),(136,1099006961804787759),(137,1035946124077326383),(138,247613398103517339262421909510),(139,138555109040156),(142,8486430115488411803690),(143,10335264819),(145,76473745623142773930188914),(146,626468389196880210121209200687),(148,10067468334),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,12349530259),(153,136349844815992),(154,8043748803868984664179),(155,1139547609688113266),(156,10402971676),(157,76170813119893521187037271),(158,792727004046802990),(160,116561924391106),(162,765703205647949870),(163,139103053611202),(164,411077715827796721407849408258558233034758),(166,1548344),(167,138550546153626),(168,1053940179675463727),(169,846776797584769139),(170,15772041355),(171,1540278906820018198),(172,968375087236604039),(173,139100503212171),(174,1396146123604959254),(175,138550679355440),(176,873799495061684270),(177,1053945678844493871),(180,100616522227758),(181,103366375194738),(182,626472924181679090534192791666),(183,1058445978326098035),(184,1540279456911474710),(185,16980222125),(186,15772123275),(187,202317388120111),(188,1017933376915955826),(189,1515567),(190,108206793631067477715124262),(191,83016886444082),(192,120960977658003),(193,9187577553474769576145),(194,14698561738),(195,12281856078),(196,139103456174248),(198,136901547188390),(199,9335174026812032729202),(200,103364428980366),(201,100615649935474),(202,819748601005752435),(204,136903761952962),(206,7158160957199126675594),(207,491568),(208,14698381490),(209,7261870192064704909931283600498710),(210,12282126450),(211,1515580),(212,109413688991858),(213,8633923003842873409583),(214,59487699464736922941380489407607234647),(215,8389107728),(216,8486331036853211119663),(217,118209782046834),(218,14698299562),(219,873792345753042990),(220,873798945037435014),(221,1053936882281431087),(222,14698070158),(223,76171514150199427010551923),(224,11946770493),(225,118209782366265),(226,11409768509),(227,7342811701981568587536459180195882),(228,1121522765482541251),(229,1139544861848592538),(230,491576),(231,1515568),(234,1441290431437914160),(236,1139544861982654658),(240,138552290164797),(247,8389001245),(250,24696889392),(254,3800421135786149535761),(264,138555109113913),(266,16644489264),(273,491567),(281,995413729243398294),(285,986406526230118514),(286,819754100241612915),(290,432),(294,458799),(298,428),(299,424),(302,9335174024062113013954),(306,2332724719933924086383570313297926),(311,8486430115488344629263),(313,21475287081),(323,120410953375858),(345,13873068504864365666332),(347,3948067152569081389073),(349,128658297176111),(366,134705409843314),(374,1666451723256750181),(377,100953792259798408720990255),(382,70730646931578211273465906),(392,139104933027954),(401,792727004248072238),(415,7674777890850203615367),(424,134704335839346),(442,11142657677118979563562),(453,136903963369553),(457,26391433527334),(459,463901001410535438),(460,1053962173263995018),(479,111829881547431942942285874),(488,3758481425),(491,66527366348848),(508,9298276030114432434290),(516,1892398),(520,121510397894811),(534,76473708729631534216478835),(536,15975704609030874193934),(543,1548336),(544,175930249437213),(563,1139547609687883890),(564,1139547609419415666),(569,8338910223695174844530),(577,517964540790104090),(578,12765664862997775466522),(585,1925166),(600,13087326224),(605,458800),(607,12765664863547799822362),(615,6979977264),(619,1139547609419415733),(636,9187537010630480781426),(653,1139547610090717298),(658,7505070978810781986970028349177906),(665,1139547609419292786),(668,1139547610627408053),(670,14362787926),(693,7018293144695921571928420030791706),(718,972895730300936330),(726,113648177664781276613640246),(727,3948067152569081397327),(737,4280162597888548626519),(738,1135035756072116315),(742,166029410254886),(767,26391433527310),(778,139104597401805),(798,1695790),(801,21476532280),(803,16644489273),(818,463918595676708878),(820,4026982425),(823,3547439),(826,103371643899028217363316815),(834,3547447),(843,119852807692343),(852,1053922586415644778),(856,103916131229862),(859,30789480005646),(864,3514703),(868,15705358563),(872,3514711),(878,3514715),(886,3383655),(909,3449203),(958,80273610948632),(994,819735405792378934),(1001,927821796849270862),(1015,486432194492235793),(1128,3547457),(1133,3383599),(1143,3481959),(1156,21475295279),(1164,118209782169742),(1177,963850593868234838),(1179,3449143),(1185,1134987379708313724),(1199,3383607),(1205,3449175),(1224,7932924192900087103622),(1234,3383631),(1244,138554169442365),(1252,3481969),(1254,136351656124432),(1270,9150458859502760444038),(1301,129207314784410),(1303,3481963),(1326,1657393389530382384),(1327,3449191),(1336,120410617782426),(1380,124806851911818),(1392,136905573990569),(1399,175930249510941),(1418,113809789468811),(1438,136903963369680),(1468,175925551816729),(1516,127008090284167),(1574,968374534997622918),(1581,873796744135131270),(1603,1139544861848338604),(1610,270242369075757094),(1615,1121530462130905270),(1617,1139539362880913579),(1623,100615448510550),(1627,117659959222411),(1646,8634062630277010899082),(1676,6752183951195412414550),(1695,981899631557959818),(1704,873798944500670602),(1713,100615649910926),(1735,103367622207080622914215958),(1745,1121521114201645228),(1753,98967590600728),(1759,8486430115490425069607),(1778,8634098644228005576842),(1797,932356186828316687),(1804,981897974504611855),(1823,8523269561548874596490),(1834,100954456558823268072218671),(1853,851274341038809102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x84c04382cd05ed 0x191c05385ad04d2 0x24446886850e56 0x11ca053c015048a) (w 0x14f403382690426 0x191c2d682450d0a 0x400a80910e56 0x17c24986c90042)) (q (w 0x19a40774001814e 0x327c01f402185f2 0x30c0b8845915c2 0xfb41a88089037a) (w 0x5429e8cdd0092 0x5465b8128807f 0x1e401f814e80cf 0x1b240008023018a))) (q (q (w 0x18f412a86d100ce 0x47c0bf40238926 0x30c003828b0cd2 0x6dc0e380890242) (w 0x1b4429e8195032e 0x8c12b8a2f04aa 0xfe249863d002a 0xb34003866900d5)) (q (w 0x1b4409081910186 0x840e3400784aa 0x22c0438197059a 0x95c517824511a2) (w 0x84c03f85248043 0xfc00380770042 0x3e438d82550d82 0x14f431e84930046)))) (q (q (q (w 0xadc3ca4007802a 0xa2c3c487930ea6 0x484014817f0d2e 0x11cc10980490112) (w 0x1b2400380c700ce 0x124c31e80230002 0x53a010c0150a7a 0x3140638021012e)) (q (w 0x1b240118015000e 0x1e22003c0010926 0x21ca010c1e10cd2 0x8e438886b0b86) (w 0xa63b486970215 0x1e54230845d0229 0xec33a83a106f6 0xa41f98483090a))) (q (q (w 0xbf409382210046 0x6dc643801f0b4e 0x1b4402f8197013e 0x1b742b58257145e) (w 0x1c6c17680f104aa 0x124c31e804d01f2 0x3b400a853d000e 0x1df40fb83228047)) (q (w 0x11433482f91b66 0x9144688019059a 0x17c02780ed0046 0x3c412a86dd0ad6) (w 0x1c249863d009a 0x171200cc0150a7a 0x8e241848506f2 0x225c3d7869715dd))))) (q (q (q (q (w 0x1b7401080230053 0x6412288d104aa 0x1b74078853d0ad6 0x1c026863d04aa) (w 0x19a200cc0150926 0x1d52011c7951372 0x4ec02c87b5056e 0x14f401080290046)) (q (w 0x64063824511a2 0x13400086c90c7a 0x54249800701e2 0x205c02c88288043) (w 0x8440d88230f46 0x13431e8019018e 0x400a800701e2 0x1dba000c4930d92))) (q (q (w 0x4aa003c77502fa 0x1f54132401982d2 0x174049835710d2 0x1b7424e8147097e) (w 0x16c216402184aa 0x5340724023805a 0x940db81310502 0xee04580298002)) (q (w 0x4f40fb81c5033d 0x6e4094808504ea 0x401280290076 0x64028819c804b) (w 0x4012804f00be 0x4cc0d689328053 0x4f201dc05f009e 0xec06b808900aa)))) (q (q (q (w 0x124c12b88ef0c7a 0x1944f6403b802a 0x64014803b011a 0x4012804f00be) (w 0x35c0418cae8053 0x2240a2403b8186 0xec13f81b90976 0x6414082550da2)) (q (w 0x17c31e8161000a 0x1b240bc8025009e 0x5401480950926 0x55a000c4090002) (w 0x1dc2ff40058346 0x8040fa81488033 0x1c2c34a822304e6 0x96122866f0122))) (q (q (w 0x225c45f8d8f0f35 0xa7c0b3818c8053 0x58c016842c8077 0xfe0228538805b) (w 0x11627084e302ed 0x408381b902a1 0x4b408083748093 0x88c166806d032e)) (q (w 0xb2028c1b90002 0x2de43be402d8096 0x15602f804f0176 0x16611e80e3010d) (w 0x40478c5b0241 0x4c064800d00b7 0x21a02cc00100b2 0x6202ec1b51cf6)))))) (q (q (q (q (q (w 0xb340378191032e 0x16601f80588033 0x6ea01ac2e30069 0x5440ca823d0286) (w 0x6600c819e80cb 0xa2c3cd84410ef1 0x4bc03a40679212 0x15cc089406b80c6)) (q (w 0x406d8b15189a 0x1fe0e7815880f3 0x1e22041c135005d 0x8ca042cdbf02ba) (w 0x2d4069818114e2 0x21e000810700ca 0x1ac044c1ff087d 0x12035c001003a))) (q (q (w 0x23c09040058662 0x24e100811c811f 0x2560cb80010ada 0x16e0b7805b0116) (w 0x19bc028843f02e9 0x22e0008201048a 0x25e00980d1011d 0x16e2b7808b00b5)) (q (w 0x402d805901ed 0x57c468806680b3 0xd2045c201048a 0x22c00040358946) (w 0x7340d78776813f 0x2d614080a787a2 0x29a02cc059013d 0x19c0ea40b98c8e)))) (q (q (q (w 0x34c04740bb8402 0x38c03740138026 0x4c06d899100c2 0x53403a40139232) (w 0x6e4096812b015a 0xec15d406180b2 0x38c016403b8002 0x1d9c055878a805b)) (q (w 0xec016406f910e 0x1d2016c00102b6 0x1dc0cb8121008e 0x6340a581e70726) (w 0x12ec33782cd0502 0x410082450446 0x1d4c14d8774808f 0xacc05381ef03fe))) (q (q (w 0x23e10880910e56 0xb4023806f014e 0x16c02c801300c2 0x402c80970002) (w 0x80404e82148027 0x4043809f0ae6 0x1aa016c01300b6 0x4c01680df162a)) (q (w 0x41008018805b 0x38c2164019805a 0x3cc092815b027e 0x6402380010096) (w 0xa4037402d80b6 0x1b44100811703de 0x1ac58a80c304aa 0x1e4023802d0092))))) (q (q (q (q (w 0x402d80130032 0xa40588d628053 0x4e02d80130032 0x4c00680950329) (w 0x2c00080650ade 0x10c2005c013001a 0x48403b82450402 0x4009800b01ae)) (q (w 0x74044806c8017 0x13c000812f025a 0x135a006c00b00be 0xa040a980b70986) (w 0x65c111824d059a 0x9a009c56d0126 0x9e2009c0130096 0x29c1408019837e))) (q (q (w 0x15b408c80130116 0x4e005800d0002 0x4c014c0f70001 0x28c72a806e805b) (w 0x1c2c111824d00fe 0x80412a80910d82 0x42f9802d0ada 0x4c005800d0a5a)) (q (w 0x29c0f78210801b 0x4c0068201022e 0x8470c400d8002 0x4742ff860d17b2) (w 0x5cc0cb81d30332 0x88c166816300da 0xfc00f823d008a 0x17c078820100aa)))) (q (q (q (w 0x244385824511a2 0x4006800b009a 0x412288d10176 0x7405683d08027) (w 0x3ac013801f8256 0x17c027803b0096 0x4c000800d0016 0x250c25180708043)) (q (w 0x4e435487d3003a 0x9e02f804f0152 0x17c0278e3f0031 0x9c06b80b50016) (w 0x4c01080010016 0x660148013801a 0x13c000812f003d 0x9fa00fc00b00be))) (q (q (w 0x3c0b2804b0046 0x12c0dd801f01ae 0x4006804f0032 0x1ba006c00b0026) (w 0x29c1408159011e 0x3405c801f0172 0x3600580010026 0xe425d80531399)) (q (w 0x954360820101c2 0x1c2c122866f11a2 0x15bc00640138122 0x1f14074801c8033) (w 0x7602f804f0efa 0x328c1cc833f0281 0x40b1815302e6 0x8f4006804d009e))))))) (q (q (q (q (q (q (w 0x974071800b00be 0x342b9801d0236 0x6401f800b0002 0xbc33780508033) (w 0x15cc04e8019048a 0x34005804d009e 0x20c00f40198052 0x2c0268019003b)) (q (w 0x740454019801a 0x34005804d0002 0x104403a400b8032 0x1824021810f0a86) (w 0x14cc09b81890542 0x360c7831108d2 0x205a00cc6150331 0x1e4a00ec7890516))) (q (q (w 0x24dc000828b000a 0x1e2a002ca5f12d6 0x1614580050066 0x15b46d18ac90361) (w 0x554000807b017a 0x64a00fc00b011a 0x23402681b51aa2 0x26c00140218016)) (q (w 0x1cc11d80fb01b2 0x172001c04d050e 0x9ac10980fd0102 0x1340008269010a) (w 0x1e4c0fe87528047 0x8a013c0cb0f12 0x40138085000a 0x8c17988168047)))) (q (q (q (w 0x1a5434c895f134a 0x66429e800d0176 0x13451580030402 0xe005856d0002) (w 0x65c2e6826f03c9 0x5542a68d3f0a96 0x272427c82dd0b0a 0x1a6c0c1807d11b6)) (q (w 0x80459e838b0d2a 0xcc237800916f2 0xc00580010ada 0xc4400c800c8007) (w 0x98c01240098016 0xa0c05080cd019e 0x934337801d000a 0xc29e824501f2))) (q (q (w 0x57a001c0010ada 0x57a002c00b02da 0xc10080050012 0xe01480010ada) (w 0x22c00583110395 0x1602680010006 0x2600080030025 0x3d415d4005800a)) (q (w 0x19a006c00b0002 0x34009c0910d2a 0x1d72006c0010006 0x119c2a682cd0fde) (w 0x15c23a814703b2 0x4100800b0622 0x6401a88288033 0x205c41187a31036))))) (q (q (q (q (w 0x400182bb001a 0x432001c009000a 0x65c2e64005834e 0x59434a800f11b6) (w 0x264405989090296 0x406d81c301aa 0x2c03d808d02aa 0x379401540098ada)) (q (w 0x544059827900be 0x23400081b301b6 0x12006c00b0006 0x179c2ce40058a0e) (w 0x37940d4810507f2 0x2cc13c805f0256 0x40d980db02a2 0x262007c00b011a))) (q (q (w 0x151c059810902ca 0x844f6817901ae 0x2340aa801f0012 0xf2004c00b034a) (w 0x13401081b500d2 0x5e200cc00b011a 0x6ac1668019000a 0x12c004800d0576)) (q (w 0x16000800b0006 0x20423786ed000d 0xbec35b859d0d2a 0x8040a582810352) (w 0x35405982791a32 0x234000842f01b6 0x9e2003c00b030e 0x1c0bc8ac902f6)))) (q (q (q (w 0x2340aa856d0042 0x1ac2003c00b0002 0x8041778c950296 0x6840cb81d1059a) (w 0x4005808d036a 0x2c071816a8013 0x3794059400d8002 0x34027805f1592)) (q (w 0x1c007800902f2 0xe001800b000a 0x15cc00140058ade 0x41c0208124800f) (w 0xdc0918001009a 0x4188851b0222 0x4c004c00b0d92 0x1c00080050006))) (q (q (w 0x34100815e801b 0x2c00083bb030e 0x1400180070012 0xc1dd81870052) (w 0xe18780018016 0x2002c0110001 0xc240004007861a 0x2e00b80008013)) (q (w 0x2006c01b0001 0x34031400f8616 0x12c2008c00b000a 0x216c12a86c101fe) (w 0x61442688450ada 0x3c0038001000a 0x72405240138812 0x5e00080131092)))))) (q (q (q (q (w 0x211400b81fd0961 0x4002801310ae 0x433284b0802f 0x3044248031000a) (w 0x4c42b8845002e 0x400680050016 0x16bc1f084b0802f 0x124c00a885b1092)) (q (w 0x215c0c2884d002e 0x400288450026 0xeec009c007001e 0x5e2b78012802b) (w 0x80c1cb8e0b099d 0x215c06e850f0962 0x4c42480c10ae6 0x14000800f0012))) (q (q (w 0x4a006c00b001a 0x2bc13e40198ae6 0x61c3218281031a 0x6442b8397102a) (w 0x95436881e70296 0x34122866f11a2 0x3c2588203030a 0x54000800b0026)) (q (w 0x88a005c007000a 0x31c1df82130382 0xf5c52e886310ce 0x15cc1ed885b10ae) (w 0x2c03b83d9002e 0x3e438d842f109a 0x340c282571392 0x400884b10406)))) (w 0x3c00480130006 0x4a000c007000a 0x10c7a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h79 h80 h95 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4024,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2094,Z3220⟩,⟨⟨Z310,Z4118,Z310,Z310⟩,Z1394,(R Z2297 u61 61),Z3575⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1663 1) 34),Z2623,Z3806⟩,⟨(R u18 Z985 18),Z1874,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1251,(R u98 Z2145 98),Z3327⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1441 u76 76) u96 96),Z2336,Z3620⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1739 98),Z2682,Z3841⟩,⟨Z1038,(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z159,Z4064,Z159,Z159⟩,(R u18 Z1290 18),(R Z2194 u59 59),Z3451⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1490,(R u112 Z2472 112),Z3686⟩,⟨(R u82 Z909 82),Z1780,(R u119 Z2730 119),Z3876⟩,⟨Z1076,Z1976,Z2992,Z3982⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1341,Z2232,Z3524⟩,⟨Z568,(R u32 Z1515 32),(R u34 (R u18 Z2557 18) 34),Z3753⟩,⟨Z948,(R u34 Z1813 34),Z2787,(R Z3904 u72 72)⟩,⟨Z1141,(R u56 Z2021 56),(R (R Z3094 u59 59) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4029,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u56 (R u32 Z1200 32) 56),Z2103,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z343 79),Z4123,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1399 32),(R Z2302 u61 61),Z3591⟩,⟨(R u79 Z660 79),(R u98 (R u65 Z1689 65) 98),(R u119 Z2639 119),Z3823⟩,⟨(R u82 Z1000 82),Z1886,Z2912,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1260,(R u98 Z2157 98),Z3335⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,(R u112 Z2356 112),Z3639⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R Z2696 u120 120),Z3854⟩,⟨Z1046,(R u34 Z1924 34),Z2966,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4082,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,(R u18 Z1299 18),Z2200,Z3491⟩,⟨Z520,(R Z1498 u125 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3708⟩,⟨(R u82 (R Z916 u66 66) 82),Z1790,(R u119 Z2742 119),Z3882⟩,⟨(R u18 Z1087 18),(R Z1983 u55 55),Z2998,Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4103,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1364 u31 31) u59 59),(R u112 Z2250 112),Z3539⟩,⟨(R Z586 u16 16),(R (R Z1547 u78 78) u96 96),(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨Z960,(R u98 Z1836 98),(R Z2801 u120 120),(R Z3908 u72 72)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2042 112),Z3117,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1234 u72 72) u96 96) u120 120),Z2112,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z354,Z4128,Z354,Z354⟩,Z1404,Z2320,Z3596⟩,⟨(R Z692 u16 16),(R u34 Z1719 34),(R u56 Z2653 56),Z3829⟩,⟨(R u82 Z1011 82),Z1898,(R (R Z2933 u59 59) u61 61),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1268,Z2171,Z3353⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1464,Z2363,Z3651⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2710,Z3861⟩,⟨Z1058,(R u98 Z1942 98),Z2972,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4088,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1311,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨(R u79 Z550 79),(R u32 Z1502 32),Z2512,Z3722⟩,⟨Z926,Z1795,(R u56 Z2756 56),Z3886⟩,⟨(R u82 Z1107 82),(R u119 Z1990 119),Z3016,Z3993⟩⟩,⟨⟨⟨Z262,Z4108,Z262,Z262⟩,Z1370,Z2257,Z3553⟩,⟨Z618,(R u32 Z1617 32),Z2598,Z3787⟩,⟨Z966,Z1850,(R u127 (R u119 Z2847 119) 127),(R Z3913 u72 72)⟩,⟨(R u119 Z1171 119),Z2070,(R (R Z3122 u123 123) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1241,(R u34 Z2125 34),Z3321⟩,⟨⟨(R Z377 u16 16),Z4141,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1412 32),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1732 98),(R u56 Z2664 56),Z3835⟩,⟨Z1025,Z1903,Z2946,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1280,Z2183,Z3397⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3670⟩,⟨(R u82 Z902 82),Z1768,(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨Z1070,Z1955,Z2984,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4093,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1325 82),Z2223,Z3512⟩,⟨(R u79 Z556 79),Z1510,Z2538,Z3737⟩,⟨Z937,(R u34 Z1801 34),(R u56 Z2767 56),(R Z3899 u72 72)⟩,⟨(R u82 Z1120 82),(R Z2006 u111 111),Z3086,Z3997⟩⟩,⟨⟨⟨Z303,Z4113,Z303,Z303⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3564⟩,⟨Z627,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R u18 Z972 18),Z1866,(R (R u119 Z2855 119) u120 120),(R (R Z3918 u76 76) u78 78)⟩,⟨(R u32 Z1184 32),Z2083,(R (R Z3198 u61 61) u64 64),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u56 Z1192 56),Z2096,Z3222⟩,⟨⟨(R Z321 u15 15),Z4119,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u32 Z1395 32),(R Z2299 u61 61),Z3577⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1666 1) 34),(R u119 Z2626 119),Z3808⟩,⟨Z995,Z1877,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1254,(R u98 Z2148 98),Z3328⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1443 u76 76) u96 96),Z2339,Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2693,Z3847⟩,⟨Z1039,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4079,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1293 18),(R Z2195 u59 59),Z3452⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),(R u112 (R u80 Z2474 80) 112),Z3688⟩,⟨(R u82 Z910 82),Z1781,Z2733,Z3879⟩,⟨(R u18 Z1077 18),(R Z1979 u55 55),Z2994,Z3983⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1349,Z2233,Z3528⟩,⟨Z573,(R u32 Z1516 32),(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨Z949,(R u98 Z1826 98),Z2788,(R Z3905 u72 72)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u56 Z2027 56),(R (R Z3096 u59 59) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2106,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u79 Z344 79),Z4125,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1400 32),Z2307,Z3593⟩,⟨Z663,(R u98 (R u65 Z1692 65) 98),(R Z2644 u123 123),Z3826⟩,⟨(R u82 Z1007 82),Z1887,Z2920,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4051,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1262,(R u98 Z2158 98),Z3337⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1452,(R u112 Z2357 112),Z3641⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,(R Z2699 u120 120),Z3858⟩,⟨Z1048,(R u98 Z1932 98),Z2968,(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z194,Z4083,Z194,Z194⟩,(R u18 Z1303 18),Z2205,Z3493⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),Z2488,Z3716⟩,⟨Z917,Z1792,(R Z2751 u125 125),Z3883⟩,⟨(R u18 Z1094 18),(R Z1984 u55 55),Z3003,Z3989⟩⟩,⟨⟨⟨Z244,Z4104,Z244,Z244⟩,(R (R Z1366 u31 31) u59 59),Z2252,Z3540⟩,⟨(R Z588 u16 16),(R (R Z1549 u78 78) u96 96),(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨Z961,(R u98 Z1837 98),(R Z2802 u120 120),(R Z3910 u72 72)⟩,⟨(R u119 Z1162 119),(R (R Z2060 u72 72) u120 120),(R (R Z3118 u123 123) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,Z2114,Z3317⟩,⟨⟨Z357,Z4130,Z357,Z357⟩,(R u32 Z1406 32),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R Z694 u16 16),(R u34 (R Z1729 u2 2) 34),(R u56 Z2654 56),Z3830⟩,⟨(R u82 Z1012 82),Z1899,(R (R Z2934 u59 59) u61 61),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1273,Z2175,Z3388⟩,⟨⟨(R u65 Z452 65),Z4157,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1469 u31 31) u61 61),(R u112 Z2367 112),Z3661⟩,⟨(R u18 Z891 18),Z1764,Z2719,Z3862⟩,⟨Z1063,(R u98 Z1943 98),Z2977,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4090,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),(R Z2220 u123 123),Z3500⟩,⟨(R u79 Z551 79),(R u32 Z1503 32),Z2513,Z3724⟩,⟨Z934,Z1796,(R u56 Z2757 56),(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z1109 82),Z1997,Z3017,Z3994⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4109,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1375,(R u112 Z2261 112),Z3555⟩,⟨Z624,(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2604,Z3789⟩,⟨Z967,Z1852,(R u127 (R u119 Z2849 119) 127),(R Z3915 u72 72)⟩,⟨(R u119 Z1174 119),Z2076,Z3177,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1242,(R u34 Z2131 34),Z3323⟩,⟨⟨(R Z378 u16 16),Z4142,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1413 32),(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1735 98),(R u56 Z2665 56),Z3837⟩,⟨Z1027,Z1904,Z2948,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,Z1282,Z2188,Z3399⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,Z1478,(R u63 Z2396 63),Z3680⟩,⟨(R u82 Z903 82),Z1770,(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨Z1072,Z1958,Z2989,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4094,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1329 82),Z2226,Z3517⟩,⟨(R u79 Z557 79),(R u32 Z1512 32),Z2539,Z3738⟩,⟨Z938,(R u34 Z1802 34),(R u56 Z2768 56),(R Z3900 u72 72)⟩,⟨Z1126,Z2011,Z3091,Z3998⟩⟩,⟨⟨⟨Z304,Z4114,Z304,Z304⟩,(R Z1391 u123 123),Z2278,Z3566⟩,⟨Z628,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨(R u18 Z973 18),Z1867,(R u56 Z2871 56),(R Z3920 u76 76)⟩,⟨(R u32 Z1187 32),Z2086,(R (R Z3199 u61 61) u64 64),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4027,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2097,Z3223⟩,⟨⟨(R u79 Z340 79),Z4121,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1397,(R Z2300 u61 61),Z3579⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1668 1) 34),(R u119 Z2632 119),Z3809⟩,⟨(R u82 Z998 82),Z1880,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1256,(R u98 Z2151 98),Z3331⟩,⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1445 u76 76) u96 96),Z2348,Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R Z2694 u120 120),Z3848⟩,⟨Z1043,(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4080,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u18 Z1296 18),(R Z2196 u59 59),Z3488⟩,⟨Z515,(R (R Z1496 u95 95) u125 125),(R u112 (R u80 Z2476 80) 112),Z3697⟩,⟨(R u82 Z912 82),Z1782,(R u119 Z2738 119),Z3880⟩,⟨(R u18 Z1081 18),(R Z1981 u55 55),Z2995,Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4101,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1355,Z2239,Z3536⟩,⟨Z575,Z1533,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z951,(R u98 Z1827 98),Z2799,(R Z3906 u72 72)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u56 Z2030 56),Z3112,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1232 u72 72) u96 96) u120 120),Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z346 79),Z4126,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1401 32),Z2309,Z3594⟩,⟨Z664,(R u98 (R u65 Z1694 65) 98),Z2647,Z3827⟩,⟨(R u82 Z1008 82),Z1892,Z2921,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1264,(R u98 Z2160 98),Z3339⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1453,(R u112 Z2358 112),Z3642⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,Z2700,Z3859⟩,⟨Z1051,(R u98 Z1936 98),Z2969,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4084,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1306 18),Z2211,Z3495⟩,⟨Z528,Z1500,Z2499,Z3719⟩,⟨Z922,Z1793,Z2753,Z3884⟩,⟨Z1100,Z1985,Z3004,Z3991⟩⟩,⟨⟨⟨Z249,Z4106,Z249,Z249⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2254 112),Z3542⟩,⟨(R Z590 u16 16),(R (R Z1550 u78 78) u96 96),(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨Z963,(R u98 Z1838 98),(R u127 (R u119 Z2843 119) 127),(R Z3911 u72 72)⟩,⟨Z1167,Z2064,(R (R Z3119 u123 123) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4037,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1236,Z2115,Z3318⟩,⟨⟨Z366,Z4131,Z366,Z366⟩,(R u32 Z1407 32),(R Z2324 u111 111),Z3614⟩,⟨(R Z695 u16 16),(R u98 Z1730 98),Z2656,Z3832⟩,⟨Z1021,Z1900,(R (R Z2935 u59 59) u61 61),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1274,Z2177,Z3392⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R (R Z1470 u31 31) u61 61),(R u112 Z2369 112),Z3665⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨Z1064,(R u98 Z1948 98),Z2978,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4091,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z554,(R u32 Z1504 32),Z2525,Z3733⟩,⟨Z935,Z1798,Z2762,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z1113 82),(R u119 Z2000 119),Z3071,Z3995⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4111,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,Z1381,(R u112 Z2266 112),Z3559⟩,⟨Z625,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2610,Z3791⟩,⟨Z970,Z1854,(R u127 (R u119 Z2850 119) 127),(R Z3916 u72 72)⟩,⟨(R Z1176 u95 95),Z2077,Z3194,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4042,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1247,(R u34 Z2134 34),Z3324⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1424,Z2329,Z3618⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1736 98),Z2671,Z3839⟩,⟨Z1032,Z1905,Z2958,(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z146,Z4062,Z146,Z146⟩,Z1285,(R Z2191 u59 59),Z3434⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,Z1479,(R u63 Z2399 63),Z3683⟩,⟨(R u82 Z906 82),Z1777,(R u119 Z2727 119),Z3874⟩,⟨Z1074,Z1971,Z2990,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4097,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1331 82),Z2227,Z3519⟩,⟨Z558,(R u32 Z1513 32),Z2541,Z3739⟩,⟨Z940,(R u34 Z1810 34),(R u56 Z2769 56),(R Z3901 u72 72)⟩,⟨Z1129,(R u56 Z2014 56),(R (R Z3092 u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨Z306,Z4116,Z306,Z306⟩,(R (R Z1392 u95 95) u123 123),Z2281,Z3572⟩,⟨Z637,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨(R u18 Z974 18),Z1868,(R u56 Z2872 56),(R Z3921 u76 76)⟩,⟨(R u56 Z1189 56),Z2091,(R (R Z3200 u61 61) u64 64),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4028,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1199 32),Z2102,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z341 79),Z4122,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1398,(R Z2301 u61 61),Z3589⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1669 1) 34),(R u119 Z2633 119),Z3813⟩,⟨(R u82 Z999 82),Z1882,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1259,(R u98 Z2154 98),Z3333⟩,⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1446 u76 76) u96 96),Z2349,Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),(R Z2695 u120 120),Z3849⟩,⟨Z1044,(R u34 Z1922 34),Z2965,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4081,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,(R u18 Z1297 18),Z2198,Z3489⟩,⟨Z516,(R (R Z1497 u95 95) u125 125),(R u112 (R u80 Z2479 80) 112),Z3706⟩,⟨(R u82 Z914 82),Z1789,(R u119 Z2739 119),Z3881⟩,⟨(R u18 Z1083 18),(R Z1982 u55 55),Z2997,Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4102,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1363 u31 31) u59 59),Z2243,Z3538⟩,⟨Z585,Z1535,(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨Z952,(R u98 Z1828 98),(R Z2800 u120 120),(R Z3907 u72 72)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2039 112),Z3113,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1233 u72 72) u96 96) u120 120),Z2111,(R Z3228 u125 125)⟩,⟨⟨(R Z349 u72 72),Z4127,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1403,Z2311,Z3595⟩,⟨(R Z669 u78 78),(R u98 (R u65 Z1695 65) 98),(R u56 Z2652 56),Z3828⟩,⟨(R u82 Z1009 82),Z1893,Z2932,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4053,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1265,Z2170,Z3341⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1455,Z2361,Z3644⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,Z2707,Z3860⟩,⟨Z1057,(R u98 Z1937 98),Z2971,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4087,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1308 18),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨Z532,(R u32 Z1501 32),Z2511,Z3721⟩,⟨Z924,Z1794,(R u56 Z2755 56),Z3885⟩,⟨(R u82 Z1103 82),(R u119 Z1987 119),Z3015,Z3992⟩⟩,⟨⟨⟨Z261,Z4107,Z261,Z261⟩,Z1369,(R u112 Z2255 112),Z3543⟩,⟨(R Z591 u16 16),(R (R Z1552 u78 78) u96 96),Z2594,Z3786⟩,⟨Z964,(R u98 Z1839 98),(R u127 (R u119 Z2846 119) 127),(R Z3912 u72 72)⟩,⟨(R u119 Z1168 119),Z2065,(R (R Z3120 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1239,Z2116,Z3319⟩,⟨⟨(R Z374 u16 16),Z4132,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u32 Z1411 32),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R Z697 u16 16),(R u98 Z1731 98),Z2657,Z3833⟩,⟨Z1023,Z1901,(R (R Z2938 u59 59) u61 61),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1277,Z2181,Z3395⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,(R (R Z1471 u31 31) u61 61),(R Z2380 u78 78),Z3668⟩,⟨(R u82 Z901 82),Z1766,(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨Z1069,(R u98 Z1949 98),Z2981,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4092,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3510⟩,⟨(R u79 Z555 79),Z1507,Z2537,Z3735⟩,⟨Z936,Z1799,Z2763,(R Z3898 u72 72)⟩,⟨(R u82 Z1115 82),(R u119 Z2003 119),Z3085,Z3996⟩⟩,⟨⟨⟨Z300,Z4112,Z300,Z300⟩,(R (R Z1389 u95 95) u123 123),(R Z2273 u76 76),Z3560⟩,⟨Z626,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u18 Z971 18),Z1860,(R u127 (R u119 Z2852 119) 127),(R Z3917 u72 72)⟩,⟨Z1182,Z2080,Z3195,Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z1248,Z2140,Z3325⟩,⟨⟨(R u1 Z420 1),Z4144,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1429,Z2335,Z3619⟩,⟨(R u79 Z761 79),(R u98 Z1737 98),Z2681,Z3840⟩,⟨Z1037,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),(R Z3942 u78 78)⟩⟩,⟨⟨⟨Z158,Z4063,Z158,Z158⟩,Z1286,(R Z2193 u59 59),Z3437⟩,⟨⟨Z475,Z4167,Z475,Z475⟩,Z1481,(R (R Z2404 u15 15) u48 48),Z3684⟩,⟨(R u82 Z907 82),Z1779,(R u119 Z2729 119),Z3875⟩,⟨Z1075,Z1973,Z2991,Z3981⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4098,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1332 82),Z2231,Z3521⟩,⟨(R Z562 u76 76),(R u32 Z1514 32),(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨Z941,(R u34 Z1811 34),Z2778,(R Z3902 u72 72)⟩,⟨Z1130,(R u56 Z2017 56),(R (R Z3093 u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z307,Z4117,Z307,Z307⟩,(R (R Z1393 u95 95) u123 123),Z2291,Z3574⟩,⟨Z638,Z1659,(R u119 Z2621 119),Z3805⟩,⟨(R u18 Z981 18),Z1872,(R u56 Z2878 56),(R Z3922 u76 76)⟩,⟨(R u32 Z1190 32),Z2093,(R (R Z3201 u61 61) u64 64),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
