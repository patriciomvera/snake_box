import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318323159184) (lf 6375989279) (lf 3391869)) (node (lf 927828394321764490) (lf 1531963) (lf 7315742765) (lf 10604027934)) (node (lf 102814874558603) (lf 1646791) (lf 3129438) (lf 119861129461846)) (node (lf 819747502366670982) (lf 120410953375891) (lf 3506497) (lf 819747502366670982))) (node (node (lf 11208302727) (lf 133603213598867) (lf 56631493189671) (lf 102264245534736)) (node (lf 12013723795) (lf 4094124061) (lf 1657386792259289136) (lf 14631067738)) (node (lf 1288081172555055118) (lf 129207314800843) (lf 3457297) (lf 16643981413)) (node (lf 1400875) (lf 1761367) (lf 3211601) (lf 1400875))) (node (node (lf 2885804043) (lf 1499191) (lf 57731273269289) (lf 10201096216)) (node (lf 47830836371475) (lf 175925887434800) (lf 134706483585203) (lf 12214640694)) (node (lf 86871888822416) (lf 44535523139655) (lf 3260709) (lf 86871888822416)) (node (lf 7315234859) (lf 2040023) (lf 3424615) (lf 7315234859))) (node (node (lf 1140973575) (lf 3825655833) (lf 1117024664621220008) (lf 117658213859356)) (node (lf 1261038683667218440) (lf 118211393167559) (lf 134706416484532) (lf 13825065027)) (node (lf 1482921) (lf 62127843385361) (lf 3309875) (lf 1482921)) (node (lf 166029477363750) (lf 12765570287405265141786) (lf 3457393) (lf 166029477363750)))) (node (node (node (lf 1204363) (lf 63225878454323) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 792713258540826760) (lf 1414163272303001642) (lf 132507057873101) (lf 133051511095326)) (node (lf 120409073901723) (lf 15638012041) (lf 3227907) (lf 131955757547606)) (node (lf 7046766631) (lf 1089988771796639890) (lf 3195205) (lf 7046766631))) (node (node (lf 13355835527) (lf 1482805) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 14161436819) (lf 499765) (lf 16175169712) (lf 15704809578)) (node (lf 1302679) (lf 981897982156300426) (lf 3490073) (lf 136354877866086)) (node (lf 3959775243) (lf 1540282755446358038) (lf 3359063) (lf 3959775243))) (node (node (lf 5033517067) (lf 30239992635415) (lf 108807751456828358694338600) (lf 10201374744)) (node (lf 47832447049751) (lf 811075) (lf 134156727763122) (lf 133053121708086)) (node (lf 811043) (lf 12322848423588720623686) (lf 3309863) (lf 811043)) (node (lf 7315234829) (lf 16711868569) (lf 3309929) (lf 7315234829))) (node (node (lf 2080497675) (lf 3825639449) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 17044376608779) (lf 127007083520135) (lf 1693419988130267192) (lf 15704342595)) (node (lf 3691323431) (lf 63228026200147) (lf 3522871) (lf 3691323431)) (node (lf 1450033) (lf 14698496154) (lf 3391859) (lf 1450033)))) (node (node (node (lf 1105927) (lf 63225878437907) (lf 133056343859362) (lf 3473791)) (node (lf 3422740499) (lf 12550824107) (lf 130307833036972) (lf 12482723875)) (node (lf 8043618172539877081226) (lf 99739700883462732043010058) (lf 3326211) (lf 126458467762266)) (node (lf 7046897705) (lf 7852433491) (lf 3211591) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 4094107701) (lf 127558852821158) (lf 131951059927056)) (node (lf 1237015) (lf 1532063) (lf 64329148555315) (lf 16241680498)) (node (lf 1302685) (lf 6241755211) (lf 3408159) (lf 133057014022256)) (node (lf 90068884532266470469812234) (lf 14430134471) (lf 3391835) (lf 90068884532266470469812234))) (node (node (lf 13624270987) (lf 1396146124410372118) (lf 132506789404841) (lf 133051108442136)) (node (lf 118209782145171) (lf 1745097) (lf 66528306159669) (lf 117660227125306)) (node (lf 1859747) (lf 113813011087502) (lf 3359023) (lf 1859747)) (node (lf 15906218155) (lf 2040009) (lf 3441003) (lf 15906218155))) (node (node (lf 43432789794823) (lf 8120639513) (lf 130307900137643) (lf 10603487262)) (node (lf 32437673615379) (lf 127008023044231) (lf 16712114409) (lf 117661569302606)) (node (lf 6912663591) (lf 102158438002440724053245970) (lf 3473723) (lf 6912663591)) (node (lf 925745) (lf 6241869853) (lf 3375481) (lf 925745)))) (node (node (node (lf 4764852231) (lf 133602945179827) (lf 893029) (lf 85771570872336)) (node (lf 5570453523) (lf 846779546229620890) (lf 62129722695729) (lf 13825761358)) (node (lf 1302559) (lf 113813212455051) (lf 3482023) (lf 136354072559706)) (node (lf 15637815465) (lf 16443416787) (lf 3342667) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 66528037642343) (lf 86871619387416)) (node (lf 30238650343447) (lf 175925887434800) (lf 1666395641519816754) (lf 12214362166)) (node (lf 10537345169) (lf 15906480331) (lf 3522847) (lf 10537345169)) (node (lf 837764100167843978) (lf 1761493) (lf 3162467) (lf 837764100167843978))) (node (node (lf 1171471) (lf 1515577) (lf 136905372803241) (lf 100066027552796)) (node (lf 6715326495144419672198) (lf 47834058006599) (lf 112434528969722038816768052) (lf 128655343566906)) (node (lf 1384611) (lf 62127843434573) (lf 3506479) (lf 1384611)) (node (lf 3288686631) (lf 1117010369560772760) (lf 3309933) (lf 3288686631))) (node (node (lf 113809185431687) (lf 833265998702641304) (lf 129207784521898) (lf 10603749406)) (node (lf 50031738740763) (lf 1035945575462789254) (lf 208914994790492) (lf 128656685744206)) (node (lf 100616656707719) (lf 118211795902611) (lf 3375425) (lf 100616656707719)) (node (lf 7583703081) (lf 6376087631) (lf 3539321) (lf 7583703081))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 1859683) (lf 3416479)) (node (lf 927828394321764486) (lf 33539064487979) (lf 7584194637) (lf 126454441230366)) (node (lf 120407060603019) (lf 15638012103) (lf 3162371) (lf 14362124374)) (node (lf 1035927981128999074) (lf 133605092909203) (lf 3522881) (lf 1035927981128999074))) (node (node (lf 13355786375) (lf 6863008549520194945170) (lf 1612345848116297798) (lf 9664225296)) (node (lf 14161207443) (lf 499771) (lf 132507057856689) (lf 15435874339)) (node (lf 1288081172555022350) (lf 120410416439435) (lf 3211543) (lf 128658296356966)) (node (lf 3959791659) (lf 52232641470535) (lf 3277139) (lf 3959791659))) (node (node (lf 5033287691) (lf 31339772796967) (lf 66528037642313) (lf 113259898847256)) (node (lf 47832446984211) (lf 581699) (lf 133605898215603) (lf 126456051843126)) (node (lf 319523) (lf 52232104534087) (lf 3309861) (lf 319523)) (node (lf 4094042157) (lf 1761433) (lf 3457383) (lf 4094042157))) (node (node (lf 2080514063) (lf 8120639543) (lf 1925227) (lf 119857237147676)) (node (lf 1253513) (lf 127007486189767) (lf 136355885252788) (lf 14362001475)) (node (lf 1482925) (lf 12396716465226540220488) (lf 3359031) (lf 1482925)) (node (lf 166029477363726) (lf 14698561738) (lf 3482023) (lf 166029477363726)))) (node (node (node (lf 1335435) (lf 32439284424723) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 1204243) (lf 1414163272303001626) (lf 132507057873069) (lf 136350046027806)) (node (lf 120409073868947) (lf 1663051) (lf 3260675) (lf 133055269191766)) (node (lf 3825606697) (lf 1089990970819895442) (lf 3227973) (lf 3825606697))) (node (node (lf 11208417415) (lf 3825639475) (lf 128108608643271) (lf 9664503824)) (node (lf 15944596496403) (lf 499757) (lf 16175136944) (lf 16107044899)) (node (lf 1302671) (lf 1053955576194228362) (lf 3244315) (lf 131957099724906)) (node (lf 7181131819) (lf 1540278906820018198) (lf 3424599) (lf 7181131819))) (node (node (lf 13624254603) (lf 1396146674501828646) (lf 108807751488355205353373736) (lf 126454038577176)) (node (lf 47832446984199) (lf 598083) (lf 133605831098546) (lf 136351656640566)) (node (lf 1368227) (lf 12322848423588720623630) (lf 3162411) (lf 1368227)) (node (lf 11879686315) (lf 2040021) (lf 3342697) (lf 11879686315))) (node (node (lf 43432789794827) (lf 8120639541) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 32437673631771) (lf 127008023109831) (lf 206716307144760) (lf 16107044931)) (node (lf 6912548903) (lf 63228026216531) (lf 3211577) (lf 6912548903)) (node (lf 401453) (lf 120410617757850) (lf 3424627) (lf 401453)))) (node (node (node (lf 1006706695) (lf 92484965266054652776169490) (lf 133056612294818) (lf 3506559)) (node (lf 5570224147) (lf 12550824091) (lf 131957301805228) (lf 12483584058)) (node (lf 51129237020685) (lf 99740291179273090748661770) (lf 3350935) (lf 128657491050586)) (node (lf 11879653543) (lf 7852499029) (lf 3342663) (lf 11879653543))) (node (node (lf 13745036271623) (lf 7852204085) (lf 127558852591782) (lf 133050571571216)) (node (lf 17044108140563) (lf 1499295) (lf 64329148424243) (lf 16643981347)) (node (lf 10671562897) (lf 7315497035) (lf 3440927) (lf 136355548954736)) (node (lf 129205167038635) (lf 14430134423) (lf 3490139) (lf 129205167038635))) (node (node (lf 11476885643) (lf 12282388647) (lf 136904835915977) (lf 136349643374616)) (node (lf 118208171532423) (lf 1745101) (lf 7852679221) (lf 119859250413626)) (node (lf 368681) (lf 13893189774) (lf 3408175) (lf 368681)) (node (lf 15906250925) (lf 1646745) (lf 3457387) (lf 15906250925))) (node (node (lf 5301723143) (lf 94300641405253634983526424) (lf 129758144512202) (lf 10940039198)) (node (lf 50029859659795) (lf 1035945575865450695) (lf 16712016057) (lf 119860592590926)) (node (lf 6912532487) (lf 102158438020455122562727954) (lf 3506491) (lf 6912532487)) (node (lf 7583703057) (lf 6241820701) (lf 3408249) (lf 7583703057)))) (node (node (node (lf 2617434119) (lf 133603213615283) (lf 958565) (lf 86871082516496)) (node (lf 12013707411) (lf 1548349) (lf 1657386792527921232) (lf 14362001443)) (node (lf 17044242358287) (lf 129207314784459) (lf 3514795) (lf 15435874405)) (node (lf 12416524425) (lf 14295916693) (lf 3359055) (lf 12416524425))) (node (node (lf 900812294652559497) (lf 16443154611) (lf 62129454243881) (lf 10200834072)) (node (lf 47830836387863) (lf 21475328056) (lf 1666395641519685682) (lf 113261912113206)) (node (lf 1286297) (lf 13758980237) (lf 3178789) (lf 1286297)) (node (lf 1417261) (lf 16711868629) (lf 3309923) (lf 1417261))) (node (node (lf 17043571204107) (lf 3825655861) (lf 132506789159081) (lf 102265050841116)) (node (lf 7895918115861830975622) (lf 56630151028807) (lf 136905641320661) (lf 131953878499386)) (node (lf 1417379) (lf 62127843434569) (lf 3522863) (lf 1417379)) (node (lf 3288686607) (lf 1794139) (lf 3285391) (lf 3288686607))) (node (node (lf 113810124972175) (lf 1116994424628740248) (lf 1941613) (lf 113260301500446)) (node (lf 85232590957988797898440714) (lf 5436416071) (lf 208914994790460) (lf 131955220676686)) (node (lf 127005875314855) (lf 133605361361107) (lf 3408193) (lf 127005875314855)) (node (lf 7583703057) (lf 6376087583) (lf 3187075) (lf 7583703057))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 63229100089443) (lf 3441021)) (node (lf 10035389090457605750796) (lf 33539064487963) (lf 7584194605) (lf 128653464518686)) (node (lf 120409073885339) (lf 1908937) (lf 3187075) (lf 126458199326806)) (node (lf 1384489) (lf 133605361344659) (lf 3547567) (lf 1384489))) (node (node (lf 10134610055) (lf 8929043885775664726162) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 12013756563) (lf 4094124085) (lf 16175169768) (lf 15436374118)) (node (lf 10671579279) (lf 129206509461643) (lf 3375385) (lf 131956831289446)) (node (lf 7181017131) (lf 52232641470487) (lf 3293523) (lf 7181017131))) (node (node (lf 2885902347) (lf 31339772796951) (lf 66528037642281) (lf 117657945423896)) (node (lf 30238650327047) (lf 614467) (lf 134156727894226) (lf 128655075131446)) (node (lf 352291) (lf 43435743043599) (lf 3326245) (lf 352291)) (node (lf 7315267629) (lf 16711868617) (lf 3178857) (lf 7315267629))) (node (node (lf 43432789811215) (lf 66524279136297) (lf 1630362445917470794) (lf 10469810204)) (node (lf 12416393353) (lf 113812943986823) (lf 2039929) (lf 14630469699)) (node (lf 98967590600866) (lf 1728595) (lf 3424567) (lf 98967590600866)) (node (lf 166029477330958) (lf 120410617757850) (lf 3539313) (lf 166029477330958)))) (node (node (node (lf 1335443) (lf 63225878470707) (lf 133606435250403) (lf 3408255)) (node (lf 1812111379) (lf 1414163272302936090) (lf 130307900154029) (lf 12214255651)) (node (lf 120409073868939) (lf 58829979639883) (lf 3285391) (lf 136353804124246)) (node (lf 3288670217) (lf 1744981) (lf 3293509) (lf 3288670217))) (node (node (lf 13355901063) (lf 4094074931) (lf 127008828350631) (lf 126453501706256)) (node (lf 46731190542357) (lf 499741) (lf 132506990739632) (lf 16107462768)) (node (lf 10671595673) (lf 1053962173263995018) (lf 3391773) (lf 133056611369066)) (node (lf 7181000715) (lf 1540282755446259734) (lf 3490135) (lf 7181000715))) (node (node (lf 10403045515) (lf 1396146674501828630) (lf 136905372803303) (lf 128653061865496)) (node (lf 84023517546404981246148614) (lf 11953940565911115726914) (lf 2007157) (lf 12482797626)) (node (lf 1400995) (lf 12322848423038629232654) (lf 3244331) (lf 1400995)) (node (lf 12684992683) (lf 1745049) (lf 3359083) (lf 12684992683))) (node (node (lf 5301723147) (lf 3825541145) (lf 130307900334283) (lf 133051376877596)) (node (lf 50029859676187) (lf 118211393151111) (lf 206716307046456) (lf 16241279043)) (node (lf 56628540153895) (lf 63227757748243) (lf 3359035) (lf 56628540153895)) (node (lf 401449) (lf 6241869909) (lf 3277173) (lf 401449)))) (node (node (node (lf 1543626759) (lf 92487031301390908245950482) (lf 827491) (lf 3539327)) (node (lf 3422773267) (lf 12550758555) (lf 1974385) (lf 548899)) (node (lf 10478164998020038606860) (lf 120410416455883) (lf 3416479) (lf 131956025983066)) (node (lf 15637749927) (lf 7852433429) (lf 3244363) (lf 15637749927))) (node (node (lf 40133852274697) (lf 4094074901) (lf 127008761233574) (lf 136349106503696)) (node (lf 30238247673875) (lf 12483739806) (lf 63228563054643) (lf 16644333688)) (node (lf 1302681) (lf 6241787981) (lf 3473695) (lf 1302681)) (node (lf 129204227498123) (lf 118211661586583) (lf 3318163) (lf 129204227498123))) (node (node (lf 13624369291) (lf 12282388631) (lf 136904835915945) (lf 86871887822876)) (node (lf 118209782210711) (lf 14228750536) (lf 8121131093) (lf 12483076154)) (node (lf 434217) (lf 13893157006) (lf 3440943) (lf 434217)) (node (lf 15906349229) (lf 2039961) (lf 3539307) (lf 15906349229))) (node (node (lf 5301854223) (lf 136901614297269) (lf 129758144512170) (lf 100066161770526)) (node (lf 32437673615371) (lf 963883583378350214) (lf 136905574121656) (lf 13825253454)) (node (lf 56628540137479) (lf 120410953392339) (lf 3522875) (lf 56628540137479)) (node (lf 7583703085) (lf 6241755165) (lf 3424633) (lf 7583703085)))) (node (node (node (lf 4764917767) (lf 133603213631667) (lf 1892455) (lf 9663963152)) (node (lf 14161191059) (lf 4094124085) (lf 1657386792527921200) (lf 14362632278)) (node (lf 52228882915343) (lf 120410282221707) (lf 3547567) (lf 16107044965)) (node (lf 15637881001) (lf 2007253) (lf 3457359) (lf 15637881001))) (node (node (lf 1138699) (lf 16443187381) (lf 66527500755017) (lf 100065759117336)) (node (lf 47832447000599) (lf 21475328048) (lf 1666395090623021106) (lf 117659958689846)) (node (lf 1286289) (lf 15906480269) (lf 3195173) (lf 1286289)) (node (lf 3288703019) (lf 14430150809) (lf 3342691) (lf 3288703019))) (node (node (lf 1140973579) (lf 66524279136309) (lf 1080992019110232232) (lf 10469531676)) (node (lf 7896026205551422750854) (lf 56630687948871) (lf 136905641320629) (lf 133053390143546)) (node (lf 1482915) (lf 62127843434513) (lf 3162419) (lf 1482915)) (node (lf 3288653839) (lf 12765570287955625000986) (lf 3375473) (lf 3288653839))) (node (node (lf 113810124955783) (lf 1116994424628641944) (lf 7584194667) (lf 117658348077086)) (node (lf 102814874558611) (lf 7047028807) (lf 208914994659388) (lf 133054732320846)) (node (lf 127004935774343) (lf 133604958691475) (lf 3440961) (lf 127004935774343)) (node (lf 132503030833297) (lf 6376054863) (lf 3219847) (lf 132503030833297))))) (node (node (node (node (lf 1335431) (lf 63225610018867) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 11879456911) (lf 33539064422427) (lf 110016382146554406048989228) (lf 131951999451166)) (node (lf 120407194820755) (lf 1646729) (lf 3195139) (lf 128657222615126)) (node (lf 3825541159) (lf 981902380739747986) (lf 3178821) (lf 3825541159))) (node (node (lf 11208351879) (lf 8929061900174174208146) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 14161240211) (lf 4094124061) (lf 132506990739632) (lf 15704342563)) (node (lf 1302683) (lf 129207314768011) (lf 3424537) (lf 133056342933606)) (node (lf 58827831877675) (lf 1540282755446358086) (lf 3342675) (lf 58827831877675))) (node (node (lf 5033385995) (lf 31339772698647) (lf 108807456308923179341512744) (lf 119856968712216)) (node (lf 47830836371463) (lf 680003) (lf 134156727894194) (lf 131953610063926)) (node (lf 417827) (lf 52232104501263) (lf 3162407) (lf 417827)) (node (lf 7315365933) (lf 14430052505) (lf 3211625) (lf 7315365933))) (node (node (lf 5301739535) (lf 66524279136281) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 1269787) (lf 127008023060679) (lf 206716307144808) (lf 15435874371)) (node (lf 1368103) (lf 63227757764691) (lf 3506487) (lf 1368103)) (node (lf 166029074677774) (lf 14698561690) (lf 3359091) (lf 166029074677774)))) (node (node (node (lf 89070240874630) (lf 63225610002451) (lf 128658297348258) (lf 3441023)) (node (lf 1812127763) (lf 1414162721943142426) (lf 132507057627309) (lf 12215148598)) (node (lf 6862900449933387776138) (lf 58829174300683) (lf 3293443) (lf 14630559834)) (node (lf 7046832169) (lf 6241820755) (lf 3342661) (lf 7046832169))) (node (node (lf 13356032135) (lf 7852171315) (lf 127558852821190) (lf 128652524994576)) (node (lf 954862087250813074) (lf 1532087) (lf 1990771) (lf 16241279011)) (node (lf 10671595665) (lf 1679437) (lf 3359007) (lf 136355146301546)) (node (lf 58827831861259) (lf 12617996332616565440534) (lf 3359067) (lf 58827831861259))) (node (node (lf 11476787339) (lf 1396146674501730326) (lf 132506789404873) (lf 131951596797976)) (node (lf 118208171548823) (lf 1679561) (lf 8121131123) (lf 113262180548666)) (node (lf 1466531) (lf 13893189830) (lf 3309867) (lf 1466531)) (node (lf 11611234445) (lf 16711852185) (lf 3391851) (lf 11611234445))) (node (node (lf 2080497671) (lf 8120639529) (lf 130307900334251) (lf 136349911810076)) (node (lf 50031738724379) (lf 127007486173319) (lf 1693419988130267192) (lf 16643981379)) (node (lf 3691307015) (lf 102157552558725185994768402) (lf 3391803) (lf 3691307015)) (node (lf 401425) (lf 6241869901) (lf 3252619) (lf 401425)))) (node (node (node (lf 2617368583) (lf 92487031319405306755432466) (lf 860261) (lf 83572547584016)) (node (lf 5570256915) (lf 102816351084699) (lf 62129722695761) (lf 13825064995)) (node (lf 846763051944411276) (lf 129206509478091) (lf 3449251) (lf 133055537627226)) (node (lf 12416589993) (lf 1745107) (lf 3260747) (lf 12416589993))) (node (node (lf 84122371432583) (lf 7852236853) (lf 1908841) (lf 85772107743256)) (node (lf 17044108140551) (lf 4094107697) (lf 1666395641519816786) (lf 102266795671606)) (node (lf 1302673) (lf 7315628109) (lf 3490079) (lf 1302673)) (node (lf 129205167022219) (lf 118211594469526) (lf 3514795) (lf 129205167022219))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 136905372803273) (lf 10469269532)) (node (lf 118209782145159) (lf 1630279) (lf 8121131061) (lf 126456320278586)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 3457327) (lf 10773348927599370633250)) (node (lf 15906218125) (lf 16711753881) (lf 3244397) (lf 15906218125))) (node (node (lf 113809185431691) (lf 136901614297257) (lf 129758144315562) (lf 102265185058846)) (node (lf 50029859659787) (lf 1035941177416278150) (lf 7852630077) (lf 126457662455886)) (node (lf 88859811120682653817520134) (lf 133605092925651) (lf 3350935) (lf 88859811120682653817520134)) (node (lf 3288670225) (lf 6376087639) (lf 3449251) (lf 3288670225)))) (node (node (node (lf 4765048839) (lf 133602945163411) (lf 57731273482279) (lf 100065222246416)) (node (lf 10403111059) (lf 4094124077) (lf 1657386792527724592) (lf 14630469667)) (node (lf 1288081172555055126) (lf 129206375243915) (lf 3383707) (lf 16241279077)) (node (lf 15637749897) (lf 16443416725) (lf 3490127) (lf 15637749897))) (node (node (lf 1812062219) (lf 16443220149) (lf 66527500754985) (lf 102264782405656)) (node (lf 30238650327059) (lf 21475295280) (lf 134706483716275) (lf 119858981978166)) (node (lf 1253521) (lf 1695823) (lf 3227941) (lf 1253521)) (node (lf 4094009387) (lf 1761481) (lf 3359079) (lf 4094009387))) (node (node (lf 17043571204103) (lf 3825655849) (lf 1117020816129196200) (lf 113260167282716)) (node (lf 1261038683667218452) (lf 98530627489893313900199942) (lf 134706483601589) (lf 136351925076026)) (node (lf 1417385) (lf 62127843418129) (lf 3277107) (lf 1417385)) (node (lf 2886000655) (lf 12765570287955624935450) (lf 3441009) (lf 2886000655))) (node (node (lf 711647915559436422) (lf 1116994424494424216) (lf 7315742797) (lf 119857371365406)) (node (lf 120407060603027) (lf 7047094345) (lf 208914457788476) (lf 136353267253326)) (node (lf 127005875298439) (lf 133605361377491) (lf 3473729) (lf 127005875298439)) (node (lf 132503030800529) (lf 6376054815) (lf 3375485) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd616182c90845 0x1cde0a181490849 0x16fa39cc2d70845 0x182c29745bf8c16) (w 0x155239dc5790a5f 0x182c2bc473d8bee 0x1d0639d82bc8e7f 0x160a3a1c0f9023d)) (q (w 0x146c2c045838a3a 0x17d22c0c537057e 0x1d1e2be87458bee 0x177a3a4c2bf09d2) (w 0xafa2efc5f50bee 0x103421745f583f6 0xf1e1e382d48e97 0x139a3a6c60b0aa1))) (q (q (w 0x184c280474f8872 0x1d4e29b851b0ea3 0x182428047558246 0x1d5e2f886098a3e) (w 0x17c23acc60b0be1 0x1d3c211875b8b7e 0x182c2b6475d8872 0x16342da85428ebf)) (q (w 0x13aa3b0c2cd02ae 0x14642e147638eae 0x1d3a3b2c4290b87 0x17c427447678eae) (w 0x154639f85508ed3 0x19f239fc7590ac5 0xc841f14759825a 0x1db60ca84608ed7)))) (q (q (q (w 0x17723b7c37f07c5 0xc6416a47718c16 0x14e628e85388ee7 0x17723bac17103c1) (w 0x7c415f47778e9a 0x155c2f185348ef3 0x1dee150866a8a6b 0x4823bec2d706a9)) (q (w 0x6ac0f1477f81f2 0x3a3c1c6770f03 0x15723c2c14f0442 0x85429d855d8bf6) (w 0x98c125478782ae 0x1e2e15182b88f13 0x127211ec23d09c5 0x10e43c6c4ed0bbe))) (q (q (w 0x88a3c8c47d0f1f 0x1d7c2bc42398472 0x14642ab81e48f27 0xaf439d81228f2b) (w 0x1e5e34e800e8e77 0x167a2cec5e30b39 0x145c2b2459f8b6e 0x1804301857a8f33)) (q (w 0x1e761fb867e8f37 0x15ca2d7c60b0b5d 0x180c2b745738a36 0x15ce2b985b28f3f) (w 0x17fa350c6a1001d 0x1a4c00747a18b5e 0x1e8e175834e8d27 0xf1a307c60f0a01))))) (q (q (q (q (w 0xff438043c7877a 0x14642ab47a587f2 0x1e563ca857e8f4f 0x1ea633d83ff0de1) (w 0x1ea420083fd0cf9 0x158e30585628f53 0x15e23d5c74709d5 0x1ebe12787ad8ac6)) (q (w 0x159a3d8c2030515 0x1ece29b824f0a36 0x14cc2d5c5f70b55 0x16a23dbc3ad0f6b) (w 0x1ee62f885a98c16 0x15e2299c7990a65 0x1ef615e87bb8c12 0x1842347c68f001d))) (q (q (w 0x155e28085570bc6 0x14742ad47bf83ca 0x1af4131870c8ab7 0x1f0e30186008f83) (w 0xa2a28dc51b0a6d 0x14de2bc851f0ada 0x55c2b585fd0a79 0x85c286855e8ad7)) (q (w 0x1a740b2450d8a82 0x55c28985448adb 0x151620684748a27 0x16c22cdc60b0b35) (w 0x113438245b18c06 0x1cf42b2469d8e12 0xd3c028807e8acb 0x1e7433e473d86aa)))) (q (q (q (w 0xffc1fd87008f3b 0xc8c1f1479d8f3a 0x1f1e1b587108f8b 0x199a3e4c2ad0f79) (w 0x19a23e5c6d70542 0xfec38c4669855a 0x10e421347cd8d16 0x1a2c20086fe8f9f)) (q (w 0x1a2c1ff870c8fa3 0x16062c081228fa7 0x9ce390856b04e5 0x1a122b5c699001d) (w 0x1f563448699880a 0x1f5e0c981950955 0x12aa309c5b70c25 0x14642f047d9860a))) (q (q (w 0x15423b84128fb7 0x1f7e30585cc8fbb 0xbbc1aa47e18be2 0xa9c0d5828c8fc7) (w 0x9f40b0827a8fcb 0x9f60f782be84f7 0x1f9e0f78795057d 0x17aa3bbc7770939)) (q (w 0x1dc42e645eb8bee 0x182c2f345cd893a 0x1dc60cb82008c17 0x1c423cdc79b0575) (w 0xaea3f4c6bf02e2 0x159412545378a6e 0x159610681ab03ce 0x14ec3f5c5fb0a05)))))) (q (q (q (q (q (w 0x6b43f6c1570002 0x10dc27447ef834a 0x1fce267868a8fe3 0x17c22f4c6030bd1) (w 0x17c427547f58c16 0x147e2f3851f0fef 0xe94126873f09d5 0x79a1d2c51f0976)) (q (w 0x98c39745e78356 0x1fe615682bc8e7f 0x1fee0f185510579 0x23fec1ef0546) (w 0xd52281c5050a06 0x133427d402d805a 0x1ffe26784ba8a0b 0x200613082630ca5))) (q (q (w 0x60a3c9c7930519 0x6ac36f41838296 0x201608483e69007 0x13f228ec51d0ae9) (w 0x5c42144575899e 0x10460a88410900f 0x2026029805508f1 0x202e027805108f1)) (q (w 0xe9610684cf0749 0x13b2406c263057d 0x14642bf480f8872 0x14de15085368a33) (w 0x14da28cc5190bc1 0x83425e4811841a 0x42c1c083ea9027 0xaec3d6824c902b)))) (q (q (q (w 0x206608583e6902f 0x15c42e9c5e30ba5 0x2076106828a9037 0x173a40dc81b0519) (w 0x1474144481f8c06 0x208e0b8824a9043 0xfaa412c47b0949 0x7bc31848278642)) (q (w 0x11f427f482983e2 0x20b623e849e9057 0xedc17083b905a9 0x20bc1cb82d4905f) (w 0xd0c2144831877e 0x145c2e785c108d6 0x79c2a985550a2a 0xfaa1a1c4050356))) (q (q (w 0x17dc2e0451586fe 0x17063bb81e48a2f 0xd3a2e7c04d06a5 0x66422f477785c2) (w 0xb52419c4a50952 0xeda41ac3b9077e 0xf4416a483785da 0x9fe0af827e87a3)) (q (w 0x78a41cc12b06a5 0x1fac2c3483b8f4e 0xcc2c3c2cd0002 0x38405680ab006a) (w 0x82c3f6403381be 0xfe438c40ab840a 0x56400740ad8dfe 0x1afc1fc86ba82b3))))) (q (q (q (q (w 0x190c1fc86468fd7 0x1bcc1fb86f0907b 0xff4383483f8f4a 0xff431248418df2) (w 0xff437d48438c4e 0xfdc36948458e12 0x3bc33048478da2 0xfdc38848498e02)) (q (w 0xfdc323484b8e0a 0xfc427f484d8c8a 0xfdc38a484f88fa 0xdec1f348518e12) (w 0x2156190834e90a7 0x1eb612687ad057d 0x47a286c50d02ad 0x1d8a42bc3ff0176))) (q (q (w 0x16c43064859899e 0xf8c02a832a90b7 0xab415d432b87ce 0x1eae3d582ba90bb) (w 0x12aa42fc47d08c9 0x18442804861889a 0xb52431c5e30c23 0x12aa1e6c3d3079a)) (q (w 0x21960f483d3886e 0x219e13882bf09da 0xf7a1e8c3cb07a1 0xeda434c30d01da) (w 0x9c39e486b85d6 0x1542e7473d86aa 0x14442bb85988b9f 0x131a436c0010626)))) (q (q (q (w 0x80c264486f843a 0x1d4e3a9811e90e3 0x47a299c5330499 0x10c23dbc0c90f6e) (w 0x21d60bd887388a2 0x16b243bc0f90ea5 0x1402309c5010c26 0x180c30648798c1a)) (q (w 0x13e4300c5010c02 0x163e2c782cc8c1b 0x594249817d10e5 0x21ce064812282fb) (w 0x178624d88630bc1 0x1e122d6c5b70b59 0x147430a4863836e 0x21e2147c501051e))) (q (q (w 0x16142b4487b8c06 0x140412686150ad3 0x21f609f807e8b0b 0x21fe1a98029069d) (w 0x20dc176802506ad 0x2206153828a86af 0x220e1a7887f05f1 0xe9a442c0c9023d)) (q (w 0x10e421146138c26 0x11540bd8430910f 0x137410c84c69113 0x162e2c582cc9117) (w 0x2236218802f05e9 0xbbc21a488f885e 0x10bc3b684349123 0x15be43d856e8edb))))))) (q (q (q (q (q (q (w 0x9c1aa487b851a 0x220a449c2ef086a 0x225e16a8895862e 0xb3244cc31b07c5) (w 0x8ec271458d8b1a 0x13b244dc4c50996 0x4d41ec47578eae 0x10a40c4844a913b)) (q (w 0x16dc2d941898846 0x227e064824c8b67 0xca22b7c56f0515 0x228623a847300ae) (w 0x216e280885b07b9 0x228e1e084f1111d 0x1eaa452c44d0949 0x98415f48a784e2))) (q (q (w 0x103e0a8840e9153 0x602113c14f044d 0x54420941818296 0x8960a782248827) (w 0x88a0dcc14d0371 0x53c11c4223829e 0x111e20b84468473 0xc42189c2c50625)) (q (w 0x5140d84311858a 0x112620b84488363 0x1362225c4170895 0x51c10b44d98836) (w 0x8560a38214842f 0x121a109c1470425 0xb1c1b944878832 0xdbe163836e86e7)))) (q (q (q (w 0x5da1b8c2c706e1 0xb0c16f41778286 0x10260a4840885bf 0x102a203c149080d) (w 0xfec3a1440b8292 0x1e1e0a387868e87 0x21b2139c6b304e5 0x5443ee486d858a)) (q (w 0x1fbe0a287ee8fbb 0x20bec00702f9 0x1444000450f8a1e 0x141e28380008a23) (w 0x2284c5090001 0x14ec0ab40018a16 0x14ee29e81568a17 0x55a29ec53f02ad))) (q (q (w 0x150c0ab453f8a82 0xb362c482cc82af 0x14b2280c6150a01 0x17dc293452d8c06) (w 0x14862f185208a4f 0x16e2294c5b70a51 0x17ec2a345418bf6 0x151e2fd854a8a87)) (q (w 0x14ea283c5fd0a0d 0x17f4166453b8bfa 0x14262f78508859b 0x162a29ec5ef0a79) (w 0x176c2cb454b8bde 0x62ed80008b13 0x169229fc5db0a7d 0x16d4287458b8b6a))))) (q (q (q (q (w 0x16362da858c8a1f 0x3a288c5770a21 0x574007414b8296 0x5460a8800e82bb) (w 0x3a0a6c14d001d 0x56c007414f829e 0x15de339800e82b7 0x3a2cbc6a5001d)) (q (w 0x1ab400745a58d62 0x16de35a800e8b6b 0x592007c6a9001d 0x2c0b24007800e) (w 0x3600681648017 0x101a0b2c2c90811 0xb2420544078592 0x59620a81648813))) (q (q (w 0x1022203c415080d 0xffc4424409882a 0x16e602987dc8817 0x88a2edc2d7069d) (w 0x10d40b185e382fe 0xa441c382f10372 0xe1a2f7c0a9029e 0x17de054814f05e2)) (q (w 0x74c0af845f0955 0x17f641985fb8922 0x53a301c0ef1101 0xaea30ac00b000e) (w 0x1a9613886738542 0x1aa61c380a9098d 0x1ab621e843f0ec1 0xa2a358c50f0ac1)))) (q (q (q (w 0x1ee41d446b58546 0xc5444147b989d6 0x131c1cc84ca8fbb 0x2206028832c8733) (w 0x1242442c355069e 0x22ae25284ab03a6 0x144a456c12707cd 0x1e841ef48af8556)) (q (w 0xa9c1f880ef09fe 0x21a61f888688f43 0x217a458c7bb057d 0x1d1c27648b38806) (w 0x7a421b88b5857e 0xc4245bc4a9094a 0xeda024c4670092 0xbc41db48b98706))) (q (q (w 0x1ee605e87b89177 0xb0245ec7bb0575 0xd52160c6070b06 0xcb4028800305f2) (w 0x180c25983dc865b 0x74424944b389fa 0x22fe239860388f2 0x111a3dcc2670f71)) (q (w 0xfa2223c53b0b8e 0x1f8442f453b8642 0x171e26784050e9e 0x1eaa3bec0590ef9) (w 0x120c3b047e1899e 0xa8c3d548c1890a 0xab445348c384e2 0x231607383e6914f)))))) (q (q (q (q (q (w 0x1ef2463c321117d 0x3bc25948c98546 0xfc41ee44b387e2 0xa41db43dd81da) (w 0x233623e84f89197 0x10ba2ebc5d7090d 0xc0c25248cf889e 0x234e206889a91a3)) (q (w 0x55a46ac40d08e5 0x91410948d784de 0x122418d847291b3 0x237606b88ba91b7) (w 0x233246fc5130b95 0xc0c21848cd899e 0x15e415f48e1886a 0xfa4053838891c7))) (q (q (w 0xb4c18d88990713 0x239e18288aa91cb 0xf9c26480e70f61 0xca400483868f63) (w 0xb3c22788aa91d3 0x23b620384b691d7 0x10c4217802f0301 0x23c624484a491df)) (q (w 0x23ce1b680c1075d 0xb5247ac48908e5 0xeec16a48f788ae 0x14c0dc43bb878a) (w 0xf162398479091a 0x23e62178301111d 0xf3e1eb83cf05a9 0xaea1c4c38907c5)))) (q (q (q (w 0x3fc1f343d78546 0x23f615182bc91f7 0x23fe30785eb096d 0x11d2480c437084d) (w 0xe1426549038806 0x241e05c811e920b 0x108a484c33907c5 0xaea211c4030b86)) (q (w 0x1aa4262490b8552 0x10242a0850a8d53 0x176e18585da921b 0xe22259c2a70965) (w 0xe22487c8c705a6 0xb52488c76b072e 0xbac21749138912 0xd3c1808882922b))) (q (q (w 0x24661cb876a922f 0xb5248dc3150711 0x7440dc491d862e 0x24860fc8512923f) (w 0x243a48dc2d31235 0x81c25c490f8642 0x13c1a9492389a6 0xc94492c479009f)) (q (w 0x23d618b88f4924f 0x24a621b84cf09cd 0x2482495c2cd0b21 0x5b4212492183ea) (w 0x8ac3c3443f887e 0x24be1be82d4925b 0x10ca498c0270301 0x12442f4933886e))))) (q (q (q (q (w 0x24d619283528093 0xddc49bc4db0989 0xe1408583ea9273 0x24ee18b835287d7) (w 0x1e8c49ec3390949 0xc5c1a7493f889a 0xb5422b88aa9283 0x225616788949287)) (q (w 0xbac3d1888106a9 0x17ee19c85fa9103 0x20ca49ec93d1155 0x157c10945fb8bf6) (w 0x205e1068816928b 0x22420d7c1af08d5 0xe1447d489182fe 0x5fc177843291f7))) (q (q (w 0x10bc182876c928f 0x252e0c981809293 0x253622a827709e9 0xea2172c2e506a9) (w 0x15cc146494f86d6 0x25461e083888ae7 0xcaa4a9c569049d 0x10343b64955872e)) (q (w 0x256615087bc92af 0xaf24adc2710d95 0x103423c495d8542 0x25863dd878a92bf) (w 0x23024b1c2ed06a9 0x242a4b2c443088a 0x7b4285490b84d6 0x1e4c47e496783d6)))) (q (q (q (w 0x3dc28747938546 0x9a415d496981e6 0x7b40ab496b853a 0x2c347496d83d6) (w 0x9c4a5496f801a 0x25be003896e9297 0x25c61ce83970989 0xe5c1c34973881a)) (q (w 0xfa405383e292eb 0x25e647883d092ef 0x25ee13882a30fc1 0x22d24bec47b0951) (w 0x25fe0f888b58872 0x1d6e276875b084d 0x180e46a840d0c05 0x23e44c0c30505a9))) (q (q (w 0x131a4c1c40d12e6 0x1f924c2c21b09ba 0xfec09047e581de 0xb8c16a498781da) (w 0x3940cd803a9313 0x66e153865481cb 0x262e176807906a9 0x12e24c6c8e70bf5)) (q (w 0x1fd425b498f841a 0x76423347f58e9e 0x264e0d587fc9323 0xafa3d6c2610f59) (w 0x2840a747af8f5e 0x131411d82228143 0xc0417b49958996 0xdfc2654997876e)))))))) (q (q (q (q (q (q (q (w 0x131411d84ca9333 0x6fc3f6499b86fe 0x266c11184ca933b 0x9843d7499f86fe) (w 0x10d40ca81809343 0xe5c41b49a3885e 0x11e448f8472934b 0x269e1828432923f)) (q (w 0x268a4d4c2eb0869 0xc8423c49ab85d6 0x5cc0b587ec935b 0x26be20284b682d7) (w 0xb7a4d8c5470a15 0x12ea495c2c31256 0x156c0f044bb8bd2 0x26d6106824a9367))) (q (q (w 0xd52454c1f11151 0xec41aa49b785d6 0x26ee2a881e09373 0x26f616484150fd9) (w 0x1a4a4dfc2eb0865 0x158c12549c18546 0x76414449c38af2 0x9c0148434938b)) (q (w 0x271e26784e88053 0xd524e4c1ef11f9 0x10c24e5c8ab0606 0xa9414449cd889a) (w 0x2f44d042a5840a 0x18a442681ef139f 0xfdc3ce8137026a 0x1f603e87e293a3)))) (q (q (q (w 0xc424d3c2e3134d 0x168c02e847f0b12 0xdcc3fd846708d6 0x100c38983ab0fde) (w 0x10cc218840d05ae 0x135c26a84370e2e 0x1c3c27584ed0fc2 0x1f7c2d483f70dca)) (q (w 0xafc2be87450af2 0xd4460431183de 0x37c0708851072a 0x133411784f5089a) (w 0xdce372869f0e1e 0x230416685a106c5 0x44c01a805d010a 0xfcc06f80e10066))) (q (q (w 0x1a7c38787a507ea 0x211a01ac3f70dca 0x1e7410280858562 0xdcc01a84fc8227) (w 0x1274428403587ee 0x133427a8437089a 0x1c64089803509f6 0xfdc3d282ad0622)) (q (w 0x15ec3e180bd0f5a 0x14843ed857d0a4e 0x7bc13082bf0afe 0xd41058084806b) (w 0x21340f780bd0f5a 0x4dc09a86630c52 0x5bc0b4884b0262 0x1e744e8816702e2))))) (q (q (q (q (w 0xacc35f403587ee 0xfdc3ce8035010b 0x44e2678716806b 0x20e2166c7d91225) (w 0xf442578413062e 0x1d340f281670862 0x7bc12c82bf0af2 0x1e741fb81370c52)) (q (w 0xc4601a84f3107e 0x211c05e82af0d7d 0x1c4c0d681ab0066 0x10c41888717081a) (w 0x198c372869f0e1e 0x149c09a884d0262 0xf4419784f30afa 0x1d340f2816703c6))) (q (q (w 0xd412c82bf0af2 0xfdc09b862903de 0x5c404243118f3a 0x1d340f283111096) (w 0x18a40f782bf0af2 0x1e7401a8259026e 0x2f4042431187ee 0x1c3c188805d0066)) (q (w 0x4c433186e50d3e 0x15f42938135109a 0x4dc31481ef057e 0xcbc3ce803504b2) (w 0x9ea02ec3f707a2 0xd409a805d0566 0xc0417c40358f3a 0x21613888b480bb)))) (q (q (q (w 0x13d213dc4570949 0x124a17cc2391302 0x9e40af81970956 0xf3c16a830509ea) (w 0xbe4148898508ea 0x25c426384c50152 0x11d419c8478832f 0x268c1d882f484f3)) (q (w 0x6e217cc003124e 0x2a4148822302c6 0xb3c244845d05f2 0x9e4148822302c2) (w 0xc7c0dc43118152 0x58c27a831108e6 0x9e414882230472 0x131c26280a9032e))) (q (q (w 0x19c03a861a832f 0x19ec03186248473 0xd7425043118472 0xd8e2ab81e6863f) (w 0x1efa1b9c0750ea9 0x3241d4439582e2 0xfce18d83e88757 0x1b3c33d80eb0cbd)) (q (w 0x1a1c075866a88bb 0x122c23a447f8db6 0x155e0f8849c8a43 0x1aa22c4c85d0ca9) (w 0x11cc1f4849305a6 0x14022d0c05700a6 0x1e9615185a39042 0x3400580070d25)))))) (q (q (q (q (q (w 0x1c00585768f5b 0xb0441547bf801a 0x10d2160c2ad07e2 0xc1422f4821881a) (w 0x144c2de816488bf 0x211e1c189969057 0xb52072c30701c9 0x133c37e430786f2)) (q (w 0x212e267863286f3 0x1a12426c4050d85 0x270c15c485188fa 0x26060e887be916b) (w 0x7c44e1c4390939 0x116c3eb843093a3 0x7f40ff87be88b7 0x8ac04888d88faf))) (q (q (w 0x274e22684a691b3 0x119a4eac055021d 0x275e0d58879103e 0x17824ecc30d07bd) (w 0xeec4ba45e188fa 0x11b419c84c70152 0x674182846088db 0x55410a419d89e6)) (q (w 0x143c2a4856102ee 0xa241468017012a 0x1d343af81e103c6 0x5560d582b90af2) (w 0x1d7c0f1803f0519 0x5542bc84f38e9a 0x13ca0aac1ab0572 0x6ac23344f38356)))) (q (q (q (w 0xc14180874a92eb 0x88c004891e93b7 0x218c3df89dd82f6 0x103426284cb09ba) (w 0x13042d0857693bf 0xbe42bb45a18152 0xe1401a861285f3 0x13743df817b05f2)) (q (w 0x277c1b285a1098e 0x123433e840d04f2 0x25cc16a831711aa 0x13142d084c685f3) (w 0x13c417c84308b43 0x25cc16a88f50b42 0xbbc17582d7081a 0xc5c49742f985c6))) (q (q (w 0x7440da88d50aee 0xbe617182ef05f2 0xc9416a837d0aed 0x103417c847904f2) (w 0x10c217cc2e305de 0x12344ef87bf08aa 0xb5413c831711aa 0xbe426284db09ba)) (q (w 0xbe617182ef081a 0x17fc246c5a9074d 0x45c32a83f109f2 0xe14053867f0f3a) (w 0x15da2d0c3650cfa 0x8fc2d045a9924e 0x27435484cd09c6 0xcf444d85a9070a))))) (q (q (q (q (w 0xb4c18b88d508f6 0xa6c08b409d881a 0x2774218423f8caa 0x74443187bf08a2) (w 0x103446a84790c06 0x75408b86548b43 0x11ec24987a103ae 0x2744b982d48b53)) (q (w 0xbac17782e305f2 0x15c0dc409d85ae 0xca4169889a85f3 0x103405480a507ce) (w 0x6e2309c057013a 0x17dc44d47a182be 0x15c2fbc32905a6 0x66a497c40d013a))) (q (q (w 0x1e7c0738289022e 0x73c0e68879051e 0x137c1cf87a10f7e 0xc6c16a837b098a) (w 0xbc417487a9125e 0x103433b86130aee 0x80c02b81a1013a 0xc6c42982d48337)) (q (w 0x1e1414b82e90bee 0x15c04e840d0336 0xbd400283868337 0xbc41c18576852f) (w 0xb5418d82968bef 0x22841c285768c27 0x17dc30982cf05d2 0x15c0cd84cb0732)))) (q (q (q (w 0x66e04e840d08e2 0x23a41c283270aed 0xb9c174889b0f43 0x66c13c809d05a2) (w 0x2941f348e9881a 0x57c2908460925f 0x15dc178817d111e 0xdec26284df125e)) (q (w 0xe6423a809d064e 0x66c13c88e905aa 0xfc411f492f881a 0x18242ff84f909f6) (w 0xddc26284cd073e 0xc025805505ea 0x24bc33f832907f2 0x9e423d88e905aa))) (q (q (w 0x19ec206819b08ea 0x137c2d0419b813a 0xb4c1cc8377098a 0xec444d423f881a) (w 0xc17a823f073f 0x13e6206819b013a 0xbc42fb823f1135 0x226a11fc19b081a)) (q (w 0x8fc4b9840d052e 0x5f227cc09d09f2 0xb4c1bd84c509be 0x126c24685dc82fb) (w 0xd94044861b06ba 0x1a1c230889b0332 0x5f416a88db067a 0xbd421b80290046))))))) (q (q (q (q (q (q (w 0xb5c33e87a9111e 0x74423d809d0cf6 0x10340cd847911aa 0x14c11f402389f2) (w 0x11e427c80230a2a 0x247a011c40d0336 0xc04011417d855e 0x235422a89808047)) (q (w 0xb54309888f04f2 0x27420685f70602 0x66e01184dd09b6 0x10c401788630371) (w 0x8c20687bf08aa 0xbc10f8576847f 0x57c278843111de 0x136c16a8279047e))) (q (q (w 0x1034265802309ba 0x65a0cdc19b0602 0x184a11fc4c70432 0x1034262891f12e6) (w 0xbd410e819685eb 0x17dc054857705d2 0x10340cd84c5098e 0x13120cdc023013a)) (q (w 0x11d423c832708da 0x1034011819b036a 0xbd618082d485d3 0x6d413c82e909b6) (w 0x66c10c88890f7e 0xbd2174c40d0046 0x1374111886304f2 0x24001840d09b6)))) (q (q (q (w 0x65c17480230336 0xba6011840d05d2 0x9e416a82e70f41 0x66c001809d08f2) (w 0x103417483990996 0x180c16788a288db 0x66c2368057013a 0x103401182e9098e)) (q (w 0x11542188193059a 0x15c0da88d50f7e 0x131c1cc84dd08da 0x1034011819b05d2) (w 0x122422782d48047 0x11841678602813b 0x131c1cc84dd013a 0x23544d187bf0432))) (q (q (w 0x6540018057036a 0x8c3a5840d086a 0x6d64c281b88337 0xb36263821b0371) (w 0x782174c2af0371 0x24410b855d12ce 0x156c2b4824f0496 0x19c413184e90bf2)) (q (w 0x12bc0dc82810d02 0x6840b3874b086e 0x19d434584cd0452 0x58c0da82cd05d2) (w 0x103401184350336 0xb362f18576836b 0x13c427142e98152 0x66c17484c70732))))) (q (q (q (q (w 0x6540da87bf0366 0x8c3a5840d086a 0x1410f89a285d3 0x132a166c435059a) (w 0x1efc0d982cd05d2 0x10d40ca819b036a 0x66e011874b081a 0x186c18881f30b81)) (q (w 0xb3440583250112 0x10d40b3874b086e 0x11d423d84790046 0x26c20dac40d0336) (w 0x1040d8825d04ca 0x15a40f081e50496 0x7cc24e85e50ab6 0x268c01480890c36))) (q (q (w 0x6d4140821d0cea 0xc2427184c70406 0x19c4345846105a2 0x59c21b84630d02) (w 0x8c3a58435032a 0x6ec0b1868708f6 0x9e424981d703a6 0x6d6206819b08ea)) (q (w 0x114c16a84db032d 0x66c13c80230e96 0x1542d442e9881a 0xba410e8677059a) (w 0xdec1cd80350cfe 0xe6449c84c50cfa 0x6d422982d509b6 0x8c3a5849302c6)))) (q (q (q (w 0x11e4185827908ea 0x2720dac40d0336 0x8c3a581b512e6 0x8e206819b08ea) (w 0x22c20cdc32106a5 0x1d9430841b584c2 0x8c344421d880a 0xba616789ca859b)) (q (w 0x19da1cdc4590955 0x1aea236c2af0566 0xe8401a448d80ea 0x137e0068614806b) (w 0x253a1d5c3ff0755 0xfec1ee43f787ee 0x13e61fc886887bb 0x23ca2d0c3fb0efd))) (q (q (w 0xffc43945a987fe 0x178e0a489bc8b83 0x23022f2c2cf0fb9 0x105c4b245f78832) (w 0x5ae0a1816a8c27 0x254230ac4170d59 0xc04146ad8796 0x7ec16040818102)) (q (w 0xe6427184c68107 0x1d9601288ca8583 0x1dfe0018005021d 0x1e863a5840d1119) (w 0x109a3eec4050849 0x2384230486385ba 0xbe423948698862 0x72c0dc42f988ea)))))) (q (q (q (q (q (w 0x21ce2a288d500ae 0x124a446c8df0891 0x1cba451c47504f2 0x16da460c7230872) (w 0x232e003800b001a 0x11aa474c4cf0e15 0xc2401c48f3861a 0xc261b584b68073)) (q (w 0x1c005800d02a1 0x253e006814a925f 0x1c624a8c4cf0e61 0xf424b2c66f07e2) (w 0x133c3654981862a 0x272e1bf84c4937b 0x27761e8848f0951 0x15d24efc1f30c35))) (q (q (w 0xb7433d46018c02 0x1a24011868493c3 0x2796106824c93c7 0x14e02980570a29) (w 0xd5228ac1370c2d 0x1e5415c49e78256 0x78c2a882b88f2b 0x34003814c8573)) (q (w 0x1bdc0b886ba8aa3 0x27ae075866293d3 0x23ba4f6c1210b42 0x3e44f549ef889a) (w 0x27c603386fc93d7 0x27ce06480b90c89 0x27d607780f90ca9 0x27de1fc83fb0cf5)))) (q (q (q (w 0x18fc33b80bb0da1 0x18f405d86bc93f3 0x2e432549fb93e6 0x14d42d049fd82e2) (w 0x1c2cb49ff83c6 0x27fa500c00b001a 0x26cc28049ff80c6 0x1b2c0b887289367)) (q (w 0x27fe0d589fe9407 0x93a502c37f07cd 0x1044ce4a078192 0x1e3a504c1e503c2) (w 0x9c44bf478f83e2 0x28360f882bc9417 0x48a507c20b04a1 0x18c2c04a1180ea))) (q (q (w 0x11f44ba458183de 0x22c613188b09427 0x9fa50ac39d07b1 0x15cc1ef427f82c6) (w 0xbd617a834e8ae7 0x121a50bc0630cf9 0x135c48644878bb2 0x232436845d9899e)) (q (w 0x22be15488ae921b 0x6c250cc13d0cc1 0x286e0f081e50082 0x20ae26784d71055) (w 0x5c0bb4a1d89f6 0x189a50fc1e103c6 0x41429d4a21827a 0x142c2a18a1e9447))))) (q (q (q (q (w 0x1c2c474898e943f 0x289602c8354931f 0x1f8a513c3851031 0x1e6c27d4a2980f2) (w 0x28ae2e984668f37 0x21fa516c32112ed 0xc8c1a94a2f8642 0x3d42814a3180ee)) (q (w 0x13d622684f49467 0xbd229ec53d0bad 0x1e2a168c88305a2 0x181c2c184ab03d2) (w 0xe64266809d09f6 0x1514206847b098e 0xc5c23b42f58546 0xc6c23b45d78912))) (q (q (w 0xc843ce4a358912 0x1f843854a378f52 0xc7e0fd831e9473 0xe1a51dc1370c4d) (w 0x140a51ec4cb0732 0x115c2554a3f818a 0x1c2434e84aa9483 0x29160f888c89487)) (q (w 0x15140cb847b0a09 0x291e16b89008a0b 0x109421482fd0895 0x268c4b889889493) (w 0x28e24c4c40d11ea 0x10fa525c70d0f82 0x143c28585bb0812 0x6a40d180150a06)))) (q (q (q (w 0x158c2df81e1049e 0x834102820b0e9a 0x1e2c45a87950af2 0x28ea526c1710546) (w 0x1f44c44a3b83de 0x236c4c1407d9496 0x6a42884989881a 0xa240b7808f0b7a)) (q (w 0x26d44f2881d080e 0x1b8c385898f041a 0x262441f498f8d36 0x263c382896100fa) (w 0x15e42b1875f0c16 0xad451d8a4d0f16 0x118c37187030d36 0x1af4151870d0f82))) (q (q (w 0x584160407d8da2 0xa240b3820310d2 0x10dc4774a4b83c2 0x228c23d815f093a) (w 0x1c2452581a10a8a 0x1f6c4c7840d00fa 0x1d342b1875f0c16 0x29342bc857f0e0a)) (q (w 0x1b8c2318a3b0f16 0xad435e869b0e06 0x1f0438686d10546 0x263e4dd878a80fb) (w 0x1c1c0d581711476 0x12040b289749377 0x140c287850b0b76 0xa24152820d0416))))))))) (q (q (q (q (q (q (q (q (w 0x5a43af87df09e6 0x1e2c4c7857902de 0x28ec525c1ab0546 0x1f0403e87071376) (w 0x1af434d87030dc6 0xb7a03ec6d1056a 0x10942148441068e 0x142c2dd85930812)) (q (w 0x54281850f0a22 0x82c2b185bf049e 0x6a40d1820d040a 0x263c45a87950af2) (w 0x5c415189610f16 0x98409a8644840b 0x1c0c3718205068f 0x81651d84630d36))) (q (q (w 0x6ec26e84550ad9 0x10340ab81970862 0x834105870b0a1e 0xfc0b3816f02d2) (w 0x263c14482a5051a 0x1a6c38186e30572 0x15e43af82a30d7a 0x1034282420b8f16)) (q (w 0x101c26984b8854b 0x144428785bd02ae 0x27940b78169011e 0x1c2c40e820d136a) (w 0x6840d481a3054a 0x1d7c30587c30416 0x1e2c2bc857b0ac6 0x1af434d87030dc6)))) (q (q (q (w 0xd1c38284630546 0x81635e8a3b040a 0x292a105c347131d 0x28ec1058171068e) (w 0x1f410287070356 0x1a6c38186e3056a 0x1fc203ec6d10d7a 0x3c451942058e8a)) (q (w 0x28fa152c50b0417 0x6ac2d142b9817e 0x11062048428868f 0x55c20384d10971) (w 0x66c37844d18b76 0x143a282c05900ea 0x7822d1c06f00d2 0xbfc22441a38346))) (q (q (w 0x70c0e3849f093a 0x1e560f78a208893 0x189a3f8c9fb0cf9 0x4e4322481d9432) (w 0x72c0e98476916b 0x263e522870892c3 0x12a4255848f11ed 0x23de0d58288891f)) (q (w 0x26ee0ff81fd0ad9 0xa3414480951259 0x28863dd87789433 0x2862519ca190575) (w 0x5542bc826f0ebe 0x12aa0aac1ab057a 0x7c43de4a3f889e 0x293618583509497))))) (q (q (q (q (w 0x2922527c2b30cf9 0x294e2898a518b96 0x6ac0ec85d90849 0x10dc27d84cf1432) (w 0x1c2425484ab08f6 0x7b40f585170576 0x17fc28e81e903e2 0x1404464860f0af2)) (q (w 0x1a6c38187050c12 0x1b44151807d0482 0x9ac10a45d98e1a 0x684101856105ea) (w 0xa3414580910b46 0xa8c07c87430b42 0xbd63af852f095e 0x214c52ac9db05a9))) (q (q (w 0x236c282812101ce 0x1b8c29782f50e02 0x103412086d10d36 0xbd603e82b30cfa) (w 0x25c4282c9130951 0x15e447e81e9147e 0x263c20686d105ea 0xbd62ec870d0da2)) (q (w 0x12040aa81e90951 0x1a6c38186e308f6 0x1b44151807d0482 0x17fc50e897482ab) (w 0x1d7c0f681eb0ba6 0xa8c14687930ae2 0xdec1ec45718356 0x1c0433083e70276)))) (q (q (q (w 0xacc33e80f901d6 0x23ac0aa857101ce 0xbd43838a4b0e12 0x1f434d8703095e) (w 0x107438686d10546 0x25f427d42f58bb2 0x182446485ff03d2 0xbd44748a450e12)) (q (w 0xbd638686d10546 0x247a168c5e505a1 0x1e74168840d124a 0x1f41598a370f52) (w 0x239c2fe42d185ea 0xacc3d4879d0bca 0x14644e845d980fa 0x1c240f8847d11fa))) (q (q (w 0x1c3436887050bb2 0x1466168870705ea 0x47407587fd1039 0x5542b882b30cfa) (w 0x12bc03e869b0e06 0x293a0aac6d10356 0x7c43fd8793023a 0x146420e81550e12)) (q (w 0x1f416887070356 0xbd438686d10546 0xb46159879c82ab 0x28e413883cd0c89) (w 0xacc3d4879d1236 0xbd40aa82a300fa 0x16820aac6d10e1a 0x12241e842f580ea)))))) (q (q (q (q (q (w 0x55448681e90952 0x15c622689788a33 0x14663688519131d 0x15b22ecc5e507a1) (w 0x2354444888b03a2 0x1764356840d12be 0xacc51b87a90f3a 0x146603e81550a32)) (q (w 0x189c3ca80630f01 0xa340758661027a 0x1ab60d5874d0ebe 0x25c43cac48f0ad9) (w 0x10741cd840f1116 0x7a40f88a430e12 0x1f4356857911fa 0x1c1c0aa86d10546))) (q (q (w 0x11ec4eb46ad8a32 0x1c2452184a9080a 0x1eec47e81e903e2 0x1c1c0aa86d10e16) (w 0x1ab452747bb8a32 0x1e4a356c07d0f76 0x1e7451d81311092 0x7a40f88a428f27)) (q (w 0x176408e841d0f02 0x15e43a6875f051a 0x1c1c0d587930546 0x124208ec7a90cfa) (w 0x12a44ee841d0bca 0x7a40f887091486 0x1e4c3d4811d11fa 0x1ab415987070356)))) (q (q (q (w 0x1f436881550a32 0x19840968644823b 0x12462d1896c82ab 0x1ea228cc21f1209) (w 0x98c32c46ad8566 0x85e35882168f27 0x12aa358c1ef1019 0x14ac07d47bb88a2)) (q (w 0x14d40f340fb8a12 0xb1c1d7452b8246 0x25410b45358586 0xb5c1a84217828e) (w 0x97c0fb82be8ffb 0x324299840a83ef 0x1cee031873a8a67 0x201a406c2ad0cbd))) (q (q (w 0x96c285481d85ba 0x1cee0f7873a9093 0x9f2220c5410881 0x12aa444c6090af2) (w 0x19d20ffc45903fe 0x256c31e448d891a 0x1a7c07d48e79002 0x27ec05e8638920b)) (q (w 0x6cc290490d8742 0x256e05d8a10924b 0x21b22a8c00b0aa1 0x19c3fd43318662) (w 0x98c30f47fb83de 0xaec0f7886d8c6a 0x98c45e495f857a 0x263e156866a92eb))))) (q (q (q (q (w 0x275e33580ed0e29 0x1a2a4eec0450361 0x16824bac67512ea 0x232443d851b03b6) (w 0x287607c82a30ea2 0x1afa143c28703c5 0x261a51cc7010192 0x8ec26f4a3b8a36)) (q (w 0xc0028110947f 0x290e07c86b68223 0x187a4ffc1ef13fd 0x200c3974a4f83de) (w 0x295e04a85a29007 0x22c2066c5230199 0x150c0bb452383e2 0x5c4431454392ce))) (q (q (w 0x296616e842890c7 0x1bea52dc0410a1d 0x19ba52ec6f908fa 0x98c37f47938f26) (w 0x1bac3b04a5f8d76 0xd423b0c6ab0e3a 0x72c2a84a6180b2 0x5c43ee4a638332)) (q (w 0x137c0068a3c94cb 0x277e4ef8686801b 0x1cbc33787e50e31 0x6ac39547e58dbe) (w 0x1d433b4a678db6 0x19c3134a698d9e 0x29b605d865294d7 0x29be321845d10ad)))) (q (q (q (w 0x29c637980670c51 0x247a539ca5d09fd 0x10b41db4a758642 0x18a407c8620885b) (w 0x29de091811f00c6 0x29e606880d702a1 0x253a53dc2eb1291 0x2212003c00b000e)) (q (w 0xbac3d184a90672 0x1cf639e89a88017 0x253e32d80ed0da5 0x6660bd81990861) (w 0x1bfa53ec14d08f1 0x18ca53fc63500ce 0x67c01c49f193e2 0x67e120890c8073))) (q (q (w 0x20aa446c4171119 0x106429e482b8292 0x24361fe895a8a7b 0x24123dbc3ff0f6d) (w 0x54c22449058dca 0x2ae0a380aa82a7 0x27621b9c40106e5 0x106c415444987f2)) (q (w 0x123e0fe848e9057 0x1bec37b83790e9d 0x27660e8855092b7 0x196a4f0c9e10d05) (w 0x261a540c6d307e2 0x14d4371498780c6 0x270c2ef874e9507 0x1fd620287f48bbf))))))) (q (q (q (q (q (q (w 0x16324a2c0011289 0x15d21afc35f06c2 0x226441a43619502 0x1bca4e1c37f0aeb) (w 0xbac39e4a8587e2 0x196c4c386208e7b 0x1e0c34249878da6 0x29be537867a8f07)) (q (w 0x782543c14d1145 0x1ba42fb4a8983e2 0xa8c36e45f78d4e 0x24d603b89349517) (w 0x193a546c1390c95 0x5452d4a8f8272 0x52425e4a5b82ae 0x15c0274a91828e))) (q (q (w 0x2a4e0968650809f 0x5440ae814f0581 0xb3c19c8832952b 0x147a54bc885069e) (w 0x6f43c3451f84e2 0x29405384ca9533 0xf9618a83e49537 0xff432f85370d9d)) (q (w 0x1a141ff87068a6f 0x2a7e4c083e8953b 0x2a8615985d90f51 0x1736509847d0b99) (w 0x11b40f88855153a 0x113420183ff0d0e 0x10cc21a811d086e 0x1ea4550817f05de)))) (q (q (q (w 0xb441e082af0566 0x19fc20086f29427 0x2a8615989f793ee 0x472509c3c11425) (w 0x21431c45378a6e 0x18e2551c3ff0276 0xb52552c3cd10ce 0x2a8c3bf4aa785ca)) (q (w 0x1f542e64aa990a6 0x1a0c21c8aa71552 0x2a743e987a90bca 0x2a9e1ff868703e2) (w 0x10cc20184370b99 0x2a9c0bf82ef086a 0x1ea4509868703e2 0x2a7408e83ff08da))) (q (q (w 0x1f8c2fe4aa78566 0x2a9c43f82e5062a 0xb961598a130f52 0x100c235830b10fd) (w 0xffc55186830052 0x21fc18a8aa48bfb 0x257432a85fd0d0e 0x1d3440f87450af2)) (q (w 0x7bc3c185530aaa 0xb9402c80790c36 0x1f4c3d48a9d0356 0xffc23682b31426) (w 0xacc3d48a2f023a 0xee427142e5855e 0xb94509899b1396 0x17f618a887e8aa7))))) (q (q (q (q (w 0x18e23c1c2e5106a 0x177a4aec6871416 0x1bec1bc847d03e2 0x177e4ae84010df2) (w 0x266e34184010ded 0x284c3e883c30bbd 0x154c17287831336 0x277c3c845df881e)) (q (w 0x1bea4efc6870d0a 0x177a551c6870802 0xc5441a45df8566 0x133c0d5872c954b) (w 0x7840f284eb14d2 0x15e42be874d0e8a 0xce425681e9057e 0x18841a18624954f))) (q (q (w 0xc443f386330c5e 0x2a9c1f4877f027a 0x100432143439336 0xab43f047e78c72) (w 0x2aa63448655154f 0xec12b8161044d 0x35c002803101ca 0x5e422f83428077)) (q (w 0x4f4040803b02ce 0xfa413883b10efe 0xabc41985fb1212 0x103c2a982cf0fa2) (w 0x20d41e187e71426 0xee2ef878305ca 0x1cb44f889930c65 0xacc01d40818dba)))) (q (q (q (w 0xdfc20984348077 0xec0bf88dd05e2 0xc6c1e2403b85ca 0x270c208883507e6) (w 0x39615782e50076 0x13ac0f280671095 0x1d142bc874d12b6 0x5e641482bf0afa)) (q (w 0x58412b82af044d 0x6e2113c461033a 0xabc254847712c2 0x20d418d8227013a) (w 0xbc42198375077e 0x270c072817f11ba 0xc17280d70076 0xb4401dca13000a))) (q (q (w 0x1c441fd868281cb 0x1c545058646844f 0x284c3e6895d07f6 0x39401d83c3044e) (w 0x1c441fc86f685cb 0x26941c588368687 0xacc1724375800a 0x1c541fc86fa85cb)) (q (w 0x117e1768a96878b 0x2a822a9c3f90c51 0x39401d8a1308be 0xfe408942e585ca) (w 0x250441a411386f2 0xec15989f705da 0x95a172c2e501ca 0x26a42618433033a)))))) (q (q (q (q (q (w 0xbc40bf80d71542 0x1401d83b90716 0xde607282e511ba 0x103451487710015) (w 0x95c159827f13ee 0xe2c1bc84350986 0x237417883c30772 0x39406b82e502fe)) (q (w 0xee0028a130076 0xfa4026805d06a1 0x4741ff85770646 0x103c28c803b055e) (w 0xfa2026c6ad0566 0x25dc0a8405d8b9e 0xc8401d82af14ea 0x134190805d009a))) (q (q (w 0x1f140a7404d8d5a 0xdfc26585190076 0x15dc200856a81cb 0x39412a8996829f) (w 0x3961bf803b0996 0xdfc0728575081d 0xfec350404d809a 0xfec34342558aee)) (q (w 0x1441aa427f8e2a 0xde61e0889a85cb 0xe2e32383fb0c71 0xe2a22fc3fb0da5) (w 0xf0c3e684c39416 0xb44113827f0782 0x1a1a026c2b3009a 0xb4634186890b8e)))) (q (q (q (w 0x15da2b5c5c70e15 0x1a0a2bac79707fe 0x1e3a2bbc70507fe 0xffc34345cf88fa) (w 0x9c42e745df8e12 0xe8c30589ae8b9f 0x1fcc3a7875d0be2 0x1f4c1ff86890faa)) (q (w 0x1f4c21c85cc8747 0x11b43ea83d103e2 0x246c157811d07fe 0x15dc3ce804d0f52) (w 0x10444878a9d0bbe 0x17363d4879d009a 0x2a72086c10d07d1 0xc1c41743a38746))) (q (q (w 0x1d142734307877e 0x2702350c4390c0a 0x133c35084fb055e 0xec00785b508fa) (w 0x3c1e085b6801f 0x13401d85a50b2e 0xc54183400f8b9a 0x3441c0899712ee)) (q (w 0x3e2e6803b001e 0x171c16883fb0e2d 0x89a3b8c27f044e 0x17341e1838b0b9e) (w 0xfec34245cf84fe 0x3c2e7877f8e26 0x173c1e087cc8b9f 0x29f2007c5cd001e))))) (q (q (q (q (w 0x265a2e7c14f0642 0x3441c08899118e 0x134208803b0b9e 0x18a22e7c00f0b9a) (w 0xc5c0be478387f6 0x27dc12a80d1060e 0x104401d800f0b9e 0x172007c5cd009a)) (q (w 0x5f6007805d8646 0xf8a191c6a11199 0xecc41a85cf863a 0x20be20086fc8d43) (w 0x1f7c42f87d5080a 0x1f5623e849b0bba 0x212e34284010df1 0x26ba417c82f0d11))) (q (q (w 0x17741f1860b06ca 0x133c3ea849b0616 0x20bc425847d0872 0x3c35085cc8937) (w 0x1f4426787f48d43 0x265c1b287d58782 0x2a8c2e6803b0d42 0x266c425804d105e)) (q (w 0x133c191417d82fa 0x1a8640483e88647 0x5f402683270822 0xf0c261400f801e) (w 0x1f342e6827f044e 0x7cc3c1400f801e 0x1dfc13f879113be 0x1c5c1fd8688809b)))) (q (q (q (w 0x17341e0800e82fb 0x7ce2ed875c801f 0x130e16983390711 0x173638683fd0dfd) (w 0x176e39387cb0fc1 0x2632007c2b3001d 0x17941e88917146e 0x1e0e007875d8f3a)) (q (w 0x1e461a783b107c5 0x1f2e1e083bf0bf6 0x3c3e583210f21 0x117c23647cb8f06) (w 0x1f840be445f855e 0x103c54b83b106f2 0xe2c41982710912 0xee41df88350f9a))) (q (q (w 0x117c15183c10786 0x117e3c1800f0f96 0xc842fd83051279 0xacc22f4305922e) (w 0x1e0e15687aa88bf 0x190c32f84cf114d 0x4741fe86fd0dfe 0x1f2e3d481350262)) (q (w 0x432356c45f0d59 0x147c4d7410d863a 0x1b3a28fc90906ca 0x1f8455482a30802) (w 0x147a3fac82f04e2 0x212c072882f099e 0x1f9c4198489081e 0x1f441e183bf106a)))))))) (q (q (q (q (q (q (q (w 0x27dc4cd800f0782 0x3e159845f0d5a 0x19dc344897b0c71 0x206a072c11d07fe) (w 0x195423580e70542 0xe1447d840307ce 0x8c54e81ab0a32 0x1e744bb830b001e)) (q (w 0x25dc18a83cd01ca 0xffc236805d0aea 0xabc01d87d3023a 0x15d2011c79d0f52) (w 0xf4418a805d12ee 0x1ea43ce803b0046 0x16540b280488047 0xfd41af854b0b76))) (q (q (w 0x1f0c3ed8a73105a 0x15fc22184d50fbe 0x1e343d585790af6 0xab40fd85f50fc2) (w 0x190c32f884304e2 0xf6c09a8131026e 0x1b8437a8845107e 0x1261fe8a5d1082)) (q (w 0x22e2011c2b30045 0x396209815114f2 0x2c04382b30e79 0xc544a080e50eda) (w 0x1441e083bf106a 0xec3d182eb06aa 0x2062028c023001e 0x436086814f0702)))) (q (q (q (w 0xdfc1d884130ed9 0x1f7c459889a82cb 0x1de407f85790fea 0xf8c185831d029e) (w 0xec41a810d07ce 0x1f9c3e882710772 0xd7e02880230786 0x117e36784010ced)) (q (w 0x3c425816506bd 0x14401183bf1546 0x53c08187f486bf 0xfcc44c897706fe) (w 0x1f9c1af82af0636 0x1f4401183c3106a 0xcaa081c03b00a2 0xacc081435f8b9e))) (q (q (w 0x18a2081c0230782 0x18921aec3f906ba 0x40c550446d8aa6 0xfe4331410380a2) (w 0x230c22f43f98cbe 0x1f4441784cf055e 0x8c1e187e70782 0x39228fc0510566)) (q (w 0xd7c44d893d0856 0x147c1bf889907c6 0x8c1e083b9106a 0xacc4fb8103001e) (w 0x186a007c03b00a2 0x19da011c6250802 0x1aea01dc6d107fe 0x14600786750802))))) (q (q (q (q (w 0x1f441e1897b0fcd 0x222072c7a90782 0x8c19e84a30042 0x9f445b842f086a) (w 0x117c08682f10052 0x13ac2fc858301ca 0x99c41a882f099e 0xf043e883c30fce)) (q (w 0x8620980510f52 0x279415380b90ca9 0x4340a7845f01fe 0x59417883e706be) (w 0x15a441a83bf0eda 0x17cc3e184fb0bf2 0xf0c3f3826709d6 0x212c23e80510f52))) (q (q (w 0x843e884cf1546 0x1ea41e0882f0826 0x100c46d89488043 0x13ac2f8860b096e) (w 0x22641b283b1099e 0x99c41a882f0042 0xf043e883c30fce 0xf8a010c0510f52)) (q (w 0x182c4d783650bf6 0xefc26784eb0be2 0x1f441e187e704ce 0x212c02887a90782) (w 0x24aa011c99b105e 0xbec1a0838f0dea 0x126c19187d50b8e 0x7c41a832f0742)))) (q (q (q (w 0x17c42df8425110e 0xf0c3f38267101e 0x101421c80510f52 0x8c551882f1096) (w 0x266c3d483c10fa2 0xa5413c401f8042 0x182c3ff820d08be 0xd94551880f0be2)) (q (w 0x7c44c83f311b6 0x99c010899b0822 0x20bc1e188350fce 0x1ea41e087d100a2) (w 0x19d413183a4803f 0x1eba010c00f07fe 0x1e42011c26302e2 0x1af2072c01f154a))) (q (q (w 0x40e007867507fe 0x15d420988930eb9 0xc8e2098892821b 0xc8c2bb83a30ad5) (w 0x1f4c2ba810d0bbe 0x39454e891b07a2 0xf8c185801f0f8a 0xffc0108688821b)) (q (w 0x86007807d0076 0x1f4c01088190219 0x39400f891b07a2 0xc0447589488043) (w 0x177c1ff856a8077 0xec2bb830505a2 0xe5c1c483d90616 0xf443e983cd0042)))))) (q (q (q (q (q (w 0x2a74209801f1236 0x28dc488402181ca 0x7e0728021003e 0x220419c894b0951) (w 0x863d189a9136e 0x3c33a83fb0d7d 0x101416b88068077 0x16fc0108227152e)) (q (w 0xe2c13384eb0be2 0x27dc3ce800f0786 0x5f43e684cf0076 0x396209801f0efe) (w 0x133c4fb81f30ee1 0x5f4113840504fe 0x27dc3ce80e514f6 0x104c00f877f0f9a))) (q (q (w 0x43618b883481cb 0x20cc0f9c4891069 0xb461df810d0f46 0x1f3a191c10d0f45) (w 0xb5c2df833d82e2 0x4343a7834f0be2 0x89c4fb803b0f3a 0x1e74168827f0646)) (q (w 0x5f43e684cf13ee 0x1e741e0801f01ca 0x8453d401f803e 0x2c445d40218826) (w 0x80c052824d029e 0x1d1427584cd0992 0x99c2ea85d10ad2 0x39602883c30fce)))) (q (q (q (w 0x39442f88b71545 0xc2c1e187e704ce 0xdfc1f383e300aa 0x100c2078051003e) (w 0xcac16989091136 0x7c1bf884b0fa2 0x7c1bf83e3154a 0x396131810280a3)) (q (w 0x100c2f887df08c9 0xb5421b897109da 0xf8c484830b127a 0x17f42ba414f88f6) (w 0x53c1bd838505aa 0x39454e88eb116e 0x53e00f87a900ba 0x9c2ba8a270569))) (q (q (w 0xf6418089a706aa 0x7c3d4805d001e 0x15a40cf824c82fb 0x80c14985d500fa) (w 0xe7420184c908ca 0xc541e6817d12e2 0x3c1f383e30616 0x39408187a9003e)) (q (w 0x17f41e641038fa6 0xdec1c2817d0aea 0x53c2ef847d0206 0x2a743d4801f00ba) (w 0x1e3a081c0510fa6 0x177c23e85df01ca 0x1ea40818577060a 0x14602887d3153a))))) (q (q (q (q (w 0x1744bb887f0ae9 0x4f432a40e58f52 0x53e0cf87f08207 0xf043d4898101c9) (w 0x270c00f405180a2 0x28dc072417d80a2 0x22da028c05102fa 0x5f63d180e58672)) (q (w 0x103c54b83b106f1 0x20d41dc83c102fa 0xe0c058886a82fb 0x59c013814b049e) (w 0x1d1427684370866 0xbac2ea85d10ad2 0xc2c18c840310be 0x1e8c17589b71292))) (q (q (w 0x99c41a801f13ee 0xf043e683c30716 0x14413f803b0f3a 0xd3c16b833c804f) (w 0x203c2f885bf13ee 0x1f341e1838b04ce 0x14401d879d0782 0x9544c5804c860b)) (q (w 0xc641dc889b0706 0x9c113840f060a 0x99c0be827f0efe 0x1f3401d83c30716) (w 0x1e7441a801f0782 0x1d6a00fc05113ee 0x89c16b843902e2 0xe2c3d1834f04ce)))) (q (q (q (w 0x1f3401d83c3021a 0xf0400f82d104fe 0x7e028879d13ee 0x8040ad810707cd) (w 0xc7449e84a908a2 0x268c1d883e30672 0x104c00f8137001e 0x49c00f4027906a)) (q (w 0x18f413888b68077 0x1592026c00f0d96 0x7c09b808114fe 0x22dc028c6df0e5e) (w 0xac419c804d1002 0x10d40b3803b07d2 0x7c1e1802705e2 0x1ada013c8350826))) (q (q (w 0x3c362861f1326 0x1ca2026c01f026e 0xec1f440818bb6 0x132013c0270bf6) (w 0x3c35d861f00ce 0x199a026c01f026e 0xf9a113c727154e 0x5960b2803b8076)) (q (w 0x7c09b817102f1 0x5e4501805082f3 0x3c02688010102 0x594158801f0262) (w 0x1eaa028c3c3003e 0x7c0988951131e 0x9e01380508103 0x9e013837f0075))))))) (q (q (q (q (q (q (w 0x1b3a01dc1130f05 0xac454040519022 0x1d3400f8a710f02 0xfe41f8885d0af2) (w 0x7a427f83f10e26 0xab445b84ab08f6 0x13b421b857b0f86 0xfe442e857d0e8a)) (q (w 0x5960b887888227 0x7c09b81310225 0x13fc1ae8a848227 0x11f42fb4179893e) (w 0xab426a84d702f2 0x1114221846d03f6 0x1d143ed84ed09d6 0x15ec2be857f0f86))) (q (q (w 0x200408983c50bea 0x1fac05683f908da 0x3c0988137004e 0x22da013c3c3003e) (w 0xfcc41a411383e6 0x5e6013801f024e 0xec46983b10e95 0xf0c41e82670772)) (q (w 0xd0c056800f0fd6 0x1d14276880f086e 0x44c1e285f50afa 0x4c409b83f908da) (w 0x20f41338027003e 0x2b400787eb0786 0x4d4473402782f2 0xb4c1bd832a8077)))) (q (q (q (w 0x9c44e801e815b 0x210c0fd80848227 0x4d409b80490c86 0x1261fe8845003e) (w 0x39c08488710a6d 0xdec1ce83e711ce 0x3c0898131026a 0x216013883f003e)) (q (w 0x20fc08982d312a9 0x14432f4113804e 0x1f41fe86fd0d76 0xf9c073810911ce) (w 0x3c1e683970262 0x239416a883f003e 0x9c41f80850226 0x4d4473885c804f))) (q (q (w 0x5f2028c01f001e 0x9c00783c311ce 0x7c09589b6810b 0x1b1c0b287248213) (w 0x199c156884e8227 0x44c4bf87110e46 0x13ac26684c70406 0x15f42b187c30e8a)) (q (w 0x20a415f85790af6 0x9c0428109081e 0x7c47381370262 0x1f92042c00f0786) (w 0x1442bc875f0562 0x7c09880850cde 0x9c2fd8838810b 0x25fc0404109803e))))) (q (q (q (q (w 0x239c01082270212 0x7c0078131026a 0x20ca040c085004e 0x1f0c27f847b0042) (w 0x144041857b0e66 0x259431a8801055a 0x4c409a81370cde 0x1c640428027003e)) (q (w 0x204397800f0d96 0x43441c801e8043 0x2a1a010c021004e 0x4941a8405182b6) (w 0x7c1f183e90762 0x860108027154a 0xd4013c2b100f9 0x22b400f800f0042))) (q (q (w 0x7c09a83d9072e 0x2061df80218042 0x1bda028c15100a1 0x2f40f7802311d6) (w 0x1f402683fd0092 0x4dc421800f0562 0xff432f4023803e 0x260c4f440498cc2)) (q (w 0x1aec32189cf0046 0x1f43e583fd03de 0x84167800f0562 0x4dc42181350b9a) (w 0x279a011c01f0102 0x7c01180210602 0x8e156879a8043 0x13601083c1107d)))) (q (q (q (w 0x98427985270065 0x21042bc857d017a 0x1a5c35d86430d9e 0xc6c15e86f50dc2) (w 0xab41fe81ef065e 0x124421807d07a2 0xac409383c107d2 0x4d40988021001e)) (q (w 0xce026801f026e 0x3c01a83c1004d 0x2a7a007c021003e 0x7c019800f024e) (w 0xc7c363400f8042 0x23e200fc6bb0c3e 0x64c1cd4021889a 0xce4f7844d0862))) (q (q (w 0xd613082a3102d 0x1d42024c00f12e9 0xa8c024404d801e 0x3bc15385728103) (w 0x2161868083801e 0x2322077c00f1439 0x4360f48109801e 0x496007817106c5)) (q (w 0x12a422c848b0f7d 0x5b412741278956 0x4e4321415b84ca 0x5e6428868682cb) (w 0xafa0bec00f0c11 0x3c3de41f391ce 0x95600788bc844f 0x3c280858303e5)))))) (q (q (q (q (q (w 0x9fe0078a4a84cb 0x1a2c36580ed120d 0xa9e00786530cde 0x16c4182c00f10f1) (w 0x18b40b8861e8633 0xc7e1018822863b 0x1bfc37d85230d75 0x27f4341432b801e)) (q (w 0x1e642c2824b02e2 0x288219ec00f0c1e 0xd761318343801e 0xd8e39281710d8d) (w 0x28421bcc00f0c1d 0x22c21c4c00f0f66 0x3c42d438b801e 0x47e007811e8747))) (q (q (w 0xe9a091c00f0245 0x3c09043a5801e 0xe9e00783de8243 0xeba1d6c00f0759) (w 0x3c1d443af801e 0xf1600783e08753 0xd221a5c00f0695 0x3c1a64349801e)) (q (w 0xf7e0078754869b 0x21621f0c00f0f91 0x3c2c243f3801e 0xfee007876287f3) (w 0x18421fec00f0a01 0x3c3dc43ff801e 0xa3e007828e8803 0x12ca217c00f0ea5)))) (q (q (q (w 0x3c3d24435801e 0x117e00785e0888b 0x23fa10ec00f0439 0x3c0da446d801e) (w 0x126e0078958836b 0x1832251c00f0ecd 0x3c4f644b3801e 0x13ce007860089db)) (q (w 0xd1a280c00f0add 0x3c5224347801e 0x148e00789b28a3f 0x21ea1cac00f0729) (w 0x3c29a4527801e 0x14de007873a8a6b 0x14aa2a5c00f0b01 0x3c53b452b801e))) (q (q (w 0x159600787568aa7 0x22222b5c00f1505 0x3c43b456f801e 0x3e0078a108ae7) (w 0x13e22baca3b0099 0xce419643198632 0xeb2196c4a91106 0x53c33a44f98b5a)) (q (w 0xf042ec414f93f6 0x20e1f880828aef 0x3635484dd0019 0x15fe24589610951) (w 0x189a2c0c7b5075d 0x1940914585942e 0x1656031812280cb 0x36a2dfc0eb0241))))) (q (q (q (q (w 0x161a06dc0030012 0x7822c3c38f012e 0x61c4ce45c7830e 0x78c04780450036) (w 0x156c091812103ca 0x21aa2e6c2310a72 0x74c43045cf8702 0x64444645d1914a)) (q (w 0x171e2e38a1e8bab 0x160c15f85cd0579 0x176628d811e8b9b 0x2cc06f808d023d) (w 0x176e29c83fc811b 0xff22efc7c30609 0x6ac14745e18b06 0x17ce1568a0c851f))) (q (q (w 0xe8a2fac30110a9 0xdac1e243a386d6 0x17e6202872e8bef 0x9ec16a88a51129) (w 0x180618585f684f7 0x1122304c2570569 0x834128460b8b66 0x183e0be88e28c1b)) (q (w 0xeba308c0630241 0x1f6c1ff46ad86d6 0x1c9e05d83a88da3 0x159a39dc13b0cbd) (w 0x16b41d745678bb2 0x1cf62ef84fa8bb3 0x1d36026851b0241 0x12ec182474f80ea)))) (q (q (q (w 0x1d462ce83fe8977 0x19123a9c5cd07f9 0xffa3aac26107aa 0x11f439e47578ba6) (w 0x1d6e0ee824e8e7b 0x10943aec5c307fd 0x198413088b48ec7 0x1af41f0860f0ecf)) (q (w 0x1d4a3b8c1f10edb 0x19f40f887710b0a 0x1b8c34d8703004e 0x1d4e048850c804f) (w 0xaec125824f045a 0x7e40fa85830ad2 0x14323b8c60f07fa 0x63c223450d845a))) (q (q (w 0x1f040be8768888f 0x1dfe21b876989ca 0x1d223c1c1e90715 0x12a425281e9086e) (w 0x1e3613383fa8e93 0x1eea3c7c5710e19 0x1d24245856d0f06 0x104c208826311d2)) (w 0x1e3c35e80270e12 0x104420980270e12 0xf07 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600871),(5,72846414748459278966317232),(6,616567590146571189319584022696),(7,157235464626198),(15,111230030769542853118722102),(16,9187564043226314358990),(17,63778922627101),(19,117659958911062),(20,127008760782983),(22,113809588076679),(25,1121528813870399670),(26,517946396431818774),(28,128103306305670),(29,136351656960057),(36,1116992773749702686),(38,428),(39,13892935819),(40,1080993112984207494),(41,1094495120404078731),(46,14698537099),(50,1288072926217814033),(62,117660227911766),(64,1116992773749694494),(65,409868251980709917),(66,32342160285471893740666909),(70,10552798648845933420563),(78,8892398125847945208020),(80,98416425255046),(85,2028404386284037923462673126735878),(86,1094503367010066638),(102,118477903405421912725274630),(109,963857191877664907),(114,1085480223762227256),(119,6107389983),(125,1825580289944514897476308764278790),(129,86871149625372),(132,483376),(134,1450043),(136,981886983952621703),(137,93700606493217119598936114),(142,14362820694),(143,157232243359766),(144,157232243359758),(145,157232243326990),(146,56628540162062),(147,75264524660099074420359198),(165,91819019944070),(166,94018043199622),(167,963870386419859479),(168,124804368777350),(169,111234457600773039487164461),(170,963857737203286040),(171,14905419600110310195234),(172,92918531571846),(173,11437526317883373985814),(174,99515601338502),(178,927827844632526872),(181,255045873673483131460744527882),(187,10847144912192706764806),(188,1080992564033462302),(190,413),(192,100066833784966),(193,126456052383911),(196,7302553858654636807934968194465862),(203,9187577560622870315190),(204,1040455771018895529),(205,129207314800782),(206,16108036281),(207,711652309847171095),(209,1360119526280503334),(215,13355924648406880313355),(216,10994736881380184383498),(218,3691380761),(220,102266125508746),(249,1441288232415461424),(251,175925551767569),(255,136905372278929),(258,1896143544348737592),(261,117570471193471488694116358),(265,11289668611578937106450),(266,11289920813158069854226),(267,282270278373146871828672757766),(270,517972787932479526),(273,837769598330101906),(274,1089971177462849682),(275,491568),(284,86871082917903),(286,136355885252793),(287,9187577560622870315189),(298,491576),(306,136351656902704),(313,614054529363309102598229131288),(316,129207784546474),(317,75264524664632913168072911),(318,21475295249),(319,925756),(323,11142108172536653242382),(327,58827831918618),(331,65894353330339971014918343),(338,16616688732437931716369072554770653190),(339,708176662587380121594640662619),(348,117570471175457090184601610),(352,1117026313418735794),(358,1058472916629209118),(360,1117025214511374543),(367,12027664488512367419398),(370,113813078196363),(372,1085496166949920910),(378,1288079526509109279),(380,1062978719843827884),(386,416),(387,968387733029568659),(388,13651113095330339184727),(392,113260302041103),(393,12175328513094859710474),(396,481935193209561117),(398,1035927979517337616),(399,1396214297688211511),(401,129208120172751),(405,1117024662809133134),(406,596757829582484924594896044208),(408,262471398731836522570574807046),(414,8486213926214160539698),(417,925752),(419,58827899101234),(420,1504246261309063238),(421,1504246261309063182),(422,1504245711217672206),(427,968389382498762887),(430,8121098295),(431,1053962723422486667),(432,940900323176949429703350386746),(433,1080990366620844071),(439,12470404365078758055954),(440,12470512451469814947858),(441,5301854230),(442,8929206034605582499975),(444,420),(452,2914837795464362057750),(453,8120623152),(458,56628540211214),(460,133605831123122),(461,136905372336297),(463,9150679559528632713415),(465,517964540790104090),(466,188022327492678),(467,1558296054712582170),(468,188022327492630),(469,1540278906819895327),(470,188022327394326),(471,1540278906820018198),(477,16711868620),(482,1558295504352788506),(483,14430077081),(486,1671321),(487,16711778457),(488,2040012),(489,16174678121),(491,21475319864),(494,1558295504352436253),(495,2080555022),(496,393245),(498,986403781008269466),(501,1094495119531794579),(505,8121114680),(507,1540294300586926102),(508,30790016974870),(509,8121122872),(510,432),(511,424),(512,4464634531228745654297),(515,194620672491619),(516,194621209395299),(517,1288077325875011610),(519,15705358563),(520,16242229475),(521,16242262243),(529,1914154643182379078),(534,8523418197380820164758),(535,2080587798),(538,114860719424482289627127837),(543,13208413748962376736809),(544,117581244339748101828427814),(546,3959832618),(547,2271889873848535090615370587144226),(548,12765628834750780792858),(549,13282196226605859799080),(557,1085494518957547689),(558,7600896314770914394139),(559,62129588469840),(566,63779392733266),(575,8855274911783164182555),(579,14905473674646081077292),(582,927841589400092687),(583,1121528812594897041),(584,247607957051781775102520213519),(589,3959816221),(593,66528239034471),(601,7785513052),(605,63779392602162),(609,1090001416650145997),(616,549957784193497929607120731413282958934050),(620,13724918087124272185396),(623,98968060395688),(630,10552519480646496935950),(633,66528171753532),(634,1121530463808970936),(636,235851083202582),(640,32989308665882),(641,14351864145614343323654),(642,1085496717041270960),(643,14499438098204019736582),(644,14647012050793696149510),(645,14315123789751604543522),(646,2312442301262406305528384630046738),(647,14942159955973048975366),(648,15089733908562725388294),(649,15089887040847405711394),(650,87421375152144),(651,3449191),(652,1094498968963309715),(653,3514655),(654,3547451),(655,925755),(656,1085496717980573866),(657,3221569574),(659,32989308600346),(660,3514649),(661,189172077151043598),(662,3416349),(663,3383583),(665,3209985700644520189978),(666,188022327369750),(667,32987429388305),(668,3547423),(669,129207314800794),(670,277331515939561726010775109666),(671,14794739135668052885538),(672,3187043),(673,2069053383902744706177133699153926),(674,1094504467595583658),(675,3186987),(677,30788406132753),(680,98967590625448),(681,10552519497144875606038),(683,202317723697256),(685,3547439),(686,3186995),(689,3383607),(690,8121024568),(691,170976138706966),(692,3547447),(693,188030850195478),(694,963869287847886934),(695,458769),(696,136905372819687),(697,50031738740758),(698,50029859676174),(699,136904634491087),(703,132506923385005),(704,1292580927314640918),(705,3547457),(706,963857191340261391),(707,16617236416925606785221221818539524102),(708,1441238752646594590),(709,3318099),(710,14942313105852063088706),(711,15052993570294320398402),(714,157232243326993),(715,1035908187906162790),(717,3383631),(718,3481935),(719,3514703),(720,1288079525166702606),(721,14942159955973921456143),(722,1089951383434608754),(724,12618090908207934595091),(725,3449175),(726,3514711),(727,3383643),(728,3416411),(729,3514715),(730,1080944184179867760),(731,1116972981198831736),(732,1090000867430719627),(735,1288061931101593614),(736,1288077325875011598),(737,3481959),(739,50180425894265383714990096123265630242),(742,130869909619362316039741454),(743,8523382168583599734931),(744,136905372786861),(745,3481963),(746,297137347494716231541116469282),(747,1085496716705767594),(748,1932092074401251350),(749,287),(751,381),(752,321),(753,29922832695026112912244742),(754,1035948325181448397),(755,1360145915297710094),(756,3416435),(757,3449203),(759,571996610502389208820623958154),(761,21475762205),(762,129207314800841),(763,12765664862997775466522),(764,9150638968851158327395),(765,9150670556728431042760),(766,120410416455815),(768,12766061192959392145434),(769,8966198612941531087050),(772,6863017555619065610390),(773,15827788350986566361114),(774,11437499272096353927190),(775,458800),(776,157232243359761),(777,299615645683329272013247643682),(778,2454431560583041301546289728946210),(820,128653330300989),(825,175925820325917),(839,819735405792378934),(841,837749804301860922),(844,8633787858466026315806),(846,9187528005075795230806),(848,1058470171944501387),(850,1441218405171699737),(852,9003105606939157643476),(854,12618090910408099020822),(856,175929981067281),(858,172627285393434),(872,369),(915,1540278906819698713),(922,196819561537603),(923,196819561537571),(924,1612398074985767010),(925,113259965956124),(926,63779258589244),(927,1117021357562339383),(928,19260735536),(929,1288079525166702614),(930,3449209),(931,3088705),(932,1085497260689489976),(933,1094503917638443206),(934,2080587790),(935,5301854234),(936,335),(937,2312442300355490579888528234397719),(938,1121513960731254839),(939,363),(940,963856642188427294),(941,11437233557518913028111),(942,359),(943,3383611),(944,594245071879327059109264850984),(945,57181517660198),(946,118211594018951),(947,7895859532776482463772),(948,7896026185208108482646),(949,129207314825423),(950,963870385546903600),(951,133605361377482),(952,282284484801080870261500461090),(953,954876934080757899),(954,1360143716006101034),(955,118211393175753),(956,21475762232),(957,1080949679992578107),(958,13892116495),(959,8597146608732587589718),(960,1360145915297792014),(961,8929246566450795544662),(962,1094477525801844870),(963,282280554095039643588122443794),(964,1396182408629731366),(965,175925820325936),(966,66528238559257),(969,1116992773615460380),(970,616566985240912483944089583702),(971,963850593868234838),(972,3449143),(975,3416379),(976,73450914556265487358607560),(977,127008023109834),(979,3481903),(982,837768498281513018),(984,94909679945351480543248443),(986,2810143),(987,391851654179446810),(991,810742502202261534),(992,1117010367546572857),(993,3416445),(994,120410617798795),(995,8486484121853924925523),(999,13208413754460270542886),(1003,8892141388778314014750),(1004,16174882992),(1005,3481969),(1006,13208386729564038815782),(1007,3383659),(1009,127007485706375),(1012,1035947773277192231),(1014,2028404384168011861222355525255174),(1015,264949393987766173110248816646),(1017,1116979576859156510),(1019,226507516444728),(1020,21475229725),(1021,43434736173073),(1022,113813010628679),(1024,136349642858551),(1025,1117021362931564587),(1026,120410617634975),(1027,1612345298024710199),(1028,129207784136843),(1029,129207784038539),(1030,113260167282749),(1033,13651108582383788974135),(1034,986406529451647123),(1038,13208332681419566997559),(1039,3416427),(1040,1094503917571063974),(1042,16175136877),(1043,1058466323049865370),(1044,16107307057),(1045,4464639043075850993704),(1046,1657386792460615728),(1048,118211393192086),(1049,1117025214578606280),(1050,1761484),(1051,968389382498336903),(1053,233649442471950),(1059,73450730012249808406995078),(1060,117269494108169190139822114),(1062,8486321992267675230262),(1065,133605361361050),(1066,129207314800838),(1067,1288077324264357913),(1070,21475295261),(1071,1630365194696540234),(1072,136905372786864),(1073,13208337187767973437495),(1074,16174096433),(1075,1693529397925978137),(1076,9150666051479267508390),(1077,1040449725517127830),(1078,1116992772810154000),(1079,1099011914909311159),(1081,8966180598543021457585),(1082,1085494518957400233),(1086,711652863361761414),(1087,13893189767),(1090,1053962173465329862),(1091,13208413754460270772294),(1093,1121529913046130869),(1095,8560329705974331457736),(1096,1040455772629557383),(1099,8671005660219757420744),(1100,129207314825421),(1101,1117026313418997970),(1103,11437373169657520209951),(1104,8707921672962785788108),(1105,1080993118353195178),(1106,136905372827879),(1108,175929444196377),(1109,132506856521932),(1111,1842027227269890082),(1113,1630427867262050378),(1119,1080993118353457354),(1120,9150639029324163661929),(1122,14698561563),(1125,1116991675178483832),(1127,1085494518957547718),(1128,132506990485703),(1129,9150679564477508780242),(1130,1094504467595583690),(1131,122105972343534686665277474),(1132,1378133375638200343),(1133,1085496717980950733),(1134,1040449725516931207),(1135,13318999609771288756258),(1136,127008761258150),(1138,1090000317138518221),(1139,136351656902713),(1140,1089988765688963158),(1141,132506856513737),(1142,111838699131638170830815314),(1143,1044962122311057576),(1144,132506923630797),(1145,13355924648408021327914),(1146,1085496717980852429),(1147,1414189110893436978),(1148,1044962122311319758),(1149,133605360902291),(1150,21475319856),(1152,1612416766616059942),(1153,129758144053347),(1154,539769060099315557196938428422),(1156,130306826453197),(1157,21475827765),(1158,1288077327485624345),(1161,1085497818096500936),(1162,1044962122311327951),(1163,126458200187082),(1164,129207314849999),(1165,1089991520709894349),(1166,1058462474557808840),(1167,1058470170803519626),(1168,15089945614031377539106),(1169,1666395090622799925),(1170,1085496717980688557),(1171,129207784562827),(1172,206723823378547),(1174,282280554205729115229634494482),(1175,124806650757288),(1176,100066833784975),(1177,127006881923177),(1178,129206508986507),(1179,1121529913046376658),(1180,1121529913046393045),(1181,129206509478030),(1182,132506856521931),(1183,9187564043225576104141),(1184,129206509478086),(1185,1121528814071611596),(1186,1338782651207984607975840436797446),(1187,1044962121035997319),(1188,1117024664487215302),(1189,100067437764751),(1190,1121530463137489065),(1191,8043618171433854951451),(1193,1950089428668301334),(1195,74962367014719950362837190),(1199,1441288232415395900),(1201,118211392684167),(1203,1747451634491203618),(1204,122407096840658888262115334),(1205,175925820301337),(1206,1819509228529131554),(1207,819754099772031030),(1208,16309305557),(1209,133606435250389),(1211,14698496147),(1212,136905372819688),(1213,66528171483161),(1214,16174678125),(1215,66528037625912),(1218,1121529913046163637),(1219,86446239720617425618026527),(1220,73451135930705171090948302),(1221,118211392708743),(1224,13355929156955920539687),(1226,8966135548799832473746),(1228,1094498968963571890),(1231,73450582456316567458594962),(1232,247724370334785558),(1233,1040455772025569414),(1236,1040455773166624934),(1237,8523413693780991590534),(1238,1058470171944542378),(1240,11031603344631304355874),(1242,11437499272096421175334),(1243,127008023109774),(1244,118211661652110),(1245,8892294512816187121750),(1246,1116992770998689846),(1247,1044962121573064870),(1249,133606435152087),(1250,11584825526706189508647),(1251,1693419988063158328),(1252,21475319825),(1253,1099011914909573335),(1254,1121528813870399654),(1256,1657391190910009447),(1257,1121528814205984944),(1258,7490215850328657715346),(1259,8855419025868774957083),(1260,130304208887976),(1261,133606435250377),(1262,10994736881380184383515),(1264,8486430102296889712670),(1265,1040418382992457758),(1268,1035941176207327271),(1269,981870484633411611),(1271,9187564043226314096808),(1273,963853886832238615),(1274,711654509138894875),(1276,7896044219949998620695),(1277,963870386016215063),(1278,8486186851288941322263),(1279,481935191867383825),(1280,1035926881885814886),(1281,1117019163639873575),(1282,133605361377434),(1283,11437373169657520111647),(1284,411077715929231053555777610326019267510278),(1286,21475762236),(1287,11437247068317056942099),(1290,1117027412125221016),(1292,52174511276858908223245567086349860904),(1293,91284894117785883143143462),(1297,1058466322848374941),(1298,13893156879),(1299,133605361148051),(1300,127007485730951),(1301,1914089222441812010),(1302,129207314800787),(1303,129207314800775),(1304,120410415964299),(1305,53175488790292735857097501167413706792),(1306,1085496717511073962),(1308,8043744286519219970071),(1310,8966135553199758000274),(1311,134702188298408),(1312,136905372541104),(1313,6863008500583537827867),(1315,1612416773058781222),(1316,891425031574052344718489354278),(1318,113812742193227),(1319,100065222246449),(1320,1010267275345448851108805279782),(1321,487304290122605574901487157182466651111458),(1322,1094503917571178700),(1323,122406174435901208373977103),(1324,13208332681419566997542),(1325,16616688715104353277841031299877453839),(1326,1080992567254687822),(1327,1117005969499996217),(1328,113813011087375),(1329,128105185681579),(1330,13208386729564038815799),(1331,1080992565912535083),(1332,927843788423381007),(1333,963849490866495503),(1334,9150269673679834308631),(1335,708163969013848120577982390350),(1340,1022435325195247754),(1341,9150666051479267893455),(1342,8670987639219748421766),(1348,166033839439910),(1349,133053390143549),(1350,1035914235689615384),(1351,1080950231963402264),(1352,203417369329699),(1353,1089958531535093784),(1354,1117026308049682566),(1356,2312442299146564760276648040136722),(1357,133605830647955),(1362,120410953343179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104401388610e11 0x1e0c0b181610402 0x12ac102857c8f1f 0x1c343e088e90d62) (w 0x1af431382010f1e 0x58c0b080270e12 0x7a43b642058f06 0x1c34474877f0956)) (q (w 0x1dfe10280270e12 0xaf415f82ad0ecd 0x1db410247678d7a 0x1e0e0f484aa840b) (w 0x10443bf844d040a 0x89a102c0270e12 0x29ac0f1477f83de 0x1da647487688f1f))) (q (q (w 0x2c432280370061 0x1e5c125825104c2 0x189c2f1808b041e 0x1cc03381ed03d6) (w 0x784212805900da 0x49417981830452 0x113422b856d02e2 0x1da438684590d3a)) (q (w 0x9c38486bd086e 0xff42b4855b0e16 0xc637883ff0b86 0x7a401bc76d0f1d) (w 0x6dc0d980310956 0x9c384807d0342 0x60e37883fd0ab6 0x12c044813f0071)))) (q (q (q (w 0x189c01880031016 0xdc0f481ef0956 0x148437883fd0ab6 0x60c23c80270e12) (w 0xadc1254031840a 0xcd425984ff0962 0x76c4b6834b0b1a 0xff42b4817d0bfe)) (q (w 0xe5201bc04d0b3e 0xb6c01b876d14d6 0x8a42138425071a 0x115c2b6817105aa) (w 0x1da438684590d3a 0x1b8c34d8703086e 0x1c2c01387090d7a 0x1d6201bc3ff0b86))) (q (q (w 0x98403386450b9a 0xf8430786270cc2 0x12e25581e90eda 0x1a6c3818031006e) (w 0x1bc41fe86bd0dc6 0x9e401387090a42 0x11d423d84790616 0x1c32018c2050306)) (q (w 0x10dc3b48a650d3a 0x170c38580270d7a 0x1c1c1fe804b07fe 0x1a6c38186f10062) (w 0x9c38486bd0dc6 0x138427a89168063 0x1c3412c820102c2 0x1af41c5860f0eda))))) (q (q (q (q (w 0x7a425281d30062 0xb4c01387090956 0x9c38488ab127a 0xf3c322403788c6) (w 0x7a435e860f04c2 0xc410288f50956 0xdc38380270e12 0xdc1c5870c806f)) (q (w 0x1c2425581e90d7a 0x10dc3b44037804e 0x1c2401b844d0e1a 0x5f42f8404b804e) (w 0x1c1c3ae8a648307 0x28941ca41b78e16 0x1ec1aa41d38d7a 0x4944ee812080f7))) (q (q (w 0x25a405f811e840b 0x19f4102806f0b46 0x25b44b3854700f6 0x189c245856d0452) (w 0x7a40f781eb0952 0x1da4386845903a6 0xa04371869b0e06 0x1c0429c846300fa)) (q (w 0x170c21382d710aa 0x6dc1fe803107fe 0x1af40b88037086e 0x9c384804b0e0a) (w 0x130414983e68063 0x12e2f0885c806f 0x1ee35e87550f81 0x4e431385e10d61)))) (q (q (q (w 0x6de35e804b0cc2 0x10bc1ef8a5707f1 0x74e48581f312da 0xfc00b84d7042d) (w 0x48c126824f09d2 0x14bc2b18745023e 0x53c0e985790afa 0x1c0c158867d036e)) (q (w 0xa0435e86e30d36 0x10dc03e8031095e 0x1e520dbc7c10e1a 0x1d8a0e9c4dd09b6) (w 0x74c0cb81f38806 0x1c2422c84370062 0x6dc34e86bd02e2 0x1ec12541d3804e))) (q (q (w 0xc435e84c70406 0x7bc247862680f7 0xe541588584840b 0x15b435e82050ece) (w 0x1a7403e870908b2 0x15a403d84db004e 0x5f44c283fd0af2 0x1af40b881d3081e)) (q (w 0x1c24226807d0062 0x1ee01381b70d3a 0x5520dbc1f31309 0x15bc156858504c2) (w 0x26ec3138227072a 0x1af434e8171036e 0x7a421b807d0062 0xc6013870900f6)))))) (q (q (q (q (q (w 0x7a401887c10c1d 0x1d54386403180f6 0x7a435e838b0c1e 0x9c255870880f7) (w 0x13fa013c07b0062 0xa4c26440318bbe 0x540d387ec80f7 0x10bc090828d0082)) (q (w 0xc143cf804d0a36 0x15e42f8886680fb 0xd6c1ac858e82ab 0x74e27c804c836f) (w 0x7ec08441f385ba 0x70c11a87ec840b 0x23406f818d0026 0x4e09180e1057e))) (q (q (w 0x12ca018c2a30061 0x27541f3408d899e 0x4c15d40df87c6 0x3863ab846a8027) (w 0x1b6a0c6c2630dbd 0x1ba20e1c71501f2 0x8d616282c908ca 0xf5a13dc48904f5)) (q (w 0xac436e82938bc2 0xb6e15986c904c6 0xc427d839309b1 0x25f40be85ff0546) (w 0xf5c12d853f0bda 0x7a40f581ed0af2 0x1abc38f810902fa 0xb6c36e82b30d92)))) (q (q (q (w 0x98454940318562 0x1b2424d860f0cda 0xc439881f10566 0x89a018c2b10dba) (w 0x1b7216dc1f11516 0xbce018868901de 0x169219ac5db0b41 0x66c190807912ee)) (q (w 0xa74519434b9462 0x7b400d820b12ce 0xf7c0f3812103d6 0x5f42bc81ab0f02) (w 0xff428e85390ab6 0x11ec08684a886b3 0x1641a9830b08d2 0x6ac182881f06b2))) (q (q (w 0xbcc38b834b0e5a 0x1c7c37682b50482 0x1b7401886890d5e 0xd62086c2db0e62) (w 0xad403182f38482 0xa2c14e850a8697 0x212214ec11b0572 0xa7421783f90416)) (q (w 0x2ae1fe851d0156 0x1c7c376834b0e59 0x1b7401886890d5e 0x14ea14ec10d0c66) (w 0x1684090871701ce 0x15e429780310d12 0xd2e018868900c6 0xa741a589c90db9))))) (q (q (q (q (w 0x43636e810d0c66 0x1f64282839707cd 0x4840f4871701ce 0xff429c85cd05ea) (w 0x1abc38f86ed00ea 0x1bf439880310d12 0x1d417982b4853b 0x43437e829d0e5a)) (q (w 0x1abc38f86ed05b6 0xc636e80310d12 0xd32086c13f0c65 0x7c4416429d80ea) (w 0xbce16e86ac85b7 0x89a1a5c6d10941 0x7c437d43599052 0xe3603a868286b7))) (q (q (w 0x13d217fc2ff0ba9 0xf7a13ac27509ba 0x1c741c9c1570b46 0x51c0f481f110c2) (w 0x14d405d822b0316 0x1c841c943e38176 0x8ac0c5814707c6 0x7ac13880bb0a6a)) (q (w 0x536052814c8727 0x26641bf842d081d 0xeb63da83ac87c7 0x2121afc7c506bd) (w 0x105c223408587e2 0x111e1638586885b 0x18c0f787410241 0x3ec01f85c08917)))) (q (q (q (w 0x1286131867481f7 0x26da216c1eb0859 0x1292260c9ab0052 0x9e424484a914c6) (w 0x191c05c86be89b3 0x18fc13886de89c3 0x13b44a7812089eb 0xe0c11084ca89db)) (q (w 0x13e611582168443 0x1ada282c4a10d15 0x98c399418d831a 0x98c1eb45218d8e) (w 0x1bea2b6c7190a6b 0x196a2c2c68700ea 0x11e22c3c2a3055a 0x20ca239c47313b2))) (q (q (w 0x137411f45a1877e 0x9c4345423f88e6 0xb943bb44dd8c72 0xdac20042e585c2) (w 0x169609a86768803 0x1b4c07689f50cb5 0xa8432f45d593d6 0x177e0d585268bb7)) (q (w 0x18822f6c13d0c51 0x290c35f4627827a 0x1bac41485cc8c8b 0x148232fc6ab0e3a) (w 0x20d2330c2bb141a 0x14423469b91e2 0x1ab613886368d3b 0x97c4b381a30a15))))))) (q (q (q (q (q (q (w 0x1b409241a384b6 0x30c50746b18352 0x6440c384248d7b 0x9ee169827a830f) (w 0x1b5a368c8010575 0x1b1236ec6d9080a 0x6ac3ba46f1909a 0x24642fa82d48dfb)) (q (w 0x1c062e5844a8beb 0x1d32382c54f0361 0xdfc3b2470781ce 0x274c0c989ee8e17) (w 0x25cc52a470d939a 0x1cb621b87388e2f 0x1732398c0f90789 0x1a24319873980c6))) (q (q (w 0x7bc39c46898dda 0x1ce615686668ddb 0x1c3c38f83090e05 0x199a184c41b082a) (w 0x1a1a381c64b0276 0x183a3a0c63100c6 0xc5c48f474d9052 0x1d5e37683fc8eab)) (q (w 0x7ac4b582a510ad 0x1c74355868703da 0x9fc113864f0dd6 0x251a152c3fd0b06) (w 0x17f41e84759889a 0x45c14d83588bfb 0x44412b8219015e 0x5041e585fd055e)))) (q (q (q (w 0x143ac819d0566 0x21fc19d8a2907aa 0x944a3817f07a2 0x25041e840af8fc6) (w 0xbbc44880af0826 0x175409e8552815f 0x446026842f0a36 0x290419683cb112d)) (q (w 0xa8c47e82a503d2 0x160c026851b0022 0xf5408e80af07fa 0x27e408886768023) (w 0xf0415983d50022 0x250a008c2af0bfa 0x9401640af8bca 0x1a0c0778710804b))) (q (q (w 0x446151877e805b 0x11da06bc0d7106d 0x1342027c325009e 0xabc32c41418456) (w 0x7ec084838b0cb6 0x676337813f0c32 0x19bc0ce86ad07e5 0x1c49789cc833b)) (q (w 0x26ac4988962800f 0x15fc0dc42a59352 0xcee2eb8317065b 0x5140a488f30d4d) (w 0x1b24157803086b3 0x7b4136860e8063 0x11de2b7863284db 0x11dc018c2610061))))) (q (q (q (q (w 0x12c33644778ca2 0x19440188477027a 0xc40f7810c8063 0x4fc09a86888097) (w 0x12c018871f0d5e 0x24c1e2403187fa 0x1342d980f3085e 0x95414283f88097)) (q (w 0x3ec08f410d885e 0x11de26784a281f7 0x108c1ff44d18ca6 0x10e426880311136) (w 0x1e8c16b83b10c96 0xee441a83171282 0x108e32183c10ca6 0x163417d81d90f9d))) (q (q (w 0x13540c581bd02ae 0x117c24e84690466 0x10e423e84a312fe 0xcbc32486410c76) (w 0x174c2e1817d0bba 0xf04329864d07fe 0x193a119c8350616 0xf0419c82331066)) (q (w 0x8ce3258835077e 0xd3c1e083b9073d 0x8ce20786430466 0x119c11881bf0c29) (w 0x17fc2e984e709f6 0x5f41ff838f0be2 0x133c1f9808d08da 0x190431d883308f6)))) (q (q (q (w 0x192c2028653065e 0xbec23b864e85f7 0xefc32582330062 0x193441a83c10ca6) (w 0x4ac2e686388467 0x190431d800b03d2 0xff44db80590c92 0x190c11987a3062a)) (q (w 0x22cc4a4400b906a 0xffc2e9800b0c9e 0xc2c175864d0782 0x2e32182330f46) (w 0x2c16884230c9d 0x6da005c3c10c86 0x22bc251834b09aa 0x10e432486410c76))) (q (q (w 0xff42c182bd03e2 0x194c0f8897f04de 0x6de325800b0782 0x193c119c4890b41) (w 0x6de41a83c1036e 0xbe4157838b0c79 0x122420685450396 0x60c27342fb83d2)) (q (w 0xbec0188183899e 0x23c421b83c10ca6 0x6dc41a84890952 0xda42a088ec85f7) (w 0x133c0e386130a16 0xfb4457858e838f 0x18ec11881c7011a 0xde42f586490c82)))))) (q (q (q (q (q (w 0x502046c4430322 0xfb424286130b1a 0x18ec04684fd09f6 0x17fc26786490c82) (w 0x6441bc85eb02fa 0x100c4a4408d8886 0x22641b283b1096e 0x17ac273808d0c8e)) (q (w 0xfcc0be83790be2 0x20d41978031099e 0x194c0db841d08c6 0x23617d864f0782) (w 0x2344ab83b111a5 0x6dc1dc83bf0782 0x1ec1f3408d85f6 0x1bb430b407b86fe))) (q (q (w 0x18ec18c8637027a 0xac431c86490c82 0x2c046864d07fa 0x50403d86468283) (w 0xfcc01883fb099a 0xf0432982af11ce 0x5061bf87b080f7 0x13ec21b88250c9d)) (q (w 0xc20dbc4e70e7a 0x6dc26684cf0282 0x147431f83c10ca6 0x5f42ff85f107fa) (w 0xa8c046864d00f6 0x185a0a0c07b0c7e 0x1fec31b81b7827a 0x193400581ab010a)))) (q (q (q (w 0x1ec31f82a3011a 0x6da005c1410c8e 0xaac113407b83de 0x2364108030810b) (w 0x50610689c51369 0x1b1a0dbc9990061 0x2a0e3c64f017a 0xd2e0a782fb8172)) (q (w 0xc21b4c2d71499 0x2b4018439f8996 0x100c25a839e815b 0xbec4f9442386ca) (w 0x1106220850a8887 0xc222fc13d0cdd 0x3241ef44778d3a 0x1b6c3bd8226896b))) (q (q (w 0x1bcc07786ce8997 0x13f60e2853c89a3 0x1ad22a9c8c10e55 0x120c259458d81f2) (w 0x151401843ef87de 0xdfe1bf80308907 0xc210cc2190061 0x131c018421b8436)) (q (w 0x131626280308967 0xc2263c4c90061 0x1e14018440d881a 0x104e25784128993) (w 0x89225fc4bf0061 0xddc0184225895e 0xdee1bd803086ef 0xc21bec37d0061))))) (q (q (q (q (w 0xe0c0184385870a 0x136e26d80308707 0x16e210fc21f0061 0x12bc2084545895e) (w 0x168642980308823 0xc22dcc89b0061 0x1d2c01845d791a6 0xe661cc80308bcb)) (q (w 0xc22fec9390061 0x1ec4018461391aa 0x194635480308c67 0x23921f5c3eb0061) (w 0x255c018466d895e 0x1a764b880308d13 0xc2354c8fb0061 0x65c01846ad933e))) (q (q (w 0x180e3018030832f 0xc2357c9850061 0x1e8401842c18582 0x1b264e580308d6b) (w 0xc238fc86f0061 0x14c018473d932a 0x1d2e502803080a7 0xc23acc8730061)) (q (w 0x28f401847639116 0x1d9e257891a8ecb 0xc23b4ca270061 0x1464018476d9386) (w 0x130e25784c28a33 0xdd23bbca950061 0x2a6c0184375895e 0x1dbe3b780308eff)))) (q (q (q (w 0xc2006c00d0061 0x9d40184037806e 0xf8e1f1803084eb 0xc23c0c9370061) (w 0x8fc01842218442 0x1e164ed8030847f 0xc2238bc7170061 0x1c2c0184309895e)) (q (w 0xc64c48030895f 0x952385c77b0db5 0x182c026477b8542 0x98412a460b87e2) (w 0xffc2028a2a8f1f 0x12c625884fa8f23 0x1e5613a840f0ec5 0x82447b82370975))) (q (q (w 0x127211bc3fd0a3a 0x1b1a17fc49f05fe 0x239a01ac64f006a 0xf0436583f30786) (w 0x126c4b58920893f 0x201445286b70d8e 0xb6433a86c30b1e 0x39c35d842f03e6)) (q (w 0x1b041f384c30ece 0x5f42bc86b90d1a 0xea41b3836503a6 0xf441ea863d065e) (w 0x1342d683f70d7e 0x74e32c849f004e 0x4dc30f81ef07c1 0x74c1ea814f0cb2)))))))) (q (q (q (q (q (q (q (w 0x12b436341d3893e 0x13ec0f4849908f6 0x139c21b82ad07c2 0x17fc0e986cb137a) (w 0x74e32c817d0be2 0x13941f988e70276 0x39c1f286ba85b3 0x4f430f885700ca)) (q (w 0xfdc1d486bf06ca 0x18f4026851b0b5a 0xf441ea802713f6 0x74c16c86cb0782) (w 0x16ac1bc42d98cea 0x74c09882d886cf 0xb6605284c683a7 0x187a1f2c203098d))) (q (q (w 0x1a34360813d0eae 0x126609886750d72 0x233a24fc2630575 0x7b452944c391a2) (w 0x1e5e076874e8b1f 0x1ab6356877f0e95 0x1ab40db80370d91 0x1ab63b6840e806f)) (q (w 0xdc1bf83b705e2 0x34c21786748d93 0xf9c07386c90162 0x125c27740d386fe) (w 0x1f7c3a2834908ca 0x19cc2bc857d0b36 0xf0436583c311ce 0x1b1421584a50d8e)))) (q (q (q (w 0xc5418d86bb05ee 0x13341ce82d51212 0x196426382d70602 0x1aa405286b7076e) (w 0x34c3478769013e 0x1dbc1f3830b00aa 0xde01b840306fe 0xde202ac4cd07c9)) (q (w 0x9c42b740d38bd6 0xc062ec804c85ef 0x1b2a1a4c36b0975 0x1d143cc84e9049e) (w 0xf9623e8790873b 0x1952215c1c10361 0xd9c1d444978276 0x19f41b280b109df))) (q (q (w 0x1dcc1a7457d8766 0x28941ef42e585ca 0xc022bec57d0162 0xabc08e82d706ca) (w 0xed62be83b50162 0x3722bec8290579 0x961da80a3004a 0x9206ec40d1345)) (q (w 0x14141a140258766 0x4a401243b58d0e 0x4a60b889a0804b 0xa722cdc2470c1d) (w 0x3242b545d98ea2 0x6ac07046c98dc6 0x1dce36682c9058a 0xc1440f897d0469))))) (q (q (q (q (w 0x2294377477f88c6 0x207c11a847b0716 0x1dfc0f48463060a 0x1dfe49f83ba846b) (w 0x204a3cdc0c90601 0x1c5a3cec2c70592 0x1cc23d0c40d11ea 0x1e72398c2c7058a)) (q (w 0xb0c2ec479d81a6 0xc843d145d9858a 0xb1c161879a8f47 0x1e6c19186e28f37) (w 0x1b823cdc2350dd2 0x19e23cdc79b0bb2 0x19723d2c79b0562 0x168408b86e50106))) (q (q (w 0xb54111809b014a 0x7340e784d90582 0x1c3417c81a102c6 0x90416284830986) (w 0x1ba43d286cd081a 0x122438b4083846a 0x1e7411a86e90106 0x20c15886cc8107)) (q (w 0xd32041c79b0cf2 0x1e74366409b8ea2 0x5c43ae8428822f 0x73637382c90586) (w 0xd7437540838106 0x19020e7c6ef0106 0x16ac36483c91152 0x19e40be857906f2)))) (q (q (q (w 0x73c15880830dd6 0x19c09b86228107 0x17642ce8679069a 0x73e16282c307fe) (w 0x130208bc083022d 0x7360e68223881a 0x45c0e786e10482 0x8d604187730dd2)) (q (w 0x15ac05e81350c81 0x8d61b382350dc6 0xd9c37481cd0d91 0x8d433c8773022e) (w 0x90404181cf0dc2 0x34e06984bc8107 0x1dca08bc3270d41 0x1ba404186b9055e))) (q (q (w 0x1342d683a4839b 0x1b8a0e7c2c70586 0x7360e681cf0eda 0x19e2018c7a10061) (w 0x1b9436687310566 0xabc04186b9039a 0x20c35c804d0b66 0xb1c16480d2839b)) (q (w 0x8bc21640d3839a 0x11b430783430aca 0x1bbc320827101a6 0x73c37183c10786) (w 0xb2c16386950592 0x1b32069c41d039a 0x12ac0f482af11fa 0x1bba041c0830d72)))))) (q (q (q (q (q (w 0x20c37588870782 0x160c28b8735086e 0xb2416183fd06f2 0x1b8a041c0d30dce) (w 0xca2041c083039e 0xa4423982790fc6 0x13141cf873d0476 0x1400185e5032a)) (q (w 0x2340bf840d0052 0x34e206869c8053 0x146c27582a709c1 0x15542ac8745073a) (w 0x4f426682cd03c2 0x80425988e70562 0x17bc0e581e90eb2 0x9e404e84a90342))) (q (q (w 0xf0c3c282d50d12 0x59c01480d3070e 0x10342f28195086e 0x2340bf8003000a) (w 0xc27881968007 0x2340bf85e5081a 0x1c5a014c0dd0007 0x65e20680dd84f2)) (q (w 0x27423082cf0c05 0x11cc10c87630732 0x10340cb80570c26 0xa404685e5032a) (w 0x87c0b182c080af 0x1034157814b0372 0x15c04680290006 0x94c27884b28007)))) (q (q (q (w 0x17940468003081a 0xe20680dd0052 0xbc0a583250d69 0x124c0af886908c2) (w 0xec414b4029881a 0x15e171891c805f 0x175c1e084f10d69 0xc206802f098a)) (q (w 0x15c45082cf005f 0x1a743098003081a 0x34c0174057881a 0xabc00481b8805f) (w 0x64c51f88ef0eca 0xb9c30184ab0ca2 0x103416788e10606 0x15c0e884710006))) (q (q (w 0x14aa004c0d3032e 0xf5409582cd029e 0xabc0c0816109c6 0xbbc0d081670eaa) (w 0xbac32882d5124e 0xbc1a98059081a 0x15c23880030012 0x138a06ec0d3032e)) (q (w 0x21a2095c16108aa 0x1944218812b001a 0xbc47a82eb01ba 0x744069800905aa) (w 0x1034001819700ae 0x2618d82d48007 0x361f48977021d 0x13e2017c38d13d1))))) (q (q (q (q (w 0x17041288a07007e 0x20c29c85690816 0x34606885ce80af 0xbc41db837f0005) (w 0x1d2c0a681b681a7 0x1c5c13c800300a6 0x1982029c40d01a6 0x173206ec17d0af2)) (q (w 0x7940a1859b0d82 0x1e9c1fe837300ea 0x7a087c08307fe 0xe2c3618439027e) (w 0x1e9c3ed81e51406 0xd0c47381f107fe 0x21b409f88e6803f 0xcac1a1801f00ce))) (q (q (w 0x1cc0368502803f 0x11415c40678106 0x1a1a095c0830e9e 0x1b6c095814d8562) (w 0x259c03381e70506 0x92c1c58091045a 0xd8c3998521049e 0x7c38e86ab0d8e)) (q (w 0x1e9c1bc87990656 0x1b6a00fc0dd07fe 0xac4385412b8562 0x14843a6812f02c3) (w 0x114090418181ba 0xed415c85a303ce 0x8b44b3896d0302 0x146c089824f0122)))) (q (q (q (w 0x3741c587990f4e 0xd8c1bc83ff009a 0x1ccc36386ab0e3a 0xe0a089c0830a42) (w 0x1e42da89410826 0x26dc17583c700ee 0x9c4358a7b0c9e 0xf7c2e080b10172)) (q (w 0x1de026851b0d8e 0x92c15c822d0a15 0x1dc0ee8069049e 0x1e640f5882903da) (w 0x1c741bc80dd0716 0x148439986c70d56 0x9a03bc0830226 0x77402b4079936e))) (q (q (w 0xf7c1fe860f00de 0x10f427340578192 0x60609b88288227 0x50c0a48a590d45) (w 0x65626d84c68327 0x2320cbc5670499 0xae069802b05e2 0x193c13389330ac9)) (q (w 0x1b1c1e083c30e66 0x532069c2f1055e 0x99c2b4824f0172 0xf0c399864f07fa) (w 0x34c0b386c70782 0x4bc31840d3855e 0x143c243414d8cd6 0x5419980430392))))))) (q (q (q (q (q (q (w 0xe9c08a84ff0126 0x14b43e1811f07ba 0x15e42bd852f0b5e 0x95208ac08307e2) (w 0x76c2df41b98e16 0x132c293851b0393 0x19ac36d8687009a 0x42c07381cb8e16)) (q (w 0x16fa07fc0ff020e 0x8240de818b14b6 0x149c0dc84cb0a36 0x1aac026842f0a02) (w 0x19ac36d86870e3a 0x103a083c0830e16 0x27c0db84770ed6 0x10ba04fc0a7014a))) (q (q (w 0x62c50c40a58192 0x160c28e82bd0576 0x42e07f83e6814f 0xa8c1a341b9870a) (w 0x1a1c2c284b4839b 0x74627b8468839f 0x742083c47f020d 0xd9425d83e90616)) (q (w 0xd1c1ff85d30216 0x83407f872b14ce 0x74651681b90db6 0x3241ef877d0601) (w 0x1c24158868706ca 0x78615786c70702 0x82a0e8c1d10d8d 0x1a1c0918121018e)))) (q (q (q (w 0x13428d86db0d56 0x124429142198106 0x20c1ff87a70bce 0x77410c8966845f) (w 0x59c12b82590c1e 0x22c1598687045e 0x2a4051871d0d56 0x8dc53383810e12)) (q (w 0x78436d83650e56 0x28b40f081d10372 0x1b1c0e780a38216 0x2a638482b1055e) (w 0x2a40e7c38107cd 0x101439540a981fe 0x193c05d837283a3 0x41a0f0c7090df6))) (q (q (w 0x28c0f042198276 0x2a404582190d0e 0xe0408540a38372 0x42e09a80a38146) (w 0x1c22051c2b30145 0x28c01a81c7039e 0x2a436d80ff0216 0x5842be40358372)) (q (w 0x5f42bc8133025a 0x2a6130827c8147 0x98405486730299 0xacc363817d0af2) (w 0x28e09580a30c9e 0x28c34382a30915 0xd415786db0386 0x4f431880a30d0e))))) (q (q (q (q (w 0x193c130854a8153 0x1b1c221813d0c62 0x28c343813b0152 0x3fe04187568153) (w 0x1a1c05489d7085d 0x15d2085c0350146 0x19ac38a86870e82 0x4fc05180350152)) (q (w 0x1a1c08584430257 0x22c083410b8146 0x42c36382af0146 0x110c21741078152) (w 0xabc0e5410b8d8e 0x2a401a868713ae 0x275c095810b0146 0x28c05480350d0e))) (q (q (w 0x149c0ed82268147 0x42e04187ee8153 0x2095c0830a11 0x20c28740018106) (w 0x5360418510825b 0x141a0b0c0830a05 0x20c4b441b98106 0x5ae041816a838f)) (q (w 0x28220e7c0830c29 0x20c2d141e18106 0x8d604182b88433 0x85a105c0830415) (w 0x20c2e642178106 0x1f6041807c846f 0x4a055c0830155 0x20c37640138106)))) (q (q (q (w 0x94e04189448477 0xff2041c08301f5 0x3ee363836312a6 0x14bc090425984c2) (w 0x12cc18f86c684cf 0xfec3cc84cd0e3e 0x1c94138840f06f2 0x135415581ce84fb)) (q (w 0x15941fd825509ae 0xcbc35580530e4a 0xf043998271106a 0x1cca0e7c3c30c9e) (w 0x2e4363427d84fa 0x146c2c18013055e 0x1c7402683fd0a52 0x1a1a01ec03d0d56))) (q (q (w 0x16d401e860f0302 0x9c4051827d01a6 0xf0c32783c10e66 0xf24327403d839e) (w 0x3ec13085210147 0xabc363803d0162 0x33c03b868681a7 0x33e157803d0792)) (q (w 0x26fc3c684f10e65 0x93c2638167099a 0xde41fc87990406 0x2c4067864f04c2) (w 0xabc363803d004a 0x1541fc402581a6 0x148405883b307f6 0x1b1c01e83c10e66)))))) (q (q (q (q (q (w 0x1a1c2c283de80ab 0x2c4012805501aa 0x4642ea4025807a 0x15608c834a807b) (w 0x1864332865701fd 0x1b5434880fe819f 0x44433b40d38c42 0xa1c15e40d58c36)) (q (w 0x160c2ad812101f7 0x44602683fd0a36 0x149a0b3c5791419 0x1604205418181d6) (w 0x17cc32a41cf8192 0x1b6429a872e84fb 0x83c12842878d8a 0x1745168a7c8523))) (q (q (w 0xa5e4bb805d02a2 0xcea153c75d0fb9 0x1d3a027c489009e 0x8dc1fe42b981ce) (w 0xb0e0de892c8583 0x4ec31f42c58316 0xb2609e8310858f 0x183c155826f0a15)) (q (w 0x5f42bc890b044e 0x19dc486863e8597 0x4f430d42cf8d9e 0x72e23f81ca85c7) (w 0xa2a0d7c30f035d 0x10ba173c289008a 0x472122c501048a 0x83429982ef936e)))) (q (q (q (w 0x142a178c1c30db6 0xc8414b430382c2 0x11ca187ca2f052f 0xb7404d431f925e) (w 0xc9e1e486388137 0x55a066c1b90199 0x1034477432f8432 0x6e60dc85908667)) (q (w 0xb620cec19d0cd5 0x89414c42d98706 0xb060f882c0844b 0x10ba19dc9b9076d) (w 0x6410e434b81e6 0x11c070434d802e 0x1cec3214367808a 0xe16151878e8703))) (q (q (w 0x207412882030845 0xa7c2e3438782e2 0xe761b38120871b 0x18321cfc37b0f01) (w 0xd42da43a58192 0xec609d803c874f 0xece0a2814303cd 0x19da1dbc4990cb1)) (q (w 0x7ac05340818102 0x4240d583fd07bb 0x85a1fdc2a307e3 0x16f2142c22d050a) (w 0x259a204c409029a 0x4fc31044239216 0x10c627a83f2885b 0x161c1b044398dbe))))) (q (q (q (q (w 0xc143e184390276 0x3e43a743618dbe 0x189c276436186c2 0x146c36a807501fe) (w 0xc1440f8359009a 0x146c17a83610006 0x17b427642f5809a 0x1c3c34f807501fe)) (q (w 0xbd617a804d0a36 0x3042fb8a910661 0x26dc08e836b0746 0x17a402c806900de) (w 0xc142b983350b66 0x18fa198c0f9009a 0xbd42684359885a 0x3fc393835886c3))) (q (q (w 0x1bfc29a86ba86b3 0x8642b043a38d9e 0x17c11682168873 0xf7c21783f900b6) (w 0x55431f405f84aa 0x3fc310813f02ab 0x1b5434886df02fa 0x394442443d81de)) (q (w 0x46415a40e5869e 0x23f43a384e6869f 0x12a425281e9086e 0x21942734461899e) (w 0x18142c1874511fa 0x118423d84fb0c0e 0x1c64230c4cf0546 0xf7408444698da6)))) (q (q (q (w 0xfc4389447387fa 0x90415184690f42 0x1b4c17a86f30e1e 0x98c14942f5887a) (w 0x1b4c38c82f50d7e 0xc4c02542f5887a 0xfc611a850a8627 0x1d3c1b9811b0581)) (q (w 0x1a4436786db087b 0x3fc31044698daa 0xd0c09f84f488ef 0xbd436d847f81a6) (w 0x6ac0a385c68907 0x9ac14f8309051e 0x28344db81f10662 0x156c2f480590ef2))) (q (q (w 0xff418283350b06 0x3e4120833f083a 0x72c09e87408663 0x18d2243c119066a) (w 0x283403182a108be 0xcc41fe83350b06 0xbd41b08483090e 0x191c17b86288663)) (q (w 0xa84331813b027a 0x1c641fe8583141a 0x120c19882f78e2a 0x16419a433185ea) (w 0x1b6c29082f108bf 0xcc41b082f50d8e 0x19bc09d826485e3 0x7ee36f81fb0936))))))))) (q (q (q (q (q (q (q (q (w 0x4fc4738443032d 0x3e410681fb0c6a 0x1ada0cbc6df0d96 0xcc4178819706ba) (w 0xd4c300811c832f 0xcd42d98059136e 0xd840cb80f9009a 0x1c541ae86be832f)) (q (w 0xcc40cb81fb8e32 0x324177419785ea 0xbbe19a857300b2 0x18d2178c13f0c49) (w 0xa84337813d13fe 0x1d7c401828c8663 0x1cbc1988a0d0af2 0x121c36d433181f2))) (q (q (w 0x11fe17a847f066b 0x1e1c14786a7065d 0x105c20c849c851f 0x474060828f065f) (w 0xa7c02c85dd136e 0x5f42b9826b04de 0xd0c13f81f10222 0xcd423f80f90662)) (q (w 0x9040cb82f50006 0xbdc369428f86c2 0xa147c2f5051e 0xbbc3654197832e) (w 0xcc622f89b685ef 0x15cc15080c100f9 0x1a3424c86c50cb2 0x98c135826f0d82)))) (q (q (q (w 0x1dec32c407d81f2 0x1f417783358932 0x120c17b8331023a 0x7ec1478361032e) (w 0x16fa03ec2f5051e 0xff429c81190622 0x82c2118108832f 0x1d403786f50d2e)) (q (w 0x2a615180a883f7 0x18d2147c12d0a9d 0x1c8435982ef81fe 0x82c135896685eb) (w 0x1d3c0888255018e 0x1d2a17bc07506e6 0xac0db80a11012 0xcb2050c40d00a6))) (q (q (w 0x27446d8a350a8a 0x1a6c1dc883507d2 0xcb618d8834813b 0x28342bc807504cd) (w 0x1ccc1f480e70546 0x1bfc36f832d013a 0xae41f4409d80fa 0x9fc0e542678d9e)) (q (w 0xf0c4bd800a8573 0xcb403e809d04ce 0x4fc536409d80fa 0x47437f82f506e6) (w 0x3fc21689f884cf 0x1a4436a811906e6 0xcb604e82f58d9e 0x99e04e826708c2))))) (q (q (q (q (w 0x7c44148a8f0cd5 0xdcc08880eb0176 0x27408e80750e9e 0x176a04ec32d04ce) (w 0x3fc13f8625027a 0x27437a86970df6 0xc204ec267065a 0xc603e809d0142)) (q (w 0x21a4014815f05f1 0xc6c0bf808d11c2 0x1464050891f00a2 0x1f40188117081a) (w 0x46415a809d081a 0x732014c07d061e 0xe4c1394031841a 0x62c1a381eb0412))) (q (q (w 0x16b4151810907ae 0x4740be804d0af2 0x22442db808b01a2 0x1f402e84130482) (w 0x236014872f0dbe 0x27648a84510549 0x2ac14f81a70511 0x227c07a801704be)) (q (w 0x4741d2840b0b82 0x146c3cc851d013a 0x1341bc83fd041a 0x1b7c397808d0d96) (w 0xa420987210d66 0x7842a48176802f 0x52a046c06f0432 0x224402e89a901a2)))) (q (q (q (w 0x4440468226813b 0x2342a1822e811b 0x2360d5826f04d6 0x1acc36f88030719) (w 0x21aa050c2310e42 0x1741bf809d14f2 0xd7c0a885b88157 0x48a068c0ad0d52)) (q (w 0x6ac0534117818a 0x2a24355414b83d6 0xdec31941438286 0x4b405b837282a3) (w 0x194c4b5810912da 0x3d4078866f0276 0x1b7c37f874f01d6 0x5f42bc87210d66))) (q (q (w 0xf0c433800a82bf 0x5de0be85f10af2 0x5dc44784370305 0xa4209815f11d6) (w 0x1bfc21e873282bf 0x259a0bbc7210d66 0x48407d83b30416 0x48c0fd842e82ff)) (q (w 0x13428d817d0af2 0x46428f85848307 0x23400d85e6839b 0x7c438e872b07ae) (w 0x48407d83b301e2 0x5dc2348183039a 0x15e428d855b02be 0x10740be804d07fa)))))) (q (q (q (q (q (w 0x95a00dc0290482 0x87c16c83e3047a 0x3442dc80df14f2 0x2374056874b06be) (w 0x65c067408d86fe 0xbd41ec813b027e 0x46404688eb015a 0x299c15180a6811b)) (q (w 0x4440f881eb0e3a 0xff40468469039a 0x1f400d82410052 0x17c449488aa8037) (w 0xf6443e8352811b 0x29e02e82d3062a 0x29c0be808d002d 0x104c44888eb013a))) (q (q (w 0x46403e801b0052 0x4f428f80d2802f 0x22441d3827f0b0e 0x6c209807d00ba) (w 0x13d200bc0170052 0xf3416a8a1502a2 0x161c0068255062a 0x361fe851d00ba)) (q (w 0x39c42b86110c2d 0x4f41ec837b07ce 0x13428d800d0276 0xa447580ab023a) (w 0x6c08c807d002e 0x3408c82b8801b 0xa8c1ee401b8b0e 0x1b6c38e8a670212)))) (q (q (q (w 0x147c163407d87fa 0x7c43bc80a104e2 0x15e42ad807d141a 0x90420e817d07fa) (w 0x3400b80290036 0x5e552876e801b 0x602006c00d069d 0x8440b5401b8542)) (q (w 0x3bc28f8714811b 0x69c2408466813b 0x8240b5822e8143 0x177c1a380f501e2) (w 0x1cbc35987211006 0x1014182881f0142 0x29e18b88308143 0x11ec15381d90f21))) (q (q (w 0x7a425584a9086e 0x146c0e4801a8157 0x4f4177401b809a 0x1b7c084801b0cde) (w 0x13f2056c7210d66 0x13cc27d826f07ea 0x161c32d8255044e 0x125434884310276)) (q (w 0x2b448584cf0bfe 0x3460be857908c6 0x129c29e84370e6d 0x11ec0e283370e06) (w 0x7a40c5801b04e2 0x4241eb84f309f6 0x133c48580d10546 0x15e42ff8517015a))))) (q (q (q (q (w 0x1254006817d06f2 0xa8c05040d188c6 0x3439486df0e5e 0x120429f40a181a2) (w 0x84c2c3855f09f6 0x13d4131826f0276 0x2641f986910daa 0x17fc2f5890b0972)) (q (w 0x5f41bc846d0af2 0x118426786d90dba 0x28600680d10142 0x18d400d813d0339) (w 0x1ccc36f8109040a 0x1b5c25186da8037 0x1aac29e40d1899e 0x954135818b0a3e))) (q (q (w 0x13ec0e284f3066e 0x133c151817d0bfe 0x1d82069c1090036 0x10142368113071e) (w 0x714069847d0e4a 0x62c13584fb066e 0x95427985f10bfe 0xa8c267817d0212)) (q (w 0x34050801b01a2 0x2860b687888037 0x432067c13f019d 0x3463c986590192) (w 0x34e04d811b03e5 0x199a06fc1390cdd 0x5342d340f1951a 0x4f42c340f586e2)))) (q (q (q (w 0x27c06b869281f7 0x20d204fc05d06fe 0x14bc0b340d78466 0x5da086c2a30e86) (w 0x35e19f800d01ae 0x546365824504a9 0xf5c47e80910589 0x1e7c2bc858d051a)) (q (w 0x3e415185310a5e 0xc5c183805082bf 0x1644b18353064a 0x434058815f0242) (w 0x35c37f82d10e66 0x54412087210036 0x1b7c151871901f2 0x62c06082c281af))) (q (q (w 0x10bc293850104aa 0x90406b811d0212 0x1c6415180f902a2 0x35e00d87210dbe) (w 0x1a4436a813d08ed 0x4ec323410d807a 0x3e412a815f84e2 0x59e01e810d0546)) (q (w 0x1d3a053c0a706a5 0x29a0b6c0d702ce 0x146c058812100b2 0x59c367804d085e) (w 0x8ac3878786814f 0x3bc0f681eb0122 0x424217850104aa 0x29c15181670482))))))) (q (q (q (q (q (q (w 0x29e00d80d702da 0x71a0aac13b02a9 0x7e43b8815702ea 0x1b4c15581550386) (w 0x127c36a86910dae 0x19141c5853504c6 0x5f42bc890b007a 0x6c06b874f02cf)) (q (w 0xb520b6c00d014e 0x2e431f83bd1276 0x2c419d82e10d6e 0x24402080cc82ef) (w 0x140429382710d1a 0x5dc15183d70a6a 0x16400a816d0746 0x146c0b3842f0242))) (q (q (w 0x29c0be804d0af2 0x35c00d800d0742 0xd0c10c88d6814f 0xb2a066c6910daa) (w 0x71c0b0815703f2 0x4740668123018e 0x15e4485804d0a36 0x3dc0be86910daa)) (q (w 0x7d404240cd81e6 0x1b4c0aa81c3019a 0xf5a066c03d02fa 0xf406680f902be) (w 0x29c0be857901ae 0x4ec09f8986819b 0x13428d811913f2 0x33409080a9085e)))) (q (q (q (w 0x29e053804d0a36 0x12c1e283ed01e9 0x16cc035830d0892 0x13428d8121002a) (w 0x17ec1a9406b885e 0x33623e89d08153 0xefc05480d78db6 0x48402c806b0d9e)) (q (w 0x1342ee851b021a 0x1b5c36986d902fa 0x29c00686910dbe 0x191a035c3a10036) (w 0x1c6412a82710762 0x48207ac2a301f2 0x24411582150872 0x10bc280851b028e))) (q (q (w 0xa8c07a804d04aa 0x1ae00d824100d6 0xf40aa80cd0385 0xf60be86df0bba) (w 0x18fc305813b0cb5 0xba405440cd90ae 0x33436780d70153 0x1b6401e812100b2)) (q (w 0x47436f86d70da6 0x13428d817d0bba 0x149c0ed8120807b 0xf4151810901ea) (w 0x34035804d0a36 0x1434126403d814e 0x284285406b82b6 0x1ac0628235042e))))) (q (q (q (q (w 0xb1a035c0f701e6 0xaac035842f0172 0x634485849f0b0e 0x1b7c36b86d30d6e) (w 0xde43cc86d50d22 0xf4006817d0af2 0x3e42b6406b8036 0x1ac15185df0c8a)) (q (w 0x29c0be8579050e 0xc2c1f4403d807a 0xd62035c0e701a6 0x103c2d085b906ca) (w 0x47403586cf0a76 0x6c01e80e70e96 0x16b436b86910daa 0x29a2035c00d009a))) (q (q (w 0xb2a04fc74b013e 0x1a410c816112da 0x2860be85791216 0x5404f811d0182) (w 0x146c035842f0242 0x46401e801b009a 0x3436f86910daa 0x29e4b682bc813f)) (q (w 0xf72066c0e70e95 0x34c37f83211006 0x1c8439483e90616 0x42408e80e70482) (w 0x34e15180cd07fa 0x35e20d841909f5 0xde428b819305ed 0xa8c0be85ff01ae)))) (q (q (q (w 0x16e41b283a881e7 0x1640cd840f0b42 0x3d602685ad07be 0x3d408d80c702fd) (w 0x9c406b80f30702 0x146c2ad80d304d6 0xff412a85790bfe 0x33408e817d009a)) (q (w 0x6c00680e701d6 0x31e04f82a3007a 0xa2c10186ad036d 0x5c37f40d38f3e) (w 0x34c298812100ea 0x35c3c340d38546 0x9ac04880f3837a 0x1404293818b0bfe))) (q (q (w 0x4240be8255085e 0x34e151824101a6 0x17fc060822b01e5 0x10bc28085270316) (w 0x474084817d04aa 0x27c15180c701a6 0xf400d800d0482 0x27e035842e801b)) (q (w 0x27c05c83c30c7d 0x47204fc00d0d6e 0x1adc035809f014a 0x334122406b801a) (w 0x27e1518255006e 0x34405685350931 0x4740be857901d6 0xf4006806b013e)))))) (q (q (q (q (q (w 0x24454c403d8036 0x1404293842f04d6 0x35c01e8151048a 0x5f412a818b0bfe) (w 0x3403582a30212 0x42431f400d8036 0xf625f86088037 0x1ae2ad83b3046d)) (q (w 0x27e12f81f9057d 0x2182038c071022d 0x15e447e80a583d2 0x59422e40ad82fa) (w 0x4641ef81210176 0x3fc312804d0a36 0xcca05dc6970dea 0x306206844f08b6))) (q (q (w 0x12f425c839106dd 0xdcc4f48250818f 0x3460a48408819b 0xb7a069c4571225) (w 0x32406280bf0372 0x83c103810a81af 0x1e641ef825100de 0x8ac10b40eb86f2)) (q (w 0x5c40378251049e 0x4b4382403f807e 0x4941ca8045037a 0x3ce05f80c50236) (w 0x15a408f803f0245 0xbcc367403f8a72 0xc0207ac6d70da6 0x1af406880cb070e)))) (q (q (q (w 0x5c416e881d0d62 0x145c1fe856908c6 0x2f407a40d186f2 0x90404040bd8c7e) (w 0x32c0964081801a 0x954097858681f3 0x436149856f0c42 0x257a08bc2630102)) (q (w 0x15e415182410266 0x5f42bc86d102fa 0x20408b86df0546 0x45e01d83d68103) (w 0x1af40a280cb03c1 0xa0c0b8877504a2 0x4be12082b48233 0x4ce20d84150971))) (q (q (w 0x15f20a8c51f0d0d 0x161c0be8579026e 0x4620aac12f0262 0x183c3ba823104be) (w 0xff42b4855b044e 0x55402783d08233 0x3e4128404f8102 0x6a40ec896d0d7a)) (q (w 0x1114084825b028a 0x15e4106813307ae 0x17ac1fe856902fa 0x122425440f986f2) (w 0x12aa0adc643079e 0x18fa069c4a901a6 0x1884156813f0f1e 0x1c42d480650106))))) (q (q (q (q (w 0x16b41fe85390192 0x1961ed8691009a 0x4c431f85870f1d 0x19433b8071826a) (w 0x2f406485a480cb 0x9c16e806501ea 0x90436b86cf0782 0x20402685ad009e)) (q (w 0xf0407c802680cb 0x19604080650482 0x9c431843712f1 0x1b3c1bc85170782) (w 0x2040aa804f0dae 0x4d432540838482 0x4240f4815b01a2 0xad41e08027070a))) (q (q (w 0x20412080650106 0x1e2a027c04f02aa 0x160c2b4851d0282 0x19b42fa40658546) (w 0x43433b40838646 0x13c0148241031a 0x14d408b868a817b 0x90405e817d0af2)) (q (w 0x23e2014c04f0052 0xb5c18040bd88aa 0x13c2b8815481a3 0x74439240298052) (w 0x1bf415b89b4809f 0x3d6106834702e2 0xbfa07cc1450285 0xbfa086c47d0556)))) (q (q (q (w 0x5f412d82ab0bba 0xd740f8834304fe 0x40e081861a822f 0x1dd20a0c8df0895) (w 0xb9a0a1c1a503d6 0x1af408c8161056e 0x68c1e480270196 0x3d412886a70c9a)) (q (w 0x15a42ad824102e2 0x83409983fd0a3a 0x32e13083790bd6 0xff429c805b0739) (w 0x8d410783f880b7 0x172c5248175025a 0xaac45781570a16 0x5f42bc82bb0552))) (q (q (w 0x163a07ac3790a2e 0x15e415d860f0552 0x4661bc851702fa 0x192099c25f14a5) (w 0x3d2032c7230196 0x4f431081f700b6 0x55424a82bb0b0e 0x1b54348817d0af2)) (q (w 0x3427280290db2 0x9841ea863e80b7 0x1b7436b805b0197 0x1c433b800d0052) (w 0xc4032828680b7 0x5f42bc824100b6 0x1882018c02907fa 0x4ec09e844300be)))))))) (q (q (q (q (q (q (w 0x15e401882bb0b0e 0x16e00680cb02fa 0x93c15481ed0ea5 0x15e415d860f0496) (w 0x17e1fe856902fa 0xd4c16b89011279 0x16c2d2406586aa 0x50c02f82610c7e)) (q (w 0x1b5436c86d702e2 0xff42ad80310d22 0x4d428a40298052 0xa409783851392) (w 0x6a014c17d0af2 0x7a430783d504c2 0xa4040844d0956 0xbac072401b82aa))) (q (q (w 0x252c1a94017802e 0xa62268861127a 0x6c35b803b0669 0xee2df86368063) (w 0xb8a02dc37d0329 0x3409d84dd0ade 0x7bc09f861a80e3 0xa8435282bd0c72)) (q (w 0x19dc34580710caa 0x36006817d0af2 0xc600682b30062 0x1882038c09d02a1) (w 0xff411d822701f6 0x1b6c33b808183e2 0xa5a04ec6910daa 0x32e01882b50022)))) (q (q (q (w 0x1b6c36a86910101 0x32c038809c8103 0x32e0a8867680e3 0x72a072c2310219) (w 0x1c544ff8631027a 0x41c39585b500ba 0xc415a80110db6 0x23f404e40f580e2)) (q (w 0x2760be857903e2 0x147c04040f581ea 0x1c407a801b00fa 0x16403540718196) (w 0x12ac49e81e906a6 0xd4a03ec6d507fa 0x21c1004081927a 0x24f4209819906a6))) (q (q (w 0x11342e8857110c2 0xf4207ac5770197 0xc403883c104f6 0x2ac1f0865a81f7) (w 0x1b5c07f8621027a 0x1c434886d50db2 0x2ac389410781f6 0x3d401680ef0212)) (q (w 0x3ec01882b500e2 0xc415a80cb020e 0xf2c247402d80e2 0x3fc22c86210f5a) (w 0x1a4415a879500fa 0xb401880fb0daa 0x1c3c0a5407d80e2 0x3bc15181090e26))))) (q (q (q (q (w 0x15dc03e801b07fa 0x1f6016803101f6 0x253403f80db0079 0x21c43a827702f6) (w 0xf4419c8353000e 0x2294430827507aa 0xb403e877f0ba2 0x1c401882b50022)) (q (w 0x16c421a8102800f 0x17fc182851d1392 0x5f41fe867f0af2 0xa8c239401181ea) (w 0x3ec1fd8684805b 0x1a0433b801b0022 0xc415a8071000e 0x1b1a008c2b3000f))) (q (q (w 0xc600d86b70a3e 0xa841138137149d 0x6c35b803d8cb2 0x1e00880070262) (w 0x4601882b30139 0x16140e5813d0cbd 0xacc00383fd0d0e 0xea008c0310022)) (q (w 0xbc2018c90d00ea 0x16fc067403b800e 0x7bc216803b00ea 0x161c1fe82270a72) (w 0xf04006403b8276 0x29bc16480ba80e3 0x1f6026851b000e 0xc4486807b0221)))) (q (q (q (w 0x1f4026851b00ea 0xec026851b059e 0xc6038811d000e 0xd1c10e81af0119) (w 0x1ee33683d08077 0x1ec34286990075 0x18e421a896b0cfe 0x186c09e813f0caa)) (q (w 0xa8c08489c903d6 0x1a0c33d86810cee 0x17fc2bc811d13c2 0x16c41fe851d02fa) (w 0x1c0388305103e 0x110201dc031001a 0x7b40d581d912d6 0x424016863903d6))) (q (q (w 0x170c01d80d5027e 0x27840be83ff0af2 0x1a043418071023a 0x6c01886770ce2) (w 0x2b40084007800e 0xc433b800d000e 0x1c098803c800f 0x1c159801b0d6e)) (q (w 0x1ca2006c281000f 0x1cfc4e3401187ca 0x17c4362872f0aa6 0x44399401b82fa) (w 0xb610d80068023 0x1a018c1b3000d 0x414003403b8992 0x1c60808006807b)))))) (q (q (q (q (q (w 0x1a03dc0fd000d 0x340d8407d8532 0x21e006821280ff 0x1a046c2af000d) (w 0xa54003409d8562 0x2b61f580068157 0x236205dc6af000d 0x3450d40cb801a)) (q (w 0x3563b48006819f 0x1a06dc00d1209 0x249400340ef9446 0x3ee110800681eb) (w 0x10aa07ec00d04a5 0x20540034101801a 0x15e0068056820b 0x1a012c025000d))) (q (q (w 0x340794007844a 0x41e006850c81e7 0x17a01fc00d007d 0x1bc425e400d801a) (w 0x17e05f80910126 0x24637889bd096d 0x1b0a084c5f90e51 0xe2c33a410d87ca)) (q (w 0x16cc2fb8a388223 0x476013804d085e 0x8d406b85c50311 0x1c403d815c825f) (w 0x204396835480e3 0x1a12098c40500f7 0x196209ac68307ca 0x1a2a09bc4990ff2)))) (q (q (q (w 0x3b41db414b8222 0x1b1408686c681db 0x4d609a8686821b 0x16220a8c5e1026d) (w 0x53a0aac68b0942 0x1e3c321415b8782 0x54217415f901a 0x56026851b0242)) (q (w 0x1aec35f83190cb1 0x7a0b2c6750d8a 0x1dd4017416780ee 0xbe0f88a8903c6) (w 0xc4a0b6c30f003d 0x133c2cc821907de 0x1fa4289815700d2 0xaa419781e31406))) (q (q (w 0x3e40f88a890556 0x1e9c0be85dd01ba 0x7c19f807707fe 0x15440c2816d076a) (w 0xc60d084630062 0x43400f835d00ed 0x4600d8011026a 0x48200fc1a10062)) (q (w 0x155a018c3df01e6 0x11ec0ab80f38322 0xcbc23a88a30376 0x3cc085413583e2) (w 0x4d400d801108fa 0x1c037808b0432 0xa6c118832f046e 0x3741a181f101f2))))) (q (q (q (q (w 0xff41da85dd0f4e 0x7c208817d07fe 0x1f200fc3b502ce 0x782079c29b0406) (w 0x6840ef80070116 0x59e4d880ce826b 0x26c4080416d837e 0x78411341018382)) (q (w 0x1c440e3815682eb 0xc3c21782ab02ef 0x148c3ba802f0b36 0x96c2bc809f04fe) (w 0xcbc160806f0686 0x3e40be85dd03e2 0x4d4017c3ff0f4e 0xa6c12d82c100de))) (q (q (w 0xd0c07c809f065e 0x17742bc81f104fe 0x4d61ff87a702fa 0x4d409bc1f1026d) (w 0x1fa09ac17d0af2 0x142c020817b8a8e 0x2a240f282ab0552 0x5c40f8827f013e)) (q (w 0x19c434086830cea 0xffc2bc87a7026a 0x1c8a09ac46302fa 0x22c003417f81ca) (w 0x1dd40c0c1e10342 0x96c037817f02e2 0x27c19782370536 0x7c413f834301f2)))) (q (q (q (w 0x5f42ee857907fa 0x12320c1c3ff0f4e 0x77c10e805906d2 0x43436282c110be) (w 0x1a3436086c30de2 0x60e182881f0306 0xc2c0c4ca610cf5 0x217c16b834103ca)) (q (w 0x1a6410e82db03e2 0x1a0c33a868502e2 0x207c2ee87a70306 0x4d4182817d07fe) (w 0x96c125413589ca 0xaac0674183840e 0x8642a6896d044e 0x22fc185804b0256))) (w 0x1a4187893b0e2a 0xc402c858500de 0x1c7434386ab08c6 0xc5c3ff0f4e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,129208120197234),(3,56826228947471803238989939),(4,1058466323184050376),(5,14429650968),(6,34458075460063492045062178),(7,157235464626198),(8,614090803668837648576975626282),(9,53174921293819926505385326684867313674),(10,2080587783),(11,596757829619364898089370271800),(13,74962256307231158273204330),(15,614090803521047522105674121331),(16,9187564043226314358990),(17,63778922627101),(18,131955824672880),(19,14362787926),(20,75264524655623514420068519),(21,1058472920454586482),(22,12148170866),(23,4868360206214814984791417942261791),(24,86442107276090612887314446),(25,1121528813870399670),(26,131956093378672),(27,986406528108871734),(28,128103306305670),(29,98415552807026),(30,14698127515),(31,15975393834818532007958),(36,1116992773749702686),(37,50032745373715),(38,428),(39,8855491124144945102947),(40,1080993112984207494),(41,1058472920454709362),(42,819738698756382743),(43,513458190034591775),(45,1121513417150193778),(46,14698537099),(47,916146359717950851494646571027),(50,108207753240108960928555046),(51,1751943688038268943),(53,1950113617454293006),(56,99516339675270),(59,9150666038282174726175),(60,1040445325591035990),(61,108207753240108960928555106),(62,103366039781530),(63,1342130966025822218),(64,1085496168627691662),(65,1058472920723611763),(66,393261),(67,1378131176279400466),(70,183),(72,916150591106109664907825397814),(77,463918595677175822),(78,159),(79,175929444196393),(80,36573695545296705414094854),(81,1121528263039909912),(82,136905372786737),(83,14906410418417684611106),(84,9150670556728431075470),(85,1400987),(86,120410080436338),(87,616566985978863333128791556303),(93,136904365744242),(94,9187519004480456212649),(96,8892389116447519326322),(99,916177787546131378791088799762),(101,168229104672791),(102,767592345192441855355444781078),(103,11143175551486863441958),(104,109407246106646),(105,1121528814138720432),(106,14698045554),(107,193140409412957761349448032266),(109,65889777709046191922167814),(110,136355549462588),(111,1116976829959176220),(112,58830449360938),(114,7464223873909345674024313214599202),(117,2332742053813523996023376488685590),(118,819705163584626715),(119,129207314800797),(120,1035907635733561368),(121,93468823625779),(122,132506923581613),(124,20268843043),(125,124259243548786),(126,16322417255883433553510406),(127,54977863344145),(128,269902968788015713165857013770),(129,86863432089616),(130,120410953302163),(131,282280554353289553171869614098),(132,9150639029324633497699),(133,32342455257716895141478406),(134,72544183289032224123830314),(135,100060860121119),(136,819742001720590366),(137,1693419988130259017),(138,53337545223216151992012019755085152271),(139,508966138366320674),(140,2434166482140530021330243478143010),(142,65894353195179196775915546),(143,157232243359766),(144,157232243359758),(145,157232243326990),(146,56628540162062),(147,75264524660099074420359198),(148,463901001410355222),(149,1787947744971800582),(150,1823976541990764550),(151,32702437332454480851705722888155690388986840408074),(152,886437914542972607927528808551),(153,3991996744684384869592982976155753736374108194),(154,5050914272048072971513629653229681),(155,175934075183158),(160,2434166482744992814041768730624034),(161,1360145918250639405),(165,1116992773749604382),(166,1841990940500246534),(167,963870386419859479),(168,12214255664),(169,111234457600773039487164461),(170,11807033199947863523358),(171,14905419600110310195234),(172,92918531571846),(173,1121496373377826839),(174,99515601338502),(175,927827295346475063),(176,1751918947952836614),(178,70730204155713533485744182),(179,6125550173816197136596717717995554),(181,31133529438102815655477258),(182,50180507023905007173686413099050254370),(186,6125535304028468266673183198953478),(187,313096001099201908641827875508563434758150),(188,1080992564033462302),(189,1751958532116537354),(190,413),(191,61149234459442074659741255117815808034),(192,1851395308294185065628113977463991046020379852918137044998),(193,1396179110094872614),(195,1612345298024603689),(196,7453376405371531542543),(197,47524769209515747459825392575314296870),(205,129207314800782),(207,711652309847171095),(218,3691380761),(219,1017933926738837618),(227,14942272545964605792262),(231,3210102802481504575514),(233,12214755382),(240,50180385232885341968700090921890496518),(255,136905372278929),(268,1823976542863245327),(270,517972787932479526),(273,8671010164368804855922),(275,491568),(282,14351814606019314769930),(283,15975330754185769771022),(284,86871082917903),(285,1950113616514768913),(287,9187537018878160076914),(298,491576),(300,72544035498868365399891990),(306,136351656902704),(310,335897),(316,129207784546474),(318,1441238752647061534),(319,925756),(322,4206132396422405898246),(327,1346594981489491974),(328,11437499269896189689875),(334,1504245711217672223),(339,517972787999858726),(352,508961735756210190),(358,1058472916629209118),(367,12027664488512367419398),(370,968390482010357899),(381,968357486459609111),(385,247603725516224686323537100806),(386,416),(388,1666451723256750181),(391,15772377295),(392,113260302041103),(398,1035927979517337616),(399,1058456975187476648),(401,129208120172751),(403,1121514515318685720),(405,1117024662809133134),(407,202317723639856),(409,8671014676762847412338),(413,968387732626915470),(414,8486213926214160539698),(417,925752),(420,522480784801194034),(421,50029859618835),(422,517972787932028935),(427,968389382498762887),(429,131955220398129),(430,8121098295),(433,1080990366620844071),(435,58830448975883),(441,5301854230),(442,8043748803866770071667),(443,118211795902578),(444,420),(447,120410953375858),(449,118211661160562),(451,886458763679773548575596142614),(452,2914837795464362057750),(453,8120623152),(458,56628540211214),(460,124259109585010),(461,136905372336297),(463,1121520566727778418),(469,1540278906819895327),(470,157785757630486),(471,1540278906820018198),(473,20267163662),(477,16711868620),(483,14430077081),(487,16711778457),(489,16174678121),(495,2080555022),(496,393245),(504,2028377149487147582856308617043978),(505,8121114680),(507,1540294300586926102),(508,30790016974870),(510,432),(511,424),(512,36574286205931623916429337),(515,194620672491619),(517,1288077325875011610),(518,129208120270962),(519,15705358563),(520,15436898419),(521,15705333875),(535,2080587798),(542,508961738776133663),(543,13208413748962376736809),(547,2028471242300489109506482273075206),(566,63779392733266),(582,927841589400092687),(583,1121528812594897041),(587,86871686496284),(588,12215099446),(592,819742001720664094),(599,986406525491798130),(600,14020043469356679004211),(602,47832447049742),(605,63779392602162),(608,1040455773166624950),(620,1085496717980836020),(623,98968060395688),(624,8043600154838469697559),(631,5839142934),(633,66528171753532),(642,1116992773749678110),(645,14315123789751604543522),(651,3449191),(653,3514655),(657,3221569574),(663,3383583),(667,32987429388305),(668,3547423),(672,3187043),(675,3186987),(677,30788406132753),(683,202317723697256),(685,3547439),(686,3186995),(689,3383607),(692,3547447),(695,458769),(696,136905372819687),(703,132506923385005),(705,3547457),(706,1080977170870697999),(709,3318099),(714,157232243326993),(715,1035908187906162790),(717,30239791308823),(719,3514703),(724,12618090908207934595091),(726,3514711),(729,3514715),(730,1080944184179867760),(731,1116972981198831736),(736,1288077325875011598),(737,3481959),(745,3481963),(753,29922832695026112912244742),(757,3449203),(763,12765664862997775466522),(766,1121520566459342962),(775,458800),(776,157232243359761),(820,128653330300989),(839,819735405792378934),(844,8633787858466026315806),(858,71032952232058840738758770),(888,8634112154473641828406),(896,15053083657681976754216),(899,10402127886),(924,126454307012669),(928,1080950781652107279),(932,1085497260689489976),(935,5301854234),(941,11437233557518913028111),(947,986405980031524979),(955,1116972981198831730),(956,21475762232),(959,1121528813870309583),(961,16175136817),(967,4026982425),(968,517973337956999210),(971,50033080918045),(972,3449143),(976,1085496718316396658),(977,1058472920723677391),(979,3481903),(987,391851654179446810),(991,810742502202261534),(995,8486484121853924925523),(1003,8892141388778314014750),(1009,127007485706375),(1017,1116979576859156510),(1019,226507516444728),(1022,113813010628679),(1024,136349642858551),(1027,1612345298024710199),(1028,129207784136843),(1030,113260167282749),(1039,3416427),(1043,1058466323049865370),(1045,4464639043075850993704),(1050,1761484),(1053,233649442471950),(1070,21475295261),(1071,1630365194696540234),(1074,16174096433),(1077,1040449725517127830),(1078,1116992772810154000),(1105,1080993118353195178),(1119,1080993118353457354),(1122,14698561563),(1125,1116991675178483832),(1133,1085496717980950733),(1139,136351656902713),(1141,132506856513737),(1144,132506923630797),(1146,1085496717980852429),(1153,129758144053347),(1157,21475827765),(1169,1666395090622799925),(1178,129206508986507),(1181,129206509478030),(1184,129206509478086),(1203,1747451634491203618),(1206,1819509228529131554),(1207,819754099772031030),(1221,118211392708743),(1224,13355929156955920539687),(1233,1040455772025569414),(1237,8523413693780991590534),(1238,1058470171944542378),(1243,127008023109774),(1246,1116992770998689846),(1257,1121528814205984944),(1259,8855419025868774957083),(1260,130304208887976),(1264,8486430102296889712670),(1265,1040418382992457758),(1268,1035941176207327271),(1277,963870386016215063),(1278,8486186851288941322263),(1280,1035926881885814886),(1283,11437373169657520111647),(1286,21475762236),(1298,13893156879),(1300,127007485730951),(1303,129207314800775),(1306,1085496717511073962),(1315,1612416773058781222),(1316,891425031574052344718489354278),(1320,1010267275345448851108805279782),(1321,487304290122605574901487157182466651111458),(1326,1080992567254687822),(1327,1117005969499996217),(1330,13208386729564038815799),(1348,166033839439910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cac0a181330231 0x60c0c58119809e 0x146c3d385c30f32 0xd8c02683ff06f2) (w 0x1aac38e86c70e4a 0x7c2728411026a 0xa9c20b810a803f 0xc402f80c503da)) (q (w 0x13428d83df072a 0xde43cc81830bd6 0x7640354133828a 0xf24013413583be) (w 0xecc01841438c96 0xffc3d3804d0a36 0x105c0a480a08063 0xcec16b84270852))) (q (q (w 0xffc2e180b1017e 0x93c037805902e2 0x5c4231803104c6 0x93a0c6c3790f32) (w 0x60c1c58967046a 0x1e6452f86f50d2e 0x64e034807506f2 0x6340138263140d)) (q (w 0x5c41bc87990326 0x2120c6c4630062 0x10a410c85e312da 0xd5418582d70096) (w 0x6140cd871906a6 0x1acc46586ff0306 0x1d4034818d0e42 0x5c4018805900de)))) (q (q (q (w 0x7c20880f508c6 0xde43cc83ff0b86 0x63613183f2810b 0x21604281958e52) (w 0x13a20cbc2630fed 0x5f40f485f107a6 0x1fcc34584a10222 0x297a042c01f010a)) (q (w 0x13a435f829d104e 0x107c21081c7008e 0x1b04346817302d6 0x11403f41998d96) (w 0xd940cc819d83ce 0x157404384bb0972 0x7ac4b689670a8e 0xf7c090806b011e))) (q (q (w 0xff4360868d08c6 0x17c4026859f0a36 0x17ac1ff87a702fa 0xc2c025408786f2) (w 0x6660cd86bf06a6 0x164037848d0142 0x5f42bc890b010e 0x1b0c33a86cb137a)) (q (w 0x216042868d0d82 0x68e103825d0495 0x4b421f841702ad 0x6b40d2840514ca) (w 0x494018805f018a 0x170c3d383df0766 0x5c40d185eb07fe 0x29420d3c3790f32))))) (q (q (q (q (w 0x3140c781ad029a 0xf7c1ca812500be 0x5c421283790bd6 0x13a20d4c3ff0b86) (w 0x17c13180a1082e 0xde42f5817d0be2 0x51c0d3806f099e 0x1e64131824f0496)) (q (w 0x1bfa0d5c17106f2 0xb5c02c807506aa 0x42439788070352 0x170c24a81ab0d66) (w 0x133c0cb410987fe 0x5f408487290357 0x12040218302835f 0x4943c880e1069a))) (q (q (w 0x643c183948087 0x10dc10780430216 0x10fc40384b90346 0x1a1434c817114ca) (w 0x1a0434187f30d16 0xffc2e181af0ce2 0x661bc85eb0f32 0x13cc27d8337088d)) (q (w 0x26604c80fd045a 0x2640b9801d0439 0x146c1ef812106ce 0x17ac25c85ff009a) (w 0x5f42f8811306f2 0x164054848c8133 0x1b2c4de86c50132 0x1b0c33a80910de2)))) (q (q (q (w 0x17ac00c868d0d82 0x21600f808506f2 0x38606483bb004d 0xde43cc817104a2) (w 0xb7c0c88a0681fb 0x201c2128a4905fa 0x259c0ba411382e2 0x164c089841504be)) (q (w 0x8640a681610b92 0x1a403784e5092a 0x118c01880750f4e 0x93c07e8207041e) (w 0x1e641ff85c301c2 0x3f40a3817106f2 0x170405c8142828f 0x50e026851b07be))) (q (q (w 0x5d603181ff0c59 0x3d40a38a010286 0x104400f808509b2 0xe540f48126828f) (w 0xa6c0c041278d06 0x60c0f782bd0a46 0xffc3d3817d0af2 0x7fc30d83790f32)) (q (w 0x6060c286810ce2 0x7fc0c080610c35 0x1a0c3df8171024e 0x21420880f5028e) (w 0x10140d44061803e 0xffc3d383b30062 0xffc2e18064824f 0x10a032c05902e2)))))) (q (q (q (q (q (w 0x25411581870216 0x4bc217824f04a2 0x1014532821d05fa 0x19437c86f50d2e) (w 0x49c037807500d2 0x170c272849502e2 0x10e1bc879907fe 0x38c01c40658286)) (q (w 0x75c0038089000a 0x20425481d513b2 0x1bdc3168a0103fa 0x16403a806302ea) (w 0x502002c04300ca 0xe54092818f034a 0xffc2e18130800f 0xe602c86830d0a))) (q (q (w 0xd14232847b0959 0xe4188867b0fae 0x10dc17e8923000e 0x1a1434c8a65100e) (w 0x1433886810d06 0xde42e185d30bd6 0x139424a806107fe 0x187a002c01f010a)) (q (w 0x3d44b780ff03fe 0x18633a86c10d1a 0x12e4065822d0575 0x1b040dd816b09a6) (w 0xde42f5817d0af2 0x1a340b980010abe 0xe6c0f482368003 0x196360868d12de)))) (q (q (q (w 0xbf40c7814d0e01 0x87415381e5003a 0x22400080648113 0xf7c090805f06ce) (w 0xff434684e5092a 0xffc3d3804d0a36 0x1bc436183790bd6 0x4c424640018d8a)) (q (w 0x1b14000806580b2 0x19d41ff85c300c2 0x104404280050d86 0x58c4514001803e) (w 0x146c0b8818a800b 0x6840178725009a 0x41148411000a 0x1860bd850a803f))) (q (q (w 0x1de412f816d1511 0x5c4042c1f104fe 0x19c434086830d0e 0x15e40008229003e) (w 0x118c1ff87a702fa 0x2a24025816a803f 0x22fc15581a10616 0x66c49d86bf000a)) (q (w 0xb0402c8069091a 0x1b0c33a86c704fe 0x104400f868d0d82 0xffc3d380010452) (w 0x7e17e80d6800b 0x10ec21e80d701d5 0xbf420b81ad028a 0x8741ff85c314ca))))) (q (q (q (q (w 0x1dc0c9404b82e2 0x440258733034e 0x182008c1710036 0xcbc0df804b00d2) (w 0x3e412f8a890266 0x15e40f8827f0ef2 0xffc3d3817d0bba 0x1c7408c401b82e2)) (q (w 0x44272801b0d56 0x170c3d3822902e2 0x98c0bf401187fe 0x1c940f8827f0ef2) (w 0x17742bc80110d46 0x24c25e401182fa 0xd34085820f04a2 0x10ec0f88a89072a))) (q (q (w 0x1a1434c817114ca 0x4434086830d0e 0xffc2e187a70452 0x461bc85eb0f32) (w 0x4d418587fd0439 0x164246810d10be 0x1b1c37886c50582 0x1a3436086c30cea)) (q (w 0xff42e980050022 0x148a002c00107fe 0x20ec1ff401182e2 0x47c0cd81768097) (w 0x166c02c82ab0dee 0x43c28d816f02d2 0x134291804b044e 0x1c6c35180010452)))) (q (q (q (w 0x71c06340618d06 0x170409080bf0492 0x162c0b781dd07be 0xde42f5804d0a36) (w 0x86411a82908127 0x1e6404981e700d2 0x101c1ff83790f4e 0x1844b689670a82)) (q (w 0x1a8c23180010452 0xf7a030c6830e36 0x192c05c81b503b6 0x1840d08279079e) (w 0x1fa030c6830822 0x652022c045051e 0x12c4089406180c2 0x53414d85930b96))) (q (q (w 0x3f4101820f00fa 0x68423a827908f6 0x17fc2088011028a 0x1e641ff85c302fa) (w 0x1a403a806f06f2 0x24e27284630062 0x2562558a471449 0xb5c10785e3100d)) (q (w 0x104447a8a2501fa 0x1a403780010452 0x118c01881eb03da 0x18404983ff0b86) (w 0x332063c005092a 0x259c10c8235041e 0x31c34b86f512da 0x125400082290126))))))) (q (q (q (q (q (q (w 0x1d41bc8799000a 0x118c030803100d2 0xaac39081668127 0x183c113838b04be) (w 0x1e9c0b88011028a 0xa42063c46307fe 0x64c37f40cb817e 0x178c21482d7144a)) (q (w 0x31c0f681eb0196 0x1bc03a80690126 0x118c00082290062 0x1e641ff85c302e2) (w 0x18e2049c06106f2 0x6841308279079e 0xcf2063c0110c1e 0x18e4130878f01e6))) (q (q (w 0x3362088279079e 0x35e254847106a5 0x30c05a8327004d 0x19ec033820f04a2) (w 0x684092805901ae 0x31c0f48967019a 0x1400082290822 0x1841bc879902e2)) (q (w 0x18604986810ce2 0x1fcc0a5886509d1 0x24c030868b0a0a 0x1860be85f1000a) (w 0x9a033c54f019d 0x3bc35d83bb0136 0x11c35f865911b6 0x5cc0b581c701d2)))) (q (q (q (w 0x1b0c360868d0822 0xf7c090808f033a 0x1e9c026851b08c6 0x77404a404787fe) (w 0x7ac2a38047091a 0x5440f4896d12ce 0x1a3400280010452 0xffc2e186750d82)) (q (w 0x862023c0610d86 0x25b402c848d0332 0x11c4de8151010e 0x1b0434680010452) (w 0x11e03086c30cea 0x6940d6816907e1 0x1e9c02581e507be 0x984078406187fe))) (q (q (w 0x18c316860f07c2 0x1c6c351822900c2 0x3a409c866680c3 0x48405c82350c96) (w 0x1a8c026851b07be 0x7740658218810f 0x25b44b3862d010e 0x4114806101fe)) (q (w 0x1c6c35183790f32 0x18602387230d06 0x101403f81bf0579 0x15342c985cb0226) (w 0x1bc03a812b029a 0x13940b884950196 0xc9a020c041028a 0x9c043c60f04c2))))) (q (q (q (q (w 0x1a1410e803913c2 0x15e400883950082 0x1e641ff85c302fa 0x64030817106f2) (w 0x109201cc005008e 0x7b40f585e307a6 0x32c093806f00d2 0xffc2e184950452)) (q (w 0x7a40b883790f32 0x7b40f58a528083 0x10433886810d32 0x8a400c84e50072) (w 0x170c00284950002 0x1840b8804707fe 0x69402f816a8033 0x12c0f283df035a))) (q (q (w 0xde42f583ff0f4e 0xffc2e180648073 0x7ac0b540418d8a 0x125411484e50112) (w 0x262030c6c10d1a 0x1843658091137a 0x48401c805f06ce 0x146c114804107be)) (q (w 0x17ac1ff87a7009a 0x1b0c360868d06f2 0x6436286f10cea 0x60008005008e) (w 0x1f1c0e740058e0e 0x86408a80a68033 0x1c404586670e72 0x64013898b0b2e)))) (q (q (q (w 0x66c1aa871105ae 0x1402c80630c5a 0x202424a84630452 0x1bdc38d86a30822) (w 0x1600080e70e9e 0x280438381750329 0x420880f5000a 0x18ac0508634800b)) (q (w 0x194a00cc0630c3a 0x52420a80a1027e 0x641aa82d7100e 0x16400a88f501c2) (w 0xffc2e184630062 0xe621780bf0172 0x1a5c05083c90dfd 0x9c01c86f50c86))) (q (q (w 0x5406480b9017e 0x1d3c0028031085e 0x1044231800101ce 0x17dc41a8026800b) (w 0x11e44d6830b0cfe 0x104447a800101ce 0x7a402c80d68063 0xc40d08011024a)) (q (w 0xeec0aa40118d06 0xca404d803d004e 0x68413c84790616 0x10440008809024a) (w 0x4433d817d0af2 0x14341804d0b66 0xe61c383ae8063 0xe4020c13f033d)))))) (q (q (q (q (q (w 0xe633d868313c2 0x104405582790775 0x92c107812c808f 0x11c0a5850512da) (w 0x1b40398039004e 0x4433d80310472 0x16cc2e187990306 0x1341ff83790b5a)) (q (w 0x19c4340868302e2 0x472002c001000a 0x66c1a9830b106a 0x146c47a812100b2) (w 0x19d43a7804d0d76 0x40738411000a 0x27c1548100800b 0x1c9413f8117005e))) (q (q (w 0x15e423186a30e36 0x24ec1dd401182fa 0xaac0f88066805f 0x3e406e80770432) (w 0xffc3d38463005e 0x48402c842f017e 0x13428d840b004e 0x782018c17101ce)) (q (w 0x60c50681f1013e 0xc42c286f50d2e 0x2fc034801102e2 0x1d3c21780150242) (w 0x13428d800101ce 0xffc3d3817d0af2 0x4600283790f32 0x1a1c0b881830109)))) (q (q (q (w 0x4433886810d06 0x1e9c0be857908c6 0x141bc879907fe 0x4409b86c68023) (w 0x16002817d0af2 0x27c12d824703c1 0x201c00f84248023 0xffc2e186ab009e)) (q (w 0x4fc325401582e2 0x13428d86110c5a 0x7e073842f0172 0x1400f80430211) (w 0x60c00d40318002 0x7c0b88031002a 0x1d3c217812100d2 0x13428d800101ce))) (q (q (w 0x5600283790f32 0x10fc25c820f0215 0x248c0928007099e 0x87417e83790bd6) (w 0xffc2e18a6502e2 0x128400e824e8037 0x19c43cc80070036 0xde42f589230d02)) (q (w 0x29940b8821d05fa 0x52a003c3ff0b86 0x9c23581db010e 0xd5433d89e1068a) (w 0x174c24a800700b2 0x87416b83ff0d32 0x1e34181710d0a 0xe5418583450311))))) (q (q (q (q (w 0x1c34381f110be 0x1a640b8821d05ae 0x174c00a86830d0a 0x10a2003c00507fe) (w 0x217c0ef830b0ffa 0xde428b86c7021a 0x1b0c3788305103e 0x16403d80590d8a)) (q (w 0x1b0c3a781210d76 0x145c00386f10cea 0x39c1fe83790a72 0x9fa000c001000a) (w 0x1bec1ad87790022 0x2fc01389b70dea 0x1bc02c842f0816 0x14e40be857900ea))) (q (q (w 0x161fe855b01f2 0x55a003c13d13ad 0x1e2008c5c902a6 0x561fe85390816) (w 0x1bfc0c981dd0715 0x166c0f2401b80ea 0x7e25a8026803b 0x4410c836d0755)) (q (w 0x156c2ee80f9065e 0x5f412f825b0b5a 0xd0c13f804d07fa 0x1d6a008c35d03e2) (w 0xff413280318ad2 0x7c405140399002 0xf7c2ad80b9003a 0x101c491404387fa)))) (q (q (q (w 0x11e0e385bb12da 0x10e25a8043004d 0x43c0f881ab0e65 0x10c027c32b02fa) (w 0x68448184b880bf 0x13dc02581e50486 0x7c41a1827f08f6 0x17ac1fe855b022e)) (q (w 0x17c338868706f2 0x72025c001083a 0xff41ef855b014a 0x79c0de804480bf) (w 0x92425e404583ca 0x100c0d0836503ce 0x156c46d8a3507ce 0x1861bc85eb07fa))) (q (q (w 0xf1c40083f30ca5 0x11c38c406180c2 0x39c03081ab0e42 0x17ac090801d0766) (w 0x2e4062851b0ab6 0x1341fe817d06f2 0x7c231841d07be 0x11e025800100be)) (q (w 0x9842b7885d0205 0x17e31c83fd0b06 0x11bc03e40618792 0x195410189d3007a) (w 0x21741fc829b03d2 0x160c130878f0c1e 0x23c41e7403d87fa 0xf431c8065889a)))))))) (q (q (q (q (q (q (q (w 0xf41fb867e807b 0xf633e804d0b5a 0x8401e8065033d 0x402580610cfa) (w 0x634345404b808e 0x11e023804b00cb 0x86412180970975 0x96c27b8157010a)) (q (w 0x160c2ad848504be 0x1408b834304fe 0x1bd420e858507fa 0x11c2b880750d2e) (w 0x11c00d800108c6 0xc4409e827c8097 0x19e1fe85830b0a 0x19f401080410079))) (q (q (w 0x19c000831100c2 0x12c03280470096 0x259c12d885c8043 0x1a5c52e8116807b) (w 0x107402180750b0a 0x10602780210002 0xff42c1885d01bd 0x91c08581e68087)) (q (w 0x194c31a804304b6 0x2e405f872f0e42 0x740f681ef018a 0x6ac1fe855b07be) (w 0x6c209803302fa 0x104c00080410066 0x5e408b401b8042 0x19c4000841d0d0e)))) (q (q (q (w 0x10600d8021003b 0x104021c03300c9 0x6c01084130002 0x12f412480448037) (w 0x1304435840306ca 0x31409080f9004e 0x17ac05880bf0192 0xde41ef851b0ab6)) (q (w 0x86231804d07fa 0x8420984c1003d 0x44db801a803f 0x1c3a0402180b2) (w 0x66c01080270022 0x7c02c841d000a 0x16d2003c0010036 0xd602e80350fc6))) (q (q (w 0x1c544d1836b01a1 0x443a080351452 0x130400280270236 0x7c02c80070826) (w 0x16000801b083a 0x11b41e384cf0ca5 0xd944d584031282 0xbac3bf886b06ea)) (q (w 0x2e406480270f46 0x6c00283df0162 0xf41f040078002 0xdac34f80db02c2) (w 0xc2401385a9075e 0x28940cd802105ae 0x16b42c185eb0236 0x1341fe8379002a))))) (q (q (q (q (w 0x1a402c80010036 0x16da003c00700de 0x1eda008c6351452 0xb5416b8397118a) (w 0x164475876706aa 0x130401380c907be 0xd2c00c40158826 0x5401c813f0c52)) (q (w 0xcc1ef806f00c6 0x130401380c9000a 0x400d80070826 0x160c077827c800b) (w 0x1a1c00d800507fa 0x90c1a44007800a 0xd0c15484f7010a 0x156c2c18117141a))) (q (q (w 0x19f4003867f07fa 0x6c20e86870646 0x1400086810ce2 0x20c00d400788c6) (w 0xc8c00040158002 0x11ec01140198036 0x195434585050e92 0x1a2c20086390276)) (q (w 0x6433e85710fe6 0x400380150cfe 0x1400e8007800a 0x1400384130086) (w 0x160c09b40018002 0x74a002c6c707fa 0x4f440640018002 0x5603f81e6800f)))) (q (q (q (w 0x5200cc06f0141 0x7ac4b3816b0a8e 0x562ad83b3046e 0x105c20c85570e39) (w 0x19a409e862e8037 0xd0c13f81f101ca 0x760be85dd09ca 0x200fc13d0e71)) (q (w 0x412000c09d011a 0x3ec06c40218642 0x8e015840d00a6 0xae32182610d75) (w 0xccc11f84530011 0xc206839f017a 0xdcc19540098002 0x137a019c001059a))) (q (q (w 0xb542288399005a 0x3d446d80c10d6a 0x53c00180090066 0x26000840d0046) (w 0x8e31c82610ce9 0xff2016c1e901a5 0x217432c4033807e 0x7c18e40358932)) (q (w 0xaec01a838902e2 0x3c2a5852f0af2 0x19643cb86be801f 0x1544fd8499006e) (w 0xaea007c001001e 0x158c3128579000e 0x27a402a824f0a96 0x1e004800f0d76)))))) (q (q (q (q (q (w 0x183c007c1eb0019 0x1a0433a868302e2 0x2400080070ce2 0x239c0ad8372800f) (w 0x1c01180070056 0xac02b4007811a 0x53c00083730d76 0xaac0064009804e)) (q (w 0x1541b9401f8f1e 0xdc24c81648047 0x189409e815e8057 0x15413080230a96) (w 0x2c00380010056 0x17c33a40078012 0x1e04e808d000e 0x15a004c2610685))) (q (q (w 0x6c035400b8002 0x8e0be83fd0bba 0x4015c26100ad 0x19d400486868073) (w 0x11f408b403d8c72 0xe431d864d0c9e 0x14dc514861e8073 0x12643478659055a)) (q (w 0xf420e808d0072 0x9c02e830f01aa 0x1c04683c1029e 0xe00080030002) (w 0x165401c801d0d8d 0x156c29c80f9007a 0x9c0a7800307fa 0xe20e808d0782)))) (q (q (q (w 0x16416b83ad0245 0x113401480810866 0x1e84046877f004e 0x294307401d8002) (w 0x7431c867504c2 0x234001877f029e 0xdfc1ab4003800e 0x2b45178050803b)) (q (w 0x1c000832100ba 0x12bc18a83508053 0x6dc01d83bb05da 0xe201fc05d0002) (w 0xf400280010066 0x103c01f8027029e 0xc003808d0052 0x5740ac831e800b))) (q (q (w 0xc842bf80ad145e 0x2ba014c00100ba 0xa4207839f007e 0xc0038001000a) (w 0xa6019864a800b 0x782019c0010012 0x1a413482ab02d6 0x9fc1a5855b00de)) (q (w 0xff41ef826d0686 0x1b0431e86c30d7e 0xce0f880330d1a 0x19d2017c059005d) (w 0x193a004c6390012 0x1a0a01cc6c704b2 0xcc31c86750252 0xe60a7803903e2))))) (q (q (q (q (w 0x27f405f825f03c1 0x6c07c81510462 0x8c2ee855b00de 0x5f41fe834304fe) (w 0x240f8808d0066 0x40468039004a 0xa12004c0050006 0x10bc1fc806f00d2)) (q (w 0x4130878f07be 0x6e17d80010052 0x2ec2fe848f12dd 0x16c01640238002) (w 0x24d411b868f0076 0x7fc011840f005e 0xff407f861f1316 0x23400d868d0d82))) (q (q (w 0x1c00180090002 0x9840b8801e8013 0x18e433a801b8d06 0xc00486710d02) (w 0xa2004c001011a 0x234013802b0002 0x6c31c401f8002 0x53c00f86710d02)) (q (w 0x10ba00dc001011a 0x6c33a86bf01da 0xc0028009029e 0x5c0084003811a) (w 0x21ac1bb838305ca 0x9451283df0162 0x88c17583430ade 0x4a002c001011a)))) (q (q (q (w 0x15e4292853900d2 0xf7c34686c10c7a 0x53c02b817d07fa 0xc4738005004e) (w 0x160008007011a 0x3427b882b1321 0xc140f58197103e 0x52c024826d02fa)) (q (w 0x18e433a89e30d16 0x107400286710d02 0x4046800311ce 0x8400e8776800b) (w 0x1c000805d0642 0x183c01883de8013 0xd2c00c400d87fa 0x1b0435f86cb07be))) (q (q (w 0x239c004800d0d1a 0xda004c08d0006 0x52006c08d00aa 0x14e4154812101ee) (w 0x2cc05083fd04aa 0x18f436186cb016e 0x138417d868d0d82 0x239c2318009001a)) (q (w 0x40468003000a 0xf7c02c80a88013 0x36046834300ee 0xcf4324863b020d) (w 0xd400080b9017e 0x15e40f581ed001a 0x240be860f04aa 0x234001800511ce))))))) (q (q (q (w 0x25c0504007800e 0xf7c21784ef00de 0x2c34686c10d96 0x239c0038027029e) (w 0x442003c08d0006 0x43408671001e 0x1a0c34581710cea 0x239c00280070cea)) (q (w 0xe04e808d0006 0xa002c23b0c3d 0xf0c001400787aa 0x2e09f80028013) (w 0x21b2006c2ad092d 0x406480570b2a 0x12000c04d0a36 0x9c000868d0d82))) (q (w 0x1c004800b07fa 0x7bc00682268003 0xc000813f0c36 0x9d011a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h32 h55 h59 h61 h62 h80 h95 h97 h108 h112 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1229 u87 87) u96 96),(R u63 Z2402 63),Z3874⟩,⟨(R Z350 u87 87),Z1447,(R u62 Z2762 62),Z3973⟩,⟨Z652,(R u108 (R u98 Z1827 98) 108),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4114⟩,⟨(R Z964 u87 87),Z2103,Z3618,(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z117 65),Z1280,Z2610,Z3902⟩,⟨(R u65 Z446 65),(R u32 Z1503 32),(R (R Z2884 u55 55) u64 64),Z3998⟩,⟨(R (R Z748 u16 16) u31 31),Z1892,Z3395,Z4149⟩,⟨Z1023,Z2170,Z3690,Z1023⟩⟩,⟨⟨(R u1 Z206 1),Z1341,Z2657,Z3926⟩,⟨Z525,(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2948,Z4042⟩,⟨(R (R u80 Z824 80) u96 96),Z1959,Z3493,(R (R u80 Z824 80) u96 96)⟩,⟨(R u18 Z1083 18),(R u112 (R u108 Z2255 108) 112),Z3787,(R u18 Z1083 18)⟩⟩,⟨⟨(R u23 Z306 23),(R u32 Z1400 32),(R Z2699 u114 114),Z3950⟩,⟨(R (R Z590 u16 16) u44 44),Z1777,(R (R Z3016 u114 114) u126 126),Z4079⟩,⟨(R u82 Z907 82),Z2030,Z3560,(R u82 Z907 82)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2302 u61 61),Z3829,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1242,Z2512,Z3880⟩,⟨(R Z402 u104 104),(R (R Z1469 u31 31) u61 61),Z2782,Z3978⟩,⟨Z660,(R u98 Z1841 98),Z3321,Z4120⟩,⟨(R u18 Z974 18),(R Z2114 u97 97),Z3633,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R u65 Z452 65),(R u62 (R u32 Z1513 32) 62),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4008⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z1900 u97 97),Z3437,Z4156⟩,⟨(R u23 Z1037 23),(R (R Z2193 u44 44) u59 59),Z3716,(R u23 Z1037 23)⟩⟩,⟨⟨(R u1 Z213 1),Z1355,Z2671,Z3932⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z4047⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3505,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1095 18),(R u108 Z2259 108),Z3799,(R u18 Z1095 18)⟩⟩,⟨⟨(R u23 Z314 23),(R u32 Z1406 32),(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨Z620,Z1782,(R (R Z3093 u59 59) u64 64),Z4093⟩,⟨(R u23 Z922 23),Z2070,Z3579,(R u23 Z922 23)⟩,⟨Z1182,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3835,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1254,(R (R Z2538 u97 97) u114 114),Z3884⟩,⟨(R u1 Z420 1),(R u95 Z1484 95),(R (R Z2804 u114 114) u126 126),Z3985⟩,⟨Z670,Z1874,Z3327,Z4127⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3644,(R u18 Z985 18)⟩⟩,⟨⟨Z139,(R u18 Z1299 18),(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨Z512,(R u127 (R u95 Z1595 95) 127),Z2921,Z4012⟩,⟨(R u112 (R u80 Z807 80) 112),(R u34 Z1910 34),Z3462,Z4162⟩,⟨Z1048,(R u108 Z2198 108),Z3735,Z1048⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u59 59),Z2680,Z3937⟩,⟨Z554,(R u98 Z1736 98),Z2969,Z4054⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2006 u104 104) u111 111),Z3536,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1109 82),(R u112 (R u108 Z2266 108) 112),Z3805,(R u82 Z1109 82)⟩⟩,⟨⟨Z318,(R u32 Z1413 32),Z2736,Z3961⟩,⟨Z630,Z1792,(R u108 Z3111 108),Z4103⟩,⟨(R u23 Z935 23),Z2088,Z3594,(R u23 Z935 23)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R u62 Z2339 62),Z3858,(R u32 (R u23 Z1191 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1265,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R u1 Z426 1),(R Z1498 u125 125),Z2872,Z3994⟩,⟨Z724,Z1882,Z3335,Z4131⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3670,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),Z2652,Z3919⟩,⟨Z518,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2934 u59 59) u61 61),Z4036⟩,⟨(R u80 Z814 80),(R u98 Z1937 98),Z3467,(R u80 Z814 80)⟩,⟨(R Z1070 u87 87),(R u112 (R u108 Z2250 108) 112),Z3765,(R Z1070 u87 87)⟩⟩,⟨⟨Z300,Z1394,Z2691,Z3944⟩,⟨Z559,Z1751,Z2989,Z4060⟩,⟨(R u82 Z901 82),Z2014,Z3542,(R u82 Z901 82)⟩,⟨(R u23 Z1130 23),(R u108 Z2273 108),Z3816,(R u23 Z1130 23)⟩⟩,⟨⟨Z333,(R Z1441 u96 96),(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨Z634,(R Z1796 u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4109⟩,⟨Z951,Z2094,Z3614,Z951⟩,⟨(R u32 Z1200 32),(R u63 Z2396 63),Z3864,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2488,Z3875⟩,⟨(R Z351 u87 87),Z1452,(R u62 Z2767 62),Z3975⟩,⟨Z653,(R u98 Z1828 98),Z3317,Z4116⟩,⟨(R Z965 u87 87),Z2106,Z3619,(R Z965 u87 87)⟩⟩,⟨⟨(R u65 Z118 65),Z1282,(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨(R u65 Z447 65),(R u62 (R u32 Z1504 32) 62),Z2898,Z4005⟩,⟨(R (R Z749 u16 16) u31 31),Z1893,Z3424,Z4153⟩,⟨(R u23 Z1025 23),Z2181,Z3703,(R u23 Z1025 23)⟩⟩,⟨⟨(R u1 Z207 1),Z1343,Z2664,Z3928⟩,⟨Z528,(R u34 (R u1 Z1663 1) 34),Z2958,Z4044⟩,⟨(R u18 (R u1 Z833 1) 18),Z1969,Z3495,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1087 18),(R u112 (R u108 Z2256 108) 112),Z3789,(R u18 Z1087 18)⟩⟩,⟨⟨(R u23 Z308 23),(R u32 Z1401 32),Z2700,Z3951⟩,⟨(R u108 (R u80 Z609 80) 108),Z1778,(R (R Z3017 u114 114) u126 126),Z4081⟩,⟨(R u82 Z910 82),(R Z2032 u48 48),Z3572,(R u82 Z910 82)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3830,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1247,Z2513,Z3881⟩,⟨Z406,(R (R Z1470 u31 31) u61 61),Z2783,Z3979⟩,⟨Z663,Z1852,Z3323,Z4121⟩,⟨(R u18 Z981 18),(R Z2115 u97 97),Z3635,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1290 18),Z2623,Z3910⟩,⟨Z460,(R u62 (R u32 Z1515 32) 62),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4009⟩,⟨(R u95 (R u80 Z758 80) 95),(R Z1901 u97 97),Z3445,Z4158⟩,⟨(R u23 Z1038 23),(R (R Z2194 u44 44) u59 59),Z3719,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u31 31) u59 59),Z2673,Z3934⟩,⟨Z532,(R u34 Z1714 34),(R (R Z2964 u123 123) u125 125),Z4048⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),Z3517,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1103 82),(R u112 (R u108 Z2261 108) 112),Z3800,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R u32 Z1407 32),(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨Z621,Z1789,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4095⟩,⟨(R u23 Z924 23),Z2076,Z3582,(R u23 Z924 23)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z2328 u111 111) u125 125),Z3837,(R u32 (R u23 Z1184 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1256,(R (R Z2539 u97 97) u114 114),Z3885⟩,⟨(R u1 Z421 1),(R u95 Z1485 95),(R (R Z2805 u114 114) u126 126),Z3986⟩,⟨Z689,Z1875,Z3328,Z4128⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3651,(R u82 Z997 82)⟩⟩,⟨⟨Z146,(R u18 Z1303 18),(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨Z513,(R u127 (R u95 Z1598 95) 127),Z2922,Z4013⟩,⟨(R u80 Z808 80),(R u34 Z1911 34),Z3463,Z4163⟩,⟨Z1058,(R u108 Z2200 108),Z3739,Z1058⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1378 95),Z2681,Z3938⟩,⟨Z556,(R u98 Z1739 98),(R u62 Z2972 62),Z4055⟩,⟨(R u18 Z890 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3538,(R u18 Z890 18)⟩,⟨(R u82 Z1115 82),(R u112 (R u108 Z2267 108) 112),Z3806,(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1418,(R (R Z2747 u119 119) u125 125),Z3962⟩,⟨Z631,(R Z1793 u97 97),(R u108 Z3117 108),Z4104⟩,⟨(R u23 Z936 23),Z2089,Z3595,(R u23 Z936 23)⟩,⟨(R u23 Z1192 23),(R u62 Z2348 62),Z3859,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1268,(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨(R u65 Z440 65),Z1500,(R (R Z2880 u55 55) u64 64),Z3995⟩,⟨Z735,Z1886,Z3337,Z4141⟩,⟨(R u82 Z1010 82),(R u98 Z2152 98),Z3680,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1323 82),Z2654,Z3920⟩,⟨Z519,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2935 u59 59) u61 61),Z4038⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1938 98),Z3488,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1076,(R u108 Z2252 108),Z3773,Z1076⟩⟩,⟨⟨Z302,(R u32 Z1395 32),Z2692,Z3945⟩,⟨Z560,Z1752,Z2994,Z4061⟩,⟨(R u82 Z902 82),Z2017,Z3543,(R u82 Z902 82)⟩,⟨(R u23 Z1132 23),Z2276,Z3823,(R u23 Z1132 23)⟩⟩,⟨⟨Z335,(R Z1443 u96 96),Z2753,Z3969⟩,⟨Z643,(R u34 Z1800 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4110⟩,⟨Z952,Z2096,Z3615,Z952⟩,⟨(R u32 Z1202 32),(R u63 Z2398 63),Z3866,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,Z2499,Z3876⟩,⟨(R Z377 u16 16),Z1453,(R u62 Z2768 62),Z3976⟩,⟨Z654,(R u108 (R u98 Z1839 98) 108),Z3318,Z4118⟩,⟨Z970,Z2109,Z3620,Z970⟩⟩,⟨⟨(R u65 Z125 65),Z1285,(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R u65 Z449 65),(R u62 Z1507 62),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4006⟩,⟨(R u80 Z752 80),Z1894,Z3432,Z4154⟩,⟨(R u23 Z1027 23),Z2183,Z3704,(R u23 Z1027 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1344,Z2665,Z3929⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),Z4045⟩,⟨(R u18 (R u1 Z836 1) 18),Z1971,Z3496,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1089 18),(R u108 Z2257 108),Z3793,(R u18 Z1089 18)⟩⟩,⟨⟨Z309,Z1403,(R (R Z2721 u55 55) u61 61),Z3953⟩,⟨(R u108 Z611 108),Z1779,Z3071,Z4083⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2064,Z3575,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2324 u110 110) u111 111),Z3832,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1248,Z2525,Z3882⟩,⟨(R u1 Z411 1),(R (R Z1471 u31 31) u61 61),Z2789,Z3983⟩,⟨Z664,Z1866,Z3324,Z4122⟩,⟨(R u18 Z982 18),Z2117,Z3639,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),Z2636,Z3912⟩,⟨Z472,(R u62 (R u32 Z1516 32) 62),(R (R Z2911 u104 104) u128 128),Z4010⟩,⟨(R u80 Z804 80),(R Z1903 u97 97),Z3452,Z4159⟩,⟨(R u23 Z1039 23),(R (R Z2195 u44 44) u59 59),Z3722,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u59 59),Z2678,Z3935⟩,⟨Z536,(R u34 (R Z1729 u2 2) 34),Z2965,Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),Z3521,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1107 82),(R u112 (R u108 Z2262 108) 112),Z3801,(R u82 Z1107 82)⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1411 32),Z2732,Z3958⟩,⟨Z622,Z1790,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4097⟩,⟨Z926,Z2080,Z3589,Z926⟩,⟨(R u32 (R u23 Z1187 23) 32),(R u62 Z2335 62),Z3847,(R u32 (R u23 Z1187 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1259,(R u34 (R u18 Z2551 18) 34),Z3886⟩,⟨(R u1 Z423 1),(R u95 Z1487 95),Z2859,Z3989⟩,⟨(R Z695 u16 16),Z1880,Z3331,Z4129⟩,⟨(R u82 Z1000 82),(R u34 Z2137 34),Z3665,(R u82 Z1000 82)⟩⟩,⟨⟨Z159,(R u18 Z1305 18),(R (R Z2646 u119 119) u123 123),Z3916⟩,⟨Z515,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2932,Z4014⟩,⟨(R u112 (R u80 Z810 80) 112),(R u34 Z1916 34),Z3464,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1059,Z2211,Z3756,Z1059⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1379 95),Z2682,Z3940⟩,⟨Z557,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2977 62),Z4057⟩,⟨(R u18 Z891 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3539,(R u18 Z891 18)⟩,⟨(R u82 Z1120 82),(R u112 (R u108 Z2268 108) 112),Z3809,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z320 23),Z1424,(R (R Z2748 u119 119) u125 125),Z3964⟩,⟨Z632,(R Z1794 u97 97),(R (R Z3119 u123 123) u128 128),Z4106⟩,⟨Z937,Z2091,Z3596,Z937⟩,⟨(R u32 Z1197 32),(R u62 Z2349 62),Z3860,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1274,Z2594,Z3898⟩,⟨(R u65 Z441 65),(R u32 Z1501 32),(R (R Z2881 u55 55) u64 64),Z3996⟩,⟨Z739,Z1887,Z3339,Z4145⟩,⟨(R u82 Z1011 82),(R u108 (R u98 Z2157 98) 108),Z3684,(R u82 Z1011 82)⟩⟩,⟨⟨Z194,(R u82 Z1329 82),Z2655,Z3923⟩,⟨Z522,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),Z4039⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1950 98),Z3489,(R u112 (R u80 Z818 80) 112)⟩,⟨(R u18 Z1077 18),(R u108 Z2253 108),Z3774,(R u18 Z1077 18)⟩⟩,⟨⟨(R u23 Z303 23),Z1398,(R Z2696 u114 114),Z3947⟩,⟨Z564,Z1763,Z2995,Z4062⟩,⟨(R u82 Z903 82),Z2021,Z3553,(R u82 Z903 82)⟩,⟨(R u23 Z1135 23),(R Z2299 u61 61),Z3826,(R u23 Z1135 23)⟩⟩,⟨⟨Z344,(R Z1445 u96 96),(R u62 Z2755 62),Z3970⟩,⟨Z650,(R u34 Z1802 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4111⟩,⟨Z953,Z2100,Z3616,Z953⟩,⟨Z1224,(R u63 Z2399 63),Z3868,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1239,Z2511,Z3879⟩,⟨(R u80 Z387 80),Z1455,Z2776,Z3977⟩,⟨Z657,(R u108 (R u98 Z1840 98) 108),Z3319,Z4119⟩,⟨(R u18 Z972 18),(R Z2112 u97 97),Z3632,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1286,(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨(R u65 Z450 65),(R u62 Z1510 62),(R (R Z2907 u119 119) u128 128),Z4007⟩,⟨(R u95 (R u80 Z753 80) 95),Z1898,Z3434,Z4155⟩,⟨Z1032,(R (R Z2191 u44 44) u59 59),Z3706,Z1032⟩⟩,⟨⟨(R u1 Z212 1),Z1349,Z2670,Z3930⟩,⟨Z530,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),Z4046⟩,⟨(R u18 (R u1 Z838 1) 18),Z1976,Z3498,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1094 18),(R u108 Z2258 108),Z3794,(R u18 Z1094 18)⟩⟩,⟨⟨(R u23 Z310 23),Z1404,(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨Z618,Z1780,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4091⟩,⟨Z917,Z2067,Z3578,Z917⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3833,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1251,(R (R Z2537 u97 97) u114 114),Z3883⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),Z2795,Z3984⟩,⟨Z665,Z1868,Z3325,Z4125⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),Z3641,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R Z509 u66 66),(R u127 (R u95 Z1592 95) 127),Z2912,Z4011⟩,⟨(R u80 Z805 80),Z1905,Z3460,Z4160⟩,⟨Z1043,(R Z2196 u59 59),Z3733,Z1043⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u59 59),Z2679,Z3936⟩,⟨Z545,(R u98 Z1735 98),(R u62 Z2966 62),Z4053⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3524,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1108 82),(R u108 Z2265 108),Z3803,(R u82 Z1108 82)⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1412 32),Z2733,Z3959⟩,⟨Z628,Z1791,(R (R Z3097 u44 44) u64 64),Z4099⟩,⟨(R u23 Z934 23),Z2086,Z3591,(R u23 Z934 23)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R u62 Z2337 62),Z3854,(R u32 (R u23 Z1190 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1260,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨(R u1 Z424 1),Z1490,Z2871,Z3993⟩,⟨(R Z722 u110 110),Z1881,Z3333,Z4130⟩,⟨(R u82 Z1007 82),(R u108 (R u98 Z2145 98) 108),Z3666,(R u82 Z1007 82)⟩⟩,⟨⟨Z172,(R u18 Z1306 18),Z2647,Z3918⟩,⟨Z517,(R u32 Z1617 32),(R (R Z2933 u59 59) u61 61),Z4034⟩,⟨(R u112 (R u80 Z812 80) 112),(R u34 Z1922 34),Z3465,(R u112 (R u80 Z812 80) 112)⟩,⟨Z1069,(R (R Z2222 u111 111) u123 123),Z3763,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R Z1391 u123 123),Z2690,Z3941⟩,⟨Z558,Z1746,(R u62 Z2978 62),Z4059⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2010 u111 111) u119 119),Z3540,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1121 82),(R u108 Z2269 108),Z3813,(R u82 Z1121 82)⟩⟩,⟨⟨Z330,Z1429,(R (R Z2750 u119 119) u125 125),Z3965⟩,⟨Z633,(R Z1795 u97 97),(R u62 Z3195 62),Z4108⟩,⟨Z941,Z2093,Z3613,Z941⟩,⟨(R u32 Z1199 32),(R u63 Z2394 63),Z3861,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1277,Z2598,Z3901⟩,⟨(R u65 Z443 65),(R u32 Z1502 32),(R (R Z2883 u55 55) u64 64),Z3997⟩,⟨(R (R Z747 u16 16) u31 31),Z1888,Z3341,Z4147⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3686,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1332 82),Z2656,Z3924⟩,⟨Z524,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2947,Z4040⟩,⟨(R u112 (R u80 Z821 80) 112),Z1958,Z3491,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u18 Z1081 18),(R u112 (R u108 Z2254 108) 112),Z3784,(R u18 Z1081 18)⟩⟩,⟨⟨Z305,(R u32 Z1399 32),(R Z2697 u114 114),Z3949⟩,⟨(R (R Z588 u16 16) u44 44),Z1768,Z3001,Z4063⟩,⟨(R u82 Z906 82),Z2027,Z3559,(R u82 Z906 82)⟩,⟨(R u23 Z1141 23),(R Z2300 u61 61),Z3828,(R u23 Z1141 23)⟩⟩,⟨⟨(R Z347 u87 87),(R Z1446 u96 96),(R u62 Z2761 62),Z3971⟩,⟨Z651,(R u34 Z1811 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4112⟩,⟨Z963,Z2102,Z3617,Z963⟩,⟨Z1227,(R u63 Z2401 63),Z3873,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
