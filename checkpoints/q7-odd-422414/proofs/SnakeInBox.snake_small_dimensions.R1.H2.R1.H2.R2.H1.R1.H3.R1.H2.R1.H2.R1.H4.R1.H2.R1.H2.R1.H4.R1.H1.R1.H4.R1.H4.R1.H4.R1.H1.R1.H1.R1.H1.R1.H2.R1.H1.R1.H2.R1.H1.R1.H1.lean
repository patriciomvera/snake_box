import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2573666 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12013887643) (lf 3244331) (lf 141838208024582)) (node (lf 14161191059) (lf 132505178546321) (lf 117657945423896) (lf 14161191059)) (node (lf 123705863938201) (lf 6510321693) (lf 123705863938201) (lf 123705863938201)) (node (lf 106114751783081) (lf 16175177901) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 84122371432583) (lf 1679561) (lf 3473729) (lf 84122371432583)) (node (lf 47832447000599) (lf 14832836821) (lf 105565330604086) (lf 47832447000599)) (node (lf 12081004712) (lf 1585320401054597152) (lf 12081004712) (lf 12081004712)) (node (lf 12282405043) (lf 1085498367650955440) (lf 12282405043) (lf 12282405043))) (node (node (lf 86321394720907) (lf 14564335817) (lf 3514795) (lf 86321394720907)) (node (lf 119307280507029) (lf 8191327264458147414166) (lf 136355548954736) (lf 119307280507029)) (node (lf 15637881001) (lf 1071984270166999206) (lf 15637881001) (lf 15637881001)) (node (lf 1396146674501828630) (lf 16712114357) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 95667176464522) (lf 15906611405) (lf 3375481) (lf 95667176464522)) (node (lf 720662262378037388) (lf 136904298930391) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1433647) (lf 15906660523) (lf 1433647) (lf 1433647)) (node (lf 101717107875993) (lf 1933532) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 9799024774) (lf 11946770586) (lf 3522863) (lf 9799024774)) (node (lf 12013756563) (lf 1080987069898653840) (lf 131951865233436) (lf 12013756563)) (node (lf 106113677861009) (lf 123709890863261) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030833297) (lf 16175194287) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 110511187435657) (lf 1630279) (lf 3293509) (lf 110511187435657)) (node (lf 100615582834823) (lf 1761367) (lf 136351656640566) (lf 100615582834823)) (node (lf 100616656707719) (lf 1013431976714764496) (lf 100616656707719) (lf 100616656707719)) (node (lf 12282388627) (lf 16443400371) (lf 12282388627) (lf 12282388627))) (node (node (lf 112710479126669) (lf 14564270217) (lf 3424615) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 999917328870719638) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11611234443) (lf 66527500755017) (lf 11611234443) (lf 11611234443)) (node (lf 101167352135830) (lf 1693419988130136120) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 114910844559501) (lf 1712209) (lf 3219847) (lf 114910844559501)) (node (lf 1318945) (lf 136903762043033) (lf 1318945) (lf 1318945)) (node (lf 1071953480082866342) (lf 130857723248842) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 136902151184565) (lf 3227907) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 13355786375) (lf 1441187618913452064) (lf 3359031) (lf 13355786375)) (node (lf 86321931657363) (lf 14430134419) (lf 1753174) (lf 86321931657363)) (node (lf 864779649611399312) (lf 1008927826794610844) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 132504104607889) (lf 1657386792527921232) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 9597722763) (lf 127007083520135) (lf 3359063) (lf 9597722763)) (node (lf 118209782145159) (lf 122610110882003) (lf 136352327729216) (lf 118209782145159)) (node (lf 1035923583082487942) (lf 1013430876934635680) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7852204085) (lf 16376283314) (lf 7852204085) (lf 7852204085))) (node (node (lf 1171471) (lf 1679437) (lf 3441009) (lf 1171471)) (node (lf 7969822190145161560200) (lf 66526426882073) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1400971) (lf 132506789159081) (lf 1400971) (lf 1400971)) (node (lf 35737953558553) (lf 136905574121688) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7674638247921714299016) (lf 7584096337) (lf 100065222246416) (lf 7674638247921714299016)) (node (lf 35736342732817) (lf 136904298930377) (lf 35736342732817) (lf 35736342732817)) (node (lf 1450033) (lf 130857051963562) (lf 1450033) (lf 1450033)) (node (lf 136902151184537) (lf 3449251) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 11208417415) (lf 12953518240) (lf 3522871) (lf 11208417415)) (node (lf 117108525703317) (lf 14564368595) (lf 2031736) (lf 117108525703317)) (node (lf 160532187676712) (lf 1585320401323098192) (lf 160532187676712) (lf 160532187676712)) (node (lf 8855301943827497287824) (lf 132507057856689) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 13624270987) (lf 14027399367) (lf 3318163) (lf 13624270987)) (node (lf 1253401) (lf 122609976631495) (lf 131956428636256) (lf 1253401)) (node (lf 12416589993) (lf 1612345848116297766) (lf 12416589993) (lf 12416589993)) (node (lf 16443154611) (lf 2040053) (lf 16443154611) (lf 16443154611))) (node (node (lf 3154239499) (lf 13758980237) (lf 3277173) (lf 3154239499)) (node (lf 121506840682651) (lf 123709622509781) (lf 121506840682651) (lf 121506840682651)) (node (lf 11879686285) (lf 1117024664621220008) (lf 11879686285) (lf 11879686285)) (node (lf 106115288719541) (lf 16443613405) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 3422740499) (lf 123709085556881) (lf 131951059927056) (lf 3422740499)) (node (lf 53328528744465) (lf 8265118743802991411352) (lf 53328528744465) (lf 53328528744465)) (node (lf 62126769446959) (lf 16175177901) (lf 62126769446959) (lf 62126769446959)) (node (lf 9150449853405433594008) (lf 3211543) (lf 9150449853405433594008) (lf 9150449853405433594008))))) (node (node (node (node (lf 1138823) (lf 1458346) (lf 3359023) (lf 1138823)) (node (lf 10403111059) (lf 132506252353681) (lf 123155503644696) (lf 10403111059)) (node (lf 106113677893777) (lf 15101305045) (lf 106113677893777) (lf 106113677893777)) (node (lf 97318524493969) (lf 15906480301) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 92919001325703) (lf 1745097) (lf 3506497) (lf 92919001325703)) (node (lf 10256777027746147745798) (lf 16443449557) (lf 123157516910646) (lf 10256777027746147745798)) (node (lf 1368103) (lf 123710025212121) (lf 1368103) (lf 1368103)) (node (lf 12148170899) (lf 1085497268139327664) (lf 12148170899) (lf 12148170899))) (node (node (lf 95118293049483) (lf 15638077641) (lf 3539297) (lf 95118293049483)) (node (lf 101715631349911) (lf 999917878962176150) (lf 101715631349911) (lf 101715631349911)) (node (lf 8560118009301034123400) (lf 1071983720075411622) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1396146674501730326) (lf 2039929) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 95667176464518) (lf 14832738445) (lf 3424633) (lf 95667176464518)) (node (lf 990879889489084564) (lf 123709622509721) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1360113478899417126) (lf 15906463915) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 136901614297257) (lf 1958111) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 1105927) (lf 11946770586) (lf 3195187) (lf 1105927)) (node (lf 14161240211) (lf 1080987069898621072) (lf 1425454) (lf 14161240211)) (node (lf 123705863905425) (lf 15101304989) (lf 123705863905425) (lf 123705863905425)) (node (lf 106114751733905) (lf 1958119) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 110512261177481) (lf 6912925767) (lf 3342661) (lf 110512261177481)) (node (lf 118207768879239) (lf 1540279456911474758) (lf 123158187999296) (lf 118207768879239)) (node (lf 127005875314855) (lf 1013431976714764448) (lf 127005875314855) (lf 127005875314855)) (node (lf 1466515) (lf 15235440819) (lf 1466515) (lf 1466515))) (node (node (lf 112711552966797) (lf 15638012041) (lf 3457383) (lf 112711552966797)) (node (lf 7969822190145161576596) (lf 1777753) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1417387) (lf 132506789404841) (lf 1417387) (lf 1417387)) (node (lf 101167352037526) (lf 1693419987324829752) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 114910844690577) (lf 7583965261) (lf 3383707) (lf 114910844690577)) (node (lf 18143888220177) (lf 136904298930389) (lf 18143888220177) (lf 18143888220177)) (node (lf 1071953480082866318) (lf 130857723248810) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 136901614280857) (lf 3260675) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 10134610055) (lf 1441187618644951072) (lf 3424567) (lf 10134610055)) (node (lf 99516071190675) (lf 117661972979858) (lf 1835104) (lf 99516071190675)) (node (lf 1008894837687255184) (lf 15101321431) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8855301943827497320616) (lf 1657386792527921200) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 10403029131) (lf 127008023044231) (lf 3473751) (lf 10403029131)) (node (lf 819738705199775878) (lf 119311441748119) (lf 123159664394326) (lf 819738705199775878)) (node (lf 11879653543) (lf 1859683) (lf 11879653543) (lf 11879653543)) (node (lf 7852236853) (lf 15168323762) (lf 7852236853) (lf 7852236853))) (node (node (lf 25839664226315) (lf 14027432139) (lf 3457393) (lf 25839664226315)) (node (lf 10537361555) (lf 66526963769429) (lf 10537361555) (lf 10537361555)) (node (lf 11879686315) (lf 136904835670185) (lf 11879686315) (lf 11879686315)) (node (lf 66524816023607) (lf 136905574121656) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 7674638256168252850312) (lf 7583965201) (lf 105562780467216) (lf 7674638256168252850312)) (node (lf 53328528777233) (lf 123709622395033) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737416622125) (lf 1941613) (lf 35737416622125) (lf 35737416622125)) (node (lf 136901614182553) (lf 3482023) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 13355901063) (lf 12953452704) (lf 3350935) (lf 13355901063)) (node (lf 954862087250813074) (lf 14832804051) (lf 105564793733166) (lf 954862087250813074)) (node (lf 1417385) (lf 12986944727638820388896) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 1085498367919587536) (lf 1466419) (lf 1466419))) (node (node (lf 11476885643) (lf 14564270279) (lf 3375457) (lf 11476885643)) (node (lf 48932092846089) (lf 122609976631447) (lf 136354475212896) (lf 48932092846089)) (node (lf 11879653513) (lf 1612345848116068390) (lf 11879653513) (lf 11879653513)) (node (lf 12416622741) (lf 16712114357) (lf 12416622741) (lf 12416622741))) (node (node (lf 3154239495) (lf 14832771277) (lf 3309941) (lf 3154239495)) (node (lf 121506572230805) (lf 136903762043093) (lf 121506572230805) (lf 121506572230805)) (node (lf 15906250925) (lf 16040960227) (lf 15906250925) (lf 15906250925)) (node (lf 101717107974297) (lf 16376496348) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10134659219) (lf 132505178579089) (lf 1245208) (lf 10134659219)) (node (lf 53330676293657) (lf 9150562459341049888920) (lf 53330676293657) (lf 53330676293657)) (node (lf 62125695688721) (lf 1941709) (lf 62125695688721) (lf 62125695688721)) (node (lf 9150418326558640242840) (lf 3522841) (lf 9150418326558640242840) (lf 9150418326558640242840))))) (node (node (node (node (lf 1204359) (lf 1458330) (lf 3440943) (lf 1204359)) (node (lf 12013723795) (lf 1080987069898653896) (lf 136349643374616) (lf 12013723795)) (node (lf 123705863938193) (lf 123709890928797) (lf 123705863938193) (lf 123705863938193)) (node (lf 106114751766673) (lf 1974511) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 110511187370119) (lf 1745101) (lf 3547567) (lf 110511187370119)) (node (lf 100615582834835) (lf 16443482325) (lf 126456051843126) (lf 100615582834835)) (node (lf 56628540203047) (lf 123710025212113) (lf 56628540203047) (lf 56628540203047)) (node (lf 1482931) (lf 16443531475) (lf 1482931) (lf 1482931))) (node (node (lf 112710479093899) (lf 14027399305) (lf 3260771) (lf 112710479093899)) (node (lf 101715094462601) (lf 972895731106496662) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400875) (lf 1908841) (lf 1400875) (lf 1400875)) (node (lf 101717107957911) (lf 1693419988130267224) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 95667109314694) (lf 15906480269) (lf 3449251) (lf 95667109314694)) (node (lf 990879889489084556) (lf 136903762043081) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1360113478899417102) (lf 16040878251) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 136901614297241) (lf 1949918) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 10134560903) (lf 35738221977629) (lf 3277107) (lf 10134560903)) (node (lf 14161436819) (lf 1728595) (lf 1490998) (lf 14161436819)) (node (lf 123708011454617) (lf 14832803997) (lf 123708011454617) (lf 123708011454617)) (node (lf 132504104607913) (lf 1958063) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 110512261243017) (lf 127008023060679) (lf 3359055) (lf 110512261243017)) (node (lf 118209782161559) (lf 1540279456911474710) (lf 126456722931776) (lf 118209782161559)) (node (lf 127005875298439) (lf 1013431976714698912) (lf 127005875298439) (lf 127005875298439)) (node (lf 4094074931) (lf 16376414418) (lf 4094074931) (lf 4094074931))) (node (node (lf 918828891648401546) (lf 8560262142083443769480) (lf 3285391) (lf 918828891648401546)) (node (lf 7969822186296669536392) (lf 66526963769431) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11745452171) (lf 128108608430249) (lf 11745452171) (lf 11745452171)) (node (lf 100617260679318) (lf 136905641238713) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 6493974569610265067656) (lf 6510223433) (lf 1179664) (lf 6493974569610265067656)) (node (lf 35736342732825) (lf 123709622493337) (lf 35736342732825) (lf 35736342732825)) (node (lf 1071953480082833550) (lf 130857723052202) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 106115288604825) (lf 3285391) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 11208351879) (lf 106115221553312) (lf 3473719) (lf 11208351879)) (node (lf 117108257235091) (lf 1744981) (lf 1884262) (lf 117108257235091)) (node (lf 1008911880453030032) (lf 15034212566) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8855234388183685070992) (lf 1657386792527724592) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 10403045515) (lf 117661167575174) (lf 3490135) (lf 10403045515)) (node (lf 963853893275631750) (lf 122610110881991) (lf 136353804124246) (lf 963853893275631750)) (node (lf 12416524455) (lf 2900067) (lf 12416524455) (lf 12416524455)) (node (lf 12416622771) (lf 2007157) (lf 12416622771) (lf 12416622771))) (node (node (lf 25839664226311) (lf 14832738507) (lf 3506545) (lf 25839664226311)) (node (lf 10537361547) (lf 66526963769417) (lf 10537361547) (lf 10537361547)) (node (lf 11611234445) (lf 1080992019110232232) (lf 11611234445) (lf 11611234445)) (node (lf 66524279136281) (lf 136905573990584) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 7674638256168252833928) (lf 62128917192721) (lf 123154966773776) (lf 7674638256168252833928)) (node (lf 53330676293661) (lf 136904298930329) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737416622121) (lf 1974509) (lf 35737416622121) (lf 35737416622121)) (node (lf 7084382990303170461848) (lf 3547567) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 13356032135) (lf 106115221553312) (lf 3375425) (lf 13356032135)) (node (lf 954862087519248530) (lf 16443416787) (lf 123156980039726) (lf 954862087519248530)) (node (lf 1482921) (lf 1585320401323098144) (lf 1482921) (lf 1482921)) (node (lf 168228769128466) (lf 1085498367919587504) (lf 168228769128466) (lf 168228769128466))) (node (node (lf 13624369291) (lf 15638012103) (lf 3440993) (lf 13624369291)) (node (lf 84628054252200188107210772) (lf 122609976533143) (lf 131956831289446) (lf 84628054252200188107210772)) (node (lf 15637815465) (lf 131407143526567) (lf 15637815465) (lf 15637815465)) (node (lf 16443187381) (lf 2007253) (lf 16443187381) (lf 16443187381))) (node (node (lf 96216999387275) (lf 15906513101) (lf 3342709) (lf 96216999387275)) (node (lf 121506572230797) (lf 119311441764505) (lf 121506572230797) (lf 121506572230797)) (node (lf 15906218125) (lf 16040960171) (lf 15906218125) (lf 15906218125)) (node (lf 136901614297269) (lf 1999084) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 10403094675) (lf 132506252353737) (lf 100065759117336) (lf 10403094675)) (node (lf 53330676293649) (lf 9150593986187708924056) (lf 53330676293649) (lf 53330676293649)) (node (lf 62126769446929) (lf 1941677) (lf 62126769446929) (lf 62126769446929)) (node (lf 9150449853405433495704) (lf 3260709) (lf 9150449853405433495704) (lf 9150449853405433495704))))) (node (node (node (node (lf 1204363) (lf 1392794) (lf 3506479) (lf 1204363)) (node (lf 14161207443) (lf 1080978823225868432) (lf 1277980) (lf 14161207443)) (node (lf 123708011454621) (lf 15101305037) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607917) (lf 16175194343) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 110512261111943) (lf 14228750536) (lf 3178821) (lf 110512261111943)) (node (lf 118207768879251) (lf 14832803989) (lf 131953610063926) (lf 118207768879251)) (node (lf 100617059377319) (lf 123710025212065) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499315) (lf 16443531443) (lf 1499315) (lf 1499315))) (node (node (lf 95118293082253) (lf 15638143177) (lf 3359079) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 999917878962077846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 163830185680906) (lf 66528037642343) (lf 163830185680906) (lf 163830185680906)) (node (lf 101167352135846) (lf 1693419988130267192) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 82209907429036952849072136) (lf 183623811121166) (lf 3187075) (lf 82209907429036952849072136)) (node (lf 990879889489035404) (lf 119311441666201) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1360113478899384334) (lf 15235375275) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 106115288703129) (lf 3162371) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 11208302727) (lf 1441187618913452080) (lf 3326259) (lf 11208302727)) (node (lf 7748434236364146507923) (lf 14430150867) (lf 1572928) (lf 7748434236364146507923)) (node (lf 123708011454609) (lf 14832738461) (lf 123708011454609) (lf 123708011454609)) (node (lf 132503030800529) (lf 16040911023) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 900812294115631238) (lf 118210990497927) (lf 3490127) (lf 900812294115631238)) (node (lf 118209782145171) (lf 1540279456911376406) (lf 131954281152576) (lf 118209782145171)) (node (lf 819750800968704134) (lf 1013431976446263456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7852171315) (lf 16376414386) (lf 7852171315) (lf 7852171315))) (node (node (lf 918828892453707914) (lf 13691871370) (lf 3375473) (lf 918828892453707914)) (node (lf 7969822190145161576584) (lf 53332287348761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1433771) (lf 136905372803241) (lf 1433771) (lf 1433771)) (node (lf 1515577) (lf 136905641107641) (lf 1515577) (lf 1515577))) (node (node (lf 7674566190327676371080) (lf 7583965257) (lf 95667175669776) (lf 7674566190327676371080)) (node (lf 53328528777241) (lf 136903762026649) (lf 53328528777241) (lf 53328528777241)) (node (lf 1071952929991475342) (lf 129757540335786) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 136902151184553) (lf 3350935) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 13355835527) (lf 12953518256) (lf 3506487) (lf 13355835527)) (node (lf 99516339658901) (lf 7852433429) (lf 1966192) (lf 99516339658901)) (node (lf 434221) (lf 1843297) (lf 434221) (lf 434221)) (node (lf 8855301943827497320592) (lf 1657386792259289136) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 11476787339) (lf 126457260597382) (lf 3539287) (lf 11476787339)) (node (lf 963870385950048390) (lf 122610110881943) (lf 126458870415456) (lf 963870385950048390)) (node (lf 15637749927) (lf 1892579) (lf 15637749927) (lf 15637749927)) (node (lf 12148170901) (lf 204517015191604) (lf 12148170901) (lf 12148170901))) (node (node (lf 3154255887) (lf 15906480331) (lf 3539313) (lf 3154255887)) (node (lf 85772310036618) (lf 66526963769369) (lf 85772310036618) (lf 85772310036618)) (node (lf 15906218155) (lf 1117020816129196200) (lf 15906218155) (lf 15906218155)) (node (lf 66524816023577) (lf 136904768684216) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 3422724115) (lf 132506252353741) (lf 126453501706256) (lf 3422724115)) (node (lf 35736342700049) (lf 136903761928345) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737416622097) (lf 16175177933) (lf 35737416622097) (lf 35737416622097)) (node (lf 9150449853405433594024) (lf 3522833) (lf 9150449853405433594024) (lf 9150449853405433594024)))) (node (node (node (lf 7305658333200028598407) (lf 178126521466952) (lf 3440961) (lf 7305658333200028598407)) (node (lf 1237015) (lf 14295916693) (lf 131953073193006) (lf 1237015)) (node (lf 1482925) (lf 1585320401323032608) (lf 1482925) (lf 1482925)) (node (lf 12282405043) (lf 1085498367919390896) (lf 12282405043) (lf 12282405043))) (node (node (lf 13624500363) (lf 13490512009) (lf 3490145) (lf 13624500363)) (node (lf 101715094462613) (lf 999917878962176198) (lf 136354877866086) (lf 101715094462613)) (node (lf 12416524425) (lf 1071984270166999238) (lf 12416524425) (lf 12416524425)) (node (lf 1396146674501828646) (lf 2007221) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 96216999387271) (lf 14027432077) (lf 3252619) (lf 96216999387271)) (node (lf 121506572181645) (lf 123709622509769) (lf 121506572181645) (lf 121506572181645)) (node (lf 1062946280693907596) (lf 15906660555) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 106115288719529) (lf 1999068) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 12013707411) (lf 123709085524113) (lf 105563317338136) (lf 12013707411)) (node (lf 106113677893785) (lf 1810525) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751783085) (lf 16175177933) (lf 106114751783085) (lf 106114751783085)) (node (lf 9150449853405299277976) (lf 3326245) (lf 9150449853405299277976) (lf 9150449853405299277976))))))
set_option maxRecDepth 65536 in
private def p2573666 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f60bd817d0935 0x5f4237817908e5 0x11be120822682fb 0x12ea223c46b088d) (w 0x118a24dc4b7068e 0x131620f84c388ca 0x131e231846508a1 0x89a264c337067d)) (q (w 0x11ac20144cb85ce 0x118c232843c8807 0xf24266c32108c7 0x13461a383c4899f) (w 0x1182269c46b08c1 0x9d42364447888e 0xfcc22544d5892e 0x135e09a81c88897))) (q (q (w 0xd62269c4d30821 0x11ac22744d9826e 0x137623183c889b7 0x58a26fc14f02dd) (w 0x5e410944e1824a 0x139605582c689c7 0x6fa273c1ab0011 0x8e411b44e983a6)) (q (w 0x13b60ab83dc89d7 0xf5a277c3750735 0xee41d844f185d2 0x13d60f3812089e7) (w 0x108c27bc441087d 0x13ee13e832e89f3 0x10be2038441085d 0x10aa1f8c3f10825)))) (q (q (q (w 0xfbe1ff821f07de 0xffe1838303044d 0x104e1f0815b0435 0x132a215c1ed09e9) (w 0x11ac20842dd85ba 0x10c2265c41d0823 0x13f6230843188d6 0x13fe1cb83f508ad)) (q (w 0x86a1fac3f50811 0x74c25d450182fe 0x1032281c4a30956 0xfb61fe819d07da) (w 0xf521fec03502dd 0xc4c1f245058772 0x85c0a982028a0f 0x81401d82028a13))) (q (q (w 0x14360a781688a17 0x10b2287c14f06d9 0x99c21d846b88d6 0x144e1dc83d08a23) (w 0x86228ac1870435 0xff41034517821a 0x2721fec3e3029a 0x1f603e82a701b6)) (q (w 0xd5a06dc1b70139 0x6de1cf839d0486 0x146612082470741 0x7e228dc3f308a5) (w 0x7ea0fcc1fd023a 0x84a0fec11b023e 0x47c0fb451d82ee 0x66c101451f8236))))) (q (q (q (q (w 0x5041264521828a 0x14960da82048a47 0xf2a1f3c46707cd 0x1212233c1c309a6) (w 0x85a0e8c1d103a6 0x7541e444d3831a 0xdc01c83708a4f 0xe626d842c806f)) (q (w 0xfce22983f30841 0xed41ef442d8426 0x136e0e9848e88a7 0x14a616e80a70581) (w 0xf82295c13302d5 0x5dc23c452d86e6 0x11e60b08179093e 0x112224fc1d50961))) (q (q (w 0xa84113444988ca 0xe7c09e835688cb 0xb7c113452f8736 0xbc411342d985b2) (w 0x66408d81968a63 0xf540a08354832f 0x4f41eb419987a2 0x102627f84088a67)) (q (w 0x7340e481350261 0x41f384268263 0x10c07043e7843e 0x86409c81fa8087) (w 0x9f411344278436 0xcce19983ae84fb 0x82a27fc1a70399 0xfbc08c420b834e)))) (q (q (q (w 0xcb4120832a87df 0x14de15183da8a6b 0xc82015c02b044d 0x110422a453984ea) (w 0x14ee0d3820488ab 0x81a272c2dd09c9 0xb941e8453d82a2 0x5041ea453f86a6)) (q (w 0x8ec161454187a2 0x132c10945438592 0x6bc1f681188997 0x96c13180708233) (w 0xfb60d383b284c7 0x151608782790659 0xca41958105050d 0x8622a3c2250446))) (q (q (w 0xbb4113454981fe 0xbac298454b85e6 0x9f613b827c85d7 0xf2a298c1b90405) (w 0x13361a382d7099a 0x10fa0b7c52b02dd 0x9c41ca443f88aa 0x14ae138831e88ab)) (q (w 0x15361b8803d040d 0x82a2a7c2710721 0x69c1d8455182a2 0x15560d382028aa7) (w 0xd8410145578076 0x4a40f081ca8ab3 0x10d622084348ab7 0xcba220c15109cd)))))) (q (q (q (q (q (w 0x8dc15f455d8216 0x106621284188abf 0x158615f801b0585 0x157a2b1c1410439) (w 0x78c1eb455f8ac2 0x159e1bd82268acb 0xf922b4c29d0331 0xe2c1f2456b870a)) (q (w 0xd0400e82348adb 0x13641a1456f867e 0xee41ee44d9867e 0x15ce1dc83da8ae3) (w 0x80a10fc429043d 0xc82214c3dd074e 0xe1429745118a22 0xda401f824e8aeb))) (q (q (w 0xc0c1ed457786d6 0xa841974579877a 0x640e3457b865a 0x1fc06d457d8392) (w 0x156e054855a81b7 0x22a3c3050a8d 0xfac00043e987d2 0xfae21283f68003)) (q (w 0x102a1fbc42507f5 0x117c1f443fb88d2 0x102e226844487d3 0x87a000c44d0001) (w 0x106c207421f8872 0x106e00b8236881f 0x109600280870261 0xab61e484fd0559)))) (q (q (q (w 0xeca21cc37f0a5d 0xa4a14ec3af053a 0x2341494445810e 0x9e4082832c889b) (w 0x13141e5445f8612 0x66c19944698426 0xab605082ac8667 0x13160f481ef0241)) (q (w 0x13f607280690435 0xab2297c0150011 0xfcc1cb42ad83aa 0x234212457f8426) (w 0x109612a8368811b 0x4822c0c2ff07c1 0xc3c1134583877e 0xa8429b4585861a))) (q (q (w 0x161e0c8821a8a6f 0x8e611e82390735 0x16261cf82430739 0xda2264c38b0991) (w 0x16361c5858b866e 0x6c61e581b1076d 0x163e1de828f0759 0xeba0d8c1b10789)) (q (w 0x64410e4591877e 0x165612c806e8b27 0xd02277c38509dd 0xc622cbc343047a) (w 0xdd41f044dd89ba 0x162c12a85768b33 0x8e415f458b866e 0x90412384ee8473))))) (q (q (q (q (w 0xe141ba82390483 0xefc0d283ae8473 0x16761be81210b37 0x8e42bb83a507b9) (w 0xe9606a82068473 0x9f4196459f82a2 0x168e11582ae8b43 0x13ea2d2c14b040d)) (q (w 0x69c0e345a78482 0x34403d809c8b53 0x8bc163407b819e 0xb9416d82268b57) (w 0xbdc177822685b7 0xa8412d846e85df 0x11be1bb839a85ef 0xf7a2d6c37d07c1))) (q (q (w 0x4e41eb45af8782 0xdd41c2834f073a 0x16ce13e84ee8b63 0xec2237c27d08dd) (w 0xf722dac3bb034a 0xe041ee45b786f6 0x16ee1ba83dc8b73 0x11361d6844d075d)) (q (w 0xd522dec1b50405 0xdf41ee45bf827a 0x170e21f83948b83 0xc42231c4630639) (w 0x2bc16145c58446 0x14dc11345c78522 0x116a2e4c3750482 0x10fc190421f843e)))) (q (q (q (w 0x6cc1e3445b8722 0x172e21f83968367 0x8122e6c2750a72 0xbc41ff45cf89ce) (w 0xf6a178c32f065a 0xefc1ef43db86f6 0x174e1df83dc8ba3 0x14e613a85c30a71)) (q (w 0x13622e1c3a706dd 0x140c1e344d9866e 0x6404380088a07 0x175e0eb84a88bab) (w 0xdc22ecc03b0011 0xc1411345db866e 0xa641d643058612 0x177619b83098546))) (q (q (w 0x80a14cc2990889 0x95c1274445834a 0x6c22efc37106d6 0x7b410e41b1843e) (w 0x79c10c421f8316 0x178e0c2821a8bc3 0x11a22f2c1ab0409 0xcea234c179068e)) (q (w 0xcee1a383cb088e 0x111e10380890405 0x592079c0f3090d 0x10240b345e787ea) (w 0xd0c09b812e8813 0x984188412f867e 0x17a61ef83dd067f 0xb1a2f5c187042d))))))) (q (q (q (q (q (q (w 0x6fa2f6c247047a 0xf722f7c41d0822 0x81c102835d0752 0x17ce11682c68be3) (w 0xf822fac125096d 0xb6c22643838706 0xb6e18483b90b6e 0x6d4184c5c10241)) (q (w 0xebc16d83d50a82 0x95c1b842db8772 0x15c236425786d6 0x17de11582668b6f) (w 0x116a2fcc273072d 0x17d4251445b84e2 0x17ee13984748beb 0x17f6103803d049d))) (q (q (w 0x4822c0c3730b01 0x14ba0bfc18102fe 0x111c0b58169006a 0x8ac24a4169840e) (w 0x118e23183c882d7 0xd02297c3370685 0xa6c14945ff866e 0x322301c3b10c03)) (q (w 0x9c41904605804a 0x3e413984cc8643 0xe761ba839c8c0f 0x18260a7838d0bbd) (w 0x87226fc38d09bd 0x22c1d8460b83de 0x17400445e58bca 0x17bc107405d80be)))) (q (q (q (w 0x9e413f82268bdf 0x4c00c816c84f3 0x96c1ff83108c1b 0xa2a307c2a50b0a) (w 0x812144c2890442 0xa2e0dc85310076 0x5e41c9c3470725 0x6240c781208a63)) (q (w 0xf7430783e08c23 0x16261c285888c1f 0xe7c1d1838706ad 0xdd41e083dc86af) (w 0x16c417b84ee870f 0x7bc10b434f869e 0x9f613e832889df 0xe1c090834f0b31))) (q (q (w 0xe1e1408226869f 0x16c6123823b0991 0xd8c1c5858b07c1 0x10be217816686c7) (w 0xe2c1b182570bf9 0xcdc2c74363866e 0xd8c0a883708bfb 0x159a309c3370716)) (q (w 0x17f61b1858d0bfa 0xe44137826b0361 0x10cc218851b08c2 0x33423d82d10556) (w 0xeb40a0828d053e 0xdd41de849706b2 0x6c2b382950bba 0x15bc11a83450022))))) (q (q (q (q (w 0xcdc1c585fd0922 0x16341b984990452 0xb44156401b86c6 0x175404080cd08f6) (w 0x12340d583b3051a 0xefc09081350256 0xe2c1b8858d02ae 0x2422683b5066e)) (q (w 0x8fc2cb84910c26 0x88c11d822d0462 0xe2c24c83630036 0xcdc16d401b866e) (w 0x164200dc01b0103 0xcdc2cd40cd8342 0x4ac0a581208257 0xcdc1c58343026e))) (q (q (w 0x1672095c01b0992 0x6c2648343026e 0xe2c19b812b06d6 0xb341eb84988037) (w 0xb44241412b8596 0xb3c25d4157859a 0x12020abc157090a 0x11ea0d8c4b305ae)) (q (w 0x6c425a423185ae 0x8f42af415782ae 0xe341f241b1857e 0x8f611b82c4846b) (w 0x9ae110854b09f5 0x9be0c681870241 0xf92146c01b0929 0x8fc0174295871e)))) (q (q (q (w 0x11b407e8492805f 0x8fe16c832e81fb 0xbe214fc09701a1 0xa62155c221044a) (w 0xe3428742998566 0xace07e848e855b 0x87a17cc0ff0bc1 0xe141ce421f8212)) (q (w 0xd661c2846e8687 0x186030800300c5 0x13f2031c1ab0bc9 0xe2c2c543638206) (w 0xe3e1c584d886d7 0x11b21c8c1fd042d 0x9c41398493021e 0xf5e04180d6873b))) (q (q (w 0x13a219c0830165 0x20c102426584ca 0x2b605681c888df 0x482240c38107c1) (w 0xf406b419f833e 0xf1a242c447040e 0x69c2be44b3868e 0x4a40cf81c8896b)) (q (w 0x6f41d744d98032 0x13f618e8492875f 0xc82287c14b0aa9 0x20c0e4432189ee) (w 0x15f60bd846c8adf 0x75416880a108cd 0x7740f1812088cf 0xf741cc83d28b17)))))) (q (q (q (q (q (w 0xf040904399842e 0x85c0c384d30732 0x134e1dc83d28733 0xd0a262c4c50731) (w 0x61c1cc83dd079a 0x1321ccc375098a 0xf3607380e30066 0x10b60bc842d0a61)) (q (w 0x13a419c83b50665 0x130c1f88449078e 0xa2c23780088667 0x6f40e381c90032) (w 0x103c22e41c78372 0x11e40be84ae8517 0x64e09c819282fb 0xf52207c0d30011))) (q (q (w 0xa74149444985ea 0x3fc10d429d8766 0xeec0f483d488bb 0xcb4176827888f3) (w 0xee41ef44c58656 0x16460f385168a63 0xc62266c2710999 0x11641db42d585aa)) (q (w 0xf2c19a82d30816 0xf7a18cc339078e 0x6cc18c4335877a 0x1054208844b08c2) (w 0xe141cf41b3837e 0xffc19541bf86ea 0x54c0ad836c8633 0x9ee13d83868673)))) (q (q (q (w 0x221c3c1bd07b9 0x91c2df40a5814a 0x16121e5c50509a6 0x14142698531048e) (w 0x102e1a88226848f 0xe9220ac10b0989 0xeac16d414d829a 0x112e06c8204874b)) (q (w 0x11660e885d708f9 0x7460e8849f08fd 0xf5223ec0a108f5 0x14120f5c3c103d6) (w 0x7ce0f5812103e6 0xcfe298833f0ae1 0x4821e0c5410241 0x13160f0849f83b6))) (q (q (w 0x7220e3c1c707b9 0xbfc23144d3898a 0x5e422a459d876a 0x16fc21f852a8b7f) (w 0x9c42e5852a887f 0x12141d383708b7f 0x172e1f183718406 0x138a2eac1790b7d)) (q (w 0xf7227cc52b09f2 0x14ae1be814b0b96 0x172e0d3850f09a5 0x10be092842f0bed) (w 0x81a2ebc4b50011 0x1406b45e18292 0xc3c1c145e58006 0x184e1be85708bfb))))) (q (q (q (q (w 0x6860ed81a10159 0x52c1be824f06d9 0xd020edc3e30bfa 0xd061f18141026a) (w 0xf722efc3e30bbd 0x18441a145fd86c2 0x6cc1a28347092e 0x74c0cd81a50bde)) (q (w 0xf020d9c01b092a 0xdf41bd82ef03d6 0x2920f5c3b90ae2 0x544054c4d30152) (w 0xf062aa850f034e 0x13a2136c26d05a9 0x100c20881630a42 0x6741fd83f885ab))) (q (q (w 0x70c03c81ad0146 0x101400583f109d2 0x51406981630012 0x6cc2cf8203040a) (w 0x83c07a80fd090e 0x49416a841d0426 0x12640e9801b092a 0xaa405c848d03d6)) (q (w 0x2e24583150782 0x6fc1ba82430c1d 0x125c0b880a38686 0x2e245800b02f2) (w 0x124a07ec3470519 0xd7c214400b8016 0x2c247416386ce 0x6b61dd83d28017)))) (q (q (q (w 0x4f40d9c1530241 0x83e2be8496837f 0x11b2154c3f502ce 0x176c0db40f381e6) (w 0x4840a58379090a 0x7c40f681e707c6 0xf7216ac45d042e 0x6340c383750b06)) (q (w 0xce216ac00b05aa 0x4240ca814b090a 0xf8c2a48219042e 0x177a1afc2d50016) (w 0x13d40a5833902c6 0xd7c1f1859f08ba 0x14ac27a41638016 0x58e005835f02c6))) (q (q (w 0x126418080fd0b7d 0x13c42498497090e 0x8640748549062a 0x85c09e821702e2) (w 0x2c16a816303da 0x81428580d68017 0x3ee07d847a82c7 0x3be23d80ef090d)) (q (w 0x7640ef850f0241 0xc0608185e285ab 0x4821afc3470b99 0x40c3054367830a) (w 0x3e423d43798316 0x4c27f40f988da 0x2bc05880088777 0xb2411d82fc8783)))))))) (q (q (q (q (q (q (q (w 0x77c2eb423b8586 0x3341f68121011a 0x81401d850f06ca 0x67a046c555034e) (w 0x85c0e481cb0266 0x72e0ef8120819b 0x17620efc271092d 0x81410181c90106)) (q (w 0xb54161c1a7096a 0xb560ad81948593 0x8621e9c5b702c9 0x57413243f581d2) (w 0x5f60b0817c84cb 0x11ba1fcc0d50bc1 0x7b428b4085810a 0x76e1fc81da87f7))) (q (q (w 0x3320ecc1d90431 0xe42fb40cd8396 0x15ec17d4039872e 0x35400441cb865e) (w 0xcba1fcc207088e 0xbb42d0445d8a96 0x131c26842ed8656 0xe3428643938726)) (q (w 0x3cc249446f824e 0xf1c05d83c481e7 0x11441f584c300ce 0xd1c13985f908ae) (w 0x8d404683e480cf 0x11ec033846c811b 0x83c24b8499092a 0x3ac23640678b6e)))) (q (q (q (w 0x11b205dc47b090e 0x3ae24c849306be 0xed41f083730725 0x2362b6808c86bf) (w 0x2bc1d882a30475 0x2be14885c70352 0x4c211dc0fb091d 0xc842114131834e)) (q (w 0xc862ab85508547 0x11ea1c9c08d091d 0x12541e2c46903ae 0x8ec11883930916) (w 0x2940984393811a 0x155c1c9853d014b 0x8d424b8393014a 0xa3e14783b0814b))) (q (q (w 0x3d624780f5090d 0x89a052c0a50931 0x95412743938872 0xd44015824c87d7) (w 0x45608a83cc8057 0x226044808b0765 0x157a1e6c56b0149 0xd7c1ef44398542)) (q (w 0xf161e2849686bf 0x159200ec01d058d 0xef414744c786a6 0x134614883b2851f) (w 0x11f424841a98352 0x30e061850488fb 0x129c25e812509d1 0xb0611782c089a7))))) (q (q (q (q (w 0x32406781bb0139 0x13d61ba857689e3 0xb1a286c1d10941 0x124a00bc0170026) (w 0x43c10d40f981f2 0x96c13085748a43 0x14f613f832e8a57 0x182a2a8c1e50159)) (q (w 0x15720f7c1ef0a66 0x8bc272427f84fe 0x3d607a849289cb 0x14ce04880a70191) (w 0xc422abc3750b11 0xdac19b82610b1e 0xe4e1c283928abb 0x16aa2b2c2210b89))) (q (q (w 0x183c2ba457b8162 0x8e4113457586ea 0x153a11cc375070a 0x4ba1f9c4e307e6) (w 0x8b42cb82c70032 0x14f22a7c38b066e 0x61c2c1453d821e 0xdd42ab83dd031a)) (q (w 0xb7c1ff41878b0a 0x15942ae852a8afb 0x160e22c82128a57 0x121a2c4c58701f1) (w 0x3b6247847b01da 0x7627f801d0261 0xd5e1ab85630745 0xe8e23b812508e1)))) (q (q (q (w 0x13fa2b1c14d0b9d 0x103a096c12d0162 0xee2aa853b0076 0x5360a6840f0ac5) (w 0x5a2096c12d0075 0x954156440f82e2 0x74c199456384c2 0x10e614d84388667)) (q (w 0x154a2cbc3650aa9 0x1142152c29b054a 0xd1c0bc83970666 0x11462d8854e872f) (w 0x16403c82d307cd 0x70c1a4831d00b6 0xccc27b816709d2 0x107c21184030822))) (q (q (w 0x74c0928213083a 0xa54228822680b3 0x15742c78313060e 0xc4c11c405b866e) (w 0xcca14ac303060e 0x12540928349868e 0x12640e984e3083e 0x107a1f3c48b092e)) (q (w 0x8d41f343498692 0xf9e02d82950626 0x5f413980570811 0x123a239c4af08e6) (w 0x11b21f3c48d07ce 0x9e4078c48701e2 0xc0c189857d065e 0x494239448781d2)))))) (q (q (q (q (q (w 0xd1c19782790942 0x12b425884af0afa 0x122c1f380e9090e 0x8d402d82950606) (w 0xb4c1f742958626 0x84418e826d041a 0x98a106c41f087a 0xb1c11b8011002e)) (q (w 0xb2c08c83c88023 0x70c04f80790022 0x83426183f109a6 0x5c40be817502e6) (w 0x12e40e9812500b2 0xbfc2608489097a 0x494199401184a2 0x138c25b849b083e))) (q (q (w 0x126402cc1d309f2 0x462b282ff0022 0x129425383470ba9 0x14ac00884a90946) (w 0x10e411a83110916 0xa542b2805b05fe 0x4662b285748023 0xb120b9c40f0425)) (q (w 0x48c04f84df0836 0x107420884e90382 0x12640a781d302e6 0xa6c14782a10336) (w 0xf8c2b285630622 0x16427c84ba8247 0x122c00581d1092e 0x46424682ff0246)))) (q (q (q (w 0x3d414a805b0022 0x125a008c48f052a 0x4941cb405980b2 0x124c24a81df092e) (w 0x8e411a848b08a2 0xc3c2c28499091a 0x123c008830b061a 0x3ee07d84928233)) (q (w 0x108c091c4f709f9 0x93416582e70b06 0x4f409d82890566 0x5c40d281210306) (w 0x5a4101822f06ea 0x5360a7814d055a 0x13242cd834d0241 0xf4a0b9c22d066e))) (q (q (w 0x10740c781758806 0xefc0a285830242 0x155c1ee836d02e2 0x12620c1c3e306ea) (w 0x13e4253405980b2 0x11640c180590946 0x122c005817301f6 0x167c0ed824f029a)) (q (w 0xf8c185830f05fe 0x123c00881190b0a 0x8642f1842a8023 0xd941ad842880b3) (w 0xd1c1ce840881f7 0x125424b820f024a 0x15ac213848d0932 0x16dc1f280fb0b36))))) (q (q (q (q (w 0xdba08cc2350916 0x65416a814b090a 0x46408683fb0436 0x16c1ff857d0a7a) (w 0xf9407d856b046a 0xea40b141198022 0x48c203414d8522 0x62c07485b702ca)) (q (w 0x10ac10b821902e2 0x5342af82cb05fa 0xdbc0a2814b0242 0xc442f4826104aa) (w 0x166c08c858f0aca 0x16c11a848b01f6 0x46600883e505fe 0x86c215815307f1))) (q (q (w 0x48e07f854909ca 0x17c41d683b500cd 0x109c07480d90206 0x15ac07d848b0b36) (w 0x1614091838b046a 0x441f28119061e 0x4660c0812081f7 0x80c0b481a502fd)) (q (w 0x8f2091c3e3029e 0xbf42f28291010a 0x536147820502c6 0x1c20b9c18b06cd) (w 0xdb401a8261050a 0x81c24280d70066 0xe9c2fe40358aca 0x954130836880e3)))) (q (q (q (w 0xd206bc58f0622 0xc240b98217027e 0x109c1d380710226 0x15940a681a50356) (w 0x2c1f1831301ae 0x159402d85750246 0xd607d83130022 0x80c0b481a50231)) (q (w 0xd841c340d7829e 0x86421381138b36 0x7a08cc2030896 0xac415d824d026e) (w 0x1c42bb83d9075a 0x40c103828900c2 0x109c117802701b2 0x4640d284e70242))) (q (q (w 0x61c2c2830f0626 0xd40ed80d70b3e 0x2c00880fb07c6 0xc4c01a81db01ae) (w 0x4600880fb07c6 0x17a2013c1390795 0x179410440358872 0x30c2b880b306c2)) (q (w 0x17b414883a505e2 0xffc1e881b10486 0xb6c02d83b905c2 0x159401a40718022) (w 0x4402d83b900e2 0x1c6189833e806b 0x15040cc85b90241 0x1c414d82a10b6a))))))) (q (q (q (q (q (q (w 0x16c01a83130aca 0x48201ac0110772 0xb6c1be83610b7a 0x16141dc82470a7e) (w 0x4600880350ae2 0x14ec2aa857b0bb1 0xd60d483ff0afa 0x4401a85970a0d)) (q (w 0x2c41908008806b 0x16e05782fd003a 0x68405681e10241 0x1574188856300b6) (w 0xa940d380350aca 0x125a01ac0110a1e 0xacc0be849501d6 0x3c00a82cb00da))) (q (q (w 0x122c27f801d0326 0x36406e80b1096a 0x8d4096853b0076 0x143c2b580350616) (w 0x4a4098400f8022 0x54409083c109fe 0x9542b1836d038e 0xa942ae831104c2)) (q (w 0xc4c1f180110a1e 0x4a408981fe803b 0x2c425a84ff0b96 0x3c00e803b0aaa) (w 0x2c4066400f8022 0x74225803b03b2 0x3c0d3850f011a 0xa640e4400f8022)))) (q (q (q (w 0x154c287858b0a0a 0x4400783b9034e 0x4623e848c801f 0x32200ec06901cd) (w 0x5ba01ac32b00fa 0x138a01dc38d029e 0x9c4288405b8546 0xedc145819c80d3)) (q (w 0x42c2a5833080e3 0x2be12c824e811b 0x30e19184c707fd 0x9dc1ac834b0725) (w 0x16ca066c221044a 0xd3c24c40dd8816 0x3ee22c850c81d7 0x15da085c4fb0631))) (q (q (w 0x1132089c36904a6 0xc4c1b5830307b2 0xf41f54119866e 0xf8c19c85ad0b4a) (w 0xcc4165835e807b 0x4b6069829c8247 0xf5419183db05d5 0x69c2b785d6826f)) (q (w 0xf8c2d680d6829b 0x5a628b831481af 0x5be135830505d9 0x3220b9c1ed0a91) (w 0xe24032417f8026 0x276153809c8307 0x2a0c3c1e90359 0x22c1494193821a))))) (q (q (q (q (w 0x68613a831e8333 0x10541ff82f304fd 0x6b60ad85708353 0x9d40d085810729) (w 0x5be080816e8343 0x18020d8c375070d 0x71e1ef83b100c6 0x180a0e8c1a5077e)) (q (w 0x662031c063034a 0x4e40d941998536 0x17020ecc21b0432 0x16520edc37d0b86) (w 0x151c14241e184a6 0xc2c080832c841b 0x74c26584e88203 0x846215854883a7))) (q (q (w 0x31c065824908c9 0x84e18383de8197 0x8de2cc859d0b75 0x1d200ec06b0039) (w 0x116c249406b8212 0x8f611d84928473 0x125a121c3070705 0x17ec25c42398472)) (q (w 0x5442a6424789aa 0x9cc133424f87c6 0xb3c05082ae84a3 0x5600a83ba84a7) (w 0x2241c6833d0261 0x1404281cd0a76 0xd941d74089834e 0x78c2d441ff83fe)))) (q (q (q (w 0x3c424741e38252 0x9661c585fe81e3 0x8fa130c22109c9 0x88c015423f8626) (w 0x836111820c8057 0x13d2131c3c30799 0xa040154267870a 0x836112820c8057)) (q (w 0x1c2112c36507c9 0x7040d7829700ee 0x2840ea8527017a 0x10dc20c83f705a2) (w 0x119a038c43108c2 0x118a03bc125068e 0x18400f40a1859a 0x6be26d848c817b))) (q (q (w 0x9ae1388453099d 0x762136c00f07bd 0xcaa138c2f901fe 0x178c0904275820e) (w 0x126407e823884ef 0xf841b98375092e 0x124c298849905ae 0xc4c24980ef001e)) (q (w 0xdc01d40fd88f6 0x6fc1cd40378c12 0x95c1bb8113073e 0x3a407180ec8077) (w 0xf8c2a685de8227 0x3a4213823a837f 0x8ee16b826a8473 0xeca0f1c1e30241)))))) (q (q (q (q (q (w 0x13420d5c2910356 0x140a03fc09b00fe 0x26e25c84bb0936 0x12620d7c1af0931) (w 0x99a135c4950966 0x3c298403b8076 0xc4c01b800a84ff 0x6ac0b1428187c6)) (q (w 0x11fc26684ae850b 0xa2e25584ad0962 0xdfc113802b0229 0x8ec24b402b8236) (w 0x3ec249849908f6 0x45411c8492822b 0x181a015c3e10056 0x11ec24b846d03aa))) (q (q (w 0x124c24a848d0932 0x4cc09d80bc822b 0x9342b340bd8302 0x4fc1a181818512) (w 0x40c05e82170282 0x142c004802b084e 0xa0403f828507c2 0x6ac2c7800f0626)) (q (w 0xea415c82bb04fe 0x135c27f402b84da 0xaec13683a90056 0x2f612e83e08057) (w 0x93c273822f0acd 0x93e1d9823b8b1e 0xf5c08ac1030229 0xa241b180fc84db)))) (q (q (q (w 0x9b41bd8227049a 0x6c2c7800f0626 0xec13f81f9084e 0xb141f683e30156) (w 0x7e60d58009049e 0xc1fe800b0165 0xf8412782c503f2 0xc4c09a8141027e)) (q (w 0xac1f681ab001e 0x124c1f98496827f 0x6fc10081130516 0xd141f083730076) (w 0x5b40a180fb0916 0x3c18983e3042e 0x4fc00d827f0766 0x4c00c858f00fe))) (q (q (w 0xfb414080b3001a 0x3f2009c1ab0056 0x65c113824d003a 0x1fc1f1803b06f6) (w 0x7600783e10b1e 0x740c6818b0301 0x163c007831307c2 0xa04059800d057a)) (q (w 0x4c09e81ab07da 0x361f180370056 0xf82009c3e3006d 0xb141d9800f0476) (w 0x1262006c02b001a 0x44c1458495078a 0x76245800b01f6 0x7c030810301f9))))) (q (q (q (q (w 0x742138217026a 0x14640df84410402 0xad415b82cb07c6 0xecc007801b07da) (w 0xbf4124807f0562 0x9fc2c780130016 0xa2a00ec00d0626 0x3ec089841d0b06)) (q (w 0x1840b2818b0806 0x1104100801f00a2 0x122c00581bf028a 0x742e4813302e2) (w 0x1fc17e82210492 0xecc1f680130016 0x3415882b7056a 0x6c2c7800f0626))) (q (q (w 0x16b4090400b84fe 0xdb2005c00f0016 0x360ae8033015e 0x16a2009c2dd0a65) (w 0x76093846f0272 0xf7c1f083a70ab1 0x23a005c00b001e 0x1744005401f814e)) (q (w 0x3c1f0400b801e 0xde1d483de8057 0x168a01dc02d00f5 0x75c24c4061886a) (w 0x73c056807f88f6 0x83c2db8408811f 0x2b624b826904f2 0xb6413c82830419)))) (q (q (q (w 0x1122057c45f047e 0xd1c01c40fd83ca 0x152c01d83fe8073 0xc0c185811d03da) (w 0x10bc23b4103860e 0x5ec217411388e2 0xec090405780ae 0x36c04981628077)) (q (w 0x322093c07b01a2 0x147a09ac0cf0376 0x15c403dc07b0aaa 0x13c132811f02aa) (w 0xc603980750062 0x47c0d6815300f5 0x48409c803a80f7 0x4fe04281628077))) (q (q (w 0x1ec01d8135034a 0xc1c181830b0062 0xffc1918327064a 0x4840d681f68063) (w 0x4fc09c81b5038a 0x13c40d984468077 0x49c09c803b026a 0xc8c19383030616)) (q (w 0x36c03e82048077 0x147203dc0c9026a 0x7042458411083a 0x71405b848d0c1a) (w 0x27c042813f0336 0x73c24783e300f6 0xc4c23680f1024e 0xc419183270606))))))))) (q (q (q (q (q (q (q (q (w 0x32a018c03b0616 0x36c0cf81b5016e 0x2da01dc11f02c6 0x52404e80cb0aaa) (w 0x94003803b0242 0xc4c1818307064e 0xc41ff830b005a 0xc406285ca80f7)) (q (w 0x27c28981f6813f 0xc4c003803b00f6 0xc9c18383030616 0x94125802d0646) (w 0xec201dc03107fe 0x68c29281bd0332 0xb4223814b0242 0x9401d80090626))) (q (q (w 0x32a03dc03107fe 0x111a042c093010a 0x1ec04281210296 0xc9c183803b0012) (w 0xc41ff8025005a 0x126401c828c804b 0x7c42db820f04e6 0x5a4245846d092e)) (q (w 0x48428085e30a2a 0x942c884910206 0x109a012c3270626 0xb2408f821b035a) (w 0x4840f78426805b 0x6f40e340318592 0xc410c803b836a 0xc9c1918025005a)))) (q (q (q (w 0xf1424a40318626 0x37400e81190916 0x126416883070606 0x3b423d848f0186) (w 0xc41898491004a 0x1c4157401d8616 0x4423d849105a2 0xd4c289407b891a)) (q (w 0x4640b5807a810b 0xc8c0428499003a 0xc2c012803101da 0x761ff83130922) (w 0x52c01e800d02bd 0x4841f1837d0b4a 0xee42a0400d803a 0xc4c1df8062803b))) (q (q (w 0x9e4046400d801a 0xc61648426804b 0x37201ec00d0b59 0x482031c3750af2) (w 0x1ee00685af003a 0x21600683cf07bd 0x1ec04283b9026d 0x3b401280f080f7)) (q (w 0x2160c58520804b 0x1ec0b981070061 0x341ef83bf0242 0x43400d8066811b) (w 0x122c1b881d901d2 0x214046859901ae 0x4841da807b07c6 0x19e00683df077e))))) (q (q (q (q (w 0x73c0d7814d0a75 0x6c24b8495085a 0x9601280858932 0x49409183470159) (w 0x123424a817901d2 0x126400d8497010a 0xdd40a8814f0916 0xf7c1de8067091e)) (q (w 0x3403d83e106e6 0x69c096853a810b 0xd842458025010a 0x1ec1898151029e) (w 0x123c1ef83bd06e6 0xf841bd837500ce 0xe9c0df4025801a 0x341ef80250406))) (q (q (w 0x5e41ca400d807a 0x1264168847a804b 0x81c0d281d8807b 0xc3419a4067840a) (w 0x21600583e480f7 0xc52046c38b0a5d 0x10941334093801a 0x13ba04fc38506ea)) (q (w 0x9e2228121004e 0x2b62ee85b1044d 0xfb414e808b0a75 0x340d440c3834e) (w 0x120c23384ba81af 0x41405740db8946 0x3761388206815f 0x722081c13b0439)))) (q (q (q (w 0x43422e411983ca 0x49e29e83188247 0xdd4120853705f5 0x4de1bc8120825b) (w 0x4fe227843b0341 0x8d201bc199006d 0xee41c841418126 0x50e16484ed02a6)) (q (w 0xf8429882d50721 0x76a0a4c11b0592 0x43c0a480d9090a 0x50c1038203005a) (w 0x91401a410f8282 0x2dc09183ff0a96 0x76418584470bca 0xb2408680670826))) (q (q (w 0xd6121800d023e 0x43c1cc81fd0bd5 0x126201ac2c9006a 0x1372033c4930142) (w 0x126424984d5059a 0x56c17f83dd076a 0x178c20981cf03e2 0x124410c821b0a2a)) (q (w 0x120426a40a1806a 0x19c16682ff099e 0x3a401a84910926 0x7c40e780a10212) (w 0x43e29c849680cf 0x124c166820f08da 0xed41ee85b906e6 0x122c01a849100ce)))))) (q (q (q (q (q (w 0x28408480e90282 0x170a033c1f10932 0x56c091c3dd090a 0x19c284821702a6) (w 0xdba033c0a101fe 0xef41d3831104aa 0x56c0a483dd01b2 0x50410b85eb030a)) (q (w 0x80c103802d006a 0x7ea016c0670286 0xb408d811f0c26 0x9a016c2c900ce) (w 0x15c404082db06c2 0x12e2013c399005a 0x12dc251847500ae 0x125201ac247093a))) (q (q (w 0x123424b849900ee 0x504248848b08f6 0x15aa02bc2c9004e 0x109a033c057001a) (w 0x9c16482190076 0x12e41a380da8077 0x1de25d85f5096e 0x105a008c2c90021)) (q (w 0x120c0ea81c300c2 0x12ec2fa84b70946 0x19c01381570916 0x440a082c90922) (w 0x12fc0ea823680c3 0x70c0ea80ea8143 0x8ac15784370832 0x3a401680a1024a)))) (q (q (q (w 0x55c01d80570916 0x5042488067004e 0x123423d80610022 0x342b640118592) (w 0x4cc09e8258804f 0x15b419b8341042e 0x4401681d10242 0x8640c983e48023)) (q (w 0x440a0802d0856 0x934165810e8077 0xeb408983bd044e 0x91c14485b7006a) (w 0x122c1c5835b06f6 0x844091849106e6 0x4f401d80e902e2 0x80c01b81950276))) (q (q (w 0x42410b81410592 0xb42158219021a 0x4ac03440378022 0x8a42db84970926) (w 0x3a42458491006e 0x4240ca813d021a 0x10ac10b81410432 0xc6a01bc02d0022)) (q (w 0x179c17f84430256 0xf8412385b7006a 0xdc0a2838b06ba 0x122c2488195027a) (w 0x85c0b881410592 0x864084810d01d2 0xec008802d0856 0x4fa01ac03b070a))))) (q (q (q (q (w 0x11b424b849302ea 0x5c42458207028a 0x9bc0dc85ba806f 0x42401a8205006e) (w 0x85c10c80e9021a 0x50401680110856 0x3a42c980f88023 0xd60078572805b)) (q (w 0x3d407880d701d9 0xee0058314806f 0x3dc23d4057801a 0x8c424c406188da) (w 0x1a6007832a80cf 0x109c1f0837b0a95 0xc2c006810704ea 0x3405e81008143))) (q (q (w 0x3a428a82b281b3 0x36c0c480a281b7 0x169c18382268147 0xf841ee83bd0146) (w 0x24e04980e90702 0xae04983810055 0x1d2049c3750ba5 0xe82051c189008e)) (q (w 0x63c1a880730306 0xa404980a30242 0xacc11e858504f6 0xc34003800501d2) (w 0x32e21580ca8127 0x13404880e10106 0x24c015858701f2 0x13600380e9061e)))) (q (q (q (w 0x9ec113802900d5 0x96c1ab406b8322 0x6441cc822106fe 0x32c05380108107) (w 0x124c077806b012a 0x3cc0158083009e 0x3a4003804d01ea 0x13e2158214809b)) (q (w 0x3cc0c8849301de 0x1ae07a802b01d2 0x89a041c0e90b11 0x1ac186830f0482) (w 0x1740bf80648127 0x1d403980df0082 0x18440d8829e80bb 0x9ec014809300ba))) (q (q (w 0x13407482b3047a 0x1ac186830f044e 0x13c17c826e8053 0x3a401480830056) (w 0x3bc249402980d6 0x8e01180c68057 0x136092822b0675 0xa6414982230ad1)) (q (w 0x3fc070404f810e 0x30406a82dd008a 0xb2400180b3016e 0x2cc0628548808b) (w 0x10aa02ec2c90006 0x3fc02e80d10086 0x11416480030166 0x10c05f85488087))))))) (q (q (q (q (q (q (w 0x35416480030166 0x77426c85a88007 0x2c2b64043823e 0x176005856a808b) (w 0xa1a021c04303c5 0x35c06c832d02de 0x196185800d0a6a 0x2ba035c00d07c9)) (q (w 0x89406140838626 0x7fc1f240878076 0x24e05881cd0252 0x12d40d3803b010e) (w 0xb240a580090086 0x69c00580928077 0xb240a58043096a 0x30c1b2806a810f))) (q (q (w 0xee004803b010e 0x12d401d855b093d 0x34c2aa80090296 0x184247403b81aa) (w 0x89c05685f280c3 0xcdc0d5406b8016 0x8cc2cc838e810f 0x95401a80870012)) (q (w 0xdec12b858d007e 0xcdc2c7806b0442 0x27c2cc40358716 0x64119808c807f) (w 0x2241f24019806a 0x7e148801e806b 0x1a201dc03b0415 0x3429a406985c6)))) (q (q (q (w 0xe003800280d7 0x1802003c00d0215 0x8409a400d801e 0x2041aa40878156) (w 0x61c23c802d05ca 0x4dc18b811d03d2 0xc0418b80ef01f2 0xb6077831701f2)) (q (w 0xb2411c800f0ba1 0x20c249402d805a 0xffc2a2402d805a 0x49c00582df05b2) (w 0xb401580e90016 0xb62e880a08057 0x3c19582e10592 0x2c01580bb01f2))) (q (q (w 0x2c034402b81d2 0x206074802b00d3 0xac074821f04ed 0x2240f383f48113) (w 0xbe401540898056 0x236040808901e6 0x2ac21580230241 0x29c00180088047)) (q (w 0x20404480f30056 0x8c0ac821a8007 0x7b408180c68047 0x4c01785288127) (w 0x22c04981210096 0xcc01180030012 0x3a400580e301ce 0x20404480f30056))))) (q (q (q (q (w 0x2ac3024003811a 0x3c001401385ce 0x37403e84128007 0x23400181730242) (w 0x224074802b01e6 0x97c03640038102 0x20c030402380e6 0x48411785228057)) (q (w 0xbe0248047044e 0x2c010801700dd 0xcbc159403381d2 0xc074800b0066) (w 0x11e197823c8067 0xc074800b0066 0x3a400580468067 0x37c00940478006))) (q (q (w 0xba009c331060a 0x21c06780c90132 0x2ac00982b30042 0xc0748033008e) (w 0x4c19780f48027 0x4e00180e90016 0x63c090809701cd 0x3a401080750146)) (q (w 0xacc07a82dd0092 0xbe001801305c6 0x124074801500dd 0x101200ac2b301ea) (w 0x49424781670666 0x1252019c051068e 0x542468033008a 0x1264007802f092e)))) (q (q (q (w 0x122c03a817105d2 0x3a4010806f00be 0xacc07a82dd0092 0x4e00982e30006) (w 0x4c076802b0479 0xc1419540138006 0x18415980f105c6 0x91400180e90016)) (q (w 0x20c07640158026 0xc00a8021047a 0x8601580ec802b 0x34160402b8006) (w 0x14005832b060a 0x3a401582e30156 0x3404e832a801b 0x2ac17181350192))) (q (q (w 0x14074800b0056 0xeac1014005802a 0x9740f0856106de 0x21c06781390366) (w 0x5c13082270046 0x5405580c90132 0x2c00980f5047a 0x1407480030566)) (q (w 0xb7417b80bc801b 0x1411e800d0026 0x150c11340058006 0x3c072400b8016) (w 0x3607480d50082 0x139c0698091003d 0x3d411e80050012 0x3415940058006)))))) (q (q (q (q (q (w 0x1600180f5000a 0xc00280b90041 0xc034847a8007 0x15ca001c0e9000a) (w 0xcdc01f400586f6 0x3602b82348013 0x122a009c0570ad5 0x334031400d801a)) (q (w 0x9e403581ca802b 0xc2c06b8083020a 0xa44059401780ae 0x7e02b82c7057e) (w 0x86164830b0059 0x9f2011c0570651 0x15c131402b80ae 0xbe02b80a4805b))) (q (q (w 0xd2019c0570799 0x584097403580ae 0x1060b08130807f 0x7ca022c0030921) (w 0xc3c00240478c26 0x10fa002c04705de 0x14c42b882ff06e6 0x1262478493092e)) (q (w 0x1242025c0850021 0x42402c4051811e 0xb2401984aa80af 0x8f4024800c8067) (w 0x10c05a80408093 0x6c287803504fe 0x6641044035801a 0xf740d285b506c2)))) (q (q (q (w 0x141400e853103ea 0x172200ec2db0772 0x9fc00e80490556 0x84c1754041806a) (w 0xd413f801d0082 0x8b401f401d8772 0xd6006838b066e 0x146c01fc4550135)) (q (w 0x138c20f84210986 0x89c01a828b02f2 0xed41de837306f6 0x3ec00683df07c2) (w 0x8f400e800f092e 0xed41b9803e806b 0x130c0bc83df07c2 0x138c210851b083e))) (q (q (w 0x3411e80fb0516 0x7401a8019001e 0x16c24b4019892e 0x8f407d828b00ee) (w 0x6424881570036 0x94a00cc01d001a 0x12340b5849900e2 0x1244004847b0926)) (q (w 0x7411e801900ba 0x8c275801e8013 0x84c1da826a8033 0x107c261802705b2) (w 0x7e006800309c6 0x8c134852d0049 0x138c210851b003e 0x24001848f001e))))) (q (q (q (q (w 0xe006801d01f6 0x3c0018599092d 0x125423484988007 0x3ec247803d092e) (w 0x18403d8016803f 0x6240884017806e 0xac2e9830b0242 0x4b42bc81b7000e)) (q (w 0x7c1c28375002a 0x9c0018491002e 0xe00e800d0012 0xcc14581cf0969) (w 0x124c033805a800f 0x73c1614009801a 0x1c24b8009002b 0x114c1e34007847a))) (q (q (w 0x130c24a8499068e 0x5c00684e3083e 0x125c007848f002a 0xc009801b000e) (w 0x1fc2344009803a 0x1254248803d0932 0x5c004848f092e 0xc009801b000e)) (q (w 0x1792001c00d003a 0xea40058433022a 0xef401882070406 0xf7c2e8837b06ba) (w 0x9fc009800f07c2 0xb24025838b0022 0x179400c40078006 0xdec1ae82d9040e)))) (q (q (q (w 0xb24010800f07c2 0x44025838b04fe 0x11c001c0070006 0x260f58002800f) (w 0x126427181250691 0x123c24681af092a 0x125c006801b0012 0x6c02784f28013)) (q (w 0x69c00181190aa2 0x131425a802c8017 0x5600184c10972 0xd1c25a81cf0afd) (w 0x12640ef8179005e 0x542478493092a 0x24287800b0036 0x1a004c013001a))) (q (q (w 0x51a003c00305ea 0x1034200819d022e 0x14c03c800107d2 0x59c27081c300aa) (w 0x74c20e84030822 0x1c0d784990a3a 0xc06b846d02ee 0x1254092848f0012)) (q (w 0x6006848d0036 0x1e00183b901f9 0xd1c01c80510afd 0x11b413980070932) (w 0x5f42478495092e 0xc06b80270b6e 0x40048013034e 0x140014001801a)))))))) (q (q (q (w 0xdd401483e0800b 0x6bc166804c800f 0x125c00d8493092a 0x340028499000e) (w 0x4022848d006e 0x5440a580a8800b 0x1e00181a70076 0xdc00380650009)) (q (w 0x6001800101d2 0xaa423582510745 0xe541148457089e 0x4f409d8171049a) (w 0x48416e8227042e 0xef41b9837b0856 0xf7c1f085ad0ba2 0x91c1448497001e))) (w 0x16dc00882c90026 0xc0008057001a 0x1a400840058036 0x40018005021a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573666 : (runProg 5 (evenMask 217) (s2573666,get4 s2573666 0) p2573666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h39 h55 h59 h61 h79 h94 h95 h109 h114 h117 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z3965 u15 15) u29 29) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u126 := (R (R (R Z3980 u15 15) u62 62) u79 79)
  have good : Claims4 f s2573666 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u93 Z1490 93),Z3521,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z441 65),Z2056,Z3929,(R u65 Z441 65)⟩,⟨Z816,(R u45 Z2333 45),Z816,Z816⟩,⟨Z1213,(R u126 Z2794 126),Z1213,Z1213⟩⟩,⟨⟨Z172,(R u98 Z1735 98),Z3617,Z172⟩,⟨Z522,(R u98 Z2154 98),Z4035,Z522⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2460 u47 47) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u121 Z1265 121),(R Z2910 u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z275,(R u98 Z1836 98),Z3763,Z275⟩,⟨Z595,Z2218,Z4163,Z595⟩,⟨(R u82 Z1011 82),(R Z2642 u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u126 Z3004 126),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1948 98),Z3858,(R (R Z350 u79 79) u103 103)⟩,⟨(R Z718 u94 94),Z2255,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1129,(R u117 Z2733 117),Z1129,Z1129⟩,⟨Z1428,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u93 Z1498 93) u94 94) u125 125),Z3543,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),(R Z2061 u103 103),Z3957,(R u65 Z449 65)⟩,⟨Z820,Z2370,Z820,Z820⟩,⟨Z1224,(R u127 Z2841 127),Z1224,Z1224⟩⟩,⟨⟨Z185,Z1746,Z3639,Z185⟩,⟨Z546,Z2170,Z4048,Z546⟩,⟨Z951,(R Z2482 u128 128),Z951,Z951⟩,⟨(R u121 Z1277 121),(R u121 Z2948 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z288,(R u98 Z1840 98),Z3787,Z288⟩,⟨Z613,(R Z2222 u123 123),Z613,Z613⟩,⟨(R u93 Z1057 93),Z2655,(R u93 Z1057 93),(R u93 Z1057 93)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3094 u59 59) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z395,Z2011,Z3868,Z395⟩,⟨Z777,Z2259,Z777,Z777⟩,⟨(R Z1177 u95 95),(R (R u117 Z2747 117) u125 125),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1433,Z3321,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1629 u31 31) u64 64),Z3572,(R u65 Z118 65)⟩,⟨Z486,(R u121 Z2106 121),(R (R Z3970 u15 15) u79 79),Z486⟩,⟨(R Z824 u79 79),(R Z2377 u109 109),(R Z824 u79 79),(R Z824 u79 79)⟩,⟨Z1228,(R (R Z2880 u55 55) u64 64),Z1228,Z1228⟩⟩,⟨⟨(R u65 Z221 65),Z1782,Z3716,(R u65 Z221 65)⟩,⟨Z558,Z2197,Z4077,Z558⟩,⟨(R Z966 u81 81),(R Z2487 u128 128),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u18 Z1303 18),(R (R (R u121 Z2961 121) u123 123) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z300,Z1905,Z3828,Z300⟩,⟨Z617,Z2233,Z617,Z617⟩,⟨(R u117 (R u93 Z1069 93) 117),Z2692,(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z1400,(R (R Z3118 u123 123) u128 128),Z1400,Z1400⟩⟩,⟨⟨Z402,(R u39 Z2019 39),Z3901,Z402⟩,⟨Z791,Z2266,Z791,Z791⟩,⟨Z1182,(R (R u117 Z2752 117) u125 125),Z1182,Z1182⟩,⟨Z1439,Z3333,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3579,(R u65 Z128 65)⟩,⟨Z498,(R u98 Z2145 98),(R (R Z3979 u15 15) u79 79),Z498⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2456 u47 47) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1233,Z2898,Z1233,Z1233⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1826 98),Z3756,(R u65 Z233 65)⟩,⟨Z565,Z2207,Z4137,Z565⟩,⟨(R u82 Z1007 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R u126 (R u121 Z2992 121) 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1938 98),Z3847,(R u39 Z316 39)⟩,⟨Z701,Z2250,Z701,Z701⟩,⟨(R u82 Z1114 82),(R Z2699 u114 114),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1421,(R u126 Z3220 126),Z1421,Z1421⟩⟩,⟨⟨(R u1 Z420 1),Z2052,Z3914,(R u1 Z420 1)⟩,⟨Z795,Z2271,Z795,Z795⟩,⟨Z1191,(R u117 Z2783 117),Z1191,Z1191⟩,⟨Z1443,Z3424,Z1443,Z1443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z3536,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z2057,Z3931,(R u65 Z443 65)⟩,⟨Z817,(R u126 Z2367 126),Z817,Z817⟩,⟨Z1214,(R u126 Z2799 126),Z1214,Z1214⟩⟩,⟨⟨Z175,(R u98 Z1736 98),Z3618,Z175⟩,⟨(R Z534 u15 15),(R u98 Z2157 98),Z4041,(R Z534 u15 15)⟩,⟨Z917,Z2462,Z917,Z917⟩,⟨(R u93 Z1267 93),(R Z2911 u128 128),(R u93 Z1267 93),(R u93 Z1267 93)⟩⟩,⟨⟨Z281,(R u98 Z1837 98),Z3764,Z281⟩,⟨Z597,(R Z2219 u123 123),Z597,Z597⟩,⟨Z1021,(R Z2646 u123 123),Z1021,Z1021⟩,⟨(R (R Z1366 u31 31) u59 59),Z3071,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1949 98),Z3860,(R (R Z351 u79 79) u103 103)⟩,⟨(R Z720 u94 94),Z2256,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u117 Z2736 117),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1429,(R u127 Z3260 127),Z1429,Z1429⟩⟩⟩,⟨⟨⟨Z88,(R (R (R u93 Z1499 93) u95 95) u125 125),Z3555,Z88⟩,⟨(R u65 Z450 65),(R Z2062 u103 103),(R (R Z3963 u15 15) u79 79),(R u65 Z450 65)⟩,⟨Z821,(R u126 Z2371 126),Z821,Z821⟩,⟨Z1225,(R u127 (R u117 Z2843 117) 127),Z1225,Z1225⟩⟩,⟨⟨Z186,(R u39 Z1763 39),Z3641,Z186⟩,⟨Z547,(R (R Z2191 u47 47) u59 59),Z4070,Z547⟩,⟨Z952,(R Z2484 u128 128),Z952,Z952⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u121 Z2958 121),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨Z293,(R u98 Z1841 98),Z3789,Z293⟩,⟨Z614,Z2223,Z614,Z614⟩,⟨(R u117 (R u93 Z1058 93) 117),Z2680,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3096 u59 59) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z399,(R u39 Z2014 39),Z3881,Z399⟩,⟨Z788,Z2261,Z788,Z788⟩,⟨(R Z1179 u95 95),(R (R u117 Z2748 117) u125 125),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1436,Z3323,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1631 u31 31) u64 64),Z3575,(R u65 Z125 65)⟩,⟨Z488,(R (R Z2112 u97 97) u109 109),(R (R Z3972 u15 15) u79 79),Z488⟩,⟨(R Z825 u79 79),(R u127 Z2414 127),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1230,(R (R Z2881 u55 55) u64 64),Z1230,Z1230⟩⟩,⟨⟨(R u65 Z225 65),Z1792,Z3721,(R u65 Z225 65)⟩,⟨(R Z559 u79 79),Z2200,Z4115,(R Z559 u79 79)⟩,⟨(R u82 Z997 82),Z2488,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1306 18),(R (R (R u121 Z2964 121) u123 123) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z303,(R u98 Z1932 98),Z3829,Z303⟩,⟨(R u93 Z650 93),Z2235,(R u93 Z650 93),(R u93 Z650 93)⟩,⟨(R u82 Z1103 82),Z2693,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1401,(R (R Z3119 u123 123) u128 128),Z1401,Z1401⟩⟩,⟨⟨Z404,(R u39 Z2021 39),Z3903,Z404⟩,⟨Z792,Z2267,Z792,Z792⟩,⟨Z1184,Z2753,Z1184,Z1184⟩,⟨Z1440,Z3335,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3613,(R u65 Z129 65)⟩,⟨(R Z509 u66 66),(R u98 Z2148 98),Z4019,(R Z509 u66 66)⟩,⟨(R u82 Z906 82),(R Z2457 u47 47),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,(R Z2906 u128 128),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1827 98),Z3758,(R u65 Z237 65)⟩,⟨Z585,Z2209,Z4139,Z585⟩,⟨(R u82 Z1008 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1328 82),(R u121 Z2995 121),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z1942 98),Z3848,(R u39 Z319 39)⟩,⟨Z704,Z2252,Z704,Z704⟩,⟨(R u82 Z1115 82),(R u117 Z2727 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1423,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z434 65),Z2053,(R (R Z3919 u15 15) u79 79),(R u65 Z434 65)⟩,⟨Z796,Z2273,Z796,Z796⟩,⟨Z1192,(R u126 (R u117 Z2787 117) 126),Z1192,Z1192⟩,⟨Z1444,Z3439,Z1444,Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z3539,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R Z2058 u103 103),Z3938,(R u65 Z446 65)⟩,⟨Z818,Z2368,Z818,Z818⟩,⟨Z1222,(R u127 (R u117 Z2834 117) 127),Z1222,Z1222⟩⟩,⟨⟨Z176,(R u98 Z1739 98),Z3620,Z176⟩,⟨Z541,(R u98 Z2160 98),Z4044,Z541⟩,⟨Z935,Z2463,Z935,Z935⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u121 Z2946 121),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨Z282,(R u98 Z1838 98),Z3771,Z282⟩,⟨Z599,(R Z2220 u123 123),Z599,Z599⟩,⟨Z1023,Z2647,Z1023,Z1023⟩,⟨Z1370,(R (R Z3092 u59 59) u64 64),Z1370,Z1370⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1950 98),Z3861,(R (R Z352 u79 79) u103 103)⟩,⟨(R Z721 u94 94),Z2257,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u117 Z2739 117),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1430,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1512,Z3559,(R u65 Z116 65)⟩,⟨(R u65 Z452 65),Z2064,(R (R Z3964 u15 15) u79 79),(R u65 Z452 65)⟩,⟨Z822,(R u126 Z2374 126),Z822,Z822⟩,⟨Z1226,(R u127 (R u117 Z2847 117) 127),Z1226,Z1226⟩⟩,⟨⟨Z187,Z1780,Z3680,Z187⟩,⟨Z548,(R (R Z2193 u47 47) u59 59),Z4073,Z548⟩,⟨Z963,(R Z2485 u128 128),Z963,Z963⟩,⟨(R u18 Z1293 18),(R (R (R u121 Z2959 121) u123 123) u125 125),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1850,Z3823,(R Z296 u66 66)⟩,⟨Z615,Z2229,Z615,Z615⟩,⟨(R u93 Z1063 93),Z2683,(R u93 Z1063 93),(R u93 Z1063 93)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3112,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z400,(R u39 Z2016 39),(R (R Z3897 u15 15) u79 79),Z400⟩,⟨Z789,Z2262,Z789,Z789⟩,⟨(R Z1180 u95 95),(R (R u117 Z2750 117) u125 125),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1437,Z3324,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1653 u94 94) u95 95),Z3577,(R u65 Z126 65)⟩,⟨Z489,Z2117,(R (R Z3975 u15 15) u79 79),Z489⟩,⟨(R Z828 u79 79),(R (R (R Z2430 u79 79) u103 103) u109 109),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1231,(R (R Z2883 u55 55) u64 64),Z1231,Z1231⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1794 u97 97) u103 103),Z3722,(R u65 Z231 65)⟩,⟨(R Z560 u79 79),Z2201,Z4122,(R Z560 u79 79)⟩,⟨(R u82 Z998 82),(R (R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53) u57 57),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),Z2965,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z306,(R u98 Z1936 98),Z3831,Z306⟩,⟨(R u93 Z652 93),Z2240,(R u93 Z652 93),(R u93 Z652 93)⟩,⟨(R u82 Z1108 82),(R Z2696 u114 114),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1404,(R (R Z3120 u123 123) u128 128),Z1404,Z1404⟩⟩,⟨⟨Z405,Z2031,Z3909,Z405⟩,⟨Z793,Z2268,Z793,Z793⟩,⟨Z1187,(R u126 (R u117 Z2781 117) 126),Z1187,Z1187⟩,⟨Z1441,Z3339,Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1657 u95 95) u128 128),Z3614,(R u65 Z130 65)⟩,⟨(R Z510 u66 66),(R u98 Z2151 98),Z4025,(R Z510 u66 66)⟩,⟨(R u82 Z907 82),(R (R Z2458 u47 47) u64 64),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R (R Z1260 u17 17) u29 29) u57 57),(R Z2907 u128 128),(R (R (R Z1260 u17 17) u29 29) u57 57),(R (R (R Z1260 u17 17) u29 29) u57 57)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1828 98),Z3760,(R u65 Z238 65)⟩,⟨Z588,Z2214,Z4154,Z588⟩,⟨(R u82 Z1009 82),Z2633,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),(R u126 (R u121 Z2997 121) 126),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z329,(R u98 Z1943 98),Z3849,Z329⟩,⟨Z706,Z2253,Z706,Z706⟩,⟨(R u82 Z1121 82),(R u117 Z2730 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1424,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z437 65),Z2054,Z3923,(R u65 Z437 65)⟩,⟨Z797,Z2275,Z797,Z797⟩,⟨Z1202,(R u126 (R u117 Z2788 117) 126),Z1202,Z1202⟩,⟨Z1445,Z3493,Z1445,Z1445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z3542,(R u65 Z28 65)⟩,⟨(R u65 Z447 65),(R Z2060 u103 103),(R (R Z3940 u15 15) u79 79),(R u65 Z447 65)⟩,⟨Z819,(R u126 Z2369 126),Z819,Z819⟩,⟨Z1223,(R u127 Z2837 127),Z1223,Z1223⟩⟩,⟨⟨Z177,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3632,Z177⟩,⟨Z542,(R u98 Z2161 98),Z4046,Z542⟩,⟨Z948,Z2465,Z948,Z948⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u121 Z2947 121),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨Z287,(R u98 Z1839 98),Z3784,Z287⟩,⟨Z612,(R Z2221 u123 123),Z612,Z612⟩,⟨(R (R (R Z1048 u17 17) u29 29) u53 53),Z2652,(R (R (R Z1048 u17 17) u29 29) u53 53),(R (R (R Z1048 u17 17) u29 29) u53 53)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3093 u59 59) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z378,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3866,Z378⟩,⟨(R Z723 u94 94),Z2258,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u117 Z2745 117),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1432,Z3317,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1628 u31 31) u64 64),Z3561,(R u65 Z117 65)⟩,⟨Z455,(R u121 Z2093 121),(R (R Z3966 u15 15) u79 79),Z455⟩,⟨Z823,(R u126 Z2375 126),Z823,Z823⟩,⟨Z1227,(R u127 Z2850 127),Z1227,Z1227⟩⟩,⟨⟨(R Z190 u66 66),Z1781,Z3686,(R Z190 u66 66)⟩,⟨Z554,(R (R Z2195 u47 47) u59 59),Z4075,Z554⟩,⟨(R Z964 u81 81),(R Z2486 u128 128),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u18 Z1297 18),(R (R (R u121 Z2960 121) u123 123) u125 125),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3826,(R Z298 u66 66)⟩,⟨Z616,Z2230,Z616,Z616⟩,⟨(R u117 (R u93 Z1064 93) 117),Z2691,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1394,Z3113,Z1394,Z1394⟩⟩,⟨⟨Z401,(R u39 Z2017 39),Z3900,Z401⟩,⟨Z790,Z2265,Z790,Z790⟩,⟨(R Z1181 u95 95),(R (R u117 Z2751 117) u125 125),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1438,Z3328,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3578,(R u65 Z127 65)⟩,⟨Z497,(R u34 Z2137 34),(R (R Z3977 u15 15) u79 79),Z497⟩,⟨(R u18 Z894 18),Z2435,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1232,(R (R Z2884 u55 55) u64 64),Z1232,Z1232⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1795 u97 97) u103 103),Z3724,(R u65 Z232 65)⟩,⟨(R Z564 u79 79),Z2203,Z4135,(R Z564 u79 79)⟩,⟨(R u82 Z1000 82),(R u121 (R u117 Z2525 117) 121),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1322 82),(R (R (R Z2990 u50 50) u57 57) u62 62),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1937 98),Z3832,(R u39 Z310 39)⟩,⟨(R (R Z666 u79 79) u109 109),Z2242,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1109 82),(R Z2697 u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1413,(R (R Z3122 u123 123) u128 128),Z1413,Z1413⟩⟩,⟨⟨(R u1 Z414 1),Z2051,Z3912,(R u1 Z414 1)⟩,⟨Z794,Z2269,Z794,Z794⟩,⟨Z1190,(R u117 Z2782 117),Z1190,Z1190⟩,⟨Z1442,Z3399,Z1442,Z1442⟩⟩⟩,⟨⟨⟨Z139,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3616,Z139⟩,⟨Z512,(R u98 Z2152 98),Z4030,Z512⟩,⟨(R u82 Z910 82),(R (R Z2459 u47 47) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u93 Z1262 93),(R Z2909 u128 128),(R u93 Z1262 93),(R u93 Z1262 93)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1829 98),Z3762,(R u65 Z239 65)⟩,⟨Z594,(R Z2217 u123 123),Z4156,Z594⟩,⟨(R u82 Z1010 82),(R Z2641 u123 123),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u126 (R u121 Z2998 121) 126),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z332,(R u98 Z1944 98),Z3854,Z332⟩,⟨Z715,Z2254,Z715,Z715⟩,⟨(R Z1126 u94 94),(R u117 Z2732 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1425,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z1425,Z1425⟩⟩,⟨⟨(R u65 Z440 65),Z2055,Z3925,(R u65 Z440 65)⟩,⟨Z815,Z2329,Z815,Z815⟩,⟨Z1210,(R u126 Z2793 126),Z1210,Z1210⟩,⟨Z1446,Z3496,Z1446,Z1446⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573666 ok2573666)
