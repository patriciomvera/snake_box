import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2419808 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16174653585) (lf 12470404363979179180050) (lf 3490079)) (node (node (lf 113811198713999) (lf 983154) (lf 113811198713999) (lf 113811198713999)) (lf 1531963) (lf 68725718605853) (lf 3375457)) (node (lf 32437673615379) (lf 11806492703664705601592) (lf 128108407095464) (lf 102264245534736)) (node (lf 1466531) (lf 129207314768011) (lf 66528305946681) (lf 1425443))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 102816485367955) (lf 16443416787) (lf 3408183)) (node (lf 3422773267) (lf 103366643761306) (lf 1135028616763703500) (lf 3391851)) (node (lf 981886983751221386) (lf 1876181) (lf 62129722712109) (lf 10200989720)) (node (lf 92370185240710) (lf 13758980237) (lf 139104597410012) (lf 16107044899))) (node (node (node (lf 2885804043) (lf 14630715482) (lf 2885804043) (lf 2885804043)) (lf 16443187381) (lf 53332287234073) (lf 3408193)) (node (lf 99516339658901) (lf 68723839311901) (lf 106390194929471084095537184) (lf 3506547)) (node (lf 86441664369572614550765582) (lf 7047094345) (lf 9298240007368016167116) (lf 10469425180)) (node (lf 129205167055019) (lf 114912858300615) (lf 8658034753) (lf 1425510))) (node (node (node (lf 95118293049483) (lf 1876082) (lf 95118293049483) (lf 95118293049483)) (lf 35737953558581) (lf 121510733439179) (lf 3342667)) (node (lf 119307280507029) (lf 139101174472885) (lf 2007269) (lf 3473789)) (node (lf 53330676293661) (lf 58829979639883) (lf 1666395641519816754) (lf 1425438)) (node (lf 15906218125) (lf 53331750363153) (lf 3547567) (lf 16107044918)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 16174817425) (lf 119860996235410) (lf 3260709)) (node (lf 927820697673220230) (lf 32439015923739) (lf 53332555702301) (lf 3490145)) (node (lf 50031738740763) (lf 12953559201) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 1482915) (lf 1053962173398212746) (lf 13872528070710125068344) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 15369617486) (lf 11208417415) (lf 11208417415)) (lf 3825639475) (lf 16443482325) (lf 3211577)) (node (lf 14161191059) (lf 35738222026797) (lf 6510338079) (lf 3244397)) (node (lf 103914386186389) (lf 43435608825863) (lf 68727060930637) (lf 119856968712216)) (node (lf 1384615) (lf 15906611405) (lf 1139544861982818492) (lf 1335416))) (node (node (node (lf 5033517067) (lf 835680) (lf 5033517067) (lf 5033517067)) (lf 9002857885867424759956) (lf 14564368537) (lf 3178821)) (node (lf 1237015) (lf 95509714816837451367415836) (lf 1859683) (lf 3252619)) (node (lf 18144022470673) (lf 14027399367) (lf 1974385) (lf 113260167282716)) (node (lf 8633913990596238000266) (lf 114363102478478) (lf 3162371) (lf 1425528))) (node (node (node (lf 918828891648401546) (lf 16913309820) (lf 918828891648401546) (lf 918828891648401546)) (lf 66524816023607) (lf 120960977617098) (lf 3244369)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 1612345848116068390) (lf 3383707)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 68727597867123) (lf 548894)) (node (lf 96218677297294) (lf 114912858316945) (lf 3244303) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 63225610018867) (lf 7852433491) (lf 3309863)) (node (lf 14026940557) (lf 11584834533905444192282) (lf 105181121517887267174711324) (lf 3359079)) (node (lf 102814874558603) (lf 614467) (lf 130307900137643) (lf 128652524994576)) (node (lf 1876141) (lf 7315497035) (lf 68727329366077) (lf 14630469667))) (node (node (node (lf 84122371432583) (lf 13825409102) (lf 84122371432583) (lf 84122371432583)) (lf 7852204085) (lf 1728711) (lf 3506491)) (node (lf 14161240211) (lf 68723570860085) (lf 53332690051161) (lf 3375473)) (node (lf 8117414157133615939732) (lf 13893181639) (lf 139104396091627) (lf 128653061865496)) (node (lf 1400875) (lf 44535523139599) (lf 778303) (lf 12483674170))) (node (node (node (lf 11476787339) (lf 983136) (lf 11476787339) (lf 11476787339)) (lf 31339772698647) (lf 51133398278219) (lf 3293509)) (node (lf 30238650327047) (lf 106115557187741) (lf 1876069) (lf 3506553)) (node (lf 35736342749209) (lf 14564335817) (lf 1657395039200706640) (lf 15369207836)) (node (lf 1417387) (lf 53331750412365) (lf 3260675) (lf 548918))) (node (node (node (lf 43432789811215) (lf 983142) (lf 43432789811215) (lf 43432789811215)) (lf 66524279119897) (lf 120410617757850) (lf 3211609)) (node (lf 7969822190145161576584) (lf 4362592315) (lf 62129454243913) (lf 3506559)) (node (lf 88521156264080) (lf 129206509478091) (lf 68727597867061) (lf 827422)) (node (lf 12953444521) (lf 132505178579089) (lf 3211543) (lf 12483035194)))) (node (node (node (node (lf 2617368583) (lf 13825065027) (lf 2617368583) (lf 2617368583)) (lf 63225610002451) (lf 6241820693) (lf 3326251)) (node (lf 1812111379) (lf 102816351084699) (lf 121510733389981) (lf 3211625)) (node (lf 120409073868939) (lf 1679561) (lf 129207784521898) (lf 138548129792016)) (node (lf 56628540153895) (lf 7315628109) (lf 14020102025498824900668) (lf 835619))) (node (node (node (lf 110511187435657) (lf 15369715802) (lf 110511187435657) (lf 110511187435657)) (lf 12148170901) (lf 66526963769429) (lf 3309885)) (node (lf 86321931657363) (lf 35738221977629) (lf 53332555800609) (lf 3506545)) (node (lf 17044242358287) (lf 1646665) (lf 139104127639725) (lf 10469228572)) (node (lf 10994736873683535806474) (lf 100948774286038799349235726) (lf 8658067553) (lf 14631157850))) (node (node (node (lf 13624500363) (lf 15704342629) (lf 13624500363) (lf 13624500363)) (lf 11437260579666835947542) (lf 12765570287955625001034) (lf 3342663)) (node (lf 83573018345606) (lf 103916399599773) (lf 958565) (lf 3375485)) (node (lf 53330676293663) (lf 1663051) (lf 64329148555347) (lf 10469965852)) (node (lf 1417357) (lf 62127843434513) (lf 3416479) (lf 827446))) (node (node (node (lf 96216999387275) (lf 138554169589866) (lf 96216999387275) (lf 96216999387275)) (lf 94298575369917379513745432) (lf 68725987057755) (lf 3244381)) (node (lf 17044376608779) (lf 4228341791) (lf 66528037642313) (lf 9663922192)) (node (lf 417827) (lf 129206375243915) (lf 134705476960436) (lf 16107044894)) (node (lf 16174817455) (lf 1080978823225868432) (lf 3244315) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 113262583201856) (lf 1138823) (lf 1138823)) (lf 12953395345) (lf 14698586323) (lf 3522847)) (node (node (lf 113811198697611) (lf 16912449656) (lf 113811198697611) (lf 113811198697611)) (lf 33539064487979) (lf 68725987057749) (lf 3408225)) (node (lf 50029859659795) (lf 96718788228421268288241696) (lf 1925227) (lf 105562780467216)) (node (lf 1859747) (lf 981897982156300426) (lf 66527500640313) (lf 1425571))) (node (node (node (lf 13355786375) (lf 983107) (lf 13355786375) (lf 13355786375)) (lf 102266662445218) (lf 14832836821) (lf 3424567)) (node (lf 5570453523) (lf 102816283967642) (lf 995415378645057692) (lf 3441003)) (node (lf 1286173) (lf 125358554317000) (lf 68726792478797) (lf 102264782405656)) (node (lf 3825541159) (lf 14832771277) (lf 139104597409980) (lf 16107462768))) (node (node (node (lf 5033287691) (lf 138553095848026) (lf 5033287691) (lf 5033287691)) (lf 12685058197) (lf 66526963769369) (lf 3440961)) (node (lf 117108525703317) (lf 68723570810909) (lf 106390194929471084095471648) (lf 3178869)) (node (lf 86441664369572064459407374) (lf 5436416009) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 129204361715851) (lf 114912858300559) (lf 8657969249) (lf 15704899690))) (node (node (node (lf 112710479093899) (lf 983141) (lf 112710479093899) (lf 112710479093899)) (lf 66524279136309) (lf 121510733439131) (lf 3359055)) (node (lf 101715094462601) (lf 106115557073053) (lf 57731273482311) (lf 3506557)) (node (lf 53328528744465) (lf 50033081278475) (lf 1666395641519685682) (lf 442398)) (node (lf 11745452199) (lf 62128917192721) (lf 3383707) (lf 933942)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 1080969475229286544) (lf 1744981) (lf 3309861)) (node (lf 10035389073414974177288) (lf 11584834534455804051498) (lf 68725987057693) (lf 3514795)) (node (lf 85232590957988797898440714) (lf 12953526433) (lf 1630362445917470762) (lf 9664462864)) (node (lf 1482921) (lf 1679437) (lf 13872528070709319761976) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 13825261646) (lf 13356032135) (lf 13356032135)) (lf 4094074931) (lf 16443416725) (lf 3359035)) (node (lf 10403111059) (lf 35738222026781) (lf 6376087631) (lf 3309933)) (node (lf 121508719763613) (lf 56630151012359) (lf 68727060930605) (lf 10201333784)) (node (lf 1515689) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 16912449571))) (node (node (node (lf 10403029131) (lf 15704342624) (lf 10403029131) (lf 10403029131)) (lf 34638441930803) (lf 14564270233) (lf 3195205)) (node (lf 17044108140563) (lf 95509714830349899516968988) (lf 63229100089443) (lf 3375481)) (node (lf 35736342749213) (lf 14564270279) (lf 62129722695761) (lf 119857237147676)) (node (lf 4094009387) (lf 114363102445710) (lf 3187075) (lf 16912859260))) (node (node (node (lf 1171471) (lf 15704342630) (lf 1171471) (lf 1171471)) (lf 66524279136297) (lf 990912328639266970) (lf 3162451)) (node (lf 7969714099905612644488) (lf 139100905906333) (lf 1612345298024710182) (lf 3408255)) (node (lf 106113677893785) (lf 99740291179273090748661770) (lf 66528306159701) (lf 13825064990)) (node (lf 12953444525) (lf 132505178595529) (lf 3375377) (lf 12482797626)))) (node (node (node (node (lf 1006706695) (lf 12885835840) (lf 1006706695) (lf 1006706695)) (lf 63225878454323) (lf 6241853525) (lf 3162411)) (node (lf 14027071633) (lf 103916399648939) (lf 139103053766869) (lf 3408231)) (node (lf 120407060603019) (lf 680003) (lf 129758144512202) (lf 131951059927056)) (node (lf 1876149) (lf 5167996941) (lf 68727329235005) (lf 786467))) (node (node (node (lf 92919001325703) (lf 138552290541646) (lf 92919001325703) (lf 92919001325703)) (lf 7852236853) (lf 1728663) (lf 3522875)) (node (lf 14161436819) (lf 33539064438813) (lf 53332690051153) (lf 3441009)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 132507057873101) (lf 131951596797976)) (node (lf 58827831877675) (lf 44535523106831) (lf 210015311609918) (lf 12886327360))) (node (node (node (lf 13624270987) (lf 16912449632) (lf 13624270987) (lf 13624270987)) (lf 34638307680295) (lf 51133398278171) (lf 3342661)) (node (lf 10256632912558071889926) (lf 139101174472891) (lf 827491) (lf 3539321)) (node (lf 53328528793625) (lf 15638143177) (lf 1657395039200673872) (lf 10469818396)) (node (lf 12684992683) (lf 53331750412361) (lf 3293443) (lf 13825065014))) (node (node (node (lf 43432789794827) (lf 16912449638) (lf 43432789794827) (lf 43432789794827)) (lf 66524816023593) (lf 1810525) (lf 3359067)) (node (lf 7969822190145161560200) (lf 4362592311) (lf 62129454243881) (lf 3539327)) (node (lf 105563922071696) (lf 113813212455051) (lf 112434676557187076642734132) (lf 1875998)) (node (lf 11745435793) (lf 132505178546321) (lf 3375385) (lf 12483076154)))) (node (node (node (node (lf 4764852231) (lf 1876035) (lf 4764852231) (lf 4764852231)) (lf 63225878437907) (lf 7852433429) (lf 3162419)) (node (lf 3422724115) (lf 846779546229620890) (lf 139103053766813) (lf 3309929)) (node (lf 981870491076804746) (lf 1745097) (lf 1941613) (lf 85772107743256)) (node (lf 56628540137479) (lf 14027432139) (lf 14020102025498824769596) (lf 1335398))) (node (node (node (lf 900812294115631238) (lf 14630568026) (lf 900812294115631238) (lf 900812294115631238)) (lf 16443154611) (lf 53332287332377) (lf 3326269)) (node (lf 117108257235091) (lf 68723839311925) (lf 53332555735073) (lf 3359091)) (node (lf 86440483642843358226989070) (lf 5973286983) (lf 130307900154029) (lf 10469269532)) (node (lf 102816082665643) (lf 12322848423588720623630) (lf 8658067521) (lf 1425504))) (node (node (node (lf 7453250302387237781643) (lf 15705350250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3162443)) (node (lf 1253401) (lf 139100906021037) (lf 1876195) (lf 3391869)) (node (lf 35736342732825) (lf 50033081294923) (lf 64329148424243) (lf 138548935098396)) (node (lf 1941677) (lf 62128917192781) (lf 3449251) (lf 1876022))) (node (node (node (lf 113809185431691) (lf 16107061360) (lf 113809185431691) (lf 113809185431691)) (lf 106115288703129) (lf 53332555816989) (lf 3293533)) (node (lf 32437673631771) (lf 4228309023) (lf 66528037642281) (lf 10939924496)) (node (lf 811043) (lf 129207314800843) (lf 1135041811574325428) (lf 933918)) (node (lf 16174669969) (lf 1728595) (lf 3359007) (lf 131953878499386))))) (node (node (node (node (node (lf 1204359) (lf 119859653066816) (lf 1204359) (lf 1204359)) (lf 16174817449) (lf 14295916691) (lf 3178789)) (node (lf 113811198697607) (lf 33539064487963) (lf 53332555767837) (lf 3440993)) (node (lf 32437673615371) (lf 11806492703664705601568) (lf 59930565173291) (lf 9664225296)) (node (lf 434221) (lf 1053955576194228362) (lf 13872528070710125199448) (lf 442403))) (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 98968060313746) (lf 16443449557) (lf 3506487)) (node (lf 10403094675) (lf 1548349) (lf 6510338139) (lf 3457387)) (node (lf 121506840682651) (lf 1630279) (lf 68726792478765) (lf 105563317338136)) (node (lf 7046766631) (lf 15906513101) (lf 139104597278908) (lf 1335410))) (node (node (node (lf 2885902347) (lf 827488) (lf 2885902347) (lf 2885902347)) (lf 16443220149) (lf 66526426767385) (lf 3522881)) (node (lf 954862087250813074) (lf 68723570745373) (lf 106390194929471083827036192) (lf 3277173)) (node (lf 1318945) (lf 7047159881) (lf 9298226494919463764140) (lf 105563585773596)) (node (lf 6862972516324592599178) (lf 113813078204559) (lf 8657969217) (lf 16107552880))) (node (node (node (lf 95118293082253) (lf 1876088) (lf 95118293082253) (lf 95118293082253)) (lf 35737953558569) (lf 121510733373595) (lf 3457359)) (node (lf 119307280490633) (lf 139101174472877) (lf 1612345848116297798) (lf 3539325)) (node (lf 53330676293657) (lf 58829174300683) (lf 1666395090623021106) (lf 12482723870)) (node (lf 11745452175) (lf 101553901283135817486237712) (lf 3326217) (lf 983094)))) (node (node (node (node (lf 1335443) (lf 12885737536) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 5973385299) (lf 3326245)) (node (lf 9731940489) (lf 11584834534455804051482) (lf 68725718556701) (lf 3539297)) (node (lf 102814874558611) (lf 106115490054304) (lf 1630362445917274154) (lf 15369109520)) (node (lf 1876137) (lf 5436448843) (lf 2072701) (lf 12885426211))) (node (node (node (lf 1122313) (lf 128656685744206) (lf 1122313) (lf 1122313)) (lf 7852171315) (lf 9003002018649834406036) (lf 3391803)) (node (lf 12013723795) (lf 68723839311931) (lf 6376087583) (lf 3342701)) (node (lf 6936696433977169445004) (lf 12027628456416746422278) (lf 110016382146554406048989228) (lf 15369175064)) (node (lf 1384585) (lf 1695823) (lf 1056863) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 16107044960) (lf 13624254603) (lf 13624254603)) (lf 31339772796967) (lf 119311240331416) (lf 3227973)) (node (lf 30238650343447) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 53328528793629) (lf 15638012103) (lf 13577380161132188991568) (lf 10469769244)) (node (lf 7315234859) (lf 113813011087502) (lf 3195139) (lf 12482723894))) (node (node (node (lf 17043571204107) (lf 16107044966) (lf 17043571204107) (lf 17043571204107)) (lf 66524279136281) (lf 120960977617050) (lf 3277139)) (node (lf 7969822190145161576596) (lf 9298023808194401697964) (lf 1908841) (lf 3441023)) (node (lf 106113677893777) (lf 99740291233316286277107722) (lf 66528306159669) (lf 14630469662)) (node (lf 11745468561) (lf 114912858284177) (lf 3178773) (lf 113262180548666)))) (node (node (node (node (lf 2617319431) (lf 12885884992) (lf 2617319431) (lf 2617319431)) (lf 32439284424723) (lf 7852466261) (lf 3260715)) (node (lf 7674566190327676371080) (lf 103916399648923) (lf 121510733455517) (lf 3424615)) (node (lf 120409073885339) (lf 811075) (lf 129758144512170) (lf 9664610320)) (node (lf 1026919682631073954) (lf 6241787981) (lf 68726792364093) (lf 1335392))) (node (node (node (lf 110511187370119) (lf 14630518874) (lf 110511187370119) (lf 110511187370119)) (lf 12416622771) (lf 118761350283414) (lf 3178813)) (node (lf 7748434236364146507923) (lf 68723570860077) (lf 53332690051105) (lf 3457393)) (node (lf 8117414157133615890572) (lf 13893165191) (lf 132507057873069) (lf 10201530392)) (node (lf 58827831861259) (lf 43435743043599) (lf 8658067577) (lf 1425475))) (node (node (node (lf 11476885643) (lf 835685) (lf 11476885643) (lf 11476885643)) (lf 30239992635415) (lf 51133398212635) (lf 3162439)) (node (lf 10268893331) (lf 103916399665309) (lf 860261) (lf 3187075)) (node (lf 35736342749201) (lf 14564270217) (lf 16175177937) (lf 128653330300956)) (node (lf 15906218155) (lf 62128917192783) (lf 3326211) (lf 14630469686))) (node (node (node (lf 43432789794823) (lf 131957099724906) (lf 43432789794823) (lf 43432789794823)) (lf 66524816023577) (lf 53332555817045) (lf 3391835)) (node (lf 1269787) (lf 4362592287) (lf 66527500755017) (lf 83572547584016)) (node (lf 319523) (lf 129207314784459) (lf 139104664330421) (lf 835614)) (node (lf 16174669993) (lf 1080978823360118984) (lf 3490073) (lf 15369453626)))) (node (node (node (node (lf 4764917767) (lf 835651) (lf 4764917767) (lf 4764917767)) (lf 92484965266054652776169490) (lf 14564368595) (lf 3309875)) (node (lf 3422740499) (lf 103366643826858) (lf 139103053717661) (lf 3342697)) (node (lf 981886983818403986) (lf 1745101) (lf 68727060930667) (lf 10200793112)) (node (lf 10846928731713944436742) (lf 14832738507) (lf 14020102025498287898684) (lf 15704342563))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 12685090997) (lf 66526426865689) (lf 3350935)) (node (lf 99516339626131) (lf 35738221912093) (lf 53332287299617) (lf 3391859)) (node (lf 86441664369572614550798358) (lf 7047028807) (lf 139104396091597) (lf 10940022812)) (node (lf 129204361732267) (lf 12322848423588720590862) (lf 8658034801) (lf 1425509))) (node (node (node (lf 86321394720907) (lf 16107044965) (lf 86321394720907) (lf 86321394720907)) (lf 11437260579116744491030) (lf 12765570287955624935450) (lf 3195211)) (node (lf 84628054252200188107210772) (lf 139100906021021) (lf 1908965) (lf 3416479)) (node (lf 53328528777241) (lf 58829174317131) (lf 63228563054643) (lf 286750)) (node (lf 12684992653) (lf 53331750395921) (lf 3482023) (lf 835638))) (node (node (node (lf 96216999387271) (lf 16107110512) (lf 96216999387271) (lf 96216999387271)) (lf 106115288604825) (lf 68725718605909) (lf 3342685)) (node (lf 50029859676187) (lf 1581121) (lf 108807456308923179341512744) (lf 11678122000)) (node (lf 1368227) (lf 120410416439435) (lf 66528306077785) (lf 983070)) (node (lf 12953428113) (lf 63228026200147) (lf 3440927) (lf 12483231802))))) (node (node (node (node (node (lf 1335431) (lf 12885688384) (lf 1335431) (lf 1335431)) (lf 16174620817) (lf 14698569875) (lf 3195173)) (node (lf 783705509597364358) (lf 33539064422427) (lf 68725987057741) (lf 3473761)) (node (lf 50029859659787) (lf 11806492703664705568800) (lf 59930564976683) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 1053962173263995018) (lf 13872528070710125199416) (lf 1335350))) (node (node (node (lf 13355835527) (lf 13825212494) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 14564368533) (lf 3522871)) (node (lf 12013707411) (lf 35738222026805) (lf 6510338127) (lf 3178861)) (node (lf 86322065875085) (lf 56630151028807) (lf 59930564993069) (lf 113259898847256)) (node (lf 7046897705) (lf 14027432077) (lf 139104060407996) (lf 983075))) (node (node (node (lf 5033385995) (lf 1876064) (lf 5033385995) (lf 5033385995)) (lf 16443154581) (lf 12691900403601361141784) (lf 3547567)) (node (lf 954862087519248530) (lf 95507501207548606221221916) (lf 106390194929469984315408416) (lf 3309941)) (node (lf 18144022470681) (lf 7047028745) (lf 9298240007367613317292) (lf 10469531676)) (node (lf 8633859947400709554314) (lf 114363102478534) (lf 8657838145) (lf 1425522))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 35737953558553) (lf 120410684874907) (lf 3490127)) (node (lf 119309428007061) (lf 139101174472861) (lf 1612345848116297766) (lf 3359103)) (node (lf 53330676293649) (lf 58829979607051) (lf 2007157) (lf 12885426206)) (node (lf 11745419407) (lf 132505178595533) (lf 3211535) (lf 16912449590)))) (node (node (node (node (lf 89070240874630) (lf 128655746220096) (lf 89070240874630) (lf 89070240874630)) (lf 32439284441139) (lf 6241820755) (lf 3162407)) (node (lf 114908697043081) (lf 11584834534455803985946) (lf 68725718491165) (lf 3309923)) (node (lf 120407060603027) (lf 581699) (lf 1630361895557480490) (lf 9664512016)) (node (lf 1482925) (lf 6241755211) (lf 68727329366109) (lf 12886237248))) (node (node (node (lf 9740205152083657170950) (lf 131955220676686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094107701) (lf 1777863) (lf 3440955)) (node (lf 12013756563) (lf 33539064504349) (lf 6375989279) (lf 3285391)) (node (lf 8117288054694580748428) (lf 12027736542807803314182) (lf 110016824881924623227781164) (lf 10201382936)) (node (lf 1908905) (lf 44535523139655) (lf 1056831) (lf 1425462))) (node (node (node (lf 10403045515) (lf 933984) (lf 10403045515) (lf 10403045515)) (lf 31339772796951) (lf 1794139) (lf 3260741)) (node (lf 30238650327059) (lf 106115557187757) (lf 15302680738) (lf 3449251)) (node (lf 18144022437905) (lf 13490512009) (lf 1657395039200706664) (lf 10469810204)) (node (lf 7315365933) (lf 1712209) (lf 3227907) (lf 12885426230))) (node (node (node (lf 17043571204103) (lf 933990) (lf 17043571204103) (lf 17043571204103)) (lf 66524816023605) (lf 120960977551514) (lf 3342675)) (node (lf 7969822186296669536392) (lf 9298023808193998979228) (lf 66528037642343) (lf 3473791)) (node (lf 106113677861009) (lf 120410416455883) (lf 68727597867093) (lf 786462)) (node (lf 16174669997) (lf 132505178595473) (lf 3277077) (lf 119859250413626)))) (node (node (node (node (lf 1543626759) (lf 138551351017536) (lf 1543626759) (lf 1543626759)) (lf 63225878470707) (lf 7852499029) (lf 3309867)) (node (lf 1204243) (lf 103916399583387) (lf 139103053766861) (lf 3457383)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 129758144315562) (lf 9664659472)) (node (lf 1368103) (lf 7315529805) (lf 14020102025498824900700) (lf 1876003))) (node (node (node (lf 92919001391241) (lf 14630559834) (lf 92919001391241) (lf 92919001391241)) (lf 12685058227) (lf 1777753) (lf 3277117)) (node (lf 10182981059645553156114) (lf 68723570860061) (lf 53332555800657) (lf 3482023)) (node (lf 18144022454295) (lf 113263121064070) (lf 139104127639757) (lf 138548666662936)) (node (lf 10994520700901422022666) (lf 12322848423588720623686) (lf 8658067569) (lf 13825851470))) (node (node (node (lf 13624369291) (lf 1876070) (lf 13624369291) (lf 13624369291)) (lf 11437260579666835947558) (lf 50033349713947) (lf 3211591)) (node (lf 10268893319) (lf 139100906021045) (lf 893029) (lf 3219847)) (node (lf 53328528793617) (lf 8560262142083443769480) (lf 132506990739664) (lf 131951865233436)) (node (lf 1548461) (lf 53331750412305) (lf 3350935) (lf 786486))) (node (node (node (lf 9961593089371192508422) (lf 15704457322) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 66524279021593) (lf 53332555817037) (lf 3490139)) (node (lf 17044376608787) (lf 4228341815) (lf 66527500754985) (lf 85771570872336)) (node (lf 352291) (lf 120410282221707) (lf 138554908639412) (lf 15704342558)) (node (lf 12953444497) (lf 941365585509941392) (lf 3522841) (lf 12483084346)))) (node (node (node (node (lf 4765048839) (lf 15704342595) (lf 4765048839) (lf 4765048839)) (lf 92487031319405306755432466) (lf 14832804051) (lf 3359031)) (node (lf 5570224147) (lf 103366643826842) (lf 139103053652125) (lf 3359083)) (node (lf 981886983818403978) (lf 1876173) (lf 62129722712141) (lf 11678187544)) (node (lf 10847144904496058220550) (lf 15906480331) (lf 139104127525053) (lf 15704809578))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 12416622741) (lf 66526963769417) (lf 3375425)) (node (lf 117108525670547) (lf 68723839311917) (lf 106390194929471084095537232) (lf 3424627)) (node (lf 86441664369572614550798350) (lf 5973352521) (lf 139104396091565) (lf 11678220316)) (node (lf 102816082649227) (lf 12322848423038629232654) (lf 8658034785) (lf 1876142))) (node (node (node (lf 112709673787531) (lf 16108003440) (lf 112709673787531) (lf 112709673787531)) (lf 1515577) (lf 12765570287405265141786) (lf 3244363)) (node (lf 84628054252200188107210760) (lf 106115557138589) (lf 1941733) (lf 3441021)) (node (lf 53328528777233) (lf 58829979623499) (lf 1666395641519816786) (lf 1335326)) (node (lf 15906349229) (lf 62128917192777) (lf 3514795) (lf 15704342582))) (node (node (node (lf 113809185431687) (lf 138554572243056) (lf 113809185431687) (lf 113809185431687)) (lf 105565532881064) (lf 68725718605901) (lf 3318163)) (node (lf 50031738724379) (lf 35738222010401) (lf 108807751488355205353373736) (lf 9664118800)) (node (lf 1400995) (lf 129206509461643) (lf 66528306077753) (lf 16912449566)) (node (lf 16174817453) (lf 63228026183699) (lf 3473695) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22161ea84a7076d 0x221e0ba817b09cd 0xf22444c3510645 0x1a42445c3cd0692) (w 0x1ba42fd46918dd2 0x4f4447c63f111b 0x212427788509123 0x2256374863e9127)) (q (w 0x1cca44bc88f0609 0x226643e884d0886 0x56417a81090279 0x21043be87fd094a) (w 0x22761f483c89137 0x1784322489f8102 0x228636786cc8c8b 0x228e36686cf0d65))) (q (q (w 0x1eea452c1090fe1 0x112c19148a7810a 0x1b3436786849153 0x1312456c4c51157) (w 0x154a457c1590952 0x22bc3ba88b189de 0x1612359c6850d66 0x4243fb48b389de)) (q (w 0x1b9c2d948b59076 0x1ba436548b78bc6 0x22ee37486809173 0x1a0445ec6e90dcd) (w 0x230626288bf8b66 0x1c3a461c6e90c55 0x1be2462c86d07c6 0x182a463c77907c6)))) (q (q (q (w 0xc5c0c386510cfe 0x232e2ee86969193 0x22f436548cd89d6 0x22cc467c5b3117b) (w 0x22e645c861e91a3 0x2222469c37b08d1 0x1ba435848d58736 0xc8a46cc6e711af)) (q (w 0x162246dc3e907da 0x178430148dd9156 0x23860e081e891bf 0x16ca471c1b10541) (w 0x178437946f18de2 0x180e30188e58b66 0x239e3b081c10ec9 0x23a61f181630989))) (q (q (w 0x23ae3e782fb0ecd 0x1db2476c109027d 0x1dba477c4a50952 0x23be4778835095a) (w 0x23c60ac81550e15 0xc1c26285830aa5 0x23ce31f86810d62 0x95a30dc6d50c35)) (q (w 0xac42cc48f584d2 0x50247bc5b50ae2 0x23e617d8153019a 0x23ee0e981d50b45) (w 0x155a47ec8c30c7d 0x14c428948ff8a62 0x205c16887fe9203 0x241613d81949207))))) (q (q (q (q (w 0x240c17382dd0fd1 0x1b6c36e86829207 0x24262f186d8920f 0x1a22485c2f10609) (w 0x1adc332490d8d16 0x199e34586668ccb 0x1902311c5db0c45 0x1d92487c6db0dba)) (q (w 0x44c007491185ee 0x1ba43394913821e 0x18c248ac6810ce7 0x1b7431649178bbe) (w 0x245e48b86768c5b 0x3a48cc7ad001d 0x1e54007478f8f1e 0x1e2e3c5800e9237))) (q (q (w 0x189a376c6ed0b65 0x76c2d348e591ca 0x9f4482491d85ca 0x125c1b7846e920b) (w 0x22a622488a8923f 0x47608f80090239 0x96a08fc6e90c3d 0x21443eb85891172)) (q (w 0x248e08f863e9243 0x249626f84e10b41 0x17f22fdc8d70bf5 0x1e1c00745fd8c46) (w 0x249e35b86ee91af 0x1b6a494c4970645 0x177c300492b8dba 0x201c13488508bbf)))) (q (q (q (w 0x7c40ca46018fae 0x1f6c3c387af059a 0x24123c3c1d70f9a 0xb3c16988690f5a) (w 0x24be0f58194925b 0xa72498c649062d 0x168a499c17f0302 0x241449ac4df09c2)) (q (w 0x1eb40ca49059266 0x9f448287ad90d2 0xbec3b0490584f6 0x175c30649338f5e) (w 0xbcc3b145d7830e 0x24be0f8892e8c1b 0x145a49bc2d3053d 0x237426349398382))) (q (q (w 0x198e374866291bb 0x4ea33ac6dd0ce9 0x19942ff413b8bfa 0x16f42e188508bff) (w 0x201c2df88149277 0x171c2e08850927b 0x14c043493d927a 0x1ec2043c3cb078e)) (q (w 0x11a249fc76105f2 0x2254373494186fa 0xb044a1c5b3060a 0x1d8417a87b2928b) (w 0x13a627784e8928f 0x1dd23c1c783001d 0x1dda4a4c8490952 0x25363bd894b8996)))))) (q (q (q (q (q (w 0x213c4a7c4cb1095 0x131a4a8c94d0952 0x1dbc39c877f0916 0x1dcc254884692a7) (w 0x1e54254875e92ab 0x1d3407e883492af 0x1dd407d875292b3 0x180c0a0495b8fee)) (q (w 0x21342df887c92bb 0xe6c1fc493b9276 0x257e1e583cd06a2 0x20d22eec5dd0d69) (w 0x12063a688530902 0x1ad60e981df0a2d 0x258626f83a50a8d 0x1b2c4b1c6e90d3d))) (q (q (w 0x259e36786be92cb 0x85c14685610c5e 0xe6c1c34969856e 0x1eea4b5c3cb079a) (w 0x1aea4b6c84d03f2 0xcd41e546e98dd2 0xc0c44a869e92df 0x11c41ce8384912b)) (q (w 0x10c41e6497188da 0x23bc3b5897388e2 0xc0a4bac4a9094e 0x10d2487c59b121e) (w 0x11c41b783c51152 0x1d824bbc40701aa 0x13bc2a64979810a 0x1de4358897b8a3a)))) (q (q (q (w 0xc8c35d83eb0bc6 0xf3c1fd84030abe 0xcd406b83cb086a 0x22a43bd85690b5a) (w 0x129c4bc876a92fb 0x454151497f8952 0x6c410682170eca 0x1a7c35d850f0ac2)) (q (w 0x110c2c486cb0bc6 0xd641b7897d0e3a 0x1dac2d68335079a 0x1dec2b48763094e) (w 0x258c36c49818952 0x14742cb85091307 0xcc41e583eb0ef2 0x11b423984950646))) (q (q (w 0xdf41b7800f080e 0x2604489897506b2 0x255c4aa88ef0b5a 0x15a44a484a70ed6) (w 0x1d924c0c4a90ef6 0x6c410682170546 0x1a7c35d850f0ac2 0x110c2c486cb0bc6)) (q (w 0xdf400789770e3a 0x129c3b585ad06b2 0x2616254877b0ec6 0xc8c1f5897b0ef1) (w 0x25ee2d683a3079e 0x1ac44bd8431010d 0x1aec03d80830bc6 0x101c201855f001e))))) (q (q (q (q (w 0x2614238846f07f6 0x15a4253876b1226 0x1ac2043c4a90ef6 0x25ec2af89878dd2) (w 0x11bc1e383fb0806 0x25ee3bd856908e2 0x262635e86dd0c41 0x23bc4c08979010d)) (q (w 0x129c3b5895712aa 0x11c2043c4a91292 0x1aea4bdc97b0862 0xadc2b0859b1212) (w 0x3a484c5ad042e 0x45c4ab804f12f2 0x1dec39c89090eca 0x25e6477877f0ec6))) (q (q (w 0x3c4c0c3350799 0x25ec08b89790232 0x25244ab895511de 0x15a439c89090eca) (w 0x25e63bf87630ef6 0xf3c221815d11b9 0xcd44be83cb0e3a 0x15a4253876b0b5a)) (q (w 0x237624584a90ef6 0x25ee28d85570ef1 0x25f600281171309 0x15124c5c4230869) (w 0x23f4146454589be 0x1b542e448fd8606 0x61c0008605131b 0x26462b58588931f)))) (q (q (q (w 0x16224c9c4a90ec9 0x15a43be49958886 0x25e44be8992932f 0x3c39c848b1212) (w 0x21404180870ad2 0x1ddc3b0877d0ef6 0x129c254876b0efe 0x25e64ab895511de)) (q (w 0x1b2a4bec6dd0d79 0x9624c9c5610dd2 0x26262d885611312 0x85c3f881e50545) (w 0x1cac0668989041a 0x21442b4895512ee 0x21448d884f10a6 0x1dbc25788270106))) (q (q (w 0x23bc4a889790f76 0x1d344b487f09313 0x3d44b4c913022e 0x214041891b1312) (w 0x213c2578569104e 0x214c3dd876f10a2 0x23bc4ab895112f2 0x1d8c4bcc9490b62)) (q (w 0x25e64bc87d70952 0x246a4c4c26d0e55 0x3d43ca85b112d2 0x209c265804f114e) (w 0x20c48d48a7895e 0x229c4bb87bb010a 0x23bc3b784af104e 0x213c2b4826d0e56))))))) (q (q (q (q (q (q (w 0x212c3eb88511092 0x229e4bc884710a6 0x255c38e8977001d 0x1d924b4c08312aa) (w 0x1ce408b848b1212 0x255c4b48913001e 0x1dac042808311de 0x1d82484c4a9094e)) (q (w 0x9b448489698952 0xea484c8a712f2 0x132c484497986aa 0x252445384a90efe) (w 0x229c254877c9213 0x9a440749099212 0x265c3bf499990ee 0x12a43bb8909132f))) (q (q (w 0x229c254877b114e 0x229e45384a90ec6 0x17262e585c90001 0x7222e5c5690ac5) (w 0x7a43dd490983a2 0x7a24cec1971337 0x5fc0f4499f9212 0x267e4cf89a182fa)) (q (w 0x268e13382690e69 0x26963d782690f65 0x6c42cd89830a1d 0x16b414f82a3054a) (w 0x143c15288e29307 0x176c36c86a30b36 0x158435d86bf0bc6 0x11cc1ac8983041a)))) (q (q (q (w 0x238e2d6846d08e2 0xfac284851d1099 0xdbc2ed83230d46 0xf341e586bf06b2) (w 0xfec21884030abe 0x260e42788510ad2 0x10dc45489890b11 0x266e014899a9313)) (q (w 0x334136899d1241 0x10d421b88a90e56 0x1f5c2d885ad1336 0x12bc413833510a2) (w 0x21442b4850f0362 0xcd41e68359109e 0x201a490c4af104e 0x21343dd830703f2))) (q (q (w 0x9b40a385871126 0x262421a80d70e56 0x1a7c2f1863f0d96 0xcd41e6836f1242) (w 0x45408c874d1236 0x16c42d688e3022e 0x213c42885690fae 0x248625788271306)) (q (w 0x267c19a80290869 0x1d343dd89130226 0x16c407a828d056e 0x1f5c42787f1042e) (w 0x14744b688069337 0x11cc2cd8597055a 0xf324b6c5ad08da 0x10bc4c4899d86de))))) (q (q (q (q (w 0x1b64317896d1336 0x1afc2f185db0d96 0x1fc410b85610d76 0x12bc41389831242) (w 0x2144427876f0ad2 0x16b4429884b0fae 0x255c4aa88ef114e 0x131a317c94912a2)) (q (w 0x176c245815d0d0a 0x162404386cd0e72 0xf3c454871d04da 0x10bc1e683cb06de) (w 0x255447785ad086e 0x15a43b184a70ed6 0x21e254877b0efa 0x1ce4152848b0b35))) (q (q (w 0x1d944718115053a 0x12a42d6820d042e 0x65c0f487608d0b 0x32419284348d9b) (w 0x1884349825d09d6 0x158435e85d90d9a 0x15a43b185b10d0a 0x1a16254877b0efa)) (q (w 0x1ce408b82b70ec9 0x11cc489800f0b36 0x25d4234833500aa 0x6c42878359079a) (w 0x16b435186df0d0a 0x1dac4a4895711de 0x1dec3be8569094e 0x1c72342c0870952)))) (q (q (q (w 0xdbc06b88dd04da 0x1ce419a83cd086a 0x45c08a8119001e 0x158410b876511c6) (w 0x23bc34285db0d7e 0x1dac4a4895712aa 0x1df42b48763094e 0x21e04384a90ef6)) (q (w 0xfac284851d0ef1 0xdbc2ed83230d46 0xf341e586bf06b2 0xfec21884030abe) (w 0x1df43bd8569010e 0x12a43b5877f0eee 0x25244a8862f094e 0x21e45388ef12aa))) (q (q (w 0x45448980850389 0x12cc258846f12a6 0x1b642cb8473096a 0x1df42b485ad0d02) (w 0x75428d877b0efe 0xdec28c80510a26 0x133c253876b11de 0x21c4aa89570952)) (q (w 0x12ce1f583228963 0x100c1d483c70a8e 0x12d6238846f0862 0x176e01280ab001d) (w 0x18be2d882170521 0x12c42f1862b11ce 0x3d40d8877b0ec6 0x144c28c81d5096a)))))) (q (q (q (q (q (w 0x21c1bd8957099e 0x255425484a70ed6 0x178431944b191de 0x18ae372862f0bc3) (w 0x11cc08b85970eca 0x10c419a8469001e 0x3d42588055079a 0x146c0ea81b1096a)) (q (w 0x1dec28985190ad2 0xdec26787630efa 0x25544ab876b0efe 0x129c04385ad11de) (w 0x15a42cd44b18952 0x18ce13689948c5f 0x1a160c184db099d 0x1fc2349c48b0b2d))) (q (q (w 0x1a8e10682170546 0x1af602a80570a31 0x213a35fc37b0799 0x165a366c8510ad2) (w 0x45c23987f10c56 0xcd4218891b08d2 0x214c36680f50b5a 0x6c435e884f0fae)) (q (w 0xdec289851b0a32 0x23bc3b784af104e 0x18ae04384b10d0a 0xc8c201898b08d1) (w 0x176c1d2896107d6 0x75431583cd078e 0x1af41bd85190a26 0x1dbc2578685104e)))) (q (q (q (w 0x12c44238795010e 0x75425a45db91de 0x1a141bd85190a26 0x213c35187d6896b) (w 0x209c257876e8c57 0x23bc2ed84b50d47 0x21e2588087108e 0x12c602880530a31)) (q (w 0x1daa25ac5310a29 0x176e35184a70952 0x1682351c8ef06f6 0xaac47e46cd8ace) (w 0x1fc236fc5b10b5a 0xa942d24795842e 0xf8c2a948a78ace 0x238e29885a091bb))) (q (q (w 0x23f638e84a90e55 0x1df4490c2690ecd 0x15924a9c6010952 0x60c2674961842e) (w 0xf2419883f8899f 0x15f42af43f9879a 0x24a6249892892db 0x101c238497588d2)) (q (w 0x124c1914983822e 0x10c4198853708d2 0x176c26783cd0a26 0x23bc351808712aa) (w 0x2144bf87ba9313 0x11c4203800f12ff 0x1442ed895711de 0x255426789890a32))))) (q (q (q (q (w 0x25fc2ed498b8d46 0x3a4cac98912ff 0xd4421a499b92ae 0x269e1918331078e) (w 0x101c05584690926 0x14dc4c589951336 0x133c28c851300a2 0x23bc4c489550bb6)) (q (w 0x23ea351c0870d46 0x7244c4c18f0af2 0x11c423481170926 0x265621285789317) (w 0x72421a818f11f6 0x23ee20381170156 0x143c4a981611129 0x1ddc3b187390ece))) (q (q (w 0x25442d885ad0952 0x22524d4c6a31292 0x1dbc403850f11e2 0xb4c4d4884b0c02) (w 0x25442d885ad054a 0x21c24d86a31292 0x7940e3489591de 0x23ec23684931312)) (q (w 0x1a8c043898b078a 0x101c2ed895712aa 0x25a43dd48fb91de 0x162c45086b292d3) (w 0x1d9c4a984ef07c6 0x1d8c3be87790df2 0x1ace4a485ad0952 0x334181892304b1)))) (q (q (q (w 0x18043b7880711e2 0x25a404086b30fae 0x10d421b83530aae 0xa94169859f0646) (w 0x23f4249820d015a 0x25dc23682a30542 0x21c2d885ad022e 0x266c47d840712aa)) (q (w 0xf141e188ef06de 0x244c23646b38bb6 0x4ec12c49138936 0x10d209dc26d019a) (w 0x4ea4a9c8a901aa 0x18ac0a3813b81f6 0x21443b787f10e9a 0x13b41ab462b8fae))) (q (q (w 0x1b2c06f858b005a 0x96430f85e30be6 0x9b4221815f042e 0x1dec39c86f90eca) (w 0x18ac25487630efa 0x2ac23684930646 0x16c42d684350192 0x101c4a988fd010e)) (q (w 0x25ea016c95511de 0x1a84263850907c6 0x18842f185d90d02 0xd5e25485ad0c3e) (w 0x1d9c1f181f90ef1 0x18fc3408307098e 0x131e25485b10b5a 0x61c33586d50c09)))))))) (q (q (q (q (q (q (q (w 0x143c2b281b30802 0x131c2f1869f0d76 0xd4c1ab82570332 0x124c2b6856b0646) (w 0x16c4236898508e6 0x1dc421b8359089e 0x57c3be87690eba 0x1d8c10b89130e72)) (q (w 0x169a1abc4a90ef6 0x24bc0fc82e10a86 0x119436f8767123a 0x57c10b835701ea) (w 0x1ce437c876504da 0x1ddc3b1877d0ef6 0x25244a889550952 0x21c4ab89130d46))) (q (q (w 0x2041e188ef06de 0x85c09d43578bb6 0x1dbc3f8874d028e 0x4ee3eb8851109e) (w 0x255c48988fd06ae 0x16c4035808711de 0x12a43b08081005a 0x1acc4a988fd0276)) (q (w 0x16c41b783c3078a 0x25c03585db12aa 0x266c203891311f6 0xb604388ef12ae) (w 0x2ac2498497134d 0x101c016847108d2 0x255447780871336 0x1b32016c97f0bb6)))) (q (q (q (w 0x71a09dc55f0a36 0x20c4b441c79312 0x150a016c5db005a 0x15e419185a107d6) (w 0x131e2b385a486af 0x45c23645ad88e6 0xc8c4cd84930bb3 0xf2c1b78331066a)) (q (w 0x255447780870792 0x25022f1c02d0bb6 0xf3421883311252 0xcc4494461f86fa) (w 0x1a92310c3cd08d2 0x9142d0462b8d6e 0xd5c2a1869f8b4e 0x16821abc32307d6))) (q (q (w 0x63c2bc86a583b6 0x11841abc3cb06ae 0x1ace1b784310806 0xd5e191833106ad) (w 0x1ade0ed81d70b4d 0xa44cf829703d1 0x109421a80ab1336 0x187c35185a70b42)) (q (w 0x21c4aa85db005a 0x1aee477846d12d2 0x1aec366c5550a85 0xdbc1ab86b30782) (w 0x1a8c4aa85db11de 0xd5e043802d0d6e 0xcd44cf81a90341 0x255c1ab83cb0bc6))))) (q (q (q (q (w 0xb44b486b30c3e 0x1a8c47789550bb6 0xa40d04357810e 0x15e22f1c1e90352) (w 0xa7c2d186b78476 0x26242a181c9112a 0xfb421a85e30362 0xcc41e588d507d6)) (q (w 0xd5c24984650646 0x1a8c1ac836f0d66 0x176c016861f12ae 0x25a404388ef12aa) (w 0xf3421886208393 0x25542ed802d0392 0x1a82016c08711de 0xfac1e540878dba))) (q (q (w 0xd5e28d85a68393 0x169a249c51b0aad 0x1b5433545db8852 0x196a335c6490c3f) (w 0xda4324865b8daa 0x15a441946a1862e 0x1ace16985a48d47 0x205235dc51d0b39)) (q (w 0x14742a846df84da 0x1a563678694912b 0xf1a367c4230645 0x63c10548d58662) (w 0x155c0d7850091df 0x23ee1a583228a03 0x23f640684cb101d 0x143209dc13b0a11)))) (q (q (q (w 0x1ac42a849138c56 0x44c68648925f 0x8544c74649862e 0xb8c096420f841e) (w 0x10942d0406180c2 0x25061f184c4842b 0xf1a35cc68b0d71 0x16943e5494986f6)) (q (w 0x11c41ce846c92a3 0x16cc45e858892ab 0x13024abc569117b 0x19d43754969917e) (w 0x25ee2d9845912ef 0xd8e1ad83630c91 0x11b423480570709 0x9642fe814092ff))) (q (q (w 0x16ec1608302930b 0x143c14485649313 0x263628e85089317 0x266e08482f90279) (w 0xc1a4d3c16b0619 0x3f422e49a984ea 0x91414e49ab86c2 0x3ec09e49ad8476)) (q (w 0x22b42c549af85f2 0x2322456c4ef0886 0x11e422e49b18422 0x6a60d481e89367) (w 0x26d602b804f0791 0x245622d89150981 0x1a224dbc5370a25 0xf7c2a646898d72)))))) (q (q (q (q (q (w 0x239412c44f189e2 0x1bbe37785b28d73 0x1eca472c6030279 0xf542a649b98412) (w 0x26f60a987609377 0x13124dfc05d00b5 0x180c4cd49c187a6 0x1bae37585b29387)) (q (w 0x1cfa4e2c48b12d1 0x11ec3e589c785ba 0x11e44a889c988f2 0x1b6c36e86ea92a3) (w 0x25a236ec5970db7 0x11cc4a849cb88f2 0x273616889a692a3 0x269a329c653062d))) (q (q (w 0x249c34b49cf85ce 0x1f1427784e50b66 0x1b9c45d84be8d2f 0x22ee2f086f28dcf) (w 0x1ec2493c5b30522 0x191c31349d185a6 0xf2401383c68c4f 0x274e0ac8760804f)) (q (w 0x55c3b049d58f66 0x16ca4ecc6fd13af 0x13bc27248d991b2 0x1ecc10486fc93b7) (w 0x277e0ac815713bb 0x145a326c64d062d 0x42422e49e186b2 0x1946328831693c7)))) (q (q (q (w 0x139427581a509fd 0x1b9e37385b2834b 0x42407e89c70f61 0x19ae3358316938f) (w 0x16ca33bc68b0ced 0x23443e248bb9176 0x1a5e34b87c093cb 0x1ec24f2c9e50f81)) (q (w 0x30c21642f785ee 0x144c02c838293cf 0x22ec14649e98a2a 0x27ae2d087ca9177) (w 0x116a4f6c8bf0985 0xa7a4bbc5b312ee 0x277c3b049ef85a2 0x27c6276858493bf))) (q (q (w 0x15e24f9c071027d 0x13842bd457989c2 0x8960c082248af7 0x6820e2c17f0389) (w 0x13842bb41a182fa 0x88e0c082228aef 0x151a2a1c4df0a85 0x137c2a0454789be)) (q (w 0x265627089948a83 0x1ada484c17f1211 0x5dc0dc46b789c2 0x22ce2de88b28373) (w 0x22ba27ec4d509f9 0xc3c19748af8b8e 0xdb6188836c865f 0xda21b5c31106d5))))) (q (q (q (q (w 0x135427f43698622 0x15ce26c857289ff 0x87210fc179043d 0x5d40ce421d82f2) (w 0x14be26b852e833b 0x1002296c4d70a59 0x5dc0db43138626 0x67e0ba819e836f)) (q (w 0x1332196c30f0659 0x12a447c440182f6 0x18ce2df8632899b 0x266a366c4df0d99) (w 0x12944d948f9895a 0x23a62e188e89337 0x241247ac2f311e9 0x26842f14905925a))) (q (q (w 0x24b62e189408bc7 0xd8a4a0c2fb1309 0x12944e543638622 0x24562528914930b) (w 0x71a4a2c5bb1289 0x16fc45641c782fe 0x23ce2e088f2915b 0x22e9c5d30001)) (q (w 0x173400045d58baa 0x173e2e780008b9b 0x61a000c5d10001 0x181c0c345d18c0a) (w 0x181e30481868c0b 0xc5a0c3c60b030d 0x193c18b46098c96 0x16ce37985b2862f)))) (q (q (q (w 0x17da2fac68b0be9 0x1b5432a45f78c8e 0x183e36a860e8c17 0x1972309c6d50c25) (w 0x1b5c2e646478dae 0x181636b86048b9b 0x173a304c6d70c11 0x1b2432645cf8d92)) (q (w 0x185635786148c97 0x181a000c6af0001 0x1abc18b46078d5e 0x193633f867a862f) (w 0x19422e9c67f0ba5 0x18f42f2464f8cfe 0x186631e86188bcb 0x175231dc63d0c75))) (q (q (w 0x5f400745d58c7a 0x6260c4800e82fb 0x3a0c1c183001d 0x604007417f82fe) (w 0x18f63af800e8303 0x3a328c79b001d 0x1e8c00746558f4a 0x19ee39e800e8cbb)) (q (w 0x3a33fc7a9001d 0x1bec007468b8f3e 0x1e0038194801f 0x652005c00b0329) (w 0xc54200400d801a 0x108435b419589a6 0x1abe1d286cc8803 0x1512364c5b91309))))))) (q (q (q (q (q (q (w 0x17742a7454583b6 0x1c0c046cd8dde 0xaac18146d58016 0x1bce33a86ea8daf) (w 0x140237dc36112f5 0x13dc464473d8a7a 0x22dc31f475f89ea 0x1e7e46c85508f37)) (q (w 0x1d8230ec5d30c39 0x14c1c347a3827e 0x155a3d2c3cb078e 0x18ac37745458a8a) (w 0x1ea63e187c5131a 0x77e2d281df0a85 0xeea46cc2bf0bad 0x1e6c183498580e2))) (q (q (w 0x26ce31f890a9343 0x2c00680070f05 0x9f413d81ff1397 0x169a4fac7bf061a) (w 0x14743cf49f785a6 0x27e61fd846c8f3f 0xffc1b149fb81ea 0x27fe36d859a93fb)) (q (w 0x4c23cdc79b0605 0x3f42d2873f0856 0x1542500c0f5138e 0x4f43b04a038a36) (w 0x281e0ea8546940b 0x27a2504c5130a32 0x193c3554a0b8a62 0x2632506c1cf0a5a)))) (q (q (q (w 0x15a426588b312ca 0x26d4013878292cb 0x180c4f94a0f88ce 0x254c06b87828c07) (w 0x14ac29488c89423 0x77e0ef85a09427 0x28561ac80f508dd 0x712504c37b1411)) (q (w 0xab44a14a17852e 0x159c2b489ea9433 0x286e12285a693d7 0x16842d382450af1) (w 0x287e1ce8512943b 0x288628481cd0a5d 0x1efc4e54a238a1e 0x11cc4e485a69397))) (q (q (w 0xcbe00d832e9393 0x28961ea83bb110a 0x22dc35883d50aa1 0x22f417389a4944f) (w 0x146c514c9eb0b4e 0x1cfc23987c9144e 0x28a43e44a2b88f6 0x28a623d873f08e6)) (q (w 0x13f2373c3d50dcd 0x13f645e8585034e 0x1bb445084cb0ab2 0x192c34c86a91446) (w 0xd8437d83fd0c12 0x25a22acc6eb010e 0x28b637387c513be 0x1f0c1b084cb0a11))))) (q (q (q (q (w 0x1f04517c51b0a62 0x28ac3e28a291463 0x1edc3dd86eb010e 0x1f0c29885009453) (w 0xf3c1e983d10ab2 0x1efc378890d097e 0x1f143e587b50f7a 0x1f1c51487c90dce)) (q (w 0x1f2c3dc87b70f76 0x269418187b28ab3 0x1f242d382a505ce 0x28a623d873f08e6) (w 0xeec1db84cb065d 0x14c43e183610a12 0x28a428d8a270f8a 0x1bc432280870cce))) (q (q (w 0x182432b85b30dd6 0x1ef423b84b9096e 0x1f2421c843f0f6a 0x6c2ea8658944f) (w 0x28941ff80451457 0x143422e88850776 0x21c33a83610df6 0xf5437886670dd6)) (q (w 0xffc01f8a2a9467 0x117444283bb144a 0x50a512c3d508b2 0x1d8403a83bd003a) (w 0x157c1ff845706c6 0xd6c327868f032a 0x15f42778a33144a 0x1e043da87bd0a9a)))) (q (q (q (w 0x16cc46f8439087e 0x1bac33a86ed12ce 0x22dc35886f10cce 0x127c191401d87aa) (w 0xb9c2d38143893a 0x5340ac873f0f66 0x146c1adc7610f7e 0x24341ea84c3003a)) (q (w 0x127439f43638de2 0x11743b089ab1402 0x14c419187c306c2 0xc1a24ec7bf0a7a) (w 0x1bf410487b3134a 0xd6c500c4c307ae 0x1edc1b187c5093a 0x1bac33a85b30c8a))) (q (q (w 0x22c21adc6f1121a 0x289c1ad436387aa 0x1f1c3e487b90f6e 0xd6e3e587bb0ab2) (w 0x1ec224ec5d70d59 0x108c10a455992c2 0x81c10089ca842b 0x289610a8a1c92c3)) (q (w 0xcba513c98b08bd 0x18241dd83b70cae 0x154a197c43f096e 0x13bc0ca4a2b89f6) (w 0x8ac11785610b0e 0x193c3478a2b030e 0x165c2cd852b0a52 0x24ac2ee843f0872)))))) (q (q (q (q (q (w 0x1bbc37389671142 0xf542b486ed0dd6 0x28d628e85969467 0x24ac23c85691466) (w 0xeb41ad4a338dd6 0x1e043e48a33089e 0x1eca51bc7bd0f6a 0x1cfc38f816b11e6)) (q (w 0x130c262847b0886 0x9ec2bc4a39828a 0x1ecc17389a70b46 0x2874251876102b2) (w 0xc6c18c87cb089e 0x146c3e484430e3e 0x1ef43da87811466 0x130c45b8a39146e))) (q (q (w 0x741ea86f1121a 0x287200ec7c90dce 0x1bbc2ee8a3b9406 0x243451c8a370636) (w 0x11cc1ea88b70de2 0x1f2451987cb003a 0x763de87b50f02 0x28ce4e989f50f65)) (q (w 0x165c2cd81cf0a59 0x1f144ef8a008a5b 0x743e485b30c8a 0x27724efc6f1121a) (w 0xcba500c16502c6 0x14c451787c306c2 0x11d423b87b50f7a 0x1f2a197c4790f96)))) (q (q (q (w 0xcbc25c84791452 0x1bac3338645010e 0x277c3e486f10b66 0x1f2a197c01d0f8a) (w 0xb9c3d94a299462 0x1f2c0a28a3313a6 0xd6c18d8a1c945f 0x13141eb86fd02d2)) (q (w 0xd6e3e583ad145e 0xf5c37e89a91371 0xd6c38f8a01098a 0x1bc4486844f1452) (w 0x1bac32280870f92 0x11ec39f84730b66 0x743e289df08f2 0xd8c3e0401d865e))) (q (q (w 0x7600e87c6865f 0x272a1adc31913d1 0x155a1b1c27d04f6 0xfda1a6c34d0692) (w 0xc6c18e855712c2 0x9142c284ed143a 0x1f242d385a10ace 0x5840af89dc848b)) (q (w 0xe161cf838487ef 0x1a6437688a109f9 0xb7c4e544fd8c12 0x61c29585508d33) (w 0x1a3c0ca85610452 0x28ac2c284f90c9e 0x22844b3856912ae 0x258637785dd0dda))))) (q (q (q (q (w 0x26a617082031395 0x1ecc37e891d061a 0x27760a2816102be 0x12424efc3990aa1) (w 0x277c33cc64b0cf2 0x28c18949dd93ba 0x2a500c5610abe 0xafc1824a2985be)) (q (w 0x1bf44dc826f030e 0x1e043de83d70976 0xedc021836c9373 0x138c2658a2f877a) (w 0x197c30f89b91402 0x13d4325864f1262 0x255c2b4858509ee 0x16cc32287b50f7a))) (q (q (w 0x199c37688a112ce 0x26e624184870de2 0xf4c1ea84fd0f8a 0x120c24387b50f7a) (w 0x26e43e044fd8ad2 0x26e600e87c70f92 0x1f14459889512c1 0x1f1c2b484fd1372)) (q (w 0x1ed43de84870906 0x228400e87c90f02 0x13f637785dd0dda 0xfdc26283b10f45) (w 0xd74237867901ea 0x157c284856b06b2 0xc8c19c87c10996 0x1f0c4bf83fb0806)))) (q (q (q (w 0x91428d85310a7a 0xeb43da87bd0f7e 0x16cc46f84730f92 0x21c37688a112ce) (w 0x1f2c378890d0dd6 0x91600e87b909fa 0x161412f84f913b9 0x11cc3da87bd117a)) (q (w 0x1bbc2ee86ed1142 0x1bc448684c50f96 0xfdc50189ea87ef 0xf5437785dd08e6) (w 0xfdc2058a3a87ef 0x1f2412287c507aa 0x1f2c37785dd08e6 0x9163e3801d09fa))) (q (q (w 0x8140ff869913e9 0x161c4d2816b07ef 0x1f042658a2f09c6 0x1ef4325865f096e) (w 0x1c7c21f84390f6a 0x1cfc2b484870886 0x98c3d744fd8916 0x15342c3852b030e)) (q (w 0x1f1451587c109de 0x199c2ee8a0109fa 0x1bc437789671142 0x193c498861f0dda) (w 0x1ed43de84870ad2 0x12dc21c843f0f02 0x1a660648a0489fb 0x74c1c08a1708d9))))))))) (q (q (q (q (q (q (q (q (w 0x169c28985150842 0x1f1429888e3143a 0x1f2c23987c91162 0x6cc4e849618d0a) (w 0x142c18181870f66 0x139c28d82a50332 0x15f42c089eb0b4a 0x187c50085670ada)) (q (w 0x1ed43de864f1262 0x14224dcc4cb0f02 0x1eba4e8c399071e 0x16cc32287c91372) (w 0x21c37689670d2a 0x132c4e887c30dd6 0x17743e089610f86 0x1f2c37586ef010e))) (q (q (w 0x743dc847309fa 0x12dc25c8439087e 0x9163e387c9048a 0x1aac29644fd945a) (w 0x514519452d8c9e 0xf444eec4c31373 0x1ed43de85030a5a 0x110c38f8439087e)) (q (w 0x15a42cd82a50a92 0x27d63358a0093d7 0x27ac3e184cb0a46 0x259c495890d0b2e) (w 0x1f0437686eb0de2 0x1ed43de87c70ad2 0x741228439087e 0x712122c7c909fa)))) (q (q (q (w 0x11b42d3829703a6 0xd34508843493d7 0xd363df89eb1252 0xd3420184611439) (w 0x144c28a83750702 0x14221a6c5310d0a 0x11862e8835d0a4e 0x143c2938041036d)) (q (w 0xf441ae83bb0a12 0x85c3368615062e 0x1ed43de85611402 0x1186230893086bb) (w 0x1e0c10c803d0b91 0x32406a80d70d72 0x287230ac7810f6a 0x1424151851b08c6))) (q (q (w 0x1ec401e8365038e 0x83410c82170b92 0x10d41fd84030aca 0xcac0cc84610c2a) (w 0x15b427284e7064a 0x1ebc1ae857d0b02 0x21c33387c10996 0x1bac378869512ce)) (q (w 0x1f1c1a687c30dda 0x1e043da87bd0f7e 0x1c7c21c843f086e 0x1ee43e484fd0886) (w 0x7612287cb003a 0x1f220e3c5691469 0x1f1437785dd065e 0x119414f401d803a))))) (q (q (q (q (w 0xcbe16982a0848b 0x8921aec115053d 0xa8c1508461846e 0xd441a988fe89fb) (w 0x185608882a086a7 0x27ae06b80d50f05 0x15bc50982730601 0xc062ce859b0ae2)) (q (w 0x28722b7c5290a99 0x743dd45718a7a 0x22f44538302803b 0x281624584c2914f) (w 0x284624c84950645 0x144c28c83a9140d 0xfec1ac813a940f 0x144a09dc46d08de))) (q (q (w 0x1540e24a178a66 0x14ee28985190a76 0x222621183a31111 0x1ad629c86b50b4d) (w 0x169a515c2ad0605 0xdd44db4a2d85ce 0xa84057822486eb 0x184c0db49b7853a)) (q (w 0x259c2af46138ba2 0xbac2d34a2f8dda 0xffc2ea4a318a72 0x194c3d88a27036a) (w 0x1ef423b84751392 0x146c28787810f6a 0xff44fe4a378a12 0x11ec518873e93fb)))) (q (q (q (w 0xaa42e84a3188e6 0x28ee34484c29473 0x124a51ec3a30645 0x1b6425f8597079e) (w 0x168a249c4790d02 0x1243504a3f8a7e 0x290620e88d28d43 0x7123d1c06b0f45)) (q (w 0x1ec3c14a4383aa 0x196c1b54a4580fe 0x8b42b94a479262 0x168a524c55f0aca) (w 0x108446945398a72 0x57c2614a4b8852 0x3d43d14a4d87c6 0x29463448550949f))) (q (q (w 0x28442374a538986 0x22844f8849294ab 0xf22249c6ed116e 0xdfc28c805180a2) (w 0x29062118a4093e3 0x285a52bc4010b51 0x293c2374a1786e2 0x260c3c14a5986f6)) (q (w 0x7544f88027038a 0x27c61bd85130a32 0x11bc507c0b1141d 0x2d252dc37b11a6) (w 0x22ac26040bb8176 0x7c32b832c9157 0xf6c2b584e70c12 0x1a5c4f284ef07be)))))) (q (q (q (q (q (w 0x743da87bd0f8a 0x297637686950f82 0x297e32b83db0c11 0x68c0c385210a9d) (w 0x15b42c584e70c9e 0x13bc1ef83db0ad6 0x1ed43de87c513ca 0x1b2c35884cb0f02)) (q (w 0x1f043768695116e 0x298e304865694c3 0x297e2618a5f0659 0x26a2532c2e11395) (w 0x1bf44d4c30d03fa 0x162c3d983e304be 0x5144e987cb097e 0x25a42b486810d96))) (q (q (w 0x1f1427789e5116e 0x15a42494a678f82 0xb961728a648927 0x27c43dc84930f96) (w 0x1ecc1e78a33040a 0x26f44e984bf0e3e 0x22dc4b48681028a 0x133c533801d0f6e)) (q (w 0x1eec3e387c90f7e 0x8bc1358a128927 0x15a42cd85970b0e 0x26a60b789a893e3) (w 0x26944d488dd0df9 0x272a4d2c6b104be 0x9f413d82e50a72 0xc1c3d945399352)))) (q (q (q (w 0x130c1f186fd0a72 0x12f625e85528a73 0x26942c385670a71 0x1b644f887cb097a) (w 0x18fc34086b10d96 0x1e043da87bd116e 0x1c7c21c843f0f5e 0x1f043e284ef0886)) (q (w 0xa941cb89dc8a73 0x1b642cd85970a5a 0x15243da87bd0d02 0x1f2c2818569116e) (w 0xf04280452d8f92 0xfec4bd49a58662 0xdfc4f589a5086a 0xd3428987b906b2))) (q (q (w 0x10fc21b852d0a62 0x14e4221871f0872 0x1eec3e387c90926 0x743db87bf099e) (w 0xa9431787ca869b 0x1ecc10289b905ca 0x25a44de89d30e3e 0xb9645b86d914ce)) (q (w 0x139c00f84bd14bd 0x1ef43e2869709de 0x1a04265801d0f6a 0x1bb434a88b70d62) (w 0x1f041728439087e 0x13dc0cc84e68927 0x149429189b0897b 0x133e2b485970ac2))))) (q (q (q (q (w 0x14b6273824d0b0d 0x1ecc29cc2d30539 0x146c28583070362 0x25ee26183cf0aae) (w 0x274c4dc82d30f65 0x14b4276858312f6 0x158410682170f62 0x21c36586810c7e)) (q (w 0x124c221871f0dd6 0x1a5425e84cf0f96 0x259c172843f0872 0x132c45b86d90dda) (w 0x1ed43c087af0f82 0x22c37e44cf8f7a 0xf1c1e683ef00d6 0x14241ac838d0726))) (q (q (w 0x18142f28527005e 0xcb432b86590c12 0x13942738325003e 0x12f4267856d0afa) (w 0x10fc21c84430926 0x17ac34a808705ca 0x132c45b86ed0dd6 0x1ebc3e0834d0f86)) (q (w 0x1edc3c087b50f7a 0x1f1c3e487bb003a 0x22e1b189a8805f 0x2412172c16d0619) (w 0xd36169830d03fa 0x29143c1837f0791 0xfb41e5833306c7 0xdc444e4393948a)))) (q (q (q (w 0xe4c52283230927 0x7c19643938f7e 0xf9c25944cf89ce 0x149e1f588d48967) (w 0x14c41a982150645 0xd4e1ac83cc842b 0x1a82296c8cf0b15 0x21c2ee850b09e2)) (q (w 0x132c37586ef0f52 0x147400e87b50f7a 0x1512278c7c30f8a 0x13c43e0454589da) (w 0x1a1429d8a0889e3 0x13c41bd846f022a 0x121c241847309e3 0x11e43dc848b0e7e))) (q (q (w 0x1edc3dd802f0f96 0xc8a29dc7c7003a 0x234c1f383eb0806 0x1ee423987bf14b6) (w 0x1edc3dd802f08f2 0xd0433545e5803a 0x1f242b485851402 0x1a04365897d098a)) (q (w 0x1f0426588b70dd6 0x121c24187b50f7a 0x1f2c3dd802f08f2 0x10fc4fa45eb8f86) (w 0x1bac4be87c90ad2 0x1ef42f587c10996 0x11e424384830f6a 0x1f0c3e587bb005e))))))) (q (q (q (q (q (q (w 0x1f2c3e3853b0bca 0x17960da850e8a77 0x25ba2f5c4cd0f5d 0x4c21b1c363148a) (w 0x1c7c4e380b902d2 0x1ac3b085eb027e 0x159c217842c8bd7 0x101405f87c913ca)) (q (w 0xf2c1b883310646 0x1efc1b185eb0792 0x11ec39f853b08e6 0x177c00e87b7005e) (w 0x1bf426283cf0de2 0x1f1445b8681125a 0x7c27240bf8f76 0x142451b854b09ce))) (q (q (w 0x132c5308a4908a2 0x1bc433b87c10b1a 0x1a54375897d010e 0xf7c32786c70dda) (w 0x11d43da87bd0f8a 0x10b601787bb08ee 0xa442ae8a5d0f91 0x17541ac804108be)) (q (w 0x23e403580170792 0x3d43d88761027e 0xd8c05f8097021a 0x1bf4329842d0f86) (w 0x131449683cf07be 0x1a042ef86770c5a 0x1f1445b86f10dd6 0x14ec3c087b50f7a)))) (q (q (q (w 0x11ec39f847508ee 0x743db87bb005e 0x14541bf81c4817f 0x14c451889c90a26) (w 0xffc00f85d486c7 0x6d427384e50d5a 0x1ec4276852f144e 0x143c4e48557039a)) (q (w 0x1e941ac853d0a12 0x16343c087b5078e 0x132c2a487b908ee 0x1e8c1e4442d8f86) (w 0x146c284835908aa 0xc9427284ed0aae 0x1a5426283cf085a 0x177c33b808712fa))) (q (q (w 0x1bc437586ed0d02 0xd8c3e184cb116e 0x1f1c3e08685017e 0xbc29d87bb0f72) (w 0x22c205fc01d0f6e 0x22dc35887c9096e 0x1f0434283630f8a 0x1edc01787bb0f72)) (q (w 0x1a5c3e44363803a 0x1f222f5c7c10996 0xcb400f84e709de 0x17ac19d89310c16) (w 0x11dc3da87bd0f8a 0x743dd802f08ea 0x1f0437686950996 0x5040378a368bd7))))) (q (q (q (q (w 0x32434c876108aa 0x25442ac87ae80df 0x1bc21a83fb0842 0x1bf419187c9087e) (w 0x10b41f783e707d6 0x132c21b87b90f7e 0x1144511406f8f86 0x1aac0d2857d0abe)) (q (w 0x13941a2864f0d36 0x17ac2a4806f064a 0x19dc043897d0d2a 0x1bc437586ed0bbe) (w 0xd8c3e187c10996 0x1edc3da87bd017e 0x11dc29d858d003a 0xbc3dc87c708ea))) (q (q (w 0x1b2c2c2406f8f76 0x69618e8570817f 0x13b42a585570f89 0xf2c28d832509ca) (w 0x13145278509079e 0x1a042ef80870d2a 0x22dc37886eb0dda 0x234c1ac87c30996)) (q (w 0x11cc3dd846908da 0x1bc00e87b7005e 0x283a1b1c7c70f82 0x25f4262813b079e) (w 0x22dc3758681010e 0x293a09dc7c30996 0x10c434683cd11be 0xdec1e7846f098a)))) (q (q (q (w 0xbc23987bb14b6 0xd8c037801d0f6e 0x11cc3dd83630276 0x1edc037853b005e) (w 0x4ee3e387c1003a 0xfe44b085fb14b1 0xa5c2d28a4b0726 0x1af40588531038a)) (q (w 0x1ad423785190a26 0x11cc469837b06ea 0x1bc00e87b70b1a 0x12dc34287c10a76) (w 0xd8e017813b0f76 0x28042be84cf09c9 0x10fc498860b0c3e 0x27443da87bd0f92))) (q (q (w 0x1bb4043897d0d2a 0xd8c3e184cb0dd6 0x1bc00e844f0f76 0x4ec20987c70f82) (w 0xc742a1406f805e 0x12ec3cf87c48277 0x1ee42398a5b0f86 0x1eec037802f08f2)) (q (w 0x27521b1c01d0f6e 0x1cfc0a2836307ee 0x1bc4de871f0916 0xd8e3dd802f0f96) (w 0x1bf41b183ef09e1 0x11cc00e87b713ae 0x1ee4243848300de 0x1f2c245873f08f2)))))) (q (q (q (q (q (w 0x763e387bb005e 0x5643d9891d0115 0x744de871f0ec2 0x1eec017847300de) (w 0x7603787bb13b2 0x1f22017c917051d 0x2502037c7bb0b7e 0x1bc00e408b819a)) (q (w 0x1be2f0828e803b 0x24b21b1c1db0b45 0x116a1c9c3e314a2 0x18042c343f781fe) (w 0x1f9c16e874087f3 0x145a216c47908f6 0x9d43f244cf8386 0x14ee0e082a289e3))) (q (q (w 0x156627c84fb1425 0x15c608081050ba9 0x17ae13782bb0605 0x17ee08181070ba5) (w 0x227a305c3970a5d 0x8dc151461f86e2 0xaac4d9466b8542 0x2c46b4697916e)) (q (w 0xa8234cc7db001a 0x1c34c469b822a 0x1ab60a987628d43 0x1d8a35ac1c10541) (w 0x6840f446fd82ae 0xac0f441a18352 0x11bc05884688e3f 0x14541cf83828e7f)))) (q (q (q (w 0x1f6c35047818a32 0x1e0e0ac87628d43 0x1e8e17182df0d31 0xc3413d81fd0d31) (w 0x1c8234cc2030f46 0x5143b1869902a6 0x1d8a34cc7830f9e 0x1a643a087a3829a)) (q (w 0x1ea613d830c8d33 0x7f400347b185be 0x1d8c0a687410f62 0x1f3c0a287db0406) (w 0x1c8234cc6990f06 0x23ea34cc6990d5a 0x1ab61e483cb073a 0x4c234cc6990fad))) (q (q (w 0x110c3f24783821a 0x1e0e05e87828f67 0x1ede09980a50269 0x1ee603f807b11ad) (w 0x1eee16782cd0d41 0x1ef615080af0539 0xdec3e989850ec5 0x16c407a899b0faa)) (q (w 0x1efe339866306b2 0x122c3ea81150e81 0x1efc34084c308f2 0x1a823dfc5b10b5e) (w 0x4fa3e0c27b04fa 0x15e23e1c0fd095a 0x65c0f447c58842 0x22760af87388f97))))) (q (q (q (q (w 0x1fe19a807f0795 0x892467c92908d9 0x263442948d38476 0x2b6056818091ab) (w 0x11c4237841f1479 0x245e0df84fc91f7 0x5f60bf817d03d1 0x24761e480590341)) (q (w 0x144a4a0c0b901d9 0x23ea4a8c5191486 0x23ee1e683c90692 0xcb24b0c37b0a31) (w 0x158a4b7c30f14c6 0x85c12b497b92fa 0x26161f1887a84af 0x15820e4c3330391))) (q (q (w 0xe7c28c43338996 0x1b2440249a58a2a 0x214c160874c9353 0x1d9c0ab87029363) (w 0x3ec3ab49b3900e 0x13024dcc7fb0ef2 0x14d428a49bd8916 0x271e1ea83ba8a6b)) (q (w 0x185a4ddc5c31375 0x204a4e4c1b70ba6 0x19524e5c71503ee 0x1956430800b000e) (w 0x274e28d847313ed 0x27560f881eb000d 0x275e0f881eb0da9 0x1e2a4ecc7730019)))) (q (q (q (w 0x27763fa800b000e 0x1dcc00580070c79 0x1a8417d89d993b2 0x2446488876293cb) (w 0x27ae17d82f90f99 0x24424eec00d13b9 0x3431e491193d6 0xbec3b989d50016)) (q (w 0x9f413d81eb0d42 0x6fc0bf49f19266 0x183617a860c93eb 0x107c20448eb91d6) (w 0x10a42bc441f88c6 0x28262d385a308c7 0x1e3a4c9c9930b0d 0x159c1b14a0f801a))) (q (q (w 0x1c0058a0e9447 0x27c44754a0f9016 0x22ae455858893e3 0x139a513c23d0539) (w 0xb6c4db46918d22 0x176e2ed85789463 0xa82519c03501d5 0x289a51bc1bb03ae)) (q (w 0x176c2bb4a27846a 0xf5c1f1882e8aef 0x11e423d875a8bb7 0x28ee51d8552947b) (w 0x290e3ac84430e35 0x292e42084430e51 0x22b60b183e31159 0x293e3f8847b0e85)))))))) (q (q (q (q (q (q (q (w 0xeea52cc361076d 0x122c4214a5b86c2 0x1f7251eca3d0e96 0xb341864a5d8996) (w 0x29861d4854294bf 0x289c2d285a30382 0xa72532c24114c7 0x1e1c1864a6785ae)) (q (w 0x29a639089f10f0f 0x7c40f58a5f13b1 0x23ac499871d13e2 0x27c417d8a6893e3) (w 0xa6a4f8c28111d6 0x7c400682cd0442 0x1e0252fc1e503d6 0x70428c47818382))) (q (q (w 0x29ae28d893894d3 0x1f5a240ca3d0901 0x1de2536c76f05f6 0x1dda537c7e105f6) (w 0x14743bb4a6b94d6 0x168c53085a494e3 0x1e1a539c24114c3 0x1e1e17d88eb0502)) (q (w 0x14743eb84430725 0x16bc51381c10fbe 0x1bfc3f289f10b62 0x23ac0fc8a6f03ee) (w 0x298c3f34a759266 0x7e437f814f14ea 0xbec4f8893303ee 0xb343c38241031e)))) (q (q (q (w 0x7c44f2478791d6 0x23ac499878703d6 0xb34532830c8f0f 0x110c0b1839294c7) (w 0x27c43be876f14cb 0x298c3bf851d0b62 0x7ac0f889e50eee 0x7dc37c81f914de)) (q (w 0x16bc3c3893311d6 0x27c4473829c93e3 0x1e1c140830d046a 0x7ac0f889e5059a) (w 0x15424f8c8eb1266 0x29ae2db889514d6 0x29d60fa81ef13b1 0x50c1d189290945))) (q (q (w 0x6f429a4a778852 0x14d62db854e837b 0x130a53cc11308dd 0x13bc2a74a7b87aa) (w 0x29fe01c80ea94fb 0x238a540c2dd0d35 0x169a50dc5311436 0xeea53bc5a314ee)) (q (w 0x12ac1b086f10cce 0x29d653a87609507 0xc8a542c36108b9 0x45423643f387e6) (w 0x2a2623c876c950f 0x169a545c1db0a29 0x15c0904a8d88e6 0x2a461bd83c8951f))))) (q (q (q (q (w 0x233626588cd0ddd 0x1c72549c2811221 0xf8c51d4a958886 0x7e43bc81f70df2) (w 0x7c40f589d89477 0x1ce41f18a04952f 0x5140b7816b0df2 0xb8c16f89d8940b)) (q (w 0x2476041891c9533 0x2a6e10281ff13b1 0x2a7618c83871115 0x120254fc2fb0eed) (w 0x1dba550c47308da 0x59e47886f902ce 0x1542478c1c11359 0x7fc350435786ae))) (q (q (w 0xf543e94aa3840a 0x15d41914aa58fc2 0x1abe0ed86ae954f 0x107a3c3c78713d5) (w 0x204522441f8162 0x59e0b389b293d7 0x278a3d8c16b0f61 0x16dc44a49b3895a)) (q (w 0x1e0e16a8782912b 0x18ba36ac00d0da9 0x16dc35d462f8b6a 0x26ae25589aa8d77) (w 0x23b24f1c4af13e5 0x16d42f544ad895a 0x23b62e18a7a8bd7 0x24724f9c311148d)))) (q (q (q (w 0x108c356491d8006 0x1ab60bb89c88847 0x23424e4c18f14c5 0x16d44ab48d18b7a) (w 0x1b9e2e186e692af 0x284a487c5bb121d 0x170c1c94a1389ae 0x156626a85588727)) (q (w 0x1d7a178c2f11431 0x16fc532475f89aa 0x28162e18a049433 0x12b2366c5b50d99) (w 0x129c4e342f985f2 0x23b625388ec895b 0x108a0e3c5bd038d 0x2448b49c79112))) (q (q (w 0x1b9e25386e6922f 0xbc237dc4ab0df5 0x16f445842f18b76 0x291e0ea8542948b) (w 0x298e2e785e900ed 0xe1e02b8465070d 0x2996429814d0eb5 0x139a4eec7f513b9)) (q (w 0xdec47d4a7b8996 0x20cc1eb87189553 0x1bdc1eb87489557 0x18143148278955b) (w 0x21cc277888284f3 0x144c02c81c48c0b 0xf6441341c58a2a 0xdec44543d98e16)))))) (q (q (q (q (q (w 0x14544d285468c53 0x21bc27788808a8f 0x21ac277887690df 0x5f6006817c955f) (w 0x7ac0f889d50016 0x2c00686509563 0x2ace0f881eb13aa 0x1c005800d0cfd)) (q (w 0xd842874ab590ca 0x9de13b88c8956f 0x28fa55cc1f91265 0x61a29fc53f0aee) (w 0x15a44344577858a 0x1952430c86510c2 0x3433f89190ad2 0x195643080070016))) (q (q (w 0x1452430c7bd0cfd 0x340c148698382 0x28fe26d80070016 0x2aee43f856910f5) (w 0x184a54fca9f0fbd 0xbec3a04abd8396 0x28643be4abf8e72 0x29bc2d8871d0df2)) (q (w 0x29b40b5816d1572 0x286648889f111d6 0x1bfc39087b30725 0x29b450c82fb0f67) (w 0x2afc0b68ac182d6 0x5142d8852b058a 0x2ae4537891113e2 0x89c1124ac391d6)))) (q (q (q (w 0x18e414f80b3058e 0x1f543278115150e 0x10ec2398479090e 0x16bc47484c30882) (w 0x27c40a28a930b62 0xf8c3ec87d1054a 0x18de30386368c73 0xa843df8a031271)) (q (w 0x16bc44a87df0382 0xf8c15281451266 0x1c8431c86870bba 0x29b40b686ff02d6) (w 0x29bc5618abf13e2 0x244447582fd1572 0x1db41ac845c8c73 0xa8407a811514d6))) (q (q (w 0x177444a87770382 0x130c34086870ce6 0x51449985b10b5e 0xbec37c83e3054a) (w 0x2afc536816d0c72 0x2ae4537891113e2 0x165450c47bf91d6 0x2afc31c82fb0f7e)) (q (w 0x1db417d87d48b2b 0x1efe34285188c73 0x1654501c48b14d9 0x29ae2b487e49433) (w 0x1ef415080570235 0x1f4c17d876a8237 0x27940dd89b69587 0x1f72562c9331222))))) (q (q (q (q (w 0x161a563c77505f6 0x24e43ef4ac989de 0xd642a8851b0a3a 0x16bc37f8071095a) (w 0x1a0433183d51266 0x51447686870bba 0x29bc50c891113e2 0xbec53688eb1572)) (q (w 0x2b2e475893303ee 0x83426485610ef5 0x1ddc0e0829d0a2a 0x24cc28d851d0b22) (w 0x23b434086e9054a 0x286448889f1028a 0x29b44758ab914de 0x1a1c2ee85511596))) (q (q (w 0x5142d783d511da 0x2ae4537891113e2 0x1a1e5368a1911d6 0x1be450283e314a1) (w 0x16c42d781f702e2 0x29bc48889f11266 0x165409188eb1572 0xf8c5294a0594da)) (q (w 0x16c42d781f70dfe 0x51450282fb14a3 0x2ae4537891113e2 0x24cc5368a1911d6) (w 0x24e41bd811a940b 0x146c28e8a9f0382 0x48c3438ac3140a 0x24cc48882a50b2a)))) (q (q (q (w 0x16564758ab914de 0x146c0e086850a29 0x29bc28e8a9f1222 0x1a1e49988eb1572) (w 0x2816475830913e1 0x2ae453783d514d9 0x1a142a34a1991d6 0x23ac55c893303d6)) (q (w 0x16c45604a538b1a 0x1a1c55c8a6f028a 0x24444f8893303ee 0x122c5284ac191d6) (w 0x29bc0a282fb14da 0x24444f886871572 0x2b0455f893311d6 0x2b045018abe94a3))) (q (q (w 0x15441f18a6c9597 0x2b2c35d86e10bba 0x16bc0fb8a510df2 0x23ac55c8a6f1266) (w 0x294c54f86870b2a 0x3e407b85d48dc3 0x294604083c881ef 0x2b0c1e783e30dfe)) (q (w 0x143447684c306b2 0x1b643718963121a 0x5142d885af0d76 0x23ac55c8a6f13e2) (w 0x2a7c0d886870b2a 0x24cc48886e10382 0x5b40b587b28dc7 0x16c4371848b157e))))))) (q (q (q (q (w 0x2ae453789f1028a 0x29b4488868711d6 0x1ece08a846e8dc7 0x2afc53684790c72) (w 0x2b0a529c4731406 0x130c47683cf14a2 0x24cc2d885af14da 0x29bc48889f1028a)) (q (w 0x130a528c8eb1572 0x294437c8a6d07c6 0x1b644b1850d06b2 0x5142d885af0d76) (w 0x23ac55c8a6f13e2 0x2a7c0d886870b2a 0x24cc48886e10382 0x2afc50186e305f6))) (q (q (w 0xd6452946e39582 0x258c495850d0d76 0x29bc37186810d06 0x1a1c2ca88eb1572) (w 0x1b840e08a9f0362 0x29322cac9331222 0x7a2341c5b10b5e 0x63c539468780fa)) (q (w 0x1b8e2d789928dc3 0x264e200841f0b49 0x2984504813b0af1 0x1b2c12986908277) (w 0x13bc4a685870dc6 0x159c53787630b5e 0x7e41698a610ef6 0x1d942ca877f03d6)))) (q (q (q (w 0x1dd447589331526 0x2a4c3b281c10efa 0x261c2b042539266 0x2b1c277894d0aa6) (w 0x29b41f182530496 0x70453085670ef6 0x7e453787630b5e 0x7dc37c81eb05a6)) (q (w 0x2a4c3b285950efe 0x92e3be893311d6 0x29b2129c4650235 0x29bc360890d0d06) (w 0x1a0e475893303f2 0x29b41c9857d1475 0x146426486830ac2 0x4943bd8abf04a6))) (q (q (w 0x2984106851b08e6 0xa8414e85a30b4a 0x16bc3be824b135a 0x5140fc8a6f0b62) (w 0x7ac4f282d313e2 0x1dfc0fb86f903e2 0x23ac54987650b2a 0x2a2c2a3424b9266)) (q (w 0x15f61ac84708727 0x16c62da86db0c5d 0xa94125877d0ef6 0x1dfc3b7848b005a) (w 0x1a0e168873905a6 0x1a2a348c21704b1 0x216c006800b000e 0xd17))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,11677712446),(19,114363102478471),(22,95),(23,12802319643320634392602),(40,936862535503929483),(48,58337054090517623562469515),(55,15975159623998677270554),(63,114363102011527),(67,3416427),(69,232749654376493142173167067150),(86,98416425255046),(93,64383048328715367900954771),(95,15200693644017212915800),(123,123615100178952994481725446),(141,8043694750228364476572),(142,119859250954395),(143,3383607),(157,9335133493863080427692),(161,1139536064882999453),(179,12886081569),(190,564555066033151200969620537478),(191,94018043199622),(192,98416089710726),(193,124804368777350),(195,14905419600110310195234),(196,99515601338502),(202,194620672491619),(206,1324087979945549830),(207,1324114368224616454),(208,96218677100678),(210,139104395952333),(212,96218677321870),(219,1342104577746755594),(220,1342130966025822218),(222,1085496717980590253),(226,8707921672960638042284),(227,114852565094406983399596124),(228,1085481323139809415),(239,9335151511563212128460),(263,16616688732438838669006218255830958086),(266,9335137998015148269772),(270,11289668611578937106450),(271,11289920815357093109778),(273,12483723443),(274,12081062034),(290,8154447280511064170674),(293,516126),(297,66800641758581733673107611),(299,93695994050526330485137446),(315,164713282643592123120496281013406914592793),(316,2028399433919380983149711151349784),(370,869298094524833937),(376,563001634830376992),(379,102266258841655),(380,10551947470165694996494),(384,284378990019264943820358941187833030701461579550392354),(393,1522266157712302098),(395,14794739153262386675778),(406,1468216364308684806),(407,1139516821147566234),(409,13651113095330943262770),(422,76471679376098848704438396),(425,113812742193227),(427,111230510447942461811466320),(429,8707921672962785788105),(430,986391685037965469),(433,139104597016749),(436,12175256455500821782538),(437,12175328513094859710474),(438,12175328519691929477130),(442,1139539913509396685),(450,1067481768373346442),(451,1053963822531436699),(457,1135039063265132714),(492,927820695659610193),(505,8892357580805304320145),(507,104575551798932480008347677),(508,113646111170026727432585312),(512,16443400371),(527,14832787611),(529,8412710712440176369806),(534,6973711486325084610614),(560,12685041810),(561,16443482292),(576,138553096110173),(585,1058459725644046478),(590,13466573562360965169186),(598,12322934001327489499150),(600,129207784038539),(601,1085492868750647503),(602,1139543212648317098),(606,13208413748962376736809),(611,139102986403957),(614,10551974489564368805902),(615,1062978718233125003),(628,13208413754460270542886),(632,35737953550361),(638,102815746965650),(639,13282196226605859799080),(640,1085497267870892232),(659,132505044336841),(662,38690090808160015501213752),(663,13429788193594314162220),(666,1657393389933265000),(668,1139516821147631786),(669,1058448728716075162),(671,1139543209493823661),(672,1135039063399416012),(673,1080994218401956012),(674,9298244509316631068777),(675,9298240006267967209642),(684,2535600816102142132265419658395682),(695,111225898334040836526440525),(696,123615100291544634567647238),(697,13724936103172250435636),(699,1000293334364073782189368819741),(700,16443408564),(701,138554908508340),(702,120410617364555),(714,1024063),(726,139100838338653),(728,37783396492988639789695036),(729,237503102304318),(740,14351864145614343323654),(741,13651153631026661179442),(742,14499438098204019736582),(743,14647012050793696149510),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,990912328639144083),(749,1080977166776803345),(750,3481969),(751,3514655),(752,3547451),(753,96218677174414),(754,13355924648406880313355),(757,96718677800160054565314592),(762,3514649),(763,3547417),(765,122407096840658888262115334),(766,2547999),(767,2744607),(768,12885688377),(769,316941062728683098577054154769),(770,138546787524713),(771,14794739135668052885538),(772,14499591248083033849922),(773,13429788193594314203180),(774,532543),(775,3186983),(777,247605539200120032794440384522),(778,846779545692643467),(780,3350827),(781,3186995),(782,11326598117525976858630),(783,1058459725644292241),(784,76472970792326687863947406),(785,3449143),(787,3547447),(788,1058466322848489614),(789,3481963),(790,3416379),(791,14020088512500852293692),(793,13872496542762679066649),(795,11695686131284848214050),(796,14630469695),(797,3350845),(798,80273610948638),(802,3547457),(803,3219787),(804,2028448957264014187361744988487686),(805,14647165200672710262850),(806,3318109),(807,14942313105852063088706),(808,80273610948710),(809,15052993570294320398402),(810,1135006073687965813),(813,3187019),(814,1080944184179867760),(817,3383631),(818,3481935),(819,3514703),(821,102816485294234),(825,3383643),(826,3416411),(827,3514715),(828,2515266406971510306941989988876316),(829,702641815480746012),(831,80273610948728),(833,106115557187614),(834,227),(835,788223404419457159),(836,3023201),(837,1053941280395296874),(840,93695994050526330485137430),(841,114852675792886373586575389),(842,3449191),(843,38689094508322055585529885),(844,9731227681),(845,986391685037899933),(847,139104060407989),(848,98967590600758),(849,9298086821201158496334),(850,139104597278893),(854,19949416044135956002979846),(855,15906717905),(857,1139544860908855483),(858,1058449279075868826),(859,16443408563),(860,38689094494807957900247062),(861,14020088508102268911676),(862,129207784136843),(863,1058466322848465038),(868,4612122917624927993888),(870,37783396483989137921916990),(871,1026942225639637192),(874,1026919683100868776),(875,792320313167227029267520159773),(878,38690238436163497690366014),(879,864726316652879897),(880,9335133493863080468661),(883,4169401060405654708286),(884,3383667),(885,228707009282110),(886,230906032537662),(887,233105055793214),(888,235304079048766),(889,190773858123838),(893,38689574245281106435366974),(894,53329938096145),(911,896312544523829383),(926,9335137994165515296968),(927,120960977551507),(943,2454431560583041301546289728946210),(960,71032730812578761746538634),(961,8117409665079062012051),(963,10737934367),(965,837749804301860922),(967,864771402066083904),(970,837732759052410931),(973,38689094508322055652835360),(975,38690238422652149052342334),(977,53329938096157),(978,8634058125577939419334),(980,869298094323531929),(982,1135006073687965820),(984,106115020071065),(985,990912328102273181),(987,8117414157133615882380),(988,932325396946477110),(989,869298644482064438),(990,103366643761299),(991,15772237994),(992,869296444452053046),(993,86441553689108172293513230),(994,16443400372),(997,96218677100583),(1072,6936818038312860172408),(1076,1062978719843836079),(1079,7651336297),(1090,12322934001327489499206),(1091,196819561537571),(1092,125359158403281),(1093,113813011112078),(1094,3383583),(1095,2629919),(1096,97019765291200619829477398),(1097,7584161888),(1098,1657393389933256784),(1099,10589007594799875194912),(1100,131951596798041),(1101,86446239720597631254667286),(1102,702614870398582801),(1103,932357836364963985),(1104,3449209),(1105,3088753),(1106,837722313356206107),(1107,435603470956614993224499058610609563566112),(1108,125358889861273),(1109,2596448045819348736855267885908000),(1110,299615645461932319828600889361),(1111,12986944725439260139551),(1112,13577380165530571038800),(1113,13872496542763753201752),(1114,981886980193509403),(1115,227057741840446),(1116,3088695),(1117,38689094494810157191938074),(1118,38690090862203211029659704),(1119,194072393007166),(1120,38689205319405182097276960),(1121,3383611),(1122,1080943082252017745),(1123,1080943081916342302),(1124,2028448957264014187371642338213922),(1125,3481959),(1126,316947410622438425180156444710),(1127,9335079442422691332250),(1128,36574286196931022201487422),(1129,16443138194),(1130,109417084343102678267330634),(1131,80273610948662),(1132,1012672734756945604285477224482),(1133,1026937277300465809),(1134,13577380161131920498705),(1135,3547423),(1136,1058448728514674830),(1137,1139544862318485724),(1138,38689094494794762149904406),(1139,129204092354590),(1140,106389641527148872540037137),(1141,1572927),(1142,12987016787981905813536),(1143,1080969475833266320),(1144,1103511113872875695),(1145,8356652372349728772538716756885536),(1146,11437526296992653131814),(1147,14020088512500382261301),(1148,10551947470165694996502),(1149,8412701699742960402574),(1150,1053947873639292992),(1151,1139543212648366288),(1152,1139543212648317130),(1153,851266649557827642),(1154,7121285487298574753916),(1155,3121505),(1156,128655344099466),(1157,11806492703664571375648),(1158,3514721),(1159,309520072064607570598071566368),(1160,1523775),(1161,1914089222441615402),(1162,316941969902793790644325449754),(1163,102816082509963),(1164,1134987379708313724),(1165,80273610948704),(1166,114363102257291),(1167,1139531116141191322),(1168,864757652734271518),(1169,2629943),(1170,16980418780),(1171,38689094494809606832078874),(1172,1139536064883155144),(1173,3416445),(1174,106389641527148872540094481),(1175,1855553422805008464),(1176,14315123807345938333762),(1177,1425471),(1178,16980418748),(1179,1139516821147631770),(1180,1062978718233223343),(1181,1966209),(1182,1572993),(1183,12483674175),(1184,65288783381671362860073107),(1185,4722789856972907184160),(1186,4612109392530649645085),(1187,12886327359),(1188,1058466322915647686),(1189,1053905541636317214),(1190,128649773473822),(1191,1053905541636317280),(1192,8670987639222433071242),(1193,8412661165696778182803),(1194,120410617782426),(1195,37783396492988639521259576),(1196,981870487116439579),(1197,102265051201563),(1198,38689094494794762149871630),(1199,8855414550312466382990),(1200,1058470171944542378),(1201,3383659),(1202,309521584070648513799190675530),(1203,3449203),(1204,38689205319407381657403424),(1205,8634058125027579117706),(1206,111830102944390724457275474),(1207,30226244894692669781499910),(1208,8634062630277010899082),(1209,986402131404865678),(1210,9335079442422691348680),(1211,38689094629935189986885658),(1212,977373487780929670),(1213,1878064824006098994),(1214,3416435),(1215,8634067138824709456076),(1216,113813010628743),(1217,120410080764051),(1218,1080926589241925649),(1220,96718677547956825762299933),(1221,7505387856700126030729720984199195),(1222,13356005721448725102666),(1223,2028404384168011861222355525255174),(1224,113643749955256794804297784),(1225,1139526716819398811),(1226,16443449524),(1227,138546317778974),(1228,1053947873034969143),(1229,12765709902292852490266),(1230,986402131606552718),(1231,8633913992245169733770),(1232,4722789856972907151392),(1233,83567246254135),(1234,129207784546474),(1235,869298094524833945),(1236,539799890179890218030453997600),(1237,104576031414278396255133725),(1238,134702725243050),(1239,86441664356061815668711446),(1240,1134992874447315005),(1241,12765561280205473407007),(1242,114363102093451),(1243,103366643843242),(1244,1080966175620202523),(1245,13577312604388730871887),(1246,871548477895258300936769241117),(1247,61057026490673648194666635),(1248,871548476862227118711013711904),(1249,316941063171404971189557518358),(1250,316950432568012044583183843357),(1251,1026942225639661710),(1252,76473413397078220452782240),(1253,96214918365200),(1254,869297544769020057),(1255,1139516820946133145),(1256,1630361895557636173),(1257,1139516821147066461),(1258,1026926829993582727),(1259,8412584591307698462866),(1260,98967590600734),(1261,13208413754460270772294),(1262,837768498281513018),(1263,13577380161131182161997),(1264,129758144053323),(1265,86441110967250403264249873),(1266,98967590600767),(1267,73752592536779443454320793),(1268,8707921672962785788108),(1269,113809252556943),(1270,38689205319407381120532512),(1271,869297544366366874),(1272,12550668351),(1273,262473514573395310948597170186),(1274,842269349062525062),(1275,1139540462862344379),(1276,120960977158227),(1277,120960976576539),(1278,2332724719933924086383570313297926),(1279,38690238436155800974508092),(1280,111838108835827811588194388),(1282,12685107263),(1283,9298240006267967611082),(1284,139104060145844),(1285,76473450479738995181469900),(1286,2271899778577775247328590166507581),(1287,864790096045736000),(1288,1026942225773822109),(1289,2535581007851665260734022372622370),(1290,120960976511003),(1291,1085496717980852429),(1292,5436465215),(1293,1139543212648267957),(1294,139104060408020),(1295,1062978719844114637),(1296,7383693401798483610300883088785451),(1297,139100838797429),(1298,139104060408025),(1299,102816753819818),(1300,68915893012521213693763723),(1301,792320315380849830561017430048),(1302,1139540462862344349),(1303,38689906390261073732845630),(1304,1139513522142945450),(1305,65289410570967669760229511),(1306,114852675792886373922201692),(1307,102816082665626),(1308,960671696029296940649682370594),(1310,1135026963334570077),(1311,124806650757288),(1312,1058466323519676623),(1313,702645111263797276),(1314,1657391190909968464),(1315,1080994218401956011),(1316,921139219441970303187357958226),(1317,981868288160776281),(1319,837755298839748666),(1322,8412701696994047139994),(1323,9335115471769533120691),(1324,100949253964441708053258310),(1325,100949253964441708053258254),(1326,63229100056630),(1327,68915893003515662766858383),(1328,9335151511563211866284),(1329,193138594659002634868287946758),(1330,1134992876326101023),(1331,1139513522210095274),(1332,1058470170803527855),(1333,68727329415222),(1335,16107044927),(1336,1053911039865626654),(1337,76473413581726355199271084),(1338,16174710814),(1339,9335115476167445512380),(1340,990912328102027403),(1341,13208386729564038815782),(1342,13577380165530571079783),(1343,65289410570967669760229521),(1344,1139531114798727325),(1345,38689574240771459292577806),(1346,104576031423286146071388186),(1347,990912328639144093),(1348,981853444753825822),(1350,139104060145757),(1351,981896331680506002),(1352,1058466322915647630),(1353,516155),(1354,684613670324084766),(1355,106114953109534),(1356,869298643206905886),(1357,132504104632350),(1358,8634058125027780444298),(1359,15704342591),(1360,1135022565288525917),(1361,132504104632374),(1362,1080977166776803382),(1363,9335156008563756302517),(1364,8670996655768945770638),(1365,9298086833846011830353),(1366,7600761199081552486428),(1367,128650444619881),(1368,1026926829993582734),(1369,1026926829993582694),(1370,98967590600824),(1371,13355924648408021327914),(1372,16174817343),(1373,1135039055613829232),(1374,247606446115881701447854997514),(1378,103366173982783),(1379,835647),(1380,113643749955257346237980728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2419808,get4 s2419808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2419808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fa360c1bb0f79 0x7236dc00d000e 0x3ec3a546e3927e 0xb455c801c927f) (w 0x132c41d498783f2 0x209c1b088349407 0x24fe084893e9477 0x27b2526c2d30b45)) (q (w 0x1c48d4a518b7e 0x1a2529c00b001a 0x29b609a81310096 0x95a545c5bf1181) (w 0x42439c42579526 0x3f43a14abf81fe 0x1f7c52d87d29583 0x53c0a9870a94b7))) (q (q (w 0x2b0e005800e829f 0x1942529c84714a5 0x215c005800d000e 0x146c1ac850c8ca3) (w 0x2a4c2db86ee9597 0x22ee54988ba959b 0x2b3e13381510605 0x13640d18231030d)) (q (w 0x35406b817e8463 0x2b4e13489a095a3 0x193a017c02f08b9 0xaec46c4ad58906) (w 0x2b5e0e08a8091b3 0x194a2b7c3db0add 0x146256cc4870906 0x10fc4e04adb8702)))) (q (q (q (w 0x2b562438ad49383 0x175a56ec221053d 0x2a4256fc26b04c6 0x18ac2854ae18102) (w 0x2b9623c84c295c7 0x25ba573c37b0e7d 0x9a574c439087e 0x4142e4402786f6)) (q (w 0x2bb654988b695d7 0x2b3628e8ae31599 0x1e6a037c06f0b65 0x145a577c4a902b2) (w 0x2bc6299837186e2 0x2b921d7c3af09c9 0x1722572c5b707c6 0x7640964af381a2))) (q (q (w 0x3a4010897883b3 0x8611e824301da 0x15ca57ac47b07ed 0x8ec2d245738822) (w 0x16f45644af7846e 0x2a4c23d89ec95f3 0x13ac19e84fe95f7 0x40457544ff89ce)) (q (w 0x2bca57ec5d115d7 0x15cc2b24af3819e 0x15b42b045738ac2 0x2bfe3478187032a) (w 0x23ea577c5c715dd 0x12c628c84b100aa 0x111e3048671088d 0xeda1f8c3f107e5))))) (q (q (q (q (w 0x194c1b6832707a6 0x8f42d143f38cc2 0x127429746618482 0x1bac043850e893b) (w 0x19409a46718996 0x251e4a3801c91f7 0x1d024d4c9a9102d 0x187410f4b0184d2)) (q (w 0x220c23c88408c3b 0x18560df86149607 0xa7c15181d305dd 0x173c2fc810a85df) (w 0x5e4050861c8217 0x187613283068bf3 0x6a2164c6370591 0x11e42cd46378106))) (q (q (w 0x2c1e13085d0960b 0x2c2603980750215 0x2382343c1c10d0d 0x2140f44b0b832e) (w 0x1c1c1ea8712961b 0xbec3f345db8bb6 0x2092383c5950496 0x1304262847907ae)) (q (w 0x27fe23c89fe961f 0x13c64d184f10e41 0x1b7e4d186df0e49 0xdc236dc00b0db5) (w 0xb5c52943718a6e 0x14c438842db85b6 0x9a437f49a38e26 0x14441c24b118e2e)))) (q (q (q (w 0x10ac063438580b2 0x11e438440a5814a 0x2a243bf40c78e32 0x1d5c160887e8857) (w 0x2c4e2e486a69513 0x2c5624484850ca5 0x1df43b182690f35 0x2c5e2ef87c28f37)) (q (w 0x165c2cd83971419 0x19d41c6845c8b37 0x283623b86eb13da 0x2b62032c0650265) (w 0x345614b1991b2 0x8ec36a4ac3800e 0x2c7636487e69637 0x19258fc1090f99))) (q (q (w 0x1edc547406585d6 0x30c09742eb8756 0x11cc50d4a8f892a 0x34e2f880d29643) (w 0x2522f8c56910a5 0xbac0994b2380ba 0x2c9610b88ba85d7 0x116e22e89fd08b5)) (q (w 0xb6616c82d513b1 0x27f6416851d105d 0x20c2580cb010eb1 0x2ad2593c7d304d2) (w 0x19ea594c6a104d2 0x19ee0058007001a 0x2c003800d0cb9 0x171c0b086969657)))))) (q (q (q (q (q (w 0x217441088c8965b 0x77409748c98f42 0x240c3a241dd85da 0x240e0a6874485db) (w 0x26aa597c47b0e89 0x74436d4b3188f6 0x1d0a599c1af03a3 0x261c43a4b35829a)) (q (w 0x21d45648876966f 0x2b243fe4b3990d6 0x1bda59dc7f70ff6 0x1dfa59ec14d02ae) (w 0xb843d44a6594ca 0x2cf444e86f88f53 0x2cfe0a689ae913b 0x20420a4c1490e99))) (q (q (w 0x1c925a0c73302ca 0x1c725a1c15902a6 0x283a0b2c15902ca 0x53438d4b4585d2) (w 0x57439c4b4782a6 0x2caa5a3cb470e3a 0x110c4184b2b90be 0x110c37a47278e4e)) (q (w 0x130c39383d70e2e 0x1b6c29c4b498982 0x2d363868ac29697 0x2d3e39b84431105) (w 0x2aaa5a8c48b0eb1 0x2d4e26284c108f2 0x2d565a48479169d 0x2d5e0fe82091655)))) (q (q (q (w 0x2d4a5a8cb511105 0xf5444c4b5396aa 0x1c9e26084c30e4e 0x2d560ab81630e39) (w 0x2d5437c81530de9 0x2d564fe88328deb 0x712172c2e705c9 0xf544604b598a62)) (q (w 0x210c5258b0e96b7 0x292e5a48b53018e 0x766171830b03b1 0x28a2185c31d0899) (w 0x255c43d444d85c6 0x2982514c87d10fe 0x13bc296436386c6 0x293e52787ee961f))) (q (q (w 0x2d4e3d882e30d15 0x2cf438687b11585 0x3f43f7470d82ae 0xdec4a84ac38e86) (w 0x1c4c28e8a7c92a3 0xcca59ec7190e22 0x2d7643d88751576 0x1d2a33dc2030cf5)) (q (w 0x1b723a5c9af11f2 0x5fc28c4b5f8a3a 0x2d8e462889496c3 0xc3416682cf0cf5) (w 0x2ab233dc9cd0ea2 0x1d5a4e6caab0916 0xe1a555c6f707c6 0x91c0524387873a))))) (q (q (q (q (w 0x8c60ba8230814b 0xa32556c20316ad 0x2a4c147428d9526 0xa465498290851f) (w 0x2aca145ca930515 0x8f4370485790ae 0x29662558a588dc3 0x2cfa559c4a515e9)) (q (w 0xbcc56744a98952 0x15be2db856e959f 0x1a4a4e0c4a71381 0x16f453e46938b72) (w 0x2b962528ae494fb 0x1872010c18b0041 0x63c29f461d85e6 0x184e0bb86128a7f))) (q (q (w 0xba55ec1771579 0x135c24e402f9526 0x19ee0b7867a893b 0x2b4a493ca93124d) (w 0x5e410742f385e6 0x27fe2dc89fe841f 0xa82037ca9300dd 0x2a4c34b425384a6)) (q (w 0x12be25786028d2f 0xc02301c24b0f35 0x2a4c34843018b8a 0x1a462df89c08b8b) (w 0x2a123cdc5b91609 0x170417949c18956 0x1e7e2db879e85e7 0x27fa542c2f515dd)))) (q (q (q (w 0x12ac22d44a5894a 0xfce25383f288b7 0x21b2253c3d70775 0x20fa255c87d16ba) (w 0x75436d49ff94fa 0x2bbe36a8b4a95a7 0x24a42d281a5154d 0x14744254aa78326)) (q (w 0x2c16290818695eb 0x181629689570c09 0xb3e16782cd1569 0x22ca59fc2d10d35) (w 0x21ba451ca7d1146 0x1dba302c52d0c0a 0x52644e870b0292 0x25ba302c6051451))) (q (q (w 0x1d32459c4e7003e 0x15ac4b74147828e 0x2d5e26588789697 0x1d325aec3e3018d) (w 0x284c29a4a439486 0x2d9607d828c8a6b 0x27fe41d89ff1081 0x24b25b3c197133d)) (q (w 0xc944ed4b6982ae 0x13bc46e8b3c96d7 0x21cc5b1886a91bb 0x5943b34b3d91ba) (w 0x5643bc41659686 0x1e7440f8a129687 0xcc448f832296c7 0x2e40b480e896db))))))) (q (q (q (q (q (q (w 0x4c4174800c96df 0xdc01c814300ca 0x240c3b340658172 0x70e0e18ada9207) (w 0x201256dc1690259 0x56439c4b2f965e 0x18f2481c90302c2 0x5643b54b7182b2)) (q (w 0x126c2364b739006 0x20340ac877496eb 0x2dc65b8878e96ef 0x25e6076897901d1) (w 0x1d625bcc2a90bad 0x5643be4b7b8936 0x5e40bd856496fb 0x14602c805096ff))) (q (q (w 0xc8a5c0c273060d 0x74c29f473d8e7a 0x14020e9cb59096a 0xf1c18c831f073e) (w 0xf9c39e431f8f4a 0x18fc45343e7863a 0xd3c077453f916e 0x122c3a2473d8696)) (q (w 0xf0c1c147a5902e 0xf0e2658ab68707 0x56440548a79006 0x6fc1514b598ee6) (w 0x137426f85569707 0x2e1620385d889bb 0x17125c3c1ff0db5 0x46c28c48b99172)))) (q (q (q (w 0x2d8e28e8b628237 0x243e1608569121d 0x172a5c4c1bf0341 0x1b7c3e745cb93f2) (w 0x16f42da887e8dbf 0x1bce37989c093f3 0x1dba301c02d0c05 0x53e37a872b029e)) (q (w 0x209a37ac70d14a5 0x5644074b7396e6 0x5644024b8b9096 0x28ae5498a2a971b) (w 0x1dda5c6cb8d0ed9 0x3344484b8b9716 0x1282448c02d159e 0xbc2250c3190636))) (q (q (w 0x2e3441a42f1805a 0x209c379884a959f 0x9ec54d46f3805a 0x514104830d029e) (w 0x2a6c1028a989537 0x2bb60168aec9537 0x1eb2538ca710ef1 0x27b25c6c2030f62)) (q (w 0x7f45c649ed805a 0x2bd657a884c971b 0x2e3e41283d5107d 0x1dba5c8c3611319) (w 0x240c403874d0296 0x2e406a80ea9207 0xb45498b2c9727 0x1a5e0168696965b))))) (q (q (q (q (w 0x2e563b583d50ef1 0x2e5e43b85bd10e9 0xc1a5ccc1f7029d 0xf545a04b9b89e2) (w 0x251e01689469683 0x1d92371c02d0dc5 0x27f42854b9d82b2 0x214a4fec833105a)) (q (w 0xb400e4af595ea 0xbce01682f2803b 0xea61d4839d1271 0x2e7e0f781f50da9) (w 0x1f843bc815905e5 0x5544f14ba1909a 0x2e9621c88c89747 0x21425becb7d10a1))) (q (q (w 0x22fc3934ba785e6 0xb445b4727805a 0x22fe0168976916f 0x14024bbc205170d) (w 0x2e1e49a853114ee 0x22aa5d4c1f70e01 0xb409e48ab805a 0x5060168140827b)) (q (w 0x1302262c02d0989 0xb409f44c1805a 0x23a601688e8827f 0x116222ec02d08b9) (w 0xb42614459805a 0x12fe01684be8987 0x23ca22fc02d08bd 0xb41dd48f3805a)))) (q (q (q (w 0xef601683bc8777 0xeda1dcc02d0771 0xb41df43b7805a 0x2576016895c877f) (w 0x25a24a2c02d1289 0xb44964969805a 0x255e0168956925b 0x1ae24d7c02d135d)) (q (w 0xb445e46b9805a 0x1b3601686cc917b 0x1bb22d9c02d0b65 0xb437546ed805a) (w 0x1bc601686f08dd7 0x249a377c02d0ddd 0xb44724927805a 0x230601688c091cb))) (q (q (w 0x23321fbc02d07ed 0xb451748cd805a 0x22b601688ac945f 0x296a468c02d11a1) (w 0xb436e4a5b805a 0x16c601685b08dbb 0xba45dc02d1175 0xb4545402f805a)) (q (w 0x29460168a509517 0x1e7a566c02d1599 0xb44a1479f805a 0x2bee0168afa9287) (w 0x2832338c02d0ce1 0xb40374a0d805a 0x2d260168b4880df 0x2c92045c02d0115)))))) (q (q (q (q (q (w 0xb43024b25805a 0x2c3e0168b0e8c0b 0x2d7a514c02d1451 0xb42534b5f805a) (w 0x1d2e016874a894f 0x292a4dec02d1379 0xb42964a4b805a 0x271601689c48a5b)) (q (w 0x26825adc02d16b5 0xb44e149a1805a 0x2da60168b689387 0x1bc2016c02d0a7d) (w 0x261c43d453f962e 0x3fc0174b178b86 0x4f447c8ac0805f 0x2eae03881409583))) (q (q (w 0x194a08dc1c10235 0x130a21dc43b0882 0xf6c34086b113be 0xf4423b84c28883) (w 0x2eb60a1813493bf 0x17525d7c0fb027d 0x2643244bb18196 0x26409e44198832)) (q (w 0x1dea04cc0cb01ba 0x7dc3e34bb382b2 0x204c3bd81570e2a 0x24409a47159766) (w 0x1dee46f85b28123 0xc0238ac715109d 0x16cc45b86450db2 0xc062dd8a93055a)))) (q (q (q (w 0x1baa591c07b1645 0x19142d94bb39256 0x24be45b892e976b 0xe0a5dbc1c10351) (w 0xd2c4a443838736 0x75c360435186a2 0x2c3404181808d83 0x2eee2b488169773)) (q (w 0x725dec1c10341 0x3f41764bbf83ea 0x132c43b42ed8212 0x2c4e589852e9783) (w 0x5f6005800702f9 0x725e1ca27136d 0x7ec00e4bc583d2 0x6d40d98b12978f))) (q (q (w 0x73c0e6828e9627 0x1b7e27886de9793 0x17fe1dd85ff13c5 0x2f2e0b28151100d) (w 0x1fba4a3c1ef128d 0x22423a5c74b1582 0x201c3eb872b12b2 0x2ed41814891927a)) (q (w 0x144c1cd89e892b3 0x15844b386ec9583 0x154c45b86b0976b 0x2c9e5938802979b) (w 0x1f4a5e7c2a51285 0x2ecc2cc4bd185e6 0x25ee4bd86ea9767 0x2f4e0bb817b0a1d))))) (q (q (q (q (w 0x2f5617e893d060d 0x1bba5ebc37b08e1 0x11e426049139226 0x2f6e05c812e97b3) (w 0x2eca5eec62b0ddd 0x29825d9c51d0b6e 0x8925efc2a50ace 0xf8c2614be18166)) (q (w 0x2f961ea84c497c7 0x117a5f3c47b08b9 0xd8455b8be98aba 0x2f8c4e9855097d7) (w 0x7c436d49d387c6 0x2fb60dd8a610476 0x2fbe16b89ad0b45 0x13fa5f8c1c10969))) (q (q (w 0x199c37844ff849a 0x2fd62ba8a4c97e7 0x3da489c3611225 0x2fde09f814101a2) (w 0x27b25fcc77b027d 0xd8422f4bfb88f2 0xc7e217831e97fb 0x2ffe54989f10f99)) (q (w 0x27c20680430c91 0x19dc50683f71366 0x1bc42ef813f002e 0x25a419f80fb11ca) (w 0xe341b443f793da 0x19264ed880c86d3 0x10400b81b3131d 0x177c472813f051e)))) (q (q (q (w 0x2a4c375862d0de2 0x17fe03885fe851f 0x263e18681ab03a1 0xcc41f581e50795) (w 0x16e424589ec87d7 0x3fe07f8be69803 0x23601c808d1759 0x24e25d6c5690db9)) (q (w 0xf8449849398a62 0xd842ff4be787ba 0x1c4c43a882f0bb6 0x18340a586d68bff) (w 0x1b86370813a8c1b 0x300e49e88eb0dd5 0x143a602c14b1289 0x9a43f44bdd97ba))) (q (q (w 0x52c3ac4c078ffa 0x4243fd4c09902a 0x14ec00e4c0b907e 0x303e10b8926981b) (w 0x2d360f581f11699 0x248e2e289231455 0xc4418a8509103d 0xaa457e813e903f)) (q (w 0x237c068826104ca 0x16cc4ae89a11286 0x1742515c2fd127a 0x4e4579828d054e) (w 0x1ae45758b0695fb 0x17841078afd11ca 0x83e17e893d0b66 0xaa4132807300ea)))))))) (q (q (q (q (q (q (q (w 0x18fc18283071456 0xc1e17e893d116e 0x12c2515c2fb0495 0x185c0dc44b186f6) (w 0x185e01a80ee8373 0x23fa53fc16914fd 0x26b44db41af835e 0x24144d34afd8b4a)) (q (w 0x99c0a8808a920b 0x3b41aa86ce960f 0x14c1c1435581d2 0x24604980908707) (w 0x1dba049c4cb1769 0x5960b2872b1796 0x145a367c94f1091 0x10ac3b7451786f2))) (q (q (w 0x2ed65ac8846929f 0x176e2ed83d91099 0xbe2455c5bf1155 0x2a4c4e142f98ef6) (w 0x259c59e84aa8ef7 0x270e37786ed0bba 0x235a59ec209029d 0x4941294c118106)) (q (w 0xb4c29c832f15ee 0x304c28c8a609827 0x1ef44eb823b0d0a 0xb4c55c81e30a72) (w 0x78e475870703d6 0x2c340f487bd1821 0xf243578a7693af 0xe7c52346af9116)))) (q (q (q (w 0xa7c357838713ee 0x7045308ab10476 0x794357c2d303d6 0x1f6c55c81e313ae) (w 0x23ac3838bff05a6 0xbec54987cd0f5e 0x78e12582fb0fa6 0xe6e1e6839b0795)) (q (w 0xf2a4ebc1e30039 0x24c4094c118102 0x24e49e880f101a 0x150c518c18f1461) (w 0xcd44ce4a47948e 0x100c467499d810a 0xf545224c158636 0x306606b8616982f))) (q (q (w 0x2b4a60dc0850039 0x2dd44814ad389be 0xd7616e835c983b 0x29bc55ccab911d5) (w 0x286650c81e294df 0x2f2a58bcb171279 0x16e44de4bcb81b6 0x307e24b81a4937b)) (q (w 0x2f625f1c5c317c5 0x2a4c5d74bd98b72 0x2f962e18be4975f 0x2412220c5c30881) (w 0x2a4c36b490585a2 0x2e062e08b808daf 0x30520edc1db10d1 0x137428043218642))))) (q (q (q (q (w 0x29de49a8a768a03 0x248a17ac2f51809 0x291c2a045bb8b76 0x16de2db8b5e8a83) (w 0x2fda491c5b91389 0xc6c1fa49c585f6 0x24e475809287eb 0x2c4a2e3c5c71341)) (q (w 0x16fc46e4a4782ee 0x18164fc860491bb 0xb24fcc1c117d9 0x16fc4e1402d8b82) (w 0xfde54983f68b7f 0xc1617e893d0609 0x2eb22e0c5bd161d 0x2e5c59c45b58b6a))) (q (q (w 0x170e2e18b5a9387 0x4fa1fac31d07e9 0x9ec0034897912e 0x4645c14b0f84fa) (w 0x248649087629627 0x263e3d8816b131d 0x2bbe169893515dd 0x273646089cd12d1)) (q (w 0x51e5a381470e55 0x23ac48886b30e0d 0x2d1e57b86d49673 0x14cc5608b330aad) (w 0x2ae45df4533934a 0x1ca406687d48aaf 0x9b406686b89583 0x2012599c72b10a2)))) (q (q (q (w 0x21043ea8b5b85e6 0x1f5c599876e96bf 0x47402581349667 0x774098411d8242) (w 0x1c9e49d872683bb 0x2ff25c1c26d1179 0x2ac400e4b978212 0x55c1eb89ec975b)) (q (w 0x2fb623c85b6977f 0x2134428889307f1 0x2df440a43f99276 0x2486490877c96fb) (w 0x21f25fbcc070f99 0x2ff63f0881104d2 0x282a1fbc47b07ed 0x9b445645338a66))) (q (q (w 0x1df438e87790df2 0x22b63b787750ec6 0x20c442885c310f9 0xeec25683d8980b) (w 0x2dbe06a8b6e87b3 0x2682603c8a91725 0x23ac49e8803164e 0x30860f886e2982b)) (q (w 0x4c2611c0d50169 0x2ee40f4411d823a 0x153c1ea8b549773 0x1ec40a44c258aa6) (w 0x8bc2bb4c27829e 0x144c56985188aef 0x1114138827695a7 0x65c5e24271887a)))))) (q (q (q (q (q (w 0x13045a084be84ef 0x20441ea8802887b 0x2d061ea87fa888b 0x2b625e2c1f102cd) (w 0x30a626084c507a6 0x30ae0f681f313b1 0x22a2616c1f702c9 0x62c6154c2f893e)) (q (w 0x30ce0fb89029863 0x7ec1c9c6850725 0x1dba61ac28111ce 0xbfc3cf86bb0976) (w 0x188c07480c904b2 0x1bac37680311256 0x88411a87630c7a 0x24f41258145041a))) (q (q (w 0x1dd217fc0c10ece 0x1bac043850b129a 0xa740d887770496 0x24f43bc8a7105fe) (w 0x30d43bb877f03ee 0x30cc61882d90c2a 0xbfe61581fb185a 0x159c21b89211179)) (q (w 0x24f4125824901e6 0x9260c78a730efa 0x248407480c90d71 0x92410682350ec6) (w 0xb64060893d0496 0x3a401486868493 0x239c3de8a270c7a 0x7ec04682490502)))) (q (q (q (w 0xb6430a81f70ee6 0x30cc17f8c2b0182 0x2360a28c2d1862 0x204440688b11029) (w 0x15e42d14249927a 0x3c411f80ea85b3 0xbfe49f8ac2847f 0x142225dcb1f0fa9)) (q (w 0x203c1b086ef0c56 0x275a30ac93d100a 0x22cc2724687875a 0x1c6c13687409163) (w 0xe341cb85089167 0x69c0d184e6927f 0x1b762dc86dc929b 0x275e3fc84cb0fed))) (q (q (w 0xc8a513ca5d0fbd 0x1fa21a8ca4106a2 0x96c52ec06b1616 0x237c31384cd11f2) (w 0x23ac49e85b311d6 0x1f3c0668bcb0dbe 0xfc08548f98e4a 0x26412d85c50032)) (q (w 0x17dc31384cd027a 0x26f42c486d311be 0xf3c47f88170ad2 0x2004475893d098a) (w 0x3345e584430f1a 0x96c2e28a5c8133 0x23ac46f8627099a 0x1cfc4f54589819a))))) (q (q (q (q (w 0x23a41bd8a910e06 0x13b404c8811088a 0x13042c583cf08e6 0x162434686d3098a) (w 0x110c49e88f9100a 0x2f2c36f87cf102a 0xd0c20c40998e4a 0x23ac04c801c8b13)) (q (w 0x35406b878e8133 0x14c450f8a0a8da7 0xf5c0b188c08f1f 0x212c36788d482c7) (w 0xb043a948d5909a 0x24945a348e990e6 0xeb40f18c1a91f3 0xdfe1bf84ce924b))) (q (q (w 0x133e00180831711 0x16a343c0810d0d 0x26d41b9805f00a2 0x62c477405b80f6) (w 0x1ee267801c80bf 0x14d21b9c64f15fd 0x14d613782730b06 0x1a0425f854b0b69)) (q (w 0xad43a144bf916e 0x8bc3a285d70cf6 0x2aac2a5859911b2 0x97c2a4873b0e9e) (w 0x8a457f467b834e 0x154428e852b0ab2 0x13e456c8ad50cf6 0x1d3c4688585034e)))) (q (q (q (w 0x120c2b487470e76 0x1b6436586b11166 0x16f43768967116e 0x19ee56f87408453) (w 0x12dc56c85510a56 0x22dc3588229087e 0x16f43a3873b0e9e 0x1d0c15a867a8453)) (q (w 0x1d4a2a8c73b0e9e 0x8a445b86cb1592 0x1d343ac85690b7a 0x15641158afe8453) (w 0x16f42c38ac909f6 0xb1a33dc52b0ad2 0x14d411785510502 0x194c327863b0cf6))) (q (q (w 0x1ac44b3852b0a52 0x22dc37685b10b6a 0x16f43a3873b0e9e 0x22dc36585690b6e) (w 0x1d642de8439087e 0x2fa163c2290e9a 0x8a416388b7097e 0x1d642b485bd0e9a)) (q (w 0x7040ed8546817f 0xb7c171800c83b7 0x27c417b8bfe8453 0x7040fc8392858f) (w 0x5ec55b879c85ef 0x16e45fd439382ee 0x154651587e28a53 0x16e6168898f0535))))))) (q (q (q (q (q (q (w 0x25422dec11513dd 0x126c3d944b18962 0x239404f845e8c77 0x19ee37886770206) (w 0x29a44db8c131391 0x9447047478382 0xf5460040258052 0x21be43785529167)) (q (w 0x204c4e581f91309 0x1644b548ef8f8e 0x2ec421d4059879a 0x2364134895892a3) (w 0x1f8e17987e2930b 0x21bc43d49b58e2a 0x22044da881303f2 0x154445b86b10f8e))) (q (q (w 0x1f8c4404551962e 0x15462a888ef0e2a 0x75c0c582cd0415 0xcd404283cc8317) (w 0xa1435c420b86f6 0xbf449e88e512b2 0x15462a8884e8e2b 0x14f618c853d0a01)) (q (w 0x11bc3e3c3591315 0x1f8e5ba849b07f6 0x2eca15bc2b70b61 0x98c3af48138ad2) (w 0x213e5f98a5884c7 0x1c9449e86df12b1 0x21ee2658b9090df 0x220623a84771261)))) (q (q (q (w 0x85c60789fb12f5 0x2c9409b86b891df 0x1a044e94137842e 0x1c43e949b58d62) (w 0x1c441849cb8dfe 0x24d435749d38e2e 0x55c42846af85a6 0x304a4f5c77d0e2e)) (q (w 0x91425145118a22 0x168c5fa839d0476 0x916169851113ee 0x3bc39e80230075) (w 0x138458d4023886a 0xe76265855081df 0x128e15782130519 0x16bc00e81f91275))) (q (q (w 0x7944454511927a 0x2f722d7c96106f6 0x6c40e08877073a 0xd641d681e310e2) (w 0x144419a8085079a 0x119c17b896a873b 0xa744af84351326 0xc0fc81f7059e)) (q (w 0xa404281a9079a 0x2e6a167c335161a 0x302421a863f1152 0x45423388b70efa) (w 0xc1d681e312d6 0x219419a83cd0736 0xbde2888815010a 0x146c2aa892f10f9))))) (q (q (q (q (w 0x1a1416782f710d2 0x78c1ce8b0d0052 0x2141e583cf075a 0x482167c511066a) (w 0x21400280030d7e 0x16a444142f7866a 0x158428d85910ace 0x1bbc4b3862b0a12)) (q (w 0x2c9428882a50dda 0x1f942a882170996 0x78c4388877070e 0xf341ac80f5075a) (w 0x14443fe8335010a 0x682167c2cf05ee 0x177c09f82f780d6 0xeb40f180f50de2))) (q (q (w 0xe1e288877d000a 0xe1c3ac814d10a1 0x19fa1c3c10d0efa 0x1ef2167c4cf059e) (w 0x5541d681e3179e 0x21941c38a5f102a 0x1df431b80850cfe 0x14440d480810e2e)) (q (w 0x75e0eb8ab48737 0xe6c1c387bd0cd6 0x19ac0eb82a0870f 0xe1c16741d78736) (w 0x2a0c42041d783ae 0x1182167c51110ee 0x21841c3c2a1000a 0x21ec5cf887c8737)))) (q (q (q (w 0x1444377862b10ca 0x11cc4d5877c873b 0x220c16e85a10eb2 0xd84284851b073a) (w 0xe1c33f82211062 0x18ac37886770736 0x132c2b085670dde 0x1bb44b3855110e2)) (q (w 0xe76288820d03ae 0x21dc1ce89711081 0x75c1c3867f0166 0x167c2ce8882873b) (w 0x21a428d8b8508e6 0x22dc36c839d0f02 0xe1c33f868503ae 0x28ac288839b054a))) (q (q (w 0x28ba1c3c9170fca 0x18ac28486fb0b1e 0x14441b085950dde 0xe1e1c382a28737) (w 0x144444182c11285 0x7cc0778362873b 0x140c1ce829d03da 0x302447588150eb2)) (q (w 0x1efa1b1c5490efa 0xbd44418b4704a6 0x21dc14e81ed03e6 0x20543ac886506c6) (w 0x20540e08bcf0efa 0x14443be8c0911d6 0x94c0fd887c84a7 0x7041c3425383ee)))))) (q (q (q (q (q (w 0x20540aa8bf885eb 0xbd407a851103f2 0x45412289c886c7 0x29a43c081db00be) (w 0xa540e08685136e 0xbd43f282fb06c6 0x7040eb87170efa 0x1ac057867f00fa)) (q (w 0x225a057c2f5009e 0x2754122c81502aa 0x1ac3be80890316 0x13c07a81d710ca) (w 0x2bc14e82a505ea 0x22628887170382 0x1f433f810d04a5 0x22617a804f0112))) (q (q (w 0x7e4122418b83f6 0x1ac044818b0e2e 0x2bc14e82a501ea 0x144417a877d0382) (w 0x704057829d140a 0x2be51587e48113 0x45c004840712e1 0x1e433f418b8112)) (q (w 0x28544f1424580fa 0x11cc33285df094e 0xf5c4f686ef0de2 0x1df4057806b10a2) (w 0x9144f587171062 0x21420c5c5110316 0x2bc03582cf07ae 0x9160c580891062)))) (q (q (q (w 0x7ec43e83d510a1 0x20c4057806b059e 0x91438b80890316 0x2240f281d68113) (w 0x203c40988108113 0x9ac509418b902e 0x94e28886f0848b 0x12ba167c5111799)) (q (w 0x2abc43a42f58a22 0xd8e324881085f7 0x25a21cec079137d 0x14442218b830b5a) (w 0x12be54a877c88c3 0x1302262c5110989 0x14442c544c18a22 0x16162888584899f))) (q (q (w 0x15322c3c5110b0d 0x14442cb454d8a22 0x153e288854e8b17 0x130a2c7c5110b31) (w 0x144418144c38a22 0x154e28885528607 0x25722c8c5111215 0x14444c845978a22)) (q (w 0x167628889688b33 0x24522d4c5110d71 0x144445b45ad8a22 0x192628888bc8c6f) (w 0x1bb22d9c5110b65 0x1444375467f8a22 0x1bae28886ee8d73 0x249a376c5110df5))))) (q (q (q (q (w 0x144447246ef8a22 0x1bee2888aec8de3 0x2332430c5111181 0x1444517488b8a22) (w 0x1a5e2888696912f 0x22ea45bc51113d9 0x14444a148bb8a22 0x23062888afa917b)) (q (w 0x180a338c5110ce1 0x14442cd46038a22 0x23362888a0c8b37 0x1872037c51100dd) (w 0x14445a4461d8a22 0x242e2888b3a91cb 0x292a48ac5111649 0x144429649278a22))) (q (q (w 0x1dee288877a8a5b 0x22fa497c5111735 0x14444ef48bf8a22 0x24f628889a09277) (w 0x303a306c5110c19 0x144414749438a22 0x1b5e28886d6851f 0x2f7229fc5110a7d)) (q (w 0x1444489495d8a22 0xfde28883f69227 0x25ea4afc5111399 0x144421e49618a22) (w 0x25662888958887b 0x2cca4b4c5111469 0x144417c497b8a22 0x26462888c2885f3)))) (q (q (q (w 0xd5a4d0c5111849 0x144437943578a22 0x12fe28884be8de7 0x58a4dfc511177d) (w 0x144433d41638a22 0x261628889848cf7 0x23ba427c511109d 0x144409b48ef8a22)) (q (w 0x144628889b4826f 0x20124dacb110e05 0x214a453c80d114e 0x16543f349cd969e) (w 0x235651d88d48b2b 0x243a4efc1f91391 0x15a42c3490f84d2 0x7cc0f6800a93d7))) (q (q (w 0x200c1eb88b693db 0x27ee278893c93df 0x281637584cb15c5 0x28360f1882b105a) (w 0x18ac4898a030a15 0x222c3fb49138dd6 0x4840994a038ff2 0x13bc53d4a138f6e)) (q (w 0x287e239859c942b 0x28be3e782170125 0x1fec3f885c30fd9 0x1f842e187d2946b) (w 0x296610b85a89497 0x1f0617388fb0f81 0x167220fc41f0869 0x10dc23987d70f46))))))))) (q (q (q (q (q (q (q (q (w 0x287a47dc74117fe 0x1bfa52ec7d7086e 0x57c39087cf069a 0x29740a2815d02c2) (w 0x248a0afc58d0fae 0x9e43eb834d82ba 0xb143658585034e 0x16c431b822f0582)) (q (w 0x57c3f38a6b12ae 0x11cc3c287d90fca 0x5c20afc741086e 0x27c449988eb03ee) (w 0x26ac3ef42c582be 0x125c1d487d50496 0x1c1c16288a91266 0x19cc0f187410fb6))) (q (q (w 0x11cc3eb84c10d02 0x57c4f88145086e 0xb4c0f88ac4858b 0x228c3ee43a991d6) (w 0x2ce44fb85670a36 0xb143838a6f11d6 0x10dc54987cd0fca 0x1f7c50287dc858b)) (q (w 0x146c4d688f10362 0x1ace35989f7132a 0x123c246864f0aed 0x69c4b4881309f2) (w 0x12340fc87e0891b 0x1f443c287d90fbe 0x1eec14e448d8fce 0x13242b081f1041a)))) (q (q (q (w 0x12340e081f903b6 0x1b2c36c89670b0a 0x29ac4ab86370cfe 0x1d0421b86b30fce) (w 0x12363f282c502be 0x1d0421b89230fad 0x2e1446b448f858a 0xf3c3ea891d133a)) (q (w 0x170c430847b0fa6 0x1f5c3f084370b3a 0x57c3ed88a9034a 0x52c24787e7058a) (w 0x12343e787410ec6 0x15dc278802c8aef 0x1f3c0a5848f0fce 0x1d0421b87e5091a))) (q (q (w 0x743b182c502be 0x2cb43e6414b858a 0x57e3eb814b0e82 0xeba185c3190615) (w 0x6cc2b683690ebe 0x28145008509036a 0x1a543c287dd144e 0x1bac315867f12ce)) (q (w 0x24c432d83170cda 0xda628187d10fb2 0x21821d7c5c30fc1 0x123619c843706d2) (w 0x1f7c10a89491495 0xf3c3ed834b091a 0xd2e3ea843710c2 0x1f6c52082151495))))) (q (q (q (q (w 0x8140ef448d886e 0x1a9417086a1091a 0xd2c19184250b4a 0x1f54512851b0616) (w 0x11cc23d8489090a 0x1f941a6859d0fce 0x1f3416284370fb6 0x36c0af87cf0296)) (q (w 0x5763a087d702ba 0x13020afc48b056d 0x10dc23988fb028a 0x1f3437d86810fae) (w 0x1e8c26042b78296 0x21841ef83688697 0x146c29b87df0f46 0x1f5460f87e1144a))) (q (q (w 0xadc1a5847b090a 0x1bec340815f0fce 0x1c84454838b0fca 0x52c3e687d702ba) (w 0xb143a084370fb6 0x57611c829e8297 0x45409880a9018a 0x255a054c41d0296)) (q (w 0xade21b87e50dbe 0x2a416e82d10fce 0x287c0a58bff150e 0x1f5c21b872102a6) (w 0x56445e40a997fe 0x4cc15282d10f9e 0x112c24c8a550742 0x2ffc3eb87db1152)))) (q (q (q (w 0x2a6054814b022a 0x4d43f380e705c9 0x1f5c0a5847308f2 0xb160fe89048267) (w 0xb1453584bf0b09 0x19c10487e10266 0x55c3e786ff05a2 0x1f5c0a5843702b2)) (q (w 0x252099c7e517fe 0x1edc09a87b901ca 0x2da43e986ff00ce 0x10b40d287e117ca) (w 0x16743f383cf08e6 0x1b2c09986c91516 0x1f941298637121a 0x52c21b87db1152))) (q (q (w 0x1f543b18bff0fae 0x31412385a481cb 0xb743db8135084e 0x49c0ae40c58296) (w 0x1fc3e9412785ba 0x4fc06585c900e6 0x49c09880f50de2 0x1e143c188d70022)) (q (w 0x31402e82dd0fa2 0x2a2c1e785b311be 0x1c840a984370fca 0x460a587d717fe) (w 0x161400883411101 0x1b2c2d28567132a 0x1f643f28a8b0c6e 0x1f545ff84370fa2)))))) (q (q (q (q (q (w 0x1f5c39081530152 0x1674239814b05ba 0x2ffc3908153086e 0x63c53640118fae) (w 0x29742d28995048e 0x52c16e80110616 0x1f5c5ff872102a6 0x3943908153163a)) (q (w 0x1f5c21b80a90faa 0x1f9a008c76317fe 0x1fe15282e70c5e 0x69c15a82b104f1) (w 0x29ac4ab85b10b0a 0x1f9421b87850fb2 0x2a461787e68153 0x1b2c0a981590e42))) (q (q (w 0x1f6c23986370b3a 0x2ffc3eb814b086e 0x31600887cd0ec6 0x1f9c18680e70f81) (w 0x55c39080a90dfe 0x10dc2ce807f02a6 0x1b2c3f287d70296 0x1f3c5ff86370db2)) (q (w 0x97c263864880ff 0x2a621b82e7061a 0x13e4295821306e5 0x1f842ac88d11026) (w 0xa9416f858f1546 0x1f443c287d9061a 0x161412f81a717fe 0x29ac4ab84870906)))) (q (q (q (w 0x1f3c03f80a90fce 0x1f943eb814b086e 0x259c31b86d90d96 0x1f7203fcbff0cfe) (w 0x15fc21b87e111a2 0x2de418240cb8fca 0x22a2072c3df0ca6 0x1f9c07287e10a7a)) (q (w 0x9bc139856b0ad2 0x1f6426785850dbe 0x1f343ed87d10f0a 0xbf4365863f0fca) (w 0x22bc2ce8395079e 0x56431b8681086e 0x24f2072c7d70ec6 0x23fc51340e78afe))) (q (q (w 0x2b6420787e7112e 0x1e143ec85d70ca6 0x1642093c7d70fa2 0x9cc06581270552) (w 0xd04073864904de 0xf3c1ca80e509da 0x1fc0ac88af0b3a 0x1f9431b863f0d02)) (q (w 0x1d8c5ff87d7086e 0x1fe06280110f9a 0x31637f86fd0fad 0x312065c23d04fd) (w 0x24ac2c740c58d32 0x7fc4a340e58c82 0x49e126856081cf 0x4ce0ff820102cd))))) (q (q (q (q (w 0x15ca0aec9871205 0x175c362869d09fe 0x63e13082650c0e 0x17740d3c47306ad) (w 0x212211ec6eb116e 0xbe43b1424d96ee 0x59a162c7cd0faa 0xe460342e5984e)) (q (w 0x5140b38bb50286 0x321a5c49f02ca 0xd361aa827b04fa 0x2e409680ab126a) (w 0x4cc104814f00d2 0x51424f834b05ce 0x5343a840ab8012 0x572104c8470ee6))) (q (q (w 0x9f400540ab8156 0x7dc00e434b84f6 0x246c0ab800e86d3 0x3c1028006801f) (w 0xda4034812d0182 0x2ac55c81450242 0x2414173849f0936 0x1a6099858d02ba)) (q (w 0x514034834b0619 0x1a6099815d05ce 0x2cf2055cb990039 0x2ae45e3406980d2) (w 0x1a4099c1670243 0x1a454d813280d3 0xb9c49a406982ba 0x574034884716b2)))) (q (q (q (w 0x5760f889d880d3 0x1d840fb82e5152d 0x5943c380aa86d3 0x594055c369028a) (w 0xdce1708a5286d3 0x1f9453585450b09 0x19fc450858d086e 0x3141e788608717)) (q (w 0x2bf21d0c7d7086e 0x296c35a81c1024a 0x24cc47581f71396 0x78c1d68bff0ec6) (w 0x198c54987cd05ba 0x1f841ea8be50d02 0x52c06284371572 0x1f542ca81e30fae))) (q (q (w 0x1f4c10a831e824b 0x1bfc1f183d70fc2 0x52c3ed80a902da 0x167423983a110c2) (w 0x49436487e70fca 0x31421b87d50fae 0x1f3c454892e8153 0x49431b863f0152)) (q (w 0x19e2054c7db018a 0x1b7c2cc852d0682 0x48c3e887d9056e 0xe5433f88a10296) (w 0x10dc3eb859d10c2 0x225a092c7e5018a 0xe2c33c8417081e 0x1f843e98351144e))))))) (q (q (q (q (q (q (w 0x1bfc1f183d707c2 0x22a403f812502da 0x48c3ed87d10fb2 0xe84054844f0296) (w 0x1f5c2ce8861072a 0x1502092c0c5086e 0x24cc24d8a2515ae 0x1f340a58ab90e0e)) (q (w 0x2a605481251526 0xc2c0a5816900fd 0x5ac185407f8152 0x2a40a58bff11d6) (w 0xade18580a8824b 0x2e043f38b190609 0x1f4c3f087e507ce 0x18fc1eb83e307c2))) (q (q (w 0x10dc2ce863710c2 0x3143e887850fb2 0x2a418c87d70fb6 0x1f3c0b486ff024a) (w 0x52e0a582b702d6 0xf5c3f081fb0dfd 0x460a5801082d3 0x31443085c302d1)) (q (w 0x25743ef414b886e 0xa4422f84930aba 0x10402186ff0fa6 0x18b4084806d00e6) (w 0xbe403586b90cea 0x10bc1e34169818a 0x1ebc0a587d306de 0x31443083cf0152)))) (q (q (q (w 0x52e3eb8437024a 0xf3c03f83c91395 0x1d8c17c806b10c2 0x52c3ea80110f9a) (w 0x31421b81250fae 0x2f9c33d85c8856f 0x1fc15b86ff06b2 0x1dec0b48475002e)) (q (w 0x21840a587d505f2 0x1d8c00887cd0b3a 0x1f443c287d9086e 0x49405487d7018a) (w 0x8e405382248023 0x88a03fc29f0262 0xebc3eb40a9846e 0x19fa092c0c50fa6))) (q (q (w 0xcc074414b92ce 0x5a658188508067 0x1f6a15bc2690605 0xc34405430b9456) (w 0x1dca18fc25f04d2 0x1d44152891501f6 0x137c27085a305ce 0xd463fa85510fb6)) (q (w 0x283c1528bb51179 0x6440c98351031a 0xd4626f84e10b46 0x5841528b2912b1) (w 0x13842d182dd0ea2 0x2bbc507884709be 0x6440c9818d06a2 0xd4628e8a0482c3))))) (q (q (q (q (w 0x18bc36e822f0489 0x24ac25b843915f2 0x19fc35c88d11142 0x1eb440d87970caa) (w 0x64c0c8818d02c2 0x137442f83df10ca 0x19442a88847079e 0x1f6c0c98191031a)) (q (w 0xb4418f8586848b 0x23bc1db87f509c6 0xdec1ac81b11052 0x132c42d8ad30a2a) (w 0x1cb4336816b1402 0x1d4421f8443062e 0x121c45089670cca 0x300443084730906))) (q (q (w 0x1954528867f0dd6 0x206c26f84d109b6 0x14a441c87db10ca 0x19440b087ad108e) (w 0x64c0c68191048a 0x13dc2c3438b8aa2 0x1f6c59489850743 0x121c450843f0ca6)) (q (w 0x294433f88610906 0x1e5c26886510caa 0x5843d688471036 0x6341c58a0f10ca) (w 0x91612281910326 0x64c18f8af91559 0x16140e68262863f 0x12e441c88ef026e)))) (q (q (q (w 0x1fd42398483090e 0xb44317879b0b1e 0x1e5c386831f054a 0x19440a287ad1036) (w 0x1cb45da86b91256 0x1f6c33f88a10c66 0x154432a884710ca 0x6340c8819302c2)) (q (w 0x9141048773048a 0x2dc448d41378616 0x13402b812e82c3 0x3e007863c809b) (w 0x15e3b281530e45 0x63621585b70efd 0x240a02cc05903d1 0x1ea026c145009a))) (q (q (w 0x2b9203dc3ad03c6 0x6461f188950d12 0x44448887b11759 0x3082027c137009e) (w 0xb7c171800b05a2 0x22a4031816b025a 0x364070804f026e 0x4dc226404f8006)) (q (w 0x38c0d689a700c7 0xd2a070c00301b2 0x5ac07080f300c2 0x4dc027800301b2) (w 0x386163801c80c3 0x382071c16b03d6 0x5ac071800b03e2 0xc06c80610182)))))) (q (q (q (q (q (w 0x6b40794061826e 0xb8c03181290696 0x269a031c13702d6 0x1b8c09b81eb0696) (w 0x13c030811100c6 0xc8a027c00301b2 0x4dc4544061826e 0x36609b892880c7)) (q (w 0x254a070c1370c41 0x4dc00640e3826e 0x2e09b800a801b 0x852003c137000d) (w 0x4dc4444129826e 0x6b609b8a108327 0x271a0a1c1370285 0x4dc36a4209826e))) (q (q (w 0x91609b8974842b 0x2752131c137119d 0x4dc25942c7826e 0xc7e09b8ab08617) (w 0x2952191c1370db5 0x4dc5b6438b826e 0xf5e09b8976875f 0x5f21f0c13707e1)) (q (w 0x4dc211417d826e 0x74609b81d087cf 0x236a1aac13706a9 0x4dc4fc43f1826e) (w 0x105e09b898e881f 0x2e7a20ec137161d 0x4dc5544423826e 0x109e09b8532884b)))) (q (q (q (w 0x8a2217c1370b71 0x4dc2584229826e 0x123609b89ec889b 0x301a032c13700c9) (w 0x4dc1a6448f826e 0x4de09b834a869b 0x7ac18681f106e5 0xdce0f58a528697)) (q (w 0x1f5c2a889df0f29 0x127e53e88488927 0x124c57a8851109a 0x9ec31b897b0d62) (w 0x6ac1b987d71456 0x18dc358849e84f7 0x2bd442887d71456 0x7e4426827b0696))) (q (q (w 0x2bd453e885084f7 0x213431b86b11092 0x28540938af88697 0x154442885670d9e) (w 0x1a544b3834b14c2 0x7ac184867f1142 0x213413d87d71456 0x49e424884b03f2)) (q (w 0x209c385807107b1 0x162406f427b83ee 0x5721a5c39501ba 0x15820aec1eb0f62) (w 0x13244cb820d0296 0x239c0ed8551053a 0x92c3bf879f0eee 0x52e3b282cd0ef2))))) (q (q (q (q (w 0x52c17286370a21 0x1de446389d90df2 0x7e40f881f703d6 0x52e3b787650496) (w 0x2002125c2511279 0x9a45ea42e583f2 0x24f40aa876886e7 0x7e40fd88010e0a)) (q (w 0x9a441141558f6a 0x28ac3da815505ca 0xb964ed882282ab 0xf6618a830f103a) (w 0xf661ec86950cfd 0xc3c33f869505c9 0x78c0aa8821062a 0xf62172c81d075a))) (q (q (w 0x1fac0aa88211526 0x152c470881e87b3 0xefc1db819700d6 0x199431584e509d6) (w 0xc3c33f86eb0d2a 0x20743da83150622 0xb9440c81551042 0x2d920aaca2b07b2)) (q (w 0x5543e842e58556 0xc3e3228bd482ab 0xc460398107027d 0x257218ac2d515b9) (w 0xefe28188eb11fa 0x1cac3b780cd0de1 0xc941fd843487b3 0x2f52249c4e50aca)))) (q (q (q (w 0x7224fc13f111e 0xf4426144b183b6 0xf3421880e08967 0x100c12240e186f6) (w 0x2bdc112443180c2 0x28dc335817c897f 0x2ea263c1c1176e 0x2d7443f40bb880a)) (q (w 0x1a0426286c90b3a 0x241c2c544d18c6e 0x2fb226dc47917b2 0x201440b880f0ad2) (w 0x56c36b44dd902a 0x3444a6825882b7 0x14240e686ad0c26 0x132c2ad845712ba))) (q (q (w 0x1a5431186b9010e 0x55408181070cfe 0x139419d858489bf 0xfec01144e189ea) (w 0x1ba406b855f09c7 0x91c08b817f02e2 0x14e4589835d0a22 0x3bc37f89e5126e)) (q (w 0x29840fb81f10ace 0x29bc4f8814503d6 0x1a143a38a270022 0x1c1c5158ab905a6) (w 0x9041d441719266 0x2ae45e181bb14c2 0x1f5a120c70705a6 0x1a143a3824102e2)))))))) (q (q (q (q (q (q (q (w 0x2ae43838a2b05a6 0x2ada0b8c9111266 0x154c0d886b112c6 0x7ac09d8a61135a) (w 0x1d1c2778a9f144e 0x2ae40f18685158e 0x28ac537870705a6 0x2bc0b886391432)) (q (w 0x2be2a889111266 0x23aa0b8c78f1435 0x78e00e80af815e 0x16ca120c0af04a5) (w 0x2bc31b4247815e 0x13b605788608753 0xf4c1888af31101 0x94c430859d0bbe))) (q (q (w 0x213a278c0af02aa 0x2bc25b88810676 0x115425344b782aa 0x2bc1298667137e) (w 0x5c60b8842689f3 0x2bc12c85fd0279 0x13fe0578bd4884f 0x2042299c0af1819)) (q (w 0x534426453d83ee 0x21f22a2c7570ef2 0x17440cc825704d6 0x2ebc06880410b92) (w 0xacc15785450de2 0x22ec4a185df0c46 0x25c10b82530cfe 0x1de407a885d0f42)))) (q (q (q (w 0x43c3ab81170ff6 0x2bc0aa87e110da 0x226445540978aa2 0x16a2157c87d109a) (w 0x2ff45144577815e 0x10f4426457f815e 0x1de221ec43700c6 0xcdc39e8733019a)) (q (w 0x2ff412c843d086a 0xbf44aa846d08e6 0x1f8404b882f000a 0x176c261443d815e) (w 0xc340a281f7109a 0x204404b846d08e6 0x19fc3408623087a 0x8d400e80af0c6e))) (q (q (w 0x29c10680a90446 0x2cc0028009015a 0x168c255430d815e 0xd64284851b0152) (w 0x132c315897d08e2 0x83443686eb0d72 0xc345eb88750aa2 0x2a605780b3012e)) (q (w 0xc360f581f11655 0x10f6054822103c6 0x1ccc1aa812b02e5 0x6ac0358081160e) (w 0x20443f089b70352 0x38a095cb2b0ef2 0x1d5c0d682af0662 0x25c4aa8551121e))))) (q (q (q (q (w 0x2bc13485d908e6 0xcc60ac884c855f 0x2aec15745898ef2 0xa4c2d1887d10fe) (w 0x1764053820d0256 0x2f5c2a082210fc2 0x2b404b858912aa 0x10f440880050012)) (q (w 0x2a436080b30152 0x24f2053c0af003a 0x2e8443e40ad815e 0xcbc1c28a4c8257) (w 0x1a1409588110962 0x24053897108e2 0x2bc05480970166 0x2bc31686b88167))) (q (q (w 0xabe05786b88257 0x97400c83310b2d 0x1744575867f0c46 0x21743d0826504c2) (w 0x2bc3fd88110ef2 0x6cc10b8a5902aa 0x2bc3fd8bd710ea 0x324095828d0516)) (q (w 0x20441568551042e 0x25c2038b7510fe 0x5442dd412b8ff6 0x8ec1114151819a) (w 0x99c0a840a98152 0x4ac05a80b90e66 0x1de43fd85511022 0x101c5ba887f0152)))) (q (q (q (w 0x2f4186412b812e 0x2a42038097016a 0x21f2054c1e30256 0x8a205ac73304da) (w 0x97c05a89a703e2 0x32452c812b03c6 0x2bc3fd85510152 0x6c417b8bae8153)) (q (w 0x2bc12986ef0bbe 0x26e43ab87fb042e 0x143bc80a90a8a 0x2a63f081e30aa2) (w 0x20442bd80b30b79 0x16245ba8495062a 0x101c2ec80970a8a 0x7c407740b58152))) (q (q (w 0x21f205ec1eb014e 0x176415284730b62 0x24dc43f8551080e 0x2a404b80bd053e) (w 0x2d44ac40bd815e 0x2ff405780bd1022 0x2a404b829f054a 0x88423140b5817a)) (q (w 0x2a42ec80b5014e 0x29e057801d080e 0x2a65c284290d6d 0x2400e853b12e1) (w 0x101c0578097014e 0x7405480b2803b 0x25e2658874803b 0x2ada054c0af0de1)))))) (q (q (q (q (q (w 0xf92059c3611442 0x2bcc334831100da 0x2bc23a88810c96 0x2bc18240b582aa) (w 0x3be057813c817b 0x4fa095c0af0281 0x2bc12c413d815e 0x506057825a827f)) (q (w 0x23ca0a8c0af0605 0x2bc12e4223815e 0x8ee05785968453 0x1672129c0af1289) (w 0x2bc4c44259815e 0x976057895684b7 0x1b32130c0af0d91 0x2bc3734265815e))) (q (q (w 0xbde057867e84cf 0x1bb2181c0af0dd5 0x5542e74305815e 0x60aa8000861b) (w 0x175218ac1550ba5 0x55433c433182aa 0x10a60aa864a87cb 0x193a18bc155062d)) (q (w 0x554498443d82aa 0x12560aa865288c7 0x1722258c1550c11 0x5542e6453b82aa) (w 0x15ee05789e28a8b 0x17ea2acc1550ab1 0x2bc2f5458982aa 0x15c60aa85708b23)))) (q (q (q (w 0x1ab22cac0af0f85 0x5543af459782aa 0x168e057888a8b3b 0x22da2d4c0af112d) (w 0x55407b45b3815e 0x16e605788d081ef 0x16c22ddc15515a9 0x55456c45b1815e)) (q (w 0x17360578a8a8b93 0x1e7a2e7c0af14a1 0x2bc45e45d3815e 0xfce0aa83f28bab) (w 0x2baa2ecc15515e5 0x2bc17a45dd82aa 0x17ae057867085eb 0x2c52252c0af0949))) (q (q (w 0x55408545fb82aa 0x166e0aa859a8217 0x17e22fec0af1199 0x55458445f982aa) (w 0x181605786048c0f 0x16da2e0c0af0b81 0x2bc29645b7815e 0x182605789228a5b)) (q (w 0x171a2e1c0af0b85 0x2bc01645c7815e 0x188605789a8805b 0x1d2a316c0af117d) (w 0x2bc5d54637815e 0x10ee0aa843a8c73 0x291a180c1550601 0x55420c464982aa))))) (q (q (q (q (w 0x192e05788908833 0xa3a2ffc0af0bfd 0x554107428f82aa 0x5544e2420f815e) (w 0x16d605785b48c9f 0xc1a328c0af1701 0x111a183c155015e 0x2bc29f444782aa)) (q (w 0x194e057895c8a7f 0x30021fbc15507ed 0x5545314655815e 0x198e057895e8cb7) (w 0x16fa334c0af12c1 0x2bc60245bf815e 0x19d605787268ce3 0x9c233cc0af12b1))) (q (q (w 0x2bc30a427182aa 0xbe605782f88c2b 0x9da33fc1551321 0x2bc3794277815e) (w 0x1a7605789be8d13 0x2fa29ac1550a69 0x2bc0b140bf815e 0x19ee057867a82c7)) (q (w 0xb3a352c0af1165 0x55458c42cf815e 0x1ace0aa88808d5b 0x21ba35bc15512a1) (w 0x2bc38a46b9815e 0x1b1605788ee8d83 0x2e8a364c0af109d 0x2bc0c546cd815e)))) (q (q (q (w 0x1b5605788128317 0x2612230c0af08c1 0x2bc4fd46d7815e 0x57e057815e8db7) (w 0x27ba15bc0af056d 0x2bc1a846dd815e 0x636057818c86a3 0x2962162c0af0589)) (q (w 0x2bc11e46e3815e 0x1b9e0578a34847b 0x2812294c0af0a51 0x2bc48946e9815e) (w 0x1bb60578a028dd7 0xd2a092c0af0249 0x2bc125415582aa 0xd2e05783728497))) (q (q (w 0xc42187c0af061d 0x2bc1ec4311815e 0xf66057849e86e7 0x137224fc0af09a1) (w 0x2bc26f44d1815e 0x13764fa81e2815f 0x204226fc2bf0b39 0x1bce42686f19686)) (q (w 0x197237ec8e103c5 0x2402747058106 0x51e0a3864a809f 0x103a1fbc14d07ed) (w 0x152446e440f85a6 0x1c1e07d806e8c97 0x1c363f489150f9d 0x20c00180550341))))))) (q (q (q (q (q (q (w 0xe041837d12e6 0x1dbc39c86550efd 0xe00181e280ab 0x60c0018ae716c1) (w 0x118a041c73f0006 0x166410c81838a76 0x1f40f1437d827e 0x5645c6881680fb)) (q (w 0x55c38c81530e6e 0x1666532877f10a6 0x165a38ac1f703c5 0x2adc2848727839a) (w 0x267c0f1472b86c2 0x13e627c86cc8e5b 0x1cf653d88cb0605 0x78a0e0c1c103c5))) (q (q (w 0x7a40f141bf837e 0xafc13985d08e7f 0x18fc2c885d5015a 0xd942f247478752) (w 0x17442ec877886cb 0x1e8442e87fb054e 0x22ec12780a88bcb 0x12340608ada849f)) (q (w 0x232c4b3818e8e97 0xbdc05684cb0552 0xbcc17885d50606 0x21b43d0885d10ea) (w 0x11dc20c418f8ff6 0x130426283430026 0x17d448680df01ba 0x4fc213803f0c4a)))) (q (q (q (w 0x22e06681530116 0x1314009810702a9 0x37c07784cd0982 0x54c2fa85df121a) (w 0x156c2d64013819a 0xc5c10f810708ee 0x17b42f7861b0a76 0x5404d841b016e)) (q (w 0x54c06f80dd068e 0xdf42fc4015845a 0x41c00c84770682 0x3bc26684c1098a) (w 0x17cc2fb888d0d1a 0x133c0a0822d002a 0x4c36886250c66 0x110c0a980cd0116))) (q (q (w 0x5629d85d08027 0x9e013837b0105 0x2d32041c1fb0a79 0x78c0a781570f62) (w 0x22740a781e302ba 0x26e5ce87e88117 0x2de3bf8159102d 0x4f206ec0c90869)) (q (w 0x10fc0c140df81ea 0x130c1c6804307fa 0x4f44d98ab30982 0x11ec2ef8677121a) (w 0x11e450d87fe827f 0xd9c198414f88e6 0x117400b83ff092a 0x14fc054862d0bfa))))) (q (q (q (q (w 0x3f6120867701fa 0x16ca016c4730059 0x199c1e883bb071e 0x1d422d41538482) (w 0x4243f44155827a 0x2d40aa4183900a 0x1aca05ac0a9027a 0xeec00d833b0a76)) (q (w 0xc440818455076e 0x87e2a280d282ab 0x118a116c4790b69 0xc442ec84f10872) (w 0x2d218bc2410bbe 0x177c1e883d307aa 0x59a05ac2410cee 0x8fa0f6c1ed03d6))) (q (q (w 0x1d921a0c0d70062 0x43c5eb4343966a 0x151432b4347880e 0x1d6c05f875686fb) (w 0xe3609381e2817f 0x78a161c2c30b61 0x122c2da438f83e2 0x106638a8c26876f)) (q (w 0x35c20e8033000d 0x5145e289788067 0x354027800e8837 0x13e38a81490156) (w 0xb8c13e86f51531 0x106c05542e38292 0x3220dc04f0e2a 0x4d4025800f03d6)))) (q (q (q (w 0x106c13e82e30262 0x1c540a480ab028a 0x7ac019404b8832 0x106405581450096) (w 0x43c007403383c6 0x28ca025c1490226 0x4da171c44b01ae 0x10d4203800f03b2)) (q (w 0x12c1aa80eb069e 0x126422582e3009e 0x5240558145035a 0xd32025c0330e2a) (w 0x4b416c840903c2 0xd3c173841f086a 0xc6418d844b0942 0x9f420d81e2826f))) (q (q (w 0x2ac0a281370076 0xcc20c87150292 0x78a019c04f0096 0x9f4529803b83da) (w 0x514027803301d2 0x1c5404584190156 0x12e16381e28067 0x3a019c0330832)) (q (w 0xe2a007c0070016 0xec007404f86ee 0x52401980b90832 0x3e1c787150156) (w 0xce033807d0129 0xd0407881ab04fd 0x35c00781450062 0x3c0b2800f02ce)))))) (q (q (q (q (q (w 0x22e04d87f080fb 0x240c0b380310065 0x1f4007814500c6 0x59a018c00f02ca) (w 0x7cc0f14033801e 0x2ae27782ce8137 0x1bcc5be83cf049a 0xc40b3844907c2)) (q (w 0xc6007816500fa 0x1f6203810f08d5 0xc403e8a7902c1 0x1d2a03ec00f1206) (w 0xe740d8828b054a 0x85c12385e103c6 0xc40b0805d0116 0x3c0b381651206))) (q (q (w 0x5840898551018a 0x35e00789030062 0x2e40d6806314fd 0x1f424c80d701aa) (w 0x3c0b3890302ca 0x43c60e859880fb 0x35e0078903080e 0x78a05bc0b710a5)) (q (w 0x134074c0c1091a 0x35c05b81610936 0x59c48181650062 0x1bca026c07d001e) (w 0x2541e783e10ba6 0x2a3c5c580610072 0x1741c0805306ee 0x59c4818165028a)))) (q (q (q (w 0xe42474053801e 0x77206bc499035a 0x308c06b8131046e 0x14c0b080b9080e) (w 0x240c0b28031028a 0x14e2c6800f02ce 0x14c089810f02c1 0x3c481807d009a)) (q (w 0xcdc21a404d8062 0x3ac01b80ca80a7 0x2f6c204407d81da 0x32e18e83a3074e) (w 0x1965c980b100c9 0x32e06580b10811 0x35e1a48031066d 0x31450e82690c09))) (q (q (w 0xf840c98b7d086e 0x18c1d2844902ce 0x4ca075c00f02ca 0x32437140f1801e) (w 0x2df42048269086a 0x314026855107ea 0x22c06b80eb01e2 0x32c030410f801e)) (q (w 0x2e4c21a8039080a 0x35c075810f01aa 0x240c0b2804d028a 0x14a065c00f02ce) (w 0x1841d1812f0162 0x5145c98a7f011e 0x14e05c80d50062 0x4d4152870d0aa1))))) (q (q (q (q (w 0x14c0318193074e 0x240c0b281450172 0x59c3b3804d0306 0x15e2029c00f0196) (w 0xa9408e85ab0182 0x99c23c870d016e 0x201c5678903028a 0x10dc3b3804d0306)) (q (w 0x20442a8800f02ca 0x14c5b980cb07c2 0x18c1d2819302ce 0x178a058c00f02ca) (w 0x10d40d881e300f2 0x3142a884091286 0x14c0b080b101ae 0x60c04581670062))) (q (q (w 0x3c0658767009a 0x1af44e08b8a80a7 0x17408e812d08e6 0x59c48181450012) (w 0x3c5b9804d159e 0x58420280e28013 0x1c3433b82a50012 0xc419b86850482)) (q (w 0xc6c3b3804d0306 0x240c0b280c3063a 0x32c0298551001e 0x13444f0899a8013) (w 0x14e4038acf016e 0x47409a808f091d 0x146c0d880530286 0x1c342a68943054a)))) (q (q (q (w 0x19dc5be84ef018a 0x15441d482410d62 0x5143b381831022 0xfbc04583cf009a) (w 0x240c1f880c307da 0x5940b383e9049a 0x1f2029c00f0012 0x50c2d589e70866)) (q (w 0xc0428d8567016e 0x12e421f854d15f2 0xea429686b10d96 0x5145be892109de) (w 0x240c0b280c302ce 0x1bc40ac875d0ee2 0x154a03cc00f049a 0x21341d486b11126))) (q (q (w 0xfc4031805300f2 0x22c1f483ef07da 0xf3c007816502ce 0x3d44a140098012) (w 0x101434c82351846 0x304030855101da 0x24240e881610c3e 0x7cc0d8805115a2)) (q (w 0x240c018814503d2 0xcc040800f0116 0x1bcc27481970012 0x2041e5832503f6) (w 0x2401982f70d2a 0x78c007824d16fa 0xa3 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,98967590600839),(4,14027276321),(5,98967590600843),(6,98967590600851),(7,1581089),(8,14563565622),(9,164713282907300581937537245383196120678425),(10,247603725516224686323537100806),(14,1080984319642722416),(16,57128423450335020332531856),(17,534853572365972554773314044048),(18,1058448728514551943),(19,1058466873409667279),(22,76469022621574281231269920),(23,27808651491857247890653213),(24,1105953),(25,1179681),(29,1417249),(37,12953485447),(38,14698364961),(39,8080597252170094690443),(40,7969925794929038270497),(42,1134992873373302814),(43,837753100084658209),(44,70730204160225930347069582),(45,936862535705043083),(47,131954281717904),(48,14228750536),(49,14564294809),(50,626462949657908270442132693137),(52,139104395960353),(55,32989308600346),(61,13893066891),(63,8117414171977224265882),(65,96216999133248),(67,3416427),(68,102816082419832),(69,105565598990369),(70,842269347316768798),(72,8117508748118953459857),(73,1053947873706115122),(75,8855491060922825105507),(76,71031476136694140270805023),(77,1384593),(82,134700644655253),(83,1080984320984899696),(84,17594266632214),(85,66528037625936),(86,4362534944),(87,1304750141783338864900972575304476807391338523),(89,7383693401798483610300884095459404),(90,156546506101198065766588267816342144671770),(91,138551351017505),(93,7859114700806605160595),(94,175926223011872),(95,1135039057962623004),(98,442401),(99,9298140877039728304144),(105,14462490561363849658374),(108,139103053766856),(110,118761350283287),(111,1288114707726852110),(112,1139539913039536270),(113,945868085222645907),(114,1445724207648178236),(115,1974445),(116,707149264137101451),(119,1288047087694594070),(120,1974305),(123,15089589791726120427526),(126,1282438506385870561152142138621458365651607581),(127,12765583798203610259485),(133,222846737750257574251306500102),(141,71032730812568866141888668),(143,3383607),(144,1974417),(146,131955220480054),(147,128655813894240),(148,1139543212648243404),(149,1288047087694561294),(157,9335133493863080427692),(158,1288047087694594062),(159,321026965525019457111936381779941646952060755439140870),(160,1396146674501730326),(161,139103053611165),(163,65893541421366705685757983),(165,106114616606750),(167,596758130190459652250454941754),(168,1441187618913452064),(169,436892599731879950),(170,30512035821975053840924863109280808301809214152731),(173,11806208973589243469849),(174,869290945887281182),(175,4612231017210728374301),(176,864771402066083873),(177,436897547668365329),(178,12886147105),(179,12886081569),(180,138553095815261),(184,9335137998015014060238),(190,810744151738220686),(191,94018043199622),(192,98416089710726),(193,8043645209524696244251),(195,14905419600110310195234),(196,99515601338502),(197,623994323982949520452337795132),(198,76170369938617461734383646),(199,594281947880136758712414429216),(200,37783101309056312617992209),(202,194620672491619),(206,1324087979945549830),(207,1324114368224616454),(208,96218677100678),(210,139104395952333),(211,13577943152317631799376),(212,96218677321870),(215,1139543212648169641),(219,1342104577746755594),(220,1819512526527094794),(222,1085496717980590253),(223,12550758539),(224,15772115115),(225,1058470171944280203),(226,8707921672960638042284),(227,114852565094406983399596124),(228,1085481323139809415),(233,9335137998015013798062),(235,932347938948333688),(237,9298240006267967332527),(239,9335151511563212128460),(241,174),(246,11745468449),(260,121510599188622),(261,1058466322848276615),(263,1115125743146102711470055765401584230054576134),(266,98968060395688),(270,11289668611578937106450),(271,16321753051493542756696070),(273,124523824041332732282282016),(274,12081062034),(276,1396146124410372118),(278,4612231017211466883163),(280,1819518574713471015),(285,17594266599438),(286,9334899240155895955488),(287,7969808679346279465096),(288,428),(290,1139531116342493384),(291,432),(292,1657456617153232960),(293,292764214966353943),(294,12885737505),(295,18136064266755552825303066),(297,68723839074333),(299,11437499272096421175334),(300,53332488683552),(301,11806479192865420607517),(302,563016481593032760),(304,563003285842886688),(305,1139531116342476954),(306,563016481458978920),(312,299611715936415142285970522137),(315,11409670183),(316,2028399433919380983149711151349784),(317,827006213043575581550639136799),(325,1414163272303001642),(326,1414163272303001626),(327,145657469609199642671983077534381105168402),(328,1414162721943142426),(343,416),(347,11806461178467179749408),(353,4612231017210392780829),(354,981886976972292110),(356,2515266397298923014271456770277404),(359,7584153680),(365,1139514622124294240),(370,11584848044704326213661),(373,39216688545572550453213186462837874828),(374,58035412769258448464633883),(375,76169411027718040785748122),(376,68723839295520),(377,66524816007200),(378,355801964828901393),(379,420),(380,409860003831472142),(381,131957099675753),(383,981886983817388059),(385,424),(386,481935743771099215),(387,247611886540355916105133588511),(389,132505379938511),(390,1787947744971800582),(391,238048629948448),(392,10551947481160811274251),(393,1522266157712302098),(394,1823976541990764550),(395,1349331213576606419231832020547063060069867543),(399,106114953109646),(400,139102919499930),(401,98967590625448),(406,1468216364308684806),(407,1139516821147566234),(408,1841990940500246534),(409,13651113095330943262770),(417,837755299107913761),(419,1058466322848129171),(421,1441218405574565920),(424,4612203994514123972650),(425,113812742193227),(427,13577943169914851172432),(429,8707921672962785788105),(430,1139531114798792861),(433,108207716157422347206836288),(434,13355924648407215857675),(436,1245217),(437,12175328513094859710474),(438,12175328519691929477130),(440,1139539912234213546),(441,684599923609698330),(442,1139539913509396685),(446,1472695771055865862),(447,1062978718568669323),(449,119860794843279),(450,130305953980587),(451,842269348995481720),(454,15705055328),(455,1581225),(457,1630431714076123171),(461,37783175096033157212422223),(464,13872496542763081728041),(468,413),(471,9335038906177552965786),(475,4612231017211466883101),(476,12322785372643846045710),(477,1504246261309063182),(478,1504246261309030414),(479,7084067697090454093866),(481,109412029908202684592807978),(491,132504104632491),(492,2398328948755641090062),(498,307039356319764441765379637276),(499,995414828620832910),(501,1085481323140079787),(504,116562259992721),(505,555396320233986056471815510634630555992074),(507,30226724568576032986357789),(508,1693485414172491872),(512,16443400371),(519,76473413397078220318564523),(523,869298093652418713),(527,995414278193504406),(529,132503232209071),(530,1058466322848104590),(532,1787984033285242952),(533,1135026959375114270),(534,6973711486325084610614),(535,7121285483449277431961),(536,1139531115939840200),(541,15052993577442018426905),(542,1824012830304206920),(544,1855545175393804320),(546,8855365002463449587776),(547,36271464338120168576712728),(550,8670987648569691291822),(556,1558296054712647754),(558,1558296054712582170),(559,1558295504352788506),(560,76471494611385895008600089),(561,1747451636638908488),(576,138553096110173),(582,98967791739019),(583,7526992244335807979656),(585,7505377983706775189520537713655858),(586,1837523629186318408),(590,307042983687456028022492430370),(591,623994323392437524115768410144),(593,11585073224685896048666),(594,563013731606028348),(595,12322861933837510909966),(596,10551974491763392094230),(597,13651725653608265285682),(598,12322934001327489499150),(599,83569393999902),(600,1769969634775760968),(601,12986944727638216384544),(602,1139543212648317098),(603,960673812940915499691307376719),(605,981886976972283931),(606,13208413748962376736809),(607,139102986330258),(609,1585320401323032608),(611,1058448728514576526),(621,37783211994024354503131168),(622,102815814008966),(623,20771641865699893555423531057457561634),(624,113652235457531251960594505),(625,534845713757781693681160552531),(628,13208413754460270542886),(630,53332220182560),(632,16617317566374689056132723329823137815),(636,708131022280026413521694760974),(638,102815746965650),(639,175926222979104),(640,132506990543048),(648,1020139064050529419523300524049),(651,1062978718434410635),(659,132505044336841),(660,563003285842821152),(663,13429788193594314162220),(665,129205167079578),(666,61147023406922231557743045054860566562),(668,1139516821147631786),(669,1751918947952836614),(672,1080994218401956027),(673,1080994218401956012),(674,1769933346462318598),(675,9298240006267967209642),(678,1657386792527921232),(679,202317723697256),(680,114),(681,202317723664464),(683,1974441),(684,309521583996843522005055995938),(695,13577366650333038387277),(696,15089702383366206349318),(697,921139219441970303187357696050),(699,30790016974870),(701,10551893412126692425745),(702,120410617364555),(703,1135039060378517592),(706,1693419988130267224),(707,1693419988130267192),(708,14942272545964605792262),(709,1711436585663037532),(711,1711436585663037500),(712,11806479223652350337056),(714,10551947455322220896270),(715,2140020494574620327942),(717,63140865388219903370051416335550390344),(718,299613227610234533879222730786),(721,517972787932479526),(724,63779392733266),(727,8670987648569691414703),(728,563016481593065532),(729,53332488618016),(730,563016481593196636),(731,563013732679901276),(732,544999334170386520),(733,14942425704640249831496),(734,986394433817034909),(735,76171182126798504354127922),(736,544997684231733304),(737,508960090113040416),(738,11437499272096421175318),(739,53330676482080),(740,15053106169082507141192),(741,916142128071627735384957280306),(742,544988887132012576),(743,544988887400448032),(744,14315123789751604543522),(746,4362567712),(747,15089887040847405711394),(748,14351814606019314769930),(749,131955220938833),(750,14351832620417824284678),(751,3514655),(752,3547451),(754,39880612679051971493057484462653366282),(757,517972787932512298),(760,1134973634403524704),(765,15052993577442286829597),(766,436899196801646618),(767,39881586467469552325583787078661169178),(768,12885688377),(769,35738154696734),(771,1825612476385536330874805383479311),(772,563003285641101341),(773,13429788193594314203180),(774,11806208973589243486237),(775,3186983),(777,30225285546889652440727562),(778,70730204092622452745166912),(779,65289410679054060817121415),(780,3350827),(781,3186995),(782,1441187618577784864),(783,1058459725644292241),(784,76170370280882236046180384),(785,3449143),(787,3547447),(788,1058466322848489614),(789,3481963),(791,14020088512500852293692),(793,13872496542762679066649),(795,86446239720617418101612566),(796,10551893412126692392977),(797,1139531115805499549),(798,80273610948638),(802,3547457),(803,3219787),(804,2515296122368783587787465577086982),(805,911200039874400415334211051617),(806,3318109),(807,1012721392360838498943123038222),(808,1441218405574451232),(809,58830449360938),(810,563003285104230429),(813,23575307942155871548686342),(814,1080944184179867760),(816,139104060121269),(817,76169927396920719559032864),(818,3481935),(819,3514703),(820,63779392602162),(821,102816485294234),(824,1080977168320364576),(825,3383643),(826,8855364980473217122336),(827,3514715),(828,35738154893344),(829,409868250168680467),(831,1010265462141132823407404638240),(833,106115557187614),(834,227),(835,13892722831),(836,8634004020802041372698),(837,1053941280395296874),(840,12987052816778052313120),(841,14020088509751603503133),(842,3449191),(843,35738087587869),(845,986391685037899933),(846,436899746691670033),(847,139104060407989),(848,98967590600758),(849,9298086821201158496334),(850,4612194978516896579613),(854,2535548817784198423395765091368994),(855,626470203065400640909358751886),(857,14315123814493904920648),(858,1058449279075868826),(859,16617317561419300461217300369379508230),(860,864774695365640216),(861,14020088508102268911676),(862,129207784136843),(863,1058466322848465038),(864,19647221536770239666315286),(866,66499000275189672045895722),(868,481935193277063238),(870,10551893430268634284049),(871,128650578780256),(873,864775251229229120),(874,4612231017211802509372),(875,8295815049477050233384640035700768),(877,10201079840),(878,62266763696777452650233873),(879,12886147129),(880,9335133493863080468652),(883,8855364999164310536224),(884,517973337956999210),(885,8043298389475321307178),(886,8633913959253377761318),(887,32438948806682),(889,131954281152545),(893,3383355),(894,129205166981262),(898,72543186917134474973069424),(899,270248416054075421),(902,7084387457061372788762),(906,1581201),(911,896312544523829383),(915,4021651440487777779718),(917,7342497225312352008643820904333318),(918,1053944578527314058),(926,517972787999858726),(927,11409866894),(931,117270416733627992189976608),(957,409860003831472150),(960,71032730812578761746538634),(965,837749804301860922),(973,14020088509750865256508),(978,9298023790046486437952),(980,1139516820744831129),(984,106115020071065),(985,990912328102273181),(990,103366643761299),(991,15772237994),(994,16443400372),(995,7505387883296789250697935456788507),(997,96218677100583),(1009,503678055741790088286143465109240276279323),(1067,106114953109606),(1076,1062978719843836079),(1085,896306371617738378730550288463),(1090,12322934001327489499206),(1091,196819561537571),(1094,3383583),(1097,7584161888),(1101,86446239720597631254667286),(1102,85771571437601),(1103,932357836364963985),(1104,3449209),(1106,837722313356206107),(1107,896334482500707629042877595690),(1110,131951597060126),(1112,7261360160768999016160686343028808),(1114,981886980193509403),(1116,13909362977973501091862),(1117,32989308665882),(1120,3579078221850168524829),(1121,3383611),(1122,1080943082252017745),(1123,1080943081916342302),(1124,594245071879327059109264850984),(1125,3481959),(1129,16443138194),(1130,7342856270845887760129676859498592),(1132,123617277192009961460531234),(1135,3547423),(1137,1139544862318485724),(1138,106393072869272050417238048),(1140,1134992874849968189),(1142,12987016787981905813536),(1146,11437526296992653131814),(1147,14020088512500382261301),(1148,1139531664017686696),(1150,1053947873639292992),(1152,1139543212648317130),(1153,12886179873),(1157,13873032509602518220856),(1158,3514721),(1162,517946946456313882),(1163,102816082509963),(1164,1134987379708313724),(1167,1139531116141191322),(1168,12885368862),(1170,13892706439),(1171,871585958027251676400140951584),(1173,3416445),(1174,12987016787981636993041),(1179,1139516821147631770),(1180,9335137998013403193519),(1181,12986944727088460570656),(1183,1630361895557537869),(1184,65288783381671362860073107),(1185,517946396431958042),(1188,1058466322915647686),(1189,1053905541636317214),(1190,1612345298024603689),(1191,138553095594014),(1197,102265051201563),(1202,309521584070648513799190675530),(1203,3449203),(1205,8634058125027579117706),(1206,111830102944390724457275474),(1207,30226244894692669781499910),(1208,8634062630277010899082),(1209,986402131404865678),(1214,3416435),(1215,8634067138824709456076),(1216,113813010628743),(1217,120410080764051),(1219,1974465),(1221,7505387856700126030729720984199195),(1222,13356005721448725102666),(1225,1139526716819398811),(1227,138546317778974),(1228,1053947873034969143),(1229,12765709902292852490266),(1230,986402131606364295),(1231,8633913992245169733770),(1232,911200040096166714914433204321),(1233,9335119933581074186256),(1234,129207784546474),(1235,869298094524833945),(1239,10551803340134145040406),(1240,1134992874447315005),(1241,12765561280205473407007),(1242,105562780409872),(1243,103366643843242),(1244,1080966175620202523),(1245,13577312604388730871887),(1246,12987070831177165439005),(1249,13873032535990797680696),(1252,76473413397078220452782240),(1253,927820691699654671),(1254,138548666663001),(1255,1139516820946133145),(1256,1630361895557636173),(1257,927820696128839695),(1259,1053944575104409658),(1260,98967590600734),(1261,13208413754460270772294),(1262,837768498281513018),(1268,8707921672962785788108),(1269,13872514559911175979064),(1273,262473514573395310948597170186),(1278,896344759624742151614636867626),(1279,1657456618898292826),(1283,9298240006267967611082),(1284,139104060145844),(1285,76473450479738995181469900),(1286,8634004031248475471914),(1287,864790096045736000),(1289,544759510679549847462585925770),(1290,108203325485551235583762470),(1291,1085496717980852429),(1293,1139543212648267957),(1294,139104060408020),(1297,139100838797429),(1299,128650578780214),(1302,1139540462862344349),(1303,8633940981403917746235),(1304,139100771688618),(1308,960671696029296940649682370594),(1309,981897975645864011),(1310,1135026963334570077),(1311,124806650757288),(1313,85772108242972),(1314,1657391190909968464),(1316,921139219441970303187357958226),(1319,981886983817895994),(1323,9335115471769533120691),(1328,9335151511563211866284),(1331,1139513522210095274),(1332,1058470170803527855),(1333,68727329415222),(1338,16174710814),(1339,1139540462124204220),(1341,13208386729564038815782),(1342,1657391190910009447),(1343,65289410557456870878118033),(1344,1139531114798727325),(1346,436884902009831455),(1348,9298239962829606625341),(1350,139104060145757),(1352,1058466322915647630),(1358,8634058125027780444298),(1360,1135022565288525917),(1362,1080977166776803382),(1363,9335137989217175961781),(1365,8855139796093801996316),(1369,12765583798204147130397),(1370,98967590600824),(1373,1135039055613829232),(1374,30225396254380090508771338),(1375,85768014356507),(1376,981868287690530839),(1381,1630433370859986986),(1382,4612194984015730008106),(1383,119859653066785),(1384,94018513068170),(1391,123617129618052973334986786),(1392,8670956117324985655441),(1394,106390084321065885076029457),(1396,299611716231621605807499042822),(1400,1085496716705767594),(1402,1135039063197065312),(1403,139102986346675),(1404,13872496542763753201720),(1408,85766269509660),(1409,1135026960918650973),(1410,1000289707918863523600560095266),(1414,932341341542989959),(1416,79169199742992),(1424,1139543212647948381),(1425,62871780292669494613074056),(1427,113262583201849),(1428,810742502201499705),(1430,53330676506653),(1431,8043645193034236928064),(1432,104576031436796394391986205),(1435,128655813378154),(1439,986394433816969373),(1440,8855274878243026100282),(1442,76471642491624498616574016),(1445,2454461274771351914339831692976134),(1447,1134990677303369817),(1448,1134992876058189917),(1449,70729281741940957694337130),(1450,9298240005716868702286),(1451,9298212923639857995875),(1453,8043645173792313368608),(1455,119859653066784),(1457,579393721486876025016562384936),(1459,8633913992243559088167),(1460,12987016787981636984849),(1461,13208765039629923311714),(1463,6789108968389117878408),(1465,113262583201825),(1466,1139531116342124698),(1469,1139532216457429020),(1470,12885884961),(1471,203417369329699),(1474,120960977428627),(1475,1139543212648104124),(1477,128655746220065),(1479,8855419053355559501905),(1482,1080977166776803358),(1483,104576031409769848825667615),(1490,39879294322437406574149104038595362856),(1491,52780920660000),(1492,869296994408415248),(1495,10551803340134145040398),(1499,1058448728514699406),(1500,7637758287067730985106),(1501,9298023770806375309376),(1502,1058448728514478214),(1504,1053908291220725859),(1505,103366643884202),(1508,1414190210337841178),(1512,927808048926826528),(1513,199018785882147),(1516,12987070831177367224352),(1519,9335133493862006169661),(1520,14161445043),(1521,12987016787981905428497),(1524,104576326593708772664172570),(1525,7343088965789655503642497999257626),(1527,1139540460647653546),(1528,9335137998015013806255),(1531,105565598990393),(1534,131954281152569),(1537,3408064),(1541,8855419042361449373723),(1544,936862535235526801),(1545,76472048338016765945921697),(1546,113262583201824),(1547,13577348635934461796431),(1548,7969898764532966391943),(1551,139104395944141),(1553,7748434236364347834515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2419808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4591848f02c1 0x51448180510632 0x240198031001e 0x2dc4b286f28073) (w 0x284c00682e90aa2 0xd6401b81fb03da 0x227c04a83e71716 0x5840f180810c3e)) (q (w 0x134018814500b6 0x19c5be824d086e 0xcc225844900c2 0x3c01c89030012) (w 0x2502019c00f02ca 0x14541bc816115a2 0x99428d851313d2 0x5142778af904be))) (q (q (w 0x240c34283690062 0x93402683a90d96 0x3c5be85690066 0x1461ad85008073) (w 0x8b42c782ad100d 0x14437940538ad2 0x146c34280090072 0xea436c80b700a6)) (q (w 0x1345678b7d0066 0x161a01cc00f0116 0xa0c2ce84a50c02 0xe6c2b083fd0426) (w 0x132c29185250786 0x25f40438b8b0726 0x3c5be85691806 0x7ec10081c480a3)))) (q (q (q (w 0xe421b85b90de6 0x146c2b481670d0a 0x2df436c805300a2 0x9341d486cb016e) (w 0x134567803316e6 0x125201cc00f0116 0x15b42b580518bae 0x31410b84bd0ac2)) (q (w 0x147c29089db064e 0x1a5427788870996 0x10d2029c4d705ee 0x584568833700ca) (w 0x27a428a83790632 0x240c01881450a26 0x142202dc00f02ce 0x14e265836100a6))) (q (q (w 0x16c032c51b14f9 0x2b3c34280531716 0x21c1d486b116fa 0x2dcc1268c0312fa) (w 0xda4007808b0072 0x3c379804d0066 0x287418d850080a7 0x132c1b085090a36)) (q (w 0x1a40d28a0b1716 0x300c0438acf0d0a 0xe2202dcb73049a 0xbac1d582e9091a) (w 0xd84284851b03c6 0x2b3c0a28b8b0996 0x240c0b3806716e6 0x1a429b8a1c80d3))))) (q (q (q (q (w 0x112422580630286 0x21c01c805b00a6 0x3c481824d1806 0xda40198009009a) (w 0x2edc0f140098aa2 0x30416a812c8067 0x13615080088073 0x10dc116860104b9)) (q (w 0x13c28b8acf0a36 0x81c37986d51716 0x1544225806316fa 0x59401d800b0222) (w 0xb7405b82a502ce 0x13e00789030012 0xdc0a281ab01e5 0x13c074816702ca))) (q (q (w 0x59c01d800b009a 0x59448181110072 0x6fc00781450012 0x6ac5b7400b8012) (w 0x43401c800d006e 0xc40a2800b02c2 0x59c48181650012 0x2ea005c03b001e)) (q (w 0xdc030800d0442 0x43406a80b914fe 0x19c0b08063091e 0x59c01d800b00ba) (w 0x3c0a281651206 0x78a004c0090062 0x2340f1400b922e 0xc618a81b8801f)))) (q (q (q (w 0x250c48a80410566 0x2ebc07d80d1019e 0x9ac2c340378952 0x166c5b185590073) (w 0x1a4c245843f0872 0x1e742b486090caa 0x1b64365800910b2 0xee24582c30752)) (q (w 0x1ec41688417136d 0x270c0ff868a809b 0x16fa027c25f04fa 0x269c5a98203040a) (w 0xec3aa87b1009e 0x21dc3ef88790ad2 0x1a2a029c3a90d96 0x269c13e804f1446))) (q (q (w 0x4ea027c7b105ce 0x28244db81d507ae 0x144459b405b85a6 0x16c3d4816f0e22) (w 0x13c3aa80370ff2 0x1ddc3ef80090f3a 0xea4365824711be 0x1d5402687f8806f)) (q (w 0x21e4029803b042e 0x154443b87df006e 0x1dec49d8316806f 0x15c201dc3a90d02) (w 0x2d9c114404d80ea 0x91c11d862700d6 0x1c441f184ec809f 0x240fc81f710ea)))))) (q (q (q (q (q (w 0x1cc4221887680a7 0xde0f18053006e 0x168a029c1030151 0x194a02dc0190036) (w 0x78a022c045008e 0xb412c405d8376 0x19e35a81e2805b 0x1a640380990ecd)) (q (w 0x1d3203ccbf103c5 0x131c0f1407d8936 0x236022813c8117 0x78a01bc0371095) (w 0xc54308408f94d2 0x229441a4095833e 0x1d9c49085c68133 0x2de1ef84ec8163))) (q (q (w 0x1f5205cc2f110a5 0x1e143e6874107ee 0xec422e40bb8fb2 0x9d40ad40c38b66) (w 0x2ee05d87d6818b 0x21dc27885d9096d 0x177c18888630fca 0x2cc42c40cb8482)) (q (w 0x14ea06ac6a709a6 0x1f7c23183610cf6 0x9042ef83110fb2 0xec2ec80d481af) (w 0x32c23a869101ae 0xe4c486893b0186 0x4f403a80a90622 0x1ffa01dc2410bbe)))) (q (q (q (w 0x30e3fe8bf704ba 0x1f92065c5d90ba1 0x35643187a7060e 0x1fc206bc3e30445) (w 0x1c12074cbf70b8e 0x121c26140eb810a 0x2c8434e40ed87a2 0x2c9c30089b51652)) (q (w 0xbcc3f340f3815a 0xca41dc410385e2 0xc542dd807507a6 0xd642b281950d1e) (w 0x11cc236846f07f6 0xbc4441410f8a06 0x44e2988a1c8223 0x1f943ac821705c9))) (q (q (w 0x135c4dd411d8ffa 0x10e433f412d89aa 0x4be0768691092a 0x2ebc4d780730bb1) (w 0x1832098c3e508c6 0x18fc07d82ab049e 0x34409541338752 0x8ec02680a8826b)) (q (w 0x3440678330809b 0x1a2441a404d809a 0x5263758a0c826f 0x1f5c3e984bb0075) (w 0x19dc04387cd0faa 0x1a140b882411806 0x1c1a0acc5490b1a 0x3d4037415b8556))))) (q (q (q (q (w 0x169c21082a516ea 0x1d0424d811311c6 0x12d40d887cd02b6 0x5860ac86850a62) (w 0x5963eb8b2d0e81 0x1ba41398289051d 0x1684152851b150a 0x86c10985670b4a)) (q (w 0x25fc1fd85650abe 0x1f7c51381650936 0x1f5c3ec87e50f0a 0xbdc4b387cd0fba) (w 0x5660ac8c1f02c2 0x1ff20b0c071094d 0x7ec079416585e6 0x1a140e980e703ea))) (q (q (w 0x19dc084803a81e7 0xbcc420403b8482 0x59460a8ba70076 0x12ca01dcc03010e) (w 0x61c2eb843d0bf6 0x33c00a41718572 0xaa40cc819b06ca 0x23d426586c1054e)) (q (w 0x1cec3a78b01056e 0x18fc08e87530eaa 0x178417b86230752 0x64e0998217048e) (w 0xadc4cc84cb10e1 0x159c2d282a50cf2 0x25fc1fd85650ac6 0xbdc4b383a90c7e)))) (q (q (q (w 0x126c0c98748832b 0x59410b8133032a 0x300c043803b183e 0x15242c6815901e6) (w 0xbfc527845c8077 0x138c22c40f38fde 0x2b440a786610182 0x7ec0f2872302fa)) (q (w 0x3cc091801303ea 0x2fdc1a5863f0ce6 0x1e243fe87f10f9a 0x6f425a87ef0fe6) (w 0x4a41ac81d306fe 0x24041bd8a170a62 0xba009c03b0d0a 0x1a82017c47b0556))) (q (q (w 0x6f450d80c183ea 0xfac0a141238d0a 0x1d0434284b50246 0x74c3eb87d5005e) (w 0xdec1ac84b50362 0x1402017c6851202 0x44c21a831b0782 0x117c064847307f6)) (q (w 0x177c33b80ef1366 0x6c408482910c62 0x14c40948359096a 0x85c3428901142e) (w 0x66c2ee8a388227 0xa4414582270332 0x47c461817d11ea 0xd2c31f81f503ca))))))) (q (q (q (q (q (q (w 0x1e4441b88411076 0x4c01782170226 0x6f448081b106f6 0xec34281d3096a) (w 0x1ff417987cc8027 0x44e2938430805f 0x194c284867b0c91 0x47e3bd82f9002e)) (q (w 0x139435b8345088d 0xc2c19284ed0816 0xd9c1e483cd079e 0x1a54043811f06b2) (w 0x300c2fe806b002e 0xbe43bd84cb05ee 0x210443888770212 0x48e2a488630f4e))) (q (q (w 0x14244d98399023d 0x67430784628253 0x168c272865109ea 0xf3418583250816) (w 0x4a41ac835f0792 0x1ac00b8695010e 0xbdc60186770c8a 0x90412382f90ef6)) (q (w 0x212c42288511092 0x4a62a486cf106a 0x1734272845112d9 0xf341e783250b9e) (w 0x21c08f83590792 0x300c2fe869512ce 0x289c162806b05ee 0x1f743ea84bb0fbe)))) (q (q (q (w 0x15242c681290246 0x47e01780130076 0xec2c682f30245 0x48e017811f0026) (w 0x6d431f8651041d 0x250c37d805b0366 0x2114428884905f2 0x20d404c884b0f26)) (q (w 0xbc009811f0246 0x126c34b8758823f 0x7d40f78ab50d3e 0x21dc28487c90a36) (w 0x3ec5bd846e8247 0xd64089412981ea 0x300c04381230227 0x307c43888770996))) (q (q (w 0x10d41fd898a8247 0x4ac0648011144e 0xc2c1d783cb00d6 0x9042ef80f50642) (w 0x87a0a7c2f712ce 0x31617280c50436 0x1d0424d869f0181 0x146c0f181ef018a)) (q (w 0x289c3298509036a 0x53c054813d002e 0x9042ef83a90c7e 0x1f7c5e982470bc2) (w 0x21c1798c1f0226 0xbc08f81231806 0x1f1a009c03b0026 0x1f8c3a6403b87f6))))) (q (q (q (q (w 0x1f5a060c0f501f6 0x305c3f040c585e6 0x4c3f287dd0fa6 0x20c2089c3a90d62) (w 0x44c17980d581aa 0x47e06288508227 0xaa401841138226 0x250c48a80cf0082)) (q (w 0x42417c80170fca 0x177c3d388411136 0x138445841238482 0x1bbc23a855d0ab6) (w 0x10c02089b308be 0x90433b83a90d96 0xdaa0a7c2f70d2a 0x1dc33d85e70c8e))) (q (q (w 0x5c0a781598cb6 0xbe43bd85fd01ae 0x1f5425d87e109de 0xea43ee87d90f0a) (w 0x47c1d6812305e6 0x3a428180130226 0x35606a87fc823f 0x4a40d889430fc9)) (q (w 0x1ff406a837b0a32 0xf5405540d58d0a 0x47c06a87fb0fda 0x2b82091c7f70026) (w 0x35c2a68701079e 0x144c28d83a90d62 0x13bc091844d06f6 0x35434287fb0fee)))) (q (q (q (w 0x1f82091c013023e 0xbcc3ee412985e6 0x59460b8bd082cb 0x4c08f80d50252) (w 0x64e09186fb0d62 0x29c07589810cb9 0x1092075c37b0006 0x1c3c4a1808101ea)) (q (w 0x126c55541958fba 0xf3c54880270102 0x35c0ca84ef0a9a 0x146c0d8815b01d6) (w 0x11341bd85130a32 0x48c37d86b10326 0x4c08f80d50d0a 0x47c06280d4804f))) (q (q (w 0x44c0174027804e 0x6d430e820e8103 0xbe406889430366 0x21dc44d87e50212) (w 0x18fc43187a71082 0x31612085df0752 0x196a06ac18f0fc1 0xf3401e83590cf6)) (q (w 0xc9403583ad12d6 0xb144ed805b0227 0x1f743c287d5144e 0x35c17b86950fbe) (w 0x20407480c501aa 0xbcc00980270752 0x20601380e9018a 0x19ec29d83fd08c5)))))) (q (q (q (q (q (w 0xd945cb832713a2 0x19dc41381371476 0x1e4c42588350482 0x1640f140c5908a) (w 0x7c0358197018a 0x276c17c8a15064a 0x1fc44288849109a 0x1b3c41a80991096)) (q (w 0x21c17b86950102 0x16600980271806 0x2744248804d0cf9 0x23b4209813306ca) (w 0x20c433887e50996 0x1e9c438887710fa 0x1792040c3a90d02 0x19e425e83650552))) (q (q (w 0x2ff43f084cb0d82 0x1a54417886d10ea 0x316601808705ee 0x13bc3e983d5059d) (w 0x47e13485c681ab 0x204062816501aa 0x300c043858d005e 0x1642278013004e)) (q (w 0x11a41b781de805f 0x15842b2856707f6 0x47426582170936 0x259c43888770fca) (w 0x20612385e105ee 0x78c12b808516cd 0x29c5fe87e10cba 0x21600182f70c46)))) (q (q (q (w 0x102c21f89d112dd 0xf3c1f884ed0b9e 0x30440f140a7875a 0xc9400f80a7018b) (w 0x1bfc5138a1513b6 0x300c04387df0fb2 0x1a540b283a901ae 0x204042811f05ee)) (q (w 0x4c013802f01d2 0xecc2a9402f80b2 0x2061d486b1104e 0x204042c0030e59) (w 0x224c09e819700d6 0x213406089db142a 0x212c3f888511092 0x21c02c802f0d9e))) (q (q (w 0x300c2ef869512ce 0x4c013824105ee 0x2fdc1d086d68027 0x1fb42b4812f0f9a) (w 0x1e243fe87ff0fee 0xea436586810fe6 0x40c08840278026 0x1fc2013c013004e)) (q (w 0x4c013802f8172 0x16608887fc804f 0x98421c843f0b35 0xea436c84790a52) (w 0x16d427b86ac8103 0x146c21f82b70b0e 0x144c06187cd17ee 0x15a404087ef06f6))))) (q (q (q (q (w 0x1fcc3c487ff0fee 0x1b2c31f85030d0a 0xbc02c81030752 0x9e01385490026) (w 0xc1a3820b0f15 0x10fc29a858680b3 0x16e435886cb0872 0x1fdc27785690752)) (q (w 0x1e243fe87fb0ffe 0x2e60818882814f 0x4c05382f1014e 0x9e009802f004e) (w 0x16ca053c61b0e8d 0x1ab421c859d127e 0x12f40618587057e 0x29c10e8269056e))) (q (q (w 0x164427085610146 0x1b2c34a8967010e 0xea417b8c030c8a 0x275c12385690b52) (w 0x1ff43fc87ff0fee 0x2e4051c7f30f12 0x28c1788013004e 0x4c0178013004e)) (q (w 0x24fc28f854c8027 0xbe0728150804f 0x26cc36e85af1009 0x169c04184730e06) (w 0xd642988549170e 0x7d45a240839202 0xa9403780fb0e8a 0x12d40f781b10106)))) (q (q (q (w 0x19dc3f4868503a6 0x9e2041c0130482 0xa1c0e580a90196 0x253428486e90092) (w 0x28e11782f70d2a 0x127449f83990b9d 0x1b7c06d80a3039e 0x1fa4404878d045e)) (q (w 0x25346018087102a 0x4c40682f70d2a 0x9642c08a2e8147 0x11bc0c140a78fd2) (w 0x11cc38680b981ea 0x14241ac80a70183 0x203c47e8c03010e 0xefc1ac80b88187))) (q (q (w 0x32e3f481cd1792 0x12742b682130125 0x29c23989d10196 0x203c4a680a30186) (w 0x1fa43c6808311fa 0x152440b880d102a 0x91c2f082f70d2a 0x201c0098c03010e)) (q (w 0x20c40340a38026 0x12f43e740838026 0x15b404f8315030e 0x4f40498565002e) (w 0xa1c0e582830152 0x1e3428486e90092 0x177c40687e91012 0xbdc4b386950482)))))))) (q (q (q (q (q (q (q (w 0x203c47e8c03010e 0x10e421e86aa814f 0x96449f833f0c16 0x73c54680c38b66) (w 0x202415280a70a36 0x300c04388170a92 0x1712053c80f11fa 0x10e423187cf0bb2)) (q (w 0x16cc12c893f067e 0xbdc31188090f1a 0x21c28480490fd2 0x30440686e91806) (w 0x300c043850906b2 0x1d12060c80f11fa 0x32c0c180fb0936 0x2872065c7e91792))) (q (q (w 0x42407d84910816 0x35623988170fd2 0x4f400b821b0c91 0x354054806f1176) (w 0x274429786ab0c9a 0x30428d80cb0186 0x20543f48809014e 0x178412085df0a92)) (q (w 0x28c6018087048e 0x205c041880f11fa 0x1f2c39e40838026 0x4c04188068147) (w 0x1ac17c88048107 0x2ba2053c3cb1292 0x173c2e6854d0732 0xc9400f80a7079e)))) (q (q (q (w 0x13bc404836309ce 0x1ac440688151022 0x201c17b86950752 0x11d421440a79006) (w 0x60c5f486ee8183 0xd641bd81b1100a 0x19dc3f485130a2a 0x29c03280cb8482)) (q (w 0x1a144038c171006 0x203440a88110fd2 0x4c04183a90d62 0x2dd401d80b880cb) (w 0x60c07d87450936 0xbdc4b387e901ea 0x1f3a01dcc03010e 0x1e344018691062e))) (q (q (w 0x29e1d486811012 0x1acc32d843f16d1 0x19ec4d981b50a76 0x1a04404878d077e) (w 0xd4c12086770752 0x9c3f480a7075a 0x1ac46018087101e 0x139c00f83250752)) (q (w 0x1a5440684ef11fa 0x1f3a00fc06b05ee 0x23b434884390262 0x20243c688030b86) (w 0x7c40280850fd2 0x300c04380270d02 0x65c1b183a90d62 0x203440884ef09ce))))) (q (q (q (q (w 0x1ac05482f70d2a 0x23f4407803b027a 0x201c12085df102e 0x4c40a808300ca) (w 0x11b423985b0803f 0x16a42b083fb050a 0x3d417b89670ad2 0x11cc14285ca8077)) (q (w 0x3d42b485b50b1e 0x4bc02687ce80cb 0x19428d80cb1006 0x1e3434281050076) (w 0x7c40a87e91012 0x259c1d486d90d02 0x1f3a01dc01305ee 0x15a43f48561042e))) (q (q (w 0x1f3a026c2f712ce 0x10fc2e4806595be 0xad42ce85870b0a 0x163c47b84870906) (w 0x1fa4404878d0b6a 0xea436c86cb0ad2 0x1cc10d83308107 0x6c440186ef025e)) (q (w 0x20c28d85150196 0x2a409e8017009a 0x1a1404088050076 0x20343f488090f1a) (w 0x1a0440a801f0ad2 0x4c12085df0752 0x4c40385490a06 0x14ac03284948077)))) (q (q (q (w 0x20c2b78439087e 0x13bc35888090f1a 0x16e41d486cb15f2 0x7c2b4880d1022) (w 0xec4038013102a 0x120c2ce403b8026 0x15a401d8a2e809b 0x4c3f48815003e)) (q (w 0xf540aa88ec8027 0xee5ba874c803f 0x181a009c0130aa1 0x1962bb823b0142) (w 0x4a040c06b0279 0xe5452240138012 0x2162ff883e8107 0x20bc3d0885d0169))) (q (q (w 0x1fb2050cb8f1816 0x1d409a40a79682 0x19ec188853a816b 0xd842ef84b70656) (w 0x90427686c90b66 0x1fdc3f680a70ff2 0x11aa05cc7f30f12 0x281c23740cb88e6)) (q (w 0x19603280a881ab 0x5ec3ce8acd0f55 0x5d404a40e582ee 0x1c544e540958346) (w 0x3a63e687d505f2 0x171408080950451 0x22e43194095842e 0x1ca4421856904da)))))) (q (q (q (q (q (w 0x19a2081cac11082 0x80c4ee41118ace 0x1c040fe811d8f62 0x15e1a1805702ae) (w 0x11ba08fc49b1459 0x48e24d811f1596 0x159435d83fb0195 0x2634144828706b2)) (q (w 0x3d43ee8a2706a2 0x1b643f080370aa2 0x21c17b89670752 0x682065c7e7055e) (w 0x272a098c3cd0e3e 0x6c41ac813103ee 0xdc5138351131a 0x21c3f087dd03c6))) (q (q (w 0x4f42a8806b055e 0x9042ef87e70196 0x159c33485508197 0x48c2d283fb0512) (w 0x1d0424d82e716ea 0xabc04380f501f6 0x11cc35b82588247 0xa9402185a7043e)) (q (w 0x143c28d8391013a 0x1f6437486ef00de 0x5c15780870f0a 0x2a412085df027a) (w 0x8cc27980148263 0x15942b08493013e 0xbdc4b38695051a 0x5606482470bc2)))) (q (q (q (w 0xa0c14784f30145 0x6cc00a809d0426 0x4409881b1036a 0x1e143ec87dd144e) (w 0x177c09e801700d6 0x48c2a880a90482 0x78c09380370196 0x1ec418f40118fc2)) (q (w 0x2da403686b70e42 0x1ac00b81f70dfe 0xb143bd85fd0d02 0x78c09383a90176) (w 0x1f543f087850fb2 0x215a008c0110976 0x256c39780a38f62 0x158420883128177))) (q (q (w 0x2ec26580cb8aca 0x34406685710cde 0x40408482f712ce 0x1ba205dc0e5042e) (w 0x158411885210366 0x6418a80950996 0x2ec11d85c50452 0xbdc4b3862301ca)) (q (w 0x12ac10b8101020a 0x154417b8967042e 0x6600881e3006e 0x21c42b484fb0071) (w 0x215443982b10ba2 0x19b406584cb10da 0x5dc0da853b0002 0x245410b89430396))))) (q (q (q (q (w 0xea4365844f0aa2 0x21c201cc2f712ce 0x11e42db85510ad2 0x25641d887310da) (w 0x10dc25e816904b1 0x136411980150ba2 0x72c0da85610bb2 0x245410b89430996)) (q (w 0x34417b89670d2a 0x2f8c03b40158152 0xcc42f485c911da 0x542a84077861a) (w 0x56093803701ca 0x15441e783c90141 0x20fc4cd852906b2 0xe404a801510fe))) (q (q (w 0x4f406780d100d6 0x49c01b80190152 0x90433b85df03c6 0x23141ab40158022) (w 0x256c173849b03ee 0x661d486b110da 0x23b41cb854b1161 0xd6423985090b66)) (q (w 0x98c238846d0672 0x15841fd84d90822 0x1a0410b84cb0aca 0xbdc4b386950752) (w 0x3d42a882af010e 0xe7c0f585428073 0x26e424d811f08de 0x6607a80190072)))) (q (q (q (w 0x1c241f181a717c5 0x302c17f82e703ee 0x1ac434081090032 0x13ec2a740198752) (w 0x28c3a984a30ba2 0x1414436872f10e2 0x19b406584d30996 0x5dc0da853b0002)) (q (w 0x245410b89430396 0xea4358844f0aa2 0x91c2f082f712ce 0xfdc05187528073) (w 0x21543cc883b0e5e 0xb2c09f80ca8143 0x18d4361866d0ae6 0x176400084d90466))) (q (q (w 0x72c0bb81b50ac2 0x245410b89430996 0x33c12082f712ce 0x2842a880a901a2) (w 0x33c06880cd0072 0x542c680190152 0x49c01b82fd0022 0x23b2008c00903c6)) (q (w 0x3541bd882b021e 0x41407a8685042e 0x21b43cc88550202 0x90433383a90d02) (w 0x5643982f712ce 0x662d283fb0221 0x54173849b16ea 0x256c07a8551042e))))))) (q (q (q (q (q (q (w 0x4442488b50fba 0x1b142c989cc802b 0x19d42ed847309da 0xa2c152841703ee) (w 0x91c2f082170362 0x7ac2a380fb017e 0x1a1407a80d506f6 0xa9420b40398022)) (q (w 0x151c0d881030516 0x1784342801103d6 0xe417f8217048e 0xcec03b40398212) (w 0x4942568075110a 0x3541ac837b0fa6 0x1e143f084bb0fce 0x1a0433380390fb2))) (q (q (w 0x4434286fb0482 0xe6080810501ea 0x13a203ac4391161 0x3440cd823b0036) (w 0x154200dc2f70d2a 0x1f142d240398072 0xb9c24d8b750f62 0x16ca03bc7590e6a)) (q (w 0x118c041c3db0106 0x94457c85c1082a 0xcb406584e909a6 0x17642b886590cde) (w 0x1dc2778c17110e 0x3ec07a80d1019a 0x1ac408081050212 0x259c34a83a90d96)))) (q (q (q (w 0x8f203bc21705ee 0x7dc18f85db05c2 0x1dc11d806b084a 0xd640b0407781ea) (w 0x20bc0fb846f1346 0x26e4075849b023e 0xc84030833900ee 0x90433380150a06)) (q (w 0x1a1401c837501ea 0x272c1dd40158022 0xd641bd83e30fa6 0x126c0fb846f0dfe) (w 0x3d400a87e10e82 0xe4120866701f6 0xf8c11e40158022 0xbfc17381f70e12))) (q (q (w 0xe408480151816 0xdec13d40158aa2 0x213407a80d506b2 0xec17380188073) (w 0x1a1410b803900fa 0x3ec3a687d701ea 0x2642a882410cce 0xc200ac011002a)) (q (w 0x33c0bb80410396 0x6600b89151286 0x9c421f84b101a5 0x161457c856f0872) (w 0x1f643f28a6b09de 0x1bc04e82b50f0a 0x151c3f381b10dde 0x1b2c358868503d6))))) (q (q (q (q (w 0x1f843ee80170df6 0x9042ef813d0032 0x4428180150152 0x1f9460b87d28063) (w 0x1f743f0803101c2 0x177c09e806b0032 0x1bec12080a90d62 0x154400a80110a06)) (q (w 0x4f400c85508063 0x1f5c12080a90bbe 0x5400885030062 0x5641f185528063) (w 0x3a427783ad029e 0x5c37d86b10fca 0x17f43c287d90fba 0x4f400c87d70faa))) (q (q (w 0x140c05482410bbe 0x177c09e80190fc2 0x4428182410152 0x462a88031002a) (w 0x78a00ac43f016d 0x78c0fc80090022 0xef419d85fa8023 0x29c37388ed0216)) (q (w 0x1fc43f987ed0172 0x90433383a90d02 0x34419881390ff6 0x275c02287cd019e) (w 0xcb200cc7890ff2 0x1fdc3768a7b067a 0x165c32940318ff2 0x32c0578457030a)))) (q (q (q (w 0xc412a85610aca 0x19b432b8019075a 0x34406780010a8a 0x1f343fb87890fe6) (w 0x11417b89670d2a 0x1c9a000c7f913ae 0x159432985090432 0x11b423783fb06b2)) (q (w 0x2e447687ef08e6 0x1a043f887cd0fda 0x21c17b89670752 0x16c4eb87fb055e) (w 0x443fb87f90476 0x2f8c19e85fa8033 0xcc408586ed14f6 0x267c10c81970cb6))) (q (q (w 0x1fcc2278003009e 0x1a541d486810f12 0x1ac4eb804505ee 0x1fdc3fc823b00b6) (w 0x10fc5244031875a 0x2b9422984750d66 0x196c29d8b6917c6 0x1fbc2c480530d8e)) (q (w 0x16c00c83ad0062 0x275c02280010476 0x1f343fb87890fe6 0xea434087f90fe2) (w 0x443fd82f712ce 0x2ea2000c55101ea 0xc63f6801985ea 0x1fe43fb8a150ff9)))))) (q (q (q (q (q (w 0x1ba418a8b048073 0xc7c0d8803d044e 0x65c0cc81e9133e 0x1fdc3c487f30072) (w 0x1fec17b86950ff2 0x1f3405480cf01a2 0x177c000813d00d6 0x62a880110482)) (q (w 0x344067837d0659 0x2400081e28073 0xe42744001930e 0xe617b8695002a) (w 0xee3f780590e85 0x1ff401c810701f2 0x1fc43fb8789075a 0x78c00887cd0ff6))) (q (q (w 0xcc41f9403d8002 0x54c00f8413008e 0x1fb437388ed095a 0x1e243f98139007a) (w 0x428187f10fee 0x177c1d486810ff6 0x33c06882410cce 0x3ca01ec0110f9a)) (q (w 0x10c35f8701023a 0x13a401c832500da 0x1fdc3c483ad0ffa 0x1a5433b87fb0fe2) (w 0x1f34066872305ee 0x1ac00081e303d6 0x9042ef803d027a 0x4401e80310022)))) (q (q (q (w 0x1ac4041403183c6 0x41c01d40398752 0x2ea201dc78901ee 0x176401d813d00da) (w 0x105401c8463092a 0x1ff448580150b82 0x1fc43fb87890fe6 0x177c1d486cb0ff6)) (q (w 0x40f180d10482 0x443e6803104a2 0x4f402384ac8063 0x54c1b6403980e6) (w 0x1a0409c801f095a 0x177c33380390752 0xc3432f80190482 0xc43f686e70072))) (q (q (w 0x1fcc06880cf03c6 0x140c3f887cd0f12 0x199c2ef87fb0002 0x1c8a00cc0110482) (w 0x2da421d82df082e 0x196c1988441063e 0x1fcc0cb819b03d2 0x1fc43e687f70f12)) (q (w 0x7e03586810022 0x273c3ff8ae51751 0x50412f86810fe2 0x18dc3f78053003e) (w 0x3d421282410bbe 0xfc1d6800100d6 0x1fec1d4823b0152 0x443e682f70c46))))) (q (q (q (q (w 0x9b43fe40318032 0x7c0a080310e46 0x188c1d487fb0f9a 0x18dc1d6803f05ee) (w 0x1fbc02982410bbe 0x2a407a8001084a 0x64008823b00d6 0x2ea40f1400183c6)) (q (w 0x6400087ed0c72 0x15c00882410bbe 0x78c0fc80110fe2 0x250c0d887be8003) (w 0x1c72008c37b0eca 0x57c319873902ba 0x663bf877d132e 0x13b400c87a9095d))) (q (q (w 0x7ac0f888c713b2 0xea436581e303f2 0x43b2876f0aa2 0x2b943bf40198e2a) (w 0x7e3b686f90ef2 0x6600080190ec5 0x1de45ca80ab0ef9 0xc6000876f0eea)) (q (w 0xee5ca894f0b65 0x20ac41886a30665 0xfe29487d4807b 0x423780f50021) (w 0x1a1c37c401186f6 0x11cc06c8be30c52 0x4120890d0022 0x281a022c0010ede)))) (q (q (q (w 0x1141bd80110d0a 0x1df2008c0010ef2 0x5ac173871d08c2 0x9640b784ae808b) (w 0x1ce4460847b118e 0x1160008765008a 0xf7c02483fd13e5 0x3fc55989430bfa)) (q (w 0x1dc439c8abf1182 0x7a023c2410cee 0x2434023816d008a 0x140c1d680190482) (w 0x1db43bc876f0eca 0x22c2008c0110002 0x12243ba894b09de 0x1ce45f1892d0826))) (q (q (w 0xeb40b7816b0df2 0x1a54120890d0ee2 0x43bc801505ee 0x9b42e08774803f) (w 0x1df400f871d095e 0x43b780010ef2 0x154401880190022 0x15f43294011930e)) (q (w 0xbdc4b3856507f6 0x290c0b187488033 0x239200fc71b0dee 0x198c00f8b4f0916) (w 0xc60f381e2803f 0x78a022c1e503c5 0x27240f140478352 0x13e3c081e28093))))))))) (q (q (q (q (q (q (q (q (w 0x78a029cb0d03c5 0x5f40f140578386 0x16e08d81e280b3 0x78a037c86903c5) (w 0x103c0f140739272 0x1f635781e280ef 0x78a041c99d03c5 0x108c0f140879772)) (q (w 0x2860ed81e28133 0x78a012c02503c5 0x2240f140a3870e 0x29e0eb81e28113) (w 0x78a055c14b03c5 0x2400840af977a 0x13fa000c0010ec6 0x1d9437d863f0012))) (q (q (w 0x4c49080010ece 0x134c2b040018002 0x1b74381401189b2 0x2c43b740138f4a) (w 0xf3c1ac83c88163 0x20b460b886a816f 0x1ac4425887510ee 0x25c43640b98752)) (q (w 0x201443d880e812f 0x203440b88111006 0x20545dd80928177 0x237c036808c8127) (w 0x23f44c6406d848e 0x236408880f102e 0x1f9a065c5251191 0xa04000403f807e)))) (q (q (q (w 0x20c453e882a81a7 0xdec037851b105e 0x35600081c10a32 0x427e80df0c79) (w 0x1ef42cf8b8481b3 0x2bc035800901b2 0x704342805700de 0x29f440a40d98002)) (q (w 0x12fc29c40df9022 0x1427e846501be 0x70428c80a101b2 0x4342806f0a36) (w 0xf540a6823c81b3 0x1dd4424875305a6 0x35406c886d101a 0xea412386b111be))) (q (q (w 0x70434280a11502 0x160c22340d58002 0x4b42448485067a 0x22142e188ed01b6) (w 0x1b7c3008b011376 0x199427f8bfd164e 0xc0c31f86810d62 0xdec48182fd0752)) (q (w 0x146428d8a8106b2 0x704342806f0142 0x1be00080d505fa 0x41bd8685011d) (w 0x20bc2bd8712811f 0x1f405585db047a 0x24dc07a80450e2a 0x24169838d00ee))))) (q (q (q (q (w 0x298203bc00101a6 0x14e43de807d91a6 0x416980771462 0xf3c03a84ec8157) (w 0xd641928027078e 0xefc1b1801509de 0x2044403880d11fa 0x1ac440788151012)) (q (w 0xc0c31588cb0752 0x2bdc09d4075875a 0x416e835d0936 0x23142f5871081ab) (w 0xf3c1e380c506b2 0x287423985b317c6 0x247c1908541075e 0x36600083a90d02))) (q (q (w 0xf342a084651439 0x15d419a89250106 0x45c530813b02fe 0x40df805d052e) (w 0xe4415c849c81b7 0xadc06fc2bd0ca6 0x21d404b84bd0dd2 0x1e84436887d0eae)) (q (w 0x232c1d4863f0fc2 0x9c5a540e18606 0x1b3c1fc801b09ca 0x2124422884b1126) (w 0x3643eb876f10a2 0xc84030833901c2 0x1ac406a80db123e 0x18ac46583a90d96)))) (q (q (q (w 0xeb402e858d0606 0x237c05581b100ea 0x9e000806f048e 0x247c20085410b55) (w 0xb741ae849b16ea 0x17ea06cc001022a 0x36e47683b50c9e 0x200c3a283630d22)) (q (w 0x1d9c40388fd077e 0x1f3c3c688091022 0x237c1d48681102a 0x39618188cb048e) (w 0xa944768b270cf1 0x83450e829f08e6 0x132c37480190a36 0x3a600083a90d02))) (q (q (w 0x3ae3ee82f310e1 0x185a074c32101d2 0x125c33a8ad100c6 0xfec50e824508e6) (w 0x194c2af851b06b2 0xbdc4b384cb0dd2 0x15d405280eb0362 0x298409d817f0ace)) (q (w 0x3a414b81170dc2 0x16340d880d501c2 0x2f7c15b40a58002 0x18fc3eb885107f2) (w 0x39405280e98d96 0x2e40d883a901aa 0x2dd41c28a56814b 0xb7431d835d0936)))))) (q (q (q (q (q (w 0x29206ac001022a 0x91c46f80ab004e 0x40df805d00de 0x240c06c80d4804f) (w 0x91c46f80ab004e 0x1ac327402780de 0x285419682770cb2 0x1d141b1801b002a)) (q (w 0x1d9c403880d11fa 0x203c3e7878d1022 0xc0c465824711be 0x1a1c13b40a59206) (w 0x1f743ef86ff142a 0x3a45fe826901ae 0xea431f80a509fe 0x240c51883031196))) (q (q (w 0xeb412388df0156 0x92206cc001014e 0xea43588807088a 0x3ae15285d481cb) (w 0x428d8bef136e 0x3ce1d486b114fa 0x26c25f8a671569 0x1b34476871708e6)) (q (w 0x20c43be80f5022e 0x3de0008a310146 0x1a0407b80f302c9 0x3ce12388df0752) (w 0xb415e843902e1 0x25c15b84bd0d22 0x21b443e875717fa 0x1f843d0885d105e)))) (q (q (q (w 0x1a0431f80e901e6 0x28c418188cb0752 0x4540890301ca 0x3a61d48222805b) (w 0x9c54080d90059 0x1bc12388df0156 0xd643d940278002 0x14742da850d08e6)) (q (w 0x64265887110e6 0x4542de820d0956 0xbdc4b383030c56 0x24940bf402d8002) (w 0xd6419283cd1306 0x232c265865313b6 0x40df81b10606 0x21cc28e83b681e7))) (q (q (w 0xd4444140f781e6 0x6c407b80f990e2 0x14942708ba481ef 0x26f425e82110a46) (w 0x25c25586e91576 0x1f84436887d10fe 0xe3401680bf01ee 0xea43658681006e)) (q (w 0xbdc4b383031196 0x26644f540f78362 0x1f7c43b887905f6 0x71a07dc3a90d96) (w 0x187415b80150d5a 0x1e6442a884910e6 0x18fc07c80f30fba 0x3ce0d883a90db2))))) (q (q (q (q (w 0x12f415f85231191 0x10e421f86e90b22 0x21f443f8097056e 0x1f842bf886d109a) (w 0x3dc03a80fb01e6 0xc0c46583a90c7e 0x53400740f38362 0x3ce00480f2801f)) (q (w 0x1f9c3bf87ab01b5 0x27f432989db09ae 0x1a0426586e906a2 0x232c12388df0752) (w 0x36e00a83030c56 0x3de43986a51055 0xec432740ff81b6 0x25c09786550ca6))) (q (q (w 0x2174417877910fe 0x1a0407f87e10f42 0x3fe12388df0752 0x227207cc0f910f9) (w 0x3e407f800f801e 0xdc1c6802d017e 0xb600080f30362 0x285403282550031)) (q (w 0x205c43982690996 0x113c3f3877f1066 0x19606983031196 0x203442a861d0d59) (w 0xd440e386d50fba 0x1b6431f801500ca 0x2aec2d440658752 0xfec5bf8065012e)))) (q (q (q (w 0x3fc05f811512e2 0x3ec07c82f712ce 0x2bd437440658002 0x2403241019092) (w 0x3cc01680fb0202 0xb600081b1037e 0x65c39f86870c95 0x1a6c05f4065942a)) (q (w 0x15a436a8693054a 0x29c03288730a3a 0xc2401040f38002 0xa439987150096) (w 0x8340298633053a 0x74255865d1576 0xc05380f30fc2 0xea436c86cb0d62))) (q (q (w 0xbdc4b383031196 0x2cfc00040038002 0x1ac427789a08043 0x2014c0f70752) (w 0x10e4065400f801e 0x12f410886930097 0x2aec0768691137a 0x21b443f80970956)) (q (w 0x1a0401487e1105e 0xc0c46583a90db2 0x23b2014c2f712ce 0xa4418887d16a2) (w 0xc01080bf001e 0xea43408037071a 0xe0378027005a 0x1b540c582b70fcd))))))) (q (q (q (q (q (q (w 0x65c50a88e8801f 0x1ef408a8087014a 0x3c15282a1053a 0xc0c46583a90c7e) (w 0xb405383ad01f6 0x9c001800900de 0x2ff427f40218002 0x18fc00480211022)) (q (w 0x184a010c0030752 0x214c06d861d0072 0xb0447487e70efe 0x394008803d057a) (w 0x4541068227017e 0xa94150829d136e 0x237c1d4863f001e 0x259c1818665048e))) (q (q (w 0x34c07d802d05ee 0x2fa029c0090002 0x214444181150d4a 0x14c0518b7d1062) (w 0x2a22029c001005a 0x1bcc15b84fd022a 0x1f8400e881110fa 0xb4001802100a6)) (q (w 0x1bc1d4863f004e 0x40442540038002 0x861108000803b 0x2013c2cd0001) (w 0xb54000402d85ae 0x1be0e0800080a7 0x2052c1190001 0x45400040cb822e)))) (q (q (q (w 0x3b614c800081b7 0x2079c2950001 0x43400040f785a2 0x40e14e80008203) (w 0x2082c2a10001 0xb740004107853e 0x42e15180008213 0x6da086c29b0001)) (q (w 0x174000410f81a6 0x4460df800080bb 0x208ac2d30001 0xa5c00041178526) (w 0x46e21680008233 0x208ec7bd0001 0xcbc000400b8016 0x48e0698596823f))) (q (q (w 0x2024c0490001 0x1bf4000404f809e 0x49e0698612824b 0x2096c0d31579) (w 0x34c16441318d06 0x4d616d80008267 0x209bc2ef0001 0x26dc00041399786)) (q (w 0x16e02d8000827f 0x2033c0670001 0x2fbc00041418a66 0x1e603c80008297) (w 0x2039c0730001 0x13f400040338066 0x53e6098000829b 0x20a9ca310001))))) (q (q (q (q (w 0x1ec0004155885e 0x286050800080f7 0x2012c0250001 0x19ac00040a38146) (w 0x226044800082af 0x2053c0a70001 0x1fc000415989ba 0x2be057800080ff)) (q (w 0x1caa000c08b0001 0x11c02c408b81a6 0x27c5138564808f 0x154202cc0cf013a) (w 0x94c3a040038006 0x3204ec7e70f9e 0x39c016800d8aae 0x39c029800c813f))) (q (q (w 0x110c40a400d82b2 0x96436f86b90cf2 0x90c2038aa11846 0x27c152800d026e) (w 0xc4c3810702b2 0xf3c23985b2801b 0xcd420183cb08da 0x7244b9836f00c2)) (q (w 0xc006809f924a 0x180433c8806801b 0x155c19140d3871a 0x4da0adc02d026f) (w 0x14e073810700a6 0x4e09085d50025 0x155c1528007004e 0x101c0bf815b00a6)))) (q (q (q (w 0xa94069800d12e2 0x44400180e7020e 0x374054400d80de 0xf3c2768055086e) (w 0xcd403083cb0806 0x24940e489250106 0x26c406940278006 0x2a9c4c38027100e)) (q (w 0x24942ab81c9000e 0x1c0a003c00301ce 0x1d9c401857b0242 0xd4225823e80a7) (w 0x48436d817315a2 0x261c02980358222 0x1c12388df154e 0x36c08880cb02fe))) (q (q (w 0xc03780f50232 0x14e00180e7026e 0x194c09e83b10b65 0x203c3b388030f4a) (w 0x15612388df11fa 0xbcc49089d30279 0x154030c12109fe 0xc0298987013a)) (q (w 0x237c1d4863f0362 0x32c0bf8007048e 0x3d408c80db0222 0x12f406f405380de) (w 0x34c3a686e904b6 0x212c30088070d9e 0xe3442888490f26 0x18fc46580530fae)))))) (q (q (q (q (q (w 0x3406d83a90606 0x1bc0d880030a92 0x8404c400d8aa2 0x14e006800302b2) (w 0xc00680ed013e 0x212c367801880ab 0x35401a8aa68033 0x141128987022e)) (q (w 0x20e5e08870806b 0x20c2b48b5710e5 0x259c2b288fd006a 0x25c41fd82f70cd2) (w 0x14c4c3801900aa 0x44403781b10006 0x154400680ed041a 0x17540098806801b))) (q (q (w 0x42c15280db130e 0x1a1403c808f0206 0xd60ab80988033 0x10dc3408023003d) (w 0x1c2a00fc6630752 0x237c3b788270af6 0x9411c8247003e 0x89409c81210aae)) (q (w 0x32c07984670302 0x6401a80f501b6 0x1a1403c80570a32 0x66047800d0006) (w 0x7e0ab80990215 0x1a84035826907b1 0x261c0238a75141e 0x9c0c440258aae)))) (q (q (q (w 0x39c0538025005a 0x32c05280db01ea 0x34c001800d003e 0x283a012c019054a) (w 0x9400985d5005a 0x36c07382a501a6 0x6400f8557130e 0x3062009c003001a)) (q (w 0x1a0412c88e5086e 0x18440340258752 0x92013c9870fae 0x39c47c8aa708e6) (w 0x18404e40258472 0x177c01380250126 0x1c1d482410c7e 0x40c09f820d0302))) (q (q (w 0x4842ab80130272 0x36c05280cb130e 0x34001801f01ea 0xe00485510032) (w 0x22b436f85c7028d 0x2f840b380e300d2 0x1a1c1528109078a 0x14640ab814d023e)) (q (w 0x269400080670282 0x4ea003c68500de 0xac4b5400d8042 0x17400681588027) (w 0xa940838335001b 0x237c05580750baa 0x1144b581b1048e 0x660058003000e))))) (q (q (q (q (w 0x240c084814300fd 0x11454e8019028a 0x91c46f80ab0016 0x36200cc003000e) (w 0x1c00c81050212 0x3a442040078006 0x2c045938b3107aa 0x34c301815101c2)) (q (w 0x91c32282a50212 0x2e445382410cee 0x66181862b0b1a 0x6c400c800d020d) (w 0x13c12388df0156 0xc003800b0d0a 0x34002807c801b 0x6c400c810700ba))) (q (q (w 0x13c12388df0156 0xc003800b0d0a 0x2f4072400d8012 0x41415281091206) (w 0x191446f80ab001a 0x2c003804f048e 0x3f2003c6850006 0x210c433843f0872)) (q (w 0x2fc31782590f56 0xa9409880f7147a 0x16fa006c3a90db2 0x41c00cc20d0e2a) (w 0xc01b80f9001a 0x1a1405081b1003a 0x3c15b87e0801b 0x285447a87dc801f)))) (q (q (q (w 0x31c0e38718803f 0x8540108158804b 0x1a1c4b5809b066a 0x83425580d7004a) (w 0x3e400782a5020e 0x191400680fb00ea 0x259c1d486d9048e 0x44402e800305ee)) (q (w 0x1c05081b1003a 0x644439400d8d0a 0x8632580251076 0x66427083dd0095) (w 0x1ba42d1849f0a52 0x2aec389809710fe 0x84436883f0fc2 0xc8c4b58227064a))) (q (q (w 0x3e438a838f008a 0x1b6436586b1006e 0x17418188cb0752 0x2840d8801d0222) (w 0x147411640278d0a 0x137a01ac83b10e6 0x8442c38439127e 0x15fc04b887f0a52)) (q (w 0x1f8455d8bfd0956 0x1b2c3d0886d107e 0x259c181862b0752 0x191407d800f05ee) (w 0x240064045848e 0xf941e18872801b 0x1bac21c83990a3a 0xf42e188ed002a)))))))) (q (q (q (w 0xea434084ab0022 0xbdc4b383030c56 0x1c54493401181f2 0x2fc008820d02aa) (w 0x2841d4868101fe 0xdc00480f90d0a 0x5634280a1003a 0x14843f3861d0265)) (q (w 0x4411581790a3a 0x191407f800f008a 0xc0c31580bb048e 0x3ec0a484d701f2) (w 0x3400a80090097 0x1c05081b1003a 0xd2006c0030d0a 0xa94086401580ca))) (q (q (w 0x12ac43f879b041a 0xe3400a883f1576 0x28c34280a1006e 0x1a1c13b801e803b) (w 0x35c0868025041a 0x19140078045054a 0xea436c82470c4e 0x3ec05183031196)) (q (w 0x8b200fc6850142 0x201404688170a0e 0x28c315801f00ea 0xbdc4b3801d01f6) (w 0x1ac436c83031196 0x2434280a10752 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15771844750),(1,219),(3,139104328302707),(4,33),(5,1261707),(6,131952872210547),(7,435603305209026176930806398691878719946784),(8,2810220604971443568826867439496307336737456156),(9,70730204160208885702017159),(10,4103824442754493932798781513983107626282344545),(12,76171182126825446281519201),(13,36574175471404191230189575),(14,4237645266775610918556273110530389266098503795),(15,623994323392721291028695244897),(16,4237642525240354509167491969136422735330418720),(17,534853572365972554773314044048),(19,623994323392721303674219814944),(20,41875550224947928927269830419668008989),(22,16980091061),(23,37783211994006760236449824),(24,1368207),(25,15771967630),(27,15705055338),(28,827030388608137522873677111307),(29,76171182054774993565515806),(30,111834936401171100612542514),(31,9298140851200063881248),(34,343044507442803165791791995050117992816672),(35,98967590617230),(36,1139542660073562272),(37,41875550224951558841021948407170023456),(38,20771641865699894035115444214281109538),(39,1058470171877425290),(40,247613398103517349159771635746),(44,13651644520081872052243),(45,1058470171877277852),(47,131954281717904),(49,14564294809),(54,3948044602131592912907),(55,1925291),(57,139104396075210),(58,594281948655246788628723351584),(59,10552677152824688648363),(61,1695883),(62,76473413581726354796544146),(64,1288108110657085466),(65,128650914455651),(66,39881586497198852799296118438804840474),(67,932343540566245522),(68,1171576),(69,896300930824261719802469498886),(72,8117508748118953459857),(73,9298212961023253020722),(74,9298239996914131845217),(75,1080992561147805795),(80,138554573152482),(81,11409768568),(83,13892927608),(84,17594266632214),(85,1288168597756920001),(86,4362534944),(87,15771746438),(88,12885164062),(89,7383693401798483610300884095459404),(90,10551893424771143294983),(91,113808983597131),(92,131957100494954),(93,7342856270845887760129682026946624),(94,175926223011872),(95,1135039057962623004),(96,119989577382466984753070152),(97,4036603681094880910121575425590015564813008928),(98,114363102445713),(107,124523824041332731275378705),(113,945868085222645907),(115,1974445),(117,12684107808),(119,1288047087694594070),(120,1974305),(123,12953559197),(124,9298239943038598996010),(125,9298240005715929227370),(127,343044507442773433772194450797921000751133),(128,10537361555),(129,12617924778),(130,12617859226),(132,16980091037),(134,103366039781530),(135,163830185680906),(137,318540521099567655261988799154552022622214),(138,16980123837),(141,851233662128840758),(142,12617859219),(144,1974417),(145,198182024312340486),(146,15771943054),(147,3689583026114675408906),(148,1080930438539124768),(149,1288047087694561294),(150,3689623562909368254474),(151,1010265462141227400649450840096),(154,139100905865312),(156,12617982122),(158,1288047087694594062),(159,12617941162),(160,15772041370),(164,70730204155676696490369066),(165,139104060088490),(166,11409768594),(167,9334966838136409505953),(169,16979959978),(171,12148097178),(179,12886081569),(196,99515601338502),(198,76170369938617461734383646),(215,1139543212648169641),(260,121510599188622),(273,124523824041332732282282016),(278,4612231017211466883163),(288,428),(291,432),(293,292764214966353943),(304,563003285842886688),(347,11806461178467179749408),(374,58035412769258448464633883),(377,66524816007200),(379,420),(385,424),(386,481935743771099215),(391,238048629948448),(392,10551947481160811274251),(408,1841990940500246534),(440,1139539912234213546),(441,684599923609698330),(449,119860794843279),(454,15705055328),(468,413),(479,7084067697090454093866),(481,109412029908202684592807978),(508,1693485414172491872),(527,995414278193504406),(533,1135026959375114270),(556,1558296054712647754),(558,1558296054712582170),(560,76471494611385895008600089),(576,138553096110173),(586,1837523629186318408),(594,563013731606028348),(597,13651725653608265285682),(602,1139543212648317098),(606,13208413748962376736809),(607,139102986330258),(621,37783211994024354503131168),(624,113652235457531251960594505),(636,708131022280026413521694760974),(639,175926222979104),(640,132506990543048),(659,132505044336841),(660,563003285842821152),(680,114),(683,1974441),(707,1693419988130267192),(709,1711436585663037532),(712,11806479223652350337056),(714,10551947455322220896270),(718,299613227610234533879222730786),(721,517972787932479526),(743,544988887400448032),(746,4362567712),(747,15089887040847405711394),(760,1134973634403524704),(766,436899196801646618),(768,12885688377),(778,70730204092622452745166912),(780,3350827),(784,76170370280882236046180384),(789,3481963),(802,3547457),(808,1441218405574451232),(809,58830449360938),(813,23575307942155871548686342),(819,3514703),(825,3383643),(827,3514715),(829,409868250168680467),(834,227),(840,12987052816778052313120),(862,129207784136843),(873,864775251229229120),(875,8295815049477050233384640035700768),(884,517973337956999210),(906,1581201),(1094,3383583),(1097,7584161888),(1104,3449209),(1107,896334482500707629042877595690),(1125,3481959),(1130,7342856270845887760129676859498592),(1132,123617277192009961460531234),(1135,3547423),(1142,12987016787981905813536),(1148,1139531664017686696),(1150,1053947873639292992),(1164,1134987379708313724),(1168,12885368862),(1173,3416445),(1181,12986944727088460570656),(1189,1053905541636317214),(1203,3449203),(1205,8634058125027579117706),(1207,30226244894692669781499910),(1219,1974465),(1225,1139526716819398811),(1227,138546317778974),(1261,13208413754460270772294),(1279,1657456618898292826),(1290,108203325485551235583762470),(1299,128650578780214),(1311,124806650757288),(1333,68727329415222),(1339,1139540462124204220),(1358,8634058125027780444298),(1362,1080977166776803382),(1373,1135039055613829232),(1400,1085496716705767594),(1409,1135026960918650973),(1416,79169199742992),(1427,113262583201849),(1431,8043645193034236928064),(1450,9298240005716868702286),(1453,8043645173792313368608),(1455,119859653066784),(1461,13208765039629923311714),(1516,12987070831177367224352),(1520,14161445043),(1521,12987016787981905428497),(1525,7343088965789655503642497999257626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2419808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7400f85f107f1 0xea436c86cb0d62 0xbdc4b383031196 0x64086401d8146) (w 0x28401480bf01ee 0xe3400480a30d0a 0x7434280a1006e 0xf41ea82228033)) (q (w 0x114152810d041a 0x91c32283a9001e 0x2ec05182f712ce 0x28407d83030c56) (w 0x7400c80090d0a 0x7400c80fb11aa 0x284181862b001a 0x1e0018685000e))) (q (q (w 0x2a402180cf0cb5 0xbb45f1859508ba 0x203459787450036 0x1f3c402878d0ece) (w 0xea4340824711be 0x4242ea82410cee 0x1542006c58d054a 0x46c3ea4007800e)) (q (w 0x344768b2f056e 0x91c32282a50212 0x2042006c3a90d02 0x3432287e1056e) (w 0xfa006c2a5048e 0x5c089400f954a 0x289c09e80a913b6 0x1e143b187dd0faa)))) (q (q (q (w 0xc0c465824711be 0xea407a80d705e6 0x168a00bc12900de 0x2a44b5824b064a) (w 0x22443887e510ee 0x2ac03a80170efa 0x6c403d80f50006 0x1bc003824711be)) (q (w 0x132c5b5896a802f 0x237c09e809500d6 0x6618188cb048e 0x6200dc9970319) (w 0x11400cc01b00f6 0x9c07d807501f2 0x6c407a8003002e 0x242a8806f000e))) (q (q (w 0x4fc0a78048802f 0x11cc048401b822a 0x27fc015845d018a 0x21c0c4805f0472) (w 0x16c081811d027e 0x90400686b10cee 0x146c053807b0752 0x146400d83590a2a)) (q (w 0x6e07a86850142 0x984068840d12dd 0x13842af825509d6 0x25c43f80a90bfa) (w 0x20fc3f08abb0956 0x5442e886d0ef2 0xeb407a80370156 0x1ac4053824711be))))) (q (q (q (q (w 0xc0c46583a90d96 0x5c00d82f712ce 0x4a00ac003000e 0x4fc04381890062) (w 0x1ec0068103023a 0x1144084013814e 0x5400980fb0032 0x1c07a80030036)) (q (w 0x242a88017014e 0x2fac50a883e8027 0x2d54008809504aa 0x3c0a480a901fe) (w 0x1dc01b803b01f2 0x91c46f800701ea 0x18ac46582410cee 0x6c400980030606))) (q (q (w 0xf0c3e9401180de 0x210200ac7dd0faa 0xbcc43888310786 0x4405c88a7002a) (w 0xc0c31581b100de 0x13a008c0130006 0x8404240178d7a 0xea436c86b10e2a)) (q (w 0x20c458188ec8033 0x2ac01d801910fa 0x91c46f80f5006e 0x1a1400b83a90d02) (w 0x6600180070026 0x3408e807d0205 0x164045400d82a6 0x210405480d10072)))) (q (q (q (w 0x1df43f288310106 0x3d405c800d10fa 0x904333824711be 0xbdc4b383030c56) (w 0x4c34280170022 0x3600c8003000e 0x16409181cb0179 0x2a409e80d10082)) (q (w 0xec007804b0176 0x259c00b8019001a 0xbdc32288df0c56 0xc34282470606) (w 0x1544009800701ea 0x12fc081400d8012 0x1419a8135083e 0xdc4057803300c6))) (q (q (w 0x2b4403400580de 0x461c6800f8c02 0x32409e806b000a 0x91c1b980a911be) (w 0x163b787d701ea 0x1542009c6850141 0x4c1c683f90ad2 0x1442983a90d96)) (q (w 0x240068851000e 0x1ac0cb8124800b 0x237c465813d09ce 0x5c26482470606) (w 0x224c42480f50022 0x1dbc0028009109a 0x160018007001a 0x1e00b800b009d)))))) (q (q (q (q (q (w 0x4ac07a806b0001 0xe0c0d7400b81de 0x1cc0a58a3f008e 0x3603784b50a62) (w 0x162c2c384870099 0xafc15d892b1142 0x13fc01786410c86 0x210c402856904d2)) (q (w 0x4e3ea87911076 0x3d421a83c50001 0xd6422c845d07f6 0xf145f080e2802f) (w 0x40a08157029a 0x15541e5400180de 0x4f448c806b066a 0x120400080f50202))) (q (q (w 0x33439b8063002e 0x2234339800b0192 0x205c13484ff0c7e 0x5a000c06f15e2) (w 0x237c339800b0192 0x162c21b86e50db2 0x2e2b4847909b6 0x4c00580010fcd)) (q (w 0x145428c851b130e 0x39c006807b0d0a 0x142a8806f014e 0xc3c3b340018006) (w 0x162c4c386e51242 0x1a1428a89970a36 0x39c006877f00de 0x34000842b0aa2)))) (q (q (q (w 0x6001800501ce 0x161c23f847d0b39 0xaec49588a10b16 0xbc3208643057e) (w 0x261c300880709fe 0x1a1428a85690a36 0x3442987931092 0x1bc053883501ce)) (q (w 0xc00280010aa2 0x1a000c00501e2 0x600180010d0a 0x2102003c9870009) (w 0x424597400b96b6 0x14041e78a770b9e 0x1ba41ac851b0a4e 0xbcc406880f077e))) (q (q (w 0x29dc1e4400d8362 0x194c37483590a36 0x20c43b8a9d01d6 0x340448871102a) (w 0x11a006c07b0362 0x163401682ed0102 0x82436980228027 0x23e411c87250062)) (q (w 0x4e42ab8993010e 0x40c09f8461023a 0x91c46f8013020a 0x29c073812100f6) (w 0x2c00680a705e6 0x29dc08d85ce801b 0xd642938501079e 0x18ac285850f0a36))))) (q (q (q (q (w 0x4b42ea40138606 0x194400984ff04de 0x1bfc03682470c8a 0x1f943ea8a270f9e) (w 0x48400687d90fbe 0x400380030162 0x1c0078551000a 0x14942918050800f)) (q (w 0x12f4108843f0872 0x24c40b86210dd2 0x1e34406880f11fa 0x3618188cb1012) (w 0x8b40368525024d 0x1c0c00684bd0422 0x203c47e8093102e 0xc0c4658809101a))) (q (q (w 0x3609082f30016 0x6c429480b70ca5 0x29c441808310ee 0x261c005800d0112) (w 0x3636b87668017 0x12f42708439092a 0x2f642c58523130e 0x10ac3bf89971296)) (q (w 0x1dd43be87770eda 0x1b64465875d0ee2 0xc0c00586810d96 0x400380050752) (w 0x19442eb400b8006 0x10e424a86450b22 0x91c3e78525087e 0x8b4130852907ba)))) (q (q (q (w 0x1f543f386ff130e 0x1e143ec87df0fca 0x1c00281210016 0x442a880030002) (w 0x261c0b340078002 0x1e0028121000e 0x1400189871009 0x19ec0e681228017)) (q (w 0x18541e18311016a 0x203440788fd06c2 0x237c00587cf1006 0xc181862b048e) (w 0x13e2005c001000e 0x2b45938b1100e2 0x261c090800b16be 0xc12388df000a))) (q (q (w 0x304061400b800e 0x142405981cd0d52 0xf0c34883611276 0x1ddc3b6876b1296) (w 0x2c3b887750efa 0xea418186810c56 0x1c00285490006 0x2e2a8858d0002)) (q (w 0x2d418882190661 0x20143c68093025e 0x20543e788031012 0x1a0412388df102e) (w 0x12f446c400f8752 0x210c15b84cb025e 0x1e4441b883b107a 0x19143ea88251082))))))) (q (q (q (w 0x232c1d48681048e 0xffc04540138606 0x20c18280b50622 0xbcc581883110ee) (w 0xc0c315824711be 0x186408740178026 0xc4409784a50396 0x1f4c3f38a6b002a)) (q (w 0x5c3ec87df0fca 0x237c4c3800f0026 0x18ac1d48681048e 0x12f4006400f8606) (w 0x1dac4a58987025e 0x1dc43ba877d0efe 0x1400787630eba 0xc0c46583a90d02))) (q (w 0x400380030016 0x2400080110aa2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h88 h95 h97 h107 h112 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2419808 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 Z1224 88),(R Z2086 u43 43),Z3465⟩,⟨⟨Z336,(R (R Z4165 u121 121) u124 124),Z336,Z336⟩,Z1447,Z2339,Z3758⟩,⟨Z630,(R Z1628 u24 24),(R (R Z2697 u115 115) u124 124),Z3902⟩,⟨(R u82 (R u65 Z864 65) 82),Z1898,Z3087,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1267,(R u98 Z2151 98),Z3574⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R Z2376 u112 112),Z3803⟩,⟨(R Z670 u79 79),(R u98 Z1742 98),Z2757,(R Z3923 u91 91)⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1938 98),(R (R Z3224 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4131 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1329 82),Z2241,Z3615⟩,⟨Z497,Z1516,Z2458,Z3840⟩,⟨Z749,(R u34 Z1811 34),Z2800,(R Z3944 u91 91)⟩,⟨Z1064,Z1985,(R u63 Z3271 63),(R (R Z4028 u23 23) u115 115)⟩⟩,⟨⟨⟨Z281,(R Z4148 u121 121),Z281,Z281⟩,Z1395,Z2307,Z3670⟩,⟨Z595,Z1539,(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨Z793,Z1866,(R (R Z2934 u59 59) u61 61),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z1121 82),Z2029,Z3339,(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1228 88),(R (R Z2115 u97 97) u121 121),Z3493⟩,⟨(R Z348 u79 79),Z1464,Z2344,Z3762⟩,⟨Z634,(R u88 Z1646 88),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R u82 Z903 82),(R Z1904 u97 97),(R Z3094 u59 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3582⟩,⟨(R u65 Z441 65),Z1502,(R u63 Z2392 63),Z3813⟩,⟨Z703,Z1753,Z2767,Z3930⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1948 98),(R Z3228 u125 125),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4135 u112 112) u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1337,(R u107 Z2253 107),Z3632⟩,⟨Z512,Z1525,Z2488,Z3854⟩,⟨Z779,(R u98 Z1826 98),Z2859,Z3949⟩,⟨Z1074,(R (R Z2008 u111 111) u119 119),Z3317,(R (R Z4032 u23 23) u124 124)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4152,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1401,(R (R Z2323 u111 111) u125 125),Z3691⟩,⟨Z612,Z1545,(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z814,Z1874,Z2966,(R Z3967 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2041,Z3385,Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4075,Z88,Z88⟩,Z1239,(R u34 Z2125 34),Z3505⟩,⟨(R u88 Z395 88),(R Z1473 u61 61),Z2354,Z3784⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2736,Z3913⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z3195,Z3997⟩⟩,⟨⟨⟨Z172,(R Z4112 u124 124),Z172,Z172⟩,(R u18 Z1303 18),(R u123 (R u107 Z2210 107) 123),Z3595⟩,⟨(R u65 Z450 65),Z1507,Z2436,Z3826⟩,⟨Z720,(R u107 Z1777 107),Z2781,Z3935⟩,⟨Z1023,Z1962,(R u63 Z3246 63),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4139 u112 112) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1349,Z2281,Z3639⟩,⟨Z529,Z1529,Z2541,Z3863⟩,⟨Z783,(R u98 Z1836 98),(R (R Z2883 u24 24) u55 55),Z3954⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2013,Z3323,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z309,(R (R Z4156 u115 115) u124 124),Z309,Z309⟩,Z1410,(R (R Z2328 u111 111) u125 125),Z3726⟩,⟨Z616,(R u63 Z1557 63),Z2653,Z3885⟩,⟨(R (R Z825 u79 79) u112 112),Z1881,Z2978,(R Z3973 u79 79)⟩,⟨(R u88 Z1213 88),Z2053,Z3424,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1251,(R u34 Z2135 34),Z3525⟩,⟨(R u1 Z411 1),Z1490,Z2364,Z3794⟩,⟨Z664,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨Z926,(R u34 Z1922 34),(R Z3199 u61 61),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z185,Z4126,Z185,Z185⟩,(R u82 Z1322 82),Z2235,Z3603⟩,⟨Z486,Z1512,Z2448,Z3831⟩,⟨Z735,Z1799,Z2788,(R Z3940 u79 79)⟩,⟨(R Z1046 u23 23),Z1980,(R u63 Z3267 63),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4143,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1364 u59 59),(R Z2297 u61 61),Z3651⟩,⟨(R (R Z559 u79 79) u91 91),Z1534,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z787,Z1852,Z2920,(R Z3959 u124 124)⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2021,Z3331,(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z329,Z4161,Z329,Z329⟩,Z1415,Z2332,Z3745⟩,⟨Z620,(R u63 Z1569 63),Z2664,(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,(R (R Z3015 u121 121) u124 124),(R Z3977 u79 79)⟩,⟨(R u88 Z1217 88),(R Z2063 u112 112),Z3445,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4067,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 Z1225 88),(R u107 Z2091 107),Z3467⟩,⟨⟨Z342,(R Z4167 u124 124),Z342,Z342⟩,Z1452,Z2341,Z3759⟩,⟨Z631,Z1629,Z2700,Z3903⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1900 u97 97),Z3091,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4099 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1283 u91 91) u121 121),(R u98 Z2154 98),Z3575⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R Z2377 u112 112),Z3805⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2761,Z3924⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1331 82),Z2242,Z3616⟩,⟨Z498,Z1519,Z2459,Z3842⟩,⟨Z750,(R u34 Z1812 34),Z2802,Z3945⟩,⟨Z1065,Z1988,(R u63 Z3272 63),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z282,(R Z4149 u124 124),Z282,Z282⟩,Z1398,Z2309,Z3680⟩,⟨Z599,Z1540,Z2597,Z3878⟩,⟨Z795,Z1867,(R (R Z2935 u59 59) u61 61),(R (R Z3964 u79 79) u91 91)⟩,⟨(R u88 Z1156 88),Z2031,Z3341,(R (R Z4047 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 Z1234 88),Z2117,Z3495⟩,⟨(R Z376 u24 24),(R Z1469 u61 61),Z2345,Z3763⟩,⟨Z643,(R u88 Z1649 88),(R (R Z2722 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u82 Z907 82),Z1905,(R Z3096 u59 59),Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3589⟩,⟨(R u65 Z443 65),Z1503,(R u63 Z2396 63),Z3816⟩,⟨Z713,Z1765,Z2768,(R Z3931 u112 112)⟩,⟨(R u88 (R u82 Z1007 82) 88),Z1955,(R Z3229 u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4136 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1342,(R u107 Z2258 107),Z3633⟩,⟨Z513,Z1526,Z2499,Z3858⟩,⟨Z780,(R u98 Z1827 98),Z2871,Z3951⟩,⟨(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z3318,(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z300,(R Z4153 u115 115),Z300,Z300⟩,Z1403,(R Z2324 u111 111),Z3697⟩,⟨Z613,Z1546,(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨Z815,Z1875,Z2968,(R Z3969 u79 79)⟩,⟨(R u88 Z1210 88),Z2043,Z3392,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4076 u121 121),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1242,(R u34 Z2128 34),Z3517⟩,⟨(R u88 Z399 88),Z1478,Z2361,Z3786⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R u82 Z914 82),(R u34 Z1912 34),Z3196,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z175,Z4113,Z175,Z175⟩,(R u18 Z1306 18),(R u123 (R u107 Z2212 107) 123),Z3596⟩,⟨(R u65 Z452 65),Z1508,Z2437,Z3828⟩,⟨Z721,Z1779,Z2782,Z3936⟩,⟨Z1032,Z1965,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4140 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1352,Z2283,Z3641⟩,⟨(R Z536 u43 43),Z1530,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z784,(R u98 Z1839 98),(R (R Z2884 u24 24) u55 55),(R Z3955 u115 115)⟩,⟨(R u82 Z1107 82),Z2016,Z3325,(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z315,(R Z4157 u115 115),Z315,Z315⟩,Z1412,Z2329,Z3733⟩,⟨Z617,(R u63 Z1560 63),Z2654,Z3886⟩,⟨(R (R Z827 u79 79) u112 112),Z1882,Z2991,(R Z3974 u79 79)⟩,⟨(R u88 Z1214 88),Z2056,Z3432,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1254,(R u34 Z2137 34),Z3553⟩,⟨(R u1 Z414 1),(R Z1494 u95 95),Z2365,Z3799⟩,⟨(R Z666 u79 79),(R u98 Z1736 98),Z2753,Z3918⟩,⟨Z937,(R u98 Z1932 98),(R Z3200 u61 61),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4127 u115 115),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1323 82),Z2236,Z3604⟩,⟨Z489,Z1513,Z2450,Z3833⟩,⟨Z745,(R u34 Z1801 34),Z2789,Z3941⟩,⟨Z1051,(R Z1982 u55 55),(R u63 Z3268 63),(R (R Z4025 u23 23) u112 112)⟩⟩,⟨⟨⟨Z244,Z4144,Z244,Z244⟩,(R Z1366 u59 59),(R Z2299 u61 61),Z3661⟩,⟨Z565,Z1535,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z789,Z1854,Z2922,Z3960⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2025,Z3333,(R Z4043 u91 91)⟩⟩,⟨⟨⟨Z330,(R Z4162 u121 121),Z330,Z330⟩,Z1432,Z2333,Z3747⟩,⟨Z621,(R u63 Z1572 63),Z2665,Z3899⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,(R Z3016 u121 121),(R (R Z3978 u79 79) u121 121)⟩,⟨(R u88 Z1218 88),Z2064,Z3460,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1226 88),(R u107 Z2094 107),Z3488⟩,⟨Z345,Z1453,Z2342,Z3760⟩,⟨Z632,(R Z1630 u24 24),Z2707,Z3904⟩,⟨(R u18 Z894 18),(R Z1901 u97 97),(R Z3092 u59 59),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1285 u91 91) u121 121),(R u98 Z2157 98),Z3578⟩,⟨(R u65 Z437 65),Z1500,(R u63 Z2385 63),Z3806⟩,⟨Z701,Z1746,Z2762,Z3925⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R (R Z3226 u125 125) u128 128),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4133 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1332 82),Z2243,Z3619⟩,⟨(R Z509 u66 66),Z1520,Z2460,Z3847⟩,⟨Z777,(R u34 Z1813 34),Z2804,Z3946⟩,⟨Z1070,Z1997,(R u63 Z3273 63),(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z287,(R Z4150 u124 124),Z287,Z287⟩,Z1399,Z2311,Z3684⟩,⟨Z606,Z1541,(R (R Z2615 u55 55) u59 59),Z3879⟩,⟨Z796,Z1868,(R (R Z2938 u59 59) u61 61),(R Z3965 u79 79)⟩,⟨(R u88 Z1158 88),Z2034,Z3359,(R (R Z4048 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4073 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,(R u34 Z2119 34),Z3496⟩,⟨(R u88 Z391 88),(R Z1470 u61 61),Z2348,Z3764⟩,⟨Z650,(R (R Z1655 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),Z3177,Z3987⟩⟩,⟨⟨⟨Z141,Z4109,Z141,Z141⟩,(R u18 Z1297 18),Z2166,Z3591⟩,⟨(R u65 Z446 65),Z1504,(R u63 Z2398 63),Z3817⟩,⟨Z718,(R Z1768 u43 43),Z2776,Z3933⟩,⟨(R u88 (R u82 Z1008 82) 88),Z1958,(R u63 Z3235 63),Z4016⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4137 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1343,(R (R Z2275 u112 112) u124 124),Z3635⟩,⟨Z518,Z1527,Z2511,Z3860⟩,⟨Z781,(R u98 Z1828 98),(R Z2880 u55 55),(R Z3952 u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),Z3319,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z302,(R Z4154 u115 115),Z302,Z302⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z614,Z1548,Z2647,Z3883⟩,⟨Z817,Z1877,Z2969,(R Z3971 u79 79)⟩,⟨(R u88 Z1211 88),Z2044,Z3412,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4077 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1247,(R u34 Z2131 34),Z3522⟩,⟨Z401,Z1479,Z2362,Z3787⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3915 u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z3197,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z176,(R Z4124 u112 112),Z176,Z176⟩,(R u82 Z1316 82),(R (R u107 Z2218 107) u111 111),Z3598⟩,⟨Z455,Z1509,Z2439,Z3829⟩,⟨Z723,(R u107 Z1790 107),Z2783,(R Z3938 u124 124)⟩,⟨Z1043,Z1971,(R u63 Z3265 63),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4141 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1355,Z2285,Z3642⟩,⟨(R u107 Z542 107),Z1532,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z785,(R u98 Z1840 98),(R u88 Z2901 88),Z3956⟩,⟨(R u82 Z1109 82),Z2019,Z3327,(R Z4040 u91 91)⟩⟩,⟨⟨⟨Z318,Z4158,Z318,Z318⟩,Z1413,Z2330,Z3735⟩,⟨Z618,(R u63 Z1563 63),Z2655,Z3895⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z3010,(R (R Z3975 u79 79) u115 115)⟩,⟨(R u88 Z1215 88),(R Z2058 u112 112),Z3437,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4091 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1256,(R u98 Z2145 98),Z3560⟩,⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),Z2374,Z3800⟩,⟨(R Z667 u79 79),(R u98 Z1739 98),Z2755,(R Z3919 u79 79)⟩,⟨(R Z938 u23 23),(R u98 Z1936 98),(R Z3201 u61 61),Z4007⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R u82 Z1325 82),Z2239,Z3613⟩,⟨Z491,Z1514,Z2453,Z3835⟩,⟨Z747,(R u34 Z1802 34),Z2793,Z3942⟩,⟨Z1053,(R Z1983 u55 55),(R u63 Z3269 63),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z275,Z4145,Z275,Z275⟩,(R Z1367 u59 59),(R Z2300 u61 61),Z3663⟩,⟨Z588,Z1536,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z790,Z1855,Z2932,(R Z3961 u79 79)⟩,⟨(R u82 Z1119 82),Z2026,Z3335,(R (R Z4044 u91 91) u115 115)⟩⟩,⟨⟨⟨Z332,(R Z4163 u124 124),Z332,Z332⟩,Z1437,Z2335,Z3749⟩,⟨Z622,Z1606,Z2670,(R Z3900 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1893,Z3085,(R (R Z3979 u79 79) u124 124)⟩,⟨(R u88 Z1222 88),Z2070,Z3463,(R Z4063 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4070 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1227 88),(R u107 Z2103 107),Z3489⟩,⟨(R Z347 u79 79),Z1455,Z2343,Z3761⟩,⟨Z633,(R Z1631 u24 24),Z2710,Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u97 97),(R Z3093 u59 59),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4105 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,(R u98 Z2158 98),Z3579⟩,⟨(R u65 Z440 65),Z1501,(R u63 Z2390 63),Z3810⟩,⟨Z702,Z1752,Z2763,Z3928⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R (R Z3227 u125 125) u128 128),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4134 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1334 82),(R Z2247 u43 43),Z3620⟩,⟨(R Z510 u66 66),Z1521,Z2461,Z3848⟩,⟨Z778,(R u34 Z1815 34),Z2805,Z3947⟩,⟨Z1072,(R (R Z2005 u111 111) u119 119),(R u63 Z3274 63),(R (R Z4031 u23 23) u121 121)⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1400,Z2320,Z3686⟩,⟨Z607,Z1542,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z797,Z1872,Z2965,(R Z3966 u79 79)⟩,⟨(R u88 Z1161 88),Z2040,Z3384,(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4074,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1236,(R u34 Z2122 34),Z3498⟩,⟨Z392,(R Z1471 u61 61),Z2349,Z3773⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3912 u115 115)⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3194,Z3988⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4110,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1299 18),(R u123 (R u107 Z2204 107) 123),Z3593⟩,⟨(R u65 Z449 65),Z1506,(R u63 Z2402 63),Z3823⟩,⟨Z719,(R Z1770 u43 43),Z2779,(R Z3934 u115 115)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z1959,(R u63 Z3236 63),(R (R Z4017 u23 23) u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4138 u112 112) u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1344,Z2276,Z3637⟩,⟨Z524,Z1528,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3861⟩,⟨Z782,(R u98 Z1829 98),(R (R Z2881 u24 24) u55 55),Z3953⟩,⟨(R u18 Z1094 18),Z2011,Z3321,(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z305,(R (R Z4155 u115 115) u121 121),Z305,Z305⟩,Z1407,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z615,Z1552,Z2652,Z3884⟩,⟨Z820,Z1880,Z2977,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u88 Z1212 88),Z2047,Z3417,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1248,(R u34 Z2134 34),Z3524⟩,⟨Z406,Z1481,Z2363,Z3789⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),(R Z3916 u124 124)⟩,⟨Z917,(R u34 Z1917 34),(R Z3198 u61 61),Z4002⟩⟩,⟨⟨⟨Z184,Z4125,Z184,Z184⟩,(R u82 Z1319 82),Z2223,Z3602⟩,⟨(R Z484 u2 2),Z1510,Z2446,Z3830⟩,⟨Z725,(R (R Z1795 u97 97) u115 115),Z2787,Z3939⟩,⟨(R Z1044 u23 23),(R Z1979 u55 55),(R u63 Z3266 63),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4142 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1363 u59 59),Z2294,Z3644⟩,⟨(R u107 Z547 107),Z1533,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z786,Z1850,(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2020,Z3328,(R (R Z4041 u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4160 u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1414,Z2331,Z3739⟩,⟨Z619,(R u63 Z1566 63),Z2656,Z3896⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,(R (R Z3013 u121 121) u124 124),(R Z3976 u79 79)⟩,⟨(R u88 Z1216 88),(R Z2059 u112 112),Z3439,(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1260,(R u98 Z2148 98),Z3572⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),Z2375,Z3801⟩,⟨(R Z668 u79 79),(R u98 Z1740 98),Z2756,(R Z3922 u23 23)⟩,⟨(R Z940 u23 23),(R u98 Z1937 98),Z3223,Z4008⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1328 82),Z2240,Z3614⟩,⟨Z492,Z1515,Z2456,Z3837⟩,⟨Z748,(R u34 Z1810 34),Z2794,(R Z3943 u23 23)⟩,⟨Z1063,(R Z1984 u55 55),(R u63 Z3270 63),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z277,Z4146,Z277,Z277⟩,Z1394,(R Z2302 u61 61),Z3665⟩,⟨Z590,Z1538,(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨Z792,Z1860,(R (R Z2933 u59 59) u61 61),(R Z3962 u79 79)⟩,⟨(R u82 Z1120 82),Z2028,Z3337,(R Z4045 u91 91)⟩⟩,⟨⟨⟨Z333,Z4164,Z333,Z333⟩,(R (R Z1442 u91 91) u124 124),Z2337,Z3756⟩,⟨Z628,Z1618,Z2673,(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1894,Z3086,(R Z3980 u79 79)⟩,⟨(R u88 Z1223 88),Z2083,Z3464,Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
