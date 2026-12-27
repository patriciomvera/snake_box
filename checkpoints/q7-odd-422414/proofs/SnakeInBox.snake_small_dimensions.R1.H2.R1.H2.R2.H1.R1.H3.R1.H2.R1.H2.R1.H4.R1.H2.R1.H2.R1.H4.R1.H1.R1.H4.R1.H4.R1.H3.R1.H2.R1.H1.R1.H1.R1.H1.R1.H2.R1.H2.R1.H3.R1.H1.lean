import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2082973 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657893703776) (lf 155655) (lf 155655)) (lf 90068884532266470469812234) (lf 13893198023) (lf 7986798679)) (node (lf 25840603750411) (lf 133603213598867) (lf 119311441748119) (lf 3162419)) (node (lf 47830836371463) (lf 1548349) (lf 1008927826794610844) (lf 13087473688)) (node (lf 35736342749213) (lf 127008023044231) (lf 129207851638955) (lf 102266795671606))) (node (node (lf 2582715319200744800263) (lf 26941189349391) (lf 14027448465) (lf 8255332459)) (node (lf 1187857) (lf 252231819058266134) (lf 66526426882073) (lf 3162443)) (node (lf 3246879176145877778452) (lf 1581121) (lf 15101272273) (lf 113260167282716)) (node (lf 88521223381137) (lf 14564335817) (lf 7449731119) (lf 117660227125306))) (node (node (lf 110511187370119) (lf 96768768688294) (lf 102158438002440724053245970) (lf 1056879)) (node (lf 1204243) (lf 66524816023607) (lf 123709622493337) (lf 3309935)) (node (lf 32437539397651) (lf 581699) (lf 958565) (lf 14362001438)) (node (lf 811043) (lf 129206509478091) (lf 4501537042520553046066) (lf 136352327729216))) (node (node (lf 13624500363) (lf 105564995960976) (lf 14832804051) (lf 3260681)) (node (lf 1243039678253408274) (lf 16711622809) (lf 67076383916058) (lf 13087408144)) (node (lf 103914654638235) (lf 1745097) (lf 13282128667113555558440) (lf 15704342563)) (node (lf 126455515504774) (lf 15906480331) (lf 136905641320661) (lf 16644595832)))) (node (node (node (node (lf 1138823) (lf 15704342629) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 1712209) (lf 66528440164409)) (node (lf 43433863667727) (lf 2007219) (lf 14430134423) (lf 3277117)) (node (lf 100615582834823) (lf 35738221912093) (lf 15034138830) (lf 126454038577176)) (node (lf 53328528793625) (lf 1646665) (lf 129207784521898) (lf 113261912113206))) (node (node (lf 10134610055) (lf 61026049810471) (lf 15101206729) (lf 8255266875)) (node (lf 97316511015053) (lf 531454995955236886) (lf 53332287234073) (lf 3277145)) (node (lf 119307817394327) (lf 576496490458316848) (lf 1013430876934635680) (lf 126454307012636)) (node (lf 123708011454621) (lf 14564270217) (lf 15906513073) (lf 128655343566906))) (node (node (lf 109961364447366) (lf 1450033) (lf 1089987672217763986) (lf 70376932425838)) (node (lf 5570256915) (lf 66524816023577) (lf 136904298930329) (lf 3342709)) (node (lf 3959676955) (lf 1630403) (lf 61029808136231) (lf 15704342558)) (node (lf 56628003282983) (lf 927853687049044106) (lf 134706483716307) (lf 14362894422))) (node (node (lf 24740957921293) (lf 11289668611578869858322) (lf 16443449557) (lf 3277077)) (node (lf 117108257235091) (lf 67624059232307) (lf 6510321741) (lf 9664503824)) (node (lf 103914654638221) (lf 47834058006599) (lf 136904835915977) (lf 102266258800686)) (node (lf 2751782921) (lf 14832738445) (lf 16443662549) (lf 126457662455886)))) (node (node (node (node (lf 1597579) (lf 133056342933606) (lf 1597579) (lf 1597579)) (lf 128655344099466) (lf 53331750395921) (lf 4722911483302723125304)) (node (lf 113809185431687) (lf 1548437) (lf 1777753) (lf 3195205)) (node (lf 118209782145159) (lf 12953559227) (lf 576514084792107088) (lf 10469228572)) (node (lf 35736342732825) (lf 7047094345) (lf 15906726093) (lf 126456051843126))) (node (node (lf 13355901063) (lf 495422350444281894) (lf 8265082710607389065360) (lf 15906611389)) (node (lf 114910844559497) (lf 101167352135846) (lf 136903762043093) (lf 3342691)) (node (lf 7969714099905612644488) (lf 106115557171361) (lf 106994141352965631956762658) (lf 286750)) (node (lf 123708011454609) (lf 5302231115) (lf 15839396016) (lf 13087801408))) (node (node (lf 9597722763) (lf 26941189333009) (lf 6241820755) (lf 3162371)) (node (lf 14161191059) (lf 12953526455) (lf 9150562459341049888920) (lf 83572547584016)) (node (lf 102265051635858) (lf 598083) (lf 128108608643271) (lf 12214255651)) (node (lf 88859811120685952419553314) (lf 6241755211) (lf 134156727894194) (lf 1597541))) (node (node (lf 112710479126669) (lf 12282388627) (lf 65426915254355) (lf 3227941)) (node (lf 17044108140563) (lf 549471593488007194) (lf 53332555702301) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 47834057990151) (lf 61030076604459) (lf 113261375242286)) (node (lf 3825541129) (lf 61028197556295) (lf 2007253) (lf 123159664394326)))) (node (node (node (node (lf 2617319431) (lf 136355683172466) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 114912858316945) (lf 136905574121656)) (node (lf 927820697673220230) (lf 1499191) (lf 66526963769431) (lf 3162439)) (node (lf 963870385950048390) (lf 12953559197) (lf 576514084523606048) (lf 102265050841116)) (node (lf 53330676293661) (lf 7047028745) (lf 7449960527) (lf 105565599039546))) (node (node (lf 40133852274697) (lf 97318524510375) (lf 7718232147) (lf 15839494332)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 136903762043081) (lf 3342697)) (node (lf 7969822190145161560200) (lf 106115490054304) (lf 133056612294850) (lf 12885426206)) (node (lf 1008911880453030032) (lf 5302214667) (lf 67627817787443) (lf 12885729344))) (node (node (lf 11476787339) (lf 106114751783057) (lf 7852466261) (lf 3293443)) (node (lf 12013756563) (lf 136902151184567) (lf 8255152203) (lf 100065222246416)) (node (lf 3394471143134332141588) (lf 11953940565911115726914) (lf 127558852821158) (lf 13825064995)) (node (lf 127005338427527) (lf 5436448781) (lf 2007157) (lf 15705071722))) (node (node (lf 1171471) (lf 16308920467) (lf 531473140380385302) (lf 3211559)) (node (lf 47832447000599) (lf 103366643826858) (lf 123709890863261) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 113812943986823) (lf 4501501008774590709802) (lf 126455514972206)) (node (lf 58827831877675) (lf 495439394686681102) (lf 8121147447) (lf 133055269191766))))) (node (node (node (node (node (lf 548871) (lf 133055940280416) (lf 548871) (lf 548871)) (lf 102816082649227) (lf 13893197967) (lf 7986798647)) (node (lf 43432789794827) (lf 1515699) (lf 14564384967) (lf 3277107)) (node (lf 47832447049751) (lf 35738222026797) (lf 1843415) (lf 113259898847256)) (node (lf 53328528793629) (lf 7896134315035445444742) (lf 129758144512202) (lf 105565330604086))) (node (node (lf 9597689991) (lf 61026184060971) (lf 15101206733) (lf 1007731)) (node (lf 2951623176328392572936) (lf 531455546046693414) (lf 66526963769429) (lf 3342667)) (node (lf 3246879176145877778440) (lf 35738222010417) (lf 15101272225) (lf 117658213859356)) (node (lf 106113677893785) (lf 15638077641) (lf 13503516619794991923246) (lf 123157785346106))) (node (node (lf 110511187435657) (lf 96768768688270) (lf 133605092925651) (lf 1007735)) (node (lf 3422724115) (lf 66524279136281) (lf 136903762026649) (lf 3178869)) (node (lf 3959660571) (lf 614467) (lf 1892455) (lf 15033171998)) (node (lf 1315106069726691362) (lf 129206375243915) (lf 4501537042520552914994) (lf 13825065027))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 16443416787) (lf 3244301)) (node (lf 1243039678521843730) (lf 136902151184537) (lf 67075712827418) (lf 113259361976336)) (node (lf 121506840682651) (lf 1745101) (lf 13282196222757233557544) (lf 16241279011)) (node (lf 126456052375686) (lf 14832771277) (lf 16712114419) (lf 117661569302606)))) (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 102266259726474) (lf 53331750412365) (lf 4722911483303528562776)) (node (lf 96216999387275) (lf 1548473) (lf 118211661586583) (lf 3326269)) (node (lf 118207768879239) (lf 1423171021246398492) (lf 1843297) (lf 128653061865496)) (node (lf 35736342749201) (lf 5436416071) (lf 1941613) (lf 117659958689846))) (node (node (lf 11208351879) (lf 61026049810447) (lf 123709085524113) (lf 1007675)) (node (lf 88520417992841) (lf 101717107957911) (lf 66526963769369) (lf 3293529)) (node (lf 119307280507017) (lf 576496490458316832) (lf 1859683) (lf 128653330300956)) (node (lf 106113677861009) (lf 15638012041) (lf 15638077617) (lf 133053390143546))) (node (node (lf 1138699) (lf 35737416622125) (lf 1089988771729391762) (lf 8658034785)) (node (lf 5570453523) (lf 66524279021593) (lf 136903761928345) (lf 3252619)) (node (lf 102814874558611) (lf 1663171) (lf 4353927054535982596166) (lf 16241279006)) (node (lf 30239724199943) (lf 1053954476615417994) (lf 134706483716275) (lf 15033172035))) (node (node (lf 9887797121271134789642) (lf 11289920813158002606098) (lf 16443482325) (lf 3293461)) (node (lf 10537345173) (lf 549472143847866410) (lf 6510321693) (lf 126453501706256)) (node (lf 121508719763613) (lf 56630151028807) (lf 16712016073) (lf 105564793733166)) (node (lf 7046766631) (lf 15906480269) (lf 16712114389) (lf 128656685744206)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 53331750363153) (lf 136905641238745)) (node (lf 113811198713999) (lf 2007229) (lf 53332287348821) (lf 3260741)) (node (lf 963853893275631750) (lf 12685107357) (lf 436899747296051232) (lf 10469269532)) (node (lf 53328528777241) (lf 5436416009) (lf 15906726093) (lf 128655075131446))) (node (node (lf 13356032135) (lf 495422350444281870) (lf 1728595) (lf 16376496348)) (node (lf 114910844690577) (lf 101167352135830) (lf 119311441764505) (lf 3178857)) (node (lf 7969822190145161576596) (lf 106115557105825) (lf 133606435250403) (lf 11677319198)) (node (lf 1008894837687255184) (lf 58829174317131) (lf 15570960560) (lf 113262583201856))) (node (node (lf 10403029131) (lf 35737416622097) (lf 7852433491) (lf 3187075)) (node (lf 10403111059) (lf 12416639129) (lf 9150593986187708924056) (lf 85771570872336)) (node (lf 102265051635850) (lf 630851) (lf 128108608643239) (lf 12482723875)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 134156727763122) (lf 15435874371))) (node (node (lf 112159850864778) (lf 16308953267) (lf 531473140380483654) (lf 3260709)) (node (lf 17044108140551) (lf 103916399648939) (lf 15101305045) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 98531217785703672605851654) (lf 4501501009324950700106) (lf 117659421818926)) (node (lf 7046897705) (lf 495439944778072134) (lf 8121147507) (lf 14362124374)))) (node (node (node (lf 4764803079) (lf 4094009357) (lf 14027448521) (lf 136905573990584)) (node (lf 927837190414786698) (lf 31339772796967) (lf 53332287348761) (lf 3211591)) (node (lf 1253401) (lf 1581245) (lf 15101305049) (lf 105563585773596)) (node (lf 53328528744465) (lf 14027399367) (lf 7449960495) (lf 12482797626))) (node (node (lf 9740205152083120300038) (lf 97318524510351) (lf 5839151123) (lf 134156258083004)) (node (lf 7674638256168252850316) (lf 1515577) (lf 119311441666201) (lf 3342701)) (node (lf 1269787) (lf 106115489988768) (lf 827491) (lf 548894)) (node (lf 319523) (lf 58829174300683) (lf 64329148424243) (lf 126456722931776))) (node (node (lf 13624270987) (lf 12953460911) (lf 5973385237) (lf 3326211)) (node (lf 14161240211) (lf 136901614297241) (lf 67076383981642) (lf 102264245534736)) (node (lf 3394471143134332141580) (lf 1646787) (lf 127558852591782) (lf 14362001443)) (node (lf 127005875298439) (lf 6241755149) (lf 1675403390463279188) (lf 16241279043))) (node (node (lf 25840603766799) (lf 102816619585683) (lf 531472590289027094) (lf 3326247)) (node (lf 30238650327059) (lf 103366643826842) (lf 15101304989) (lf 102264782405656)) (node (lf 1318945) (lf 127008023060679) (lf 130307900334283) (lf 128654538260526)) (node (lf 32438747488267) (lf 14027448523) (lf 7986896999) (lf 136353804124246))))) (node (node (node (node (node (lf 548875) (lf 136354475212896) (lf 548875) (lf 548875)) (lf 129205167055019) (lf 13893165199) (lf 7986667575)) (node (lf 25840603750407) (lf 1548467) (lf 14564384919) (lf 3178809)) (node (lf 100615582834835) (lf 35738222026781) (lf 1843407) (lf 117657945423896)) (node (lf 18144022437905) (lf 8486430125394151096454) (lf 129758144512170) (lf 12214362166))) (node (node (lf 11208302727) (lf 61026184060967) (lf 123709085556881) (lf 8255332411)) (node (lf 2951695242168969052172) (lf 531455546046693398) (lf 53332287332377) (lf 3211601)) (node (lf 88520954929289) (lf 70922862534705) (lf 15101206689) (lf 123155772080156)) (node (lf 123705863938201) (lf 14027399305) (lf 15906709713) (lf 12483076154))) (node (node (lf 83572548509830) (lf 96768768655502) (lf 133605092909203) (lf 1007727)) (node (lf 5570207763) (lf 35737953443865) (lf 136904298930377) (lf 3277173)) (node (lf 2080595987) (lf 680003) (lf 61029942616135) (lf 827422)) (node (lf 1368103) (lf 129206509461643) (lf 4501528034770401509426) (lf 13826023502))) (node (node (lf 1155085) (lf 32439284424723) (lf 14295916693) (lf 3326221)) (node (lf 86321931657363) (lf 1116998273120780440) (lf 1810525) (lf 117657408552976)) (node (lf 86322065875085) (lf 116561924391106) (lf 16712016103) (lf 16643981347)) (node (lf 3288670247) (lf 15906513101) (lf 16443662549) (lf 123159127523406)))) (node (node (node (node (lf 1597575) (lf 16643981413) (lf 1597575) (lf 1597575)) (lf 128655344124075) (lf 53331750412361) (lf 4722911483303528562744)) (node (lf 113809185431691) (lf 1515669) (lf 14430036119) (lf 3350935)) (node (lf 118209782161559) (lf 12953559227) (lf 53332555800657) (lf 133051108442136)) (node (lf 53328528793617) (lf 5973286983) (lf 1639370194458083372) (lf 123157516910646))) (node (node (lf 13355835527) (lf 61026049777679) (lf 14027399313) (lf 16443613405)) (node (lf 97316510998665) (lf 101717107859607) (lf 103972048106303450790821912) (lf 3318163)) (node (lf 119309428072601) (lf 576496490458251296) (lf 63229100089443) (lf 133051376877596)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 15839592656) (lf 136351925076026))) (node (node (lf 5033517067) (lf 26941189365777) (lf 1744981) (lf 8658034753)) (node (lf 3025491222364862709779) (lf 11511308769138242404392) (lf 9150593986187843240136) (lf 3187075)) (node (lf 102814874558603) (lf 1728707) (lf 4353927054535982596134) (lf 16643981342)) (node (lf 56628540203047) (lf 1679437) (lf 133605898215603) (lf 15033983072))) (node (node (lf 86321394720907) (lf 11289920815357025861650) (lf 9003002018649834406036) (lf 3178789)) (node (lf 117108525703317) (lf 549472143847866394) (lf 6241755165) (lf 128652524994576)) (node (lf 121506572181645) (lf 56630687899719) (lf 136355080093896) (lf 11677491246)) (node (lf 3825606697) (lf 1695823) (lf 2040053) (lf 133054732320846)))) (node (node (node (node (lf 106662426919046) (lf 133056611369066) (lf 106662426919046) (lf 106662426919046)) (lf 4094009387) (lf 12396576851988690042896) (lf 136904835801273)) (node (lf 113811198697611) (lf 2007189) (lf 66526426882133) (lf 3293509)) (node (lf 963870386017198226) (lf 1548475) (lf 576514084792107040) (lf 95667980976156)) (node (lf 35736342732817) (lf 7047159881) (lf 1941709) (lf 133053121708086))) (node (node (lf 7305658333200028598407) (lf 495422350444249102) (lf 5839167571) (lf 16376496316)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 123709622509769) (lf 3211625)) (node (lf 7969822186296669536392) (lf 106115288670369) (lf 128658297348290) (lf 12214255646)) (node (lf 1008911880453062808) (lf 7181279307) (lf 129757943038128) (lf 117660629778496))) (node (node (lf 11476770955) (lf 35737416605713) (lf 5704933397) (lf 3227907)) (node (lf 12013723795) (lf 16711622839) (lf 6241804363) (lf 9663922192)) (node (lf 102264984453258) (lf 696393) (lf 128108608413863) (lf 12885426211)) (node (lf 100617059360903) (lf 5167996941) (lf 1099011914909499570) (lf 15436636262))) (node (node (lf 112160656171146) (lf 12550824083) (lf 396364601467912214) (lf 3309861)) (node (lf 30238650343447) (lf 103916399648923) (lf 123709890928797) (lf 10200793112)) (node (lf 8117414157133615939724) (lf 98531217821732469624815622) (lf 4501501009324950700074) (lf 123156980039726)) (node (lf 1400875) (lf 495439944778072078) (lf 8121147495) (lf 126458199326806)))) (node (node (node (lf 4764917767) (lf 7315365933) (lf 114912858284177) (lf 136904768684216)) (node (lf 927837190414786694) (lf 65424767508531) (lf 66526426882121) (lf 3227975)) (node (lf 48932092846101) (lf 12953559197) (lf 15101305041) (lf 10469531676)) (node (lf 53330676293657) (lf 14564270279) (lf 7449927759) (lf 13087752250))) (node (node (lf 9740205152083657170950) (lf 97318524477583) (lf 63227757748243) (lf 1056891)) (node (lf 7674638256168252850312) (lf 35737953558569) (lf 136903762043033) (lf 3162479)) (node (lf 32437673631771) (lf 106115221553312) (lf 860261) (lf 1597470)) (node (lf 352291) (lf 7181262859) (lf 65428660052019) (lf 128655746220096))) (node (node (lf 11476885643) (lf 11879702673) (lf 7852433429) (lf 3350935)) (node (lf 14161436819) (lf 12953526425) (lf 50583038410778) (lf 105562780467216)) (node (lf 3394471141484863324172) (lf 1745091) (lf 127008761233574) (lf 15033172003)) (node (lf 100067236438150) (lf 14027432139) (lf 1675405039932047444) (lf 16241942642))) (node (node (lf 43432789811215) (lf 133603213631667) (lf 14564384979) (lf 3244331)) (node (lf 47830836371475) (lf 103366643761306) (lf 14832803997) (lf 105563317338136)) (node (lf 18144022470681) (lf 127008023109831) (lf 130307900334251) (lf 133052584837166)) (node (lf 58827831894059) (lf 14027448519) (lf 7986896983) (lf 15033213024))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874405) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 936862535504150670) (lf 2039929)) (node (lf 43432789794823) (lf 1466517) (lf 119311441649815) (lf 3211577)) (node (lf 118207768879251) (lf 33539064438813) (lf 1761487) (lf 123155503644696)) (node (lf 35736342749209) (lf 8486466154191170060422) (lf 129758144315562) (lf 13087719478))) (node (node (lf 13355786375) (lf 61026184060943) (lf 14027432081) (lf 1007723)) (node (lf 2951695242168969052168) (lf 531455546046595094) (lf 66526963769417) (lf 3162451)) (node (lf 101715631349911) (lf 292766964886405152) (lf 123709890896033) (lf 10469810204)) (node (lf 106113677893777) (lf 15638143177) (lf 15906709681) (lf 126456320278586))) (node (node (lf 109960827576454) (lf 96218677297294) (lf 963886882651390098) (lf 974959)) (node (lf 3422773267) (lf 66524816023593) (lf 123709622395033) (lf 3309941)) (node (lf 2080595979) (lf 811075) (lf 57731273252903) (lf 15435874334)) (node (lf 30239724216359) (lf 1053955576194228418) (lf 4501537041969656250418) (lf 14362001475))) (node (node (lf 15944059559947) (lf 63225878470707) (lf 14832836821) (lf 3178773)) (node (lf 10268876947) (lf 1531963) (lf 6510321749) (lf 123154966773776)) (node (lf 121506572230797) (lf 1630279) (lf 15638257865) (lf 100067235512366)) (node (lf 3825541159) (lf 15906611405) (lf 2007283) (lf 13825253454)))) (node (node (node (node (lf 1204363) (lf 128658296356966) (lf 1204363) (lf 1204363)) (lf 128654538793098) (lf 53331750412305) (lf 4722911483303528431672)) (node (lf 96216999387271) (lf 2007225) (lf 972895731106496662) (lf 3178821)) (node (lf 118209782145171) (lf 106115557187741) (lf 70925010313305) (lf 136349643374616)) (node (lf 53330676293663) (lf 5973352521) (lf 1941739) (lf 12214640694))) (node (node (lf 11208417415) (lf 216198623455920142) (lf 15101206673) (lf 16443613373)) (node (lf 97317584773257) (lf 100617327796375) (lf 123709622509781) (lf 3162467)) (node (lf 6789122479188201341064) (lf 576496490189815840) (lf 106993846205060452603936802) (lf 136349911810076)) (node (lf 123708011454617) (lf 1663051) (lf 15839592624) (lf 12885450816))) (node (node (lf 2730307288387953983499) (lf 35737416622121) (lf 5973385299) (lf 8657838145)) (node (lf 10403094675) (lf 11511308765289750265880) (lf 8265118743802991411352) (lf 3219847)) (node (lf 85772310036618) (lf 1859779) (lf 4353927053985891008550) (lf 11677319203)) (node (lf 56628003266567) (lf 5436448843) (lf 134156727894226) (lf 827459))) (node (node (lf 112710479093899) (lf 12550856883) (lf 1761367) (lf 3195173)) (node (lf 1237015) (lf 549472143847800858) (lf 53332555767837) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 1925227) (lf 13087653934)) (node (lf 7046832169) (lf 61028331806795) (lf 16712114389) (lf 136353267253326)))) (node (node (node (node (lf 1105927) (lf 136355146301546) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 14027448525) (lf 136905574121688)) (node (lf 113811198697607) (lf 1098981675520901268) (lf 53332287348809) (lf 3342661)) (node (lf 963870386017198214) (lf 12685107357) (lf 576514084792041504) (lf 100066027552796)) (node (lf 53328528777233) (lf 5973286921) (lf 7449960551) (lf 136351656640566))) (node (node (lf 13745036271623) (lf 495421800352890894) (lf 7718215763) (lf 16376365244)) (node (lf 7674566190327676371080) (lf 101167352037526) (lf 136904298930391) (lf 3309929)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 133056343859394) (lf 12482723870)) (node (lf 1008911880453062800) (lf 7181295691) (lf 1990771) (lf 123158187999296))) (node (node (lf 10403045515) (lf 35737416572945) (lf 6241853525) (lf 3285391)) (node (lf 14161207443) (lf 106115288719513) (lf 8255152211) (lf 95667175669776)) (node (lf 1286173) (lf 827465) (lf 127558852821190) (lf 548899)) (node (lf 127005875364007) (lf 6241787981) (lf 133605831098546) (lf 15704342595))) (node (node (lf 112160656195725) (lf 16308986035) (lf 531473140380483606) (lf 3326245)) (node (lf 47830836387863) (lf 102816351084699) (lf 15101305037) (lf 95667712540696)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 4501501009324950503466) (lf 11677769774)) (node (lf 32438747504683) (lf 495439944778039310) (lf 8121147479) (lf 128657222615126)))) (node (node (node (lf 4765048839) (lf 1433647) (lf 15101206735) (lf 1121530463204868280)) (node (lf 927837190347636870) (lf 65424767508519) (lf 48934106505241) (lf 3293511)) (node (lf 48932092846089) (lf 1548445) (lf 15101304993) (lf 13087506460)) (node (lf 53330676293649) (lf 15638012103) (lf 7449927727) (lf 113262180548666))) (node (node (lf 84122371432583) (lf 96218744414351) (lf 7718199315) (lf 1056887)) (node (lf 7674638256168252833928) (lf 35737953558553) (lf 136904298930389) (lf 3285391)) (node (lf 2080612379) (lf 1597507) (lf 893029) (lf 13825064990)) (node (lf 417827) (lf 99740291179273090748661770) (lf 4501537042520553046098) (lf 133053792796736))) (node (node (lf 13624369291) (lf 12953460881) (lf 14564368595) (lf 3227913)) (node (lf 1220629) (lf 16711688377) (lf 67076383981594) (lf 9664225296)) (node (lf 3394471143134332092428) (lf 1679561) (lf 1908841) (lf 15435874339)) (node (lf 126456052433063) (lf 14832738507) (lf 16712114419) (lf 16643981379))) (node (node (lf 43433863553039) (lf 133602945163411) (lf 119311441748167) (lf 3309867)) (node (lf 30238650327047) (lf 102816283967642) (lf 14832738461) (lf 10201096216)) (node (lf 18144022470673) (lf 127007486173319) (lf 130307900137643) (lf 136351119769646)) (node (lf 90068884478223274941366282) (lf 14027448463) (lf 7986896951) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152a40dc3a106c9 0x1ec119481d8bea 0x2086129832e903f 0x155a411c18f065d) (w 0x12ec1b248258a66 0x20a60c78518904f 0xa8a415c62b0c91 0xd3c2c1482d8582)) (q (w 0xaca418c34b105f 0x67c28c48338576 0x106420e8364906b 0x20e61028246906f) (w 0xada41dc1cd0461 0x146241ec10903aa 0x17242c1483f8812 0x210e13e82f89083))) (q (q (w 0x211639982050e6d 0x1fd2423c0ef0565 0x1fea424c5f50bee 0x212642488130c02) (w 0x212e3bf85f70ee5 0x21362fb86050f2d 0x21343fd85f90f15 0x17d42fc8790909f)) (q (w 0x1e5c301881290a3 0x7f4119485390a2 0x63c0c586e690ab 0x2166140801490af) (w 0x19b4340c6cd0d01 0x15b242dc1c304d6 0xd9242ec39f0aaa 0x16c2c3485f882e)))) (q (q (q (w 0x163c2d648618486 0x21962b285ae90c7 0x1594433c1d70ab1 0x21a63b587830f76) (w 0x174a435c4bd0c39 0x163c2c1486d8bbe 0xc7418b879890df 0x21ce2b5861690e3)) (q (w 0x13fc27e85df06ca 0x21d63d887c10f7e 0x4e243bc7c90029 0x193c39c48798576) (w 0x21ee0d281a30e86 0x21f60a5814d0029 0x1e8a43fc3170f45 0x52440c7990c9e))) (q (q (w 0x1f3400a48838f62 0x221e3ce8014910b 0x222627b84f306c9 0x902413c4b3104d) (w 0x3c0a8488b83ae 0x17e43c4415182a6 0x34c08c41538fde 0x1ed43028782911b)) (q (w 0x1cd43028740911f 0x224e3c380149123 0x1ed43c582c10ff5 0x225e0eb82b8912b) (w 0x1e343c584990f2d 0x226e25e861a9133 0x1e343db82c11009 0x1a1c367866e913b))))) (q (q (q (q (w 0x17dc40246878386 0xb6c159489f8fe2 0x9b432b86829143 0x1a3c1ac46578ce6) (w 0x1e842fb87ac9147 0x1d042fb874c914b 0x1cd42fc874c914f 0x70c32e86769153)) (q (w 0x19de1ac86970cbb 0x22ae1018095048d 0x1324456c5df0c35 0x22c618882fa915f) (w 0x22ce17d805d05f1 0x1efa45ac2050b0d 0x1f0245bc7c10be6 0x201245cc7830bf2))) (q (q (w 0x1efa45dc78d0bf2 0xcda45ec7b50bfa 0x177c2e848bf84b6 0x230e29985849183) (w 0x137a462c5330bad 0x177c30b48c78872 0x232e2b287469193 0x1d32466c5650fe9)) (q (w 0x16c2467c7430c96 0x192c3e048d18b2a 0x193440248d38f6e 0x1e5a469c8d30c9e) (w 0x1de246ac78d0c96 0xd241c348d78aca 0x189c31587a891b3 0x23760eb855a91b7)))) (q (q (q (w 0x1cfa46fc1d7048d 0x2042470c7470b3a 0x16643a448e38872 0xc1439448e58e7e) (w 0xc143d548e78f4e 0x80c12348e98e5a 0x1cdc455801491d7 0x10e43df48ab8e7a)) (q (w 0x1dac2d087b291db 0xd241a7855c91df 0xb3e34382ce91e3 0x1dbc00a4687901a) (w 0x1f8c2ce87f491e7 0x23de3e2801491eb 0x23e63a5852d0e91 0x204a47dc13f0e49))) (q (q (w 0x90a47ec7ff0c96 0x240604a88ff8406 0x16c42d783a30ad9 0x18042fd87f89207) (w 0x241e13782f8920b 0x9ec1594909861a 0xe9c2d9490b820a 0x12643bf490d8742)) (q (w 0x166c400490f8ee6 0x159c1d649118eea 0xbec3d149138836 0x245e250860e922b) (w 0x183a48cc26705d9 0x99c2e0491b8956 0x247e1248232923b 0x2486141828b05f5)))))) (q (q (q (q (q (w 0x1942491c20f05fd 0x1c33689258d9a 0x157c30649278386 0x24ae07a82a69253) (w 0x1a496c2530465 0xaa2328c6530ca2 0xb0c48d465384c6 0x24be124832c9237)) (q (w 0xa9a498c3010655 0x9241974933838a 0xafc160870e926b 0x1eb40fe877e926f) (w 0x1d9c160876a9273 0x24f6161860e9277 0xbc249fc41b06c9 0x17c2c4494184ce))) (q (q (w 0xe8c218494380ba 0x16224a2c5af0b62 0xcba4a3c05900b6 0x163c2c249498582) (w 0x25362ec85c09297 0x14024a7c3050655 0x99c151495188d6 0x1764180863692a7)) (q (w 0x255e2c7863292ab 0x25663d882c10fc1 0xa924adc1cd0469 0x257e161895d81ea) (w 0x18da4b0c2670549 0x18ca4b1c4e50bb2 0x18da4b2c6390526 0xc0417649678636)))) (q (q (q (w 0x25ae2ec863492d3 0xa8a4b6c5670b59 0xc04196496f84c6 0x1a3c36686a692e3) (w 0x25ce2ec860e8d4f 0x1842350c6cd0d41 0xc4431b49758abe 0x25e6250861092ef)) (q (w 0x155a4bdc2c30f81 0x119c1b2497d86ee 0x26062b685ac92ff 0x260e25784b506c9) (w 0xae24c2c4c506c9 0x11841b2498784c6 0x185c147861c9313 0x263617d87989317))) (q (q (w 0x263e2af81cd0a99 0x15ca4c8c2670b85 0x78415c49938a56 0xcf4145833a932b) (w 0x1c492868e932f 0x994493492586b2 0x266e21483649333 0xbfa4cec27d0571)) (q (w 0xc0431c499f84fa 0x268e23486329343 0x1c8a4d2c5df0c65 0x11ac2e749a78286) (w 0x26ae182832c9353 0x14524d6c63d0655 0x1ec36c49af8936 0x195c0e149b18ece))))) (q (q (q (q (w 0x11da4d9c5b90caf 0x139428a49b58c86 0x246e2fc891a936f 0xaca4dcc27d0bad) (w 0x17cc32449bb84e2 0xec41dc8924937b 0x270629985ce937f 0x186a4e1c13d05dd)) (q (w 0x193419549c58516 0x27262b285b2938f 0x13824e5c1a30671 0x10d449249cd8292) (w 0x13041b249258876 0x157c2d949cf898e 0xb2419786110492 0x261625f898493a3))) (q (q (w 0x13824cdc4231335 0x274e31383b7027e 0xbe24eac3b70af1 0x14624ebc2890526) (w 0x126c23c49d9881e 0x126423949db81ee 0x277e2d0864893bb 0xefc32d868d0d45)) (q (w 0x17d432446a3800e 0x278e13e85d093c3 0x27962e782890bad 0x173a4f3c2730ba1) (w 0x97c19e49e98bd2 0x27b607c847893d7 0x27be36b807d07f1 0xfd24f8c2fb0ed1)))) (q (q (q (w 0x27d603e89f3881e 0x186a4fbc4090b65 0x40c23c49f98506 0x27f64fc85d293f7) (w 0x267a4ffc4eb0a29 0x103428c4a018412 0x281625585149407 0x11e2503c55f0a95)) (q (w 0xb744f54a0986de 0x63c37b86d70ed6 0x282e0bd8189031a 0x1de4506c59d0c91) (w 0x284618b8714941f 0xc3c4e54a1389d6 0x1a5e34b8358942b 0x272a50bc1330ded))) (q (q (w 0xcc2ac4a19863a 0x287608686f69437 0xcaa50fc52b1039 0x102428b4a21833a) (w 0x28962d286169447 0x2162513c18d0a31 0x14ac2a54a298412 0x28b616e833c9457)) (q (w 0x1452517c13f0e65 0xb6c30d4a31833a 0x28d6250893c9467 0x184251bc1af0671) (w 0x222431b4a399276 0x28f6248861c9477 0xe1e2838387080d 0x145251fc6010c91))))))) (q (q (q (q (q (q (w 0xbc0f04a418922 0x11e2521c2b10566 0x291e37b8a4581ee 0x1bda524c14909bd) (w 0xdbc2394a4b85b6 0x1abc366868e949b 0xebc26d468f86b2 0x1a5435686c6949f)) (q (w 0x1452528c3590bb6 0xb7c30d4a53921e 0x295e06b82b294ab 0x279a52cc20b0b11) (w 0x271431b49e78bc6 0x126c5258766938b 0xcc1c14a4b8c0a 0x157252dc5570ab2))) (q (q (w 0x5241774a5d86fe 0x29862b2861694bf 0x137a531c1dd0ab9 0x13942884a658276) (w 0x29a61d7858694cf 0x13fc38a81930a29 0x1922535c9a509ca 0x5241784a6d8c06)) (q (w 0x29c6019848e94df 0x174a539c2db056d 0x29de2f18a7584e6 0x173a34ac69506b1) (w 0xdbc40e4a798a56 0x299e533863894f7 0x145253ec4270b61 0x108c4c04a7f8312)))) (q (q (q (w 0x2a0e14286349503 0x2a162c785df0ba6 0x52409f8a110ed1 0x192426c83f49423) (w 0x1f4543c51709b3 0x1dfc3258733031a 0x2a2e32585109513 0x1dd436b859d1511)) (q (w 0x105c4cd84270ee2 0x1dfc4c085f50812 0xd943bc858f150a 0x1f41fb4a898ede) (w 0x1a9e3538358951b 0x1b5a547c32d0ed5 0x63c0c6876b04be 0x2a4e197876a9523))) (q (q (w 0x273254ac1030549 0xdbc2a549cd8c56 0x18ac0a184e0952f 0x2a6e076846c9533) (w 0xf2254ec18f0a29 0x2a7e2c2858300c2 0x1dac49d82c91439 0x287627986329277)) (q (w 0x2a8632587750bca 0x2a2c551c4e50c65 0x243c545c9810812 0x2a143bf8a1d0eea) (w 0x2a242f2858f1512 0x18cc2728516954b 0x2a844c084091416 0xcda550c7330efe))))) (q (q (q (q (w 0x17945504aa78602 0x2a1455285030eea 0xbea542c58f1512 0x22243194a89861e) (w 0x2a9629989e49543 0x15942d64a85950a 0x2aae09f84de9553 0xac2556c2bf065d)) (q (w 0x186a557c2b3005e 0xd3c29b4ab185b2 0x111e1a684468a6f 0x11221c1c3490705) (w 0xd2c1e44449869a 0x112e1a6844a8793 0xf2a1c2c3490709 0xd2c1e343cb8696))) (q (q (w 0x7fe0de81fe878f 0x176a2b0c53d0ac1 0x193c41445db8a82 0xdd61a083749053) (w 0x8021dfc343077d 0x14f42b14201837a 0x17762a085dc8ac7 0x9aa136c1bf04d9)) (q (w 0x6fc134426b837e 0x163629f858c84d3 0x74a220c3450881 0x6ec0e841d38376) (w 0xdce1a0837283a3 0x14ba298c1c10a61 0xddc48941c18382 0x244e325891a8a5f)))) (q (q (q (w 0x1a1a42dc1bf10b5 0x15044d946878eca 0x1a8e1a186a29237 0x14524d9c343137d) (w 0xd1449249bf8c9e 0x2ace30289fa924b 0x192255ac49b13d9 0x192c5334ab78c0a)) (q (w 0x196632c800694cf 0x1a32dc65b000d 0x19b40e140078caa 0x19b633781c28cab) (w 0x70a337c6710385 0x19d40e146718ce6 0x19ce34883588387 0x168a1acc69306b1))) (q (q (w 0x1af42d146758d82 0x1a4636686ae8b47 0x168a349c6cd0d31 0x1b3c33645a38d9a) (w 0x19ce36786728cdb 0x197a34cc6cb0d39 0x1b2c003465f8d96 0x19be365866e800f)) (q (w 0x19c2330c6bf0cc1 0x1afc1ac46718d7e 0x19ae356866a86b3 0x1aaa34ec6ad0d3d) (w 0x1ab432c469f8d5a 0x1a5635686948cb3 0x19ea332c68d0cc9 0x1a34345467b8d1a)))))) (q (q (q (q (q (w 0x196e346865a8d17 0x702298c3470a61 0x14ec29841c1868e 0x70629d81c08a63) (w 0x52346c34f0a69 0xcfc00a46ab869e 0x1ab639e8014867f 0x52357c7d50029)) (q (w 0x1c7c00a46bd8fba 0x1b063f080148d7f 0x52365c7d90029 0x17e441646cd8dc2) (w 0x1b860df891a8d9f 0x2a82416c18d13b1 0x163c542836508c6 0x185c540491b8ede))) (q (q (w 0x11cc2a584910abe 0x10cc2c785d10a56 0x1de43008a851236 0x127424a869493b3) (w 0xf742ef89809503 0x163c4ec85c90b06 0x246c1b1844701ba 0x1dc41b7859d150a)) (q (w 0x1de428187730a0a 0x1d9c081847a9237 0x541c0844693b3 0xa3c1594ab981ba) (w 0xe0c2e8855d03ba 0x111c00580d701ba 0x140c28283c906c6 0x14cc461858300c2)))) (q (q (q (w 0x246e2c78a851236 0x173c22380dd0ba1 0x2af62cb86489577 0x136a55fc6270c91) (w 0xf9c2d84ac1876e 0x2b162ca8aa09587 0x1741074ac78ede 0x2c06b89949593)) (q (w 0x2b2e0a782fa932b 0x248e00780db1245 0x138a566c14905d9 0x2b460a48acf876e) (w 0x26a2569c6011579 0x118c2eb49a988c2 0x28442714ad58ba2 0x17942e784330c6e))) (q (q (w 0x1dbc29a83651352 0x14143b883b70e66 0x2b5e48d877b0c4e 0x27924f7c1b113dd) (w 0x2b6648d876f0a6a 0x111c06e899513b1 0x2b5c1b18ad90866 0x1dc4399860106de)) (q (w 0x1de428185050ee6 0x27662cc8abe932b 0xcaa56bc5990c91 0x2b5c3bd4ad98592) (w 0x2b762f08a6095b7 0x138c2b9843314f1 0x18dc50e8a110b16 0x1dbc1b288890bca))))) (q (q (q (q (w 0x1dc41db85990e66 0x246c3bd86270a0a 0x287606b84469237 0xce253cc1db056d) (w 0x178c30c4adf861a 0x2b8e49a85b095c3 0xce2572c5f90c91 0x162c4c94ae785ba)) (q (w 0x2bae0fa89d695d3 0x2bb617d8ac905f1 0x16ca419c2631065 0x18e2577c565125e) (w 0xaec5534af18622 0x2bce3148648954f 0x2bd607b89b50c91 0x246e48d85e7158d))) (q (q (w 0x1382563c52d0b7d 0x10fc4d94a2f945e 0x1ccc21c8aaa95ef 0x1c5427285030ee6) (w 0x1dbc1b2862309ea 0x137a555c91b0efa 0x17fc3244af98b76 0x2bf6281877295f7)) (q (w 0x2a5a57fc14309bd 0x3dc23b4a978b2e 0x18da581c4a11603 0xb2450b4b05862e) (w 0x285e3b582bb1276 0x2c0a583cb010e65 0x2b6c3b84b098872 0x2c262f98b089617)))) (q (q (q (w 0x2c360d786f70e66 0x52587c5f3160d 0x98c4234b118056 0x2c4e31189bc908f) (w 0x296a58ac30d15cd 0x16fa58bca9f0b4a 0x2c6e2958b198bb2 0x1dec2c78b170c66)) (q (w 0x19242ce85990ef2 0x10e431185f30ede 0x1ae258bc7710ee6 0x140c58b46b98cb6) (w 0x1dfc55585050a52 0x2c3a58bc91b0efa 0x1df43b984390922 0x29343bc4b0f9236))) (q (q (w 0x130458786f6963b 0x1dbc1b28b17095e 0x163c54f44af8efe 0x40407e89b28983) (w 0x192427183f108f6 0x6943998715027e 0x1ddc250849d0dee 0xfc42394b0f8e9e)) (q (w 0x1c5409f864909c6 0x2c5e58781a50e66 0x2c7e19589550c1d 0x2c3c58b8b070ded) (w 0x1dc431185f30872 0x1ad42b04b078a0a 0x2c1c57e4b0f8cda 0x1df43b78365089a)))))))) (q (q (q (q (q (q (q (w 0x10e45264afd9236 0x1dfc57e84ae949b 0x2bf63108648895f 0x1922583c2bb065d) (w 0xedc1f94b178c4a 0x26f43bf4b218b32 0x2c962f7861a9647 0x18da593c6230c91)) (q (w 0x17ac4e24b298516 0x12bc25f8aab1657 0x18ca257c76f06ca 0x17f43244aab944a) (w 0x18e41498956965b 0x188c26d4b2f8b2a 0x25942ca84ae9663 0x160a599c4af09ee))) (q (q (w 0x82c2c24b3587be 0x2a8c31c85c91426 0x17245454b3789ca 0x2a142c7877f0a66) (w 0xf0c59b8a4e9517 0x10cc5458a9f0b06 0x1dbc585858f150a 0x2a8a545c84b0efa)) (q (w 0x173a585c5950bce 0x17942218aa315d2 0x2ce63b78b0b06ca 0x1dac59dc199137d) (w 0x18d427f87150636 0x2cf62f385950c66 0x29d2220c6a70881 0x1a9e1b285e50886)))) (q (q (q (w 0x17e43b38b39167a 0x1dbc2cc83b715ae 0xf0c2c14a758efa 0x2cde5518b370b92) (w 0x17244c083e312ad 0x293c2c14b3f8a66 0xd9459b8b3f149f 0x163c54284330886)) (q (w 0x1dfc3b78a750ef6 0x29d63b88a8b0efa 0x284e2728a130c71 0xf7c545c5e712ad) (w 0x163c3b78a9f0b06 0x2cfc4c48956966f 0x163c5428b370b92 0x1dbc53a86270ef6))) (q (q (w 0xfbc2884a758efa 0x2c8a5a0c64909b6 0x163c4b24b238c46 0x2c8c2cc877b1687) (w 0x1dc45a3c4e5168b 0x7ce0f985609693 0x10242d88a910e65 0x163c548c5110a2a)) (q (w 0x2d2e59185990ef6 0x29d43b887751692 0x13944b24a758eea 0x13fc1b24b498b1e) (w 0x2d3e31c8b4d89fa 0x63c38a876b063a 0x18d25a8c76f0306 0xcbc1808a17052a))))) (q (q (q (q (w 0x92412f876b065a 0x102420785b10dae 0x2d443994a178a2e 0x2d3c38a4b538b1e) (w 0x1ccc3b7813f1422 0x2d4c50b4a1189c2 0x2c4c2cc877b0b1e 0x1dfc4878771168e)) (q (w 0x2d4e21984da942f 0x2a142998433149d 0x1dec1db8a10949f 0x17d43bc8a11949e) (w 0x264c2e74b558c92 0xedc2f2844316af 0x163c2ca877b06ca 0x1dc45aa876f0b16))) (q (q (w 0xd9459f8b3696ab 0x163c59fca850886 0x1dbc5aa86270ef6 0x285c3be877f121e) (w 0x1dec2998b3696ab 0x1dc42ce85990ef2 0x17942218a9a96b3 0x2d76585836496b7)) (q (w 0x1394275871516b6 0x285c3be8b5916aa 0x29d448784ab0dee 0x285e3bf87750ede) (w 0x2b6a53ac65d0d75 0x1dfc2f98b558b1e 0xc7c31a4b5f8c46 0x268e23389a296c3)))) (q (q (q (w 0xc6c51c810d0569 0x27c215ac28b050a 0xfbc270813b0286 0x27c631a8a670512) (w 0x157c4f882b50999 0x1c542c185ad0aa6 0x134c27f83df07c6 0x1dec4d1836512ca)) (q (w 0x2c4c2ce85990ef2 0x1dbc2f9862316be 0xad6248877f0eea 0xedc2f2845f16ad) (w 0x16543bd83650c4e 0x27c63b7858b0b1e 0x268c1b284911679 0x1df45ac876f13e2))) (q (q (w 0x285c3b88775056a 0x28e62cc8b12856b 0x1df45ac89f10ee1 0x27c44d18b5c93e3) (w 0xad42728b450efa 0xad63b8876f142e 0xc744e5c2dd1395 0x1ccc0c7876b13e3)) (q (w 0xd7c1b089650a02 0x1bdc28582b50b1e 0x155a50bc77f0956 0xbea533c37b0ace) (w 0x285c28b4b3d8512 0x5ec28b4a1787da 0x285e2cc877b142e 0xad40d08a2f0e29)))))) (q (q (q (q (q (w 0x103c2d686d70ace 0x163c50b840907de 0x16743bc850b07da 0x1bdc59185990ef6) (w 0x1cca15ac77f0956 0x10cc26f4a179416 0x2c8e12f833a945f 0xad45a54b45863a)) (q (w 0x2d2e18e876a856b 0x1df215acb470569 0x2a7a508c2b51422 0x14cc5334b4786be) (w 0xe7c1cd85ac96af 0x16c41d185ae8737 0xa3c14a813496b3 0x82c01282770ba2))) (q (q (w 0x23cc1c0810b0aba 0x2a7c54283c3088a 0x230c2998b570b06 0x2d54324859d0ef2) (w 0xfb43b78ad70ef6 0xad43be890f0922 0x2d563bf84ab0dee 0x1a9e3b785950d4d)) (q (w 0x17345aec2d30565 0x1a9c533837b091e 0x1a9e08687790efa 0x23cc1c081db0ab9) (w 0x2a7c54283c3088a 0x1dbc2998b570b06 0x1a9c50887788787 0x2d542fa85f90ece)))) (q (q (q (w 0x243c3bf84ab0dee 0x982508c2b50922 0x173421682b305ae 0x159c533848f0b5a) (w 0x1a9c508839b16b2 0x17e43bc8767021a 0x243c2488b550bea 0x12ac37b82b50efa)) (q (w 0x2d1c52746a78efe 0x16ca508c76f0a66 0x16541b24b5584be 0x2d7e3b7844d16af) (w 0xad43be8aa5141d 0x2b6c3538b410866 0xf0e2c783c29683 0x136c0648b5f0881))) (q (q (w 0x3263b6877709c2 0x102c064899314cd 0x1a9c2c58511081a 0x1dec1db85f70c8e) (w 0x1de42fc87670786 0x2d04425877f0bea 0x2a441f682b50efa 0x14cc2c140c98d4e)) (q (w 0x1a9e22185ce8787 0x15cc2958a671671 0x162c2c7877b076e 0x1a9e2f286a69327) (w 0x1302548c5db0c15 0x19242cc877b0a66 0xfb43b787791616 0x283406482b50efa))))) (q (q (q (q (w 0x32432389928983 0x130442585f50ef2 0xad615a877d0efe 0xad4260c31f0c71) (w 0x324275871509ca 0xad62f385d08193 0xb1c0e1499384e6 0x1b0c2af8a909673)) (q (w 0x1de429886910aae 0x7cc3074b418a56 0x19cc35a81f38c16 0x2d8e0c7832a96bf) (w 0x2d962ae839f0ab1 0xcaa5b3c31105f9 0x21044ab4b698576 0x190c23948418b1e))) (q (q (w 0x255c2e48b3696d7 0xf0c1ef8a9e8b93 0x172c31a4b378a66 0x2dbe1f6850896db) (w 0xa1417e4b718a16 0xe9c4314b7385fe 0x9dc2e84b758742 0x2de62998b778bce)) (q (w 0x123c124893b065d 0xe6c5ac8a170ed6 0x18e4542831116ea 0x1dfc1f6858f0b92) (w 0x189c3bd862b0ed2 0x2dc406486230efa 0x163c3b78b3e8b93 0x285e0a682fc9277)))) (q (q (q (w 0xfb449d4b3f8412 0x189c3bd86230efa 0x18d249dcb710192 0x2dee2c78b718bce) (w 0x1404311877d062e 0x24ec1b0850b06be 0x1da4313877b0b92 0x1bda064c0c90c56)) (q (w 0x172624884c71602 0x24ee24884c7148d 0x291e1e4800f088d 0x248a580c4331639) (w 0x16544b2492381ba 0x2a7c2b38536963b 0x2b6c5bec58f10c6 0x1dfc2f9876f0852))) (q (q (w 0x188c1f68b3306be 0x2cce3be80c90eea 0x218a5bfc27d0561 0x16643bc877b0ace) (w 0xdc450f4b818b3a 0x26cc2c1855f0ef2 0xebc2c788631422 0x13843bd84350876)) (q (w 0x1c5409f89d309be 0x1d3c3bb84e509f6 0x140c3b9838907da 0x246c2148b810e66) (w 0xedc5a085728e9f 0x1dec21a836f0b16 0x2dd42e4893b0b5a 0x14a4248839d074e))))))) (q (q (q (q (q (q (w 0x1dcc2db877f0e9e 0x2e0439985031096 0x1dd4599891b0852 0x29ec3bc45c98192) (w 0x2a7c59b855f0a56 0x2dd42c788630a52 0x2e042e486270ef6 0x1dfc1f6876f0852)) (q (w 0x1dcc599891b06be 0x172606487750a06 0x246c2148b810c91 0x1dd4281884b1666) (w 0x2a2c3bd474f8192 0x1d3e599874f0c4e 0x192249dc3b707e9 0x147c2e449b38bee))) (q (q (w 0x32606487750e9e 0x2bba2e4c58f15c5 0x17ec324474f9446 0x1de42fd8a0c9423) (w 0x287e16c8336941b 0x18ca53dc03303b9 0x29ec2ab4a8b8b2a 0xa0c15b4a7b8ab2)) (q (w 0x3f423d4aef8572 0x16442c1443d887a 0x2d062b583649667 0x2e0e25c84b106c9) (w 0x296a5c2c5690aad 0xd925c3c557073a 0x262a5c4c4cb0986 0xf8c40d4b8b8aca)))) (q (q (q (w 0x15ac4c5481b88ce 0x2e3e2c885ac971b 0x20fa5c8c5ed12ad 0x15945ba85ad16a2) (w 0x186241fc4910b1e 0x18da5a8c5ed05aa 0x2e562f68b93862a 0x186a5cbc27b0571)) (q (w 0x2e6e2f78b9985aa 0xc4c5cec26f05f5 0x2e865c580c8973f 0x16743be86231421) (w 0x2e42508cba10ef2 0x163c2c18a9f07be 0x15945074b918ede 0xd841b184ae9743))) (q (q (w 0x2e8e2a88582895f 0x218a5d2c0f90ecd 0x10dc57b4ba79336 0x2ea62a982b695ef) (w 0x26fa5d5c5650191 0x9bc1594bad8922 0x185630a8ba8975f 0x1ccc508883f0191)) (q (w 0x2e1c2418556907f 0x1dbc5d5883f0a72 0x20fe3ba8a1107da 0x2832526c5fb1499) (w 0x20fe3be8623107e 0x1dcc2fe86231741 0x2844064883f096e 0x266c5c74a0d8efa))))) (q (q (q (q (w 0x1dbc4c284af171f 0x283450880c9107e 0x12dc3b985fd15b6 0x1df43118a11107e) (w 0x163c52744af8192 0x180423e8772907f 0x2a1241fc83f0ef2 0x14cc1ce8b8708fe)) (q (w 0x2e6223fc76f104a 0x190c26d4a0d8bc6 0x163c551883e89b7 0x20fe32183a7150a) (w 0x1de43018b510ecd 0x177c1f6883f08fe 0x2cdc4d2483f941a 0x1d9a508c76f0b1e))) (q (q (w 0x28443bc8603107e 0x20fe06484af07da 0x150c29a8b530b9d 0x1daa527c76f11ae) (w 0x103c36b8b551462 0x26fa288c5110812 0xc7c38a4a31833a 0x2b6e27284eb0c6e)) (q (w 0x2a8a26dc43309b5 0x14d42e784db0b2a 0x1dec1db876f0a86 0xc74510876a89b7) (w 0x13ac31b87150602 0x186428882bb09ca 0x12f437b84db11ae 0x177c248876f1706)))) (q (q (q (w 0x235a26dc4af0192 0x18143b38b510c02 0x1dd406484db0ee6 0x190c52744db907e) (w 0x177c30b877b076e 0x177c56d80c9095e 0x1dd406484af09b6 0x124428c44db907e)) (q (w 0x20fe0848a788a23 0x283a46bc27d05f5 0x136c25783ed08fe 0x178c13b85d2941f) (w 0x164c53586f69443 0x1dd43b78b83097a 0x293e25780c90922 0xe9c5088b011509))) (q (q (w 0x28463b9849107da 0x132c37b827d1749 0x11e42198a850ba6 0x12443158b6b0ed2) (w 0x11fc3bc836f141e 0x177c26d83ed1422 0x293c3b984af0192 0x166426d8abe88ff)) (q (w 0x11fe23f84db8ef6 0x18d23b4c5e314c1 0x136c2c78a0f8516 0x12bc23f85df0c36) (w 0x15ac464447f8192 0x12bc48d84c509b7 0x1862064c0c908fe 0x10e4239447f8bb2)))))) (q (q (q (q (q (w 0x28462ca8b88895f 0x152a527c3c106c9 0x79433b4a6b8a5a 0x2a8e231836494f3) (w 0xefe45186a1077d 0xd92350c56503c1 0xb8c5494b018bd6 0x95c32e4a938576)) (q (w 0x2d56170861a96a7 0x2dae30e82db14f5 0xdca55ecabd0ef1 0x7623b8473003a) (w 0x1332597cb2f06c9 0x2e662c78b751346 0x1a6a599c3c11665 0xd84280469b8ce6))) (q (q (w 0x2e9618882f89743 0x1dd25d4c3df12fd 0x105c49f4bab8a2a 0x2dd44d18364927f) (w 0x11845424bb18b1e 0x14d44d44a8592ae 0x28941b289a5150a 0x15ac530876f082e)) (q (w 0x1332542c5df0c2e 0x25f25d9c35f06c6 0xa0417f497d8ace 0x2dae2b28b6a976b) (w 0x2ede24d86f7157a 0x2b9a5dcc53316d5 0x62437b8ae782f6 0x185a5ddc18f0ed6)))) (q (q (q (w 0x2c0430d4bbd8ad2 0x14dc5498b33177f 0x16c42b2856b0492 0x1dbc28b840910c6) (w 0x243c2c780c90ee2 0x1454248849b0dee 0x98c2e34bc18ee6 0x12445db890e9787)) (q (w 0x2f043bd85390a2a 0x1dbc3be85fd0c46 0x3243b885070ee6 0x186c1248a92976f) (w 0x2a142ef86f70b62 0x2eac248890f0936 0x1dc428387730b1e 0x2a163ba8bb70192))) (q (q (w 0x17443b382631529 0x14d415d8a4b05b6 0x126c530861b0dee 0x1dbc2ef85150922) (w 0x1dd45db8a8514a6 0x1dc439985070ee6 0x1dd43998a0b0192 0x182c1c88b5e9417)) (q (w 0xdfc2ad4a4b8a32 0x117c2244a5383b6 0x1dc42838772950b 0xf141054a938192) (w 0x163c50985830b0a 0xc0418e8a8e9427 0x284c58d8956951f 0x1dd4505862309ca))))) (q (q (q (q (w 0x1df454984390bfa 0xd92509c0c90ee2 0x2d7e56d8b1b8be2 0x2d7a5d5c76f0ace) (w 0x2c745d5855706ee 0x282c27280c90ee2 0x1dbc50985390eea 0x188c509877b157a)) (q (w 0x284e3be8a930bfa 0x1302549c3771709 0x13ac38a84e50b1e 0x2a4255ec7751416) (w 0x2b6a548c6950d8e 0x212e4258adb8bbe 0xd942ca89a51301 0x177c525877e96bf))) (q (q (w 0x92454786370bb2 0x2eac28c84090b66 0x1ddc2a1884b1616 0x13a450984e50eda) (w 0x282c275871509ce 0x3243b885070eea 0x1ddc56987788eef 0x3243b885070ee6)) (q (w 0x1dde55e877b0c4e 0x284c56d8507121d 0x1dc43ba87771416 0x10e423b47778192) (w 0x63c5a58bba9097 0x282c27587150e66 0x19223bbc7750eee 0x216417d490f9092)))) (q (q (q (w 0x284e07b884a9417 0x17f42574a4b8bfa 0x2af64448b2e951f 0x1dc2569c2630561) (w 0x3263bb80c90a0a 0x18da3bbc5ed0c35 0x2c2e18d8adb8bda 0xd9418d83e70c69)) (q (w 0x119c3b783a70c26 0x18b416f8618965f 0x1dac5858b2f0b5a 0x2c2e325877f0c9e) (w 0x18e431b85951601 0x2c063b7856b0636 0x2cbe16f85ed0c3d 0xc6c5a5c5ed0c69))) (q (q (w 0x169c16f8336970b 0x2cbe597831b170a 0x1dfc327876b1616 0xc6c31c4b0b8c96) (w 0xb7c23486189757 0x2c045d5859506ca 0x1dac3b783a11036 0x2c2c325877f0c9e)) (q (w 0x18d42358364976f 0x1694580831b07c6 0xcda3b7c76f0746 0x16a416f861f0c5e) (w 0x2c2c5db876f170a 0x192c3bf864f0ed6 0x206c30b476f8eea 0x1382585c6331603))))))))) (q (q (q (q (q (q (q (q (w 0x164c3194b8589d6 0x2eee2f38636976f 0x1dea5e0c4391661 0x15942ab4bc593a6) (w 0x18cc30985ac978f 0x284c3be4bc98b2a 0x1314264891b0dee 0x140c3b984910c7e)) (q (w 0x284e064876f0e66 0x18dc5e5c28f0671 0x19343b5831b179b 0x148c5098bcf8efe) (w 0x1dbe064876f0a36 0x1df45c88a6b0ef5 0x1de44ca853706de 0x18fc2af85650ad6))) (q (q (w 0x1dcc28287710c82 0x1dac32787750a06 0x262c064876f165e 0x159c3bc49958ede) (w 0x3dc250891b1412 0x6bc58686f70efa 0x1dc4326876b0c7e 0x1ccc28187730a0a)) (q (w 0x26543bf864b0eea 0xa3c31a46f78192 0xc6c19d83390b4e 0x1dfc326876b0dee) (w 0x2f3a37bc0c9132a 0x156a504c0c9132a 0xeb43bc8045004a 0x1df41b3836f1236)))) (q (q (q (w 0x6bc0d88b0d13de 0x1dec1db8a090a4a 0x1dbc3208bab0b1e 0x14143b8864d0ed6) (w 0x1dd439985030ee6 0x3244ca877f0c96 0x2f1438a40458dee 0x139428e84fb10c6)) (q (w 0x1dc439986f7008a 0x1dfc32587750a0a 0xcda022c0c9132a 0x35c00a40c98492) (w 0x27fc38b4525805e 0x13ac18b87168def 0x1dbe31387928e2b 0x19da3bcc2070b0d))) (q (q (w 0x7b410c83d908b6 0x8ca22dc15b02b2 0xb243cb477b83ea 0x246e27585168eff) (w 0x16224cac20505fd 0x126c28c49ef8a66 0x24be49782429413 0x60c3c1831d0e2d)) (q (w 0x13d41b24a13831e 0x13ac59d44f589f2 0x234621388d089f3 0x29ae125824f0385) (w 0x1972586c4f30c71 0x2a743c14b2f858e 0x1e4c1d08862953b 0x174a5c8c3a70b32))))) (q (q (q (q (w 0x18dc0078285088e 0x101c2f385070796 0x155c2ad8539047a 0x1d9c3c888630f0e) (w 0x1e4c486859b0b2e 0xe9c1b0835f10c6 0x2e443c483a1073a 0x8f40ee4bab89ca)) (q (w 0x1e442ad85b30056 0x101c2bd85ac978b 0x1e241d08bc5179f 0xe741d385571722) (w 0x96c54e4bd18f22 0x190424885b30e6a 0x1d9c5d583a1074e 0x2a765e887930b36))) (q (q (w 0x26fa5e8c31305f9 0x96c3c18bd3831e 0x167c3b385b30e6a 0xe9c2488bab153a) (w 0xb2419743a18742 0x2eae282878c953b 0xe865c887890742 0x2e463c985971789)) (q (w 0x2d4e34b825516a5 0x2e442d683e1080d 0x165c3c88bb30aca 0x16643c485070a0a) (w 0xa1431b4b918f26 0x137a5eac5d3178b 0x1e0438b814909d6 0x191431b8315063e)))) (q (q (q (w 0x2f662d3896497af 0x2f543ca843917ad 0xd94233846908be 0x1cd43c6878b1722) (w 0x16643c485050a0e 0x2e461d087870f26 0x1b625eac5650f21 0x16843b3825d105a)) (q (w 0x2e6428387890e6a 0x19042488abd0f1a 0x163c4d187870742 0x14dc59a89569347) (w 0x16c44d185650c26 0x1e1c431858f1762 0x117c2e749a39722 0xf045d84abd88d2))) (q (q (w 0x1e442ce87890f0e 0x1e1c1b18bb097af 0x16c411d858697b7 0x101c5ed83650b22) (w 0x167c3c4876717ae 0xe843c387910b3a 0x16843b34bd79722 0x16c446187890472)) (q (w 0x2af41b285911666 0x268c5eb85330aba 0x268e5c883a10f0e 0x1e325c8c3170c71) (w 0x9125ebc6f9139e 0x19044164bdb811e 0x2f7e103806297bb 0x1b643c68bdd0e69)))))) (q (q (q (q (q (w 0x268c24884270846 0x268c40d895697bb 0xe845ee836508d2 0x9741214bdd8f0e) (w 0x2f8e10282fc97c3 0x268a5f2c8350f05 0x2f9e5ee8789083e 0x81445a85a90485)) (q (w 0x18dc509851897d3 0x206c20486410922 0x2f9c3c684690f0e 0x217a509c9a30e6a) (w 0x1e244d183a10f0e 0x91242fca1317ba 0x289a509c5530b56 0x1e3420486410922))) (q (q (w 0x268c21086d9083e 0x217c3c985990f12 0x117c223485f8e6a 0x289e0f182469347) (w 0x13e438b84ff16bd 0x96c28287830f1a 0x105c2c885370b62 0x1e442cf87671666)) (q (w 0x16b25afc3630f0e 0x2ccc20b85910aa2 0x217c24883a116be 0x1e2c52286f896bf) (w 0x12443c38983139e 0x260e42f83670c8e 0x2d7e5af87871761 0x91a4c1c9830e69)))) (q (q (q (w 0x14142664bdd8422 0x206c1b283e71552 0xdf41d0878708ce 0x2d7c3c985970f22) (w 0x14145d944cd90be 0x1e4c2cb879106fa 0x18da5d9c85f16be 0x13ac38b8be7863e)) (q (w 0x133432084910a2a 0x260c3c684cd88d2 0x260e3c383a106ca 0x16cc2aa84050489) (w 0x13341b2455584b6 0x2f5a266c7870742 0x1e0c4c18187031e 0x1e1c5d987350aaa))) (q (q (w 0x1e442cd876710be 0x15565af87930b2e 0x13324c1c3fd10bd 0x16544c2878d033e) (w 0x96c3c18aa90f0e 0x15942d9825d0db2 0x260c2aa85970f22 0x2d7c3c9859b0ece)) (q (w 0x12fc5c78984899b 0x96c5f286d88aab 0x2aa42d78409084e 0x1d9c32084910b22) (w 0x15942aa878d0b42 0x16643c9859d0f22 0x260e3c384cd0f12 0x10c45afc25d0489))))) (q (q (q (q (w 0x2aa42be8246971f 0x296c0168033171e 0x15544c18b830706 0x217c1d087870aca) (w 0x16743c885990f26 0x13343c485a10ece 0x1b6420788349307 0x20d612d825d0f06)) (q (w 0xd94233846912ad 0xe842cc87930f0e 0x16c25c7c4cd0f12 0x20d42cc87930b22) (w 0x2ece2d087670c82 0xf7441a8ba30b5d 0x2e3c2c8885f1766 0x16743c885a10ece))) (q (q (w 0x13343c485990f26 0x2a8241ac4910c82 0x2b8c15d812f052a 0x1b641b1818b09a2) (w 0x96c12e8a9f0f06 0x1cd401880270aa2 0x148c1c185ad0b62 0x19043c384830a42)) (q (w 0x16643c9885f0742 0x16843b3859d0f22 0x1e2441a878d1306 0x16643c9858f099a) (w 0x2872013c4cd0f12 0x9dc17c43a188be 0x16141f083c8899b 0xa0417d44d18b12)))) (q (q (q (w 0xc5c0a581728a47 0x217e18c8338906b 0x5e24c1c64f0c91 0x2302067c175019e) (w 0x36417c4a9f84ee 0xf9c4c04aa185fa 0x212e2fe884a971f 0x176a5d1c3b709c1)) (q (w 0x65c38846c78d8e 0x2f5e0fe85749767 0x185a5f2c1c50ab9 0x24cc2ae4b199632) (w 0x2fb60fe857897d7 0x52218c3dd0861 0x14b42a74bef81aa 0x2fce1018b7297e3))) (q (q (w 0x26aa5fac1d7056d 0x10843734bf7832a 0xdf42ae4bf984a6 0x2ff644a832e97f7) (w 0x18d45ffc3e70a01 0x174417a8c018c6e 0x301614486349807 0x1572603c1fd05d5)) (q (w 0x161a016c02b005a 0x24341b2477b8ef6 0x302e4d587229813 0x200a569c1c515a5) (w 0x14b42ba4c0d8ba6 0x261e0e28986981f 0x19e0338069124d 0x16b2034c5df13c5))))))) (q (q (q (q (q (q (w 0x164c5414c118ad6 0xd345c18aba9827 0x177c2e885cf1826 0x177c2e889f9157a) (w 0x16141f085889827 0x305623e8aba87c3 0x305e03f80890da9 0x305c39f807b0dc5)) (q (w 0x40c3028476982f 0x1ce40c686dc9833 0x4f43904c1b8f6e 0x2af460a4c1d8e7e) (w 0x27e42e84c158b9e 0x306a60acc1513f3 0x307e0bd80bf10ae 0x30863d980890e71))) (q (q (w 0x308e37782590f7d 0x90c12080571621 0x309617e8aa11623 0xae2613c4390b85) (w 0x145a614c1d50212 0xdfc01a4c2b881e 0x30be5b28382985b 0x1ed2618c5330ab9)) (q (w 0xbe2619c7bb06de 0xd9c2ae4c358516 0x30e62308446986f 0x13ac6154c3b8ba6) (w 0x30d61418c34987b 0x1c6261fc99b0b65 0x1c5a620c7a309d6 0x163c2d74c4389d6)))) (q (q (q (w 0x311e0ea82b8988b 0x1bc2624c9ff0e35 0x18d2625c7ef081e 0xec44924c4d8bbe) (w 0xfa40394c4f8772 0x13421f4c16f02e6 0x30d419c44d1840a 0x314e102858898a3)) (q (w 0x148e29180db0ba5 0xb462ac1d90489 0x23c04586ac98af 0x1094215836498b3) (w 0xa40178244884b 0xac462dcbef0857 0x2c344cd4c5d856e 0xf8c4448500961b))) (q (q (w 0x1d1a62fc46b169a 0x166c2cb804503ae 0xe5c00c803c98c3 0x275c02e82fa807b) (w 0x1cd2631c2890526 0x1d04453860505b6 0x23404886ac98cb 0x91402c821098cf)) (q (w 0x31ae021813098d3 0xcba636c311066d 0x317c31c4c6f8c9e 0x154c1204c5f8c6a) (w 0x2bfe3158afe98e3 0x31ce2f683150c69 0xb7c2fd89830e71 0x165c54f861b0e96))))) (q (q (q (q (w 0x29843a385350e92 0x1cf4313850108ce 0x31d60ab850b0e92 0x1d0a63bcac91241) (w 0x2d343888c751112 0x17b439e85b30ad6 0x31cc2c78b9507ce 0x1cf42d28b0098eb)) (q (w 0x1bd451887389603 0x18642488b8905be 0x13942f6873d0c2e 0x2224262861698f3) (w 0x31d42d38c790e86 0x2e5463983e71602 0x2f22580c73d0bda 0x1c4263ac9850846))) (q (q (w 0x67431b8b4d129e 0x1bd451d87430c9e 0xa2c16f82e10e72 0x15ac2f6873d0576) (w 0x31e62c786349477 0x17b44c58a3b0c35 0x261251dcb010e6e 0x1ce2562c73d158a)) (q (w 0x10e42e34c7b89f2 0xb141b6867698fb 0x15d4195854b03f2 0x193c28c851507ae) (w 0x23e438887390322 0x2af4180831f0636 0x1bd422686010c6e 0x2e0c5c483650e82)))) (q (q (q (w 0x1cc4319858b0b2a 0x157c24887450e76 0x14d42b58ac50e86 0x1d242cb86290e7a) (w 0x15943a3861312ae 0xdb618d88be83f3 0x165431a831b18f5 0x2d34233871106ca)) (q (w 0x184c562874303f2 0x2c0439b873d0ad6 0x18620fcca3b0922 0x184e2f685358516) (w 0x16544c28a310e85 0x1ce439e84e50922 0x186417086f505be 0x17b430986350bda))) (q (q (w 0x2ab2309c1f91476 0x14d431b47318c9e 0x7e430985358bda 0x174291814e83f3) (w 0xd92309c2f905f6 0x17ec2a54745885a 0x14cc2f185ce9477 0x230406e89a2955b)) (q (w 0x1da41be8533155a 0x2b162998b32955b 0x10cc28289dd0e85 0x2b141b289e90e82) (w 0xddc556874d114e 0xd9c299873d06fa 0xd8c55c89e486fb 0x1cf41be80610792)))))) (q (q (q (q (q (w 0x2c22349e98a66 0x11143564aad8706 0x2d1c5564ab98702 0x27a42eb8ad51572) (w 0x14cc39e857f00c2 0x291c4f249e986fa 0xf841be836106f6 0xe0a523c53313d2)) (q (w 0xd941e480090d4e 0x1cf44f483e1148e 0x2e21bec37d0a66 0x163c1e149e98492) (w 0x159c1b2437d86fa 0x9cc56a8591148f 0x18410383c314c6 0x2094299873d0012))) (q (q (w 0x7641054aad86fa 0x174406e82770d5a 0x14cc2ae85e70b9e 0x18e21becaad06fa) (w 0xdf44a54aad89ca 0xb64158437d8a66 0x1cc60ce87309573 0x2b163d684a10df5)) (q (w 0x2c063cb84a10df1 0x1c1a5a3c2d90c39 0x201263dc4990942 0x31fe63d870f0936) (w 0x32063f884ab0e09 0x2bfa63fcc7f0ff6 0xa241584c8389d6 0x1c3424d8802990b)))) (q (q (q (w 0x322602c8240990f 0x22fa645c31b0671 0x2182646cab10526 0x32241224861840e) (w 0x14c1f580729913 0x323e0b981790c72 0x1cd445486031195 0x1d1c1be874a9197)) (q (w 0x324e13a82fa9923 0x215c36a819f0e85 0x32560c189fe90af 0x19225c2c62b1709) (w 0x4f41764c97909e 0x326e07581389933 0x215264ec59b0c91 0xb8464d48558b36))) (q (q (w 0xeac09c4c9f9712 0x328e2b683a71943 0x149229cc34f0a71 0x12041d04525869a) (w 0x120642b8c1a8743 0x2ea260dcc7b1901 0x7a401e4ba98696 0x7a62d08b80807b)) (q (w 0x30422dcc5b90d8d 0x44462346c78836 0x2d6e2598b5a9703 0x11025ebc62917ad) (w 0xd0c1df4441868a 0x28d63028a34877f 0x2b625bec35b16f9 0x165c5f84ad98c96))))) (q (q (q (q (w 0x311e3268ae297e3 0x2faa4e8c64d13a1 0x17fc58c4beb8bf2 0x26c004809c9633) (w 0x45400581168137 0x161403083c8813b 0x13f45ad41158b06 0x10f62fe843c822f)) (q (w 0x2f5a291c2810a45 0x16644ea4b5b8b36 0x2c0e2fb8b0297af 0x2b625bec35f16f9) (w 0x17ec5f84ad9833a 0x1d3e327874e97e3 0x20942998a1b0705 0x286e18d83368707))) (q (q (w 0x103c3904c7b85a2 0x31a41204c818da6 0x32960e2824498d3 0x240a653c2850565) (w 0xa415b490383ae 0x32ae06d85d69953 0x2372656c05d1621 0x1b52657c55f06ce)) (q (w 0x2aea658c7430362 0x18410549a99352 0x32d62c285831967 0x230e4618cb30785) (w 0x18d2659c2d10671 0x159430c497392e6 0x32e621c84e2996f 0xaca65dc4fb0c6d)))) (q (q (q (w 0x1d2a65ec6190512 0x9cc1584cbf9096 0x30be617855c9983 0x200c661c84b0fe1) (w 0xb4418688be998b 0x33261db8576998f 0x122665c0d3029d 0xb441b64ccd8756)) (q (w 0x108420f81b2999f 0x334e1f5807499a3 0x6ca66ac0930171 0x34c17d4cd78a0a) (w 0x336e56482fa99b3 0x2bc266ec30d1212 0x4341594cdf8b1e 0x25d64ba85b299c3))) (q (q (w 0x171a671c00b029d 0x19c43444ce58a5a 0xbf402f814e8d13 0x8146124ce79542) (w 0x3ce079865a99d3 0x2f8266ec26f19b9 0x9bc17f4ceb8116 0x33be047824699db)) (q (w 0x2d1a678c1a70675 0xbc1594b478922 0x2eba679c27d16fe 0x31fc28a4cf5805e) (w 0x9bc16a82b099ef 0x33ee250884a99f3 0x156a67ec5a70c69 0x187267fc68d0702)))))))) (q (q (q (q (q (q (q (w 0x15ac30e4d018aca 0x32a60158ca89a07 0xd921bcc379080d 0x9bc1584d039a06) (w 0x341e4eb86189a0b 0x34261378cf50561 0x9ec15980d305fd 0x343606982b29a17)) (q (w 0xaca517ca2f0ba5 0x75c1584d0f821e 0x344e1b7873e9a23 0x187268ac4990a29) (w 0xa3c5304d179482 0x34662b284850c3a 0x29ea68dc31505f5 0x248c2e94d1d8aca))) (q (q (w 0xe5c24986769247 0x145c1ed821b03e2 0x29c196832f1052 0x18620f8c64f014a) (w 0x203a10dc6350b4e 0x2a5a1cbc59f0b36 0xcda54bc5fb0a5a 0x11fa10dc5ed0436)) (q (w 0xc6c10d447f8abe 0x7f42cd85768437 0xedc3f24d1f8c52 0x348e31482ee9a43) (w 0x273248cc6251231 0xb7c10d4d25876e 0x34a618886349a4f 0x34ae0e281f50481)))) (q (q (q (w 0x34b631286210f51 0x1c12697c6031021 0xa92698c10301ea 0x1922699c2670bfe) (w 0x192c5024d358c96 0x221269bc8030e1a 0x1ca69cc6bf09d6 0x34ee0bc817300a6)) (q (w 0x2401582110485 0x50c0a487109a7b 0x77c69e81e29a7f 0x1cdc07b87a083bf) (w 0x3dc3c54d3d8df6 0x1e22698cd310df2 0x1b9a49dc7931276 0x204a6a0c1850312))) (q (q (w 0x207a6a1c797039a 0x1d2c6a2c59b03fa 0x16ca6a3c8150dde 0x4c0aa4d498842) (w 0x2241fc4d4b8022 0x353e2cf836f1a9b 0x8c26a8c103054d 0x61c1954d5383ea)) (q (w 0x33d415b4d55857e 0x41c08580149aaf 0x356e2f688d29ab3 0x10b43c688dd04c1) (w 0x2d644b6839b04ce 0x14045a685c10ace 0x161c295853707be 0x1f342c7894b1686))))) (q (q (q (q (w 0x176417c87a31006 0x188c2f882930512 0x200c2f688050be6 0x154c2c14d5d8bce) (w 0x24fc10585ad078a 0x1f342f88d5d0b1e 0xa3c1448a430562 0x1dd42d087e51222)) (q (w 0x357e2f388029abb 0x1e8c6ae86490c4a 0x336400a4d619ab6 0xacc017829318c6) (w 0x358e144828f0562 0x227c2fe85e31005 0x2a944014d658fe2 0x200468c88050be6))) (q (q (w 0x1d0c044823703fa 0x359428384890fca 0x290c3ba8d5d1ac2 0xa2415982b1038a) (w 0x1f346b187a3051e 0x168404482349abb 0x1ec12f86e69ac3 0x33126b2c249046a)) (q (w 0x2d1e2f18565168e 0x138c1dfc3d1077d 0x10e424e849509be 0x1fc43fe8803198a) (w 0x17a450e8aa4892b 0x7ec5a38805092a 0x97c373807b045e 0x5246b289110b36)))) (q (q (q (w 0x35843f285070c56 0x357419b82490e86 0x71452187750526 0xa2415980ef0562) (w 0x1f346b187a3051e 0x2a966ad8648892b 0x14ac0fa894b1001 0x9242e0823310aa)) (q (w 0x17cc1338aa5066e 0x17b440188050c4a 0xa3c14985d90bce 0x2a9624a878d0eea) (w 0x17e440185e31009 0x188c6af4b478bfe 0x2bae57582329abb 0x2452347c38d0d1d))) (q (q (w 0x24563a1813b0292 0x19241778229054d 0x35962cf86489abf 0x14cc53d8b33148d) (w 0x16842cf87e50ffe 0x291e3ba87cd1222 0x1e345a385e90c92 0x115c3474d67892a)) (q (w 0x16fc662847b0382 0x10e426f84e307a2 0x1f9428387f10206 0x19242d0859f0b36) (w 0x1f2c6b38803122a 0x1dd414485d90ffa 0xa4c24a878d168e 0x28f466244578e86)))))) (q (q (q (q (q (w 0xbe455287a28d1f 0x924144823303ea 0x97c373807b0c82 0xa3c19b8d5d08ae) (w 0x115e3a187750526 0x1e345a38d5d0c91 0x28f624a84571ab6 0x200c21c8b4909bd)) (q (w 0xa4c48a89110c8a 0x1f9428387f10512 0x245651e87750b42 0x28f448a85e9148d) (w 0x10e44c84495892a 0x245649f88628bd3 0x1fe24c8ca9306c9 0x1d0251ec5ff0c0a))) (q (q (w 0x166c3f54a479932 0x96419d4a938b42 0xd3c1a689e4954b 0x357613e85d2968f) (w 0x359e1b7859d07ed 0x48a6b4c62b09c1 0xff42d94d6b8036 0x35b6147863687fb)) (q (w 0x61c28a4d6f89ca 0xcac32683011ade 0x46c60d81870fe2 0x14626b7c64d0576) (w 0xd6401d875d0822 0x38c33486610ce2 0x3141a283050606 0x7bc22e83990036)))) (q (q (q (w 0x11e4195832f0a7a 0x183c091812108ee 0x35bc07b85f70c22 0x46c32682bb1836) (w 0x32ec391401b830e 0x14143f1403b860a 0x19863fb83b7018b 0x280a47ac8f50c91)) (q (w 0x42415b4a03894e 0x35be0ec8a5c9977 0x1a526b8c8950655 0x52c43b4d738946) (w 0x35de2e087f89aeb 0xbc26bccb6506c9 0x14cc3fa4d7b83ea 0x90a6bec603147a))) (q (q (w 0x22c47f4d7f840e 0xb60168c2e91ff 0x186a6c0c09717b9 0x35543824d838992) (w 0x161a6c3c78b1b0b 0x32da6c4c5910782 0xa741764d8b8bc6 0x363e56687409b1b)) (q (w 0x2b562eb8ad5088d 0x16ca6c8c38f0881 0x29b43fa4d938aa6 0x365601581e294db) (w 0x365e1778d2b054d 0x1c126cccc990e45 0x60c0c4872313e2 0x367612d89969b37))))) (q (q (q (q (w 0x29526cfc1f505dd 0x269c1764a558bc6 0x62c12e86e4934f 0x2e2456e83649b43) (w 0x2b764e48427085a 0x22fa678c25919e1 0x31326d1c2850506 0x22542ef861b1422)) (q (w 0x14bc3f14a118576 0x1fdc63481df0b32 0x10142ae4da58b1e 0x193c4b84da7848a) (w 0xcba6d5c2491b53 0x1f241248dab1422 0x24a2508c7b50c9e 0x2c1c14b49298bb2))) (q (q (w 0x92432085e701d6 0xe942d94dab863e 0x24346d283a58756 0x179c31b8635169a) (w 0x36963e48dab063e 0x18dc27d8a110fe1 0x16ca508c31f0bce 0x1f242b38509127e)) (q (w 0x1fc4315864f14da 0x2eec27e8b4d09f6 0x29b63c587a10f92 0x28be0a4862b145d) (w 0x3694508831f14d9 0x19041964a118f6a 0x19344a44a6d860a 0x169c57087fb1b4b)))) (q (q (q (w 0x36ae2f382490c66 0x1ed412e81b70a3e 0x19846b44dad8516 0x18dc31a84e50b1e) (w 0x4f412e81b70bce 0x1e2c6d687410e46 0x29b2330c7a11422 0x193c1964a6d8492)) (q (w 0xc146d6c7f11ad3 0x16b26d7c2490f42 0x222421484c71942 0x1f246d78dab0c62) (w 0x1c8c33082910516 0x131e3c587b51422 0x2bcc2488617109d 0x19863f8864f1676))) (q (q (w 0x198428289d30fc5 0x13942d3858f0fee 0x131c2f386370c6a 0x284439187b514da) (w 0x1922263c7a10e82 0x1fec42786618c9a 0x273c314828b115a 0x18cc4ab85950fee)) (q (w 0x29b63d087b50f92 0x1794317899b0b61 0x2d8a536c7c914da 0x193c31b85df112a) (w 0x1402579c7b50fe2 0x18d41f385d308c2 0x1ed4391830515e6 0x2bcc2ef8d7095e7))))))) (q (q (q (q (q (q (w 0x1c8c18287f10c9e 0xf8c2d84af38f6a 0x1a345c4858f12ae 0x177c46085650c36) (w 0x1f2415d889515c2 0x1c8c182832b1943 0x1ed43f8864f0f42 0x36be2728a2e9b57)) (q (w 0x22226d8c6410655 0x36c4536863116b2 0x1c8c3da83051942 0x28442638dab0f42) (w 0x29840ef4a6d8f92 0x3134264858f18d2 0xcac32687fb0bbe 0x29b457987b51942))) (q (q (w 0x28443918305098e 0x77e3a087b50f42 0x92415f8c6f0fe1 0xafc1808326898f) (w 0xcba508c2490f16 0x18dc2ef87fb0c9a 0xafc26384fb1422 0xc9a263c2490f16)) (q (w 0x9242638723060a 0x24c2263c78b057e 0x28463da87f10c9e 0x17642ef89130ff5) (w 0x29b63f887050f16 0x28445368daf0c6d 0x1ed438282bf0f42 0xc7c5dd4a118f16)))) (q (q (q (w 0x2844579c4fb14db 0x365a508c1df0e82 0xafc6aa863d0c7e 0x28443918305027a) (w 0x77c3828d31098e 0x1d043da878b0f42 0x9246d687b483bf 0x284619687b4898f)) (q (w 0x14a418f85a91619 0x284432687fb0992 0x1ed43e484c7034a 0x114c2ee44c78492) (w 0xcbc56d889488a7 0x1fc432783010492 0x2d0c3fb4a118f6a 0x28f43244b0d8b32))) (q (q (w 0x266a650c7f90c4a 0x1324294803b0be2 0x2c34650864d0ff6 0x28440d285050fc6) (w 0x1ed43c587c90602 0x165c3fa44c7898e 0x2c362f68be69423 0x19043da832b112a)) (q (w 0x159c20d85b29b2f 0x165c1b287e30fea 0x163c3fb85f10b32 0x36ae31c87c90b2a) (w 0x36be6cb83010c6e 0x1fea650cca10f15 0x2f9c650864d0bda 0x36bc650c7a10f6a))))) (q (q (q (q (w 0x131e0ef87a1098e 0x1fe41338625148d 0x291e3da83050f16 0x32626d7c42f0a51) (w 0x131c3918c99860a 0x99c31287410f6a 0x1e843c581df0ff2 0x35c66b887b4898f)) (q (w 0x1e843228d971b31 0x365e26382630e82 0x35c46d8c5df17cd 0x2f126d9cd971942) (w 0x1c8c5238d710bbe 0x291e3d084c71b66 0x177c4d28a250a51 0x13246cb8ca1034a))) (q (q (w 0x19343fd864f0fe2 0x18f46cc87b5148e 0x98c3a087a1148e 0xa2431b4a25898e) (w 0x131c5128301148f 0x99c0ef87f8898f 0x28963c587a104c6 0xafc6c3863f0549)) (q (w 0x1c143c587411a62 0x1fe451e89609943 0xc0452381de92c3 0x289426387b51942) (w 0x1c1469882bf12c2 0x1ed43c587a1098e 0x18ac56641df8e82 0x10dc25644c78e82)))) (q (q (q (w 0x22b43fc84df0a2a 0xaf426581c30d3e 0x1fcc15d88950582 0xe2408d878b0eb6) (w 0x1ed432781490c56 0x95c1db84148d3f 0x19fc0e186a503fe 0x113c1e786950ce6)) (q (w 0x137c28a8517009a 0x1a7c19782f1139a 0x1fc431581490c9e 0x1c8c5a684fb0712) (w 0x1f1c2638303060a 0x87c3e4875b0fe6 0x13627287410f6a 0x1454181844f14f1))) (q (q (w 0xcbc1e784df0542 0x273432785171aaa 0xe243f8862b0292 0x1fcc3e38b4d09f6) (w 0xafc27287c90eb6 0x4f44d682ec83ff 0xafc0ff8723060a 0x77c02687051a62)) (q (w 0x1ed43c587a1144a 0x22bc44a404d8e82 0x29b43fc41df8576 0x1c8c27d878b04ce) (w 0x1e840c787f10302 0xbb43da8741009a 0x1e843a0862b0292 0x1fec2648dae83ff)))))) (q (q (q (q (q (w 0xc045dd42a18c9a 0x1c8c27d81ff0713 0x1d040c787f10302 0x1922263c04d0f6a) (w 0x131c51e8da11b56 0xa840ff83010076 0x1b9439184fb0c56 0x62c0c087f10e0a)) (q (w 0x1340bd818f030e 0x1ed43c587a10e82 0x1362ec89568077 0x7fe3128267134d) (w 0xcaa150c5df0c6d 0x6bc38244c79b1a 0x19fe15d82c30672 0xcda34fc2dd146d))) (q (q (w 0xec18d88af9ada 0x192c2728cf692c3 0x1c8a4d3c7fb0fe2 0x96c4b049ad9236) (w 0xb7419b49618076 0x366c4d3831b144b 0x1fc401d896104b6 0x147c4cb49a78e82)) (q (w 0xec4b0825b134e 0x359201dc03b1a4e 0x14cc68e49618c06 0x17642488a60934f) (w 0x1dcc2d080c4946f 0x29e61db8d1e818b 0xd92566c58b16b5 0x32862d8890d07ce)))) (q (q (q (w 0xa9a48ec5d91239 0x254c3fc4cf79a62 0x35b62d38a7a92a7 0x7ec0e581c71331) (w 0xb7c19c4d7183ee 0x167c30189829b0f 0x1e2c3da87f10c56 0x180c4c187f09b1b)) (q (w 0x22411b4d978b3e 0x1dcc6c687a09b33 0x163c4614d8d8076 0x1dcc2cd87f71b37) (w 0x193c3248da18076 0x1e2c3d089530fe2 0x1924112832892a7 0x193c01d877312a6))) (q (q (w 0x1d024a9c7f50fe2 0x18ac4a94dab831e 0x1ed444a8d8d109e 0x117c5ab49538f42) (w 0x9245308865121a 0x98c14e85d30652 0x304a6d7c5df0f92 0x1fda6bec78b1afa)) (q (w 0x19246d78d7d180e 0x36846d7c7f50f16 0x1dcc3f8864f0fea 0x24fa6d9c7a10076) (w 0x2aa45858db58bd6 0x168446687e30b1e 0x171a6dbc7f50f92 0x1b240e085c108a6))))) (q (q (q (q (w 0x1fdc6db864888a7 0x36cc6dcca3d193a 0x193c01d87730f16 0x14cc6094db38fe2) (w 0x18943fb87f91b77 0x1fd44a98db30c52 0x254e3da87a11b1a 0x24526c6c64f1ac9)) (q (w 0x18e427e8b4d0ace 0x16843fb87e30b1e 0x19246d9c7c90b36 0xec3b98d8d0fea) (w 0x1c8c18087f10c9e 0x1ed43d08953060a 0x36f63d0862b109e 0x14ac2998b5b0fed))) (q (q (w 0xa842c584fd1576 0x36fe3fa85df189a 0x36de2cd8db70fed 0x193c6cb8dbf1b71) (w 0xc1439183010fe2 0x1ed44a98dbd0c56 0xec3b9878b0f42 0x7fc18e8db292a7)) (q (w 0x1e2c3d08da10ff2 0x19244a9803b0ee6 0xec3b98d650fea 0x1fc43fd864b109e) (w 0x19620ffc7a10c56 0x7fa040c0850102 0x1fea042c9531a4e 0x180c2cf8d271a6a)))) (q (q (q (w 0x1fc401d87730f16 0x154420341ff92a6 0xf04105c20b00b2 0x24fc2808d891666) (w 0x18e431a846b122a 0x36cc3fb87e30b1e 0x1dcc3e4859b0b42 0x21604283010076)) (q (w 0x19226cbc5e50c6d 0x1fec427864b010a 0x2160ff87f50fe2 0x2160428d2712a5) (w 0x2120ffc6b108a5 0x16c2042c7a10c56 0x167c33044538b1e 0x1b9421784528d63))) (q (q (w 0xca44a9c24904a6 0x19826dcc64d0fee 0x1fd413387f91b42 0x1fec42787b50d62) (w 0x1e843c5803b0ee6 0x36846038db89b43 0x2143fd87b5112a 0x301e3d0803b0ee6)) (q (w 0x35dc29985e51af1 0x71c32a86910382 0x1d6c3f986cf038a 0x17643fb87f50f92) (w 0x1fdc31c86370b26 0x1d02358c4fb0d62 0x32743584d779a62 0xc0c18287231b42)))))))))) (w 0x1ed43268c070602 0xec3b9878b0f42 0x1ac642787fb010a 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(13,554661821957040024381187940377),(14,807172572689278726433099333704),(19,119309226336310),(22,8523413693231168536719),(29,963872587053916246),(30,1188999232510689289),(34,1425454),(38,15772385397),(51,2028404380540865417948601748922374),(52,1121529913046163639),(64,122406174417886809864421391),(66,1008923976758902870),(77,113261375783055),(78,117659959230615),(98,1013427575580385366),(100,106115490054193),(103,8117414157133615882380),(121,1012654900665982928595003260938),(138,1062978719843991756),(139,1094492921246490777),(168,12483526811),(169,1117005969500332110),(224,194620672491619),(225,1819509227992186914),(232,10847144912193109426215),(233,10847144912192706764806),(239,601706869066119391234021310521),(244,936859235089506383),(248,1115169303941873691557593955722424230504177678),(249,891355518376345020433221484616),(252,2039838),(255,1010195948722118616182868983858),(256,10994736881380184383498),(261,4726373434563204095487767806853291),(269,16711688376),(308,1378133375436873746),(309,1378164161762451474),(310,1378164162030886930),(336,136905506914492),(346,16309305522),(359,297135834677153674679864803352),(415,80273610948675),(428,14794739153262386675778),(438,12953518255),(441,12027736546106405347334),(442,12027736550504451858438),(444,7674777890850203615367),(446,133606435250206),(449,73450914556265487358607560),(450,1035941177416278150),(451,569515289851756770775348134022),(452,16309256253),(459,128658296397871),(461,15839338695),(464,14564352151),(466,13490323593),(479,262473514905463726972644950026),(481,1094504467595583690),(483,128656686547147),(484,113263389532298),(485,128656552321162),(496,129207784546474),(500,56825417187140972093505674),(510,127557241987248),(530,1013426478418247825),(533,96768768532615),(536,8265082710607321956496),(542,517961790601289747),(544,282280555275775397087943393298),(547,117661972979858),(548,133055135768722),(549,133055269986450),(553,15772287152),(555,1103505066961518688),(557,9135411188751258165245873797788206449078548275226),(575,136901546647657),(576,123158188392481),(586,134705208213600),(599,531487983854608454),(608,15839494301),(611,2596450522604940927565540666638362),(614,133603280773290),(616,8670987641421523443850),(620,38689980154716620715581454),(621,136905506881737),(634,1013431425616593053),(636,53332220059677),(648,977351494393790496),(657,1099011912359174291),(658,116009685147786),(663,1040450275071565960),(664,194621209362531),(666,16712007900),(667,16242229475),(668,16242262243),(682,9187537022178238865602),(688,1621353597059530792),(689,1621361843598065704),(710,200118431744044),(721,14352066847185631297582),(732,1819521877275213875),(740,8670906533739089035296),(749,204517015437396),(750,204517216788564),(756,36876591452328369815248951),(777,9003105586046356045980),(778,75264229494205337832972438),(808,14351864145614343323654),(809,806209208176656406),(810,1747451633954258978),(811,282280554242609088729612304402),(812,14942159955973048975366),(813,15089733908562725388294),(814,1842027226129039394),(815,3252489),(816,549505682912428097),(818,3350797),(821,3318037),(822,1769969632091111458),(823,1787984030600593442),(824,1805998429110075426),(825,14499591248083033849922),(826,14905469169396917846062),(827,247613398103517356856353030178),(829,3350823),(831,557137702331060462073510567991),(832,3186995),(835,74957828291419567651356696),(836,1427696060410953762),(837,3350845),(838,15705358563),(839,616567288136504236142689517590),(840,3187043),(841,3187015),(842,14942313105852063088706),(843,15052993570294320398402),(844,3252551),(845,12064621030353373036610),(846,3318087),(847,123708011675801),(848,1121524411998199942),(849,262466865186225991416331452422),(851,133605831139541),(853,124804368777350),(854,80273610948638),(855,1035908187906162790),(856,74961296887363951771205718),(860,13318846477486608433158),(862,1089951383434608754),(863,702641815480746012),(864,1116972981198831736),(867,136905037045961),(869,1053922586415644778),(870,657604719695413264),(871,544971292731129894),(880,37178785752499914044407826),(891,55011880753130709352628256),(906,6973711533054597242934),(920,436884901674221593),(930,954878033659445393),(935,75264155103672465690689568),(948,136905507004632),(951,128655075270710),(955,16711876792),(956,1062978718233125003),(957,71335294236765365886902286),(959,9150404751430072582169),(1037,121510599205058),(1038,4464607518978239905862),(1039,4058499894839557218321),(1040,4722659247634904252433),(1041,4722803367771386544159),(1042,1094503917638443206),(1043,977399330331181209),(1044,436897547735801887),(1045,70376663924795),(1046,4722803380417313628177),(1047,129758144315587),(1048,15839617219),(1049,100615380738099),(1050,8117409653533988520083),(1051,954878033860771985),(1052,1058448728514674830),(1053,4058747597217511890986),(1054,828762948495417479),(1055,1040432681274515591),(1056,1094503916832973002),(1057,1094478076094898346),(1058,1058439924568932382),(1059,101167351095319),(1060,136354878636151),(1061,63227824889878),(1062,136351656632407),(1063,136353804632183),(1064,126456051998839),(1065,136354878374007),(1066,481917598943272974),(1067,123154966519841),(1068,8965991420966902775942),(1069,34458075451054093767082002),(1070,136355079839911),(1071,106115221422237),(1072,1062978716488294539),(1073,15772483792),(1074,136905037242544),(1075,1044962122311065775),(1076,75263971064079190686351406),(1077,1121523864993988761),(1078,136905506832562),(1079,15772434634),(1080,103914385440826),(1081,136905573990601),(1082,66801121391925552600727616),(1083,963850593868234838),(1084,7969714099905478328377),(1085,725165861938143262),(1086,873801142584434822),(1087,1008910230916694074),(1088,1008911882130563130),(1089,864771402066083904),(1090,1008886590141939808),(1091,837749804301860922),(1092,123709890822338),(1093,1040432131049119914),(1094,963870386218524806),(1095,963875885588340800),(1096,117659958960158),(1097,819735405792378934),(1098,9150548936445525671993),(1099,1040432131183337622),(1100,9150593984536427307062),(1101,1121530462063755417),(1102,9150593972441799458873),(1103,1117015867252465760),(1104,1121496924475826326),(1105,14315123807345938333762),(1106,1117010367815278650),(1107,136353804115998),(1108,136351656632350),(1109,62568368273160669619503134),(1110,136905506881720),(1111,120959232606384),(1112,106115422896282),(1113,103366643826827),(1114,1062978718233223343),(1115,1117025761380720704),(1116,1116998272918937664),(1117,1117015865104982112),(1118,1089988770453708864),(1119,106115490054319),(1120,136905506963634),(1121,8966180598543021457582),(1122,1094503917571162290),(1123,549502382632525850),(1124,136905507012824),(1125,128105319424030),(1126,1121524414682021974),(1127,136354475286558),(1128,13758759057),(1129,136354475802753),(1130,1117015865105063990),(1131,1094478076094898330),(1132,1035945575462789254),(1133,15704998011),(1134,1044962120432017583),(1135,1040432130981970062),(1136,126457662529566),(1137,1089997560506671187),(1138,128656685785118),(1139,8486340029205837258813),(1140,8929061886975671803965),(1141,842269348726947979),(1142,1089976668779077696),(1143,927847088032440384),(1144,15503745190),(1145,783706608773414958),(1146,69521130762116625404444758),(1147,927821796849270862),(1148,1089999759597133854),(1149,1008892084880662555),(1150,1117019166458519654),(1151,842269899086766219),(1152,932347939015483531),(1153,9150648010689123573927),(1154,133055269232743),(1155,103366643867818),(1156,106115422937258),(1157,842274297670213779),(1158,14564270256),(1159,9150621006130567921774),(1160,1053965469784858720),(1161,544999333096251417),(1162,1058473470009663682),(1163,38690090871222504845148185),(1164,517946946456313882),(1165,576514083986341917),(1166,74051207988438006606815287),(1167,797197610338566158),(1168,12550873242),(1169,73753441168057331587858579),(1170,247614305056154502556540813318),(1171,247607956756593337525648572422),(1172,9039954005207722934328),(1173,4353683833213707083801),(1174,4058576456033222402062),(1175,52896777140706607834300448),(1176,851250702679736352),(1177,752166012715458582),(1178,797207507151290400),(1179,1116976274834137143),(1180,9150422825756194070571),(1181,70729761325729785745686542),(1182,38690090871222504912248857),(1183,116562259992770),(1184,4501523500381562552346),(1185,129207784136843),(1186,8707872122370828664976),(1187,129207784038539),(1188,4722911454162376327200),(1189,15772434602),(1190,9039454100151123853362),(1191,4722659249284775673885),(1192,1103505068840812700),(1193,71032693901010236931973167),(1194,14764908605),(1195,16376488156),(1196,1116999922856960055),(1197,4058747597217511890958),(1198,4353683833214512390169),(1199,4464643520833666670617),(1200,576527829425381423),(1201,12617424989),(1202,1933532),(1203,16376365249),(1204,851247403742150682),(1205,15839232117),(1206,129757875929289),(1207,806209208243904550),(1208,851250702679670816),(1209,71333559909562116775542840),(1210,62870636450401943523360824),(1211,134155184119995),(1212,38690090871215907775381529),(1213,9150449786876590481433),(1214,127008761307337),(1215,995414828352340162),(1216,1117022465396703432),(1217,549504033108009025),(1218,1121520016837673154),(1219,100615380688935),(1220,995411529817456834),(1221,16712007896),(1222,7084396498901283635258),(1223,70424282919606135317520431),(1224,75264155684702797849788610),(1225,16309305527),(1226,1058448728716075162),(1227,12953452704),(1228,16616688732438838669006218255830958086),(1229,123709286916290),(1230,1094477526070509718),(1231,1094477526070542490),(1232,15839494205),(1233,119311374639250),(1234,136905507045596),(1235,9187573052624927637678),(1236,1099011914909589718),(1237,4722659249284238802973),(1238,64683287310047742616272928),(1239,4722803382616873762841),(1240,6715398548333900587023),(1241,576527830633791575),(1242,553991138517336086),(1243,995365892903338016),(1244,1094498968359362743),(1245,101167351906451),(1246,576527830633832558),(1247,436899747295928352),(1248,1099011915513651410),(1249,4501275802401184669725),(1250,136905574023384),(1251,544971293066723360),(1252,136904701509808),(1253,106115489833113),(1254,50582501416991),(1255,1013429226861772953),(1256,62868607263499693699891225),(1257,481935742965375005),(1258,4501501008774590750762),(1259,16443203754),(1260,70376663900239),(1261,4353868498392762802201),(1262,4464643543925894299718),(1263,576527830432210991),(1264,576527830633791591),(1265,1099011914909311159),(1266,16309305554),(1267,136905506963639),(1268,7674498634683864121393),(1269,106115221422225),(1270,4353827965996116664345),(1271,1094503917571096746),(1272,12953297049),(1273,4058720588815631785998),(1274,4058720588815631900689),(1275,15570698321),(1276,1121530463943147736),(1277,4353827965996116664351),(1278,1121530463943065810),(1279,576514084523212829),(1280,8966176068551893532811),(1281,4722911471756173189152),(1282,4722911471757045268505),(1283,8596714223584733315142),(1284,4722803379867624931353),(1285,73449401725068866288173190),(1286,136905506881719),(1287,16376496313),(1288,1035945569489346646),(1289,8597223194671170576526),(1290,869297544769020057),(1291,846779545692643467),(1292,106115221397657),(1293,12953518256),(1294,117661972979863),(1295,1121502422705299632),(1296,136905506832571),(1297,941322697374924832),(1298,106115489988761),(1299,8486322025257252274310),(1300,73450914385104509913620614),(1301,8375353294700285845574),(1302,106114684551321),(1303,9003105580542421590047),(1304,436899747295928345),(1305,1121530462130856089),(1306,4722911482202070376473),(1307,136904700764249),(1308,576527280475299919),(1309,4243246590093725286470),(1310,133055269232695),(1311,576527829895536727),(1312,977351494393888800),(1313,1035929081647349934),(1314,4353827965996116467737),(1315,14765490355),(1316,549489737577488415),(1317,517962341497954329),(1318,517970587902730319),(1319,8670924591577570017474),(1320,35365286531782856464203842),(1321,1044962121035997319),(1322,136905506881729),(1323,950360688727310483),(1324,8670987639222433071242),(1325,70126220951341723301773506),(1326,1040455772629418119),(1327,549472143847800863),(1328,136905574113496),(1329,8523413684433464967302),(1330,85220339187794),(1331,127008761372873),(1332,129758144053323),(1333,14905419607257471377442),(1334,16309256349),(1335,549471593488007199),(1336,7969961829222340280455),(1337,1121496923670519958),(1338,1643868842524737570),(1339,136905506832567),(1340,486447588930183215),(1341,1044962122311057582),(1342,129756130836625),(1343,4722803382616940863513),(1344,122408203798455938494070850),(1345,16376496307),(1346,133055471313042),(1347,316948317427456571300552900622),(1348,869297544366366874),(1349,16376365261),(1350,4058644027621698166801),(1351,63227824889926),(1352,174244678830563355141440700973356967067714),(1353,128656685785135),(1354,4353823445353052389407),(1355,4243233079294843084879),(1356,50582501416989),(1357,73752592536779443454320793),(1358,4722911454161906434073),(1359,136905506963643),(1360,103366643761299),(1361,1103497920874348738),(1362,869298093920878737),(1363,106114683740217),(1364,136905037242576),(1365,1121530462399561937),(1366,15839232093),(1367,101167352135815),(1368,1121530462130938039),(1369,396364600662482975),(1370,4353868498392762998809),(1371,576527829895405623),(1372,1121502422369714342),(1373,1099011914909532372),(1374,133605831155925),(1375,70376663924843),(1376,549497984585973839),(1377,121509995192496),(1378,9150422813659485626426),(1379,36876591452328371157786706),(1380,128654538793115),(1381,6936818042712114741386),(1382,1067411942136045615),(1383,549497983914860570),(1384,4501487484230538059807),(1385,101167351095335),(1386,1094498968627724434),(1387,576527830432440399),(1388,544988885588344857),(1389,16711909564),(1390,75264598429068667330437265),(1391,106115422945440),(1392,136905507012792),(1393,8707800021886508138528),(1394,576527830633791543),(1395,106115489800225),(1396,8744779075131332714570),(1397,9039746829724359712782),(1398,1053945679448522926),(1399,12282282134),(1400,129757137608891),(1401,16309297309),(1402,316948317427416042752398581785),(1403,284756435243643170799032221702),(1404,4501532538369625972762),(1405,576527830231138359),(1406,576525631207882859),(1407,50583038287901),(1408,9150404799260976144438),(1409,544983389170819097),(1410,134155184070813),(1411,833236304170188832),(1412,544998782669152281),(1413,9187577556774378152130),(1414,16711909533),(1415,31738066351074600693334050),(1416,7158129430352400441490),(1417,70376865292398),(1418,106115422748825),(1419,576525631207882811),(1420,616564265231199967617458257975),(1421,134703866249410),(1422,1802445),(1423,544732307376438528065820622880),(1424,58829241442374),(1425,106115489857681),(1426,136903694917816),(1427,70376663965806),(1428,16376365241),(1429,136903963377877),(1430,576527830231138391),(1431,123617129618057371515715618),(1432,63228093284426),(1433,129207784562893),(1434,1062978719844114637),(1435,73450951463264434129584322),(1436,122105972343539085047332898),(1437,436899747295928349),(1438,134702792401050),(1439,1058449279075721355),(1440,1121524414548639938),(1441,1925340),(1442,106113610784913),(1443,1990851),(1444,1925213),(1445,16712040636),(1446,121509458231453),(1447,1062959476242874525),(1448,16712007863),(1449,2028448957264014187378789499289617),(1450,136905573990553),(1451,130306356609218),(1452,15839338672),(1453,486447590205251631),(1454,100617260572822),(1455,96218408689806),(1456,16376496285),(1457,4722803367771655045151),(1458,127008761258150),(1459,106115422830746),(1460,833236304170287136),(1461,9187519004480590168217),(1462,1094504467058360499),(1463,15034138703),(1464,16309387452),(1465,12550750362),(1466,15772360905),(1467,16309305531),(1468,133606435250363),(1469,16309379260),(1470,1090000316400255177),(1471,1094477526137757862),(1472,968374537145409671),(1473,1121515618656944322),(1474,436889849744826394),(1475,70126220951343373106135234),(1476,1121515617918664857),(1477,16711999704),(1478,16711876809),(1479,9150621009984228008136),(1480,129757137559709),(1481,16376365243),(1482,16711909563),(1483,842273746773524627),(1484,1117021915238310102),(1485,136903694917815),(1486,103366643867802),(1487,102816619405466),(1488,1008927826257715356),(1489,549497984585949210),(1490,106115422896298),(1491,1058473470882119874),(1492,121510599155912),(1493,113811668074550),(1494,977334451627892768),(1495,102816686727318),(1496,129207180558530),(1497,702614870398582801),(1498,1094477525197996179),(1499,134156190974157),(1500,75264598447103409489559705),(1501,16309256380),(1502,1121530463137759433),(1503,9187451438390478127288),(1504,63228093325386),(1505,6604483882421463040082),(1506,16376365235),(1507,136904701657286),(1508,1121517268058636493),(1509,134703127953568),(1510,120959232606368),(1511,71032952214041143761485966),(1512,102815746990234),(1513,436899747295928351),(1514,1121524412534538294),(1515,549497984988602410),(1516,15638167729),(1517,792729752825897095),(1518,8633913992245169733770),(1519,71031845175179849388621963),(1520,96218677125262),(1521,1058449279075868826),(1522,127008761233447),(1523,16376365213),(1524,8670911078028834889870),(1525,69823804902845401987997718),(1526,36876296263881447094837295),(1527,873796744135131270),(1528,517972787932479526),(1529,102816082509963),(1530,1040432681274695830),(1531,4722659249284238778385),(1532,67707557569739948162424879),(1533,1040455773166624934),(1534,5030567478077582940749641472671776),(1535,1067476271821914268),(1536,1099001468609331356),(1537,604188189753744407067167522971),(1538,15839232179),(1540,977397681063739568),(1541,529885489643861556370325504032),(1542,9003020029747459407968),(1543,36876480744838482845556778),(1544,136905037054153),(1545,136905507037410),(1546,136905574211810),(1547,113259361722383),(1548,396364601467789343),(1549,1008923974476701785),(1550,927827290380263451),(1551,554660008826812758685718421535),(1552,927847080649941007),(1553,8929021365024385925136),(1554,7158183480145401471146),(1555,4501537042520552955954),(1556,824256600088977543),(1557,4722803382616336891921),(1558,69823103782471361639809159),(1559,8523413693231168536710),(1560,1094503917571063974),(1561,8486466149785069477952),(1562,12550873258),(1563,127008760971335),(1564,121510397894802),(1565,9003105604190109843602),(1566,4722803375466357170193),(1567,1044958822836748464),(1568,1008908581582118970),(1569,819740900598718518),(1570,15772483760),(1571,8707800018038217441312),(1572,58034195302167282289475616),(1573,9150512881256066981969),(1574,136905507045564),(1575,247614305056168015007240699910),(1576,869298094726267040),(1577,1058470170803527855),(1578,1040428282691043463),(1579,1040455770549117063),(1580,788210208870621214),(1581,7158142941701373878410),(1582,58639691477384140665700490),(1583,1062964424447901884),(1584,824250548479680542),(1585,16443203723),(1586,963872035351486494),(1587,932325396946477086),(1588,1053944579198673062),(1589,65289410570967669760229521),(1590,106115422945456),(1591,436884901741330464),(1592,8597223194668955984042),(1593,16712040635),(1594,1121520017039106242),(1595,1053945129558458539),(1596,16376488124),(1597,12953510064),(1598,4501537041969656291378),(1599,1117015867252736089),(1600,7600761199081552486428),(1601,53331817357341),(1602,134702523932838),(1603,8929233021562488823895),(1604,96768768655499),(1605,12953518240),(1606,9187451432342090342575),(1607,8117414157133615890576),(1608,129200267509790),(1609,103366643630227),(1610,576514084523204637),(1611,9150548930944343949422),(1612,4501298320399858393117),(1613,7969822190145430036616),(1614,576527830432440367),(1615,75263159416379038799962248),(1616,8154438278260953989296),(1617,74961998034774437586477204),(1618,96768768458791),(1619,103916198355094),(1620,101167351849095),(1621,1094498966211616915),(1622,7158129430351393734795),(1623,1040432130981437511),(1624,869283245211238416),(1625,106115490046112),(1626,1062978719843827886),(1627,136905574113464),(1628,549502382296875034),(1629,828762947891437703),(1630,1121523862913605782),(1631,1089919494173999126),(1632,133603012305062),(1633,8265105178570498179094),(1634,8929233055646141317142),(1635,106115422937263),(1636,4501501009324950544426),(1637,85772310077578),(1638,128103306305670),(1639,12953510063),(1640,941366132379713688),(1641,130302598029450),(1642,62871780364736984255660168),(1643,932333644021956752),(1644,846779546229465235),(1645,8633923006042299809963),(1646,1053948428227633326),(1647,129207381795003),(1648,968375087236792473),(1649,85772309971079),(1650,36876591447820373215297586),(1651,914334090999971996),(1652,8670843516337842946223),(1653,96218677125259),(1654,102816619511962),(1655,788223404419457159),(1656,869298093920854161),(1657,1094477526137757831),(1658,842274297670328455),(1659,529893348547276877238024585247),(1660,136901748514982),(1661,544998782669103126),(1662,134156056494257),(1663,8634121186418619629703),(1664,136904701575352),(1665,9187451442788793073848),(1666,102816686727334),(1667,1121523863114940586),(1668,102816686727303),(1669,842274297670353043),(1670,828762948696760467),(1671,968375087236792467),(1672,1040432681274720431),(1673,927798153926205470),(1674,4722911471757045719072),(1675,75264192388993574048071712),(1676,136904701567127),(1677,12550815898),(1678,1121523315976356014),(1679,486447588594638895),(1680,1008919573410086987),(1681,481918149437243418),(1682,481935742965604383),(1683,2040001),(1684,134156257861819),(1685,96768767647783),(1686,128655343706227),(1687,1089997561647743031),(1688,963870386016215063),(1689,517946396499173398),(1690,549505682912428129),(1691,73148276912643758413807648),(1692,8264843986837359870045),(1693,66498447197151379519078544),(1694,963872585039691799),(1695,10469466139),(1696,1008885483583037465),(1697,9150620988537844391975),(1698,3947868970543292342289),(1699,73148645811492583603830831),(1700,127557241798801),(1701,13087752347),(1702,4058639521273291857951),(1703,3800421135787424604191),(1704,4353823445353052291103),(1705,770176012641493030),(1706,4722659249834464370713),(1707,842274297670189191),(1708,968380582781444234),(1709,134705208361089),(1710,1099011913835569335),(1711,21270122678702284805864631359540248598),(1712,355810761995763743),(1713,134703195054263),(1714,576527830432407599),(1715,463918595744325646),(1716,436884902009765920),(1717,26598987721399481596559367),(1718,8744797146709279252654),(1719,1040455772629491847),(1720,2028404386284037923464322595741730),(1721,1002768005516987078039959044162),(1722,64684431138816591129526358),(1723,963870386016665623),(1725,770182610449481754),(1726,75264598447094061358571606),(1727,1058442681200525451),(1728,70729798237268071574225031),(1729,1121530462734844057),(1730,529884280718041941741217964063),(1731,136902151209120),(1732,129206509478058),(1733,136905507004600),(1734,4501537035372519235631),(1735,7895755949985254301746),(1736,2312442309725920209139147519655954),(1737,1040456322452422823),(1738,126456052375695),(1739,133605428469948),(1740,4058639506428005761055),(1741,1094503917570965678),(1742,12953444512),(1743,770182610516664346),(1745,12953477295),(1746,544971292731113504),(1747,8523413689380864647334),(1748,851233660249440288),(1749,963823652343128097),(1750,67707741492228087580327968),(1751,22747329062815746752934493245897516432502106316847),(1752,136905506914461),(1753,69823362135971431585595439),(1754,1121531011417104578),(1755,9187442380057355141167),(1757,136905507037415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082973,get4 s2082973 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082973 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x301e2c7831b16e1 0x1d02650c4671941 0x301c3fb81fd14be 0x297e3c582670ff2) (w 0x1e2a603cc070ff1 0x1a7c427874119ee 0xef44e64cf78602 0x13ec39183071332)) (q (w 0x1d6c3f987c709ca 0x72c0e38bbb0e82 0xc0460387f719ee 0x1e2c13387f914be) (w 0x301e18d869e94bf 0x1e8452f82c30e0a 0x21401d87730f16 0xa9252fc6b10ff6))) (q (q (w 0x1a7c3a0878b1a62 0xc0433f8d8f0602 0x2143c587a11b1e 0x297c358884f0ff6) (w 0x1ac60a489188cff 0x252c31a852b1299 0x7d40fe87f70b1e 0x16ca4a6c30105e2)) (q (w 0x15346d74a5f883e 0x177c26486170abe 0x33de3a0878b1b0a 0xc1415084fb0e45) (w 0x35c41774d798602 0x1d6c3f987c719ee 0x35e43a081490f16 0x33de13188c10a56)))) (q (q (q (w 0x1e2c67b86031b5d 0xb846c14cf79af2 0x35c41534d838bbe 0x18fc6c18d3105de) (w 0x1d6c3f987c719ee 0x35e43a081490f16 0xafc0ef870499ef 0xbb20efc7b50f16)) (q (w 0x5246bc81df19ee 0x1ac20efc7410f6a 0x99c3a08149129a 0x77c3fc8a3d0f16) (w 0x1dcc3c587a1018a 0xee33f80850076 0xea062c3011231 0x1e84315867f1a4e))) (q (q (w 0x77e21387448077 0x216a33fc2731485 0x31e17782eb018e 0x316a3a2c9050c91) (w 0x75c5fa82b11912 0x316e4828c9c929b 0x1e8400d82d30e09 0x6e3a087fb0076)) (q (w 0x33de2c7830116e1 0x3176481886118b9 0x252a6bcccf70659 0x344415885370472) (w 0x36b418086350512 0x163c62e82491af2 0xec3f8864f0f92 0x14e467e886698bb))))) (q (q (q (q (w 0xac41398289050a 0x165c3fa81d7129a 0x1f2400d8c5d0fee 0xa3c5074c5d8076) (w 0xacc2308a1c941f 0x287613985e70ba6 0x34d259ccb39065d 0x28743fc85f30c4a)) (q (w 0xec3f887a11686 0x34443464d798ff6 0x26f26c1c273056a 0x1fdc6c187f90c52) (w 0x193c3d0801b1af2 0x31743fd803b0fe2 0x16c45ac8c5e8037 0x6e00d87b498bb))) (q (q (w 0x1c8a6bcc2d50075 0x13945a684911676 0x17b45a1856b0c36 0x2cee01d87c916a2) (w 0x102462f831f1359 0x2cea4d6c45316b2 0x279c3a24b3b9af2 0x23342b285970d1a)) (q (w 0x18a401d864f16a2 0x111a3a2c7a10fee 0x279e2e78abd04fe 0x35e62ef85d1115a) (w 0x1fc400d8b3b0e89 0x17cc3fc401b8f6a 0x2cee08288768e8b 0x2b8415083a71699)))) (q (q (q (w 0x6c3b94d83915a 0x36164988c5e8037 0x1fc43d0862b1a69 0x1fec00d87f50b3e) (w 0x14cc4c94d359092 0x1f245a68c0a9b1f 0x3686216896c9817 0x1ed412482611816)) (q (w 0x288c2294c0b8b1e 0x1e845a184e51816 0x87c3da87f10c9e 0x16843f14c0b8036) (w 0x302c69a4dad8c92 0x34d60e28d529817 0x183430884590bb5 0x29d653a858c9b5f))) (q (q (w 0x1e84314859b121d 0x243e3fb87f10c9e 0x14ac6d48acd0c69 0xec3d085e71326) (w 0x15e41e9858c959b 0x2b343f8458d96b6 0x26f64de87f8959b 0x1fec3f8864f159a)) (q (w 0x2b363d0859b0c52 0xbac177814110b5 0xa643f9831f0e46 0x1e840fe86290076) (w 0x10b42d941418b6e 0x16544c44db98ace 0x5042e986350c6e 0xec3e482730bce)))))) (q (q (q (q (q (w 0x17941b241419b72 0x2d3431c86370b2a 0x1f2418083050e46 0x5066dc87a10282) (w 0x93c12586e5137a 0x193c566824904a6 0x166c31487fb0fe2 0x243e48787a10fee)) (q (w 0x243a4c4c9b70c71 0x243e00d87b51816 0x163c32789711899 0x1fe44828b16937b) (w 0x1fd432787a1137a 0x26f412489ac937b 0x167c32787c90b1e 0xb546c149ad8fea))) (q (q (w 0x72453a49bd8f92 0x2d6c2bc823107a6 0x1c8c4de87f90a5a 0xcb41808303060a) (w 0x167c01d875b0fe6 0x7263d081fd0c52 0x316c01d8b691af1 0x16321e9c7a10c52)) (q (w 0x26f435d87f90a5a 0xc0418287230cba 0x724127824b07a6 0x1fdc346862903fa) (w 0x1fcc3fa859f135a 0x193c01d87a10eb6 0xf4e2b28b508393 0x243c01d87f10392)))) (q (q (q (w 0x2d3a00dc7b50036 0x132c30e41c99b42 0x6a2c6c2db0ad2 0x6e3da87f11b56) (w 0xac235dc4911159 0x36b2487c2850516 0x167c6db49ad8a0a 0x253442488f4937b)) (q (w 0x1fe247ac03b0f92 0x17cc3fb86e50282 0x254c129824b1092 0xb1c47a8773135a) (w 0xcb419582490576 0x1ed43fd864d0c56 0x50600d85050f42 0x29b447acb130ff1))) (q (q (w 0x1fec2c787f70b32 0x14143fd864d0fc6 0xc1439184fb0c72 0xc0400d87b50f42) (w 0x17ac5a041418282 0x261416a861b0c3a 0x21ca4a9c7c90b2a 0x17b431988890a36)) (q (w 0x6c01d87c912a6 0xb4c64d41418282 0x273c2ca84c092a7 0x1c1427d842f0a52) (w 0x62c0c387230dca 0x1ed43e487410302 0x6e0a0817b0036 0x1c8c0a0c1810e81))))) (q (q (q (q (w 0xec168801a8983 0xcaa42fc01b10be 0x16643f649ad8582 0xb0438b4acd902a) (w 0x17dc2fe88189683 0x302e0e28652969f 0x285a62dc2531291 0x3bc4254a178406)) (q (w 0x36de04985089af3 0x11ea6dec0970489 0xcb26dfc341068a 0x25c62a4dc184a6) (w 0x370e144861a98ab 0x95e15e8257065d 0x137a6e2c59b0089 0xc2a238c51508e2))) (q (q (w 0x1a6c1b946898d12 0x104c27385490d37 0x146428a8479079a 0x26d21e6c4911712) (w 0x207a2a4c51509ae 0x7c1e649b584a6 0x40c30282a908f2 0x20fc35e43cd8922)) (q (w 0x371e30085fd1022 0x1e526e4c53307c1 0x10526e5c6050bfa 0x1a9633984158d4a) (w 0x2386472837d11c1 0x2dca6e6c6bb0a29 0x8146774dcf840a 0x37463028a9499df)))) (q (q (q (w 0x1d3e2cf874f0e8d 0x2a526e9cc2b0db1 0x11bc44787830576 0x375e04b82469bab) (w 0x376617f8c0b0481 0x15626edc289196d 0x14522acccb70b96 0x126437845cb9132)) (q (w 0x167c3f44ddd8a2a 0x15942ac4ddf8b42 0x309e2fe8c268ab3 0x1efc6f0c4991095) (w 0xb041524de38f82 0x58c17d4de58206 0x18043c8416b82d6 0xe9c2674de78c0a))) (q (q (w 0x37a630d861908ce 0x37ae00681dd11e1 0x1be26f6c46f0a11 0x1bf23bfc9370efe) (w 0x1bd249bc93712f6 0x25ee2378d3101f2 0x1146f7ca930c91 0x37ce0b18b949be3)) (q (w 0x1d225aac5ed16a9 0x188c2e14df5957e 0x12445aa4df78872 0x2b842a88c029bf3) (w 0x27ec257874b0bbe 0xe1c20383670dee 0x440468b890832 0x132c261812d0012))))))) (q (q (q (q (q (q (w 0x2d540a781b719ce 0xbdc17a80d91be6 0x177c55d42f782f6 0x12be2c7820e8833) (w 0x2e546398b4d0022 0xc5c17e8b550996 0xa845ff8c4c8aa3 0x83c2c9898893f7)) (q (w 0x2e545ff8c729807 0xbdc2a88b550986 0x2d345ca42f79bf2 0x2ffe4ff87108aa3) (w 0x14543df84e50541 0x40c0bd83171096 0x5ec39c87831892 0x26c40fa892c9893))) (q (q (w 0x6846f982fd0db2 0x1cd437b8045062e 0x312417b86470c0a 0x309a17bc17b1bf2) (w 0x22b42ec88030c46 0x3312496c2630c36 0xaec496849104ee 0x1e343028103152a)) (q (w 0x141c13182f70e86 0x22cc257863885ef 0x12be18b816b05f2 0x309e31186271029) (w 0x293e2c1834b149d 0x200c624c1031095 0x2e244fd8c030f1a 0x4c17c8b550986)))) (q (q (q (w 0x300e17d88b3029e 0xc546018bff0e85 0x5ec17b84af1bf2 0x2ffe1cb864885ef) (w 0x188c6138b3f0d79 0x1d2a673c6491807 0x9bc17b4df79bee 0x186c2ec8df69bf7)) (q (w 0xacc0948b549bef 0xbdc16d8dfb1bfb 0x27244788db485ef 0x73412487bb196e) (w 0x37541548233038a 0x1e0c36e810300f6 0x3756320863f0c9e 0x37543db89b50dcd))) (q (q (w 0x19046f982fd03ea 0xc5c43d81a104c6 0xd942ca863890f7 0x17ac2b589b5969a) (w 0x2f226eac61b0c3a 0x130c5c48b4d127e 0x1ec46eacdd50996 0x37526f9c2db0c9e)) (q (w 0x21ec16d8df30f9a 0x15643dd487b862e 0x10e40e281cd0f7e 0x2a5415d84df0552) (w 0x375609f82630206 0x13ac6ea826f0f05 0x18f432787390e36 0x15643ff4dfb8c7e))))) (q (q (q (q (w 0x12440e281cd198a 0x2a5415d892d0552 0x1566131878d0206 0x21ec6fd874304de) (w 0x1efa43dc63f0a0e 0x24b6219843910da 0x1c6c275813f09be 0x37ee31e864f0e72)) (q (w 0x124426189fb1989 0x1d0c081850716aa 0x22843c64dff862a 0x22cc0a78dff01a6) (w 0x12bc6fd831505f6 0xbde02282f710f6 0x1fd243dc59f12b5 0xaec41048a19bb6))) (q (q (w 0x5ec3c5887b1142 0x11403d82530c9e 0x22860d086e504de 0x164c1e082f30b0d) (w 0x22b42618b8913f6 0x188c31387f90fee 0x28f2179c5070f92 0x26f4179864904ee)) (q (w 0x2d52179c5070f16 0x1fc432782f3025a 0x114450826f0a0e 0xbdc3f887b50e82) (w 0x248c4d148a18a0e 0x35f42ef88ad0ba6 0x248e283878b147a 0x248c5938dcd0ff1)))) (q (q (q (w 0x141c2758045137a 0x12bc39182e11247 0x256e28387f102f6 0x22844ad82db1bf9) (w 0xbdc3f887b50c9e 0x379440942f78a0e 0x256e1fd8c469143 0x1bb4160858f0786)) (q (w 0x25b45a64d7d8de2 0x7c42c784090c72 0x1f7c4068765102e 0x1ec19782c112b2) (w 0x166c4508d7d04a6 0x378437748a18b3e 0x25ac2e14d7d8de2 0x205c40c858f0872))) (q (q (w 0x35f4129832f0582 0x40c324859b1142 0x163c602496b862e 0xc5c2cd8793180b) (w 0x1140bd896b0c92 0x35f6426826311a6 0x1a246e6c2150465 0x1ec6e08a95057a)) (q (w 0x20343b286f104a6 0x1e526f0c6451bca 0x35f43118de104ee 0x234c02282e702f6) (w 0x35f60ab884d04c6 0x10d420884130d35 0x11e428c81cb039a 0x126408182a908ee)))))) (q (q (q (q (q (w 0x1ebc3e086dd0f06 0xfb40bd8d7d0f72 0x213413188d3008a 0x183c4b185148d37) (w 0x1d3462d86d49afb 0x1a6c39c87351bfb 0xbdc469817b0342 0xf0c40c469b808a)) (q (w 0x137c2708439075e 0x204c2c784eb027e 0xb046ffc8170e5e 0x19242cf859b152a) (w 0xdfc51489ee9c03 0x350c299855d0802 0x1f8440b82a9038a 0x188c3138de51032))) (q (q (w 0x213413181031c02 0xb1c18481c29453 0x226437b4de5865a 0x234c2838a291c07) (w 0x381624c89fe9453 0x28a4703c7c10e36 0x38143884a2991a6 0x5ec34d8a290e9a)) (q (w 0x1a6e17b88d3008a 0x166c704c58f102d 0x38362c786ec9c17 0x1a4c33983450039) (w 0x7cc29e86b30d6a 0x104c31b85d90c16 0x20a427284e909ce 0x167c2cd8e0d0a2a)))) (q (q (q (w 0x163c3de41f38932 0x163c3a446b38b36 0xf142c346b58b36 0x38464ff872a9c1f) (w 0x3824709c4990b1e 0x385e59388189c2b 0x2a3a70ccb271029 0x9bc34d4a8f86ce)) (q (w 0x386e2108c468d37 0x37fc3a64e1d8582 0x387e24c8e109bff 0x298a709c59b1c25) (w 0xf0c56a84010016 0x1bda531c5070a66 0x12647098c470582 0x19142cf859b1bfe))) (q (q (w 0x378a709c0450842 0x1eec3de810314c6 0x384c39c87830d66 0x378e022859f0b36) (w 0x350c2a6852b16ed 0x218c531855f1026 0x189c20488171c12 0x385c27586490a2e)) (q (w 0x388642680450e5e 0x1924313858f0e55 0x388e24c884d13fe 0x12647118e1d0ded) (w 0x381c70ece210def 0x5ec25781b71bc6 0x381e34d82f711a6 0x383a710c3151165))))) (q (q (q (q (w 0x7cc35a4e0f8412 0x36c2be85d683e7 0xbec17c88b3029e 0x2afc40b4e23862a) (w 0x382c70b8e231c4b 0x190c2384e23808a 0xc546b1863488e3 0x38a623886489c4f)) (q (w 0x4fc2388e231c4d 0x1f843a6872f09d6 0x166c70a4e2382f6 0x2afc3954e2b808a) (w 0x38b624c85f713fe 0x3842715ce2b0b1e 0x1afa708c0450b36 0x1afe5ae8109020a))) (q (q (w 0x3844717ce0f13fe 0x38447178e2c9c23 0x5ec7118e2b0932 0x234c34d8e07095e) (w 0x189c40044af85ee 0x89422986490d37 0x3544197824917f2 0x234c0bd878d113a)) (q (w 0x163c4884e078f6e 0x189c2c788009c23 0x381c7138e110c92 0x12bc3e68743113e) (w 0xbdc46980450a0e 0x5ec62d86e4895f 0x10842e44e238f6a 0x2d0a2e4c59b0fee)))) (q (q (q (w 0x26041af83610a02 0x9dc2c78a630842 0x19243fc86270fee 0x388c0d085c9164e) (w 0x5ec3c58895109e 0x234c25787fb0f6a 0x388e283804505ee 0x167c6d9cdb30fe9)) (q (w 0x358c31b4e2f862e 0x2c4c3fc827d02d6 0x1f240db83171c5e 0xbdc46984af0ff6) (w 0x38be7118507008a 0x38c63fb858f1c4d 0x38ce28387c90b36 0x56c196806513d1))) (q (q (w 0x1024459808d0602 0x424082851710ee 0x4fc275817b024a 0x141c3a081a10e46) (w 0x2c4c3fc827d16ba 0x1fec7118e2f1c66 0x234c25787f10f6a 0x496283804505ee)) (q (w 0xbde3f586210fd9 0x11bc257c1250a11 0x388e2c78a9293d3 0x2902717c6270fd5) (w 0x2c9c3774e3589ca 0x1fbc62d86e29c6f 0x1b6271dc7891c73 0x27da71ec6f10582)))))))) (q (q (q (q (q (q (q (w 0x102441449f78abe 0x4246ab4e3f8b62 0x17f45934d5785b6 0x390e4ec87489c83) (w 0x39163c48afb0fd9 0x2cf2723cc2b0db9 0xc046e04b3d8626 0x392e1c2848e9c93)) (q (w 0x53c005810701b6 0x1e2471c87b29c9b 0x393e34a8a6a9c73 0x39463778e0d1899) (w 0x2d52729c58f15d9 0x395e2578e55897a 0x383443189290c69 0x145c31384090dda))) (q (q (w 0x1bc416085f90c92 0x168418b8dd31856 0x11471c80451c8e 0xedc4a48e089253) (w 0x1684207825307ea 0x17e455f8e0c9ba7 0x18e42d08dd30de2 0x163c49d4dd389ca)) (q (w 0x374c36c840f0b42 0x136249dc4e50c72 0x24ec36e88b9081e 0xc5c71c89290b42) (w 0x1140bd81b7182e 0x24ee62d87fa9253 0x24a60928e571251 0x234c3278e550f69)))) (q (q (q (w 0x1fc2494c9e91252 0x27a64f489291caa 0x27a44698c5b1009 0x24a43db878d0dce) (w 0x3912494c04502f6 0x274a4f4c7ed0c46 0x39542844dd389d6 0x13c427786969c73)) (q (w 0x2bc6ac813489df 0x16c45078c63052a 0x18d46d0849118be 0x167c71187e912e6) (w 0x38ba057c7c50fde 0x2bc4f4864916f6 0x24c43c487ef0bf2 0x1e243d987ef0582))) (q (q (w 0x1caa057c8d302f6 0x2542278c5f913b2 0x114c31c8635084e 0x92427889518b1e) (w 0x13c639782c1065e 0x254431a824915d5 0x13ac4e988171c12 0x53a4f4c0890b42)) (q (w 0x2bae10782fd1542 0x391e2a0853d0c19 0x8da72bc9d90fad 0x249a72cc1bd0376) (w 0x12c7238e591cae 0xa9407d80ff15d6 0x93c4a88aed04c6 0x17e419782490496))))) (q (q (q (q (w 0x168427889e90582 0x1e4a278c0450112 0x1e544e9892796f6 0x1c5c3cb84eb1626) (w 0x13c602285a109e2 0x189c3a58b7b0e91 0x22a432489e98c46 0x13c602285a109e2)) (q (w 0x1efc3138b7b0f79 0x1f0445c8b130c92 0x1142d088d309e2 0x1cd44d6874c89e3) (w 0x13c618a84f095d7 0xc0412489511001 0x1924195832f0c4e 0x1e34402889d0bf2))) (q (q (w 0x2bc2d084f10f6e 0x68471c88d30a12 0x4940bd80451252 0x4961378ce0815f) (w 0x52494c609065d 0x388c71349518296 0xb4c0924e478f8a 0x395e13e8b5c824b)) (q (w 0x38247134e5b8fda 0x395e0868e569cbb 0x12ba72fc26f16b9 0x1ea2057c0af024a) (w 0xf32257c7a7134e 0x1e443e98807069e 0x32dc60a861b0dd6 0x1142cf82e10512)))) (q (q (q (w 0x10cc43643cd84c6 0x12bc1e6814909be 0x1142cd859f0c8a 0x208415d861c879b) (w 0x12be3d386db0aca 0x30560a4862b1c51 0x1bba730c40903e1 0x1bb40a48dbb1282)) (q (w 0x1ec11586db0dd6 0x166c2cf86451362 0x124442587aa8457 0x1ea408184af1b76) (w 0x2982257c7810f4e 0x16541cb87d91712 0xf3427289a512ae 0xf36022859b0bbe))) (q (q (w 0x94c2b28e6110c5 0x1f6c4058811102a 0xbc24a0c6ef0ec6 0x40c13382a90452) (w 0x2d52114c6470c8a 0xf344a08229004e 0x166c11584af0292 0x8ae1f680450b3e)) (q (w 0x1ec302882b0db5 0x12ba1e6c0451362 0x192411a8627039a 0x1e0436d860504a6) (w 0x94c6a287929cc3 0x372c6f386d91b76 0x398431586490c0a 0x11411583cd879a)))))) (q (q (q (q (q (w 0x1b1c62f422b8036 0x384418087ff1552 0x18ac3248dc110f6 0x1e8c302825300f6) (w 0x8ac3e6878d0dce 0x2bc00d804502f6 0x1ffc1fd8aa89cc3 0x7d40e6858f0b0e)) (q (w 0x351440f82351002 0x1e34373825300f6 0x398432088810c9e 0x39860fc80af008a) (w 0x191417782230659 0x39962c78aa89cc7 0x1e9c3d48e678842 0x1cac6dd88e89cd3))) (q (q (w 0x398c18288e70452 0x39ae0a4859b0b3e 0x1e4a736c42110c5 0x39a473587911cce) (w 0x263a734c59f0b36 0x304c30b87a70a56 0x124446d85df1b76 0x2c9c4ff86490f56)) (q (w 0x263e3c087190c0a 0x18ac2758ab70e2d 0x193c734898f182a 0x1aec60c498f808a) (w 0x174c6a884330576 0x200c1318d710bbe 0x18ac48c82ed05de 0x23ec3d18605060a)))) (q (q (q (w 0x1d743e5878d0e4a 0x6c022898f0ffa 0x193c3a786488d77 0x1814315830509d6) (w 0x1d0c39a87110e6e 0x5ec73081a10d76 0x1424057801b008a 0x13bc2b28d168e9f)) (q (w 0x73415d865d0f4e 0x1d4c11a832f038e 0x203a4c7c7a50f36 0x345e3ec881515ba) (w 0x1e043d68c5b0db5 0x298c13188a09cc3 0x382c40988171032 0x22862cd859f109a))) (q (q (w 0x298e19782251aa1 0xc0411488a10582 0x22860a4884d1cc6 0x2284734c62b1305) (w 0x19da450cdfd109a 0xb1c27484e70826 0x208428a88290606 0x1e5c44c8253065a)) (q (w 0x1d443c287350db2 0x228646988a10f1e 0x39844508e070e85 0x234c022817b036e) (w 0x2bc00d874f109a 0x13e627c87169bfb 0x1c626fecdfd0a11 0x378a703c7ad1c0a))))) (q (q (q (q (w 0x18ac3248e0104c6 0x378e42680451c0e 0x23ec31583051abd 0x378c44e87a30e4a) (w 0x213446980450206 0x1e3444c84f89abf 0x26b227cc01b1abe 0x1d3439a8737060a)) (q (w 0x13e646984f90e22 0x1422370c0cb0dc1 0x1d3c6fe81a109f2 0x1efa3a7c0af02f6) (w 0x8a43dd87bd1186 0x19242cf859b0d66 0x11439c81490c56 0x291a461c7830f32))) (q (q (w 0x137c21c892d10ea 0x192c31e84910a1e 0x360c09688748a1f 0x143c42587bf0542) (w 0x40c18f864b0f62 0x1edc0db87390292 0x4b646987990f06 0xf9c287cb8916a9)) (q (w 0x21d63d886370c6a 0x223c00d812d1185 0x1efa096c0af0e9e 0x12443dd87bd1772) (w 0x27fc2cf859b0452 0x1e0c09e862b0c92 0x38143e048c38e72 0x3752461c71b1186)))) (q (q (q (w 0x1ce438d8dfb09d6 0x230c469892d8c7a 0x1e0c3cc812d0342 0x5ec3a787b7111e) (w 0x4b6057801b008a 0x17ac1fd882f127d 0x32dc2c7874f90c6 0x166c3d387a90aca)) (q (w 0x9cc159482f8b3e 0x188c3d588ad0252 0x230e16d882f0c92 0x4a426186151575) (w 0x1eac2ef88ad15c2 0x230c30085fd0f4e 0x4b428482db0036 0xb3a30ac0af008a))) (q (q (w 0xcbc11a830903ce 0x15943a748c3865a 0x1bac3768e0d196e 0x2e242c787d88e9f) (w 0x10242728bc90c72 0xcb418088290a2a 0x1d3c1298b550922 0x1140bd859f0b36)) (q (w 0x17f458b4a4785b6 0x130c1a78aba962f 0x357e45685df1b06 0x13946eac58f0c71) (w 0x357c60a8d471bc7 0xb6c1968301162e 0x18040fe874e9a8f 0xacc131898305e2))))))) (q (q (q (q (q (q (w 0x2d5409481490c56 0x6dc5238d4704a6 0x2bc00d804502f6 0x291e30a812d05b6) (w 0xc144738e670e55 0x167c2cd81491cc6 0x2cb439648e7808a 0x18ac19683010542)) (q (w 0x272451f87289a8f 0x13ac6a382490842 0x28fe3158c1509ca 0x5ec52381a111ce) (w 0x185630a80af0036 0x2b740fe83830fb1 0x1cb4063858d0aca 0x31e14c87270e52))) (q (q (w 0xac455786a11889 0xbb40fe82631a2e 0xb6c063813d05de 0xe0e30a8508818f) (w 0x7e230ac5fd0e59 0x36d455443838706 0x167c70887ff196e 0x357c4014a478f9a)) (q (w 0x94c1968b170602 0xb6c0bd86e7036e 0x16c42ca850e9a2f 0xc14196824917f2) (w 0x291c68b81a10e4a 0xb6c00d804502f6 0xe0c3d187cd025a 0x360c4014a47815e)))) (q (q (q (w 0x94c1968b170602 0x1f340bd86e7036e 0x18042fe80c6962f 0x109c5c440c78c92) (w 0x200c40088ad08a6 0x93c06386250c52 0xc1419682490496 0x168458b81a10e4a)) (q (w 0x1140bd8a470fca 0x1f3409682db0036 0x1d0c05783830f46 0x2d2428a40c78706) (w 0x5ec2cd87a90707 0x114a523c499008a 0x20a446d840904c2 0x27fc38c4b178c92))) (q (q (w 0x12645238b170342 0x6c0bd88a50f5a 0x3112523c0c7015e 0x32d413082b10aa6) (w 0x2c5e18f86350512 0x345e70686ed0dd6 0x382c4098b17102d 0x19da6a3c59b0b3e)) (q (w 0x163c3eb87611012 0x13a427384130c72 0xb1c28a882909ca 0x345c4108d470932) (w 0x167c19683010606 0x19de58380450b36 0x1bc470684991c7d 0x6dc33b824904a6))))) (q (q (q (q (w 0x31c523812d02f6 0x2bc022859b0036 0x351e2c789889a2f 0xc14397872b0932) (w 0x37ee1968db58602 0x6840a48db51cc5 0x291c0bd859b1a2e 0x2bc022801b018e)) (q (w 0x37f646d86489a2f 0x26cc3788d451c11 0x139419683010c72 0x20aa700c62b182a) (w 0x380412986f10bee 0x13ac4d9872e9c03 0x38040d0862b182a 0x1140bd8a471a2e))) (q (q (w 0x291e06380af0036 0x5ec0db8b07162d 0x6844d587249a2f 0x38443d1817b1a2e) (w 0x114488859f0ffe 0x2fe422949ab815e 0x24444d58bf98492 0x1e8c3158649008a)) (q (w 0x4b40578a47113e 0x103c41449ab818e 0x13bc28a4a478db6 0xcbc18482c70cba) (w 0xc147314d17865a 0x38fe22987ea9c0f 0x182e2a0853d0c15 0x1d224d5c9ab0a11)))) (q (q (q (w 0x1d3424c859b0706 0x229c31586491cdf 0x6c022817b0e6e 0x31e4d580c7015e) (w 0x1d0a738c5a11055 0x2a0a063c9ab018e 0x32dc5c48a430b2a 0x1f3416d85ed16aa)) (q (w 0x2a0e32788d31357 0x2abc09486a10c39 0x4a616d82b30562 0x31e0968a83018d) (w 0xbc45c481f51b11 0x4a42b282630c3a 0xb6c3d8859f0f76 0x10042ae4a838c56))) (q (q (w 0x7143dd853313de 0x8d430088bd03ea 0x1ef454186490466 0x1ec315814910aa) (w 0x2e245dc87ba8803 0x19246c48601117a 0x7d40fe82230f7a 0x1004094826305e2)) (q (w 0x18ac0a487b10dba 0x1eec73387bc8447 0x13ac60a859f0b36 0x5ec11181a10e36) (w 0x4b400d80450a12 0x2bc06387990f6e 0x13945a187bc8447 0x5ec32485150b36)))))) (q (q (q (q (q (w 0x1e64022862b0f6e 0x88c3e084990bee 0x31c3db80af0036 0x37ca111c0c70e72) (w 0x18f43db81b712d2 0x14da200c14911a6 0x2aa465a896984e6 0x7f41784a838b1e)) (q (w 0x10042108a830f7a 0x2bc3cc80450292 0x31c09482630c7a 0x1424096822311a6) (w 0x1362063c0c70e72 0x16843278c2b0bf2 0x21043d44129881e 0xebc1db84e5091e))) (q (q (w 0xfd428b87ab06ce 0x291c2488b1307ee 0x1eb40948781021a 0x1b6c2d0840f1caa) (w 0x141c60b817b0f3e 0x370c67041298c9e 0x141c71d412d85b6 0x197c33142238c9e)) (q (w 0x145c1ed806b007a 0x7dc05380a5046a 0x103c119882d03f6 0xf62d0864f04a6) (w 0x18ac052c5f91305 0x168401e86d90de2 0xf62838c170446 0x388c41082bb162d)))) (q (q (q (w 0x2a4c2cf86e30fd2 0xf6e32785070b42 0x10060e282bb056d 0x136612982351042) (w 0x193c2838c170dc6 0x136632784d88cbf 0x100611a8401065d 0x198e2c58a791c19)) (q (w 0xfd41e183b70dd9 0x2d642d884090862 0x1bac20082490cc6 0x260c58985f50dde) (w 0x197c26c86f10c56 0x395401e810d07b6 0x5ec08d864f0252 0x2bc0228507182e))) (q (q (w 0x4a606381b702ae 0x200c32e85ff03fd 0x71c6b887ff1b76 0x1d743fe878d039a) (w 0x181c0fb88010f96 0x71c0868a72838f 0x10020fbc1c50c56 0x20144a4878d021a)) (q (w 0x8cc11a81f711a6 0x1b9c2d082531a8a 0x305c09487a30fca 0x141c057804502f6) (w 0x8544c74129818e 0x7de3278233065a 0x7dc0ffc24908a5 0x7de32785170812))))) (q (q (q (q (w 0x181c0fb81ff1185 0x10243d287530236 0x2cba0fbc64f0a2e 0x8cc197832d042a) (w 0x128c34b84530492 0x102c20681f70f5a 0x145c28a87a90812 0x16840448c4113a6)) (q (w 0x1e6c3d2879f0e32 0x1fa20fbc64f0ea6 0x141c2d0859f1716 0xcb411082ee83ff) (w 0x3074390862b060a 0x88632785070112 0x32c1ec85bd1b21 0xbb428b8515089e))) (q (q (w 0x13ac641898302b6 0x3074390862b060a 0x193c283846f0fce 0x1ca43b4872c8787) (w 0xf6638b86030bfe 0x16f414e878f10b5 0xbb4065824b049e 0xc14641832d0656)) (q (w 0x4b4315864f07b2 0x7fc0a4862b1306 0xf0a1ecc045097a 0x193c28387211c0e) (w 0x1c5c2fc872e8787 0x102422987928863 0x145c4e98249053a 0x13ac196832b05da)))) (q (q (q (w 0x5243278431060a 0x16f631585a11306 0x273428a83b11ae5 0x139c34a465f9406) (w 0x280c32f84e90cc7 0x1cbc420ca6b0cbf 0x193c38e87270e26 0xaec1318ce08e27)) (q (w 0x263e195872785da 0x4342008713060a 0x18ac1e185a10b7a 0x7dc11083d90292) (w 0x2bc022817b0c9e 0x4a40d080c70a0e 0xa74670878c8443 0x98c324832b0576))) (q (q (w 0xf6672a88d2853b 0x18ac18282ed053a 0x1f9439288fb0b42 0x4a40d082210f46) (w 0x141c057804502f6 0x193c2004129818e 0x43412985a10443 0x39543a689490e6a)) (q (w 0x5ec36a8c1704a6 0x141c39f87430c9e 0xa760638129008a 0xc1472a898f15d5) (w 0xa740d087111a7e 0x1d0c39b864f0c56 0x31c057817b0252 0x22dc6c787ba8253))))))))) (q (q (q (q (q (q (q (q (w 0x12b430385f51172 0xe3427383590d52 0x1ee4324882d0a2e 0xf642078a8d0f5e) (w 0xfd41d883b70f7a 0x5ec08d86dd081e 0x1ecc39c87b708de 0x35ec4f7429d8a0e)) (q (w 0x22dc22087bb0196 0x12b43038b130bea 0x103422783590d52 0x1ee432485170a2a) (w 0x13ac31581490f5e 0x1ef41d783b107b2 0x13ac64189d3139a 0x18ac14e81a10e36))) (q (q (w 0x1ce43d988ef1842 0x141c09487b70f32 0x2bc02280c708de 0x1d3a057c11b02f6) (w 0x191c6a880c78576 0x2cfc07583e88253 0x8b409486e4853b 0x166c2cf89b100f6)) (q (w 0x37e44254129808a 0x26f46af81031282 0x208415d859b0b3e 0x8b60c7864f008a) (w 0x8b43c880271a01 0x167c32788210576 0x8b6180818f008a 0x10e442584911631)))) (q (q (q (w 0x269c2ab86ef0a56 0xa740a586cd06fe 0x1b640818565167e 0x8b437286eb0dda) (w 0x166c2cf86450602 0x31a094c129008a 0x4a4196832b04a6 0x166c2cf818f0c9e)) (q (w 0xb8430e40c7808a 0x22cc35541298aca 0x8b613e8cf315aa 0x238c2c78aad09bd) (w 0x9842d9429d901e 0x187424888290812 0x167c322829d0aca 0x193c19683010b36))) (q (q (w 0x11416d8253031e 0x23346b18618853b 0xc04116829d0f92 0x167c0c7864f065a) (w 0x11412982db1216 0x2e740c78da8853b 0x1d3c129829d0276 0x167c2cd80c705b6)) (q (w 0xb3a063c045015e 0x360c405429d8f1e 0x260c31186890fa2 0xaec180829d053e) (w 0xcb40dd81e7042a 0x193c11a82331042 0x94c3038157031e 0xb3e173811b00f6))))) (q (q (q (q (w 0xe363118d5f0ddd 0x192431386231ca1 0x1b9436c8605062e 0xb3e3278045059e) (w 0x35a21f4c1090801 0x113e1298441831e 0x242c13788b31b8d 0xfa460144ad85b6)) (q (w 0xb6c485818f0c9e 0x1fd42c6855087d3 0x192448284ad0f92 0x113c180822d07d2) (w 0x242c327825300f6 0x12b432443e985b6 0xb6c485822d071a 0xb3c1f483130dca))) (q (q (w 0x31e3278045018e 0xb3e44c8d470f25 0x1a2414d8215045d 0x95c4b5880d0eca) (w 0x208419682cf18b6 0x191c322815705ce 0x63c129807b0b36 0x24ec3c542578c9e)) (q (w 0x39240c7864f04ae 0x18e212bc18f0c9e 0x145427283171c1a 0x95c37286f10932) (w 0x95e2cd818f0c9e 0x26221c6c7e11cb9 0xc5c1c6849903e6 0x114327859b0c8e)))) (q (q (q (w 0x1f2471841f3831e 0x31c12b859b03e6 0xa6c6f041f3808a 0x63c3278649046a) (w 0xb3a12bc07b04a6 0xcbc12b86490c4e 0xb9c0c7864f062e 0x2ff4129884f02ae)) (q (w 0x95e0c7864f04a6 0x19244b986271c19 0x1bc424c82c1062e 0x213c12b86e50db2) (w 0x42472f42578c9e 0x8b45a786491806 0xc5c19782bb1216 0x94c12b818f0c9e))) (q (q (w 0x242c116429b808a 0xc5c3fc832f0576 0x94c14d87fb1626 0x11412b818f0c9e) (w 0x242c1168e368537 0x1bc42fb831705a6 0x7cc12b829b0dca 0x14243278045018e)) (q (w 0x13946ea872a818f 0x7ce2488a4113fe 0x95e0c7864f1041 0x166c5aa8e4903e5) (w 0x7ce022818f0c9e 0x13bc34a84930a29 0x19740e184110826 0xc2415e81f183e2)))))) (q (q (q (q (q (w 0x11ea14dcdc11042 0x19bc21d835706e6 0x80433e8699000e 0xbf4550814f0096) (w 0x36fc11981f5042a 0x6ec0e681cb0c4e 0xaf46e082350c92 0x63c32781030c0a)) (q (w 0x1e03d825305ce 0x1e3c3a888c30e2d 0x1a100c18f0c9e 0x7cc12b82011c92) (w 0x11408d825300f6 0x181c063818f0c9e 0x7ce6fc89fe800f 0x63c32780070da6))) (q (q (w 0xbcc4914007818e 0x1b9439188210576 0x63c3278045000e 0x94c14d4007818e) (w 0x305c37187210f12 0x1f8c3e187590fce 0x7c2100c18f0c9e 0x20343b2872f0612)) (q (w 0xb0415e8dc10fbe 0x94c0c7864f04ae 0x193c49d81f180f6 0x3814369429b831e) (w 0xa6c37282bd8de2 0x11410080071c06 0x1e063818f0c9e 0x10243948e650e55)))) (q (q (q (w 0x124428a882909d6 0x1142cf859b16aa 0x3902100c18f0c9e 0x202c461429b8c9e) (w 0x8b414d87630e5a 0x46c100844f0602 0x193c03d82530532 0x242c303818f008a)) (q (w 0x37e428a422d85b6 0x7ce0f98722859f 0x8b60c7864f045a 0x126441484131a2d) (w 0xd5e24c838285e7 0x63c327872f0e56 0x14cc4dc438d8b36 0x126440c8813102e))) (q (q (w 0x137c28a84330872 0x166c1c6813f09d6 0x63c32786450b3e 0x38b470786be871b) (w 0x1cbc396827d1c56 0xe3414d818f0c9e 0x1d9446143e9808a 0x13ac28a8499101a)) (q (w 0xa6408d838d07d2 0x114327807b04a6 0x3794410438d831e 0x129c25184110d2a) (w 0x1c8c27585150a2e 0x1f1c3f9875b0ff6 0x114129822d071a 0x1d3a116c18f0c9e))))) (q (q (q (q (w 0x35721c6c59f0b36 0xfa62ef88ad1346 0x242c1c68b270dde 0x1b9409f847105b6) (w 0x1b4c2758ddd09d6 0x193c022822d0dca 0x358c65b422d831e 0x1f142cf87e9071b)) (q (w 0x46c30388c305b6 0x94c3f387590532 0x128e0c780450c9e 0x94c25182f30fdd) (w 0x1f9c60b86e30e42 0x8b43f187c30eb2 0x193c02280c7000e 0xd242ab4007831e))) (q (q (w 0x2e52116c34f018f 0x193c53142f389ca 0xb3a251c647031e 0xb3e0c7864f05e6) (w 0xbce28a84d71831 0x27ea256c27715d9 0x31ba26bc8ad0986 0xc5c0e44551831e)) (q (w 0x256440988170b1e 0x166c11385510582 0x2dc2113c0450b3e 0x188c40c83171c12) (w 0x19be24c89830c4e 0x89c33785490c91 0x89e081818f0c9e 0x204c18b8e0b0391)))) (q (q (q (w 0x128c16089590b3e 0x9246a182348cdf 0x382421084530392 0x19f63f08817062e) (w 0x189c33e849905e5 0x114113866f0c92 0x722113c18f0c9e 0xbce18b858f1bd6)) (q (w 0x167c2cd87910f26 0x1e4c6f18bd28cdf 0xc5c33786490c4e 0x193c02282271132) (w 0x89e167884f000e 0x17260c7864f0b91 0x9243fb842108a5 0x193c324832f0c4e))) (q (q (w 0x89c44a85c9031e 0xb3c4278007008a 0x193c5148e1c844f 0x37fa337c18f008a) (w 0x167c2cd84a30582 0x19be022866f0c8a 0x19bc3cb8e130ded 0x386a337c18f0c9e)) (q (w 0x189c3fb867d8b1e 0x1fec44a85c90c92 0xb3c42782270cde 0x1c0c7864f008a) (w 0x1a8406342278a12 0xac452186ab002a 0x242c0a6826f1aae 0x2f1a063cb9f05b6))))))) (q (q (q (q (q (q (w 0x32a420286af0d56 0x1aac56a42cf811a 0x339a2e4c27d19e6 0x4ac5aa466f862e) (w 0x14c21080b71cbe 0x167c16780af029e 0x4ae16d890b008a 0x31c095826f1a35)) (q (w 0x38a2095c007044e 0xb3e596872d027e 0x260c2fe84eb0e59 0xb3e0c7864f059e) (w 0x383c2c9c5930a1d 0xb6c485814f0022 0x1a6461382ce8d33 0x1af41048cec8d33))) (q (q (w 0xb3c6138d570c46 0x7cc16d890b0d32 0x242c063812b07d2 0x89c0c7864f05b6) (w 0x52c16985c8818f 0x3454409412b829a 0x20fc68a86c083e7 0x76c61641f383e6)) (q (w 0xb3e01f81090122 0x2e7c1f4c14d1ae9 0x163c08486ca8d33 0x7cc2728639175e) (w 0xb4c0a5814d062e 0x38cc5cf859b0b3e 0x146420480b68d53 0x4dc097849102ca)))) (q (q (q (w 0x193c5a7864882cb 0x42404881648d7f 0x2d3c0a5866f007e 0x5960c7864f05a6) (w 0x594337c8f50ff5 0x2ce2095c64f0256 0x4ac5cf416594d6 0x63c32780450d52)) (q (w 0x1aa60048ce28257 0x1bde0a7826f1c41 0x1bdc13d810516b9 0x1c11380c70256) (w 0xb3c36546f7815e 0x4ba167c59b072e 0xfc0848aaf050e 0x242c69c81f28e9f))) (q (q (w 0x1d6e13e8d1a83e7 0x383a3f9ce1f102d 0x38cc0f987f31c2a 0x1af20f9c59f0b36) (w 0x23d62e486c11626 0x383a35fcc270d7d 0x1d6c33786bf0b1e 0x242c3a781f311ea)) (q (w 0x4ac0c7864f008a 0x2bc06386f705a6 0x2dbc2848227000e 0x2e240218bbe800f) (w 0x13fc5e440c7993e 0x352c1708b55018e 0xc7c71a81728257 0x108409580eb16aa))))) (q (q (q (q (w 0x14240c7864f0456 0x18da095c007015e 0x17b418f80c709fe 0x2e2468140c785c2) (w 0x89e023813883e7 0x221c3ec82531a89 0x4c1a58a590d9a 0x8ae1a7800d0022)) (q (w 0x13fc075831f191d 0x5ca115c22b0a1e 0x139435fc0eb063e 0x296444382cf182a) (w 0x44009834b1a96 0x8ac063834f001a 0x14240c7864f008a 0x4ac003801b015e))) (q (q (w 0x193c1e680448257 0x39ac013422b831e 0x63c327882f16aa 0x39ac12b86d8859f) (w 0x166c16784af0576 0x11435d822b0b3e 0x4ac00d818f0c9e 0x230a115c509000e)) (q (w 0x1b6c38c825300f6 0x63c32787530f4a 0x135c14d872c84af 0xa6e16d8301060a) (w 0x113c36984eb1829 0x46c10082570536 0x181c0c7864f008a 0x239c41742018532)))) (q (q (q (w 0x95e0c7864f008a 0x188c3d58bad1159 0x1c64620813f1c52 0x95c51f818f0c9e) (w 0xb6c0c7864f0402 0x6c095822b0a12 0x19f43d4412b800e 0xb042a489830b36)) (q (w 0x1e043d681030932 0x8060c7864f1cc2 0x256470581c91025 0xc04251859f0582) (w 0x5240c7864f1cc6 0x22641c187928457 0x2284327859b0456 0x11400d884f0402))) (q (q (w 0x1141008e69031e 0x806284884f0036 0x13e470181f10579 0x6c0c7864f008a) (w 0x398a0f8c5090402 0x1ea2100c18f0c9e 0x722115c7ad06ae 0x63c3278677063e)) (q (w 0x167c4098e0b0fc2 0x36d41004257808a 0x63c327814904ae 0x19da12bc0450b36) (w 0x8ba14dc18f0c9e 0x714328808103f6 0xb1c15b86550386 0x63c1818c6f0576)))))) (q (q (q (q (q (w 0xe2c27486a48103 0x11dc23c851508a2 0x126428c860b1b7e 0x182c1a28080845f) (w 0x7ec27486a309c6 0x98c1788515037a 0x3bc08080fd0566 0x110463782bb045e)) (q (w 0x193c14d80a10292 0x191c32283ed031e 0x37ec24c80450b36 0x1142cd822b04ae) (w 0x1c00d812b03e2 0x1cba040c64f031e 0x382c40986f10392 0x35f207ec59f0fc2))) (q (q (w 0xc1419180fd0932 0x94c0a482010602 0x191c2cd822b0102 0x6c0c7864f008a) (w 0x39a2040c0070256 0x2d2446d40fd8bee 0x63c3278649137e 0x40645287ad0932)) (q (w 0x11020dec939102d 0x18ac3248b4f0712 0x63c3278c1509ca 0xc7c139829683f7) (w 0xd9407685e505a6 0x39a44248b4f1b72 0x92421085b10b2a 0x3054275872f03f6)))) (q (q (q (w 0x1143278e010fc2 0x17dc4c141fb831e 0x40407e81fa8403 0x4ac0f8801b0102) (w 0x193c4ef4007800e 0x1e00385088103 0x1fa42b282e110d5 0x141c02285a10b3e)) (q (w 0x388c62f8e3e81fb 0xc0412486e31b72 0xb04195832f1042 0x166c0c7864f0f12) (w 0x1fbc2cf87e90f8a 0x391a080c5a10a0e 0x40402285a10a0e 0x3f6003804501fa))) (q (q (w 0x22b2080cb071159 0xa1c099412b85c2 0xcbc14f8d6083e3 0x8ae0c7864f03f7) (w 0x8be5b5834f15b9 0x260a12bce55000d 0x45c1b2429b8456 0x36e40e488190b2a)) (q (w 0x1e5c3f088530bfe 0x13c418b8983053f 0xa6c12482530de2 0x141c3f780fd031e) (w 0x95c3cb8045000e 0x2cdc6a18d608537 0x1f841808e090c72 0x205c02285070fde))))) (q (q (q (q (w 0xa6c31188190c4e 0x193c1968257000e 0xc5c62f42bd831e 0x1bc42298b5909e2) (w 0xaf412482531c12 0x11414d8627102e 0x1f8428387ef031e 0x88214dc00704ae)) (q (w 0x49414d4221831e 0xb042a8429b800e 0x10b42c78d84857b 0x9241298e3f0dc6) (w 0x2947178627057a 0x1f140c7864f0582 0x210c69a899c859f 0xe262f987ec86af))) (q (q (w 0x43428386231cb5 0x141c2f98e5a879b 0x1e241e68983021a 0x722167c507059e) (w 0x1e4a1e6cdb916ae 0x87410a85310aea 0x228c344869105e6 0x13ac27386d90e2e)) (q (w 0x20a428a840f0816 0x21442fa85f30c12 0x1e3c16382e71306 0xcbc16087850ea2) (w 0x876327818f1406 0x2c4c31389270f29 0x193c19782c1043a 0x183210ec301031e)))) (q (q (q (w 0x13c2179ca8713ee 0x18d43448e0d02ae 0xc0417385410bb2 0x181c0c7864f05e6) (w 0x189c2fc82530112 0x92c1278323014a 0x1c167821d0492 0x396407e829b008a)) (q (w 0x3f414d82cf0112 0xf32179c045000e 0x17cc3ca81171bd6 0x63c278898310a2) (w 0x1b6412483010c0e 0xb3c10e825305e6 0x11407e829b000e 0x113e1a781148883))) (q (q (w 0x11465ac842718be 0x189c3c9858f08a6 0x94c17986d90882 0x141c180821d0492) (w 0x1c07e829b059e 0x193c4d6421d808a 0x102c33142f3831e 0x280c30488290a2a)) (q (w 0x29ac0c7864f1306 0x1e14196878f16c6 0xbcc327818f0ea2 0x3f414d82cf043a) (w 0x1142220c045000e 0x13c42c78453062e 0x1b6422086270f26 0xbcc196824904a6)))))))) (q (q (q (q (q (w 0x141c0c7864f043a 0x3f414d82cf0c0e 0x1c0928045000e 0x1fbc25e81fe81fb) (w 0x7fe28380450b42 0x8762838e550fdd 0x1eaa14dc3050da5 0xa7a117c7a7045e)) (q (w 0x260c115803d0492 0x1eb43cb85bd060a 0x63c08d830104ae 0x1c07e81ff043a) (w 0x8bc36d403d808a 0x8bc0a484c6845f 0x180c2ff824904a6 0x63c32780450456))) (q (q (w 0x93c14e832a845f 0x95e3a8832d0496 0x205a117c4bd045d 0x7d449c83651b92) (w 0x5241778db9022e 0x214c40c86f10b7a 0x94c11787ad0fc2 0x95c11585ff0492)) (q (w 0x193c08d803d1306 0x3f40ff821d031e 0x1eb201ec045000e 0x4b210ec62b1caa) (w 0x9cc670412d897a 0x3ac099422b85a6 0xf344c0422f85a6 0x12cc25d8595084e)))) (q (q (q (w 0xc14397822f104e 0x8be3f0810d0602 0x1bc411786870655 0x9241258253049e) (w 0x1eb43f780890802 0xf414c810d025a 0x2bc08d81ff043a 0x141c0c7864f008a)) (q (w 0x72201ec0fd000e 0x1fa44c181ff9c46 0x5242fc83c31b1a 0x1e7c3e282230f12) (w 0xc043038507031e 0x16840528780843b 0x1e1432f8164814b 0x260c2fc878f0ea2))) (q (q (w 0x8742d080a50606 0x2d8a052c18f0c9e 0x59632787890582 0x1e143c088410659) (w 0x260c2fc878f0ea2 0x193c05281650b42 0xf32052c507031e 0x24c45bd4165822e)) (q (w 0x188c3c087ab0582 0x11405288db0c56 0x882052c18f0c9e 0x1e7c04485a1021a) (w 0x204022421d8a0e 0x45c3ce83cc8443 0x17d42f987a70f56 0x92412986db0442))))) (q (q (q (q (w 0x63c3cf81f7043a 0xc0402280a50a0e 0xf6c0ff87e8843b 0x141c3e2818f0b3e) (w 0x17cc11587ec83ff 0xf0c0ff85071306 0x1140a48301031e 0x63c327884083ff)) (q (w 0x202c0b288068447 0xfe20b2c7d10dd2 0x88a117c3410686 0x17d40b2822f1cb2) (w 0x260c58982490e26 0x168404484d90802 0xc0410e830503fe 0x434303818f0c9e))) (q (q (w 0x1c07e803d014a 0x1e741b24165808a 0x1eac6dc811711a2 0x8842fa85f30f4e) (w 0xcb412482530db6 0x63c327879f03ee 0x2d8a0ffc0450a0e 0x7fc0a4864f0e4e)) (q (w 0x3f401e80a502ca 0x33dc46d403d800e 0xd92052c6230f56 0x1b6c5ac8427089e) (w 0x924129858f08a6 0x1eac08b80a5065a 0x63c32781f70c46 0xf431588db0a0e)))) (q (q (q (w 0x1e022800701fa 0x31ca01ec7cd018d 0x2b8434740a59ca6 0xaec0e687ff0aca) (w 0x94c03d8327046a 0x292063c7f10206 0x20140228559062a 0x1c3f8878d0c0a)) (q (w 0x1c4d58804814b 0x125431a40a5814a 0x1984708831501fb 0x1fc405285f7000e) (w 0x2abc00a40a5800e 0x52c44241179166 0xb4c5214165829a 0x360a0ffc26f03ef))) (q (q (w 0x3f210ec7cd05c2 0x29431388010b1e 0x20045fc8971000e 0x18f400380450c4e) (w 0xde2110c509014a 0x160431c8b4d083a 0x59456a80910afa 0x1f3417d82f90296)) (q (w 0x1e3444e8a948447 0x874111827d04c6 0x189c43f88031002 0x190c17387f10c46) (w 0x60442b87250a12 0x29600380a50442 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,67706930231853992563449887),(13,117660630597718),(14,807172572689278726433099333704),(19,119309226336310),(22,8523413693231168536719),(29,117660227911766),(30,75263897133017950315487328),(34,1425454),(38,15772385397),(51,2028404380540865417948601748922374),(52,1121529913046163639),(64,4501537032072776392751),(66,1008923976758902870),(77,113261375783055),(78,117659959230615),(82,554661822215591738918220341279),(87,1008911881325519001),(98,851243555451494426),(99,2776747705776903931991496193735216101996093457),(100,106115490054193),(103,8117414157133615882380),(121,1012654900665982928595003260938),(126,1062972669979639904),(128,75264598361478381586219040),(138,1062978719843991756),(139,58639839069355527435075730),(146,118210050842777),(148,136904701575321),(149,136905506881689),(150,136903627563161),(160,963817603619627037),(168,12483526811),(169,1117005969500332110),(178,8264983604474263158880),(181,995398333932773533),(222,9150639005139001606187),(224,194620672491619),(225,1819509227992186914),(227,41376765079203774966824746818023546919),(228,8707903640970076594321),(232,10847144912193109426215),(233,10847144912192706764806),(239,116562259886225),(244,936859235089506383),(248,7969822200590991827094),(249,9187433423991565910169),(251,1035928531555958937),(252,2039838),(253,2596443082875446996613553537155103),(255,1035930730914758809),(256,4501550550019692224577),(261,4726373434563204095487767806853291),(269,16711688376),(275,534850550051387489403224064134),(276,284759759937130980629597642778),(277,133605092679833),(278,15571148995),(308,1378133375436873746),(309,1378164161762451474),(310,1378164162030886930),(333,5756032705081943482384),(336,136905506914492),(346,16309305522),(350,4464548950739385712671),(379,1089999766509543502),(415,80273610948675),(427,601695685506123225942121119791),(428,14794739153262386675778),(438,12953518255),(441,12027736546106405347334),(442,12027736550504451858438),(444,7674777890850203615367),(446,133606435250206),(449,1058416287686524960),(450,1035941177416278150),(451,569515289851756770775348134022),(452,1089984367642468430),(454,9187518986886458048695),(459,128658296397871),(461,15839338695),(464,14564352151),(466,13490323593),(479,262473514905463726972644950026),(483,128656686547147),(484,113263389532298),(485,128656552321162),(489,16711999671),(492,1008924526917132417),(496,129207784546474),(500,7896048723000072126550),(510,127557241987248),(522,14462612188244159823888),(524,1121529913046384852),(530,1013426478418247825),(533,96768768532615),(536,1116992773615968284),(542,517961790601289747),(547,117661972979858),(548,133055135768722),(549,133055269986450),(553,15772287152),(555,1103505066961518688),(557,9135411188751258165245873797788206449078548275226),(568,38690016989657423692431386),(575,136901546647657),(576,123158188392481),(586,134705208213600),(598,1094503364929478830),(608,963856087936147489),(614,133603280773290),(616,8670987641421523443850),(619,75264598397540171940855961),(621,136905506881737),(631,123314123386407213708361757),(634,1013431425616593053),(647,136902889455769),(648,977351494393790496),(657,1099011912359174291),(658,116009685147786),(663,1040450275071565960),(666,16712007900),(667,16242229475),(668,16242262243),(676,38690164563607814345588758),(682,9187537022178238865602),(688,1621353597059530792),(689,1621361843598065704),(710,1121523314298642585),(713,1121526615115317401),(721,14352066847185631297582),(732,1819521877275213875),(740,73450139590326567721648266),(741,5030592243527460656241649041981472),(749,204517015437396),(750,204517216788564),(756,36876591452328369815248951),(773,576527280676577368),(777,9003105586046356045980),(778,1089956879717294108),(808,14351864145614343323654),(809,806209208176656406),(810,1747451633954258978),(811,282280554242609088729612304402),(812,14942159955973048975366),(813,15089733908562725388294),(814,1842027226129039394),(816,549505682912428097),(818,3350797),(821,3318037),(822,1769969632091111458),(823,9150675049326096269398),(824,1805998429110075426),(825,14499591248083033849922),(826,14905469169396917846062),(829,3350823),(831,1094501165637755054),(832,3186995),(836,30225396254375692260884508),(837,3350845),(838,15705358563),(840,3187043),(841,3187015),(842,14942313105852063088706),(843,15052993570294320398402),(844,7896048737293857505366),(845,128657893843040),(846,3318087),(847,123708011675801),(848,1121524411998199942),(851,133605831139541),(852,10470252679),(853,124804368777350),(854,80273610948638),(855,1035908187906162790),(856,517946946456313887),(857,1067458672252682287),(858,130299577360414),(860,13318846477486608433158),(861,22747117205740515847734169240733585983836382298143),(862,1089951383434608754),(863,990879889489084569),(864,1116972981198831736),(867,136905037045961),(869,1053922586415644778),(871,544971292731129894),(880,37178785865093753489162280),(906,6973711533054597242934),(920,436884901674221593),(930,1089988765688979542),(948,136905507004632),(951,128655075270710),(955,16711876792),(956,1062978718233125003),(957,71335294236765365886902286),(959,1116992773347090489),(1017,614088987401956742186995998752),(1037,121510599205058),(1038,4464607518978239905862),(1039,4058499894839557218321),(1040,4722659247634904252433),(1041,4722803367771386544159),(1042,1094503917638443206),(1043,977399330331181209),(1044,436897547735801887),(1045,70376663924795),(1046,4722803380417313628177),(1048,15839617219),(1049,100615380738099),(1050,8117409653533988520083),(1051,954878033860771985),(1052,1058448728514674830),(1053,4058747597217511890986),(1054,828762948495417479),(1055,1040432681274515591),(1057,1094478076094898346),(1058,1058439924568932382),(1059,101167351095319),(1060,136354878636151),(1061,63227824889878),(1062,136351656632407),(1063,136353804632183),(1065,136354878374007),(1066,481917598943272974),(1067,123154966519841),(1068,8965991420966902775942),(1069,34458075451054093767082002),(1070,136355079839911),(1071,963872585577373782),(1072,1062978716488294539),(1073,15772483792),(1074,136905037242544),(1075,1044962122311065775),(1076,75263971064079190686351406),(1077,1121523864993988761),(1078,136905506832562),(1079,15772434634),(1080,103914385440826),(1081,136905573990601),(1082,9187577532582169092160),(1083,963850593868234838),(1084,7969714099905478328377),(1085,463901001410535438),(1086,873801142584434822),(1087,1008910230916694074),(1088,1008911882130563130),(1089,864771402066083904),(1090,1008886590141939808),(1091,837749804301860922),(1092,123709890822338),(1093,1040432131049119914),(1094,963870386218524806),(1095,963875885588340800),(1096,117659958960158),(1097,819735405792378934),(1098,9150548936445525671993),(1099,1040432131183337622),(1100,9150593984536427307062),(1101,1121530462063755417),(1102,9150593972441799458873),(1103,1117015867252465760),(1105,14315123807345938333762),(1106,1117010367815278650),(1107,136353804115998),(1108,136351656632350),(1109,62568368273160669619503134),(1110,136905506881720),(1111,120959232606384),(1112,106115422896282),(1113,103366643826827),(1114,1062978718233223343),(1115,1117025761380720704),(1116,1116998272918937664),(1117,1117015865104982112),(1118,1089988770453708864),(1119,106115490054319),(1120,136905506963634),(1122,1094503917571162290),(1123,549502382632525850),(1124,136905507012824),(1125,128105319424030),(1126,1121524414682021974),(1127,136354475286558),(1128,13758759057),(1129,136354475802753),(1130,1117015865105063990),(1131,1094478076094898330),(1132,1035945575462789254),(1133,15704998011),(1134,1044962120432017583),(1135,1040432130981970062),(1136,133604488110110),(1137,1089997560506671187),(1138,128656685785118),(1140,8929061886975671803965),(1141,842269348726947979),(1142,1089976668779077696),(1143,927847088032440384),(1144,15503745190),(1145,783706608773414958),(1146,41210408768032765550089171733362770030),(1147,927821796849270862),(1148,1089999759597133854),(1149,1008892084880662555),(1150,1117019166458519654),(1151,842269899086766219),(1152,932347939015483531),(1153,9150648010689123573927),(1154,133055269232743),(1155,103366643867818),(1156,106115422937258),(1157,842274297670213779),(1158,14564270256),(1159,12685074598),(1160,1053965469784858720),(1161,544999333096251417),(1162,1058473470009663682),(1163,38690090871222504845148185),(1164,517946946456313882),(1165,576514083986341917),(1166,74051207988438006606815287),(1167,797197610338566158),(1168,12550873242),(1170,247614305056154502556540813318),(1172,38690090875711259589083168),(1173,4353683833213707083801),(1174,41376115977725692133442108575244017711),(1175,52896777140706607834300448),(1176,851250702679736352),(1177,752166012715458582),(1178,797207507151290400),(1179,1116998270905163831),(1180,9150422825756194070571),(1182,38690090871222504912248857),(1183,116562259992770),(1185,129207784136843),(1186,8707872122370828664976),(1187,129207784038539),(1188,4722911454162376327200),(1189,15772434602),(1190,8523269561548874842287),(1191,4722659249284775673885),(1192,7158178960051690094726),(1193,7969817686545802666120),(1194,14764908605),(1195,16376488156),(1197,71334261223606886234259488),(1198,4353683833214512390169),(1199,4464643520833666670617),(1200,576527829425381423),(1201,12617424989),(1202,1933532),(1203,16376365249),(1204,126459072405683),(1206,129757875929289),(1207,806209208243904550),(1210,62870636450401943523360824),(1211,134155184119995),(1212,38690090871215907775381529),(1213,819738700904062999),(1214,127008761307337),(1215,995414828352340162),(1216,1117022465396703432),(1218,1121520016837673154),(1219,100615380688935),(1220,8707709949896108474400),(1221,16712007896),(1222,7084396498901283635258),(1223,35726714446525424488829750294960406554),(1224,75264155684702797849788610),(1225,16309305527),(1226,1058448728716075162),(1227,12953452704),(1228,16616688732438838669006218255830958086),(1229,123709286916290),(1230,1094477526070509718),(1231,1094477526070542490),(1232,15839494205),(1233,119311374639250),(1234,136905507045596),(1236,1099011914909589718),(1237,9187487455640879833184),(1239,4722803382616873762841),(1241,576527830633791575),(1242,954873085185982621),(1243,995365892903338016),(1244,1094498968359362743),(1245,101167351906451),(1247,436899747295928352),(1248,1099011915513651410),(1249,4501275802401184669725),(1250,136905574023384),(1251,544971293066723360),(1252,136904701509808),(1253,106115489833113),(1254,50582501416991),(1255,1013429226861772953),(1256,62868607263499693699891225),(1257,481935742965375005),(1258,4501501008774590750762),(1259,16443203754),(1260,70376663900239),(1261,4353868498392762802201),(1262,4464643543925894299718),(1263,576527830432210991),(1264,576527830633791591),(1265,1099011914909311159),(1266,16309305554),(1267,73753441132045029659304115),(1268,12617474078),(1269,106115221422225),(1270,4353827965996116664345),(1271,1094503917571096746),(1272,12953297049),(1273,4058720588815631785998),(1274,4058720588815631900689),(1276,1121530463943147736),(1278,1121530463943065810),(1279,576514084523212829),(1280,8966176068551893532811),(1282,4722911471757045268505),(1283,8596714223584733315142),(1284,4722803379867624931353),(1285,73449401725068866288173190),(1286,136905506881719),(1287,1933497),(1288,1035945569489346646),(1289,8597223194671170576526),(1290,869297544769020057),(1291,846779546028187787),(1292,106115221397657),(1293,12953518256),(1294,1094496219848704183),(1295,1121502422705299632),(1296,136905506832571),(1297,941322697374924832),(1298,106115489988761),(1299,8486322025257252274310),(1301,8375353294700285845574),(1302,106114684551321),(1303,9003105580542421590047),(1304,436899747295928345),(1305,1121530462130856089),(1306,4722911482202070376473),(1307,136904700764249),(1308,576527280475299919),(1309,4243246590093725286470),(1310,133055269232695),(1313,1035929081647349934),(1314,4353827965996116467737),(1316,549489737577488415),(1317,517962341497954329),(1318,517970587902730319),(1319,8707921672962383143112),(1320,35365286531782856464203842),(1321,1044962121035997319),(1322,136905506881729),(1323,950360688727310483),(1324,8670987639222433071242),(1325,70126220951341723301773506),(1326,1040455772629418119),(1327,127558450012336),(1328,136905574113496),(1330,85220339187794),(1331,127008761372873),(1332,129758144053323),(1333,14905419607257471377442),(1334,16309256349),(1335,549471593488007199),(1336,7969961829222340280455),(1338,4021840609815814275106),(1339,136905506832567),(1341,1044962122311057582),(1342,129756130836625),(1343,4722803382616940863513),(1344,122408203798455938494070850),(1346,133055471313042),(1348,869297544366366874),(1349,16376365261),(1350,4058644027621698166801),(1351,109409125204055),(1352,174244678830563355141440700973356967067714),(1353,128656685785135),(1355,4243233079294843084879),(1356,50582501416989),(1357,73752592536779443454320793),(1358,4722911454161906434073),(1359,136905506963643),(1360,103366643761299),(1361,1103497920874348738),(1362,869298093920878737),(1363,106114683740217),(1364,136905037242576),(1365,1121530462399561937),(1366,15839232093),(1367,101167352135815),(1368,1121530462130938039),(1369,396364600662482975),(1370,4353868498392762998809),(1371,576527829895405623),(1372,1121502422369714342),(1373,1099011914909532372),(1374,133605831155925),(1375,70376663924843),(1376,549497984585973839),(1377,121509995192496),(1378,9150422813659485626426),(1379,36876591452328371157786706),(1380,128654538793115),(1381,6936818042712114741386),(1382,1089999766509469807),(1383,549497983914860570),(1384,4501487484230538059807),(1385,101167351095335),(1386,1094498968627724434),(1387,576527830432440399),(1388,544988885588344857),(1389,16711909564),(1390,75264598429068667330437265),(1391,106115422945440),(1392,136905507012792),(1393,8707800021886508138528),(1394,576527830633791543),(1395,106115489800225),(1396,8744779075131332714570),(1397,74960116007446329566691358),(1398,1053945679448522926),(1399,12282282134),(1400,129757137608891),(1401,16309297309),(1402,316948317427416042752398581785),(1403,284756435243643170799032221702),(1404,4501532538369625972762),(1405,576527830231138359),(1406,576525631207882859),(1407,50583038287901),(1408,9150404799260976144438),(1409,544983389170819097),(1410,134155184070813),(1411,833236304170188832),(1412,544998782669152281),(1413,9187577556774378152130),(1414,16711909533),(1415,31738066351074600693334050),(1416,7158129430352400441490),(1417,70376865292398),(1418,106115422748825),(1421,134703866249410),(1422,1802445),(1423,544732307376438528065820622880),(1424,58829241442374),(1425,106115489857681),(1426,136903694917816),(1427,70376663965806),(1428,16376365241),(1429,136903963377877),(1432,63228093284426),(1433,129207784562893),(1434,1062978719844114637),(1435,73450951463264434129584322),(1437,64684283546847403920375894),(1438,134702725046426),(1439,1058449279075721355),(1440,6715317470896962609180),(1441,1925340),(1442,106113610784913),(1443,1990851),(1444,1925213),(1445,16712040636),(1446,121509458231453),(1447,136355683164247),(1448,16712007863),(1449,2028448957264014187378789499289617),(1450,16711876761),(1452,15839338672),(1453,486447590205251631),(1454,100617260572822),(1455,96218408689806),(1456,16376496285),(1458,127008761258150),(1459,106115422830746),(1460,833236304170287136),(1461,9187519004480590168217),(1462,1094504467058360499),(1464,16309387452),(1465,12550750362),(1466,15772360905),(1467,16309305531),(1468,133606435250363),(1469,16309379260),(1470,1090000316400255177),(1471,1094477526137757862),(1472,968374537145409671),(1473,1121515618656944322),(1474,436889849744826394),(1475,70126220951343373106135234),(1476,1121515617918664857),(1477,16711999704),(1478,16711876809),(1479,9150621009984228008136),(1480,129757137559709),(1481,16376365243),(1482,16711909563),(1483,842273746773524627),(1484,1117021915238310102),(1485,136903694917815),(1487,102816619405466),(1488,1008927826257715356),(1489,549497984585949210),(1490,106115422896298),(1491,1058473470882119874),(1492,121510599155912),(1493,113811668074550),(1495,102816686727318),(1496,129207180558530),(1497,702614870398582801),(1498,1094477525197996179),(1499,134156190974157),(1501,16309256380),(1502,1121530463137759433),(1504,63228093325386),(1505,6604483882421463040082),(1506,16376365235),(1508,1121517268058636493),(1509,134703127953568),(1510,120959232606368),(1511,71032952214041143761485966),(1512,102815746990234),(1514,1121524412534538294),(1515,549497984988602410),(1516,15638167729),(1517,792729752825897095),(1518,8633913992245169733770),(1519,71031845175179849388621963),(1520,96218677125262),(1521,1058449279075868826),(1522,127008761233447),(1523,16376365213),(1524,8670911078028834889870),(1525,69823804902845401987997718),(1526,36876296263881447094837295),(1527,873796744135131270),(1528,517972787932479526),(1529,102816082509963),(1530,1040432681274695830),(1531,4722659249284238778385),(1533,1040455773166624934),(1535,8634112124787297796143),(1536,1099001468609331356),(1538,15772123315),(1539,15101075609),(1540,977397681063739568),(1541,806236150439534614),(1542,9003020029747459407968),(1543,36876480744838482845556778),(1544,136905037054153),(1545,136905507037410),(1546,316945899096179481974566813727),(1547,113259361722383),(1548,396364601467789343),(1549,1008923974476701785),(1551,554660008826812758685718421535),(1552,927847080649941007),(1553,8929021365024385925136),(1554,7158183480145401471146),(1555,16242262139),(1556,824256600088977543),(1557,4722803382616336891921),(1559,8523413693231168536710),(1560,1094503917571063974),(1561,8486466149785069477952),(1562,12550873258),(1563,127008760971335),(1564,121510397894802),(1565,9003105604190109843602),(1566,4722803375466357170193),(1567,1044958822836748464),(1569,819740900598718518),(1570,15772483760),(1571,8707800018038217441312),(1572,517962341498150943),(1573,9150512881256066981969),(1574,136905507045564),(1575,247614305056168015007240699910),(1576,869298094726267040),(1577,1058470170803527855),(1578,1040445325188653191),(1579,1040455770549117063),(1580,788210208870621214),(1582,129755392737456),(1583,1062964424447901884),(1584,824250548479680542),(1585,16443203723),(1586,963872035351486494),(1587,932325396946477086),(1588,1053944579198673062),(1589,65289410570967669760229521),(1590,106115422945456),(1591,436884901741330464),(1592,8597223194668955984042),(1593,16712040635),(1594,1121520017039106242),(1595,1053945129558458539),(1596,16376488124),(1597,12953510064),(1598,4501537041969656291378),(1599,1117015867252736089),(1600,7600761199081552486428),(1601,53331817357341),(1602,134702523932838),(1603,8929233021562488823895),(1604,96768768655499),(1605,12953518240),(1606,9187451432342090342575),(1607,8117414157133615890576),(1608,129200267509790),(1609,103366643630227),(1610,576514084523204637),(1611,9150548930944343949422),(1612,4501298320399858393117),(1613,7969822190145430036616),(1614,576527830432440367),(1615,75263159416379038799962248),(1616,995414828620726448),(1617,74961998034774437586477204),(1618,96768768458791),(1619,103916198355094),(1620,101167351849095),(1621,1094498966211616915),(1622,7158129430351393734795),(1623,1040432130981437511),(1624,869283245211238416),(1625,106115490046112),(1626,1062978719843827886),(1627,136905574113464),(1628,549502382296875034),(1629,828762947891437703),(1630,1121523862913605782),(1631,1089919494173999126),(1632,133603012305062),(1633,8265105178570498179094),(1634,8929233055646141317142),(1635,106115422937263),(1636,4501501009324950544426),(1637,85772310077578),(1638,128103306305670),(1639,12953510063),(1640,941366132379713688),(1641,130302598029450),(1642,62871780364736984255660168),(1643,932333644021956752),(1644,846779546229465235),(1645,8633923006042299809963),(1646,1053948428227633326),(1647,129207381795003),(1648,968375087236792473),(1650,36876591447820373215297586),(1652,8670843516337842946223),(1653,96218677125259),(1654,102816619511962),(1655,8670811983992216232071),(1656,869298093920854161),(1657,1094477526137757831),(1658,842274297670328455),(1660,136901748514982),(1661,544998782669103126),(1662,134156056494257),(1663,8634121186418619629703),(1664,136904701575352),(1666,102816686727334),(1667,1121523863114940586),(1668,102816686727303),(1669,842274297670353043),(1670,828762948696760467),(1671,968375087236792467),(1672,1040432681274720431),(1673,927798153926205470),(1674,4722911471757045719072),(1676,136904701567127),(1677,12550815898),(1678,1121523315976356014),(1679,486447588594638895),(1680,1008919573410086987),(1681,481918149437243418),(1682,481935742965604383),(1683,2040001),(1684,134156257861819),(1685,96768767647783),(1686,128655343706227),(1687,1089997561647743031),(1688,963870386016215063),(1689,517946396499173398),(1691,73148276912643758413807648),(1693,66498447197151379519078544),(1694,963872585039691799),(1695,10469466139),(1696,1008885483583037465),(1697,9150620988537844391975),(1698,3947868970543292342289),(1700,127557241798801),(1701,13087752347),(1702,4058639521273291857951),(1703,3800421135787424604191),(1704,4353823445353052291103),(1705,770176012641493030),(1706,4722659249834464370713),(1708,968380582781444234),(1709,134705208361089),(1710,1099011913835569335),(1713,134703195054263),(1714,576527830432407599),(1715,463918595744325646),(1717,26598987721399481596559367),(1718,8744797146709279252654),(1719,1040455772629491847),(1720,2028404386284037923464322595741730),(1723,963870386016665623),(1724,83020846137431),(1725,770182610449481754),(1727,1058442681200525451),(1728,70729798237268071574225031),(1729,9187573030082053603485),(1731,136902151209120),(1732,129206509478058),(1733,136905507004600),(1735,133606435250359),(1737,1040456322452422823),(1738,126456052375695),(1739,133605428469948),(1740,4058639506428005761055),(1741,1094503917570965678),(1742,12953444512),(1743,770182610516664346),(1744,129757875871889),(1745,12953477295),(1746,544971292731113504),(1747,8523413689380864647334),(1749,963823652343128097),(1750,64685131984468859614314543),(1751,112434824135643816642019384),(1752,136905506914461),(1753,64684468032280546876506159),(1755,1008923976020402319),(1756,127007083331729),(1757,136905507037415),(1758,932341891634348167),(1759,64877025058838),(1760,4722659249833927507985),(1761,136903694680243),(1762,11677851755),(1765,133053121749079),(1766,4058558442184804507662),(1767,129205167055002),(1768,391843957598208031),(1769,481938491744444445),(1770,15772385468),(1771,932341341542989959),(1772,463042773885921388901270216726),(1773,136904701313203),(1775,126457662529583),(1779,126456051982423),(1780,75264635291046463315312792),(1782,15034073175),(1783,8634004038396240904239),(1784,8634004063685411029110),(1786,1053912689468620830),(1787,616567287546028229015820976158),(1790,1053944575976980590),(1796,136355347628138),(1800,1067476268666970208),(1803,9150675002046559469678),(1804,8929278044364891603050),(1807,579403091215434415895787266080),(1809,130305953226799),(1810,9150638973249540505710),(1811,129755392729271),(1812,316949526353276192527334244378),(1818,995414823251222560),(1820,136904231731353),(1822,9150404794861318774800),(1824,70376462598231),(1825,1053912689468366878),(1826,73147612964968942518779982),(1829,569517707998579937309006938246),(1830,4665489063924219245437008477364362),(1831,2028448957264014187378789499396130),(1834,16711868569),(1835,1094492919501873305),(1839,102816619372694),(1841,316946200146898634332405235738),(1844,531485235679338555),(1846,129208187216017),(1847,614056949207390365842841796638),(1848,576525628791545903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082973 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a43ff8d9b1005 0x1e8c0a4859f1222 0x207c0e38234843b 0x1b9c129807b1a8a) (w 0x87432488d3007a 0x2943d18045015e 0x1c3f8878d0c0a 0x13fc24a8636807b)) (q (w 0x3f20e3c7cd0a1e 0x234c44f86491c22 0x71e00381c70443 0x88e159810515a9) (w 0x10e42e1896309bd 0x234c15d84d68453 0x200c6b88649054e 0x246417682ef043a))) (q (q (w 0x1ff402286050206 0x5243f887cb0eba 0x1c9405287a3060a 0x8820e3c007038e) (w 0x1c0e3878d1356 0x1aec06386e6838f 0x60410e864911a6 0x1e34302803d0e4a)) (q (w 0x1c05287f1008a 0x71a01ec1c70602 0x234c32440c7863e 0x398a110c9ab043b) (w 0x524022822f8c82 0x1c940c082210602 0x1e8c0e3803d018e 0x200a063c007014a)))) (q (q (q (w 0x17f416d87ff1b16 0xf4063889f0c02 0x1b9a01ec0070fe2 0x1f34124825315ba) (w 0xbac5698236818f 0x18ac01e8508838f 0xf600380a50f46 0x2962d081fb0c91)) (q (w 0x200a0fdc381091d 0x17fc40287ff018e 0x1922063c5f90c06 0x141c3f285a107b2) (w 0x185c2b48b4c8443 0x12f42ef8725172a 0x20143ff88030302 0x17e430185ff014a))) (q (q (w 0x1f943e682210c7e 0x2963c687a30a0e 0x23444138b550439 0x92412980c70dce) (w 0x16843e6878d014a 0x11401e85070fca 0x9435040a5800e 0xb6c4358137056e)) (q (w 0x434469821d897a 0x876086821c8443 0x1e8c01e81250149 0x12f408040a5800e) (w 0x40444e832e8203 0x18d42be82f88203 0x95e24a8b7704ee 0x4040c0872510fe))))) (q (q (q (q (w 0x188c401863d0f46 0xf405286271002 0xc5462f4101800e 0x163c2298b59053b) (w 0x40214fc7cd0492 0x200c400829f1cae 0x1e8c05286230c4e 0x2002052c007007a)) (q (w 0x2012080cdbb10aa 0x200a14fc78d15ca 0x1ffc14f810115f6 0x1f9404485a110f6) (w 0xf643c6862b0a0e 0xa7e4f087fe8203 0xb3e1158b131005 0x201428387e50b42))) (q (q (w 0x2bc080812d0442 0x1c01e80a5008a 0x31e0638e708203 0x201406382cf0f19) (w 0x1f942d08b5511a6 0x92446888270a0e 0x4043e682530dce 0x114003803d014a)) (q (w 0xf62c98c72800f 0x2afa052cb270e95 0x40630280c78b36 0xbe2110c2c112dd) (w 0x8860e682211aa6 0x18141be87470b3e 0x1d1a167c7490e82 0x1cf42cf86b50392)))) (q (q (q (w 0xb3c3a58b1305d7 0x66442b87110202 0x7e43a682c118de 0x1b4a080c64f0e82) (w 0x26a20cfc199033e 0xb3e31a86370afa 0x1cd400381010e65 0x164c6264101800e)) (q (w 0x1c080873685e7 0x45c13e874a8203 0x242c3a0873d0bfa 0x1d143fd432785b6) (w 0xf9c31b43c3969e 0x2e242e185d90c6a 0x1d2c1318df70872 0xb6c485811704fa))) (q (q (w 0x1d2c31083cd8e7a 0xc9c485811704fa 0x1d2439e874105b6 0xf6e13e8aec87b3) (w 0x229c1ed8afd0e95 0x193c3a4859b07b2 0x1d2c31183cc87b3 0xb6c485811704fa)) (q (w 0xc9e3a083270e7a 0xf3608481050d59 0x210c13e820916ba 0x389c35a8b2687b7) (w 0xc9c45383db0e96 0xc9e327873d07b2 0xf6634681db0d55 0x1cdc00383270e65)))))) (q (q (q (q (q (w 0x4060038101064f 0x21aa200c6270101 0x107645482e11196 0x1d24283873f0802) (w 0x180c2ff8c90884f 0x1cf417980a48883 0x1104283873f0b42 0x2bdc26f40a58e6a)) (q (w 0x110404042f389c2 0xdf411087468103 0x1d3404086230e96 0x1cd42138441014a) (w 0x1cfc2d087370c9e 0x100439f40818a0e 0xd5c3a540a58a0e 0x29410e874d0be6))) (q (q (w 0x1cfc08685a10e6e 0x1d32052c7490a0e 0x1684327821d1626 0xf6c3a585070e7e) (w 0x40439b8081014a 0x20605780070e66 0x181432780c70e91 0x29f2052c7350e82)) (q (w 0x10b462f41018b22 0x1b5405284530b1e 0x20412982490e7a 0x1aba052c0070e66) (w 0x317a110c0110026 0x3114229858f0746 0x1c19380a486af 0xd5c2d08df4814b)))) (q (q (q (w 0x92432781f91152 0x494283873f0e7a 0x1ccc04080a50e6e 0xc4c3904081800e) (w 0x4965a0872e814b 0xc9e3c482c10fdd 0x379c3fa86030f15 0xdf6313874886af)) (q (w 0x1c39b83150101 0x1fd42fe88108103 0x185439143a3920a 0x1d342fa874687b7) (w 0x109e2c88aa88803 0x31f2220c1fd1a45 0x1146295844f84ce 0x66442b82eb0e21))) (q (q (w 0x39a432781f91cde 0xb9c00d80070e66 0x28ac08a42eb8102 0x66418f87108947) (w 0x39a432781f91cde 0x204173801b05d6 0x1742175c0070e66 0x39c439f44af8506)) (q (w 0x1ccc32782eb0a0e 0x2962175c081000e 0x12ce1a780110696 0x186426185531575) (w 0x177c4488cc10c36 0x1d1c3a588a718ca 0x1c00d86010bfa 0x206175808105ce))))) (q (q (q (q (w 0x1d342f9822b0e95 0x20420e812d083a 0xbe2040c00705d6 0x15cc0fa858b16da) (w 0xbae29585390af2 0x160c1af83dd1301 0x339220ec58f022a 0x2043a144c78bfa)) (q (w 0xa1443a4007800e 0x2b82040c5df1182 0x2c2c43144d785c2 0x1c6a26cc5650b1e) (w 0x25843b544f190e2 0x13e63dd87bd0c4e 0x14c63c189610f75 0x175c56a80db05f5))) (q (q (w 0xc5c15482630aa3 0x12642a481830e36 0x180c3db8c130f82 0x1ce4081846f039a) (w 0x1efc31587990f06 0x1ec401e45598c46 0x157c736403d8f32 0x12642a484810a9a)) (q (w 0x1564295803d0f82 0x1edc0818ded0c56 0x734301859f0e72 0xf629887830f76) (w 0x188c3df8c130839 0x9242af8c44883b 0x107429582350a9a 0xf43da85071842)))) (q (q (q (w 0x1eec0e686030b3e 0x1dac27c85310f06 0x234a01ec0070f06 0xaec23f441d9c72) (w 0x14b46a8854d0b7e 0x167c04087bf0872 0x1ed431e81cd0c06 0x1a3420e87830a0e)) (q (w 0x234c3dd87390f7a 0x107620e803c8103 0x11fe3d88b330a1d 0x14dc4d28b4d1259) (w 0x141c36387b508fe 0x234c040858f083a 0x1edc3dd8603007a 0x1c3c187b10ed6))) (q (q (w 0x2dac3b48538807b 0x20601e8509097a 0x22e43b580c70f79 0x2daa040c0070102) (w 0x31e01e8509097a 0x175a20ec8b90c91 0xbe227cc55d1816 0x223c55f45318ca6)) (q (w 0x1ef42cd80810a0e 0x1922040c0070ed6 0x1efc2ff854d91de 0x20401e80c70a66) (w 0x1efc31180070f06 0x20401e80c70a66 0x22e42a640c7800e 0x18ac5bb87988a9b))))))) (q (q (q (q (q (q (w 0x156631187bf0a66 0x71461b454d8a9a 0x1c063854c8b27 0x1efa063c081007a) (w 0x2ccc5c4454d9b76 0x11da2dec7b116d6 0x16f429585bf146e 0x1ed4081888f0872)) (q (w 0x1ce42ac87830a0e 0x1c01e8081018e 0x1c01e80810a9a 0x1ce462487828a9b) (w 0x1ed42a687c10932 0x1c3db80c70a0e 0x10cc1b384f88ab3 0x1efc299847708f2))) (q (q (w 0x15343e084990ab2 0x141c3da888f0206 0x1e0c3db8081018e 0x20601e80070e72) (w 0x1362063c56509ad 0x31c68e85391ab6 0x1ec401e808111a6 0x1ae42b1403d800e)) (q (w 0xeec20681cf03d6 0x359c21e8bf10a96 0x167c296836f1a9e 0x4b43da40818bf6) (w 0x1ebc3aa8081018f 0x308439c86070f6e 0x1c3b5803d0f66 0x1dac6b287ba8103)))) (q (q (q (w 0x18a40348798839f 0x4b43da8601039e 0x1eec01e80810f7e 0x1a6003868d0f7a) (w 0x1ed2040ca390f65 0x2043df8ded0456 0xf43de80690f82 0xb6c5214069800e)) (q (w 0x1ed43008abe839f 0x167c3de80690a0e 0x1a6003876b0f76 0x16445c48b2503e5) (w 0x1ec46a783af0b06 0x1dac3d9873905b6 0xf40638007007a 0x14dc00380690f76))) (q (q (w 0x1a458987c080d3 0x1dac3dd859f0f7e 0x9cc0fb4069800e 0x1daa034c03d00d2) (w 0x1eec3da86011aca 0x1a600380690a0e 0x1e62063c1830e35 0xf4034862b03fe)) (q (w 0x8742844069800e 0x2bc01e806911a6 0x7ce0fe8a6e83d7 0x1eec0fbc52d18f9) (w 0x8743da863f0c7a 0x234c0e78263015e 0x7fe003803d00d2 0x1efc45685df13cd))))) (q (q (q (q (w 0xb6c3de868d03fe 0x234c0e780af043a 0x2be003803d00d2 0x73c057896908fd) (w 0x1c03488d303d6 0x4b42844069807a 0x124454740af807a 0x7cc3cc412d8aae)) (q (w 0x165455441cf84fa 0x17ac5c4893f03d7 0x1ec42b28cb70c3a 0x24fc21341ff85b6) (w 0x2ba10ec4c31712 0x1a401e800703fe 0x2040e787be815f 0x1f044698ce104c6))) (q (q (w 0x1dac39c803d015e 0x142416980070c4e 0x20600387bd007a 0x141c0e7c9b30f69) (w 0x2043de86270b36 0x2bc3e088d30ed6 0x234c5934081800e 0x2bc45b87bf11de)) (q (w 0x363c01e41ff800e 0x7fe040806903fe 0xf14441890b1969 0x1dac59386b30b06) (w 0x211c2e34427907e 0x14ac31184391096 0x1ed424c85f7084e 0xb4c3df87c10a0e)))) (q (q (q (w 0x10f60a68882884f 0x2040ff88d3084d 0x1edc057803d00d2 0x9cc1114007800e) (w 0x1c16985330a0e 0xf4034808103fe 0xf62ff8734800f 0x17ec3c840698e96)) (q (w 0x34bc3ca40818bfe 0x7fe6f880af8102 0x34b43d586291029 0x7fe61381fe8447) (w 0x109e3fc86210fed 0x192c3f7863d13a9 0x11fe32589390a5a 0x97c26bcc170469))) (q (q (w 0x11fc26ccc6d0492 0x23f46a188171032 0x2a4c003864b1a4e 0x1f9223fc1ff008a) (w 0x13e60fe852d13aa 0x73427c84d90f45 0x20043c688030ffe 0x1c0ff863d08fe)) (q (w 0x1c16e80451526 0x11fe1118df083ff 0x17fc01d8e550f2d 0x136623f8dcb0be6) (w 0x103c6408dd30da9 0x2a4c70c83b707ea 0x349c3cb44f9982e 0x391427c85f30bfe)))))) (q (q (q (q (q (w 0x68c0d58a93184e 0x13640228007162a 0x13e618789ca89b3 0xbbc180891f066d) (w 0x1d2c17180890292 0x7f423f85f91032 0x2a4c00382230f56 0x20543f68795008a)) (q (w 0x2f9411b447f89b2 0x374c3a5454b86ce 0x205423f84f90e5a 0x11fe00384d90fda) (w 0x1e34401862115f5 0x114549847f1002 0x1366693881688ff 0x1eb439781431709))) (q (q (w 0x349c3f7454d9a4e 0xedc4f8854c8ab3 0x1564003864b09b2 0x153623f80070c96) (w 0x1d0a2accd271031 0x200c133863d03e6 0x1534400878d0f46 0x233a2a6c47f008a)) (q (w 0x349c3f7872f1ba6 0x13e423f864b09b2 0x31b223fc0070a9a 0xc4407e82dd1ada) (w 0x7fc2a6847f0a72 0x2a4c6fe40fd800e 0x1c6938853008a 0x11fe24c847883ff)))) (q (q (q (w 0x1fbc49c8d99119d 0x192c46a81cd102e 0x1c69381ff11fa 0x322a0ffc0451526) (w 0x169c5b8454d85ba 0x3f418d8a2514f6 0x1a2b1c00703fe 0x42c0fd45bd8636)) (q (w 0x110c2e982790d56 0x14041e3882700c6 0x18dc31a83e700ee 0x68c1a7820d0bce) (w 0x5442de854d0356 0x6ac04d8def109e 0x349c2b1854d0346 0x7fc07e8045000e))) (q (q (w 0x60c0c686d283f7 0x7ee46d81fa84f3 0x233c207854b1519 0x192c3f789390de2) (w 0x2a4c6938045182e 0x152e32584d9008a 0xc1c1d9825114e9 0x348c5ad85790466)) (q (w 0x24e437888cf027a 0x1fbc40687650e5e 0x11460b863d0f5a 0x6ac2a5852b1a4e) (w 0x192c26c854d0346 0x2a4c00381ff03f6 0x189c40b41fb808a 0xc1e017813083ff))))) (q (q (q (q (w 0x203a1d9c3110959 0xecc07e454b8c4e 0x7ee00381fb01fb 0x158e14282930ba1) (w 0x4ca2bcc84f1bf9 0x1a2e1c48908fa 0xeec02746158766 0x9440e580671332)) (q (w 0x8cc11b821704ca 0x305c09e8d2305e2 0x6ac39286e70e86 0x1f2c3ae87fd0346) (w 0x15340fe86290fca 0x11454980070f46 0x3f40fd878d1002 0x192c61e40fd800e))) (q (q (w 0x1fac40b86ed0e56 0x3f416b8a1a83f7 0x287431b43bb800e 0x197e1e186538bce) (w 0x119c2308a710029 0xf1c280806306ba 0x18dc31a83e700ee 0x54415b82710512)) (q (w 0x1eb2031c10d19c2 0x88a03bc64b10aa 0x18c32f86490ca6 0x924199820d00ee) (w 0x2a4c69381fb0776 0x305c0bd82d71432 0x3f42a681ab0136 0x27aa031c007008a)))) (q (q (q (w 0x2ecc36a40778356 0x7f40e341fb84f2 0x1c66e80fc838f 0x32442a406380c6) (w 0x1fc31481c70602 0x32616b80770dce 0x1140648cdd0f45 0x18c3f28801000e)) (q (w 0x18e0228a9301fa 0x1dea064c54d000d 0x18d42f8850107be 0x286c12483330c72) (w 0x18c0228c170b1e 0x1c06481ab0346 0x3f631587368193 0xc6c3f6891d0c69))) (q (q (w 0x163c65a852b0a66 0x167c3c487e90f3e 0x32432286470b42 0xb74003804500c6) (w 0x6ac58a40c9800e 0x15ac72682fa838f 0xc341448c630aca 0x142444d886b097a)) (q (w 0x192c625420d942a 0x4d424885150a26 0x53c1af8cd9008e 0x5ec17d86a90a02) (w 0x318c2f882950512 0x18d419c84e508ae 0x71c188858f0c72 0x18c064820d142a)))))))) (q (q (q (q (q (q (q (w 0x32600382dd000e 0x1422106c17f0e49 0x32416b828519c2 0x17dc3f74279800e) (w 0x14246028ce08667 0x32416b827900c6 0x27843a64063800e 0x141c2bc40c98e8e)) (q (w 0x205c6a286f084f3 0xeee32588cf0f5a 0x9e42cd8e1f09b1 0x97c4f881fb0776) (w 0x2140228a250492 0x141c0038d270b7a 0xef4027408580c6 0x9940e5865900ce))) (q (q (w 0x9440f982370386 0x1b9c03d8d45049a 0x5240d181ab0e4a 0x1e8c3a1854d03fa) (w 0x1f2c48888010f1a 0x11404287fd0eba 0x325a027c8db000e 0x3622033c33705c6)) (q (w 0x140429b83c10416 0x218c65a89f10bce 0x18e431a846b127e 0x216259858f0636) (w 0x13e0278063000e 0x19c28a825f03f5 0x1d34275849913d2 0x349c18885070e22)))) (q (q (q (w 0x349c64b406789f2 0x72c1d98c268397 0x38a424c85488397 0x179c09d8e170206) (w 0x139431a82fb0b96 0x337c2c78c0503f6 0xc4403381cb038e 0x18c2838d27109e)) (q (w 0x19e003804f09f2 0x20645bd8615009d 0x4fc27584df0872 0x18f432588cf0e5e) (w 0x13e4693831100ce 0x1fda033c007009e 0x1924337862716f6 0xc4403387fb0c96))) (q (q (w 0x18c2838d27109e 0x2002033c007009e 0x2c4c313880304ae 0x98c11441cb8c92) (w 0xc441d98aed1006 0x1d0c47d85070fe2 0x18f4031800709f2 0x213c03388050396)) (q (w 0x13c18885071a4e 0x18d20e5c063000e 0x19c0e5858f08ae 0x19e003804f0622) (w 0x1d2439581830fe5 0x349c03185070fee 0x166c320804f09f2 0x72e003804500ce))))) (q (q (q (q (w 0x140409a835f008d 0x17c414a86a9111a 0x301431a82dd05f6 0x71c66f858f1732) (w 0x13e469383110a0e 0x71c0e58800838f 0x11403180670b36 0x1c42027c04f000e)) (q (w 0x2146fe406789d6 0x349c283831b0cbe 0x1c031804f05ae 0x42445988f4838f) (w 0x71c4858e5f04de 0x18c18d8d270a0e 0x71e003804f05ae 0x10e40e28cc11031))) (q (q (w 0x13ac03d84df046a 0x233c39786f1027e 0x9240e3863d0c96 0xcdc03b80451a4e) (w 0x1c16b8a190636 0x192c33741c7809e 0x194c69381c70ff6 0x13c00382d70636)) (q (w 0x53a0e3c0630a0e 0x242c0a7c2fb1166 0x286418d8085180a 0x1fcc3fb408585ae) (w 0x71c320859b010a 0x349c03b804503f6 0xb5c0318a190a0e 0x37f203bc007009e)))) (q (q (q (w 0x21444f891119ba 0x1c02785071a4e 0x200a042c07700c6 0xac4131822904e6) (w 0x1b9c03d8235038a 0xce419b81ab0492 0xb5c50c88fb0636 0x214320863f0c7a)) (q (w 0x1dc3ba87430fe2 0x1c02780630a0e 0x188c31587aa800f 0x63c0c486fc809f) (w 0x1de41586fa80c7 0x2160c7819d0de9 0x1c320e3c62b0df5 0x18ac3c041cb8c46))) (q (q (w 0x192424d85488417 0x21c446b422981ee 0x11c460a813b0f32 0x13946d887c0849b) (w 0x8a445e824d0bee 0x1ed424d89ff0e36 0x2d3420d896c849b 0x1acc3dd87bd1686)) (q (w 0x1c6c126859f0b36 0x1ec4031849b13fe 0x1c39c86fd0f6a 0x936283850b043e) (w 0x86a128cb270ff1 0x13945dd421b85b2 0x99618e82578a2a 0x31fc18e82570785)))))) (q (q (q (q (q (w 0x95e285821f000e 0x95c114826504a1 0x142c10f800718fe 0x210c2f382ce84af) (w 0x192431381c70e16 0x1c1438785f7063a 0x996285821f000e 0x17dc13281cb0c91)) (q (w 0x86c12b87050e1e 0x141c285821f000e 0xc74168865284af 0x2c4c3a542658a0e) (w 0x95c10d874d04ca 0x9960bd8cb284af 0x1cba12bc31d04ae 0x27fc391427993fe))) (q (q (w 0x31fc13c85f7059f 0x142c10f80070436 0xb8e2af886284f3 0x31fc167822900ed) (w 0x332c15940778a16 0xb4413782fb1166 0x9e410d80770622 0x87c003850704ae)) (q (w 0x19c4d740778a16 0x1c03b87410dea 0x142c12b8507043e 0x6240c186f280cf) (w 0x1bd40c9871080ef 0x95c033807780ee 0x19e285821f000e 0xce419b825f0365)))) (q (q (q (w 0x1c18d82d10327 0x205212bc50b043e 0x31fc3298a4b0706 0x9e6285821f000e) (w 0x31fc13c83830e15 0x36cc285821f000e 0xb4418e859b0b3e 0x9e612b80670a0e)) (q (w 0x31fc13c86b51311 0x142c10f80070436 0x95c18e80670a0e 0x93412b831d04ca) (w 0x1c0c25587ee80cf 0x9363138ba28437 0x205a13cc4ab0f59 0x155a167c70b0956))) (q (q (w 0xacc5218539091a 0x2d0c2d382890bce 0x1b421c1c6390c6e 0x86c20786f10956) (w 0x88a1d9c5150a2e 0x179c32f864919ba 0x139431b8b430706 0x87c0038d270766)) (q (w 0xcdc19c81a70a16 0xe0e12b82d1063a 0x349c0e484e50765 0x388c3f487c51686) (w 0xe0c2cf85a11526 0xc74285821f000e 0x95c18e826504ae 0x1f042728a0484af))))) (q (q (q (q (w 0xa2c14782d50c6e 0x95c39c80630dfa 0x142c10f800700ce 0x88c45b864884cb) (w 0x2d0c2f685e71ac6 0x1ec428a84e50c6e 0x12ac3bb87c08707 0x1bf418f83830922)) (q (w 0x95c39c806311de 0x142c10f800700ce 0x4f4220426584ca 0xc545a187990f7a) (w 0x14541c184e50602 0x18c132871b11de 0x1ce4285821f000e 0x1dda09ec06704ae))) (q (q (w 0x12ac3e0826585aa 0x95c37e813d0922 0x142c10f800700ce 0x1e84283879e80cf) (w 0x95e13c86fa827b 0x9e60c6819b0de9 0x9e436a81890da1 0xcce19987e284f3)) (q (w 0x26721c1c58f1969 0x69c42f43bb8052 0x11061908066878f 0x204222bc36309a5) (w 0x2062238c5f30bea 0x103c37744f98bf6 0x13e440945498fda 0xe243f7447188e2)))) (q (q (q (w 0x1fa42fd87ec8713 0x15e640f86f089f3 0x522dec1051375 0x17d440b45cb8412) (w 0x194e20489748c2b 0x6a32cc29912f5 0x189c5eb43c7878e 0x198e16a8cbc8cbf)) (q (w 0x354206ac0d519b1 0x17dc48b466f8c0a 0x19f61458ca68cef 0x37022f4c6230bd1) (w 0x62c41046878316 0x113e311844e8d1f 0x183a0f9c62703e5 0x168411946a18c96))) (q (q (w 0x131e31084c68d47 0xbca175c56f05d5 0x182c54842f38c46 0x17a630285e88c43) (w 0x246a227c605089d 0x17dc37846a58306 0xb4464546b38dca 0x1aee52687e48d73)) (q (w 0x1bea366cd130e8d 0x2bd237bc70b0c52 0xd342e747138942 0x1d042fe874a8e4f) (w 0x1d1656287a08e67 0x523a7cdbf0f8d 0x12643d1475384f6 0x23c44a6475b8f42))))))) (q (q (q (q (q (q (w 0x31843a4475d83ae 0x20542cb88108eeb 0x1e8650887f68ef7 0x1e963ff859d0fc9) (w 0x1d0a1d2c3a5008d 0x8360fd86e7041a 0x1e9a3f9cd9d0089 0x1c923fec7a90b2e)) (q (w 0xc04177480782fa 0x20fe16b833c905f 0x216c33c800103a5 0x2d6a0e9c1bf0cda) (w 0x7940e9853b0a7e 0x7cc6918237042e 0x5242cd81fd10aa 0x14ee2cc87e883a7))) (q (q (w 0x1eb229fc8890c71 0x261c2a7466d8eb6 0x19e604481d28a9f 0xbe2420c27b1a1d) (w 0x35fa423c2b10472 0x21439c48518116 0x1b40da485f80c6 0x10f205cc0bd0172)) (q (w 0x1ce40c1871b0296 0x10f63a982fa836b 0x1fb23a9c27d15a9 0x43459d48718c46) (w 0x21ee415879e90eb 0x4ba43fc62b110d 0x1ce2443c0e50342 0x320c38d40c7818e)))) (q (q (q (w 0x110c2e9488d8f32 0x226e0878b968887 0x9ee102827b05fd 0x1c42450c62b0f31) (w 0x31c461c199031e 0x232e0c786ac818f 0x23463d9818f0e7d 0x239e3dd818f0e8d)) (q (w 0x10f2477c8cb1105 0x2b3c3d948f5862e 0x52c46549058f7a 0x2da0dac0c7036a) (w 0x18ac3d648cb8086 0x245e0c7874c9217 0x24763dd85970f79 0x247e35785970d95))) (q (q (w 0x248e3d3859d0f3d 0x2f1206ec0dd14ad 0x30cc3d949278512 0x14ee29d880e925b) (w 0x14ec2cb859d0fd5 0x1d1c2cb87488a77 0x24ee0dc8d3a9273 0x1ed24a0c0d91955)) (q (w 0x93439f49599b56 0x10e444649618e92 0x5340da488d8f7e 0x163c2c341b5818e) (w 0x1c6c0cb86dc92c7 0x20cc1764197833e 0x9245fb419f8656 0x25a60ed8a5c9067))))) (q (q (q (q (w 0x30d24b5c1d51b01 0x1794221496f841e 0xcac14d86da8887 0x179642a87368537) (w 0x34ca1c2c39f0709 0x19646bb439f8576 0xcba4b9c2a712e3 0x15945c349758efe)) (q (w 0x17be2f78a6092f7 0x1756230846b0ba9 0x260e098828d026d 0x1e4a4c3c58f0229) (w 0x24dc3c149898bf2 0x1ea44e987189333 0x34fc12649a78f3e 0x60436949ab8e92))) (q (q (w 0x390c39f49ad8316 0x26c62fc89d8935f 0x26ce3f785f50fd1 0xcaa4ddc4331491) (w 0x180c4ec49bd864e 0x27864e687429397 0xecc4f3c8011a42 0x1c1c6a087428767)) (q (w 0x23443f249e984f2 0x20040c787bc91a3 0x27de0c3870693d7 0x361a4fdc9eb0e91) (w 0x5f439c43198632 0x1caa501c71b0dfa 0x1bca508c7490302 0x262440b4a15830e)))) (q (q (q (w 0x1ecc2cc87bc9313 0x28760eb8c689437 0x1a512cac10e91 0x11ac4fe4a2984ba) (w 0x28ae1f18ac293fb 0x28de3d9859d0f75 0x28fe12f81a7132d 0x265a520c3e3171d)) (q (w 0x11844fe4a4784be 0x1f042fa87ba93fb 0x296652489ae94af 0x29763f486030f11) (w 0x145250ac1811429 0x13944f04a6390be 0x1f944f0c801076e 0x29c61738dfc94df))) (q (q (w 0x2a6230ac615101d 0x29ce40087251a42 0x1edc39281810e85 0x234c5384a75818e) (w 0x1004692861494f3 0xb9c46d8a5894fb 0x28965248a2494b3 0x2a0e454818f1171)) (q (w 0x2a1e3f285991001 0x236c27085711a45 0x1fac1828d3f05ce 0x25343c945718e42) (w 0x97419582bb0582 0x1cac40b86ed060a 0x2a1c2b885991856 0x29c450d8a93008a)))))) (q (q (q (q (q (w 0x1c0a2b8c8d309ca 0x54c1828ad9131e 0x234c3d987ef0e42 0x374c4c4498f8a06) (w 0x8ac3854a8d8862 0x1cac40b830515b2 0x374c38d4a8f9a4a 0x26ac5468a8f0f7a)) (q (w 0x13942b889e7131e 0x34fc28182e711b6 0x263e5b48bf48ae3 0x29c430a824d1365) (w 0x139469f85710a76 0x123a2b8c50311a6 0x1e2415380ef1376 0x1cfc17388db064e))) (q (q (w 0x86c28a4615838a 0x18524d5c7e5000e 0xdec2b3855b11ba 0x21ea30ac5031356) (w 0x1ecc5a686150a76 0x140c46982e709ca 0x140c53c46158ae2 0x26ae12e8db890f7)) (q (w 0x11461586ed169a 0x15c443d8a930b32 0x140c46989e70c2a 0x14ec324461589ca) (w 0x234c17388db0c2a 0x159c46e46158a06 0xdec28a821b000e 0x1f944d98153169a)))) (q (q (q (w 0x11243dc50309ca 0x299c46e852b17da 0x2d341db837b0ace 0x26ce32387491152) (w 0x524272824d1311 0x1c33c82ce94f3 0x159c28a88dd008a 0x150c28185b706f6)) (q (w 0x13944d98a790532 0x2d3428189e111a6 0x29f428188d310f6 0x13942b8861510f6) (w 0x140c46982e711b6 0x15c64d58006859f 0x140c24089e710be 0x19e612e8b588c2b))) (q (q (w 0x21ee07281070261 0x1a3452c843313c9 0x234c2728b4d0c2a 0x185628182cf14ea) (w 0x61c3ff85710e0d 0x1edc3a18b4d0bea 0x140c53a8481100a 0x15c628185708beb)) (q (w 0x15c4200818f14ad 0x18542fa885f169a 0x140c167848114ea 0x10062c78b58859f) (w 0x140214fc7a5053d 0x2cdc29983e70d4e 0x18b44dd89c08ae3 0xa7c31584e5166e))))) (q (q (q (q (w 0x140c46988050e86 0x2e8214fc2cf0c56 0x288c4c045f586be 0x142c2fa84e50b1e) (w 0x142c469850b0ae2 0x1a9e3158a488c2b 0x18542c785e716c1 0x23ba30ac2cf053e)) (q (w 0x163c33c49b38116 0xd9414f885f000e 0x120453a84ff09fa 0xa7e16786150a06) (w 0xb3e30b856b1111 0x22b43b4868d095d 0x283a257c29f0bbe 0x19e645686158b1e))) (q (q (w 0x136214fc29f095e 0x192c46787ef1a4a 0x192c3f744af93ce 0x192c40049bb8fca) (w 0xb9c02281fd037a 0x2786353873e9383 0x28ac2808da30885 0x22a2511c50304b6)) (q (w 0x262421881531ba6 0x2a4c2578a711176 0x140c2728a23008a 0x22a634689e48863) (w 0x317a218c431053d 0x15c42c789810636 0x17d414f843113cb 0x68c1d944318a06)))) (q (q (q (w 0x96c19d817b034e 0x10c418e850309ca 0xbc0ee41a3853e 0x159c1bd848f0ab6) (w 0x27820d3cb4d1152 0x68c0d38433144a 0xb9c46d843109ca 0x140c14f84e5095e)) (q (w 0xa7c218831d16f6 0x279c25784408347 0x140c2728ccf008a 0x18ac69f82ec834f) (w 0xdee325844083bb 0x140c2fa89e5034d 0x279a0d3c1a3053e 0x140c19084e500ce))) (q (q (w 0xa7c0d18ccf008a 0xa7c28184e5095e 0xece18e8b7a8347 0x29540d3829f0346) (w 0x12d444441a3853e 0xa7e1608c46834f 0x13945398a750a29 0x68c0d388d30922)) (q (w 0x17d42b88a408863 0x69c2808431096b 0x1c0a218c1a308ce 0x279a454c7b31462) (w 0x12442728a6316ea 0x209c5a6851b11a6 0x10c60d1843109fe 0x68c27281a714e5))))))))) (q (q (q (q (q (q (q (q (w 0x69c27d8a6e834f 0x278627b8bb0834f 0x27965d884ff0969 0x69e0d181a713c2) (w 0x10c4003825b1941 0x14041f185f509a6 0x69c28581a308ce 0x5ec59189e893c3)) (q (w 0xc7424884e50a2a 0x68c27284af0a16 0x10c44f081a70a16 0x68c4f084ff104e) (w 0x278427f8bb0834f 0x161a0d3c1a3034e 0x11f42e944319b3e 0x119c60085df050a))) (q (q (w 0x68c0d384b70bbe 0x68c0d384b9169a 0x160c12687d88347 0x173c39e81490c5a) (w 0xd3c1a6834b0f8a 0x1cda0d1c4e50346 0x274c39c41a793a6 0x12be3d987bd0e36)) (q (w 0x285437a81910e21 0x13940d341919406 0x68c38c87a90f3e 0x12e650b8a0a834f) (w 0x22a24f0c24912e9 0x2f6a454c7e50436 0x26c43c04a0383b2 0x1eb4505c79f0f52)))) (q (q (q (w 0x76c088899c942b 0x235c02e89509447 0x63c39b4a259086 0x1a8a518c7990f46) (w 0x6d40b246a383ea 0xe040ec855c9483 0x285c4a884b88703 0x5340a588f68973)) (q (w 0x2956101801492a3 0xcac12483011849 0x11842358d5c94af 0x298e2308a2094b3) (w 0x1e9a50ac8811429 0x38d24e5c7a91396 0x29be3d187190332 0x177c440879914c2))) (q (q (w 0x2d345c18bbc94e3 0x177c4e58a7109fe 0x1e043cf8881142a 0x282a4e5c1a30a06) (w 0x140c3d187ad0c96 0x272e4e58d270346 0x110c505c28518f1 0x140c25a850108d6)) (q (w 0x24d420044b59396 0x28563d187ad0c96 0x12d45a68737031e 0x1e044e587990582) (w 0x68c28187a30f5a 0x29ce0c68c2a94e3 0x272c53883b30969 0x163c4988c4c896b))))) (q (q (q (q (w 0x29bc0cc88ad0576 0x22043cc87a30e32 0x2d345c188728333 0x177c0cc8a6f89fe) (w 0x140c4e584b51a4e 0x274c3a641998346 0x1ef225ac72f102e 0x311a4e5c71b13a6)) (q (w 0x110a538c3e307ce 0x29c453cc50104ee 0x29d43d987ef064e 0x29c253ec5030332) (w 0x10243524a718582 0x12d45388a78951b 0x29d427284af09ca 0x12be53e85030332))) (q (q (w 0x1cd225ac8d313b1 0x1e4c3c687171ba6 0x12be28184af0f12 0x1b52538c5030ae1) (w 0x26b64d68711032a 0x17d42c7829d1301 0x295e52b832e94fb 0x29c65388a7d0331)) (q (w 0x2012257c503095e 0x63c39a4917922e 0x159c67f4a7d8f1a 0xc5c25c81d90702) (w 0x36e455f86ec951f 0xcbc549824904a6 0xedc1754a918efe 0x299c54886431312)))) (q (q (q (w 0x11400388a91526 0x22a64698317151e 0x22a44c4c68d16ed 0x66425784fb169a) (w 0x214c25a48a989ca 0x26265478988896b 0x27de04289f70e85 0x13ec4548989000e)) (q (w 0x22a62578199169a 0x1002547c58f1169 0x2a3c00389f713c2 0x13fc4548b3f0792) (w 0xc5c5a684fb11a6 0x12d2454c4af0332 0xedc31382eb14ce 0x1ecc18b8a1b0f7a))) (q (q (w 0x12d610284cc85d7 0x7344cc892b0df9 0x1eec25a8045000e 0x22e439c82eb16f2) (w 0x13ec5a688a90f06 0xbae0cc84af062e 0x64c19a8a2b14f1 0x96c25641938622)) (q (w 0x140c18881930676 0x22fa0c9c19905d6 0x12be188833585ba 0x6641758193000e) (w 0x26245a641938a06 0xc4425681990326 0x29c20c9c19905d6 0x283a256c1930a06)))))) (q (q (q (q (q (w 0x12b225acb770afa 0x64e17581930766 0x177c53183151801 0x6660c981990a06) (w 0x662175c47d10d9 0x64e0c985df14de 0x16645338ae912d9 0x1a344c94199885a)) (q (w 0x1cdc4fa86db0332 0xedc3d187a90b32 0x69c27d8b4d0f52 0x64c0d1879f11b6) (w 0x235c02e88428333 0x14041f38e26834f 0x66452c85030767 0x2e04107442d8326))) (q (q (w 0xc5c5128843034e 0x64c0cc827d085a 0x163c5468980885b 0x1cdc3d687990c9a) (w 0x10b42fa85710e32 0x12b60d185030f46 0x43467085cd091d 0x45415d82c90df6)) (q (w 0x163c50a89e50736 0x1cdc0c787ad0326 0x2d340d185030f46 0x68c3cc84ad09fe) (w 0x29641d944ad885a 0x33ca1d9c5030326 0xc5c5128843096a 0x64c21684ad0766)))) (q (q (q (w 0x1bec12b8a7e885b 0x1cdc3d6864b0456 0x68c0c985030f46 0x5ac35c422b89ca) (w 0x10b4115827d0766 0x2e0c506416b8326 0x206c33c422b89fe 0xece0b5825d08a6)) (q (w 0x15c41d982d50cfd 0x64c0b5822b0a06 0x22044618c2b0db6 0x66411585030f46) (w 0x68c272879f0f32 0xaca0ccc16b0326 0x357416a88ad0742 0x662115c5df04fa))) (q (q (w 0x64c0b5822b1a4e 0x64e32589b082d7 0x1f340c985830fb1 0x18b42ef87e10a06) (w 0x1e744dc85cf1126 0x44009834b0f8a 0x5ac1a7800d069a 0x17fc40c416b8346)) (q (w 0x17cc3cb41938bf2 0x205a0ccc1930f2a 0x145a0d1c7ef0b32 0x52115c4e107de) (w 0xe8615c8b81021e 0xece1378c350565 0x2e321f7cbc91309 0x2cac1b2442d898a))))) (q (q (q (q (w 0x22244b287dd0b2a 0x18fc52244ad8fba 0x22241f784ac896b 0x2aaa1f7c7dd085a) (w 0x12fc21488890bd6 0xfbe1f787dd1336 0xd94214c34f0e4d 0x10b64d285df0b2a)) (q (w 0x18fc23b44ad898a 0x34c44b88734898b 0x14061a7899a899b 0x1a322b8c43308ed) (w 0x21cc21645cd8ed2 0xa82216c4ad0bbe 0x12fc2f0861b0516 0x1c6a216c3ef085a))) (q (q (w 0x261426d44ad93a6 0x177c21484f71112 0x136e1528734897f 0xfbe1f784bf0859) (w 0x90a216c2891485 0x11ea2f5c2411b2a 0x190411945f98872 0x19fe2838a3c8cf3)) (q (w 0x3402393c1c50469 0x2bc0c98a3d097a 0x21ce0c982e10532 0x28f20b8c06d02e1) (w 0x17bc1b248a98a06 0x21942d983e51706 0x15941248db91187 0x1f74347832f0dde)))) (q (q (q (w 0x2bc51e81930c7e 0x1c340c382bf0532 0x974461492b90e6 0x64c3ee85651356) (w 0x1a44958045147a 0x1442461c299015e 0x21cc38681870c7e 0x129425486968a23)) (q (w 0x15242888b8a90e7 0x64c45488031186 0xa64034867f015e 0x1efc69381928a23) (w 0x14144bd41938a22 0x2e2c25b85550a72 0x7aa288c5650fba 0x140c1d144238846))) (q (q (w 0xb1432e45118a22 0xb54642861a8cff 0x112623184489153 0x144628885030785) (w 0x3402138c2711a1d 0x321c1d188c385b6 0x64c3ca846f169e 0x2062495c4910a22)) (q (w 0x11043df818f1252 0x1d2c0c987950c7e 0x2a8a494c5111006 0x25c630e861b0ad6) (w 0x18fc19782bb0eed 0x262627485169303 0x260449449ab8816 0x18fc22087bf031e))))))) (q (q (q (q (q (q (w 0x144440181930f2a 0x2602494c74b0922 0x2e6c1b249818922 0x200c0c789809363) (w 0x32324c0c74b0a22 0x12444c087bf05b2 0x24a402281930f2a 0xb5c41187be9303)) (q (w 0x1824386810d056e 0x11c440c81d70956 0x1444401863f1302 0x11449587f90e96) (w 0x18260c987951252 0x1f7423882d11299 0x18fc220804504b6 0x144440181930f2a))) (q (q (w 0x121415948238f7e 0xe8c1498da31562 0x96c50f87dd129a 0x200c31f8441008a) (w 0x1efc41182d90a22 0x1822411c1930f2a 0xdac25283d116a6 0x27cc1fb85190a2e)) (q (w 0x1f6c405810d0e1a 0x1e54323863f0ec6 0x208c28888030326 0x20b21b5c3a31022) (w 0xacc144861b0922 0x12042a487ed06d6 0x33ac04a874b0dde 0x1444401863f002a)))) (q (q (q (w 0x1f744a688230642 0x1e54121807903aa 0x25341d182710326 0xf463ee81930f2a) (w 0x28ac0bb89ff0e59 0xa1c30d84911706 0x18fc3ee82850512 0x14444018823031e)) (q (w 0xe8c242877682ef 0x1f740c98795129a 0x1743a581770566 0xe8c138801500aa) (w 0x1e540ea87dd129a 0x1af202ac3d10326 0xadc6548177821e 0xe8c02a82451912))) (q (q (w 0x1f740c98795129a 0xf466ed82b080ab 0x20b60c9879503ae 0x20b44c0c5070745) (w 0x5de0888176905b 0x2fbc018856511b9 0x5dc1d181d70562 0x27860c987950fba)) (q (w 0x237c04585491051 0x75c6178539040e 0x1e543fc83a31256 0x200c411874b0326) (w 0x23724f2c0090a22 0x27942b28d01090e 0x64c3ca882d13c2 0x152403e836a890f))))) (q (q (q (q (w 0x1fb4243825d0dde 0x1d2c0c78055105a 0xdae28888031046 0x23a40378b4d02f1) (w 0x208c31f87dd065a 0x186c25e8b830372 0xa1414386bd0ad6 0x9bc13886630512)) (q (w 0x92419087dd04ba 0x200c411874b031e 0xadc0ea82b30a22 0xdac5fa83a300aa) (w 0x196a02ac1930f2a 0xb5402a406f81e2 0xcba02ac1930f2a 0x1e5431f810d10be))) (q (q (w 0xc8428888030326 0x75c57741b99046 0x1e5402a847106d7 0x63c3a544878326) (w 0x217c1248a9c905b 0x5dc0868c890e1a 0xf0c40c81d7090e 0x1e5431f805508e2)) (q (w 0xc8428888030326 0xb541e840559046 0x24007811287a3 0x14444168802890f) (w 0xf4c3ca49e19046 0xf4e1e183a30326 0x1fb24f2c63f0a31 0x1df404489f58a0e)))) (q (q (q (w 0x27de1e9874b00aa 0x14520dcca6b0371 0x1444401863f09ce 0x373419649ff93c2) (w 0x6e41628a6b0386 0x191c31f87631016 0x1c3402a877d1046 0x64c3ca83d3021a)) (q (w 0x27d20dcc9e113ee 0x27fc0dc8695081a 0x202c28c851507ae 0x1444401863f0fb6) (w 0x2e20dcc9e107a6 0x1fb404685b3199a 0x144440184090816 0x18fc4c488230642))) (q (q (w 0x4440bb85111006 0x6e4304824913c2 0x64c3ca83d3021a 0x2e432e88728173) (w 0x6e4304824f0496 0x202c1e9810d0e1a 0x64c3ca87630fb6 0x1df441185111006)) (q (w 0x139c34b40b980aa 0x182428c85150826 0x197428888030fb6 0x1d8c347823503ce) (w 0x191c129881f042a 0x202c31f88230d0e 0x1df405c86ef00f6 0x4463a589e100aa)))))) (q (q (q (q (q (w 0x44420889290a31 0x278405c86ef04a6 0x208c28888030c7e 0x352205cc0550efa) (w 0x260428383c30aca 0x1df412986ef0492 0x200a088c82300aa 0x26c20bbc51113ca)) (q (w 0x113472741b99706 0x16c46dc859506ca 0x1d8c3ed880b0fba 0x92402a877d1046) (w 0x16540dc41e788e2 0x15ac0c987950fba 0x9244e483a30b62 0x64c3ca81e70cc6))) (q (q (w 0x10342a484090172 0x200c0bb87ed0816 0x215434441b98a22 0x1444401865d09de) (w 0x1df4411863f065a 0x202c3ed876300aa 0x1c34287881883cf 0x208c3ee82c5058e)) (q (w 0xb1c6e681e6858f 0x191c31f832f065a 0x1543be80891046 0x10342c78595102a) (w 0x144440181770fda 0x1c38641e78372 0x18fc4d0832c858f 0x6e40f384e51046)))) (q (q (q (w 0x1444401863f0a2a 0x165429c89908373 0x32dc68084690b1e 0xcbc15d87dd1552) (w 0xf0a0f3c8230c7e 0x5dc20481e70a0e 0x6e44c0874b0372 0x1d2c0dc81110e96)) (q (w 0x5de28387f88223 0xae20dcc1111256 0x370c15941e784de 0x1e5423880b905aa) (w 0x2e608884910326 0x272440c84ab058d 0x144440186090492 0x2e608880b900aa))) (q (q (w 0x129c53589ab0d29 0x1f6c40585ef1032 0x1444401863f0ec6 0x1bbc0ef844d0922) (w 0x6e43f6860904a6 0x208c02a877d0222 0x1e520dcc7dd0172 0x6e423881931736)) (q (w 0x182412986ef03be 0x1f7408884910172 0x20b402a877d1046 0x15628888031046) (w 0x77c46540b98c92 0x1d2a088c4fd169a 0x277c3f641938312 0x94e1f285868373))))) (q (q (q (q (w 0x2c7a1e9c00f1959 0x163c5c8440d8c7a 0x6b44e7852889df 0x13945028818835b) (w 0x14462c78b4318e6 0x200a2a4c4eb137d 0x15643df46098a0a 0x208e28c88290c96)) (q (w 0x20e242ac64b0ab1 0xb543e048cb83aa 0x25400a49298942 0x2374619492b9bae) (w 0x14ac32f498186ce 0x264603387b69313 0x141408a84f70c71 0x26c665b88d2822b))) (q (q (w 0x164e154859308f5 0x14fe2c784010a7d 0x1efa4f0cb4b11a5 0xc0434685631232) (w 0x10c418f871b0286 0x186c38d8ba90286 0xa4c145831f12ca 0x234c31e8aa91822)) (q (w 0x186a218c9e10602 0xa4c14589651036 0x27843d888d313cb 0x12141c3850893eb) (w 0x2abc52182b3047a 0x10c45d48783121e 0xa144b287990c36 0x304418a82930516)))) (q (q (q (w 0x27844fa85b11552 0x3032218c8d30f62 0x2bfc4f0c4330872 0x1c9414284e50fe2) (w 0x160c4f349f58c9e 0x27d4283816b0a6e 0x2204145861b1752 0x18cc18a84e5169a)) (q (w 0x304455487cd0c6a 0x17b446984310c9e 0x279431a463391a6 0x193c3e688d31ab6) (w 0x143a218c6330862 0x274c392450f8f9a 0x15ac31b8b4d09ca 0x1f3430d86170516))) (q (q (w 0x22061338dd08c67 0x356c3198b830a11 0x1d0c1f688010f9a 0x234c21885950b1e) (w 0x18dc2b18cc48c67 0x32dc6f484910d1a 0x1c1c3f880f70c36 0x1e8c5328d1a93cb)) (q (w 0x18dc4f084e51492 0x356c4f2828b0506 0x1f9428387f10e86 0x16542c7850f0c66) (w 0x143e21888d30c7a 0xed41de83931249 0x138426f81230a26 0x18f415389db003e)))))))) (q (q (q (q (q (q (w 0xe4e24d80f50c7e 0xe4c09d81491319 0x163c3de87550f72 0x1394287864f0862) (w 0x332c72543938c6e 0x346c45984610d52 0x15ac3cc8365169a 0x1ecc53086171a4a)) (q (w 0xe4c3da85071706 0x1ef43d8859500c6 0xa0c15d84310b1e 0xb543c182e10dfa) (w 0x1394287864f11a6 0x1ce46ad828b0c6e 0x22321c9c50f0c9e 0x18dc5ca8abd063e))) (q (q (w 0x1a343da8de906ca 0x26c45c18b890ad6 0x356c1c9861b0c32 0x163c3d8859511a6) (w 0xe4e287864f0862 0xed61b385571865 0x13c2218cac70f75 0x1efa278c149027e)) (q (w 0xa1427885d31972 0xd94234845f0c6e 0x16c43de8595076e 0x1ce43d8863d08a6) (w 0x14143d985030f6a 0x2f641c985210a36 0x143e1d383930a36 0x186a289c5ed1389)))) (q (q (q (w 0x272a290c5ed141e 0x1ecc320863f0946 0x24b41c987390a0a 0x222427b85670f76) (w 0x140c4b284e509f6 0x157c3d883930a0a 0x139427d84ac8947 0xe4c28287b30e72)) (q (w 0x12b6251858f0f7a 0x6b437e84a10969 0x19041fc807d0dba 0x10cc48244b58f62) (w 0x18dc148846d0c67 0x24b42b383650be2 0x1ce43d8863d096a 0xedc2ca85030f6a))) (q (q (w 0x14143d9858f0f7a 0x144c3e085a50726 0x11b628784a3095a 0x1c6c251cb3d0c6d) (w 0x52409f84f10f32 0x1ce4256846d0276 0x12b62fc87be88db 0xe4c2d6851d12c9)) (q (w 0x139427044b588da 0xa2c147863709e3 0x12d42c787bd076e 0xe4c28287b30c7a) (w 0xedc31e84f08a1f 0x1ecc25a858f0f7a 0x12b2278c3930a0a 0x2604688868d0ac6))))) (q (q (q (q (w 0xc543cc8d1f0ed6 0x11b428187b50c7e 0x163c3de83b70b16 0x3bc1c985050f66) (w 0x13c4493850f0566 0xed423d44ad896a 0xed63df85390872 0x3bc25686370bce)) (q (w 0x140c3da863f0566 0x11b41c985050f66 0x13c4493858f0a1e 0x18fc1da44ad896a) (w 0x14143d985030f6a 0x174a1dac46d0726 0x40c1da85e70c66 0x13c449384ad0f06))) (q (q (w 0x1ce431e84b50b1e 0xe4c28285030f6a 0x13ec18f84a2876b 0x52409f87990e36) (w 0xe4c39c83b50276 0x11b61db8cb8876b 0x128e31f863d0b7d 0x11ea256c1f90e99)) (q (w 0x14a40d2870f01ee 0x159c2ab8b8706ce 0x14e4251852d1026 0x266c2b783650872) (w 0x38243a68b1d1032 0x179c2f887e10ff6 0xc7c31b85d90bda 0x140c31f84fb12ca)))) (q (q (q (w 0xed432683930a0a 0x179c65c88188947 0xedc09f87fb0c7a 0x173c40c44b58fde) (w 0x15cc21984390a56 0x38241db84b509c6 0x190431e89650b16 0x12d609f87ef0ff6)) (q (w 0x27340fa8a69102d 0xc543d689c31a4a 0x139431e83010c62 0x28ec296881689e3) (w 0x204c40c8b7d06de 0x16b44b685e70abe 0x143e3f786410c6a 0x13c428789d31c11))) (q (q (w 0x12d427288890a3a 0x1fbc28187fb0fc2 0x1934397874d0a0a 0x13c65ca801a896b) (w 0x143e21c863d159d 0x1f14294c9850a25 0x1f6429445738a0a 0x18c427885730a1e)) (q (w 0xfbc28185950b1e 0xe4c1da84a3096a 0x259428d85208a53 0xed425184b50b9f) (w 0x4fc25645f98726 0xed432685f90a52 0x32dc52687288a53 0x18bc289828b0922)))))) (q (q (q (q (q (w 0x1c8439185cf0c62 0xfbc28285030a52 0xe4c1da84a3096a 0x88454b86ca8a53) (w 0x4c3e487c5022a 0x14dc2af800d0022 0x304455485ad1112 0x141428186390a3a)) (q (w 0x2a5c3ec41158b6e 0x185c2af856b1112 0x8862c7851b0c5a 0x12d2287c13f0a1d) (w 0x143c39445cf95b6 0x18b41108a61101e 0x12b42c785cf0a36 0x193425a83ef022a))) (q (q (w 0x13c42f682ce8443 0x143e28187c9130a 0x26142b9862d059d 0x8842ca85050f8a) (w 0x14a408a85950a1e 0xed41c984b507de 0xf7c1e441158946 0x20046a287428443)) (q (w 0x4fc27142cf8dce 0xed6266847a8727 0x26621f7c5650459 0xc5c15044a38efe) (w 0x143e41887d8896b 0x296a294c99b1551 0x138a2b9c565045a 0x17bc29445cf8292)))) (q (q (q (w 0x1dec46387a08a53 0x141c17d813b0c92 0x175461380af022a 0x22242c78c010d1a) (w 0x2e5463984e5169a 0xa2c141898b0ad6 0x17562f6861b05aa 0x31a42f7cbff0089)) (q (w 0x88c2d380af022a 0xb540f185d50b1e 0x88e4c585ed0c36 0xb5408a85eb0bdd) (w 0x175410885ed0c36 0x163c2d382230012 0xb54057804f0a42 0x262c2f6861b0baa))) (q (q (w 0x2d344448c00815f 0xa2c05782a113fa 0x262c2b585ed0c36 0x247c32440af9716) (w 0x18040098011001a 0x20c2111c6230faa 0x10643ee82230b1e 0xd3c1ae85070f92)) (q (w 0x2be5c58115015e 0x1922111c1f51295 0x165c400435d822a 0x163c4188c5e8bab) (w 0x17e608a8bfe8bdf 0x2e2c1328a5d0c91 0x27e230bc115015e 0x283c45646338bbe))))) (q (q (w 0x14ec2c7864d8a6e 0x193e0578b8b0c2e 0x163c2c1822112ad 0x193c4a582070bda) (w 0x185c29d8ddf0ee2 0x21c2110cb8b015e 0x2bc2c7864d1826 0xbda2c1c2211716)) (w 0x8842c1868d0c66 0x110cb8b015e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,15033811097),(13,117660630597718),(14,807172572689278726433099333704),(19,119309226336310),(22,8523413693231168536719),(29,117660227911766),(30,100063545024542),(34,1425454),(38,15772385397),(39,16241868923),(42,16241320050),(49,864774697848676383),(51,824229107063062575),(52,133053121749022),(55,1012654900665982928595003195398),(59,85772108308513),(64,126456051982451),(66,83569393803297),(77,113261375783055),(78,117659959230615),(82,927845439637143580),(87,136903694868672),(92,1089941486756053102),(98,851243555451494426),(99,105563586043937),(100,9150620958851165175838),(103,8117414157133615882380),(106,103366643605651),(110,116010826260627),(121,1012654900665982928595003260938),(126,12483256350),(128,129206375022737),(136,547228136170054643871311315084),(138,1572993),(139,58639839069355527435075730),(146,9150404801458388541468),(148,136904701575321),(149,136905506881689),(150,8560329705974532038743),(158,102260353384506),(160,963817603619627037),(167,846779546229506194),(168,12483526811),(169,1117005969500332110),(178,8264983604474263158880),(181,133605495595214),(184,66496823744058005491163275),(187,133054799429718),(200,105563586494497),(201,1089933788496273433),(203,864776900026572833),(204,136355683680375),(207,3712052378170168827653900531400730),(209,1117021364273741935),(211,1094478076094898315),(214,68010194857576208979402897),(218,7084391982655930638369),(220,73147612721771263837487151),(222,9150639005139001606187),(224,194620672491619),(225,1819509227992186914),(227,102264782938136),(228,8707903640970076594321),(229,133051108515864),(231,64684615475634795948392512),(232,10847144912193109426215),(233,282282671486142927112155422734),(238,85765933981746),(239,116562259886225),(243,102816619479190),(244,936859235089506383),(245,136904701509837),(248,7969822200590991827094),(249,481917599077490719),(251,36876591447820373215338546),(252,2039838),(253,85771571437601),(255,136355146326136),(256,4501550550019692224577),(261,102266796204086),(262,123155772473377),(269,9150512885652569923662),(270,75264303281176134442041497),(272,136903694745678),(273,15772434475),(275,534850550051387489403224064134),(276,316948317427456575145689473049),(277,316949526390169680674216476698),(278,15571148995),(279,33550089841283958229434394),(294,58830046748698),(296,8929187972372344193110),(297,1058460825156141226),(299,9150422813660022513722),(306,16711876791),(308,1378133375436873746),(309,1378164161762451474),(310,1378164162030886930),(312,118209849516179),(316,83572548182049),(317,8670811988390866796691),(333,460560848034365222518828302352),(334,1062964424447901883),(335,8707800018038217433120),(336,136905506914492),(346,16309305522),(350,4464548950739385712671),(355,1089994266803847192),(359,70730425237371955458736175),(369,15772287081),(373,1121529912442413234),(377,284756435575684562473986506758),(387,65288156192370657376403591),(396,136902150979741),(403,9150512902143969075257),(409,1117010369157455950),(410,106115489980569),(415,80273610948675),(427,126458199982199),(428,14794739153262386675778),(430,105561304514670),(437,127005875363990),(438,12953518255),(441,12027736546106405347334),(442,12027736550504451858438),(444,7674777890850203615367),(445,869295341517414447),(446,15704481822),(448,1040455773166362759),(449,129207784390830),(450,1049465170840576134),(451,569515289851756770775348134022),(452,1117025762320244814),(454,9187518986886458048695),(457,549484239482249245),(459,128658296397871),(461,15839338695),(463,833229156942012438),(464,64986920965243517535568010),(465,133056343752823),(466,96766688043142),(473,102816619511958),(474,64684246648837511509065798),(477,8965959893569615552647),(479,262473514905463726972644950026),(481,136355683942519),(483,963872585375948886),(484,113263389532298),(485,128656552321162),(486,824242854582894622),(488,136904701304998),(489,873795096478441611),(492,8634098644228005576842),(493,1089988768037789724),(496,129207784546474),(500,7896048723000072126550),(503,16711999683),(510,127557241987248),(512,15772229808),(518,544730796219164009779352240160),(522,14462612188244159823888),(524,1121529913046384852),(526,74960485185556822413393984),(529,136904701649101),(530,1013426478418247825),(531,1089999767046414422),(532,16376553667),(533,96768768532615),(534,1103508364892496046),(536,4665429614691561235861800217100352),(542,58639839069354975732777094),(544,869295341987176495),(545,133605092925618),(547,117661972979858),(548,134706416476306),(549,133055269986450),(551,517967839056322615),(552,68611041800172174582439991),(553,15772287152),(555,9150593986187239162008),(557,9135411188751258165245873797788206449078548275226),(566,4501523526771989405722),(568,136355684073591),(575,4464643543925894201366),(576,123158188392481),(579,117657945956491),(586,134705208213600),(593,1116998272919207993),(598,983070),(599,106115422871705),(601,129205704016046),(602,1121529912643510429),(604,73449401725068867697614982),(607,136905506955485),(608,963856087936147489),(610,581012736281559062),(611,4243233078744013488178),(614,117659959230487),(616,8670987641421523443850),(619,7600707137191037755430),(620,128655813443690),(621,6715146298375987773462),(631,129207381745821),(632,1121517267857178710),(634,1013431425616593053),(636,1089997567486255182),(640,124809670983889),(647,15839289450),(648,599234010305685219513538445337),(649,16711909592),(656,16712040664),(657,1099011912359174291),(658,116009685147786),(660,9187541525228110414018),(663,1040450275071565960),(664,56826413369847950113816598),(666,16712007900),(667,16242229475),(668,16242262243),(669,128658297176175),(671,1058469620510851248),(676,436897546728898589),(677,128658296496230),(678,12953321625),(679,453131393450611783193021956147),(680,8966135550998989988018),(682,9187537022178238865602),(684,133053859954802),(688,1621353597059530792),(689,16309305533),(696,950324398467506198),(697,9187519004480456212680),(700,614061785242768743040991707167),(710,1121523314298642585),(713,571996606812477373198469840918),(721,14352066847185631297582),(732,1819521877275213875),(734,101167351931027),(737,7933050312382290796692),(740,73450139590326567721648266),(741,8670843515787013144710),(742,1121529913583362264),(743,549484239482478623),(746,1053965465556934752),(749,204517015437396),(750,204517216788564),(754,6862670706971515273230),(756,522480784532529207),(757,1035927981665935530),(759,129206643654844),(762,123160135016604),(764,8634112159971669884975),(772,133054799429728),(773,576527280676577368),(777,9003105586046356045980),(778,1925305),(784,21270102396309003313110102672948133954),(808,14351864145614343323654),(809,53197458974526985336397880),(810,1747451633954258978),(811,282280554242609088729612304402),(812,83568722632727),(813,15089733908562725388294),(814,1842027226129039394),(815,58830449401898),(816,549505682912428097),(817,136904768413846),(818,3350797),(821,3318037),(822,9150593984536695742522),(823,391843957598109727),(824,1805998429110075426),(825,14499591248083033849922),(826,14905469169396917846062),(827,4722911482202070384665),(828,580990743364321294),(829,3350823),(830,12685074582),(831,123616354697175889837572121),(832,3186995),(835,4722659249833927499793),(836,30225396254375692260884508),(837,3350845),(838,15705358563),(839,4722659247634904244241),(840,3187043),(841,3187015),(842,14942313105852063088706),(843,15052993570294320398402),(844,7896048737293857505366),(845,128657893843040),(846,3318087),(847,123708011675801),(848,4464643554371925901368),(849,770158970211262478),(850,576514083986333725),(851,50583038287903),(852,10470252679),(853,124804368777350),(854,80273610948638),(855,1035908187906162790),(856,517946946456313887),(857,1117010364996706320),(858,130299577360414),(860,12953510048),(861,67707446474948190558421079),(862,1089951383434608754),(863,990879889489084569),(864,1116972981198831736),(867,136905037045961),(869,1053922586415644778),(870,1035941169831927838),(871,544971292731129894),(880,37178785865093753489162280),(891,1053944577587634200),(905,316949224417027738095434588185),(906,6973711533054597242934),(915,752161614132011022),(920,436884901674221593),(921,133055269232670),(930,9150548933144977547322),(935,117655663566870),(937,8966135550998922846354),(941,8265105217604838694970),(942,1040432681274704047),(948,136905507004632),(951,128655075270710),(954,1053942929326727198),(955,16711876792),(956,1062978718233125003),(957,1089999768120082543),(959,1116992773347090489),(976,1053968771004096598),(978,1035951073422860384),(1017,12953321518),(1022,1053968769125048378),(1027,8264843959342521901081),(1037,121510599205058),(1038,4464607518978239905862),(1039,4058499894839557218321),(1040,4722659247634904252433),(1041,73144218381231418583023647),(1042,1094503917638443206),(1043,977399330331181209),(1044,436897547735801887),(1045,70376663924795),(1046,1089933788496535585),(1047,851247403742085146),(1048,15839617219),(1049,6530723898583572258833),(1050,8117409653533988520083),(1051,954878033860771985),(1052,1058448728514674830),(1053,4058747597217511890986),(1054,828762948495417479),(1055,869295345208918169),(1056,968376736571383955),(1057,1094478076094898346),(1058,1058439924568932382),(1059,56826413432934087280435375),(1060,136354878636151),(1061,63227824889878),(1062,136351656632407),(1063,136353804632183),(1064,1058442681200550027),(1065,136354878374007),(1066,1089977221353717857),(1067,123154966519841),(1068,8965991420966902775942),(1069,34458075451054093767082002),(1070,136355079839911),(1071,105563317608481),(1072,1062978716488294539),(1073,15772483792),(1074,136905037242544),(1075,1044962122311065775),(1076,75263971064079190686351406),(1077,1121523864993988761),(1078,136905506832562),(1079,15772434634),(1081,123314123386405014953541657),(1082,6752197464743073595478),(1083,963850593868234838),(1084,7969714099905478328377),(1085,65289927079803932852248712),(1086,873801142584434822),(1087,837749804301860987),(1088,4243142982560129671199),(1089,864771402066083904),(1090,1008886590141939808),(1091,55616380669045303061651592),(1092,123709890822338),(1093,1040432131049119914),(1095,963875885588340800),(1096,117659958960158),(1097,819735405792378934),(1098,9150548936445525671993),(1099,1040432131183337622),(1100,9150593984536427307062),(1101,968376736504135827),(1102,9150593972441799458873),(1103,1117015867252465760),(1104,105565599522880),(1105,14315123807345938333762),(1106,1117010367815278650),(1107,136353804115998),(1108,136903694672038),(1109,62568368273160669619503134),(1110,136905506881720),(1111,120959232606384),(1112,106115422896282),(1113,103366643826827),(1114,1062978718233223343),(1115,1117025761380720704),(1116,1116998272918937664),(1117,1117015865104982112),(1118,1089988770453708864),(1119,106115490054319),(1120,136905506963634),(1121,1121523315305275545),(1122,1094503917571162290),(1123,549502382632525850),(1124,136905507012824),(1125,8670811988390866698375),(1126,1121524414682021974),(1127,136354475286558),(1128,1008919579114192929),(1130,1117015865105063990),(1131,1094478076094898330),(1132,1035945575462789254),(1133,15704998011),(1134,1044962120432017583),(1135,1040432130981970062),(1136,133604488110110),(1137,1089997560506671187),(1138,128656685785118),(1139,1035933474257379361),(1140,8929061886975671803965),(1141,842269348726947979),(1142,1089976668779077696),(1143,7084207325725359611937),(1144,15503745190),(1145,783706608773414958),(1146,58639802157838136153030790),(1147,927821796849270862),(1148,1089999759597133854),(1149,1008892084880662555),(1150,1117019166458519654),(1151,842269899086766219),(1152,932347939015483531),(1153,9150648010689123573927),(1154,70729761370772379223457818),(1155,103366643867818),(1156,106115422937258),(1157,136351925100664),(1158,14564270256),(1159,12685074598),(1160,1053965469784858720),(1161,544999333096251417),(1162,1058473470009663682),(1163,1117015860943790113),(1164,517946946456313882),(1165,576514083986341917),(1166,1053968769527701568),(1167,8634112134683976319087),(1168,12550873242),(1169,1035941176476033082),(1170,247614305056154502556540813318),(1171,1802419),(1172,58035265461017138835226649),(1173,62569069289981063516536975),(1174,8486466157489234174016),(1175,52896777140706607834300448),(1176,851250702679736352),(1177,752166012715458582),(1178,797207507151290400),(1179,1116998270905163831),(1180,128658296397854),(1181,4543804506497560939118584090755216),(1182,38690090871222504912248857),(1183,116562259992770),(1184,133605830647955),(1185,129207784136843),(1186,8707872122370828664976),(1187,129207784038539),(1188,4722911454162376327200),(1189,15772434602),(1190,8523269561548874842287),(1191,4722659249284775673885),(1192,7600900817820719300686),(1193,7969817686545802666120),(1194,14764908605),(1195,16376488156),(1196,963875879883816993),(1197,71334261223606886234259488),(1198,4353683833214512390169),(1199,4464643520833666670617),(1200,1053955568676618266),(1201,15772237994),(1202,1933532),(1203,16376365249),(1204,1040455772629557383),(1205,70729798237272470224715911),(1206,129757875929289),(1207,1053945129558458506),(1208,9187451442239037259960),(1209,64684246648837509428469798),(1210,74960116115567355575533600),(1211,134155184119995),(1212,38690090871215907775381529),(1213,75264155684705547098636482),(1214,127008761307337),(1215,995414828352340162),(1217,972865490711134344),(1218,1121520016837673154),(1219,129207784554700),(1220,124801751048234),(1221,16712007896),(1223,571983612963129092403693584416),(1224,8265006136764238659631),(1225,16309305527),(1226,1058448728716075162),(1227,12953452704),(1229,123709286916290),(1230,1094477526070509718),(1231,1094477526070542490),(1232,15839494205),(1233,119311374639250),(1234,136905507045596),(1235,70729761343769473827946527),(1236,1099011914909589718),(1237,576514083919601696),(1238,85771571175457),(1239,1053955571093258270),(1241,475421870977296535680889659425),(1242,954873085185982621),(1243,995365892903338016),(1244,1094498968359362743),(1245,1117015866715676750),(1246,614080525880450116220359245856),(1247,436899747295928352),(1248,74962034901235487602073643),(1249,4501275802401184669725),(1251,544971293066723360),(1252,136904701509808),(1253,70729244699792235894931487),(1254,50582501416991),(1255,1013429226861772953),(1256,62868607263499693699891225),(1258,4501501008774590750762),(1259,16443203754),(1260,70376663900239),(1261,4353868498392762802201),(1262,4464643543925894299718),(1263,576527830432210991),(1265,1099011914909311159),(1268,123155504037921),(1269,8634085138372831223839),(1270,4353827965996116664345),(1271,1094503917571096746),(1272,12953297049),(1273,4058720588815631785998),(1277,1053965470992777249),(1280,8966176068551893532811),(1281,1040428282691068039),(1282,4722911471757045268505),(1283,8596714223584733315142),(1284,4722803379867624931353),(1285,16376488115),(1286,136905506881719),(1287,1933497),(1288,1053928081825734689),(1289,8597223194671170576526),(1291,846779546028187787),(1292,106115221397657),(1293,1053955575388168256),(1294,8634116660276856488111),(1296,136905506832571),(1297,8966158069546815512711),(1298,73449401725068868234485894),(1299,8486322025257252274310),(1300,123157181833361),(1301,14832738480),(1302,106114684551321),(1303,9003105580542421590047),(1304,1008911882129981473),(1305,1121530462130856089),(1306,4722911482202070376473),(1307,1035941176878686272),(1308,576527280475299919),(1310,133055269232695),(1311,12953297041),(1312,67706930290402990635401249),(1314,4353827965996116467737),(1315,12953321617),(1317,517962341497954329),(1318,517970587902730319),(1319,8707921672962383143112),(1320,35365286531782856464203842),(1321,1044962121035997319),(1322,7158178969948368552070),(1323,480377258981920638682880475168),(1327,127558450012336),(1328,136905574113496),(1331,127008761372873),(1333,14905419607257471377442),(1334,16309256349),(1337,4722803382616336883729),(1338,123158188490785),(1339,136905506832567),(1341,1044962122311057582),(1342,1008906376451637281),(1344,122408203798455938494070850),(1345,9150449851751937613857),(1346,133055471313042),(1347,1053965471932342368),(1348,869297544366366874),(1349,16376365261),(1353,128656685785135),(1357,73752592536779443454320793),(1359,136905506963643),(1360,103366643761299),(1362,869298093920878737),(1363,106114683740217),(1364,136905037242576),(1366,15839232093),(1367,101167352135815),(1369,396364600662482975),(1370,4353868498392762998809),(1371,576527829895405623),(1372,1121502422369714342),(1373,1099011914909532372),(1374,133605831155925),(1378,9150422813659485626426),(1380,128654538793115),(1381,6936818042712114741386),(1382,1089999766509469807),(1384,4501487484230538059807),(1386,1094498968627724434),(1387,576527830432440399),(1388,544988885588344857),(1389,16711909564),(1391,106115422945440),(1392,136905507012792),(1393,8707800021886508138528),(1395,106115489800225),(1397,74960116007446329566691358),(1398,1053945679448522926),(1399,12282282134),(1400,129757137608891),(1401,16309297309),(1402,316948317427416042752398581785),(1404,4501532538369625972762),(1407,50583038287901),(1408,9150404799260976144438),(1409,544983389170819097),(1410,134155184070813),(1411,833236304170188832),(1412,544998782669152281),(1414,16711909533),(1415,31738066351074600693334050),(1416,7158129430352400441490),(1417,70376865292398),(1418,106115422748825),(1421,134703866249410),(1422,1802445),(1424,58829241442374),(1425,106115489857681),(1427,70376663965806),(1428,16376365241),(1432,63228093284426),(1434,1062978719844114637),(1435,73450951463264434129584322),(1439,1058449279075721355),(1441,1925340),(1442,106113610784913),(1443,1990851),(1444,1925213),(1446,121509458231453),(1448,16712007863),(1450,16711876761),(1454,100617260572822),(1455,96218408689806),(1458,127008761258150),(1459,106115422830746),(1464,16309387452),(1465,12550750362),(1466,15772360905),(1468,133606435250363),(1470,1090000316400255177),(1471,1094477526137757862),(1472,968374537145409671),(1473,1121515618656944322),(1476,1121515617918664857),(1477,16711999704),(1478,16711876809),(1481,16376365243),(1482,16711909563),(1483,842273746773524627),(1487,102816619405466),(1490,106115422896298),(1491,1058473470882119874),(1493,113811668074550),(1495,102816686727318),(1496,129207180558530),(1498,1094477525197996179),(1499,134156190974157),(1501,16309256380),(1504,63228093325386),(1505,6604483882421463040082),(1509,134703127953568),(1510,120959232606368),(1511,71032952214041143761485966),(1512,102815746990234),(1514,1121524412534538294),(1518,8633913992245169733770),(1519,71031845175179849388621963),(1520,96218677125262),(1521,1058449279075868826),(1523,16376365213),(1524,8670911078028834889870),(1525,69823804902845401987997718),(1527,873796744135131270),(1529,102816082509963),(1530,1040432681274695830),(1531,4722659249284238778385),(1533,1040455773166624934),(1535,8634112124787297796143),(1536,1099001468609331356),(1538,15772123315),(1539,15101075609),(1540,977397681063739568),(1543,36876480744838482845556778),(1546,316945899096179481974566813727),(1547,113259361722383),(1548,396364601467789343),(1549,1008923974476701785),(1551,554660008826812758685718421535),(1553,8929021365024385925136),(1554,7158183480145401471146),(1555,16242262139),(1556,824256600088977543),(1557,4722803382616336891921),(1559,8523413693231168536710),(1560,1094503917571063974),(1561,8486466149785069477952),(1562,12550873258),(1564,121510397894802),(1565,9003105604190109843602),(1567,1044958822836748464),(1569,819740900598718518),(1570,15772483760),(1571,8707800018038217441312),(1572,517962341498150943),(1574,136905507045564),(1575,247614305056168015007240699910),(1576,869298094726267040),(1577,1058470170803527855),(1578,1040445325188653191),(1579,1040455770549117063),(1580,788210208870621214),(1582,129755392737456),(1583,1062964424447901884),(1585,16443203723),(1586,963872035351486494),(1587,932325396946477086),(1588,1053944579198673062),(1589,65289410570967669760229521),(1590,106115422945456),(1592,8597223194668955984042),(1593,16712040635),(1594,1121520017039106242),(1595,1053945129558458539),(1596,16376488124),(1597,12953510064),(1599,1117015867252736089),(1601,53331817357341),(1602,134702523932838),(1603,8929233021562488823895),(1604,96768768655499),(1607,8117414157133615890576),(1609,103366643630227),(1610,576514084523204637),(1611,9150548930944343949422),(1612,4501298320399858393117),(1613,7969822190145430036616),(1614,576527830432440367),(1615,75263159416379038799962248),(1616,995414828620726448),(1617,74961998034774437586477204),(1618,96768768458791),(1623,1040432130981437511),(1624,869283245211238416),(1627,136905574113464),(1629,828762947891437703),(1631,1089919494173999126),(1633,8265105178570498179094),(1635,106115422937263),(1636,4501501009324950544426),(1637,85772310077578),(1639,12953510063),(1640,941366132379713688),(1641,130302598029450),(1642,62871780364736984255660168),(1643,932333644021956752),(1645,8633923006042299809963),(1646,1053948428227633326),(1647,129207381795003),(1648,968375087236792473),(1652,8670843516337842946223),(1653,96218677125259),(1654,102816619511962),(1655,8670811983992216232071),(1656,869298093920854161),(1657,1094477526137757831),(1658,842274297670328455),(1660,136901748514982),(1661,544998782669103126),(1662,134156056494257),(1664,136904701575352),(1666,102816686727334),(1667,1121523863114940586),(1668,102816686727303),(1669,842274297670353043),(1670,828762948696760467),(1672,1040432681274720431),(1674,4722911471757045719072),(1676,136904701567127),(1677,12550815898),(1682,481935742965604383),(1683,2040001),(1684,134156257861819),(1685,96768767647783),(1688,963870386016215063),(1689,517946396499173398),(1691,73148276912643758413807648),(1694,963872585039691799),(1695,10469466139),(1698,3947868970543292342289),(1700,127557241798801),(1701,13087752347),(1702,4058639521273291857951),(1706,4722659249834464370713),(1708,968380582781444234),(1710,1099011913835569335),(1717,26598987721399481596559367),(1719,1040455772629491847),(1724,83020846137431),(1725,770182610449481754),(1728,70729798237268071574225031),(1729,9187573030082053603485),(1732,129206509478058),(1733,136905507004600),(1737,1040456322452422823),(1739,133605428469948),(1742,12953444512),(1744,129757875871889),(1745,12953477295),(1746,544971292731113504),(1747,8523413689380864647334),(1749,963823652343128097),(1750,64685131984468859614314543),(1751,112434824135643816642019384),(1755,1008923976020402319),(1756,127007083331729),(1758,932341891634348167),(1759,64877025058838),(1762,11677851755),(1767,129205167055002),(1768,391843957598208031),(1769,481938491744444445),(1770,15772385468),(1771,932341341542989959),(1772,463042773885921388901270216726),(1775,126457662529583),(1780,75264635291046463315312792),(1809,130305953226799),(1810,9150638973249540505710),(1822,9150404794861318774800),(1824,70376462598231),(1839,102816619372694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082973 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba17bc20514ad 0x10d400e45838302 0x13cc3168aba803b 0x14cc2818505166e) (w 0x18ce19387b28c2f 0x186c28d8bb71309 0x193e27284de8c9b 0x172613e8d0d0b91)) (q (w 0xa4e14982850ba5 0x31c23aac4210b61 0xfc05e47718b56 0xfa464947b9811e) (w 0x97450b87b910ee 0x2a943da84c102f6 0xc4c391487182f6 0xc343da8141111b))) (q (q (w 0x20fc01d487190e2 0xc34591483f8036 0x10bc3f8895911a7 0x9740bd883f10e2) (w 0x21c60c38740907f 0x5ec43888d30f69 0x6a41fc83f0e0a 0x5ec10f883f0fe6)) (q (w 0x1c140be8740907f 0x97c391833d05ae 0x5ec00d803b078e 0xb5e0bd8a4682fb) (w 0xf1e16b88710f69 0x40405f81670359 0xa0c1f48aed007e 0x1c21789210516)))) (q (q (q (w 0x5f441f817b0f92 0x1ed426083c70e0a 0x5043da410185ae 0x1645e8414185ae) (w 0x6b2260c06d0176 0x2f41f5804309ea 0x130404f44f58176 0x1c27a850507d2)) (q (w 0xfac4e744c18f92 0xfc01480bf026e 0x10bc2d884f50982 0x4040a08723000e) (w 0x5ec3e483c70e0a 0x4c2080c17d107e 0x2a401481790a36 0x59c49043c7807e))) (q (q (w 0x1c44e781ad1936 0xfc1e380b702cf 0x59a1e3c0eb0626 0xf1c1f4816f015a) (w 0x1d040c3870501d6 0xb5c3da817b0f92 0x10bc0be81010626 0x2b46d587f0815b)) (q (w 0x1c8a056c2d70f6a 0x1ed2056c0ad0282 0x1b943a0818b13e2 0x5fc3a04101815a) (w 0x2b437281010e46 0x1c140c287408203 0x2b605686e50202 0xeb2080c0290261))))) (q (q (q (q (w 0x45428a41418062 0x13ac25a872282cf 0x12443b4417d89ca 0xd5c31f80ad0a2a) (w 0x1fc43c58a3d109e 0xec42787f102fa 0x23320bec78b147a 0x132438242d78c06)) (q (w 0xcbc15d82bf0c3a 0x18fc056817d05ae 0x2b820bec78b109e 0x28f40be87b505be) (w 0x213c466884f0f16 0x133a0bec78b0c06 0x117c60442d7800e 0x27241f28a210ed2))) (q (q (w 0x213c1ab87c910ca 0x92401d878b147a 0xeb6324817d82fa 0x25741318cdb1749) (w 0x5f43c587050586 0x1d0401d83110ff6 0xfa606d8446878f 0xfae13b85630aa1)) (q (w 0x246a22fc17d164d 0x6c456f44b5815a 0x117e22f87f88983 0x18d227ac1d91bad) (w 0x36922a8c31513ae 0x8144a54603815a 0x180e301878a8ed3 0x1fe43fa87a1181d)))) (q (q (q (w 0x146241fc4270fee 0x2b43f88c1b0ca6 0x21c666487e28ca7 0x7d43b484270fee) (w 0x283c2c587c9184a 0x2336188825b066e 0x234e444856714bd 0x233414789770ca6)) (q (w 0xcdc15d87c9095e 0x1452329c31104b6 0x139446987f11836 0x16643f1828f12ee) (w 0x283c2c5883f0ca6 0xc4419b8c2503ea 0x1ed412d84af895e 0x5f405687c90c06))) (q (q (w 0x180e01d87690fee 0x1f24469828f12ed 0x21c4188825b066e 0x7d43b484270fee) (w 0xc4412d87c9184a 0x303c3fa46538b16 0x283c0fa858b0ca6 0xc443f88337184a)) (q (w 0x190408a864b04b6 0x109c3fb87f90f92 0x12ba329c03b0ed2 0x1fdc0be80ad0f92) (w 0x180c124803b0ed2 0x21741fe44af8ca6 0xa762d2829c87fb 0x101c18a823f1849)))))) (q (q (q (q (q (w 0xa742d885950796 0x369c1fe85570ace 0xec48087690f92 0x194c30182490c0e) (w 0x13cc2b38c3e853b 0x7bc587483f9112 0xa7456b87e290bb 0x1da421387f702fa)) (q (w 0x317214ec6530076 0xc040fa85750b16 0x1e84296832b14ae 0x1ed444a829d0fea) (w 0x194c3018249095e 0x1fe405687c90c0e 0xec3b484270fee 0x15d42c58c72853b))) (q (q (w 0x2e2430f44af83ea 0x12bc2f545758e0a 0x169c2ba44af8076 0x31cc15d82bf0b2a) (w 0x12bc124832f0bda 0xec3fa87a10a5a 0x1fdc3c580ad0f92 0x12be69387b5022a)) (q (w 0x146c1ce8467099d 0x17b430c8a6105c2 0x12bc2b2855709e2 0x109c14e87fb1a4e) (w 0xa7601d87f90ed2 0x1542257c2050bd5 0x14e4278c2050b1e 0x100214ec03b053a)))) (q (q (q (w 0x2b8c62f81df04c2 0x2b43e485ed112a 0x18e423587b5022a 0xec18a858f0c6a) (w 0x30aa296c539053a 0x24fc3f887e30c96 0x139405687c90a4e 0x15d600381b28a4f)) (q (w 0x58c293896d1112 0xa2412f8d1b0dca 0x283c19c846b18da 0xc445788d290ff6) (w 0xec2c7852d1a4e 0x14dc29c829d0f92 0x14b616186a08a4f 0x36b2301c2c1138d))) (q (q (w 0x181e14e877302fa 0x1fdc303841b0bdd 0xa743b983ad0b36 0xec25a888c875b) (w 0x181c20f87f10812 0xeb63fc8623075a 0x1dcc3f185a108bd 0x31dc61a44b5853a)) (q (w 0xa7453d460798da 0x117c2cf87f50a4e 0x2b8a22fc29d0ee6 0x166c5894619815a) (w 0x1dcc3fc858f0fee 0x1ed444a86190ff6 0x117c2b283ad053a 0x16c42c786068c3f))))) (q (q (q (q (w 0x181e1d6829d0076 0x181c2d385f11a51 0x187e22f803b0c3e 0x293c3fb84271939) (w 0x1dcc0be86070b4e 0x159c25a8527053a 0x1862213c61f08be 0x109c3da88950b2a)) (q (w 0x159c2b2861f06ca 0xeb622f83ad0f92 0xeb43fa859f04a1 0x5f614e877302fa) (w 0x30d4490858f1591 0x88c40f4251941e 0x9243728741078e 0x1a7c1288c6d0982))) (q (q (w 0x1904293829d0ee6 0x1fec32587f10622 0x5f408a803b1a4e 0x174c2918c3882fb) (w 0x9dc2f3822392ee 0x9dc61d429d8622 0x189c66443ad8a46 0xeb431b43c78b32)) (q (w 0xec0be85e7084f 0xfa201dc03b062a 0x167c41d417d88c2 0x309c476890487d3) (w 0x1e24236879288bf 0x188c3df446d8f2a 0xedc2cc83f4896b 0x149e49284728983)))) (q (q (q (w 0x104620884131145 0xcb2209c181129d 0x1a344dc46078316 0x8145bf81d70a4a) (w 0x229c32446198406 0x18c3db461f822a 0x1b4416186f080c7 0x1b4625089ec8ca7)) (q (w 0x1c3440c8b891a01 0x1f7415d82bf0582 0xf1410385888ee7 0x1fde3b9832e8f17) (w 0x1dea41dc05100e9 0x4d2438c5371296 0x684635488d8082 0x18f428882c6912b))) (q (q (w 0x142c311804f043e 0x14745be42c7984e 0x14143ee8c271112 0x23364eb86368a23) (w 0x144661385111685 0x33a243ac10910e9 0x23b63ee88d3862a 0x114c482c4010bdd)) (q (w 0x144416388029237 0x13c461342c7808a 0x72a163c2c7009e 0x144440180070326) (w 0x66c6114193858e 0x20b425a41cb833a 0x23b40e5870d0a9a 0x200c163817b0326))))))) (q (q (q (q (q (q (w 0x13e613804f0a22 0xa8a0c9c31118a1 0xa0c19b41cb857e 0x4cc1d4897e858f) (w 0x2ac09943a9825e 0x188c02740ab826a 0x12d62bf8406809f 0x3282288c1ab017d)) (q (w 0x163c287454d9036 0x15fe357891f0b2e 0x18a311c9df0089 0x217c3838743030e) (w 0x20b62fe805480c7 0x20b4476c04f06b9 0x25660278648923f 0x1ed24bfc82d0c91))) (q (q (w 0x26163df89819096 0x1572129c3dd04a5 0x186a1eecc2f091a 0x1202224ca850892) (w 0x44a05ac17b016a 0x2666003898d8a0e 0x524d8c2050b09 0x337410480d507de)) (q (w 0x331c0f08909061a 0x9bc55c82b3155e 0xdec36041e185b2 0x22cc06a888511e6) (w 0x9bc55782b303c2 0x7861688cc7061a 0x2d7216cc50702d5 0x18ac3d1437b84e6)))) (q (q (q (w 0x1d0c467844091e7 0x19040de85789213 0x15e602284410c96 0x24242bc82cf0f45) (w 0x31ec693824904be 0x10e426342cf808a 0x333c0f082ce898f 0x154c48a84d6859f)) (q (w 0x14dc1588641038a 0x179c14485f10882 0x31e4124825f092a 0x11418d8c7b0706) (w 0x78466784b305a2 0x291c4f442cf859e 0x192c3d1444182f6 0x26ea0dec1bd1382))) (q (q (w 0xa3c06e44959a4e 0x9f44f189b915aa 0xb542a98ae08967 0x154e16a8d8a89af) (w 0xac4243852514ed 0x98c42483570566 0x2f5457043578576 0x25322bcc3ef129a)) (q (w 0x1142bc87970fc2 0x77a2bcc2490496 0x1ba465b89c90bc2 0x20344a680450d0e) (w 0x216c3e885e18f1e 0xb3419183570af2 0x17dc13586810d0a 0x181441685fd0c02))))) (q (q (q (q (w 0x92408d846f0c7e 0x202a166c1ed0576 0x92442d87d10bc2 0xc8c19281ed0576) (w 0x24344cd84ce86af 0x32dc68089c908d2 0x46c23783ef08d3 0x11a2267c2bb0492)) (q (w 0x52411744698f0e 0x1a0c13486250c92 0x20343ae8671008a 0x9241ab84cf0f2e) (w 0xb340f682bb037e 0xc8c19282bf0592 0x1d74234879684d3 0xafc134824b008a))) (q (q (w 0x92408d846f0592 0x35408b42698576 0x1b9c32586f0822f 0x1ae428f8b42859b) (w 0x35143f58323859e 0x96c12f80450dc6 0x1cfc3cf8c7b0492 0xaca192c2cf0a0a)) (q (w 0x9bc168830d022e 0xc940f085050f8a 0xcc018899c822f 0xae01583ba8067) (w 0x54355834d1371 0xa2c46b41e181aa 0x1efa192c27d0566 0x1ef43dd87b503ee)))) (q (q (q (w 0x20620fbc04f0746 0x252440b42bd857a 0x1aac511842686af 0xa3c4f185230d1a) (w 0xaca1ddcc27034e 0x210c57683bb0c32 0x7821ddc315184e 0x18a43de41a7834e)) (q (w 0x85c42e41e18f32 0x1032213c32b065e 0xeec46d440d89ca 0x1ce40bf86dc8777) (w 0x27ea0bfc9ad0e36 0x2eea234c50b0c4e 0x236c613831709f6 0x11a434d87bd1422))) (q (q (w 0x96c10744698c4e 0x2e9419d82fb00ba 0x236c0bd84690622 0x133e42a811488d3) (w 0x8822bcc2cf0229 0x349c08a42219a4e 0x186616c89a88bc3 0x16f224ac4950229)) (q (w 0x441e945bd85a6 0x18a62d08d4c87a7 0x26422bfc00d0afd 0xfbc29445798af2) (w 0x1a1628289988a53 0x2172343c34d12e1 0x62411446e98a7a 0x11b6027846c8453)))))) (q (q (q (q (q (w 0x1072115c6410455 0x684088441d822a 0xc8408a832c8223 0x2176102824290ab) (w 0x25ea2bfc0110afd 0x1b84307490987de 0x1b86321863d08ee 0x2436321863d1279)) (q (w 0xcac49ec6270f79 0x88e18882229293 0x236c613846f0bce 0x309c2e688c0929b) (w 0x1e5a2e6c49103fe 0x10cc1dd874d1832 0xf9c62645cd8b9a 0x15a418a83650c6e))) (q (q (w 0x5f417d43e78bbe 0x236c2ef846f0c6e 0x236c2e68315184e 0x15a443681fe8ad3) (w 0x151c1b94569984e 0x1734065847a8b9b 0x1a046d7826d0002 0x197432a869d0d92)) (q (w 0xcbc0f283090386 0x40c3378dd10656 0x79437040018582 0xcac197849d0612) (w 0x18f46e882a70002 0x608182c10c86 0xcbc10b81e50d11 0x127608182a70656)))) (q (q (q (w 0x16dc321863d0002 0x236c1738469184e 0x24f41dd876f0582 0x1d841be8569129a) (w 0x1272000c6271012 0xb9c23486430c7a 0x253449e82c111b6 0xeec3b7837d0ad2)) (q (w 0x127631388090ec2 0x13b41d8843b09b9 0x1b843418a8104da 0xc240f286710386) (w 0x3744153832b065e 0x1f5c000849d027e 0x18f431387611012 0x11a461385b70c86))) (q (q (w 0x24f416088db05ce 0xdf40818569129a 0x1ba2000c3bb0ede 0x1a342ed854306aa) (w 0x176432e85d10d92 0x190c308860f03de 0x11a41978c270b6e 0x18f419583090c7a)) (q (w 0x190c31e860b08d2 0xe5418486e886ab 0xe56306832b065e 0x175c2ec868d0a86) (w 0x11a4321863d0ba6 0x9b21d8c355184e 0x79415386cf01f6 0x1b0c36286810ce2))))) (q (q (q (q (w 0xe542a084590bb6 0x150c195832f0612 0x309c2db86430c7a 0xb9c1dd876f08d2) (w 0x2b2a0f2c35511b6 0x7140e680451912 0x7bc32b86cf06ab 0xc0418482490a7a)) (q (w 0x18f4195832f0c1a 0x55c23485b70c86 0x111446d82e70ede 0x17442ec854b0762) (w 0x401d81e50d1a 0x1dbc07d8c270776 0x9241aa40fb8776 0xa9c195832f0602))) (q (q (w 0x11140f2854b01f6 0x18f446d876f0762 0x401d84690c86 0x3ee0ab8c270776) (w 0x6fc0dd86cf0ea1 0x1dba07dc3bb01f6 0xdf20abc3bb0582 0x1caa07dc15701f6)) (q (w 0x2eec61341578c4e 0x3ec0ab88db062e 0x309c000803b05b2 0x179c4bb40fb8776) (w 0x236c49e850702d6 0xeec000803b184e 0xc444a440fb81f6 0xaec46d863d0602)))) (q (q (q (w 0xa8427f8c0082af 0x2b845c184b702ae 0xd3c34683e71192 0x236c0ff88c10bbe) (w 0xec221846901f6 0x661383bb0002 0x11466e807f0bc9 0x1d2463d824904b6)) (q (w 0x142c65881170646 0x10e435340fb859e 0xac4393804482af 0x31ec49388bf0492) (w 0x147c32082d10636 0x388c022416b859e 0x9f446d41bb8c92 0xc6c5dd41e58776))) (q (q (w 0xc26167851f03df 0xb4418d88bf0c45 0xc2461383c3022e 0xb3c0b585030646) (w 0x1f466786d682d7 0x6c407d816b0112 0x349c35c82cf022e 0x1d1c300874081f7)) (q (w 0x1dc4038706822f 0x233c502874c82d7 0x13ac0fc81b18e86 0x1d0c03b87430e22) (w 0x8aa167c5030dea 0x1572168c645027e 0x96c516430983ae 0xd5616c8b428647)))))))) (q (q (q (q (q (q (q (w 0x1cac4f584eb05a1 0x179c31b831f0636 0xc8c22043958b32 0xd541ca8a868647) (w 0x141c47082d90a06 0x5ec19188d0872b 0x22b468889bc8647 0xc6c145847d0f66)) (q (w 0x249c31b85d30602 0x190416c83230bce 0x1141ca853b0a06 0xc8e1aa85071526) (w 0x5540a8805302f1 0x1bec16487ac80a7 0x4cc0d5804682a3 0xc5c25c4047826a))) (q (q (w 0x111414085d68357 0xd5602b81548503 0xe56005800f0131 0xec60bd817514e9) (w 0x20aa1ddc9170f81 0x71a0a9c79f02a6 0xf9e10588a11aaa 0x17aa222c107110d)) (q (w 0x21ea22cc5b10afa 0xbac2894469904e 0x259a175c2d9124e 0x170a24ec5e705b2) (w 0x18dc2e9828b0522 0x4d226ec2d9124e 0x28a209ac47d0912 0x121409c453d8a06)))) (q (q (q (w 0x122409b4541825e 0xa5414385d308fa 0x6dc26e45418a82 0x179c24e85030a7a) (w 0xa3c145861289bb 0x8c122453d84ee 0x1504011c3a5004a 0x140c0db84dd000e)) (q (w 0x8c0984541893a 0xa342e9847d0912 0x1c2a0828f0506 0x127428181b709ba) (w 0x10c54583648047 0x174c1458291026a 0xb6449386370886 0x8e2f384290046))) (q (q (w 0x192408a832b1171 0xf9c18084a3022a 0x18dc18a8301022a 0x29d419182d90bce) (w 0x8c1678503093a 0x8e16c8a6d05d6 0x2ca2029c05302e5 0x12241598135851e)) (q (w 0xb3e16c802304e6 0xb3c16cc5e70ba5 0x91a011c02304e6 0x27c410642cf9256) (w 0x8f46c942eb93d2 0xf9e0cd85188647 0x52221c4e512ad 0x11f616985bd107a))))) (q (q (q (q (w 0x12263c881030e8d 0xea24ec6431569 0x2d5200dc01b01f6 0x65437344dd8996) (w 0x6560cb87250f6e 0x177c30c853311b5 0x124464a4197809e 0x13745a6871916aa)) (q (w 0x1e8c07e8229038e 0x1e9c1b7879f0a0a 0x190c322863d032e 0x13c3ce80230036) (w 0x1e640ca89be832f 0x1e8c2a68d2704ba 0x132c26482d7169a 0x13945aa849108ce))) (q (q (w 0x656027879d0046 0x37a416a849d0415 0x177c011801b0f46 0x6560ca81c7009e) (w 0x65428d8a071191 0x1e9c29586430c8a 0x177c30c88db0a66 0x6563158197009e)) (q (w 0x6544d2858f11b5 0x65e4858195809e 0xb5e37a82c90e99 0x116a233c2730e19) (w 0x8640af438f871e 0x1a5c334865d01c2 0xc5c0c840e186b2 0x33a41be415f8622)))) (q (q (q (w 0x192210cc73d02be 0x24c4d7445b9122 0x4c4034881b017a 0x3540d588f5106a) (w 0x285c005814b01ca 0x6ae39e831719d2 0x1a428288e50c91 0x52c08a800f087a)) (q (w 0x5ec55281910972 0x30ba21ec00b0e7a 0x7d432f42818502 0x23e42828c250e7e) (w 0x1d1c3a4873d153e 0xcec031449d8d1a 0x86424e80c889bb 0x5ec552811500c6))) (q (q (w 0x1372064c93902be 0x309c47f86ad087a 0x5ec0648a030972 0x32612e815f0e7a) (w 0x1cd403481c50395 0x98c137827719de 0x52c17c86ad0e72 0x33a45f18b3f04b2)) (q (w 0x1cf410f80c9108a 0x1a60af86f505ce 0x57c0348aa50321 0xc3419d406982f6) (w 0x116a0afc2590193 0xdf428188ff08fa 0x33a4472815f022a 0x29d428283150e7a)))))) (q (q (q (q (q (w 0x9740bd806902be 0x6ac6ac81188397 0x10c44a89530f72 0x13f45a6854d03be) (w 0x3ac0af81150e7a 0x1ab40ef87b882bf 0x57c58288350be2 0x285c39e80eb04ba)) (q (w 0x5ec03481cb0626 0x57e1398d1080d3 0x22220d5caff0e6d 0x26b419641cb8e7a) (w 0x179c31a83010c82 0x92412e825b146e 0x261c29b850108a6 0x377c29d80450b1e))) (q (q (w 0x141427b84f309f6 0x1ef41ab87928433 0x10f610c864886af 0x4e414380e7029d) (w 0x2f441d80be88b7 0x12e62cc872a893b 0x4544168b7d135d 0x140606a814e89bb)) (q (w 0x13744c1831504ee 0x147c28e84fb0a0a 0x72c28187410a36 0x31640f48e4084ef) (w 0x1942e980b70e96 0xa1c073815d088e 0x1d0409c80df052a 0x92424e40658e22)))) (q (q (q (w 0xc1403282bb0652 0x1ce413b87370286 0x1414388873f0396 0x13cc27d84e50a06) (w 0x146c28f851d09ee 0x2a424e4065822a 0x147c28e84f709f6 0x34fc49087188153)) (q (w 0x1caa0aec13b027e 0x1394390824d0c2a 0x97404f41e982ba 0xb4c0148119001e) (w 0x147c28185051306 0x147405480bf0a36 0xb4c08c40a98a3e 0x1d4004800f1306))) (q (q (w 0x13ec28180a9016e 0x146c28f851d09ee 0x2f412e81ba8153 0x6ee00d882d022a) (w 0x7141248e230469 0x22c15880bf008a 0xa400a811900a2 0x174c02781bb00f2)) (q (w 0x39c22d8635088e 0x4dc1488295050e 0x14141ad80a90272 0x147427984fb0a06) (w 0x2fa028c51b0a3e 0x4403a809f047a 0xa408c88890562 0x4e409b828701ce))))) (q (q (q (q (w 0x13dc27d85030a0a 0x2a628d851f0a3a 0x22240f485830f61 0x19408a84fb0a0a) (w 0x92402880a90576 0x147427b84fb093a 0x4444440658a3e 0x14403280b700ea)) (q (w 0x147c28e84f709f6 0x9344c387d880a3 0x4fc1a787c500cb 0x1bac2c686d88153) (w 0x1b9430086050d66 0x24b440e87c0816f 0x14ac2af82190f76 0x261c5d38617097e))) (q (q (w 0x14143d989cb16fa 0x13dc27984e50a06 0x6ee44484fb0a3a 0x116c14a8c79134d) (w 0xaec18083050272 0x2a40dd8583065a 0x147c27b84e50a0a 0x13ec0bf81150a36)) (q (w 0x1caa0f4c0510492 0xa5438c8c791a4a 0xaec180813908b6 0x1c8438d832f065a) (w 0x147c272850503d2 0x13ec0bf81150a36 0x1cda0f4c0510492 0x1ce4388811517ee)))) (q (q (q (w 0x4e4148845a847b 0xa2c141850084ef 0x1b5411e82771306 0x147c27d824903d2) (w 0x136a0f4c0510a36 0x3bc28082630556 0x9dc63282bb1306 0x45413b82bb1262)) (q (w 0x21e211ec73902fe 0xc140ac832b01be 0x1ce411e87370286 0x147c27285030e22) (w 0x1440bf81150a36 0x1d7408c40df89f6 0x86471180450856 0x174c027882d0c92))) (q (q (w 0xa1c0738635088e 0x4e409b8291052a 0x146c28f84f30a0a 0x140c00d81e9022a) (w 0x1e0c4a78780826f 0x714156866f0e2e 0xa6a0a1c2bb022a 0x1ec40dd41598d1e)) (q (w 0x50c122804502b2 0x4dc15d828d0262 0x146c28f85030036 0x13ec028817f022a) (w 0x248206fc0df03d2 0x80c13b89831996 0x37c13b82510486 0x13ec28d851f03d2))))))) (q (q (q (q (q (q (w 0x9dc15582fe81bf 0x13c416843c826f 0xa5414385d31a22 0x111c04d81150272) (w 0x15c02c81370036 0x260c01481190132 0x14428280df072a 0x13ec279851f0a36)) (q (w 0xa408c82d30a06 0x14406f83951306 0x146c28f85030a0a 0x1ce44a7873680a3) (w 0xe9202cc1150e22 0x26e15d832f0492 0x1c6206fcba7134d 0x222209bc13f1a7e))) (q (q (w 0x1c7c44441438f62 0x1e74444415989f6 0x7a41d580de83d3 0x1394282879d0e6e) (w 0x37e02884f309f6 0x218c1248bf70e55 0x1bba0f4c24d0b66 0x1bb421c82190c2e)) (q (w 0x139412684df1056 0x2dc27d8d3f0c56 0x1474272850303d2 0xd6c27d8d3f022a) (w 0x2de02880430756 0x1c8437188330b65 0x147427d8505016e 0x14402183ab022a)))) (q (q (q (w 0x2de06f85030036 0x139428280a91111 0x2a60ac81cb09ee 0x1f141a78d3f00c9) (w 0x13dc27285051112 0x19606f80b709f6 0x1ec405bc1bb0e71 0x6040ac406580ca)) (q (w 0x5fc02181cb0286 0x26c09940df89f6 0x5418a80e701aa 0x19408a851b0a3e) (w 0x104021835b01be 0xea204dc0510152 0xa1c13782830232 0x26c0078315029e))) (q (q (w 0x147c27b84fb0a06 0x2a4020835b00ca 0x2a41ad80b700a2 0x10cc0d54041980e) (w 0x128465f85d30446 0xb7c141828f0e9a 0x1c4437a831b0672 0x3ec266803b09ca)) (q (w 0x13841b48c4e80a3 0x1c342508ab306e2 0x1fb440587630f2a 0xec272864f0872) (w 0x147c020805101f6 0x13c282850309f6 0x194463881880cb 0x3ec01d84e5009e))))) (q (q (q (q (w 0xc6c19c815d05be 0x147c281804100a2 0x1d1457a406589f6 0x18f4322862b038e) (w 0x174c11184330c9e 0x14401d815d00ca 0xa3c14184fb0082 0xc6c19c82df109e)) (q (w 0x14607d85030a3e 0xcb2032c4331605 0x253c47481dd04d2 0x1efc386872d0f56) (w 0x86426f843b0872 0x6c09b882d0c92 0x64408a84e50a06 0x13c27d804100a2))) (q (q (w 0x229469288168137 0x1072054c01b0bee 0x1d7c21340b7927a 0x18441b78c3306d2) (w 0x454250860b08f2 0x179c5be888881ab 0x14142c78c790a1e 0x37e18a856f0a3a)) (q (w 0x4fc0a1c4b90e41 0x2394566843909be 0x53e027803b123e 0x2bb41e188970879) (w 0x53c13782650a02 0x13942818505009e 0x13ec02881150a36 0xeb206fc0df062a)))) (q (q (q (w 0x140c18a80df0bce 0x164054833281bf 0x64408a84e50c92 0x225c0228a9311b6) (w 0x34414b82bb05ca 0x1a342e9844701ae 0x2da054c5e71576 0x2de2518115065e)) (q (w 0x9cc05b89751435 0x12fc41f82490152 0x1440c881150a0a 0x37c21484fb0082) (w 0x140c2f38abb0d1a 0x18c44b640a989e6 0x2aec28e868d0152 0x10a444484f30a06))) (q (q (w 0x3540e340a98bce 0x13342518649032e 0x212400d8191022a 0x65c38981c6816f) (w 0x37415d805906ba 0x9cc2e98433088e 0x179c00d8191022a 0x34405b815281a3)) (q (w 0x148205bc1151092 0x185c10c80b70b1e 0x14142f384290152 0x146c27984fb0a06) (w 0x2a606f80510082 0x1ddc15d809b00b1 0x10402881910a36 0x2de05480df09f6)))))) (q (q (q (q (q (w 0x26e05480df0135 0x1ce43a682c900b1 0x2dc04d81910dea 0x13ec020805101be) (w 0x2abc06080148083 0x84c243826310b6 0x270c0cf832d03ba 0x20343f0872f060a)) (q (w 0x4dc08a84a302a2 0xb1415f82bb0322 0x216a028c2c9032e 0x1494060886d1016) (w 0x98c55782b10226 0xcb40ee8213090e 0x16618289c3033e 0x1eac04dcc751159))) (q (q (w 0x1cb2054c0410f3a 0x2a402c871f0136 0x64409b81150082 0xb240cb82c5057e) (w 0x16615d850300a2 0x1043ca87870135 0xaec15f805100b2 0x104c3d640518a06)) (q (w 0xa842ec86770e5e 0xcac18088e90c6e 0x6c08a804100a2 0x1fba028c1910a06) (w 0x11ec24883f10442 0x10e44258cfb09c6 0x16dc02785fd0a0a 0x13c04dc64900b3)))) (q (q (q (w 0x45402885b70bfa 0x4dc281801b01ee 0x3dc2fe809a80a3 0x243a04dc5030036) (w 0xa84054c56309ae 0x223c3dd87c1016f 0x286a068c6010bee 0x1efc06886491686)) (q (w 0x141402888a10136 0x454281801b0082 0x2d0c3854051826e 0x346381809b8b32) (w 0xa8405486010e11 0x17dc302870f0df2 0x71c00d80d106ba 0x20b404d835c81a3))) (q (q (w 0x14438181c701a2 0x140c00d80410a0a 0x14ec688878880a3 0x14143f68b430bd2) (w 0x1e4a068c041124e 0x205429d85e91a22 0xa3c06885990b1e 0x1764281801b124e)) (q (w 0x141471180450c6e 0x1eca068c0410c72 0x1ea206ac721060a 0x3443cf85990b1e) (w 0x192402086390a0a 0x6c416804f022a 0x247c00d40d18a06 0x2d0c29d40df8a06))))) (q (q (q (q (w 0xc9c2648d00829f 0x92411780450eba 0x104c0a7832d0576 0x10428287210302) (w 0x4246174151826e 0x6043c981d7131e 0x14e4566872b1232 0xc0408a814f1686)) (q (w 0x5442d08599008a 0x45428180410a0a 0x3441808051026e 0x2d0c3d440d181be) (w 0x37c068879f0b32 0x117a068c0410a0a 0x10428280d11686 0x34609b85030036))) (q (q (w 0x17dc30281d3102d 0x37e324801b114a 0x6b20a8c4250359 0x305c06f4153885e) (w 0x37e46d81151526 0x18cc16085990f25 0x19240d18a1b0656 0x37c0228d11109e)) (q (w 0x1a1c2a1815302fe 0x1a34180828b139e 0xad431b84290ba6 0x165446d89270bce) (w 0x140c02085050b1e 0x3442db8051022a 0x229a028c04112ca 0x239205bc891016e)))) (q (q (q (w 0x10428280d19686 0x2dc08b40df80a2 0x3f41ae40b78e66 0x140c0208051016e) (w 0x13342c9405181be 0x6c21c80fb180e 0x113a06fc2670a06 0x10405b80df0a56)) (q (w 0x1cdc3a585030036 0xed206fc0fb0e6a 0x6c21c8041016e 0x37c3668c070a06) (w 0x140c00d85050e96 0x1040f7805101f6 0x1040f740b780a2 0xb0c3f740df80a2))) (q (q (w 0x1e243818d271102 0x6c282879f0fda 0x2dc02880fb0a06 0x2a9c48c411781be) (w 0x301c02841599a66 0x5fe248851282bb 0x99c28184c70035 0x13c4718ad08303)) (q (w 0x20c04389248323 0xfe41c984ed093e 0x1cb41db8d2508f2 0x604386880b0ec6) (w 0x20b402780b706de 0x3ec266801b01be 0x45c2cc850300a2 0xedc314418182ba))))))))) (q (q (q (q (q (q (q (q (w 0x241b38bdd008a 0x6440168c2f0aba 0x2dc00d85050302 0x14e40ae81170a06) (w 0xdbc407402d81be 0x99c21c859308f6 0x6c416802d102a 0x140c02880fb099a)) (q (w 0x37c29c815d022e 0x140c00d850508da 0x2dc09b805101f6 0x144c580402d81be) (w 0x1e5421c84770922 0x25542f44181905a 0xc6c6ea41919232 0xb60288041005a))) (q (q (w 0x33ec425817f0f59 0x10401686fb0f56 0x3ec26680df0036 0xb60ae850300a2) (w 0x1eb43d485ed0c99 0xe4c15d82c3076e 0x1c643c08439054e 0x2dc3ce86fb0f56)) (q (w 0x6c06f882d009e 0x140c02880fb099a 0xb40e2815d022e 0xa9c1618558822f) (w 0x4dc02081910e1a 0x6c06f882d016e 0x140c02880fb099a 0x45c01681c502ba)))) (q (q (q (w 0x37c0ae84cd0302 0x6c020805101f6 0x164566402d8a06 0x11b407d81150c92) (w 0x6c416804f0a0a 0x1045a140518a06 0x6a45e6405180a2 0x5240284059863a)) (q (w 0x138c1f8847a80a3 0x10e407d81150c92 0x1c0c37c870d0292 0x20b4027850500a2) (w 0x1922028c5030036 0x3ec08a87030136 0x141402884cd01ee 0x6c416804f0082))) (q (q (w 0x34432440518a06 0x14439a80fb022a 0x104282804f105a 0xd72028c5030036) (w 0x29b4028409b81f6 0xb2028c02d0082 0x34cc38640b795e6 0x163c4d08d5481a3)) (q (w 0x141444087bf159a 0x23b406881150082 0x181432c80b7126e 0x34602885030036) (w 0x1d34472804d1469 0x45447680d10dea 0x14430280410a0a 0x16405b85030036))))) (q (q (q (q (w 0x2f9c2f6802d0082 0x1922028c02d0082 0x1e9a068c115032a 0x20b430082a10152) (w 0x10455b878101a2 0x14408a85030036 0x2ec429440a9832a 0x16643d484230b1e)) (q (w 0x1e7c3ce80a91246 0x1eaa054c50500a2 0x2a4562884b016e 0x140c0288d3d0036) (w 0x146016804100b2 0x5e4647807102a1 0xb402881a50082 0x3ac31b8d4b0be2))) (q (q (w 0x694020831f0d7e 0x2e52016c02d00a2 0x16ca028c02d0082 0xd945b285670472) (w 0xbe402cc5f11336 0x14e449383150c6e 0xb4711858f008a 0x1040a78b1d0f8a)) (q (w 0x2a602089650a0a 0xbe429c87d900b1 0x249c18a8b430c6e 0x1042828b1d029e) (w 0x16840228599005a 0xa3c45f40598152 0x10449340a995da 0x10431b802d0152)))) (q (q (q (w 0x1441e1804f06ba 0xd72054c0590a06 0x13c01680a90622 0x14402c85030786) (w 0x2a466f835c8153 0x140c02783c300b2 0x146028802d0082 0x1e5a02cc3150059)) (q (w 0x1645dd40a98206 0x1bd2020c04100a2 0x199a028c74d0942 0xe407183730d26) (w 0x32c090812308aa 0x25746b584a11606 0xb0c250860501ea 0x20b4682801a8073))) (q (q (w 0x16c43b8858480b3 0xe3c28a40b78b5e 0xc14196832b0a2e 0x11c401188488197) (w 0xd3c1a5858881a3 0x45e17b80df840a 0x54643283e51391 0x57613f80d3112d)) (q (w 0x365a0bcc5331281 0x42c441417f89fa 0x286c3244181820e 0x6a624c8476834b) (w 0x1ef41db8c3307f1 0x261a0d5c3ed146e 0x13a0d6c58f166a 0xb6c65d41bb8046)))))) (q (q (q (q (q (w 0x77648e86488397 0xf9a0f4c03f060d 0x159452941ef881e 0x18043dd85f70f82) (w 0x3ec44187b501f6 0x8660ea8b5e8427 0x3ec2828579008a 0x88e07d88830122)) (q (w 0xac4117cde9124d 0x1ef40f08c9c847b 0x14142bc4269822a 0x3ec134427781f6) (w 0x9a44b5804484d3 0x1efa134c0fb1106 0x10e43e08491141a 0x2d243538d150a2a))) (q (q (w 0x45428287b70902 0x9a407d879901f6 0x112134c0fb0e72 0x25c465427784ee) (w 0x9a44418277051b 0x3ec3da82130446 0x14e44b481dc8537 0x77607d893d022a)) (q (w 0x14f448783631275 0x1414223846108ca 0x33cc150cd5d1852 0x75407d826303ba) (w 0x9f415041dd8bb2 0xa860ea80fb19e6 0xa8429c896903ed 0x77607d85d903ba)))) (q (q (q (w 0x1efc29c89690861 0xa820fbc0fb0f7a 0x7da150ccf3051e 0xa843df843903ba) (w 0x9dc07d87b5127a 0x84c11182690536 0x77607d87b51106 0x1ca20fbc0fb0bf1)) (q (w 0x145427284eb09de 0x84e40987ff0932 0x1bb2111c0fb0901 0x1fd2134c6eb098e) (w 0x4542cf83970426 0x9a4377421381f6 0x36f402288210dca 0x98c29c8969126a))) (q (q (w 0xadc15c899d0576 0x2c0ee80fb022a 0x9a628282230012 0x13a0fbc1f70089) (w 0x7de0fb81e583ca 0xf640fb87530745 0x2c13481d503b6 0xbc67c41f78012)) (q (w 0x25bc67941f783ee 0x9a600489690a72 0x114134884917fd 0x7dc0f280fb022a) (w 0x1dec42587a084ef 0x21240f28cf30136 0x45458380ef18fe 0x9140f3824901f6))))) (q (q (q (q (w 0x34004847d03aa 0x25a415085388137 0x7dc13b80970136 0x88c004800b03ba) (w 0x208c401409b8a0a 0xa3412841e78e96 0x33d204dcd090136 0xde20fbccf905aa)) (q (w 0x15b461a841b0b02 0x2445e742238d1a 0x1a3411184210066 0x2c679827d15aa) (w 0x26a019c09b0122 0x292c3a642238842 0x9de3fd88190e1e 0x61e38781870e99))) (q (q (w 0xa36027884906b9 0x167c3ff88e70425 0xcc02280fb051a 0x30d415840338a0a) (w 0x101c134858104de 0x76c1bf89690446 0x86404d80910066 0xce0fb809b0122)) (q (w 0xb5415882890479 0x1c0ea81cb03aa 0x72e1398aae8137 0x141404d8289045d) (w 0x26e28382d5155e 0x72a0eac00912d5 0x794027858f141e 0x36c06b83248397)))) (q (q (q (w 0x210c06d829283ef 0xf14355858105fe 0x401184b30396 0xa3c2e4421384fa) (w 0x235a10cc00f0046 0x7dc6ae82190526 0xd845f4838683ef 0xecc3428293088e)) (q (w 0x22cc1048a0100ae 0x84c1a781f70d56 0x8c00084b30a66 0x7de02781cb04fa) (w 0x179c145857d0c69 0x9fc00082b31326 0x7dc0e5887f009e 0x9fc4b180008413))) (q (q (w 0x7dc0e5820910fe 0x15ec50782b28413 0x21fc104827f0002 0x13c4c981f70396) (w 0x1c11481c68413 0x23cc07e86430c8a 0x13c011801b0a0a 0x71c1038962838f)) (q (w 0x45410481e5078a 0x1de2104c1f701f6 0x35c16c4213878a 0x20c4109887f17de) (w 0x72c08a81c70b1e 0x7dc0f2804f0412 0x192c26c41c781f6 0x78c64441cb822a))))))) (q (q (q (q (q (q (w 0x7962f582110012 0x2fd20fbcc2b0da5 0x10e42624209821a 0x86628188ba8427) (w 0x237a111cc830e55 0x9cc56a422f8406 0x9a612d885c847b 0x165c12081d71025)) (q (w 0xa2e04a86c084fb 0xa92146cd371031 0x2042149c0f500aa 0x15415481cd196e) (w 0xa6e07d87950efa 0xa4e07d82930f29 0xa4c161829b1031 0x1d2c131879501ea))) (q (q (w 0xa4e07d82830512 0x1a14dc37f0d79 0xa4c38682a18d3e 0xc341504293850a) (w 0xaae02a89588543 0x2f2c4bb42ad899e 0x205215ac4e50622 0x1d54155859b0b1e)) (q (w 0xa8466b82ab84be 0x321c0bb42b78efa 0x2a240b18cde8573 0xadc324859b102a) (w 0x1df4149804f00aa 0xce416f828c8527 0xa3614982a1061e 0x1d2c40182b91929)))) (q (q (q (w 0xad4150828d0e5a 0x141440182790526 0x6e4150877d0556 0x6e63be8055009e) (w 0x1546138c9d1029 0xa36020880284f3 0x200a0dcc1b9099e 0xb60dc84cf005a)) (q (w 0xa4e2d085050fd9 0x1eac01680551056 0x1cb2150c77d0372 0x1fe46438c95147e) (w 0x200c01680070a0e 0xaae3a587ed0542 0x276c64a80390ab1 0x141c38687f9190e))) (q (q (w 0x1fb407d8795000e 0x1bbc0c6882b0b3e 0x1eac15088030556 0x154016874b0372) (w 0xb43be89df0efa 0x2e2016c04f00aa 0x6740b34039822a 0xe20b3c02d0f7e)) (q (w 0x59a0cec04f005a 0x4543be82791692 0x1c3428582b9005a 0x1fb42d0803882cf) (w 0xb4027877d02ce 0x59e02789de8073 0x1fb201cc0390c11 0x45402a803902ce))))) (q (q (q (q (w 0x1df2016c02d0efa 0xb4003819d0526 0xe625581ee805b 0x20e20b3c32d0f7d) (w 0x26520cec02f0052 0x1f7435e8bef01a6 0x94a0cec02d033a 0x16440a88aa90472)) (q (w 0x81461a8d0682a3 0x92412d81668373 0x7be170829682cf 0x5da0b3c1670059) (w 0x124411088190932 0x166420f88030a32 0x10244828815159a 0x94e2f8863682ef))) (q (q (w 0x16542b38365169a 0x114c2d885b30ef6 0xc043ee88e902ee 0xb74283897284f3) (w 0x114c6348acd038a 0xaec07d879500aa 0x1efc0bb802d117e 0x18ea0bbc30104f2)) (q (w 0x106c49f8b4d0be2 0xa4e3fb879484f3 0x283c144835f1a22 0x167463c85ef1022) (w 0x16a413c87ed159a 0x96c3df82490fba 0x17c44da4279805a 0x163c63c881112da)))) (q (q (q (w 0x1f743f68acd0b3a 0xa7e14f87948543 0x17b41448d111032 0x2d0c31d877b051e) (w 0xac414f42ab805a 0x8e463c8a0f0512 0x1b1c438877b1032 0x1f741558b4d12da)) (q (w 0xb4150825b0f7e 0x1dec4338292853f 0x169c2c785950a72 0x1efc4748279053e) (w 0xc040bb824904b6 0x5de173802d05de 0xb43b98d110f29 0x5dc05c42798576))) (q (q (w 0x3d44998c688173 0xb74386874b0527 0x1f7445f853f0576 0x200c016825b00aa) (w 0x45407d8795099e 0x13c05c82e7105e 0x10415688028173 0x1efc6118a2c853f)) (q (w 0x6240c7818d0e1a 0x1eaa150c02d02f6 0x4fc0a4872d0626 0x315413a86bc8557) (w 0x1f7467482fb0ef6 0xa7c155802d1202 0xab60a487ab0276 0xab456682ab17c5)))))) (q (q (q (q (q (w 0xa7c01681490f56 0xb4c5fa42ab8276 0x3dc081870d0f2a 0x1572156c02d01de) (w 0x9d429c8acd0536 0xbec5f98be30472 0x1cb43d5831305fa 0xa7c016813f0292)) (q (w 0x2f8a14dc2ab0276 0x52439687ab0626 0x4ec14d877b027e 0x1e5214dc29f005a) (w 0x169c1d981b9057a 0x1e2c10289b1033a 0x16743f685051006 0x204412d87bf0492))) (q (q (w 0x14dc14f877b005a 0x2e40fa8870833b 0xa8414d819d0f56 0x16743f685051006) (w 0x16220cec29f1022 0x1eaa0dcc2430806 0x6e40fa820502ee 0x141440182a1033a)) (q (w 0x14dc3bd859d0fda 0x1914320802d1022 0x1eaa0bbc29b053e 0xb40fa82050172) (w 0x141440182a10536 0x6e41ff83228173 0xb405c82430482 0xe2c31040b982ee)))) (q (q (q (w 0x11e428c84e709d2 0x20642af84991a2a 0x1543ed89c90b66 0x2864396419d8542) (w 0x9e42758c870f7e 0x102420b851703ce 0xaec1548263033a 0x75c3ca8103054e)) (q (w 0x2e429c8da7038a 0x141c40187f90542 0x190401680550a0a 0x206205cc177053e) (w 0x124464384990252 0x2d2411541298a16 0xa6c32282a1033b 0xa7c05c87ed159a))) (q (q (w 0x2d2453940b9851a 0x974377829f0c82 0x10440180b9005a 0xe2c00e84108373) (w 0xab409484790a32 0x168c283869d0ff2 0x200c0dc87ed0cea 0x202c3ed856f0082)) (q (w 0xa7c320821f00aa 0x1efc0c581770a86 0xb412e86ef04b6 0xc04556401d8172) (w 0x155c0b385150b4e 0xab4094847906ce 0x141428388030ff2 0x62c00e8539159a))))) (q (q (q (q (w 0x97412d86ef0f7e 0xa7c320802d00aa 0x763a580b902ee 0x462016c06f10e5) (w 0x3c64481d70a0e 0x764677405598aa 0xc8408a8d5480df 0x237424684868173)) (q (w 0x225c2c385a705a6 0x16c68881d70482 0x16e07d888311be 0x1f042e984a11309) (w 0x1ed437e82d5051e 0x16c06b810f020a 0x225c0778d1101f6 0x3ec49487b480b7))) (q (q (w 0x4a446289848253 0x75c1d080ef1a22 0x41437e87b101ae 0x225c02d82071106) (w 0x25e43e0405b81f6 0x1ed445e855f05aa 0x2e04618855b0dfa 0xaec02d80310212)) (q (w 0x3ec08a88971a22 0xa24505405b83ae 0x16e07d876b00b6 0x14e42a1829910d1) (w 0x1eda094c0fb00b6 0x2fec3da850508fe 0x4a43e088b7034a 0x75c08a8aef01de)))) (q (q (q (w 0x14e41848367184e 0x4a607d876b00b6 0x12843088caf08f1 0x1bf42a987c10bee) (w 0x1ed407781050576 0x9fc01188971a22 0x45404b80951106 0x59e09480fb0ed6)) (q (w 0x2641698023090d 0x8c0e741778052 0x4540bb899d03c2 0x4a40b3805b1436) (w 0x3ec3e0876b03ae 0x4a43b5815f0aa6 0x244c6416781f6 0x45401c4177801e))) (q (q (w 0x14ac4ea403981f6 0xe43db8503185e 0x240bb8a1b0f66 0x40fa86dd0f7a) (w 0x1bf42a987c100b6 0x9cc44b815f05a6 0x4a40eb816711be 0x1ed201cc0fb0ed6)) (q (w 0xe846ae873900ca 0x1f0437e803917ba 0x9cc2a9828f05a6 0x75c3d8816702be) (w 0x3ec094805b0ed6 0x3ec12e876a8073 0x248410840658072 0x16c0ae81678eba)))))))) (q (q (q (q (q (q (w 0x90464481291106 0xe40328a0303ae 0x7201cc0fb0ed6 0x13a4451405b9862) (w 0x214383406589ce 0x192c693870e810b 0x1260248cd48253 0x1220bbc0410a11)) (q (w 0x334c0d986a919a2 0x248409a81630bea 0xc4419b82dd0676 0xcdc61a8203141e) (w 0x5dc282831104b6 0x62e09487068093 0x6960208049000d 0x167c11b81f50a61))) (q (q (w 0x94419b41b9839a 0x78618881cf84be 0x139466f892715d9 0xc4436c819b0a2a) (w 0x1be401d8b010092 0x349c07d87970c96 0x1e245d5804903c2 0x1d44627419b81f6)) (q (w 0x7861b883690f1e 0x27cc0f3c0410f19 0x1cd45228b0303c2 0x1e5c01d8b01109e) (w 0x1fc2d086f91a4e 0x66c02480fb0ece 0xc440e780fb0db2 0x26dc493407f8092)))) (q (q (q (w 0x73e425803a8337 0x746938c7f01f6 0x66c57641e1853a 0x4ec02788c68337) (w 0x31e4272828905f6 0xa7400e819b19be 0x78407c87070252 0x124188803b18fe)) (q (w 0x5ec03f80fb1a4e 0x124128407f8082 0x694188807f0672 0x4a669381bc80ff) (w 0x1b9c3258d270de1 0x66e0228129103e 0x6960e580411001 0x4a610f81290229))) (q (q (w 0x10409481930229 0x104094419383ea 0x140c53d88fc837b 0x8c2a885390b4e) (w 0x98c15282bb18da 0xc4403f8ba50372 0x3ec31f807b0bc2 0x4540de81f5043e)) (q (w 0x6bc32586e68373 0x31b412f86530de2 0x349c13182a50576 0x6e408a863f174a) (w 0x6e60c981f5037a 0x3ec0208d2711a9 0x58c2ba41bd822a 0x2e94636825f124e))))) (q (q (q (q (w 0x140c61a811516ce 0x6f40dc81030076 0x3ec10f81f50326 0x6bc37d41e1822a) (w 0x6e407a81e10252 0x7f40c981bd022a 0x141c4b04129834a 0x2d9c09d892709ca)) (q (w 0x45439b807f174a 0x4a40fa81a503fa 0x62e0c581148253 0x8c20c9c1cb1001) (w 0x29ea0d2c2490c82 0x6be011853919fa 0x87c0d281cd11fa 0x3ec0948d2711aa))) (q (q (w 0x233a0d2c289022a 0x45407d88d50206 0x349c07d81a50076 0x18fc15441a5822a) (w 0x19040cd88ce8373 0x66e08a8d27043e 0x66a0dec81f119d 0x45412f824900fe)) (q (w 0xa2407d81ae8337 0x73447e819b022a 0x349c46a81a50372 0x454131821f01f6) (w 0x69612486788337 0x4520cdc0410335 0x66e142819b058e 0x6be3d1864b0f59)))) (q (q (q (w 0x94a0dcc24907d1 0x4542ca83650636 0x156c478856712ca 0x7140e6836711fa) (w 0xec63f8237148a 0x1ec00385070316 0x87c320863f059a 0x125407d88d50252)) (q (w 0x10408a8d27119e 0xc6c12f88ae8397 0x1f820e5c1cb022a 0x4520e6c7cd0c96) (w 0x99c0f941e18636 0x45407d8d2711aa 0x7cc57681ae83e7 0x7840c9819b043e))) (q (q (w 0x10408a8d27119e 0x454011807e83e7 0x233c2f38a2e83fb 0x45469381fd035e) (w 0x1040cd81f3003a 0x233a0cdc1cb09ca 0x18f42bb41cb8112 0x66c09483b70c82)) (q (w 0x4a40d241f38326 0x454693819b0396 0x7840f9858b18ba 0x10408a8d27039a) (w 0x3d40a481588253 0x13943534159822a 0x16120c8c4390322 0x84c00e419b8d46)))))) (q (q (w 0x7ce011801c834b 0x87c5ba800709a5 0x163c31c8c7908d6 0x1042f0812903c2) (w 0x92432081bc8427 0x7d448d825f059a 0x11ac1b283df0b0e 0x78431c81cd18f2)) (w 0x1042f0858f022a 0x1bd8252 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704932475),(3,15033811097),(13,14362820694),(14,1982578),(17,1990871),(19,119309226336310),(21,1094477526070321287),(22,136129065463146919049809389030130734678022),(25,963884132261617799),(28,127005874454574),(29,14362787926),(30,100063545024542),(32,225),(34,1425454),(35,534850550383536969121187135622),(36,117660697714863),(38,15772385397),(39,1982587),(40,1116976276444995614),(41,66497856892333821558685842),(42,8523328103945447071883),(44,8929188003163032305783),(45,1058472919313989746),(49,123158188458017),(50,14315123814493904764994),(51,824229107063062575),(52,842269347316768798),(55,8671010148973494280327),(59,85772108308513),(63,14362878139),(64,126456051982451),(66,1008889883777048600),(77,136903090692231),(78,117659959230615),(82,927845439637143580),(84,9150404781668655423511),(85,65288783350142316842197135),(86,14362001441),(87,136903694868672),(90,67706930240855147390500897),(91,8707921675708746031274),(92,292766964819157017),(98,851243555451494426),(99,105563586043937),(100,106115422879904),(101,174241189181089337212774003788819126788122),(103,8117414157133615882380),(104,16644882551),(106,7600923335263932358715),(110,116010826260627),(111,129205704024239),(112,74837288402491638246029221525954240376459343220113426),(121,1012654900665982928595003260938),(125,1581239),(126,12483256350),(128,65287897906425678936473735),(136,66800309577558125077184652),(138,1572993),(139,71031291772843339282841632),(146,9150404801458388541468),(148,15704530991),(149,136905506881689),(150,8560329705974532038743),(154,1802425),(155,102265050619931),(158,102260353384506),(160,70125667467947568205463687),(161,1053955572972249116),(167,126458602831983),(168,9187537021627140530343),(169,8302025737250526142609),(171,517964540521439263),(172,53197495840961097183256601),(174,8966158051953823932563),(175,1094501715393568943),(178,8264983604474263158880),(179,579425760603941774218486825098),(181,1008892088638775327),(184,66496823744058005491163275),(187,1753294),(188,1094503917570711699),(190,121510397894811),(191,133604958503069),(192,7932964726946336424000),(195,1116976278525190177),(197,123155503915032),(200,4243142982560062365722),(201,128657893892202),(202,16711630971),(203,12483256440),(204,136355683680375),(205,71335294344834714513563662),(206,71028893407866339398516762),(207,3712052378170168827653900531400730),(209,1117021364273741935),(210,1089942034229944342),(211,8965964399369407094918),(212,4464643543925894299670),(213,70730646913605591789731854),(214,129207784677582),(215,1117015865373499450),(216,9150593917456151199769),(218,7084391982655930638369),(220,797193762584780842),(221,1761403),(222,13422829615),(224,194620672491619),(225,1819509227992186914),(227,13893034107),(228,8707903640970076594321),(229,9150593937800270569487),(230,136354475827329),(231,963870383533654038),(232,10847144912193109426215),(233,282282671486142927112155422734),(234,8634008573885799587975),(238,7896138809285666750528),(239,116562259886225),(240,1548417),(242,8634112156677162008751),(243,12214599734),(244,65288156192370657376477319),(245,136904701509837),(247,9187577530382474748052),(248,7969822200590991827094),(249,1761394),(251,386280818309348155035153072156),(252,2039838),(253,85771571437601),(254,16308985985),(255,136355146326136),(256,4501550550019692224577),(260,8523364137141049614489),(261,102266796204086),(262,123155772473377),(265,14563680303),(268,1117010917302657120),(269,9150512885652569923662),(270,75264303281176134442041497),(272,16711876686),(273,8633778846318566457403),(275,534850550051387489403224064134),(276,38689980154718820208205849),(277,36876333112330300040675354),(278,15571148995),(279,8523238035801190285451),(286,1094498968627765394),(294,58830046748698),(299,9150422813660022513722),(306,16711876791),(308,1058452027854938254),(309,1378164161762451474),(310,1378164162030886930),(312,118209849516179),(315,9150675049327706964056),(317,8670811988390866796691),(318,614073574335838122981802762347),(320,601708682897633724091247779974),(325,74961038556363733322481784),(329,4746544414148297995590947351814169),(359,7637825841062141542546),(360,33551270577030857826230301),(363,1116976274834137118),(369,15772287081),(373,123158255501345),(377,284756435575684562473986506758),(379,581890458266250522592830488608),(388,1040455772025577647),(396,136902150979741),(401,8523418193530180657295),(403,9150512902143969075257),(410,106115489980569),(415,80273610948675),(426,102264984453263),(427,614088988730365521969193287712),(428,14794739153262386675778),(430,105561304514670),(437,127005875363990),(438,12953518255),(442,12027736550504451858438),(445,133602944950422),(446,15704481822),(448,1040455773166362759),(449,129207784390830),(450,1049465170840576134),(452,1117025762320244814),(454,9187518986886458048695),(455,1115162498626862554142646482961081441754259482),(458,113259563843727),(461,15839338695),(463,833229156942012438),(464,64986920965243517535568010),(465,133056343752823),(468,547231159739103878495264227476),(470,9003105604190109925563),(472,67707963330606158870315041),(473,102816619511958),(477,1117015865776078881),(479,262473514905463726972644950026),(481,136355683942519),(483,59380809195562),(484,113263389532298),(485,128656552321162),(486,824242854582894622),(488,136904701304998),(489,96768768565387),(493,1089988768037789724),(494,8523413688830437548166),(496,129207784546474),(501,133605831131323),(503,16711999683),(510,1117006520397463719),(512,15772229808),(518,304569824024097374701393215520),(521,4722659249284775665693),(522,14462612188244159823888),(524,1121529913046384852),(533,96768768532615),(534,1103508364892496046),(544,123158255566881),(545,16376488029),(546,64986551913254707258335368),(547,117661972979858),(548,1121529362283692178),(549,133055269986450),(552,68611041800172174582439991),(553,15772287152),(555,9150593986187239162008),(556,71032878427064847245377711),(563,824257148300967960),(564,532375879267571227156150378632),(568,136355684073591),(574,873798944769122442),(576,123158188392481),(579,117657945956491),(580,1035927976699158551),(586,123159127793742),(598,983070),(599,8671005645374336925871),(601,1094498968627798199),(602,71637525718743957326094478),(608,58829241442318),(614,117659959230487),(616,8670987641421523443850),(631,129207381745821),(632,15772115119),(634,1040445325121503367),(636,1089997567486255182),(648,62871263855890825760309384),(649,16711909592),(657,1099011912359174291),(658,116009685147786),(659,19608141396691618147406492293270683654),(662,36574359997414816983998489),(663,1040450275071565960),(664,56826413369847950113816598),(666,16712007900),(667,16242229475),(668,16242262243),(669,128658297176175),(676,436897546728898589),(678,121510599082160),(679,453131393450611783193021956147),(681,136905507004599),(682,9187537022178238865602),(688,1621353597059530792),(696,950324398467506198),(697,9187519004480456212680),(700,1008911881928704047),(703,126456924618863),(713,571996606812477373198469840918),(721,14352066847185631297582),(732,1819521877275213875),(741,8670843515787013144710),(743,549484239482478623),(746,1053965465556934752),(750,204517216788564),(752,2039937),(757,1035927981665935530),(762,123160135016604),(769,544971293066715168),(771,4722659249833994608657),(773,576527280676577368),(780,134156727894237),(783,9150548936441499336734),(784,21270102396309003313110102672948133954),(788,355825057190502431),(793,9150512907648506642489),(807,121504222822426),(808,14351864145614343323654),(813,15089733908562725388294),(814,1842027226129039394),(816,549505682912428097),(817,136904768413846),(818,3350797),(821,3318037),(822,9150593984536695742522),(825,14499591248083033849922),(827,4722911482202070384665),(829,3350823),(830,12685074582),(831,123616354697175889837572121),(832,3186995),(837,3350845),(838,15705358563),(840,3187043),(841,3187015),(842,14942313105852063088706),(843,15052993570294320398402),(844,7896048737293857505366),(845,128657893843040),(848,4464643554371925901368),(850,576514083986333725),(851,50583038287903),(853,124804368777350),(854,80273610948638),(855,1035908187906162790),(856,517946946456313887),(857,1117010364996706320),(858,130299577360414),(861,67707446474948190558421079),(864,1116972981198831736),(867,136905037045961),(869,1053922586415644778),(871,544971292731129894),(872,4464643538427195088921),(891,1053944577587634200),(906,6973711533054597242934),(920,436884901674221593),(935,117655663566870),(938,129756265054353),(941,8265105217604838694970),(942,1040432681274704047),(948,129207784399023),(954,1053942929326727198),(955,16711876792),(959,1116992773347090489),(965,1058470171138973835),(976,1053968771004096598),(978,1035951073422860384),(988,62870636662092568835793031),(1017,12953321518),(1022,1053968769125048378),(1042,1094503917638443206),(1043,977399330331181209),(1044,436897547735801887),(1045,70376663924795),(1046,16241320023),(1051,954878033860771985),(1054,828762948495417479),(1056,968376736571383955),(1057,1094478076094898346),(1059,56826413432934087280435375),(1060,136354878636151),(1061,63227824889878),(1062,136351656632407),(1063,136353804632183),(1064,1058442681200550027),(1065,136354878374007),(1066,35738154827808),(1067,123154966519841),(1068,8965991420966902775942),(1070,1058448728581857422),(1071,105563317608481),(1072,1062978716488294539),(1075,1044962122311065775),(1077,1121523864993988761),(1079,15772434634),(1081,123314123386405014953541657),(1082,824242854582894678),(1083,963850593868234838),(1086,873801142584434822),(1090,1008886590141939808),(1091,55616380669045303061651592),(1093,1040432131049119914),(1094,65289410679054060817121415),(1095,963875885588340800),(1097,819735405792378934),(1098,65289410557456870878118033),(1099,1040432131183337622),(1100,9150593984536427307062),(1101,968376736504135827),(1102,9150593972441799458873),(1103,1117015867252465760),(1104,105565599522880),(1105,14315123807345938333762),(1106,1117010367815278650),(1107,136353804115998),(1108,136903694672038),(1109,62568368273160669619503134),(1112,106115422896282),(1113,103366643826827),(1114,1062978718233223343),(1117,1117015865104982112),(1119,106115490054319),(1121,1121523315305275545),(1126,120958897053866),(1127,136354475286558),(1128,1008919579114192929),(1129,1058452577610760367),(1130,1117015865105063990),(1132,1035945575462789254),(1133,15704998011),(1134,1044962120432017583),(1135,1040432130981970062),(1138,128656685785118),(1139,1035933474257379361),(1141,842269348726947979),(1143,7084207325725359611937),(1144,15503745190),(1145,123157785567328),(1147,927821796849270862),(1149,1008892084880662555),(1150,1117019166458519654),(1153,9150648010689123573927),(1155,103366643867818),(1156,9187519004480657604814),(1158,4538444041465041969177),(1159,12685074598),(1160,1053965469784858720),(1161,544999333096251417),(1162,1058473470009663682),(1164,517946946456313882),(1165,15772123312),(1166,1053968769527701568),(1168,12550873242),(1169,1035941176476033082),(1171,1802419),(1175,52896777140706607834300448),(1180,128658296397854),(1183,116562259992770),(1185,129207784136843),(1186,8707872122370828664976),(1187,129207784038539),(1189,15772434602),(1192,7600900817820719300686),(1193,7969817686545802666120),(1195,16376488156),(1197,71334261223606886234259488),(1198,4353683833214512390169),(1199,4464643520833666670617),(1202,1933532),(1210,74960116115567355575533600),(1214,127008761307337),(1215,1089941486756020311),(1216,7896071217903967928342),(1217,972865490711134344),(1220,124801751048234),(1221,16712007896),(1227,12953452704),(1231,1094477526070542490),(1233,119311374639250),(1237,576514083919601696),(1239,1053955571093258270),(1241,475421870977296535680889659425),(1252,136904701509808),(1254,50582501416991),(1256,62868607263499693699891225),(1259,16443203754),(1260,70376663900239),(1261,4353868498392762802201),(1262,4464643543925894299718),(1263,576527830432210991),(1268,123155504037921),(1269,8634085138372831223839),(1271,1094503917571096746),(1272,12953297049),(1273,4058720588815631785998),(1277,1053965470992777249),(1284,4722803379867624931353),(1286,136905506881719),(1287,1933497),(1289,8597223194671170576526),(1291,846779546028187787),(1292,106115221397657),(1293,1053955575388168256),(1294,8634116660276856488111),(1296,136905506832571),(1298,73449401725068868234485894),(1299,8486322025257252274310),(1300,123157181833361),(1301,14832738480),(1302,106114684551321),(1304,1008911882129981473),(1305,1121530462130856089),(1307,1035941176878686272),(1308,576527280475299919),(1312,67706930290402990635401249),(1317,517962341497954329),(1318,517970587902730319),(1320,35365286531782856464203842),(1322,7158178969948368552070),(1331,127008761372873),(1333,14905419607257471377442),(1334,16309256349),(1337,4722803382616336883729),(1338,123158188490785),(1339,136905506832567),(1342,1008906376451637281),(1345,9150449851751937613857),(1347,1053965471932342368),(1353,128656685785135),(1357,73752592536779443454320793),(1360,103366643761299),(1369,396364600662482975),(1373,1099011914909532372),(1374,133605831155925),(1386,1094498968627724434),(1387,576527830432440399),(1388,544988885588344857),(1389,16711909564),(1395,106115489800225),(1397,74960116007446329566691358),(1402,316948317427416042752398581785),(1404,4501532538369625972762),(1409,544983389170819097),(1410,134155184070813),(1412,544998782669152281),(1414,16711909533),(1416,7158129430352400441490),(1417,70376865292398),(1418,106115422748825),(1421,134703866249410),(1424,58829241442374),(1432,63228093284426),(1441,1925340),(1442,106113610784913),(1443,1990851),(1444,1925213),(1446,121509458231453),(1448,16712007863),(1450,16711876761),(1454,100617260572822),(1455,96218408689806),(1464,16309387452),(1465,12550750362),(1466,15772360905),(1468,133606435250363),(1470,1090000316400255177),(1472,968374537145409671),(1473,1121515618656944322),(1476,1121515617918664857),(1477,16711999704),(1478,16711876809),(1481,16376365243),(1482,16711909563),(1483,842273746773524627),(1487,102816619405466),(1495,102816686727318),(1498,1094477525197996179),(1504,63228093325386),(1505,6604483882421463040082),(1514,1121524412534538294),(1519,71031845175179849388621963),(1520,96218677125262),(1524,8670911078028834889870),(1525,69823804902845401987997718),(1527,873796744135131270),(1529,102816082509963),(1530,1040432681274695830),(1536,1099001468609331356),(1538,15772123315),(1543,36876480744838482845556778),(1546,316945899096179481974566813727),(1551,554660008826812758685718421535),(1554,7158183480145401471146),(1555,16242262139),(1562,12550873258),(1564,121510397894802),(1569,819740900598718518),(1570,15772483760),(1571,8707800018038217441312),(1572,517962341498150943),(1577,1058470170803527855),(1579,1040455770549117063),(1580,788210208870621214),(1582,129755392737456),(1585,16443203723),(1587,932325396946477086),(1596,16376488124),(1599,1117015867252736089),(1601,53331817357341),(1602,134702523932838),(1604,96768768655499),(1609,103366643630227),(1610,576514084523204637),(1611,9150548930944343949422),(1612,4501298320399858393117),(1613,7969822190145430036616),(1615,75263159416379038799962248),(1617,74961998034774437586477204),(1618,96768768458791),(1627,136905574113464),(1633,8265105178570498179094),(1637,85772310077578),(1648,968375087236792473),(1652,8670843516337842946223),(1653,96218677125259),(1654,102816619511962),(1656,869298093920854161),(1664,136904701575352),(1666,102816686727334),(1669,842274297670353043),(1672,1040432681274720431),(1674,4722911471757045719072),(1676,136904701567127),(1677,12550815898),(1683,2040001),(1685,96768767647783),(1688,963870386016215063),(1700,127557241798801),(1708,968380582781444234),(1710,1099011913835569335),(1719,1040455772629491847),(1724,83020846137431),(1725,770182610449481754),(1728,70729798237268071574225031),(1729,9187573030082053603485),(1732,129206509478058),(1742,12953444512),(1744,129757875871889),(1745,12953477295),(1746,544971292731113504),(1747,8523413689380864647334),(1755,1008923976020402319),(1756,127007083331729),(1759,64877025058838),(1762,11677851755),(1767,129205167055002),(1768,391843957598208031),(1769,481938491744444445),(1771,932341341542989959),(1772,463042773885921388901270216726),(1775,126457662529583),(1809,130305953226799),(1810,9150638973249540505710),(1822,9150404794861318774800),(1824,70376462598231),(1839,102816619372694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082973 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce424781631995 0x6bc03f88b118c6 0x17042df82670866 0x3ec46a863f0c7a) (w 0xa3c14485d90c72 0x7845b8801d18f2 0x6f41cd8213022a 0x1042f081290b1e)) (q (w 0x84c295819a8427 0x159c48a84950396 0x31e4124846b037a 0x7340f086391236) (w 0x1042f081290b1e 0x23540dc891a8337 0x66c47e811501f6 0x1042f0894b03ea))) (q (q (w 0xc441c141b98252 0x4a410f81150372 0x14dc0f08b708373 0x4a42c7819b0372) (w 0x96c0e68c5c8253 0x66e08a8129008a 0x31fc2e980f90349 0x45407d88d50076)) (q (w 0x93424a41a58316 0x22c409d81930a0e 0x233c00e8159035e 0xd9423081a50046) (w 0x246c0e680fb11aa 0xa3c6d1859504b6 0x45419a818b117e 0x66c2728129008a)))) (q (q (q (w 0x346c4e681ae82b3 0x17d41db8163119e 0x96c48d81930676 0x4a402281151b46) (w 0x16cc20d849509ca 0x45412d81590ace 0xa3c31b8129008a 0x4a40228115117e)) (q (w 0x11407d81e482b3 0x720b1c1150252 0x7d40b181fd181e 0x18f40ac88fd0bd6) (w 0x246c0c980fb0c82 0x4a4022811504b6 0x349c020819b0b16 0x2e0c3bb4129822a))) (q (q (w 0x45418d812882b3 0x1fa094cc97022b 0x141440241638a0e 0x3820c5c72f0306) (w 0xcb419583d503da 0x58c3e0815b09c2 0x325424d84970926 0x4ec3b2880d0fbe)) (q (w 0x1fec3a6818b0182 0x13ac55083010a0e 0x52c3978505100a 0x100c45a40e1822a) (w 0x174c0bc8a270c5e 0x3840278001038e 0x36406d800b1542 0x1f04180892e81c3))))) (q (q (q (q (w 0x37620adc115061a 0x1b0407088550492 0x1e5c0ad8095012e 0x56e18687c10602) (w 0x9ec124827d102d 0x1b0407088550c92 0x4540e38095012e 0xc343e0815b125e)) (q (w 0x241c0adc1150602 0x5e60ad82fc82c7 0x58c3cb815b0a61 0xa2c123415b838a) (w 0x5e4070815b1bae 0x56c08187fa82b7 0x3845b941638a0e 0xecc05487fa82f3))) (q (q (w 0x62c0ad80ef0a0e 0x96437840a98626 0x1c3c0c381850f82 0x1b040178025025e) (w 0x58c0bd818b142e 0x9bc14182870f2e 0x2a417c82cf1622 0x1d340bc87e116e6)) (q (w 0x267c46f8470804b 0x2a4283884e8153 0x1b020adc025012a 0x214c0cc84f5176a) (w 0x1b020b1c15b004a 0x11c404b81d71136 0x58c4cf80a90786 0x2122054c02502b6)))) (q (q (q (w 0x213a0adc4f50a0e 0x91c283884903ae 0x3840ad86c1012a 0x862012c0250152) (w 0x205c427872f1ba6 0x1fbc46f819913de 0x17c0a68057004a 0x1b0202bc0d10e9a)) (q (w 0x2e0202fc15d0056 0xf0c44d86c104de 0x34446f81d700be 0x8c427405780ae) (w 0x33b402b80a98332 0x45471240578152 0x38608a86488153 0x5363f0825d11a5))) (q (q (w 0x56e6e782f51809 0x92412d86070f81 0x53437883951622 0xbe418080250fc2) (w 0x373c3a6820502b6 0x2164613414d822a 0x56e007800b0002 0x576047808b0d81)) (q (w 0x80c00a823b18ad 0x14e43f0805708e2 0x45456b4163829a 0x80c015801482f3) (w 0xae3f08057109a 0x3443fd89890701 0x7d410180150056 0x205c3f0805702c6)))))) (q (q (q (q (q (w 0x2841ca87ef029a 0xae0a681a30152 0x58e1e1889b0331 0x8fc0b189890501) (w 0x23c02b80d103ea 0x5740a688170fde 0x68c324802b0de2 0xae08a814d03fe)) (q (w 0x213c424805f02cd 0x58c11d814d0a0e 0x25c3608025047e 0x148a02bc02b012a) (w 0x25c36085e7062a 0x204a02fc02b012a 0x14e440b85971b4e 0x9411d823f00be))) (q (q (w 0x15c324802b029a 0x25404b86c102b6 0x4543f0814d0056 0x15e0208a748057) (w 0x17e2bc80390f75 0x25e3da888f0c02 0x1f0437e84910255 0x1043db84990936)) (q (w 0x1edc64a80230f6a 0x45438d87390082 0x53608a89de8047 0x1da0adc0850df9) (w 0x1a0aec17b0632 0x7a40f141639b6e 0x616169822682cf 0x314c1f089470791)))) (q (q (q (w 0x20b20c3c20510ba 0x31e20c5c8490832 0x9cc00e41938bb2 0x6962f1801c8337) (w 0x720d7c5e70039 0x14cc00e41b98ba6 0x72e2db8538837b 0x14620e6c115065d)) (q (w 0x45428a41e1822a 0x79608a860e83c7 0x18320f4c1150c21 0x16dc22541ed822a) (w 0x7fe08a851683fb 0x14da109c1150655 0x29dc00e42198b6e 0x8c6412801c844f))) (q (q (w 0x2bd211bc11513b1 0x4545894251822a 0x9ce55d801c84a7 0x2df213cca0d0039) (w 0x2af400e427b8b6e 0x9fe08a862084fb 0x72140c1151471 0x2d1c00e42859086)) (q (w 0xa2608a8676850f 0x72145cd5d0039 0x360c00e428d9442 0xa7656a801c8537) (w 0x2baa14fc1151055 0x45460a42a1822a 0xaae08a8c948553 0xf0a156c1150c15))))) (q (q (q (q (w 0x45411442b18b6e 0xad62db83a28453 0x19a15bc5b707b5 0x4543524067822a) (w 0xaf62db84708573 0xe22163c5b709f1 0x4540cf42cd8b6e 0xb3e08a8a72833f)) (q (w 0x25d20ccc5b70331 0x289400e42d9822a 0xb9608a89ae85bf 0x3902177c1151355) (w 0x45420942f5822a 0xc1e1f5801c85ff 0x72188c1151411 0x45417b4319875a))) (q (q (w 0xc8608a8d1485ef 0xc962db811512fd 0x72194c5530039 0x16dc027432b8c32) (w 0xcb62db8448809f 0x309a0d3c1a70039 0x16dc02c432f8b6e 0x45e08a811680b3)) (q (w 0x32a199ca6d0039 0x4541ab40cb822a 0x5fe0bf801c8673 0x9da11ec23d0039) (w 0x4540fb42778b6e 0x7de259801c822b 0x720afc15f0039 0x4ac00e435796e2)))) (q (q (q (w 0xd6e1bd801c8257 0x72011c0230039 0x38f436e401d96f2 0x82c160819686d3) (w 0xdc61478c8486df 0x3821b9c4eb1009 0x2f544c543798bfe 0xdfe20481fe86f7)) (q (w 0xe0e3cf85990f51 0x18e431b85951635 0x1fa460787ea870f 0x320c39743898a76) (w 0x13ac1904393900a 0x33c0aa8174872b 0x5561298796819f 0x115a0bac49103c5))) (q (q (w 0x9c192435f86be 0x13c25b83978076 0x66401380e08737 0xe6e1cd83a3809e) (w 0x9c1cb84bd02a9 0xd7e5ca835e82ab 0x2e0a1cbc5fd0451 0x1e1c27283a306be)) (q (w 0x1e3437c83970076 0x12440f180270736 0xe6c3c686f90312 0x55639a804f02aa) (w 0xd7e39a818303cd 0x1e0c18e8cf1000d 0x1c5a1cbc04114fa 0xe5e1cb835f86be))))))) (q (q (q (q (q (q (w 0x1be439a818903cd 0x6340f34397872e 0x6361cb86d90e6a 0x141453e89f10f05) (w 0x5ec4cb41e786be 0xe5e28384cc86bf 0x50a1d1c29f0f01 0x157c0f4414389d6)) (q (w 0x1d6c1558736874b 0x1cba1d5c7190f46 0xb040f6437386e6 0xeb618d8c7883db) (w 0x1f32175c2eb0901 0xed6006801111de 0x221c05684911af1 0x283c1ab84451936))) (q (q (w 0xede18f804302f6 0x2344172823713d5 0xb960098468846f 0x163c346818b046d) (w 0xb9405684fd076e 0x12040098b4d0086 0x62e27f806302f6 0xe761ce8163080d)) (q (w 0xede003816316bd 0xe74297895302ce 0x77c007858f0796 0x10c17280e509fa) (w 0x59e0098b4d09fe 0x16b43638a0f1945 0x2d340bd81671b42 0x13f4009848103be)))) (q (q (q (w 0x8da0b3c06301ca 0xeec0e485f70b1e 0x2b418f8c9f0316 0x4c5a6804305ca) (w 0x5ec27f80630902 0xb741d4416782ce 0x5bc069818b8026 0x2d144f4807301ca)) (q (w 0x5ec27f8167063a 0x10c2884073801e 0x34e12f81df06ca 0x1c64072c1570371) (w 0x41c06b872300fe 0x3c009800b17de 0x55c074818a82af 0x139403a80d308d6))) (q (q (w 0x28aa0abc00f0026 0x3941d5416784be 0x2fbc08380ad00fe 0x118423588050316) (w 0x55c069818301d2 0x4c00584e502d6 0x5ec106816700ea 0x1cc53a8d27001e)) (q (w 0x126442581b881cb 0x3bc5f78107015a 0x3a4230846b0316 0x12b43a1807701a6) (w 0x8340b3807501ca 0x4c007807314ea 0x1da039c17b0016 0x83412f8743145a))))) (q (q (q (q (w 0x5aa03aca7502f6 0x83412f8075145a 0x2b9a03ac17b14ea 0x34e2208075063a) (w 0x234444a84bb0355 0x1e447780910052 0x307c05e816d00da 0x1cc0bd8db90802)) (q (w 0x1204031804300ea 0x12040318a29031e 0x4c408588848123 0xd52072c16d00da) (w 0x260c0b7810b02ca 0x394088831f01d6 0x2440bd80630086 0xed41b2848103be))) (q (q (w 0x1d427e84ff00e6 0x169c0a040e581a6 0x260c64d8a0f0232 0x1d4021807312a6) (w 0xa444240e982f6 0x2f40b6806d0262 0x5ec07280e9183e 0x77c04880630086)) (q (w 0x1cc1da83650902 0x34c03a84fd09fe 0x18b435d827281cb 0x16d46a4868d0ffe) (w 0x2dd41d384911b72 0x974488835c81d3 0x1a6c44f80ad01d2 0x3945ba84cb0976)))) (q (q (q (w 0xed41b281df0122 0x1cc069848100c6 0x24603a84ff09fa 0x120412e8dc506b9) (w 0x34e5ba874906fa 0x18b44688a4d04e5 0x16d46a4868d11ce 0x2b445380d31b72)) (q (w 0x12445ba84bb074e 0xd9403181f90e86 0x13f439e81df09fe 0x34e04880750902) (w 0x319c62c8101013d 0x2fc05e816d00da 0x1ad454180e0813f 0xa0c5078c790002))) (q (q (w 0xc7c4a98c9b051e 0x34c04f825d008a 0x18c0ef804303f2 0x1d0c039817b0902) (w 0x13fc048873d06ca 0x1102000c07509fa 0x603a800113e2 0x78203ac0770e85)) (q (w 0x2e0c01d40778812 0x3843c385fd0332 0x7aa048c04f004e 0xa7c04081e10812) (w 0x1e34013818d0922 0x5543c080910736 0x6640aa83a28123 0x52048c0270122)))))) (q (q (q (q (q (w 0x9743dc80bb00da 0xe62bc8038813f 0x2e3205ec0df19d1 0x38205fc5731212) (w 0xc3c19d40d3838e 0x34009811281bf 0xf3404d8050801b 0x229c23b40518d5a)) (q (w 0x121c08980510136 0x35c3a0843301de 0x1d3445381a880a3 0x14451987430e82) (w 0x14144d1844708c6 0x141c06b843301de 0x39612481cc80a3 0x11da074c5d50ffd))) (q (q (w 0x2124282801b18fe 0x3bc089809b0066 0x40628380d70866 0x4243558bef0539) (w 0x35c1a681fd0202 0x31fc0f041018a0e 0x38428284091222 0x16c0ea83cb080e)) (q (w 0x71c22381fd06c6 0x157435580330136 0x31fc0f0889e8223 0xf2c20385050812) (w 0x7f4088836300b6 0x26c0148109088e 0x35c080855d0d56 0x18a02dc5250a0e)))) (q (q (q (w 0x141444241018a0a 0x16c0c781010212 0x14407d80d703ba 0xb4c09c405b8a0e) (w 0x1a3411e40b18162 0x1c058885100aa 0x240c28505090e 0x111c23283611346)) (q (w 0x141c24380d703fa 0x5845ef405580b6 0x8f414b868d02d2 0x3ec0db815f0336) (w 0xabc346829c8163 0x3224428875d0203 0x15409380b10166 0x111c2318465080e))) (q (q (w 0x1c04a80d703fa 0x16c2828507090e 0x237c080824680ab 0x25402a83c500c2) (w 0x16c2438505000e 0x15606b850703fa 0x3714070860103a5 0x5c202dc04500f6)) (q (w 0x8bc00340618342 0x2c600d815300f7 0xe4a03dc50500f5 0x237c452805d00c2) (w 0x23428280071466 0x11ec2fb807b08c6 0x10cc1b384651346 0xd8446c808d0162))))) (q (q (q (q (w 0xd3461c844706c6 0x16c24b83be80bb 0x227c353880d0b9e 0x11ec33685f70d66) (w 0x57a02dc01b08ea 0xfb402d806185a6 0xd9c0e382990866 0x1ea025c44d0096)) (q (w 0x28cc025405b880a 0x236402e850500b6 0x111c0fe836108c6 0x44c02880ef1346) (w 0x15424580d70062 0x12c1a680148097 0x12e06b80550062 0x111c2318c3912ad))) (q (q (w 0x1a34183405181ae 0x10ac6c085ab0ab6 0x241e58407000e 0x1440148031005e) (w 0x12c08c809d0a0a 0x35c223836303fa 0xc0435840098a0e 0xa8439c40298f46)) (q (w 0xcd41498706805f 0x349c45d825b0e86 0x36741b683310576 0x1f92018c0fb0f1a) (w 0x141c2c581f5078e 0xc40248c5d186a 0xcc412d88010f9a 0x215a018cd9d06da)))) (q (q (q (w 0x40c3a7404980d2 0x173c39d404b8f8e 0x36fa028c3450686 0x7cc3e340558206) (w 0x5e402dc5ff0c0a 0x1cea02ec7c30c4e 0x1a61a183410c52 0x181403dc5070f8d)) (q (w 0x141c025873a811b 0x15202ec05d011a 0x141c3e3805580b6 0x27618980bc811b) (w 0x18e41ab84e51661 0x1f5c1a283430b1e 0x1ac43cd405d80ba 0x23428481f30626))) (q (q (w 0x38202ec05d0602 0x1f1c0dd84eb05a2 0x17438e818300aa 0x1f2c04687c300b6) (w 0x176314876c80ab 0x16c02a85030095 0x924180891a8097 0x15616081cd0c06)) (q (w 0x157c5a6804d03d9 0x16e2c785af0802 0x2361a183410c51 0x12c39d40b18f86) (w 0xd141a089dc8097 0x12c06987848167 0x12c194878481a7 0x4060f9817681af)))))))) (q (q (q (q (q (q (q (w 0x17dc28280b30f95 0x1f7c08085070f8e 0x180405940d781ae 0x126c51986fe8203) (w 0x149c02587850922 0xd0408087df034a 0xc3ab87cf06a6 0x1f4c3008351000a)) (q (w 0x9f4139400381ae 0x1f2c00187c6800b 0x171a001c1f30082 0x35e0018345068e) (w 0x126c3ef88c30dfd 0x1f1c23980b30922 0x12c3c283450682 0x1da43cd40b38c8e))) (q (q (w 0x167c3eb876d0b9e 0xd141a186450b2e 0xc10c87d30e76 0x1f4c2fd80e10203) (w 0x6ec3a741098006 0xc3e985fb0212 0x1e6c10283b28213 0x12c3c28625065e)) (q (w 0x153c06b41118006 0xd0408480ef0222 0x17ec0258785068e 0x35e08080030fa6) (w 0x1db404680d30f85 0x1f4c2fd873b01ae 0x1e6a046c1010006 0x13bc38e405180a2)))) (q (q (q (w 0x1f1c5e084e509d6 0x1f2c00183430a0e 0x14603487c300a2 0x371403d83250005) (w 0x2c4028821f0fae 0xd1c5e140518e76 0x1a63238003068a 0x43c19f80e51911)) (q (w 0x344415d80b31702 0x1cec0c78069112e 0x75c3e580fb0f5e 0x1443b6804b0f0a) (w 0x2d7c36f4069811a 0xfe403e807b80f2 0x17f43e385070f86 0xc1a1834101c2))) (q (q (w 0x12c3c281d70e76 0x1a404680510eda 0xfe4207807a8007 0x75c1a1834107e6) (w 0x71c3e186450f96 0x12c3c28003011a 0xc0e387c300ba 0x1e141a183410e76)) (q (w 0x25a001c0410096 0x1f02025c5ff03e6 0x13a4221827f034a 0x78c1c58545086a) (w 0x11e44c081e108ee 0x28dc28387b50936 0xc3dd829f123a 0x1e0c2fd805e80a3))))) (q (q (q (q (w 0x12e04b804b03e6 0x17600180f101e5 0x142202fc3131925 0xc4c142406983e6) (w 0x23618a891a80f7 0x1e8a04bc1b10de9 0x4c1da40b1853e 0x160f980048167)) (q (w 0xc27484e714a1 0xbf402f8a5481a7 0x3960d68b4281af 0x382078c69b01c1) (w 0xc4c16f40f3832a 0x4262b285348203 0x43e268894317e5 0x4fc3d38b9f0e51))) (q (q (w 0x4ec04087470292 0xfb4072853a8103 0x13c07041118432 0x4661248ca48227) (w 0x7a40f1839101a5 0x196a069c1e103ca 0xc1ac41278006 0x4e600186948263)) (q (w 0x1a5a0a0c0031145 0xc33941538006 0x55e001865082ab 0x21ca0b0c00304fd) (w 0xc1c741658006 0x32e00180ca82cf 0xb2032c00300c9 0xb9c00d40038006)))) (q (q (q (w 0x5a607d8578805b 0x1d201cc0fb0071 0x17dc368407582d6 0x5b60c182d082d7) (w 0x5920b8c4590d19 0x5de41481ff09d2 0xea0c1c2b501c1 0x55c0a04185864a)) (q (w 0x6562fd80e08317 0x89c16a80dd1345 0x8620d0c1f304f2 0x81c3c5809511be) (w 0x6a60eb83d0812b 0xb040f285bb0549 0x75c0498b5e8357 0x6c62fb80e0835b))) (q (q (w 0x2be20e4c2bb0399 0x16e4136814709d2 0x19ac34081570262 0x117407186670cd2) (w 0x4841cc80190186 0x7a415381890246 0x12ac07a895d1226 0x1fbc16187028033)) (q (w 0x48e2d087f28187 0x46c285844100c5 0x23e04789b283a7 0xeea039c0731685) (w 0x17c40f789fb0502 0x5cc0bf80d900e6 0x3b40bd850b09fa 0x23ba039c0c710be)))))) (q (q (q (q (q (w 0x5ec05d87b900da 0x120404780c710be 0xa1c00a40c78a16 0xf1c20387c481b3) (w 0xd2c1a4858b0b4a 0x1394000837e83bb 0x22140ee89650b62 0x1574020823f0472)) (q (w 0x83c36581f5045a 0x541a4834b10de 0x542bf81dd8d56 0x3642fd811283bf) (w 0x3660ef81dd0d5e 0x4e1d08b810026 0x92407d81c90e71 0x77639887348393))) (q (q (w 0x724680842d0c35 0x1ce437a809703ba 0x1b5412e825f000e 0x78c0ff8491081e) (w 0x140c3a185070e7e 0xb5c0e640978492 0x9244938adb19c2 0x1c4418f80fb0e72)) (q (w 0x25c272874309d6 0xc7c31b828f0a06 0x1d0c275871109ca 0x23920e4c503012e) (w 0x286439c41dd8b1e 0x1d344898da50dea 0x18dc2ec828f15b6 0x13ac38884e50492)))) (q (q (q (w 0x72439a80970e86 0x13ac388831f0a06 0x25e2818743012e 0xc7c56d84ff02b1) (w 0x1d342f9866082b3 0x6ec283806903f2 0xf407041c98a06 0x246a01ec06901f6)) (q (w 0x1ce401e88e50636 0x12b402a88e4807b 0x12b401e873504a6 0x243c62e41df80d2) (w 0x72401e41e59206 0x141c28181bb012e 0x7740f28044807b 0x7e40ef803d0b42))) (q (q (w 0x1cfc39e81bb0a06 0x4a01ec0970a0e 0x75c3ae82070506 0x86407240979116) (w 0x5620eec53b0393 0x1f1439081df826a 0x2e2a0f2c4e50a0e 0x141c03481dd02ea)) (q (w 0x5440e541dd8a06 0x120c5c1855b0aae 0x140c28380691716 0x7920a8c56507de) (w 0x5440a741e58b42 0x139427581e5008a 0x1120a7c50703ba 0x1f943d285a102a2))))) (q (q (q (q (w 0x53e2818507029e 0x2de2c88d7b016d 0x284c1488d590155 0x114c5078861128a) (w 0x163c0728c451236 0x2dc4af8707104e 0x6ec034814904ce 0x1e3428387cd007a)) (q (w 0x1e8a055c503012e 0x201432380ab011a 0x168402287a5029e 0x140c28387e5150e) (w 0x227410487068157 0x1edc0e682bb0592 0x114055824904b6 0x20143f287a50b42))) (q (q (w 0x2ae0a785030a0e 0x75c487837118f1 0x3965a482ce816f 0x5460e6832706d2) (w 0x5240a8819d0f65 0x54405b81c882a3 0x6ec281850700d2 0x2de055814f007a)) (q (w 0x5460eb83dd06d5 0x73419c8599064d 0x14ec50d838102a2 0x96c12e80b70396) (w 0x53c281850700d2 0x18cc0e640b78492 0xb240e641518f66 0x776133895e8393)))) (q (q (q (w 0x1fbc0e480390f12 0x1c2d08ddf0e06 0x1a412480b7008a 0x191c01e85030a0e) (w 0x1dc22940b7829e 0x1c2d08a930436 0x10244e841c9808a 0x86c0f5c1e103cb)) (q (w 0x1ecc3f786470e06 0xdac29d41ed81f6 0x4340cf83011236 0x2dc0e487b303da) (w 0x140c0dd814f0156 0x14ea0cfc0fb0a0e 0x7240cf819d143a 0x2dc0dd814f0156))) (q (q (w 0x524283850305ce 0x27c4385419d807a 0x13945a18a1b0e56 0x1b3c69582f0833f) (w 0x99c0ee819f03db 0x8ac27585990c8e 0x2dc0dd81c90292 0x140c034803d029e)) (q (w 0x1e4a0cfc0ab0a0e 0x2d240d141dd9686 0x8ac27281dd033e 0x2ac0ce81490b32) (w 0x141c0dd803d029e 0x1fbc0f687b2833f 0x62a0d1c78904ce 0xa8a0c5c437094e))))))) (q (q (q (q (q (q (w 0xcdc12082bb038a 0x2464178830103ea 0x67c3c481a304ce 0x2dc0e4819d0292) (w 0x6ec281850700d2 0x2ac0a78647007a 0x1c844a882fa816f 0xef40c5419d814a)) (q (w 0x137c0f181ff079e 0x6ec281806909c2 0x53c3f787590fce 0x304055850709d6) (w 0x356407380468183 0x124410d82bb0c66 0x30407f82ab054e 0x191c01e820314aa))) (q (q (w 0x4f43e280ab029e 0x141c14c846f016e 0x55420a4047838a 0x13840f183cf094e) (w 0xae426f80a1086e 0x80c02382450132 0x1fac5338315184a 0x140c0348381021e)) (q (w 0x1f9c3e2803d0376 0x2dc09e814f0fde 0x141c055846f09d6 0xc3430187b2808f) (w 0x11c0e580bd0602 0x53c3f7850300d2 0x11bc05b813d0a0e 0x11c257853a808f)))) (q (q (q (w 0x11bc05b813d0532 0x9d40ce40478a0e 0x72c29d838114aa 0x11c05280bd184a) (w 0x11bc05b813d0f8a 0x11e283850300d2 0xbec1c0827514a9 0xc4c0e5853b184a)) (q (w 0x4ec09f8721013a 0x141c28180690f8a 0x80c13780128133 0x61a04ec88b03ae) (w 0x274050c53b0432 0x1a404c80470f12 0x4f401e85030a0e 0x2a4a023c46f016e))) (q (q (w 0x4f40238045011a 0x11e05b850708de 0x168402283150179 0x21f40a1822a8133) (w 0x295413a82fb0276 0x1f641c08315184a 0x2ac0dd80990396 0x11c2d080450b32)) (q (w 0x284283850300d2 0x114281850700d2 0x1bea04cc0470b42 0x2763d682570a5a) (w 0x2744f8805b0f31 0x1e043d6879d0c8e 0x176418f8c7880b7 0x2d24115813700b6))))) (q (q (q (q (w 0x2644918383012e 0x141c02385a1008a 0x2ac0a7803d0376 0x39436d4047816e) (w 0xe0c2d0804504ba 0xe0406b405b8f3e 0x72c3ec8115062a 0x1a412e8b73040a)) (q (w 0x1140b685990a06 0x6ec115813b0b42 0xf405580b700b6 0x1a408880470a0e) (w 0x4a04cc5070a06 0xc5417c88b30472 0x2dc023805b04de 0x4e283803d0156))) (q (q (w 0xb2435083010325 0x2a4c381821b15b2 0x140c0098045000e 0x53c3f780ab0c8e) (w 0x141c04c80fb0f66 0x92412d81508027 0x141c0a78099008e 0xaac00c409d8026)) (q (w 0x1c381821b0186 0x1fbc0098789013a 0x141c04c87e70eb2 0x53c323803d0a06) (w 0xe1a009c0b70156 0x1f6418a801994ce 0x1a45a481cb0a76 0x16c00984e50a06)))) (q (q (q (w 0xf402380ab016e 0x67204cc5990a0e 0x249c0e5853b0702 0x18e471180450b1e) (w 0x13ac04c8721062e 0x11c02d801309ca 0x141c03480ab016e 0x2232009c03d0a06)) (q (w 0x211c16c8d590976 0xa541c38b95033a 0x96c49387b3026a 0x139458287c50492) (w 0x13ac3908317142e 0x11e28385030fca 0x30940fa80190711 0xc5c31c858b008e))) (q (q (w 0x6ec27284eb0e42 0x1a40e587e50f8a 0x38200cc5030a0e 0x4c0dd8069059a) (w 0x882023c5030a0e 0x140c3f2804702ea 0x6627880190a0e 0x17fc16681a90f11)) (q (w 0x141c2818069058e 0x643cf8013053e 0x2d341c340198a0e 0x9244e44047863e) (w 0x1974204817680b7 0x1f9c127824b00b6 0xaec0ac405b8eb2 0x16c42a81cd01aa)))))) (q (q (q (q (q (w 0xb343c480fb00ce 0x1e7c14f82c70bfe 0x1f14009803d00d2 0x1c38180450fca) (w 0x16e28385030032 0x2ebc63184850c35 0x341442081db11ee 0x16e16a850700b6)) (q (w 0x1a402d82c701c1 0x140c28380130376 0xb3433087ee80b7 0x6ec034806700b6) (w 0x6402287e50026 0x1e2200cc5070a06 0x141c034801906f2 0x6600981bb0a06))) (q (q (w 0x38202dc4851151 0x55a033c1bb0026 0x77c3944099828a 0x299a04ec1090faa) (w 0x2d0c02380a18396 0xaf4281850700d2 0x17ec04e87e10e5e 0x140c28380690be6)) (q (w 0x159468c8662813b 0x1394275809c814b 0x282055c06703c6 0x1f8404e8b4d04f6) (w 0x141c03485f30e5e 0x1aa04ec0a50a06 0xdc05380a304aa 0x504332869306ea)))) (q (q (q (w 0xfdc17781770772 0x103c03e82b913e6 0x64009803d08de 0x12c28380690bf6) (w 0x1294281806701f6 0x203a01bc0ab0952 0x332035c21910de 0xaec08e8d1104c6)) (q (w 0x75c1228249039a 0x138c59083af00d6 0x1140018157087e 0x13a403c80890106) (w 0xe1fb84a900ca 0xdd400181470131 0xe25480650d26 0x34442ee82630b89))) (q (q (w 0x8d40e680450576 0xc2404b81ca80f3 0x1f6281850700d2 0x92403e8a6b0089) (w 0x13540e0806b00f2 0x13041b3801f075e 0xc04383f707ea 0x12c2f985fb0376)) (q (w 0x4c00c806701f6 0x140c2838069007a 0x194348813908de 0x12a427481310d8a) (w 0x1d92001c0ab094a 0x17cc27280030a26 0x1a403380ab0922 0xe0ff85030a0e))))) (q (q (q (q (w 0x93427083af00d5 0x95a00fc5fb0102 0x161c50782710b96 0x205c04e858f0196) (w 0x17cc08d80a50fc2 0x3ec025850700d2 0x5c1d7850300ce 0x1024179824d09c2)) (q (w 0x12a4001850d003e 0x6ec00c80670156 0x5e281850700d2 0x1d742b2825d0de1) (w 0x85c185406b91ba 0x11203cc1cd0426 0x1f61248a6b0eba 0x74403583670041))) (q (q (w 0x215410a8233008a 0xb1408f81c300fa 0x49c04380790576 0x51c0a2813f00ba) (w 0x6ec00f80170292 0xdc2f985ff0bf6 0x4c03380fb0096 0x140c2838069007a)) (q (w 0x12a425281390a1a 0x102c0b2868b0cf6 0xe05580190006 0xc3af80a50ec9) (w 0x1a403385f30bf6 0xdea001c5030a0e 0xc04881990bf6 0x141c03480670bfe)))) (q (q (q (w 0x16c5fa40038a06 0x19f4600401783ae 0x5642f684850962 0x20343e882d504ca) (w 0x17fc001878f0be6 0x140c283806900ce 0x1c16d80168007 0x654384401f8a06)) (q (w 0x123c06e832c8043 0x20f443584bd070a 0x84003810d05b6 0x140c2838069014a) (w 0x8600180130376 0x4c0dd80d101c1 0x140c003836b0042 0x94c3874037821a))) (q (q (w 0x141c0348021006e 0x8600180130a06 0x2d5201bc3790df1 0x1a40cc85ff0122) (w 0xdc03385030a0e 0x6ec00980030042 0xe281850700d2 0x1ffc40282d5002d)) (q (w 0xde43c685fb0be6 0x141c03481bb0026 0x4c07085030006 0x29440240178376) (w 0x5342fd85f30ffe 0xde43c68017008a 0x4c0dd850700d2 0xe28180030032))))))))) (q (q (q (q (q (q (q (q (w 0x4e0ec831301ad 0x1f9412c814d0089 0xcf41cf87a2802f 0x17fc07a801701be) (w 0x1c1c4f480fb031a 0x1d0c0bd806300ea 0x324014833a802f 0x1a200cc74302f6)) (q (w 0x1d0c0a48507018a 0x246c54340218a06 0x141c0dd802101c2 0x2a1c07040218a06) (w 0x5c00387cd19d2 0x843d1831300d2 0x6ec001801914ea 0x66281850700d2))) (q (q (w 0x1c54380970f49 0x1a40dd8003002e 0x1e3407085070a06 0x6628181bb0032) (w 0x1ffc3c6801f1009 0x5c2fd85ff0be6 0x140c03481bb0006 0x974175401f8a0e)) (q (w 0x5c00f8019000e 0x141c03481bb0006 0x6d417d40178a06 0x2c0bd8b1504ea) (w 0x2d2005c0170006 0x209c01a80710472 0x4bc4c18c350906 0xed4075810b007e)))) (q (q (q (w 0x2c540478a7511de 0x5c001817b05d6 0x2e0058503000e 0x2c50b8b1514e9) (w 0x140c003800302f6 0x9644f881fa8017 0x7e0bd833b0033 0x86085803f1305)) (q (w 0x1c00f825d0901 0xa600180170a06 0x22541478a9b06c9 0xd606d88270266) (w 0x33c029817300e2 0x3ac240800b02f6 0x7c0c087b114ea 0x140c0018017000e))) (q (q (w 0x1cc5158364806f 0x5ec010889511de 0x3ac014848111a2 0x141c3d8818114ea) (w 0xdc2818007003e 0x15340018017031e 0x7c0c787b1006e 0xc2818017000e)) (q (w 0x400140218052 0x41c01a40018a06 0x33c029817300e2 0x3ac010873d0002) (w 0x120453a800b02f6 0x140c00b8007003e 0x3b41b240018006 0x5bc1d883e30086))))) (q (q (q (q (w 0x22c1e980c7016a 0x4008800f00da 0x7c53a84810052 0x1c00b800302f6) (w 0x641af40018a06 0xc7c53a400b800e 0x140c00b80010016 0x6243a640018006)) (q (w 0x1ac437d400b8e1e 0x1a2008c301061e 0x18c0ae800b04a6 0x5c00185070a06) (w 0x62438181230002 0x18c00b817b0a0e 0x2e28180030002 0x400581d30de9))) (q (q (w 0x6e2000c003002e 0x382001c28f0506 0xc3c05e400b8a76 0x6646d80e0802f) (w 0x75200fc2e90425 0xd9c0b540218066 0x3bc1b583968053 0x14241f68220806b)) (q (w 0xde0008c7f0922 0x4490817d0519 0x1c1c0ae815a807b 0x41588112807f) (w 0x1c140d8870e8087 0xde02080368097 0x1c8c00086990035 0x14243a080330556)))) (q (q (q (w 0x14e00087f10036 0x16e01b800104ed 0x311a028c0510f31 0x176188858f0812) (w 0x1572033c0371095 0xd9c5a481cb0eea 0x1ae21c832108e6 0x24e4437858f12b5)) (q (w 0x4284806b0432 0x1ce416480fb0e72 0x16c03380f701f6 0x10c02980010562) (w 0x2fa4130406b806e 0x311c1ff83fb0842 0x22aa038c08d0b1e 0x1d243ba8dc5172e))) (q (q (w 0x1ce000803305ce 0x16c0358b090e85 0x73a029c03700a6 0x19c01d405b8002) (w 0x14e0008053099a 0x74c3a180f71985 0xdc0008053015a 0x404155872280a7)) (q (w 0xdc03487410066 0x14c000801b0f92 0x1d6272833280d7 0x229415582a90e5e) (w 0x14c01b80010bee 0x1a40e380e100d6 0x430f407980a6 0xaac080872e80fb)))))) (q (q (q (q (q (w 0x3840fb834f0bee 0x71c03e80790066 0x14c01b800100d2 0x311a035c06b01f6) (w 0x48203bc58f00ee 0xbb407183030cfe 0x4c40a9826b0cd2 0x10d421d83d70d02)) (q (w 0xe2c23b81e300ca 0x1eb40a489db03c2 0x1f043b2880d0532 0x1d3407b82ab01f6) (w 0x1e4019810080f3 0x1a43a682ab0e5e 0x19143f080010ff6 0x3dc02840798c8e))) (q (q (w 0x6c07d80390e72 0x794188407d8002 0x2400140818c8e 0x202041c15f06d6) (w 0x206000801b006e 0x1f202ec2c900b9 0x1ac03c86470102 0xa2a03ec03700a6)) (q (w 0x137c040c5d90866 0x21e275813f0d42 0x1c8c16f830115b1 0x1ed43a082c9010e) (w 0x21e0fb834f01f6 0xb2458180810511 0x2b6418081a68103 0x4019805d00e6)))) (q (q (q (w 0x1a401980870102 0xce00086450c8e 0x11403d82051239 0xcc0b480230072) (w 0x1ac03c80fb00fa 0x2c2019c03700a6 0x1d0a01cc001113e 0x1fc402980390102)) (q (w 0x3ec3db88050002 0xe9411840398066 0x1d0c07b847906ce 0xb24000889f0fe2) (w 0x1ae07d87b7100a 0x3dc23c854503d1 0x43f887ff0e86 0x24440418a8680e7))) (q (q (w 0x14c01b807300d6 0x20141648001113e 0xcc01c80fb0f6e 0x382019c0fb00c6) (w 0x40944039832e 0x154105406b8066 0xec426803900d6 0x1d3201cc0330002)) (q (w 0xec42680558452 0xeb2039c0010066 0x1e601b890d0bb2 0x82a03dc1bd17d5) (w 0x1cc03588a100f2 0x213400c80330072 0x6600080330076 0x58435b85450ac1))))) (q (q (q (q (w 0x78c21a84e90272 0x276c0f0838b08ee 0xb0c165878f0e6a 0x1ae15680d28073) (w 0x78a01cc03b0072 0xaac397807380ea 0x401c40798e9a 0x14c01b84cd00f2)) (q (w 0x4019803b109a 0x15200cc0190073 0x401d884d00ba 0x89402240558066) (w 0x1e5c16c82f7054e 0xea03cc77f0fc2 0x133403c800100ba 0x64000803b109a))) (q (q (w 0x2a202ac0550066 0x10340f1405d909a 0x213401b805d0cc2 0xcc3bf80010076) (w 0x464153405d80aa 0x205c6e2802b05b2 0x1dfc01d884d0f2e 0x7aa015c001099a)) (q (w 0xac000803b109a 0x1540198019006e 0x1fc39c402b80ba 0xcc01d884d0452) (w 0xe401580190002 0x24c00b81b28033 0x151c0f4401784b6 0xd9c03d87ff054e)))) (q (q (q (w 0xb0c34d802b82d6 0xa403d403981f2 0xec07c802a8053 0xae3c682c30002) (w 0x1c94180817f127d 0x1d0c17f80b913a2 0x244454380310f6e 0x3843e687a30056)) (q (w 0xec3c682c30072 0xbdc022402b8002 0x1f3400e87ff0b3e 0x17600e87a480ab) (w 0x11413480171b39 0x1edc00e87ff0b3e 0x2134070805d00aa 0x156a00bc0010076))) (q (q (w 0x7141ff8beb1426 0x2acc15389d106ce 0x1edc3a180f90586 0x24440748a870062) (w 0xe4070802b002e 0x64402878d0586 0xec4268053006e 0x74c00bc0010066)) (q (w 0x23cc03f80628033 0x167c3f9401d8002 0xac01487fe8057 0x74070817b00c6) (w 0x6440282c301f2 0xec4268017031a 0x7602980010066 0x3c4488803100c5))))))) (q (q (q (q (q (q (w 0x213400b8019003a 0x10400080330076 0x44258704802f 0x58200cc017006e) (w 0x78c21a84e905c6 0x7841c5840908ee 0x6400ec5f708f2 0xdc00087050e1e)) (q (w 0x13944934029802e 0x10e437d814909be 0x2ebc00080170e0a 0x1bd407782bb0566) (w 0x426681c7002e 0x1a8427e804c8057 0x311c641893f0de6 0xac038858f0df6))) (q (q (w 0x17dc38080370872 0x5c37e87050e1e 0x119c159402b8002 0x5c26680ef0576) (w 0xdc01580770002 0xa400b86fd0e1e 0x438380850a12 0xa602080170dfa)) (q (w 0x1422015c1ab08ed 0x64400e40318002 0xdc37a84cd0292 0x3ec37c870f0e0a) (w 0x1fc37d80410e0e 0x110400b80010052 0x5e200ec0290082 0x4382870f0bee)))) (q (q (q (w 0x5c00e832f0e16 0x371401a87088053 0x1c0c00c82010b2e 0x1c1402087070052) (w 0x1bf4385870f0002 0x6600b801d065e 0x139427583330de5 0x1c1c00c803703c6)) (q (w 0x5c37e8041010a 0x74197804a8033 0x22fa014c001002e 0x2fac37982bb0022) (w 0x369c38383fd0556 0x1c24381825b0a0a 0xdc2cb85991b8a 0x72c37c870b0e1e))) (q (q (w 0x5c26686f5003a 0xa400c80fb0002 0x12c03f86f68023 0x400b801d0032) (w 0xcdc15d806a8053 0x4438785f7063a 0xaac3798dc504b6 0x1bd401b85050e0e)) (q (w 0x166438180010e0a 0x6400e870b0052 0x36746e24011802e 0x5c00e870b0052) (w 0x46008817b0032 0x15942aa82d50c39 0x5e00087c90076 0x142400b81cb017d))))) (q (q (q (q (w 0xada00bc00107da 0x26c3f882ab0d32 0xdc00b87e30a0a 0x6c01d82b50022) (w 0x5e08980010bfa 0xaac04d81010e45 0xdc02087f10a12 0x1f2400d803b0022)) (q (w 0x4200cc0170002 0xa600b801d8342 0x139401e82a90f01 0x1e1c18f83330536) (w 0xdc3c682ab0e2e 0xa402080110c0a 0x942014c019002e 0xdc079828d0866))) (q (q (w 0xa400c80170022 0xdc525801a802f 0x3dc03340198002 0x4400c81a08053) (w 0x32dc2b880028033 0x6c52581a501ee 0xdc00b86470002 0x1443db40338022)) (q (w 0x9c15f82a4806b 0xc0dc861b04c6 0x191c01b84770866 0xcc01a8011034a) (w 0x6c00c8a4b01ee 0xdc00b86470002 0x341c640038082 0x4400082d5175e)))) (q (q (q (w 0x1e2c6858876801b 0x1fd42cf8045040a 0x26c00087a105aa 0x142400880371496) (w 0x5c00682190002 0x121c15940198006 0x377c02282d509a2 0x9bc00682190a76)) (q (w 0x6428280110002 0xea006c003002e 0x36000800d0052 0x4401b85710519) (w 0x740008d310076 0x3400180170c8e 0x3600081828007 0x18c00181f90021))) (q (q (w 0x349c00840038082 0x2c3437940038006 0x440f184e509d6 0xc38380370006) (w 0x1040018011007e 0x75c02c80e08007 0xc003800105b6 0x13c00081850086)) (q (w 0x6c43a8e5e8023 0x11f200bc0030002 0x75c4788019812a 0x212a00ec003000e) (w 0x3bc475801b0cda 0xc24202836b08fa 0x75c478801d0396 0x7600180070002)))))) (q (q (q (q (q (w 0xec3368c490f01 0x2d240f140298002 0x40c01540338932 0x2332015c1031302) (w 0xac0f184e50e2a 0xa410280250932 0xec3238003000e 0x40088031003a)) (q (w 0x52c1b984de8057 0x295413a8d1b0276 0x126421c87e1004a 0x401d8003000e) (w 0x52c62184de806b 0xde13a8d1b0276 0x285c61a81b703e1 0x224c52a8ceb1166))) (q (q (w 0xc5402d80ef006e 0x72c6b78029006a 0x191400180070056 0xec21c87870122) (w 0x40088031003a 0xec32280351892 0xac0e58d6f0002 0x740148003000e)) (q (w 0xa00ec0110062 0xa60eb88f10032 0x169c1b8890f0c69 0xae0e588671b4e) (w 0xc00381d70052 0x203403284de8053 0x126424b84390292 0xcc3cb4035805a)))) (q (q (q (w 0xdc624802c806f 0x87c2b785a3006a 0x19142a18003000e 0xa4000802d07da) (w 0xd60088031003a 0x40c13384390b25 0xde000802d1132 0x10e464180470e2d)) (q (w 0x40168c490f0e 0xd40e5803712fa 0xc400e80290c8e 0x114401b401d8022) (w 0xa6000802d1132 0xc00387cd0031 0xc00381d70056 0x1e8c014884a8033))) (q (q (w 0x40c0018007022e 0xa600087f10f1a 0x11c1c388fb0c9d 0x1fc421c87cd062a) (w 0xdc425402b8002 0x72c4be802b0f46 0x1e3444e81030052 0x743f887b70032)) (q (w 0x4432386450002 0x8745c540198062 0x6400ec00307de 0x14ac2c940298062) (w 0x99c08184390b8e 0x15940968b8a8057 0xec014802d8396 0x1c00080190352))))) (q (q (q (q (w 0xcc3a040198006 0xa600c87430002 0x285c00a814b00bd 0x1cdc1ca87110626) (w 0x35bc00087410e7a 0x1cf402340158396 0x25f400a8c830e22 0x1c3a680290396)) (q (w 0xc421c87430006 0x5600080190e82 0x540168031003a 0x5600080190e82) (w 0x1c0378a411b9d 0x542408a750006 0x6b401581e68033 0x1c00c8a310062))) (q (q (w 0x4432386450006 0x542408001015a 0xedc43e80128033 0x4e00180070002) (w 0x4c51882670b25 0x35bc0f384390206 0x72c2cc88d1035a 0xc003801913f6)) (q (w 0x405680110c8e 0x54059848114ea 0x2f841fe84b48027 0x97421083b70eaa) (w 0xc00380930002 0x5401884810033 0x84200ec031003a 0x24c12180bb00da)))) (q (q (q (w 0x74472825d0842 0x120400987390092 0x4400a817b14ea 0xea008c003000e) (w 0x2f02009c001002e 0x21bc1d78b4309ca 0x864018878b0026 0x4e00180070022)) (q (w 0x2a00ac92716b9 0x139400a400b856a 0x5642584df01de 0x204a00bc1490006) (w 0x5c248849904ca 0x6c3a384390f4e 0xcbc00640178002 0x52006c0110026))) (q (q (w 0x10e419780030932 0x11c11140158292 0x5440b8b510ad6 0x24e43fe87d90872) (w 0x4400b800d0b2e 0x400d8013065e 0x5407482f4802b 0x4c00080110036)) (q (w 0xcbc000800a802b 0x43d080e08017 0x1b041018024802f 0x318c06c89d6803b) (w 0x124424c801d1466 0x212c0018e5f020a 0x5c0108e5f01de 0x415a832f0016)))))))) (q (q (q (q (q (w 0x382005c003000e 0x54005801781d2 0xcbc0008011056a 0x165c40b400b8026) (w 0x165c3c940159026 0x7649c84890206 0x124424c80af0029 0xec29d801d1096)) (q (w 0x44009800d0002 0x4415a80170016 0x2e0008013065e 0x108404f800f0421) (w 0x2a006c00317c2 0xc6c19a400b8082 0x2e0058003001f 0xc0058041000d))) (q (q (w 0xc00780068017 0x2c0308002801f 0x1c5c27582a88023 0x1814323878d0f02) (w 0x400880138036 0x4aa00ac003000e 0x1c643d682ab0922 0x2c00187a30756)) (q (w 0x22642a440178002 0x1aa00ec0010e2e 0x86092872f0932 0x7fc0df880d02cd) (w 0xaac64c82c110aa 0x8417f830509d6 0x400d800b003a 0x69465b401d826e)))) (q (q (q (w 0x86005800305c2 0x7444e82ff0e49 0x4400b8021003b 0x540118003000e) (w 0x6bc0dc40158016 0xc1ad819b0012 0x8ec2d840098016 0x36242c883c1080e)) (q (w 0x2acc3468367127e 0x9c2618b89000a 0x7409581a50922 0x6c0018007002e) (w 0x2400980e1050e 0x2c0348023002a 0x7c1d540138002 0x71c1b7820b1ba2))) (q (q (w 0x6c0118013032e 0x4e00580690002 0x1eb400580750641 0x4c3d180010036) (w 0xebc1918406802b 0x106c2b389cd0ab6 0x11c272832b06ee 0x1c0058333035e)) (q (w 0x5400582870006 0x5600580690026 0x6bc63c868d0655 0x5e005831f0666) (w 0x5a00ac0150026 0x4e00980150042 0xc00380190019 0x15c0bd8069001b))))) (q (q (q (w 0x12040b180b30016 0x5600980030002 0x9740b840178042 0x6942618005106e) (w 0x2c00181a10256 0x12040598015002e 0x1a400180070026 0xc1401740058016)) (q (w 0x1cc38840138e72 0x1c00580110026 0x1d0c3a684990006 0x14000801b0e6e) (w 0xc7c63c8938800f 0x4c38881af0cc2 0x2c03480070012 0x229c07e87370e72))) (q (w 0x1e00280010e9a 0x15c24081630019 0x4001800702f6 0x1439e800b00d2) (w 0xc00281f88007 0xc645c94003801e 0x2c0008315035e 0x410006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h45 h79 h90 h95 h109 h119 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082973 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1048,(R u111 Z1995 111),(R u63 Z3035 63)⟩,⟨Z314,Z1280,Z2200,Z3553⟩,⟨Z530,Z1500,(R Z2377 u109 109),Z3927⟩,⟨Z780,Z1792,Z2745,Z4034⟩⟩,⟨⟨(R Z113 u131 131),Z1132,(R u120 Z2047 120),(R u63 Z3135 63)⟩,⟨Z353,(R (R Z1362 u31 31) u155 155),Z2233,Z3661⟩,⟨(R Z588 u140 140),Z1606,(R u111 Z2466 111),Z3949⟩,⟨Z814,(R u98 Z1836 98),(R u63 Z2826 63),Z4054⟩⟩,⟨⟨Z176,(R (R Z1177 u95 95) u119 119),Z2088,(R u63 Z3234 63)⟩,⟨Z406,Z1401,Z2262,Z3824⟩,⟨Z624,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),(R Z3970 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R Z2934 u185 185),Z4077⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1229 u84 84) u86 86),(R u98 Z2148 98),Z3355⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 Z1436 90),(R (R (R u45 Z2300 45) u47 47) u173 173),Z3905⟩,⟨Z700,(R u98 Z1736 98),(R Z2670 u56 56),Z4007⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1937 98),Z2994,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2011,Z3081⟩,⟨Z320,(R u90 (R u82 Z1323 82) 90),(R u111 Z2209 111),Z3602⟩,⟨Z546,Z1514,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3934⟩,⟨Z784,Z1799,(R (R Z2752 u119 119) u125 125),Z4038⟩⟩,⟨⟨(R u65 Z125 65),Z1142,(R u120 Z2054 120),(R u63 Z3139 63)⟩,⟨Z382,(R (R Z1367 u31 31) u155 155),Z2241,Z3729⟩,⟨Z598,(R (R Z1628 u31 31) u160 160),(R Z2487 u128 128),Z3955⟩,⟨Z819,(R u98 Z1840 98),(R u120 Z2901 120),Z4060⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1182,(R Z2115 u109 109),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191)⟩,⟨(R u1 Z424 1),Z1413,Z2268,Z3849⟩,⟨(R u45 Z634 45),(R u98 (R u65 Z1689 65) 98),Z2613,(R Z3976 u79 79)⟩,⟨Z924,(R Z1900 u109 109),Z2946,Z4082⟩⟩,⟨⟨Z261,(R Z1256 u26 26),(R u98 Z2157 98),Z3417⟩,⟨Z489,Z1454,(R u45 Z2331 45),Z3910⟩,⟨Z711,Z1751,Z2681,Z4018⟩,⟨(R u18 Z973 18),(R u98 Z1949 98),(R u90 Z3001 90),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4155,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1074 u81 81) u86 86),Z2026,(R Z3096 u188 188)⟩,⟨Z333,(R u90 (R u82 Z1331 82) 90),Z2223,Z3633⟩,⟨Z558,(R u126 Z1530 126),(R (R Z2456 u47 47) u176 176),(R Z3940 u79 79)⟩,⟨Z789,(R u34 Z1811 34),(R u120 Z2782 120),Z4044⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1151 u31 31) u151 151),Z2059,(R u126 Z3223 126)⟩,⟨Z398,(R (R Z1389 u95 95) u123 123),Z2252,Z3774⟩,⟨Z613,Z1644,Z2512,(R Z3961 u79 79)⟩,⟨Z823,(R u45 Z1854 45),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4066⟩⟩,⟨⟨(R u65 Z221 65),Z1188,(R u34 Z2122 34),Z3317⟩,⟨(R u65 Z441 65),(R u90 Z1421 90),Z2273,Z3895⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1714 34),Z2623,Z3983⟩,⟨Z939,(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z4089⟩⟩,⟨⟨Z288,(R u90 Z1264 90),Z2173,Z3491⟩,⟨Z513,(R (R Z1473 u31 31) u157 157),Z2344,Z3916⟩,⟨Z719,Z1764,Z2716,Z4022⟩,⟨(R u18 Z984 18),Z1970,(R u126 (R u90 Z3010 90) 126),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4165,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1088 18),Z2041,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z348 u79 79),Z1341,Z2229,Z3642⟩,⟨(R Z564 u79 79),(R u90 Z1538 90),(R (R Z2460 u47 47) u176 176),Z3945⟩,⟨Z793,(R u34 Z1815 34),(R u63 Z2820 63),Z4050⟩⟩,⟨⟨Z159,Z1156,(R u45 Z2076 45),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),Z2257,Z3800⟩,⟨Z617,(R (R Z1655 u95 95) u128 128),(R (R Z2539 u81 81) u114 114),(R Z3966 u79 79)⟩,⟨(R Z828 u79 79),(R u45 Z1867 45),Z2919,Z4071⟩⟩,⟨⟨(R u65 Z232 65),Z1216,(R u34 Z2131 34),Z3325⟩,⟨(R u65 Z449 65),Z1427,(R u45 Z2284 45),Z3901⟩,⟨(R Z694 u142 142),(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3993⟩,⟨Z962,(R u34 Z1918 34),Z2965,Z4094⟩⟩,⟨⟨Z300,(R u90 Z1271 90),(R (R Z2195 u47 47) u171 171),Z3500⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),Z2370,Z3923⟩,⟨Z723,Z1779,(R Z2726 u181 181),Z4028⟩,⟨Z1032,(R (R Z1984 u47 47) u167 167),(R u63 Z3025 63),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4138,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1063,(R u111 Z1999 111),(R u63 Z3036 63)⟩,⟨Z315,(R u90 (R u82 Z1316 82) 90),(R u111 Z2201 111),Z3559⟩,⟨Z531,Z1502,(R u127 (R u111 Z2414 111) 127),Z3928⟩,⟨Z781,Z1794,(R (R Z2747 u119 119) u125 125),Z4035⟩⟩,⟨⟨(R u65 Z115 65),Z1133,(R u120 Z2051 120),(R u63 (R u45 Z3136 45) 63)⟩,⟨(R Z375 u136 136),(R (R Z1363 u31 31) u155 155),Z2235,Z3670⟩,⟨(R Z590 u140 140),Z1617,(R u111 Z2468 111),Z3950⟩,⟨Z815,(R u98 Z1837 98),(R Z2829 u56 56),Z4056⟩⟩,⟨⟨Z185,(R (R Z1179 u95 95) u119 119),Z2093,(R u63 Z3237 63)⟩,⟨(R u1 Z414 1),Z1404,Z2265,Z3842⟩,⟨(R u45 Z628 45),(R u34 (R u1 Z1666 1) 34),Z2594,(R Z3972 u79 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z1888,(R Z2935 u185 185),Z4079⟩⟩,⟨⟨Z244,Z1235,(R u98 Z2151 98),Z3375⟩,⟨(R (R Z484 u2 2) u26 26),Z1439,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3906⟩,⟨Z701,(R u98 Z1739 98),(R Z2673 u56 56),Z4011⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1942 98),(R u90 Z2995 90),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1070 u81 81) u86 86),Z2013,(R Z3092 u188 188)⟩,⟨Z329,(R u90 (R u82 Z1325 82) 90),Z2211,Z3604⟩,⟨Z547,(R (R Z1525 u26 26) u62 62),Z2435,Z3935⟩,⟨Z785,(R u34 Z1800 34),Z2753,Z4039⟩⟩,⟨⟨(R u65 Z126 65),Z1145,Z2055,(R u63 (R u45 Z3140 45) 63)⟩,⟨Z384,Z1370,Z2242,Z3730⟩,⟨Z600,(R (R Z1629 u31 31) u160 160),Z2488,Z3956⟩,⟨Z820,(R u98 Z1841 98),(R u120 Z2904 120),Z4062⟩⟩,⟨⟨Z194,Z1184,(R Z2116 u109 109),(R u63 Z3270 63)⟩,⟨(R u1 Z426 1),Z1414,Z2269,Z3854⟩,⟨Z650,(R u98 (R u65 Z1692 65) 98),(R Z2615 u179 179),(R Z3978 u79 79)⟩,⟨Z934,(R Z1903 u109 109),Z2947,Z4085⟩⟩,⟨⟨(R Z272 u2 2),(R Z1259 u26 26),(R u98 Z2160 98),Z3418⟩,⟨(R u90 Z497 90),(R (R Z1469 u31 31) u157 157),(R u45 Z2333 45),Z3912⟩,⟨Z713,Z1752,(R u120 Z2690 120),Z4019⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),(R u126 Z3003 126),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1077 18),Z2029,Z3111⟩,⟨Z336,(R u90 (R u82 Z1332 82) 90),Z2224,Z3637⟩,⟨(R Z560 u79 79),(R u90 Z1532 90),(R (R Z2457 u47 47) u176 176),Z3941⟩,⟨Z790,(R u34 Z1812 34),(R u126 Z2787 126),Z4045⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1153 u31 31) u151 151),Z2064,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z399,(R (R Z1390 u95 95) u123 123),Z2253,Z3793⟩,⟨Z614,Z1646,Z2525,(R Z3963 u79 79)⟩,⟨(R Z825 u79 79),Z1855,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4067⟩⟩,⟨⟨(R u65 Z225 65),Z1190,(R u34 Z2125 34),Z3318⟩,⟨(R u65 Z443 65),(R u90 Z1423 90),Z2275,Z3896⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1715 34),Z2624,Z3985⟩,⟨Z941,(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z4091⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1265 90),(R (R Z2191 u47 47) u171 171),Z3493⟩,⟨Z517,Z1478,(R u126 Z2367 126),Z3918⟩,⟨Z720,Z1769,(R Z2721 u181 181),Z4023⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u167 167),(R u63 Z3019 63),Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1093 18),(R u120 Z2043 120),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z350 u79 79),Z1343,Z2230,Z3644⟩,⟨Z565,(R u126 (R u90 Z1539 90) 126),(R u111 Z2462 111),Z3946⟩,⟨Z795,(R u98 Z1826 98),(R u63 Z2821 63),Z4051⟩⟩,⟨⟨(R Z164 u2 2),Z1158,(R u45 Z2077 45),(R (R u126 Z3229 126) u128 128)⟩,⟨Z403,Z1394,Z2258,Z3817⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),(R Z3967 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,Z2922,Z4073⟩⟩,⟨⟨(R u65 Z233 65),(R u120 Z1217 120),(R u34 Z2132 34),Z3327⟩,⟨(R u65 Z450 65),Z1430,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3902⟩,⟨(R Z695 u142 142),(R u98 Z1730 98),(R (R Z2645 u119 119) u123 123),Z3995⟩,⟨Z963,(R u34 Z1923 34),(R (R Z2990 u26 26) u62 62),Z4097⟩⟩,⟨⟨Z308,Z1273,(R (R Z2196 u47 47) u171 171),Z3506⟩,⟨Z524,(R (R Z1496 u95 95) u125 125),(R u126 Z2371 126),Z3924⟩,⟨Z777,Z1780,Z2732,Z4029⟩,⟨Z1037,(R u111 Z1986 111),(R u63 Z3029 63),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4139,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1064,(R u111 Z2002 111),(R u63 Z3037 63)⟩,⟨Z317,(R u90 (R u82 Z1319 82) 90),(R u111 Z2203 111),Z3581⟩,⟨Z541,Z1503,(R u127 (R u111 Z2416 111) 127),Z3929⟩,⟨Z782,Z1795,(R (R Z2748 u119 119) u125 125),Z4036⟩⟩,⟨⟨(R u65 Z117 65),Z1136,Z2052,(R u63 Z3137 63)⟩,⟨(R Z377 u136 136),(R (R Z1364 u31 31) u155 155),Z2236,Z3690⟩,⟨Z596,Z1624,(R u111 Z2470 111),Z3952⟩,⟨Z816,(R u98 Z1838 98),(R u120 Z2897 120),Z4057⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z1180 u95 95) u119 119),Z2106,(R u63 Z3238 63)⟩,⟨(R u1 Z415 1),Z1411,Z2266,Z3847⟩,⟨(R u45 Z631 45),(R u34 (R u1 Z1668 1) 34),Z2600,(R Z3973 u79 79)⟩,⟨Z917,Z1894,(R Z2937 u185 185),Z4080⟩⟩,⟨⟨Z247,Z1247,(R u98 Z2152 98),Z3380⟩,⟨Z486,(R Z1445 u84 84),Z2329,Z3907⟩,⟨Z702,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u120 Z2678 120),Z4013⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R u126 Z2997 126),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1071 u81 81) u86 86),Z2016,(R Z3093 u188 188)⟩,⟨Z330,(R u90 (R u82 Z1328 82) 90),(R u111 Z2214 111),Z3613⟩,⟨Z548,(R u90 Z1527 90),Z2446,Z3937⟩,⟨Z786,(R u34 Z1801 34),(R (R Z2779 u56 56) u62 62),Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1148,(R u120 Z2056 120),(R u126 Z3220 126)⟩,⟨Z391,Z1375,Z2247,Z3756⟩,⟨Z610,(R (R Z1630 u31 31) u160 160),Z2499,Z3958⟩,⟨Z821,Z1850,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4063⟩⟩,⟨⟨(R u1 Z213 1),Z1185,Z2117,(R u63 Z3271 63)⟩,⟨(R Z429 u137 137),(R Z1416 u26 26),Z2270,Z3866⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),(R Z2616 u179 179),(R Z3979 u79 79)⟩,⟨Z935,Z1905,Z2958,Z4086⟩⟩,⟨⟨Z275,(R Z1260 u26 26),Z2166,Z3488⟩,⟨Z498,(R (R Z1470 u31 31) u157 157),(R u45 Z2338 45),Z3913⟩,⟨Z715,Z1754,(R (R Z2697 u84 84) u114 114),Z4020⟩,⟨(R u18 Z981 18),Z1958,(R u126 (R u90 Z3004 90) 126),Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4159,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u18 Z1081 18),(R Z2034 u56 56),Z3117⟩,⟨Z342,(R u90 (R u82 Z1334 82) 90),Z2226,Z3639⟩,⟨(R Z561 u79 79),(R u126 (R u90 Z1533 90) 126),(R (R Z2458 u47 47) u176 176),Z3943⟩,⟨Z791,(R u34 Z1813 34),(R u126 (R u120 Z2793 120) 126),Z4047⟩⟩,⟨⟨Z139,(R (R Z1154 u31 31) u151 151),(R u45 Z2065 45),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z400,(R Z1391 u123 123),Z2254,Z3794⟩,⟨Z615,Z1649,(R (R Z2537 u81 81) u114 114),(R Z3964 u79 79)⟩,⟨(R Z826 u79 79),(R u45 Z1860 45),(R (R u120 Z2911 120) u128 128),Z4068⟩⟩,⟨⟨(R u65 Z226 65),Z1196,(R u34 Z2126 34),Z3321⟩,⟨(R u65 Z446 65),(R u90 Z1424 90),(R u45 Z2281 45),(R Z3897 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1720 34),Z2630,Z3987⟩,⟨Z960,(R u34 Z1912 34),(R Z2962 u123 123),Z4092⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 Z1267 90),(R (R Z2192 u47 47) u171 171),Z3495⟩,⟨Z518,Z1479,Z2368,(R Z3919 u79 79)⟩,⟨Z721,Z1770,(R Z2722 u181 181),Z4025⟩,⟨Z1023,(R (R Z1982 u47 47) u167 167),(R u63 Z3023 63),Z4118⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1094 18),Z2044,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z351 u79 79),Z1345,Z2231,Z3645⟩,⟨Z581,(R u126 Z1542 126),(R u111 Z2463 111),Z3947⟩,⟨Z796,(R u98 Z1827 98),(R u63 Z2823 63),Z4052⟩⟩,⟨⟨(R Z165 u2 2),Z1161,Z2080,(R u63 Z3232 63)⟩,⟨Z404,Z1399,Z2259,Z3818⟩,⟨Z621,(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),(R Z3968 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u45 Z1872 45),Z2928,Z4074⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z1218 120),(R u34 Z2137 34),Z3328⟩,⟨(R u65 Z452 65),(R u90 Z1432 90),(R (R (R u45 Z2298 45) u47 47) u173 173),Z3903⟩,⟨(R Z696 u142 142),(R u98 Z1732 98),(R (R Z2646 u119 119) u123 123),Z3999⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1932 98),(R (R Z2991 u26 26) u62 62),Z4098⟩⟩,⟨⟨Z309,Z1274,(R u111 Z2197 111),Z3521⟩,⟨Z525,(R (R Z1497 u95 95) u125 125),(R u126 Z2374 126),Z3925⟩,⟨Z778,Z1789,Z2733,Z4031⟩,⟨Z1038,(R u111 Z1989 111),(R u63 Z3030 63),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4141,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,(R Z2007 u119 119),Z3071⟩,⟨Z318,(R u90 (R u82 Z1322 82) 90),Z2205,Z3582⟩,⟨Z542,Z1508,(R u127 (R u111 Z2425 111) 127),Z3931⟩,⟨Z783,Z1796,(R (R Z2750 u119 119) u125 125),Z4037⟩⟩,⟨⟨(R u65 Z118 65),Z1139,(R u120 Z2053 120),(R u63 (R u45 Z3138 45) 63)⟩,⟨(R Z378 u136 136),(R (R Z1366 u31 31) u155 155),Z2240,Z3697⟩,⟨Z597,(R (R Z1627 u31 31) u160 160),Z2476,Z3953⟩,⟨Z817,(R u98 Z1839 98),(R u120 Z2898 120),Z4059⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1181 u95 95) u119 119),(R Z2112 u109 109),(R u63 Z3241 63)⟩,⟨(R u1 Z423 1),Z1412,Z2267,Z3848⟩,⟨(R u45 Z633 45),(R u34 (R u1 Z1669 1) 34),Z2604,(R Z3975 u79 79)⟩,⟨Z922,(R Z1899 u109 109),(R Z2938 u185 185),Z4081⟩⟩,⟨⟨Z249,Z1248,(R u98 Z2154 98),Z3412⟩,⟨(R u90 Z488 90),Z1447,(R u45 Z2330 45),Z3909⟩,⟨Z706,Z1746,(R u120 Z2679 120),Z4017⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R u126 (R u90 Z2998 90) 126),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4153,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1072 u81 81) u86 86),Z2020,(R Z3094 u188 188)⟩,⟨Z332,(R u90 (R u82 Z1329 82) 90),(R Z2220 u123 123),Z3632⟩,⟨Z554,Z1529,Z2447,Z3938⟩,⟨Z787,(R u34 Z1810 34),(R u126 (R u120 Z2781 120) 126),Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1150 u31 31) u151 151),(R u120 Z2057 120),(R u126 Z3221 126)⟩,⟨Z396,Z1381,Z2250,Z3765⟩,⟨Z612,(R (R Z1631 u31 31) u160 160),Z2511,Z3959⟩,⟨Z822,Z1852,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4065⟩⟩,⟨⟨(R Z218 u133 133),Z1187,(R u34 Z2119 34),(R u63 Z3274 63)⟩,⟨(R u65 Z437 65),(R Z1418 u26 26),Z2271,Z3868⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1695 65) 98),(R Z2620 u179 179),Z3981⟩,⟨Z936,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z4087⟩⟩,⟨⟨Z282,(R u90 Z1262 90),Z2170,Z3489⟩,⟨Z512,(R (R Z1471 u31 31) u157 157),Z2342,Z3915⟩,⟨Z718,Z1763,Z2700,Z4021⟩,⟨(R u18 Z983 18),Z1961,(R u90 Z3007 90),Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R u18 Z1087 18),(R u120 Z2040 120),(R (R Z3118 u123 123) u128 128)⟩,⟨Z345,(R u90 Z1337 90),Z2228,Z3641⟩,⟨(R Z563 u79 79),(R u126 Z1536 126),(R (R Z2459 u47 47) u176 176),Z3944⟩,⟨Z792,(R u34 Z1814 34),(R u63 Z2817 63),Z4048⟩⟩,⟨⟨Z146,(R (R Z1155 u31 31) u151 151),(R u45 Z2070 45),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z401,(R (R Z1392 u95 95) u123 123),Z2255,Z3799⟩,⟨Z616,(R (R Z1654 u95 95) u128 128),(R (R Z2538 u81 81) u114 114),(R Z3965 u79 79)⟩,⟨(R Z827 u79 79),(R u45 Z1866 45),Z2912,Z4070⟩⟩,⟨⟨(R u65 Z231 65),Z1199,(R u34 Z2128 34),Z3324⟩,⟨(R u65 Z447 65),Z1426,(R u45 Z2282 45),Z3900⟩,⟨Z671,(R u34 Z1721 34),(R (R Z2641 u119 119) u123 123),Z3989⟩,⟨Z961,(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),Z4093⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R u90 Z1268 90),(R (R Z2193 u47 47) u171 171),Z3496⟩,⟨Z519,Z1490,(R u126 Z2369 126),Z3922⟩,⟨Z722,Z1778,(R Z2724 u181 181),Z4026⟩,⟨Z1025,(R (R Z1983 u47 47) u167 167),(R u63 Z3024 63),Z4119⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1129,(R u120 Z2045 120),(R Z3123 u128 128)⟩,⟨(R Z352 u79 79),Z1350,Z2232,Z3649⟩,⟨Z585,(R u126 (R u90 Z1545 90) 126),(R u111 Z2465 111),Z3948⟩,⟨Z797,(R u98 Z1828 98),(R u63 Z2824 63),Z4053⟩⟩,⟨⟨Z172,Z1167,(R u45 Z2083 45),(R u63 Z3233 63)⟩,⟨Z405,Z1400,Z2261,Z3823⟩,⟨(R u45 Z622 45),Z1659,(R u34 (R u18 Z2560 18) 34),(R Z3969 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1875,(R Z2933 u185 185),Z4076⟩⟩,⟨⟨(R u65 Z238 65),(R u120 Z1228 120),(R u98 Z2145 98),Z3353⟩,⟨Z459,(R u90 Z1433 90),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3904⟩,⟨(R Z697 u142 142),(R u98 Z1735 98),Z2647,Z4005⟩,⟨(R (R Z965 u81 81) u84 84),(R u98 Z1936 98),(R u126 Z2992 126),Z4099⟩⟩,⟨⟨Z310,Z1277,Z2198,Z3524⟩,⟨Z529,(R (R Z1499 u95 95) u125 125),(R u126 Z2375 126),Z3926⟩,⟨Z779,Z1791,Z2736,Z4032⟩,⟨Z1046,(R u111 Z1993 111),(R u63 Z3031 63),Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
