import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1884389) (lf 90119) (lf 90119)) (lf 11879653513) (lf 6241755211) (lf 139104933028021)) (node (lf 1187857) (lf 3288670225) (lf 14564368595) (lf 3195173)) (node (lf 1269787) (lf 3825655849) (lf 139103053766813) (lf 86871619387416)) (node (lf 2214846481) (lf 3758489632) (lf 62129722712109) (lf 16107462768))) (node (node (node (lf 1630343) (lf 131957099724906) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 43985767317574) (lf 66528305946681)) (node (lf 12013707411) (lf 32439284424723) (lf 1777753) (lf 3227973)) (node (lf 87421711769747) (lf 33539064487979) (lf 13060808269526108487714) (lf 10469269532)) (node (lf 88521290514576) (lf 5302198343) (lf 8855504637150434525356) (lf 131953073193006))) (node (node (lf 1400971) (lf 4094042157) (lf 7583965261) (lf 68727329235005)) (node (lf 954862087519273109) (lf 8929061900174174208146) (lf 136354006106264) (lf 3342691)) (node (lf 8043492070650799079562) (lf 1548349) (lf 15504007335) (lf 10603487262)) (node (lf 1482921) (lf 14027399367) (lf 132506990543024) (lf 113262180548666))) (node (node (lf 10671497351) (lf 3221610538) (lf 7718264915) (lf 3187075)) (node (lf 100615985504407) (lf 16443220149) (lf 6241869901) (lf 85771570872336)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 59380809351242) (lf 11677319203)) (node (lf 127005875364007) (lf 58829979607051) (lf 16309182643) (lf 15369617486)))) (node (node (node (node (lf 1335431) (lf 16108003440) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 7315628109) (lf 9150688575524852891828)) (node (lf 11879456909) (lf 97318524526737) (lf 14832836821) (lf 3326245)) (node (lf 50029859676187) (lf 66524279136281) (lf 995415378645057692) (lf 100065759117336)) (node (lf 2214830105) (lf 811075) (lf 110016382146554406048989228) (lf 16644333688))) (node (node (node (lf 92919001325703) (lf 133057014022256) (lf 92919001325703) (lf 92919001325703)) (lf 129205167038635) (lf 14027448523) (lf 66528238829624)) (node (lf 14161207443) (lf 92487031301390908245950482) (lf 729113) (lf 3162439)) (node (lf 102814874558611) (lf 32989308665898) (lf 1089999767986790562) (lf 102265050841116)) (node (lf 352291) (lf 113812943986823) (lf 62129722695761) (lf 102266795671606))) (node (node (lf 13624500363) (lf 11879686315) (lf 7583965201) (lf 68727262117948)) (node (lf 3691192343) (lf 4094107701) (lf 50583642456090) (lf 3342697)) (node (lf 51129237069837) (lf 8389107771) (lf 66528037642281) (lf 102265185058846)) (node (lf 1876149) (lf 14564335817) (lf 64329148555347) (lf 15436562490))) (node (node (lf 13892837521) (lf 11879702699) (lf 120410819158163) (lf 3293443)) (node (lf 819738705199775878) (lf 31339772796967) (lf 68725718605901) (lf 100065222246416)) (node (lf 18144022454295) (lf 139100905971869) (lf 130307900334283) (lf 12482723875)) (node (lf 8486322021408760414342) (lf 120410416455883) (lf 68727597867123) (lf 133054732320846)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 58827831877675) (lf 13758980237) (lf 2040039)) (node (lf 14027071633) (lf 132503030849681) (lf 16443416725) (lf 3244331)) (node (lf 32437673615379) (lf 8120639529) (lf 6241787937) (lf 10201374744)) (node (lf 2214797329) (lf 11953940565911115726914) (lf 132507057873101) (lf 102266258800686))) (node (node (node (lf 110512261177481) (lf 138554706460786) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022219) (lf 1712209) (lf 16712114361)) (node (lf 7748434236364146507923) (lf 102816485367955) (lf 8120901705) (lf 3293515)) (node (lf 120409073885339) (lf 103916399648939) (lf 958565) (lf 10469810204)) (node (lf 1400995) (lf 1646665) (lf 62129655578672) (lf 12214640694))) (node (node (lf 112711552835723) (lf 15906250925) (lf 132505178595473) (lf 139104664395965)) (node (lf 30238650327047) (lf 12416622771) (lf 120410684874907) (lf 3285391)) (node (lf 103914386186389) (lf 68723570860077) (lf 132506789404873) (lf 10604027934)) (node (lf 30239724199943) (lf 14564270217) (lf 63779392733234) (lf 136351925076026))) (node (node (lf 13892968587) (lf 1450033) (lf 1744981) (lf 3293449)) (node (lf 88520954912905) (lf 30790016974870) (lf 8389369933) (lf 15369109520)) (node (lf 10805829787) (lf 1135011022027194524) (lf 129758144512170) (lf 14630469667)) (node (lf 3825606697) (lf 120410416439435) (lf 68727597867061) (lf 15369715802)))) (node (node (node (node (lf 4764917767) (lf 16108011632) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 15906480269) (lf 1892535)) (node (lf 1812127763) (lf 1080961228892078224) (lf 5906251846) (lf 3277117)) (node (lf 50031738740763) (lf 136901614280857) (lf 6174670880) (lf 133051108442136)) (node (lf 88521357631641) (lf 1876173) (lf 139104396091597) (lf 11677769774))) (node (node (lf 2885902347) (lf 3288703019) (lf 62127843434569) (lf 1121530463204868280)) (node (lf 99516071190675) (lf 133603213631667) (lf 136903761928345) (lf 3244381)) (node (lf 120407194820747) (lf 103366643826842) (lf 2007269) (lf 131951865233436)) (node (lf 1384611) (lf 5973352521) (lf 132507057856689) (lf 131953610063926))) (node (node (lf 918828891648401546) (lf 8707709976289488486540) (lf 1080978823225868432) (lf 139104597278908)) (node (lf 84022336846697872777953286) (lf 12685090997) (lf 990912328639266970) (lf 3252619)) (node (lf 121508719730829) (lf 8389107757) (lf 132506789159081) (lf 131951999451166)) (node (lf 96218610196615) (lf 50033081294923) (lf 16443662547) (lf 16241279043))) (node (node (lf 13892968607) (lf 7583703087) (lf 6241853525) (lf 3277077)) (node (lf 7969822190145161576596) (lf 12282388647) (lf 139103053766869) (lf 133050571571216)) (node (lf 2214846493) (lf 3825606689) (lf 129207784521898) (lf 1884323)) (node (lf 12416524455) (lf 1053955576194228362) (lf 139104933028083) (lf 133055537627226))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342629) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 6241787981) (lf 139104664330421)) (node (lf 360314360616329228) (lf 7583703081) (lf 14832804051) (lf 3227941)) (node (lf 17044376608787) (lf 3825655833) (lf 139103053717661) (lf 10200834072)) (node (lf 2214846481) (lf 581699) (lf 68726792478765) (lf 16241279011))) (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 5369356362) (lf 66527500640313)) (node (lf 14161191059) (lf 63225878470707) (lf 729173) (lf 3260741)) (node (lf 87421711769739) (lf 33539064487963) (lf 133606435250403) (lf 10940022812)) (node (lf 88521156264080) (lf 5302181895) (lf 9298226494919463764140) (lf 133052584837166))) (node (node (lf 1663115) (lf 3288702989) (lf 5436448785) (lf 68726792364093)) (node (lf 1237015) (lf 1482805) (lf 1794139) (lf 3178857)) (node (lf 8043618172539877081226) (lf 4094124085) (lf 1044962122311188646) (lf 10940039198)) (node (lf 1876137) (lf 14564270279) (lf 132506722107568) (lf 119859250413626))) (node (node (lf 11745239175) (lf 3221610534) (lf 7718199315) (lf 3195139)) (node (lf 100615582834823) (lf 16443154581) (lf 8389369947) (lf 86871082516496)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 59380809351210) (lf 11678277678)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 133605898215603) (lf 15436726350)))) (node (node (node (node (lf 1204363) (lf 16241279077) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 14027432139) (lf 9298262528114529304756)) (node (lf 14026940557) (lf 132503030849709) (lf 16443449557) (lf 3162407)) (node (lf 32437539397651) (lf 3825639449) (lf 1135028616360984732) (lf 102264782405656)) (node (lf 2214830097) (lf 630851) (lf 110016824868412175078228012) (lf 16912449571))) (node (node (node (lf 110511187370119) (lf 136355548954736) (lf 110511187370119) (lf 110511187370119)) (lf 102816082649227) (lf 14027448519) (lf 66527433523256)) (node (lf 12013756563) (lf 92487031319405306755432466) (lf 8120901657) (lf 3211591)) (node (lf 120407060603027) (lf 32989308665882) (lf 827491) (lf 10469531676)) (node (lf 417827) (lf 127007083520135) (lf 62129722499121) (lf 12214362166))) (node (node (lf 9887797121270329483274) (lf 12684992683) (lf 132505178595533) (lf 68726725247036)) (node (lf 30238650327059) (lf 3825639445) (lf 50583642390554) (lf 3244397)) (node (lf 3394471143134332141588) (lf 33539064504349) (lf 13282160193960214593576) (lf 10603749406)) (node (lf 1026919682631073954) (lf 15638077641) (lf 64329148555315) (lf 128655343566906))) (node (node (lf 13892968593) (lf 11879702695) (lf 133605361344659) (lf 3326211)) (node (lf 819742003734659206) (lf 31339772796951) (lf 68725718605853) (lf 102264245534736)) (node (lf 17594266632214) (lf 139100905906333) (lf 130307900137643) (lf 12483584058)) (node (lf 3288670247) (lf 129206509478091) (lf 66528306159701) (lf 136353267253326)))) (node (node (node (node (lf 1105927) (lf 16912449637) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 14832771277) (lf 2039991)) (node (lf 97316510998665) (lf 132503030833297) (lf 9003002018649834406036) (lf 3211569)) (node (lf 50029859659795) (lf 8120639513) (lf 5973352481) (lf 15436283928)) (node (lf 2214797329) (lf 1679561) (lf 132507057873069) (lf 11677491246))) (node (node (node (lf 110512261243017) (lf 138555109113976) (lf 110512261243017) (lf 110512261243017)) (lf 6862972516324592599178) (lf 5436465229) (lf 16712016089)) (node (lf 46732801187861) (lf 133603213615283) (lf 5973286937) (lf 3342667)) (node (lf 102815008776339) (lf 103916399583387) (lf 1876195) (lf 15369207836)) (node (lf 1466531) (lf 5436416071) (lf 62129655382064) (lf 15369420854))) (node (node (lf 95118293082253) (lf 12684992653) (lf 132505178579089) (lf 139104127525053)) (node (lf 2080563207) (lf 12685058227) (lf 120960977617098) (lf 3277173)) (node (lf 121508719763613) (lf 4094074909) (lf 132506789404841) (lf 15369224222)) (node (lf 10846892702916925472774) (lf 15638012041) (lf 63779392602162) (lf 138550948364346))) (node (node (lf 11745353863) (lf 3288719405) (lf 5973385299) (lf 3178765)) (node (lf 119307280490633) (lf 30790016876566) (lf 6241755165) (lf 15436218384)) (node (lf 10671579287) (lf 4094107697) (lf 1062978719843958954) (lf 14631067738)) (node (lf 7046832169) (lf 129206509461643) (lf 112434528969722038816768052) (lf 15436824666)))) (node (node (node (node (lf 1122439) (lf 16242229362) (lf 1122439) (lf 1122439)) (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 136355684073654)) (node (lf 5570224147) (lf 1466419) (lf 5906251798) (lf 3350935)) (node (lf 50031738707987) (lf 136901614182553) (lf 5906235424) (lf 136349643374616)) (node (lf 88521357631633) (lf 1876181) (lf 139104396091565) (lf 15369355310))) (node (node (lf 5033385995) (lf 4094009387) (lf 7583965263) (lf 2072701)) (node (lf 99516339658901) (lf 133603213598867) (lf 136354006204616) (lf 3318163)) (node (lf 120409073901723) (lf 103366643761306) (lf 15638257891) (lf 133051376877596)) (node (lf 1417379) (lf 7047094345) (lf 132506789224625) (lf 133053121708086))) (node (node (lf 10671497355) (lf 1433647) (lf 1728595) (lf 139104060407996)) (node (lf 87421443301523) (lf 12416622741) (lf 120410617757850) (lf 3187075)) (node (lf 6936696433977169445004) (lf 8389107741) (lf 9150634525732254580904) (lf 133051511095326)) (node (lf 127005338443943) (lf 58829979639883) (lf 16443662515) (lf 16643981379))) (node (node (lf 927828394321723526) (lf 62125695688721) (lf 7852466261) (lf 3162391)) (node (lf 7969822186296669536392) (lf 828762948696850582) (lf 121510733455517) (lf 136349106503696)) (node (lf 2214846493) (lf 4026990640) (lf 1941613) (lf 15704342563)) (node (lf 11342766217) (lf 1053962173263995018) (lf 139104664576213) (lf 136354072559706))))) (node (node (node (node (node (lf 1138823) (lf 15705350250) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 7315529805) (lf 9298276040563618513108)) (node (lf 360314360616329224) (lf 7583703057) (lf 16443416787) (lf 3260709)) (node (lf 17044376608779) (lf 8120639543) (lf 139103053652125) (lf 10939990040)) (node (lf 270367) (lf 614467) (lf 68727060930637) (lf 16241680498))) (node (node (node (lf 9740205152083657170950) (lf 136355146301546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204361732267) (lf 5369356358) (lf 66528238960728)) (node (lf 10403111059) (lf 63225878437907) (lf 729161) (lf 3293509)) (node (lf 102815008792731) (lf 33539064422427) (lf 1053968771944571042) (lf 95667980976156)) (node (lf 1335331) (lf 12027628456416746422278) (lf 9298240007367613317292) (lf 136351119769646))) (node (node (lf 11476885643) (lf 7315267629) (lf 7583965257) (lf 68727262249052)) (node (lf 30238650343447) (lf 3825639475) (lf 51133398278219) (lf 3211625)) (node (lf 1286173) (lf 4094124077) (lf 1908841) (lf 95668115193886)) (node (lf 1482925) (lf 15638012103) (lf 1085497268139327664) (lf 12483076154))) (node (node (lf 13892722823) (lf 3154460710) (lf 102158438020455122562727954) (lf 3227907)) (node (lf 100615985488019) (lf 9002857885867424759956) (lf 6241869853) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 59380809154602) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 1099011914909499570) (lf 128656685744206)))) (node (node (node (node (lf 1335435) (lf 16242221170) (lf 1335435) (lf 1335435)) (lf 32438747504683) (lf 14832738507) (lf 9298276040562678857908)) (node (lf 10805715081) (lf 97318524493969) (lf 16443482325) (lf 3211559)) (node (lf 32437539397643) (lf 8120639541) (lf 6241853521) (lf 113259898847256)) (node (lf 2214830097) (lf 630857) (lf 110016824881924623227781164) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 138554572243056) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 13893198023) (lf 16712114409)) (node (lf 14161240211) (lf 102816619602099) (lf 8120901717) (lf 3342663)) (node (lf 102814874558603) (lf 32989308600346) (lf 860261) (lf 113260167282716)) (node (lf 811043) (lf 113263121064070) (lf 62129454063665) (lf 113261912113206))) (node (node (lf 9887797121271134789642) (lf 15906218155) (lf 132505178595529) (lf 139104664527069)) (node (lf 2080563219) (lf 7852204085) (lf 50033282596890) (lf 3309933)) (node (lf 3394471143134332141580) (lf 68723570860085) (lf 13282196222757233557544) (lf 113260301500446)) (node (lf 1368103) (lf 14027399305) (lf 64329148424243) (lf 131953878499386))) (node (node (lf 11745353867) (lf 11745452199) (lf 133055538430163) (lf 3350935)) (node (lf 1253401) (lf 31339772698647) (lf 8389369941) (lf 113259361976336)) (node (lf 2147737626) (lf 851282596235411612) (lf 129207851638955) (lf 13825064995)) (node (lf 3825541159) (lf 129207314784459) (lf 66528306159669) (lf 138552290541646)))) (node (node (node (node (lf 2617319431) (lf 16913309820) (lf 2617319431) (lf 2617319431)) (lf 58827831894059) (lf 15906513101) (lf 1990887)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 5973368855) (lf 3162419)) (node (lf 32437673615371) (lf 101717107974297) (lf 6174736464) (lf 128653061865496)) (node (lf 270361) (lf 1745097) (lf 139104127639757) (lf 113261375242286))) (node (node (lf 900812294115631238) (lf 8633859947400709554314) (lf 62127843434573) (lf 16712016057)) (node (lf 10182981059645284720658) (lf 133602810945683) (lf 8120901657) (lf 3293523)) (node (lf 120407194820755) (lf 102816351084699) (lf 1908965) (lf 15436316700)) (node (lf 1859747) (lf 5973286983) (lf 62129386946608) (lf 15436529718))) (node (node (lf 112710479126669) (lf 15906349229) (lf 132505178546321) (lf 139104597410012)) (node (lf 3691241495) (lf 12148170901) (lf 120960977617050) (lf 3309941)) (node (lf 121506572181645) (lf 8389107765) (lf 136905372803273) (lf 15436333086)) (node (lf 10846928731713944436742) (lf 8560262142083443769480) (lf 63228495937586) (lf 1884227))) (node (node (lf 13892837511) (lf 3288719401) (lf 6241820755) (lf 3244301)) (node (lf 6789122479188201341064) (lf 30239925518358) (lf 8389369885) (lf 128652524994576)) (node (lf 87971601793174) (lf 4094107681) (lf 129758144315562) (lf 1335397)) (node (lf 7046897705) (lf 129207314768011) (lf 112434676543674628493180980) (lf 128657491050586)))) (node (node (node (node (lf 1237127) (lf 16644882552) (lf 1237127) (lf 1237127)) (lf 90068884478223274941366282) (lf 1695823) (lf 2039929)) (node (lf 5570453523) (lf 32439284441139) (lf 5906153494) (lf 3178821)) (node (lf 50031738707979) (lf 1116994424628740264) (lf 1859683) (lf 138548666662936)) (node (lf 88521357598865) (lf 125358554317000) (lf 132507057627309) (lf 15436464174))) (node (node (lf 11476770955) (lf 3020251149) (lf 5436465169) (lf 68727329366109)) (node (lf 117108525703317) (lf 8929061901273753084066) (lf 119311240331416) (lf 3162467)) (node (lf 120409073868947) (lf 846779546229620890) (lf 15638257831) (lf 136349911810076)) (node (lf 1482915) (lf 7047159881) (lf 132506990739664) (lf 136351656640566))) (node (node (lf 11745239179) (lf 26941189349415) (lf 6107603027) (lf 1139544861982818492)) (node (lf 100615582834835) (lf 16443187381) (lf 1810525) (lf 3219847)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 1925227) (lf 136350046027806)) (node (lf 127004935774343) (lf 50033081278475) (lf 16309313747) (lf 119860592590926))) (node (node (lf 927837190414745734) (lf 3288702993) (lf 5973385237) (lf 3244315)) (node (lf 7969822190145161576584) (lf 1515577) (lf 139103053766861) (lf 138548129792016)) (node (lf 2214846489) (lf 4026990624) (lf 68727060930667) (lf 15704809578)) (node (lf 15637749927) (lf 1679437) (lf 139104664576181) (lf 138553095848026))))) (node (node (node (node (node (lf 1204359) (lf 16107044965) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 5436448781) (lf 9298276040563618513076)) (node (lf 9731940489) (lf 91882494582086001678942224) (lf 14295916693) (lf 3309861)) (node (lf 32437673631771) (lf 66524279136297) (lf 1135028616763703500) (lf 95667712540696)) (node (lf 2214830105) (lf 680003) (lf 68727060930605) (lf 16643981347))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 5302206534) (lf 66528238960696)) (node (lf 12013723795) (lf 92484965266054652776169490) (lf 991321) (lf 3342661)) (node (lf 120407194837147) (lf 32439015923739) (lf 1089997568963535010) (lf 100066027552796)) (node (lf 319523) (lf 127007486189767) (lf 1974385) (lf 138550143057966))) (node (node (lf 13624369291) (lf 7315365933) (lf 5436416017) (lf 68727262249020)) (node (lf 2080579607) (lf 4094074931) (lf 50583642456138) (lf 3309929)) (node (lf 33537319477275) (lf 4094124061) (lf 66528037642313) (lf 100066161770526)) (node (lf 1876141) (lf 13490512009) (lf 1990771) (lf 15369453626))) (node (node (lf 11745353873) (lf 97318524510375) (lf 133605361361107) (lf 3285391)) (node (lf 100615985488007) (lf 1499191) (lf 68725718605909) (lf 95667175669776)) (node (lf 1302559) (lf 139100906021021) (lf 58830449360938) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 99740291233316286277107722) (lf 2007157) (lf 131955220676686)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 58827026571307) (lf 15906480331) (lf 2040051)) (node (lf 11879587985) (lf 132503030849705) (lf 14832803989) (lf 3162411)) (node (lf 50031738724379) (lf 3825541145) (lf 6241853473) (lf 119856968712216)) (node (lf 270365) (lf 696393) (lf 139104396091627) (lf 100067235512366))) (node (node (node (lf 110511187435657) (lf 136355683172466) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 114363102478534) (lf 16712114393)) (node (lf 14161436819) (lf 100617462112403) (lf 5973385241) (lf 3162443)) (node (lf 120407060603019) (lf 32438948806682) (lf 893029) (lf 119857237147676)) (node (lf 1368227) (lf 126457260597382) (lf 62129655578704) (lf 119858981978166))) (node (node (lf 86321394720907) (lf 12685025453) (lf 114912858284177) (lf 139104664527037)) (node (lf 3691175955) (lf 7852236853) (lf 121510733373595) (lf 3342701)) (node (lf 3394471143134332092428) (lf 33539064438813) (lf 136905372803303) (lf 119857371365406)) (node (lf 30239724216359) (lf 15638143177) (lf 63779392733266) (lf 133053390143546))) (node (node (lf 13892837515) (lf 96768768688294) (lf 133055135768722) (lf 3227913)) (node (lf 48929945346057) (lf 30790016974886) (lf 6241820701) (lf 119856431841296)) (node (lf 2147737622) (lf 1135011022429913260) (lf 129758144512202) (lf 13825761358)) (node (lf 2751782921) (lf 129207314800843) (lf 68727597867093) (lf 14630559834)))) (node (node (node (node (lf 2617434119) (lf 15705358442) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 15906611405) (lf 1990839)) (node (lf 1204243) (lf 797232803100295312) (lf 5973270551) (lf 3277107)) (node (lf 50029859659787) (lf 101717107875993) (lf 6174736416) (lf 131951596797976)) (node (lf 270353) (lf 1745101) (lf 139104127639725) (lf 119858445107246))) (node (node (lf 1138699) (lf 8633913990596238000266) (lf 5436465225) (lf 136905641238745)) (node (lf 86321931657363) (lf 102816619585683) (lf 136903762026649) (lf 3178845)) (node (lf 102815008776331) (lf 103366643826858) (lf 1941733) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 132507057856721) (lf 128655075131446))) (node (node (lf 112711552966797) (lf 15906218125) (lf 941365585509941392) (lf 139104597409980)) (node (lf 3691175943) (lf 16443154611) (lf 120960977551514) (lf 3342709)) (node (lf 121508719730837) (lf 4094009373) (lf 136905372803241) (lf 128653464518686)) (node (lf 100617059377319) (lf 1663051) (lf 16443662563) (lf 16107044931))) (node (node (lf 13892968583) (lf 3288719377) (lf 7852433491) (lf 3326221)) (node (lf 7969714099905612644488) (lf 12416639155) (lf 105181121517887267174711324) (lf 131951059927056)) (node (lf 1318945) (lf 4094042145) (lf 1062978719843958954) (lf 1884195)) (node (lf 11879653543) (lf 981897982156300426) (lf 112434676557187076642734132) (lf 131956025983066)))) (node (node (node (node (lf 1368199) (lf 16913318012) (lf 1368199) (lf 1368199)) (lf 90068884532266470469812234) (lf 44535523139655) (lf 66528306077753)) (node (lf 10134659219) (lf 63225878454323) (lf 5503500310) (lf 3195205)) (node (lf 85232590831888008332066826) (lf 1531963) (lf 13060772240729089523746) (lf 86871887822876)) (node (lf 88521223381137) (lf 1630279) (lf 9298240007368016167116) (lf 128654538260526))) (node (node (lf 1269899) (lf 7315234859) (lf 62127843434513) (lf 68727329366077)) (node (lf 954862087519248530) (lf 8929043885775664726162) (lf 136354006204568) (lf 3309923)) (node (lf 120409073868939) (lf 102816283967642) (lf 15504007367) (lf 138548935098396)) (node (lf 1417385) (lf 5973286921) (lf 132506990739632) (lf 138550679928886))) (node (node (lf 13892722827) (lf 26391433527334) (lf 63228026200147) (lf 3162371)) (node (lf 87421443301511) (lf 12685058197) (lf 6241869909) (lf 83572547584016)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 58830516477995) (lf 138549069316126)) (node (lf 100617059360903) (lf 58829174300683) (lf 16309313715) (lf 13825253454))) (node (node (lf 927837191354269830) (lf 7583703085) (lf 7852499029) (lf 3178789)) (node (lf 7969822190145161560200) (lf 3825655861) (lf 121510733389981) (lf 85772107743256)) (node (lf 2214846489) (lf 4026925088) (lf 62129722712141) (lf 16107044899)) (node (lf 12416589993) (lf 5436448843) (lf 139104933028053) (lf 1884261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b9a41ac52f0b15 0x108241bc28504f2 0xf241ce48398876 0x207425a87129077) (w 0x206422486f2907b 0x1d6422486e2907f 0x1a9435d86869083 0x21161c88843836e)) (q (w 0x1b2a423c3ef09a5 0xe442c586a10db2 0x212613c83808b17 0x212e3fb84e50e71) (w 0x1d22426c3470e71 0x5b2427c745045a 0x214e0c288518232 0x146a42ac21504c1))) (q (q (w 0x188c2da4857894e 0x4242cc3810a36 0x1a5242dc1b30576 0xaa433f86958db6) (w 0xc1417742a9836e 0x217e1a4837a90bb 0x21862f8834d0c8d 0x614431c34906f9)) (q (w 0x219e2c785bc90cb 0xce2434c58f0add 0x1b4008486b86ce 0x21be3c7876710db) (w 0x21b63c6886d0f4d 0x42438c31701e9 0x1e3400847738ee6 0x1dae3b5801090e7)))) (q (q (q (w 0x135a43ac1210246 0x195243bc4fd07d2 0x4243cc5370a72 0x13f41ce47678ece) (w 0x21f625387bc90f7 0x1a1415586670d2d 0x199e34e83908557 0x1a5e29b85390cad)) (q (w 0x1e3640a878d0395 0x19b60db866d0d11 0xb2e1c882cb1085 0x4cc344c0db02e9) (w 0x4dc0998772902b 0x8b413748438276 0x2206116857490ff 0x206c441c4610fe5))) (q (q (w 0xd241a3873e910b 0x22261ad837e910f 0x222e3e483470e69 0x223639d83470f9d) (w 0x223e39b835b104d 0x423b1c7630021 0x6bc0f3476f8ede 0x16fc1e5855a83cf)) (q (w 0x41c39a48918b82 0x170a449c7c90eaa 0x1e9244ac3c9079e 0x15441ea4897894e) (w 0x9542ba4899889a 0xe5c22c489b8496 0x8541964459872a 0x227e13b8380913b))))) (q (q (q (q (w 0x170c2df84150b45 0x5d2450c1c3040a 0x10341fc48a38332 0xce2452c4d509b6) (w 0x7fc14b48a7856e 0x22ae0cb86ee9153 0x168a456c1970dc5 0xb6419c48af8a6e)) (q (w 0x92c11a48b185a2 0x197a459c339067e 0xc33f88b58db6 0x83c10b88b7836e) (w 0x22ee2f586289173 0x1f043a480690dd5 0x22fe2f4875c917b 0xd2460c21504c9))) (q (q (w 0x22fc3af48c387a2 0x198432f8002917f 0x19862f485d28cbf 0x1c6a462c4830a15) (w 0x1e92463c303060a 0x1e3a464c7d1042a 0x4ec26a48cb860a 0x233e226839c919b)) (q (w 0x1faa468c5e90c91 0x14cc29348d3860a 0xd2432348d5836a 0x114023857891af) (w 0x17041e5845691b3 0x10c2bc48db8b7e 0xc141c048dd8082 0x23862c7857091bf)))) (q (q (q (w 0x179c471c3410cb1 0x239e2c7865491cb 0x149a474c2a30ba9 0x149a475c6110c1e) (w 0x21ea293c6170c32 0x23b6269887b89f2 0x1822477c0a902e9 0x4f426a48f18916)) (q (w 0x23d6151832a91e7 0x196a47bc48508dd 0x23ee1a088f98af6 0xcfa47ec5510b79) (w 0x15ec2de48ff8276 0x240e246865a9203 0x1aba482c27704c1 0x17a43f646af8db6))) (q (q (w 0x1d403c8762920f 0x242e1f784da9213 0x22ce19f81b11165 0x24363d082770ded) (w 0x2432487c25b04f2 0x15f4325490d906e 0x244e105833e9223 0xe7248ac57d0b65)) (q (w 0x71414c49178912 0x1704101855a9233 0x1c14008491b8b7a 0xc45a869c8e0b) (w 0xa8445b469d8722 0xb8430648b5853a 0x6e4008460d8ca2 0x247615c833e8373)))))) (q (q (q (q (q (w 0x149248fc48b0ca9 0xc41ce45258a66 0x112428d40318386 0x13f41f684d69243) (w 0x24961f7842e9247 0x6da493c6590f4d 0x103426a42ab8556 0x17a4314492989b6)) (q (w 0x24b627184c69257 0xf661ec83dd0d39 0xfe21eec2550ca9 0x24be26a84d3008e) (w 0x168a498c35b06f9 0x4ec19c45a3882e 0x15142f386249267 0x24de2b6833e926b))) (q (q (w 0x158249cc43b0845 0x153c2e1493b8afa 0x9c42a285c2927b 0x24fe18983810c56) (w 0x170c2de82510b45 0x145c1ba86289283 0xb5c17083369287 0x251e083816a928b)) (q (w 0x129c2f489430c91 0x16562ca856e9287 0x10ec2d7494987d6 0x25360c787249297) (w 0x145a4a7c4370a35 0x7dc0f3495189ba 0x255627a851692a7 0x13943d383670e49)))) (q (q (q (w 0x138c493895789c6 0x1c1c06180f8924f 0x256e271851692b3 0xe42493c4dd124d) (w 0x5dc0ba46a78d4e 0x232e465862a92bb 0x257e064830905e1 0x10ba4b0c1950a2d)) (q (w 0x18543ce49638042 0x259e034874492cb 0x258c1d749698dce 0x10ec2d9496b885e) (w 0x25be1a4864a92db 0xe424b8c0d502d5 0x5ec28b46a18d42 0x25d61f5896a92e7))) (q (q (w 0x132a4bbc43b0a29 0x1a941c849798232 0x6140cb89688d4b 0x25ee09f84da92d3) (w 0x19524bec0d505e1 0x1241fb497f89f2 0x1e9a4c0c5710ade 0x137427189838caa)) (q (w 0x261e06a878e930b 0x14624c4c4e30a31 0x153c2de498b89ba 0x263e1818380931b) (w 0xb02292c1b50a49 0x6bc0f242c18366 0x181629c860483cb 0x182a304c5390c11))))) (q (q (q (q (w 0x6d4294460b8a72 0xafe0d982be8a53 0x8da119c1b10465 0x6c411a42378362) (w 0x7a60d781e8846b 0xaf2303c5390c0d 0x14dc2d042bd8366 0x169629b85a48b43)) (q (w 0x156a2cfc5370b3d 0x1bc484455b8a6a 0x23c629c88f09213 0x149a475c1b511d5) (w 0x12343064527836a 0x8760d4821c8c1b 0x17d22a5c52d0a95 0xe141f345f58a62))) (q (q (w 0xf961c283e487cf 0x87a1f1c38507c5 0x14b42a6421f8352 0x17de29885f68a9b) (w 0xa9a2f9c5310be5 0x14bc2c642a78356 0x162629785888b1b 0x86a232c38708c9)) (q (w 0x69c0ea421b8352 0x74e0d381d283ab 0x14821d2c3830749 0x6b428f4521835a) (w 0x22661d388988a3f 0x22e2154c1ab0551 0xe141ec48b98352 0x2646253851487b3)))) (q (q (q (w 0xa334c6690005 0x198c001466b8cd6 0xe33280028cc7 0x6da332c67f036d) (w 0x1a0c0db467f8d02 0x1a0e34281b68d03 0xe420dbc687036d 0x1a8c1c846858d3e)) (q (w 0x1a1e36d86bc8723 0x19ea34fc6db0d51 0x1b6c345467b8db6 0x1a3e36d868e8d17) (w 0x19fa331c6dd0cc5 0x1b74342467f8dba 0x19be36c866e8d0b 0x1a02001c6d90005))) (q (q (w 0x1b6435046818db2 0x1a0e36886828d43 0x19c21c8c6d10721 0x1aec35846718d76) (w 0x1aa635d86b48d47 0x1a92334c6bb0cd1 0x1a6c33b46a58d76 0x19ae34d866a8cef)) (q (w 0x420d7c1af0021 0x6d400841bd837a 0x6960d28010836b 0x420d8c1b10021) (w 0x6ec00841b38366 0x1a6e3ba80108377 0x42358c7430021 0x1e1400846b58ef2))))))) (q (q (q (q (q (q (w 0x1af63c080108d77 0x42368c7230021 0x1df400846d98f12 0x4637280108db7) (w 0x72a004c0090395 0x3c0e5400d801a 0x72e1c48520801f 0x72a28fc3890a3d)) (q (w 0x14ac28f41cb8a56 0x148629985288a3f 0x5b2294c5390c19 0x240d9460d8306) (w 0xd1c1be46dd801a 0x1c8e20b85c08dcb 0xdfa3a1c3b91089 0x74074477584e2))) (q (q (w 0x1de6022823481d3 0x22ca3bec24b06e1 0x25aa3c0c00b015a 0x166448d478587d2) (w 0x264e0b687448f13 0x10bc4cac04307f5 0x170c12888ae932f 0x24ec3d049998b7a)) (q (w 0x9542d0499b8f3e 0x49419c499d8cb2 0x34c066866a933f 0xd6433649a182de) (w 0x269602082349347 0x216a4d3c1f30cd9 0xe024d4c33b007e 0x243b149ab84e2)))) (q (q (q (w 0x21124d6c00d001e 0x153c4a049af8422 0x26c622d84d49283 0x25aa4d9c57b0b81) (w 0x17343244995932a 0x26de2428658936b 0x17a4275835b0c91 0x26ee1a0837e9373)) (q (w 0x16924dec3670cb1 0x15bc2bc89bf849a 0x270e064849a9383 0x1e3a4e2c01f035d) (w 0xd041be49c78c32 0xe8c1d083d89393 0x27362f385ce9397 0x26024e7c6a50d8d))) (q (q (w 0x1a9436649d18b1e 0x152a366c2470b12 0x1d8a4e9c67f0d8a 0x1346268803f12c6) (w 0x21124eac03501f5 0x5d24ebc5870b0a 0x15f42d749d98186 0x26764ce865493b7)) (q (w 0xf5c4eec10109ad 0x27862ff865493bf 0xdfa4e0c3ef1381 0x17a44c149e38692) (w 0xb8432d49838bce 0x279e170860893cb 0x196a4f4c3db098d 0x15ba4f3c65513ce))))) (q (q (q (q (w 0x8fc2c649eb881a 0x26b24f6c5670ac2 0x63c28b49ad8f36 0x13744ab865a93df) (w 0x27c64b287a292af 0x133401c80990cd5 0x108a4f9c3db0aca 0x27cc35349f587b2)) (q (w 0x131c1d083a309c2 0x11c41ed84990936 0x16642c7839d0f3e 0x1e4c3cc879b0af6) (w 0x256424d49f78ec2 0x124431482fd0626 0x13744c289e71306 0x1e9423089f70b8e))) (q (q (w 0x7d42a549598f2a 0x27e631489838c4a 0x1b1436589ed0b92 0x27a422f86850d42) (w 0x33c4fa49ed87b6 0xe8c3ce86190f1e 0x118424c849b0742 0x137c3b087990876)) (q (w 0x27d44ac87a093eb 0x151446549598f2a 0x163c48d85bd0c32 0x10dc21989ed0f3e) (w 0x1e643cd85150862 0x25dc3d087a70f26 0x27c44ac88cb8f4a 0x25663d387970f2a)))) (q (q (q (w 0x27d628185050739 0x14742ea49fb8cb6 0x256644b895893fb 0x27fe3d084a112ed) (w 0x1e42500c66d0d9d 0x249c3c7851f11d2 0x122c30c89f30d7e 0xe8c3ce86a50d4e)) (q (w 0x126424d85470976 0x1e4c3cc85af08c2 0x138421d84a10ec2 0x1e543d087a509be) (w 0x261424589e691d3 0x13742e388e90af6 0x249e1cb84ba91d3 0x1e544ff88e913e1))) (q (q (w 0x128446548e98f4e 0x1c941b486569197 0x26b4312818f0bce 0x16f414a82930a8a) (w 0x10c421e86e70b82 0x26163d385170a2a 0x26b248fc489123d 0x12ea4ffc2950526)) (q (w 0x232c4f84a03923e 0x232e3cb89590f2a 0x279a4fbc46113ed 0x171c4fb8a05923e) (w 0x232c26e89f10942 0x1e5c3ca895911d2 0x10cc4f648cb8f4e 0xdf2474c515086e)))))) (q (q (q (q (q (w 0x7c43134959832a 0x17424f6c5490b6a 0x27b40db82c70a3e 0x161c2c286a50d7e) (w 0x12c425686450c92 0x27de21d85e912ee 0x27dc503c57d0c89 0x173a4fbc4e30bd2)) (q (w 0x147c2f68a0988c2 0x9fc35286bf036e 0x16bc2d985490a8e 0x282e26f84e10876) (w 0x27dc261841d1195 0x1e643c987610f4a 0x283e41b8858941b 0x12d43928707033e))) (q (q (w 0x5dc28c851b09ca 0x284e44b89769423 0x171c4f3857b1415 0x10ec5088a0d072a) (w 0x27dc3d38a1309ba 0x1e643c987610f4a 0x282e1ed842293ef 0x16224fbc43b13ee)) (q (w 0x163c4c245898d96 0x151448046cb8f4e 0x1b2c2f486250c8a 0x6da365c5150862) (w 0x192416481f50b06 0x24ac35286250c8a 0x27a4474845f0bd2 0x10dc21986cb0f3e)))) (q (q (q (w 0x1e4c3cc88970a2a 0x27dc3d087a50ec2 0x67c49f87068d97 0x146c218843d0dce) (w 0x279a465c8cb02ee 0x27cc3cf48e9872a 0x1d843c9857b0b1e 0x240447488ca9203)) (q (w 0x12641d183a10d4e 0x1e4c3cc84610936 0x1e942e384c3083a 0x1c9426f84e109ba) (w 0x1b2c27187a709ca 0x1b2e44b89f70f42 0x232e1e283c10b79 0xf2e2e083cb0b7d))) (q (q (w 0x17d2365c6cb13e1 0x23a6312862b059a 0x24ba480c6150f45 0x115a4c2c58f0b32) (w 0xe5c2de85bf13fe 0x18942a289e7072a 0x196c32a85e705c2 0xc440db49f38f4a)) (q (w 0xe04161835713ef 0x9c414a89ad06fe 0x158a4ffc7610f32 0xa1c11c83290b96) (w 0xd843c8837f0622 0x26b42f386590682 0x15142a986250c56 0x1ae427b89ff0b86))))) (q (q (q (q (w 0x1a1435086a50d26 0x169c26e87930f32 0x271a4d6c63b0dce 0x174c24d89ff85d6) (w 0x28362f584751176 0x163c3cf89f1135a 0x10c42bd879d0b36 0x127404d8464935b)) (q (w 0x260c49544658932 0x1a1436289f10bd2 0x14444d687a709da 0x1e6421b8433087a) (w 0x225c36587a50f26 0x33c4e349838b4e 0x271e1d08424935b 0x284627b86b90d42))) (q (q (w 0x1e4c3cc89f1141a 0x146c0c7863b0f3a 0x284e2008422941b 0xdd43234a0d941a) (w 0x1e9c4f885e91256 0x1e944c1851b141a 0x260e2bd88970d96 0x27e2506c40f07f1)) (q (w 0x271a50ac6850d8a 0x13c42f48a15086e 0x27c42e389f30f4e 0x1e9420e87930f32) (w 0x260c2d3889709ba 0x1e9c30a89f2938f 0x10744c189c709da 0x260e3ce889709ba)))) (q (q (q (w 0x161c2d982410c8d 0x147c2e882c5036e 0x18942a386a50d7e 0x271e2f4892b13da) (w 0x27b62d7863d0c49 0x1e642ae89c71201 0x271e3ce87610f26 0x86a50bc3791255)) (q (w 0xf7c11c81b710c2 0x285c0e5899b0ac6 0x271c3cf857d0b66 0x1afc3d087610f32) (w 0x151c35086a50d22 0x13c427689ed0a92 0x10ec28d87930f32 0x63c508421b8f42))) (q (q (w 0x146c50987930f32 0x260c10d87a10876 0x86e36587a5112e 0xf7e35086b909ed) (w 0x2404350c9ff0ba5 0x11fc24d879d0c52 0x1e9444b821b08ea 0x16441f6856e8437)) (q (w 0x8641b387908d73 0x1a9c2f3866b0cb2 0x1d843c98799142a 0x17ac35088ba90c3) (w 0x1e742b289ad10c2 0x126424d83a3083e 0x63c497872508b6 0x15ec2c785990f3e)))))))) (q (q (q (q (q (q (q (w 0x10cc4a187a713e6 0x107428b8515086e 0x1e8436587970f4a 0x1a862e3821b12ee) (w 0x250c3d385011299 0x1e5c3d286a10a2e 0x1b2210dc21b0d96 0x86c4f846a18cda)) (q (w 0x17a4503421b912e 0x21861fa84d68d97 0x240619f83650469 0x1c943a284f512e5) (w 0x16f24a1c1310276 0xb4c15f494d8862 0xcfc4c1c33b12e7 0xf241e788669337))) (q (q (w 0x271e096833a935b 0x2b423749ed8462 0x185c3c749f189ae 0x27fe2bd85c493e7) (w 0x1e02508c6210c91 0x284e2378781815e 0x26624ffc54513fd 0x135a50bc3930aa2)) (q (w 0x2c0568a1987f2 0x2fa50dc92f08de 0x27e07e80ff013e 0x239631488e506f9) (w 0x86c50ec6110f39 0x287e21d85188437 0x288627f84fb0739 0x15bc2bc8417137d)))) (q (q (q (w 0x1a04348821c937f 0x1a464e7854c843b 0x7cc1de84ed09e2 0x16bc2d985190a36) (w 0x288e27a8518939f 0xe02512c5990ca9 0x15ba513c63905fa 0x12dc1ce4a298b22)) (q (w 0x104c41d4a2b8972 0x27c4269483b8912 0x1e640c289ce93e3 0x1352516c61d0f26) (w 0xfb42ca4a2f8256 0x165c1b2865a8b2b 0x18041b086589463 0xcec05582be9467))) (q (q (w 0x16bc3d04a35866e 0x182a51bc5450aaa 0xdac32d42e185c2 0x15c251dc5971473) (w 0xf5c2bb4a3d8a3a 0x28fe23089e88aef 0x13742728a3b0e49 0x290621885c29477)) (q (w 0x134a521c2930b89 0xe72522c417081e 0x10ec4ed4a478826 0x292e2cd86569493) (w 0x264a526c481108d 0xfa44f84a4f9212 0x294e126823294a3 0xa1e143867f0d25))))) (q (q (q (q (w 0x1d8a349c5ad0701 0xf9252ac06500be 0x211a1f2c6670d5e 0x270a357c48d090a) (w 0xe5c52849c38952 0x21ec4f0839c94a3 0x295e51084d693c3 0xe9252cc1970a31)) (q (w 0x296e24d84990032 0x280e2c789ad1405 0x28a2526c4891499 0x2b42684a2987d6) (w 0x13461f7884709ae 0x19b252ec3950a11 0x5b252fc27f0506 0x17341784a618202))) (q (q (w 0x298e06a816e8b9b 0x86c3ca89690a2d 0x17ca532ca1d112e 0x245a533c6a50daa) (w 0xe7c24c4a69881a 0xb3c23d8a6694d7 0x136a536c64b0c8a 0x16f2537c46b027a)) (q (w 0x112c4674a71881e 0x11342aa8998919f 0xe4c4ba4a73873a 0x26b448f839c92eb) (w 0xe4c493491f8b1e 0x29d61e784ba924f 0xcfa4ccca711331 0x4540b64a718576)))) (q (q (q (w 0x11144d086a694ef 0x12724d0c4f109da 0x1e6450a8625076e 0x116253cc5a70f26) (w 0x135c4f880ad14aa 0x1166268884707de 0x1e4424c89431361 0x453b869f074a)) (q (w 0x146c22289a10cce 0x13743b087930f32 0x138c3cb84f109da 0x225a3b0c21b14ca) (w 0x15f43b0850d145a 0x1e543d084590f3e 0x138c3cb84dd0436 0x146a22cc7a714ca))) (q (q (w 0x137426887618862 0x134610d879514ca 0x1e4631283bb1429 0x11a426a48478a36) (w 0x18644c38a789287 0x13b430887a50bd2 0x11643d38a6509e2 0x225a22cc79d0f46)) (q (w 0x116622c8987943a 0x112449084a7139d 0x1e4c3cc87a10afa 0x1a437349a18f3e) (w 0x268610d87951342 0x18443d285e9108d 0x26842d387930f32 0x137409384d707de)))))) (q (q (q (q (q (w 0x1d1410d87950f2e 0x13d439287a308b2 0x299427184ed09e2 0x184444b44598f4e) (w 0x11663ce84590f4b 0x27ca423c46b145d 0x126c484874501aa 0x1d144b889f29343)) (q (w 0x116c26a8101024e 0x1e5422c88471342 0x1e5c27a87250436 0x299426e87a709c6) (w 0xf5422788369343 0xac2be8a370b66 0x29cc1ce87a10752 0xfa4233879f0ec6))) (q (q (w 0x135c26a83ef07e2 0x86c3ca87a70f36 0x40409389928753 0x225c25487070752) (w 0x211c4d084a10a1a 0x13d43cb872508b2 0x299426e87a709c6 0x15c41f982328753)) (q (w 0x163c51d89570ade 0x199c34f8a5a87e7 0x86c3c98799089f 0x111428d445988c2) (w 0x137c27084590e0f 0x1e843cb87a314ca 0x239c28e89cc88b3 0x137422c83f30e4b)))) (q (q (q (w 0x1e5c3d1846114ca 0xfce1d4821b0f2a 0x1e8428d8445089d 0x113e10d87930f32) (w 0x11661cb859913cd 0x137422c8a6b132d 0x138426f844f0c22 0x1e5c23083f314ca)) (q (w 0x86c3ca83a90f46 0xea64c3879d0ec2 0xfce1d487a509a1 0x293c0b681350e89) (w 0x116c26a844f8202 0x86c3ca8a6509ba 0x3544b344d18752 0x1e84490849b0dce))) (q (q (w 0x792373c21b0f2a 0x150c2e181e583ee 0x1d4234839d0aa2 0x135453187451212) (w 0x10bc1f4879b089e 0x18643c786e70f1e 0x1e541d48a6509ba 0x13441f985210436)) (q (w 0x1e943b084d114d6 0x16820fbc9650f3a 0x1a4c31543a9872e 0x118424d43f38a36) (w 0x13462308498889f 0x86c3ca896903ed 0x86e42d833883ef 0x265a349c0e502e9))))) (q (q (q (q (w 0x1b9e1c983c3135a 0x195a3a2c0c505e1 0x16dc32a47618bfa 0xe7420b85bc8b6f) (w 0x16f431b86548ec7 0x2bc23747938b32 0x1e6608784c88f2b 0x1e6e39384f50f7d)) (q (w 0x13943df83670e4d 0x8ac19d479d89c6 0x101c23e82ca8f3f 0x5340a581f10486) (w 0x53609087668297 0x1ef2165c34706fd 0x8b419f44078626 0x151c2a489d688fb))) (q (q (w 0x536091814c8f43 0x145a3d2c231067d 0x45433547a7896a 0xd541be48378222) (w 0xb343244847861a 0x199244bc35506fa 0xdf2484c27304ea 0x6da4abc3430616)) (q (w 0x136a4b2c27304ea 0xb4c19f49678276 0x343b349698676 0xcea4c3c7b3001e) (w 0x9ac0f249938262 0x244c341e5803e 0x26860ca8708930f 0xcea4d8c53d04dd)))) (q (q (q (w 0x8b419d49cd86ce 0x27ce0fe855a939f 0x134a50ac2d30cb1 0x1352056c4d7015a) (w 0xfe250ec4890902 0xcfc49484db045a 0x14942f2861a945b 0x4dc0998766945f)) (q (w 0x15c420783f6946f 0xe542604a3b8af2 0x1ecc4c344bf897e 0x261e15d83388983) (w 0x293e1b3812902bd 0x7a252ac61110f9 0x76c1374a6583fa 0xcec055833694d7))) (q (q (w 0x29e612785c094ef 0xe7253dc10902d9 0x1c7a53ec877074e 0x21ec26a4a7f831a) (w 0x2a0e226842e9503 0x6ca542c2d7057d 0x2242543c0a7003a 0xdc2544c1bf0516)) (q (w 0x2a361278a8b85a6 0x291a547c0a70365 0x291e26d84d70906 0x22da2c1c5830c8d) (w 0x8ac4cd4a918476 0x2a5607d81a29527 0x2a5e1a3818b06fd 0x294e2bc8a530add))))))) (q (q (q (q (q (q (w 0x263a54cc2a305dd 0x14ac45b4a9b84f2 0x194417048b78712 0x194612a85a485c3) (w 0x278a54ec8950739 0x140426b4a9f84ee 0x240419c4aa1824e 0x11bc24184d69203)) (q (w 0x82c1304aa392f6 0x2a9e241846e954b 0x119e1ce84671501 0xe5427c89b71501) (w 0x26de0e6825e89f3 0xd3614e834d0651 0x1ff2554c2770ddd 0x10341fd4aab8bd2))) (q (q (w 0x198c34681d4955b 0x2ac61e183ae955f 0x15e2559c5550b79 0x146a55ac571081e) (w 0x35424d4ab78876 0x1d6408387389573 0x164c2b84abb8f9a 0x15c4328833a957b)) (q (w 0xd241944651956a 0x3400486ba957f 0x243b54ac1901a 0x1a22561c7c7001a) (w 0x6bc1374ac5826a 0x2b1e00680090362 0x2716137803f1389 0x2b0a564c4610991)))) (q (q (q (w 0x4dc19d4ac3801e 0x2b3653b89c49597 0xcea563c00f158d 0x2b3e1108acd959a) (w 0x1d4c004800d0d61 0x1822568c753001e 0x196c569c657091a 0x170c20a88ae95ab)) (q (w 0x1cc0d84ad78b7e 0x88e145826f0446 0xcda56cc0af09b5 0x7e41374adb85b2) (w 0x2b4c5184add83fe 0x28d2518c3650b2e 0x240c3044ad386ca 0x2b7e2cd8a889207))) (q (q (w 0x165e11285970ae1 0x181a56dc2d115b5 0x11243f346079206 0x139439f4903887a) (w 0x12d437f4ae189c6 0x12d43874ae38e7a 0x163c2df4ae58ff6 0x2ba636081ca95cf)) (q (w 0x42210c3db0841 0x2bae039806700da 0x1ff2576c13b0675 0x2b86570872f09ea) (w 0xcea483c9070fd1 0xce2577c1370082 0x17e432b4a87950e 0x2a1e5778a868bf3))))) (q (q (q (q (w 0xcda577c4170b41 0x8b451d4af186c2 0x2bd6116857895e7 0x2292517c615145d) (w 0x1d5a477c00b11de 0x2bbc32c4af78afa 0x2be616e8aef8cae 0x2bee137822d15ad)) (q (w 0x8ac57ec0630361 0x18c02e81ae95ff 0x1ac257fcaff04de 0x2b42580c06300ba) (w 0x1422581c28f0516 0x12344fa841310f6 0x2c1e1128abc960b 0x7c416484030e85))) (q (q (w 0x191c32285af0482 0x4bc26b45af8b62 0x54012474387ea 0x19c40db4015877e) (w 0x20c042823d002a 0x8f61cb8456804b 0xefe02f80650d61 0x19c6149829515a1)) (q (w 0x264a584c02f01ed 0x2794473499386ce 0x2c1432d49e58b1e 0x153c2df4b058cae) (w 0x18041b086568a9f 0x2c3630887549617 0xdf2587c4a90a35 0x163c32b4b118606)))) (q (q (q (w 0xa8c18182f09627 0x2c5e1ed874e962b 0xe7258cc3db0995 0x4c426a4b1b88aa) (w 0x2c7e1b48658963b 0x1d3a590c2150ac5 0x1b5c2fa4b2389c6 0x27d41b5865c964b)) (q (w 0x2ca60ca898e964f 0x2cae38284ab0db1 0x2cb625384a90e35 0x209a597c4b50e01) (w 0x12a438c4b3187b6 0x2cd6020826e9667 0x2cde30984a70eb9 0xcfa59cc55715ad))) (q (q (w 0x1a4259dc2b704da 0x2cf629683830742 0x1eb2456c1851159 0x3fa59fc7b90876) (w 0x180c1ce4b418176 0xd1c0c7837e9687 0x28ac18c8b40968b 0x36c06f8766968f)) (q (w 0xf3c1e980fe9693 0x14cc4754b4b8ab6 0x149e299852691d7 0x168a170c48d05c1) (w 0x186452a45a38a6e 0x560f7801494ab 0x2d220f7c069077d 0x17ec4bf43bf81c2)))))) (q (q (q (q (q (w 0x1b7600786dc92ff 0x2b7a5a4c44d1565 0xf243734adf838e 0x22de0d688b68dcf) (w 0x299a518c1c51461 0xe141f24a678a62 0xf961cd84f8870b 0x2c9a27cc18f12a9)) (q (w 0x4d44774b27838e 0x2ce60df8b3891df 0x1e125a3c1c9168d 0x14bc4eb47858726) (w 0x1e8629687a093af 0x2a4a544c1c71511 0x9342d04a938016 0x15042ef88d4969b))) (q (q (w 0x2b0e3e38ac2969f 0x1bf25a8c4dd09a9 0x1cb25a9c7ed087a 0x8da5aac6e1087a) (w 0x2d5e1378b35049a 0x16fa5acc393115d 0x79a5adc5350a6e 0x156a5aec1c10c32)) (q (w 0x4843494b5996b2 0x11602289c496bf 0x8ca5b0c0e102e9 0x8ce2b8856f0092) (w 0x1ac22a6c6a10a99 0x1692350c07700e2 0x1b625b1c571156a 0x2044004800d001e)))) (q (q (q (w 0x2d9e1ed856696cb 0x5025b4c22d1599 0x8941374b6b814a 0x2db601f807a844b) (w 0x292e2cd86071495 0x24006800f0369 0xab436e4b6f8a66 0x20b42f4882896e3)) (q (w 0x1a66341869896e7 0xce25bac5e90f79 0x19aa56cc13d15b2 0x135a081c1050206) (w 0xfd44bd4b778262 0xcec1b18b7096f3 0x12c0a74b7b867e 0x2df652f86a68097))) (q (q (w 0x1ac25bfc0630d61 0x71457c4b81803a 0x2e0e255844e95f3 0x2bbc56a83a90c11) (w 0x2e1615b83368753 0x2d425accb5915ad 0x4f44e24b5188b6 0x2e2615182f0970f)) (q (w 0x2e2e56d8add16dd 0x2bb25c6c3610671 0x19625c7c20b0682 0x2436d43dd87ba) (w 0x2e46402800f001a 0x6c25c9c22114ed 0x1dba5cac00f0012 0x1f84007800d0012))))) (q (q (q (q (w 0x1ea410a87b6972f 0x1e9e3d3870a9733 0x2e6e36884e50ee5 0x6260c681890dbd) (w 0x63606a80c70e11 0x1ad25cec00d0021 0x2004006800f0012 0x2b060078ac09003)) (q (w 0x15ec5cfc3d70ac9 0x2e8e22885c29743 0x5d25d2c0d505e5 0x9e41bf4ba7803a) (w 0xc0c0be837c9753 0xa8615082f482fb 0x141a20cc4190b49 0x141e0af815b00aa))) (q (q (w 0x169621183db102d 0x191a5d5c855102d 0x13b43524bad848a 0x268e1aa89a2975f) (w 0x5d25d8c22d1325 0x2ece0928a87950e 0x15925dac2551599 0x13b43534bb78416)) (q (w 0xfd42bc4bb989e2 0x253e258894e9777 0x1a9a5d7c4f1175d 0xeec3124bbd8a8e) (w 0x2f061588338977f 0x1a225e1c01703a5 0x10242c54bc58242 0x2f1e1f780ac8b17)))) (q (q (q (w 0x2f2625684b113ad 0x145a4dbc20b136d 0x253c3368bb91422 0x258a5e5c84706fa) (w 0x20dc0b64bcd87de 0x17942b684da979f 0x45432f4bd188d6 0x1626340858897a7)) (q (w 0xdf2340c57d0ac5 0xfb42ba4bd5830a 0x7341374bd78b22 0x2f6e068865e97b3) (w 0x170a573c55315cd 0x2df21e6c3d3079a 0xf2c43d4b7d8882 0x2f7e00f8a6497bb))) (q (q (w 0x1e625ecc20b17b1 0x11dc2fb479989ca 0x2f8e345866497c3 0x2f9618d85570c71) (w 0x14621a7c34f0cc9 0x9e44f14be789ca 0x225420b839c97d3 0x73c1774beb8b82)) (q (w 0x4445e94bed860e 0x2f6a5f7c66517a7 0x85419440cb8196 0x2fc62ff88ce97b7) (w 0x2f862e88be10ba9 0x19b434386d70a3e 0x17b42e84bf38cca 0x1afe35f81b70a3e))))))))) (q (q (q (q (q (q (q (q (w 0x19625fac20d04bd 0x163c2e04bf78bf6 0x2fae2448bea97f3 0x2fee12482510ae9) (w 0x195a58dc4531635 0x9ba5fec2dd05b2 0x75c5ffcb35046e 0x300e22a88fc9803)) (q (w 0x17d2602c4dd0cb1 0x301e313862b08f6 0x170a2c6ca010b19 0x27ea500c55108aa) (w 0xc545a049fb9806 0x302e18287269813 0x1eba606c4610cc1 0x138c3fd4c0f92b6))) (q (q (w 0x88456b4c119066 0x305613b88de9827 0xe124e3c22b138d 0x10f43f543858076) (w 0x305e28b8519094e 0xcfa60cc5531745 0x20aa3bec3390efa 0x110c35349b39366)) (q (w 0xe0260dc4a50946 0x307e1808c1d8502 0x19221aec69906b9 0xd6c396469989c6) (w 0x954127854e9843 0x145c25386fa9847 0x2d5442b4c17982e 0x2d4c42b4c258e7a)))) (q (q (q (w 0x305c61284f51066 0xf4e1e98034982f 0x240c376843b0ded 0x309621e86f29207) (w 0x20aa613c4970849 0x145c2248c29894e 0x129c28b4c2b8a32 0x30be21e87dc985b)) (q (w 0x30c628b851b09c6 0x11442ab82950b85 0x231c20387089867 0x303e60787be880f) (w 0x30d60c680c90e01 0x2e5261bc0c702dd 0x340a04b95801a 0x20345604c39801e))) (q (q (w 0x128c27988449583 0xc143744c3b894a 0xdf413b8c3d8df6 0xc141be4c3f86fe) (w 0x310e2ac85c29883 0x2832520c5451481 0x25b2506c0490ad6 0xfd42ba496d84f2)) (q (w 0x1bf427186ee988b 0x31262098456988f 0x20b2591cb230ebd 0x502625c73906b6) (w 0x2e5419f4c4d807e 0x10f44c44c4f8dba 0x13cc27786a698a3 0x1d1c620875c98a7))))) (q (q (q (q (w 0x315e1ad88d098ab 0x189262cc32504c1 0x19d262dc5310a5a 0x3543d7466f8cde) (w 0x3176089869c8ceb 0x1b3260dc66d1835 0x1b363228649080a 0x138428c83ff0995)) (q (w 0x14003814098bf 0x31864d18bb88283 0x2e72631cb5b1011 0x1b725cec009001e) (w 0x2ec07a4c6585ae 0x31a626e89e498cf 0xe12464c8c91049 0xeec533438587fe))) (q (q (w 0x31ae13c88de94cf 0x2e8a60cc2951831 0x2592636c2950ab2 0x65c3704c6f8586) (w 0x13945644c71831e 0x31d606e86b098e7 0x31de18284a70c55 0x31e61b1835f15a1)) (q (w 0x57263dc19706fd 0x302c39e4c7d9076 0x234e46987ac9817 0x31fe260830516c9) (w 0x1af2640c5010cb5 0x320e0068009001e 0x1752642c18f0e59 0x2112643c2a308c2)))) (q (q (q (w 0x32263bf88070fae 0x322e2df825515ad 0x94e1b7825302b9 0x47608d811d0cd1) (w 0x13321b7c45b09b1 0x2e521f0c11707c2 0x323610184d98492 0x18a2647c10702d9)) (q (w 0x8544124c91894e 0x60c3704c938fa2 0x8544104c9582f6 0x21443af4c978f9a) (w 0x29fc3714c998fa6 0x5ec4a34a7f992a 0x326e29b8232992b 0x1c0264ec1950e2d))) (q (q (w 0x1dca64fc185032a 0x36007800d0012 0x1faa641c8091905 0x2aba650c70d096a) (w 0x16d41318549034e 0x1fc40064aaf84f6 0x328e25a87d0801b 0x10f437d84b50dbd)) (q (w 0x328628b85191942 0x1b825cec6f11739 0x6260c486ff0326 0x329638e84b51065) (w 0x1fb2651cca30e15 0x2d4a653c72d09ea 0x32a628d851709c6 0x32a465084e31949)))))) (q (q (q (q (q (w 0x60c0c987009957 0x1b8c0bf86de995b 0x12a43894cad995a 0x32c61f78a52995f) (w 0x1e52119c58f0465 0x140458e833907ca 0x2b9461843e58262 0x32846558c470ffa)) (q (w 0x2b9664c87fc8f2b 0x30c63f4843d0df1 0x3266416892b1051 0x145c28d843b194d) (w 0x326664c882a994f 0x2aba655c55315ad 0x98c08a8111002e 0x9ec224816f02da))) (q (q (w 0x13d43654aaf8306 0x32d60d885789967 0xe5c1f689bf13e1 0x2d4c27a8b54996f) (w 0x1c5a65cc5170a36 0x4d43494cbb8952 0x95e12b8418997b 0x30d220cc0790d41)) (q (w 0xb6457c46a185ce 0x22465ad889095f3 0x292a2a6c52d0a99 0x4cc59d4a4b838a) (w 0x162629785889677 0x5ba2c5c52f0b15 0x14bc2c64c358302 0x22d60d588b48b1b)))) (q (q (q (w 0x921f2c36707c9 0x2d6c5f540258352 0x32de35c8cb697d7 0x108a0bdc17b14f5) (w 0x10c5514cbf887a 0x8f61ca823c9983 0x330e07380e50361 0x11bc24183971431)) (q (w 0x13443ec4a19914a 0x6cc19f4cc58706 0x1bbc27286e0998f 0x332e1268b949993) (w 0x210c5cd8ac90d75 0x2d0a666c1370202 0x72443d865908b2 0x33460878736999f))) (q (q (w 0xbea660c00b1981 0x207a5aec2d316ba 0x113c3f94cd39256 0x335e12a8b6299ab) (w 0x336639a810f0fe5 0x206a66dc2b70365 0x2d644484cdd99a6 0xf361e6803496b3)) (q (w 0x337e3e989550e51 0xcaa2d7c9d70b5d 0x323c3af49d7820e 0x106a670c7d30e7e) (w 0x129c5b2405180a2 0x339625387d099c7 0x146a673c4e50ff5 0x20f466e4ce9907e))))) (q (q (q (q (w 0x33ae0d88b62907b 0x2ea2676c3131091 0x9e412f4cef8682 0x33360928ccc99e3) (w 0xadc0728b3b05f5 0x33ce0cb8aea9677 0x20f641e83130e25 0x20f267ac1950e15)) (q (w 0x66c349483d8c2e 0x33e602f87e299ef 0x205267dcce9156e 0x26dc5c24cfd833a) (w 0x2ea417e834105f6 0xadc0fb827919ba 0x20f467d86b501ba 0x4b45b0875481bb))) (q (q (w 0x20543aa49b78e6a 0x63c0c289b70d6a 0x37641e80dd02ee 0x2ebc4d1896506fd) (w 0x2d824dbc5171772 0x37440c4b85824a 0x2e605c80fa81bb 0x33a455b806b0fc5)) (q (w 0x33ca674c0dd19bb 0x5dc0c28755102a 0x206406e883d19d2 0x207a06ec617094e) (w 0xfc35a4ce997d2 0x3845af817519f7 0x33a40bb81850eaa 0x206413c8b450e6a)))) (q (q (q (w 0x3740fb883d0f92 0x17a42d58646907b 0x207c40d834913c6 0x33fe1a2837e99d3) (w 0x33ca674cce90a35 0x61439a875516be 0x1f246748177031e 0x129c40c80dd107a)) (q (w 0x89c1d440dd8c2e 0xab415c81b313da 0xd9c19d8339056e 0x7dc67687128573) (w 0x1cd40bd87f2907b 0x27340d1417b8eaa 0x27360ba805b0082 0x1bfc674c3671765))) (q (q (w 0x5dc0c78195193e 0x1d3a41ec0dd107a 0xea2676c75b089e 0xce41188227055a) (w 0x33bc06e86170676 0xadc0d84cef83ee 0x26ec680c33b0672 0x33be0fb827919de)) (q (w 0x4dc096813f02f5 0x4cc6664d0399de 0x1ad4094817a999b 0x1ad20bdc617199a) (w 0x33bc681817b027a 0x2d8415c871e82f7 0x63c0bb883d01ba 0x1c7a06ec17b030a))))))) (q (q (q (q (q (q (w 0x31d215cc137025a 0x494368483d81c2 0x4a43584c758266 0x37415c8c750e3e) (w 0x20640bd818f030a 0x5ee487837e81bb 0x135a15cc88b1751 0x240c5074ccd92a2)) (q (w 0x1bca507c05b00de 0x7dc5578ab719f2 0x1f243aa84a70faa 0x283e06e8a0f05ce) (w 0x1d545b0805b0dbd 0x5dc0cb8185032a 0x67c07a4aaf941e 0x20fc42c4cef816e))) (q (q (w 0x1d5267cc27919ee 0x1fcc3e48cf910a2 0x67c3894cf98572 0x20fc424815f0626) (w 0x2ea428d83411116 0x129c4a884d50146 0x2abc06e86b519f2 0x20f40ba483f83ee)) (q (w 0x1d5267cc7050d62 0x6140ca8cf90d26 0x20fe557883f02ee 0x111435289f71091) (w 0x317c1a2834309be 0x1ddc5d485170a36 0x7dc3e487ff0faa 0x1fcc09582b893ef)))) (q (q (q (w 0x40435a84a713ee 0x283c0fb80dd107e 0xae601f883e81bb 0x63c35a81210e69) (w 0x3740c282b90eaa 0x30c24d40dd907e 0x20fe189889e8573 0x12624fbc19d0e2d)) (q (w 0x37440c45c98b92 0x283e42887f281bb 0x8bc5dd4aaf8eaa 0x3742538cdc9777) (w 0x8b415b833e98bf 0x2a44a888f299bb 0xbec17e862a9a07 0x340e25382b71a06))) (q (q (w 0x34160c781850e3d 0x1d32676c18519d9 0x140426a4d07830a 0x342e0c287549a13) (w 0x65467c4d0d80da 0x3402687c18519f3 0x1a4c6854d1186ce 0x63c0ca86fe9a27)) (q (w 0x3e446180f49a2b 0x63c5af87349187 0x317c68681770d6a 0x61435840dd81ba) (w 0x345e68281291a1b 0x206462f80dd1a15 0x317e614851681bb 0x37440e4d199096))))) (q (q (q (q (w 0x346e1a2866c81bb 0x347609981370db1 0x273268fc4e50e69 0x30c3778175033a) (w 0x1bc3ee8cd5087a 0x347c3fc84a70a36 0x273630b8c2d15c2 0x182401e849102c5)) (q (w 0x196419d833905ae 0x145c65484dd06ce 0x32a60cc8b60807b 0x2cb402d806f0079) (w 0xf630b89cd1952 0xc4c036889f0f2d 0x32a401e870f0dde 0xf63aa89cd00b6))) (q (q (w 0x1e5e0d581ad0ba9 0x34c06683b30d39 0x1ddc40d844f09a2 0x138426f8c5b0a36) (w 0xdc2538cc50a2e 0xf63f9803d0c2e 0x30b234ec8b116b9 0x256c40f49cd95c2)) (q (w 0x331a691c4a71a43 0x145a663ccdd045a 0xf46918d111a3e 0x1d5201ec7f3094e) (w 0x1cd438988511952 0x10c4272893f0f92 0xf425385170a36 0x21443e4403d81ba)))) (q (q (q (w 0xc4460e4d118eaa 0x6ac1978768983b 0x1e241ce4d238352 0x239c49a88668f13) (w 0x145c28d84dd0862 0x19ec49f80d8926b 0x134400c83b30cce 0x33142188c5b089e)) (q (w 0x23841258a4a998b 0x103c48d4d258466 0x265c21783930732 0xa3c0eb826e9a4f) (w 0xf601e87f29a53 0x34ae470824b0465 0x34b6024800b1545 0x2a8a3cfc79f1a01))) (q (q (w 0x33746638aa387ea 0x1f643c18bca99bb 0x26da5e5c5e9120e 0x174c1dd87d90f06) (w 0x316c28d8bcb0c4a 0xc341bf827504e6 0xd0414d881f06fa 0xfc4024833b067e)) (q (w 0x135c22d87810d6a 0x7dc28b84dd09aa 0x18944ff86468093 0x159415b8912936f) (w 0x17a431e88230d76 0xdfc2188271136e 0x135c1eb85170a36 0xf43cf834101ba)))))) (q (q (q (q (q (w 0x124660881f12a2 0x34b419d4049807a 0x2c551463d9a02 0x7f44a985be9227) (w 0x2a42b582fb03ce 0xbf426e84d509ae 0xcfc2f4837d0c92 0xfbc5e549ff856e)) (q (w 0x9cc13a84d7136e 0xdfc26e843104e2 0x27fc40585170a36 0x244c40f81f70d6a) (w 0x12466e863d0682 0x126253803d01ba 0x10c31ec1b31201 0x137426a84d70f02))) (q (q (w 0x24d401e80490a2e 0x244e253804901ba 0x2d6c4ffc65317b9 0x7f468181b89547) (w 0x9c42e18ac70a8a 0xd8428d837f0862 0x254443c83411982 0x1244898adf0f3e)) (q (w 0x12625380dd007a 0x268c3368bad06fd 0x173c0d683891772 0x316c26a83bb08b6) (w 0x137418683110c4a 0x17a428b851b1256 0x129c01e881f1036 0xf7c0a2836c83fb)))) (q (q (q (w 0x1964238859b16ba 0x18ec47b846f0caa 0x254c621438989ba 0x11a417d878903ce) (w 0xe0c1d98389015e 0x100c21884c30932 0x79e22d84dd10f2 0x79a1c4c2d71429)) (q (w 0x239422d82fd0572 0x146c62d84dd09aa 0x3740fe803d0a2e 0xfe20f3c4a70092) (w 0x199a15cc06d00f2 0xdc237865f08e2 0x2f3c35640378016 0xdc1fc841d14b6))) (q (q (w 0x1ddc3e48755019a 0x126c24c80190706 0x12641d982b908b6 0x135426b845908b6) (w 0x146c26e840318b6 0x7f425389350a2e 0x12401e80dd03ce 0xc41ea40378c2e)) (q (w 0x233c21740318ab2 0x129c69087f2807b 0x79e27a88d08093 0x1aec43981fd86b6) (w 0x4c409e813f0da2 0x21cc4aa86d08573 0x26da3c4c135024e 0x8e41548ce10bd2))))) (q (q (q (q (w 0xdf4162827103e2 0x221c195837f065a 0x337c28d843118b6 0x1e2435a80970256) (w 0xae408082e7007e 0xae617e8bd48553 0x37402484a70551 0x13d46164049806e)) (q (w 0x1e261f78cb48553 0x1e7e28b8d1f0fe5 0x244e01b86b5025a 0xdc48981290f3d) (w 0xbf417d4913894e 0x137447281b3035e 0x129c0b585170186 0x4ec09e813f0d62))) (q (q (w 0x12401b81011226 0x1e7c09186b49227 0xfc0a1479f806e 0x129c489879f006e) (w 0x137c662873a8287 0x1e7e20187f309ca 0x146a49acc2f0ddd 0x4840b385170f3e)) (q (w 0x129c04b80dd05ce 0x244c68880370286 0x129c4a841438fe6 0x1a94637837e8f3f) (w 0xecc2cd834106da 0x126432a86590706 0x27c422d88f708e2 0x1ad4023812f09a6)))) (q (q (q (w 0x100c26e81011a46 0x11e62d85170a36 0x134e080816d0831 0x9c42e189f316ad) (w 0x246c32c834106fe 0x286c4978395090a 0x21e402381f709a6 0x146c26e843108b2)) (q (w 0x50c06e80370a2e 0x1d52023c9130092 0x404023813502da 0x11e2538143006e) (w 0x279432d812b06d9 0x15bc54484cf0362 0x163c4708d2511b2 0x1244898143008e))) (q (q (w 0xde01b80dd11aa 0xda023c42907ed 0x65436f40378c2e 0x50e02d8049832e) (w 0x30c67684d381c2 0x1b7c0ba8d0a8dbf 0x343c253803702ee 0x5dc689803702ee)) (q (w 0x134c67c46df806e 0x5dc0b3869302ea 0x4dc0c78c7489a7 0x244e0c7873491ef) (w 0x1b7c01b8cfb0242 0x34140968d168dbf 0xdc36f8d0a92a7 0x63c36846df8c2e)))))))) (q (q (q (q (q (q (q (w 0x32f4269803f024e 0xdc36f8d0b02ee 0x134e0c28752806f 0x272236fc0371039) (w 0x71c64d49b785fa 0xadc48049f38a66 0x250e09a8942942b 0x2d5e1cb840f13e1)) (q (w 0x2d7629a85370b79 0x2f2e1f8803f09ad 0x2a1a422c5811089 0x6ec6754bcf8276) (w 0x4e44304bdd836a 0x29c65e88a7090c3 0x1af25e8c57d0ac9 0x28d2617c133026e))) (q (q (w 0xb6c05f4c6f8c1e 0x15ba64dc0f701fa 0x2c643fe4415882a 0x1d5a662c8270fda) (w 0x33763a7874d13d2 0x1d3a66fc1970de9 0x6143ab4ce1830a 0x1c560ca871499d7)) (q (w 0x108a676c43d0a31 0x2f525a9c7ed16a6 0x1c8a508c5171422 0x1c8e2068bfb0826) (w 0x1bca57bcaf70eb1 0x10ec3fb4bfb832e 0x163c1e54cf98fba 0x29761c98a5c99f7)))) (q (q (q (w 0x340e3a6843b0eb1 0xdea687c30d0cc9 0x63c39c4d1184f2 0x145c64289771a27) (w 0x345e2038380990b 0x1fb268fc43b1939 0x6fc6554c219842 0x86e4e3821a9957)) (q (w 0x4b409481b11389 0xa4c14a8ac29a43 0x34b642d88b29a47 0x1c12697c1290369) (w 0x6c419b4d3180b6 0x271c10d885b0252 0x1c340ca8a9a8437 0x34ba54dc7e70f5a))) (q (q (w 0x8ac0d84d2f825a 0x9c41a08acc9a67 0x1d7269ac38106fa 0x6143a34d37830a) (w 0x2c5e58b87569a73 0x1a5c2c78b051235 0x241e48387ea9a77 0x1a860c686a10e8d)) (q (w 0x34f6010801b07a9 0x1ea69fc01f03d1 0x9ba0f4c1e9166a 0x30e46274b3597be) (w 0x30e627187f897bf 0x12be25784b30d4d 0x110428c84090b65 0x1462ce80508967))))) (q (q (q (q (w 0x313e21984e10a31 0x58a0b2c9f502c9 0x4c45bd41638146 0x5c0f68a9096f7) (w 0x98c13080990072 0x2a46164816f02da 0x5d253cc59b14f1 0x350e0928d418336)) (q (w 0x20d610a89e31069 0xdfa6a2c1f50a99 0x1aea548c3811522 0x1846a3c1750242) (w 0xd0c1bd4d4980b6 0x84c33481b705fe 0x9840e781d1041a 0x16c35d4d4b84c6))) (q (q (w 0x1be26a7c0611a9b 0x63c39d81971a92 0x35260bb81850eb6 0x352406d80df1a99) (w 0x65c3ad87190df2 0x1aea6a4c185032a 0x15d26a6c0df01b6 0x1e922bac3d70416)) (q (w 0x2c02247a5826e 0x5740798094808b 0xcba6a8c05501e7 0x238c5d44d53842a) (w 0x35566a4848b0912 0x1b5c35383bb11d1 0x9cc13a830d0cda 0x145c1bf88e50806)))) (q (q (q (w 0x202c6a4863b0a36 0x11c425087830fb2 0x122c24486590682 0x9c449e881a91d3) (w 0x65428d837f0862 0x23a441784b70e32 0x355441486590682 0x23a6244848b0942)) (q (w 0x2492023c40b008d 0x9821e4c3c90786 0x9043364d5584f6 0x1dc03881b29aaf) (w 0x4f405488a49ab3 0x15c42c986509ab7 0x115422989e08b27 0x357623084cc8ca3))) (q (q (w 0x7da6afcb0d0eb9 0x9a411a4d61851e 0x2e526b1c2490082 0x25d26b2c31b0632) (w 0x2d24467839d131a 0x263656d8a3492eb 0x170a69fcd3f04dd 0x26520ffc55703fe)) (q (w 0x24f42e185990aaa 0x15c249ecbf90b82 0xa8c3e6499591d6 0x155c0ff86389acf) (w 0x4ac0b184d483ff 0x35a64e281f682c7 0x1fd63fa8bdb19a1 0x28be2f28527145d)))))) (q (q (q (q (q (w 0x334638d80c90f79 0x35ae123823f0659 0x170a6b6c59b1565 0x166c51c4d6f8aaa) (w 0x16de2db86389473 0x19626b8cbab0f91 0x9a46954d7390f6 0xfec4708b951616)) (q (w 0x195c021840d14f2 0x18b42dc896b0caa 0x23ac5ae85550aae 0x327c0b743fb927a) (w 0xc64586840d8d42 0x18041fd86390c26 0x1e403482969aeb 0x166c49e81c11aea))) (q (q (w 0x35c26bac3fb0b7a 0x18e40dc864f14ee 0x1a40fb88a9052e 0x9c403c806f00ea) (w 0x354230849e9aef 0x2b04260800d093f 0x7dc51a8d709af3 0x35e40ff828f0c9e)) (q (w 0x166c30782710c26 0x265c1cf893d1ac6 0x35d46bb8b0d0b32 0x219c2de859b1ac6) (w 0xfee308893d07f6 0x3c2ab8d770b85 0x1bc03a89a50d6a 0x163c3088b5d00f2)))) (q (q (q (w 0xe7443d8942927b 0x22c411b8d76932f 0x265c2aa85c30c72 0x1e145ae81bd026a) (w 0x18042c7861107f6 0x24f60378075127a 0x1ba24cbcb4913c1 0xdfc13b806514c6)) (q (w 0x34142dc8b3503ee 0xb641b482370c72 0x163c5ae80091466 0x7fc32c8341161a) (w 0x124a6b1c59b0bfe 0x124e16f81bd08d2 0x3c06a8d0d02dd 0x7fc6b184930982))) (q (q (w 0x21ec1f885ff0cb2 0x2c34309896b073a 0x2d743c289970b36 0x193c15c863883ff) (w 0x4040b542b98682 0x11bc06a8d0d09aa 0x224c0b544938ece 0x28d40d0809f0d42)) (q (w 0x16445689a502c6 0x3c619828f0402 0xae432c86310926 0x1e143078b5d1796) (w 0x166c58686130b1e 0x341451340598b86 0x9c402c85010c9a 0xc6420640598b86))))) (q (q (q (q (w 0x34f402c86010c72 0x2c340ff83950aaa 0x1e144cb859b127a 0x2d74308861307f6) (w 0x27e218851880b3 0x58e02c8451115a 0xdf20ffc53917e1 0xbf41a08451115a)) (q (w 0x13740ff86590b6e 0x29620b1c05902c6 0xae643c86f109ba 0x10c418ccc710a31) (w 0x114415c844d13ea 0x163c58243fb8862 0x18c60ff86588927 0x1ad4007831b0091))) (q (q (w 0x193e17e837d00ea 0x24f618d804906f9 0xd0421882b90c9d 0x166c31885b705b2) (w 0xfec22881ff0caa 0xd0449e43fb80de 0x65c44f464f85fa 0x193c00780090022)) (q (w 0x195417e82d90b36 0x1e40fb81ff0b6e 0xfec26e863100de 0x58c22884310572) (w 0x26020ffc61100b2 0x227215cc56f0816 0xa2c56742d9821e 0x1c8c125865a87f7)))) (q (q (q (w 0x1f8a2dbc59b11c2 0x34d20ffc61103fe 0x11842e94631845a 0x13341f08c5c8c9f) (w 0xe8c1d084e909ce 0xf861ed842713d2 0x139e298852b0b9d 0x13a60d481ad0acd)) (q (w 0x109c273838307c1 0xf861ed84e908c2 0xdfa228c4510b81 0xf5c26544e784ee) (w 0xa407188708b9f 0x1c8e00e80f68053 0x170a438c08b18f9 0x114c04a493d8aa6))) (q (q (w 0x13740af499780aa 0x2dc0ae4a278682 0xeb601083ac94b3 0x2da2567c57d0c8d) (w 0x32a128c25504a2 0x2bc15f4255820a 0x2fc622485189797 0x2bba155c2c70555)) (q (w 0x150a619c1c50c02 0x195a215c5c30856 0x23824a2c361128a 0x29043154c5d845a) (w 0x7cc4e94a418a36 0x150c1e083ac93a7 0xeb62a981db127a 0xf062df8bb515ad))))))) (q (q (q (q (q (q (w 0x15920f2c1e50a85 0x1de419b4bb587b6 0x49419d47798672 0xf0660983c098fb) (w 0x1144e2813300f5 0xd8c1af8ac6808b 0x11841ed84cc9827 0x1ebc3d687b71a7b)) (q (w 0x1d5c69e875a9ac7 0xcda69ec74d0e9e 0x15a44b549a99352 0x23ac29985251236) (w 0x128c25286a68ad3 0x10e421a86a69ae3 0x1ed430887bc886b 0x185429085428873))) (q (q (w 0x35de142837e9aeb 0x22925a7cb4f04dd 0x2e0c21c4d7988d6 0x29543da44398e12) (w 0x1eb421e81770a36 0x18443da4a5580f2 0x295403386e89707 0x35ee55b87b894ab)) (q (w 0x35f6374843d0a35 0x35fe03c87ad00ce 0x1c24562807310dd 0x360612d819310df) (w 0x36046bf84a910dd 0x295412d80670dd2 0x35fe639872690df 0x5d26c0c101029a)))) (q (q (q (w 0x360403683bf877e 0x295443787af00e6 0x5d40398d809b07 0x1ebc6c184390186) (w 0x1ed221cca5510de 0x10e621c87bb0c2a 0x24e017809302c9 0x22020b2c5e90c89)) (q (w 0xd9464146458b1e 0xbe419f486f86c2 0x220630c881885f3 0x1cda52acaf90751) (w 0x1d3a6c0c82709d6 0x360e268849d0cea 0x1cf26c2c3050fa1 0x35245314d8782f2))) (q (q (w 0x260a6c4c7bb0eb6 0x13524c1c7a50462 0x176c2ec83390a52 0xa2c0fb45298c1e) (w 0x6fc2cd88908bb3 0x362e151832e9123 0x29aa1d5c3ab0a85 0x247c0ff4d8d851e)) (q (w 0x25d62c889749b1f 0x25bc323847f0be5 0x85412f45f38692 0x1eea6c8c7cf1046) (w 0x2fbc0b64d938196 0x34417f8301068a 0x2fbe0b7838106fe 0x233c43d86af11cd))))) (q (q (q (q (w 0x1e0445246af889a 0x3ea6cac00b027a 0x67c584402b8056 0x2fe410188669613) (w 0x2a405180fa8407 0xcc515831b08de 0x31f2019c3950726 0x128431c4c7d86ce)) (q (w 0x2ae0558c4c9b2f 0x245a3a2c3030e89 0x245e07a80f907a2 0x23607d808d01f1) (w 0x2b9a023c043008d 0x4a40ad4c4d84e2 0x267e1b3899e9b33 0x136a565c2311595))) (q (q (w 0x2faa462c4d7118a 0xa2c36e4beb9076 0xab4694826f1b37 0x145c5a8849a9b3b) (w 0x367e486837e96a3 0x15c26d0c35b0dc1 0xeec6a24da3845a 0xf429f85689b4b)) (q (w 0xe5c51483eb0896 0x184c06e43eb8726 0x14fe6008ac68897 0x2e1a2b4c4fd14a1) (w 0x7145694c018666 0x16865a685a115a7 0x17fe1ca85ff1ae5 0x5d25a6c5570b85)))) (q (q (q (w 0x14dc6654d73833a 0x20f6071883c9997 0x2af263ac13718e9 0x13f422c4abd8452) (w 0x13f60908cf688b3 0x2d5a1cdc39b0bfd 0x2c6ad45ff882e 0x28560058a1496af)) (q (w 0x368a67bc00b1af1 0x184c637425184a2 0x2fae5ad8bea98df 0x2c1248dcb5d1235) (w 0x165465b46978d2e 0x8760d4821c8b2b 0xca4e9c52d13a5 0xe641f540338386))) (q (q (w 0x167e2d0859e87d7 0x3542018c3950061 0xa3c1d645a1833e 0x260e0058982875b) (w 0xda11fc23f1069 0x4fc66040378c3a 0xc622a8030906b 0x17922c9c22d0b25)) (q (w 0x49c4514b058a52 0xd941b08b6e9147 0x32de182874696bb 0x160a660c27313a5) (w 0x16943f9435186a2 0x1d3c606875c8b07 0x221644285d28b4b 0x16f26a8c3890db9)))))) (q (q (q (q (q (w 0x164415c85c1191a 0x94c0af42b9956a 0x86e1b3821a84a7 0x1ee003800b00f5) (w 0x33b22c8cb310ff9 0x6143ac41838306 0x5dc0b08d04956b 0x323665b875c9663)) (q (w 0x20aa6adcd850f51 0x27426bcc7b9060a 0x2adc4154d858572 0xc144314da78fd6) (w 0x1d6414286e29b53 0x36b627187ec9b57 0x221c394835b0fa5 0x2c7e2fe8b1e910f))) (q (q (w 0x366a6d6cdad0fb9 0xaec5384d9b851e 0x2a9c26d4a71827a 0x1a7c3614aa789ae) (w 0x332c2bc46c394b6 0x64c28d4ccb8ade 0xd2415188308327 0x1d52196c32d065e)) (q (w 0x1d8a6d7c7b501aa 0x14523b1c4891076 0x1c4a68fc5171a3e 0x36c624d87b50192) (w 0x2d326d9c43b0f99 0x3544a34b4d851e 0x36de6d7849a9b6b 0x145c28d84371771)))) (q (q (q (w 0x225c12286649b73 0xdfc1be81f10c96 0xe411c821c8c97 0x52a10ec32b0652) (w 0x90c0a7414b8772 0x1a9c33c866d016a 0x166432d40b58722 0x2b420a7c9f5073a)) (q (w 0x3d2121c289051a 0x29c050833115ba 0x11840358cdc8513 0x1d6c26e85010e9e) (w 0x1c05b821b149e 0x2bfc10dc36716d2 0x5dc64f82431a0a 0x297c5de862a8723))) (q (q (w 0x24441bd84f10a1e 0x1d5c56785f10bde 0x1d643a887410e96 0x19e4427826e8cf3) (w 0x7e4102875d15f6 0x6fc12d82fd0636 0x11f20fcc75f063e 0x18c57f89530512)) (q (w 0x8160bb8243005a 0x24f43ae8c8d0cf1 0x20f443887550c22 0x1d4c0fc8cef01fe) (w 0x4a4005802d0ebe 0x7e60bb8d05016e 0xe441a0820515fe 0x340c48a42058486))))) (q (q (q (q (w 0x7e41bb85c10eb2 0x1ac403587570ebe 0x168c045806300ba 0x1ac405b815f02b6) (w 0x6fc031805d12a6 0x8145b481771a0a 0x327c0e082430722 0x7e653b8b7e8117)) (q (w 0xc7c12d884f13da 0x24542888910840b 0x30c178837906ea 0x1d1c358802701ea) (w 0xa6c15682b105a2 0x1d32121c0bb02ee 0x1ac43ab8bb500ee 0x82c09881290e9e))) (q (q (w 0x2bdc12183370672 0x8143ab875f0eb2 0x34140458c79138e 0x18c6904205993e) (w 0x2e0448b42438522 0x22c40af80550562 0x814121815b0672 0x327c3a981770176)) (q (w 0x22c6828c79138e 0x2b445c98b7e80ab 0x31e44e38055040b 0x18a202acd050116) (w 0x179c25080e3191a 0x1d7417280ff01ea 0xa266198af90487 0x323407a80c305e1)))) (q (q (q (w 0xab416882e58e8e 0x4a435882890536 0x31e461980bb138e 0xa6c15682e48513) (w 0x30cc1448b8d1162 0x7e2144c0bb18f2 0xa2418f825b109e 0x271c3a982910126)) (q (w 0x90a049c0bb18f2 0xb745c68d21004e 0x2da461980bb05ae 0x7e65b481c515de) (w 0x3024031821b01d5 0x27d45f5802f1612 0x2dfa10dc0bb0ea6 0x24c0fc821b149e))) (q (q (w 0x81463c89c70176 0x341463c8055138e 0x1560bb8c9f0116 0x22e3db88df1049) (w 0x24e07e82db01ed 0x2ae19d80ab066d 0x2a5a07ec3470e59 0xa3c57341f984ee)) (q (w 0x1bdc0c08a90840b 0x1dfc40387d7121e 0x1d640bc87388437 0xa2613c85b28487) (w 0x1bea156cb2f0eb9 0x139449a42db832e 0xb7628b851b16aa 0x66e39e819b0df5)))))))))) (q (q (q (q (q (q (w 0xc044848bf50cc9 0x33c15042e585fe 0xffc20285608543 0xffe1cb89748723) (w 0x168e1ce88cf1add 0x2fda33cc3bd0b69 0x1ae415c46b18a06 0x97c174885e8573)) (q (w 0x1f5e1a4821517b6 0x1d7241ec18f0dfd 0xf241ce484f90ae 0x80c14b43c9949a) (w 0x216c23e487197f2 0x163c4f589d09223 0x10941da8514926b 0x81c1e94975886e))) (q (q (w 0x1bdc0c08758840f 0x271e271899087a7 0x2e9a0c9c43d0325 0x46426649eb824e) (w 0x2a9419d49ed88c2 0x1bca57cc341149b 0x9dc5484afb84ee 0x2cbe43c8d5095ff)) (q (w 0x17542e884611555 0x86e10d87589557 0x1f543bb87ff15fd 0x28244054b698de6) (w 0x1fbe298852b0fde 0x7dc4568b690ea9 0x282630c807500ee 0x1bbc37d8c0d0df9)))) (q (q (q (w 0x16962d2875e96d3 0x28225bfc07703ed 0xc546334a0980ca 0xb0630b82c09703) (w 0x5825d3c8cf1a4d 0x15e02b8259082e 0x242a0b0c2c105f5 0x273a12cc0a9014a)) (q (w 0x2462160c47d1516 0x9e442c44178382 0xc4431185ae9233 0x16a40b245af861a) (w 0x268c32345158a2a 0x7d439087310b52 0x16cc1648d568b53 0xb1435f4a8b8c8e))) (q (q (w 0x2a2c2be85870f42 0x151c5dc8baf0b52 0x1c84398862503ea 0xb1627685e90e56) (w 0x1cc416284b10b5d 0x13b42f4872b0e42 0x129c495873c858b 0x1afa162c73d058a)) (q (w 0x189c2a487a1058e 0x1a942d785870bd2 0x1cc446881650b0a 0x17a4503872b0e42) (w 0xb1439e84ad0962 0x59428a862482cb 0x59639e85e9058a 0x2d8a162ccd70ae1))))) (q (q (q (q (w 0x48436c425184a2 0x81c31c42c78246 0x6b45b3877a8a2b 0x1b5c2f945858352) (w 0x2afc52f85cb0b0f 0x2b3c2be834d0ac6 0x297c2c345a98692 0xcac0b482f08b0f)) (q (w 0xd2417f829d10c6 0x297c22286a682d3 0x17ce0b4896f0806 0x16a42e58a670b61) (w 0x11fc1a68563157e 0x25bc2018349159e 0xeec4d745638afa 0x16c418084030ac6))) (q (q (w 0x2b3c23f885f122a 0x158e2be896f0692 0x24ec262842507c5 0xedc1de85c90baa) (w 0x11fc40787db0d4e 0x15f44b78349159e 0xf8e35987d10432 0x16b41f1838d0a99)) (q (w 0x1f442be858714be 0x203c141878704fe 0x1d7403c87ea871b 0xe344ed85f3086a) (w 0x297c2c381f70546 0x1e1c2b182790b52 0x2b3c23f880f0fb6 0x20942be896f0692)))) (q (q (q (w 0x4044ae438d8fa2 0xbc4195875d0186 0xbfc14e816910c6 0x5a63e88349071a) (w 0x9c413781e11039 0x10921c6c8c90416 0x6dc3348019087a 0x203c3ed878705fe)) (q (w 0xbd40f880990f7a 0x1fac13781cd05de 0xf8e3de827100f2 0x232437d80670eb9) (w 0x64406d871a886b 0x1b436c837f12ba 0xe341f144c580e6 0x82c3ae843518f6))) (q (q (w 0x209410888c90432 0x8663e88325064e 0xc962d58bc90a35 0x1d6a128c22d04a1) (w 0x18c37c80730c1a 0x1d6c0bc837e871b 0x6d439d813706b6 0x404418838d1a5e)) (q (w 0xe36116833b14ee 0x353a1f1cb330a2d 0x2b1435d4435902a 0x158e46e8cb08a9b) (w 0x1d4562806f0d75 0x16a6253882e8b0f 0xc4c0ca88490f45 0x17ce1dd89d28b97)))))) (q (q (q (q (w 0x18a431582cf0482 0x1e0c28d837d0702 0x172c25a8313032a 0x166c32d44b58e32) (w 0x184440d45cb86ca 0x12d4390c82f0d67 0x9d41878380896b 0x1cae0c8889e861f)) (q (w 0x26e0b5809b0999 0x1f643c182791521 0x13366a487a31016 0x366204dc1130135) (w 0x23404382fd1392 0x1cec0cf80b701ee 0x12d44298a7b0f9e 0x30c02f80650d76))) (q (q (w 0x572089cd4902de 0x3dc58480871442 0x242207bc19f016e 0xd041a98d011b26) (w 0x1e8c40587d90f06 0x28c48588b28e63 0x2f5417e808d0142 0x41464787cf0e62)) (q (w 0x44c3fc80f70e76 0x19435d84b5101a 0x1e8c3ec8a9100be 0x5bc061880b0f06) (w 0x2366a4816d0202 0x20c443b88e91539 0x203427289550ff2 0x352425085170f46)))) (w 0x1ef 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,981883686357368922),(7,1026919682631073939),(8,657604719695413264),(10,1188999232510689289),(18,136127736052550021139351646821939352371217),(20,6752269527285920596103),(21,65289410679054060817121415),(24,72845750544066088493457553),(25,9187568535829147361433),(27,126456119214201),(30,8892357580805170086086),(34,510087819961685794521800114310),(35,14631444683),(36,10201727009),(37,44531004028663239178086170507574640650),(40,72845898136035275971076235),(42,6899870500373311791134),(43,507612242114560930430376452250),(44,9335174030109896736975),(61,113260302065808),(69,9150639002935414358048),(70,73147982012465697705050143),(73,7969808679346279465096),(77,409868250168680467),(79,14026506272),(85,8043627195683057156252),(86,120960977551507),(90,613067066593211500511471382748047497704131291957579415570),(92,65288783476244755810246792),(101,117570471175457090184601610),(110,1117024664419754118),(116,100065759912082),(121,36558171682005433899783182154179158156),(123,4908939876774503254757086935793693),(126,927827290380279867),(129,123615100178952994481725446),(142,122407096840672632358789126),(160,981871590655615111),(161,87421376094241),(165,1115162498626862554142646482961081441754259482),(166,6715331001493094449206),(167,76473450448206100000374941),(176,56221839838157080735432850),(177,9335174030109896728734),(178,9150287690829002579996),(180,74962034730071763123576887),(189,1080943079433035808),(190,32989040074777),(193,50582836731921),(196,85772108693537),(198,100065758928919),(201,48383813427217),(205,9150310227519171952656),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,23757471843),(233,1324083581899038726),(234,1324087979945549830),(242,8560329705973257519281),(243,563016481592803357),(244,4665464295148688608783003817214086),(247,113809252556830),(251,1425454),(252,32438747373585),(254,68727597850653),(255,1139547611097399374),(257,1139543212648169641),(258,9335137998015349252265),(259,128102769434758),(268,74962034730069009176444955),(269,1080950781652107311),(270,2150183024130998385228195511517224),(271,10994736881380184383498),(273,8892118868581690892434),(274,1058442681200779430),(281,76473450479738993033724076),(282,1053937981860438154),(283,1053944578930204810),(286,117112015798416),(287,901253294632512176744873418784),(289,1080950782457413665),(296,9298240006267967332527),(297,623988277582909994478114914452),(298,963137299869344482792659181591),(299,138554573168781),(300,1058466322848080019),(323,2271877479334687806636249575604240),(324,62129655382063),(336,32439284318227),(339,11289668611578937106450),(340,68727597170717),(341,2312442301262406305528384630046738),(342,1116979579207753758),(348,72846451628441024945823924),(350,1089973376620331187),(351,1089971177462849682),(352,76170997447705630625464474),(354,9298240006267967348906),(355,9150301219222755262584),(357,32438814507037),(364,3948013092329243402269),(365,136349106503713),(366,8043708243432174190624),(368,134706416558269),(370,960671695807917995167299452962),(380,842273747042099354),(391,25841274978329),(396,85771571396688),(402,20771641885508746908528155557502402592),(406,9298248916698722025498),(422,562982392705753130),(423,960671695881713977011655163933),(424,563013732276854829),(430,2515266397298923014271456770277404),(439,990912328102002771),(450,262473514573408822846990909467),(452,139102986346675),(454,5111766454132002641836232678457392),(456,58830449418317),(461,1139547609620979900),(466,1468216364308684806),(468,626472622208523650349258932396),(469,8560329705973458714759),(470,8892371099300566261929),(479,5903674260600472551478),(480,76171219020335034714685615),(484,8670996655769617293516),(485,132506990485680),(486,8892123369431062618246),(489,1080950781652107297),(492,2028466290842674116885172300431366),(494,139104597278893),(495,2515266406971510306941989988876316),(496,4612203991214515150879),(497,1089954680358535200),(498,1139543761330069661),(499,12175328519691929477130),(501,132506923425997),(505,544997683224838176),(509,1085470876840091821),(511,9187564045425471774925),(515,136351656902713),(518,100066162573343),(522,1058470171273437386),(523,131953543487632),(524,113811198722078),(528,481935193277063238),(533,72846340961487381637496998),(538,73146911889631994264559730),(540,100067303481398),(549,131956831871110),(551,63228026224662),(552,1085497266461343889),(556,9335169527061702992077),(562,12470512453669106647110),(563,76473524235186243397812378),(574,1058448728716075162),(585,76473450479740094089068732),(591,517963989624741919),(599,15052993573043099418649),(601,62127574745120),(602,133052585148530),(607,16644776088),(608,819754099772031030),(610,614071155856914992133336072209),(614,1089966774986612767),(616,63228026224710),(617,15369224225),(620,1026919682966642856),(627,32988503212049),(628,7181254691),(636,8389328925),(638,824246153520504977),(643,5111707026057354508643886771110033),(650,75264635254997320633229446),(655,23757406307),(656,16242262243),(658,15705358563),(659,1859767),(660,1103515514066919578),(671,579424854020289055635369484460),(677,1621357445551554600),(678,599229173606422214048201359474),(679,1121528814205984944),(685,1117020816129196200),(689,8670987648569691291822),(692,1139543761330233549),(698,129758143275051),(699,1062978719843696715),(705,1053968771272278095),(706,128648968003619),(707,73148092692922444320809074),(708,277331515939561726010775109666),(709,307042076882487431396084695084),(710,307042983687456028022492430370),(712,9298212975317508284491),(713,76170997623352613364146330),(714,1090000317608321229),(715,1139539913509036205),(719,73148867591322213893497014),(720,4462667441652123926058495919726737),(721,75264524628591471295561904),(722,76171477202653785847382046),(724,136355683123289),(727,170161290386944797283166628070484412407842),(731,9335137998015013953709),(740,526984384965443654),(741,1139543211641364653),(742,4317056072838673784854),(743,111606604980250),(748,132503030833198),(761,33853797130285256305639458),(762,13724936101522781667380),(763,13724936103172250435636),(764,1139547611231781052),(767,133056813555917),(770,1135043461982863572),(771,9150688575525389566132),(772,1117027414004367540),(773,1135041812513849524),(774,2080587793),(792,1058448728513773600),(798,626468388938715869480406302854),(802,9335137998013403193519),(805,117270416639048001633140768),(807,63779392675890),(808,626472924403067048164169752721),(815,14351864145614343323654),(816,563016481592983602),(817,14499438098204019736582),(818,14315123789751604543522),(819,14315123807345938333762),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,2203913),(824,8892141388778314014750),(826,981884780364947479),(827,3350797),(828,508955691529609264),(829,3186967),(831,14499591230488700059682),(832,563012083009732650),(833,14794739135668052885538),(834,14499591248083033849922),(835,3187043),(836,720663361889706131),(837,3186983),(839,3186987),(840,297137347420983308888509530152),(841,824246703410593939),(842,3186995),(843,1139540462124204220),(844,68727262109756),(845,80273610948709),(846,467997858884264306003884032134),(847,3187015),(848,100066162573335),(849,3318091),(850,14942313105852063088706),(851,15052993570294320398402),(852,3318099),(855,76473450479740094760231119),(856,1139544310683238557),(857,16712089714),(858,126453636219014),(860,1085496717980950733),(861,1089951383434608754),(862,1080944184179867760),(863,8194393096125310387352883786219554),(865,1625847849495937096),(869,4612231017211802509404),(870,20771540470983943131799324541116284994),(872,702641815480746012),(876,1116972981198831736),(877,1053922586415644778),(878,1026919683100868776),(879,136354878382214),(882,32439351377949),(883,9335137988668561154249),(898,684627416971264024),(899,62128313147424),(906,128653061865505),(912,16241328242),(913,7969714099905478328455),(914,76473450479739545070755922),(917,30789479899153),(929,1058466873409249419),(930,30239925461017),(944,1139544312226742453),(945,8892375604000712237256),(947,819735405792378934),(949,837749804301860922),(951,927821796849270862),(953,981864992377716826),(954,11878760480),(956,8633923006042299809964),(958,9298001285247925452954),(960,1053958323832209555),(962,1035948324778795213),(964,71032730817082908377956486),(966,1135006073687965820),(968,2454458797984579023908704937934914),(969,76473745654662473696542925),(970,76171477202680176610246688),(971,7718191139),(972,50033282474013),(973,1135007172125237302),(974,6973711533054328791094),(975,14832050208),(978,1058448728715944075),(979,6862873409089941487648),(1003,4612167936026800947247),(1015,16242131045),(1018,4746623636263637249966093648650267),(1024,126455918198952),(1034,842261101920067731),(1050,133055605334155),(1051,123615100291544634567647238),(1052,62127709175878),(1053,125359158403281),(1054,85772107784216),(1055,544961395582771217),(1056,1080950781651853342),(1057,842260551895662682),(1058,153825742750172195953045889649568328777762),(1059,68727597342752),(1060,62126165450784),(1061,1080983767806247005),(1062,1080949679992578107),(1063,1116979574375448606),(1064,50031738748959),(1065,6107389983),(1066,58827831902255),(1067,8120827936),(1068,544997682687901728),(1069,1094477525801844870),(1070,66524144877606),(1071,68723436617776),(1072,1058466873409265803),(1073,68723436617760),(1074,68723436617759),(1075,1139543212648366288),(1076,1139543212648317130),(1077,1139513522008596634),(1078,9297875165763708354606),(1079,9335133469124001595504),(1080,76473450479729096623751312),(1081,1134987379708313724),(1082,6862904954082770862138),(1083,1139531116141191322),(1084,16980418780),(1085,1139536064883155144),(1086,136351656386614),(1087,1058448728581857446),(1088,16107626608),(1089,126458467868755),(1090,8929260079444271194162),(1091,138550948626493),(1092,68722698223645),(1093,126456320720957),(1094,1089973374874959933),(1095,1135035759427665981),(1096,9335169526511208628397),(1097,1035930179481075739),(1098,132505715417264),(1099,68725651185696),(1100,8892371093803075444872),(1101,129206173802669),(1102,481918149437284378),(1103,30789479956497),(1104,76171219020309195453202601),(1105,986375740105891990),(1106,8634062630277010899082),(1107,846779546565034131),(1108,833263249520951440),(1109,119856431841313),(1110,10604380193),(1111,1135037413930401964),(1112,102816753819802),(1113,8633918497494601515146),(1114,2028404386284037923462673126735878),(1115,29922832695026112912244742),(1116,2170465435547780508135207559380998),(1117,544998782736703544),(1118,837712415536955408),(1119,9298275992726473170974),(1120,58827831894054),(1121,455612715245090992391564951686),(1122,9298145413631751454874),(1123,136349642858551),(1124,9150639005139001606187),(1125,132506990485703),(1126,990912328639144095),(1127,1085492868750647503),(1128,563016481593065532),(1129,1117005969499996217),(1130,16242229475),(1131,68727262249019),(1132,129207784136843),(1133,8892393606303452627088),(1134,15772434571),(1135,66524144861216),(1136,1139543212648317098),(1137,139104597278781),(1138,9335043359741414146080),(1139,1139544862318485724),(1141,2040035),(1142,9335079442422691348680),(1143,8634062628074900676755),(1144,1117027414004408500),(1145,990912328639144083),(1146,517946946456313882),(1147,842260551895662625),(1148,139102986403949),(1149,139102985756733),(1150,1085497268072218825),(1151,986391134678106271),(1152,76473192009122789901680778),(1153,131955220938833),(1154,3154460689),(1155,9298276038911934242894),(1156,14315123789751940145186),(1157,1058466323049865370),(1158,131953073455153),(1159,131951059410991),(1160,73450914353572713774268550),(1161,15436316705),(1162,563012083009585200),(1163,564567458592767445992035500180),(1164,544997682687893536),(1165,9150670557827942711496),(1166,1094477526070542490),(1167,9335137998015148269772),(1168,62128312811537),(1169,1139539913039519898),(1170,1058466322915647686),(1171,16644776141),(1172,120410617782426),(1173,563016481593032760),(1174,68725584314442),(1175,8634067138824709456076),(1176,68723235094557),(1177,986391685037965471),(1178,76473450479738995382894798),(1179,8670992143371883397274),(1180,7583948874),(1182,1085494517749383337),(1183,8892267458776856264729),(1184,623997044324487282064988283088),(1185,990912328840241299),(1186,1139540460647653546),(1187,265729972281516054),(1188,1139539913509298381),(1189,62129655578703),(1190,132506990739537),(1191,66525755678752),(1192,14831779872),(1193,842260002139848737),(1194,68725382578205),(1195,32439150051353),(1196,4026990617),(1197,68725584363552),(1198,87421510402081),(1199,66524144877593),(1200,6174736409),(1201,114363102478471),(1202,14905419600110645796898),(1203,986403780672577695),(1204,102816485294234),(1205,1035942277397692616),(1206,62129655373871),(1207,68726725247035),(1208,30238717501466),(1209,1089975025887764626),(1210,6174662729),(1211,62128581705807),(1212,414381198463688735),(1213,986403780672577675),(1214,30790016974879),(1215,1139544312226996437),(1216,8707921672962785788108),(1217,73148682898672905106964619),(1218,76473450488742895968469198),(1219,1094478076094660755),(1220,68725584298016),(1221,14831714336),(1222,8929070911222122463402),(1223,30239791251481),(1224,8120926288),(1225,1139531114798727325),(1226,136905037275306),(1227,72845344589573134576918664),(1228,9298244509318241714379),(1229,8929066404872709161106),(1230,9335151511563212128460),(1231,1139513522008613021),(1232,100065759117345),(1233,15089999657227509891106),(1234,128654538801323),(1235,123616539322239865447612450),(1236,1094478076094791814),(1237,11878727712),(1238,1139543212648243401),(1240,1049465718582927530),(1241,9150521906047507890285),(1242,4612203982967640916019),(1243,12685090848),(1244,563016481593057309),(1245,12683968544),(1246,1139544860908806301),(1247,9298240006267967611082),(1248,76171182131347190535807180),(1249,5503377433),(1250,792729753094414482),(1251,68727597654096),(1252,12684034080),(1253,247615514018881117783767400466),(1254,1135026963334766624),(1255,1058449279075868826),(1256,76473450479738995181469900),(1257,33853797089752859659304994),(1258,4381495706021261461097490666356870),(1259,270248416590946333),(1260,87971601793047),(1262,120960977551387),(1263,120960976511003),(1264,76473745632148873740386504),(1265,68723436552224),(1266,1139543212648267957),(1267,9335169527061367455956),(1268,481935743771099215),(1269,986376289995956359),(1270,517963989893210143),(1271,6174736413),(1272,1089992070801293514),(1273,129207985717422),(1274,1139536064882999453),(1275,8855162322341497536536),(1276,13282200732404980318280),(1277,626470506366937860168507170961),(1278,124802287943730),(1279,76473450448211049077776560),(1280,1085494517279621265),(1281,1139547061341741273),(1282,9335169527061367455961),(1284,13893034119),(1285,58829979648079),(1286,130305953980587),(1287,1035947765022326815),(1288,4612231004563861405727),(1289,8929278090550621724846),(1290,76473192009125538680750227),(1291,9298244509318174605513),(1292,73148646149313139567640714),(1293,73148646153823889913397452),(1294,120411087610010),(1295,62128581632032),(1296,1026942225773822109),(1297,68724845707293),(1298,1139544862318362829),(1299,5903665253400881897533),(1300,1085496717980852429),(1301,1121521666105114777),(1302,542281213413427157804422217866),(1303,9150684072475383972018),(1304,9335169527061300076717),(1305,1139547609687875765),(1306,8929070911221921120426),(1307,6899902026121131114550),(1308,1139543211641249949),(1309,8670987648019868237962),(1310,129758144053347),(1311,517972787194454095),(1312,8892123343588780605472),(1313,8892393620597372199057),(1314,130306826453197),(1315,8412701700842472407194),(1316,563012083009781839),(1317,9335169527061702738093),(1318,846779544618008623),(1319,76472675500278829288685715),(1320,1089992070801252557),(1321,8670987639222433071242),(1322,626472622208523650349258973356),(1323,8412701696994047139994),(1324,66496823744058005826723980),(1325,1468221862537969736),(1326,121510666248348),(1327,15089945614031377539106),(1328,10402136095),(1329,3691249695),(1330,1049465169229701254),(1332,1026942225639629000),(1333,1040428282691272873),(1334,20771621605574722358532351492748804162),(1335,1094495119531794579),(1336,9003105611887026856083),(1337,623997044324487280414646984908),(1338,136355079987412),(1339,103366643761299),(1340,1139543210836074669),(1342,626467483757186866425871523994),(1343,86871888756769),(1344,9335079442422691332250),(1345,1085481323207401670),(1346,1103514961828012178),(1347,846779545021571226),(1348,9150670557827942441133),(1350,1135011021960126620),(1351,98416425255046),(1352,30225580676782081947467807),(1353,8929066404873044705419),(1354,534845713499540787448108941448),(1355,32438814482449),(1356,517946396499173414),(1357,8855364996969582411823),(1359,562982392168710161),(1360,1139531115805270173),(1361,9335137990317962666160),(1362,11476009007),(1363,1089991519904153746),(1364,981863889644167215),(1365,9298140864396552585266),(1366,1053963823470960778),(1367,1035947771666325536),(1368,126458401448070),(1369,1121528814205796553),(1370,131951999451169),(1371,62128313196576),(1372,48384014999583),(1373,8855274911783164182555),(1374,1085496717980688557),(1375,68723436568618),(1376,1089970077414260850),(1377,837768498281513018),(1378,986376289995923603),(1379,8412526042313250930856),(1380,63228093358106),(1381,1058449279075737739),(1382,846779546095444138),(1383,563013732679901244),(1384,810742502202261534),(1385,9335142475223409205418),(1386,9335169527061367193780),(1387,9298244509318241452204),(1388,986399381686542483),(1389,102816753819818),(1390,101716571013289),(1391,9335169526511208620205),(1392,138553096110173),(1393,1116978479696125980),(1394,9298140900133566382112),(1395,9335137998015349260457),(1396,27381350499),(1397,96217938935824),(1398,986391685037899935),(1399,9335151511563211866284),(1400,1139513522210095274),(1401,71032730812578761746538634),(1402,1058470170803527855),(1403,8855491084563197567006),(1404,842257796807655471),(1405,126453501272111),(1406,788223952833093770),(1407,30225580672271335360290833),(1408,788216806007513118),(1409,8892141388779454971934),(1410,73450582456313818746601626),(1411,1085496717980590253),(1412,65289410557456870878118033),(1413,1139547610761617589),(1414,16711401502),(1415,5368971289),(1416,32989040082969),(1417,1139544862318485692),(1418,517946396431818774),(1419,8634058098081557733406),(1420,481935743771074586),(1421,1085492868750647441),(1422,990912328639144093),(1423,1139544311152943261),(1424,486447590205251631),(1425,1135026963468754974),(1426,15053101674829869383732),(1427,9335151509361906786461),(1428,3691380761),(1429,9150269687976908865625),(1430,16644243545),(1431,1139531664017686696),(1432,8117414156033902870561),(1433,133051108442201),(1434,8597218666330316988586),(1435,100615917871134),(1436,9298280541963685331113),(1437,6899911046515867771027),(1438,36271648783040158756298792),(1439,1080977172481056822),(1440,65288783476248604570755208),(1441,9335156008563756302517),(1442,3959816221),(1443,75263159357832243644145800),(1444,1121528814205788361),(1445,614088687900872197106937569428),(1446,1121528812326477993),(1447,1022415533516382378),(1448,986372986695319574),(1449,1135020365459718218),(1450,927827294809628700),(1451,8634062628076712550547),(1452,623996742093032377854448730280),(1453,16175112368),(1454,1139535512979595432),(1455,824246703410618515),(1456,824246703410593945),(1457,9298240006267967209642),(1458,1116991675178483832),(1460,76171477202646089265987600),(1461,8043492070650799120522),(1462,927828395059970182),(1463,124806650757288),(1464,8412557571359201657000),(1465,9298249016208954138736),(1466,9150404784419448447030),(1467,990912328102273181),(1468,1058466323049701515),(1469,68916852234211894783967389),(1470,2292159898610926742703633380810786),(1471,13892640814),(1472,55315034689386229911437448),(1473,16711598134),(1474,6899906530270782922905),(1475,8080516174183870578843),(1476,517946396499173398),(1477,8375664084311025746090),(1478,1139513522210095258),(1479,986391133402144811),(1480,1053941280395296874),(1481,846779546028318867),(1482,1026919682631098536),(1483,927840490828922958),(1484,8633913996085943459883),(1485,8043483057952845250653),(1486,810742502202146832),(1487,111607678853162),(1488,130305751867434),(1489,1085495067438088337),(1490,30790016876575),(1491,5030634339535196795101708847538374),(1492,62126433886240),(1493,1053968760601706543),(1494,563013729122656301),(1495,14942425704639981224002),(1496,9335110967618539217053),(1497,846779545021571229),(1498,486447589735653418),(1499,94015492808778),(1501,1058470171944280203),(1503,544999332492484681),(1504,846779546430816403),(1505,1324083581899038743),(1506,720663362091032723),(1507,1058466873409659027),(1509,1089987120515678387),(1510,1058466322915647623),(1511,986391685037818015),(1512,563012083009536042),(1513,117570471193471488694116358),(1514,4026990623),(1515,1085496717511073962),(1516,96768767647783),(1517,481918149437308975),(1518,9298240006262598221958),(1519,564566551271195428713596698780),(1520,112434676557185976996626482),(1521,10884029392041627942946),(1522,9187577559522083152025),(1523,50033148035101),(1524,563012079788089376),(1526,544965794837422121),(1527,247607957310063221429000994847),(1528,62128581246993),(1529,20605468108576883489900163417705349154),(1532,1139543212648169648),(1533,15436218401),(1534,139104060121269),(1535,8633913992795529773222),(1536,8080525187430506422427),(1537,1085497268072161425),(1538,139104597016669),(1539,112434676561689027270869044),(1540,65288746582760457151651976),(1541,1116992773615460380),(1542,563016481593057330),(1543,9298140897929844932640),(1544,1135043460169924701),(1545,68915745429563624255717533),(1546,544965794635972625),(1547,9298276019117369720864),(1548,1085494517682217105),(1549,2028461338175342891709000185036817),(1550,66523205206033),(1551,30239321489425),(1552,1135020366264647741),(1553,1121528813870096557),(1554,126453501534287),(1555,48933636792343),(1556,136355548889177),(1557,1117024655157493777),(1558,8120926240),(1559,8855279415932480438384),(1560,1089984369185931345),(1561,9335174029561348718773),(1562,2080555025),(1563,2147737625),(1564,1089990964980629597),(1565,2028471244113508813980457727442973),(1566,1116992772810154000),(1567,9150404794860983148576),(1568,66524480462880),(1569,1085481872895901865),(1570,1062978719373934731),(1571,1135026962529230864),(1572,995410430440046736),(1573,1135039057962598461),(1574,9335137998015349202993),(1575,50033081294880),(1576,562999986502238225),(1577,15052993575241854238749),(1578,9150404802557564420126),(1579,563016481593065501),(1580,274752016084230171),(1581,8121000024),(1582,9335137998015013806255),(1583,1117024656500162592),(1584,309515236398254127625273671714),(1585,15369371760),(1586,1103507265045233832),(1588,1139543212647948381),(1589,544997681010171936),(1590,1085481323140030609),(1591,1121499673859096746),(1592,10470162465),(1593,63228025741338),(1594,842260551895662620),(1595,8121024567),(1597,4026925073),(1598,1139513521471742109),(1599,9150404814659709632569),(1600,1139540462795194525),(1601,1080962878159519856),(1602,1080977170736316504),(1603,517967839324758071),(1604,594245071879327059109264850984),(1605,9298244509318241558704),(1606,1116992773749678110),(1607,32437740757021),(1608,8121122872),(1609,9150639005135377129515),(1610,32437673631766),(1611,8855491099955487432747),(1612,76171477310785256679997496),(1613,534854175943384603354314457224),(1614,131951596797985),(1615,10604445729),(1616,9150512885655724064800),(1617,1116994972370542650),(1618,1135043455740772441),(1619,9298086840442343325728),(1620,824246153520562329),(1621,9298244509318174343337),(1622,86871620321313),(1623,15436283993),(1624,71032730817082911062605962),(1625,4612231017211802509341),(1626,8670987639219748421766),(1627,819742001720664094),(1628,9298086840444423700512),(1629,131951596798041),(1630,986388934446801043),(1631,5302206481),(1632,33853797089752859659329570),(1633,824252750724522122),(1634,76170960693846110863327258),(1635,71031291808897980798419078),(1636,981870490338172944),(1637,1058470170803470504),(1638,986399379404029984),(1639,626472622208528145703354466485),(1640,1116992773347541015),(1641,9298194907592080949304),(1642,1035947768780881942),(1644,1035947771532107803),(1645,842273747645841542),(1646,70730204155700334916419614),(1647,128652524994593),(1648,119857371365409),(1649,1116991675178483801),(1650,136351924822074),(1651,1117012562409136157),(1652,1139513520800653469),(1653,128653464518689),(1654,50582836740113),(1655,55616380669045303061651592),(1656,62125561430054),(1657,96217938935841),(1658,102264782405665),(1659,8966171582545995710611),(1660,1080983771161509969),(1661,1139543212648112304),(1662,842260551761551505),(1663,32438814613536),(1664,6936818045460759527558),(1665,1080977170870444062),(1666,10604478497),(1667,113260301500449),(1668,1139531116342124698),(1669,15436333089),(1670,711649014735487009),(1671,117270269065076169429549090),(1672,62126433959983),(1673,131951865233441),(1674,10470228001),(1675,1116992773346951200),(1676,9150666044327743848480),(1677,123616354679162591376637986),(1678,9150427321111833264248),(1679,1080947479627366479),(1680,6899875013319594303622),(1681,8892168412026620747834),(1682,626472622208528154501192302766),(1684,1085468127255675049),(1685,76473450479738993235148974),(1686,73450877460084016599351430),(1687,1022419930287661190),(1688,5866749242857078439960),(1689,842269349062525062),(1690,842269348994678816),(1691,136350046027809),(1692,100066161770529),(1693,76473708761182573486997692),(1694,73148646144809540207755290),(1695,8486322025807343861928),(1696,716158662750683281),(1697,842260552030011537),(1698,36271648728984866989113378),(1699,599211341913680401271933157490),(1700,16241279009),(1701,247607957310063221429873426450),(1702,8928940288138948984946),(1704,9335079442970366541992),(1705,481917599077490714),(1706,62125561430033),(1708,113811467395218),(1709,1116994974383554617),(1710,63228026109978),(1711,10604183582),(1712,132503030800430),(1713,70730204155713530599227418),(1714,9187505471138766872729),(1715,8855274888140710928435),(1716,792727003308638254),(1717,59927343505434),(1718,9335174030109359808685),(1720,1837523629521862722),(1721,716157013416132753),(1722,1053969871657287846),(1723,62126433763345),(1724,1117024661197946937),(1725,8855256858896579870752),(1726,6715263409560431804448),(1727,6715317467600172531738),(1728,9298212941231439978587),(1729,8043600158138682769478),(1730,626470506330030860124707995828),(1731,1116978477548183583),(1732,133053122068594),(1733,517946396431958042),(1734,1085494515534741673),(1735,76473745654670720771915854),(1736,73148646000643767215185958),(1738,8634062628076712738963),(1739,1121530463204606041),(1741,8892357563211104788655),(1742,596756014607177867081553363110),(1743,1080959577744703520),(1744,702640715096104976),(1745,1062978719843836079),(1746,36271648769517263635447842),(1747,9150666037728257966112),(1748,563016477834666016),(1749,1080950781651591198),(1750,1135026966689980494),(1751,126456052301847),(1752,1035927980054610002),(1753,1080966170586767418),(1754,265742616732360733),(1755,1035927980457263186),(1756,123315045737118949758746656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c5ea82fd19dd 0x2dc0af815d0682 0x137407b873b033e 0x40404684a10a2e) (w 0x5b435d82710186 0x19402f8a9102de 0x1e8c40587d90f06 0x13344148d49096a)) (q (w 0x82405e8a74810f 0x14c5608029062e 0x9c00f80951702 0x3ca014c4b5033e) (w 0xa435d408d833e 0xe72014c4b5016e 0x259401786a508e2 0x2f5417e830d01ea))) (q (q (w 0x13c014815f0682 0x28ac4178d89011a 0x30c0b3880d0b42 0x1f64548827102de) (w 0x5b4080880b0f06 0x10c425a819f0f46 0x1fa428d84370866 0x352428b84dd010e)) (q (w 0x3e44db815e8053 0x14c0188ac0811b 0x265c04a839d0042 0x860cf880d004e) (w 0xe74560859d0835 0x254021802f005a 0x2ec01086bb009e 0xa404680b7017a)))) (q (q (q (w 0x146c28b843109ba 0x30c2668829101a 0x1f64548827102de 0x5b4080880b0f06) (w 0x12d40cf8d490f46 0x15c0ab80508053 0xbc016839d1582 0x13c04a80410086)) (q (w 0x2ec58d80210d76 0x67c40680b7017a 0x141c23886a68043 0x20c41a084331346) (w 0x27d41be851912ea 0x23417e84dd1442 0x12840108b0901f2 0x12d4406819f0052))) (q (q (w 0x5bc06184cd1052 0x1f64548827504e2 0x5b4080880b0f06 0x35243d180870fd2) (w 0x2cc1a9804a8043 0x1a9c62989650ce6 0x10cc08186690cbe 0x109c21183b30032)) (q (w 0xa6082809904e6 0xd6c324847b0169 0x33ec5094031912e 0x10cc018883110f6) (w 0x120c28b851912ea 0xf5c26b84db09ba 0x323c3fc87cf0052 0x264010873b0212))))) (q (q (q (q (w 0x5b413882750202 0x21c3f4816f1522 0x203440587d90f06 0x12d46a480ed0f46) (w 0x8626688290102 0xa626d83d70845 0x202c3ec878315fd 0x1e8c01086f91a92)) (q (w 0x21c4127865a8043 0x292a018c58f17f2 0xdfa020c87114f2 0x262c32d404b9a92) (w 0x1462188d490b1e 0x146426e88f90511 0x35243d180511052 0x7d442240518862))) (q (q (w 0x15e2da8289077a 0x3642043c8fb1061 0xc040f687bb170a 0x843ad81990f46) (w 0x2ba4590408d896a 0x202c3c1835d0cda 0x23416487a31046 0x2ecc3e7408d8e76)) (q (w 0x664043808d068a 0x146426e84e50e76 0x12c1a08051113e 0x12d46a487a304ee) (w 0x20c421880210eb6 0x21e6a68d4680a3 0x12d4030819d00b6 0x1cea046c0210eb6)))) (q (q (q (w 0x14437c808d17ce 0x1532028c4311a92 0x12d40ce806100b6 0xa2059c0210eb6) (w 0x1cea05acac508de 0x4ec09387cf152e 0x161c3f4823d016a 0x10c4010875b096a)) (q (w 0x1fe405986f904ee 0x98205ac7a300a2 0x7e43e7804b171e 0x1fe405986f904ee) (w 0x66439d87a300a2 0x12d4010875b016a 0x1cec0cc8bb28097 0xd041a4835b0f9e))) (q (q (w 0x146010875b096a 0x23405ac4e70df1 0x1cea05ecd490f46 0x10c46a480bd1446) (w 0x2f3c61c40f38096 0x1f3c39d81990a32 0x3cc1a0834906b6 0x352425a84310096)) (q (w 0xdfa025c0210eb6 0x2f2079cd4900a2 0x2cc05a40bd80a2 0x1446a487a3016b) (w 0x288c0a5837c81ef 0x43c081c4f512aa 0x1be40ce84350f9e 0x3dc3fc80f304ee)))))) (q (q (q (q (q (w 0x1e0c02880bd0e76 0x35243d1880b0fb2 0x146010875b096a 0x10d439d82d90f9d) (w 0x1be4411819d011a 0x12d4138827717f2 0x20c402580210eb6 0x2ea441487f900a2)) (q (w 0x1eea05ec7a31a92 0x2f41bf40f398ee 0x155402040bd9a92 0x3de018886710f6) (w 0x35243d180b50179 0x227c3118720816b 0x2cc37c87a31a92 0x20c407b88291242))) (q (q (w 0x3524028880d0096 0x20c205ec0b30df2 0x2d41a0805111f2 0x2f42da410589ba) (w 0x203407b88290892 0x9dc02888310096 0x2f63d180b30df2 0x2fc4490847900ad)) (q (w 0x227c13b84490966 0x1641cd8a1a80af 0x12842d4865b0b32 0x12c28c851b09ba) (w 0xb2402b88290682 0x2f441180b5113e 0x1e8c6a480b30df2 0x20c43c187d91016)))) (q (q (q (w 0x4ec526405780a2 0x30c42c38199111a 0x2cc37c827700ae 0x843ad84b50f46) (w 0x2d202bc0b50682 0x173a02cc7a315f2 0x1aec39d896309ca 0x40401f8133024a)) (q (w 0x12c010875b00b2 0x1f3a02cc0570ff2 0x1e8c411805910aa 0x23421a888c80b3) (w 0x843ad84b5033a 0x30c45054021816a 0x15c01087f90fd2 0x1be413b805880af))) (q (q (w 0x208c02b87a30042 0x2c4c316804080af 0x414144405990ce 0x16441484490a32) (w 0xd0401086f900ae 0x12c0288831016a 0x1be2010c7a31a92 0x129c55b404b80d6)) (q (w 0x15e19182f080a3 0x664039806d010d 0x1e401040598042 0x64c03386f8810f) (w 0x1c6459980870fd2 0x82043c0211a9a 0x5ba043c08700da 0x21c3ad80c31a92))))) (q (q (q (q (w 0x76c147842a810f 0x1504583408d8aa6 0x2d621d8a228167 0x124a05ec9ff11cd) (w 0x1a5c2e040f799f6 0x186440d41058796 0x10ec61341098f76 0x63c5f3410f956e)) (q (w 0x206c30885a88227 0x9420a5cd490a36 0x29b42be8823071a 0x202c3ec88290966) (w 0x1f3c1bf83410042 0xee46a4883113c6 0x1be20aec14b0a1a 0x3e46b8819f0886))) (q (q (w 0x2b0418080bb1346 0xf8c30983fb0f76 0x1e0c30e815d169a 0x10c4010880b0fb2) (w 0x1cec1c082fd0682 0x1f3c043837f06b6 0x12846a4883113c6 0x21e2d4814b0a1a)) (q (w 0x273c19d8bb71045 0x190c5bb813107ae 0x256c28b87f909ba 0x278c39d87cf010e) (w 0xd04010883106b6 0x1fa2043cd4906fe 0x12e21d84490096 0x28cc5608b4d1052)))) (q (q (q (w 0x42205dc4310042 0x31ba084cd4911be 0x28cc05d865b049a 0xdfc1a08109105e) (w 0x352428b84dd010e 0x2fbc3ad40bb8296 0x1eec594871900b2 0x202c3ec87830c26)) (q (w 0xdfc05d888d0f9e 0x7146a841099a92 0x77c0b082fb0382 0xda0aec00701c6) (w 0x1eec38c815d0c32 0x42441788df0626 0x203428b84dd0176 0x35241c082fd0042))) (q (q (w 0x184c2d440bb810e 0x1c6402c8d888213 0x20a202cc7bb1652 0x35c4219844103fe) (w 0x16439d83570cda 0x1eec46f8301105e 0x52c40587d90f06 0x35241c0837f0592)) (q (w 0x42404380bb0942 0x12c01040598176 0x206c30c80f28043 0x8441485c30a8a) (w 0x9c40a58431105e 0xda010c6b300b2 0x2fe2025c1df03c2 0xe9c541405981ee))))))) (q (q (q (q (q (q (w 0x5ac02b837c810f 0x2ee2dc8b3480af 0x2b3a079c61f06f9 0x2f6419441098bd2) (w 0x820a5c2a31532 0x4840d8415d8c2a 0xe8c21241618246 0x128c28784c707b2)) (q (w 0x199a0f6c4a50a26 0x1c4a126c4df09c2 0x118416cc0210c2a 0x1845af8d308647) (w 0x25c0f6849a86a7 0x5d406180610e0a 0x327c0bb87110e06 0x1c120f6cc9f00b6))) (q (q (w 0x7b4091812100c2 0x12441e8323193e 0xc8e307802083db 0x327c0f680690e19) (w 0x97419441ed8092 0x1c4a1c6c2a31532 0x24ac16c43a78c22 0xe9c38d8b2d118e)) (q (w 0x2a4684871d0e12 0xd4c02d89eb0e0a 0x49c0bb81750092 0x7b4387883d193e) (w 0xb66485807c83db 0xd4e38b80c90f71 0x2e9a1d3c53918c9 0xf162ad8395078a)))) (q (q (q (w 0xca21ecc5590b89 0x175c01043e3916a 0x864083873c87f7 0x10ae4b887bc8837) (w 0x10d66c3881d0c32 0x40409981290eba 0x1b64504842a88f7 0x1d72215c101007e)) (q (w 0x131e03c84b582de 0x60413889bb14ed 0x1c403b86d904de 0x1ac37d80790eba) (w 0xa6c06a82f4899b 0x73403c875d067e 0x1c403b86d908f6 0x133626681d70f7a))) (q (q (w 0x1d746c380d5098d 0x2d943de807906c6 0x29dc19f8969056e 0x6ea23dc4cd08f6) (w 0x25a45b2807100ee 0x10aa263c47b099a 0x93c5b2835f1b0e 0x10ae23d89c5099a)) (q (w 0x131c2158d59066d 0x106623d841908f6 0x10ae4128a0b0ff5 0x25a419d836516c9) (w 0x29ac1388c7a88f7 0x8b419d8341103a 0x2d941278b4e898f 0x8b44b4833f0676))))) (q (q (q (q (w 0x298a263c6fb098e 0x19c3de875d1b0e 0x164c13784c703c2 0x11ec5b2824f06c6) (w 0x8b44b4833b103a 0x1ec30c897283c3 0x2a3c4ae837e88f7 0xd0419f847b00e6)) (q (w 0xa3430a82710676 0x10640f0881d14d6 0x186454941e1845a 0x78640e861503c2) (w 0x784080860d0eb9 0x1cc68e447b8df6 0x1b640948434898f 0xfc080847b00c6))) (q (q (w 0x7860f084c70eba 0x25741be8341114d 0x131c59d80e505fa 0x10d603680730db2) (w 0x2ed4218843f1365 0x11ee41287fb0856 0x1fac19c80af114a 0xd8460b44cd8416)) (q (w 0x101c1d688a3172a 0x11ac30d837d0a42 0x11ec5ab88a512ba 0xd0426282851056) (w 0x82c1108269099a 0x1e43f584c71022 0x1b403986d903c2 0x10d621a80670df6)))) (q (q (q (w 0x11ee45280af11fd 0x11ec262c43d0855 0x1e43f584c7086a 0x1b403986d903c2) (w 0x1ef221ac0670df6 0xdf453182fd05f6 0xcfc1a0826d1a6e 0x22945ab80af0672)) (q (w 0x10d43ae800b027a 0x17436c447b83c2 0x6043ae44c780c6 0x277c0b641818df6) (w 0x1d740c184dd197e 0x131c0c086fb0fd6 0x28620c0c43508f6 0x13143f5447b906a))) (q (q (w 0x34da262c18103c2 0x11cc28b44cd886a 0x197c126866713d2 0x109c0b68019022e) (w 0x10ac0b784370866 0x1d743c3880f0fb6 0x6043fd83db086a 0x25c3f581e1104a)) (q (w 0x133426286fb098e 0xc5c18a8b948303 0x1ef438d82b705f6 0x30c40880d5018e) (w 0x9b411084350eba 0x1c403b86d90832 0x1ac37d8c350302 0x31e21a875d0302)))))) (q (q (q (q (q (w 0xc566468dab0701 0xc5e19589b50991 0x42215c0c903d9 0x9142c44011832e) (w 0x11ce4e58422886b 0x7c415182ff0439 0x8961458224843b 0x82262c6170041)) (q (w 0xad401042b38566 0x131e2fe8020856b 0x82264c5e50041 0x171c30244cd8a46) (w 0x141e2e3860889cf 0x82287c5c70c15 0x171c290451390b6 0x148e2f180208a43))) (q (q (w 0x822a6c5dd0041 0x171c15f45598bbe 0x156e2fd8020857f 0x11ba236c5c708d9) (w 0x11ac010446f8b8e 0x161e2f0802088d7 0x822cec5c70c35 0x171c15e45a98bb6)) (q (w 0xaee15d8020857b 0x23c22e7c5c711a9 0x171c4f345d78b8e 0x17764bf80208bb7) (w 0x27c22efc5c71435 0x29bc01045e18b8e 0x17962e38a048bc7 0x2a4a233c4670041)))) (q (q (q (w 0x171c17045fb8b8e 0x17f62e3860685c3 0x28c2302c9870041 0x171c52546078b8e) (w 0x182e2e38b728c13 0x2b522fcc5f90041 0x171c1d4460d8b8e 0x183e2e38c988753)) (q (w 0x165230ac5c7199d 0x171c41a45958b8e 0xf962e383e48c2f 0x17fa30dc5c71a49) (w 0x171c22c45ff8b8e 0x18b6696802088b3 0x82321c5c7120d 0x171c50c4673923a))) (q (q (w 0x1ace2e3898c8d2f 0x8235dc5c71469 0x171c54246f9945e 0x14a629480208e07) (w 0x82382ccf70041 0x171c69e47119352 0x1c862e389828e33 0xca398c5c714a1)) (q (w 0x171c2cf40338b8e 0x15a62e385688b3f 0x8239dc5c71335 0x171c569475b960a) (w 0x1e862e38aa68f07 0xcb23d1cb1f0041 0x29c4010432d8b8e 0x1ac635880208f77))))) (q (q (q (q (w 0x2212020c5c70081 0x171c3f747cf8b8e 0x1fa648880208fb3 0x29523f7c5c71795) (w 0x1d8401047f98b8e 0x11ee2e3847a8043 0x16d420483bd0d21 0x9e440787db0512)) (q (w 0x102642687cc8513 0x1cf22e3c12118e1 0x6fc450469199ce 0x1814699833a8ec3) (w 0x202e0c588de8c0b 0x1fb42c88cbf0df9 0x8dc1c483388b23 0x16645a1480d838a))) (q (q (w 0x206e0e4865b0cb2 0x1fea411cbb50f59 0x208c3db4829894e 0x20be30c86749047) (w 0xa7c5ed82cf0ba5 0x16cc6d285b09063 0x20f62228b7c906b 0x21163e68ab70f81)) (q (w 0x1ee2426cab70f59 0x354a42dc717162a 0x179c31448718546 0x18c40fb48858df2) (w 0x22360c7837c8c63 0x225e39384a109f1 0x228649784810bbd 0x314c31283b30b91)))) (q (q (q (w 0x8e42e1866d0a8a 0xdfc2b2856104e2 0x1964476834107ae 0x10c41ca848b0902) (w 0x1284472830d0622 0x7943da423989ba 0xe7453a83c3112a 0x15ec3db85210472)) (q (w 0x1ef449385e51406 0x1ecc3d587650f62 0x1c9c27287af09ba 0x1ee45c184a10a36) (w 0x19b41ab837e8473 0xfcc188830d107a 0x11146298b830f7a 0x1d943d8851b0472))) (q (q (w 0x1c9c27784a10f56 0x1c9a11cc727031e 0x8e611c84a113de 0x8e611c88970f7d) (w 0x1c240bf818d16a1 0x5fe11c81310942 0x3d43df82fd1255 0x12ec05b83d1149e)) (q (w 0x30c58e848108de 0x128428b8b5109ba 0x6363de82390262 0x29621e1c17f030a) (w 0x13fc52b846f0822 0x28ac25c84b71252 0x1ecc098817f0786 0x45c0b6417f8472)))))))) (q (q (q (q (q (q (q (w 0xecc126865f022f 0x334069851b0a2e 0x360c0c280cd889e 0x12843d587650f62) (w 0x5fc1e1c7af0e8e 0x11d452d417f8e8e 0x19fc33686ab0d4e 0x2adc2d6837f068a)) (q (w 0x1eac3b287b10f72 0x128428b84030f52 0x1ef4188830d0776 0x1a9c68d837e87a3) (w 0xe02208c445107a 0x187c3538345134e 0x3ce2f585ed01e6 0x1840a6805b077d))) (q (q (w 0x1c9c0cb86e91a72 0x5360bb89a1031e 0x1efa1dfc341187d 0x122e3d4814d10c6) (w 0x12de3c784390e8d 0x1d7225dc2190651 0xb2c3e88aed15fe 0x203c3c3873d0df6)) (q (w 0x31c40fb88df0fb6 0xa4c14584d9049e 0x71c0df81c504e2 0x21ec2cd83cb0a02) (w 0x57444843cb838e 0x196c2d6c24f0ac3 0xf2e191859b0796 0x21ec28c84311565)))) (q (q (q (w 0x17262cd81c709ba 0x17222f2c4551485 0x21ec2aa85e518e2 0x1726280859b038e) (w 0x23d42e9810106dd 0x29e420587c90546 0x308c2aa89e10bce 0x172c2cd865b0682)) (q (w 0x17241ee81c70796 0x172432d824f0b7e 0x356c446436f8b36 0x2f6c40b440b8e52) (w 0x186c0fb840b0546 0xd0417385cf15be 0xdbc304836b06ca 0xe341bd45c98796))) (q (q (w 0xca40fb88c9060a 0x93c0a5483d8546 0xf2c1b786090682 0x302c08382188297) (w 0xca441e814b060a 0xd941a082e711ea 0xa8c1b7860906d6 0xd04173840b0796)) (q (w 0xdbc304836b06ca 0x14ec2b8414b8796 0x92c2e485bf0296 0xf2c1b78609049e) (w 0x32443e8414b8b36 0x30c17882a30433 0xb9c0e2831d01f2 0x10ac5c4436f837e))))) (q (q (q (q (w 0xdbe0bb836f19ea 0x18242ed836b14b9 0x52c1e5c3950b36 0x114c14985c08817) (w 0x141c1ce8b2718e2 0x114e2cd81c7038a 0x32442e4c18f0e79 0x102c2298491164e)) (q (w 0x26421b7c59b06de 0x170421883dd09ba 0x2c9c63885c90526 0xf2c1b785e70b36) (w 0xdac304436f8296 0x171412786088797 0x1224493839d079e 0xf742cd81c71076))) (q (q (w 0xdbe0e2836f0bae 0xf3e0e283650c19 0x32421b7c59b06de 0xb6c2cd86570bce) (w 0xf74149856087bb 0xdbe1b785ad06de 0x41414981971879 0xf761b7859b05ce)) (q (w 0xdbc1b583050b91 0x63c394436f87ba 0x34ac5ed87f487bb 0xc8c2e782a311ea) (w 0x31c403381f707ba 0xdac61183410296 0xdac682836f06ca 0xa4c2a789128817)))) (q (q (q (w 0x114e2cd836f18e2 0x28e2244c5550bc9 0x166c0e3848913ea 0x195c2f3864e8913) (w 0x17e40cb86eb0546 0x5dc4568ce90b36 0x114c20584891156 0x27d21b7c36f0296)) (q (w 0x102e51c81c71ada 0xdbc20584311315 0x114e1e5840b9472 0xdbc18289ab0ac1) (w 0x102c40e840b08a6 0x53c04f88fc8817 0x196c26e86b1038e 0xdbc205836b0b36))) (q (q (w 0x2a643a4440b88a6 0x215c3484453974a 0xd1c47a44898a32 0x6fc1108d3e8923) (w 0x274420e8d8e8a9f 0x1d8a2d6c1c70b6e 0x27222dbc6371692 0x166c30483cf1ab6)) (q (w 0x1fcc44189e88bcb 0x7fc2db87e28c1b 0x196c32b84dd0c1a 0x16b43e4881706ca) (w 0x166c0e382e70bca 0x16b62e7814b06de 0x16b466c84910e69 0x1822248c14b0816)))))) (q (q (q (q (q (w 0x262c32a45ad8c22 0x10c428e85d10bce 0x2384620841a8b6f 0x29e447a83290b6e) (w 0x16b41a08c230496 0xdbc2cd831f0546 0xdf220dc4910816 0xf3c1a0841b1ab6)) (q (w 0xb9c24886110c12 0x189a1b7c36f0b36 0xdbc2b043cf860a 0x246a20dc36f0646) (w 0x29742fc841302ba 0x195c246850906de 0x106c127865b0296 0xbba1b7c40b0b36))) (q (q (w 0x113a177c2f11786 0x2d0467784a10186 0xbc0bb8bfd0042 0x61466e402186d2) (w 0x118415a86f88817 0x163c326840b08b6 0x140467084dd0042 0x134c4fa802f168e)) (q (w 0x141464f8177115a 0xf1404485c28043 0x24c44c80a502b6 0x194c0078b470dce) (w 0x2c6c280858f0b36 0x141401780b70a06 0x3a044c9f518da 0x2d241498b4b17fa)))) (q (q (q (w 0x22460184510b7a 0x2c6c4fa817718da 0x2dc28188ad09a6 0x252010c021193e) (w 0x310a029c29300a6 0x84029800f052a 0x327c4fa8b1b005e 0x140c0bb88ad09a6)) (q (w 0x8c07540219a0a 0x8e5fe85b907aa 0x1b1436a85f513f1 0x118422e86850d4a) (w 0x26446838cdd0866 0x18ec33882c30dce 0x1d3c3a587510b4e 0x26b425088ad0762))) (q (q (w 0x357c28084dd112a 0x34142818505073a 0x1c8c03f4053830a 0x55402781ef1602) (w 0x8c5a0404f812a 0x13c3388c090126 0x327c58d802f00a6 0xe740108177115a)) (q (w 0x34142818505030a 0x6540f6402189a6 0x13e0e888b88047 0x2fa2029c65311e5) (w 0x1ea43df878f029a 0xfa411c84ff16ee 0x22636389f880ff 0x146c20184ed0f21))))) (q (q (q (q (w 0x18443de8b750a2e 0x12840a687ab0f62 0x422052c7b50127 0x1a9436389f918c2) (w 0x24ac31283bb03ea 0x1d943d884ed16ea 0x1ef420184a10f56 0x56e2308a5a82ab)) (q (w 0x1efa0f7c79308b1 0x145c26e81ef0126 0x2adc3dc851b0862 0x222049c4a1029a) (w 0x1eac3d88baf16ea 0x24c45040898f7a 0x145c26e87af083a 0x27e20f7c4a1029a))) (q (q (w 0xa4e23f84750d86 0x199c15ac69f02b5 0x146c201829307be 0x1ec4250863b0a2e) (w 0x8e40a2814d0f56 0x22428b42938b4e 0x12842d382930f7e 0x1eda149c7bd029a)) (q (w 0x256c3d783c902aa 0x146c28b87ad0f66 0x5565c184a1029a 0x63423f83d10c49) (w 0x1eac3d887af07be 0xfcc2228403028a 0x112437484bf033e 0x1ef428b82390a36)))) (q (q (q (w 0x636250814d0f72 0x1ec40c682b50499 0x146c22285170f56 0x5543dc84a1029a) (w 0x18543d7418d9706 0x306426084d106d2 0x111c1d983cb0dd2 0x6343df82930762)) (q (w 0x1eb428d8b8302aa 0x55611c814d0942 0x2243df418d83de 0x2e0c0c68437123e) (w 0x128426185170a36 0x169c0aa87b3029a 0x19641c485d6831b 0x137411c879d133e))) (q (q (w 0xa9408d832e83df 0x19ec0db80d90422 0xecc3db824d0d4a 0x113c268891f0032) (w 0xc4418684110f72 0x1eac3b287b10626 0x138426f851b0f66 0x7bc3d481670f7a)) (q (w 0x145c5c1895b0f7e 0xa4e3d7814d0942 0x18ac31483bb01e5 0x1eac3b287b10526) (w 0x1ea43de84e10a36 0x2e0c4ad87bf03de 0x1ebc0a684a10a2e 0x1d1c0668d8281e7))))))) (q (q (q (q (q (q (w 0x1ec425087af01e6 0x3ce0a687ab0eca 0x55620e81550f69 0x2adc3dc818d0f69) (w 0x53425081550f5a 0x66467440f381e6 0xd9c32d85ff0786 0xe4c25e82390a0a)) (q (w 0x17da0aac0f3072e 0x46c2e9832b059e 0x214406c411b854a 0x199c36a867b0236) (w 0x137c00c83b30d4a 0x145c227846109a2 0x24c3da411b8a36 0x46c3d785690f5a))) (q (q (w 0x187407681550f52 0x1ec42508927097a 0xe5c1c9814d0f56 0x24e07987bf07fa) (w 0x18ec079807f1099 0x534049895b0f5e 0x294049407f8942 0xe4c25e407f80fe)) (q (w 0x1eb2049c0f3072e 0x13fc28d8731087a 0x24c0cf86e90786 0x3cc11c814d0942) (w 0x4bc3b3409382fe 0xa442d080630256 0x2adc21e87b90dd2 0x146c218851709ba)))) (q (q (q (w 0x20da052c4a1029a 0x12740b686a701a6 0x1ba41cf84ed088e 0x15a4035842f0f7e) (w 0x1ec405287ad07d2 0xff411c87ab0eca 0x24c3d4874700fe 0x3cc1cb8393097a)) (q (w 0x53428d84310a2e 0x21443d7407f8942 0x1d1c0a6807f014b 0xafa03fc0930f52) (w 0xce40af82d50142 0x3ce16982bc8127 0x46e57089030631 0x4be0a68d7b0f59))) (q (q (w 0x1ff43fd83091255 0x174a0aac0c9089e 0x113c2f4892b05d6 0x1c3c38e871b08c2) (w 0xf5c496417f8e12 0x7be09b85fa831b 0x1c00481e30445 0x8e61a28bf28447)) (q (w 0xa4e3e687990e71 0xa9603181b515e5 0x217215ac26d14ed 0x2d94136833f0536) (w 0x6bc09982b506c2 0x76c0f181cd03de 0xad630c84390c22 0x29dc1a0830506f5))))) (q (q (q (q (w 0x7860f0822d04e2 0x6cc0da88ff15e5 0x8b4039807903c2 0x10e430881ef10fe) (w 0x1b420f0c2b50c32 0xb0e0398aeb1016 0x2a3c0ba817711bd 0x31f41618133067e)) (q (w 0x1cc0f7827104d2 0x5cc4618b2a8587 0x18a419c813302e2 0x179c17182d70382) (w 0xd043fc8aef0752 0xf6c3b7417186fa 0x4cc4218d5d0db6 0x28fc3b941738202))) (q (q (w 0xac426e86db0ede 0xb4e1b08339101a 0x240a16ac0731a65 0x282c2bd84310b82) (w 0xd9c39742d7976a 0xeb40b883a90316 0x18640f7800d0dde 0x60403380730a42)) (q (w 0x205437f400d80f2 0x5dc0c5819106ce 0x5c61d681710752 0x18640f786f51722) (w 0x60403380730a42 0x5c45cb418b80f2 0x340c582d70dda 0x82c18282d305aa)))) (q (q (q (w 0x19c29082c304de 0x1cc03c81730302 0x3102006c61903de 0xce40bb81718682) (w 0x229423d80af11de 0x1e40c08173001a 0x78430c81ef00e6 0x18643088439056a)) (q (w 0x66408d400d83ee 0x1c5c1428d168237 0x22944af8b690236 0x19c0e083ad0fde) (w 0x1b403981730302 0x5dc14d85210c32 0x1fc421f8a0a8237 0x2e444528b5b1012))) (q (q (w 0x1fbc5ca8b97173a 0x11ec60687728317 0x62a0c8c17310da 0x6441588a870236) (w 0x6040b983390536 0x8b430c86110872 0x1cc006807904de 0x21b208dc06700da)) (q (w 0x62e4218c751372 0x184419d8a770302 0x1e408d826900e6 0x13543ca411b801a) (w 0x5d40bb819902a6 0x1cec1b887ef014e 0x62a0c8c969067e 0x18440c081910266)))))) (q (q (q (q (q (w 0x1cc00680790c32 0x1220c5c11b00ce 0xc141be8177102a 0x184421c818105aa) (w 0x46c1a0818b0c32 0xb0208dc06700f2 0x9440228b5b1826 0x2e44084878c808b)) (q (w 0x5cc56b89691906 0x5ca022c341008a 0x114576833b15e6 0x18442a0853d0302) (w 0x76c033806d00e6 0x1e408d826b04da 0x1160fb800d801a 0x23d456486410ba5))) (q (q (w 0x1d4a08dc2a308c2 0x132c08c89f300f2 0x724665898107ae 0x14dc1cc81c30a66) (w 0x1fc43e3887909ba 0x1e44298ad082e7 0x14043e387f10386 0x195c0e381c906da)) (q (w 0x60643c85370a72 0x1d4c0338cbf0de1 0x6043f083db12f2 0x1f1c3f88173100a) (w 0x7241b6850109ba 0x14dc29c8657038e 0x9e4631418190f2 0x6040fb885504e2)))) (q (q (q (w 0xdb42808173100a 0x195c0e381c90f8e 0x5ce43c85370a72 0xdf428b82fd1b2d) (w 0x21e426e83410a6a 0x195c1b38733031e 0x6060b985370a72 0x13740c08ce30a2d)) (q (w 0xd9c399818f10f2 0x5cc29b85390cae 0x5ce0e381c90386 0x70c0e386111001) (w 0x72440041818392 0x31fa0c5c1c70386 0x1e340c5892b0c32 0x724671881102e6))) (q (q (w 0x62a0b9c1c3038e 0x5ce0c0817302ba 0xda0c0c4dd0cb9 0x129c1f9418b80ee) (w 0x17c6864191860a 0x129c24d41c3915a 0x140e141c78eba 0x72625388328387)) (q (w 0x21220f0cc470a31 0x2fc2135c759191a 0x1ba43d7872709ca 0x17a40e442b58f72) (w 0xae2161c6270c56 0x303a15cca2902e6 0x5560bf8155029a 0x5fe1cb83ed0bc1))))) (q (q (q (q (w 0x21ea169c1730739 0x5cc4a042d582e6 0x3e0b9800e85af 0x29ca004c1730011) (w 0x5cc4f042e382e6 0xc260b98a2085d7 0x27d218cc1731455 0x5cc523432f82e6)) (q (w 0xe660b986dc86db 0x2a021cec17308cd 0x5cc53e43c382e6 0xf260b988ce878b) (w 0x2b1a1e5c17314d1 0x5cc5b843d182e6 0xfa60b989fa87ab 0x295a1fec1731729))) (q (q (w 0x5cc01e440b82e6 0x10460b98650807b 0x2c6a209c1731ac9 0x5cc5ef441b82e6) (w 0x111e0b98492887f 0x304a22ec17316f5 0x5cc26c446782e6 0x11ee0b9891688eb)) (q (w 0x363a248c1730d5d 0x5cc29f449382e6 0x12f60b98d9c893b 0x53a25fc1730b45) (w 0x5cc3b1414f82e6 0x134e0b98d9a8997 0x36121ffc17307fd 0x5cc07b44d982e6)))) (q (q (q (w 0x2f60b980bc81ef 0x88a02cc17300b1 0xd2c1a7417382e6 0x4340858bdb0cbe) (w 0x73c0e888710546 0x88e3b08b58821b 0x1d521a5c4730849 0x154456434f82ba)) (q (w 0x5b40a4804c88e7 0x1a9c33b804d8106 0x16cc29785810afe 0x146413d867908f2) (w 0x85c13040839242 0x19bc026414984f6 0x248428c80ef002a 0x3554107808502de))) (q (q (w 0x9ec041838b04c6 0xbb41c040158292 0x184425387da809b 0x20e1c383830932) (w 0x216184812b02bd 0xd24431821d13c5 0x9c41a0805881df 0x52618283811882)) (q (w 0x158a041c0830fa9 0xd1c4eb420f899a 0x331c09e81ae842f 0x2f020d7c1df1776) (w 0x106c2e0427b86be 0x18a42f689d28707 0x10545e643878c56 0xafa1c5c9c107de))))))))) (q (q (q (q (q (q (q (q (w 0x133c32d43898712 0x1c041568960882b 0x9d42c642ad89ba 0x1f2270c24504f2) (w 0x13b6005800709fa 0x21220c3c1870dc9 0x2a42281c7e711a6 0x98c0d3804d0f62)) (q (w 0xa22026c08302de 0x369c21d8a1f08f2 0x21243da8c6b0602 0xe406542898a06) (w 0x2062065c08302da 0x298c3dc42898512 0x141649a89e488f3 0x1faa284c199182d))) (q (q (w 0x141426c453390ae 0x141614785c289b3 0x14d600483d515e1 0x14de1b182290d75) (w 0x14e60fb890d04c1 0x1d6229ec40906f9 0x90c39c87cd191e 0x4ac09e81350a7f)) (q (w 0xd24684882c826b 0x61462085618812 0x1f3423581350eb2 0x137462f45699056) (w 0x11ac09a84d50aff 0x4d46848d130646 0x2b1464e458188d6 0x20b41a4837d02ee)))) (q (q (q (w 0xb9c3e68d790b02 0x13143dc83230ad2 0x144c49b875a8ad3 0x11ac26d8569000e) (w 0x14922c0c00b026a 0x144c3ad858102ba 0x4d400580070ad2 0x1b242a5446b88d6)) (q (w 0x61461b87168ad3 0x102455d832a8b03 0xbdc23d458d8f9a 0x2840cf825309fe) (w 0xabc003800b151e 0x1ec05781351a12 0xa2129c29b0b1a 0x94c65e819d1206))) (q (q (w 0x94e3f380af026a 0xa648180290fcd 0xa2157ca630eb1 0x251c39c4029826a) (w 0x251a17bc177033e 0xbc04287390486 0x2a3c05082f701ea 0x3543ac80070016)) (q (w 0xa4033802f8eb2 0x3cc3dc87cd015e 0xa623582bd05a2 0x2a3c09a8d73005d) (w 0x1ce2017c0070016 0x1d640cc890f152e 0x1bdc461817714c6 0xb4401481f7005e))))) (q (q (q (q (w 0x1ee407982bd0382 0x2c54780a104a6 0xa623587cd000e 0x1374017ccbb1a3d) (w 0x1f9c057813509aa 0x35e430740298052 0x1f342b08bda810b 0x61462f40f39042)) (q (w 0x1d6426a84dd0c22 0x206407981f700f2 0x4d4014890b0536 0x54c0d04029815e) (w 0x1ac3a2871708f6 0x1d643dc86bb15ba 0x18a2079cc8300f2 0x182c182861d1852))) (q (q (w 0x184440c425388d6 0xcc432b82531056 0x23cc050829b01e6 0x242c2cf82b10f72) (w 0x4d42358929056e 0xa4003800b151e 0x184441540f3815e 0x93c12982bd9a7e)) (q (w 0x6fc5c982210f06 0xa415b87b901e6 0x95439c40f388d6 0x11ec0a9816d02de) (w 0x5f432582fd0e2e 0x201c3bf834106fa 0x13a129c08309ba 0x307c130826305fe)))) (q (q (q (w 0x1a437b890f113e 0x20c4038a630eb2 0x5dc0ba8ab4809f 0x3cc0fb804f04ab) (w 0x2a3c04b890b1042 0xadc3dc80070016 0x13e09a80af0052 0x2a3462b81bf0579)) (q (w 0x20b426e873906e2 0x11ec2c0875881e7 0x14dc0a98b8b001a 0x273c12885cf01e6) (w 0x5d2079c92904b6 0xdf43ac830313ee 0x1aec1a082531b3e 0x3cc3dc846b026a))) (q (q (w 0xac447980a108d6 0x20b445282b71252 0x2bc014804f04aa 0x4d4003800b151e) (w 0x5d40ce802e81e7 0x82c1168539055e 0x1c547825501e6 0xadc3dc88f309ba)) (q (w 0x2c02788a50fce 0x3ce0148135015e 0xb640ba819d1975 0x1c54782af190a) (w 0xadc3dc88f309ba 0x4d4057800b114a 0x20aa129c739031e 0x194c620857111d6)))))) (q (q (q (q (q (w 0x94c4e7822d0682 0x3cc6848739031e 0x229415b87b911e6 0x4d4057800b009e) (w 0x184461440f38052 0x298a12ac45b1572 0x141a15ec759156a 0x13c158848d0c22)) (q (w 0xb4615e87b8809f 0x12644df88eb1851 0x27c217839f078a 0x1e40ba88b302ee) (w 0x2a423480af09ba 0x2c26d84d708b6 0x1e0204fc2d1026a 0x1e416842d980f2))) (q (q (w 0xbdc02788b285ef 0x27c1f782d911e6 0x11ac09a800b05a2 0x1e7c0a38738809f) (w 0x2f6c41584e70a02 0x242c410861110e2 0x32c204fc48d0546 0x116c235800b13fa)) (q (w 0x159431f882c828f 0x22dc39c803b0a02 0x9040e781d1021a 0x20c442a88c10baa) (w 0x325c4388bdb0ba6 0x25c22d81471042 0x1f3415188070efe 0x25e04181f708d6)))) (q (q (q (w 0x182c2a28c290c49 0x7342bd86570a86 0x23042b2882b0682 0x1844151809f17b6) (w 0x1ee402787cd192e 0x148441083d703ee 0x136c216846b1216 0x112a04fc619026a)) (q (w 0x2642086c619000e 0x27c26a42d18862 0x1974416409f826a 0xf5c2b2857b0c7e) (w 0x25c2e984d70bce 0x2f6c1a0809f08b6 0xa8c09a8821192e 0x25e0fb846b0f9a))) (q (q (w 0x4d404b81471215 0x25e23587cd0546 0x22043dc82551031 0x7da04fc0790eb2) (w 0x367a0a3c09f0436 0x51c4998341013e 0x1a415e421b815e 0x86a12ac8810f72)) (q (w 0x4d412a814712ba 0x25c40c41478152 0x86e30c80dc812f 0x25c3dc42558c26) (w 0x51c04f8097821a 0x25e03c8096813f 0x30c3ac818502dd 0x3145c44147812e))))) (q (q (q (q (w 0x2c405b87170606 0x1d643e6846b028e 0x4d404f8029012e 0x30a430586288053) (w 0xa429f409f9056 0x4343dc4029812e 0x13c40c40298052 0x94a014c0291102)) (q (w 0x23cc246850f0a02 0x3cc057802908d6 0x273c452404f8562 0x2c01480af009e) (w 0x13e09a8339026a 0x1ee4309857f11e5 0x25e3ac816f01aa 0x55c03e8cfd0181))) (q (q (w 0x1c05882df091e 0x1c5a060c8cd0016 0x330c06d87b91622 0x2c04b88ff0182) (w 0x4d4014804f0682 0x205455a409784b6 0x25e04b8177193a 0x2c04b8a2d03ed)) (q (w 0x27a04bc1350052 0xdc467782fd0636 0xb40df81c108d6 0x7141b1877c805b) (w 0xd7c121816e813f 0x13c437809f1906 0x1d6444087b901aa 0x5f438b409f826a)))) (q (q (q (w 0x90c1e98367005a 0x22043dc809f055e 0x2a402783410eb2 0x32ec0c9402d812e) (w 0x228c04fc6f70e2e 0x3440c40c19a86 0x2c003807d04b6 0x23fc125802908d6)) (q (w 0x3222006c04f005a 0x9cc18583b3061e 0x2c3c219849909de 0x32ec017826112b2) (w 0x19c67e81f70e2e 0x5dc0608739001a 0xb447f81750416 0x4d404b845b0152))) (q (q (w 0x13c1a080290fce 0x3cc17084d4801b 0x4d4027800d015e 0x11a4169400d88d6) (w 0xb618484d502fe 0xaf4027c2550f71 0x14040af4097800e 0xd0405b8199105a)) (q (w 0x1f341be853d10c6 0x30609a8097001a 0x9f428d8c3b0a31 0x201c3bf8903168a) (w 0x67439c80830dee 0xbfc18081750332 0x1f34014895d0182 0x4d404b80db001a))))))) (q (q (q (q (q (q (w 0x3222027c007009e 0x13bc2798273086e 0x1ce40178b45161e 0x1f9c0fb84ed061e) (w 0x32f40bb89570052 0x1c5c00687cd012e 0x184c415402f809e 0x240c58740c18626)) (q (w 0x32f40bb802f00ce 0x13c38b80970052 0x316487898e805f 0x13c017835310b5) (w 0x36235800d0f9a 0x146417f83571835 0x227c6cf8c1f0a2e 0x1bdc0fb88070efe))) (q (q (w 0x66439c884b0106 0x34034868902ee 0x67403e402f8f72 0xbc0ba800b000e) (w 0x212c28c402f81b6 0x5dc0cc8903009f 0xbc03c806702ea 0x3462017c0db001a)) (q (w 0x1a4c0bb8613001a 0xa4a017c02f1952 0x3104415832308c2 0x1c61787f70812) (w 0x48468987b9001a 0x1caa017c02f021a 0x3040c340f38606 0xc0c0c340c18e72)))) (q (q (q (w 0x43601787170e72 0x31209ac8810f72 0x7dc034817502ee 0x1ee409a812100f2) (w 0x31601787171102 0x3cc09ac07903ed 0xbc38b80690dee 0x31606280e50f72)) (q (w 0x32ec40c844f02b9 0x343fb82e706a6 0x13f404f40f3805e 0x1ee406287e7005e) (w 0x30438b409f81e6 0x432060c09f005e 0x27e06087b9013e 0x145c416899f1095))) (q (q (w 0xadc060cc9d12b6 0x27c3e6800d0fee 0x302062c02f1976 0x3141a9844f0a26) (w 0x1fdc00580071976 0x27c3e6802f001a 0x27e04188b8805f 0x19a2001c0830005)) (q (w 0x20c33540c18106 0x3ce04183de818b 0x1a9a086c0830d49 0x20c34241478106) (w 0x5f6041865e82af 0x29b20bfc0830cc5 0x20c41b41878106 0x94e0418bae8487))))) (q (q (q (q (w 0x162a12ac08317a5 0x20c36642938106 0x476041811c855f 0x12ba15ec0831521) (w 0x20c6a542d98106 0xb860418bee85bf 0x2bfa17bc0831b71 0x20c2d743138106)) (q (w 0xc9604183248637 0x3182081c0830205 0x20c1f143538106 0x936041824c86af) (w 0x1af2041c0830199 0x23dc4a940cd80e2 0xf7e00f8bfe87a7 0x8921f1c5970b25))) (q (q (w 0x31641bf40b38166 0x1e82217c16d0813 0x13141f8800b007e 0x1f2c6d488248897) (w 0x70a235c8270f6e 0x23720e1c06f0016 0x112400a447b8a9a 0x5637487b90f6e)) (q (w 0xc8c64d8b2d1999 0x70c1e28ab1078e 0x1bc225800501d6 0x136c241800b0f42) (w 0xfc426b850105aa 0x1d645f886e2878b 0x565318014878f 0x6841e2803d078e)))) (q (q (q (w 0x17c03881f70a02 0x137422581c300de 0xfc426d84d70906 0x298c43e85168343) (w 0xf243c282e3078b 0x13740e1805f002a 0x136c0d084d70906 0x1c40fb844b07e2)) (q (w 0xfc400587a102ba 0xb5c46583ae802b 0x61c3ae803d0af6 0x129c21888410886) (w 0x1d7c28b8519094a 0x68400a87510dc6 0x70c037805f000a 0x120c26e800b0f42))) (q (q (w 0x11ec1f884db09ae 0xfc400587a109b6 0x2f1c65a4015807e 0x2b400a81b5002a) (w 0x17e25180f2807b 0x10dc167824113a5 0x18a43158bd50702 0x1d7a079c18510ae)) (q (w 0x2adc41641a1830a 0xb5e20085188387 0xebe18285cd0c51 0x5b21e3cbf10df9) (w 0xcaa1f8c7551126 0x1992200c3290072 0xfbc01e443782fa 0x1e43764443979a)))))) (q (q (q (q (q (w 0x6143a4407980ce 0x2e241ba83288897 0x40c1bf447b8546 0x8bc622410386b6) (w 0x120e6b387b8845f 0xb24247c3bd1a89 0x12be1bf8381156e 0x206a273c9d30c4d)) (q (w 0x2392197c369065e 0xb5c21144ff89ba 0xa5449e42d78866 0x16cc12384ae8a0f) (w 0x7ac143450f8b6a 0x237c42e8343068a 0x14c433245379882 0x83410985d102fa))) (q (q (w 0x1ce229cc1a90546 0x1bf20b2c73f02ca 0x574685453d832e 0x19e03381f68a7f) (w 0x5920b4c1691065 0x1ac0fb417982f2 0x15362f488d68a87 0x7da2b0c66d028d)) (q (w 0xa440fb405d80ba 0x160613c82bc8aff 0x5d406d805b0db5 0x48c09086da8b17) (w 0x63c39b80610b16 0x5dc675871519be 0xe161c2892c8243 0xee01c803b0acd)))) (q (q (q (w 0x13e639784f90ff9 0x1fea110c22103ed 0x13fc28b4567889e 0x162e272851689ff) (w 0x1faa2c6cd3503ed 0x20943ae883307c2 0xebc24d45938ff6 0x167e6608624875f)) (q (w 0x932041c08309a1 0x13441d9815b0d3e 0x1d521d9c5170a36 0x32466a45a182de) (w 0x2d340fb45a38f6a 0x16be57a81f68b5b 0x2e2410ec3730439 0x16e66be87ac8b6f))) (q (q (w 0xdfa2b3c3af0acd 0x4a413d45bd8472 0x1736253881c84f7 0x20a2ebc819156e) (w 0x1786253895b0f16 0x1d7464683f30eb1 0x153e145854e8bcb 0x17de3aa8daf02dd)) (q (w 0x17e63f18ab71031 0x182e3bf80830fed 0x1eba306c3b30fe5 0x3ba307c7b707c2) (w 0x69c132462597d2 0x21443d446378352 0x21f4097464b94c6 0x194667288448c9f))))) (q (q (q (q (w 0xf2232ec9711ac5 0x2fec28d455b8ab6 0xa441c1465f9206 0xe0e43e85b88523) (w 0xd2462a45b994c6 0x12d22dcc5b90e92 0x10943f544b590ae 0x12d428d8857092e)) (q (w 0x287c61687ea884b 0xbbe5f182ee892f 0xa5a25acc5b101d 0x2c4c1f485fd0382) (w 0xfa62c7860900b2 0xdac1bf8c4d16c9 0xda61f4834106d2 0x139a1b5c2a30a6d))) (q (q (w 0x19d45c444e786b2 0x14de3fd87af060a 0x7522fec019084d 0x1a342a585eb079e) (w 0x3140bf86c9028e 0x17f21e7c275002e 0x1afc35180c107ce 0x23d2193c265064e)) (q (w 0xf9e3de88330692 0x3e401380a901d5 0x3394041402781fe 0x3e630c864a81d7) (w 0x1fac3d68da90fd9 0x24ac3e940ff8f82 0x1ea22fec7d11ab6 0x215a325c7d10292)))) (q (q (q (w 0xa3c49e46638862 0x170413889e2851f 0x199c2bd86468ccf 0xe1a333c5e90692) (w 0x25f2334c8570776 0x186429b466b860a 0x6140ae80f90f86 0x14de0c887ac81f3)) (q (w 0x19be142844910b1 0x33943e88d5b07e5 0x10ec25785b487e7 0x6dc26f810c895f) (w 0x14b429785b08ceb 0xfce1f987cc8cef 0xc9a066c0770199 0x5bc08a8111079e))) (q (q (w 0x5b413982750c6e 0x1462193c94f05ae 0xbda1e7c43309e2 0xc2c33682d985b2) (w 0x12141e1430b879e 0x16467d82d3017a 0x221c0f340bd88b2 0xc9a0f3c7d30e52)) (q (w 0x1622193c7ed1026 0x211c468864709e2 0x9cc19383490bd2 0xc9e31b840904ea) (w 0xd4a219c2d513c9 0x2f540c184b10502 0x1da43e285fd11be 0x1f4c6ad87a90fa2)))))))) (q (q (q (q (q (q (w 0x9c402642818f82 0x1bac0a48280809b 0xa0630c87d10f52 0x30f463f8c690305) (w 0x814145838111a6 0x163c46d82710c32 0x7da0c1c0f908b2 0x236c1388183085e)) (q (w 0xa0407c84590b1e 0x8164f188328307 0xa2e4f188df0f7d 0x8744324205840a) (w 0x19e640787bd1066 0x1efc342c2a30cd5 0x16e60b385b88d3f 0x21921c1c6190705))) (q (q (w 0x19e434f8383060a 0x18641408183040a 0xc4c37d42058aba 0x5b21c1c80f0f0e) (w 0x8141c18327864e 0x3e426182810306 0x2b0a0c1c5a70aba 0xb544f28d2315ce)) (q (w 0x52e2c7814b1806 0x139a102c8df0fa1 0x17f41be84b106aa 0x1f4c2f48d5b0ed2) (w 0x1ea40a582050fa2 0x60c30c85a701f2 0x121453084d48297 0x300c16a82d311ce)))) (q (q (q (w 0x3ba102c4590b1e 0x1ef4419880f0aba 0xbb406582e48503 0xa040b7837d157e) (w 0x1ef441982a30692 0xa1a140c80f0f0e 0x278c43181f1175a 0x1efc1a485e9108e)) (q (w 0x2a62172c7b10eca 0xd141a1828703d6 0x1e2c18280810b4e 0x219446f8c411026) (w 0x130c19382e5060a 0x52c10282810aba 0x169c30c81830102 0x60e328814b81f2))) (q (q (w 0x8745f9834306f9 0xb8413c827f0506 0x1e1c3de882b0546 0x147c2ea4205901e) (w 0x4c12186c10503 0x14043a1845b0d7a 0x59c0808abb1a12 0x25c4006877f0aba)) (q (w 0x14407c84830f72 0x52c2ae8619040a 0x14da006c63b0306 0x343f387eb0c32) (w 0x1894419400d8296 0x81640787bd1056 0xb966bc88631059 0x1ec43b2831b0f7d))))) (q (q (q (q (w 0xbba176c3050c42 0xa8c3c588130686 0xbb4245886306fa 0x12c4256827f0506) (w 0x10ec55b89190516 0x157430c820505ca 0x81600681830296 0x160430c80ef0f59)) (q (w 0x1f9c3ef876d0fda 0x52c2ae800d040a 0xa0c177400d8306 0x9920a5c3450686) (w 0x343a01cc1d50072 0x12d431b80f304aa 0x10bc069827504e6 0x3ce253816f02da))) (q (q (w 0x3ca006c00d02b9 0x12ba079c4a7156e 0x16040fb418399fe 0x40424883e6840b) (w 0x1cf4184840b0886 0x1f443de80d5192a 0x3e41f780870c32 0x3541d74087801a)) (q (w 0x124416a844285cb 0x137453084d685db 0x3407c83ef185a 0x298c3de4087810e) (w 0x7dc48c84788637 0x110c01e843100ee 0x21c18d83ef0f3e 0x57407c800d0c32)))) (q (q (q (w 0x21e2c785da801b 0x1efa006c1850019 0x41c47a83e711a2 0x17f2193c37d1816) (w 0x18641e2435599ca 0x30b424b882a8707 0x61426e8382878b 0x1cf415182168707)) (q (w 0x1e6a10bc7d10f7a 0x221c0f383271882 0x323c6054327842e 0xc9c25388e51ab6) (w 0x85e30c8383042e 0x84414380810b71 0x2f6c55f81f105fe 0xa8c170834910c6))) (q (q (w 0x1e1c3e887bd1066 0x3423585a7101e 0x204c1b540818c32 0xa1a108c7bf0f16) (w 0xd443d887650622 0x17a46d48863108e 0x67c01342878422 0x31fc138893d08ae)) (q (w 0xdf41bf82fd080e 0x121419786590682 0x177c1ca84870902 0x9e22c8a39125e) (w 0x3cc42b843d050d 0x11ac04083550516 0x186410b802701fe 0x3407c81670b4e)))))) (q (q (q (q (q (w 0x9540b640278706 0xd0c06881eb0cca 0x310402b8a99068a 0x201c3dc8d7911be) (w 0x14bc4a540818efe 0x14404040f38a5a 0xe04151814a80a3 0x234c3d6850317aa)) (q (w 0x20402887df0eda 0x2060a58c4080a3 0x186418d80510ca1 0xbda013c185004e) (w 0xf3c4a78147095a 0x52e30c814c80a3 0x17ca0cfc6190635 0x18a431582410bda))) (q (q (w 0x356c28d88df1882 0x85e3b48ce50f52 0x1b1419783b113f1 0x19fc3938c7f0bce) (w 0xd141a386090cb2 0x1d9425a85a70682 0x26c2120c30d0622 0x17042e1859b046e)) (q (w 0xa3c120837f04e2 0x159211bc8e5002a 0x2b41bf83d709c2 0x19460c87670482) (w 0x7dc5cc83130dd2 0x18ec472830d046e 0x30b426e8403002a 0x1d9442b8431096a)))) (q (q (q (w 0x8de25382e50f6e 0x17a4044cbbf0111 0x129c17282370f7e 0x85c2d38857185a) (w 0x3e42d3819f0c32 0x81207cc027001a 0x1ee433786e900d6 0x129c25a82e50eca)) (q (w 0x9c07c86190636 0x15440f285c2804f 0x9e0c2802681f3 0x67e0b5810116a1) (w 0x7960d38cf10efd 0x2422013c02702b9 0x5b4204863704aa 0x35e41828168840b))) (q (q (w 0x1f240138a0e82d3 0x59c1f84217804e 0x4ac57e4237804e 0x121448d8d0908ae) (w 0x140404388e7072a 0x8bc4708459046e 0x9c2e7861b0b1e 0x20c44844087842e)) (q (w 0xdc0be880f104a 0xfe421380050032 0x44421784d707ae 0x5bc0b68101022a) (w 0x24bc22d87e30f2e 0x12741a087748257 0xe54242832f0cb2 0x14044978a390bbe))))) (q (q (q (w 0x8bc09581f6845f 0x21c3e482370a02 0x1ed4013821708b2 0x9c3e4412b804e) (w 0x8de6da8734845f 0xa1e1a08c411039 0x116c2e985e70cb2 0x140411b428f925e)) (q (w 0x11643e482a3051e 0x9c0958087042e 0x173c0c5861a810f 0x21c013864b0fa2) (w 0x27b40c587fa8257 0x21a41f783d70c36 0xfbc052418b8b9e 0x2960c585cf10d2))) (w 0x173c43483d713d9 0x62c0a487fa8317 0x21a41f7812b014a 0x29604380270b9e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787947744971800582),(4,98967590600839),(6,1117021915707818015),(7,98967590600851),(8,657604719695413281),(10,14698537099),(16,1139543211708235809),(17,1245217),(18,136127736052550021139351646821939352371217),(19,136354945515551),(20,1080984320984899696),(21,65289410679054060817121415),(22,71032472477069996270444659),(23,131952066846832),(24,76473450479735695975235728),(25,9187428918740993122419),(27,126456119214201),(28,88858040201726379503476742),(29,58830448975883),(30,8670960626971927199878),(32,626472622171607629909111996531),(34,8523238029752802369582),(35,14631444683),(36,10201727009),(37,100617059360889),(38,819752442114867231),(39,8855419025868775358496),(40,15053106180627580444704),(41,76473302833720013427794067),(42,6899870500373311791134),(43,2176968032515577339926),(44,1139543212648005808),(46,9731924014),(47,307039356319764444514158706716),(51,10671497262),(60,96217938378768),(61,113260302065808),(63,977381185301667894),(64,164715442963561732469771635198704486727712),(65,34760307072611277567426591),(66,76171477301746171789574232),(67,626472622171477013421330006047),(68,337590350458075879600834061618358168199222),(69,9150639002935414358048),(70,8892371099300633370793),(73,544750443698991235197847158899),(75,131951999737968),(77,409868250168680467),(79,264949393471234821048244518918),(82,626472622171607617810523750431),(85,8043627195683057156252),(86,120960977551507),(89,1085496718316134573),(90,563012081130143773),(92,65288783476244755810246792),(93,72846525437937515333279914),(94,626472622171607635956560248947),(96,1823976541990764550),(98,1841990940500246534),(99,136351992635512),(101,117570065293044273113194519),(102,1080977721767641200),(110,1117024664419754118),(116,100065759912082),(117,5030498130160535499195965686153247),(119,309519770349819125342000234528),(121,7584129103),(123,9335137998013872963760),(124,72846304045471340074418358),(126,927827290380279867),(127,76171477148625987978248224),(129,4612136397083970347034),(130,1139543212715114672),(132,4612231017211802509372),(134,1824012830304206920),(135,62127708831767),(137,6107562013),(139,50029926801419),(141,4612203982416274448410),(142,14942272559708702466054),(144,15704342561),(151,1080977172481114166),(154,13892837422),(160,981871590655615111),(161,87421376094241),(163,1837523629186318408),(164,9335137998007966294048),(165,15502589985),(166,12214255649),(167,9335137985368885264541),(170,76171477202666982470475864),(171,1769969634775760968),(173,12027795100049460543560),(174,1892466),(176,770202957992124550),(177,9335174030109896728734),(178,9298276037809067155484),(180,623996742056138865518175526967),(184,103911969447968),(185,72846303838287613058605191),(188,76171477301731878137765919),(189,1080943079433035808),(190,1751918947952836614),(191,1769933346462318598),(192,1139544861982556253),(193,36271943908416342976643104),(195,2535598340524258100406781188079688),(196,85772108693537),(198,111608819572818),(200,66528037232672),(201,48383813427217),(205,9150310227519171952656),(207,986336699053498390),(208,138549069316129),(210,80273610948643),(215,71032730817071915745009831),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(225,9298239945235810082848),(227,1116979574509649942),(228,138555109113945),(229,23757471843),(233,1324083581899038726),(234,1324087979945549830),(240,9298140877038586953744),(242,131944549793827),(243,9297996768450333007930),(244,4665464295148688608783003817214086),(246,10200817688),(247,6899902034917492613235),(251,1425454),(252,32438747373585),(254,68727597850653),(255,1139547611097399374),(257,1139543212648169641),(258,30225322440379448389001222),(259,128102769434758),(263,71032915284523648158122098),(264,41874373572818418592560304056225234960),(268,1116994969954369592),(269,136355549470854),(270,284758249259471809359626248238),(271,10994736881380184383498),(272,102815948431406),(273,623996742093032377855052742828),(274,1085496714558021798),(279,136351924568095),(281,76473450479738993033724076),(282,1053937981860438154),(284,168799994745461829549594220647964356182050),(286,117112015798416),(287,901253294632512176744873418784),(288,23112760260768279364848613103643105664076284895286),(289,15089702383366206349318),(294,1747451637243011144),(296,9298240006267967332527),(297,1824026575273435208),(298,14351832620417824284678),(299,138554573168781),(300,1058466322848080019),(309,74962256073004386170961950),(317,102816485187731),(320,1594337497121964082),(323,1117019164109103136),(324,74962256289203565623631904),(325,9297978734806208741408),(328,1085497266796880017),(329,37480722275694266527842348),(336,32439284318227),(338,581897712522198554208329932938),(339,11289668611578937106450),(340,68727597170717),(341,2312442301262406305528384630046738),(342,1117014214227197982),(343,2535588436399407120580972234022984),(345,102816485367922),(346,72543592777034791599390752),(348,1085496717980836020),(349,102816350888050),(350,3689565013364829323295),(351,819754100241612915),(352,76170997447705630625464474),(353,9298275972385373749304),(354,9298240006267967348906),(355,9150301219222755262584),(357,32438814507037),(360,14026743900),(361,14228750536),(362,139103053766856),(363,5302231072),(364,123315045737114001754816537),(365,136349106503713),(366,8043708243432174190624),(367,30225322453890798033584146),(369,76171514199766512648708300),(373,9335174027361318961352),(374,9335137998014544208072),(375,2028379626274215711275603865174050),(380,842273747042099354),(388,121510733349021),(389,2535548812342703943442091443748889),(391,25841274978329),(393,3689560502618242146321),(394,74962256073004392680521758),(395,37783175028475312430604314),(396,136903761952921),(401,2039922),(402,2535600816102141893555396209295392),(406,9297676959546045972506),(407,1139543210299138205),(421,30226503176133498972160018),(422,562982392705753130),(423,10604134430),(425,37782621630646255477915682),(426,9298276008123998036026),(427,2028389531003566467373077434023942),(430,2515266397298923014271456770277404),(436,42041866001037801945483163873768792096),(438,986403230916870298),(439,139104395567159),(450,20771337617172811610081555607171170331),(451,2454456322104057659217396761985058),(452,9335043393282626437235),(453,76171182131347190535807111),(454,34758831188952601950822447),(456,58830449418317),(460,98968060395688),(461,1139547609620979900),(462,9335038901779036323954),(466,1468216364308684806),(467,134702188298408),(468,626472622134709627167352127603),(469,8560329705973458714759),(470,8892371099300566261929),(471,544998782736457750),(473,4243201546949619204128),(479,9150436340954732814368),(480,76171219020335034714685615),(481,1139531116342476954),(482,1117024662808395808),(483,9297807599673260343328),(484,132505379938511),(485,121510599155912),(486,8892123369431062618246),(487,68724778967072),(488,810744701695393960),(489,102814740168737),(490,842273747646120104),(492,8892393607402762928297),(494,102265050841121),(495,8633913992795529773191),(496,4612203991214515150879),(497,8670987630975357657242),(498,1139531114798620787),(499,76171477040503308541190170),(500,5132063720829809807805935500107891),(501,132506923425997),(505,9150666026737302192160),(509,16443531378),(510,98967590625448),(511,1121528814138679501),(512,32989308665867),(515,136351656902713),(518,100066162573343),(520,76473745654671269923790993),(521,1121498023584948377),(522,9335115471219240435867),(523,131953543487632),(524,9150517408498885935224),(525,132505379938449),(528,481935193277063238),(530,1117005967889399840),(533,83566574968855),(535,265738769448304671),(537,9335137998014544150709),(538,277331515939561726011110653986),(539,247603725516224686323537100806),(540,100067303481398),(543,65893357062023359596052636),(547,9335137998013873062076),(549,102265185058849),(551,63228026224662),(552,1085497266461343889),(553,6862900427386754883622),(556,9335169526510470668403),(558,8080516178031825715357),(562,12470512453669106647110),(563,6973711529761297465501),(565,76171477274726777544851488),(566,119860996235379),(567,116562393710707),(569,842269348189184030),(570,98967926169768),(573,4243016879570600337430),(574,1058448728716075162),(580,1117012564824948768),(583,36271648805546060654411810),(584,9335137998014544224463),(585,9335174030111171772494),(591,517963989624741919),(601,62127574745120),(603,100059182383134),(605,5030616993863477924013934616231963),(606,72844680538322124993282214),(607,9187564032779678744752),(608,819754099772031030),(610,1499250),(611,139104664068210),(612,1099002567986659442),(613,1085495068377948360),(614,129208120270962),(616,63228026224710),(617,1085466478256726191),(620,9335137998015014060238),(624,37480722140563735369343010),(628,7181254691),(630,7600882812768327278739),(636,1135026963334512728),(638,824246153520504977),(639,1139477232084254752),(641,74962256181103973447884832),(642,1085495067505189033),(643,1085494517749325969),(644,623996740801431490887775551520),(647,297139764534730248952391942176),(649,842271545871089778),(650,75264635254997320633229446),(655,23757406307),(656,15705333875),(657,124808731189362),(658,15705358563),(659,1859767),(660,1103502317779632242),(665,1117005962654892064),(666,76471457997162163891142791),(668,19109640261642872821061423401869131782),(670,138548129792033),(671,10604134433),(673,13892722734),(677,1621357445551554600),(678,563016481593196603),(679,8892366574258851537069),(684,15235178610),(685,9335156015710917484658),(688,247613398103517349159771635746),(689,8670987648569691291822),(691,9150566908506528997398),(692,1837530227665338408),(698,129758143275051),(699,1062978719843696715),(703,132503030603822),(704,4169414546461900931103),(705,1053968771272278095),(706,128648968003619),(707,14161436786),(708,277331515939561726010775109666),(709,50033684906013),(710,842266592565116960),(712,9298212975323011743868),(713,623996741834705890033129160819),(714,1058470171944525939),(715,1139539913509036205),(718,136354878374003),(719,2454458797984136229975747537002530),(720,126454440656918),(721,8486484158688436879385),(722,76171477202653785847382046),(724,16443138162),(726,1121528812326428718),(727,1058470170803527726),(731,284758249259471808259711942678),(734,1382809556954823307669671134374891360555909152),(739,716157562769244193),(740,136349911810081),(741,1139543211641364653),(742,16644882521),(743,15436898419),(747,1117024664418902048),(748,132503030833198),(749,9335169523761758765171),(750,1139540462795399282),(751,70730278001253119375802483),(752,76166791265756414554144799),(753,986399381619105906),(754,74962256073004388922425374),(761,33853797130285256305639458),(762,13724936101522781667380),(763,126456052301856),(764,1080990368231260192),(765,6899902034917157068915),(766,76171477058551791911370810),(767,130306826412147),(770,6936818041062712983666),(771,9335169523209788039283),(772,9335169526508390031475),(773,594277109557407124334550712351),(774,69521277926226253545324576),(775,579421831557904821953730363423),(778,626472622171535567917967384691),(779,120409073737843),(790,70729060313450380912541810),(792,1058448720527736864),(795,385059),(798,626468388938715869480406302854),(801,9298276019114752237646),(802,9335137998013403193519),(807,1117024662809133110),(808,9150666037732686905376),(814,579421832443605242667394654234),(815,1080990368231719000),(816,563016481592983602),(817,14026743840),(818,14315123789751604543522),(819,72845455040332552542314528),(820,20106906190681578869338086806879748128),(821,66524144877599),(822,15089887040847405711394),(823,66528037044241),(824,8892141388778314014750),(825,842273747041992818),(826,2028471244718340748745637368234018),(827,7584129072),(829,3186967),(831,14499591230488700059682),(832,563012083009732650),(833,14794739135668052885538),(834,544998780790300703),(835,3187043),(836,720663361889706131),(837,3186983),(839,3186987),(840,1117012564825276509),(841,824246703410593939),(842,3186995),(843,70730241049186286936604787),(844,68727262109756),(845,80273610948709),(846,467997858884264306003884032134),(848,100066162573335),(852,3318099),(857,6936818046562150465651),(858,126453636219014),(860,1085496717980950733),(861,6936818044912748806259),(862,1080944184179867760),(863,8194393096125310387352883786219554),(869,4612231017211802509404),(876,1116972981198831736),(877,1053922586415644778),(879,136354878382214),(882,32439351377949),(883,9335137988668561154249),(897,1103481976277581939),(898,8634062628074497925234),(899,62128313147424),(904,846779545692455026),(908,70730204155700336459497498),(912,71031291804385585078034547),(914,76473450479739545070755922),(925,6899902032168378056819),(941,68312389427989571186147442),(947,819735405792378934),(949,837749804301860922),(951,927821796849270862),(954,11878760480),(956,8633923006042299809964),(958,9298001285247925452954),(960,1053958323832209555),(961,9334894774494520754291),(962,1035948324778795213),(964,71032730817082908377956486),(970,76171477202680176610246688),(976,986399379404505203),(977,1139531664151781490),(978,1058448728715944075),(979,6862873409089941487648),(989,9003069574291767058546),(999,1035947768848212018),(1003,4612167936026800947247),(1004,14630674533),(1012,71031291772857637833588850),(1015,950359589014364275),(1020,626472622134709627167687671923),(1034,842261101920067731),(1041,70729761325728686972256298),(1044,136354072313945),(1047,1040451366730063895),(1050,297139765567648832940522438690),(1052,62127709175878),(1055,544961395582771217),(1057,842260551895662682),(1059,68727597342752),(1060,62126165450784),(1061,1080983767806247005),(1063,1116979574375448606),(1064,50031738748959),(1066,58827831902255),(1067,8120827936),(1070,66524144877606),(1071,68723436617776),(1072,1058466873409265803),(1073,68723436617760),(1075,1139543212648366288),(1076,1139543212648317130),(1077,1139513522008596634),(1080,4243233054552609906714),(1081,1134987379708313724),(1082,6862904954082770862138),(1083,1139531116141191322),(1086,136351656386614),(1087,1058448728581857446),(1088,16107626608),(1090,614088989394430290376474165304),(1091,138550948626493),(1092,68722698223645),(1093,126456320720957),(1095,1135035759427665981),(1101,129206173802669),(1102,481918149437284378),(1103,30789479956497),(1105,986375740105891990),(1106,8634062630277010899082),(1108,833263249520951440),(1109,119856431841313),(1110,10604380193),(1111,1135037413930401964),(1112,102816753819802),(1113,8633918497494601515146),(1117,544998782736703544),(1118,837712415536955408),(1119,9298275992726473170974),(1120,58827831894054),(1122,9298145413631751454874),(1123,136349642858551),(1125,132506990485703),(1126,990912328639144095),(1128,563016481593065532),(1129,1117005969499996217),(1132,129207784136843),(1133,8892393606303452627088),(1134,15772434571),(1135,66524144861216),(1136,1139543212648317098),(1137,139104597278781),(1139,1139544862318485724),(1141,2040035),(1143,8634062628074900676755),(1145,990912328639144083),(1146,517946946456313882),(1151,986391134678106271),(1152,76473192009122789901680778),(1153,131955220938833),(1154,3154460689),(1156,14315123789751940145186),(1157,1058466323049865370),(1159,131951059410991),(1162,563012083009585200),(1164,544997682687893536),(1165,9150670557827942711496),(1169,1139539913039519898),(1170,1058466322915647686),(1171,16644776141),(1172,120410617782426),(1173,563016481593032760),(1174,68725584314442),(1176,68723235094557),(1177,986391685037965471),(1180,7583948874),(1183,8892267458776856264729),(1185,990912328840241299),(1186,1139540460647653546),(1188,1139539913509298381),(1189,62129655578703),(1190,132506990739537),(1191,66525755678752),(1192,14831779872),(1193,842260002139848737),(1197,68725584363552),(1198,87421510402081),(1199,66524144877593),(1201,114363102478471),(1202,14905419600110645796898),(1203,986403780672577695),(1204,102816485294234),(1205,1035942277397692616),(1206,62129655373871),(1207,68726725247035),(1208,30238717501466),(1211,62128581705807),(1213,986403780672577675),(1214,30790016974879),(1218,76473450488742895968469198),(1220,68725584298016),(1225,1139531114798727325),(1226,136905037275306),(1228,9298244509318241714379),(1230,9335151511563212128460),(1231,1139513522008613021),(1233,15089999657227509891106),(1234,128654538801323),(1240,1049465718582927530),(1245,12683968544),(1246,1139544860908806301),(1247,9298240006267967611082),(1249,5503377433),(1251,68727597654096),(1252,12684034080),(1254,1135026963334766624),(1255,1058449279075868826),(1257,33853797089752859659304994),(1258,4381495706021261461097490666356870),(1260,87971601793047),(1262,120960977551387),(1265,68723436552224),(1268,481935743771099215),(1280,1085494517279621265),(1281,1139547061341741273),(1284,13893034119),(1286,130305953980587),(1288,4612231004563861405727),(1290,76473192009125538680750227),(1291,9298244509318174605513),(1294,120411087610010),(1295,62128581632032),(1298,1139544862318362829),(1299,5903665253400881897533),(1305,1139547609687875765),(1307,6899902026121131114550),(1309,8670987648019868237962),(1310,129758144053347),(1312,8892123343588780605472),(1314,130306826453197),(1316,563012083009781839),(1321,8670987639222433071242),(1325,1468221862537969736),(1326,121510666248348),(1327,15089945614031377539106),(1329,3691249695),(1330,1049465169229701254),(1333,1040428282691272873),(1339,103366643761299),(1343,86871888756769),(1348,9150670557827942441133),(1351,98416425255046),(1354,534845713499540787448108941448),(1355,32438814482449),(1356,517946396499173414),(1357,8855364996969582411823),(1359,562982392168710161),(1360,1139531115805270173),(1361,9335137990317962666160),(1362,11476009007),(1364,981863889644167215),(1365,9298140864396552585266),(1366,1053963823470960778),(1367,1035947771666325536),(1370,131951999451169),(1371,62128313196576),(1374,1085496717980688557),(1375,68723436568618),(1378,986376289995923603),(1380,63228093358106),(1381,1058449279075737739),(1382,846779546095444138),(1387,9298244509318241452204),(1388,986399381686542483),(1389,102816753819818),(1390,101716571013289),(1391,9335169526511208620205),(1392,138553096110173),(1393,1116978479696125980),(1394,9298140900133566382112),(1395,9335137998015349260457),(1398,986391685037899935),(1399,9335151511563211866284),(1401,71032730812578761746538634),(1403,8855491084563197567006),(1405,126453501272111),(1409,8892141388779454971934),(1413,1139547610761617589),(1414,16711401502),(1417,1139544862318485692),(1418,517946396431818774),(1419,8634058098081557733406),(1420,481935743771074586),(1425,1135026963468754974),(1426,15053101674829869383732),(1428,3691380761),(1430,16644243545),(1431,1139531664017686696),(1432,8117414156033902870561),(1434,8597218666330316988586),(1435,100615917871134),(1436,9298280541963685331113),(1438,36271648783040158756298792),(1439,1080977172481056822),(1442,3959816221),(1448,986372986695319574),(1449,1135020365459718218),(1450,927827294809628700),(1451,8634062628076712550547),(1452,623996742093032377854448730280),(1454,1139535512979595432),(1456,824246703410593945),(1457,9298240006267967209642),(1460,76171477202646089265987600),(1461,8043492070650799120522),(1462,927828395059970182),(1463,124806650757288),(1466,9150404784419448447030),(1468,1058466323049701515),(1471,13892640814),(1472,55315034689386229911437448),(1473,16711598134),(1475,8080516174183870578843),(1476,517946396499173398),(1477,8375664084311025746090),(1478,1139513522210095258),(1481,846779546028318867),(1484,8633913996085943459883),(1485,8043483057952845250653),(1487,111607678853162),(1488,130305751867434),(1489,1085495067438088337),(1492,62126433886240),(1493,1053968760601706543),(1496,9335110967618539217053),(1497,846779545021571229),(1506,720663362091032723),(1507,1058466873409659027),(1510,1058466322915647623),(1512,563012083009536042),(1515,1085496717511073962),(1517,481918149437308975),(1518,9298240006262598221958),(1520,112434676557185976996626482),(1522,9187577559522083152025),(1524,563012079788089376),(1526,544965794837422121),(1528,62128581246993),(1529,20605468108576883489900163417705349154),(1532,1139543212648169648),(1533,15436218401),(1535,8633913992795529773222),(1536,8080525187430506422427),(1537,1085497268072161425),(1538,139104597016669),(1539,112434676561689027270869044),(1541,1116992773615460380),(1543,9298140897929844932640),(1544,1135043460169924701),(1546,544965794635972625),(1547,9298276019117369720864),(1548,1085494517682217105),(1550,66523205206033),(1552,1135020366264647741),(1554,126453501534287),(1556,136355548889177),(1557,1117024655157493777),(1558,8120926240),(1559,8855279415932480438384),(1561,9335174029561348718773),(1566,1116992772810154000),(1567,9150404794860983148576),(1568,66524480462880),(1572,995410430440046736),(1573,1135039057962598461),(1575,50033081294880),(1576,562999986502238225),(1578,9150404802557564420126),(1580,274752016084230171),(1582,9335137998015013806255),(1589,544997681010171936),(1592,10470162465),(1593,63228025741338),(1594,842260551895662620),(1595,8121024567),(1600,1139540462795194525),(1603,517967839324758071),(1605,9298244509318241558704),(1606,1116992773749678110),(1608,8121122872),(1609,9150639005135377129515),(1615,10604445729),(1616,9150512885655724064800),(1617,1116994972370542650),(1618,1135043455740772441),(1619,9298086840442343325728),(1620,824246153520562329),(1621,9298244509318174343337),(1622,86871620321313),(1623,15436283993),(1625,4612231017211802509341),(1627,819742001720664094),(1628,9298086840444423700512),(1631,5302206481),(1632,33853797089752859659329570),(1633,824252750724522122),(1634,76170960693846110863327258),(1636,981870490338172944),(1640,1116992773347541015),(1641,9298194907592080949304),(1642,1035947768780881942),(1645,842273747645841542),(1648,119857371365409),(1650,136351924822074),(1651,1117012562409136157),(1652,1139513520800653469),(1654,50582836740113),(1656,62125561430054),(1657,96217938935841),(1658,102264782405665),(1660,1080983771161509969),(1661,1139543212648112304),(1662,842260551761551505),(1664,6936818045460759527558),(1665,1080977170870444062),(1666,10604478497),(1667,113260301500449),(1668,1139531116342124698),(1669,15436333089),(1672,62126433959983),(1674,10470228001),(1678,9150427321111833264248),(1680,6899875013319594303622),(1684,1085468127255675049),(1685,76473450479738993235148974),(1687,1022419930287661190),(1689,842269349062525062),(1691,136350046027809),(1693,76473708761182573486997692),(1695,8486322025807343861928),(1696,716158662750683281),(1697,842260552030011537),(1709,1116994974383554617),(1710,63228026109978),(1711,10604183582),(1712,132503030800430),(1713,70730204155713530599227418),(1716,792727003308638254),(1717,59927343505434),(1722,1053969871657287846),(1723,62126433763345),(1724,1117024661197946937),(1727,6715317467600172531738),(1728,9298212941231439978587),(1729,8043600158138682769478),(1733,517946396431958042),(1734,1085494515534741673),(1738,8634062628076712738963),(1744,702640715096104976),(1745,1062978719843836079),(1748,563016477834666016),(1750,1135026966689980494),(1751,126456052301847),(1752,1035927980054610002),(1753,1080966170586767418),(1755,1035927980457263186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba095c0271039 0x7dc03288511552 0x9c095803700ee 0x9c3da822f010e) (w 0xc1406a80568317 0x15e117818b0256 0x7dc18980650de9 0x200c3bd803700ee)) (q (w 0xe3c1d240658f6e 0x1ab422d84f70932 0x95412184d50d6e 0x13742618101020e) (w 0x100c0cf80d302da 0x13a442b84a7185a 0x196032841d0c76 0x258c05680370ecd))) (q (q (w 0x215c616843109ba 0x1a1400a806507ae 0x8bc02b812b004e 0x3aa02bc087014a) (w 0x1963e187690f8a 0x182c55b876d0105 0x1f6442b84a719f2 0x21e0138057103a)) (q (w 0x1832052c8510ff5 0x29420e87d9094e 0x1960328087004e 0x21e01385d70fcd) (w 0x9c02b85d70fc5 0xa601480cc814b 0x33601b86631799 0xa4337806b0de5)))) (q (q (q (w 0x20742e780a50ac6 0xa6013805700ca 0x8bc40c82791755 0x9c06e807703ee) (w 0xc14635808080cb 0x1ddc3da82a311be 0x9c035c8190ffe 0x29403283f3103a)) (q (w 0xa601380570052 0x19b202bc4350c8d 0x191c12183111ad6 0x1441a48863108e) (w 0x1ffc3bb881f0bd2 0x10d2028c0370026 0x1924323831109e2 0xd2443189e3108e))) (q (q (w 0x1443b687ed0c86 0x1462d3855d103a 0x2afc0b780cb1211 0x278c15180ef05fe) (w 0x1e1c41987bd10c6 0xc4421a4065901e 0x218c42386470eca 0x17a46d483cf0692)) (q (w 0x3fc032828b103e 0xa42d3822f00a2 0xc5a028c0270aba 0x20cc3fd8c110232) (w 0x1dc26e803c80cb 0xfbc2b7857b12de 0x20cc1a480650ac6 0x12c415740658fa2))))) (q (q (q (q (w 0x138c4c4895b095a 0x1ff440985e080ef 0x9143b885888103 0x191c34c831109e2) (w 0x278c43188471422 0x20604085e90692 0xd0c06882550cc9 0x16dc1968c1d04fa)) (q (w 0x1e2c3df82111882 0x15ec105854d1026 0x96c2b785790516 0x2042b183ef019a) (w 0x15742e780650f92 0x1442d38029004e 0xd2434c87f280a3 0x196013881d0bd2))) (q (q (w 0x191c2d585d70a65 0xdc1c5808713c6 0x20742f483490b9e 0x9c3e4881f00ca) (w 0x2074035802900a2 0x14602880270f92 0x1960138029103d 0x13c4186831100ad)) (q (w 0xd244f18a1106fa 0x2a245ff40578ef6 0x6ac21b40818096 0x22745ed81150222) (w 0x91402b808103ee 0xc44323857b0a5e 0x278c1be8271061a 0xd242d380370026)))) (q (q (q (w 0xdf418287b480af 0x4ac2f480570692 0x9c02887c900ca 0x20843bd832480af) (w 0x194084881880cb 0x20742f488470c8e 0xd244f1886303e2 0x9c3e48057103e)) (q (w 0x51a014c0510052 0x4643f94051876a 0x1ed202bc027045e 0x129c5a880d5098a) (w 0xa402b8101103a 0xa42624057804e 0x248c67d839c8053 0x5ac0b38dae80cb))) (q (q (w 0x21e4b8864e8103 0x9c01480570101 0x15e14881f68053 0x191a031c06303ed) (w 0xa2040c5310a5e 0x2963088029830a 0xe02065c6370579 0x26243e940cd8506)) (q (w 0x36cc3e040d18f86 0x33618080cc81d7 0x16207fc6130051 0x34ac47082330492) (w 0x222c1cd814e820f 0x10445fc41118682 0x298c3da41158b1e 0x209a052c0ff014a)))))) (q (q (q (q (q (w 0x207a07fc80301de 0x143c1bf412b957e 0x26745228654829f 0x17442ea85e708b6) (w 0x1dec340878a8317 0x33e20f8c1a9035a 0x67a108c51b12b6 0x2154090419f894e)) (q (w 0x8be2588706842f 0x1da119c2131b15 0x232c49240778bd2 0x8de24882ed0b1e) (w 0x1e82075c0eb01a1 0x4e6005813907ea 0x70a121cd03109d 0x36b460884a70422))) (q (q (w 0x9c413041c3878a 0x916681851a8423 0x1bac3e08ca30325 0x64c39642498e16) (w 0x64e37f86e115c6 0x64c65284f51941 0x1cc5ee41939972 0x15da12ac06d158a)) (q (w 0x75c0fb42838af6 0x8b611681f683af 0x7da0efc1df03ed 0x7640fb41e383c6) (w 0x1ce03981f683b3 0x7da03ec25b00f9 0x96c11a426f84de 0xa3e12d8296846b)))) (q (q (q (w 0x7da115c22b03ed 0x9a40fb426d84da 0x76e0ed81f684d3 0x7da146c28d03ed) (w 0x96c454426784ce 0x1b603681f68523 0x7da14bc25b0f01 0x96c52942af9362)) (q (w 0xb9643f81f685c3 0x2402176c5fb03ed 0x29ac0fb42f784b6 0xc6e56f81f6862f) (w 0x7da192cacd03ed 0x2b740fb43279606 0xd4657981f6865b 0x7da1b5c3d103ed))) (q (q (w 0x2ec40fb438387be 0xe965c981f68737 0x7da1d8cb8b03ed 0x96c2b143b5970e) (w 0xf4669481f6878b 0x18f2038c07103ed 0x96c08343df84b6 0xfc612d869c820f)) (q (w 0x22ca1f9cd2103ed 0x96c316440984b6 0x10be59a81f68817 0x7da21ac25b1349) (w 0x273c0fb41e983d2 0x110e23e81f6886f 0x28521f1c3e303ed 0x119c0fb447984b6))))) (q (q (q (q (w 0x11f612d877888cf 0x7da21cc43903ed 0x165c0fb44819b46 0x122e62e81f68907) (w 0x7da1d6c3ad03ed 0xf040fb44919a7e 0x125e32281f68783 0x7da24ec25b1b29)) (q (w 0x30040fb44ad9b1a 0x12c625e81f6895f 0x7da02ac05503ed 0x96c01844b589a6) (w 0x23604681f68063 0x102059c0b303ed 0x1fa40fb404184b6 0x94612881f6897b))) (q (q (w 0x7da160c2c103ed 0x31c0fb40bb8176 0x106620c81f6818f 0x7da112c22503ed) (w 0x34cc0fb404b8096 0x139e2a781f689a7 0x7da152c2a503ed 0x5cc0fb44e98c0a)) (q (w 0x7be0f781f682e7 0x7da278ccf303ed 0x11cc0fb44f597fe 0x6be0d781f688e7) (w 0x7da276c25b09d9 0x1e40fb44f78a0a 0xda612d836880f3 0xfa2107c25b041d)))) (q (q (q (w 0x9540fb425b84b6 0x2b1403086b483ef 0x404119425580b6 0x30c06781750182) (w 0x5dc07481748467 0x147464384cc81d3 0x141608e81b687d3 0x1672287c0290ea9)) (q (w 0x19c37d453785ce 0x143a2a6c381050a 0x11dc52d454f826a 0x19fc36986ab0bea) (w 0x1ddc1a283430d06 0x129c2a385491a22 0x1d435e45638a5a 0x18ac3148563005e))) (q (q (w 0x18ec2b7c4a7083a 0x143c2a7806f060a 0x153e40e87c90a6e 0x129c2bbc0670cbd) (w 0x153e40e850f0a9e 0x25b44bb847f0525 0x151c6888563068a 0x18ac3148819094e)) (q (w 0xa4e25383050f92 0x157429b854f0c76 0x2f14278447f903a 0x6540f6806718e2) (w 0x1374168453782ee 0x179c2a288e710ce 0xb4625386290c56 0x11fe40e847f060a))))))) (q (q (q (q (q (q (w 0xdf42a7c349103d 0x11fc18287c90b13 0xd2468888188b2f 0x129c669856f0b57) (w 0x1f2409a806f060a 0x3022b7c50f08fe 0x16ac14945b781ae 0x15742538cd30aee)) (q (w 0x143c3e4847f060a 0x1192149c81d0ade 0xedc1dd86a9138e 0x9cc3bb89d312ca) (w 0xdec29685ef0be2 0x129c315892b0c52 0x1f241dbc349060a 0x14dc2d3847f103e))) (q (q (w 0x207428782930b2e 0xeee53187488527 0x1d52232ca630ea9 0x4d423fcd0b014a) (w 0xa1408780788adf 0x28ea03cc3811712 0x664451817502c2 0x43c06d86b4821f)) (q (w 0x8741bf410f80e6 0x60a07ec7df01fa 0x3cc3bb8161843a 0x18742ae810f01fa) (w 0xc8c03c88eb00da 0xc8c03c83030e26 0x15bc14987c91032 0x19c638407988fe)))) (q (q (q (w 0x33d207ec10f01e7 0x3f40f6842b162a 0xc8c475806d0ade 0x1e603c829308fe) (w 0xa8c1a2877717e5 0x33442482c90f92 0x14ac2e840fd9752 0x1ffc07e410f8a62)) (q (w 0x5f2215c63b0c3a 0x10ac40c447f81ae 0xa4c03c855d0646 0xd0c0e78bf28857) (w 0x1ddc15183451532 0x2fca295cd110f92 0xc0417f8329041a 0x1ffc151852b06ea))) (q (q (w 0x15743e4852b8eee 0x206431d82930c3a 0xa4a03cc42b00f2 0x1e4191442b8646) (w 0x19c37540798526 0x15de1c082850a63 0x1ca22cbc0a50e91 0x3ac05a81f70332)) (q (w 0xc0c38581350f82 0x1f4c3e685970aee 0x26fc01e40eb80f2 0x207a0fbc3ef0716) (w 0x15741c5c10f01de 0x3ae07582a300f2 0x43c30e8be901f9 0x3ac3e488190546))))) (q (q (q (q (w 0xa0a075c2930aba 0x2afc496896f0416 0x118408d81191646 0x46615181a119c2) (w 0x95c4b784dd1661 0x4042b882c50af6 0xd2455f88f50416 0x1e422582a30342)) (q (w 0x14c208dc0eb0b9e 0x19c29e4257832e 0x14c606d84f08507 0xd2447a810102ea) (w 0x5dc0ca81ed0506 0x5d42988048832b 0x65412b428380ce 0x65607580790236))) (q (q (w 0x2572295c52b1059 0x118c14045318186 0x19b4332817d0d82 0xc0417f81d10503) (w 0x40429882f105ea 0x23d420081a9041a 0x43c2958349157e 0x65408d87c90546)) (q (w 0xa4c30e855d01d6 0x3bc572407980f2 0x1d7a075c2a3021e 0x1e4215411b94c6) (w 0x6562bd857480f3 0x14ae20e89490925 0x107435c84930235 0x14ac2ae80eb01de)))) (q (q (q (w 0xa8c08780790b9e 0xf14557453d8526 0xeee2e783bb0a7a 0x118456484a30709) (w 0x344271895b0772 0x1f4c09a83c50f86 0x14ac20e855d0f8a 0xeec14980790b9e)) (q (w 0xbd404c847e81a3 0x10040d4825d0cca 0x9cc13a82ff11ea 0x278c4318349157e) (w 0xa8c0878135103e 0x173c29583bb01a2 0x346215829300f2 0xe162a181351159))) (q (q (w 0x173c08cc1190895 0x10740cb88bc8777 0x11fe03488aa8857 0x2afc496819512dd) (w 0x11fc27184610546 0xeec0b3842b103e 0xe142e7852b078a 0xc8c149807901a2)) (q (w 0x180458940d18526 0xca46b084750682 0x2384175820b19f6 0x46a0cac6b90b1e) (w 0x1574087819501de 0xa4c2cb82a30b9e 0x165a08dcd0b00f2 0x46c26c855d01d6)))))) (q (q (q (q (q (w 0x46406880790b9e 0x34403c811b09b2 0x6541c540eb8b9e 0x1f2415185cf0aba) (w 0xe2a08cc0790526 0x2f1435a411b8546 0x1f220cac19900e6 0x157408c84d90236)) (q (w 0x14dc03c85cf01a2 0x3ae149832301d6 0x259415085b705e9 0xbfc0d4821304ba) (w 0x207c4318abf13c6 0x41c3e482a3021e 0x46607580790b9e 0x144408dc4230fc5))) (q (q (w 0x82c2b8857b12de 0xb841eb881f157e 0x1f241518d0b0272 0x34407585cf020e) (w 0x1fca068c11900f2 0xc0417f81d10a0a 0x4042988b8905ea 0xd240d4820d11ea)) (q (w 0x1f24151881f157e 0x46406883bb0fb2 0x1e407585cf020e 0x179203cc2930646) (w 0x4d4068c75d094e 0x3ae1738079001a 0x1e1c41581610a99 0x3442ae853310ae)))) (q (q (q (w 0x3ac32882a3021e 0x240c03c800d05ce 0xb9c068806701d6 0xbba075c079001a) (w 0xd141a181eb034e 0x43c1be83811532 0x1e1c2de41198546 0xc1418082ff043a)) (q (w 0xa8c08780ef0232 0x586064871a81df 0x5fc33f83450801 0x17b422981d30d1a) (w 0x18a406b80cf0a92 0x129c15182f10c56 0xb9c3ae8cb702ff 0x1d443a087490eb2))) (q (q (w 0x13c20e9c079001a 0x14c40f5c0670b8e 0x84e151830505e2 0x95c109806705b5) (w 0x1d7a075c0eb03a6 0x74e25382d11256 0x34173875d196e 0x862109c0eb00f2)) (q (w 0x1f4c2f482e71ab6 0x3ac10cc7d10292 0x1cc5e2887281d7 0x1b6210ec19900da) (w 0x1b403982c70d12 0x3bc07542938332 0x3ae10985370aba 0xa8c17880cf05bd))))) (q (q (q (q (w 0x1d243a0875104f2 0xb9c3ae8cb70eb2 0x1f4463587cc81df 0x13fc416421381d6) (w 0xc146358c2910c6 0xbae10980eb0543 0x2ea418082ff0471 0x203c415884917d2)) (q (w 0x3ac2ae82eb0f0e 0x982109c2130546 0xb3c2a4835d0476 0x63c1bd86290c56) (w 0x1f3467282791256 0x84c07587690f8a 0xddc16f4239860a 0x69c4ae81010656))) (q (q (w 0x30c0678a99021e 0x8e411dc2a305e2 0x1e400680eb01de 0x217a11cc3050426) (w 0x175216fc349071a 0x74428f80c108c6 0x6dc33282f50d0e 0x1004080820d0a62)) (q (w 0xc0417f832b0652 0x203c151823b06ea 0x84c11c87d10f0e 0x1e4006855d01de) (w 0x19a416140ef81d6 0x36a4139878b0392 0x3ac18288df0292 0x2fca109c2190b4e)))) (q (q (q (w 0x2d1418082ff04e6 0x18ec1b4873d0dca 0x1e1c151810f0aba 0x147c06b85388473) (w 0x19b417a86c10132 0x9cc13a82ff04ba 0xf9c4f18863157e 0x84c3c382391066)) (q (w 0xb9c10c82a3021e 0x3bc07580790aba 0x339416885fc8427 0xbd210cc7d11ab6) (w 0x1afa11cc0d703a2 0x47c0a285c917da 0x8e400180c10cfa 0xca420081a9041a))) (q (q (w 0x179c58983410656 0x17541f485d108c6 0x1474151855d021e 0x84c10c80eb020e) (w 0xb9c03c800d01de 0xc1411d81d28007 0x10041068280823f 0xd2455f830105fe)) (q (w 0x1d743c388330476 0x157411c810f023e 0xb9c10c80030546 0x3bc0758079001a) (w 0xb7c3af40038426 0xc0ae400d8476 0x9e42d8400380f2 0x3be12b844a81d7)))))))) (q (q (q (q (q (q (q (w 0xe03c86110005 0x62a03ccd0b08c9 0x1ac40e411f8546 0x74e3e4818b85ce) (w 0x2f8424a82cd1711 0xe441dc810d0daa 0x11dc26e85190a2e 0x43c2ea85d1023e)) (q (w 0x47e30e863b0546 0x1c4c379819d04a9 0x1f8c0c18303050a 0x47c0d688190232) (w 0xc0e988170c3a 0x47e03c87c9026a 0x313c21084df00a1 0xbfc21d8a1f14be))) (q (q (w 0x17e43f181830fe6 0xa8c08787770232 0x62c40c88170c3a 0x1e40018135023e) (w 0x9fc24740518f92 0x207c0c182ff1492 0x7c408c85f90fc6 0x62c40c861d01fe)) (q (w 0xc0288079026a 0x23bc27840518f92 0x160a08fc17701ff 0x47c3f180671206) (w 0xc03c8051026a 0x310425d88f480a3 0x208203cc2a30006 0x1f24151810f01fa)))) (q (q (q (w 0x1444108c6b00a2 0x32043f940fd8006 0x6dc0e8857b023a 0x21240668cf1106a) (w 0x2064035888b04f2 0x7941a08343068a 0x3f410a887117b6 0xb9c3e482a3021e)) (q (w 0x205a035c63b00a2 0x14c46d740cd8006 0x854438847b0202 0xb9c03587c9019a) (w 0x854095406b80a2 0x1f2440b80cd8546 0xc028806b01fb 0x356c2bb874880a3))) (q (q (w 0x1f3402882e7004e 0x1ac308805080d7 0xd1c149873c80d7 0x9c03c88c7191a) (w 0x46608c830505ce 0x1ae028806b0c22 0x32343a0817f0eb1 0x14417380271a6e)) (q (w 0x1ac07782a3021e 0x1ac29b80510c22 0x1ae0d481e4804f 0x1f3442486111ab5) (w 0x4ae1ac8834823f 0x9c02882e7023d 0x208413c808a823f 0x5fe13c88548117))))) (q (q (q (q (w 0x22c0bf82a11055 0x9c028861105ce 0x11ba045c11f0006 0x34240af8487016e) (w 0x27c130411f8a02 0x15242f680d7019e 0x339463b8629075e 0x1f1417387d11ab6)) (q (w 0x57e13c80030f96 0x57a0bfc06110e9 0x9c02887cd0c22 0x9e4001821680a3) (w 0x2f6c1bb8c5882bf 0xa8c0af882110e2 0x22c001802700a2 0x4aa028c323004f))) (q (q (w 0x9e44248ba905fe 0x61c28b408b98d6 0x1114220830106a6 0x9e448a88491752) (w 0x572095c57d18d6 0x20720afc7c9004e 0x1d520c1c8190322 0x60c0c3c0290a6e)) (q (w 0x25dc2bd81808307 0x179c2b1834112da 0x129c18286291a22 0x18ec013881d18ee) (w 0x57440c815f0306 0xe8424c4181804e 0xa7444289d308b6 0xddc1398bdb0536)))) (q (q (q (w 0x1440c0418b8c56 0xb9c0b4858880a3 0x574028815f0006 0x5740c14169804e) (w 0x1f5c40f4181804e 0xedc415418384f2 0x4840af8183105a 0xc028818102d2)) (q (w 0x9c191802702ba 0x68410e873e804f 0x35c0e882f280a3 0x9c46728a4082bf) (w 0x356c3e8802711be 0x3be077816985ce 0x237c13884a71481 0x15fc27a4181804e))) (q (q (w 0x21740e68119115a 0xa43ae8003004e 0x9c1b7850f0546 0x9c427a418381de) (w 0x217446f81a9839a 0xa8c1b7881d0006 0x14dc08c802701de 0x13fa077c18301de)) (q (w 0x198c2e14183894e 0x9c427a838314ca 0x5741b7800311be 0x2074173802701de) (w 0x6020d6c0ef02ba 0x14fa0e9c81d060a 0x3be07781ad0a6e 0xb9c64681810eb9)))))) (q (q (q (q (q (w 0x238c5ed41818052 0x2c5a0d6c7570546 0x227468383d713ba 0x15ec1a08ba30aca) (w 0x1e8c32a86590ce2 0x18a42a285e7035a 0x22b401084a718ee 0xb9c64681811a0a)) (q (w 0x1d5c3a482150eba 0xc014802701de 0x7961828182835b 0x8cc4b241f1903a) (w 0x227c1c08b890336 0xa8c11c8787101e 0x6dc08e87fa8337 0x231c1808199023e))) (q (q (w 0xd0c08082390336 0xa8c4388341068a 0x1f440d6802900f2 0x3bc3c38825101e) (w 0x66e0a2800303ca 0x6de5ed82e91181 0x66e0f8819b02b9 0x1cf41a3807902b9)) (q (w 0x7943e881f10336 0x8ec3e4419b8052 0x84e0348bfa83e3 0x1f8a10bc37710a9) (w 0x6ac182837b0316 0x85c09084a717b6 0x7c43e482130242 0x66c0d680270b4e)))) (q (q (q (w 0x62e18280ef0006 0x5741d7817f13b1 0xf7467281970dd6 0x66c0c58177035a) (w 0x5fc11d815c82ff 0x66c0d683050316 0xdd45ed417f81de 0x5740c5c23b0546)) (q (w 0x4840bf87d1103a 0x6b407780030336 0x1dac43a868881df 0x5fe0cc806d00e6) (w 0x66e07786110f91 0x3bc30e8a631abd 0x2a640d48380835b 0x6a6013836f0006))) (q (q (w 0xbd20cac06d0329 0x19940e6817d01ae 0x9c413e810b09ea 0x222c16588f50802) (w 0x19c37981950e6a 0x43c1b780030e26 0xc0c17f80270546 0x6b43bb81a90602)) (q (w 0x184407783230336 0xe4c1fc40d781de 0x16c0888aa100d2 0x81408e8b0d0fe6) (w 0xd0c12e89651b16 0x69c0e886f30e6a 0x227c372837d0702 0x35c151810f1532))))) (q (q (q (q (w 0xc077819b004e 0x2f6c1b988548217 0xc151810b102e 0x3bc19180d70336) (w 0x14da06bc0ef0c22 0x3bc4be8b0d03e2 0x42e3e482a301ae 0x2f6c088c5371a15)) (q (w 0x1f24151810b06ea 0xc8c06b80030242 0x35e077861101de 0x3be1c984cb1449) (w 0x42e06b82e706a9 0xa4085854f00f1 0x2ce4248410b81ae 0x278c55f82710416))) (q (q (w 0xb9c3e482a3103e 0x42c00180d7004e 0x3f600180d701fa 0x35c3e480cd0222) (w 0x33600180fd0242 0x328c3d386410c51 0x356c620888702fe 0x35c3e982e70fa2)) (q (w 0x42e066832281fb 0xb8a088c0d7103d 0x74a08ec3c90f0a 0x3360c380cd0646) (w 0x33408883b71039 0x42c01385a70f92 0x3f607e8180819b 0x33407e811902b9)))) (q (q (q (w 0x1bf40618d4081fb 0x20cc1828c151712 0x21c41a488870202 0x35c235802900f2) (w 0x60407e82e70006 0x17cc42b407982d2 0x9d433686d7180e 0x1e2c40983450686)) (q (w 0xc146d48c410516 0x35c01385a705ce 0xd240db88628217 0x5a403c810b1066) (w 0xb9c00180d708d6 0x24ac0ae407981fa 0x32343ae875f094e 0x35c01480cd05ce))) (q (q (w 0x97a07ec0790a6e 0xc1c0e7862b03e6 0x4464d185688217 0xb9c25385fd02b9) (w 0x2c9208cc0d7019a 0x9cc660866d071e 0x5a65ed837b053a 0x1b5c2a5838f0be9)) (q (w 0xd141a1866d0d92 0x31dc314810b02d2 0xc143c588130392 0x57c1ab410b842a) (w 0x1b0401dc1cb0076 0x227404081ab0cda 0x2afc1a6827304ea 0x3408587d70692))))))) (q (q (q (q (q (q (w 0x169c1828119042a 0x3f406b80270052 0x3603c80030242 0x9d444e86870075) (w 0x62c484837904e6 0x324c3eb8349069a 0x203c419875d0f0e 0xa4090800d0fa2)) (q (w 0x3f403c800301ae 0x1ed4001c0cd0c22 0x9e0018438801b 0xee00186190e8d) (w 0x186401340798052 0x336001814a8103 0xc3088029096d 0x2dfc36f40d7801a))) (q (q (w 0x35c30c856e81fb 0x42e36f800c81af 0x46664989050df5 0x42e28780750215) (w 0xb6c36c84fd0e79 0x8fa0afc037031e 0x187c07585b5080a 0x1b04367851f0ba2)) (q (w 0xc44130866d0642 0x2ea44248343068a 0xec085416984f2 0x9e4130403b8052) (w 0x60630c810a82ff 0x1ec43b281690f51 0x100c33a41878006 0x30b410683430622)))) (q (q (q (w 0x2ea4424822f1232 0x61c10787af02fe 0x1ec43b287a90aba 0x1ee43de80d70006) (w 0x61e0c0810b0006 0x1d41f789510079 0xc3de84a70076 0x13743928106807b)) (q (w 0x256c28b84610f7e 0x129c06b803d0f5e 0x303a01ec0030f7a 0xf4266820f020e) (w 0x1ef408584a701ae 0x32a201ec1870006 0x186401e4187858e 0x2e842ed403d8216))) (q (q (w 0x543b38943015a 0x1d433387af0f7e 0x1ee426e84310766 0x10740bf8c2d0a36) (w 0x129c01d87b10f52 0x57406b80030f7a 0xc5cc87b70216 0x52c0c0803d01ae)) (q (w 0x2e0a01dc0030216 0x184c01d803d8006 0x184c0a6403b8076 0xec014824281af) (w 0xc05287468053 0xa601480a58c26 0x42e01d80030c9d 0x42c30c807301b9))))) (q (q (q (q (w 0x9c014410b8052 0x1582085c10b0c26 0xb240fa83450966 0x2ea42da84a3094a) (w 0x2cfc13c812f1092 0x1ea43b287b10f72 0x4be01d810b0006 0x1f7c0bf821502d1)) (q (w 0xec3e087eb0eda 0x24643c3814e82d3 0x5a40a7c43b04f2 0x42e09786130216) (w 0x215c48180610435 0xec014812f1056 0xa609786130216 0xa601484c5025d))) (q (q (w 0x334014410b9a16 0x18406e40cd8216 0x42c5fd80288217 0xa40668003029a) (w 0xc014814d0c32 0xc014814d0c26 0x234412989648053 0x3364f188470692)) (q (w 0x143a085c063006d 0x9cc185407980f2 0x1e2097c9e310c6 0xf3c16c40a5814a) (w 0x1e406b80a482d3 0xec60b40798006 0x1e52052c0e11146 0x10f442b40d78076)))) (q (q (q (w 0x20943f286f502ff 0x62e01b86d88303 0x9c0cac0730dbd 0x2b140c5402780f2) (w 0x66e0ce806100b6 0x4ba0cec061006d 0x1fac38d8833061e 0x6743e8880f0f0e)) (q (w 0x173c01481070336 0x41c052812f8076 0x9c00685cf0052 0x2cb449540a580f2) (w 0xa6c00f82fb05fa 0x7e01b866101ce 0x2d4c00f8a9f0df5 0x135c26a83d708b6))) (q (q (w 0x64c650812709ba 0x41c09780a50492 0x3401d85cf0052 0x207200fc079004e) (w 0xc3401240a5833a 0x307448282630a36 0x1bac13b843d113e 0x9601d87c50f82)) (q (w 0x39e37a81f90e6d 0x854097c9050de5 0x3b401240e781ce 0xfe455080e70492) (w 0x29401d8037000a 0x960148459001a 0x79c12481271951 0x49c34b40ed8076)))))) (q (q (q (q (q (w 0x1400380ed01ce 0x29408c8037004a 0x9c006803b003e 0x294006401f80f2) (w 0xb8415c83f6804b 0x48c03e801b1702 0x305c0708ca90332 0x173c014810701ae)) (q (w 0x296012803b001a 0x227413883731481 0xa4654810110aa 0x1c3441f86ec81af) (w 0xb743e48c2501ae 0x4640c084a710ae 0x3400f8025014a 0x7e03c803b004e))) (q (q (w 0x9600f808100f1 0xdfc43e829f0b3d 0x196c2f383410ba2 0x147460182d50caa) (w 0x7c2d381070b1e 0x1eb44a780cd0f7e 0x1d943d880250076 0xa400187bd0f52)) (q (w 0x2060868964804f 0x177c120847106fe 0x100c26e830d0a0e 0x215c61681830862) (w 0x1efc22c801f10fa 0xec3d6894f019a 0x1ea43b287b1004a 0x9c01480030f7a)))) (q (q (q (w 0x17a013c01f0c32 0x2a5c28d8519129e 0x9dc21e82d713c6 0x1ec43d687bd0dd2) (w 0x186401d80030f52 0x9400f84c3004e 0x357404c80d8804b 0xe8c20f893f0cf6)) (q (w 0x13442278431049a 0xa443e8857185a 0xec3d6894f0f62 0xc3d780030f7a) (w 0x1864012807902ce 0x1845fd401f803e 0x96001814d006e 0x9e001814b003d))) (q (q (w 0x940c3806105b5 0x53403c8023004e 0x57a012c003003e 0x1845b0803f004e) (w 0x5dc03c8c711a2a 0x9400f8003029a 0xc309803d0007 0x57400684c50007)) (q (w 0x3618f80038006 0x2cf200fc4cf0711 0x13bc2d981f30c46 0x20e455b8a1f09e6) (w 0x234c605843b1296 0x341400186311af2 0x15ec4c983d707de 0x173c24082510af2))))) (q (q (q (q (w 0xdfa012c003045a 0x12bc09882711a0a 0x8b419b833f0682 0xc1431840278006) (w 0x264c68287b5103a 0x942014c003045a 0x9401380290ab2 0x2dfc0da40258006)) (q (w 0x1c41f785e30b5e 0xa3448140298006 0x220401383d50b66 0x9bc1f7800304e2) (w 0x9442bc84830af6 0x8b42e78481035e 0x942628003004a 0x16bc2e78028804b))) (q (q (w 0x1cea013c00307de 0x14a00fc003003e 0xc00f8a77015e 0xd043ba84ae803f) (w 0x341400f8337067e 0x120412885791326 0xc8c001822d0b9e 0x7e0128613004a)) (q (w 0xcfc17687ef1149 0x5aa012c00312d2 0x342c2fb40299b5e 0xf615880028077) (w 0xa029c2b30005 0xd7c001405f86c2 0x1e6114800280e3 0xa052c2310005)))) (q (q (q (w 0x144c00140cd845a 0x36609f800281af 0xa070c13d0005 0x4ec00140e78262) (w 0x41e09b800281db 0xa08cc3350005 0x4940014123825a 0x49e0998002824b)) (q (w 0xa094c1290005 0xcec001412d866e 0x4ce19e80028263 0xa09bc3390005) (w 0xcfc001413b86ce 0x4fe006821e827b 0xa0a5c00d054d 0x8ac001415f8442))) (q (q (w 0x61e15d800282cf 0xa0c9c2b70005 0x89c001419b8662 0x69e1b28002833b) (w 0xa0d4c3630005 0x205400141ab8666 0x6de4218002835b 0xa0e5c8b10005)) (q (w 0x178c00141cd852e 0x7465198002839f 0xa0e9ca370005 0xb9400141e791e6) (w 0x7ce53b800283e3 0xa0fac97b0005 0xbdc00141f985da 0x8365768002840b))))))))) (q (q (q (q (q (q (q (q (w 0xa107c3250005 0x181c001421386a2 0x85e5858002842b 0xa10ccadb0005) (w 0x2de4001421d87aa 0x88656c8002843f 0xa113c39b0005 0xe940014229971a)) (q (w 0x8b61d880028457 0xd72117c3b50005 0x185c0014231801a 0x8e61f280028467) (w 0xa11dc3df0005 0x33f4001423f87e2 0x90e4a980028483 0xa124cd010005))) (q (q (w 0x31d400142539a3a 0x95e697800284ab 0xa12ec3f30005 0x1df4001425f8b1a) (w 0x9fe617800284fb 0xa140cbb30005 0x102c001428b8812 0xa5e33980028527)) (q (w 0xa14ecd430005 0x1acc001429f887e 0xa8e35d80028543 0xa153c4370005) (w 0x110c00142b18f4a 0xade46680028567 0xa15cc3e30005 0x117400142bb96ae)))) (q (q (q (w 0xb2623c8002858f 0xa165c9450005 0x11f400142cd88ce 0xb6e294800285b3) (w 0xa16fc4810005 0xf0400142e18916 0xb9624b800285c7 0xa175c7110005)) (q (w 0xbe400142ed893a 0xbce390800285df 0xa17acacb0005 0x2d7400142f792ce) (w 0xc06257800285f3 0xa183c4b10005 0x267c001430f8e76 0xc7e2d780028623))) (q (q (w 0xa190cabd0005 0x1d6c00143259266 0xcae3c180028653 0xa02ac0550005) (w 0x1eec00140ab8156 0xcce4de80028663 0xa19ac4bd0005 0xb04001425184a2)) (q (w 0xcde2e580028583 0xa19cc9690005 0x106400140c7818e 0xcf667480028677) (w 0xa19fc8ff0005 0x134c001434387a6 0x24e0498002868b 0xa1a3c4e70005))))) (q (q (q (q (w 0x13a400142a5854a 0x11602280028693 0xa0f7c1ef0005 0x6bc001434d88e6) (w 0xd4666d8002835f 0xa13dc27b0005 0x21ac00143538a6a 0x3600682aa8007)) (q (w 0xaae3dc8d770dd1 0x1f921aac6a102dd 0x2d64138737016a 0x201c41681030e71) (w 0xaa439343578efe 0x20ca154c7bd0f7e 0x1eda1acc82517a2 0x67c06a87bf17a2))) (q (q (w 0x40c393419f86b2 0xd663b287b10f7e 0x1a5a1aeca0901b9 0xd86003835f82ce) (w 0x1fe417d436381ba 0x5ac596824486cb 0x6ac1b280c301c6 0x57c1b181010232)) (q (w 0x2072122c0dd03be 0x329c05a81c91966 0x9141b180e702ca 0x7c1ae84c51102) (w 0x282401b401f8076 0x240c21240b58676 0x7c05a80dd00c6 0x342c01d86130076)))) (q (q (q (w 0x3762e68db6803f 0xfe46b08aa309ad 0x33402f845907fa 0x116c06e416582ce) (w 0xca21aec8a5048b 0x334292859d048a 0x41432689848653 0x41626383fd1ac2)) (q (w 0x13240828063182d 0x39c0d580dd08b6 0xca407081b116fe 0xd1c292859d02ce) (w 0x145a06ec0cd003e 0x2bc0f384dd0b9a 0x2dfc082c0dd068a 0x33408c83608653))) (q (q (w 0x41606e81050652 0x41406b8b7f06b9 0x3340b380dd0232 0xd043ba830081bb) (w 0x252082c12d027a 0x2561b8815902a6 0x25420d84fb0581 0x3c0f3826f03f6)) (q (w 0xce403d80af096a 0x238204ac2a7061e 0x10a427b415985f2 0x12d400784db085e) (w 0x9419c813d015e 0xc9a0f3c347061e 0x9140fa42c182da 0x9bc0ec81b90086)))))) (q (q (q (q (q (w 0x14c0c384b50732 0xd1c06e859d020a 0x25419a4043803e 0x89c02e80630566) (w 0x9c68288ad01ce 0x17600f8347019a 0xaca021cd0b0085 0x168204ac0cd012a)) (q (w 0x1c0c31c83190d42 0x9c44dd82a1025a 0x2ec04a80e1045e 0x2f5c4ca805d05c2) (w 0x23ac1a380cd004e 0x9e021801f0646 0x58c50e8269097d 0x10a41b6405d90ee))) (q (q (w 0xe5c45782690b82 0x79c02e811d072a 0x10c1918027068e 0x40c38f405d803e) (w 0x25c43a087510ebe 0x25c403f409586b2 0x39c04a8b0d02c6 0x7c191805d0202)) (q (w 0x1762a188ad0086 0x16fc056840f0bbd 0x3c6b085571546 0x1fe09b83230452) (w 0x155402b85ff05a5 0x1c59c82e303d2 0x2294057846900fe 0xd1c19181f90d2e)))) (q (q (q (w 0x4dc1a0877500af 0x7e44528697015e 0x174021801f0646 0xa45864095804e) (w 0xa602180950202 0x22b4073857f00ad 0x9c02e80291a0a 0x6ba013c01f0086)) (q (w 0xacc14b83070b9e 0x77c17d4029819a 0xdc410c81bd003a 0x176410e812d02b2) (w 0xa406c80e1045e 0xa606683d1058e 0x28243098037018d 0x88434b4043804e))) (q (q (w 0x11640b3816507f2 0x15c177826e80af 0x17601486130636 0x2d6411181d705f5) (w 0x59c34b81930576 0x174309802902be 0x2074025826e80bb 0x4da025c61300ba)) (q (w 0x17646b0821d1376 0x342c262804b04e2 0x10e013801f0086 0x12e50481b10169) (w 0x31c17e81830445 0xd140ef801d05f6 0x34146b4815f0232 0x184c02180e101ce))))) (q (q (q (q (w 0x17600f80270052 0x30c071816b0559 0x177c1c082fd05f6 0x11d41a28615072a) (w 0x341408081ab04ce 0x364070804b01ce 0x87413880290086 0x116402e8d610bb2)) (q (w 0xd4c013801f0c26 0x10c06c80e10316 0x184c02e8d610bb2 0x15fc60b801f004e) (w 0x12c0738d0500ba 0x184c02180d901c2 0x9c2628027003e 0x9e01e83a8803f))) (q (q (w 0x303a014c70315dd 0x84a021c4a70322 0x237c3a3404b91b2 0x5bc06a82aa80bb) (w 0x12c0fc8212812b 0x376080865c8177 0x38e5b5801d04ad 0x4162fb81850699)) (q (w 0xb2c5b780470405 0x334470858f05ca 0x4662a188ac808f 0x1fea05dc5cf0175) (w 0x21f42c5415983ca 0x60a0b1c7270f5e 0x10bc56b4187991a 0x1436f4191868e)))) (q (q (q (w 0x173c06680b50426 0x4142628105003e 0x3f607e8104816b 0x5fe3ee817f0ddd) (w 0x1db4041c4a70105 0x93422f89e88327 0x26c062817d028e 0x16146278117129e)) (q (w 0x6040bf819307b6 0x42c00987550fb2 0x4a40de4013806e 0x22b4009409b8246) (w 0x41400f881d0216 0x41426280fd016a 0x3c0d3822a8027 0x4143098012803f))) (q (q (w 0x1b403983348027 0x31609a8012816b 0x3f63f588d30305 0x161c03981b1067d) (w 0x145c26e84d500da 0x31407687050b9a 0x167400980ed016a 0x5dc09a80fe820b)) (q (w 0x4c07680b5020a 0x1cc0da41058b3a 0x2d409380c50096 0x4142ce801300da) (w 0x1cc14383488217 0x45e00984390b3a 0x51e253806705b9 0x1cf40bec4e51631))))))) (q (q (q (q (q (q (w 0x51c3fd88250fd6 0x41408b8101024a 0x416009810b018a 0x305a085c0db0689) (w 0x5dc141411780c2 0x7ac0098105028f 0x1cb2082c013020a 0x4a0c9c7dd18e6)) (q (w 0x2d42082c105032a 0x8f42d64195995e 0x194c0a9850b16c6 0x29c26a839902ea) (w 0x19c3f782b905be 0xce42e78595061e 0x33405a82b3054e 0x69e00980ed020a))) (q (q (w 0xb5405683d70235 0x1fc00f89030066 0x19c234810500be 0x4c057832501da) (w 0xe4c1fc88c48067 0x70425080fb006a 0x104c019827d1972 0x10e44e187131146)) (q (w 0x116c05780a300ce 0x57c1a288a50576 0x3b4082802503de 0xc8c06281a70026) (w 0x30c0ca4025820a 0x4c03980248067 0x4d405d80b4804b 0x1fe28a80fa806b)))) (q (q (q (w 0x2b6051846d090a 0x16d428c82851991 0x15142ab802f1206 0xff405880f10412) (w 0x104c0ba81990452 0x179c5f289028163 0x1f3c1fe80b58b06 0x2c414d803d0fc6)) (q (w 0x9b41348413015a 0x19c082815f068a 0x2d43e740ad8026 0xcac14d83990fc6) (w 0x1284056813d0672 0xd4082819905ba 0x19c0ba8025026a 0x12a42d140ad8026))) (q (q (w 0x2c405687128163 0x42c09e40ad804a 0x7bc0568a8f0e26 0x2b600980250162) (w 0x104c1fe83cd0171 0x222205ac34504d2 0x16b405a819104e2 0x10c44818b55068e)) (q (w 0x32e457084a10a32 0x19c2c887130332 0xd4058810502ea 0x2b40098025026a) (w 0x36c1a2830e806b 0x9405880350e26 0xd608283230026 0xd2056c0b10e25))))) (q (q (q (q (w 0x1fca01ac01300e6 0x2e6c56440b19592 0x41c0928101036e 0x26ec15140b5824e) (w 0x212c0e882850173 0x240c28c84dd1992 0x31603980b48177 0x960098025006a)) (q (w 0xd621e80610ddd 0x9608280250645 0x4c09a81a701fd 0x51a078c02502ee) (w 0x940788323018a 0x4143098013020a 0x9604a83148027 0x3a04ac19b0751))) (q (q (w 0x14c11440c58672 0x3c62a1802480a7 0x1ee207dc05d0eb9 0x1ef43db87bf0212) (w 0x176138805c81ff 0x41610081fb04dd 0x1c7a085c41706e1 0x1d7465b875f1262)) (q (w 0x3d41468cac8237 0x5440d4822d16de 0xd1209ac17700e2 0xf6c6c0414780c6) (w 0xa620a8cac91aba 0x3c20c8c2cd0352 0x65609b80f18682 0x360c414849f10f9)))) (q (q (q (w 0x46608c8194834f 0x3420cacb7f0689 0x51c45641af94c6 0x74608c864f035e) (w 0x46608c81af0c9d 0x2ad40848a270d95 0x2dc0a2800300a2 0x48464f8d051a6e)) (q (w 0x74408c81770566 0xe09e801302ba 0x65401e80cd0129 0x67a028c15f0006) (w 0x256110809707ae 0x31c16180431af1 0x69c1cf8d750a8a 0x334068820b012a))) (q (q (w 0xf41fe81db00a2 0xc0cd819502be 0x57c01440438026 0x57c01380cd0336) (w 0x1a5a013c0cd0336 0x9c06881c3012a 0x66c0b3820b0086 0xa014c0cd0006)) (q (w 0x3d46564027804e 0x24c26e86ca8087 0x341469b81a1156a 0xa401381770242) (w 0x574001819b019a 0x1dd418b40278026 0xd04009801f0053 0x9c1878339054e)))))) (q (q (q (q (q (w 0x15043ba81f0803f 0x14615382510682 0x93c049c54104dd 0x4c00f8050812b) (w 0x9c0788130803f 0xcac19c839880a3 0x31c62080fe812f 0x25c05bc1310682)) (q (w 0x7e00f80270006 0xc5c15f828d00f5 0x4c028801f0382 0x29fa00fc0270006) (w 0xc3c00785430352 0x9c00f81310672 0x6a40bc805480a3 0xce4187800f00f6))) (q (q (w 0xc04b80510262 0x10a007c01f004e 0xafc14680a1014e 0x70418b832d020a) (w 0x4c00f8177001e 0x4c0ae80270006 0xd0462080c68007 0xff413d800f8552)) (q (w 0x57c0668521011a 0x4c0018b7f068a 0x2341fe8229026e 0xc06685210026) (w 0x20a427c401f82be 0xd1401e801e804f 0x4c04683fd16fe 0x334290815f0006)))) (q (q (q (w 0x10e6b08caa803f 0x3a028c0cd06bd 0x33402183fd00e2 0xc009816502be) (w 0xff2007c01f02be 0x1560af8229075a 0x1ee3df860f0f59 0x20943f583e10ff5)) (q (w 0x3c03d8c411066 0x15409b834118aa 0xc0668521003e 0x20c3fe400f8026) (w 0x1563c588130ebe 0x1eba046c5510755 0x298c3ae40f59046 0x13742bd80f5185a))) (q (q (w 0x15c1d38b2f0cae 0x82c0018013075a 0x7c066852102be 0x1ea02bc00f0336) (w 0x33b437140f58cd6 0xa6c07a8b230e9a 0x1441a2859300c6 0xc02183fd007a)) (q (w 0x15c007815f0026 0xff2007c0cd003e 0x18c1d6834504f6 0x3c68288ad0a86) (w 0x4c066815f0a42 0x25c09e400f8006 0xce40598398803f 0x4c00184ad0566))))) (q (q (q (q (w 0x13ac3244043801e 0x1d3c3af88bf0e3e 0x15e007813c80a3 0xce425a82af1915) (w 0x15c256801f0262 0x10c00780130006 0xeca001c01302ba 0x25c43d887af10fa)) (q (w 0x404068800f883a 0xc5bf834501c2 0x21c0318314803f 0x7c08080e1068a) (w 0x197438c40438006 0xc080801f0086 0x4a4682401f819a 0x3412021cb7f068a))) (q (q (w 0x61438c405781ce 0x10c043c10100ae 0x7e0668003003e 0xff430a816d0235) (w 0x78c5bf808d075a 0x4c07380e1068a 0xc0d5815f0202 0x10e00f80cd0a42)) (q (w 0x5ac06a8d7f105d 0x25c46bf87ae812f 0x1d3c639871e8167 0x4a402181010166) (w 0x2ce0018b7f068a 0xcbc1a281e30119 0x25a046c0130252 0xeb41fe808d0202)))) (q (q (q (w 0x7c0af80130166 0x10c00180cd0a42 0x33400181010e32 0x1ea00fc0b30086) (w 0x3234648407b92e2 0x164c02a85e900f6 0x10c059801f00ab 0x7e06680030202)) (q (w 0x34144568129028d 0x4c0ae8003003e 0x3640da831e803f 0xa8a021c3ef01c2) (w 0x48c0de8bdd0276 0xa414f407b8252 0x1ec021834100be 0x4c5bf80030656))) (q (q (w 0x10c03d80ab003e 0xa600f800316fe 0x9bc2a1824f0215 0x2ac01482c50a82) (w 0x4c5bf804300f6 0x4b2014c01f0006 0x1b643b381b302e2 0xc06c80e1003e)) (q (w 0x9c420b80b8811b 0x7c0318003045e 0x105c151408d811a 0xc5c1468b6c812f) (w 0x12c17c80aa8167 0xa4059807b011a 0xa60098003003e 0x4041a0816d00a1)))))))) (q (q (q (q (q (q (w 0xc00f807b011a 0x7c03d80ab0052 0x25a014c003011a 0xd0401240518276) (w 0xa6c0b685a4804b 0x35a40288025025a 0xa400380630282 0x7c0018101011a)) (q (w 0x83c007805c804b 0x7c04680f10676 0x97a007c0030202 0x7c00180dd191a) (w 0x3e012800f011a 0xb02012c32b008d 0x48c12e8029837a 0x27345bf81010252))) (q (q (w 0x2dfc19d8043004a 0x9600f800f0006 0x23842c782cb16dd 0x1d7c0fe871e8087) (w 0x176402180c702da 0xc08080e7045e 0x4c00f800f095a 0x10e1958042808f)) (q (w 0x9402380930095 0x1460098003003e 0x9e0138ae11591 0x94028857f16d9) (w 0x2aaa028c00f0006 0x2dbc038812d0536 0x78c0a08225018e 0x12c28e804300a2)))) (q (q (q (w 0x12b40018025008e 0x96009801f001e 0x38406c8029045d 0xdaa014cb7f0202) (w 0x6ca021c20f00be 0x17c09681f3007e 0x40419580430582 0xfe0098b7f095a)) (q (w 0xcec01f80291399 0x7c5bf825d001e 0x26c4e640478006 0xa401f80470582) (w 0xc0808b7f0676 0x3ea014c01f001e 0x8bc01fc27102da 0x11e00f80030202))) (q (q (w 0x404195803f0085 0x7c00784ad0006 0x40402a400f8026 0x11c01480250006) (w 0x2dfc121400f801e 0xa8a012c00f0006 0x38c00d8417026a 0x1ec0258d69054a)) (q (w 0x341407381290246 0x94007801f0006 0x3c0018025010e 0x15fc0948d688037) (w 0x3c00d88ad1a0a 0x4c0ae801f0006 0x4a001c0130c32 0x1844001400f8c22))))) (q (q (q (q (w 0x1140ae40038026 0xc009815f0037 0x19c0c88130803f 0x2541514025837e) (w 0x7c022832b04a2 0xcac05b80130006 0x4c001801f008a 0x7c022802501e6)) (q (w 0x4c0ae80030026 0x7c0e2801a803f 0x6ea00fc0030026 0xc093810700e6) (w 0x4c00f801b004b 0x6e00986110006 0xd040d48c410551 0x57c063832b0262))) (q (q (w 0x6a40c4401f808a 0x7c0bb81ad0262 0x19c00781730376 0x6fc0af806d004a) (w 0xc0098045038a 0x1864009815d0036 0xc6403f40038026 0x4e1448002801f)) (q (w 0x9e433b806b0579 0x1d943d885808037 0x327c09d811e803f 0x992012c1771a0a) (w 0xef40884029813e 0xc1462086270c52 0x6e00d8818807f 0x16201fc5e9007d)))) (q (q (q (w 0x238410581ab0422 0x1052021c5cf0006 0x23842c788690356 0x5246af404589b2) (w 0x12e308826a808f 0x298c6af8611030d 0x12c00140518076 0x2e7c26b404b8076)) (q (w 0x13743d7809f09c2 0x60c6168083061a 0x5bc31d80d305ae 0x1ec406582750eca) (w 0x180c60240558006 0x13041698c2d00be 0x3064228859b0b32 0x40404c80550f5a))) (q (q (w 0x1ba4138816d1402 0x1ef40b783130196 0x1d943a3803b0c22 0xc02887b70f62) (w 0x1ee400f800280ab 0x1443a38055003f 0x298c025804700a3 0x12e308803a808f)) (q (w 0x2fe407b805f0981 0x7c10a804d15ce 0xec02887470006 0xa00fc0470096) (w 0x1ec43b287470b02 0x82c51e85d0808f 0x18fc130826305d2 0x9e44248ba90af6)))))) (q (q (q (q (q (w 0x1d043af87590116 0x13600f800314c6 0x1d0407d8275007d 0x12c01fc75d0ea2) (w 0x1342d38a630ebe 0x22a025c01f0006 0x1d04001875915ee 0x298c00f875f0096)) (q (w 0x169c308803e8097 0x1d7c001803b0096 0x113a01fca63003e 0x11a025c7fd0392) (w 0x11e01f87b9007e 0x21f442b80891859 0x1844026cb750f7a 0xfc3df80470b4e))) (q (q (w 0x186400fc03b003e 0xfe309801e8077 0x6e01d801b0005 0x1d643a68b37156d) (w 0x30ca00dc01b003e 0xec3aa404780be 0xc2c4d1837c80a3 0x1560b4827304ea)) (q (w 0x242434581d50051 0x1a2c01c402984ea 0x9d44b289090182 0x157c2e840398c6e) (w 0x5c0a5842704ca 0x242401486950032 0x5c09f82648033 0x242401c868f0002)))) (q (q (q (w 0x62000c2730132 0x82c10840178c6e 0xc4708045017a 0x17ac040401989b2) (w 0x6440f40298bda 0xec01f801b0b9e 0xdc00286968033 0x20740b681010592)) (q (w 0xaf401487ce8037 0x14102829b021e 0x18dc01b82d7129e 0x207400d816d0202) (w 0x643f1881f0006 0x6601f803b003e 0x207415e88470001 0x5bc0b686370ffe))) (q (q (w 0x62ae800305ce 0x1ffc40b80170579 0x5bc0b680990c6e 0x1f8c40e85e9108e) (w 0xfc01d80190002 0x14400f82e70006 0x14bc07588068003 0x256c41940178a5a)) (q (w 0x282436f40198ff6 0xfc000801f0076 0x402b80248003 0x7e0c280008037) (w 0x1712012c13b04b5 0x129c4954029852a 0x1d7c308875d191a 0xd2a01bc01f0036))))) (q (q (q (q (w 0x71c25388bb019e 0x1184308875d191a 0x40a680370e9e 0x340c3a687510e82) (w 0x55a01bc619003e 0x91c35585b30882 0x6c670823102b6 0x15242a3875f059e)) (q (w 0x344449586291176 0x1d040a68c8d18ee 0xc13c818f0ea2 0x43ae84a7083a) (w 0xdc3088619003e 0x200dc01f0eb2 0xcca00dc01b1a16 0x18a43af85e70042))) (q (q (w 0x186465b40219256 0x18443ae84a70042 0x7c000801b1a0a 0xc3a000c01f0eaa) (w 0x7403e401b8362 0x16c11d401f82ea 0xafc10240218006 0xa8a01bc005000e)) (q (w 0x2ea413083410416 0xc010802f04f2 0xde00180370002 0x3b401cc0610169) (w 0xde00080370077 0xafc09b834102f5 0x14603e8002807f 0xc01f800b000e)))) (q (q (w 0x4030801a807f 0x166552813080af 0x9e45d4805d8682 0xbcc02b802f805e) (w 0xda02bc0010006 0xec02b4037808e 0xc3a01bc001006e 0x144003803b954a)) (w 0x15e000800305e6 0x243c02b8047007d 0x1fc003006e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1294451),(1,46),(4,98967590600839),(6,282280554353289553171869614098),(7,5050924167710443092435445660909702),(8,657604719695413281),(9,9150666050928169631776),(10,14698537099),(11,16106954799),(12,9298276025712023109664),(13,6715308477446502793331),(15,62265583384414002365939759),(16,76473191883008804316651654),(17,1245217),(18,626472622171607642552354627631),(19,9298276025714439249946),(20,8892393620597372166289),(21,65289410679054060817121415),(22,71032472477069996270444659),(23,8855153312393597411360),(24,76473450479735695974989871),(25,8486488646897385005088),(26,8043496562701191749711),(27,76473745650137978515644448),(28,981872140344238195),(29,6715308477444958584879),(30,12148170899),(31,626472924366038426734799249440),(32,626472622171607629907098492975),(33,9335137998015281979507),(34,9335137998015013961883),(36,10201727009),(37,9298276025712291766294),(38,74960115993963021965115424),(39,8855419025868775358496),(40,113259362467974),(41,139100368879730),(42,309515235881641700322804236313),(44,103364428169263),(46,84666489372719),(50,76473450479735144071774322),(53,16106512419),(59,309521584070644009649606189088),(60,15772000427),(62,927820697337643055),(66,76171477301746171789574232),(82,15771984011),(86,1035947773277700211),(88,1035947768780914714),(90,981872140344148083),(93,344407132413676639531403651956837981249568),(94,626472622171607635956560248947),(98,774712605671637139),(107,98415552807026),(116,6715330999843625779233),(118,14698143899),(119,9335151512112833700045),(124,72846304045471340074418358),(126,9335169507266533113888),(129,4612136397083970347034),(131,10671579275),(134,1824012830304206920),(137,6107562013),(138,76473745654670720167706769),(139,76171477148611142826909728),(142,623997044324487281514628415695),(146,10671595675),(147,10671579283),(149,2535583484941518327431333901778976),(150,12617924778),(151,126453501255722),(152,12617859226),(153,103366039781530),(156,1058466319626756211),(158,11946770586),(161,87421376094241),(166,12214255649),(167,1116954835296837664),(168,76170960414572903972593690),(170,76171477202666982470475864),(172,9335169513857428676640),(174,1892466),(176,1116976278525108247),(177,9150566945344731922464),(189,1080943079433035808),(190,481935193209544730),(191,8043708236833560936480),(192,9150639016132104503328),(193,139096341544992),(197,9150620989089345781894),(198,111608819572818),(201,8043708243430227951642),(206,11611234443),(210,80273610948643),(214,87971601784979),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,87421577379930),(220,92918531571846),(229,12416622746),(230,128657021624367),(231,120410080436338),(233,819742553758810166),(240,9298140877038586953744),(246,10200817688),(251,9298240006267967594703),(255,1139547611097399374),(257,1139543212648169641),(258,9335106441476708581423),(259,128102769434758),(262,120409141100703),(264,11878653994),(267,139104932954293),(269,136355549470854),(271,129207314825355),(272,120410080772243),(281,14697980019),(282,1053936882281431087),(283,1139543212648259791),(284,139102919041139),(285,76473191860486407596326959),(287,57128497300358411217584175),(288,87421443268753),(292,846777345595490438),(297,1116980129165262968),(298,87421577379868),(300,1058466322848080019),(317,12147990675),(318,1135006074090520730),(319,1080951332146298992),(320,103364831731869),(324,74962256289203565623631904),(325,1053940179675463727),(327,797231703320035375),(328,833263249386504239),(329,8633769856713981050927),(334,87421711728785),(344,129204562944139),(346,72543592777034791599390752),(347,120960977617055),(351,819754100241612915),(360,1139543212647456824),(363,5302231072),(364,1053945678844493871),(365,134704872505458),(366,8043708243432174190624),(373,103365502615666),(374,1053962723153567791),(377,8670789457197181001843),(378,129205234032779),(379,120410617757855),(388,121510733349021),(391,819748601005752435),(392,139100167594141),(396,136903761952921),(400,132506923581613),(401,2039922),(402,120409141166239),(408,1099007516392710258),(409,139104597278877),(411,139104395952301),(414,139098959634589),(415,120408470012063),(417,10402971681),(423,10604134430),(424,100617327558790),(426,819742003800834079),(427,9298239962829606354970),(439,139104395567159),(451,2454456322104057659217396761985058),(452,9335043393282626437235),(462,9335038901779036323954),(469,8560329705973458714759),(479,9150436340954732814368),(481,1139531116342476954),(483,9297807599673260343328),(485,121510599155912),(492,8892393607402762928297),(501,132506923425997),(509,16443531378),(510,98967590625448),(511,1121528814138679501),(515,136351656902713),(518,100066162573343),(520,76473745654671269923790993),(537,9335137998014544150709),(538,128654404575279),(547,9335137998013873062076),(570,98967926169768),(580,1117012564824948768),(585,9335174030111171772494),(607,9187564032779678744752),(610,1499250),(613,1085495068377948360),(620,9335137998015014060238),(630,7600882804521855770671),(639,1139477232084254752),(641,74962256181103973447884832),(643,1085494517749325969),(644,623996740801431490887775551520),(656,15705333875),(657,124808731189362),(659,1859767),(684,15235178610),(685,9335156015710917484658),(691,9150566908506528997398),(705,1053968771272278095),(714,1058470171944525939),(718,136354878374003),(721,8486484158688436879385),(724,16443138162),(743,15436898419),(750,1139540462795399282),(763,126456052301856),(772,9335169526508390031475),(840,1117012564825276509),(841,824246703410593939),(843,70730241049186286936604787),(845,80273610948709),(858,126453636219014),(860,1085496717980950733),(862,1080944184179867760),(877,1053922586415644778),(879,136354878382214),(883,9335137988668561154249),(951,927821796849270862),(964,71032730817082908377956486),(970,76171477202680176610246688),(976,986399379404505203),(1004,14630674533),(1060,62126165450784),(1061,1080983767806247005),(1067,8120827936),(1072,1058466873409265803),(1081,1134987379708313724),(1095,1135035759427665981),(1101,129206173802669),(1103,30789479956497),(1122,9298145413631751454874),(1133,8892393606303452627088),(1134,15772434571),(1136,1139543212648317098),(1139,1139544862318485724),(1141,2040035),(1153,131955220938833),(1154,3154460689),(1157,1058466323049865370),(1159,131951059410991),(1164,544997682687893536),(1165,9150670557827942711496),(1169,1139539913039519898),(1171,16644776141),(1172,120410617782426),(1173,563016481593032760),(1180,7583948874),(1190,132506990739537),(1191,66525755678752),(1199,66524144877593),(1201,114363102478471),(1202,14905419600110645796898),(1205,1035942277397692616),(1228,9298244509318241714379),(1245,12683968544),(1252,12684034080),(1258,4381495706021261461097490666356870),(1268,481935743771099215),(1281,1139547061341741273),(1284,13893034119),(1286,130305953980587),(1291,9298244509318174605513),(1295,62128581632032),(1326,121510666248348),(1351,98416425255046),(1354,534845713499540787448108941448),(1357,8855364996969582411823),(1362,11476009007),(1366,1053963823470960778),(1380,63228093358106),(1392,138553096110173),(1405,126453501272111),(1414,16711401502),(1417,1139544862318485692),(1420,481935743771074586),(1428,3691380761),(1430,16644243545),(1431,1139531664017686696),(1448,986372986695319574),(1449,1135020365459718218),(1456,824246703410593945),(1460,76171477202646089265987600),(1485,8043483057952845250653),(1492,62126433886240),(1507,1058466873409659027),(1528,62128581246993),(1533,15436218401),(1537,1085497268072161425),(1541,1116992773615460380),(1546,544965794635972625),(1547,9298276019117369720864),(1552,1135020366264647741),(1554,126453501534287),(1556,136355548889177),(1557,1117024655157493777),(1558,8120926240),(1566,1116992772810154000),(1567,9150404794860983148576),(1572,995410430440046736),(1573,1135039057962598461),(1576,562999986502238225),(1589,544997681010171936),(1592,10470162465),(1615,10604445729),(1620,824246153520562329),(1623,15436283993),(1631,5302206481),(1633,824252750724522122),(1634,76170960693846110863327258),(1640,1116992773347541015),(1642,1035947768780881942),(1651,1117012562409136157),(1674,10470228001),(1693,76473708761182573486997692),(1713,70730204155713530599227418),(1724,1117024661197946937),(1744,702640715096104976),(1752,1035927980054610002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x494130820b0175 0xdc487803f01da 0xde30980010006 0xc3c15f81c50469) (w 0x16c00d403f8516 0x1840018001005e 0x2c02840478002 0x243c130820b061e)) (q (w 0xea02bc003008e 0x11c02b8007121e 0x287c61040478006 0x49457083571752) (w 0xc023810101da 0xde30980370002 0x11e0d881b30265 0xc3c179819d0869))) (q (q (w 0x15e00080030036 0x1d40008003005e 0xde01b8001005f 0x202fc0ed0169) (w 0x44c39a406380c2 0x184437987f30892 0x212c56487f680cf 0x17c031806680db)) (q (w 0x4076812500da 0xde30980370202 0x345402d82410035 0x5d400e833d18e2) (w 0xc3a031c00102ee 0x9e401d40678416 0x65c02d86f68077 0x5d400e803b0d7a)))) (q (q (q (w 0x6b4011407182ee 0x4001817700e2 0x36c0084071806e 0x1ce03780690092) (w 0x3b4092803918e1 0xe430980708073 0x140a01bc0370002 0x90403e4071829e)) (q (w 0x30a41c3407b8016 0x20ac4a7838104e6 0x1c4281877f1af2 0x30aa038c0370006) (w 0x35e461e8c6b19ce 0x1fe1c082b51816 0xbe000802f00e1 0x94c0e98c6b04fd))) (q (q (w 0x146448c8ce680e3 0x13e02788491816 0x212403084491879 0x494038804f00da) (w 0xc017810101da 0x86a017c0370002 0x5ea027c02f006e 0x13c030890f00ba)) (q (w 0x62a027c0010006 0x240c244405d8c32 0x41c093805d00c2 0x13c0768125005e) (w 0x17450480370002 0xbc0278107024e 0x2a6a017c0370002 0x2a417b83d71272))))) (q (q (q (q (w 0xc119801b00f6 0x5dc01c8175003a 0xea027c001005e 0x13c2b38b2d01b6) (w 0x5d406180370006 0x401c814d02ee 0x30a4042403b805e 0xe401b80630076)) (q (w 0x8a01bc001005e 0xda01dc17716c2 0x5d400e803b00e6 0xbc0bb80010072) (w 0x1844033812e805f 0x4001801b00b6 0x85c1018474806f 0x4542c788e10822))) (q (q (w 0x155c50680c48077 0x23c46285c30b82 0xc8401d829d0122 0x5d400182ed11d6) (w 0xcc005800300fa 0xbb430888eb0b2a 0x4017803700f6 0x184405640338006)) (q (w 0xc01b807b0066 0xbcc00d40338002 0x2bc192401b8002 0x13741be82b70682) (w 0xcc59684070a2e 0xc000805700f6 0xb440128690806f 0x101c01b81550a2e)))) (q (q (q (w 0x1ec019802f165a 0xde001800100ae 0x137419b8507165d 0x55414580510862) (w 0xdc176851b0a2e 0xcc0178b2d0016 0xc000805700f6 0x36c422d82b6806f)) (q (w 0xdc2ce403b89ba 0x84446d40338066 0x1ae4105800300c2 0xbc3d0856b11d6) (w 0x40198007061e 0x1f8c62886f2806f 0x1364030881f0fe6 0xbc30888eb006e))) (q (q (w 0x2201bc0010066 0x2614a8c030866 0x16ec22b81dd0755 0x16740048041051e) (w 0x1e40178003017a 0x1e842b5856d07da 0x582004c007061e 0x101c5968b511256)) (q (w 0x2d4c60b804d0332 0xf5c0028061003e 0xc00480070f42 0xbc01985a70002) (w 0x25342444009806e 0x13642c780250a76 0x552012c02f0006 0x142400f404d965a)))))) (q (q (q (q (q (w 0x13e002804d00c2 0x13c26c80250b9d 0x400180370012 0xc01f8033005e) (w 0x260198007000a 0xff413e80910405 0xcfc11f824b0346 0x1a4c07284ed00f6)) (q (w 0xc02e83510492 0x32fc3f140338c26 0x1e841eb86190de6 0x4e4019800700c2) (w 0xde004802f0002 0x13e3ca8ca9182d 0x14630986190dbd 0x149c26c40678012))) (q (q (w 0xdc0338061009e 0x2401780010c26 0x409c8032806f 0x8cc34b4033805e) (w 0xdc001804f85da 0x160c61287e280cf 0x186402880610fc6 0x2401b80670002)) (q (w 0x7040e589d48013 0xdc41c983ff124e 0x54c0d182370a16 0x11a405181751136) (w 0xfbc5e3822100d2 0x111a01bc90b04b2 0x10461f844d0682 0xc1f5849300d2)))) (q (q (q (w 0x40178009083a 0x1664dd80588083 0x1184218818d12d5 0x1bf437781e1072a) (w 0x1641388277097e 0xc30883ff00d2 0x2400d80370082 0x1bba033c001005e)) (q (w 0x1a437d86fd00ee 0x1f64033805904ee 0xc00d80370082 0x2401785a70002) (w 0x2400080750aba 0xc5478204806f 0xdc004800100de 0x19e25c81fe8083))) (q (q (w 0x10b403380f90b39 0xf0c17b81a3089a 0x4017841d0472 0xccc18c81a280cf) (w 0x18bc37384cb01de 0x1b620e81ff0c66 0xd0430482350261 0x734033806d187e)) (q (w 0x10403781750476 0x24000800300d2 0x10601b8521005e 0x16c033ca8f0515) (w 0x19a036c0010006 0x1ad2033c003002a 0x29c145407380de 0xc30880730016))))) (q (q (q (q (w 0x2e0008009006e 0x30fc1a0806f008d 0xdc005806d0006 0x62023c0010012) (w 0x36c59684071256 0x19c005804b008e 0xdc00480010186 0x3c0d1400b8082)) (q (w 0x266424684fb0c6a 0x2a52007c611023a 0x81c1e58309063a 0x16744cc8a170aa6) (w 0xadc4948429001e 0x73401e80a105ee 0xbc001803f0516 0x5d40378041006e))) (q (q (w 0x4004800b00d2 0x184457d80588017 0x400480690006 0xa6c13b8b68801f) (w 0x1a4037828b00b2 0xc020800b001e 0x2e01b80090002 0x2c0028007007d)) (q (w 0x1d40288003006e 0x1b6a004c0010012 0x40c43980451632 0x6d45cd869b034a) (w 0x4040db82550ede 0x3b40938125020e 0x2407680248017 0x184401380010c22)))) (q (q (q (w 0x2407681250202 0x40c397400f8002 0x2b243b887fd004b 0x1f64007804315c2) (w 0x3b40928101005e 0x1fea007c0010012 0xe2426e8ac902fe 0x18461f834105b2)) (q (w 0x184408b8d6306de 0x49c09281010006 0xbc004800b01da 0x1eda013c00f0002) (w 0x1eb439387af02fa 0x259416b810c806f 0xf61be837f05fe 0xb641c484dd0161))) (q (q (w 0x1294251803d0682 0x64c3bb806105ba 0xf63ec803706de 0x2b8466281510049) (w 0x1f640c98777007a 0xc005800f004e 0x49c0928101005e 0x2e000800901da)) (q (w 0x146456480350325 0x143403082dc801f 0x3c30980258912 0x494080800b00be) (w 0x2e000800901da 0x2402f80750001 0x6b2004c00b0002 0xa41fe400b8332))))))) (q (q (q (q (q (q (w 0xb413d84550aa2 0x345417b80790ad6 0x2a3c03d80a9067e 0xcc09c801b003e) (w 0x5d400e802f0006 0x3e000800902ee 0x18c00d807b0099 0x5dc0ba801d0006)) (q (w 0x3c00086110012 0x11541ec400f8c32 0xa5417b802d0ad6 0x6c65785a28037) (w 0x34540f6827b07fa 0x330c0d8807b0152 0x237400f8a8f027a 0xc00785cf0642))) (q (q (w 0x5dc0ba801d005e 0x15a007c0010012 0x18c308804d01b6 0x3c0278175003a) (w 0xc000800902ee 0x18440a1805c8037 0x7400d869316c2 0x4004817702ea)) (q (w 0x1ad403d8cae8037 0x5d400e8bfb00b6 0x13c00d8cd502ee 0xc0ba80c3001e) (w 0xe400481770002 0x42007c0090002 0x1a463880490016 0x5dc0378175003a)))) (q (q (q (w 0x31c403083428017 0x24007800b024a 0x368437e40018002 0xc8a004c89f06fa) (w 0x4262400f8002 0x6e000815c8023 0x2ca200ec4ff0eb9 0x1d443a0875f00aa)) (q (w 0x9c586801c804f 0x1d343a383030952 0xc64f840d0e02 0xa4a00ec001098a) (w 0x49402d80e9000e 0x40018d150092 0xc552813c800f 0x6c0118012804f))) (q (q (w 0x34544e44029801e 0x15641fd83111626 0xb600e800109b2 0x2cb4011803b0a2d) (w 0xbe00e800f0036 0x18a46168641103d 0x8c00cc01906fa 0x6c5968407005a)) (q (w 0x8e0178029001e 0xa6c178818319a1 0xdbc1be834105b2 0x57400c402d8006) (w 0x62016c001005a 0xb43de815d0306 0x2cb40118007005e 0x4014800f080e))))) (q (q (q (q (w 0xd52003c011003a 0x6c3aa8001098a 0x1d40da4011993e 0x541f781f7039e) (w 0x6d43c440198002 0x41f781cf00ea 0x126c04e800c803b 0x12ac4af87ff0eee)) (q (w 0x9d438980010192 0x20741be838104e6 0x4262800f080e 0x1ba2006c01b0006) (w 0x101c006889f00d2 0x1c2628003001e 0x3452006c0110002 0x44006800b024a))) (q (q (w 0xc1440e4007800e 0x131400d85f68017 0x41a781850002 0x2e00582f0801b) (w 0x465d4835b078d 0x5600a80750525 0x52011c1990501 0x56000800301da)) (q (w 0x904030805b0d69 0x194c2b94029800e 0xfd443080a50a46 0xb615882f5043e) (w 0xbe00381990679 0x4e007801b0025 0x1c030824100e5 0x9a019c01b001a)))) (q (q (q (w 0x2fc2013c00101ae 0x215c39e86fb19ce 0x112461e8848806b 0xbc037801d006a) (w 0x4c001800f0066 0x3054415401d801a 0xcc00e87b90dee 0x7600780030026)) (q (w 0x18412080710041 0x8600680070006 0x243c009801500fd 0x3c017801d0042) (w 0xa2200ec003001a 0x8600d80030066 0x1fc0928075004d 0x243c009801900de))) (q (q (w 0xc006800f0042 0xc8c0104013803a 0x4ac39f40198002 0x2b8444782b50022) (w 0xc00b817b0002 0x5e01180068023 0x1ac00b80111895 0x74006817b0682)) (q (w 0x4600180190026 0x4400a800f0511 0x6c00680030026 0x3400d80288023) (w 0x6c0088bfb0027 0x6e406f802a8023 0x2fc127828f0522 0x14c1ce86570662)))))) (q (q (q (q (w 0xb416d85dd00ca 0x400180ed1246 0x163c006802f000e 0x2974624891a8033) (w 0x6426c83fb11ce 0xc8c017858f1406 0x2200cc00d0002 0xd6c605401d987a)) (q (w 0x7413b889f06fe 0x23742ac82b08043 0x840928199003e 0x41918019103e) (w 0x4c008800d000e 0x1bea003c01b0006 0x98448283730306 0x27a200cc003187e))) (q (q (w 0xb740ac8025092a 0xdc06b800b0302 0x4b408081070536 0x64105820d0262) (w 0xbc07e8c3f0682 0xc009800d0002 0x1e00d800f000e 0x30fc1a08017182d)) (q (w 0x34001800f000e 0x156c01840078026 0x2e000800311ce 0x2c52e83bf1a75) (w 0xbc0098003046e 0x1c000801b0646 0x1962005c00d0022 0x16a40028963155a)))) (q (q (w 0x10c421a82d905d6 0xc8c0b1848906de 0x30fc1a080030002 0xbc191800b002a) (w 0x4c00680010006 0x20ca002c011000e 0x302c1ad87bf182a 0xd0400b801d0012)) (q (w 0xc0028323187e 0x2fec009800d0002 0x4262801b0026 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h43 h48 h51 h55 h59 h61 h71 h95 h96 h97 h112 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4142 u51 51),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1008 82),(R u34 Z1910 34),Z3004⟩,⟨Z353,(R u32 Z1199 32),(R u98 Z2145 98),Z3489⟩,⟨Z618,(R u32 Z1399 32),Z2365,Z3919⟩,⟨(R u32 Z785 32),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2757,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4158,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3087⟩,⟨(R u65 Z440 65),Z1247,Z2223,Z3635⟩,⟨Z645,Z1452,(R Z2512 u51 51),Z3941⟩,⟨(R (R Z827 u96 96) u112 112),(R u43 Z1751 43),Z2802,Z4030⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u18 Z1087 18),(R u48 Z2025 48),Z3196⟩,⟨(R Z511 u66 66),Z1286,(R (R Z2274 u107 107) u112 112),Z3774⟩,⟨Z666,Z1500,(R u123 Z2635 123),Z3961⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4053⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151),(R u43 Z2076 43),Z3318⟩,⟨Z544,(R u82 Z1332 82),(R u48 Z2331 48),Z3896⟩,⟨Z721,Z1533,(R (R (R Z2721 u55 55) u61 61) u181 181),Z3981⟩,⟨Z961,Z1872,(R u123 Z2954 123),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,(R u34 Z1922 34),Z3015⟩,⟨(R u71 Z382 71),Z1211,(R u98 Z2154 98),Z3496⟩,⟨Z622,Z1404,(R Z2377 u112 112),Z3923⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1669 1) 34),Z2776,Z4014⟩⟩,⟨⟨⟨Z175,Z4162,Z175,Z175⟩,Z1058,(R u71 Z1988 71),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z447 65),Z1259,(R u48 (R u43 Z2230 43) 48),Z3642⟩,⟨Z650,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2539 u97 97),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,Z2871,Z4034⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1103 82),(R u48 Z2031 48),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u43 Z522 43),(R u18 Z1299 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3800⟩,⟨Z680,(R u32 Z1504 32),Z2665,Z3965⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),Z2920,(R Z4059 u51 51)⟩⟩,⟨⟨(R u71 Z335 71),(R u71 Z1158 71),Z2097,Z3325⟩,⟨(R Z562 u107 107),Z1343,Z2337,Z3901⟩,⟨Z725,Z1545,Z2732,Z3985⟩,⟨Z967,Z1880,Z2966,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1032,(R u98 Z1938 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u71 Z388 71),Z1218,(R u98 Z2163 98),Z3521⟩,⟨Z630,(R u32 Z1412 32),(R u48 Z2450 48),Z3932⟩,⟨(R u32 Z794 32),(R u34 (R Z1729 u2 2) 34),Z2782,Z4018⟩⟩,⟨⟨⟨Z186,Z4166,Z186,Z186⟩,Z1069,Z2011,(R u123 Z3101 123)⟩,⟨Z455,Z1267,(R u48 Z2240 48),Z3668⟩,⟨Z654,Z1478,(R u34 (R u18 Z2561 18) 34),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4042⟩⟩,⟨⟨Z283,(R u82 Z1115 82),Z2047,Z3222⟩,⟨Z529,(R u82 Z1316 82),Z2320,Z3823⟩,⟨Z703,Z1509,Z2679,Z3973⟩,⟨Z934,(R u98 Z1840 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4063⟩⟩,⟨⟨(R u71 Z342 71),Z1182,Z2117,Z3357⟩,⟨Z602,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2343 48),Z3911⟩,⟨(R u71 Z752 71),(R Z1552 u96 96),(R (R Z2748 u119 119) u125 125),Z3997⟩,⟨(R u18 Z981 18),Z1893,Z2978,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4154 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R u98 Z1950 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u1 Z417 1),(R Z1234 u96 96),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3602⟩,⟨Z634,Z1436,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3937⟩,⟨Z804,(R u98 Z1740 98),Z2793,Z4026⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1077 18),Z2017,(R Z3123 u128 128)⟩,⟨Z488,Z1274,Z2269,Z3745⟩,⟨Z659,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3957⟩,⟨(R u82 Z901 82),(R u34 Z1810 34),Z2898,Z4046⟩⟩,⟨⟨(R Z296 u66 66),Z1126,(R Z2063 u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨Z533,(R u82 Z1325 82),(R Z2327 u125 125),Z3854⟩,⟨Z717,(R u32 Z1515 32),Z2692,Z3977⟩,⟨Z949,Z1854,(R u123 Z2941 123),Z4097⟩⟩,⟨⟨(R u71 Z346 71),(R u32 Z1191 32),(R u34 Z2128 34),Z3417⟩,⟨Z614,(R u123 Z1382 123),Z2361,Z3915⟩,⟨(R u32 Z780 32),(R u32 Z1623 32),(R (R Z2752 u119 119) u125 125),(R Z4006 u51 51)⟩,⟨(R u82 Z998 82),(R Z1901 u97 97),Z2992,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4143,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u34 Z1916 34),Z3010⟩,⟨(R (R Z377 u7 7) u136 136),(R u32 Z1200 32),(R u98 Z2148 98),Z3491⟩,⟨Z619,(R u32 Z1400 32),Z2374,Z3920⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1663 1) 34),Z2762,Z4011⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,(R (R (R (R Z1982 u7 7) u47 47) u55 55) u167 167),Z3091⟩,⟨(R u65 Z441 65),Z1248,(R u48 (R u43 Z2224 43) 48),Z3637⟩,⟨Z646,Z1453,Z2525,Z3942⟩,⟨(R (R Z829 u96 96) u112 112),(R u43 Z1764 43),Z2804,Z4031⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u18 Z1088 18),(R u48 Z2026 48),Z3197⟩,⟨Z512,Z1288,Z2276,Z3793⟩,⟨Z670,(R u32 Z1501 32),(R Z2643 u119 119),Z3962⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4055⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151),(R u43 Z2080 43),Z3319⟩,⟨Z546,(R u82 Z1334 82),(R u48 Z2332 48),Z3897⟩,⟨Z722,Z1534,(R (R (R Z2722 u55 55) u61 61) u181 181),Z3982⟩,⟨Z962,Z1874,Z2958,(R Z4108 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R u98 Z1932 98),Z3016⟩,⟨(R u71 Z383 71),Z1212,(R u98 Z2157 98),Z3498⟩,⟨Z624,(R u32 Z1406 32),(R Z2381 u112 112),Z3924⟩,⟨(R u32 Z791 32),(R u34 Z1715 34),Z2778,Z4015⟩⟩,⟨⟨⟨Z176,Z4163,Z176,Z176⟩,Z1063,(R u71 Z1991 71),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z449 65),Z1260,(R u43 Z2233 43),Z3644⟩,⟨Z651,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,Z2875,Z4036⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1107 82),Z2040,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z524,(R u18 Z1302 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3813⟩,⟨(R Z694 u142 142),Z1506,(R Z2670 u51 51),Z3967⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),Z2921,Z4060⟩⟩,⟨⟨(R u71 Z336 71),(R u71 Z1161 71),Z2109,Z3327⟩,⟨(R Z564 u107 107),Z1344,Z2339,Z3902⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1546,Z2736,Z3986⟩,⟨(R u18 Z971 18),Z1881,Z2968,Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4151,Z88,Z88⟩,Z1037,(R u98 Z1942 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z391,Z1224,Z2166,Z3546⟩,⟨Z631,(R u32 Z1413 32),(R u48 Z2453 48),(R Z3934 u51 51)⟩,⟨(R u48 Z795 48),(R u98 Z1735 98),Z2783,Z4020⟩⟩,⟨⟨⟨Z187,Z4167,Z187,Z187⟩,Z1070,(R u48 Z2013 48),(R u123 Z3105 123)⟩,⟨Z478,Z1268,(R u48 Z2241 48),Z3670⟩,⟨Z656,Z1481,(R u98 (R u82 Z2577 82) 98),Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4043⟩⟩,⟨⟨Z287,(R u82 Z1119 82),Z2053,Z3223⟩,⟨(R u43 Z530 43),(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3847⟩,⟨Z713,(R u32 Z1512 32),Z2680,Z3974⟩,⟨(R Z940 u51 51),(R u98 Z1841 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4064⟩⟩,⟨⟨(R u71 Z343 71),(R u32 Z1184 32),(R u34 Z2119 34),Z3372⟩,⟨Z606,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2344 48),(R Z3912 u51 51)⟩,⟨(R u71 Z761 71),(R u32 Z1617 32),(R Z2749 u119 119),Z3998⟩,⟨(R u18 Z983 18),Z1894,Z2989,(R Z4127 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4155 u51 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1044,Z1955,(R u123 (R Z3068 u107 107) 123)⟩,⟨(R u1 Z421 1),Z1235,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3613⟩,⟨Z637,Z1440,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3938⟩,⟨Z805,(R u98 Z1742 98),Z2794,Z4027⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1081 18),(R u48 Z2019 48),Z3177⟩,⟨Z497,Z1280,(R (R Z2270 u107 107) u112 112),Z3756⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),(R u123 Z2622 123),Z3958⟩,⟨(R u82 Z902 82),(R u34 Z1811 34),Z2904,Z4047⟩⟩,⟨⟨(R u71 Z328 71),Z1129,Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨Z539,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3866⟩,⟨Z718,(R u32 Z1516 32),Z2697,Z3978⟩,⟨Z950,Z1866,(R u123 Z2942 123),Z4099⟩⟩,⟨⟨(R u71 Z348 71),Z1192,(R u34 Z2131 34),Z3422⟩,⟨Z615,(R Z1388 u95 95),Z2362,Z3916⟩,⟨(R u48 Z781 48),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2753,Z4007⟩,⟨(R u82 Z999 82),(R Z1903 u97 97),Z2997,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R u34 Z1917 34),Z3012⟩,⟨(R (R Z378 u7 7) u136 136),(R u32 Z1202 32),(R u98 Z2151 98),Z3493⟩,⟨Z620,(R u32 Z1401 32),Z2375,Z3921⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 (R u1 Z1666 1) 34),Z2767,Z4012⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4160,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1053,(R (R (R (R Z1983 u7 7) u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z443 65),Z1254,(R u48 (R u43 Z2228 43) 48),Z3639⟩,⟨Z647,Z1455,(R Z2537 u97 97),Z3943⟩,⟨Z830,(R Z1769 u51 51),Z2805,Z4032⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1089 18),(R u48 Z2028 48),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z518,(R u18 Z1290 18),Z2281,Z3794⟩,⟨Z671,(R u32 Z1502 32),Z2647,Z3963⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R Z2911 u128 128),Z4057⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151),Z2089,Z3321⟩,⟨Z550,Z1337,(R u48 Z2333 48),Z3899⟩,⟨Z723,Z1535,(R (R (R Z2724 u55 55) u61 61) u181 181),Z3983⟩,⟨Z964,Z1875,(R Z2963 u125 125),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,(R u98 Z1936 98),Z3017⟩,⟨(R u71 Z384 71),Z1214,(R u98 Z2160 98),Z3500⟩,⟨Z626,(R u32 Z1407 32),(R u48 Z2446 48),Z3928⟩,⟨(R u48 Z792 48),(R u34 Z1719 34),Z2779,Z4016⟩⟩,⟨⟨⟨Z184,Z4164,Z184,Z184⟩,Z1064,(R u71 Z1997 71),(R u123 Z3099 123)⟩,⟨(R u65 Z450 65),Z1262,(R u48 Z2235 48),Z3651⟩,⟨Z652,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1794 u97 97) u107 107),Z2878,Z4038⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1109 82),Z2043,Z3220⟩,⟨(R u43 Z525 43),(R u18 Z1303 18),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3816⟩,⟨(R Z695 u142 142),Z1507,(R Z2671 u51 51),Z3969⟩,⟨Z917,(R u98 Z1838 98),Z2922,Z4061⟩⟩,⟨⟨(R u71 Z340 71),(R u71 Z1167 71),(R (R Z2111 u97 97) u107 107),Z3328⟩,⟨Z565,Z1349,(R u48 Z2341 48),Z3906⟩,⟨(R (R (R (R Z748 u7 7) u31 31) u47 47) u143 143),(R Z1547 u96 96),Z2745,Z3993⟩,⟨(R u18 Z972 18),Z1886,Z2969,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u98 Z1943 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z405,Z1227,(R u43 Z2174 43),Z3553⟩,⟨Z632,Z1423,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3935⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1736 98),Z2787,Z4022⟩⟩,⟨⟨(R Z190 u66 66),Z1072,Z2014,(R u123 Z3106 123)⟩,⟨(R Z483 u2 2),Z1271,(R u48 Z2242 48),Z3704⟩,⟨Z657,Z1490,(R u98 (R u82 Z2583 82) 98),(R Z3955 u51 51)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1801 34),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4044 u51 51)⟩⟩,⟨⟨Z288,(R u82 Z1120 82),Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u43 Z531 43),(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3848⟩,⟨Z715,(R u32 Z1513 32),Z2690,(R Z3975 u51 51)⟩,⟨(R Z941 u51 51),Z1850,(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4091 u51 51)⟩⟩,⟨⟨(R u71 Z344 71),(R u32 Z1187 32),(R u34 Z2122 34),Z3375⟩,⟨Z612,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2345 48),Z3913⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1618 32),(R (R Z2750 u119 119) u125 125),Z4003⟩,⟨(R u18 Z985 18),Z1898,Z2990,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4156 u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1046,Z1958,Z3071⟩,⟨(R u1 Z426 1),Z1236,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3632⟩,⟨Z638,(R Z1442 u96 96),Z2488,Z3939⟩,⟨Z808,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2795,(R Z4028 u51 51)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1082 18),(R u48 Z2020 48),Z3194⟩,⟨Z498,Z1283,(R (R Z2271 u107 107) u112 112),Z3765⟩,⟨Z663,(R Z1498 u125 125),(R u123 Z2629 123),Z3959⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),(R (R Z2906 u119 119) u128 128),Z4048⟩⟩,⟨⟨(R u71 Z329 71),Z1130,(R u43 Z2065 43),(R Z3229 u128 128)⟩,⟨Z541,(R u82 Z1329 82),Z2329,Z3868⟩,⟨Z719,Z1525,Z2700,Z3979⟩,⟨Z953,Z1867,(R u123 Z2952 123),Z4104⟩⟩,⟨⟨(R u71 Z349 71),(R u32 Z1196 32),(R u34 Z2132 34),Z3445⟩,⟨Z616,Z1394,Z2363,Z3917⟩,⟨(R u32 Z783 32),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2755,Z4008⟩,⟨(R u82 Z1000 82),Z1905,Z2998,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R u34 Z1918 34),Z3013⟩,⟨(R u71 Z380 71),Z1205,(R u98 Z2152 98),Z3495⟩,⟨Z621,Z1403,(R Z2376 u112 112),Z3922⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1668 1) 34),Z2768,Z4013⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,Z1057,(R (R (R (R Z1984 u7 7) u47 47) u55 55) u167 167),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z446 65),Z1256,(R u48 (R u43 Z2229 43) 48),Z3641⟩,⟨Z648,Z1464,(R Z2538 u97 97),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,Z2859,Z4033⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1094 18),(R u48 Z2029 48),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u43 Z519 43),(R u18 Z1293 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3799⟩,⟨Z674,(R u32 Z1503 32),Z2664,Z3964⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),Z2912,Z4058⟩⟩,⟨⟨(R u71 Z334 71),Z1156,Z2096,Z3324⟩,⟨Z555,Z1341,Z2335,Z3900⟩,⟨Z724,Z1536,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3984⟩,⟨Z966,Z1877,Z2965,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,(R u98 Z1937 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨(R u71 Z387 71),Z1215,(R u98 Z2161 98),Z3517⟩,⟨Z628,(R u32 Z1411 32),(R u48 Z2448 48),Z3930⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1720 34),Z2781,Z4017⟩⟩,⟨⟨⟨Z185,Z4165,Z185,Z185⟩,Z1065,(R (R Z2005 u111 111) u119 119),(R u123 Z3100 123)⟩,⟨(R u65 Z452 65),Z1264,(R u48 Z2236 48),Z3661⟩,⟨Z653,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z3951⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1796 u97 97) u107 107),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4040⟩⟩,⟨⟨Z275,(R u82 Z1113 82),Z2044,Z3221⟩,⟨(R u43 Z528 43),(R u18 Z1306 18),Z2311,Z3817⟩,⟨(R Z697 u142 142),Z1508,Z2678,Z3971⟩,⟨Z922,(R u98 Z1839 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4062⟩⟩,⟨⟨(R u71 Z341 71),(R (R Z1177 u95 95) u119 119),(R (R Z2114 u97 97) u107 107),Z3353⟩,⟨Z574,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2342 48),Z3908⟩,⟨(R (R (R (R Z749 u7 7) u31 31) u47 47) u143 143),(R Z1548 u96 96),(R (R Z2747 u119 119) u125 125),Z3994⟩,⟨(R u18 Z973 18),Z1892,Z2977,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4153 u51 51),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u98 Z1948 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z406,(R Z1229 u96 96),(R u43 Z2179 43),Z3559⟩,⟨Z633,Z1428,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3936⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1739 98),Z2788,Z4024⟩⟩,⟨⟨Z194,Z1074,(R u48 Z2016 48),Z3111⟩,⟨Z486,Z1273,Z2265,Z3742⟩,⟨Z658,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),Z2897,Z4045⟩⟩,⟨⟨Z293,(R u82 Z1121 82),(R Z2059 u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u43 Z532 43),(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3849⟩,⟨Z716,(R u32 Z1514 32),Z2691,Z3976⟩,⟨Z948,Z1852,(R u123 Z2940 123),Z4095⟩⟩,⟨⟨(R u71 Z345 71),(R u32 Z1190 32),(R u34 Z2125 34),Z3380⟩,⟨Z613,(R u123 Z1371 123),Z2354,Z3914⟩,⟨Z777,(R u32 Z1620 32),(R Z2751 u125 125),(R Z4005 u51 51)⟩,⟨(R u82 Z997 82),(R Z1900 u97 97),Z2991,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4157 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,Z1959,Z3086⟩,⟨(R u65 Z434 65),Z1242,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3633⟩,⟨Z640,Z1447,(R Z2511 u51 51),Z3940⟩,⟨Z814,Z1746,Z2800,Z4029⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u18 Z1083 18),Z2021,Z3195⟩,⟨(R Z510 u66 66),Z1285,(R (R Z2272 u107 107) u112 112),Z3773⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),(R u123 Z2634 123),Z3960⟩,⟨(R u82 Z906 82),(R u34 Z1814 34),(R (R Z2907 u119 119) u128 128),Z4049⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2070,Z3317⟩,⟨Z543,(R u82 Z1331 82),(R u48 Z2330 48),Z3895⟩,⟨Z720,Z1532,Z2719,Z3980⟩,⟨Z960,Z1868,(R u123 Z2953 123),Z4106⟩⟩,⟨⟨(R u71 Z352 71),(R u32 Z1197 32),(R u34 Z2134 34),Z3488⟩,⟨Z617,(R u32 Z1395 32),Z2364,Z3918⟩,⟨(R u48 Z784 48),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2756,Z4009⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z3003,(R Z4141 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
