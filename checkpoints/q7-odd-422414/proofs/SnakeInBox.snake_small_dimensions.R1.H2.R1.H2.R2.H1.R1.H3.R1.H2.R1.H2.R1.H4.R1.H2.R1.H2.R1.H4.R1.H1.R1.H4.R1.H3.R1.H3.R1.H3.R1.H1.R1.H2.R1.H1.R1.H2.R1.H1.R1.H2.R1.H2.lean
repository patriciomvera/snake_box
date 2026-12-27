import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2520105 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 101167352037526) (lf 68725718605853) (lf 3457383)) (node (lf 14429659287) (lf 1441185969645944864) (lf 127558852591782) (lf 119856968712216)) (node (lf 1008894837687255184) (lf 14027432139) (lf 66528306077785) (lf 123157785346106)) (node (lf 11611234445) (lf 1761367) (lf 3408175) (lf 138554169589866))) (node (node (lf 5033287691) (lf 136901614297257) (lf 6510338139) (lf 3506547)) (node (lf 7969822190145161576596) (lf 47834058006599) (lf 1925227) (lf 119857237147676)) (node (lf 56628540153895) (lf 936862535504150670) (lf 1711436585663037500) (lf 117661569302606)) (node (lf 96768768655502) (lf 118761685926038) (lf 3350935) (lf 96768768655502))) (node (node (lf 11745239183) (lf 11584834533905444192282) (lf 12986944727638820388896) (lf 3441021)) (node (lf 33537319477275) (lf 7047028807) (lf 13429720636300764741676) (lf 16912449571)) (node (lf 7046897705) (lf 132505178595529) (lf 3260675) (lf 136353804124246)) (node (lf 3959857203) (lf 123709622509781) (lf 3440975) (lf 3959857203))) (node (node (lf 3422740499) (lf 8389107757) (lf 1876195) (lf 117657408552976)) (node (lf 2214830105) (lf 58829174300683) (lf 7852548147) (lf 12214362166)) (node (lf 90068884478223274941366282) (lf 102157552558725185994768402) (lf 3277079) (lf 138553498501216)) (node (lf 16443154611) (lf 12765570287955625000986) (lf 3473755) (lf 16443154611)))) (node (node (node (lf 1237135) (lf 3825655849) (lf 68725987057693) (lf 3391851)) (node (lf 1499287) (lf 614467) (lf 66527500754985) (lf 126454038577176)) (node (lf 811043) (lf 14027432077) (lf 1693419988130136120) (lf 128655343566906)) (node (lf 15906349229) (lf 52232775720983) (lf 3162419) (lf 15906349229))) (node (node (lf 24740957921293) (lf 833265998702641304) (lf 6376087631) (lf 3252619)) (node (lf 50029725442067) (lf 12027736550504451858498) (lf 1630362445917470794) (lf 128653330300956)) (node (lf 100617059377319) (lf 1712209) (lf 25636356158) (lf 126457662455886)) (node (lf 3288719401) (lf 53332287348809) (lf 3473729) (lf 3288719401))) (node (node (lf 1695887) (lf 103366643826858) (lf 15101272225) (lf 3408255)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 139104127639757) (lf 113261375242286)) (node (lf 15637749927) (lf 132505178595473) (lf 3416479) (lf 15369715802)) (node (lf 92484965266054652776169490) (lf 136904298930391) (lf 3244369) (lf 92484965266054652776169490))) (node (node (lf 15944596496403) (lf 1135011022027194524) (lf 1892455) (lf 126453501706256)) (node (lf 6509830173) (lf 129207314784459) (lf 203417436569650) (lf 123157516910646)) (node (lf 129205167055019) (lf 14631469267) (lf 3244315) (lf 1966181)) (node (lf 31339772796967) (lf 121510733373595) (lf 3375457) (lf 31339772796967)))) (node (node (node (lf 1630359) (lf 3825639449) (lf 123709890977949) (lf 3309933)) (node (lf 1253401) (lf 1679561) (lf 132506789404841) (lf 138548666662936)) (node (lf 1876137) (lf 52232104534031) (lf 16711884985) (lf 13825065027)) (node (lf 11142112670088899674150) (lf 12617996333166656897046) (lf 3506487) (lf 11142112670088899674150))) (node (node (lf 43431850270731) (lf 1531963) (lf 53332555800657) (lf 3449251)) (node (lf 10404224881745549475850) (lf 127008023060679) (lf 129758144512202) (lf 11677319203)) (node (lf 127005875314855) (lf 53331750412305) (lf 2040049) (lf 138552290541646)) (node (lf 97318524526737) (lf 66526963769429) (lf 3178821) (lf 97318524526737))) (node (node (lf 26939175854093) (lf 1548349) (lf 7181492323) (lf 3539327)) (node (lf 10805764239) (lf 15638077641) (lf 9298240007367613317292) (lf 11677769774)) (node (lf 15637881001) (lf 1728595) (lf 3547567) (lf 136354072559706)) (node (lf 4094074931) (lf 136903762043033) (lf 3424599) (lf 4094074931))) (node (node (lf 116560313417877) (lf 4228341807) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 6509830161) (lf 128657491853515) (lf 8389599349) (lf 128655075131446)) (node (lf 1417261) (lf 5973385237) (lf 3195173) (lf 16912449637)) (node (lf 11437260579666835947542) (lf 120960977551514) (lf 3514795) (lf 11437260579666835947542)))) (node (node (node (lf 1188989886728896521) (lf 8120639513) (lf 121510733389981) (lf 3359091)) (node (lf 84628054252200188107210760) (lf 1876173) (lf 9150666052579048063144) (lf 102265050841116)) (node (lf 125356406571176) (lf 12322848423588720590862) (lf 68727329366077) (lf 15704342595)) (node (lf 97318524510375) (lf 119311441748119) (lf 3440955) (lf 97318524510375))) (node (node (lf 1216014781417381898) (lf 11584834534455804051498) (lf 12986944728738600517712) (lf 3219847)) (node (lf 120409073885339) (lf 15503843527) (lf 129207784521898) (lf 14630469667)) (node (lf 15503646887) (lf 123709085573325) (lf 3162371) (lf 15369683030)) (node (lf 1080961229026295952) (lf 53332287234073) (lf 3342661) (lf 1080961229026295952))) (node (node (lf 7674638247921714299016) (lf 8389107771) (lf 827491) (lf 100065222246416)) (node (lf 10738679950) (lf 50033081294923) (lf 16175145169) (lf 16107552814)) (node (lf 58827831877675) (lf 6107619411) (lf 3244303) (lf 126458870415456)) (node (lf 7852236853) (lf 136903761928345) (lf 3178841) (lf 7852236853))) (node (node (lf 47832446984211) (lf 4094042145) (lf 127008828350631) (lf 102264782405656)) (node (lf 10805780625) (lf 6241787981) (lf 68727597867061) (lf 12482797626)) (node (lf 7315267629) (lf 14832804051) (lf 3326245) (lf 136354877866086)) (node (lf 101717107957911) (lf 53332555817045) (lf 3342691) (lf 101717107957911))))) (node (node (node (node (lf 1171593) (lf 100617260679318) (lf 68725987057749) (lf 3211625)) (node (lf 12282175639) (lf 1441185969377509408) (lf 127008761233574) (lf 123155503644696)) (node (lf 319523) (lf 14832738507) (lf 66528305946681) (lf 12483076154)) (node (lf 15906218155) (lf 52232775721043) (lf 3440943) (lf 16644964472))) (node (node (lf 2885902347) (lf 136901614297241) (lf 6510338135) (lf 3539315)) (node (lf 7969822186296669536392) (lf 56630151028807) (lf 59930565173323) (lf 123155772080156)) (node (lf 56628540203047) (lf 114363102478478) (lf 1711436585662906428) (lf 119860592590926)) (node (lf 96218677297294) (lf 118761685827734) (lf 3375425) (lf 96218677297294))) (node (node (lf 13892722831) (lf 103916399648923) (lf 15101305041) (lf 3506557)) (node (lf 51129505521691) (lf 5973352521) (lf 13429788191944442740780) (lf 100067235512366)) (node (lf 7046766601) (lf 114912858284177) (lf 3293443) (lf 138552827412566)) (node (lf 32439284424723) (lf 136903762043093) (lf 3457359) (lf 32439284424723))) (node (node (lf 5570224147) (lf 8389107741) (lf 1908965) (lf 119856431841296)) (node (lf 53328528777241) (lf 99740291233316286277107722) (lf 7852417075) (lf 113261912113206)) (node (lf 102816082665643) (lf 120410953392339) (lf 3424537) (lf 15436914790)) (node (lf 12685090997) (lf 12765570287955624935450) (lf 3490139) (lf 12685090997)))) (node (node (node (lf 1368207) (lf 3825655833) (lf 68725718491165) (lf 3457387)) (node (lf 1761431) (lf 680003) (lf 13282128667113555558440) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 1693419987324829752) (lf 16107651130)) (node (lf 1433647) (lf 52232641470487) (lf 3359031) (lf 1433647))) (node (node (lf 42333143965709) (lf 1116994424628740248) (lf 6376054863) (lf 3375481)) (node (lf 50031738724379) (lf 118211393167559) (lf 1630362445917470762) (lf 16107405340)) (node (lf 11745435815) (lf 53331750412365) (lf 2072825) (lf 128656685744206)) (node (lf 3288719377) (lf 66526963769431) (lf 3506497) (lf 3288719377))) (node (node (lf 13892968591) (lf 103366643826842) (lf 15101206689) (lf 3441023)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 139104127639725) (lf 117659421818926)) (node (lf 12416589993) (lf 123709085556881) (lf 3449251) (lf 126458467762266)) (node (lf 102816619602099) (lf 123709622509721) (lf 3162451) (lf 102816619602099))) (node (node (lf 10182981059645553156114) (lf 516155) (lf 57731273482311) (lf 128652524994576)) (node (lf 2214797329) (lf 129207314800843) (lf 203417436438578) (lf 12214640694)) (node (lf 102266259734699) (lf 14631485651) (lf 3490077) (lf 1966309)) (node (lf 31339772796951) (lf 120410684874907) (lf 3408225) (lf 31339772796951)))) (node (node (node (lf 1630375) (lf 8120639541) (lf 139103053766869) (lf 3342701)) (node (lf 48929945346069) (lf 1745097) (lf 136904835915977) (lf 10469269532)) (node (lf 1482925) (lf 52232104501263) (lf 1121530463204868280) (lf 14362001475)) (node (lf 11142112670088899674126) (lf 12617996333166656798742) (lf 3522871) (lf 11142112670088899674126))) (node (node (lf 43433863553039) (lf 33539064487979) (lf 53332555800609) (lf 3506553)) (node (lf 10404368996933625331722) (lf 14430052551) (lf 129758144512170) (lf 12214255651)) (node (lf 12282355879) (lf 53331750395921) (lf 2040033) (lf 119861129461846)) (node (lf 132503030849705) (lf 53332287332377) (lf 3195205) (lf 132503030849705))) (node (node (lf 82209907429036952849055752) (lf 4094124085) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 10403111055) (lf 14027399305) (lf 16175177961) (lf 15369355310)) (node (lf 8560118009301034123400) (lf 50033618231379) (lf 3383707) (lf 138553095848026)) (node (lf 7852171315) (lf 123709622493337) (lf 3473751) (lf 7852171315))) (node (node (lf 1237015) (lf 4228309039) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 10805813401) (lf 1679437) (lf 8121131061) (lf 16107618358)) (node (lf 3288703019) (lf 7852499029) (lf 3227941) (lf 16913309820)) (node (lf 11437260579666835849238) (lf 990912328639266970) (lf 3539297) (lf 11437260579666835849238)))) (node (node (node (lf 10268844169) (lf 101717107974297) (lf 139103053766813) (lf 3391859)) (node (lf 119307817394325) (lf 1876181) (lf 8855486620552901755048) (lf 10469531676)) (node (lf 1368103) (lf 12322848423038629232654) (lf 68727329235005) (lf 1966147)) (node (lf 792729753094504590) (lf 119311441649815) (lf 3473723) (lf 792729753094504590))) (node (node (lf 1187983) (lf 11584834534455804051482) (lf 12986944728738600517664) (lf 3375485)) (node (lf 14698373275) (lf 15503909063) (lf 1941613) (lf 15033172003)) (node (lf 3288670247) (lf 132505178595533) (lf 3187075) (lf 126458199326806)) (node (lf 1080961228892078224) (lf 66526963769369) (lf 3211591) (lf 1080961228892078224))) (node (node (lf 7674638256168252850312) (lf 68723570860085) (lf 860261) (lf 102264245534736)) (node (lf 10738647182) (lf 58829174317131) (lf 16175145137) (lf 136351119769646)) (node (lf 32438747488267) (lf 50033618214931) (lf 3522833) (lf 128657893703776)) (node (lf 12416622771) (lf 9150593986187708924056) (lf 3359067) (lf 12416622771))) (node (node (lf 1252030384833749010) (lf 3825606689) (lf 127558852821190) (lf 10201096216)) (node (lf 15100813465) (lf 7315529805) (lf 112434676557187076642734132) (lf 113262180548666)) (node (lf 7315365933) (lf 16443416787) (lf 3162407) (lf 138553901154406)) (node (lf 828762948696850582) (lf 53332555817037) (lf 3359079) (lf 828762948696850582))))) (node (node (node (node (lf 1237129) (lf 1515577) (lf 53332555767837) (lf 3309929)) (node (lf 14429659287) (lf 1441184869865881632) (lf 1908841) (lf 10201374744)) (node (lf 352291) (lf 15906480331) (lf 1693419988130267224) (lf 15369453626)) (node (lf 12685025453) (lf 48934106587159) (lf 3457327) (lf 16913399932))) (node (node (lf 1155085) (lf 136901614280857) (lf 6510338127) (lf 3277173)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 59930565173291) (lf 15369207836)) (node (lf 10847144907794660253730) (lf 114363102445710) (lf 1711436585126035516) (lf 123159127523406)) (node (lf 1450033) (lf 118211594469526) (lf 3408193) (lf 1450033))) (node (node (lf 113811198713999) (lf 103916399583387) (lf 123709890896033) (lf 3359103)) (node (lf 85837127663781805736280084) (lf 7047094345) (lf 132507057873101) (lf 102266258800686)) (node (lf 11879653543) (lf 132506252353743) (lf 3326211) (lf 123159932829786)) (node (lf 3959873587) (lf 119311441764505) (lf 3490127) (lf 3959873587))) (node (node (lf 5570256915) (lf 103916399599773) (lf 1941733) (lf 123154966773776)) (node (lf 2214830097) (lf 120410416455883) (lf 6644457523) (lf 117659958689846)) (node (lf 129204361732267) (lf 119861130461395) (lf 3522841) (lf 15704342629)) (node (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3539291) (lf 9002857885867424759956)))) (node (node (node (lf 1630351) (lf 8120639543) (lf 123709890978005) (lf 3506539)) (node (lf 14429905047) (lf 811075) (lf 13282196222757233557544) (lf 16107372568)) (node (lf 1417385) (lf 1695823) (lf 16712016089) (lf 136351925076026)) (node (lf 26941189349415) (lf 52232641372183) (lf 3408183) (lf 26941189349415))) (node (node (lf 112161729937549) (lf 1116994424628641944) (lf 1843297) (lf 3408249)) (node (lf 50031738707987) (lf 127007486189767) (lf 1630361895557480490) (lf 136349911810076)) (node (lf 127005338443943) (lf 44535523155985) (lf 2072817) (lf 16107814990)) (node (lf 3288702993) (lf 53332287348761) (lf 3522881) (lf 3288702993))) (node (node (lf 13892968591) (lf 103366643761306) (lf 1013430876934635680) (lf 3473791)) (node (lf 10805797015) (lf 15638012103) (lf 130307900154029) (lf 119858445107246)) (node (lf 15637815465) (lf 123709085524113) (lf 3482023) (lf 128657491050586)) (node (lf 12215287987) (lf 136903762043081) (lf 3359063) (lf 12215287987))) (node (node (lf 99516339658901) (lf 516151) (lf 57731273482279) (lf 16107307024)) (node (lf 53328528744465) (lf 119860593524939) (lf 203416228479026) (lf 15369420854)) (node (lf 128654538801323) (lf 6241820755) (lf 3522845) (lf 16643981413)) (node (lf 30239992635415) (lf 120960977617098) (lf 3440993) (lf 30239992635415)))) (node (node (node (lf 891803995751956616) (lf 3825541145) (lf 121510733455517) (lf 3285391)) (node (lf 84628054144109948558278664) (lf 1876169) (lf 136904835915945) (lf 95667980976156)) (node (lf 1876141) (lf 12322848423588720623686) (lf 2072701) (lf 14630469699)) (node (lf 11142112670088899641358) (lf 12617996332616565440534) (lf 3359035) (lf 11142112670088899641358))) (node (node (lf 43433863536651) (lf 33539064422427) (lf 53332555735073) (lf 3539321)) (node (lf 12550643867) (lf 127008023109831) (lf 129758144315562) (lf 12482723875)) (node (lf 127005875364007) (lf 53331750363153) (lf 1974497) (lf 123159664394326)) (node (lf 132503030849681) (lf 66526426865689) (lf 3227973) (lf 132503030849681))) (node (node (lf 114909770817673) (lf 4094124077) (lf 15436906723) (lf 85771570872336)) (node (lf 87971266216078) (lf 15638143177) (lf 16175177937) (lf 126455514972206)) (node (lf 1400875) (lf 5839167571) (lf 3211529) (lf 15033213024)) (node (lf 4094107701) (lf 136903762026649) (lf 3490135) (lf 4094107701))) (node (node (lf 47830433718291) (lf 4094107697) (lf 1612345298024710182) (lf 95667712540696)) (node (lf 10805813393) (lf 5436448843) (lf 8389566549) (lf 136351656640566)) (node (lf 4094042157) (lf 7852433429) (lf 3260709) (lf 128658296356966)) (node (lf 11437260579116744491030) (lf 120410617757850) (lf 3162467) (lf 11437260579116744491030)))) (node (node (node (lf 900812294652559497) (lf 136901614297269) (lf 123709890928797) (lf 3424627)) (node (lf 119309428072601) (lf 125358554317000) (lf 9150634525732254580904) (lf 113260167282716)) (node (lf 30239724216359) (lf 114912858300559) (lf 68726792364093) (lf 16643981379)) (node (lf 96768768688294) (lf 118211661586583) (lf 3506491) (lf 96768768688294))) (node (node (lf 11745239183) (lf 11584834534455803985946) (lf 12986944728738600452128) (lf 3391869)) (node (lf 119859250954395) (lf 5436416071) (lf 68726792478797) (lf 1966115)) (node (lf 3825606697) (lf 114912858316945) (lf 3195139) (lf 128657222615126)) (node (lf 1466419) (lf 66526426767385) (lf 3244363) (lf 1466419))) (node (node (lf 3422724115) (lf 68723570860061) (lf 893029) (lf 9664225296)) (node (lf 10335993998) (lf 58829979639883) (lf 16174948529) (lf 138550143057966)) (node (lf 58827831894059) (lf 5839151123) (lf 3178773) (lf 16107962464)) (node (lf 12685058227) (lf 1794139) (lf 3391835) (lf 12685058227))) (node (node (lf 1253527) (lf 1441185969646010416) (lf 127558852821158) (lf 113259898847256)) (node (lf 15100813457) (lf 5436448781) (lf 1135041811574325428) (lf 117660227125306)) (node (lf 11879686315) (lf 14295916693) (lf 3244331) (lf 16108044394)) (node (lf 101167352135846) (lf 68725987057755) (lf 3408231) (lf 101167352135846))))) (node (node (node (node (lf 1368201) (lf 3825655861) (lf 68725987057741) (lf 3342697)) (node (lf 118209782161559) (lf 581699) (lf 66527500755017) (lf 15369175064)) (node (lf 417827) (lf 14832771277) (lf 1693419988130267192) (lf 126456320278586)) (node (lf 15906250925) (lf 52232775721031) (lf 3522863) (lf 138555109113976))) (node (node (lf 15944059559947) (lf 136901614182553) (lf 6376087639) (lf 3342709)) (node (lf 1269787) (lf 56630687948871) (lf 59930564976683) (lf 126454307012636)) (node (lf 10847144912192706764834) (lf 113813011087502) (lf 778303) (lf 15369617486)) (node (lf 3288719405) (lf 1777753) (lf 3440961) (lf 3288719405))) (node (node (lf 1433743) (lf 102816351084699) (lf 15101304993) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 7047028745) (lf 132507057873069) (lf 11677491246)) (node (lf 12416524455) (lf 123709085573265) (lf 3350935) (lf 14630559834)) (node (lf 3959840787) (lf 123709622509769) (lf 3539279) (lf 3959840787))) (node (node (lf 5570453523) (lf 139100906021021) (lf 2007269) (lf 15369109520)) (node (lf 53328528777233) (lf 129206509478091) (lf 203417436569682) (lf 119858981978166)) (node (lf 129205167038635) (lf 14363033811) (lf 3162395) (lf 15705350250)) (node (lf 1499191) (lf 121510733439131) (lf 3318163) (lf 1499191)))) (node (node (node (lf 1368215) (lf 66524279136281) (lf 123709890977997) (lf 3244397)) (node (lf 14429905047) (lf 11953940565911115726914) (lf 136905372803303) (lf 136349643374616)) (node (lf 1482921) (lf 52232104534087) (lf 16712016057) (lf 138550948364346)) (node (lf 25841409253391) (lf 12617996333166656897094) (lf 3424567) (lf 25841409253391))) (node (node (lf 1171471) (lf 1116994424494424216) (lf 53332690051161) (lf 3424633)) (node (lf 50031738707979) (lf 13893181639) (lf 129207851638955) (lf 138548935098396)) (node (lf 12282306727) (lf 53331750412361) (lf 2072801) (lf 136353267253326)) (node (lf 3288670225) (lf 66526426882073) (lf 3547567) (lf 3288670225))) (node (node (lf 1187857) (lf 102816283967642) (lf 1859683) (lf 3506559)) (node (lf 10805797007) (lf 14564335817) (lf 9298226494919463764140) (lf 123156980039726)) (node (lf 12416524425) (lf 8855446076609772716176) (lf 3514795) (lf 16107913306)) (node (lf 12483723443) (lf 119311441666201) (lf 3408215) (lf 12483723443))) (node (node (lf 116560313385109) (lf 516143) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 6509830169) (lf 128656686547147) (lf 2007157) (lf 126456051843126)) (node (lf 128655344107691) (lf 7852433491) (lf 3178789) (lf 16644874360)) (node (lf 11437260579666835947558) (lf 120960977617050) (lf 3490145) (lf 11437260579666835947558)))) (node (node (node (lf 40133852274697) (lf 8120639529) (lf 139103053766861) (lf 3482023)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 9150666052579048063176) (lf 100066027552796)) (node (lf 1876149) (lf 12322848423588720623630) (lf 68727329366109) (lf 15033172035)) (node (lf 11142112669538808283150) (lf 119311441748167) (lf 3391803) (lf 11142112669538808283150))) (node (node (lf 1215997189231337482) (lf 32439015923739) (lf 53332287299617) (lf 3187075)) (node (lf 14698127515) (lf 14430101703) (lf 1062978719843958954) (lf 14362001443)) (node (lf 15503581351) (lf 12396576851988690042896) (lf 138555110064352) (lf 14362124374)) (node (lf 1080961229026328720) (lf 66526963769417) (lf 3293509) (lf 1080961229026328720))) (node (node (lf 114910844690577) (lf 4094124061) (lf 15705342179) (lf 95667175669776)) (node (lf 10738679958) (lf 1663051) (lf 16175177905) (lf 128654538260526)) (node (lf 32438747504683) (lf 6107603027) (lf 3211535) (lf 15369764960)) (node (lf 3825639445) (lf 123709622395033) (lf 3539287) (lf 3825639445))) (node (node (lf 47832447000599) (lf 4094107681) (lf 128108608643271) (lf 100065759117336)) (node (lf 15100813469) (lf 6241755211) (lf 8389566517) (lf 138550679928886)) (node (lf 3288702989) (lf 14564368595) (lf 3309861) (lf 16108011622)) (node (lf 101717107957927) (lf 1810525) (lf 3309923) (lf 101717107957927)))) (node (node (node (lf 1812062219) (lf 101717107875993) (lf 123709890863261) (lf 3473779)) (node (lf 6789122479188201341064) (lf 1630279) (lf 9150666052578913616040) (lf 117658213859356)) (node (lf 56628003282983) (lf 114363102478534) (lf 1711436585663037532) (lf 16912449603)) (node (lf 96768768688270) (lf 118761685926086) (lf 3522875) (lf 96768768688270))) (node (node (lf 13892722831) (lf 11584825526706189451290) (lf 12986944728738332016672) (lf 3416479)) (node (lf 1286173) (lf 5973286983) (lf 68726792478765) (lf 16643981347)) (node (lf 7046832169) (lf 123709085573321) (lf 3227907) (lf 16107880534)) (node (lf 32439284441139) (lf 103972048137830297449857048) (lf 3359055) (lf 32439284441139))) (node (node (lf 1812127763) (lf 8389107765) (lf 958565) (lf 113259361976336)) (node (lf 1318945) (lf 50033081278475) (lf 1085497268139327664) (lf 102266795671606)) (node (lf 58827831861259) (lf 6107586579) (lf 3277077) (lf 136354475212896)) (node (lf 12148170901) (lf 12765570287955625001034) (lf 3440987) (lf 12148170901))) (node (node (lf 12282175639) (lf 1441185969646010400) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 88521223381137) (lf 7315628109) (lf 2039929) (lf 119859250413626)) (node (lf 12684992683) (lf 14832836821) (lf 3359023) (lf 136355146301546)) (node (lf 101167352135830) (lf 53332555816989) (lf 3424615) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a3c4c2cf0539 0x17ea3c5c3270592 0x191c2d145fb8c8e 0x1d741dd868c8f1b) (w 0x15442d6478f8f06 0x1e46318862e8b5b 0xb3c1ed47938b4e 0x1b3c0b487008f2b)) (q (w 0xa723cbc26f04d6 0x191c2bf43cf879e 0x9bc13686c28f33 0x1e7631885ec8f37) (w 0x142421f879f8c5e 0x154c32285288f43 0x1e96323862a8f47 0x19123d3c6470bd1))) (q (q (w 0x14a42f487a98c8e 0x16523d6c43f0f57 0x1ec62f487af8c8e 0x11d4300c54d0c01) (w 0x1ea63d4862a8f67 0x1e342bf47b58a52 0x1e963d2858a8aff 0x7fa3dbc2eb07d9)) (q (w 0x52424f47b9840a 0x1ef600483248f77 0xc943c4c3010f11 0xcf41a1829c8f7f) (w 0xc741698014867b 0xc760b481a285a7 0x8021a1c1230321 0xffc35547c18266)))) (q (q (q (w 0x193c29447c38e9e 0x1f1e14f83268f8b 0xc923e4c2570d55 0x2141d147cb853e) (w 0x9ac13686de8f9b 0x108421187328f9f 0x1cd421387448fa3 0x1efc19347d18fa2)) (q (w 0x12040a881fc8f7f 0x5740c947d38262 0x9bc13586c48fab 0x1f661a383248faf) (w 0x16223edc0fd01b5 0x23406e45898c6e 0x1f7e10681ee8fbb 0x168a3f0c25904f9))) (q (q (w 0x16140ca47e38f5e 0xddc3c447e58a9a 0x1f9e09a847c8f13 0x17aa3f4c52d0ec1) (w 0x36a3f5c63d0c7e 0x20437247ed8102 0x3623f7c0d700fe 0x154c31d47f1809a)) (q (w 0x1fd613582808fe7 0x16ac2f7c5f10bdd 0x170e30b85c28fef 0x163a2e2c5f10b89) (w 0x18fc2d2458f8a96 0x191c2ed47f98c7a 0x165a3fdc5e90bb7 0x151c2dc47fd8c7e))))) (q (q (q (q (w 0x14a23ffc579051e 0xf141e7464b8c96 0x10a42158732878b 0x15362a68584879f) (w 0x1cd22d4c7e50b51 0x1b3a3f2c4250856 0xa72400c6cb0846 0x109c37348038672)) (q (w 0x191c2c548058dca 0x1e4e3c98508900f 0x7cc404c8070b45 0x153e2a785909017) (w 0x17322c8c6310ba1 0x203631585cd8c8e 0x14a42c286170c99 0x161a407c1950b0b))) (q (q (w 0x16442e045878aa2 0x1b9410687408b83 0x204e09a82029023 0x1bd240ac4170539) (w 0x205e37486e50756 0x18f240cc5cd0bd1 0x165411d481b8c7e 0x1fd42cac5a30aa6)) (q (w 0x1ba4106875e903b 0x2086026819e903f 0xa3a411c7390231 0x1dcc08c48258b62) (w 0x42c2a38578904f 0xa3c0eb85b90a8f 0x152430d84ea83af 0x20a63d5843c8af3)))) (q (q (q (w 0x3723fbc7f70501 0x108c37e482b8176 0x16fc18c482d8e02 0x372417c5e90aa6) (w 0x1ff42c64831809a 0x20d60e2823a9067 0x16fa41bc4230879 0x20e62f485bf8c8e)) (q (w 0x173c2eec63f0bb9 0xc9241dc3e10b9f 0xd143c242ab8556 0x4d40d1483d8e62) (w 0x21061ac874a907f 0x210e12c82570d5d 0x14a4140878d0c89 0x1a9a422c2630f1b))) (q (q (w 0x1b72423c70704ae 0x1d6a424c69504c6 0x77c038484b88a2 0x193e2f8864e80e3) (w 0xc9c1678301069d 0xeac36d42cf864a 0x10043a2484d8d96 0xd3a427c6a30ec2)) (q (w 0x1422428c293052e 0x152c317885389e2 0x215e15c832490ab 0x216612e815d0479) (w 0x8ae116810f0455 0xa0a116c1ab0505 0x16a629381ab0b52 0xb5c42dc35107e9)))))) (q (q (q (q (q (w 0x1876318861c90bb 0x186242fc30105e1 0x3cc06b46478c8e 0xbba431c08110c3) (w 0x21961f783f50606 0x9fa433c4f10a45 0x21a629187f98ff2 0x48c2d4486b84c6)) (q (w 0x21b61b1829c8b53 0x21be30d863f0b19 0x142a3f9c7f30c31 0x152c32048718c56) (w 0x133a317c62f0a46 0x78c12544cf88ca 0x2ec06c464183b6 0x16562ca827e90e7))) (q (q (w 0x21d639284290e89 0x15bc43bc6370a71 0x141a43cc10b0002 0x10c32d487b890a) (w 0x18fc30d487d8df6 0x2206323862a90ff 0x1634284838903e1 0x186c2a985490c56)) (q (w 0x14221c4c5270c32 0xe2c1c181f10f4a 0xe0e293838909d6 0x11d430d863f0bf9) (w 0xe2c1c6838989da 0x64c2bf82808717 0x15fe0de81fa871b 0x14e629d85390001)))) (q (q (q (w 0x13aa29dc0110649 0x71411c458d89e2 0x18662c085490b2e 0x5ba30dc83303e9) (w 0x18fc2c047a582fa 0x7140f848338b2e 0x168c2a9858b1107 0x834347455384fe)) (q (w 0x1f8c11e458b8416 0x1b6a443c27f110b 0x1b0a444c70d02ba 0x1094371488b841a) (w 0x1094397488d8dd2 0x10943b0488f8ebe 0x2ec1f748918e62 0x108421287229127))) (q (q (w 0xd0414e487590ea 0x149c0e28240912b 0x22660918196912f 0x19fa2a8c5510b3d) (w 0xbac258459f8416 0x227609184749137 0x18ea22ac46108a9 0x12406d489f8f5e)) (q (w 0x228e25d84b29143 0x13aa452c2eb064d 0xe0a437c1ef10de 0x229e0e2838389e2) (w 0x22a639284230e41 0x22ae3f287d105d6 0x1652456c20d0505 0x225a2cac52704ae))))) (q (q (q (q (w 0x7142ca45978b2e 0x104e20988148b2b 0x1f94454481587da 0x226629388988fcb) (w 0x42c2e586370add 0x182e30b860a9153 0x185e44b84ad0b36 0x6160bf8185033d)) (q (w 0xc92457c63f0c11 0x3e433048b18682 0x22ce10c81ab0cfe 0x40245ac5510471) (w 0x12444648b78086 0x1bec21287009173 0x22f602488749177 0x165e2c085490b2d))) (q (q (w 0x22fe3ac84250e51 0x172a460c20d111d 0x230e2d885cb8c6e 0x142a462c4f10e61) (w 0x121423f48c7890a 0x23260d5866c88ff 0x112c19248cb8db2 0x12400780dc919b)) (q (w 0x12b41878474919f 0x15242a586090bfe 0x5740cb85810b06 0x36a187c52708a2) (w 0x18c42ff45498892 0x17fe22480d68a97 0xa72304c40f07e1 0x103c1f648d1881e)))) (q (q (q (w 0x235600983a491a7 0x13419148d7801e 0x2c009832091b3 0x237600983a291b7) (w 0x6ea46fc30307dd 0x1e241d148e18226 0x185e22886168f13 0x238e1e083c70539)) (q (w 0x8ba472c2b70749 0x220427548e7821a 0x2342474c4f10a12 0xebc28448d1881a) (w 0x4340db48eb89e2 0x111c06c41b78372 0x111e1bc83688373 0xc9a19fc33f1005))) (q (q (w 0x21dc2d84803809a 0x21e22d8c28f0002 0x1c820dfc1bf0386 0xf3e1e78723084e) (w 0x197a3ffc7ff0215 0x1b2a43bc6610856 0x1cb2476c6c90856 0x1d3a477c73f0856)) (q (w 0x1d6a478c73f084e 0x1b3a479c72b084a 0x10ea47ac6c9084a 0xba41f847f78fee) (w 0xf143e64417882e 0x23de12b881c878b 0x20260f888090505 0x115246fc8df07e9))))))) (q (q (q (q (q (q (w 0x1ea4284447988f2 0x23e627887a98a52 0x19223d5c7ab0875 0x14a41ef88fb8bba) (w 0x23fe21083fd11fb 0xb6616c82df0b61 0x9fa480c2ef07d9 0x1e4c13f490384c6)) (q (w 0x241605d824a8f27 0x241e29582590ded 0x24261ad83530b61 0xf5e1eb83d30539) (w 0x242e21d82770a11 0x243614e836305d9 0x14a2134c52f04d1 0x1fec21d490f8c92))) (q (q (w 0x1324258491187c2 0x36a489c2e70993 0x245e021891581f2 0x245a48cc0b701b1) (w 0x20e418a491b8102 0x153c2ea4839887e 0x17443ce843a8a9f 0x1e76197843e8ba3)) (q (w 0x195a48ec3bb0875 0x193c2ea491f8662 0x10243d5464f8a52 0x1b7413386949243) (w 0x802491c3fd07fe 0x1eaa492c12f043e 0x18fc324492787fa 0x147c31ec5290c7a)))) (q (q (q (w 0x16e62dc828e8c7f 0x35a324c2590d89 0x1e9c21c492981be 0x17c42ea46458c8a) (w 0x1e9e2a886508bab 0x164a120c5290482 0x7c432885938b5e 0x1dc107892b8a52)) (q (w 0xe7c00883a0925b 0x24c607787aa925f 0x24ce191800d063d 0x195a49ac25d0475) (w 0x3c0ff49378086 0x1fec21e493983fa 0x24f60a582009277 0xa3a49fc0110405))) (q (q (w 0x4c23e45b58b6a 0xae4241494188f6 0x11ec3dd84829287 0x251600583248f77) (w 0x234a4a3c0f10cad 0x52424d48d385d2 0x16de2db828e9293 0x24da03dc09100f5)) (q (w 0x1914294409181e2 0x24de01d80da8c8b 0x3c432b894b8116 0x230c147494d81be) (w 0x20be417843e9187 0x14a22f1c5f10bc5 0xbb425847a78f4e 0x1e9e3d3823a929f))))) (q (q (q (q (w 0xf824a8c0bb0fad 0xc5247dc52911f6 0xad41cf4953854e 0x255e10c879292ab) (w 0x1262233c46709f9 0x118c24b449988c6 0x126e231849a892f 0x134224fc463093d)) (q (w 0x118c24e44d188ca 0x5860828160893b 0xaa2245c45b0915 0xa2417142a9850e) (w 0x123622d848c85c7 0x72227dc45f09f5 0x117426141c9820e 0x130622e84c08987))) (q (q (w 0x49a1b0c28b06c1 0x40c09241278206 0x114e0848452824b 0xb4a27ec0831249) (w 0x9ac3f042d3855e 0x1f7e13687de8fc3 0x20e216cc28905b1 0x10844934839884a)) (q (w 0x24261458908924b 0x2488c4211221 0x151400045438a86 0x14f629e80008a8b) (w 0x229fc53f0001 0x15bc08540018a82 0x15be2b8810a8a83 0x42a2b8c5730215)))) (q (q (q (w 0x15dc08545738aea 0xa3e2d9828e8217 0x14a22bac6510a51 0x18c42b145298c9a) (w 0x15ae2f8856a8ac7 0x15922adc5af0ab5 0x16bc2b645658b5e 0x15de31b85f48adb)) (q (w 0x15ea2b3c6370acd 0x18e429e457b8c6e 0x15be31c856e8a7b 0x14fa147c639051d) (w 0x18a42b8453f8c52 0x16be31485b48ae3 0x15ca000c6150001 0x179c2a145738c2a))) (q (q (w 0x16ce2f385b68a87 0x114a2a2c5a10a89 0x115a229c459051a 0x9c442c445788c2) (w 0x168616e895284e3 0x80a2dac0ab1269 0x95c13f45b78016 0x121c24487fe8bcf)) (q (w 0x17d60bf816c8be3 0x168a30ac24f0496 0x20341c846298f46 0x170418d46318a12) (w 0x173e2e783e48c6f 0x151a31cc2f1063d 0x18a4141464d84c2 0x1ee60de87b88ca3)))))) (q (q (q (q (q (w 0x1a5412c80b90d89 0xfba406c90304fe 0x148a42cc0a706a2 0xd7c16c49279036) (w 0x254e2d6827e926b 0x18c24acc5350db1 0x249c487463180ee 0x25762d6828492b7)) (q (w 0x148c2da84e307c1 0x257e04480d68b6b 0x13424b0c04901b1 0x12c425c89638306) (w 0x259e03b839092cb 0x1422318c20f0c61 0x13c420082630c5e 0x13042d986108c5f))) (q (q (w 0x180c245496982f6 0x1fc0ff496b8ade 0x2034102888b12db 0x7f2406c7a30b46) (w 0xfac499488b839e 0x1fb607d87ec92df 0x36a4b8c08901b5 0xd6436549738a76)) (q (w 0x2596175896492eb 0x16d24bbc2590f19 0xe922dac4010156 0x1b4c08c4979801a) (w 0x25f607487f692f7 0x122a47ec2dd11f9 0x1ea4282897f8282 0x260e04083a09303)))) (q (q (q (w 0x261e47e898586a2 0x9fa309c5470c25 0x13c431f498981de 0x148c0bd84c09317) (w 0x183c260417b8a3e 0x148c19589688983 0x2534278843d0a3e 0x1b1c368852d0dba)) (q (w 0x2134487881b0db2 0x261c36d83b1076e 0xe9c42683bb0cea 0x183e36d87c50bde) (w 0x1b74278890b0a45 0x206c307890b8a5a 0x192c48785ef0f22 0x183e36c86db0f8a))) (q (q (w 0xff44c3c52d0db9 0x42a307c6d90c1e 0xaa418a498d84c2 0x263e15d87cc8553) (w 0x26324c8c2b10901 0x50424381d50b66 0x13c447c85050a42 0x12ec29686dd080e)) (q (w 0x1e4435886c70da2 0xe3c1b6890f1036 0x756153864b0b22 0x264e17c82f70629) (w 0xc6418a80210a89 0x84c4c68280932b 0xca421a84df034a 0x121c2d985b9132a))))) (q (q (q (q (w 0x23e42828141090a 0x264c29686dd09e2 0xe4c1b6806303aa 0x16443c885c5071e) (w 0x15d432587c50b5a 0x1ac436386d1054e 0x18e42686cb0db6 0x26020a0c0b701a9)) (q (w 0x5020eac64b0f22 0x50603980df005e 0x756147860303a9 0x10fc1c981410631) (w 0x1a540ea832f0542 0x1b74204840709e2 0x1b6c36386d10a5a 0x2134365860f0d9a))) (q (q (w 0x1714325859100c6 0x261a031c7c50bde 0x1422031c0630806 0x1b620a0c50512fe) (w 0x19c1b0406380c6 0x12c2150c4e909ce 0x10fa1b0c4c505d2 0x13c40ea832f129a)) (q (w 0x1f142f786c70da2 0x101c03186db08d2 0x5e414041d58806 0x84c08582610a42) (w 0x10d635886d1086a 0xc6418a802105c5 0xa8423584510043 0x20942de85cb086a)))) (q (q (q (w 0x122424385af0b66 0x1b4447c84f10a0a 0x18742ba85ad0d8e 0x243c40d864b0f22) (w 0x100c20387c50b8a 0xe0436d81d50daa 0x1b644c3860f00c6 0x19d44c786d483ab)) (q (w 0xf12171c3a70776 0x1f3221ac2e90da6 0xb8c2288021053e 0x1b442d785bd0862) (w 0x19d41db83b10d8e 0xa8420383a70776 0x192c3e2861d0b8a 0x101c27888250b96))) (q (q (w 0xedc1c086c70da2 0x14b436c40218762 0x75401086dd05c7 0x8630780630db6) (w 0x18e17f82f70951 0x1e4440d85ef1215 0x1b6c325890f0f8a 0x10ea0eac0210db2)) (q (w 0x24ba17bc5230fd6 0x1fcc1504431874e 0x18442e5845302f6 0x5ee2d988250bee) (w 0xbcc14e82b10789 0x1284218836302f6 0xedc36386d10da6 0x19d436683b10756)))))))) (q (q (q (q (q (q (q (w 0x5ee23484f10776 0x6f4406824b0c91 0x19d4218835109d6 0x192c30e84f10776) (w 0x128c154843704a2 0x20942dd85cb0542 0x147c29184bd051e 0x1f1430e881b0b8a)) (q (w 0x5ec36b864b121e 0x1b3436386d108d2 0x13c41d883ab076e 0x2434159843482f7) (w 0xeec33a86d30862 0x12ec18684b105d2 0xa82154c4f10a3e 0x1b5c22884bd1186))) (q (q (w 0x187440d851f0552 0x1b5422a864b121e 0x1b1c36884f102f6 0xec41d583b70d9a) (w 0x754307884d0042 0x8636c89870db6 0x11f20bdc0bb01ad 0x12020eac483059a)) (q (w 0x95c4be42a9918e 0x10d615d83a28863 0x93c12681dd0399 0xace159829c886f) (w 0x1b3a235c5a30505 0x1482010c0210a6a 0xa9c1c744a384b2 0x8601086d8897b)))) (q (q (q (w 0x82262c2ef07e1 0xa72010c6d90a62 0x258a20ac419082a 0x106625884b90616) (w 0x5862b8857d02c1 0xe8a2bec08b0869 0x14c436c45bb8116 0x139c28b84a88b7b)) (q (w 0xfbc1f8835105ae 0x145e2048695016e 0x80c10081db039d 0x192604481390c1f) (w 0xf0e1e683c30539 0x12c425c84cd02d5 0x1f360478434899b 0xf561ec83d50539))) (q (q (w 0x9fa1ecc36707d9 0x9643fa47eb84b2 0x132617484c88fe7 0x2036325861d09cd) (w 0x24d2461c2d7096d 0x9643fb48c786ae 0x12f61ac84bc926b 0x12f24b1c0a701ad)) (q (w 0xc141f6464f8c9e 0xc1c14e497d8616 0x16d612e85b4860f 0x25fe02180f501b1) (w 0xe441f0807312c5 0x260606f85d50bc6 0x1eaa4c3c2b508f5 0x26061ac87c51302))))) (q (q (q (q (w 0xe8a4c6c18302d5 0x259a3dec2b70f7a 0x24442b4967875a 0x264e1948828931f) (w 0x1ef24cac41507e1 0x1b244a6843b074e 0x265e3e285ef0042 0x265c194894d0879)) (q (w 0x253636787c50bde 0xfc24cbc2eb1265 0x25be17587b712de 0x13c4048884905ed) (w 0x25bc20984150dba 0xbac18f8323055a 0x1b2436989810d9a 0x1f1a048c6cb0042))) (q (q (w 0x1edc1a8838f0092 0xca432242ad85d6 0x242a048c0910827 0x19162f4862b0c76) (w 0x12c44cb84d50db1 0x11544c086cd05d6 0x2534365884d0122 0x1b6c36780210d92)) (q (w 0xad44a240918b7a 0x136416887ba8f8f 0xad44c384830f8e 0x263c3d547c78da6) (w 0x10ea485c0210d92 0x104c485479f8f3e 0x8436487c7109a 0x24422b85bd0d9e)))) (q (q (q (w 0x191632286d88827 0x261427347c78f46 0x1b6429686dd09e2 0x1f1c1d383bb0cea) (w 0x19123e3c64b0c3a 0x11443d187c7109a 0x24436b84130daa 0x2462de86db0d9e)) (q (w 0x486244812108e1 0x1202209c04901b9 0xcec44a4645890a 0x22561d5843e8f8f) (w 0xab2485c2b9064d 0x1b3c21f85e90b9a 0x2441fb896f0652 0x2132156c0210d92))) (q (q (w 0xd8c36582ad0a62 0x1edc19d8341053a 0x1b341fb86d312de 0x1b24367809107fa) (w 0xae423d42ad8042 0x120a19dc505090a 0xca415c83250016 0xcec31985ef087e)) (q (w 0x1b3c27880210d92 0xab422b85310db6 0x12b2156c6d90dba 0xd04155433b82be) (w 0x1b641b1829d0092 0xfc417283ef0da6 0xfdc2048695016e 0xff436680210d92)))))) (q (q (q (q (q (w 0xaae36780910dba 0x243c457887f0a2d 0xfc417586d708a2 0xfdc2048695016e) (w 0x1b3c04883fd0d9a 0x2132048c0210d92 0x24436a82ad0b7a 0x24636786dd0556)) (q (w 0x1202155c1391285 0xda2156c1390572 0xb8c048434186ee 0x11ec16a87ba8123) (w 0x145e2ea862088f7 0x245a2dec3590721 0x244077867500fa 0x251c01086c90d9e))) (q (q (w 0xe3a010c6cf0122 0x2564010409186b2 0x18ce27887928043 0x8f2306c5c50c19) (w 0x39c17b47b78aa2 0x1fc06d40e78812 0x215642a85ec85ef 0x1b2a48bc0ab07c1)) (q (w 0x22c3724947875a 0x2536374842301ba 0x3724b7c0df01b1 0x10ec40b89818116) (w 0x13c429186430bde 0x1ba44a686f50812 0x25bc13185350a62 0x14b4379494d8de6)))) (q (q (q (w 0x10244c2c6f712df 0x2234198843d131f 0x1ba42d585ef0dc6 0x266e15b83a29333) (w 0x20dc22086e5074e 0x205c21187f6906f 0xca419282b70dca 0x14c437b8409106e)) (q (w 0x19644cc86f30a5a 0x17bc07d80f90dd2 0x10ea4ccc2810b56 0xadc37288170846) (w 0x102441b8329064a 0x14b429886e90dee 0x17bc37988378a6a 0x102437b499d8b56))) (q (q (w 0x1bcc07a852d0d2e 0x1b7a4cfc3310cb2 0x24d24d0c251049a 0xff43fb493587fa) (w 0x268e29589070dee 0x5dc17e837103ad 0x5de06380c5027a 0x36a0ebc52d0ded)) (q (w 0x196433b803b00fa 0xbf606f80f101de 0xdc614087f31341 0xe8a4d0c1550325) (w 0x14d437949a58796 0x161c4d08370934f 0xfc437343718b5a 0x10f416b83f707fa))))) (q (q (q (q (w 0xdc42e385f3062e 0xdc637480d701be 0x1a5a4d0c42b0ae9 0xa0436f8263016a) (w 0xbf44d085ad0fe6 0x2614374842b06e2 0x1ba419881ab04de 0x1b8c3618659134e)) (q (w 0x2402480470076 0x18a43fa4371805e 0x10243fb49a184ae 0xbf43d649a984c6) (w 0x26b61ac89109357 0xe8a4d7c2190de9 0x17fe004800d0bfe 0xe9c198826f1355))) (q (q (w 0x341d186e30cb2 0x22e400480490076 0xdc437289a70dd2 0xe9c14f882e86e3) (w 0x22e621283a1074a 0x26ae37a852b0ded 0xdc61b880470d85 0x1b9c05d87f30dbd)) (q (w 0x26c6053835107c2 0x13bc0d981e50231 0x6841238163048a 0x1b7c07385370346) (w 0xf4404e809b11ae 0x1b0c08087f304c6 0xe8445c83a70066 0x17a42d685db1362)))) (q (q (q (w 0x1ba4204843d0be6 0xdc406d80df0dda 0x25bc37b8697009e 0xa8c412409b934e) (w 0xac013853908ea 0x31c062805d09c2 0x97411f852309ea 0x17ec40d80bb0dbe)) (q (w 0x17ac373856d0aa2 0x10fc48885f30bd2 0xe9c22486e90812 0x4dc1a883a30dde) (w 0x55408d88d70026 0x6ac361819f0342 0x25bc37b809b034a 0x1bac35986e10d2e))) (q (q (w 0xdc406d80df014e 0x1bd41dd8924804f 0x1bcc29685310dee 0x1ba437386770f9e) (w 0x3dc05b80b501e6 0xdc406d80df004e 0xae00781a0804f 0x26e0d281ab0d86)) (q (w 0x86421586290fc1 0x1f6437b86f50dc6 0x1b941b8852f0a66 0xa3c2aa801881cf) (w 0xb141b7814305f2 0x142404c843f0876 0x158c2f783910a16 0x169c2d585cd0f22))))))) (q (q (q (q (q (q (w 0x1bd410c82830b46 0x3bc21186eb0dc2 0x1a5a0a1c6e5075a 0x1b9c3fb84091232) (w 0x14ac4d189070dee 0x108c07783ad0286 0x1cc1b880e70dd2 0x22c3728011019a)) (q (w 0x39e32c807d0cee 0x14ac3fb82630ded 0x1b941d6814307fe 0x211437b414381c2) (w 0x3840a186e90a5e 0x2ec34b86e7100a 0x1cc07386df016a 0x39e03e86770116))) (q (q (w 0x1bca0a1c3250dc5 0x39c3cd81a1036a 0x39e32c8371001e 0x16a11fc2fd0879) (w 0xff44c2405b800a 0x6843cd87c4848b 0x3c147c371034a 0xca4122823f0bde)) (q (w 0xdc406681a500b6 0x149211fc9a70dd2 0x108411f42fd84ba 0xa3a11fc9a70dd2) (w 0xeb4071843f0bde 0x3c37286770846 0x246434b808b00fa 0x16c194823f0dce)))) (q (q (q (w 0x39c0d289a70dd2 0x16e32c8371019a 0x1bca073c155033d 0x86437a823f8a62) (w 0x19dc06f85ad04fe 0x1b7c12b87cf01f2 0x16c06d80f50d2e 0x26aa147c65906e2)) (q (w 0x10fc21e83bb0812 0x267c4ce86e289c3 0xeec10c843b04fe 0x19dc270823f0dea) (w 0x37c3ed86e901f2 0x1a5c36f82570f9e 0xdc402d80db01ea 0x2ec14785f30cb2))) (q (q (w 0xadc1f58326851f 0x108c37284e191ca 0x1f6c374828f111a 0xa3e32c837100b6) (w 0xadc1d183770f7d 0x864317456391ca 0x14c437b86f50776 0x1ba407c86770a5a)) (q (w 0x3d434b86e70fb6 0x19641b8805b01b6 0x1b9202dc6f3051e 0x1bb444684230ac6) (w 0x1b8a147c42d06e2 0x10f419886f3106e 0x14c42b188168b57 0x1bb419886f30dc6))))) (q (q (q (q (w 0x9c371462f885a 0x16c1b886ed0ac6 0x1fdc11f88168fef 0x10b402d83710c5e) (w 0x26b211fc0cd051e 0x8fe372823f014e 0x158c3718331004d 0x16c1b886ed047e)) (q (w 0x9e12280cd051e 0x102411e87b10b55 0x67c29681550dee 0x6940d586c30de6) (w 0x1a5c08082571332 0x2ec05b86df0f9e 0x33414780270dce 0x16c02780a706e2))) (q (q (w 0x1f3c2184027885a 0x246405d86970dbe 0xdc402d80db0136 0x1ac014810a847f) (w 0x26404a8211042a 0x14e400b855d00a6 0xcc416f82d90a86 0xd4c16b83270dc6)) (q (w 0x1b9c48883e306b6 0x156c2b285db047e 0x1b8421d85f30bd2 0x1cc05386eb0d66) (w 0x108c008805b0136 0x19dc04586e5075a 0xdc401380db00fa 0x1a5a014c245002f)))) (q (q (q (w 0xa43738919131e 0x5e1b88027002e 0x5c013c9a70dd1 0x3ac03e8676802f) (w 0x16c00b80df01b6 0x215421f401786e2 0x50a014c3ad0846 0x86401483290662)) (q (w 0x14b429886f70dea 0x4406c80df0de6 0x1f433b808b0dca 0xa61b8801701ba) (w 0x196407a894d0d2d 0xdc400b80d90052 0x1eaa00bc027130a 0x13c437a40278776))) (q (q (w 0x14e26784de8053 0x256109825f04fd 0x26e0d381a90a81 0x50e12c88850fe5) (w 0x8fe20f841d0539 0x9fa122c2fb0985 0x42a147c2530422 0xfd21a9c1a70352)) (q (w 0x774127435b8176 0x13c427341dd849a 0x10761ff891086e3 0x67a01ec03d0341) (w 0x13c4282441f836a 0x2441ac883a8863 0x6843d281a2899f 0x15760da81a08ab7)))))) (q (q (q (q (q (w 0xc922d5c0f701b1 0x1734438462f809a 0x10ec3fd83de8f4b 0xa9c31b84bc8f63) (w 0xd642e784bc8c6f 0x12cc18282ec897b 0x1bb408c45cf8972 0x1fee00683a28fef)) (q (w 0x14441d1480581b6 0x46c0d148378402 0x215622b84829077 0xc8615b803f0641) (w 0xdfe14e837f07dd 0x1d7245cc00f0745 0x2204273490789ba 0x25362c381929103))) (q (q (w 0x55412b88850fe9 0x149c0d081a3034a 0x69447b488581be 0x1a0a47bc0df0a4e) (w 0x7bc46083d10416 0x55444b85990b1e 0x22340e288f7033e 0x46c00981330746)) (q (w 0x1a8c04580db110a 0x29c05d80b70e02 0x11c43a87e50a4e 0x23dc073889692df) (w 0x25bc4c040e7838a 0xc9244bc0470fca 0x46c0d08011120e 0x9fc2d1880703e6)))) (q (q (q (w 0x1cc06f85270416 0x2ec06e807d0d06 0x241e02388970e02 0x3744838089002d) (w 0x241e38080470176 0x241c3e8808b0ac5 0x241e44b80470eae 0x11c04587570ac5)) (q (w 0x82c404496f912e 0x2240d08017034a 0x1f40de8683119e 0x2ec06e824b00e6) (w 0x241c128896f0fa2 0x1c0444b80470a4e 0x202c141480981be 0x25be1a083a2920f))) (q (q (w 0x36405d808b0fa1 0x11c404870101b6 0xfc41bc83069013 0x156a164c2c907ea) (w 0x4400788031156 0x225c02383078116 0x186a4c2c8090462 0x71422880e70716)) (q (w 0x1d6c46b87350a4e 0x1ba440182eb07d6 0x4dc09980130eb2 0x2dc35188850236) (w 0x261406e80db014e 0xe2e4048897008e 0xc9230dc22303fd 0x2616401885f90be))))) (q (q (q (q (w 0x239440187890649 0x11c3ab8789856e 0xe2e1c587d1112e 0x95c105880b04fd) (w 0xc1c1c5480b8a4e 0x11c44b88090462 0x202604580da8717 0x263e02388978fca)) (q (w 0x23041e8820b0cf9 0x7142cc858f03de 0x46c00983a301ce 0x29c4c78527110a) (w 0x2dc34e80bb0df6 0x108c390808b01ba 0xe2c2128875008e 0xdfe46f837e81cf))) (q (q (w 0x214e44788c110a5 0x1bec34e81331109 0x29c05d80b7019e 0x263c43a838b084a) (w 0x1f724c7c0e7111a 0x39c446898f008e 0xe2c21184250e42 0x263e09a820081cf)) (q (w 0xc940d084dd0e7d 0x3740458011001e 0x39c026838b0846 0x1b940aa86169333) (w 0x71447b46178e7a 0xb5c1758617033e 0x4dc37288030e76 0x1a7c44281330026)))) (q (q (q (w 0x29c1c58423105a 0x2ec18380db016e 0x185e073804d1332 0xadc47283eb1005) (w 0x266405d83070c2e 0x1e22183c0e7009a 0x1d2430bc04d0116 0x1084183873301ce)) (q (w 0x241a073c38b0846 0x22f406d43078416 0x7ba1c5c7d10116 0x3844054789838a) (w 0x95c07287f49017 0x23941bb83a2910b 0xd2433248bd856e 0x242a47bc1ab0eba))) (q (q (w 0x2152483c2eb0092 0x48c3ac89070572 0x39c367811b0716 0x242e024897090ab) (w 0x215648588550dd1 0x25ca4ccc04910ad 0x202c34149738092 0x12406d807300fa)) (q (w 0x2ec05b87010d46 0x215448586e90716 0x80c446480b92c2 0x8ec42ac1bd038a) (w 0x6ac44285a30f5e 0xec00582570cca 0x2dc06987010d46 0x1b3c29380a70176))))))))) (q (q (q (q (q (q (q (q (w 0x22c06b499d81ce 0x202c3f28897133a 0x20cc11c480b8716 0x149c2cb81929067) (w 0x12e44c684b08b2f 0x1204269872c912f 0x23cc25a84b908aa 0x39c364815502ba)) (q (w 0x6ac2cb44d3884a 0xfac307801709a6 0x2c006865f074a 0x2ec06986fb0076) (w 0x1c84017838b014e 0x109407386c90846 0x134e00480d71016 0x134a2cbc2b50905))) (q (q (w 0x165444644d38092 0x267626980da931b 0x20b40ae8257110d 0x221e29380a70176) (w 0x38c07386cb01b2 0xe2c19382eb0e7a 0x134c40584230fca 0x202c211859e81c7)) (q (w 0x38c48c869e8b3f 0x1f4008867f0b3e 0x202c21184d30716 0xc9c164832281c7) (w 0x22407186e48593 0x22c4ce880b0846 0x25bc1d240e3933a 0x134e26a84b48717)))) (q (q (q (w 0xda208fc11f10f1 0x33426ac8e5117a 0x38c06684e101c6 0x167e2c3819089c3) (w 0x118423189870ec5 0xa3422c88789017 0x13862708980933b 0x260639384250ead)) (q (w 0xb5616a82cd0745 0x263629888c11319 0x38c06f81e70eba 0x1a8c05d8701014e) (w 0x138443a80dd016e 0x199407c8682933f 0x17f24d1c1ab0432 0xc4423a84ad115e))) (q (q (w 0x46c18784510626 0x225a187c0e711ea 0x183c09c845501ce 0x23cc0ae830e8623) (w 0x235c45f83eb0622 0x267c446860f0272 0x39c47a87010e4a 0x138443a80dd0176)) (q (w 0xc46212872c861f 0x9419480590cbd 0x31c22081a500a2 0x15ac2f78191032e) (w 0x9c42cd859d0a9a 0x14b4448840904ba 0xc4444b88f302ba 0x22e41f583a708aa))))) (q (q (q (q (w 0x1c09c801311ae 0x37c293860f0236 0x29c07388f501c6 0x109434e80bb0df6) (w 0x21d406e80b7061e 0x37c4c6402589c2 0x1a7437d888d01c6 0x2dc012872d084a)) (q (w 0x37405388750176 0x96270830f084a 0x9200ec0550039 0xc443ae40258116) (w 0xe84288888e80a3 0x46c1a884f10402 0x18740cb84ed09d2 0x8e42cd85990a9a))) (q (q (w 0x94068802f0a4e 0x39c47a815d01c6 0x2c42a405584b2 0x38c01280d100aa) (w 0x226202ac8bf08a2 0x96402a888d0c32 0x94017852702ba 0x15645f80e711ea)) (q (w 0x21fc256885d09d9 0x114444c8581115e 0x1640aa843680b3 0x94067802f111a) (w 0x21d407388f501c6 0x804102827e80b3 0x149c12682510016 0x22ec02c80cf01be)))) (q (q (q (w 0x188c2d6889100aa 0x3444bc835109da 0x22fc228802501c6 0x37c293827e818f) (w 0x223a138c20501c6 0x9c428c8509106e 0x8041d18205074e 0x65c255811b001a)) (q (w 0x182c31580c702aa 0x187c32385ad0b0e 0x149c02c84ed0c46 0xd4407388f5005e) (w 0x9407180d112f2 0x15445d88bf08a2 0x6f430a40599122 0x39c02a88bb00b2))) (q (q (w 0x22440718025019e 0x10641f840558942 0x214c1e1853105d2 0x16644c85830f22) (w 0x80c1d1888d074e 0x93c0aa800b001a 0x23d4067802f037a 0x115445f898101ce)) (q (w 0x34402a88f31122 0x31e43a802501c6 0x1e44429853100a1 0x80c44688990b06) (w 0x22fc07388f5005e 0xe9c00581551122 0x94068800d0746 0x164446427181c6)))))) (q (q (q (q (q (w 0x39c47a80cf005e 0x224422a88bf1302 0x94071805511e6 0x223a02cc3a710ea) (w 0x81408c822111d2 0x9c402c82010396 0x2c00683a3074e 0xd444c0815502ce)) (q (w 0x25e402a88f31122 0x31c01280e301a2 0x18ec451852080b3 0xd4427884eb0c8e) (w 0x944063889108aa 0x1544798059049a 0x9406780d112f2 0xc2c25b40c781c6))) (q (q (w 0x1342138c2e907e2 0x14c413884b30312 0x16412680c7111e 0x1544798455019e) (w 0x16643a802501c6 0x23cc13883c30ff5 0x2604067845500aa 0x38c01280d110ea)) (q (w 0x714460886e80ab 0x39c47a85270246 0x9c6005860e818f 0x31e44784f1018d) (w 0x1540aa8833032d 0x223409181c5018e 0x16445d825904e2 0x23d401785271122)))) (q (q (q (w 0x25e41a888bf01ce 0x15601280e301a2 0x14602a852d00a1 0x156005800d0905) (w 0xac41bf405988ae 0x1412063c3a50742 0xe9c22784851102 0x3421a80550902)) (q (w 0x31c1a884f10016 0x22444c080d1019e 0x14c444780510a5a 0xc2e071802510ea) (w 0xc2c240850d0a6d 0x14421a800d0016 0xc2e071802501a2 0x105c24082d50539))) (q (q (w 0x2c006830b00b2 0x260402880c706c6 0x9406880cf10ea 0x96012804901c6) (w 0x14601280e71001 0x16605b841b07e1 0xd9a063c0110905 0xb22068c3f106f2)) (q (w 0x372185c7e51156 0xc2c3e8430f8112 0x3441fa430b804a 0xc46044820081a3) (w 0xc4e05d85f5049d 0x9439f84230eb9 0xc1c091875886ff 0xc9426c88f70902))))) (q (q (q (q (w 0x37c293800f0022 0x1f941bf805101c6 0x3743418073004a 0x1f404484230dd2) (w 0x943f2804901ba 0x22ac2698322860f 0x105e01287e506fe 0x57444389a30285)) (q (w 0x14407180df0a4e 0x1a8c05d882d014e 0x110601287d1016e 0xc8c0aa88f70285) (w 0x11043ad88ab082e 0x29c06780bb105a 0x108c3b0875f060e 0x14407180df0a4e))) (q (q (w 0x1f9429887d10a5a 0x1982183c37f004a 0x5541a481430356 0x149c45584170646) (w 0xc1c3a1805101be 0x29c3f2837f0a5a 0x2ec41680e3019e 0x50a20bc0250fa2)) (q (w 0x1cf40ae88871166 0x2dc416869f082e 0x37c29380a70176 0x14b43a1805101c6) (w 0x14c418387410fa2 0x18ca0a1c37f004a 0x3e433f82190776 0x1d04296874301be)))) (q (q (q (w 0xc4c12544178a62 0x168c40381f1037a 0x1cc37288110506 0xc4e06f80dd061e) (w 0x3d420b82630d3d 0xc4a20bc52d0e86 0x1e640c9802f0616 0x19fc10c82830b46)) (q (w 0x1a7c12680f302aa 0x94412c82630dfa 0x1d0c39c80df01ce 0x6ac29887410a5a) (w 0x1cd40a184170cc2 0xc1c29380e30fa2 0x39e028802506fe 0x1e4c07982190cfd))) (q (q (w 0x219c204842f0d3e 0xa042d2881b09e2 0x105c33081ab01ce 0xc1c39a87430e82) (w 0x37c293852d0a62 0x941bf805101c6 0x14615788b0804b 0x23c2071c48f08f9)) (q (w 0x92073c0250a6a 0x233401241438a5e 0xc2e2998024860f 0x80a189c5350049) (w 0x105e0d1837f848e 0x1a605480690189 0xc1625983050971 0x1822217c2630d45))))))) (q (q (q (q (q (q (w 0x2d406b444185d2 0x12de26384b2891f 0x964263c8b50ae9 0xffc49d83e289a7) (w 0x1c1408c44e18a4e 0x144605d824e8a1b 0x1f42c0c04701b5 0x16662f786208b07)) (q (w 0x6722cdc3ab1221 0x111a2cec19f0016 0x20c101444787ce 0xcc427045f58266) (w 0x27406d44e185ba 0x1422304c9830bfb 0xae400a46198f3e 0x78e0f182488f33))) (q (q (w 0x1e7e0a581470339 0x120a3e8c0f9126d 0xd642cd47e5853e 0x68c0b2855a8b37) (w 0x132e26584b29003 0x932416c04701b9 0xaa20c2c163030a 0x213421f85ed0f22)) (q (w 0xaa636d8527086a 0x1b2c42682a7105d 0xaa436a83a30a4e 0xaa6017800b001a) (w 0x27432b86cf0662 0x35c06f80f901f6 0x1243648223040a 0x20ce06e882d04de)))) (q (q (q (w 0x20cc429c26d002d 0x76c0f1483380fa 0x21561a8891083c7 0x66e0a581470335) (w 0x1aba42ec3310e59 0x68a437c3fd07fe 0x220642988758266 0x2202443c0fb01b5)) (q (w 0x21544bc4881808e 0x166c15486cb074e 0x256436783ff0662 0xec364865701ca) (w 0x1fc05382050092 0x1b3442982230db6 0x1f5c05a869512a2 0xaa6440826f1066))) (q (q (w 0x17a43e8891f0879 0x215629383e10bb6 0xd444ba807f0c11 0x20cc42989510d9a) (w 0x266c364460984de 0x244442a83a7109a 0x1b3c1ff80e90c12 0x2d434a82a9110e)) (q (w 0x22044a887d70d9a 0x88c41980a704de 0x21d2154c85300fe 0x3a42cd4855808e) (w 0x1a943ab874907fe 0x11c08c88870ede 0x2d4137897b00fe 0x9ac411850d0176))))) (q (q (q (q (w 0x2134488459b814e 0x182436783ff01d2 0x1b3403f80a7110e 0x9bc05a86950176) (w 0x87c154859b02c6 0x20cc429821b0446 0x13844ac86ce8c13 0xec364865701ca)) (q (w 0x1a5436b86090092 0x2d40b381630d9a 0x166c053826f0176 0x86c111821f0552) (w 0x183a10fc83310a6 0x166e3eb84e18266 0x87e429807f043e 0x4c00585fd1171))) (q (q (w 0x17f603f82470406 0x1f5c10d81cf0be9 0x214c154821f0bfa 0xf24117421f9066) (w 0xeec33942a98202 0xeec34045fd8d5a 0xcc441746098ea2 0x76c101482f8a4e)) (q (w 0x21d6046859a9067 0x1f3a440c2dd0629 0x4c4b7487590ea 0x16a447c8d7111b) (w 0x11c04580dd04da 0x2246099841680b7 0x11c04580dd00b6 0x22c416405b90ea)))) (q (q (q (w 0x228e09982029133 0x40445185330455 0x33402d804f043e 0x16e43a8899048e) (w 0x16c451c0b51131 0x11c404405b90ea 0x78c114405b80b6 0x21d402d80470336)) (q (w 0x16e02d8855043e 0x25ea0cdc26d0dcd 0x248c488422984de 0xf2413786cd0d9e) (w 0xd441d180df074e 0x2c46b801301b6 0x92411780a70176 0x51c0fb81e3049e))) (q (q (w 0x1e6c046821f10ea 0x434134480980b6 0x76c07b8533045e 0x9a63cd821f0406) (w 0x10fc2ccc59909d5 0x1b2436784f10662 0x9bc36d86570dba 0x12400683a3074e)) (q (w 0x99413382290442 0x149c1a882690202 0x35c06f81db037a 0x80c12180dd0076) (w 0x1e6c43a821f011a 0x90c06e897900b6 0x1e6c046820310ea 0x25bc4bc426980b6)))))) (q (q (q (q (q (w 0x9bc4ac4855801a 0xdc18c48ab80b6 0x231c29f832f0ab2 0x16fc2ed83e305be) (w 0xffc1af843b0bd2 0x1b2434a86cf083a 0x1b4436386b10d9a 0xe9c14f826f0a4e)) (q (w 0xde1d083a511ca 0x13b422884b90dad 0xffc1f085df0c3a 0x1b5436686950d9e) (w 0x24343e6845504de 0xa6c14b8377117a 0xdc1a883690526 0x2ec05a8101009e))) (q (q (w 0x36c3ee80df014e 0x80c0de88750a4e 0x1e6c046821f1012 0x93201bc8ab00b6) (w 0xdc42a85598176 0x23443a880904d2 0x80a01bc05b0f36 0x343ee824711ae)) (q (w 0x32a1d2c08d074a 0xf3408a8181082a 0x87c11782290552 0xaa632384ea8303) (w 0x1b6c21d84f10b31 0x106c13787970dba 0xa4401680cb07ee 0x37c29380f707b6)))) (q (q (q (w 0x238a016c16d074e 0x5b401681010882 0x60408681110442 0xda40de81db00de) (w 0x2c1bb820304d2 0x37401d800d0746 0xe941a8808d01ae 0x21d402d879b006e)) (q (w 0x2234101402d843e 0xe9401680bb048e 0x21d43cd808d006e 0x3406e402d80b6) (w 0x10243a940378116 0x16f202dc86f0d42 0x1144377406f8ba2 0x6061ac841c8197))) (q (q (w 0x1fda134c1690b9d 0x9b434b437784da 0x105600780da874b 0x1bda20dc79f0231) (w 0x16c427441d84da 0x13ae09b81a080b7 0xd3414e459980aa 0x24015434b8696)) (q (w 0xd360b284b68057 0x17061c785c10629 0xfba2e7c2dd07c5 0x9449a45d18172) (w 0x5742554797885a 0x125624a847c8f3f 0x802318c3af0c61 0x16242a047cd8a1e))))) (q (q (q (q (w 0x202617583228b13 0x1ece22887b30a51 0x282426c84d0d9d 0xebc33c40a1843e) (w 0xebc33b484f8e1a 0xb4424f486f8dea 0xeac1d78682911b 0x1a3c1d6875e9157)) (q (w 0xeec33f48b19156 0x22c43a088b38e6a 0x19f41d68720916b 0x16f428b84ec9177) (w 0x5240d0451786b2 0xa9c420414d829a 0x1b92420c3910726 0x2406b48bf84da))) (q (q (w 0x249a474c0d91183 0x249448787a904ee 0xe0407348f187fa 0x23d6231894891e7) (w 0x16f2455c8ab1165 0x1f43e845bd884e 0x168621485a08fa3 0x2672147c26b051d)) (q (w 0x10a432741098212 0x22ce07489a88c9f 0x12f2486c00912f1 0x9bc1c644bd8852) (w 0x247e1358976871b 0x47a269c26b09a5 0x116c2f8411f8206 0x170621585c08be3)))) (q (q (q (w 0x242491c42312cd 0x10a447e4091884e 0x133e21384ce91fb 0x261231bc42b0c6d) (w 0xcc18c4927809a 0x24d621182a70662 0xfba1f4c3e905e1 0xbac164493b87ee)) (q (w 0x1cc419886709293 0x1954198869c92a3 0x11f40ea849e92cf 0x127e03f80d683ab) (w 0xc424b7c16b0965 0x73c0fd49758266 0x1f6e02087da92ef 0x13424bcc04b0a75))) (q (q (w 0x7ea4bdc4b3060a 0x4624c0c1330112 0x22430749858ede 0x1d142de8734931b) (w 0x267e2788742933b 0x7fa4d1c2dd0959 0x5a42ce49a9805a 0x26b61ac84e69357)) (q (w 0x26c63b784f10ee5 0x118408c49b38232 0x26de0e58118936b 0x1e124dcc37b08cd) (w 0xdec0f249bb89e2 0x21bc37241e586fa 0x93413289b686f7 0x441004265849e)))))))) (q (q (q (q (q (q (q (w 0x4bc4db81fe86fb 0x149c48e486f801e 0x11fe14f847e923b 0x26f600580090401) (w 0x12ca233c1cb08cd 0xfd24dfc97b030e 0x4d40fe43f585ae 0x24ee1a8893a9383)) (q (w 0x7fc1008131136d 0x271631e88669387 0x26d24e3c08d131d 0x1a324e4c21d0442) (w 0x273601289cb8a6a 0x462221c4430049 0x48c37149cf8d0e 0x1cc1d049d18e52))) (q (q (w 0x1c04013867893a7 0x9ac3c44027804a 0x27563ab81188f13 0x15d24ebc7630231) (w 0x48c3bc459f8b3e 0x9ac3d349d98dea 0x132e0b384ca8f4f 0x276e12681550321)) (q (w 0x26fe25984d7137d 0x7d24eec86f0401 0x17544ce41c38386 0xa9c16e8774933b) (w 0x1dd24efc319062e 0x6543ea86f10246 0x194610686508eeb 0x239a20fc041083d)))) (q (q (q (w 0x1ed428347d58226 0x1f4445a47b5933e 0xbec4c548e78a6a 0x25421e810b0b66) (w 0x1f142f785750b5a 0x19fa4c5c3b70762 0xc4c49889e18fa2 0x10c2498c5350e6a)) (q (w 0x13e43d444318be2 0x101c20184310426 0x192c3c888e71262 0x9bc0d381ab0cc2) (w 0xc4c3a086b70e26 0x14b43a185350e6a 0x14b418987b489f3 0x1ed63a08489042e))) (q (q (w 0x1d0c12c89ab0df9 0x5e429049318a5a 0x25413f810b0a06 0x219c20384330b66) (w 0x15d448785ad1036 0x1c4c3da83b70762 0xc4c3a086b70e6e 0x1b2c49887430e6a)) (q (w 0x1cf429681a509f2 0x25d2281c73f0a6a 0x140c45f89ab843e 0x13e43658535116a) (w 0x100c2d945038e7e 0x262610c898893c7 0x10c40bc84f10a41 0x101c20188f90426))))) (q (q (q (q (w 0x192c40d879110ce 0x1d0435b8713121e 0x1d0c29a87350626 0x69427c86cb1262) (w 0x106a218c73d0a5a 0x1bf40b4897503c6 0x140c218826b117e 0x1ce427c86cb069a)) (q (w 0xd3639f873d089e 0xa0427884330a45 0x1bf4078891e8837 0x26fc0da81690cc2) (w 0x8144ba88108863 0x24c42ba85ad04fa 0x1cf422784310626 0x1d0c29a87350626))) (q (q (w 0x10c61a6873f0a5a 0x198227cc7b50e7d 0x101c4c580f111ce 0x97c130810b0b66) (w 0x243c2d6881b0836 0x1adc39b87130aea 0xd3429687430626 0x1cd41db83b109f2)) (q (w 0x106e3a0873f0a6a 0x198227cc25f0c99 0x3c433f85038fa2 0x1d0414089890c9b) (w 0x276a3dac5350e6a 0x1414399846d0172 0x96437e84f111e2 0x22cc34f87b504a2)))) (q (q (q (w 0x15342d687910836 0x1b2c29485750c96 0x1cd418987410862 0x1cfc29687430a6a) (w 0x87c117434d869a 0x6744ba812903c6 0x1bf43658169137e 0xd34135826f117e)) (q (w 0x1cf4227873f0a5a 0x5a44df859c83c7 0x19fc06f8582869b 0x2d4474441b81de) (w 0x1ed613786ca8863 0x37c07484310d3d 0x1f8437e82831167 0x14744c984de91cf))) (q (q (w 0x17c228ec3130976 0x4cc0ce48f1880e 0x78e22881e29317 0x1cfa4c9c0250c51) (w 0x78e0f189bf8a62 0x276e20384030b71 0x1cca4f2c5350e7d 0xedc3ce49e787fa)) (q (w 0x278e20389e28f3b 0x1fcc326c0ef0c99 0x1bf44f287351326 0x279401287a29327) (w 0x20c10049e98b46 0x1b9433f813913d7 0x9842a38209042a 0x239c102828104be)))))) (q (q (q (q (q (w 0x27a445986b70e6e 0x1cec4f287351326 0x264e0f184530bf2 0x122e28383b70915) (w 0x204409a80c7131d 0x1cd420d827f040a 0x113c365873f0a6a 0x27a44df82590e76)) (q (w 0x26244f049ed83c6 0x1cfc33085350e6a 0x26fc3a089ed0356 0x27864f4899304b2) (w 0x67413f81351021 0x26c36581691262 0x1cd43a088b3012a 0x1bf439f85350a62))) (q (q (w 0x1adc39b89e913c2 0x114c2bb873d0e76 0x24c64c981a503c6 0x250a4c9c515133d) (w 0x3c42814943826e 0x264c3a045038fe6 0x8144e088109327 0x14124e0c41b04fe)) (q (w 0x7143f749e1858a 0x1a7c0d5866101fe 0x29c4e086cb0812 0x134c2a881bd047a) (w 0x148429184a50aea 0xc4c49881e30e76 0x262433f85031326 0x14c429a87350e82)))) (q (q (q (w 0x27a437e82590e7e 0x3fe39f83130c7a 0x10fa281c02b131d 0x148c4f183b713c2) (w 0x1e8c2f4862b0c76 0x204428186cb06a6 0x9fc0d28993040a 0x1cd44598281012a)) (q (w 0x1d0439f85350626 0x1adc39b8713137e 0x3fc4f481e30e76 0x1f9c26d85028c7b) (w 0x140e0f1873b089e 0x279a093c1270321 0x1294126863f0172 0x15d42c3812702aa))) (q (q (w 0x15042bd85030d96 0x20441068217133e 0xc4c39a88e7040a 0x1adc39b873f0a6a) (w 0x1a7c4df87410a2a 0x94412f826104c6 0x24c44f480ff0c7a 0x113c2cc40ff83c6)) (q (w 0x122a093c1e30e76 0x151c31587a90c0e 0x1b2c0d487a309e2 0x14d41898735024e) (w 0x3fc0d282750e7e 0x97c13089bf0e82 0x78c35b87370c7a 0x49e296873e81ff))))) (q (q (q (q (w 0x75207fc0ff0e86 0x6820a6c47d029a 0x4d426d8483001a 0x22fc13786cb0fce) (w 0x78c39d80ff0e7e 0x16240e440ff889e 0x78e0b289c88393 0x12aa245c04101b1)) (q (w 0x193448f44a58c16 0x98403381c889b7 0xa0404a84e9042e 0x19442d1887f11ce) (w 0x1cdc40687a3121e 0x19e18980ff0d6e 0x136a281c04b0ab5 0x1d0c29a87350626))) (q (q (w 0x136e37e873f0a5a 0x22cc11880670e85 0x267c29a873509b6 0x1cfc29685310e82) (w 0x8c609981a080cf 0x5e445444db8096 0x9fc29082a1027a 0x21fc1fe8403012a)) (q (w 0x243c4e285a30c76 0x1cdc20d899f0f46 0x1cd418980ff0d6e 0x19c29887410a6a) (w 0x14b43a186fd04b2 0x172c04d441b8e7e 0x100c27482a10382 0x243c4e2887f07fa)))) (q (q (q (w 0x96420d86cb133e 0x3fc35b87370dfa 0x1d0c29a87350626 0x1cfc29887410a5a) (w 0x21ec28e440380ce 0xc4c3d1862b0a32 0x1ccc2e8869e8837 0xfdc1fe840906a2)) (q (w 0xc4c07f880d138a 0x267c29a87350806 0x14b43a185310e82 0x4fc08545198e7e) (w 0x18ac31f89e30a0e 0x1ea43d1841b076e 0x146412f826104ea 0x69420188b3133e))) (q (q (w 0x1adc39b871300ce 0x1d0c29a87350626 0x1cfc29887410a5a 0x22fc023883e80cf) (w 0x1b2c13586fd02d2 0xd32201c06704de 0x9ac37e840308aa 0x100e033826f0d96)) (q (w 0x22d428cc21f12d9 0x17bc274843b037a 0x219c31d86430c8e 0x262a28ec42d0a4e) (w 0x12b40aa82650366 0xb5c273861f0c16 0x2e42e883f106a2 0xff420487330d3e))))))) (q (q (q (q (q (q (w 0x1d044cf851d07ee 0x22fc07f87390a62 0x100c39e826f0d96 0x9ac37e88b30a2a) (w 0x1cd207fc73f00ce 0xc3a07fc0ff13ca 0x87c3ea41b3808e 0x147645f80668807)) (q (w 0x98c34f80b50365 0x3fc033826b0dfa 0x1ed428e81270e86 0x4b424a406780ce) (w 0x49e2b884c081ff 0x372096c7b70ae9 0x129c1f14495814e 0xffc48b44a78a4a))) (q (q (w 0x13ee1b784fa8983 0x20d228ec57b0a81 0x7143d3457184d6 0x11d4160848c8af7) (w 0xedc21c42c188e2 0x9ac0ae84c68873 0x131e2d1827c891b 0x13ee27484fb09d9)) (q (w 0x151c2bb862708a6 0x55c0c845778a82 0x162622884ec8323 0x12b2261c6130985) (w 0x1746228890f115e 0x1e8a094c1291115 0x13c4357461384d6 0x189e10686968c3f)))) (q (q (q (w 0x1cba31ec1ab1159 0x10ec21e83ab0662 0x1a5e02581a08c9b 0x148a35bc1af0505) (w 0x98c34e47b587fa 0x1f9e153889c8f6f 0x19ba3f7c04b0345 0x193421d88118756)) (q (w 0x1ab44b388948c9b 0x1e1c4a88894906b 0x193632688350812 0x1c8a41ac85d0cd9) (w 0x10fc1fe883f8662 0xff44ad485d8876 0x162c4d7867690f7 0x225613786749117))) (q (q (w 0xe32407c123101d 0x1962454c1ab0066 0x9fc0d5866f041a 0x9bc36748b38502) (w 0xe04137884c917f 0x19c41fe8662909b 0x1aac131878491cf 0x117c22d8504922f)) (q (w 0x46c10282009263 0x25a24adc1950506 0x147e28f852305f6 0x20c01f81390f31) (w 0x245c13f47998036 0x25b60b384b292d3 0xcda036c06d013d 0x1dfa19bc5af0b92))))) (q (q (q (q (w 0x16140cb45af9112 0x14fc2b480b08b0b 0xf8c46383e08163 0x3a4078865487c7) (w 0x10e619784388a7f 0x15a610683ab0a15 0x1ab22e4c35911fd 0x8344c246278c4e)) (q (w 0x3a434e47f78fee 0x7141ac84ec9113 0x1ffa4c7c44f118f 0x264e3a386b90e2a) (w 0x1af43b4871b0ffd 0x2be05785428fff 0xe2615384510711 0x462056c0ad015d))) (q (q (w 0x5743bf40af82fa 0x5743be417d8e1a 0xb5c1f9499f8e16 0x26be077868c87e7) (w 0x1cba4dfc2a70eed 0x4624e0c67d0776 0xeec38649e58e92 0x19bc1dd865293cf)) (q (w 0x10ec21e89c10662 0x1a441dd87869383 0x279e4f3867893d3 0x27b634e84090e61) (w 0x10fc21d83fd12a1 0x1e1420486aa93df 0x27041fe89e893e3 0x1a441d6874293e7)))) (q (q (q (w 0x27be4f989ee93eb 0x27ce216878f0875 0x217246ac8d50401 0x27bc47387530c12) (w 0x11ec1d146099382 0x217614b83da88f7 0x11ea4f7c8f90f09 0x1e0223dc2b51016)) (q (w 0x752405c70f02ba 0x11a423d41d5801e 0x27de009860e88f7 0x21c215ac2b50745) (w 0xbac44b48718f46 0x27ee352811893f3 0xa5c174841907b1 0x2544204896687b3))) (q (q (w 0x1a341d6873e8833 0xca4192883493fb 0x19e41d686fc93ff 0x19cc1d6869e9403) (w 0x281609c83109407 0x36a49bc089126d 0xcc3974a07937a 0xc0c1f44a098cde)) (q (w 0xfa604689a88607 0x8f211dc26b0475 0x9ac11c423d84d6 0x220621488808473) (w 0x1e72260c4210981 0x9bc116479d884a 0x1e5e1358796845b 0x18f2093c45d024d)))))) (q (q (q (q (w 0x9cc407463d84de 0x117622e84c2901f 0x1dd2120c26b0481 0x109c4ef44c384d6) (w 0x194613686508eeb 0x4b2083c107037d 0x1084037412d84d6 0x6fe13585b480df)) (q (w 0x19322dac26b1341 0x9ac44144238846 0x109621284388c9b 0x145a21cc4290b9d) (w 0x108443d4427884e 0xf661b083d88843 0xc5a1f1c42907c5 0xa5c26245178662))) (q (q (w 0xde6432836706f2 0x131604680bb111d 0x1cb20c1c1830231 0x281a2e7c777126a) (w 0x213c37e487b811a 0x1bfc2008698909f 0x1d8402d89c49107 0xa9c3a549358ebe)) (q (w 0x1bf41d587009343 0x26a61d7868c8dfb 0x277e39d83af0d11 0x281e3b083ab0e85) (w 0x1a8a505c02d12e9 0x43c0944a0d8bfa 0x11ec0a481d48253 0x27520a4c9870b2e)))) (q (q (q (w 0x75641189850756 0x1e0c39f83ab0eb9 0x165e37e870c88f7 0x17c24c2c3ff0ea1) (w 0xb443d498789e6 0x283e0b1811890f7 0x1b62508c0ef0cf1 0x10448a4a1384de)) (q (w 0x554128838c922b 0xeac1d08066871b 0x3e43464a15874e 0x2866079849e942f) (w 0x18a613786290459 0x1ada2c4c3590b11 0xcc432d46b7842e 0x20fe41f86629437))) (q (q (w 0x287607880ef0ca5 0x24da40ec5271039 0x3dc06d4a1f81fa 0x9429a88ee9443) (w 0x142c1c3847291df 0x47c0858489042e 0x8f40ad81570a86 0x71c3d785fb0f22)) (w 0x20742d185a70382 0x39412b81ab110a 0x23f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(11,1490998),(14,7711639835105849180297),(16,95663820357678),(18,1835103),(19,554653358258817627955743113248),(20,1116992771535577142),(21,11812593815),(22,14429921343),(27,14430036122),(30,96768768655505),(40,132505044328590),(41,623994626214584615929455706284),(42,15503999119),(44,139102919409821),(45,1135030266030686301),(49,1630361895557636173),(51,1753174),(52,703177750965524787600633831443),(54,55617266144289887205113992),(55,29319845736440270485192726),(56,116560246309013),(61,1252084812672589842),(72,1540281106246066246),(74,11806479223652149010464),(77,14315123789751940145186),(80,7969714099905612644415),(86,14942272563558670942235),(87,1026919682966642856),(88,19949415999091713996111882),(99,127008760971415),(101,1035927977034801206),(104,120410886193306),(113,1121528813870399654),(115,14631485535),(127,1121523315976298665),(131,247607957310063223078939590666),(132,3652689537967054798858),(133,14905419600110310195234),(143,1349335297463551118355169474428648789679226897),(144,13208413748962376736809),(146,1324114368627277863),(147,32947139636544433371283490),(148,837770698043023529),(150,423371354281426970),(160,113652309244507546731610184),(161,2072671),(164,9150666051479267893455),(166,74962256293718159898493070),(176,2150183021712667094620374800023562),(187,212523165492200682788326650029407069528578917757329434),(189,120409073909910),(190,9150639005135377129515),(192,29319808829440770737152026),(193,1067478468093370536),(194,842269349196808334),(200,91276187042908412123127846),(205,119858981978175),(217,12282355866),(219,131953275027600),(220,123709890445454),(223,940939013525403954273120116765),(225,93694038682141518159069203),(228,2028384577732141402395546015252498),(234,74961665921321318558793817),(235,132503365976118),(238,102816485294234),(241,75264303263144142135746731),(242,7859263338288086687922),(271,12416393279),(276,810743601982406719),(277,136351858475160),(278,1441182670238515217),(280,100617126535310),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,1026944424931295389),(288,423370803921633306),(290,1639378441399312428),(306,68915671624569631903293594),(308,8670987648019868377263),(312,102266863534223),(327,1441184319908610073),(336,111838108835818465202454612),(340,227056936435762),(341,127008761307319),(342,127558852665527),(345,1026938926769209543),(346,1040450275608486038),(352,108816532174561988472799270),(356,8412701699742960402574),(359,72543814295617704243101838),(361,7711671379547378729110),(362,128107534688406),(364,247615514018881117783834509330),(369,16979968046),(379,100616052613262),(382,14020088505352482938909),(385,128657693171867),(386,129207784546474),(387,932353985322532959),(389,2039903),(391,12282183822),(392,12349530278),(393,1974367),(398,1058448728514674830),(400,968388282987135121),(411,247613398288011824690650169360),(413,13355924648406880313355),(414,1026937277300465809),(415,1026944424327389391),(416,14631510227),(417,91277699689437103546294314),(421,1026944424327389329),(422,1135036313881764015),(425,14905419600110645796898),(429,120410617757883),(432,1085496717980950733),(440,1666400589724794962),(443,819754099772031039),(444,1053962723690922138),(445,9150548930945954291766),(446,109413756493990),(447,6899906536318566621334),(449,37783396402912796535611442),(452,32342566095828767451004966),(453,119861197455510),(454,6973639401789924311054),(466,100066027626524),(481,1121521666105204940),(482,1026938926232289433),(487,119861130412127),(490,1121521666105114777),(491,1026944424662892697),(492,9298217483321558614221),(497,856684733725584296523751243802),(500,118209782366271),(505,990912328638873675),(506,120410617364555),(513,136351858401343),(521,13892796566),(522,11208491150),(523,56524034363536096271450254),(524,76169927396920719559073873),(525,40046563386632417214437304985979387936),(526,138550679928895),(527,132502896590993),(528,4612208489316584243260),(529,7140032177226189398194071995605024),(530,12987052816778924777545),(531,3615971714397513334806),(535,1008892086827352125),(536,12550668445),(538,127008090284182),(539,102816552403098),(540,12765628834750780792858),(544,1058469622188712090),(545,14832771167),(547,14832787611),(553,194620672491619),(554,1884387),(555,1917155),(558,37480722140563735033741346),(563,9298262511619103187123),(565,1855517135095595040),(572,15235342503),(573,1117024664017354841),(575,1040455769877454919),(581,96218006110353),(582,3948026603128125538351),(583,102815075901590),(586,10067492891),(587,1117024664621465800),(588,1117024664621465768),(589,1080992019110232232),(590,1117020816129196200),(591,100616052621465),(593,1711436585663037499),(594,1914089222441812010),(595,63145347823023719496319548222385512474),(603,1085496717980573866),(606,31133197558862717653696538),(608,12765583798204147130397),(609,747786514375139103323181146126),(610,968376736504144027),(611,1855517135364096048),(612,1139539913509396685),(613,1139539913509134509),(614,8670987640872774353070),(615,3394610785512998879258),(616,1135039063399170220),(617,563001634427650090),(618,119861197529238),(621,113811735838895),(624,102266863739030),(629,127005405601934),(636,15089999657227509891106),(637,112443752373287389384572978),(638,12282306713),(641,1053956124741853350),(646,837768498281513018),(648,120409074057386),(651,100948885029553636389298190),(652,100617260572735),(654,10884029392041627942946),(655,63140865388218089759925032312006836290),(660,28454928446),(668,1751936541212688394),(669,114363102060686),(670,1769950939722170378),(671,85771571437601),(672,14315123789751604543522),(673,1823994135250616330),(674,1842008533760098314),(675,15089887040847405711394),(676,123709621977230),(677,3449191),(678,3481903),(679,2810167),(680,3547451),(681,18740564079058765385826326),(684,120409141239978),(685,1053944579131490446),(686,1085463728604979342),(689,1026938926433222798),(690,3547417),(691,3186971),(692,13872496536165609562167),(693,3514653),(694,3547421),(695,14499591230488700059682),(696,1414163272303042586),(697,14794739135668052885538),(698,28991799358),(699,503638508511075218679651362702857299361826),(700,229255959691314),(701,423371354281533466),(702,15503917271),(703,828762947891413043),(704,11745362070),(705,11745362073),(706,3468267134875634810894),(707,3547439),(708,13651072556336153288754),(709,136349642858551),(710,1666400589724663858),(711,3449143),(712,3449175),(713,3547447),(714,28714165183879958476595226),(715,9150593984536695742522),(716,127008761053359),(717,102266863534143),(718,11812593834),(719,3468267135425726201894),(720,100949254004974105169363023),(724,255044362147287244147764895758),(725,123705595478158),(726,3547457),(727,9150639005139001606187),(728,247613398103517356855681761290),(729,14942313105852063088706),(730,423370803787333661),(731,100617260548239),(732,15052993570294320398402),(733,14497276102),(734,1540281106246066198),(735,3383631),(736,26599578134329822517215302),(737,3481935),(738,3514703),(740,4612122917624860983358),(741,3187027),(742,3383639),(743,827016490278240970144882221073),(744,3948067154217476276266),(746,3514711),(749,3383643),(750,3416411),(753,3514715),(755,11806195462790361382941),(759,3514721),(760,2454431560583041301546289728946210),(762,100617260753049),(766,9150287705671201398812),(767,123709487792271),(768,3481959),(772,58491143595840572172175143682689450016),(773,3481963),(774,2974031),(775,102266863665302),(777,27716730939),(778,1053945129088696474),(779,125358755668143),(780,299616551934922590019721297952),(781,1121496924475826326),(782,3449203),(783,1134992876125462556),(787,1116992773615460380),(788,423369154452783121),(791,114363102445743),(792,36574286111353832382849049),(793,37783396371373855517114400),(795,31133197558862717653696526),(796,8634058125577939419334),(798,11806461172968749006865),(799,4612208495364099768382),(800,102816753819802),(802,127006881923177),(803,3383667),(804,15503671479),(805,28186492990),(806,1396148323836420118),(807,3800439155134609088574),(808,544987235649716256),(843,113811266068646),(859,11806461176816637050897),(894,8265105217604838694970),(954,827014676888993628745944915982),(964,1396148323836420134),(965,113813011112078),(966,423372453860212768),(967,1117024664016846937),(968,3449209),(969,36574286084318489246892064),(970,9150593986187708997784),(971,37782510941183409924735008),(972,1040445325658235025),(973,12215238719),(974,12987052816778052313120),(975,13355929156955920621615),(976,299616551934922587820161171488),(977,27716730942),(978,1544801199621603384),(979,423371354281492506),(980,4464634535077439062072),(981,3579091739248066805792),(982,3579091737048506679328),(984,240188780772735502628699062304),(985,3948067154217207840806),(986,14020088509750865256508),(987,927827293534535741),(988,100615380738099),(989,74962256293719262832951494),(990,118761685909711),(991,8412692695292820635790),(992,101167352111254),(993,1080983767806124125),(994,28723363902),(995,1085492868750647503),(996,131951864815675),(997,114363101986887),(998,1121524412602171542),(999,12483739711),(1000,1253521),(1001,1040440377856114857),(1002,136351858401432),(1003,12483674175),(1004,1013423728900579470),(1005,123706803404945),(1006,118209782169742),(1007,1396182408629731366),(1008,1441220604195176496),(1009,2629947),(1010,127008760971335),(1011,108202661326189092844003375),(1012,132506184548448),(1013,11806479191216354689056),(1014,123709487784078),(1015,113811198918822),(1016,113811198836890),(1017,1441220604195110944),(1018,1441184870067208224),(1019,9150404814659709632569),(1020,1715905546915610656),(1021,118761685434511),(1022,3416379),(1023,72538648572195291275821096),(1024,837765749569536142),(1025,113813011087535),(1026,118761685516438),(1027,3383607),(1028,1058466322915647630),(1029,9298212957725321977899),(1030,522471439153643582),(1031,3800452647788931833870),(1032,9150233632238566301712),(1033,1040432131183337622),(1034,9335079442422691348680),(1035,9150593984536427307062),(1036,2892119),(1037,3416445),(1039,1117015865104793657),(1040,113811266068650),(1041,963869287847886934),(1042,14315123807345938333762),(1043,1135006073687965820),(1044,3579091739247529934880),(1045,120409073827982),(1046,11745312918),(1047,240186966904296145429062623246),(1048,113811198787734),(1049,833266548525547670),(1050,1080977169931051089),(1051,9187446931491174793366),(1052,29319698112943136233275424),(1053,96218677100583),(1054,1135030815182258254),(1055,8043708236831950323793),(1056,846820508149031752095234646038),(1057,138548934582331),(1058,4612109390880442679325),(1059,1035930179346415677),(1060,1135002774078464046),(1061,1053965465020031072),(1062,9150593962539953610815),(1063,9150548933144977547322),(1064,1080987070167130256),(1065,1491007),(1066,119861197062287),(1067,127007553347726),(1068,120960976576539),(1069,120410080493651),(1070,9150593986187239162008),(1071,8634058125027915120782),(1072,86321998798998),(1073,118208037339289),(1074,1053962723422486682),(1075,1711436585998450748),(1076,37783211921947516931080224),(1077,37783211921947516662448157),(1078,8412701704141611303112),(1079,8412557571909225906343),(1080,4464580491881910616120),(1081,120409073909902),(1082,14429929535),(1083,963883579619401744),(1084,247607957051759260403119570954),(1085,118209782218815),(1086,837748151007264784),(1087,3416435),(1088,12322906976431257542726),(1089,8043618171438351753274),(1090,1441184319573041169),(1091,123705327009934),(1092,927827291655487521),(1093,136351656902713),(1094,1117024664621293736),(1095,119861197201558),(1096,6899906538516851638414),(1097,120960977617083),(1098,95667712679960),(1099,1058470170803519662),(1100,14429839514),(1101,1062978719844098255),(1102,13208332681418425950255),(1103,3121467),(1104,13892845718),(1105,118210050777245),(1106,1058466322848465038),(1107,37783396402912796736946231),(1108,2914855805465093472273),(1109,1008923974476701785),(1110,11806461176817576706080),(1111,3416427),(1112,1117015863091470423),(1113,792356585258722878209776803872),(1114,1117015867252736089),(1115,8265073678665901080719),(1116,118761685827751),(1117,7896134288640320413774),(1118,118211795869846),(1119,123156980039743),(1120,10738679951),(1121,1062978719843696715),(1122,1135020363916157006),(1123,13651032017342168522807),(1124,131951059410991),(1125,131953073455153),(1126,1013423728900710542),(1127,13892903066),(1128,1026944424931451080),(1129,1058469622188753101),(1130,968389380955103382),(1131,14430126247),(1132,114363102478511),(1133,114363102478503),(1134,118761685573782),(1135,120410617782426),(1136,1080963428250878096),(1137,1026944424662982860),(1138,118211594543254),(1139,9298140877039728304144),(1140,1310874),(1141,13872514559909296537625),(1142,963883581632667694),(1143,14362984543),(1144,170161290163813531935665755039884986646562),(1145,14630510679),(1146,1080992019110232231),(1147,8265082711149895884847),(1148,4612231005665252327480),(1149,3468402267056396288026),(1150,3948017612972844769342),(1151,4612122917624525439038),(1152,8634067138824709456076),(1153,11806479191216153165853),(1154,120409141239986),(1155,129208120205519),(1156,247615514129579597174357114890),(1157,13893034144),(1158,14430126223),(1159,27918057534),(1160,29319845736440270149648410),(1161,1139539913509298381),(1162,96217536315537),(1163,138554572505149),(1164,120407261945998),(1165,118211392774289),(1166,106389936675052950703570969),(1167,563001634427633696),(1168,37782510954694209008042013),(1169,12618009843415447429145),(1170,4612122917624927993888),(1171,1053962173465280687),(1172,10335993889),(1173,3468267139824309649430),(1174,36573474423075646063656985),(1175,14497276114),(1176,206716307021912),(1177,13960339658),(1178,5111781306087595876900753174413372),(1179,12282232977),(1180,12349530290),(1181,120406858768467),(1182,824256049930616982),(1183,109413689344166),(1184,15571149026),(1185,127008761307311),(1186,114363102445735),(1187,7895990143215137570841),(1188,8670996655768945770638),(1189,14429716625),(1190,15975159617400802197518),(1191,8707921672962785788108),(1192,9298086833846011830353),(1193,1950092727538876448),(1194,1040450275608510671),(1195,36574286084318489246695449),(1196,15100919854),(1197,6491118844266153455190125421264910),(1198,1950091627758747680),(1199,12282232986),(1200,13892845722),(1201,10738647067),(1202,76171182131347190535807180),(1203,7600761199081552486428),(1204,96723363809133160227602464),(1205,259998239548003133278107533346),(1206,1062978719843836077),(1207,8707921672960638042284),(1208,12282232974),(1209,13960339616),(1210,12349530287),(1211,6863017558368784269462),(1212,114363102257303),(1213,9298240006267967209642),(1214,130306826453197),(1215,113809990828177),(1216,101167352135855),(1217,118761685926041),(1218,9150566911255912357917),(1219,2454461271749148072789298374869026),(1220,11806461196059500052505),(1221,100617126535338),(1222,12483748006),(1223,13651612981694099316791),(1224,1044962121573015718),(1225,539769061058762446553242501160),(1226,8412701696994047139994),(1227,129207314809039),(1228,15503851727),(1229,118761685901462),(1230,129665559276916373820473366),(1231,1080992565912002603),(1232,8486484108109022879815),(1233,13355924648408021327914),(1234,1013428126947156118),(1235,15100985398),(1236,1080947481573531735),(1237,100617059246143),(1238,1666395640378908759),(1239,131951596675105),(1240,138555109974133),(1241,9298276004824792498293),(1242,124806650757288),(1243,8412557571359201657000),(1244,138554908500148),(1245,138554572218485),(1246,12349530255),(1247,1080990360245231687),(1248,7140022261010161706769271583637536),(1249,69823878640316744065187990),(1250,4612231005665520762940),(1251,1040449723772100783),(1252,1121521114201645228),(1253,15100739608),(1254,10201325592),(1255,810742502202212376),(1256,8486430115490425069607),(1257,118761685925911),(1258,1008905284121591904),(1259,1035926881885814886),(1260,9150620988537844391975),(1261,123315045737123898500644930),(1262,8412557571909225906326),(1263,8486466127797655748697),(1264,13872496542762075299913),(1265,122408351372412926619615298),(1266,981883686357368922),(1267,9150422813660022513722),(1268,9298275989428407902297),(1269,101167352037529),(1270,9298086840441269624910),(1271,76171181617864256455688248),(1272,1135039057962475613),(1273,871584749912845576394383261728),(1274,9298122867041077305433),(1275,109413890711702),(1276,8670987648569691291822),(1277,810742502202245148),(1278,1080981568514433113),(1279,8855328947281171587153),(1280,7896044216647773003834),(1281,7895909108658951888924),(1282,15503655095),(1283,9298167937122211668057),(1284,9150512881256066572303),(1285,118209782341695),(1286,9150593952648576835612),(1287,8412557569709665771688),(1288,837753100084658209),(1289,16107552831),(1290,945838393240854617),(1291,131952201048088),(1292,100615851294873),(1293,6862837367098044964922),(1294,83572548182049),(1295,15100993681),(1296,123705595445390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520105,get4 s2520105 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520105 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1e44287e30479 0x22843078013060d 0x23bc02480dd0176 0x47c33643078112) (w 0x1c6c3b487830d56 0xe1a08fc70b0d7a 0x19a4353884702ba 0x1df436c811f0e0e)) (q (w 0x1dac471411f9196 0x11ce0998502870f 0x24bc1d183630565 0x283a159c02511c6) (w 0x140e0d081a30296 0x23c01282710a91 0x17fc06e4549860e 0x23722fdc0250176))) (q (q (w 0x23c2fd860f0a92 0xcfc4994307860e 0xc1c073433f804a 0x1d3c214872c81cf) (w 0x23c18384d50853 0x39e012853501ce 0xc1e3a0842b0e5d 0x154a2a4c44b0049)) (q (w 0x1fe429045538a4e 0xd4415445fb8a4e 0x238c28488d30c56 0x1632154c025074e) (w 0x168c1d0864706a2 0x37c2a9827f00e6 0x71412c82a9089a 0x83427880250a4e)))) (q (q (q (w 0x154e17288e28553 0xc7a2ffc20d114d 0x238a1cbc3ed072e 0x1dac14e42e785ce) (w 0x26ec48b879287db 0x9407b80df0a4e 0x245c07086328db3 0x23a23d7c68d0f0a)) (q (w 0x39432947e38176 0xf2c3d786aa8ff3 0x1ebe29383a7004a 0x2dc06b839911bd) (w 0x1e0c01283870f5e 0x9429a8428870f 0x11242c583870733 0x39c2978535002e))) (q (q (w 0x5a1c3c0250796 0x1eea214c0e7041a 0xa8422887770576 0x17ec17f88250b96) (w 0x1da43be89bb10ce 0xf741c0876b0e36 0x1694323881b08ae 0x149c48182630b46)) (q (w 0x1b641da83bd0f0a 0x9407d868d01be 0x33606683ee8543 0x14d407b82a10d55) (w 0xe1c2148025089a 0x260c1f380d68543 0x37c07086870102 0x1a9413189b110d2))))) (q (q (q (q (w 0x1034208829d0ee6 0x149c15083f7081e 0x14bc1c38429004a 0x14d43c142a1804a) (w 0xa8615083b5804a 0x2ec220886d07dd 0x943b582a90e16 0x33606683a08553)) (q (w 0x14d407382a9002d 0x1c3a154c2a1004a 0x110405380bb0b2a 0xaa43b986af053a) (w 0x37c07380170852 0x1134066836301ee 0x3361c382a1004a 0x39434387d10ccd))) (q (q (w 0x26c4131886901c2 0xa7429387730d4a 0xfdc207840d0822 0xed42148025019a) (w 0x2452066c3990286 0x111c06b42a18102 0x1cc2040c0811306 0xebc33e42a98856)) (q (w 0x37c07d8793070f 0x2ec125825111d2 0x229c1c186fb037a 0x10ac10688c50e62) (w 0xc1c2978067002e 0x9429380cd079e 0x3ac32a40cd81ce 0x222c481438381c2)))) (q (q (q (w 0x9429380df01f6 0x245c43443b581ce 0x18ba1dec52709e2 0x10041de43cf856e) (w 0x14d435587850e9e 0x1e0c1dec0250a5e 0x37c07b80fb0b16 0x9407380170a6a)) (q (w 0x8341c183bc87cf 0xc8a1dec0e7002e 0x1e0a181c0d90606 0x27341818043077a) (w 0xf9c226823f0102 0x2060128535019a 0x142211fc7f90ce5 0x9429a852f1376))) (q (q (w 0x19b4075868c877b 0x149c4658283081f 0x1efa220c0250a6a 0x941e080db0736) (w 0x18d42d684408737 0x39c00b858b077a 0x1b6c07585a88883 0x1104347866f0ef2)) (q (w 0x162c1cd802f0086 0x2041d383cb079e 0x14d406684570292 0xf9c01280e7002e) (w 0x20601285350ed6 0x1ef41e082e7067d 0x1dac01280cd0102 0x332040c0250a6a)))))) (q (q (q (q (q (w 0x154c1cb41498f7a 0x14d43b588d10292 0x20606680250102 0xc8a0a4c07d1141) (w 0x47a067c3f1019e 0x37405380bb0ab6 0x12419280110026 0x3f406782eb1332)) (q (w 0x94468853501ee 0x334040806711e6 0x14d43b580cd12e6 0xf1c3de4081804a) (w 0x23cc040802500ce 0x26ec29140cd8732 0xaca067c785122e 0x33414a82910116))) (q (q (w 0xaa43a1411f8102 0x1a7c215869c8553 0x27343e888768567 0x10a443480e101ca) (w 0xfdc20882b304c6 0x13c406680250a4e 0xfba173c11f060e 0x229c37d80bb06ce)) (q (w 0x19c00b842b041a 0x20414980e705ce 0x47c1548307019a 0xc8e45386fa85cf) (w 0xb9e012852f05cd 0x1a3419fc3af0db1 0x19c3c1802501f6 0x222c08f852f0a6a)))) (q (q (q (w 0xe5e073802501f6 0xef4316881b019d 0xc4c08f8067075e 0x334012841107ee) (w 0xc4c073888b0f06 0x1243df40cf939a 0x94067844d0596 0xb9c04082950526)) (q (w 0x12418140cf872e 0x11344cc845512ca 0xc4c0a180cf07ae 0xa5406682e7072e) (w 0x20601280810522 0x39c372842b0dc5 0x19f4215867e819b 0x47e15b85ba819f))) (q (q (w 0x20601285330101 0x149c43541438886 0x1dac471811e8527 0xe6408fc3450672) (w 0x23cc0338081004a 0xb9e2a480808597 0x1aac33680e50525 0xfdc20684110696)) (q (w 0x2012149c081004a 0x2dc06443038116 0x103c3198251122e 0xf04471834b0612) (w 0xa4c18183a70796 0x1bcc3c1820d1376 0x39c01285270626 0x32617382cb0102))))) (q (q (q (q (w 0x324149c5350ed5 0xc4c3c240c9804a 0xc0417740c98192 0xb9e165808107e2) (w 0x14cc012852f0191 0x17fc06640c9804a 0x19c21586fb0192 0x50c16582e70176)) (q (w 0xaa20a1c0c9060e 0x32401281430a5e 0x1a342c5833e8287 0x1e0c064873f01f6) (w 0x941a280e70de6 0x1bca173c1430102 0x2040128345041a 0x21cc38542ef81ce))) (q (q (w 0xb9c02482ef114e 0x1cfc18682cb107a 0x39c37987830192 0x940408143068a) (w 0x9429980250a5e 0x10ac107832281cf 0x3341548067060e 0x32406741438192)) (q (w 0x1f8a0a1c30b0286 0xb2e0408025088a 0x5540b488a911d9 0x1c842c681bd049e) (w 0x1e4c2d183af0c8e 0xacc43b8263076a 0x149c06f80f701fa 0x33410780e7004a)))) (q (q (q (w 0xaa43f1830709e2 0xfbc1a880c9019e 0x50c1cc80bb0596 0x104a066c0250a66) (w 0x47c01240cf8116 0x33447980670102 0x25944838454823f 0xd1419c80e7023e)) (q (w 0x2060408025019a 0x3ec0a480c911dd 0x9429780250102 0x2061c1823e804b) (w 0x32633c80e10d31 0xe8a066c0250f45 0x198a073c00d0012 0x3c4335411f81e2))) (q (q (w 0x8fe13587ea8287 0x1d6a154c0ef0d15 0x3ac33241438286 0x1612159ca1d0d06) (w 0x1d6a165c0250246 0x39433142a98552 0xbbe07486a085cf 0x1cc2181c88b0505)) (q (w 0x48c32c43078f6e 0x4dc01e43098cd2 0xc2e05a8862807b 0xc4e15d81370905) (w 0xc8e3bb81230de5 0x1cba19cc02511f5 0x9430c433f918a 0xd2e012838e868b))))))) (q (q (q (q (q (q (w 0x10ea1c1c025087d 0x941f0438f804a 0xe6601283de872f 0xe4a1cdc0250879) (w 0x941ca4393804a 0xe460128390872b 0xc5a1dac02507c9 0x9418c4317804a)) (q (w 0xc5601283148633 0x211218dc0250635 0x943d543bd804a 0xf1e01288f88783) (w 0x24b21e5c0251255 0x943d443cf804a 0xf7e012857487af 0x243a1f0c0250c95))) (q (q (w 0x943e243e5804a 0xfc6012852887cf 0x902206c0250c61 0x940df4241804a) (w 0x10460128612837f 0x247a010c0250041 0x943d64429804a 0x10ee01284d28857)) (q (w 0x203221ec0250f65 0x943d0443f804a 0x110e01285b48883 0x18fa222c0251051) (w 0x944e24447804a 0x113601287a68893 0x129a269c0250ca1 0x9424644a7804a)))) (q (q (q (w 0x149e012878c891b 0x167a294c0250ba1 0x944074549804a 0x4b6012812c8aa7) (w 0x27ca2bac0251381 0x942bd4585804a 0x165601289ee8af7 0x21022cfc0251269)) (q (w 0x9428b45a9804a 0x16d601286088a2f 0x24822e5c02510e1 0x9431445d1804a) (w 0x9601287b08bf7 0xc6c19680311211 0xcb615382dd0b42 0xdf22d0c5d50725))) (q (q (w 0x1dd439e437d8026 0x2442a45ff85ba 0xecc1dc85b88c13 0xee6047899a8767) (w 0xfee19583fb0735 0x7fc1d081e11371 0x2e413241e18a56 0x4a60a581288173)) (q (w 0x35a132c5e90705 0x186605a861381ea 0x18a62d6858712b5 0x8020f0c1e10a25) (w 0xe8c0f082cd11ea 0xe0a0f0c3d10446 0x94c13e42cd8be6 0x56c2a1810b040e))))) (q (q (q (q (w 0x6540c9811d02ae 0x47613685ad0b0e 0x131a13ec81b07c9 0x57412044c7819a) (w 0x73e0ef81ce8be7 0x77e06e88b701ad 0xc72247c0f7091d 0xcc41cd462d8266)) (q (w 0x18d642f83268c63 0x13b427381d30391 0x3424041c984d6 0x18fe09a848283a7) (w 0x192e04584c50401 0xed2328c3590671 0x89408c465986b2 0x7143854225844e))) (q (q (w 0x12f40178494844f 0xd641ca44958c6e 0x7e00f8538897b 0x1b7a235c0cd08d5) (w 0x130e26187070aa6 0x1a8a31bc359072d 0x8236cc7010bce 0x3ac2fd46e58f36)) (q (w 0x1e3630e83e08eeb 0xc5a3c9c2a508dd 0x15e41f245ff8bfe 0x1e6e4a983de8af3) (w 0xfc23d0c3fd071d 0x4dc3f747a38c16 0x1ea609f896a8f4f 0xf9a3d5c1e90581)))) (q (q (q (w 0x10c19247ad8b8a 0x1ec61fe84448f5f 0x1bc41ac82dd0769 0x14923d9c6e70dc6) (w 0x37c293427d84fa 0x1eee20484448f6f 0x1ef607282570a4d 0xa9c2d0c5a107cd)) (q (w 0x9f612c827c8f7f 0x1252223c4f1088d 0x11c281449585ba 0x1dac3e081cb0266) (w 0x1f1604481330406 0xd2c3f5c5d507cd 0x1e8e3d184ac8ff3 0x49a402c20d0e19))) (q (q (w 0x71412042ff85fe 0x153e2a7864c8483 0xc723c5c2eb0f15 0x20360b4819f028a) (w 0x7fa407c0df01b5 0x1c8240ec21b0396 0x1c8c39587290b12 0x20a64258758904b)) (q (w 0xe42329c3ad0ca5 0xf842c883c11276 0x2106298875c907b 0x12d225ec2a70979) (w 0x9bc4a3484582ce 0xf9a423c895117e 0x27f43ae484b84de 0x119e233851290ab)))))) (q (q (q (q (q (w 0x195241ac8350eb9 0x5a4259485f84c6 0x21ae037874e90c7 0x21b60a386410231) (w 0x29c05a81810d29 0x104a438c26b0d8a 0x1b32439c24b03f2 0x3bc43980bb10e2)) (q (w 0xb433a88470d96 0x10b413586c5043e 0x21c4295884c90e7 0x1a54074864b0d96) (w 0x1b1405d80b50d9a 0xc3a426c42d04d6 0x21cc42688778092 0x1fc20948738d92))) (q (q (w 0x221404481de910b 0x9ac3628267085a 0x1b2c423887083bf 0x213436683e9043e) (w 0x3a40ef80bb0486 0x10b443982670d2a 0x77e364826b0d8a 0x77c121c52f0d9d)) (q (w 0x11c409f81c883bf 0x12ec4b686d708a2 0x5c42928069050a 0x1b6c10e82291092) (w 0x51c08d867511d6 0x7fc1018205043e 0x1b0c13586c50d62 0x1a5436e84010da2)))) (q (q (q (w 0x2124292406986b2 0x114436b84b30976 0x1a40de824709da 0x18043c8861d0c76) (w 0x177c2ed85ad0ada 0xd641cb85e50bc2 0x1b7420084d50d96 0x115436a80db01be)) (q (w 0x22402480b50d2a 0x1b0c05380bb0d9a 0x72034c26b0d8a 0xc9c10f82d302a2) (w 0x281409c8481002a 0x1a406d89990572 0x7636180890092 0x7420980890d85))) (q (q (w 0x9b436186c903be 0x14d4385401d84de 0x14d43e2406984d6 0x1a600e885300d2) (w 0x26320a3c08910a5 0x91c4c041c98266 0x40409987ef043e 0x20c406d81c9016a)) (q (w 0x740268853028e 0xbac05e406980d2 0x4cc0d1837f02de 0x15c46c804d1062) (w 0x13406d80f50362 0x13403482310112 0x1bea034c853003a 0x74429826b1122))))) (q (q (q (q (w 0x7402380dd00d2 0xc9200ec8530112 0x2512034c3270602 0xeac1c741478026) (w 0x6c61d5838282df 0xc420d9c0bb0365 0x60a0efc12f0442 0x59c25b418388ca)) (q (w 0x99e13983428463 0x179a169c82f0039 0x13241ec430184d6 0x58608281608687) (w 0x1ea21bfc26b0f79 0x9ac13e43d988b6 0xfa613788b284fb 0x18a222dc26f12d1))) (q (q (w 0x9cc165447184de 0x78604381e08597 0x20b2264c00502a5 0x2dc43045e180fa) (w 0x18a603983908bcf 0xd12361c3ab0689 0x26843994345841e 0x280a2ffc5ff0632)) (q (w 0x1b1621589f50f76 0xf02364c0cd0bd1 0x1a0220cc42b0832 0xe6c1d689f507fa) (w 0x1c023d4c3810706 0x13444a747bd9422 0x16760b2859c905f 0x1b7a0a2c1451279)))) (q (q (q (w 0x8343c14805900a 0x1b242c248318de6 0x1b26106823e8b0b 0xc6a426c15d1345) (w 0x1cc2306c9a30c1a 0x98c387486187fa 0x1e1a421c8430d32 0x2184391487189a6)) (q (w 0x21ce153834a90c3 0xb2a442c0f5126d 0x60c25c4891805e 0x6f440941838962) (w 0x204e227845509da 0x1cb2453c0130639 0x26bc1c748a9937e 0x1bbc03b86889167))) (q (q (w 0x199245bc8730722 0x14fe29f86a301ca 0x276a462c8cb0a4d 0x23461c78383065e) (w 0x8e4011817302c1 0xb0c0bb41618476 0x1bc4456877e82e7 0x22b616e831682ef)) (q (w 0x4b2469c1ab06fd 0x16243bb48df82ba 0x23b639f874f0efa 0x37407d87d51379) (w 0x1d7a477c08901ae 0x19ba479c0e90a5e 0x20fa47ac75f01e2 0xf04215896707fe)))))))) (q (q (q (q (q (q (q (w 0x23e610c8672907f 0x82404d81910a81 0xd41654191840e 0x1e40e142cb82b6) (w 0xbd417d84a88387 0x19cc074868285eb 0x3bc07086a285f7 0x114438344a985f6)) (q (w 0x32c37848fb8e12 0x241e1d5842a8197 0x68c484c0130c69 0x574133490f809a) (w 0x247e2e2831a84cf 0xd5c4d180230b61 0xc6c17a82bd06be 0x22b447e84510872))) (q (q (w 0xfc430585c305ba 0x27aa15ec3e70bc6 0x97422442f58446 0xcc4076842a86af) (w 0x2dc460891881db 0x16c606f890a86bf 0x6f43c6c78d09d9 0x18b6025862c915b)) (q (w 0x8ba460c0bb10ed 0x80400d814f0396 0x10aa00ac0150406 0xc4200dc75d08f6) (w 0xebc213414f8a1e 0x6f43a7878300e6 0x13f43e989c30d1a 0x1364446810d02a2)))) (q (q (q (w 0x266409c814f08c6 0xab4155844f00ce 0x26da155c8c10572 0x242db86390462) (w 0x13641488051055e 0x11542878499093a 0xaac460815108c6 0x125c0ef849a80a3)) (q (w 0x1d1c4d68736855f 0x1a82213c45f08b2 0x125e32c8753077a 0xc9416884d9055d) (w 0xaac02889bd06fa 0xb3c428846680a3 0xc9429585331272 0x242a157c9bd06fa))) (q (q (w 0x1441578537119a 0x26da157c9bd06fa 0x14bc265834f052a 0xaac22a8939055e) (w 0x230403482f1064a 0xa564de837d064e 0x44409784c913b9 0x1440db8295021a)) (q (w 0x230403482f10c5a 0x4364de837d064e 0x140fe8153136d 0x1dca002c9dd10de) (w 0x143a487570b92 0x14d429684dd0462 0xc9c17882d7021a 0x26f41be8069064a))))) (q (q (q (q (w 0xaac22a88c1003a 0x160338051061a 0x26c407883fd0d85 0x1d243ab87730ede) (w 0x72c49f40518cce 0x4cc31685030c6a 0x17ec408410d8096 0x17ec332412f924a)) (q (w 0x6de2fd867082a7 0x6dc09785fb0cc5 0x43401085b102a6 0x14d4296853100a2) (w 0x146102830d003a 0x7446485b108d5 0x4440dd412f861a 0x1fbc08681a102c6))) (q (q (w 0x82086c04b0266 0x814028810d025e 0xc3400e8067000a 0x29c32c40059182) (w 0x14625c824d05ae 0x4361f3842b1339 0x8041018151136d 0x4be10087d508c6)) (q (w 0x6a0a9c8cb08d5 0xca41a483470b62 0x6e186801d000a 0x1af40ba8373130d) (w 0x262423585090e36 0xf7c2d682190a16 0xf0417c80cd0c56 0x221435641b78856)))) (q (q (q (w 0x1d44118c3ff03fb 0x23041e08005036e 0x1d74346830d003a 0x6de3bb88b50b62) (w 0x140db80fd1215 0xbe41fc8336836f 0x24421583c1054a 0x16c429a88b50d06)) (q (w 0x1a2433d884b0baa 0x74340867f0d0a 0x2304002804f061a 0x1fac3e58090852b) (w 0x264a048c30d003a 0xbe40ba81a909e6 0xf5c2e58373058a 0xf04215879b08d6))) (q (q (w 0x24403342a58e8a 0x742d888b5054a 0x2304002803f061a 0xf02048c2950432) (w 0x2443a8875f0462 0x6dc29a85b1116a 0x7401080050036 0x1200dc8c1061a)) (q (w 0x6e00d80918fa2 0xd1c2d888b50219 0xc3400e88c10652 0x4e400a80730f32) (w 0x1400d82b9007e 0x1401f801b10ae 0x11ac1028974802b 0x4cc0d081a50b62)))))) (q (q (q (q (q (w 0x1401f80150037 0x152200ac30d003a 0x1d72086c155034a 0xca442585ef0f52) (w 0x14c429581470b62 0xc441be80670fb2 0x54002803f1182 0xc3400e80210122)) (q (w 0x1460b38050828f 0x23b439f874f04a2 0x178c22a81bd0f36 0x741f2887f1096) (w 0xc3400e8021061a 0x8142d888c10a62 0x77c0a3821d0232 0x22410141b7802a))) (q (q (w 0x151c30382c10236 0x23b43be81d108a2 0x6a41f886010f36 0x1ddc1f2887f084e) (w 0x1d3c028846b0d7a 0x1e6c2f182510e7e 0x6dc29884551096 0x81410e811902e2)) (q (w 0x77c27f88c1028e 0x16c4186801d0042 0x53c1564051802a 0x14600a80510272) (w 0x14ac1d687a1104d 0x1a1c3a485b113aa 0x1ce442585ef0122 0x45c00a81df022a)))) (q (q (q (w 0x144186801d0042 0x6c00a85331182 0xc3400e8005007e 0x209c3cb89e4800b) (w 0xeb4298852b12ca 0x273c28689b50532 0x2004033811913aa 0x6840d280050ab6)) (q (w 0x4a42d8804b0266 0x12c09981a1000a 0x6c10e89748037 0x123200dc13305ea) (w 0x1dcc0de876704b2 0x5ac29589390966 0x118408a84650e0a 0x28c0e78938807f))) (q (q (w 0x74010803f07aa 0x2c0348005061a 0xbd4003801b0026 0x1f22003c2230106) (w 0x54c3cd870b110a 0x14621d8784807f 0x10ac194837d0649 0x21544de830d003a)) (q (w 0xfa003c75d000e 0x7400d8007040a 0x14ea003c005061a 0xb941a0401b8012) (w 0x135417283ec807f 0x23c45e83291266 0x14cc00383b9079a 0xc3400e842b0a62))))) (q (q (q (q (w 0x14cc00383b9074e 0xfc19040698a62 0x23c45e88e5067a 0x1a43ab83b90786) (w 0x14c4167403f8a66 0xfc29983b9056e 0xfc0058836807f 0x14cc003808f056e)) (q (w 0x24da003c5b10a62 0x86c036403f81be 0x1b604788e480d3 0x802048c8ab12ad) (w 0x1aaa051c08711ba 0x1f4417d41298a62 0xe520a3c0ef0a7e 0x2ec1b5416b8fd6))) (q (q (w 0x51e0a386a2836f 0x210a087c10f11c1 0x19a0efc251049a 0x3c063421b925e) (w 0x15409b814c818f 0x8141008626829b 0xeac10d421d8252 0x87c051421b874e)) (q (w 0x23c422340a3874a 0x694315841b0a0e 0x11ac066826104be 0x187c10e80a30f36) (w 0x1a9c355852d0d5e 0x2141d184350026 0xeac2fe83b100ce 0x4a4356869b0d26)))) (q (q (q (w 0x14d43554085874e 0x21604286a30147 0x21604280a3028d 0x11c099841701b9) (w 0x1a54111c0890147 0x9ac34c83a504de 0xcc423882cc8463 0x1a7406f802f0d46)) (q (w 0x104c47480dd11de 0x6ac04480850252 0x8c406f846a852b 0xa9610286550356) (w 0x193c2e586450d4d 0x1824005869d0d3e 0xa9406d890b001a 0x21409486ad040a))) (q (q (w 0xa5405d86a10462 0x195440e84fd13f6 0x88c34a80890fa2 0x1a9c327869c854b) (w 0x192c502869f002a 0xa5405d86a1054a 0x1f4427e865513f6 0x4a440e82230d2a)) (q (w 0x560448231010a 0xf1c357852d0d55 0x21409486ad052b 0x1ab400a88f90462) (w 0x7260e480158252 0x14b435788430c65 0x21409486ad0d56 0x8144de42a58462))))))) (q (q (q (q (q (q (w 0x37406b80df054a 0x259c21542ab8112 0x221c45286a30a7e 0x1f44005837d0d52) (w 0x7fc0de80bd0be6 0x1ab410288f9043a 0x22411880850252 0x1a5415580a70d32)) (q (w 0xa920e4c0150392 0x5600a81c9028e 0x5429783c70d5d 0x21409486ad0392) (w 0x189c14a40158462 0x21409486ad002a 0x11c41ef40158462 0x23e44758672810b))) (q (q (w 0x4405186488253 0xb44e341478c7e 0x2be0ed80ae8393 0x11f4008850f025d) (w 0x87c0a387d70906 0xdf4241412f8272 0x802097c12f0272 0xb404681db8272)) (q (w 0x80423c838a843b 0x2722118c02d011a 0xb5c36d84bb108a 0x18ec1cc88eb0a4a) (w 0x188432385e30c56 0x4e410181bd09da 0x76c102821f0cea 0x1a542008849089e)))) (q (q (q (w 0x8c4365835908ae 0xf7428a812f0fae 0x6720edc08904de 0x23ac0d2870d03c6) (w 0x191c2d6862b050a 0x19e41ac88130c46 0x9ac42180670192 0x115c044821f040a)) (q (w 0x11c18e41e38a2a 0x72418881e30463 0x4bc22b81db026a 0x51a097c26d002e) (w 0x72609a823108ae 0xb7c05841db8c92 0x1bc012891100ea 0x3dc45f884706b2))) (q (q (w 0x7413580d701be 0x19d435886c7017e 0x1b2c3eb80b51432 0x874044802584de) (w 0x1be429812f03b6 0x1b3c05a80f712bd 0x36203ac26f0fae 0x11c4b840b1808e)) (q (w 0x72438080f703b7 0x214c03783fd00ea 0x2ba037c26b025e 0x2be4ba8203028a) (w 0x4cc38281a30342 0x1f3c1358089008e 0x4bc05a882c825f 0x122a097c8530112))))) (q (q (q (q (w 0x3ec24f41c981fa 0x876111885283c7 0x1c32057c199015d 0x1c2c135853109e2) (w 0x213a0ccc26b043a 0x18c432d423181f6 0x37c07d80f90e02 0x247429a8700850b)) (q (w 0x9ac33c88830e1a 0x190c2f782850a62 0x37c38581990a46 0xf741358883003a) (w 0x4bc28a821d1086 0x31404983948333 0x17942ef856d0b22 0x24e1ac84cf072e))) (q (q (w 0x32433c80b1014e 0x210c1ee88830d32 0x21ec03382a7025e 0x1c1c3e785150332) (w 0x74135806f043a 0x2840e785188163 0x21ec03384cf074e 0x2c403f896300fe)) (q (w 0x66443d8067054e 0x87438387cf1106 0x7413583dd025e 0x26f417b40a180de) (w 0x284137821f0dca 0xd6446a86ca8163 0xbc18c40c586a2 0x2a416c80dd0546)))) (q (q (q (w 0x3141cb8399014e 0x176c40d852309ea 0xe6c2f485eb0b7e 0x3e445f86570662) (w 0x1fc05880df01f6 0x1b54372801d043e 0x212435886d100de 0x9bc34a84010a2a)) (q (w 0x22437240a98142 0x402058c0a104de 0x37406b803b12b2 0x28413780a90162) (w 0x741538092818b 0x1b2c016864a8127 0x38406280a70126 0x212420080a90cea))) (q (q (w 0x1b5437285150d2a 0x2843eb806f04de 0x1b2c30487dc80df 0x1d2049c26f0dca) (w 0x9bc05086e507fa 0x2c4012407580de 0x2d4049838100ea 0x28437287d700de)) (q (w 0x67a012c3dd04de 0x6944c5406f8082 0x21e203ac5af02aa 0x1db438e86bf040e) (w 0x7d409e805f0dea 0x6940ce811b03de 0x9ac1ef85930dea 0x55403740938e1a)))))) (q (q (q (q (q (w 0x122c13587b680df 0x29c337806f034a 0x1be2d7870d046a 0x1ab407885ab0ebd) (w 0x11c135837f0a4e 0x28403a80928143 0x16bc0af815500de 0x8dc053877f02b2)) (q (w 0x11aa037c70d046a 0x5ca03ac1a9042a 0x17443dd879b0ad6 0xc72049c40907ce) (w 0x8fa007c00f0012 0x8343cd40a18432 0xec41e040a989f2 0xccc08589e30b66))) (q (q (w 0x25435b81ad066a 0xc92058c0cd0b46 0x219a062c1a10026 0x2202060c0c30182) (w 0x9e42a440c38f5a 0x37c4a540c9825a 0x42e15983590cfe 0x37c097c03b01b1)) (q (w 0x36c314867e82bf 0xce42ea84331296 0x37c49b885307ce 0x42c0af80a70076) (w 0x8e2085c2b30d06 0x57e0e28789031a 0x37c085835f0d01 0x21642bc417385f6)))) (q (q (q (w 0x1bca0ccc1c50482 0x3420cec68d00ee 0xebc3a8419f8176 0xe4c1ca83590d02) (w 0x6743e1886a839f 0x1dbc30b42158eba 0x8d650a838e843b 0x1c3a142c07702e5)) (q (w 0x13c421f4295804a 0x71410381608547 0xcc4e8413d827a 0x1f2438541618612) (w 0x66c012841c854b 0x22e41a088d68337 0x943b042ab8026 0xd4419c42ad8e8a))) (q (q (w 0xf041d3874f0742 0x22c05142af8eba 0x66c06f82ae856f 0x14c404580db014e) (w 0x14ac29988a300b6 0x226405d82b7008e 0x226405d82aa8337 0x134c4c2875e8557)) (q (w 0x10e439742af802a 0x178c3a8821d0efe 0xabc05383e709a6 0x1fb4181421d84da) (w 0x69406685a3043a 0x9b415581a1063a 0x2ec45180170336 0x22c06d80df1132))))) (q (q (q (q (w 0x167a0cdc2b7008e 0x27a43b0421d855a 0x1b9c01286f68557 0xabe105879a855b) (w 0x100412e84a70479 0x222c23540ab8156 0xade0e283ca84bb 0xb361f884510949)) (q (w 0xb3e3a283ab0ea1 0xb4611c889f0a41 0x1b7401080250d99 0x9ac14a86fe85bf) (w 0x1d7c26086ac852b 0x42e077810a85eb 0xf8a17dc1c50be5 0xf9c2f185ef084a))) (q (q (w 0xa46148885c8633 0x16f2190c0fb1115 0xd2406243338fd6 0x1bc11c40c5808a) (w 0xc5419484de80df 0xcd647986ac862b 0x13ea17ac2f50ea1 0x151c31286070f56)) (q (w 0xcde10382090ae6 0x1a9a092c12503dd 0x1ab21a0c75901d2 0x14cc1bec66f01ca) (w 0x2d410687d10a7e 0x5021c7c0df01ae 0xdcc21f41418c0a 0xb143c9435586aa)))) (q (q (q (w 0x278c014814086e7 0x50637a86e10dd6 0x9dc0aa883b03dd 0xf842c785710482) (w 0xe5e0e283e50ffa 0xab210ac9fd0429 0x21541e0427384e6 0x1d4410783c6855b)) (q (w 0x83e03b83330ea6 0x13c41e381eb0af1 0x1a4434783590666 0x115a0f5c6770d02) (w 0xc7422b43a582d2 0xf8e12a8576879b 0x68a1f6c8190705 0x1c920d1c047026e))) (q (q (w 0x194c33243f99176 0x106e10c85fa882f 0x1ba4332820b0bf5 0x1d7220ec2b30d06) (w 0xf2a156c05b055a 0xd64491419d833a 0x10ce0b481a2884b 0x14b421984570299)) (q (w 0x9fa0a6c2e30a56 0xe944a142e3841a 0x1f41c743a58f4e 0x131c293888b002e) (w 0x9441c7c4eb034a 0x214c1c7443590a6 0x10e63f285a0871f 0x6f448287e5039d))))))))) (q (q (q (q (q (q (q (q (w 0x222c21c837b0796 0x1f403383e10b22 0xdee219845710a6 0x125c18382dd0ea1) (w 0x37c3d9817709a6 0x36c05380bb016a 0x16b41f285dd01ba 0x1cc1bd417787be)) (q (w 0x10cc429806702ee 0xe3c09b81a1034a 0x53402383a5086a 0x12a405d82ac82ef) (w 0x245430c87db01ba 0x38c24181bb0022 0x115c07f88530342 0x5340bb8433026e))) (q (q (w 0xf340a340e3808e 0x38e02380e3026a 0x8a4098815103a5 0x2244e180dd0c82) (w 0x2ec37286d30042 0x38e0a680e305be 0x1daa098c4010c6d 0x1d2401287730a5a)) (q (w 0x8a413587050366 0x45408b811106ee 0x51e0398928826f 0x53623284611135) (w 0xf1c1e082770891 0x91c1f7821b07ee 0xd4422887670966 0xf8430e858d09d2)))) (q (q (q (w 0xa4c3ab846508c2 0x45c4d9876f104e 0x6f409b8111022a 0x1d8c09c847c82a3) (w 0x14c4231846102a2 0x21c1c988228273 0x8640ff868700e6 0x45c08883c7040a)) (q (w 0x4dc1f08591022a 0x21c46e820282a3 0xe9c0ea83bb0d0e 0x454088811702a2) (w 0x21e3b782930eae 0x20c1d383a303a9 0x24e4102822f078e 0x44408b8087053e))) (q (q (w 0x4dc3b78293022a 0x44441385310272 0x752043c117022a 0x45c08883c70336) (w 0x1dbc1498137022a 0x44408b87f7104e 0x1c9a09cc115010e 0x53408682d7062a)) (q (w 0x10f43b384b30306 0x7cc03983a3053e 0x163c2e183a703aa 0xf841f883c70246) (w 0x4e4010894113ae 0x118c230876f0fee 0x1bb4149813708ca 0x4540888827010e))))) (q (q (q (q (w 0x1a92043c531022e 0x75413186870616 0x4441e384490776 0xff409b8115022e) (w 0x14c43b782930eae 0x44441380870e92 0x8d2086c117022a 0xf9c04182770bde)) (q (w 0x1a1c1b483fd0892 0x14c43b787f70432 0x45408b81110536 0x4dc14987570e92) (w 0x4444138087021a 0x1bb2041c117022a 0x10ec0cc81bd0bea 0x10843a4844907ee))) (q (q (w 0x3342d189890d0e 0xa4c3ab8259026e 0x240423986ec810f 0x10fc2748351038a) (w 0x554259876708a2 0xfdc30e8749010e 0x26cc22483e10842 0x4dc232829908c2)) (q (w 0x1c1412c82930eae 0x45408888270106 0x21e298876f022e 0x1e8c3a4835107e5) (w 0x114421083f7087e 0x237c05389b30892 0x844b7876702ba 0x4dc2328461010e)))) (q (q (q (w 0x1c1412c82930eae 0x45408888270106 0x20e298876f022e 0x118c04189410ec5) (w 0x1382041c52d08c2 0x23c26a4087811e 0x20e041876a821b 0x1e1a088c7a50721)) (q (w 0x239c1cd4115940e 0x4419341178cca 0xdac22587f107d6 0x6da09bc04d0116) (w 0x112c09cc8e90116 0x196c3ba8678829b 0x164c0a4858b0c9a 0x74010807307be))) (q (q (w 0x112c00b8533061a 0x6c1a38137029a 0x40409c41378112 0x6405f804f0db2) (w 0x15bc2af855500d6 0xb1c1ba805d0ae6 0x7c409f817503b2 0xc0c1718099012e)) (q (w 0x175c2d685650b26 0x1d7c1c8840d0222 0x1aec1a880731162 0x1ba4341820b0eaa) (w 0x6409b88408033 0x4dc044830d003a 0x6404580668033 0xe4419483ec8033)))))) (q (q (q (q (q (w 0x1cc03388b50036 0x22c027c13706a2 0xdaa02ec0190a62 0x25fc362406b85d6) (w 0x741b3852b10a2 0xc940278329061a 0x440248019026e 0x22c17883eb00ba)) (q (w 0xa5c17283648033 0x13c0358018809f 0xbd438640198116 0x6603e8018809f) (w 0x2600480830592 0x240698019064d 0xe740b580668013 0xc3400e8009053e))) (q (q (w 0xdaa004c35100e6 0xdaa004c0090116 0x2406f80d907d6 0x12400883270116) (w 0x142c27881148013 0x5844a640198a0e 0x5a02ec54907be 0x1ae13981eb041e)) (q (w 0x238a04bc0830539 0x20c08c40998106 0x34e04183c2817f 0x158a088c08307a9) (w 0x20c1e241198106 0x4e604182c8826f 0x1f1a09fc0831029 0x20c437414d8106)))) (q (q (q (w 0x586041899482a3 0x2e20bac0830449 0x20c19e40b98106 0x60e041886c82ef) (w 0x2ba0ccc0831291 0xa341b840838106 0x2415a40af8516 0x14b438f41b392aa)) (q (w 0x6ce06981b2836f 0x1c7a0eac25905c5 0x14b4136871d0546 0x766145828d0a62) (w 0x7ae145828d0545 0x4fa0ecc1d90e35 0x14bc38f413f8f16 0x8d603f85e6844b))) (q (q (w 0xcc441c83a701cd 0x35c06f80f50cba 0x23414482870fba 0x183a123c1d90dc2) (w 0x2dc05a8273911e 0xa4e0ec86e1011a 0x6ac0424247848e 0x74388804d0d8e)) (q (w 0x37c3ee802f048e 0xa4c06b80f50cba 0x2160ec86e1011a 0x91e0ec890b0dc1) (w 0x19ec2ea83ad0695 0x91c00e80f307ce 0x1c4c1458287061a 0xa1c3fc4247810a))))) (q (q (q (q (w 0x21438982938516 0x1fc456861a852f 0xeac1d6871d0cf6 0x1b84145828d052e) (w 0xa5e042871303b2 0x1b1c1d689ab0cf5 0xa660ec86e104de 0x197414dc0f50915)) (q (w 0x2d414c85c10662 0x9ac13786f90d8e 0x1c4c1238711052e 0xa2c1448287010a) (w 0x12b438c40858e2e 0x182c20f815502d2 0xcc42e9871b0cba 0x1c4c14c85c10696))) (q (q (w 0x9bc37c86c71416 0xa24143826b003a 0x764370828b051a 0x1e32144c293048f) (w 0xa360de828b051a 0x1c7433d807f0c36 0x91c14483ab075a 0xa32144c1d90dc2)) (q (w 0x1c6a146c717048e 0x8143cd8263036e 0x1c4c046828d03fe 0x1a6c07482470512) (w 0x1c5c0ec86e1010a 0x3a6299871c810b 0x9bc04281eb0449 0x3a604280e90d8e)))) (q (q (q (w 0x78c1a583af0cf5 0x1c5431080bb0baa 0xa2c1438025015e 0x1be45058713010a) (w 0x76437080e904d6 0x14bc38e871f03d6 0x11f2012c0850a66 0x1f1438540858f9a)) (q (w 0x142427983d8815f 0x55418240e98a16 0x76601d80dc836f 0x16fc13241e38116) (w 0x77405f41eb862e 0x6160b4880d030a 0x1e120eec0490231 0x1bca112c855124a))) (q (q (w 0x134a0cec26f033a 0x1e0c379866d01e2 0x5e40d4845c848f 0xa1e070830084cb) (w 0x1c2a116c0eb0459 0x1e14379878303aa 0x9bc418879a83ab 0x9401a85388513)) (q (w 0x8cc124870a806b 0x26c01a819702aa 0x134c0de806103a2 0x1e0c41881f303de) (w 0x1da435e86f30646 0x15341f0858f0e5a 0x186144825107e2 0x121c23782bf0a09))))))) (q (q (q (q (q (q (w 0x9ac0578a128137 0x9ac0ed86de815f 0xa520e8c7d704da 0x1b7c05783dd0a5a) (w 0x15720edc26b04da 0xa2e02082498266 0x17a41c183310cb6 0x9b436f801d0b9a)) (q (w 0x1b7a146c7d704d6 0x1f5c136826b0516 0x158403d81008517 0xbc06e8001016e) (w 0xa2c32d82d30062 0xd2c1c9835d00e6 0x1ad41368701051a 0x9ac38382a701be))) (q (q (w 0x1bfc29a8025003a 0x1b7c0ed80af04d6 0x613581d104da 0xc613582310b2d) (w 0x9b4135859b0dbd 0x2804299870080f7 0x4018807b00fe 0x1b7c0e8887500ce)) (q (w 0x1b7c324826d04d6 0x1f72000c26d04d6 0x23410084c50016 0x20ac00040318002) (w 0xe2426586d680f7 0x1ec16f86cd06b2 0x7fc4de8151037a 0x400e811b0112)))) (q (q (q (w 0x9bc36a80310d96 0xc61888a0508aa 0xc203dc2d3117d 0x28c000403192ea) (w 0x60412140a38112 0x87c44a80e104de 0x14bc42341518062 0x606018821f005a)) (q (w 0xb7c366869502a2 0x2ec053826f0146 0xb40338001016a 0xb403341518062) (w 0xb7430641d18062 0x54418741db803a 0x80629680ae83ff 0xd6a118c26f05be))) (q (q (w 0xc6c43982d706a2 0x23ac31585bf0b9a 0x8c4057852d0dba 0x59c11482210db6) (w 0xc410f8895040a 0x9bc36a82a70002 0x1b32121c01d03a2 0x1b5c22881db06f2)) (q (w 0x554018802d061a 0x28c13781ff005e 0x740e882a702a2 0xebc11086da83b7) (w 0x76c0b382430452 0x22540e880010daa 0x7fc0178031043e 0x2120edc0a304de))))) (q (q (q (q (w 0x38c201816708ae 0x9bc0448031005a 0x19040ed40858002 0x5440188001010a) (w 0x195c29a807a810b 0xbc06f81d9015e 0xebc118882b01ae 0x225411482210db6)) (q (w 0x9bc36a82a7043e 0x7e4320801d03a2 0x40a88085049e 0x232c4ae407b8062) (w 0x37c18d81d90b8e 0x37406b82d7005e 0x1ec0c484b7096a 0x93c12681f904a2))) (q (q (w 0x21422a8031040a 0x1b5415381510002 0x1ee00e81d104de 0xb7c36681810929) (w 0xb400e830d06f2 0x1b5c0e881510062 0x9bc03d86d504de 0x1ee1278000803b)) (q (w 0x100c06e814f03a5 0x1ec0fc801d01c6 0x544042802d04de 0x7605180010062) (w 0xb7c482817f0305 0x7dc051807b0402 0x9bc0188151003a 0x613680170002)))) (q (q (q (w 0x176200ec0f30845 0xefc18d83b5003e 0x105a00fc02505b2 0x436284190662) (w 0xc600083e6805b 0xe0a03dc00107bd 0x42154085875a 0x2be16a89908147)) (q (w 0x53e00082a50f35 0x5463ae88551165 0x421e81ed0729 0x5fe00083e482cf) (w 0x1df20c0c001055d 0x14bc3c2418388a2 0x33600080cc8313 0x10e07c804301a9))) (q (q (w 0x19420e8c0010781 0x76e3a781d38002 0x11c20f6c20b0459 0x40ca41f7805e) (w 0x64e0008192832b 0xa0a0cbc001032d 0x414041f98002 0x7c600081f083ff)) (q (w 0x9fa0f9c00103e5 0x40f742018002 0x7d600081f483df 0x23fa10fc0010779) (w 0x448142218002 0x8b600083c68453 0xf2a118c0011249 0x41e742438002)))))) (q (q (q (q (q (w 0x93e00083d6849b 0xfc2135c00107c1 0x447e426d8002 0x9fe012854284df) (w 0x16ca140c0250a89 0x942dc4283804a 0xa3601285388517 0x21a2149c0250a79)) (q (w 0x432742958002 0x860008020852f 0x17c204ac0010129 0x421e4299804a) (w 0xa8e000843e853b 0x278a152c0010889 0x401342ad804a 0xabe0008448804f))) (q (q (w 0x276a15ac0011311 0x429342bf804a 0x41e0128106858f 0x1522164c0010a51) (w 0x9428f42d38002 0x2b601280ac85b3 0x172a16fc0010b29 0x42e842e58002)) (q (w 0xbd6000833885e3 0x11aa181c0250765 0x9408e43058002 0xc1e00086d8823b) (w 0x1efa185c0010d6d 0x43d1430f8002 0xc56000883c8623 0x15e218bc0010831)))) (q (q (q (w 0x441f431b8002 0xcf600085848673 0x1e6a1a3c0011189 0x40e1435b8002) (w 0xd9601288d08387 0x1d20c8c0010321 0x40a940758002 0x401282bc82a7)) (q (w 0x2460008090857b 0x24a076c00101d9 0x322049c0250002 0x405840c98002) (w 0x40614025804a 0x30e00089068163 0x972054c0010151 0x402e425d8002))) (q (q (w 0xb8e00082e280bb 0x5aa1abc00106ad 0x415b416b8002 0xcce0008332856f) (w 0x1ec21b3c001072d 0x418c43698002 0xb3600082cc8633 0x4921b5c001098d)) (q (w 0x410741258002 0xd560008354841f 0x752112c0010449 0x403041d58002) (w 0x186216810a8003 0x1dfa085c4090529 0x1e0437887090d92 0xdc619482a4852b))))) (q (q (q (q (w 0x64a0f5c03303d5 0x82019c1ab0066 0x138c0f843758b06 0x820f8c20d0a12) (w 0xb743984377808e 0x8ec102857e86f7 0x52c05f42018402 0x1f020a5c1a112ee)) (q (w 0xc74400814b1066 0x1e1a0a5c133008e 0x52a18ec6910432 0x23c08c414b8112) (w 0xb86170833a811f 0x8e11c80230475 0x954300861d066d 0x9b4135830508a2))) (q (q (w 0x1df42698429058e 0x5ca19bc6bd0ed2 0x9dc11c433b885a 0x1ec2c785510c9a) (w 0xb1a1c4c1c504d6 0xc2049c2630126 0x1ea1c7c2a7123e 0x89c37943938b26)) (q (w 0xe5623684e8844f 0x1c344f383450cf1 0xe5e1ec8506868b 0x15021c9c3930f11) (w 0x56c274828d08be 0xe7608281c502ae 0x4b40ab815b020d 0xe9603d85510476)))) (q (q (q (w 0x25a1d7c11b03e9 0x179c30440978562 0xec04589a50a7e 0x22c06f80db001a) (w 0xb94075866e8563 0x272c1e484851116 0xec00582b30902 0x15f41d382b1101e)) (q (w 0x1922075c08b0576 0x37c1c580eb0fc6 0x12e2075c2bb0116 0x64c0aa860905d2) (w 0x1ec2c385351192 0x2661598099005e 0xbc045860f0985 0x5ec02380210016))) (q (q (w 0x161c04585351192 0x8422a809900f6 0x37c00685bb008e 0x3ac158803b0566) (w 0x22c06f80db0c12 0x2662ad8020808f 0xada075c8430af5 0x1cc0bdc57b04ee)) (q (w 0x11602280208563 0x8215bc4f10945 0x3d44a542bb836a 0x55c0f482388767) (w 0x47401a85410322 0x9ec104820704ee 0x1f440a140358b0e 0x2406d41438552)))))))) (q (q (q (q (q (q (q (w 0x3342f441e9809a 0x58e0b180208553 0x6021dac80d0041 0xa5c377418184b2) (w 0x16f21ddc6e30dce 0x61401043bd8a9e 0x16440f88390830b 0x7ca0f8c7910b1e)) (q (w 0x16a439143918236 0x9ac03b85910666 0xd6437f43bb8776 0x9d409e43bf838a) (w 0x7fe1f181fe827b 0x5fc43f822711d9 0x10a409e823e8783 0x5fc3fe80cd0b46))) (q (q (w 0x41408181968787 0x3060608130878b 0x237a092c51d0249 0x24c43b6413184b2) (w 0xa1e10c8286878f 0x15c2130c261072d 0xe5e37a878704b2 0x1cbc37186c90e61)) (q (w 0x8b438743c98df6 0x1e821e5c70d100a 0x3a21e6c7010b2e 0x6d406243cf858a) (w 0xcac203839a818b 0x151c1818364836b 0xaba108c1b50422 0x1c3c34c88430812)))) (q (q (q (w 0xcae269870c8607 0x18ac1db825f04c1 0x1ad406683cb06b6 0x1c3438784f1100a) (w 0x1b7c380852d0656 0x1db425083c284bf 0x5bc3c142618f0e 0xa2c1d883648657)) (q (w 0x502145c1b50f3a 0xf64172414193c2 0xf56194899686cb 0xb62124c2490041) (w 0xda411883b1076e 0x8c6066863b07fa 0xb660ac84bf0955 0x5660ac81790955))) (q (q (w 0x18420bcc2190d19 0x53419243b18506 0x6c61ea81b0829b 0x82140c2810515) (w 0x12f43a843b789b6 0xf0c3c043d58ef2 0x10ec3bd43d78eca 0xe8c1b1809687b3)) (q (w 0xe1c39740978742 0xf7616b82c8870f 0x7060e0825b0919 0xe601c82930aad) (w 0xbac0f4804d027d 0x13420a855a827f 0x8c6278823083d3 0x1c3a12dc3590441))))) (q (q (q (q (w 0x20d2149c6ff079a 0xa8619e82a50542 0xcf6397886102dd 0x1d3c3c280ab0d55) (w 0x154401885e30e16 0x2ae066863b00f6 0x13446c878b069d 0x102417e404d85d6)) (q (w 0xf3646c802085fb 0x1d4a1efc45309d9 0xfe21f0c691084a 0x1ab2016c317005a) (w 0xfd418841298252 0x9ac30e84ed06a2 0x1a644f382f08623 0x279c07642f18e1e))) (q (q (w 0xf8e33c865b0df6 0x195450680ed0d39 0x22dc33e40ed8ce6 0x10242ba43e59246) (w 0x3b618b80ed13d2 0x13c43c483950a0d 0xcb433743e7838a 0x1e1c0df8750865b)) (q (w 0x12ec46141bf8e1a 0xfc600880da87db 0x820b2c1650041 0x4cc010416982d2) (w 0x12e02580208267 0x82095c12b0041 0x62c0b641a18342 0x4d609a802082db)))) (q (q (q (w 0x82020c0410041 0x62c26643f39006 0xfe60c5889687eb 0x82201c9270041) (w 0x25d4010426984d2 0xae0158020880f 0x82204c62f0041 0x1f6c010440d92f2)) (q (w 0x105e0c5896e882b 0x27e220cc7ef0041 0x3fc010441f8316 0x10860c5861481ff) (w 0x82189c3130041 0x122c010403d807a 0x10ae4108020884b 0x82216c7c50041))) (q (q (w 0x1784010443390c6 0xd1e0c58346886b 0x54a21cc8a70041 0x166401041538316) (w 0x10f648780208317 0x82041c0830041 0x88c010434d869a 0x10fe34b80208447)) (q (w 0x82007c00f0041 0xd9c01041c98392 0x68e0d1802086cf 0x820cdc19b0041) (w 0xa6c01044458b3a 0x111e2c080208537 0x820a5c14b0041 0x4fc0104087810e)))))) (q (q (q (q (q (w 0xa861508020827f 0x820f4c1e90041 0x13401040c5818a 0x13602380668043) (w 0x23a2107c3ad041d 0xe7411c444981be 0x55425d82d08897 0xb4617584b90962)) (q (w 0x4fc02b8013087d 0x107c01083cd07e6 0x8622a891305d6 0x1f7c08d8123087d) (w 0x134c3bb8593034a 0xe0a09fc1c500f6 0x3cc07a89ff0f1e 0xac0d080db0026))) (q (q (w 0x168c2f481f9034a 0x4fe09f870a85d7 0x12e416b86590e9d 0x24a4053824102aa) (w 0xc412185e300e6 0x714026820d08aa 0x8409f870b0707 0x46c0d281a08043)) (q (w 0x1ec2c98789060a 0x5260798148827f 0x4fa010c0210f05 0x79c00083f386ee) (w 0x37c223445d841a 0xd0405b892888c3 0x1cc22e84610246 0x164c3ef820d0486)))) (q (q (q (w 0x1172230c1c500f6 0x8438584610706 0x52010c52d0f06 0xbac0a7438384ae) (w 0xbae1bb875d019a 0x3bc0b9c37502e5 0x9643c240ef81be 0x84106870b06b6)) (q (w 0x1341d582de88bb 0x1d74010845d041a 0x86c051445d8f06 0x53405f832903ca) (w 0x6f4009812b0812 0x52408d822b0fbe 0x94442181a1088a 0x1ec1ad81a50b26))) (q (q (w 0x117401081e709a6 0x1d2a05fc049041a 0x13c41f382d10f6a 0x206c3c88455038a) (w 0x16942d388070c8e 0x4ae36482590b46 0x1c3c3bd81230725 0xecc149414d841a)) (q (w 0xd242f488431012 0x196c43e80cd06b6 0x534095830d0bf6 0x83422e8021017e) (w 0xb941d98596817f 0x2a40d784890cb6 0xd6c2f488430516 0x1c3c37d84d3019a))))) (q (q (q (q (w 0x83435a87030e0e 0x53610683f28257 0x6be01080bf0256 0xb2c09181070fbd) (w 0x9641e487710ef6 0x69c0d485a30b26 0x134c066807b06b6 0x840f3812b035e)) (q (w 0xf9a05fc0bf041a 0x169c40386470f22 0x1d643b086c90b46 0x8410680bf0e02) (w 0x8dc44880d4817f 0x8cc1d24107814e 0x7cc03981070192 0xb942c984890fbe))) (q (q (w 0x1dc43bd812300f6 0x32610680df0e1e 0xe92095c20d0459 0x7cc0398107820e) (w 0x1ec2c981230fbe 0x6be106836b0352 0xeac010812b0191 0x32605f80ef009a)) (q (w 0x1eba095c0df06e9 0x1c940d083490026 0x22ac18782bb0082 0x11c09582850566) (w 0x9640d78759009a 0x1c043aa87590ec2 0x8405f80df0192 0x3bc13040bf88ba)))) (q (q (q (w 0x2fc010870d0ebe 0x8c02f81088193 0xb040e2857b03ea 0x81c0d3856f0c06) (w 0x1afc1ad84290412 0x15442c982590eda 0x426135854b00f6 0x7bc03981a9020d)) (q (w 0x1ec2c981f306d6 0xb4c0ad8038820f 0x41c13d80350aa6 0x37c02680f10386) (w 0x1ec2c985510212 0x1de412c80c913b2 0x1d7c35f876d0f0e 0x79c01080bf0e1a))) (q (q (w 0x8201ac52f0043 0x3342d181d50a6a 0x1a4201cc03503ce 0x164c30e89df07ce) (w 0x9ac16f824d0c56 0x1c2c0e2841100f6 0x37c0f383751116 0xd401c804d008e)) (q (w 0x1dea05fc0210a6a 0x193409183850b1a 0xb7c3858789038a 0x9ac30e807b0b26) (w 0x13401a80bf041a 0x1e0c01085350072 0x14ac010c0210a6a 0x117c22c84e8806b))))))) (q (q (q (q (q (w 0x2fe1d9865a8073 0x187401c83c30f09 0xd425080c984d6 0x210a083c70b038a) (w 0x82c34882c70292 0x12409f83c3027a 0x1cc05380428213 0x7d41a3857b0d1a)) (q (w 0x1e1419182590302 0x1c2c0e2803503ce 0x2ca021c07b0b26 0x17c13e82fd07fa) (w 0x6a41038567024e 0x6d4165857b034e 0x10a411f819103ea 0x1ddc191872d04b2))) (q (q (w 0xe402187850d7a 0x18ec2c385930c3a 0x9ac0e285a30bd2 0x1d7438580cd00f6) (w 0xd425081e7020e 0x37c1ba87bc8087 0x41e05383668167 0x4fe06f804912c2)) (q (w 0x29c0a4c37701b1 0x3bc3b082590af6 0x10c06f80350166 0x17e41ae83de8323) (w 0x6be2a38541051a 0x7d410482070246 0x55c05381470486 0x10ec2bd8023020a)))) (q (q (q (w 0x71401c878504b2 0x164c2a8861d0e16 0x1340c8807b04d6 0x14cc01a84a10086) (w 0x3cc1ba40358042 0x646093827c8087 0xacc25480411231 0x1820dac0df06ea)) (q (w 0x1863b087530256 0xe403d85510211 0x426135861d038a 0x8601a85310041) (w 0xd600d80bd0825 0x1bea07cc0f906e9 0xd7a0e1c7070fce 0x40c09241e581ee))) (q (q (w 0x1e2412a82530276 0x1ec2c9835b060a 0x714135861d0072 0x4f435f81fe824b) (w 0x4941068209040e 0x154430e80390786 0x104403d826b0b46 0x1dc347413b838a)) (q (w 0x128409d870a827b 0x5ca0f7c02108d2 0x71402680df049a 0x104083842482e7) (w 0x2cc06f817311ea 0x1cc223410783de 0x714106824302e7 0x37c0b941f381be))))) (q (q (w 0x5cc056817a82e7 0x1d4446384530bee 0x12840f281f30d7e 0x9ac30e804d08d2) (w 0x29c1c1844c82e7 0x7141068243028e 0xe5c05381c882f7 0x5cc0bd833506fa)) (q (w 0x840f3807b0aa2 0x41e385810703de 0xcc437f89970df5 0xd1422083fd0652) (w 0xecc32d804313ce 0x79c402870d0e02 0x2e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962256289203565623631904),(2,117661637238967),(3,16711803063),(4,14161666199),(7,129205166858286),(10,1277980),(11,1490998),(12,931007081019835672894481694776),(13,13960339607),(14,58491143595836943734513836760932999200),(15,2121223767992764310939437550431490913023668970109857366034),(16,129208052826167),(17,1414163272303001611),(18,2535600812172690388554471153336337),(19,67706708771828323725033504),(20,1116992771535577142),(21,11812397102),(22,41875225656876670220566574954529349664),(24,428),(25,1360130521329647633),(26,981899081869115548),(27,14430036122),(28,24831107122),(30,127005405356078),(31,12282109985),(32,9731956782),(33,10537345070),(34,113809185431598),(35,1761313),(37,13892706350),(38,704545),(39,856729468851422489244722987090),(40,1135039051452530730),(41,623994626214584615929455706284),(42,15503999119),(44,139102919409821),(45,1135030266030686301),(46,69520835506133846121111594),(48,9298167939321234309153),(49,1630361895557636173),(51,1753174),(52,55315034689386229911437448),(53,623996741244247920396326330415),(54,118211594543287),(55,6369290704535133238451958136061979),(56,116560246309013),(58,25841274978329),(61,432),(64,85772108693537),(65,824256050064703534),(66,12986944724889504055321),(67,118209983733806),(71,118211393020046),(72,554661820739554943553971159065),(73,37782621648639761320222746),(74,1441220608355901472),(75,8523382169133892862102),(76,1053944578527313966),(77,113652235457531251960594505),(80,11806479223651947511833),(81,53332220182560),(84,1012672735531866478068896120864),(85,9298239996919433887851),(86,1824007880823816219),(87,1040449724912812182),(88,481935193277063238),(89,1008908575005065249),(92,8080516178031825715357),(95,968376185002606608),(96,940939006552516678362864033821),(97,544988887064903712),(98,132505043869742),(99,15503999127),(100,623994319259984022544006365216),(101,1053968768856514614),(102,413),(103,14430101658),(104,120410886193306),(105,136903762043084),(113,1040449174217523246),(115,14497276047),(116,7626485623293390492850671692644386),(117,9297996768446171766810),(118,58491143595842385560922584426161643552),(119,123151812247585),(124,10268844078),(127,1121523315976249390),(131,9150666053675605483566),(132,623984348573662925028688511008),(133,37783211944464415287672861),(134,119861197529271),(135,131953543487632),(136,136903761952921),(138,9298276029016866521177),(139,871585958248666644077842006032),(140,118211392749710),(142,8782530964222715566986650928168974),(143,981863890114265121),(144,13208413748962376736809),(146,3763401534204780331040),(147,32947139636544433371283490),(148,113648177331480815502811164),(149,10268033057),(150,32989308600346),(151,10738679953),(152,563008781253206042),(153,12282290222),(154,127005875298350),(155,118211191816345),(156,986402131404865678),(157,74957311985250236532899872),(158,9150269673679834505239),(159,932277562150076449),(160,4192877687674215226488315389636610410433617974),(161,128657893703713),(162,100617193595030),(163,10335035415),(164,10738679854),(165,15772082222),(166,544967994196213792),(167,1080966175619743776),(168,12987588814961758109788),(169,1080943079164600352),(172,13355924648405873598509),(175,777520038636113978410867761199),(176,986399382491603098),(177,102815948431406),(178,129204227498030),(179,846783329437295936797848035379),(180,129205167022126),(181,47834259308566),(182,128654404575279),(183,12987052816778924843040),(185,2765612307265448012309663753176933367009361952),(186,136901614207129),(187,116562259992721),(188,131951596871737),(190,9150639005135377129515),(191,416),(192,562982392705581081),(193,131957099651171),(194,1058448727105191982),(196,16107970684),(197,127008761053230),(200,2535563671552885325588328165474338),(201,1360113478899417102),(202,1360113478899384334),(203,1360112928808026126),(204,1058466322848104590),(205,14429937710),(206,72542264476315556633788463),(207,120410886193339),(208,96768164479022),(209,15503540270),(215,503635517382986469937493116946188775735306),(216,871580820129416288927610495008),(217,1121523315238363340),(218,123159999528993),(219,129207784546347),(220,123709890445454),(223,7708172398804795360024292349640733),(224,563008781253255215),(225,7261672152791911627048988138987567),(231,103372308143979641864503318),(232,53332488683552),(233,50583642497050),(234,96723363845208145057464352),(235,132503365976118),(236,10335994001),(237,1080983763511074842),(238,14430101654),(239,1135000575055970365),(240,9187559539076192723097),(241,14429667473),(244,1053956124741730350),(245,240186966941230172021448769553),(246,1441182120482643985),(248,15532703494002704834582),(250,1396146124410372118),(251,130872972157233148266405920),(252,175925618933792),(254,1116993322633592860),(256,6491148554827686996450446789574682),(263,76171477202620248863727641),(264,479138343840596640478122039811007288967193),(266,39881383673105235536381846451103916064),(270,76171477229708371712278588),(271,68722698223645),(272,563003285842837578),(273,12550856750),(274,623994323614113735211171405856),(275,131953879072819),(276,1441220603993653277),(278,68727597629496),(280,37783396452459542014025760),(282,120408805449881),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,1441220604195176480),(288,32439284351002),(289,30790016974870),(290,1639378441399312428),(291,9150666024535729119280),(292,1085468125242179630),(295,66528238829624),(301,563003285842878538),(302,1116992773346951200),(303,614091105531159512372715405344),(306,37480722140563735369343010),(307,91277847448039477437923375),(308,8670987648019868377134),(309,420),(310,424),(311,481935743771099215),(312,102266863534223),(313,981902928750502038),(319,222653386473482),(320,58488567415348471098147049677762215946),(321,1824012830304206920),(323,1441218405171699737),(324,9150666024530091565088),(325,1010265462141227400649450840096),(326,213857293451274),(327,1441184319908610073),(328,1117015867454496920),(329,7140032177226853760242391315857440),(330,792357796619918102712984354848),(331,463920795304517711),(332,299613227610234533879222730786),(333,86321998733358),(334,58830784872486),(336,5030631860632250173836654515961888),(337,7785431122),(338,53332488618016),(340,353),(341,9298276029012705771609),(342,14942425704640249831496),(343,68727597662268),(344,680075983017222170),(345,123155504037921),(346,1441218407722090521),(347,1711436585998581819),(349,132503030603822),(350,264950301936689651470370619406),(351,15053106169082507141192),(355,4026925088),(356,58830784905258),(358,59380809392170),(359,9150593986729276547159),(361,26391433527334),(362,128107534688406),(364,13356005718149585920045),(368,13355924648407215857675),(369,1441218405239021600),(370,66527433523256),(371,981863889644036125),(373,74962256262170964287406112),(375,981870487184031777),(376,623996740063539206089207136288),(378,50583642456090),(379,100616052613262),(381,481917599413035034),(383,32947139713105627036581922),(384,1441184320109936669),(385,9297996768450332860474),(386,3758489632),(387,96722330548270654896406560),(388,8486322008206566809616),(389,1441218403963764753),(391,463919145969901590),(392,8080367517457847828522),(393,127008761372718),(394,66194370657973198062354454),(395,76169927396920719559032864),(396,299611716231635123753407758362),(397,7785300018),(398,1135043455740772409),(400,1117016414861140025),(405,106394622792065170369339424),(406,30511612167709800151641673470340260763679257591842),(409,50033685356566),(411,72544182717007447456088096),(412,65894057930196371574030368),(413,83569393541144),(414,7140032177226632345205983198953504),(415,1135043459364593742),(416,1035951070067343393),(417,1058470171944599757),(419,1080943079433035808),(421,1540279456911474758),(422,1135036313881763886),(425,14905419600110645796898),(426,53882311598165),(427,563016480049291293),(429,4026990624),(431,14698152093),(432,1085496717980950733),(434,2454424128408890953772322569682978),(436,563003285842821152),(440,114905475416096),(441,13208332681419567013961),(442,10738671662),(443,1171502),(444,1053962723690922138),(445,9298086822849754652747),(446,1116978479159509025),(447,32438814482449),(449,10469482555),(451,9150512885652033036366),(452,265742617403465750),(453,119861197455510),(454,6973639401789924311054),(455,463918595677175822),(456,1396207697464320022),(458,13651113089833116254247),(459,94909975115754311028006938),(460,1558296054712647754),(461,1585320401323032608),(462,7504734207432503206771273614295058),(471,1396207697397170198),(472,1643868845209387080),(473,14429692049),(474,1058448728111824942),(475,113811735838766),(476,118761685901495),(477,69521278336098899612852249),(478,27506309415035393538449430),(479,8043618133502381711411),(480,72544183289052021977989302),(481,37782843023093190155943968),(482,166029410197518),(483,206724829847640),(485,9298276008123997814842),(486,114363102478382),(487,62476170233451326983922039555665264674),(490,846825948758500339641530048534),(491,76170960189362133862301728),(492,9298194897142962077738),(494,111607611711530),(496,846827157241300861125963472951),(497,74961001712418480406143034),(498,56829162284100301369451494536578220087),(500,96723215973965194959642656),(502,1058470168655405131),(504,13355974798),(506,8670987640872774352943),(508,1058470170803519535),(509,12986944727088460570656),(513,1053962173465280558),(515,12349530158),(516,114363102445614),(518,114363102060590),(519,131951597060129),(520,3383355),(521,13892796566),(522,123705125642286),(523,8707921672960638025775),(524,113810863341614),(525,544961395582771217),(526,8264961083726608728111),(527,8670987648569691291695),(528,1053945129088532527),(529,7140032177226189398194071995605024),(531,203424282624101),(532,68723436552224),(533,113811266027566),(534,131953946189870),(535,1008892086827352125),(536,12550668445),(537,1062978719843835950),(538,10336018478),(539,102816552403098),(540,1058455326389551150),(541,68723436568618),(542,1053962173465051182),(543,113811265994798),(544,36574286124865180886564896),(545,32438814507037),(547,10738647086),(548,1261601),(549,503670077229648195670069055984511423414290),(550,32989308665882),(553,194620672491619),(554,1884387),(555,1917155),(557,96723363809133159824875552),(573,1117024664017354841),(575,1040455769877454919),(582,481918149437308975),(583,123707608768662),(596,123155772538913),(606,12618036867212570648598),(616,1135039063399170220),(617,66524144861216),(636,15089999657227509891106),(648,120409074057386),(651,12322861933837510909966),(671,123155772473377),(672,14315123789751604543522),(675,15089887040847405711394),(677,3449191),(678,3481903),(680,3547451),(684,120409141239978),(692,13872496536165609562167),(701,32989308706842),(702,15503917271),(707,3547439),(708,13651072556336153288754),(709,136349642858551),(710,1666400589724663858),(712,3449175),(713,3547447),(715,9150593984536695742522),(724,103371644061157803948630038),(726,3547457),(728,13893034017),(730,7140032177226632345236223594078240),(734,1540281106246066198),(737,3481935),(738,3514703),(742,3383639),(743,827016490278240970144882221073),(746,3514711),(753,3514715),(755,120407060586646),(759,3514721),(765,30789479956497),(767,827014676889565655717609332750),(768,3481959),(773,3481963),(775,102266863665302),(777,86321998774417),(782,3449203),(787,1116992773615460380),(794,1053962173465280654),(798,11806461172968749006865),(803,3383667),(804,15503671479),(805,968376736571383963),(806,1396148323836420118),(812,1558295504688332826),(865,36574286124867380379582496),(868,11806479223651947700256),(894,8265105217604838694970),(964,1396148323836420134),(967,1117024664016846937),(968,3449209),(970,9150593986187708997784),(974,12987052816778052313120),(975,13355929156955920621615),(980,871585958027008451779867836448),(983,114363102445713),(988,100615380738099),(990,1008908581313396769),(993,1080983767806124125),(996,131951864815675),(1000,1253521),(1002,136351858401432),(1006,118209782169742),(1007,1396182408629731366),(1008,1441220604195176496),(1012,132506184548448),(1017,1441220604195110944),(1018,1441184870067208224),(1021,118761685434511),(1023,72538648572195291275821096),(1026,1116994974383554617),(1027,3383607),(1029,9298212957725321977899),(1035,9150593984536427307062),(1039,1117015865104793657),(1042,916146359718113035518801985586),(1044,1053968771675086944),(1047,623994324019996184319509495980),(1048,136355549462585),(1050,1080987069696835665),(1057,138550948626493),(1061,3506223),(1062,109411734719758510718410799),(1066,1080987070233772121),(1069,120410080493651),(1071,702640715096104976),(1074,1053962723422486682),(1075,1711436585998450748),(1080,9298275974030614200352),(1081,12618036865563303231567),(1083,13893034138),(1086,837748151007264784),(1090,12282208401),(1091,123705327009934),(1092,927827291655487521),(1093,136351656902713),(1097,120960977617083),(1102,13208332681418425950255),(1104,13892845718),(1108,1080990368231252039),(1111,3416427),(1112,1117015863091470423),(1114,1117015867252736089),(1118,118211795869846),(1124,131951059410991),(1127,13892903066),(1129,32438747373585),(1133,114363102478503),(1135,481918149437284378),(1140,1310874),(1146,1117015862554853409),(1147,8265082711149895884847),(1148,702645112874147868),(1149,1053968769124950074),(1154,120409141239986),(1156,1053962173465026702),(1158,14430126223),(1163,138554572505149),(1164,120407261945998),(1165,118211392774289),(1169,12618009843415447429145),(1172,10335993889),(1177,13960339658),(1179,12282232977),(1191,8707921672962785788108),(1192,9298086833846011830353),(1200,13892845722),(1203,7600761199081552486428),(1208,12282232974),(1211,6863017558368784269462),(1213,9298240006267967209642),(1214,130306826453197),(1222,12483748006),(1223,13651612981694099316791),(1227,129207314809039),(1228,15503851727),(1231,1080992565912002603),(1235,15100985398),(1236,1080947481573531735),(1246,12349530255),(1257,118761685925911),(1263,8486466127797655748697),(1267,9150422813660022513722),(1270,9298086840441269624910),(1272,1135039057962475613),(1275,109413890711702),(1284,9150512881256066572303),(1286,9150593952648576835612),(1290,945838393240854617),(1291,131952201048088),(1292,100615851294873),(1293,6862837367098044964922),(1295,15100993681),(1296,123705595445390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520105 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2dc37d829b1435 0xff419486ff132e 0x19c2cb86c30882 0x2014386870102e6) (w 0x42c34c417383ce 0x1c3c27881731086 0x1c0438688050a5a 0x128409d810703ce)) (q (w 0xf2085c02108d2 0x42c09582b30576 0x41a01ec1070042 0x19c201ec03d0a6a) (w 0x1a82083c6af01ca 0x2324123410b85ce 0xecc0a7413b8eba 0xf410681e70276))) (q (q (w 0x15a408d847e8277 0x1e443ef834b131e 0x169c40385cd0c8e 0x56c12041738b46) (w 0x94c1a9827f015a 0x1e40b982e303f2 0x8340e28359077a 0xd7c079819c815b)) (q (w 0x2b43a7814f00ce 0x1d7409d806708f6 0x79c10686bd0ed2 0x1c2c0e28021007a) (w 0x14bc0ea40ad8f06 0x1c2c0f384110b46 0x63c08e40ad815a 0x29c226824104f2)))) (q (q (q (w 0x1e2401c81031252 0x164c30e807300f2 0x13403d826b0486 0x57c3f04103838a) (w 0x9642d685930aa2 0x834081870a823b 0x6ba09dc0ad007a 0x57e011814f82ae)) (q (w 0x81c2a8861d0472 0x1ec13582770412 0x1afc3b681c50206 0x2b4026813b0e1a) (w 0xf401084690942 0x97a09dc535015b 0x5ce010846903ce 0x45400c83cf0185))) (q (q (w 0x1b0433883b300ce 0x18f40d388430ec2 0x134c29682e30d92 0x168c01e8469041a) (w 0x840b984110c56 0x17c229839c8033 0x6342a381f50bf2 0x10ec0d381a9040e)) (q (w 0x1e1c1cb87f3047e 0xe400c86bf0a5a 0x168c2c985510c3a 0x714208807b04d6) (w 0x11a425081e702e6 0x66056803d0042 0x6202fc52d0159 0xd243d740198276))))) (q (q (q (q (w 0x58605b81608277 0x11c2cb852d0795 0x5ee106810282e7 0x10ec104820702bd) (w 0x1afc3c3810304b2 0x154430e803902f6 0x134250807b04d6 0x79c0b9805f038a)) (q (w 0x2b401e802108d2 0x6605685350032 0x11ec0d3825306c9 0x834269835b0d7a) (w 0x30c16282e4807b 0x19c01e875d08f6 0xefc151403d841a 0x17e135861d09d2))) (q (q (w 0x62a056c52b0031 0x29c421829b0376 0x1c2c0e282410472 0x14c44bd80ff02aa) (w 0x1ec2a880ad0042 0x14c426884170032 0xc4a07fc019015a 0x3fc174834307ea)) (q (w 0x29c42d40ff8042 0x18740e2824109da 0x12bc385815f84d6 0xe7a0b9c44f02aa) (w 0x13bc1a8851308ee 0x193427484ed040a 0x1ec2c9844f038a 0x1c2c0bdc26b0c3a)))) (q (q (q (w 0x34c04b807301fe 0x57a04bc0210032 0x68c2278155095e 0xe720afc0210e16) (w 0x13dc3f9843b0352 0x13a406685a30f0a 0x18740e284ed06ba 0x824225418d84d6)) (q (w 0x15440818277040e 0x714135861d00f6 0x714276835d031a 0x9ac30e815f0e16) (w 0x19c07f844f015a 0x25e00c8531012e 0xba407f81730969 0x89c276415f812e))) (q (q (w 0x25f41a8826b0c3a 0x3fc22781e702be 0x25e00c8531012e 0x1c04387825b0dfd) (w 0x2b4250810881ff 0x1141a74109827e 0x124c23b831f064e 0x5d402f84ef0a26)) (q (w 0x12c433c844f0222 0x3fc1ac82d71246 0x175408487010dfe 0x2b426880970062) (w 0x6401081b300ce 0x34c4e9817a808b 0x71422784ed06a2 0x1d4a02fc26b0c3a)))))) (q (q (q (q (q (w 0x17c03383590786 0x84250844f09da 0x9ac30e8039015a 0x2b44178019038a) (w 0x17e02280970e16 0x253c4c780ef0e89 0x25c135861d009a 0x17c05980ad09a2)) (q (w 0x7140644045808a 0x2b4250870b00bf 0xa6c053844c8193 0x1d141778259023e) (w 0x6dc21d40ef8ea6 0x1874077898f00c2 0x4260e2804d04d6 0x2b402280c90166))) (q (q (w 0xca44cc4045812e 0x8438786ff06d2 0x1f441a340c9815a 0x60412c81118d1a) (w 0x2b43ae80c90f0a 0x1cc14f816a8193 0x29c16b80d5064e 0xd6443e81d301fe)) (q (w 0x1c3c37f80f107fa 0x13406f830d0e02 0x8c082814e81ab 0x9dc10382090472) (w 0x154430e80390206 0x714026807b04d6 0x128406480d501ff 0x326056802108d2)))) (q (q (q (w 0x55c0d482070321 0x10a408e83fd0d7a 0x1d3c3c283fb0876 0x1d7438581c50e5a) (w 0x17a403d80ad0942 0x1c2a06ac0c9019a 0x11406a80ff81fe 0x25c01084690942)) (q (w 0x17a022c0190a62 0x1f44346405f8942 0x17c0c08110812f 0x2b4385878504b2) (w 0x196a02fc0190a62 0x1c043de80f10fa2 0x8e408281ae81ab 0x81c10480230072))) (q (q (w 0x40c2a8861d04ee 0x12840da807b04d6 0x11a406a81c5009a 0x8402f804502e2) (w 0x17c09f80b28047 0x35429880c881ab 0xfb2064c0230032 0xd642928399131e)) (q (w 0x178c30e825907fa 0x9ac03080ef0c76 0x71402680cd0062 0xbb44c784b880c3) (w 0x1d1413581090c3a 0x2b40b280b300c2 0x8c02f804d008a 0x11a425080ff0192))))) (q (q (q (q (w 0x64298805f0042 0x15ea00cc0190a66 0x104c05380b70706 0x26408d81f500e6) (w 0x71400c807b0b26 0x4420940218092 0x55431a8241014e 0x1240108023887a)) (q (w 0xcac03340218032 0x5643ff40458542 0x1cb409084f30f3a 0x1140318783066e) (w 0x22bc2a580cd0bd2 0x13a4276836f02fe 0x9ac30e877708a2 0x1163be875d038a))) (q (q (w 0x11202fc3b31069 0x1c2c00c80210a56 0x29c05b80ea8043 0x26403983ae808b) (w 0x18600c80490826 0x8242a080650519 0x13b4170857b040e 0x114412c823f02b2)) (q (w 0x1ddc3c283370e5a 0x22bc06685a30d7a 0x9ac30e803902fe 0x1ec2c9806107ae) (w 0x6401081c5008a 0x12401140398e16 0x8e01c870b0032 0x1d3c055805f06d1)))) (q (q (q (w 0xf5c0f383c10f0a 0x6401080390046 0xac2010c75d0e16 0xde406d8023814e) (w 0xe602380df06ee 0x37c06d802301b1 0x10441a85fe8047 0x17144128023005e)) (q (w 0x11c135861d0062 0x2cc0f48039038a 0x8600c802101be 0x60c3bb40398a5e) (w 0x186105868880bf 0x15ea032c53303a9 0x3342d182e300de 0x71400c807b0aa2))) (q (q (w 0x79c01c806480df 0x19601080cd0b46 0x20c43268045028d 0x1c2c03d859303ce) (w 0x8429980650072 0x11c0f383c08043 0x8600c80650042 0x1e2201cc0190ef9)) (q (w 0x1234091826704ea 0xe43bb8045838a 0x1ec2c985870e16 0x1141ec40218042) (w 0x1ab201cc1c502ba 0x1bc2c582570086 0x1162348125041a 0x196010870b0a56))))))) (q (q (q (q (q (q (w 0x8a055c52f0165 0x194055802386ee 0x10a40d2818a80cb 0x19401084570f0a) (w 0x2ca032c70b0032 0x8c03240ab8046 0xecc46440238e16 0x1aac3c184d3007a)) (q (w 0x11a40f3828904ae 0x8c010852f0a56 0x57402840218e16 0x1c2c0e280210efa) (w 0x51a010c0190046 0x267c17d8389014e 0x64011870b0efa 0xe4404c40218042))) (q (q (w 0x641bb80db00e6 0xdd4207402381be 0x384355403d81be 0x14b401040518d1a) (w 0x196c14f813a80cb 0x23ec078889d0386 0x9dc24640998e0e 0xc0a056c103038a)) (q (w 0xf2c38089e70086 0x32603281e70e1a 0x1bc12c814d0f0d 0xc0a064c0650192) (w 0x1c0431e8597017e 0x1940f3870d0796 0x79c14a80c90072 0x164c2c380cd0b46)))) (q (q (q (w 0x14c400c806500f6 0x26405940bf8042 0x2fc02680210e02 0x26600c826b0a96) (w 0x26401c80ab017d 0x19403d85870b26 0xe600c80bf0286 0xe204cc5350041)) (q (w 0x93a01cc0210a6a 0x10c4f380270a36 0x1c3440282e31086 0x1c3c06685a303ce) (w 0x23d2013c70100ca 0x8c106858b01f2 0x11404c80268047 0x21f448c40278072))) (q (q (w 0xecc07a828b0526 0x210c0d4865b0152 0x1c0417184d30c7a 0x1ad4381870f0e1a) (w 0x19406685e90b46 0x1cc3094039804e 0x83431e864d0ce2 0x96442180a70f0e)) (q (w 0x1ec2c9806f05f6 0x19406685a3052a 0xe401381e70032 0x14d401140278132) (w 0x84013807b0b26 0x79c37e83ca8047 0x40c013804700ca 0xe60138023041a))))) (q (q (q (q (w 0x50c01c80ad0e19 0x26401180270032 0x1bcc00cc0210a62 0xedc04184188043) (w 0x6400b40238266 0xe61bb8970804f 0x8e01380890045 0x3d4079817902a5)) (q (w 0x22420980bd01b6 0x840118455083e 0x36a022c7830092 0x8406f808904e2) (w 0x110c47c4045808a 0x3f438588c902a6 0x11e06d8a21110e 0x232438084430d45))) (q (q (w 0x236c19481770146 0x263405b83a707d6 0x4341dc806d117a 0x19604484130046) (w 0xd541b983b10489 0x9543bb805f059a 0x1c2c0ae823d04b2 0x5bc06183c705f2)) (q (w 0x194033875d0756 0x17bc022877d008e 0x1544066862b0062 0x8c135854b00f6) (w 0x22420980a70092 0x842d887830042 0x85c0d382fe808b 0x1fcc04a82b7055e)))) (q (q (q (w 0x11e3b08259047e 0x1aec3af84a10a5a 0x19629a804480bf 0x5f433781ab0325) (w 0x1be04481dc80db 0x1c040d8852d0525 0x1c340378067008a 0x20e01380310bde)) (q (w 0x6ac1bf80f30d59 0x30c042866f0d1e 0xc42f783290692 0x19c420d8690810b) (w 0x221407982590f0e 0x14b400980350402 0x1240118325132e 0x14d404180a71142))) (q (q (w 0x168c02280890826 0x9c03d8551019a 0x23dc21487e8806b 0x22840118035010a) (w 0x14d4041806f00ce 0xd602280270112 0x52037c52d0089 0xa4c38780b70126)) (q (w 0x194380808f00de 0x29c02486b50e06 0xc42f780890826 0x202c1644065804e) (w 0xb5c03787810ef6 0x4c10082591266 0x22840338085064a 0x104c053807b0aa2)))))) (q (q (q (q (q (w 0x8c01a80cd0b46 0x12404780650112 0x1d6a037c027008a 0x14b429a87610262) (w 0x104c053806500de 0x11401180350112 0x16c400b4023804e 0x9c32480190046)) (q (w 0xd601085310047 0x8e01a80070045 0xd6024808b0231 0xbac41a8219012d) (w 0x21c03387830186 0x101a022c0230042 0x14ac3c2823f040a 0x1fc42a830e80cb))) (q (q (w 0x168c032406f80e6 0x9c022870b0822 0xad450b40458eba 0x2dc05187c9106a) (w 0x36c1d1838b074e 0x1e0c13880130fba 0x1c2c01184110b46 0x196013808d0c1e)) (q (w 0x1f443e482b50d19 0x19c0618835110a 0x1e0c20885a300ca 0x196011870b004e) (w 0xb1c20281a70ffd 0xbcc3e486ab065e 0x34c05b80a303a2 0xa3c1d1838b074e)))) (q (q (q (w 0x4c3ee85a300ea 0x78413884110d1a 0x8c396870b008a 0x9c032808d0c1e) (w 0x1132009c0270c92 0x1f24053887309ca 0x22140ec847510aa 0x1bc307811b0fa2)) (q (w 0x1ddc45485cf0cda 0x17542e2872d0e16 0x19c135854b1096 0x9c00986490046) (w 0x16f2009c75d008a 0x16a2022c723070e 0x11415383d513be 0xddc0d04045839e))) (q (q (w 0xc14102897680cb 0x105403281a5021e 0x26a418740658026 0x46c032807300fe) (w 0x22a40a5877d053a 0x1cb4013808700ce 0x14cc3c187770046 0x287c01040658026)) (q (w 0x234139406f8026 0x21621481888107 0x4c03788c90e16 0x4d44c6406580ca) (w 0x212032c02700ca 0x287c38580131192 0x4e01080650026 0x64009803f002d))))) (q (q (q (q (w 0x8143f081888043 0x1a406689770b46 0x1d74355800b0006 0x1fc17b80f101ca) (w 0xf4207866d1192 0x5c38580df0042 0xbda009c0190026 0xacc03f802184e2)) (q (w 0xf600b80df007e 0x96443382ad06a5 0x4a01fc429012a 0x14d400940658a5a) (w 0x8fc0d3821080d3 0x104124406f8852 0x1482020c0270026 0x25410b81ad024e))) (q (q (w 0x1fd41ab840b09e2 0x1a8c3b083070cca 0x108c38086bb0ebe 0x3342d185e90c76) (w 0x19a042c8430046 0x9c0218085010e 0x1cc1bb80dc811f 0x24204bc0b7062a)) (q (w 0x1d84341825909e2 0xb2048c7010ebe 0x19c45a8091012e 0x23c0138023010e) (w 0x284341402d8942 0x16d4380875f0ec2 0x24601185a30bd2 0x194047802d019a)))) (q (q (q (w 0x30a016c0410942 0x1dfc395866b0662 0x1de4196804e811f 0xea416786bf0e5e) (w 0x19c213808f0756 0x9b42e18339010e 0x9ac30e80310bc6 0x40401c404f8046)) (q (w 0x108c02188b5012e 0x19c01180cd0bd2 0x11ba01cc027010e 0xb6403183550532) (w 0x96404a82a710ce 0x1d643b088290eb6 0x1c0435d87250ebe 0x9c04380670072))) (q (q (w 0x1804066863b0b46 0xe6011826d0c16 0x10c421804f0439 0x33403280390122) (w 0xb60208027005a 0x75a01cc21304c9 0x17a431d879d007e 0x1b8c37a84110b46)) (q (w 0x1b7c35986eb0dd2 0xfe01180130032 0x27b414082b50d21 0x744082815b038e) (w 0x2854096823b078e 0x210c17883eb014e 0x22444283f903b2 0x18ac2d1884b0bde)))))))) (q (q (q (q (q (q (q (w 0x14b403d8551019a 0x1f4401184550026 0x1e1c03a806e8083 0x1db435f872f0d1e) (w 0x1f44020804f8e1a 0x3342d1884b0bde 0x10601180130a5a 0x1c0435d80470ebd)) (q (w 0x11e066863b0b46 0x21403389f7026d 0x1041b0807f0bce 0x1154009852d008e) (w 0x18e016803f0942 0x224037c27101b9 0x10403180ed016e 0x14b442585ef008e))) (q (q (w 0xfc01180130942 0xa1c3454041805a 0x29c46f87090d52 0x22140ec884305e2) (w 0x13c06685a30112 0x212c2f787d100ca 0x11e01180cd0b46 0x1a8c18380390885)) (q (w 0x1aec380851500b2 0xd4c1b682828073 0x96429184e70136 0x1d840e084f10852) (w 0x12b416b82db0072 0x20a43ad879f02ba 0x1aec392875f0eb2 0x18ac2d187010eaa)))) (q (q (q (w 0x182c30080cd0c76 0x8c135861d04da 0x19ac46986a88073 0x197c469869c809f) (w 0xc043dc823880b3 0x164019865504ae 0x3342d1804f02ba 0x8c03d85510b0e)) (q (w 0x8c504806c8067 0xc0c11a83e2809f 0x2dc03740598046 0x19404480590066) (w 0x161c01c8047009e 0xb401f804100f6 0x5bc442805a8067 0xe40df81fc8073))) (q (q (w 0x1544066863b00ce 0x20c009852d00f6 0xfc42585ef0bc6 0x20a4426875a8073) (w 0x1c04392874500be 0x33431d85a30026 0x106011826d0c16 0x108c03f80f30041)) (q (w 0x19c009852d0122 0x17bc066803f0106 0x10401c80231096 0x9a010c02d0066) (w 0x4c29a80210c92 0x660348019007a 0x19f434084bd0d11 0x4c29880188043))))) (q (q (q (q (w 0x97200cc42d0027 0x10dc0094023834a 0xb6228877a804f 0x4a019c1cb0025) (w 0x2ec009403982d2 0xfe05a8012807b 0x4a020c24b0025 0x1564009404782c6)) (q (w 0x1661348012809f 0x4a02fc4210025 0x2e400940639126 0x1a6325801280cb) (w 0x4a036c4330025 0x2414009406f876a 0x1fe21c801280eb 0x4a041c34d0025))) (q (q (w 0x1400940858446 0x3e0078012800b 0x4a043c19f0025 0x144400940918862) (w 0x25e0cd8012812b 0x4a04cc0e30025 0x61400940a1891e 0x1e1404986aa8027)) (q (w 0x2a635e87690eba 0x139a055c81f06b5 0x2b606586f70052 0x10fa059c2c90efd) (w 0x1bca025c04b1212 0x115402c40b585c6 0x2de01c802680b3 0x13e404d82bf0549)))) (q (q (q (w 0x1144278830b004a 0x1d4c33184d305c6 0x1ae43a3874b0e9a 0x18ac03d85ad0ea2) (w 0x961368601019a 0x1144145812109f1 0x1d2c3a6875305c6 0x1c8c3a886b90e8e)) (q (w 0x17a403d85ad0dce 0x26e1368601019a 0x2da047c08f0e79 0x2cc3bc40b7807a) (w 0x5bc0f885ec8167 0x9c0aa80b30756 0x5c16b83ef07ee 0x104c09c80730012))) (q (q (w 0x2dc01e80670092 0x2dc01e8379012e 0x55416440b3812e 0x944043804f05ae) (w 0x2cc3ac875b0156 0xde2027c097016e 0x2dc02780df12c2 0x36a027c097007a)) (q (w 0x102400781bb00ae 0x61c26b807f00de 0x1b402c842b0092 0x74a01cc4550072) (w 0x1b63a7805787fe 0x31402d81d30049 0x5c033806d0a5a 0x104c01f8015014e)))))) (q (q (q (q (q (w 0x13c01c84030022 0x134c3af4025812e 0x12c0d28017004a 0x1cb2012c04f0072) (w 0xeac3a78777052e 0x25c033852d0f06 0x1dfc118878080db 0x16c02183e080df)) (q (w 0x1bc16e826f0442 0xcf404d8359015a 0x17a42c8806700da 0x9ac30e8427019a) (w 0x59a021c0970072 0x1c94153858906b2 0x1d643a2875b00db 0x164430e80430dd2))) (q (q (w 0xe4033802504d6 0x100a012c097009e 0xa5a021c04907e2 0xd0444482ef0756) (w 0x37c29680910f06 0x83c1ba833a80df 0x25c06f8067002e 0x37c021806700de)) (q (w 0x13c04b8039004a 0x1d64036874480df 0x9ac2c8861d00de 0x50c06f80170086) (w 0x19c0278039004a 0x3c0214025812e 0x1a72007c04901b6 0xa8a021c72300ae)))) (q (q (q (w 0xd6414b846f0a02 0x1d6c13684510c02 0x1cd43ac82a70e8a 0x960428024809f) (w 0xfbc1fb83710819 0x15e01e84130012 0xde2036c52b0049 0xf404b8057016e)) (q (w 0x694105830480af 0x104c21a802b0d06 0xd440b3402b807a 0x20a40aa831110ca) (w 0x1d6c374803d004e 0x1d640338725054e 0x2dc04b80310baa 0xae02b86e90056))) (q (q (w 0x104c00980110805 0xeb41dd40138092 0x1cc010c02100af 0x17541bb843501ba) (w 0x25c03380130062 0xf741e6406f8056 0x74c194874b0e9a 0x55404b8067054a)) (q (w 0xe4036805b087a 0x1bc01f80a70056 0x1cc03e802080ff 0x1a043e886628043) (w 0x16c15281d30662 0x19c021805700da 0x1bc01f80a70056 0x74a021c09700fe))))) (q (q (q (q (w 0x25c033806d00b6 0xfc05380430e8a 0x7a009c02b0026 0x1dc03c82c306aa) (w 0x2c413785c50bc6 0x1d6c018882902d6 0x1ba402c8359052e 0xa9c3a286bb0eaa)) (q (w 0x4c00fc7590e4a 0x9427f802b0086 0x522009c09700ce 0xae00980df007a) (w 0xc42ea8021088d 0x25c03384ff003e 0x4c01580df001e 0xb2009c085004a))) (q (q (w 0x1040de83110b1a 0x1df43c180b504a2 0x9ac30e80cd0b46 0x14bc041401f8a6a) (w 0x9a010c01308aa 0x241f7402582aa 0xf402484130372 0x5541a8801e8013)) (q (w 0x14bc004802710ca 0x26009803d0042 0x3c07d80230095 0x10041bd401f8072) (w 0xfc0e98659002a 0x8a40944021814e 0x1e1407d80f70642 0x7c3a7802111d2)))) (q (q (q (w 0xc42d1862b0bc6 0x14d4297877d019a 0x19c00980090072 0x7e2248009812e) (w 0x112010c12b0011 0xc42ea844700e6 0xf400480df001e 0x25c0338021003e)) (q (w 0x14d400c80130a66 0x10bc10e40098026 0x11c0d1400f8ec2 0x2404b80990012) (w 0x4e09182d28013 0x66136854d0325 0x205c061814102dd 0xa437a80670dd2))) (q (q (w 0x1041288346803f 0xbc00c4021839a 0x2541c680408047 0x8e0aa80228053) (w 0x1d72015c1e300cd 0x31c25780d1042a 0x7643e8802701ea 0xae015838111d2)) (q (w 0x734016c11302d9 0x76201cc05f004e 0xae0158457018e 0xe9c1e880a30839) (w 0x1d3a020c0090afa 0x12bc068841d044a 0x8c06e807d018e 0x23242958041004e))))))) (q (q (q (q (q (q (w 0x8e01588350012 0x8c013802d0041 0x542010c0090056 0xc42f7875d13e2) (w 0x1f440f180d901ea 0x172011c52b0076 0x8c4648021004a 0xfc05440218012)) (q (w 0x14ac0108023814e 0x37446481f68043 0x2403d808903b2 0x14ac0118021004b) (w 0x115c25780268043 0x233c02483270906 0x1a32011c0210572 0x182015c45b0416))) (q (q (w 0x3d446481530026 0x9c0aa80170056 0x364295807b0b5a 0x8c209804900fa) (w 0x2a2009c0210012 0x4c01f80a70a56 0x1d743e181da8027 0x4c00380208047)) (q (w 0x12a2009c449000f 0x8601f853f0fa2 0x3a2003c0070026 0x19b40d381e308f6) (w 0x11a43ce863d03f2 0x1d7441887830de6 0x17bc2d6862b0d7a 0x1ec06680010e5a)))) (q (q (q (w 0x600380090062 0x9443a781bd00e9 0x222c1998289033a 0x1cc03e80671162) (w 0x240008413019e 0x1f0c18c4001800e 0x1da43ae87830e9e 0x1e3a009c6bd0e5a)) (q (w 0x54c03381d11236 0x1d7441880230f86 0x29c01e803f0026 0x600380090002) (w 0x29c0094023804a 0x1c011803f007a 0x1c0868004800f 0x60008023007a))) (q (q (w 0x4002c0210891 0x259a003c5310003 0x8a4506401384c6 0xecc02d81d10556) (w 0xc42f7888b0b6a 0x2010c07b0b5a 0xd4403140238a5a 0x7442ea83f707ca)) (q (w 0x14b403580170062 0x12bc0b08316802f 0x15f40578055074e 0xc22012c00b0116) (w 0x161c0cb80250356 0xbc296807b0032 0x2404581e301ba 0xc52012c02702aa))))) (q (q (q (q (w 0x7643e88073116a 0x25440f5402780ce 0xae08a87310ce2 0x22d418a822d0279) (w 0x108c00f80f31116 0xc406685ef0c56 0x19c01388e90056 0x5a00fc0d105ae)) (q (w 0x108a00bc067116a 0x5c3e880f30552 0x8c00f846911d2 0x4004802500ce) (w 0xdc1c54017800e 0x22d4035401f8116 0x74474402580ce 0x14b403380250fa2))) (q (q (w 0x5c01885ef003e 0xe40008009000e 0x6ac26940078012 0x78c29886650ebe) (w 0x5e37480010012 0x17ec45a87d10cc9 0x207c0118761045a 0x2400b85310ebe)) (q (w 0x19ba003c0070002 0xcfc4a883310b1a 0x9ac18d80a30c3a 0x80c1a883a7037a) (w 0x78c005890d01ce 0x14c404687dd0a5a 0x108a00bc0070002 0x19c257849100ca)))) (q (q (q (w 0x2c00680550902 0x19a41c7865e803b 0xe54282401f8cc2 0x1ca439081bd0756) (w 0x654014872f067e 0x7400f81ab0a2e 0x17bc2c3862b0c3a 0x1ec066826b0b8a)) (q (w 0xb5c01780230062 0x2240ec80d101ba 0x42988009002e 0x28642114017800e) (w 0x8c43a1401d8b6a 0x14b400e87330e82 0x9ac2f7861d084e 0x374006838b0062))) (q (q (w 0x128400b808903b2 0x5e00380010a62 0x1a8c10c8a190d05 0x8c3b0821f0bf6) (w 0x2240ec86650356 0x14c400b875f0012 0x14a00bc0070002 0x8bc3ea82d5028a)) (q (w 0x14c4148879507b6 0xd8c01989bd013a 0x17c06e80d70ff6 0x8c044886506f2) (w 0x5c00380010012 0x1c94027875e803f 0x6ac157866e8047 0x9615282c712a2)))))) (q (q (q (q (q (w 0x1ccc39d805b0579 0x740478a190e42 0xf1401885ef0b6a 0x1874213807b0b0e) (w 0x14c402a802304d6 0x374017800d0716 0x7c296808903b2 0x24003801708ae)) (q (w 0x7b434140078002 0x14b43d481170dd2 0xc403d85ef0b5a 0x6c033813b0652) (w 0x33c0cc807d0022 0x1c00480490826 0xe4004400d8002 0x1e0038877001a))) (q (q (w 0x1f44012801312a1 0x16c007839b0042 0x14c401885ef0a5a 0x1c01e803f0012) (w 0x24c350400d8002 0x74c3a286b90ea6 0x1874213852d00b6 0x34008c06704d6)) (q (w 0xf401f80a70002 0xbd43a9400d800e 0x81400a83510452 0xf405380690742) (w 0x1ec2d68089007e 0x1f4421180668027 0x17bc1d38013116a 0x16c007803103a2)))) (q (q (q (w 0xfc000852d0a62 0xd40068007007a 0x29c0088000801b 0x34003803d007e) (w 0x162978001800a 0x1e1ad885f0ce1 0x1a006c5330001 0x3e44580078bf6)) (q (w 0x3a008c0fd025d 0x2447480f7000a 0x3e00680010022 0xd1c00c815503bd) (w 0x4429785351192 0x22406e802f0142 0x3e0048001001e 0x407d807d01ad))) (q (q (w 0xa22007c449001e 0x24dc0028535122e 0x3f4007803f0012 0x142008c00d0002) (w 0xfc00080110a6a 0x87c18e4011801e 0x2044648015000e 0x340028535007e)) (q (w 0x3c00080090022 0x98c43889a68023 0x1c1f4862704ea 0x52009c07b0b5a) (w 0xdf4083810b0182 0x178c31d8015809a 0x4e42580cd0026 0x27c0fd83d300e1))))) (q (w 0x540034017814a 0x178c31d8017040a 0x2c009884b019a 0x1f43e888870006) (w 0xfc004800d000a 0x4407d800f007a 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h67 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520105 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1392 u95 95) u123 123),Z2339,Z3789⟩,⟨(R u79 Z545 79),(R (R u32 Z1630 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨(R Z829 u96 96),(R u98 Z1932 98),Z3085,Z4056⟩,⟨(R u82 Z1108 82),Z2170,Z3538,Z4161⟩⟩,⟨⟨(R u1 Z207 1),Z1429,(R u63 Z2385 63),Z3840⟩,⟨Z614,Z1751,Z2700,Z3951⟩,⟨Z926,(R Z2006 u111 111),(R (R Z3199 u61 61) u64 64),Z4103⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3613,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1473 u61 61),(R Z2461 u64 64),Z3876⟩,⟨Z674,(R u34 Z1802 34),(R Z2776 u56 56),Z4015⟩,⟨(R u18 Z985 18),Z2043,Z3323,Z4122⟩,⟨(R u57 Z1242 57),Z2250,Z3683,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R u32 Z789 32),Z1868,(R u57 Z2921 57),Z4036⟩,⟨Z1046,Z2086,Z3427,Z4140⟩,⟨(R u82 Z1323 82),(R Z2299 u61 61),Z3738,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u32 Z1399 32),Z2345,Z3803⟩,⟨(R u79 (R u67 Z555 67) 79),(R u34 (R u1 Z1666 1) 34),Z2656,Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),(R (R Z3094 u59 59) u64 64),Z4060⟩,⟨(R u82 Z1120 82),Z2177,Z3553,(R u82 Z1120 82)⟩⟩,⟨⟨Z261,(R Z1441 u96 96),(R u63 Z2396 63),Z3854⟩,⟨Z625,(R Z1770 u3 3),(R (R Z2721 u55 55) u61 61),Z3956⟩,⟨Z948,Z2011,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4108⟩,⟨(R u32 Z1187 32),Z2228,Z3617,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R (R Z1495 u95 95) u125 125),(R u128 Z2480 128),Z3882⟩,⟨Z721,(R u98 Z1826 98),Z2787,Z4022⟩,⟨(R u82 Z1000 82),Z2047,Z3331,Z4126⟩,⟨Z1256,Z2255,Z3691,Z1256⟩⟩,⟨⟨Z460,(R Z1552 u96 96),Z2594,Z3912⟩,⟨(R u32 Z793 32),Z1886,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4041⟩,⟨Z1064,(R (R (R Z2115 u73 73) u97 97) u121 121),Z3445,(R Z4145 u56 56)⟩,⟨Z1343,Z2311,Z3758,Z1343⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u32 Z1406 32),Z2359,Z3816⟩,⟨Z565,(R u98 Z1735 98),Z2680,Z3939⟩,⟨(R u82 Z909 82),Z1973,(R u128 Z3116 128),Z4079⟩,⟨(R Z1151 u55 55),(R Z2193 u59 59),Z3578,(R Z1151 u55 55)⟩⟩,⟨⟨Z304,Z1447,Z2446,Z3861⟩,⟨(R Z639 u15 15),Z1780,(R (R Z2747 u119 119) u125 125),Z3981⟩,⟨Z952,Z2020,(R u128 (R u127 Z3295 127) 128),Z4113⟩,⟨Z1211,Z2235,Z3632,Z1211⟩⟩,⟨⟨Z356,Z1500,(R u57 Z2499 57),Z3886⟩,⟨(R u79 Z755 79),(R u98 Z1837 98),Z2805,Z4026⟩,⟨(R u82 Z1011 82),Z2064,Z3339,Z4131⟩,⟨(R u18 Z1293 18),Z2259,Z3719,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1568 63),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨(R u32 Z797 32),(R (R Z1903 u69 69) u97 97),(R u57 Z2966 57),Z4045⟩,⟨Z1076,(R u34 Z2132 34),Z3489,Z4151⟩,⟨(R Z1364 u59 59),(R (R Z2326 u111 111) u125 125),Z3763,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u32 Z1413 32),Z2364,Z3833⟩,⟨Z590,(R u98 Z1740 98),Z2695,Z3945⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1983 u55 55),Z3195,Z4093⟩,⟨Z1156,Z2200,Z3593,Z1156⟩⟩,⟨⟨(R (R Z322 u3 3) u15 15),(R Z1469 u61 61),(R Z2456 u64 64),Z3868⟩,⟨Z654,(R u67 Z1791 67),(R (R Z2752 u119 119) u125 125),Z3997⟩,⟨(R u67 Z963 67),Z2039,Z3317,Z4117⟩,⟨(R Z1233 u96 96),Z2241,Z3641,(R Z1233 u96 96)⟩⟩,⟨⟨Z402,(R u32 Z1504 32),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1854,(R u128 Z2902 128),(R Z4030 u56 56)⟩,⟨Z1032,(R u57 Z2076 57),Z3385,Z4135⟩,⟨(R u18 Z1306 18),Z2269,Z3725,(R u18 Z1306 18)⟩⟩,⟨⟨Z528,(R u32 Z1620 32),Z2636,Z3924⟩,⟨(R u79 Z808 79),(R u34 Z1916 34),Z2978,Z4051⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),Z3496,Z4156⟩,⟨Z1370,Z2330,Z3774,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1393 u95 95) u123 123),Z2341,Z3794⟩,⟨(R u67 Z546 67),(R (R u32 Z1631 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3087,Z4057⟩,⟨(R u82 Z1109 82),Z2171,Z3539,(R Z4163 u56 56)⟩⟩,⟨⟨(R u1 Z211 1),Z1430,(R u63 Z2388 63),Z3841⟩,⟨Z615,Z1752,Z2706,Z3952⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4104⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3614,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),Z1479,(R u128 Z2475 128),Z3878⟩,⟨Z675,(R u34 Z1810 34),(R Z2779 u56 56),Z4017⟩,⟨(R u18 Z986 18),Z2044,Z3325,Z4123⟩,⟨Z1247,Z2252,Z3684,Z1247⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z790,Z1877,(R u57 Z2922 57),Z4038⟩,⟨Z1051,Z2091,Z3434,Z4142⟩,⟨(R u82 Z1325 82),(R Z2300 u61 61),Z3739,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u32 Z1400 32),Z2349,Z3806⟩,⟨(R u79 (R u67 Z556 67) 79),(R u34 (R u1 Z1668 1) 34),(R Z2670 u56 56),Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64),(R Z4061 u56 56)⟩,⟨Z1129,Z2183,Z3572,Z1129⟩⟩,⟨⟨Z262,(R Z1443 u96 96),(R u63 Z2399 63),Z3858⟩,⟨Z628,Z1777,(R (R Z2722 u55 55) u61 61),(R Z3957 u56 56)⟩,⟨(R u67 Z949 67),Z2013,(R u128 (R u127 Z3291 127) 128),Z4109⟩,⟨(R u32 Z1190 32),Z2229,Z3618,(R u32 Z1190 32)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1496 u95 95) u125 125),(R u128 Z2481 128),Z3883⟩,⟨Z722,(R u98 Z1827 98),Z2788,Z4023⟩,⟨(R u82 Z1007 82),Z2052,Z3333,Z4127⟩,⟨Z1262,Z2256,Z3697,Z1262⟩⟩,⟨⟨(R Z484 u2 2),(R u63 (R u32 Z1557 32) 63),Z2597,Z3913⟩,⟨(R u32 Z794 32),Z1892,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4042⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3456,(R Z4146 u56 56)⟩,⟨Z1344,Z2320,Z3759,Z1344⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u32 Z1407 32),Z2361,Z3817⟩,⟨Z569,(R u98 Z1736 98),Z2681,Z3941⟩,⟨(R u82 Z910 82),Z1976,(R Z3121 u123 123),Z4081⟩,⟨(R Z1153 u55 55),(R Z2195 u59 59),Z3579,(R Z1153 u55 55)⟩⟩,⟨⟨Z310,Z1452,Z2448,Z3863⟩,⟨(R Z640 u15 15),(R u67 Z1781 67),(R (R Z2748 u119 119) u125 125),Z3983⟩,⟨(R u67 Z960 67),Z2026,(R u128 (R u127 Z3296 127) 128),Z4114⟩,⟨Z1215,Z2236,Z3633,Z1215⟩⟩,⟨⟨Z379,(R u32 Z1501 32),Z2511,Z3895⟩,⟨(R u79 Z761 79),(R u98 Z1838 98),(R u128 Z2896 128),Z4027⟩,⟨Z1021,Z2065,Z3341,Z4132⟩,⟨(R u18 Z1297 18),Z2262,Z3721,(R u18 Z1297 18)⟩⟩,⟨⟨Z512,(R u63 Z1571 63),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R u79 Z804 79),Z1905,(R u57 Z2969 57),(R Z4046 u56 56)⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),Z3491,Z4152⟩,⟨(R Z1366 u59 59),(R Z2327 u125 125),Z3764,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1423,Z2365,Z3835⟩,⟨Z604,(R u98 Z1742 98),Z2696,Z3947⟩,⟨Z917,(R Z1984 u55 55),Z3196,(R Z4095 u56 56)⟩,⟨(R Z1176 u95 95),Z2205,Z3594,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R Z1470 u61 61),(R Z2458 u64 64),Z3873⟩,⟨(R u79 Z660 79),(R u67 Z1792 67),Z2753,Z3999⟩,⟨(R u18 Z971 18),Z2040,Z3318,Z4118⟩,⟨(R Z1234 u96 96),Z2242,Z3644,(R Z1234 u96 96)⟩⟩,⟨⟨Z404,Z1507,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1855,(R u128 Z2903 128),Z4032⟩,⟨Z1037,Z2077,Z3399,Z4136⟩,⟨(R u82 Z1316 82),Z2275,Z3733,(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z533 u3 3) u15 15),(R u32 Z1623 32),(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨(R u79 Z810 79),(R u34 Z1917 34),Z2991,Z4053⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3498,Z4157⟩,⟨(R Z1388 u95 95),Z2331,Z3784,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1394,Z2342,Z3799⟩,⟨(R u67 Z547 67),(R (R u32 Z1632 32) u64 64),Z2647,Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4058⟩,⟨(R u82 Z1113 82),Z2174,Z3540,(R Z4164 u56 56)⟩⟩,⟨⟨Z247,Z1436,(R u63 Z2390 63),Z3847⟩,⟨Z616,Z1754,Z2707,Z3954⟩,⟨(R Z940 u3 3),(R (R Z2009 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4105⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3615,Z1182⟩⟩,⟨⟨Z336,Z1481,Z2476,Z3880⟩,⟨Z694,(R u34 Z1811 34),Z2782,Z4018⟩,⟨(R u82 Z997 82),Z2045,Z3327,Z4124⟩,⟨(R u57 Z1248 57),Z2253,Z3686,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z424 1),Z1534,(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨(R u32 Z791 32),Z1880,(R u57 Z2932 57),Z4039⟩,⟨Z1053,(R (R Z2112 u73 73) u97 97),Z3439,Z4143⟩,⟨Z1337,(R Z2302 u61 61),Z3741,Z1337⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u32 Z1401 32),Z2356,Z3808⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1669 1) 34),(R Z2673 u56 56),(R Z3936 u56 56)⟩,⟨(R u82 Z906 82),Z1958,(R u128 Z3114 128),Z4063⟩,⟨Z1130,Z2188,Z3574,Z1130⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1445 u96 96),Z2435,Z3859⟩,⟨Z637,Z1778,(R (R Z2726 u55 55) u61 61),Z3959⟩,⟨Z950,Z2015,(R u128 (R u127 Z3292 127) 128),(R Z4110 u56 56)⟩,⟨(R u32 Z1196 32),Z2230,Z3619,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1497 u95 95) u125 125),(R Z2483 u111 111),Z3884⟩,⟨(R u79 Z751 79),(R u98 Z1828 98),Z2789,Z4024⟩,⟨(R u82 Z1009 82),Z2055,Z3335,Z4128⟩,⟨(R (R (R Z1285 u73 73) u81 81) u121 121),Z2257,Z3716,(R (R (R Z1285 u73 73) u81 81) u121 121)⟩⟩,⟨⟨Z497,(R u63 (R u32 Z1560 32) 63),Z2598,(R Z3914 u56 56)⟩,⟨Z795,(R (R Z1900 u69 69) u97 97),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4043⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2122 34),Z3458,Z4149⟩,⟨Z1355,(R (R Z2323 u111 111) u125 125),Z3760,Z1355⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u32 Z1411 32),Z2362,Z3823⟩,⟨Z587,(R u98 Z1737 98),Z2682,Z3943⟩,⟨(R u82 Z912 82),(R Z1979 u55 55),Z3177,Z4083⟩,⟨(R Z1154 u55 55),(R Z2196 u59 59),Z3589,(R Z1154 u55 55)⟩⟩,⟨⟨Z316,Z1455,Z2450,Z3864⟩,⟨(R u79 Z647 79),Z1789,(R (R Z2750 u119 119) u125 125),Z3985⟩,⟨Z961,Z2029,(R u128 (R u127 Z3298 127) 128),Z4115⟩,⟨Z1218,Z2239,Z3635,Z1218⟩⟩,⟨⟨Z397,(R u32 Z1502 32),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3896⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1839 98),(R u128 Z2899 128),Z4028⟩,⟨Z1023,(R u57 Z2067 57),Z3352,Z4133⟩,⟨(R u18 Z1299 18),Z2265,Z3722,(R u18 Z1299 18)⟩⟩,⟨⟨Z516,(R u32 Z1617 32),(R (R Z2620 u55 55) u59 59),Z3922⟩,⟨(R u79 Z805 79),(R u34 Z1906 34),(R u57 Z2971 57),Z4048⟩,⟨(R u18 Z1087 18),(R u34 Z2137 34),Z3493,Z4153⟩,⟨(R Z1367 u59 59),(R (R Z2328 u111 111) u125 125),Z3765,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z1424,Z2368,Z3837⟩,⟨Z610,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3949⟩,⟨Z922,Z1988,Z3197,Z4099⟩,⟨(R (R Z1177 u95 95) u119 119),Z2211,Z3595,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z332 67),(R Z1471 u61 61),(R Z2459 u64 64),Z3874⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 Z1800 34),Z2761,(R Z4009 u56 56)⟩,⟨(R u18 Z981 18),Z2041,Z3319,Z4119⟩,⟨Z1235,Z2243,Z3665,Z1235⟩⟩,⟨⟨(R u1 Z414 1),Z1510,(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1866,(R u128 Z2905 128),Z4033⟩,⟨Z1038,(R u57 Z2080 57),Z3412,(R Z4137 u56 56)⟩,⟨(R u82 Z1319 82),Z2276,Z3735,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R (R u32 Z1628 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨(R u79 Z812 79),(R u34 Z1918 34),(R Z3016 u121 121),Z4054⟩,⟨(R u82 Z1103 82),(R u98 Z2152 98),Z3521,(R Z4158 u56 56)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2332,Z3786,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u32 Z1395 32),Z2343,Z3800⟩,⟨Z548,(R u34 (R u1 Z1663 1) 34),Z2655,Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64),Z4059⟩,⟨(R u82 Z1115 82),Z2175,Z3543,Z4167⟩⟩,⟨⟨Z249,Z1440,(R u63 Z2394 63),Z3849⟩,⟨Z618,Z1763,Z2710,Z3955⟩,⟨(R Z941 u3 3),(R (R Z2010 u111 111) u119 119),(R u63 Z3246 63),Z4107⟩,⟨(R u32 Z1184 32),Z2223,Z3616,(R u32 Z1184 32)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),Z1490,(R u128 Z2477 128),Z3881⟩,⟨Z695,(R u34 Z1815 34),Z2783,Z4020⟩,⟨(R u82 Z998 82),Z2046,Z3328,Z4125⟩,⟨(R u57 Z1254 57),Z2254,Z3688,(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z426 1),Z1536,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z792,Z1881,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4040⟩,⟨Z1058,(R (R (R Z2114 u73 73) u97 97) u121 121),Z3441,Z4144⟩,⟨Z1341,Z2309,Z3756,Z1341⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1404,Z2357,Z3813⟩,⟨(R u67 Z558 67),(R u34 (R Z1729 u2 2) 34),Z2678,Z3938⟩,⟨(R u82 Z907 82),Z1969,(R u128 Z3115 128),Z4064⟩,⟨Z1141,(R Z2191 u59 59),Z3575,Z1141⟩⟩,⟨⟨Z300,(R Z1446 u96 96),Z2436,Z3860⟩,⟨Z638,(R u67 Z1779 67),Z2745,Z3960⟩,⟨(R u67 Z951 67),Z2016,(R u128 (R u127 Z3293 127) 128),Z4112⟩,⟨(R u32 Z1199 32),Z2233,Z3620,(R u32 Z1199 32)⟩⟩,⟨⟨Z353,(R (R Z1499 u95 95) u125 125),Z2488,Z3885⟩,⟨(R u79 Z752 79),(R u98 Z1836 98),Z2804,Z4025⟩,⟨(R u82 Z1010 82),Z2063,Z3337,(R Z4129 u56 56)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u121 121),Z2258,Z3718,(R (R (R Z1286 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 (R u32 Z1562 32) 63),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R u32 Z796 32),(R (R Z1901 u69 69) u97 97),Z2965,Z4044⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2125 34),Z3488,Z4150⟩,⟨(R Z1363 u59 59),(R (R Z2325 u111 111) u125 125),Z3762,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1412 32),Z2363,Z3830⟩,⟨Z588,(R u98 Z1739 98),Z2694,Z3944⟩,⟨(R u82 Z914 82),(R Z1982 u55 55),Z3194,Z4085⟩,⟨(R Z1155 u55 55),Z2198,Z3591,(R Z1155 u55 55)⟩⟩,⟨⟨(R (R Z321 u3 3) u15 15),Z1464,Z2453,Z3866⟩,⟨(R u79 Z648 79),(R u67 Z1790 67),(R Z2751 u125 125),Z3995⟩,⟨(R u67 Z962 67),(R Z2034 u56 56),(R u128 (R Z3316 u96 96) 128),Z4116⟩,⟨(R Z1232 u96 96),Z2240,Z3639,(R Z1232 u96 96)⟩⟩,⟨⟨Z399,(R u32 Z1503 32),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3900⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1852,(R u128 Z2900 128),Z4029⟩,⟨Z1025,(R u57 Z2070 57),Z3384,Z4134⟩,⟨(R u18 Z1302 18),Z2267,Z3724,(R u18 Z1302 18)⟩⟩,⟨⟨Z522,(R u32 Z1618 32),Z2623,Z3923⟩,⟨(R u79 Z807 79),(R u34 Z1910 34),(R u57 Z2972 57),Z4049⟩,⟨(R u18 Z1088 18),(R u98 Z2145 98),Z3495,(R Z4154 u56 56)⟩,⟨Z1369,Z2329,Z3773,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1428,Z2370,Z3839⟩,⟨Z612,Z1746,Z2699,Z3950⟩,⟨Z924,(R (R Z2005 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4101⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3596,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z333 67),(R Z1472 u61 61),(R Z2460 u64 64),Z3875⟩,⟨Z671,(R u34 Z1801 34),Z2762,Z4013⟩,⟨(R u18 Z983 18),Z2042,Z3321,(R Z4120 u56 56)⟩,⟨Z1236,Z2249,Z3680,Z1236⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z777,Z1867,(R Z2908 u119 119),Z4034⟩,⟨Z1043,(R u57 Z2083 57),Z3417,Z4139⟩,⟨(R u82 Z1322 82),(R Z2297 u61 61),Z3737,(R u82 Z1322 82)⟩⟩,⟨⟨(R u79 Z544 79),(R (R u32 Z1629 32) u64 64),(R Z2643 u119 119),Z3929⟩,⟨Z814,(R u34 Z1922 34),Z3071,Z4055⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3536,Z4160⟩,⟨(R (R Z1390 u95 95) u123 123),Z2333,Z3787,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
