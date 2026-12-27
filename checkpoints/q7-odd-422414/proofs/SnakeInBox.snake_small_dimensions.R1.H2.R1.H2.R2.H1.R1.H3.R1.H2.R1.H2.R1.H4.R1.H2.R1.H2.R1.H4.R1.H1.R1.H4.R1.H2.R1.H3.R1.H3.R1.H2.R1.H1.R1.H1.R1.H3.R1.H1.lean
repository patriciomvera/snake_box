import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2084276 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 117657408552976) (lf 286727) (lf 286727)) (lf 1876137) (lf 129207314784459) (lf 110016382146554406048989228)) (node (node (lf 9887797121271134789642) (lf 12215148598) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11611234445) (lf 8265082710607389065360) (lf 942183)) (node (node (lf 14161207443) (lf 15369453626) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 53332287332377) (lf 3162395)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (lf 95509714816837451367415836) (lf 1794263) (lf 3490127))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 819747502366670982) (lf 7315496973) (lf 9298226494919463764140)) (node (node (lf 43433863553039) (lf 835619) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510375) (lf 981902380739747986) (lf 16712106216)) (node (node (lf 17044108140563) (lf 16107044928) (lf 17044108140563) (lf 17044108140563)) (lf 3825655831) (lf 8265118743802991411352) (lf 3260709)) (node (node (lf 51131384569883) (lf 15704342630) (lf 51131384569883) (lf 51131384569883)) (lf 175926223011888) (lf 106994141352965631956762658) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957384) (lf 1504245711217672206) (lf 7852679251)) (node (node (lf 927837190347636870) (lf 117659421818926) (lf 927837190347636870) (lf 927837190347636870)) (lf 62126769446953) (lf 16443449557) (lf 139104597278908)) (node (node (lf 118209782145159) (lf 119860592590926) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023593) (lf 53332555817045) (lf 3309875)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 6912794663) (lf 3309933))) (node (node (node (lf 2885902347) (lf 12482723870) (lf 2885902347) (lf 2885902347)) (lf 129204361715851) (lf 62128917192721) (lf 139104933028083)) (node (node (lf 7674638256168252850312) (lf 123157516910646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031301390908245950482) (lf 14564384967) (lf 3211529)) (node (node (lf 720660063086346376) (lf 131955757547606) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366643826842) (lf 121510733389981) (lf 3547567)) (node (lf 417827) (lf 14564335817) (lf 1630362445917470762) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 1026919682631073954) (lf 129207314768011) (lf 132507057873101)) (node (node (lf 95118293049483) (lf 1335360) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 8855446076609772716176) (lf 843831)) (node (node (lf 1220629) (lf 133053390143546) (lf 1220629) (lf 1220629)) (lf 4094074901) (lf 103972048106303450790821912) (lf 3391773)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021037) (lf 1843297) (lf 3277139))) (node (node (node (lf 13355786375) (lf 10201382936) (lf 13355786375) (lf 13355786375)) (lf 3825541159) (lf 13758980237) (lf 1657386792527921232)) (node (node (lf 43432789794823) (lf 16107044899) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688270) (lf 1744981) (lf 68726792364093)) (node (node (lf 30238650327059) (lf 13825065027) (lf 30238650327059) (lf 30238650327059)) (lf 12282380438) (lf 12765561280206010400794) (lf 3211559)) (node (node (lf 88521223397525) (lf 16912449638) (lf 88521223397525) (lf 88521223397525)) (lf 680003) (lf 860261) (lf 3539297))) (node (node (node (lf 110512261111943) (lf 123155772080156) (lf 110512261111943) (lf 110512261111943)) (lf 32438747488267) (lf 936862535504150670) (lf 134706483716275)) (node (node (lf 10035389090457605750792) (lf 11677777966) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030849709) (lf 16443416725) (lf 3187075)) (node (node (lf 31337759285257) (lf 13825261646) (lf 31337759285257) (lf 31337759285257)) (lf 33539064422427) (lf 68725718605909) (lf 3359035)) (node (lf 157232243359766) (lf 118210990497927) (lf 62129454243881) (lf 3408241))) (node (node (node (lf 10403029131) (lf 14630469662) (lf 10403029131) (lf 10403029131)) (lf 8633913990596238000266) (lf 132505178595529) (lf 139104664576181)) (node (node (lf 5570207763) (lf 128655075131446) (lf 5570207763) (lf 5570207763)) (lf 133603213615283) (lf 14430134423) (lf 3326217)) (node (node (lf 972865490711134344) (lf 123159932829786) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738222026805) (lf 139103322218701) (lf 3260741)) (node (lf 1466531) (lf 15638012041) (lf 130307900137643) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 56628003266567) (lf 1679437) (lf 130307900154029)) (node (node (lf 112711552966797) (lf 14362632278) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 50033618214931) (lf 8121131097)) (node (node (lf 10182981059645284720658) (lf 13825065024) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443154611) (lf 136903762043081) (lf 3408159)) (node (node (lf 120409073868947) (lf 16107044965) (lf 120409073868947) (lf 120409073868947)) (lf 851282596235411612) (lf 193520556802128) (lf 3359067))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 3825541129) (lf 15906611405) (lf 132507057856721)) (node (node (lf 96216999387271) (lf 16643981347) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622125) (lf 7852466261) (lf 1711436585126035516)) (node (node (lf 47832447049751) (lf 1876035) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558581) (lf 14832853203) (lf 3408175)) (node (node (lf 103914654638229) (lf 138554169589866) (lf 103914654638229) (lf 103914654638229)) (lf 1745097) (lf 1908965) (lf 3342697))) (node (node (node (lf 756688309946753158) (lf 131951865233436) (lf 756688309946753158) (lf 756688309946753158)) (lf 102816082665643) (lf 62127843434569) (lf 134156727894194)) (node (node (lf 97317584773257) (lf 136351119769646) (lf 97317584773257) (lf 97317584773257)) (lf 132503030833297) (lf 5973401671) (lf 3293443)) (node (node (lf 10330573028832560988180) (lf 136353267253326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1414163272302936090) (lf 53332555767837) (lf 3277117)) (node (lf 88521223381137) (lf 5973286983) (lf 132506789159081) (lf 3539313))) (node (node (node (lf 11476787339) (lf 835614) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 132506252353741) (lf 9298276040563618513076)) (node (node (lf 3422773267) (lf 138550679928886) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 1777753) (lf 3490065)) (node (node (lf 17044376608779) (lf 128657491050586) (lf 17044376608779) (lf 17044376608779)) (lf 68723570860085) (lf 139103053652125) (lf 3342663)) (node (lf 368681) (lf 58829174317131) (lf 1062978719843958954) (lf 85771570872336)))) (node (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 7315529805) (lf 139104127393965)) (node (node (lf 17043571204107) (lf 15033720928) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417126) (lf 133605361361107) (lf 8120901689)) (node (node (lf 810733705035423890) (lf 827456) (lf 810733705035423890) (lf 810733705035423890)) (lf 1499191) (lf 136903762026649) (lf 3522847)) (node (node (lf 981886983818403978) (lf 16643981413) (lf 981886983818403978) (lf 981886983818403978)) (lf 1135011022027194524) (lf 15101272273) (lf 3539291))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (lf 15637749927) (lf 1695823) (lf 132506990543024)) (node (node (lf 113811198697607) (lf 100067235512366) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688721) (lf 14832804051) (lf 139104664395965)) (node (node (lf 100615582834823) (lf 16241279043) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136281) (lf 14698569931) (lf 3244337)) (node (node (lf 6936696433977169445004) (lf 136355683172466) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1876181) (lf 7047274567) (lf 3506539))) (node (node (node (lf 1006739467) (lf 286750) (lf 1006739467) (lf 1006739467)) (lf 129205167038635) (lf 62128917192781) (lf 2007157)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026328720) (lf 5839052823) (lf 3514795)) (node (node (lf 88520954929289) (lf 14362124374) (lf 88520954929289) (lf 88520954929289)) (lf 103916399583387) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 123156108083344) (lf 5973286921) (lf 1117020815994978472) (lf 3252619))) (node (node (node (lf 13624500363) (lf 16643981342) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 123709085524113) (lf 991347)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3211543)) (node (node (lf 32437673615379) (lf 138553095848026) (lf 32437673615379) (lf 32437673615379)) (lf 68723839311925) (lf 9298167940976811278492) (lf 3342667)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 62129722712141) (lf 100065222246416))))) (node (node (node (node (node (lf 155659) (lf 119856431841296) (lf 155659) (lf 155659)) (lf 1482925) (lf 129206375243915) (lf 110016824868412175078228012)) (node (node (lf 86321394720907) (lf 12482723875) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 8855378520966094717072) (lf 942167)) (node (node (lf 12013756563) (lf 12483084346) (lf 12013756563) (lf 12013756563)) (lf 4094107701) (lf 66526963769417) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 131956428636256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103916399665309) (lf 1794255) (lf 3539279))) (node (node (node (lf 9597689991) (lf 119856968712216) (lf 9597689991) (lf 9597689991)) (lf 819750800901554310) (lf 14027432139) (lf 9298240007367613317292)) (node (node (lf 25840603750411) (lf 1335398) (lf 25840603750411) (lf 25840603750411)) (lf 96218744414351) (lf 1089988771796639890) (lf 16712106200)) (node (node (lf 17044108140551) (lf 16241279040) (lf 17044108140551) (lf 17044108140551)) (lf 3691307031) (lf 1794139) (lf 3309861)) (node (node (lf 10478164998020038606868) (lf 16107044966) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 175926222979120) (lf 128658163130530) (lf 3473761))) (node (node (node (lf 110510650499207) (lf 113260167282716) (lf 110510650499207) (lf 110510650499207)) (lf 1400875) (lf 14027448523) (lf 7718199347)) (node (node (lf 1187857) (lf 119858445107246) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 14564368533) (lf 139104060407996)) (node (node (lf 963853893275631750) (lf 123159127523406) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524816023577) (lf 53332555817037) (lf 3326259)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 1908841) (lf 3342701))) (node (node (node (lf 5033385995) (lf 524318) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 101553901283135817486237712) (lf 136905641320661)) (node (node (lf 7674638256168252833928) (lf 12214640694) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 14564384919) (lf 3227913)) (node (node (lf 7969714099905612644488) (lf 133055269191766) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643761306) (lf 139103053766813) (lf 3178821)) (node (lf 811043) (lf 15638077641) (lf 1630362445917274154) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 981897982156300426) (lf 132507057873069)) (node (node (lf 112710479093899) (lf 13825064995) (lf 112710479093899) (lf 112710479093899)) (lf 12684992653) (lf 1728595) (lf 712759)) (node (node (lf 29138736029715) (lf 136351925076026) (lf 29138736029715) (lf 29138736029715)) (lf 7852236853) (lf 136903762043093) (lf 3490077)) (node (node (lf 102814874558603) (lf 835685) (lf 102814874558603) (lf 102814874558603)) (lf 139100906021021) (lf 53332555800657) (lf 3424599))) (node (node (node (lf 10134610055) (lf 128653061865496) (lf 10134610055) (lf 10134610055)) (lf 2751782921) (lf 14832771277) (lf 1657386792527921200)) (node (node (lf 43433863667727) (lf 16107462768) (lf 43433863667727) (lf 43433863667727)) (lf 96768768655502) (lf 5973385299) (lf 1711436585663037532)) (node (node (lf 47830836371475) (lf 14362001475) (lf 47830836371475) (lf 47830836371475)) (lf 100617260679318) (lf 1558296054712647706) (lf 3244331)) (node (node (lf 103914654638235) (lf 131957099724906) (lf 103914654638235) (lf 103914654638235)) (lf 811075) (lf 893029) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 10469810204) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 1712209) (lf 134706483585203)) (node (node (lf 88520417992841) (lf 128654538260526) (lf 88520417992841) (lf 88520417992841)) (lf 97318524493969) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 48932092846101) (lf 128656685744206) (lf 48932092846101) (lf 48932092846101)) (lf 11584825526706189451290) (lf 68725718605901) (lf 3391803)) (node (lf 157232243359758) (lf 113263121064070) (lf 108807751456828358694338600) (lf 3457393))) (node (node (node (lf 11476770955) (lf 15033171998) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 114912858284177) (lf 139104933028053)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 133602810945683) (lf 118211661586583) (lf 3244301)) (node (node (lf 972865490711117960) (lf 14630559834) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738222026797) (lf 123709890863261) (lf 3293509)) (node (lf 1859747) (lf 8560262142083443769480) (lf 129758144512202) (lf 3539325)))) (node (node (node (node (lf 89070240874630) (lf 85772107743256) (lf 89070240874630) (lf 89070240874630)) (lf 88859811120682653817520134) (lf 6241755211) (lf 139104396091597)) (node (node (lf 918828891648401546) (lf 14630469667) (lf 918828891648401546) (lf 918828891648401546)) (lf 1433647) (lf 63228026183699) (lf 8121131065)) (node (node (lf 86321931657363) (lf 14362001472) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 119311441666201) (lf 3440927)) (node (node (lf 120409073868939) (lf 16108003440) (lf 120409073868939) (lf 120409073868939)) (lf 1135011022429913260) (lf 193520556769360) (lf 3391835))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 14832738445) (lf 132507057660081)) (node (node (lf 113809185431687) (lf 16644333688) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622121) (lf 5973385237) (lf 14020088509751603462204)) (node (node (lf 84023517546404981246148614) (lf 835651) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737953558569) (lf 14832853195) (lf 3457327)) (node (node (lf 103914654638221) (lf 133057014022256) (lf 103914654638221) (lf 103914654638221)) (lf 1876169) (lf 1941733) (lf 3359083))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 62128917192783) (lf 134156727763122)) (node (node (lf 114909770817673) (lf 138550143057966) (lf 114909770817673) (lf 114909770817673)) (lf 132503030800529) (lf 48934106488855) (lf 3326211)) (node (node (lf 10330573028832560971784) (lf 138552290541646) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1414162721943142426) (lf 68725987057741) (lf 3326269)) (node (lf 123705863938201) (lf 4899528713) (lf 136904835670185) (lf 3178869))) (node (node (node (lf 13624270987) (lf 15704342558) (lf 13624270987) (lf 13624270987)) (lf 3288702989) (lf 123709085556881) (lf 9150688575524852891828)) (node (node (lf 5570256915) (lf 12482773050) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 53332287348821) (lf 3424531)) (node (node (lf 32437673631771) (lf 131956025983066) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860077) (lf 9298167940976811344076) (lf 3375433)) (node (lf 434221) (lf 58829979639883) (lf 129207784521898) (lf 9663922192)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 5436448781) (lf 9298240007368016167116)) (node (node (lf 43431850270727) (lf 1876003) (lf 43431850270727) (lf 43431850270727)) (lf 1360113478899417102) (lf 133605361377491) (lf 66527500640313)) (node (node (lf 954862087250813074) (lf 1876032) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655859) (lf 136904298930377) (lf 3178789)) (node (node (lf 981886983751221386) (lf 16644874360) (lf 981886983751221386) (lf 981886983751221386)) (lf 35738222010417) (lf 15101206689) (lf 3244381))) (node (node (node (lf 9740205152083120300038) (lf 100066027552796) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653513) (lf 1504246261309063238) (lf 132506722107568)) (node (node (lf 927820697673220230) (lf 102266258800686) (lf 927820697673220230) (lf 927820697673220230)) (lf 35737416605713) (lf 16443416787) (lf 139104127525053)) (node (node (lf 118207768879239) (lf 16643981379) (lf 118207768879239) (lf 118207768879239)) (lf 35737953542169) (lf 14698569883) (lf 3162419)) (node (node (lf 8117288054694580748428) (lf 138554706460786) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125358554317000) (lf 7047274535) (lf 3539307))) (node (node (node (lf 1812062219) (lf 1335326) (lf 1812062219) (lf 1812062219)) (lf 129204227498123) (lf 53331750395921) (lf 68727597867093)) (node (node (lf 7674566190327676371080) (lf 113261912113206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961229026295952) (lf 12617969311018801217558) (lf 3547567)) (node (node (lf 119307817394327) (lf 15369683030) (lf 119307817394327) (lf 119307817394327)) (lf 102816351084699) (lf 139103053766869) (lf 3473729)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 1925227) (lf 3277175))) (node (node (node (lf 7453250302387237781643) (lf 16912449566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 132505178546321) (lf 991335)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 48934106505241) (lf 3277079)) (node (node (lf 50029859659795) (lf 15033213024) (lf 50029859659795) (lf 50029859659795)) (lf 35738221912093) (lf 1843419) (lf 3359055)) (node (lf 1482915) (lf 99740291233316286277107722) (lf 68726792478797) (lf 102264245534736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123154966773776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876141) (lf 129207314800843) (lf 110016824881924623227781164)) (node (node (lf 95117487743115) (lf 12483584058) (lf 95117487743115) (lf 95117487743115)) (lf 12685025453) (lf 8855446076609906966672) (lf 942135)) (node (node (lf 14161240211) (lf 128655343566906) (lf 14161240211) (lf 14161240211)) (lf 3825639445) (lf 53332287234073) (lf 3277083)) (node (node (lf 85232590957988797898440714) (lf 133055940280416) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 139100906021045) (lf 1761487) (lf 3211601))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 14832738507) (lf 1974385)) (node (node (lf 43432789794827) (lf 15704342563) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 1089990970819895442) (lf 16712007896)) (node (node (lf 30238650343447) (lf 16643981376) (lf 30238650343447) (lf 30238650343447)) (lf 100617327796375) (lf 51133398212635) (lf 3326245)) (node (node (lf 10478164998020038606860) (lf 16241279078) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 581699) (lf 133056209641634) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 117658213859356) (lf 92919001325703) (lf 92919001325703)) (lf 32438747504683) (lf 14027448463) (lf 63228563054643)) (node (node (lf 10035244958226898321416) (lf 123156980039726) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 91882494582086001678942224) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 1253401) (lf 13825253454) (lf 1253401) (lf 1253401)) (lf 94300641405253634983526424) (lf 68725987057755) (lf 3178809)) (node (lf 17044242358287) (lf 56630151012359) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 5033517067) (lf 13825064990) (lf 5033517067) (lf 5033517067)) (lf 6862972516324592599178) (lf 132505178595533) (lf 136905641320629)) (node (node (lf 1543675923) (lf 15369420854) (lf 1543675923) (lf 1543675923)) (lf 100617462112403) (lf 119311441649815) (lf 3260681)) (node (node (lf 972865490711134356) (lf 136353804124246) (lf 972865490711134356) (lf 972865490711134356)) (lf 102816283967642) (lf 139103322218709) (lf 3195205)) (node (lf 1368227) (lf 14027399305) (lf 1630361895557480490) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 56628003282983) (lf 1053955576194228362) (lf 139104127639757)) (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 63228026200147) (lf 13798705061769037660214)) (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (lf 12685058227) (lf 119311441764505) (lf 3522845)) (node (node (lf 120407060603019) (lf 1876070) (lf 120407060603019) (lf 120407060603019)) (lf 139100905971869) (lf 1585320401323098192) (lf 3211609))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 96216999387275) (lf 16241279011) (lf 96216999387275) (lf 96216999387275)) (lf 96218677297294) (lf 7852433491) (lf 1711436585663037500)) (node (node (lf 30238650327047) (lf 14630469699) (lf 30238650327047) (lf 30238650327047)) (lf 12282282134) (lf 1558296054712582170) (lf 3309867)) (node (node (lf 121506840682651) (lf 133056611369066) (lf 121506840682651) (lf 121506840682651)) (lf 11953940565911115726914) (lf 958565) (lf 3178857))) (node (node (node (lf 110511187435657) (lf 10469818396) (lf 110511187435657) (lf 110511187435657)) (lf 90068884478223274941366282) (lf 53331750412365) (lf 133605898215603)) (node (node (lf 114909770817679) (lf 131953073193006) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849705) (lf 1761367) (lf 3227907)) (node (node (lf 48932092846089) (lf 131955220676686) (lf 48932092846089) (lf 48932092846089)) (lf 1414163272303001642) (lf 68725718605853) (lf 3506491)) (node (lf 157232243326990) (lf 117661167575174) (lf 136905372803273) (lf 3482023))) (node (node (node (lf 13624254603) (lf 827422) (lf 13624254603) (lf 13624254603)) (lf 3288703019) (lf 132506252353743) (lf 139104933028021)) (node (node (lf 3422740499) (lf 133053121708086) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 14430036119) (lf 3293453)) (node (node (lf 1269787) (lf 15369715802) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 139103322218653) (lf 3342661)) (node (lf 368675) (lf 1663051) (lf 129758144512170) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 10200793112) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 7315497035) (lf 139104396091565)) (node (node (lf 918828892453707914) (lf 14631067738) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189349391) (lf 102158438002440724053245970) (lf 8121032793)) (node (node (lf 99516339658901) (lf 14630469696) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 136903762043033) (lf 3473695)) (node (node (lf 981870491076804746) (lf 16241279077) (lf 981870491076804746) (lf 981870491076804746)) (lf 1135011022429913244) (lf 15101305049) (lf 3473755))) (node (node (node (lf 13356032135) (lf 10469228572) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 15906480269) (lf 132506990739664)) (node (node (lf 113811198713999) (lf 16912449571) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622097) (lf 7852433429) (lf 139104664527069)) (node (node (lf 100615582834835) (lf 15704342595) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558553) (lf 14832853147) (lf 3506479)) (node (node (lf 121508719763613) (lf 136355548954736) (lf 121508719763613) (lf 121508719763613)) (lf 1745101) (lf 2007269) (lf 3391851))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 53331750412305) (lf 1099011914909499570)) (node (node (lf 114910844559497) (lf 102266795671606) (lf 114910844559497) (lf 114910844559497)) (lf 797232803100295312) (lf 5973401623) (lf 3350935)) (node (node (lf 88520954929301) (lf 119861129461846) (lf 88520954929301) (lf 88520954929301)) (lf 103916399648939) (lf 53332555702301) (lf 3350935)) (node (lf 123156108116120) (lf 5973352521) (lf 1117024664621449384) (lf 3309941))) (node (node (node (lf 11476885643) (lf 16107044894) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 132505178579089) (lf 9298262528114529304756)) (node (node (lf 5570453523) (lf 12482797626) (lf 5570453523) (lf 5570453523)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3178773)) (node (node (lf 50029859676187) (lf 133055537627226) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3408201)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 1941613) (lf 10939924496)))) (node (node (node (node (lf 4764852231) (lf 10201071640) (lf 4764852231) (lf 4764852231)) (lf 819750800968704162) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 25840603766799) (lf 1335397) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899384334) (lf 133605092909203) (lf 136905641238745)) (node (node (lf 954862087519248530) (lf 835648) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772698647) (lf 136904298930329) (lf 3195173)) (node (node (lf 1286173) (lf 16912449637) (lf 1286173) (lf 1286173)) (lf 1441187618913452080) (lf 1013430876934635680) (lf 3318163))) (node (node (node (lf 9740205152083657170950) (lf 102265050841116) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637815465) (lf 1504246261309063182) (lf 1085497268139327664)) (node (node (lf 927837190414786698) (lf 11677466670) (lf 927837190414786698) (lf 927837190414786698)) (lf 62126769446957) (lf 14295916693) (lf 139104597410012)) (node (node (lf 118209782161559) (lf 16912449603) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 990912328639266970) (lf 3195187)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1630279) (lf 6913024071) (lf 3178861))) (node (node (node (lf 2885804043) (lf 11677319198) (lf 2885804043) (lf 2885804043)) (lf 102816082649227) (lf 62128917192777) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 14564384979) (lf 3383707)) (node (node (lf 119307817394325) (lf 14362132566) (lf 119307817394325) (lf 119307817394325)) (lf 846779546229620890) (lf 121510733455517) (lf 3506497)) (node (lf 319523) (lf 14027399367) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 132506252353681) (lf 991319)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 66526426882073) (lf 3424537)) (node (node (lf 32437673615371) (lf 15369764960) (lf 32437673615371) (lf 32437673615371)) (lf 68723839311917) (lf 1843415) (lf 3408207)) (node (lf 1417385) (lf 129206509478091) (lf 68726792478765) (lf 9664200720))))) (node (node (node (node (node (lf 1138823) (lf 9664512016) (lf 1138823) (lf 1138823)) (lf 1876149) (lf 129206509461643) (lf 139104396091627)) (node (node (lf 112709673787531) (lf 524323) (lf 112709673787531) (lf 112709673787531)) (lf 11879686285) (lf 8855446076609906933904) (lf 843863)) (node (node (lf 14161436819) (lf 131953878499386) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 66526963769369) (lf 3375389)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 103916399599773) (lf 123159933796558) (lf 3162451))) (node (node (node (lf 11208302727) (lf 15369175064) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 15906480331) (lf 62129722499121)) (node (node (lf 25840603750407) (lf 15704809578) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 1089990970954113170) (lf 2072701)) (node (node (lf 47830836387863) (lf 16912449600) (lf 47830836387863) (lf 47830836387863)) (lf 12282380454) (lf 1558296054712647754) (lf 3162407)) (node (node (lf 10478164998020038557708) (lf 16643981414) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 614467) (lf 827491) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 119857237147676) (lf 110511187370119) (lf 110511187370119)) (lf 58827831877675) (lf 13893197967) (lf 134706483716307)) (node (node (lf 10035389090457605750796) (lf 15369355310) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 97318524526737) (lf 14832803989) (lf 3162371)) (node (node (lf 48932092846103) (lf 15369617486) (lf 48932092846103) (lf 48932092846103)) (lf 1531963) (lf 53332555816989) (lf 3211577)) (node (lf 1288046537603203086) (lf 98531217821732469624815622) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 9597722763) (lf 14362001438) (lf 9597722763) (lf 9597722763)) (lf 8633859947400709554314) (lf 114912858316945) (lf 139104664576213)) (node (node (lf 1812111379) (lf 12214648886) (lf 1812111379) (lf 1812111379)) (lf 133602945179827) (lf 14430134471) (lf 3293449)) (node (node (lf 972861642219094152) (lf 138552827412566) (lf 972861642219094152) (lf 972861642219094152)) (lf 1548349) (lf 123709890928797) (lf 3227973)) (node (lf 1400995) (lf 15638143177) (lf 130307900334251) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 136349106503696) (lf 1335435) (lf 1335435)) (lf 56628540203047) (lf 1053962173398212746) (lf 139104127639725)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 63228026216531) (lf 2039929)) (node (node (lf 46731190542357) (lf 548928) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 136904298930391) (lf 3359007)) (node (node (lf 120409073885339) (lf 15705350250) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 193520556802136) (lf 3277145))) (node (node (node (lf 13355835527) (lf 133051108442136) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 14027432077) (lf 1657386792259289136)) (node (node (lf 113809185431691) (lf 16241680498) (lf 113809185431691) (lf 113809185431691)) (lf 1450033) (lf 6241853525) (lf 1711436585662906428)) (node (node (lf 47830836371463) (lf 15033172035) (lf 47830836371463) (lf 47830836371463)) (lf 100617260679318) (lf 1558295504352788506) (lf 3359023)) (node (node (lf 121508719730843) (lf 136355146301546) (lf 121508719730843) (lf 121508719730843)) (lf 1679561) (lf 1876195) (lf 3211625))) (node (node (node (lf 110512261177481) (lf 128653330300956) (lf 110512261177481) (lf 110512261177481)) (lf 90068884532266470469812234) (lf 53331750412361) (lf 134156727894226)) (node (node (lf 114909770817677) (lf 133052584837166) (lf 114909770817677) (lf 114909770817677)) (lf 132503030849681) (lf 5973401683) (lf 3260675)) (node (node (lf 10330573011789929414664) (lf 133054732320846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1414163272303001626) (lf 68725987057749) (lf 3522875)) (node (lf 1288046537603203086) (lf 1646665) (lf 136905372803241) (lf 3506545))) (node (node (node (lf 10403045515) (lf 1875998) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 132505178595473) (lf 136905641074869)) (node (node (lf 5570224147) (lf 136351656640566) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 972895731106496662) (lf 3457297)) (node (node (lf 17044376608787) (lf 14630568026) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311931) (lf 139103053717661) (lf 3162439)) (node (lf 434211) (lf 50033081294923) (lf 129758144315562) (lf 83572547584016)))) (node (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 6241787981) (lf 132507057627309)) (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (lf 11142049619144025096206) (lf 133605092925651) (lf 8121032761)) (node (node (lf 117108525703317) (lf 15033172032) (lf 117108525703317) (lf 117108525703317)) (lf 1098981675319574676) (lf 136904298930389) (lf 3490079)) (node (node (lf 981886983818403986) (lf 16242221170) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022429847708) (lf 15101305041) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 10469269532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 8707854109071898132620) (lf 132506990739632)) (node (node (lf 113811198697611) (lf 16912769148) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446959) (lf 14564368595) (lf 139104664527037)) (node (node (lf 118207768879251) (lf 16107044931) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023607) (lf 121510733373595) (lf 3522863)) (node (node (lf 121506572181645) (lf 138554572243056) (lf 121506572181645) (lf 121506572181645)) (lf 1876173) (lf 7047274595) (lf 3457387))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 62127843434513) (lf 133605831098546)) (node (node (lf 114910844690577) (lf 12214337590) (lf 114910844690577) (lf 114910844690577)) (lf 1080961229026328744) (lf 5839151127) (lf 3482023)) (node (node (lf 119307280507029) (lf 123159664394326) (lf 119307280507029) (lf 119307280507029)) (lf 103916399648923) (lf 68725987057693) (lf 3375425)) (node (lf 123156108116112) (lf 7047159881) (lf 1080992018976014504) (lf 3342709))) (node (node (node (lf 13624369291) (lf 16241279006) (lf 13624369291) (lf 13624369291)) (lf 4094009357) (lf 132506252353737) (lf 9298276040562678857908)) (node (node (lf 82814444134824463330082835) (lf 113262180548666) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3277077)) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 9298167940976811344028) (lf 3162443)) (node (lf 1384611) (lf 99739700883462732043010058) (lf 68727060930667) (lf 95667175669776)))) (node (node (node (node (lf 2617434119) (lf 113259898847256) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 6241755149) (lf 8855504637150434525356)) (node (node (lf 43432789811215) (lf 1876131) (lf 43432789811215) (lf 43432789811215)) (lf 1360112928808026126) (lf 133605361344659) (lf 136905574121688)) (node (node (lf 1237015) (lf 15704342592) (lf 1237015) (lf 1237015)) (lf 3825655847) (lf 136903761928345) (lf 3227941)) (node (node (lf 33537051025421) (lf 16913309820) (lf 33537051025421) (lf 33537051025421)) (lf 175926223011896) (lf 1859683) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 10469507100) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 1504246261309030414) (lf 1990771)) (node (node (lf 927837190414786694) (lf 113261375242286) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 14832836821) (lf 139104597409980)) (node (node (lf 118209782145171) (lf 117661569302606) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 1810525) (lf 3277107)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 6913024039) (lf 3244397))) (node (node (node (lf 5033287691) (lf 12214255646) (lf 5033287691) (lf 5033287691)) (lf 129205167055019) (lf 53331750363153) (lf 112434528969722038816768052)) (node (node (lf 7674638256168252850316) (lf 119858981978166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225475784723) (lf 119311441748119) (lf 3178761)) (node (node (lf 119307280490633) (lf 128657222615126) (lf 119307280490633) (lf 119307280490633)) (lf 103366643826858) (lf 139103053766861) (lf 3522881)) (node (lf 352291) (lf 15638012103) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 9887797121270329483274) (lf 12214255651) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12684992683) (lf 8855446076609906966728) (lf 991287)) (node (node (lf 12013723795) (lf 12483076154) (lf 12013723795) (lf 12013723795)) (lf 3557187605) (lf 66526963769429) (lf 3522841)) (node (node (lf 50029859659787) (lf 15033221216) (lf 50029859659787) (lf 50029859659787)) (lf 68723839311901) (lf 1843407) (lf 3457359)) (node (lf 1482921) (lf 113813212455051) (lf 68727060930605) (lf 113259361976336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xae615c82c31179 0xae43fb82b70ff9 0x26fe229843a8573 0x27064da867b1345) (w 0x25924e1c3e10775 0x1a2447749c58d0e 0x27263f6870e938f 0x27360e489cb8eae)) (q (w 0x1d5a4e7c5071051 0x272c1d049d18fda 0x260c283882c93a7 0x6040e449d5936a) (w 0x25dc43c890b13af 0x276e33d882893b3 0x27764bf867b130d 0xe8c4efc6db0ebd))) (q (q (w 0x269c4e7897e93c3 0xe8c36c875c939f 0x5b41b049e38e2e 0x279e28983ba93cb) (w 0x1e7a4f4c7ed0e5d 0x27b60e689eb9392 0x239a4e3c67b138d 0x271c4d389ef8cfe)) (q (w 0x27be33d89ee938f 0x1e7c4f8c7ed0e91 0x268c230880693e7 0x1dac3ce872293eb) (w 0x25fa4fbc3ad03ea 0x274439749f98cf6 0x27ee21189c293a3 0x1f1a4fec67b1341)))) (q (q (q (w 0x11ac1dd49ff8fda 0x10dc1dd4a0188ce 0x281636d87189407 0x180c3b387d90f7d) (w 0x1e9c3784603875a 0x281e12f82ac8de3 0x5b4504c24306c5 0x1c3c39781cb0536)) (q (w 0x86c1964a0b8dba 0x191c2f54a0d8272 0x28464f487c6941f 0x1c52509c2b70745) (w 0x242a50ac7330f9a 0x261a50bc9030cf6 0x4d41944a198cfa 0x287608f83289437))) (q (q (w 0x249250fc6871205 0x19ec48e4a218cfa 0x19ec33e895c9447 0x28944e289a6944b) (w 0x289e0c081ca938b 0x28a633e868b11dd 0x28a44b2867f11b9 0x28ae125829a9453)) (q (w 0x18ba516c85d10c2 0x1f1c1d185930d36 0x4a34dc7570f3e 0x25ba517c1e905e6) (w 0x1f7c39d4a318cf6 0x1cee0fa82e10e36 0x87a519c02700a9 0x11941dd4a35806a))))) (q (q (q (q (w 0x17ba51bc3dd0796 0x182c51cc2a900e6 0x72a51dc2550592 0xd9c4f24a3d942a) (w 0x1d5c38a839f0396 0x1cbc39986dd0dae 0x290609281cc947f 0x245a521c9f10ead)) (q (w 0x181c31a4a4583a6 0x1b5c399829c948f 0x1a92524c1cd0e2a 0x19843294a4b8a2a) (w 0x293e30385ea949b 0x29461d089cb0399 0x294e493838b11e5 0x29563f287e70f41))) (q (q (w 0x173434f4a578b22 0x296e448801294b3 0x235a52ec6dd0fc5 0x1a2c4b34a5f8d16) (w 0x1e9c3d24a6191e2 0x1644532c75d14c7 0x1dfa534c3a114cf 0x1cbc14e477f8f9a)) (q (w 0xe84397c7570dba 0x1b743bd843e94d7 0x1e9c3c04a6d8f3e 0x217a538c73514df) (w 0x1c3a539c8790cfe 0x27ac2c84a5d94ba 0x1d620e3c1c714eb 0xe8253bc7e50fce)))) (q (q (q (w 0x29e63d286d90eba 0x29ee0c4818d0025 0x1e7c53ec7ed0f21 0x2a0636c874c94ff) (w 0x1c443a5c7e70e95 0x2a0654087969507 0x29ee4428a7b11f5 0x62c44ac8950025)) (q (w 0x29ee53d818f030e 0x237a542ca7d0fc5 0x4a543c9550d16 0x22240094a89916e) (w 0x226644c80129113 0x1c82442c8850025 0x4440fa86f70f8a 0x15a42b283ba8def))) (q (q (w 0x2a2e21f89408ad3 0x218a286c50d13cd 0x1cca4f3c86b14d2 0x340cb4a698dae) (w 0x227c00941978332 0xd3a44fc3bb0333 0x16d435e4a8d85ba 0x1f743c54a8f8b66)) (q (w 0x259c33e89bc8f17 0x1c3e4ff870e9523 0x1d7c31786db0fa1 0x27fe33f88da8ebf) (w 0x22040094a9392a2 0x1cde36d87369103 0x259254ac2530551 0x2a5e48988dd066e)))))) (q (q (q (q (q (w 0x23ba54cc55f0775 0x2a6e47088dd09ee 0x1c5a54ec7e70fc9 0x145435147178db2) (w 0x2a8611c8208953f 0x238448b8337130d 0x1d1c3f0871c9547 0x28644ab4aa583ea)) (q (w 0x256c44882089433 0x2a9e3b183ac9123 0x2aa62d985b50d7d 0x22de4cf88b70411) (w 0x2aae47c867d1215 0x2ab6433867d10f1 0x1b560fa86d50e49 0x1a8a392c06f0559))) (q (q (w 0x19945504aaf8cc2 0x79435186a50b6a 0xd8403a835e9543 0x2ace4f4879e9563) (w 0x2ad6462825d1131 0x17ba55bc25f054d 0x19e44914ab984be 0x19fc4924abb924a)) (q (w 0x19fc4c34abd91ae 0x1a0c4914abf91c2 0x2612561c9131583 0x2b1e4ab8ac58d06) (w 0x1942564c68b11c1 0x1fb43bd4acb8cc2 0x1e4a566c79f0ef7 0x10fc4324acf8fce)))) (q (q (q (w 0x2b4e3bf871495a3 0x2b5e0e68ad5887e 0x1c543c081cd15a1 0x1ccc39a86d70db2) (w 0xdbc1b688568db3 0x240c1b6884c8e67 0x214c1b689088f03 0x278e4f181cc95a3)) (q (w 0x2664552caa50689 0x974392836295b3 0x2b6e43e80128e4b 0x472446c88d0025) (w 0x5d44b44add861e 0x16d43274adf9092 0x9741544ae18b5e 0x87a572c0b715c7))) (q (q (w 0xf8c2ec421f83ca 0x258a573c6390c6e 0x2132574c6870d02 0x2bae481887102e6) (w 0x2bb62d885b50d41 0x2bbe09a82ed0651 0x2bc61f083e70c75 0x18bc579c6d70f95)) (q (w 0x26242a6896895eb 0xa342f74af79092 0x10b43114af984fe 0xed42444afb8b66) (w 0x1fb43d944898762 0x2bfe125835095fb 0x362580c2b50745 0xe7a581c06b00e2))))) (q (q (q (q (w 0x83c4b74b0594ee 0x18e44fa4b0791be 0x112c31c89b293eb 0x2c2e2d986209613) (w 0x1b1a586ca43069d 0x1438d8b0f8fbe 0xabc31c4b1183ea 0xa6c4e883a09627)) (q (w 0x2c5e15a836f162b 0x1b1e36486c70009 0x1f22364c7b30bc5 0x1b7436447b3953a) (w 0x2c6613e82688d93 0x2c6e19a83371061 0x872521ca4306a1 0x11a41dd421d83ca))) (q (q (w 0x1b6e36d874e963b 0x24423a7c5f50d61 0x16bc2d24b1f86de 0x27c43f145a583d6) (w 0x1dc2f94b21869e 0x1cc2f94b2380ea 0xcdc1d14b2580e2 0x2ca630385ec964f)) (q (w 0x15d236bc6d70eb5 0x1b5c3e54b2b898a 0x1af23e5c3a30daf 0x25c14d4b2d8c0e) (w 0x156e2ad8a98965f 0x1eda54cc4c10ce5 0xa1415447b78f9a 0x8d41544b3184fe)))) (q (q (q (w 0x2cd612585e29667 0x128a3dac7e70f69 0x284414d4b378976 0x2ce626286c29423) (w 0x1e1e3b187df0f0d 0x1d8c3bbc7df0eed 0x24821fbc3ad07ee 0xad44054b3b8c76)) (q (w 0xa4c15b8b3d919a 0x2cf615c8b3c967f 0x24925a0c5f70d61 0x17dc31643398672) (w 0x2d160fe83989687 0x17625a3c4bf0775 0x2d2631a8639047a 0x2c4a28dc51b0775))) (q (q (w 0x16942f84b4b8bea 0xb6c0fe82d8969b 0x170c32c869e85b3 0x2d3e2e186a485b7) (w 0x1ac240bc8170025 0x1d8a36ec6dd0fc6 0x1d8e1d68005161e 0x2c3e35c83130ced)) (q (w 0xeea0fbc1f70025 0xbbc197447788ee 0x2d4e2e186a096a3 0x1af25aac2ef06c9) (w 0x83c4ae4b578982 0x168e2d785a296b3 0x13e100804f0775 0x15e253cca790b1d))))))) (q (q (q (q (q (q (w 0x164a2bbc577076a 0x1e9c3e7457988c2 0x2d76262864e96b7 0x1a7a586cb0d0741) (w 0x1fe25afc5d30a22 0x3725b0c8b9013a 0x4a5b1c42b0866 0x27da5b2c13f0282)) (q (w 0xd0425a842104f6 0x69435786b1067a 0x1c1c3f1839f0346 0x27ac2c744218eae) (w 0x7225b4c1c916cf 0xbbc32b4b6b824e 0x2dbe172832896db 0x72a5b8c7e70e21))) (q (q (w 0xdbc1a78b739506 0xfbc1fa876296eb 0xdfc0ba842087eb 0x2dde54183508843) (w 0x1af25bcc17316d6 0xdfc1cf4b7b851a 0xc44325867296fb 0x1886218862096ff)) (q (w 0x1b7629386dd0f21 0x163a5c0c5f70bbd 0xdbc4784b8389aa 0x2dc65b88792970b) (w 0x2e1e0c0852d13ae 0x11da28dc5170a35 0x5d4296447788e2 0xa243104b8987e6)))) (q (q (q (w 0xeea310c63b0c6a 0x2bc431b8b8b8c2e 0xc44189835e971b 0x2e464f58592971f) (w 0x27c22a8b938396 0x2e5e0b981c8972b 0x38c06f802300a9 0x2e6e2a2852c9733)) (q (w 0x163a599cb330559 0x2e7e2958b9d94fe 0x19423d2cb5b0f49 0x1a2445c4b5b85de) (w 0x2e440e44ba19192 0x198c28586a29747 0x2e9e2298628974b 0x23225d4c26316a9))) (q (q (w 0x164a5d5c8d10cf6 0x8d410f4bad889e 0x2ec634388c0975f 0x163a5d9c67b11a1) (w 0xf2c2774bb58f42 0x2ee634388c8976f 0x2eee4648ba51761 0xeb25dec2190659)) (q (w 0x2efe226876d8eda 0x2eee4648bbb1765 0xdbc1cf8a770d61 0x2f0e04b81cc9783) (w 0x1a7a5e2c44b0b21 0xdbc45e4bc78c62 0x2f2e1318a2e9793 0x2df25e6c9eb0391))))) (q (q (q (q (w 0x2f3e2c787a913be 0x16325dccbb91181 0x2f4e3148bd18f4a 0x2f562e184f10d49) (w 0x22fc22986290b1a 0x13c45a98bd297af 0x2f66229862c96a7 0x2f6e2c283cd0891)) (q (w 0x1f9c3d087c917ae 0x1aac00380710fca 0x17cc32c867704ca 0x231c43e88d30c9e) (w 0x2f762c28bb097af 0x114c5d98b530d45 0x2f5c3248bdd117e 0x17d45d082e705de))) (q (q (w 0x2334308842d084e 0x234c2a286091192 0x231c5dd83bb0c1a 0x2e86229859096a7) (w 0x1f9c3d08bdd117e 0x194c32c86ab0fca 0x23342fa854516a6 0x183446986091192)) (q (w 0x1f964638bbb0776 0xca45a9c031043d 0x7fc5a94bbb864e 0x2ec25a9c3270652) (w 0x1f944628bd78afa 0x16045d847e59192 0x23243f28bdf9186 0x2f8653f85908fcb)))) (q (q (q (w 0xca25f1c1310391 0x13a426e86a30c96 0x1a2446088d11172 0x23243f286870cf6) (w 0x2f9608083288fcb 0x2f9e33282e70ca1 0x22ea3b3c7670759 0x198435e4be98302)) (q (w 0x2fb6177832897d7 0x22ec0c08bc906a1 0x1604461885d17da 0x90c46486891172) (w 0x1fb43cf85909793 0x23142a28bc90e92 0x1d262c088c30afa 0x96c3248aa1064d))) (q (q (w 0x1d242718b650d46 0x1f9443e85eb0bde 0x23142c288bf08a6 0x1a2445c88cd0afa) (w 0xef42774bc99192 0x1df42c689bf09e2 0x1e4c3f687e70f3e 0x22ec0c0852d0f22)) (q (w 0xfb42018b6517da 0x217443e85451792 0x22fc22985811186 0x23342be88c50b0a) (w 0x1e4646486891172 0x163412189f30699 0xbbc27885ef1176 0x14fc212836705ba)))))) (q (q (q (q (q (w 0x2fac35f86530d46 0x22e43c888d30cc2 0x114c46487e50d12 0x15f44628585117e) (w 0x2ec446383bb119a 0x8e42eb47919192 0x199417386528f27 0x2f260c0852c8fdb)) (q (w 0x19da3b5c76b0759 0x2fbe32786570622 0x1e4646487911765 0x8225f8c4750c71) (w 0xc3457c86350b9e 0x194c35f84250856 0x23225f9c66117d6 0x1c640e64bdd97ba))) (q (q (w 0x164238cc761023e 0x115404f843d159a 0x17bc3fb83ed17eb 0x173c104827d05a2) (w 0x231c43e86350c72 0x71c1318be897ef 0x1d2404f811f16ca 0x108c23a85ef0fee)) (q (w 0x22e43f68bf70896 0x2fcc46985450d12 0x231c3f283bb0f22 0x23245ee88bf10fa) (w 0x23244628bb110ba 0x23245d988c917ae 0x1e4613e86388e93 0x2f7a3c3c7870759)))) (q (q (q (w 0x164a3a4c8c90e92 0x29b604f887d94da 0x1d223cbc7a70f2d 0x1d264648bb1174a) (w 0x102a5b2c9f3069d 0x2f7e2f685eb00f2 0x199c2b2c5650d79 0x23243a48bb297d3)) (q (w 0x2ece16e834c8e93 0x14aa5f9ca6f087d 0x15a435e4bf782da 0xd5413f826497f3) (w 0x2ff604f81ca97f7 0xc9a5ffc3bd087d 0x72a600c3290062 0x300e04f8ad595aa))) (q (q (w 0x2b72519c2371465 0x7ac2d14add81f6 0xbe60f482f88b47 0x19ca111c1e50445) (w 0x16d433a46738b6a 0xbde0f482f68ceb 0x9a2132c1e704c9 0x79c133426983ce)) (q (w 0x8860f2822084cf 0xbd2338c5b50ce1 0x16d433b42f583d2 0x187e2d9861e8cef) (w 0x175a2eac5b10ba9 0x16cc31145d78b62 0x186e2d9861a8c47 0x176230ec5b30c39))))) (q (q (q (q (w 0x16d454c45d98b62 0x2c660f38b189533 0x2c3a5bfc5b516fd 0x7a45fd4b0f898a) (w 0x9360ef824c97f7 0xf1a51ac1e51469 0xe9c1fd43c7874a 0xfe61d383f887f7)) (q (w 0x172a127c1df049d 0x16b432f45cb8b52 0xb860f082e08cbf 0x1802302c5ab0c09) (w 0xea424a46018b56 0x84e0ee8212892b 0x2ef20f1c1e30b41 0x78439d45a18272))) (q (q (w 0x1cee4588ad883c3 0x121fac3a707e9 0x1b4c00246d18da2 0x1b2e36580048da7) (w 0x12366c6cd0009 0x1bcc07b40058d9e 0x1b3e38d81f481ef 0x7d2379c71d03e9)) (q (w 0x1c840fa471b8e3e 0x7d639181f48e3b 0xeb238fc7650759 0x1dcc1ed43ad8ed2) (w 0xf6e3ba83da8e43 0x1c22346c7db0d19 0x1f7437e47098fce 0x3de3ee80f68dfb)))) (q (q (q (w 0x1c2a377c7cd0ddd 0x1d8437f470b8f4e 0x1c363b0870c8dff 0x1c02391c7df0edd) (w 0x1f7c39347018fbe 0x1cf63f0873c8e4f 0x1bca365c7e10d95 0x1f8438f46f38fc2)) (q (w 0x1b8e3ec86e28e3f 0x1c6a366c7d90d99 0x1f643b3471b8fb2 0x1b963e286e48ec3) (w 0x1c72002c7c50009 0x1f141d6471d8f8a 0x1b9e3ce86e6875b 0x1b42376c79d0dd9))) (q (q (w 0x1e743b546d18f3a 0x1ba63aa86e88ecb 0x1d4a3a1c7550e85 0x1d5436947538eaa) (w 0x7960f280128da7 0x4a0fdc1fb0025 0x76c00941eb83d6 0x79e0f3801283b7)) (q (w 0x4a0f4c1e90025 0x227400941f983f2 0x1d9e42d80128eab 0x4a3b4c8a30025) (w 0x22ac009476b915e 0x1dce41c80128edf 0x4a3bac8b30025 0x1fd4009479d914e)))))))) (q (q (q (q (q (q (q (w 0x2e00582088027 0x822007c00f0411 0xeac0f140118022 0x12ec5bf41e38b4e) (w 0xeae2da8b0e8413 0x18ea2d3cacf0ef9 0x2c2c14481fd0bb2 0x168c327477d9692)) (q (w 0x1f16013821e8f4f 0x1f36007800b03d1 0x18e23ecc36d073d 0x9fc1cc47db8862) (w 0xd8413f82668fbb 0x1f7e006810506ca 0x1aca3f0c3490bc5 0x2a741a8852d0bba))) (q (q (w 0x72a359c74b159e 0x82c19647e796e2 0x20e60ba8be28feb 0x195a42dc4b916b9) (w 0x72a44ec6510976 0x229e22088a395a6 0x2c2a455cbd71191 0x22be31a863b0512)) (q (w 0x187a459cb710a5d 0x1b4a56cc6c1051a 0x2c3e0e6812f0256 0x14b25aec37d0da9) (w 0x15340bb86b1150a 0x15345c44b7f86ea 0x2f5e579862c977b 0x12825f1c1010941)))) (q (q (q (w 0x167c32b4c05820e 0x1ece3d986ac8b3f 0x2b6a5b9cb7306a1 0x301e00780110016) (w 0xb74604c48b0ca5 0x30361218b8e9817 0x27c451c8a30879 0x27c22b88a2981f)) (q (w 0xb74245859e9823 0x304e16e83288b3f 0x2b6e09f814115b5 0x1aba60ac235064d) (w 0xf1421f4c17953a 0x124c1fa43c58136 0x306e2fa86aa9833 0x1c4252eca5d0d55))) (q (q (w 0xfcc36e4c17982e 0x2dc429546dd8bee 0x233c34088c8983b 0x30864e5839e983f) (w 0x188a611c5f50bd5 0xb40f24c258506 0x30a616e8a1c984f 0x1f02615c60717bd)) (q (w 0x9e43e0c6010eca 0x30be2fb8628985b 0x1af2618c16d0391 0x1af256cc66b15b2) (w 0x19643514c338cd6 0x1d7e3af83a2986b 0x30de0ba854d0a55 0x1b0a5f2c10717c9))))) (q (q (q (q (w 0xc4c3394c398626 0x301a61dc6bd0d86 0x1e1c24a4c07918e 0x30f61f985268f0f) (w 0xeea61fca630b19 0x2d5a620c56f0ae2 0x2a743554b57897e 0x31162fb86aa9887)) (q (w 0xd823dfc7bf0c01 0xf7431a4c478622 0xf8c31b43dd87be 0x125c3274c498c72) (w 0x19a43284c4b8cce 0x104c21d4c4d85ce 0xd040fa4c4f882e 0x1036213840c98a3))) (q (q (w 0x15663b0879b0ab1 0x1d8630484010bd5 0x10fc21d805f07f5 0x107420985de8f37) (w 0x1ec636a87b08bbf 0x1abc629ca550b1d 0xe7c532858e98ab 0x316656e816698af)) (q (w 0x25c62dc3ed0879 0x317e5a9867698bb 0x2cb2630c36d14f1 0x722507c607141e) (w 0xf9c5234c6394ea 0x191c35f4c6587c2 0x319e0c583628c8f 0x191c5ef4c6984c6)))) (q (q (q (w 0x10862a684208c8f 0xd8a3efc1070fbd 0xbbc1934c6b84b2 0x307660e81c898db) (w 0xeea637c6d50fad 0x3092638c5610aba 0x30962f585f30862 0x932639c6590d41)) (q (w 0x2a9a63ac71b0e56 0x1af263bc79b0eee 0xb4c3fb4c798c26 0x31f627886a298f7) (w 0xeea63fc5cd0775 0xeea640c5110a16 0x270a641c51f0a32 0x18d24e1c4bf0856))) (q (q (w 0x2be43614c858c12 0x18341dd4c878c1e 0x322e1b7839e9913 0x1a82646c36f0741) (w 0xe243614c8f8cda 0xe143604c918c1e 0x40c17b4c938cda 0xfb46114c9586c6)) (q (w 0x1aac16d86289847 0x1e8454e87a315e6 0x325e33786a285b7 0x32661c182e306c1) (w 0x1b0a64dc3130ce9 0x1a7a64ec60f071e 0x173c3524c9f8cd6 0x328e02581689943)))))) (q (q (q (q (q (w 0x32962eb81ff0ce9 0x291a653c5d3180d 0x2bf45c04ca988ee 0x32b630c86c29957) (w 0x29e2246c48d1831 0x122c2974c1986de 0x321623b8c84995f 0x232434384dd1181)) (q (w 0x144426e87489963 0x2eac46486871182 0x96c6534cb3983e 0x13a456d87490fda) (w 0x1d241ef84ee994f 0x32d43268328996b 0x112c31c4ca7994e 0x22ec5d48ada996f))) (q (q (w 0x122c0b68181196a 0x21745f085270a5a 0x19943514adb88a6 0x17ac65385ee996b) (w 0x2b6e56d8ca787da 0x115431c82d10fed 0x2f8429347f78896 0x122c3fb8ca71973)) (q (w 0x173c2e68c070e92 0x2b6e65a8adb119a 0x114c16dc2db0b21 0x17d43f285cd119a) (w 0x22e4469854515b6 0x307c65988c90d12 0x1f964648bb11756 0x1a9256dcb050d5d)))) (q (q (q (w 0x1f966598bab0fca 0x195a582c5811771 0x2c144614bb1893e 0x1f9646287e5160b) (w 0x1a841f38cb10e91 0x329e33086a30cc2 0x1f92658c55b17d5 0x1f965d58c1f194e)) (q (w 0x2f4e22985f717a5 0x329e2d184dd0c9d 0x2ee45d5869d183e 0x16dc655879e9967) (w 0x16de2298bd30b1a 0x2e341578c191179 0x179245ec4f1118e 0x14b435785bd0692))) (q (q (w 0x29f457e8a9d0876 0x16343cf87a10ef6 0x18ea5c6c54507e6 0x2e34225845518f6) (w 0x22ec32c88bd180e 0x13743f68b6d0c9e 0x1a2445c850b183e 0x2eac46485b7119a)) (q (w 0x16de1f984f10a8a 0x16da45ec2d10c79 0x2ee465988cb0b46 0x16de46287e511a6) (w 0x2eac5c6c661194d 0x1f942db8bb9183e 0x2ee63518baa8b6f 0xb6e22985f705b5))))) (q (q (q (q (w 0x2f845cd4c7b8a8a 0x2db445d885d0302 0x122c65c485d8a8a 0x22e42a287f710ba) (w 0xeec30b88c90d12 0x32d46038bb90cc6 0x23342e785cd0b46 0x2eac60f88c718f6)) (q (w 0x2eaa3fbc8cb07e6 0x2abc46987f70d4a 0x23142db8bab183e 0x1a743d345b78fca) (w 0x16de2db8b048f4f 0x30ba3f2c2ef06c1 0xba432947f788a6 0x185435f485d8cca))) (q (q (w 0xeec3098bea9173 0x231624c855b1177 0x231e3278c050ca1 0x2eea2dbc8ab0b6d) (w 0x8f42eb48ab85de 0x232e30483ba9193 0x1a8a466c28304c9 0x173c10f48d38cd6)) (q (w 0x2eae33583ba960b 0x18e25dcc2bf0da9 0xeea602c60b05a2 0x30cc1dd4ad995b2) (w 0x5c45874c078ab6 0xc4c1b04c1f8396 0x47c0e64c2f8622 0x31ee1d885749867)))) (q (q (q (w 0x32ae15e82c10da9 0x732659c16d0395 0xbf40f04cb98262 0x1d943ea865e9977) (w 0x2d1e2128b468fab 0x1f52637cc6f0cbd 0x193a185c30b0962 0x1aaa65ec4970cc6)) (q (w 0x2c72185c6b10616 0x2d5c1dd4b1d88ca 0x1ea265fc60718ca 0xbcc1b249e193c2) (w 0xbae17586529983 0x16de2db8bdd117d 0x164a45fc2dd0ca1 0x12925eec6290f4a))) (q (q (w 0x184c61d4cc3896e 0x112c5d14c3b876a 0x331e3d2862e998b 0xd42664ca2f06c1) (w 0x19b43514a819502 0x333633686c09997 0x333e35e89c30d3d 0x2ef2668c60d0d79)) (q (w 0x1f9c5c44bbd8fce 0x334e26086748fcf 0x331c2c94cd58d42 0x3366214809299af) (w 0x79266dc1770a55 0x168a66ec0310202 0x151460c4cdf84be 0x338612e83629833))))))) (q (q (q (q (q (q (w 0x12cc18280e90ded 0x14ac11782730296 0xe7c1d081a50346 0x1e7c4ef870d14fa) (w 0xa6a139c36d0f52 0x13442c946f78486 0x155c5e74ce3887e 0xdfc2ab8a78979f)) (q (w 0x339e1a188ee99cb 0x1642674c68111cd 0x97c1b24ceb8f52 0x15145338c8c99db) (w 0x33c61ba86b099df 0x442679c2430551 0x239a088c6c70dea 0xd0c62b46f58d0e))) (q (q (w 0x13fc4fb4cf58a0e 0x33e620c86b099ef 0x33ee0bc817d0da5 0xde41cf83070d5d) (w 0xac415986ce99fb 0xdbc5218c8c99ff 0x340609185089487 0x340e0bd817f0da1)) (q (w 0x14a62c88a7f0a51 0x15ae2b585670775 0x3182302c4190c09 0xcec1cf4d058a8e) (w 0xacc0fa4d0786d2 0x3c4404d098562 0x1b52685c8e50022 0x63c1b14d0d8682)))) (q (q (q (w 0x1db415d8bb89a1f 0x2ee60058d0a8577 0x342e26084b70c9d 0x1ea688c0b10555) (w 0x97c1b14d1384c2 0x345e16482a89a2b 0xab268cc4b70941 0x1b0268dcb330442)) (q (w 0x3d40f04d1d861a 0xaac58c82ac9a3f 0x145c642851a9633 0x164c52a86ac990b) (w 0x2f8e25b8be29a43 0x348e2c78a7f0a4d 0x17cc2f684270815 0x349e566843c9a4b))) (q (q (w 0x6f2472c8e51771 0x70a5dcc38b030e 0x2e62694c1bf01f2 0x34ae071823f07d2) (w 0x1942696c2390441 0xd7a697c2e90cca 0x18e2698c3630206 0xa2c0494d33850a)) (q (w 0x72a69ac1bb037a 0x14544124d3782ea 0xe82551c3351546 0xb745904d3986ce) (w 0x82c14e4b218d62 0x1a9465286a29a77 0x34ee39b8d3a994b 0x34f60fe82c915cd))))) (q (q (q (q (w 0x28465a1824b1421 0x34fe142830d0731 0xbd26a0c0ff03d1 0x350e32b864f0622) (w 0xab26a2c26f1621 0x18da6a3c1e703ca 0x2a8c4704d498506 0x17cc46685ea9547)) (q (w 0x7fc17c8328919b 0x2c426a5c32d043e 0x2d0a106c211041a 0x10c42ba4b1197a2) (w 0x1a825e8c6c10d7e 0x1ecc3154d4d8622 0x1a9435185c30cb2 0x353e576899a8f67))) (q (q (w 0xa626a8c4f10d3d 0xa3431149d193a2 0x352c016832c9aa7 0x355e1b38b149aab) (w 0x25fa6acc2b51919 0x17bc4b84d5b841e 0x232e57888ca9abb 0x15963308565118d)) (q (w 0xc342f8835505e9 0x183435e86bf084a 0xeec1f386a08be3 0x194432781070be2) (w 0x1a3c6a78d0b0cc2 0x17ca2f8c6610d46 0x1fe26afc5ed084e 0x358e4008d618d16)))) (q (q (q (w 0x231a6b2c6390bad 0x1a1c48e4d6789ba 0x268a6b5c9131ad3 0x35be4b08d6d8d0e) (w 0x35c605080ab0fe5 0x35c4432809d0ffd 0x247434488d69ae3 0x236c34489489ae7)) (q (w 0x2384344897e9aeb 0x35e622b862e9aef 0x35ee47586891345 0xe625eec45317b9) (w 0x356c4704d7d8376 0x349e69385929ab7 0x1a1c4384d7f88a6 0x23726c1c8671b03))) (q (q (w 0x239a6c2c6870d12 0x361e6c2895d0d16 0x193c6b3864f0936 0x5cc421449b9a16) (w 0x163a6b3c8f710ca 0x4944f14d898aae 0x363630585ec9b17 0x21c23e5c2b70f95)) (q (w 0x364642f8d8f8d12 0x23c224dc49b0d45 0x10f26c9c9a90d12 0x1a1c4a44d9588a6) (w 0x24fa6ccc93f1b2f 0xadc4884d9b9b2a 0x3676314862b08a6 0x357c2f68d5306c5)))))) (q (q (q (q (q (w 0x244405588629aa7 0x3c005876a9b3f 0x2c4424da1932e 0x10f26d1c901001e) (w 0x7941534da58b4e 0x369e007800b03ce 0xaa4153806f184d 0x368e0088da2984f)) (q (w 0x369a6d4cd31184d 0x36a41b14da78022 0x2c00787669b53 0x36ae437801110de) (w 0x2c00780111111 0xb246134dad9236 0x86c09c832e9b5f 0x18ec2168b0a9b63))) (q (q (w 0x9fc1b04b0b8c6e 0x2ce43394db386ca 0xab412a8b189673 0x34f630a8d3c9b6b) (w 0x2532338cb390ce1 0x215a59cc45508c2 0x204a6dbc5450a8e 0x208a6dcc8550a0e)) (q (w 0x20f26ddc9770a0e 0x10f26dec8fd0a8e 0x181c31b4dbf8ef6 0x370e1f9843a9b83) (w 0xcba6e2c3f30879 0x11542c94dc78436 0x155c4bc4dc989e2 0x1afa6dbcdb7108e)))) (q (q (q (w 0x10bc04a4dcb8cc2 0x1d3a6e6c0d901c2 0x10c430f474f953a 0x374612f8d249b9f) (w 0x30226e9c25f0be5 0x36dc57b4c098cb2 0x37562fb887295ef 0x373e35f8dcf0d81)) (q (w 0x21da10bc2171a21 0x219c556868317d6 0x11cc23c83ba9a23 0xf8c318847e88e7) (w 0xc41554479885a 0xcb41938d410056 0x15a42ad85749baf 0x37662628c410856))) (q (q (w 0x36326edc60b0bdd 0x442d28ddd84aa 0x1e4a6efc2f105ca 0x378635086a307ce) (w 0x13041d887930d49 0xf26f1cde10cea 0x121a00bc3d9002e 0x1202242c485075e)) (q (w 0x1d41b04487876a 0x37961888313171e 0x379e1418289054d 0x19ec43b8dcb10f1) (w 0x1c41344de98d02 0xb4c6d54deb8556 0x19242d24ded85a2 0x37c602681629bdf))))) (q (q (q (q (w 0x21da687c38b1a1d 0x6401e4df38d06 0x3242c9843f07b2 0x30e4596401988aa) (w 0x173431e4c398c0e 0x19ec6f48879050a 0x333a6fac61510e2 0x1a0443c88770cc2)) (q (w 0xf8c438886f0cf6 0x1b0a667c6151bea 0x7826ecc6bf1bb2 0xc14074831b0c86) (w 0xe7c0d1834f045e 0x277c38686db173e 0x16444f387a904e6 0x21b442c854702ee))) (q (q (w 0x21c2074c86310d6 0x3a443442738d02 0x199c2c0847701d3 0xd9c22586b91a22) (w 0x3a235cc86f1bb2 0x1ae435e8bf90ab6 0x218441a827310ee 0x37641b38389071e)) (q (w 0x1854135886f0896 0x1ae630a8d3281d3 0x37a443840e981d2 0x3a6667861501d2) (w 0x279e33683850d7d 0x34bc667c68110ed 0x279c30388710b46 0x34ce2e786a09a23)))) (q (q (q (w 0x21da6f4c4e30659 0x34cc3308df584e6 0x34466888df79b56 0x37e66508ccb1b55) (w 0x21bc28d856918f1 0x31e65f58cce8ad3 0x184c640868710cd 0x31e6438886f18f2)) (q (w 0x184c4318b131a09 0x12fc43488350776 0x31e42ad8c411386 0x173434e856910d6) (w 0x13c4688886110de 0x323c6fb45699bf2 0xfcc29645698ad2 0x2c4e23d83ba90df))) (q (q (w 0x346263cc38d0d81 0x16c1a84ccf9902 0x92c4f489f10536 0x344612585e09a0b) (w 0x3726fbc54510d1 0x14fc3614df9855e 0x37f603b819a9bf7 0xe561ca8203072d)) (q (w 0x353a1cbca570d5d 0x209252bc97d09ee 0x261a27ec4f709fa 0x13f627e883109f2) (w 0x37fe4ab85071041 0xc44325810705f1 0x13f46ff89649c03 0x37fe1f989b089fb))))))))) (q (q (q (q (q (q (q (q (w 0x372701c311064d 0x168c32b4e0587d2 0x382603882a69c0f 0xcb419380ff05f1) (w 0x122c3cb8cda9c17 0x11409d81689c1b 0x28e61308a38808b 0x24a704ce090555)) (q (w 0x70c3618069086a 0x19ec4384e0f837a 0x1a8426088ca9c23 0xaaa260c6a51616) (w 0x2c2a465c23d0472 0x148434f4e138b9e 0xecc2da83b90b62 0xd8c12e8d409c2b))) (q (q (w 0x1b404a4e1786c2 0x386e33783ba9c33 0xc5a70ec11502d5 0x1abc08482dd0cb2) (w 0x1d2c54e81a3069e 0x164a084c3750e12 0x320c70e4e1f88a6 0xebc1da85209c3b)) (q (w 0x137e26f8be29c43 0x1e4a5f1c06d19b1 0x8ac00b47938b62 0x8ae00887cc802f) (w 0x376a3e6c2051a79 0x5046e34cd984aa 0x2fbe5708bee9a7b 0x1f523c3c3a90f0d)))) (q (q (q (w 0x2bb46f047d58b5a 0x376e0fe8e129b8f 0x832103c2071c39 0x1c05f420d83ba) (w 0xa0c30f40bd817a 0x368e4808da2817f 0x378644e86770ca1 0x2b6a709ca1f11f1)) (q (w 0x181c4754e1d86fe 0x389613c89f69c47 0x2042713ca630b1d 0x9a2714c95308aa) (w 0x9a61538e090506 0x102a715c3f316fd 0x16cc5ef4e2d8846 0x16bc718c3b71c5f))) (q (q (w 0xbe4004821e9c67 0x16c42d986369c6b 0x36b412981f89c6f 0xcb271cc2e705e2) (w 0x1d46134e3b9b8e 0x17ac03c82649c7b 0x1ec42e54e3f8bda 0x3906264811a8f63)) (q (w 0x250a721c21b03c9 0x1b02722c80508ae 0xc441944e478ada 0x371c1934e498d42) (w 0x188a725c2e70cca 0x351a726c5ed1abe 0x443ba4e4f8022 0x266c728c00b001e))))) (q (q (q (q (w 0x39561f985e49ca7 0xa9a72bc0fd0329 0xfa402a4e5984aa 0x397621a80949cb7) (w 0xca272fc0fd06c1 0x18543614e61827a 0x185433888b89cc7 0x3996141835e8ce3)) (q (w 0x399e455823518d9 0x7aa734c2511b51 0x16bc005800f0022 0x39b6171822a9cd7) (w 0x1d42737c01103c9 0x1dc0ca47518e3a 0x36a2738cd3106c6 0x5bc3694e7384be))) (q (q (w 0x48c3694e7582e2 0x2bbc50687669cef 0x39ee16782a89cf3 0xd941b183871cd9) (w 0xe0c171835c9cfb 0x39fe177835e86bb 0xca2740c0330659 0x3a0e1778c6d0062)) (q (w 0x864742ce6d0651 0x32ac3b64e878062 0x3a2e1b3835e9d13 0x59a29bc5371ce1) (w 0xac1964e8d8272 0xf843524e8f805a 0x14740a143e187c6 0x19d2749c50f1d23)))) (q (q (q (w 0x2cc274ac2ef05c6 0xd7274bc36500de 0x3a5c1af435d8316 0x3a661428e089d2f) (w 0x18aa74dc0fd0651 0x2c945034e9d8bea 0x393414485ec9d3f 0xc9c4658e6c9d43)) (q (w 0xca2751c21b1d1e 0x30243574ea5827e 0xe141b04c098a56 0xe76397839c9d4f) (w 0x209c0078011102d 0x732413c8270016 0x2dec3604ea989b2 0x9dc11889f696f7))) (q (q (w 0xe841d18591083e 0x1d5c3cf80c70192 0x272427a84f30dde 0x11545fe8b950e2a) (w 0x13cc4fb4eab813e 0x107c13b823107b2 0xe841d185930b22 0x1d5c3cf80c70192)) (q (w 0x9de38a89c90dde 0x44007800b0f39 0x85419643d9931e 0x2bcc2dc8d78931f) (w 0x289c0c087151806 0x34c222bc09f08ae 0x2c0f34ead84a2 0x16144a04eaf8022)))))) (q (q (q (q (q (w 0x2c4464eb18b02 0x3ace4a38011001e 0x18dc31d86130901 0x184c6ec86389d6b) (w 0x211a75bc66b0776 0x72c5138eb982e6 0x31ce2e18c729d77 0x25a275ec6610d41)) (q (w 0x3ae275fc94307e6 0xfcc5c34eb98302 0x3b0e34489a49d83 0x3c008800b1131) (w 0x6f403480929d8b 0x60441a4ec78386 0x5d441e4ec982ee 0x23a46e288da9d97))) (q (q (w 0xa6c50a8a269d9b 0x3b164be8ec49d9f 0x1da2559cab30535 0x3b4600780110016) (w 0x446d04ed3931a 0x2741078a489b43 0x1fec4818861024a 0x29c421e4ed59036)) (q (w 0x2747674a718536 0x203443b8ed78496 0x11bc31d4ed9935a 0x2e8405589ec9db7) (w 0x3b7e05584409dbb 0x1746a24ee18786 0xe82771c29d0532 0xcd41cf4ee5856e)))) (q (q (q (w 0x3ba6743832c9dcf 0xd341a780610499 0x3bae21a8622849b 0x8b62dd822d0b95) (w 0x3bb609b813b03cd 0xc4c6f28e5f03c9 0xc4419383290062 0x3bc60558a489ddf)) (q (w 0x15ca779cb71186d 0x3bd60de81b9011e 0x3bde15a809d13c5 0xb8432f87430fad) (w 0x196463e47438602 0x1a7a77cc6af0b1e 0x268234fc5b50b62 0x10fc21e83c307e6))) (q (q (w 0x2cfc15c89209df7 0x2cfe00682f48573 0x37c06d823b05ad 0x3bf6177865285af) (w 0x2112540ca810a59 0xdbc1b689671c8e 0xa3c14480de9c8f 0x60404e81ca9dff)) (q (w 0x3c0e2a787649e03 0x2d72782c343073d 0x1dec6ca4b5d86f2 0x3c2665587d69e0f) (w 0x1db202ec05d049d 0x1f52127c5530a9e 0x3c2432f4f0b8962 0x1644356854f060e))))) (q (q (q (q (w 0x1f3c3e48a63153a 0x196445f47c98c52 0x102620485f28f9f 0x17614c805d0539) (w 0x3c0a45fc5031759 0xb9c4484bad8aa6 0x3c2609c832c9e07 0x296a251c1170945)) (q (w 0xf5c2c94f0d8326 0x1d9222ec45d0c52 0x854448462989fe 0x153c22983f69e1f) (w 0x3a5a1fbc5450aa6 0x11741fb4e9784ba 0x2bcc5318b411686 0x1d643ad875d153a))) (q (q (w 0x25721fbc5f70742 0x47c0e4445d8d12 0x3c4e09c81649e23 0xaa2301c41d0c05) (w 0x15142c84f1584c2 0x3c6605b82a89e2f 0x1dc63698771078d 0x308e5d38c231b29)) (q (w 0x3c6e4aa818110cd 0x3c7643380ab0395 0x2b6c3f486991c4d 0x22fc3e04f1f8d5e) (w 0x1d7454e8a630d5a 0x1a4462b4f218eb2 0x2372349cf1f0d26 0x5f43634c5788ba)))) (q (q (q (w 0x3c8e30486389e3f 0x1efa792c51d0d45 0x2d2c1d047bf8e36 0x2c7431c4b4b8d62) (w 0xb3416488909e4f 0xff61fe85ee9e53 0x3cae30484010bdd 0x3cb638d872b0499)) (q (w 0x12826bcc2c31af1 0x882797c657113a 0xf543c34f31846a 0x12ac1ea87d49e67) (w 0x2a745678c089e6b 0xd4404b8cf29813 0x1e7c5d04cf38396 0x33ca79cc9c91e6f))) (q (q (w 0x73a79dca050db6 0x3c5a79ec3511506 0x4b43634f1788c2 0x3d061ea87629e7f) (w 0x16425a80e50036 0x163c2c886af0836 0x6940d181cb0392 0x1c2c38b8a630fc6)) (q (w 0x155c1a7874d13e2 0x318a00dc37502e6 0x22427a1c1810a8a 0x33ca7a2c38d071e) (w 0xe8a7a3c9c913e2 0x31246204f4994ce 0x37ea7a5c6150d86 0x298c31685910bea))))))) (q (q (q (q (q (q (w 0x37ee3ad875d15e6 0x3d361f483e50c75 0x2e227a7c4ff0ed9 0xf9c2eb4f5196e2) (w 0x156a7aac6a31ea7 0xb46964f579892 0x3d6629886529a5b 0x3d6e153802d0441)) (q (w 0xaa27aec54719b5 0x320c3524f5f812e 0xd3a7b0c6130b9e 0x19843604f6382e6) (w 0xe7c18d834e9ecb 0x2f165e286389ecf 0xeea7b4c0ab1629 0x3dae31c8af10862))) (q (q (w 0x3c7a7b6c31d0399 0x4a479f4f1f82f2 0x3dbe3358b1c9e7f 0x366a713ce270f71) (w 0x2b62202c3ed080a 0x366e1d883b510b6 0x18e217ac10705e9 0x12fc7b54f718c0e)) (q (w 0xad404e839c9ed7 0x3d942b68844873b 0xa6a2b6c36706da 0x6046044f73942a) (w 0x2a467d4f758a8a 0x258a7bbc1c9039a 0x2a347ba4f798cf2 0x1d644f88f758302)))) (q (q (q (w 0x105479a4f7b8eae 0x164435786b119fa 0x1fac5e4852b0b1e 0xabc79d87990f52) (w 0x15140c08f7b191a 0xdbc495858312aa 0x271434788f912ce 0x2f2220ac9570c7e)) (q (w 0x170c6a84f3587e6 0x1ab45d385930cb2 0x1d7454e8af314c6 0x354622987590eb6) (w 0x20047bec2cf0c71 0x258422584550bea 0x2a745d085910d62 0x3dfe3ae8a630eb2))) (q (q (w 0xaa42f7844b18b9 0xb2430582550c72 0x20046e48cb498bb 0x372616682cf1122) (w 0x1ab444882fb0fa9 0x18e431d85f50b9e 0x1a3c495844b089e 0x1a942e788909f03)) (q (w 0x164c2788f83996a 0x18fc62e8dc91f02 0x1d6454e87570ef6 0x153c2a9875d14c6) (w 0x16e463b4f859efe 0x25c2024c778b8e 0x375a7c3c2a90bde 0x28e47c382551542))))) (q (q (q (q (w 0x31dc1d6868c9f13 0x3e24157862f07ae 0x35442c985f509e2 0x176c7c2896108a6) (w 0x1a3c18c89591256 0x1d5c3bd85230c7e 0x1d74531875b15e6 0x1a367bf854f0aa6)) (q (w 0x208263bc2c91b91 0x33ec0df812303a2 0x2004046828d1eee 0x11547c08639049e) (w 0x2564495844b089e 0x153c2a9853f111e 0x37260b68557108a 0x93c7bb812319f5))) (q (q (w 0x30cc1944f778a0a 0x14f44008e01013e 0x17d431c842308ea 0x198c2e686ad0776) (w 0x13c435186a50cb2 0x33cc0b68dc90b26 0x315c31f895b18ee 0x2a743ab89f11392)) (q (w 0x14fc3ae8a630eb2 0x3542619c8f91efe 0x257c61989610bee 0xdbc1cf868d8d1a) (w 0x315c4e288f912ce 0x30ce20a893f12ae 0x1fb2346c68d18ad 0x17341dd88910932)))) (q (q (q (w 0x18ec30586090b9e 0x17ba63bc95b0c72 0xeec448840104aa 0x1a9433185cf0c62) (w 0xf844ad8cb50d46 0x9d40f08f2c99e7 0x32341b786b119fa 0x1dde3bb879a9b93)) (q (w 0x18043e087bd0782 0x1ddc3e9479b84ea 0xc1c3ea865f0782 0x154c2a7879b0d5a) (w 0x1dec54e81791b92 0x1e7c3d086db1e76 0x33cc27885930f52 0x24ac2ed8c770896))) (q (q (w 0x1a3c18c888f12b2 0x148c62b82930c7e 0x30cc312895d045e 0x24fc3468c8d055e) (w 0x255c4b3836f082a 0x2e2a3bbc9c511f2 0x1e6e3518aa10cc6 0xeec32886171e05)) (q (w 0x17343cd8d0b0d3a 0x256c31c863b04d2 0xbf45ba479b98ae 0xf0412786d519f6) (w 0x1f4e04f83c5087e 0x14f45bace010651 0x3cec0e6816d023e 0x27c3e98783140a)))))) (q (q (q (q (q (w 0xeec21184751002 0x1a8c448866304d6 0x164c29f84f1196a 0x256c4ac892b0b22) (w 0xf84225822f111e 0x376c4ae85a30f36 0x1a3464682af0eee 0x259c1b78415127e)) (q (w 0x30cc62b88f912ae 0xf141624b8b938a 0x7d438d86d10e72 0xb163588cfd0bfa) (w 0xf163318d0b0d45 0x1f4c40084750776 0xb145f3889104d6 0x1dec54e817d02f2))) (q (q (w 0x1ea43cf87a11e76 0x1e6c22583e11716 0x1ddc4af8ddb0b46 0x2564495862512ba) (w 0x315c149888f12b6 0x1a34646822f055e 0xdbc4e28415127e 0x30cc47c895712ce)) (q (w 0x1c7c3c68508858b 0x3cec1e78f770e73 0x375c3c18793140a 0x1f242fa8a391f12) (w 0x153c27886a50b86 0x24ac2c885930aa6 0x18fc347888f12b2 0x32341578c3318ae)))) (q (q (q (w 0x259c1b789c50d1a 0xb144b0845311f2 0x1dde20a893f12ae 0x3e1c6eb82551e1d) (w 0x31cc356478d9472 0x1e342fa8ba70f37 0x1e843bd8af3153a 0xabc3bb879f0f46)) (q (w 0x105449f868d191a 0x23e44ab896706de 0x27141628e4b12c2 0x1964690477798ae) (w 0x170c35286a109e2 0x1ddc4af85f70f92 0x3234162896108a6 0x24fc2c38c330d1a))) (q (q (w 0xdbc4478959082a 0x271434788f912ce 0xb164ab88670c7e 0x17ba20ac5cd0d49) (w 0x178a346c27d0512 0x92c2fb8d0507ee 0xadc1d0875715fa 0x2c845dd43f786de)) (q (w 0x3b6c31c85cf0bea 0xadc400896108de 0x3dec6468d59055e 0x160c4aa85450302) (w 0x271447c896706de 0x23044ab886718ae 0x3d43a14777858a 0xd3c29586af095a))))) (q (q (q (q (w 0x1c443a58acf153a 0x1d0e2a28181144e 0x18e431d861718fd 0x1e3623a8b128c2f) (w 0x22441e287c98c2e 0xa721e2c5a317ce 0x47c4f487d38fea 0x2c4e1d08a510eae)) (q (w 0x1ddc49f80ab055e 0xdbc43382c51182 0x2c8647c8c5712ce 0x5f40bc81230da1) (w 0x341c0e581cd03ea 0x20843d489df140a 0x1a8c27885190b26 0x200423a83bb0cc6))) (q (q (w 0x2c4c15a82b30562 0x24ac63b844b07c2 0x2554447895b12b2 0x1ddc49f80ab0e86) (w 0x18fc43382c51182 0x259c1b789c50d1e 0x23e462b831912ae 0xf144004b8b9642)) (q (w 0x257c6ed824b162e 0x24fc055895b1716 0x219c16288c10eee 0x23e462b8967138a) (w 0x10142f743c59642 0x90c4af877b0bea 0x2c5450887571aa2 0x258415b84530742)))) (q (q (q (w 0x2ac3a18955078a 0xb144608777127e 0xdbc4ab831910ce 0x271434788f912ce) (w 0x2f12162c63f18ae 0x92c1a643c58bea 0x7cc18087c1080b 0x1abc20c84b10faa)) (q (w 0xf544f88a9d0d62 0x33bc60c87570eb2 0x7ce2a2836f0742 0x2a7453183c50d61) (w 0x2eea180c7590eba 0x182c2e7889105ce 0x22421e2c6390c76 0x32ea3a1c2d305a2))) (q (q (w 0x3c61a8834d01e2 0x1abc227844d1e15 0x1dde2c8858f19fa 0x28464b1868112b9) (w 0x113c21d42c5858a 0x1de43b683fb0782 0x2e2e08f89d69643 0x244a5e2c08d01bd)) (q (w 0xc446f142c5858a 0x30a41a74c339b8e 0x27244f889d71853 0x31ce0c083a10eae) (w 0xe8a63bca2512c9 0x38246eb4c5198a2 0x33ce6248dd89977 0x31042788c611089)))))))) (q (q (q (q (q (q (q (w 0x30e42e686a30a7e 0xabc7948c8f0cda 0x301a630c8f912b6 0x2abc4aa85a50ec2) (w 0x2e8c63184f10a8e 0x377c0b98329023e 0x86c7a28a5b108a 0x112c2e78dd71bb2)) (q (w 0x3dc46e08a391892 0x23e44ad860718c2 0x2f9c574476198ae 0x2584794895d0b46) (w 0x23142504c0798ae 0x193c68582f115e2 0x256c3308651155e 0x25742d18ae9118b))) (q (q (w 0x25843b08c0718ae 0x244c4ab8c7710ce 0x4d452d4761858a 0x3af41f388c8980f) (w 0x189457488c9955e 0xf9c6204c6192ba 0x31de5578ebd1eca 0x34163308dc71975)) (q (w 0x3486647866d1ea9 0x315c6308d051421 0x23043b089c50c4a 0x47c0b34761858a) (w 0x3546229862e98c3 0x2aba6e4c6990b1d 0xd9c29f8a7909e2 0x2ba43038dcb17d6)))) (q (q (q (w 0x234c1dd4dd792ba 0x31244008475197e 0x375c15782b51ee2 0x2b2a6ebc95b0c0e) (w 0x1d5c57489f11766 0x256c63b4bb38742 0xd9c1b6884515d2 0x2ece47c824b1766)) (q (w 0xabc57488c518ad 0x375c4af85a31766 0x2faa462c95712ba 0x29e4315853f0bea) (w 0x2abc75e84f10b86 0x1a046ebc9631767 0x1d6c579896112ba 0xadc4ab83670742))) (q (q (w 0x244c4e288c512c2 0x375a6efc2c50ec2 0xe843ad868115e6 0x211463b8ae89baf) (w 0x23e44ad8dd706da 0x258415b895d12ae 0xb144e28ddf118a 0x373a3b0c7611226)) (q (w 0xc3419348c58cda 0x377e2bd8f1a9baf 0x315c47c836f18e5 0x146c2cc8f229bc7) (w 0x3cec3c18c5d1f06 0xdbc4ad8de3055e 0x23e46ef891312ce 0x219c4e2857f127e))))) (q (q (q (q (w 0x31763b0857b12aa 0x25c62dcc5b0bdd 0x1ab415485f50c4e 0x371c448865904aa) (w 0x1fac7258cbb042a 0xdbc1578f3b0f06 0x378c4b08c5711f2 0x24fc433895518ba)) (q (w 0x1d842bf857b1bbe 0x271448988f912ce 0x2ac51346279422 0x200423e83c498bb) (w 0x1d5c6468d59055e 0x2ba40558a271392 0x15fc4338955127e 0x1d8462b895d0af6))) (q (q (w 0x271448988f912ce 0x24fa1e2c6271182 0x27242bf8ddf1e3a 0x258415b8c8d0eae) (w 0x1d8448988f9078a 0xf1631388c112ce 0x31ca23ec54d1811 0xdbc3ab8f47055e)) (q (w 0x189e47c818118ae 0xd3c12382fd1a3d 0x94c7af424786a2 0xbc438b8a5b144e) (w 0x122c12386570e9a 0x86c10a88910a5e 0x3cec65d8be70f32 0xe7c157822f0b46)))) (q (q (q (w 0x256431f8627191a 0x23e41b78c570632 0x2dca123ca1112be 0x91c460824b0156) (w 0x219c4aa893f07e6 0x1d842bd857f1bbe 0x244c47c896706de 0x91e1e2895f138a)) (q (w 0x15921e2c2f11761 0xfcc59a45658b46 0x15942e68ca88c4f 0x256c3308bf917d2) (w 0x15ec12385659422 0x341259ac9c50ec2 0x2cd462b8a111192 0x31fa59ac9c5048e))) (q (q (w 0x146c35186a50cd6 0x32ea5b9c95b0c26 0x1a8c157866d1e1e 0x183c306851b18e6) (w 0x91c4898c5712b6 0x1d842bd895510ce 0x2ec659a89c511f2 0x19844ad8d9b118d)) (q (w 0x2ec44ae85a315d2 0x15ec1238b3516e6 0x382a59ac9c50ec2 0x15b45084bb1842a) (w 0x91c48988f9166a 0x159259ac9c50ec2 0x19b470545658af6 0xd9c2b68e470416)))))) (q (q (q (q (q (w 0x258415b83a1053a 0x29a44898c570aca 0x72c4e487570e2a 0x219c2bf893f0156) (w 0x271447c87611bbe 0x159659a88c1048e 0x1834315851b169d 0x189c4b0895f056e)) (q (w 0x2bcc2b285f516e6 0x72c38887150f6a 0x271459a88c10156 0x377c4338955127e) (w 0x23e44ad857b0afe 0x91e12387611226 0x1596105811f0659 0x18da2b6c1150725))) (q (q (w 0x28414d44c18982 0x1d864938953056a 0x249c4788337073d 0x19f434189b89183) (w 0x25da5b9c2ef166b 0x59a5f4c9bd0a8a 0xad45934bf9804e 0x31fe68181f4964f)) (q (w 0x66473e82511cd9 0xca4196898f0436 0x72c0e6816d023e 0x379c751419995de) (w 0x225431c863b0436 0x15144b9844b12da 0x1e7c2c785790b26 0x2bbc57281991392)))) (q (q (q (w 0x90c10582969953 0x5b408f8363065a 0xe840e581cd06ce 0xa5e4ef8737140a) (w 0x1c0c44d89310d99 0x9744c781851cfa 0x47c097812b00ae 0xd1c0e581cd0332)) (q (w 0x226e0c78523033a 0x86c73e825d1119 0x11544a38cbb042a 0x226c4e4879f0b26) (w 0x226e2c1818f15de 0x16dc498c2b5052d 0x1dd2654cca91a0b 0x234457282ab0436))) (q (q (w 0x1ea46548097013a 0x161c4bb85450b1e 0x1ea2468c87915de 0x27c2c9889b1a0a) (w 0x23442c1895108aa 0x133433e892510f2 0x234610d8cba9137 0x226e266889b1521)) (q (w 0xc9c53d82a11cf9 0xb241668e6d1b62 0x15e42a2897312da 0x319a572c3470b1e) (w 0x1a0c3b54c6784ba 0xbbc150832d0272 0xa86577836106c6 0xcb4177821b0ed5))))) (q (q (q (q (w 0x14ac08f848f0652 0x1514150816d0392 0xd7475942a195de 0x223416482cd04ba) (w 0x2b9422a8583129a 0x283457785790b26 0x22542c1888c86bb 0x39e40cc82a1013e)) (q (w 0x6665068aef18ce 0x97408f8bc30559 0x218c4448235131e 0xe0c14283a11b5a) (w 0x281453e819906ce 0xd743d4879f13be 0x66650682af15de 0xab408f809714a1))) (q (q (w 0x39f41b38235131e 0xa8612e818b18ce 0x2a24493899f10f6 0xabc5778a0d0332) (w 0xd7633e89768333 0x9f473e45798a8a 0x19f44a84ae585aa 0x11542bc85831787)) (q (w 0xa5c3d4858f0b26 0x2ab42db82af013a 0x2a4444d8199099a 0x39f20ccca21099a) (w 0x85412e889b8316 0x28864688cbb0eea 0x18e42fa86830615 0x16444da844b08b6)))) (q (q (q (w 0x13d44bb85451e2e 0x1ea427b89991276 0x134421f4a918fd6 0x2a442c1895108aa) (w 0xad404e82970f06 0x21e452b8a210b6e 0xa843ba4a2189ee 0xa861578aef141a)) (q (w 0x26e4572848f17ed 0xd12548ce830b42 0x8943ab83a319fa 0x62c5878ae51392) (w 0x1d1c548877500ae 0x164422d871f0eda 0xc640a289770af2 0x22c44cc893b15de))) (q (q (w 0xa5c3f587a90f32 0xa842db809d055e 0x19f440742a1924a 0x3c0f2832e8af3) (w 0x2a4673680110016 0xe1c73e82810381 0x13dc22a895095cb 0x236a587c58f0b22)) (q (w 0x1f741b24bf78b06 0x106c4fb47dd86c2 0x1b3438181849953 0x342467c87649a0b) (w 0x285414f4cf98662 0x47c1218a15839a 0xc9c19483650416 0x366e3688d089a3f))))))) (q (q (q (q (q (q (w 0xa346efc28306c5 0x391e26689c49bc7 0x2922725c681134d 0x47c10582b5013a) (w 0x2bbc1948327156a 0xe0c1c38ec50b42 0x44255ac36506c2 0x68c32e865b00b2)) (q (w 0x1c241bf8adb034a 0x23aa02ccb7d0eb2 0x2fda088c8e50b9e 0x196e3fc88df08aa) (w 0x1e7c3888a9d1df1 0x160c401465d9392 0x1db25fbc09d1ae2 0x39e627a84f308b6))) (q (q (w 0x163c2c9845f049d 0x164420c86aa9d47 0x13d4279824f0eda 0xccc15f83a29df3) (w 0x163c26b8bcc857f 0x135460e4bcd973e 0x10fa267cbcd099e 0x1e7c502877b1d52)) (q (w 0x134456b4c1d8f52 0x2b5e60e859309aa 0x160c32d88db013e 0x196e34587f90a46) (w 0xe0237ac68b0de9 0x1a0c4d247518ea2 0x3c2e1778f038d0e 0x3c3e0f58b6d1e05)))) (q (q (q (w 0xca4193813919ba 0x3c6e577818b1e16 0x39b2599c0b71665 0x574196823915ca) (w 0x2bb435186a102b6 0x1684572800a9e3b 0xd8c03581c09e47 0x3cb62a286ae9e53)) (q (w 0x29443ac8bf7153a 0xa9c2db8b3d0742 0x8f42e7832d023e 0xe1c1aa8e6d0472) (w 0x3c8c0f48f2906ce 0x3a5466981170d4a 0xbbc1718f1d0cb2 0x3cee5778aed03a2))) (q (q (w 0x1a9411c800f03cd 0xe0c1c3815b0272 0xd941b08329064e 0x2bbc5768f1b1e76) (w 0x3c0a78dc6f51c8e 0x62c3b38f459d06 0xbbc6f94f4795de 0x3d7e11c86a49eab)) (q (w 0xe0c1c3815b1b56 0x3d541b08329064e 0x391c37a8f1b1e8e 0x62c7a28a889e37) (w 0x2745284f4795de 0x2cf408f85b71eab 0x8f42e7832d054e 0xe1c1aa8e6d0472))))) (q (q (q (q (w 0x3c8c5448f2906ce 0x3a5466981170d4a 0x2bb417782e31e3a 0x21ec0e8881115de) (w 0x56c7af88b699a7 0xca41938383070e 0x3c6c7a38cd306c2 0x2b72669ce470dea)) (q (w 0x3c6e35181670cc6 0x210a78ec6110bdd 0x4442604f2386fe 0x3ca615782b711d6) (w 0xb4c7a3c5cf0981 0xc141178ca89ebf 0xe841cf81a504d6 0x32a61b383990346))) (q (q (w 0x1f242db82b7136d 0xe641d08285184e 0x3be27bbc35f06ce 0x1aac1be85ab0daa) (w 0x19643888a9d0cba 0x1e7c2c784f10d46 0x2a46824ef99392 0x320c3514f7f814a)) (q (w 0x39fc34188529f03 0x25d27c1c36706fe 0xbbc34184d5179a 0x19740e4811f0652) (w 0x2bdc0ca80751f06 0x1dca5e6c16d0b06 0xca27a2caef1e8a 0x19740e4811f1e16)))) (q (q (q (w 0x3d141bf855702da 0x13345e685870326 0x3d166c08bcd95de 0x1f74194815b1969) (w 0xfc7464f8385de 0x1a8c74a84c903d2 0x56c3514e8d95de 0x1f741b083290626)) (q (w 0x3d147c18f029f0b 0x3e1e34189ba9e8b 0x1d45444f8985de 0x2bbc194835f0272) (w 0x3e3616887c89f17 0x163c25484f51951 0x1e7c7bb8af70b22 0x2e3c0c987090eae))) (q (q (w 0x1a8c54487111392 0x56c09c83590392 0x2bb41948f8b023e 0x22d44ce893d15de) (w 0x21ec0eb816d10ae 0xd667a28f891e8a 0x3d141ac8f831f0d 0xd667238cd30dea)) (q (w 0x297a654c2591e39 0x2b946d64a5f86b2 0x222411c818b1bca 0x55409c86a50d46) (w 0x246c194832702b6 0xbbc561415595de 0x75c26681551237 0x5561ac8a5f1c8e)))))) (q (q (q (q (q (w 0x1972561c4cd1235 0x22240e480751d16 0x3e1408f813902da 0x218c5778ac30652) (w 0x249c0e8883f0aae 0x391c1ac8a5f02aa 0xd6605c82ac82ab 0x2b2252fc2b51ea9)) (q (w 0xbbc5624ac382aa 0x62c09c8898958b 0x2b145778ab50652 0x2b0c0aa891710d6) (w 0x2ad60aa880503ae 0x64c54e8af70d5d 0x1a8c44c87110cb2 0x56c09c816d0392))) (q (q (w 0x2b141948f85023e 0x21241bf886b15de 0x2ad44c4891703a2 0x5565618e4702aa) (w 0x1fc255ac3110d45 0x2b0e41c8cb9013a 0x237c2c789eb1a6d 0x27ae54d883b16c2)) (q (w 0x2c3c2c784f7101d 0x1ffc229880a9537 0x3794007480b9672 0x2b9611c832c9593) (w 0x1d8a59cc17516d1 0x160c4bb4b6188b6 0x2c3e2c78b0f09ee 0x6d60da81ad06c1)))) (q (q (q (w 0x1bd25b4c4c51d29 0x13dc0cc4cd39e16 0x1ea42c18a9a9bcb 0xad451082970542) (w 0x13cc52b880f013a 0x26f2150c4f709ea 0x391a510c8111bca 0x6d42bb85351f0a)) (q (w 0x55637a815519a6 0x250252bc4350bd5 0x163c2c9854508aa 0x12fc1f385209537) (w 0xeea6f2c6a30d42 0xb4c31d4e478ba6 0x3d162378e8b8b9e 0x9447aac2c70551))) (q (q (w 0x38161f08e049eef 0x20627c3c0ad0551 0x2072673cb1b19ce 0x341219ccb1b0672) (w 0x2ac0e64b1b9126 0xaaa7c5c1271f13 0x3aba7c7c2cb042a 0x3d9417b4eaf801e)) (q (w 0xe2c0c381ad1926 0x70430680929f23 0xa0c006811304ce 0x3e4e7b286c305ee) (w 0xbdc56e80ff02cd 0x12c3518aaf0cd6 0x19844634f959996 0x332c7ca822a9f2f))))) (q (q (q (q (w 0x18341fe4f958d3e 0x198446385a31906 0x2bb428c85830b0a 0x20e42a38b6687fb) (w 0x3e6602581669073 0x3e6e008800f0329 0x30041af8ab103cd 0x5541c58cd31f3b)) (q (w 0x133a7cfc6f515de 0x3e8e2a38fa182ea 0x1a0c4c2885312ea 0x1bd41778f9f0b06) (w 0x37ce37a82ef1be6 0x3e7e5588389001d 0x332c352823903ca 0xca41938c0102b6))) (q (q (w 0x1bd45768aef1be6 0x184c3614fa582aa 0x19ac2e68c410776 0x3b127d3c6a30d4a) (w 0xa727d4c389070a 0x3eb65808fab863e 0x315c7d7c2ef1421 0x161462b4fb18b0a)) (q (w 0x1b5e36b862a9f67 0x1be609986cb0df1 0x11727d8cfa51f61 0x5b47c2445d8b0a) (w 0x224432e83870392 0x2ac4777823906ce 0x56c52d86a30d4a 0xca41938c01023e)))) (q (q (q (w 0x151422e88dd15de 0x219c2c1895512ce 0x3ec42c28fa512ae 0x1a9411c8f9e88bb) (w 0x30040ad8a5b1996 0x3ecc5778329064e 0x3e944ad8fb108ba 0xdec0fa445d8b0a)) (q (w 0x3e161d08341067a 0x3e7e16882d30455 0x26ba7d2c4f71071 0x34227d8c9b50c0e) (w 0x16840054fb59a06 0x39961c48e649f6f 0x3ee622e858306b9 0x99c2f38f2f1669))) (q (q (w 0x2ac436181870506 0x6d41c5836106be 0xe1477786be9f77 0x21e47d188549f7b) (w 0x2ce62a38b389f7f 0x3ee47dd867d1f7d 0x11742c185851be6 0xadc4c14df382aa)) (q (w 0x16146f98a189f73 0x140c5b04df388ba 0x163c2c8817f09fe 0x4a44e48a630396) (w 0x3bdc3ab875d025a 0x3de25b0c09d164e 0x1bdc1af4f7985de 0x1a4c34c8367147e)))))))))) (q (q (q (q (w 0x24c43d4858f1ef2 0x259c2a282b5013a 0x3eee1bf86928def 0x1bdc40081d1108a) (w 0x244c4b385451452 0x11745144fbf92ca 0x3bbc7db4fc18b0a 0x1b040c38a5b1cca)) (q (w 0x6d41b08ab10d86 0xe2c33c896305de 0x3efc4b2895b03ae 0x255c2c1895510ce) (w 0x16142db845d1be6 0x1f46fc41b59f82 0x1d5c1b381a50742 0x112c55880af0e12))) (q (q (w 0x318c52d87111392 0x56409c81350392 0x21140ba8547023e 0x219c2c1895503a2) (w 0x258c17783290b0a 0x25947e081b50cf2 0x11746f989571226 0x3e4c1b0407d8b0a)) (q (w 0xe2c0c78c93036b 0x11760eb8d0f0ac6 0x156c1d083671ec9 0x147c31587d113be) (w 0x16cc3508aaf0b86 0xd8a6f9c6610bea 0xe241418b7b0a6a 0x37ce15b8df29bf3)))) (q (q (q (w 0x325610182831929 0x3e4e1af8ab104cd 0x3efe361853506c1 0x3d663308f5917d5) (w 0x3f062e782d30c6d 0x25326d0c9971b41 0x17b27e1ceb31f82 0x31aa7e2ce6b1d5e)) (q (w 0xe246ef4c6b8712 0x2ace55985909bbf 0x1b0c1b1853f0486 0xad40508b149f8f) (w 0x19ac67986169f93 0x377c1b188b904fa 0xe247314cf38712 0x3d867b08fc09f97))) (q (w 0x3f3667985351f95 0x332c7e7c51f0ab5 0x17a41334fd19926 0x8246ef853d00f2) (w 0x63c36083610d86 0x3f4e68785630716 0x284a5ebcbd70e29 0x3f5615b84531bf6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1188999232510689289),(12,479173073410974450647488144720672986374158),(13,2535548817783202240660741470543901),(34,7969961806681882173575),(39,954875282531164297),(44,11419330861967068627532214575722803394839933214726),(46,747805852612901954708832616486),(62,8265073692960760275097),(94,113261375783055),(95,1080994218401956011),(116,139104395567134),(120,52174511276858908223245567086349860904),(123,127242468005662085500534803),(132,1032498818955813392054854328346),(136,75264229273503114548084790),(170,9298167922281287983191),(203,119859250954395),(204,343045836467898099669957743609592358297617),(218,23112771382551842998264941450278431471210878673040),(227,29319845686869334409003022),(237,80273610948643),(240,282280554095039643588122443794),(241,194621209362531),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(249,1393959929388056814236432653625227009948254255),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(259,75263159357832243644145800),(260,136355885244595),(262,2089335797133173826439968242941962),(265,10847144912192706764806),(267,792729753027223687),(270,100067236446375),(271,95668787273862),(272,100066833784966),(273,100067236438150),(277,1026919683100868776),(278,1621361843598065703),(291,14362820694),(294,777516413555760094553181634604),(295,123315045737123898500644930),(306,837765199746654346),(307,1053937981860438154),(308,8744810635517526139046),(313,942110),(315,3200293065054567012813739536248985118822244366),(331,1072112598055007393321467502606),(336,12455143098958520912271011651742322637601247283718160550060063),(348,1080959577744613423),(349,16617053857906804223007045228454756369),(351,1441187618577784849),(354,1135030265762496598),(363,594274089419844137426158207116),(364,131953275027600),(365,616559426170573550890861166671),(368,11289920813158069854226),(373,1099011913835520147),(378,950361788171845811),(379,1089971177462849682),(380,1089973376486105234),(384,97025189147419779678306364),(389,517249969341432039186687935647780430217282),(412,136349642858551),(428,932341341542989959),(430,136354072313943),(458,138551150198940),(459,4612208489316651499580),(462,19647258430253989441560593),(469,136355885326525),(470,14794739153262386675778),(482,1094498968963309715),(483,12027736550504451858438),(492,1053941280395296874),(493,125732122559049518329413640),(494,132506990485703),(496,16711819465),(506,2028466290842674116885172300431366),(507,2535581007247792759327058047754287),(508,12175328513094859710474),(509,12175328519691929477130),(510,76473745663668023012442265),(514,11585037196439035723823),(516,1058470171944239243),(518,1067481768373346442),(522,136905372664009),(528,560806112327559904653583697038207839625245),(555,279805582076014257052965920785),(558,42041886241352606934894759616930062480),(569,1026944424327389329),(571,1085492869623087313),(572,1067481219825541326),(574,1032515441575152628214060523546),(578,1080987069898670224),(579,8265100726655300206736),(580,1080987070167130256),(582,2332724719933924086383570313297926),(586,12470512451469814947858),(589,1121530463943147702),(593,73147908243494456064647314),(608,76171514199765414210568364),(615,3579082731498988888090),(623,119861331779735),(638,1117015867252736089),(646,1026940026482163865),(653,1121521666642092236),(660,29319845736436971480891418),(667,66800641758581733673107611),(684,2515266406971510306941989988876316),(685,1139536064883155144),(690,12281241623),(692,1139547611097038878),(693,1026944424931295389),(694,76169300342745599445246101),(699,1135030266232520860),(700,136349106233360),(719,133597307232307),(720,100616656593031),(721,1917155),(722,1982691),(723,2842959),(731,1425454),(741,13282196222757367775272),(746,136355549880488),(747,131957033337000),(748,136355079848104),(751,1630361895557636173),(760,9335174031210683580598),(768,13429734148749316948012),(769,2515288693821595332952751874785324),(770,13429788193594314203180),(779,75264524628591471362441389),(781,1135039063399416012),(782,1135039063399415980),(783,1080994218401956012),(784,76171219020335037466517712),(785,1135039063399170220),(787,109411771653779054783848495),(788,1002768005516987078039959044162),(803,5132051339918259620950751416254652),(813,8080493638588312510495),(814,10589552563342484930620),(815,13724918087124272185396),(824,76473708765689468830515373),(825,1117027414004367540),(826,1135041812513849524),(827,1135043461982617780),(838,129206173704365),(841,4612231007314788229180),(845,124523824041332732282282032),(847,16711983320),(857,8458074324795364698291946002014234),(860,1139543210836074669),(867,14351864145614343323654),(868,1860046026913169450),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,1445717610041507888),(876,11179654694176389513230),(877,3547451),(878,309519165923766794971811274812),(881,3252489),(882,3285257),(883,3318025),(884,3350793),(886,3318029),(887,3481873),(888,3514641),(889,14499591230488700059682),(890,1491031),(891,2810185207795359221198911251714175527830151185),(892,1744450650320982378149293051691014),(894,3449113),(895,3547417),(896,3186971),(900,3416349),(901,3514653),(902,3547421),(903,3023135),(907,3514655),(908,238054401105934),(909,14647165183078376472610),(910,14794739135668052885538),(911,14499591248083033849922),(912,124523196739434889154707464),(913,3187015),(914,846779546028261515),(915,3186983),(919,1445681871819423758),(921,1134992872366907451),(923,3547439),(924,2434136767347830231678982132613144),(925,614054529363309102598229131288),(926,3219763),(929,8892294512816187121750),(932,8966176081197418266670),(933,3416379),(935,1878131345130750012),(936,2515266397298923014271456770277404),(937,3350845),(938,80273610948709),(943,4169432579004432842800),(944,91283197467727348418035729),(945,2028448957264014187361744988487686),(946,14942313105852063088706),(947,80273610948638),(948,80273610948710),(949,1089951383434608754),(950,15052993570294320398402),(951,1080944184179867760),(952,2069018727022511956627962493747206),(953,702641815480746012),(954,1116972981198831736),(955,4237620758465098507985501671638736241181597756),(957,3383631),(958,623996742093032376757084848328),(959,3481935),(960,837755299443515453),(963,282280555275775397087943393298),(965,3449175),(966,1085492868750647441),(968,1085497266528428203),(969,131957033336999),(971,3514715),(973,14020646961053199835196),(974,1053922586415644778),(978,3023201),(979,9187573052075306328274),(984,2434149150677748454006948261855266),(985,75263601827462591728287792),(986,3416427),(987,3481963),(991,2271899778577775211286597128749090),(992,2271899778577775247328590166507564),(994,95668787273865),(996,75264524628591469214933137),(997,1661890389269217327),(998,1139547061341249709),(999,133605830336563),(1001,11142657661718971670542),(1002,297140974714950986839901093940),(1004,1441187618846343197),(1005,1085489020191482032),(1006,9298001285247925452954),(1007,1053958323832209555),(1008,109411771653769707727052827),(1010,1094478076094898330),(1011,264946977058585738129508089870),(1014,1121529911972389045),(1018,12282150951),(1019,111225787599529900205940815),(1029,1080977169931051089),(1035,684627416971264024),(1043,810742502202212376),(1052,29319808829440772280672285),(1069,133605831188693),(1070,1121529911972421813),(1079,12765628834750780792858),(1086,3579064711052628901902),(1088,819735405792378934),(1090,837749804301860922),(1092,80273610948672),(1094,927821796849270862),(1096,963869287847886934),(1098,981864992377716826),(1100,1008886590141939808),(1101,68915671624569631903293579),(1102,133605831123122),(1103,7822338331537795268742),(1105,2951834876848101343246),(1107,2914918868503522131982),(1109,1094477526070575272),(1111,9298244509318241714380),(1113,1292583126337929242),(1115,1135006073687965820),(1116,1139544862318100653),(1117,626472924476876542457211945160),(1118,8892393620597372199057),(1119,1585333595798102089),(1120,11807051214344091017276),(1122,76473745650166568704188588),(1123,9003105606939157643476),(1124,1139547611231813809),(1125,128104850071694),(1126,8670987639222433071242),(1128,100617126535303),(1129,139104932790485),(1138,819754099772031030),(1165,963873136876871744),(1176,1072112598055007392770637832206),(1223,100617059377302),(1247,12322934001327489499206),(1248,16644964464),(1249,125359158403281),(1250,2031830),(1251,2031798),(1252,3383583),(1253,2629919),(1254,176473696845846),(1255,1117015863091576921),(1256,1445681871819456550),(1257,157784281153584),(1258,9150666047626010296409),(1259,1288079525166702614),(1260,10552654622728702066710),(1261,10201538584),(1262,16644833376),(1263,3547457),(1264,194068164837424),(1265,2398328957551734079502),(1266,103366643826715),(1267,1139547610761617589),(1268,3383599),(1269,2765597333844362201870599572620501904064430111),(1270,194065882857486),(1271,1491065),(1272,3383611),(1273,2892091),(1274,71334297995510490581442641),(1275,2028448957264014187371642338213922),(1276,15033376864),(1277,1026940026280878283),(1278,15704465514),(1279,113261912465486),(1280,1026937277300465809),(1281,584376615431939793531317059724),(1282,3547423),(1283,1058448728514674830),(1284,103366643630123),(1285,124828527693181698831540238),(1286,100617059246215),(1287,76473524293741835720483018),(1288,16242098262),(1289,1441214007528063023),(1290,1734183115005848895502),(1291,16644522042),(1292,136354475982944),(1293,100617260572819),(1294,12282380311),(1295,12482961466),(1296,343045836467898099669957743635433297551447),(1297,991296),(1298,1753209),(1299,1288079525166702606),(1300,16644751542),(1301,11142315338119512449038),(1302,91280762353385084899541006),(1303,1094477525801844870),(1304,14630723674),(1305,109962371203209),(1306,109413085282471),(1307,8892357580805304279174),(1308,1062978716488294539),(1309,1085496714558021771),(1310,166578092195854),(1311,91583030719768198914498574),(1312,1288059732078305294),(1313,4611978784841981575194),(1314,725165861937872960),(1315,1139543212648366288),(1316,1771099121151404851214),(1317,136904768675993),(1318,1139547611231568050),(1319,1139543212648317130),(1320,2398346971950243561486),(1321,851266649557827642),(1322,3121505),(1323,1058470171004977293),(1324,1121530463808848073),(1325,963850593868234838),(1326,1292601820317581404),(1327,2398346971400487747601),(1328,138552827887740),(1329,3514721),(1330,2892097),(1331,176478126571600),(1332,3481903),(1333,2398346971951317434382),(1334,29319698112943135964520465),(1335,3514703),(1336,24181431311148993462222862),(1337,16644489246),(1338,157786428899408),(1339,3121473),(1340,3579082729848245289008),(1341,707150362641645626),(1342,3383643),(1343,2892123),(1344,27808651491857247890653210),(1345,2580767),(1346,3121499),(1347,119861130215514),(1348,1134987379708313724),(1349,100953349646028680083324942),(1350,1414228693312036890),(1351,16980418780),(1352,68915671624575129729958038),(1353,136353267761230),(1354,792729753295634571),(1355,1117010367546572857),(1356,1117027414004408500),(1357,106393515834313753963986961),(1358,3416445),(1359,136905573982361),(1360,1121529912374952103),(1361,67707852753721205614714937),(1362,2434136757675242939008448914014232),(1363,14315123807345938333762),(1364,16980418748),(1365,136353804664890),(1366,16644751390),(1367,139104933011672),(1368,103366643826827),(1369,29319845686878681667289102),(1370,136903694655667),(1371,1058448728581857446),(1372,1062978718233223343),(1373,16644980800),(1374,16644489280),(1375,136354475720800),(1376,16241057856),(1377,708148855891274656407001358367),(1378,8264983618769524621399),(1379,133055941099616),(1380,9039931519648602062987),(1381,1139547611231699122),(1382,2892111),(1383,3416411),(1384,8929061886975671803965),(1385,2744607),(1386,2951834874649078087694),(1387,3579060207453001211918),(1388,626472924366164552817562976456),(1389,4612208486566060326968),(1390,116560246309013),(1391,8265123215508995563547),(1392,16309330130),(1393,842269899086741643),(1394,128105386942614),(1395,9150670557827808231592),(1396,16242098279),(1397,102265051201563),(1398,2040037),(1399,102816619372691),(1400,132505715417264),(1401,3481969),(1402,1914091971019407408),(1403,1135030266030686301),(1404,129206173802669),(1405,1135039063399211180),(1406,3383659),(1407,11585037196439035699226),(1408,1441187618644942865),(1409,6494024117452704669832),(1410,9187564044322335940742),(1411,981884780365078567),(1412,8929287077952156991569),(1413,9298244509318241452204),(1414,2398346977998832795674),(1415,106394622148047674742071313),(1416,309519165923789313520106602544),(1417,55310754594341236060184590),(1418,2398346971951317467150),(1419,37781330205424963308101646),(1420,8633913992245169733770),(1421,4421788142752551492939548494741510),(1422,1085492868750647503),(1423,927810247950049339),(1424,4549806655356813774617112663118893514687528970),(1425,129207784136843),(1426,129207784038539),(1427,11806461178466844139537),(1428,1139543212648317098),(1429,9039913523944877555868),(1430,1139544862318485724),(1431,1360165705768886314),(1432,103915594293390),(1433,932341341543014539),(1434,16644980823),(1435,1103514963975757970),(1436,3579078226246335963158),(1437,1044949474571321408),(1438,1080959577744744497),(1439,837769598330101899),(1440,14020088508102268911676),(1441,13577366650333239574576),(1442,1135011022027169948),(1443,1026942225639629000),(1444,9150670557827808493768),(1445,940931152814725640233459130428),(1446,1090000867967975594),(1447,16711876713),(1448,1094477526070509718),(1449,100617462104238),(1450,1094477526070542490),(1451,139104060383445),(1452,963817602948653095),(1453,1099011914909311159),(1454,123617277192009961460531234),(1455,1121530462063894697),(1456,11053721301619726183210795354256794792228999651345),(1457,8154384215269987958920),(1458,1589803657770450970),(1459,157786428899416),(1460,9298262516566905512115),(1461,1288077324264357913),(1462,1094498968359362743),(1463,100617461874835),(1464,2842911),(1465,1116995524207468631),(1466,1103497919666249878),(1467,1292566082363932698),(1468,26296350451642499535708185),(1469,139104597278893),(1470,1441220604597829661),(1471,4612172457219889520669),(1472,13356005721448725102666),(1473,1585320401323089943),(1474,9297978704020017471542),(1475,3394610777814538117142),(1476,104576031414278396255133725),(1477,1288112512663248927),(1478,9335174031210616398039),(1479,134702725243050),(1480,157786428866640),(1481,3579064711049407315982),(1482,3579064710499651502097),(1483,1288061931101593622),(1484,515043509127709532471063355532),(1485,12765709902292852490266),(1486,190771777732696),(1487,3579082731499056414746),(1488,1585329197751697487),(1489,3579064711049407315990),(1490,136905506873557),(1491,13577312604388730871887),(1492,8966176068551893532811),(1493,9335174032309725266120),(1494,122408351372412926619615298),(1495,97318457368710),(1496,8929061901823508865193),(1497,7464553207068291016022264967036976),(1498,228704928890968),(1499,65289927305010855409795206),(1500,76472675500278829288685715),(1501,100617260744872),(1502,309517351944682982885281710094),(1503,1010189298781407367250928271426),(1504,4612172457769041354808),(1505,136353266982990),(1506,62870636653085369849487502),(1507,9187577559523492823249),(1508,12765561280205473407007),(1509,8966176068551625236614),(1510,23021427535663013201918734595952680014323531653151),(1511,4612122915974116999197),(1512,76473561110659443088392348),(1513,309519165923820841466545766479),(1514,16710967385),(1515,1292595222710714416),(1516,13577312604388260962352),(1517,7674777890850136506502),(1518,4169450606599229603919),(1519,8707921672962785788108),(1520,190771777732688),(1521,111611974123661),(1522,14161469587),(1523,1121529913046130869),(1524,9298276025712023183453),(1525,1139547611231781084),(1526,133603213631638),(1527,9298276039463033012434),(1528,1085497266327126161),(1529,1932088225909227534),(1530,3579082724901046706193),(1531,648567827518971919),(1532,7969745625103004237959),(1533,851278747542053002),(1534,1288072926217846801),(1535,1504311682318065678),(1536,12282380423),(1537,2951834874649078087697),(1538,1085496716772614289),(1539,64684283546847403920375894),(1540,1032515441575152628765896966170),(1541,134156726722611),(1542,134702725242923),(1543,2951834876848101343249),(1544,4169319985712931749905),(1545,12282150963),(1546,100617260769449),(1547,1292601820317450300),(1548,37782510941183410327478320),(1549,1711498158918238300),(1550,13023793173192291639310),(1551,1012721393541574235948121825294),(1552,157784281153592),(1553,7464753749122787689680940827271182),(1554,9298240006267967611082),(1555,792729753094414482),(1556,11585379470010715684887),(1557,76473450479738995181469900),(1558,2271899778577775247328590166507581),(1559,134702725243034),(1560,157240564899862),(1561,76171514204273411884474535),(1562,16711876725),(1563,12765709898993713274909),(1564,1139543212648267957),(1565,9335169527061703000269),(1566,12765628834750780817487),(1567,1932097572630626384),(1568,1139536064882999453),(1569,1878069771875745884),(1570,14020088509751939129436),(1571,1103485275349622938),(1572,132506990485680),(1573,1139544311555875029),(1574,1139544311555612853),(1575,1504253408134668358),(1576,8194885798074113179570465707229218),(1577,209463475404888),(1578,4612208489316651565116),(1579,14362787926),(1580,65289816484907333759189128),(1581,100954013859463703286112270),(1582,10551947481162623344671),(1583,76171477324280667164786862),(1584,972861642084778007),(1585,3579082725447916797974),(1586,1139543212648243401),(1587,846779546028187787),(1588,1058449279075721355),(1589,1139539910891774106),(1590,133603213631654),(1591,2434178864865468816020628893401122),(1592,1026942225773822109),(1593,55311713847557664968933407),(1594,2150183021712667094620374800023562),(1595,9335174031210213507229),(1596,1139544860908757149),(1597,8265136760399987286172),(1598,16712106073),(1599,16617195810009183558124995084640542726),(1600,1121521666105204940),(1601,1121521666105114777),(1602,75264524660127665212891353),(1603,1139539913106604205),(1604,9335119983616638746824),(1605,1441220604597854264),(1606,1441220604597854256),(1607,139104932921525),(1608,1139539913106481325),(1609,1139547609687875765),(1610,73148756690155549895319725),(1611,136903694917813),(1612,842273747780214938),(1613,1135041812513849533),(1614,1139539913106366621),(1615,1139547610493419733),(1616,136905372663977),(1617,7969754636150751019153),(1618,76171514204273411079438536),(1619,1099011915446427863),(1620,1058458625931436205),(1621,123616834470152191827386402),(1622,1139531665762648237),(1623,1558361475654434842),(1624,76473745663678469782593736),(1625,157240564899854),(1626,136905506881717),(1627,132506990280785),(1628,1288077325875011598),(1629,100617126535334),(1630,1121529913046393045),(1631,9335137998015148269772),(1632,1094477525197996179),(1633,1089990971155439762),(1634,7711175920355039723542),(1635,1589832797848731696),(1636,8965964399367460831366),(1637,139104932790453),(1638,1139547609687883957),(1639,75264044968212307621019794),(1640,1139544861915709645),(1641,12550824023),(1642,9298280542513307263156),(1643,4169432588351825379376),(1644,1085496716369977517),(1645,12765561280206010277917),(1646,116009685147786),(1647,124807120543915),(1648,846779546028163211),(1649,106397794988025603334725646),(1650,4612122915974116933661),(1651,1116992773347090489),(1652,12214755382),(1653,237501021913168),(1654,1058448728716075162),(1655,37782510941179012280967216),(1656,14020088505352482938909),(1657,76473745654666869729501338),(1658,4464548965583463874585),(1659,164713282907295635618136637487778894250018),(1660,2329486767356351424437063343924869841002446768916767563810),(1661,123615100291544634567647238),(1662,14020966716625669070901),(1663,117269494144196338226946082),(1664,6977446036167375821851960610578439),(1665,122407096840658888262115334),(1666,1825580289944514897476308764278790),(1667,1441187618846318617),(1668,122105197422654854925770786),(1669,133605831155925),(1670,1012671525831125987457279295522),(1671,1139531114798727325),(1672,13355929156955920621615),(1673,71031845175179849388621963),(1674,1058449279075868826),(1675,1085463729074946190),(1676,981904030141407378),(1677,819751350858530950),(1678,1139544860908757171),(1679,56524034377040290835062798),(1680,1139547611030003880),(1681,3579082731499056414794),(1682,8670987648019868237962),(1683,3579064711052628934670),(1684,8117414157133615882380),(1685,70427603630808318149271692),(1686,128105319817359),(1687,1121529913046163637),(1688,103366643761299),(1689,136905574195369),(1690,544755278406032920444406988938),(1691,1288079523287638030),(1692,175934544551984),(1693,1950150451093954574),(1694,968374537145409671),(1695,1135011021960126620),(1696,98416425255046),(1697,8966135548799832473746),(1698,16616688737389691836617105506075492358),(1699,788210208669253766),(1700,1085495065357689003),(1701,73146875099734884410867846),(1702,136904768397491),(1703,1876088),(1704,13577312602189237706800),(1705,76171182131347188388020378),(1706,73146875099734884410867855),(1707,6973162020229423120398),(1708,11806479192865622056977),(1709,1008906378531954727),(1710,8707845098571758911578),(1711,129207784546474),(1712,100065222516752),(1713,117659959164944),(1714,8707912655866718191784),(1715,927843788289327131),(1716,712768),(1717,1753152),(1718,16107044951),(1719,16107880560),(1720,113259361722383),(1721,1491008),(1722,13825917006),(1723,15033876576),(1724,13577312602188029632529),(1725,16107618416),(1726,5111711970865893093520534056108172),(1727,4169401058206027431950),(1728,712734),(1729,1753118),(1730,14362787943),(1731,1753270),(1732,1585335794821431325),(1733,19647110851798349423779854),(1734,1085496717980573866),(1735,450590),(1736,1490974),(1737,16912924796),(1738,12322934001327489499150),(1739,13825138766),(1740,14362984526),(1741,16616688747293212372292601787174699014),(1742,111228775972070390909116463),(1743,113253993013263),(1744,1089970077414260850),(1745,837768498281513018),(1746,1562793056464879630),(1747,8412526042313250930856),(1748,846779546095444138),(1749,98967590600734),(1750,98967590600768),(1751,8892118868581959295122),(1752,824256600088977543),(1753,102816283992218),(1754,6862977020473640075402),(1755,1135026963334570077),(1756,9150287705671201398812),(1757,9150566928848098377817),(1758,8264979100320718872634),(1759,1860030631871332366),(1760,1139543212648366256),(1761,12322906976431257542726),(1762,12322906976431257542670),(1763,136905574187175),(1764,1585333595798208569),(1765,1139547611231781052),(1766,435806883542358030672054009992),(1767,9335151511563211866284),(1768,71032730812578761746538634),(1769,1058470170803527855),(1770,1053911039865626654),(1771,103916131229862),(1772,9335115476167445512380),(1773,9298280541963685331113),(1774,1085496717980590253),(1775,1139541010403401882),(1776,9298276039463032750258),(1777,130304678666394),(1778,9187577550176570228888),(1779,130303873360038),(1780,119311441518758),(1781,70729023428980979902275750),(1782,1085466478122246174),(1783,16443531443),(1784,65289410570967669760229521),(1785,5132066197314425021287653647589423),(1786,1982494),(1787,981853444753825822),(1788,9335151509912937783469),(1789,97025631923314147166126128),(1790,981896331680506002),(1791,9298212923638247186507),(1792,134704335896755),(1793,134702456807590),(1794,75264229359069306633175180),(1795,133606367969458),(1796,96768768655499),(1797,1089973376687440038),(1798,15828256725347812728861),(1799,626464157735231702525732356240),(1800,991262),(1801,14362820666),(1802,1121522216330772632),(1803,6936818041062713122950),(1804,918845935957803149),(1805,9187582055974079889589),(1806,4612208486566060294173),(1807,1585329197751664719),(1808,1008925627905581208),(1809,9335119983613550919734),(1810,18112759891526742782501747786997104674),(1811,199567870754904),(1812,9298086833846011830353),(1813,37782916841612276182507549),(1814,981899631557959818),(1815,8671001163217602461900),(1816,1058471821681836238),(1817,129207985979598),(1818,73146875086226835918618791),(1819,16175112368),(1820,601694174053664785228046057536),(1821,1121530463741468822),(1822,792729752087707787),(1823,8707921672960638042284),(1824,1103480874954039442),(1825,824254950284607626),(1826,8265069165717538734161),(1827,9187528012779088347305),(1828,1121523862846480534),(1829,16643981427),(1830,9298240006267967209642),(1831,564555066033151200969620537478),(1832,9150611980242568675448),(1833,1116991675178483832),(1834,13355924648408021327914),(1835,981870491076845706),(1836,1058442681200779430),(1837,1049431082355728518),(1838,1067447680156934282),(1839,846779546229465235),(1840,118209782366361),(1841,1139543211641372845),(1842,1139541010403442861),(1843,1094477526070599854),(1844,846779546095444141),(1845,124806650757288),(1846,8412557571359201657000),(1847,68915413320611904489603206),(1848,8043694750228364476572),(1849,1058449279075877039),(1850,123615100178952994481725446),(1851,1012654900665982928595003260938),(1852,1010189298781429888547734175761),(1853,1085463728873414798),(1854,68915671624569631903293594),(1855,1094478076094898346),(1856,109413689245831),(1857,133603213631623),(1858,8412557571358731862166),(1859,8412557571358731853959),(1860,18777373889419200718953653516160606242),(1861,1121528812326428817),(1862,5111783779548679231942298262708362),(1863,12282093703),(1864,75263934283242612441890950),(1865,9187491977930661314694),(1866,9298262511619103187123),(1867,842270998598623371),(1868,851276548451647627),(1869,100617260589203),(1870,1657454962584387632),(1871,8670987630975357599883),(1872,9298240006267967250602),(1873,1010265462141132823407404531729),(1874,118209782366355),(1875,1139513522210095258),(1876,1288077326948753422),(1877,1115169303941853409147990451689004367224193041),(1878,846779546028318867),(1879,1026919682631098536),(1880,14429143118),(1881,927840490828922958),(1882,626470506219332370287616721040),(1883,626472924550663518750707777712),(1884,981870484633411611),(1885,10552519480646496935950),(1886,139104933011688),(1887,8265123242997524987979),(1888,32342160285471893740576790),(1889,16241279031),(1890,1008905284121591904),(1891,544755279439118145865691332752),(1892,85768014356507),(1893,6862891406993494630427),(1894,827014676003959742973000204302),(1895,27505239328232134907518990),(1896,1026919682631073894),(1897,98967590600806),(1898,56220659070828900197466159),(1899,32342123247851515010080785),(1900,599233706487747262475506417711),(1901,1085495067438088337),(1902,34155733486838173420216342),(1903,12322780866295170981919),(1904,100949106358957323512569887),(1905,3367548648892260790728930442054176270729756678),(1906,1441214007528095791),(1907,1441187618913443865),(1908,8412557571358731714695),(1909,1135039063398908045),(1910,968367938397724810),(1911,134702725259445),(1912,2914801762269296582678),(1913,10588994098295986184221),(1914,41875225666782005104206695762565955729),(1915,2398328957001978265617),(1916,390685531982147550195082228971767477895202),(1917,100953939423923432374001678),(1918,1099011913835569335),(1919,8744693534779314937998),(1920,10551947470166701629457),(1921,1982551),(1922,1441218405574606873),(1923,15237519564973598654478),(1924,100616455266439),(1925,102816619585623),(1926,66196584672622847271682134),(1927,63475505436290604464128087),(1928,157240296464410),(1929,7969817686545534189703),(1930,1058442681200525451),(1931,12987070839973862924305),(1932,932341891634380939),(1933,616567589777460635570128732296),(1934,1058458625931321514),(1935,117570471193471488694116358),(1936,240212136429503198232356615448436809449434628349198380),(1937,7600761188634916823101),(1938,136905574064281),(1939,8892393618398617657520),(1940,41875732751771829942933877654949339183),(1941,1085496717511073962),(1942,14020088509750865256508),(1943,8966135553199758000274),(1944,100067437764742),(1945,2312442309725920209139147519655954),(1946,104576031414278396255363103),(1947,1855545175393927247),(1948,1292595221972615247),(1949,188591534327549913753523537804347373959349110189858847),(1950,18136064199188363872485390),(1951,117570471175457090184601610),(1952,16617155289764583561958757454873444358),(1953,37782510941179011878084630),(1954,1121528812259319953),(1955,76171514199763211697619113),(1956,3579082725450198745136),(1957,76473450448192904250106013),(1958,132504641470601),(1959,1010195645752699359689353789506),(1960,86744375574962615928217629),(1961,131957033476264),(1962,788225053955334286),(1963,76473450484243694521901232),(1964,9335174031210750632114),(1965,6715407572583371309199),(1966,12765583798204147130397),(1967,76171514199763211429159057),(1968,76473745654666868521377937),(1969,11584825526706189361181),(1970,1139547611231649980),(1971,96725650417215588662698010),(1972,23878683284360877517914143),(1973,8892357585753643548848),(1974,10551794345579810906126),(1975,76473745672688417816322255),(1976,1139543212648169648),(1977,1292559484488859662),(1978,8458542304514273450104985848602655),(1979,842269349196734606),(1980,7896048737295333793878),(1981,794830952076878642830650073119),(1982,1085497266528444561),(1983,14955417426364607916704153666395979791),(1984,1121530462936334489),(1985,5111783787708928514331149788725401),(1986,8194885798074113179573214486216733),(1987,792729753094332555),(1988,1288072927291629590),(1989,10551929466763308425241),(1990,9187564041576107057297),(1991,824254950418817166),(1992,626472922410575466881732550811),(1993,8633923006042299809964),(1994,5132066189152146416907261819691153),(1995,76473745663672971553325268),(1996,7969754632302258978961),(1997,68916815309192502525001883),(1998,846779546565230738),(1999,8892357563211104788625),(2000,3579082731498988888093),(2001,436899197472727069),(2002,36573585121568230725640221),(2003,76473745654666871675781277),(2004,9335061411529963667552),(2005,11142090155939120668686),(2006,792372901440348734391310229518),(2007,963873136876871766),(2008,9335169524304802873450),(2009,13893025878),(2010,136128068075627420567365118791552516448262),(2011,8412539555310954815623),(2012,8855446014478036377647),(2013,4612231007314788229149),(2014,1139540460647669941),(2015,9335115471218233794738),(2016,1121528814205477009),(2017,616565473788345940890065174606),(2018,8707921674059747000488),(2019,42041622480886404010206984958741176334),(2020,2914878330610391531537),(2021,1139543211641364653),(2022,76473745654666871877099693),(2023,76473745596116228430831769),(2024,76473745596115126771425433),(2025,9335169514413695025309),(2026,626454483561325359927453483055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084276,get4 s2084276 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084276 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10327ebc5d10c75 0x2cdc29e80790bd2 0x63c3608f650d86 0x103668785630716) (w 0x37cc2f4c683129d 0x181c7368f929a1f 0x343c4a68f611f9a 0x2f62687c5b715da)) (q (w 0x3edc3b74bd9856e 0x324c38a8af317b2 0x5b429a81930396 0x3ede0558aef15da) (w 0xadc5ec82970fa1 0x2cdc29e4fd98156 0x1e430f8dcf0abe 0x16847ec876f04c6))) (q (q (w 0xd8417782e30456 0x2bbc5768fb706c6 0x39fc7814b378bea 0x37cc43b4fb78506) (w 0x1a0c7db8b3710ea 0x3d841154b37899a 0x18547c98fdb85c6 0x2bb46878b370c0e)) (q (w 0x8e45484d0f8b6e 0x1a8c350815b065a 0x343c1c483850d6e 0x95c6a04a9195da) (w 0x174c0b38e6d0272 0x320c1dd86a5009a 0x13141b1811d15da 0x1afc7df85350abe)))) (q (q (q (w 0x2bbc2068d0f8d86 0x17a27dfc9e7099a 0xe843ad8af31766 0x2ece4f38fc3056e) (w 0x298c3178bd50b25 0x2f563ad875d15e6 0x3f0e15b84530742 0x64c1ab8c010edd)) (q (w 0xbbc34189b29fbb 0x21d40558fdd1a3e 0x7941934fdd95de 0x3f86005800f1fbf) (w 0x3f0c7ee8fc11cda 0x3efc1b383891766 0x2bbc5768a9113ce 0x4e477449e78b6e))) (q (q (w 0x246c5584a9195da 0x13347db8a911112 0x2f744904bb395de 0x1a847b084f10b86) (w 0xe1435b8dad0d46 0x2bb42fa8bb30712 0x64c48d8d1e9767 0x3efc1c48a911112)) (q (w 0x218c4888d9f1766 0x16dc57784cd13ce 0x1a947478e049237 0x64c6418ad91132) (w 0xa3c30c82890a6a 0x2bb46ef860f0c2a 0x2b1455849e795de 0x2b165778a911132))))) (q (q (q (q (w 0x2b1410189e71a1d 0xadc58949e795de 0xd9c7d48f611306 0x245c4a180ab13ce) (w 0x75c576891b10d6 0x161c37a8aef081a 0x1f40aa85b7099a 0xee42ba8a8e9237)) (q (w 0x19e44c249e7876e 0x133403e8586958b 0xfc74780dc95b3 0x19cc1d8847f03d2) (w 0xa3c30c82891cfe 0x80c1418fcb1cca 0x2ece36186c115de 0xb8c1158e8703ed))) (q (q (w 0x1dd2687c329065a 0x343c09c87758cfa 0x2bbc29a81931766 0x2dcc1b04bb39552) (w 0x30043ba4bb39766 0x347a3bac19306ae 0x2f0c5568d0f8156 0x1da26efc4cd05de)) (q (w 0x2cd2774c76b0d02 0x16dc5d987751bbe 0x75c03e8aef02aa 0x2b640aa891b1fa6) (w 0x1a044bf41558dea 0x14a248dc9850eeb 0x23a4294c54507e6 0x268256cc8f111be)))) (q (q (q (w 0x1a244d4896f0a52 0x112c6bb8d7515b2 0x9f412c85d70c2e 0x12ec33a864b06be) (w 0x14c01484ef0916 0x7f4101816707d2 0x14543518a4b040a 0x11540e340298b0e)) (q (w 0x1d9c009888d0a8a 0x4ec5448a7b1132 0x6a42c38029023e 0x63c1c3818b030e) (w 0x5b41a381d71ae2 0x3443e485d68053 0xbdc78d8663009a 0x7f4101835f1a62))) (q (q (w 0x71e35181d1040a 0x3042778e050795 0xa040ca80090fbe 0x7440e3807504fa) (w 0x1eca0e3ca4b0a2a 0x210c4a6837f056e 0x2e82294c9531222 0x229a3d2cbd90f4a)) (q (w 0x1a144a747b387e6 0x3e408e47df91b6 0x29ee1d8804d02ce 0x2b6607c84c90239) (w 0x252c4a685f70a51 0x34c6b2452992a6 0xa141468a7b02ce 0x2b6452581fd038e)))))) (q (q (q (q (q (w 0x80c0e885150d46 0x114c6638ba0838f 0x24841bf8a509767 0x26dc43a88510156) (w 0x14a470282af1766 0x198c7c685c30bae 0x7f410185b705ee 0x2e6a294c6a3040a)) (q (w 0x21cc53e8b9b87e6 0x1e7c43d886510d2 0x374225859118c6 0x1bc2948ab1050a) (w 0x4dc0ac8195010a 0x7440b681c7023e 0x7220acca4b0a2a 0xdfc56d865d0642))) (q (q (w 0x219446d89111086 0x19242f941c792a6 0xd7c6988e7105ee 0x34c0688d64998f) (w 0x7f41018a7b02ce 0x1dc0ca813703a2 0x9646638af9051a 0x29ee10181d115b2)) (q (w 0x21244c080ab0fcd 0x56443589691286 0x145452586a314f6 0x7440b6858715ee) (w 0x56603e85b70052 0x155c055865d0395 0x259c433884506fe 0x16044ab8913127e)))) (q (q (q (w 0x5b401481d102b2 0xa62db815500fa 0x18bc4db854512e5 0x27a453187c70b22) (w 0x202c15c829b0e6a 0x151440141598b6e 0x151448a47e79022 0x16443f382b50ec2)) (q (w 0x1dec39b879f0536 0x2ffc27747618f06 0x19d432587611dda 0x18e42258481076a) (w 0x35c46ba81590b9a 0x161c28a85b70486 0x292c3518d770b86 0x315a3b0c5870a2a))) (q (q (w 0xa0c3b08a7b8b02 0xd8c1b0827d04ae 0x80c0aa807d070e 0x71a3b0c1d70052) (w 0x3ac4432884302ea 0x2b6615b8bb2838f 0x26dc5ffc37f0cb9 0x21d442880ab1a6e)) (q (w 0x2b72698cad912e6 0x1c643d44ddf8992 0x112c069859102ce 0x248479c8d368e33) (w 0x218c48a8d9f107e 0x4dc2944d319a62 0x11d40b38bdf023e 0x37bc06980cf019a))))) (q (q (q (q (w 0x71c69882d10c72 0x196452585c30b6e 0x74428a86a31bbe 0xdfc60b8d36819b) (w 0x25a44a188490156 0x3344c4886b122e 0x2bdc28a86a30cb2 0x3360e885b70b0e)) (q (w 0x2584067c7430c71 0x170c6ef8ad90e32 0x2ac0e886a50d46 0x1f244b0452990ce) (w 0x146467282af056e 0x21142ab852909e2 0x255c489893f12ce 0x1f746f180cd0b02))) (q (q (w 0x1f4014876103a2 0x81410185b702aa 0x202c15c8ab28053 0x37dc43d40cd8b6e) (w 0x27a4191829c8a53 0x115453347198eae 0x25846f180ce8e87 0x16445d0816d0896)) (q (w 0x1d744e48a630396 0x155c0558b7d0eae 0x24fc4b38867108a 0x26da067c2031226) (w 0x25ca3b0c85106fe 0x284a533c85102ea 0x201a532cba114ca 0x305e3fc8ab38d12)))) (q (q (q (w 0x27243cf859108aa 0x381619088ea9bef 0x16442258c1b0c71 0x1fe260dc79f0fc6) (w 0x1ef278dc4550642 0xdf4300887f0d8e 0xfcc35786ab0642 0x12ec1dd84111636)) (q (w 0xef40108a9d09de 0x10fc3d083a700c6 0x1dec78d8591087a 0x3ac08f86591836) (w 0x1ef61c18c468c03 0x173416a8601116d 0x2b6434f8e050b9e 0x37dc0e681cb0b86))) (q (q (w 0xae47a446018b6e 0xd9260dc5b71016 0x173c623c22b1d5e 0x5b43de86011836) (w 0x6741a38df70396 0x35d46b88d910d3e 0x1b943c746018b6e 0x1e7c28482250032)) (q (w 0xf4411586ef0efe 0xd7c38a89c9095e 0x6ac0e58b951806 0x297a372c45502da) (w 0xd9c0d8823f18c2 0x1b941b283630456 0x1b9615a8145171e 0x3abc0e5816d0f79))))))) (q (q (q (q (q (q (w 0x56439a85cf0e2e 0xad437282430536 0x1a3c30087e70a52 0x1454351869f1ae2) (w 0x16dc5258d750b86 0x55403e85871ae6 0x3db414e41598052 0x277c39b8a051602)) (q (w 0xf4439c4601856a 0x164c209854f0dcb 0x1ea421e843f0b22 0x306e22a86010f06) (w 0x23744b388671002 0x24ac4ac8913127e 0x5540a281590b02 0x16dc03e8d710d1e))) (q (q (w 0x71a0acc1d71aee 0x71e28a86a30cb2 0x2409b8105176d 0x8ac3ee4c61832a) (w 0x17345648c61185e 0x1a8c2e18d310b9e 0x71c28a869f1496 0x71e53d858715ee)) (q (w 0xa40ac81d11aee 0xa62db815500fa 0x32ca0acc33716c1 0x90c3d48363140a) (w 0x33640580cd0b22 0x115453dc67f101d 0x1ea43008a7a9593 0x237a564cac90b22)))) (q (q (q (w 0x30be4bb8b618cfe 0x31864de867f11e1 0x5c4096844d0ec5 0x72c0e6859102de) (w 0x13fc28189c914c6 0x2f3c3b1c7570eba 0x21140558b7d0aae 0x259c4338965152e)) (q (w 0x223c489893f11ba 0x16254bc92b12b2 0x72c0e480a70252 0x5d45be87571392) (w 0x24a44458843066e 0x219446d891112a2 0x2df202cceb112a6 0x211c19b8bcf0ec6))) (q (q (w 0x25dc4b58893125a 0x1d5c3cf87768ec7 0x1a1438889c9153a 0x24ec42a837f1a6e) (w 0x2ac3b1867f0156 0x20ec7dd88ee8ec7 0x113467b47638ec6 0xac41598cb386ee)) (q (w 0x230445f85910b1e 0x27243ab879f0746 0x23c442b83371a6e 0x267445a89bd12f2) (w 0x1d8e0558763127a 0x21ec43c8fbb1069 0x16455e876310af 0x16654b858115ee))))) (q (q (q (q (w 0x161a014c029138d 0x1176014807d08ba 0x1d8e22a860119d5 0x8a43a848c19566) (w 0xa6c14e830304de 0x277c39b8b010742 0x115415a85910f52 0x2a5e471887f0ff2)) (q (w 0x1d42460c8c10b6d 0xa6c1988ab384de 0x1cdc58082bf0742 0xad42c887a913be) (w 0x216443687f308aa 0x1a9c1a38a971182 0x36b215fc5b71ae2 0x72c0b68cf31942))) (q (q (w 0x11542c887a9140a 0xafc43187fd019a 0xafe2db8d710d3e 0x1e3c1d686851329) (w 0x104c25783d10a12 0x10f421f8593074e 0x115430087830f52 0xe2c0da83629183)) (q (w 0x18347238a4a836b 0x39941af8f931d5e 0x1b0c33581b51f22 0x35d415f853f0d82) (w 0x1a7c0eb819d0716 0x1f422e85151996 0x2b2454b42bf8052 0x2af40ce86a7068e)))) (q (q (q (w 0x1d0c593445d8b6e 0x218c42f88790fe6 0x16dc5498d7108ba 0x15664b5855888bb) (w 0x15641f9867f1f61 0xe9c20984af07a2 0x10f421f859317b2 0x18043c187a90fa2)) (q (w 0x29ec2fa86a708aa 0x388a3a1c53f0d86 0x1e0c3e88ecd17b2 0xcf45594a978bea) (w 0x2c041d0829b0682 0x2a5c559c9df0e6e 0x237c4778455056a 0x1d0c471887f0ff2))) (q (q (w 0x2af429f86c30d4e 0x3f4c549845d14e6 0x75c6b8819d0716 0x1f415f85b7068e) (w 0x1d5a15fcd770052 0x3f34448445d9416 0x1d0e4ad8fd11ec2 0x4b418e87371dc5)) (q (w 0x164476e87a90252 0x17d45eb431d88a6 0x14fc0d086c30396 0xcc419983a1063a) (w 0x114c0558fd51bf6 0x2d6414e431d856e 0xd9c1d0875713d2 0x1d0c4b082b7063a)))))) (q (q (q (q (q (w 0x161c43388450156 0x223c489893f11ba 0x3992505c92b12b2 0x2abc3ef4ac9992a) (w 0x331c35f47df8a2a 0x3e625acc60f04b2 0x654757813701f2 0x3e54558835f06c2)) (q (w 0x3e628a8ccb0b02 0x2b6429f8ac90d85 0x14545258aaf0b86 0x72c2a38f509593) (w 0x299c4b989ab0156 0x15d25ebc85110ea 0x19ac663c63908ea 0x3f2c45c861505a2))) (q (q (w 0x34c67a88d3699ef 0x245448f8df78a8e 0x2b2441f88631b3e 0x3e45ac8cf717ae) (w 0x1454665858113ce 0x2bcc5a7862e9593 0x114c15b83a10eb6 0x23ac34289b296b3)) (q (w 0x3abc7cd836497af 0x235c34289229bf7 0x292c2e78bd716b2 0xe247ca8aaf1bf6) (w 0x332c3ef8ac906ce 0x282c2c0851513ce 0x3eac50947df83a2 0x3e467b8983056e)))) (q (q (q (w 0x1c5453488e112fa 0x2b7c0e589c90eae 0x3ee207cc86b0b02 0xd9c7d483a11ec2) (w 0x27243ab897d01f2 0x21ac2c08adf0396 0x245c4a1886b0156 0x3e60e887df12ae)) (q (w 0x18541688f571f95 0x117622e83a28fbf 0x39d4564c44d1e9d 0x72c45f85910b1e) (w 0x1d5c3ae89c914c6 0x2f5e7ab86c296b3 0x33de2aa85510ed9 0x2b262c88ac90b1d))) (q (q (w 0x2664458831d10a9 0xc767ea83371276 0x23bc69b89c90d35 0xadc18e88df1076) (w 0x163a18ec0ab08a6 0xe7c45f85911966 0x1d5c3cf82b10566 0x151c19b89c908ba)) (q (w 0x22a44c889b50396 0x23ac49b8a6712e6 0x331a34dc0ab10a2 0x22e430a8fcb098a) (w 0x1afc23a8b2a9173 0x2cae3038f710d86 0x22e2659c67f10a9 0x303472948b985a2))))) (q (q (q (q (w 0x1afc15782d30536 0x2e244d78fb11656 0x1c4438a8acf14d2 0x2ac4bb85471a6e) (w 0x16dc659867f1172 0x19a44724c0d8b02 0x181c59586bf05a6 0x23b45678b8911d2)) (q (w 0x151c69b86790e22 0x303446f883b11de 0x2ac18e869b1172 0x2af453985b70b02) (w 0x17d42ee8d5c863b 0x2f645d083ed0a4a 0x2bcc53181cb1b2a 0x1d7412189c90ef6))) (q (q (w 0xe8458a87570eb6 0x308234dc0ab056e 0x299c4da81cb066e 0x11344fb48b991d6) (w 0x12cc158844f181b 0xe842c8858f060a 0x1d5c3cf81a3073e 0x89438889c90e12)) (q (w 0x394c2a381751a6e 0x2664458885512ee 0x3032610c0ab1276 0x163c18284b30562) (w 0xe7c1d088bf0b22 0x1c243ab879f0346 0x5d411287111392 0x20ec47285471a6e)))) (q (q (q (w 0x238c43f88d911be 0x29cc0558c210cfe 0xd9c1c48385157a 0x2afc2db8581063a) (w 0x74407c8a291526 0x1f42db8029057e 0x2fe410f402982aa 0xcb411c8515022e)) (q (w 0x253207cca4b027a 0x3a547d3880b0c5e 0x1f44736838701f2 0xcb42e182970472) (w 0x75c6b888650d46 0x145409e8a4b056a 0x250c48887ff1cc2 0x2bb40aa807d127e))) (q (q (w 0x164215fc5b70052 0x3cec3d483058a7e 0x219c0c789311a1e 0x255c22a89670b0e) (w 0x244c40081d70142 0x1a8c07c8e94863b 0xc74730851503ae 0x16dc014815500fa)) (q (w 0x10342c342bf857e 0x13ba18ecaef03ae 0x3e42528abf946a 0x75c177832d0472) (w 0x398428a813d1496 0x1f415f831d0b02 0x3c3215fc02915de 0x25745748f831d06)))))))) (q (q (q (q (q (q (q (w 0x3f1a18ec1d115de 0xd9c2fa86c30a6a 0x114c7e18fd9056e 0x2ac18e874312c2) (w 0x244c49f858710ce 0x5542db807d12ae 0x87a18ec2bf0052 0x8e46ef8167007e)) (q (w 0x4f452586a3065a 0x74418e8e610a2a 0x3f2215fc029057e 0xd8c1a0824316ba) (w 0xc7615a80a108ba 0x1d6c11286ef0031 0xe0c1c383a11122 0x93c374831d06ce))) (q (q (w 0x1e0c3d488bf0b22 0x161c433818f1262 0x223c4ac892b028a 0x24fc050895708aa) (w 0x200448981d7056a 0xc767e985868033 0x1ea429acd3b0659 0x259c18e81d68dd3)) (q (w 0xafc4b280290032 0x660aa85b700fa 0x259c1bf85570d25 0x22fc564431d92ca) (w 0xd0414b86d50f52 0xd9c1bb837b08ba 0x7c14e47438156 0x29443ab8b5913d2)))) (q (q (q (w 0x1d0e05587430742 0x2b263038f791f25 0x2584157895b17ae 0x347a5acc5b7056e) (w 0x2bbc52d81931ef2 0x2f5e1c288910b42 0xadc4b087df16b2 0x256c4ac892b0e86)) (q (w 0x2ac0e88845111e 0x33da5acc5b710ce 0x272436a879f117e 0x68422e81cb0682) (w 0x2ac1b3837706f6 0x7c3698cf697f3 0xa7445f80eb02e2 0x27244f48a630396))) (q (q (w 0xe8452887570eba 0x1b0a5fcc0ab17f2 0x1f7c5eb89651592 0x14fc5fc82b712c2) (w 0x219c055831d16b2 0x640e888450b0e 0x255c489893f12ca 0x24ac4ac895b111e)) (q (w 0x5542db802900fa 0x1a6422e4019857e 0x1ea454d869306ce 0x254c15a85451262) (w 0x25443ff8eb110ca 0x33aa18ecd710b02 0x25dc22a89310a8a 0x256e4de880f10f2))))) (q (q (q (q (w 0x2b2614b87a91b91 0x298c2c886931c51 0x11741d183670eba 0xa7a5accd711592) (w 0x28fc1218bd78416 0x28fe1778e7f16a2 0x28fc606c6791019 0x204434983670736)) (q (w 0x35c409e8b59056a 0x149458d4a3f8b6e 0x272403281cb01d6 0xd9c3ab8021162a) (w 0x1a6422e83a313c6 0x10fc21e8593074a 0xad449887830f52 0xd1c51f87e708aa))) (q (q (w 0x38442db8d710b02 0x35c42c0831d12b6 0x1960ce89dd0b6e 0x253c18ec2ef1cc1) (w 0x1ce24adc9510cf2 0x164c1e884130a82 0x1ea421f843d0b22 0x25dc22a89310f06)) (q (w 0x26644c3880f10f2 0x2b2422e4a3f9276 0x2b2415a8c0c9593 0x2b262db8d71063a) (w 0x13bc1d880350795 0xb8c1048a990ce6 0x1b0409e8e61065a 0xe2c18e8ac90a7e)))) (q (q (q (w 0x19ce15a8ab28413 0x2b12104c2091c21 0x256c51f8209063a 0xafc014814500ca) (w 0x646b881d70b02 0x1960aa85b700fa 0x2fca0aaca231249 0x1940aa4209877a)) (q (w 0x3eec4a94065857e 0x250c4a88a3f9086 0x1dda54cc58115ee 0x1e7c61b86af0c82) (w 0x27245678a9d0eae 0x21541bf8d370e22 0x24ec4c389bd12ee 0x3eec4bc477795ee))) (q (q (w 0x19e44294ab3908e 0x2c6e349837f1593 0x2b1458d86791375 0x2bdc0558777063a) (w 0x215c43547778b02 0x160457b8a990eee 0xb441698e528eef 0x26d47d886391f7a)) (q (w 0x2e242c88ba10896 0x1c444e48acf0f3e 0x25dc42a85471a6e 0x215e2db80ab130e) (w 0x2caa54cc67912e9 0x26cc4d68743055e 0x2e844568939132a 0x2b3c3cf86791712)))))) (q (q (q (q (q (w 0x2b2469b87111392 0x37044d647438156 0x2b3c33c8b891366 0x8d45648d370e22) (w 0xca4736832d0472 0x1d0c1b383890d36 0x1d0e05589e71532 0xeec1e584bd09dd)) (q (w 0x18ec286847b02ce 0x12c2d0832d0472 0x3f2c61d83291cda 0x2fe415782b712e6) (w 0x25ac449892d108e 0x279c18e87430a7e 0x2b2254cc581027a 0x4f43a18a990a8e))) (q (q (w 0xc745628581063a 0x1d0e2db858110ae 0x21e418e867910ed 0x1f43bb895b0e86) (w 0xa400c82bf0b6e 0x248a032c06503a2 0x194492867917da 0xa415f8019027a)) (q (w 0xa60c084ce8033 0x64032c6f5048d 0x3a6074856880fb 0x25dc40183371ded) (w 0xde41148ef8857f 0x297c77b81cd1492 0x2e0a3a1c09d056a 0x15143a1811f0dd2)))) (q (q (q (w 0x384a374c09d056a 0x3e8441e47438032 0x215e6de8fa08eef 0x29bc21f8c1f177d) (w 0x3bc439a84d30e2e 0x13cc27a80ab053a 0xadc3e4890689a7 0x8e46d184d3055e)) (q (w 0x332c3358e0b0416 0x13c435286a3155e 0x23d44418aed0b6e 0x113c67b44d391fe) (w 0x298c60f85930b1e 0x8a455244f58e2e 0xe8c14e837706f6 0x256e39a875d0742))) (q (q (w 0x2fdc54cc7e70051 0x2a644014ac5813a 0x2b2634389a89533 0xad458dcb1306de) (w 0x160c2db8ac51532 0x3adc1c7822a9657 0x332c2e685cf1776 0x2d6657686a50d46)) (q (w 0x2745c1c687100d 0x2bb463b4bbf8b6e 0x1b0c30389b297e7 0x3b6413b853f08c2) (w 0x25d44068a270052 0x2fcc4568939132a 0x2c4c1b383690d06 0x2fe615a8b8297ef))))) (q (q (q (q (w 0x75c5958bbf17ee 0x1f400c82470b6e 0x2e5a5dfc5830e86 0x6c32e82dd143a) (w 0x224c496884712f2 0x2bdc399802912d6 0x27c46148b9697ef 0x30361d087571392)) (q (w 0x160c610c68712dd 0x30ee343884c9853 0x30a661480290a8e 0x641238bbf03a2) (w 0x35c458d4bbf8e86 0x19744d44b1b97f2 0x21342ab89a898ef 0x164a663c73318ee))) (q (q (w 0x2bac0e54c1d983a 0x2ac3438cc719d7 0x2c6c0e88cc79b2e 0x135460e4b1b8b6e) (w 0x34ee22a8277039a 0x20344568939132a 0xd9c1b48f65129e 0x35766b88b130d06)) (q (w 0x1b045bd838d0455 0xca475a85cf0d3a 0x2cf45ac815b0a3e 0x75c2b18d5d055e) (w 0x2c6c2db858715da 0x91c03e8743177e 0xdb46064b598032 0x2aba606c8431ace)))) (q (q (q (w 0xd9c5688f651f9e 0x30340558b130d06 0x2ac6cb4c0d95da 0x30045828dc09acf) (w 0x92c16e89a1064e 0x21340b98351069e 0x1e0467587110e96 0x359c2db8d6d0d0e)) (q (w 0x33ae60682af056e 0x161c58d8b5903a2 0x6412385b7177e 0x398a3a1c74300fa) (w 0x5dc4214b1b871e 0x1d0c6c04b599282 0x25fa3a1c019048e 0x320c6654bbf8d0e))) (q (q (w 0x1d0c5df82469acf 0xbf455247438032 0xb5611e82d49b93 0x37ee3a180191555) (w 0x163c1a0854113ed 0x1e7c22f845b1602 0x289c4e482770eae 0x26f44bc881109ee)) (q (w 0xdac49e899d116a 0x3a8a49ec36f06d2 0x24b44bc8cfb09ee 0x25dc401896b1126) (w 0x27245318a270396 0xe8409787570eba 0x2b1415a893d14a2 0x2acc4bb493d9532))))))) (q (q (q (q (q (q (w 0x24f40e88db70052 0x3c042308276927b 0x2664458880f013a 0x2a661b4867d1276) (w 0x1d5c40789c91e01 0x3ec2559c3a10cfa 0x1b0c33e880f1dae 0x14fc55983671532)) (q (w 0x15e254cc35d0052 0x2a6654c8ab3856a 0x151c562c67d10a9 0x2a640e8835d0052) (w 0x91c2db8dfb127a 0x28642c187430032 0x15940e6493d8e86 0x1ea439b8a05053a))) (q (q (w 0x7443fd84550b26 0x15960558ce5107a 0x6742c986730f51 0x220c3fd81d708aa) (w 0x163a54cc0ab11fe 0xcb467b811f13da 0xdec1a0820b0daa 0xe841d1829d06ee)) (q (w 0x203c69d895093db 0xda449d89991162 0x35c45898d710cfa 0x24f455582471566) (w 0x642db807d0e86 0x34ee1b68ac49567 0x27240e581731589 0x2f0a6fdc3a10eae)))) (q (q (q (w 0x34ec6fd8e058156 0x1cec17e834e9bf7 0x1d2c3ab873b873e 0x5cc0e587111392) (w 0x34ec702867d10aa 0x7446fd82b10566 0x16dc0a28aab1566 0x1f418c8019048e)) (q (w 0x1d0c50c893d0e86 0x1f43a18aac80fb 0x1f46b4824680fb 0x2abc486407d8032) (w 0x5143b185451182 0x1cd23a1c68f11f6 0x380414e84ef0412 0xcb419486a30416))) (q (q (w 0x14543a188d5027a 0x115415a8581099a 0x2782104c58511ee 0x15142b285910d32) (w 0x283c31789068acb 0x14fc27789050d2a 0x24241de83ed07e6 0x19e421f843d0b22)) (q (w 0x13c43c187a90fa2 0x15944868a990ce6 0x242c33f88d5027a 0x1fec15a84550412) (w 0x220c47f88f711f6 0x6742c28d710b02 0x1d5c7d6420983ae 0x1c544e4856594d2))))) (q (q (q (q (w 0x3ac43ff8a27056a 0x19ce2c28d7111b6 0x25e44b9836f0d35 0xc84191839c8e87) (w 0x237c4bc836f14be 0x27242b288f0873b 0xe7462e8cef0e2a 0x23021cec455056a)) (q (w 0x15963478763155e 0x90c3bf8a9718b5 0x3b3c38a8a0511d2 0x159446f8c5d1dae) (w 0x51415a8455073a 0x16042668673182e 0x159628a85851ae2 0xcb47008239157d))) (q (q (w 0x4f47308a4b0d46 0x16dc28a85650ce7 0x2c9c4e58a268acb 0x236c4a88eb10ffe) (w 0x1562460c5851ae2 0x164c209893d89fe 0x1e0c3d4843d117e 0x237c49687630c02)) (q (w 0x1baa4f0c45512ee 0x107c04080170dc6 0x324063829d0b22 0x9143778a690f3e) (w 0x2e5438a89c90492 0x27840c08c5d1d9e 0xad422a839d0d4e 0x5c53d87f8802f)))) (q (q (q (w 0x16146b885811182 0x1c5453487d2802f 0x1ffc51382b50103 0xe762c28d711d62) (w 0x298c79086910b25 0x914125854f0aa6 0x2c5c31286930eba 0x25e43a1836f1ab2)) (q (w 0x916496896b08aa 0x16442c9841f1279 0x1e7c20fc0c7117e 0x115438a89c90dde) (w 0x298c20f46e3925a 0x107e49684550de2 0x1cd41d083490535 0x1b8c0e5841f0eba))) (q (q (w 0xad44bb82450d4e 0x9140408c5c848b 0xdbc7ba4245856a 0x19ec403441f8e96) (w 0xe7412286e3901e 0x8242b28017027a 0x16146b88581028a 0x75c0ce80190b6e)) (q (w 0x4f4196401780fa 0x29a414e820b1ab6 0x201462e82b50e2a 0x5c47e894312d2) (w 0x161400c85b71ae2 0x240a00bc07d0b02 0x3dc448642098d12 0x8244ad82af17fe)))))) (q (q (q (q (q (w 0x23fc44181450d1e 0x1e7c2c8844b0e2e 0x3432122cd371392 0xe8c1d0826f0606) (w 0x24347b882af0536 0x242c27f84210eda 0x11342278907048a 0x163c5d089050896)) (q (w 0x1d5c3cf8b890b22 0x1c544e48acf14d2 0x2ac6de8d370e22 0x23fc47b88fb107a) (w 0xd42122c88311ea 0x1d743a683a1052a 0x39420d8f40873b 0x275c2c8858f0966))) (q (q (w 0x1c5c53181a3034a 0xdb42a3839d0e16 0x25147588b591086 0x2ac05189291116) (w 0x3962c08585014e 0x3d420d86431e65 0xd3c2c8858f0956 0xdb42a38f5d034a)) (q (w 0x25147588b591086 0xe762c08585099a 0x377c582803f02cd 0x237c09e8e61065a) (w 0x292c351896f0d12 0x211c1b6869b12e6 0x27243cf8515073a 0x1c44384874b159e)))) (q (q (q (w 0x10862c080e51d76 0x159641d86891099 0x190c18d88e303c1 0x3d415882b305fe) (w 0xe841cf834f0346 0x15941b685471eba 0x1c44567874b0e12 0xf2a17fc9c90eae)) (q (w 0x59c277804d007e 0x39843518ddf1c02 0x10840c082ff027a 0x39475d85850a2a) (w 0x1fa17fc5810b6e 0x16440d28249089a 0xb743768cf70696 0xcf47308d090daa))) (q (q (w 0xe7c46f82b10566 0xdb40b9867f0742 0x224c4968847117e 0x1c244bb8eb112d6) (w 0x1e7c3ab87110e96 0x16040728ebb1392 0x1d2c384839c8493 0x27243cf8711159e)) (q (w 0xd2e2c080e51d76 0x23a21ceccb31075 0xabc18d844b1ee2 0xd3c2c88b891172) (w 0x151c34d83a1073e 0x1d2c02c839d06da 0x1e7c3ab8711159e 0x16675d81811392))))) (q (q (q (q (w 0x2f242c783ef0c51 0x15043b24421917e 0x108645f84210a86 0x342419e8369073d) (w 0x212c41b88550842 0xb74730433d9082 0xcf41b68565869e 0xd2c02c813d0fa6)) (q (w 0x1e7c17f82490302 0x1d2c5678a690eae 0x3aec38887151392 0x16dc0a2824501ca) (w 0x16042c284cd0032 0x5c0e880c300fa 0xc6c73088e080b3 0x1d5c1a782dd073e))) (q (q (w 0xdb438889c90e96 0x25a44248adf18ba 0x74402c88fd1286 0x161400c85b7002e) (w 0x217a00bc07d0b02 0x16628a8d8f0ce6 0x164061ce1110f1 0x5e03e8019002e)) (q (w 0xeb43c78a230a11 0x16441e8854100b3 0x300c4878919172a 0x115421e83ef08aa) (w 0x245c26681450ffa 0x24542c2891110c6 0x12ac02c40e58b02 0x24642c8858f089e)))) (q (q (q (w 0x2f241f78547121e 0x74441f85471eba 0x2b3c3bf879f01ca 0x60438887151392) (w 0x24446cf8915144e 0x5c48b88f310c6 0x1f426685850b02 0x5e0a280190b6e)) (q (w 0x3a0c7978ab103d5 0x238c552401985de 0x9bc181831f00b3 0x2c041d081dd0452) (w 0x29a43ab829d0536 0xad434787151392 0x4c446f407d813a 0x4c447340e592aa))) (q (q (w 0x2740a2807d039a 0x358c6c2895d1b0a 0xad4589407d8b6e 0x3c0c4ae4245813a) (w 0xd9c00c824995d2 0x200217fcaef048a 0x16dc03e82ff1706 0x39415f407d8b06)) (q (w 0x151415042bf91be 0xd7457781991442 0x2bbc00c8b348333 0x16dc51481990716) (w 0x258c57780188333 0x259437b86790716 0x16dc514819912aa 0x6642bc88008333))))))))) (q (q (q (q (q (q (q (q (w 0x347a03ec58300fa 0x63c49f81999e16 0x24fc6b8865b0b6e 0x1f62db807d0b0e) (w 0x1d5c41d89c91a6d 0x27477b8b010262 0x1d94279858e8543 0x7d422d845f19ee)) (q (w 0xdec19982770daa 0x297c77b87a906ee 0x39465c82ff8c02 0x224c496884711be) (w 0x39604e82b512d6 0xcf64ad87171a6d 0xd2e471887f1076 0xad404e80e50d16))) (q (q (w 0x1a3c03e85b7028a 0x3967d98d610b06 0x32e415a813105fd 0x35c43ff884311b6) (w 0x24fc494888b128a 0x20ec2a389ea85ff 0x20e436a8e7886bb 0x22c442a837b04ee)) (q (w 0xcc452f893b1332 0x4c456183370666 0x4c604e82b50542 0x2594422854702b1) (w 0x4c44958959111e 0x203c7d287f08263 0xafc1ae81311002 0x16dc17f858301ca)))) (q (q (q (w 0x8c401e40e580fa 0x31c06286e108be 0x67c0b8812f0d96 0x72c0e6845d02de) (w 0x914378871706ce 0x24b4423803d92b6 0xc640a2896b1126 0x16dc04e82b50b06)) (q (w 0x265419e40c58d1e 0x6434188ad10a6 0x514062824506ce 0x27415a85830632) (w 0x316577868f0b6e 0x223c4aa833d1089 0x51434780c512b2 0x27415a85830632))) (q (q (w 0x1d5c4f640c58b6e 0x307c38a89c914d2 0x13dc2c9845f19ee 0x211c4bb80c7961e) (w 0xad44b58893125a 0x256a098c5b7013a 0x1c5c27b89991162 0x2b142a38d370b1e)) (q (w 0x160c18c81450262 0x27449887a9056a 0x3e1458041318b6e 0x13fc22d87570eca) (w 0x163c2c889c90a06 0x259442285471a6e 0x24ac4ac888f12aa 0x24c43d480c50262))))) (q (q (q (q (w 0x160c2db82b5013a 0x2abc68c8efc818b 0x3e8c3f841318cc2 0x160c06288011006) (w 0x514347803c818b 0x222c494893f0632 0xf62db82b5128a 0x1ea401e80c712a1)) (q (w 0x210c29182b51262 0x222c4a28d710ffe 0x3142c3893f1252 0xf62db807d01ca) (w 0x1aac35784191859 0xd7c7328eae80fb 0x31464a822a818b 0x3167b286c31552))) (q (q (w 0x320a063c2d11789 0x6f40dc86a30866 0x39608a83830f7a 0x3f443ef8f611d65) (w 0x7ac7974159928e 0x3620b7c2ef1d06 0x20c0cfc04b046a 0x5bc1c183871cd6)) (q (w 0xbbc63680191e5e 0x25c781801995de 0x119c06d42318b06 0x2a440b4808d1906) (w 0x9de576803f0272 0x25c00c82311421 0x2cc13b40198b06 0x62c0b78f0314b6)))) (q (q (q (w 0x2842118caef0b06 0x8c468f82ef0332 0x25e200cc5b70032 0x5b46db8bcd099e) (w 0x2ea42d141998b06 0x8c61778f2f02de 0x1a0c4ba8fa110a5 0x2bbc0cc823104ef)) (q (w 0xf46c380191b6e 0xca20ccc583002e 0x2ffc0e4811f1f5e 0x2554422896702ea) (w 0x642c18db70332 0x66600b803d1b0e 0x214a118c58304ed 0x8c434189750a8e))) (q (q (w 0x95c1b142318b06 0x4c41188a1084ef 0x5c57780190332 0x662c18d87007a) (w 0x652098cd0918a1 0x1d820ccc0070012 0x1ea44ef839f1426 0x6600c89c48463)) (q (w 0xa866f182590bd9 0x5a40b084c315b9 0xfc09c8c01057f 0x3c7368ea685ff) (w 0x23413e80d8866f 0x3a3c548833d9cfa 0x67a1aec03f0b42 0xd941c38eaf00e2)))))) (q (q (q (q (q (w 0x32641778c6d06c2 0x95c759419f8106 0xdee64c89471cfa 0xd74446819f0bd1) (w 0x2bbc0c78947127e 0x3a3c19e800a833f 0xcf664c803f0b42 0x67e49f819f1785)) (q (w 0xd760c981911119 0x24fc3ee82ef0bd1 0x10ce1718b528833 0x17a41778df31eb1) (w 0x10cc20c8159129a 0x24fc0cf82ff06ba 0x16dc01e8d870b0e 0x24fc5e18019002e))) (q (q (w 0x1b942c940198032 0x306c4b3403d887e 0x24ac4ac880111ba 0xa040dc41598156) (w 0x5620cfc38706c6 0x5142db868f0cb6 0x9de1c3827682b3 0x6421c81590b0d)) (q (w 0x31c462480cc82b3 0xa0413e81bf0a7e 0x8141c38de306c6 0x56451440cd831e) (w 0x158c64981b482b3 0x161c0ac818f1fa6 0x38a0acc0190872 0x6fc13e8c7107c2)))) (q (q (q (w 0x2c1c3808d06c6 0x6d6576818f007e 0x9dc089868b1101 0x63c0da8c47033e) (w 0x2bb407242ff95da 0x9042e789a286bb 0x3ca220cc20b041e 0xdf402c443395da)) (q (w 0x90c22e8b150606 0x341222dc87f06c6 0x1d5c4e481cb00c2 0x116a279c12b08bf) (w 0x116e478868f0866 0x29441d0812f09e5 0x116c1b38433162a 0x894345887f11b2))) (q (q (w 0x5141ae82ff03fa 0x67429180ab068e 0x44c0fc42ff831e 0x22440da819f04ee) (w 0x396576818f01ca 0x1cd438b83210399 0x6d6055845d0536 0xabc15b8f4712c1)) (q (w 0x6d21aec1fd15da 0x6d62db83630486 0x29441d0812908bd 0x540da8367162a) (w 0x6d62db80ab068e 0x58402b811314b5 0x1c5c0e6811f1e7e 0xa6c1be87350d9e))))) (q (q (q (q (w 0x11741218331162a 0x223c4ac892b06c6 0x4a4096845e8867 0xd9c58a8a510742) (w 0x12c1ae81b50866 0x23744b380e5044a 0xd1c17f892b111e 0x67429185b70156)) (q (w 0x44c5dc40e5831e 0x10e40728563081a 0x161c00b81591452 0x343a072c0190872) (w 0x16dc0c781599e16 0x7d41e88bac836b 0x89421f85910b26 0x39b43c187a906f2))) (q (q (w 0x1154498824506fa 0x223c4008967019a 0x2ac0da892b12b2 0x63c687868f1a9e) (w 0x10e4577840d0b6e 0x3040af80d8819b 0x67c13b827d1d1a 0xcf473e8e6d011a)) (q (w 0x1da20afc68f1a9e 0x61402b80631dc2 0x72c0e6870101d6 0xc0c1a287170e8a) (w 0xa6c22e87830e6a 0x2ac1a38297162a 0x173c66a41b58632 0xadc581876f1d1a)))) (q (q (q (w 0xd8c12181b5055e 0xbbc577868f028a 0x6d602582251a1e 0x14f214bc0ab1625) (w 0xf846388d7d0946 0x20c06c80e300e6 0xd9c14b82af03ee 0x10e4577840d1932)) (q (w 0x63c19e8d0f05de 0x12c0fe868f1a9e 0x36c1f08c7085ff 0x296c0418071037e) (w 0x12c17f8363036a 0x1034066833d02be 0x1a3c6a78aef1a1e 0x67429185b70872))) (q (q (w 0x343a066c18f1932 0x63c0afc5b716e6 0x25947bc8d0e836b 0x63c07280cd036a) (w 0x10e42c385b7002e 0x324c06240cd8032 0x15542a8803c818b 0x18043b187830f52)) (q (w 0x200446e884508aa 0x51432d892b12b2 0x10e42c385b70156 0xf634780cd0032) (w 0x3961c28389188d 0x1644259844f19f1 0x1e7c0d183a10b1e 0x27243848a9d0eae))))))) (q (q (q (q (q (q (w 0xdfc05581cb0e22 0x19740e641b58aae 0x1b3c0da81711e7e 0xdfc2ab83330662) (w 0x71c4b3826b019e 0x223c46e88451416 0xf437a892b12b2 0x16dc00c80ab0872)) (q (w 0x256a01eca29019a 0x4c0ed8755056a 0x9c15f40138ee6 0x33e09c8c01065a) (w 0x64c0e587170025 0x5642db401382da 0x16dc05581450026 0xc6400c84390b0e))) (q (q (w 0xf40678aef0d1e 0x3c3a009c017019a 0x566577853b0326 0x8f40daccd50d49) (w 0x95c007804b1606 0x1a0c58441c795da 0x3f0c146828515ae 0x71c1b183670732)) (q (w 0xb8c1778aef03d2 0x161c06781591a1e 0x3f6a0e3c0ab0872 0x10e47df8b371bc6) (w 0x76e2db8d0f15da 0x3947e18f611fb9 0x5640e381db06ce 0x5c57680cf0026)))) (q (q (q (w 0x6421c85870b6e 0x562009c03d019a 0x4c0af8017019e 0x10e42c380cd007a) (w 0x3ebc68740138032 0x2bbc0678a5b0326 0x161c066803d0026 0x16dc00b80190872)) (q (w 0x1c004819a8027 0xf623780c68033 0x336008800f0335 0x134072ce1b0d45) (w 0x7e20acc2071906 0x45c2b9842500f6 0x9f414281b9037e 0x23406d80df007e))) (q (q (w 0x71e08b83ba82bf 0x14fc44a80291109 0xb5c0df80af0166 0x6e404781588167) (w 0x320c6f841db822a 0x44c69485711882 0x81e046838f040a 0xe340ac85710d81)) (q (w 0x4c03242bf8cda 0x320c20a83ba80cb 0x6fc2b681ba85ff 0x23c641816a8663) (w 0x44c00881bb0096 0x1fec37488fa8667 0x2cac44188f5121a 0x5aa19ec5830b6e))))) (q (q (q (q (w 0xec408b835d80a6 0xf465768c8305fe 0x10365768c831942 0x70a20ac1031435) (w 0x112414283df038e 0x3d0c4dd41c781be 0x47c341890912ea 0xeec08b866302ca)) (q (w 0x10ce641844b08d6 0x71c22dc4c50ae5 0x320c35286a30866 0x25c20e3c58315da) (w 0x24b44bc897307ee 0x14fc26788fb12d6 0x119c78e8eff086e 0x160c2db803d038e))) (q (q (w 0x119c2198f80807b 0x71e2c18aed05ae 0x11bc06d804d17b5 0x1bc19e803d038e) (w 0x66c6fe807500d2 0x5c0b68019082a 0x160c0328013048e 0xf4408b8f12807b)) (q (w 0x16845768c8305fe 0xb5431a41c7881a 0x13407142d58c72 0x45c14283bb08d6) (w 0x116c04681bb037e 0x160c5768c830d46 0x57c223843687a3 0x6ec0df8113051a)))) (q (q (q (w 0x1036233808d0b06 0x57c0578e8f03f1 0xfdc4d9415f8b06 0x24244dd8939132a) (w 0x1f242db8683135a 0xca41428af905e2 0x57c08981351dea 0xed4233840d084a)) (q (w 0x57e2c18aed07a2 0x2bb42e9822b1775 0x45c26281bc87a3 0x1a9435183d10776) (w 0x2bb40ac8c830726 0x2cc0fd839282b3 0xe4a059c2d7015e 0x4d477a8329061a))) (q (q (w 0x3a3c05941fb8226 0x76a059c58305ae 0x3d145dd822b061a 0x119c04781fb0166) (w 0xcf40af8159076a 0x91c00b8583007a 0xf60328aed0026 0x2ce2ae81170375)) (q (w 0x365a08bc11502c1 0xf60098247007a 0xfa45dd832502d1 0x1a94351866b0776) (w 0x32b20afcaed1906 0x382a0fdc38f0ae2 0xe3c0fd8bf302be 0x2eaa19ec20303fa)))))) (q (q (q (q (q (w 0x332c35286a307a2 0x382a1e8caed1906 0x10363528aaf0472 0xca45ed811f1989) (w 0x103427883fd05f2 0x640b68aed019a 0x66c03780751bfa 0x383a066c583082a)) (q (w 0x7921fec115071a 0x1034705800f0016 0x3f8220acaed155e 0x8e475e44338456) (w 0x55c194832d05f2 0x16840fb808b0376 0x15c457684150866 0xcb411b816082af))) (q (q (w 0x55c08981350022 0x15c41fe80cd082b 0x2bb419e83d1075e 0x55e199815688b7) (w 0xf441d78571019a 0x116c19e8aed057e 0x1ffc15a8d5c819b 0x6340c4888c8667)) (q (w 0xafc75985a102ae 0x158c19e83d10666 0xf4066858711ee 0x4c12385b7002e) (w 0x20201ec06515da 0x6240e581f90272 0x2b5a066c16d031a 0x2ac21c81c71016)))) (q (q (q (w 0x2fe406641578b6e 0x9145c141c78156 0x6fa199c5b706ce 0x55c0e385610122) (w 0x3620e3c3330b6e 0x7e4157803f1d1e 0x2340c68189019a 0x241c51589aa819b)) (q (w 0x14fc38a8ad914d2 0x47c2f781bf039a 0xa1474780c100e6 0x5a4157828904fa) (w 0x1341f080e301b6 0x1a942e182ff0776 0x2ac21c8aed1906 0x35b217fc08d0b6e))) (q (q (w 0xd9c1428fc30f92 0x2cc17f8561037e 0x16dc0558aed019a 0x45a059c1c7011a) (w 0x1684196800b004e 0x7a47ef40cd8272 0x6260c68189022f 0x45408981f70865)) (q (w 0xae414b8367037a 0x22c21a842f05aa 0x16dc0ab85610662 0x2bb405980cd0312) (w 0x23c2b0833082af 0x3340c4815702b2 0xcb2059caed0166 0x2bb420a4157846e))))) (q (q (q (q (w 0x56415f83fc82b3 0xcf41e880cd0312 0x161c059856315da 0x5c032803d0872) (w 0x23ea01ec013048e 0x2ce5fb8db70eee 0x2cc2c18cc7143d 0x215c41e40b38b6e)) (q (w 0x3362c18c2911f6 0x298c75581a10b21 0x1154122895b06ee 0x23dc3fd883d056a) (w 0xc6444188f511fe 0x87c70541599ae2 0x7f430a8c491962 0xe420c4caed0406))) (q (q (w 0x184c36186bd0626 0x6260c483d10abe 0x56460682af167a 0x56634785b7028a) (w 0xabc15b8189120d 0x2ac26984f512b6 0x23d447f88f7107a 0xc6434781451106)) (q (w 0x161c67585b702b2 0x19406780b3019a 0x91c2db8017007a 0x151401440138026) (w 0x4e00989c4807b 0x4c032c5851ae9 0x22340c5837a8167 0x1a8c11c80271bbe)))) (q (q (q (w 0x5a40b28aef1496 0x2cc09e832d0652 0x4c28a8585002e 0xc7c1908ef08167) (w 0xe8c38c89e2819b 0xd8a066c0ab019a 0x17d40b6844b0f22 0x1aac0e5859111ca)) (q (w 0x2a7438b8a63022a 0x1cc439a88eb02ca 0xa7432c8ad9023e 0x1a8c11282331de2) (w 0xdf422e80590452 0x21fc0a2836706f2 0x1102067c0ab019a 0x5ec258844f07ea))) (q (q (w 0x1abc2c885c10422 0x298c47381cb053a 0x27244f4877b153a 0x29e43ab87590eba) (w 0xd2c2a280cf0742 0x334471887f11be 0x33e2db80ab028a 0x5665578ce911d9)) (q (w 0x1454066818991e2 0x16dc28a8581019e 0x237c344896e819f 0x4c108c581038f) (w 0x262c4998d9a848b 0x12ac61e87be852f 0x1134227876d0616 0x2a743cf858f0b22)))))))) (q (q (q (q (w 0x151438889c9159e 0x72c0bf8f3e857f 0x2d7467f82bf039a 0x2ac4c888a9126e) (w 0xde415982b1056e 0x262c499830a85ff 0x113422786390bea 0x1e7c2c785910896)) (q (w 0xc7e38889c9153a 0x4b40bf88a1052d 0xc7c0e681cb0252 0xabc344868505fe) (w 0x4a61bc80ab0a8a 0x21fc4718ce9057d 0x964088412d91b2 0xfcc22588e90c76))) (q (q (w 0x1cd45378441087e 0x7c0108243053e 0x5b4681836303b6 0x342409681cd0396) (w 0x20ec47587f916ba 0x4a4471887f11b2 0xabc1b3837f06f2 0xacc15a82b1056e)) (q (w 0x30d456d41298156 0x1a2463b81cd0642 0x1f22096c6a70156 0xbec47681110cc6) (w 0x1643408a4b0d46 0x1fe4180839f11ce 0x4a4096887f11d6 0x145434f81450a8a)))) (w 0xad415882b7055e 0x332c76841298566 0x18ec6f185cf1352 0x96c69f0c72))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,67707741888593235783720991),(11,123156980572313),(12,119859250946183),(13,2535548817783202240660741470543901),(20,3579082731498989117471),(30,4612122917624860860447),(34,7969961806681882173575),(39,954875282531164297),(44,3691695670703217920504174458716184),(46,747805852612901954708832616486),(50,14429896782),(62,517249969260297448407461202620828797698114),(64,10589255339507685122062),(89,5050874644970568008951659756003359),(94,113261375783055),(95,1080994218401956011),(97,2031646),(98,76473745560069287322239144),(99,72845455256526777952116878),(102,2914878327861679611935),(103,22747016815632472629834095899376463346485938225183),(114,9187505488183344824501),(116,139104932995102),(120,52174511276858908223245567086349860904),(123,127242468005662085500534803),(124,75263565330329698854740121),(132,1032498818955813392054854328346),(136,75264229273503114548084790),(139,100615112966278),(148,1526526457885992660642282494297878106378553905897275777055),(150,5050916743697870435849903233007718),(152,8194885798074113179570465640120354),(170,2031680),(171,100616656568457),(172,1139547609419399222),(175,5132066185525405829031325292822681),(183,73450287285877996604506250),(196,1121515066685882422),(203,119859250954395),(204,119857237680263),(207,6899861494274374975636),(218,1135044011537268916),(227,14631223386),(240,282280554095039643588122443794),(241,194621209362531),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(249,1393959929388056814236432653625227009948254255),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,139101979648157),(259,5132066176155382100221117406011537),(260,12482723895),(262,2089335797133173826439968242941962),(264,14429896794),(265,10847144912192706764806),(267,792729753027223687),(270,100067236446375),(271,95668787273862),(272,100066833784966),(273,100067236438150),(277,1026919683100868776),(278,1621361843598065703),(280,106697001820953851120255023),(290,554652150144798870508522709023),(291,14362820694),(292,1982678),(294,777516413555760094553181634604),(295,123315045737123898500644930),(306,837765199746654346),(307,1053937981860438154),(308,8744810635517526139046),(313,942110),(315,842268248611438731),(336,1058470169796780186),(348,1080959577744613423),(349,16617053857906804223007045228454756369),(354,1135030265762496598),(362,8892393607400950956176),(363,594274089419844137426158207116),(364,131953275027600),(365,616559426170573550890861166671),(368,11289920813158069854226),(373,1099011913835520147),(378,950361788171845811),(379,1089971177462849682),(380,1089973376486105234),(386,193528878342224),(389,517249969341432039186687935647780430217282),(398,1094492919501873305),(411,626466575550026989830371754123),(412,136349642858551),(428,932341341542989959),(430,534850549461091679044518412422),(458,138551150198940),(459,4612208489316651499580),(462,136351656935452),(469,136355885326525),(470,14794739153262386675778),(482,1094498968963309715),(483,12027736550504451858438),(492,1053941280395296874),(493,125732122559049518329413640),(494,132506990485703),(496,16711819465),(506,2028466290842674116885172300431366),(507,2535581007247792759327058047754287),(508,12175328513094859710474),(509,12175328519691929477130),(514,11585037196439035723823),(516,1058470171944239243),(518,76473745542053789032677545),(524,616547338535794468622944296999),(527,1032515439619671655611617468447),(528,551315927461748181688784228849421621092383),(537,8412539555310954938514),(555,279805582076014257052965920785),(569,1026944424327389329),(571,1085492869623087313),(572,1067481219825541326),(574,1032515441575152628214060523546),(578,1080987069898670224),(579,8265100726655300206736),(580,1080987070167130256),(582,2332724719933924086383570313297926),(586,12470512451469814947858),(589,1121530463943147702),(608,76171514199765414210568364),(623,119861331779735),(638,1117015867252736089),(646,1026940026482163865),(653,1121521666642092236),(660,1135026959375114270),(666,15975704609030874193934),(667,66800641758581733673107611),(684,4421872330836653025046226767724572),(685,1139536064883155144),(690,94908609763942933796970522),(692,1139547611097038878),(693,1026944424931295389),(699,1135030266232520860),(719,133597307232307),(721,1917155),(722,1982691),(723,2842959),(731,1425454),(741,13282196222757367775272),(746,136355549880488),(747,131957033337000),(748,136355079848104),(751,1630361895557636173),(756,133054732099662),(760,9335174031210683580598),(769,2515288693821595332952751874785324),(770,13429788193594314203180),(779,75264524628591471362441389),(781,1135039063399416012),(782,1135039063399415980),(783,1080994218401956012),(784,76171219020335037466517712),(785,1135039063399170220),(787,109411771653779054783848495),(803,5132051339918259620950751416254652),(814,10589552563342484930620),(815,13724918087124272185396),(824,76473708765689468830515373),(826,1135041812513849524),(827,1135043461982617780),(838,129206173704365),(841,4612231007314788229180),(847,16711983320),(857,8458074324795364698291946002014234),(860,1139543210836074669),(867,14351864145614343323654),(868,1860046026913169450),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,1445717610041507888),(876,11179654694176389513230),(877,3547451),(878,309519165923766794971811274812),(881,16644177936),(883,3318025),(886,3318029),(887,3481873),(889,14499591230488700059682),(890,1491031),(892,1744450650320982378149293051691014),(894,3449113),(895,3547417),(902,3547421),(903,3023135),(907,3514655),(909,14647165183078376472610),(910,14794739135668052885538),(911,14499591248083033849922),(912,124523196739434889154707464),(913,3187015),(914,846779546028261515),(915,3186983),(919,1445681871819423758),(921,1134992872366907451),(923,3547439),(924,2434136767347830231678982132613144),(925,3568546667626254320790996353952239124727676952),(926,3219763),(932,8966176081197418266670),(933,3416379),(935,1878131345130750012),(936,2515266397298923014271456770277404),(937,3350845),(943,4169432579004432842800),(944,9298239962829606625341),(946,14942313105852063088706),(947,80273610948638),(948,80273610948710),(949,1089951383434608754),(950,15052993570294320398402),(951,1080944184179867760),(952,2069018727022511956627962493747206),(953,702641815480746012),(954,15033327712),(957,3383631),(958,623996742093032376757084848328),(959,3481935),(960,837755299443515453),(963,282280555275775397087943393298),(965,3449175),(966,1085492868750647441),(969,131957033336999),(971,3514715),(973,14020646961053199835196),(974,1053922586415644778),(978,34156139337732942140547119),(979,9187573052075306328274),(984,2434149150677748454006948261855266),(985,32342123337935601111613454),(986,3416427),(987,3481963),(992,2271899778577775247328590166507564),(994,95668787273865),(996,75264524628591469214933137),(997,1661890389269217327),(998,1139547061341249709),(999,133605830336563),(1002,297140974714950986839901093940),(1004,1441187618846343197),(1005,1085489020191482032),(1006,9298001285247925452954),(1008,109411771653769707727052827),(1010,1094478076094898330),(1011,9298140877039728304144),(1014,1121529911972389045),(1018,12282150951),(1019,111225787599529900205940815),(1029,1080977169931051089),(1035,684627416971264024),(1043,810742502202212376),(1069,133605831188693),(1070,1121529911972421813),(1079,12765628834750780792858),(1086,3579064711052628901902),(1088,819735405792378934),(1090,837749804301860922),(1092,80273610948672),(1094,927821796849270862),(1096,963869287847886934),(1098,981864992377716826),(1100,1008886590141939808),(1101,68915671624569631903293579),(1102,133605831123122),(1103,7822338331537795268742),(1105,2951834876848101343246),(1107,2914918868503522131982),(1109,1094477526070575272),(1111,9298244509318241714380),(1113,1292583126337929242),(1115,1135006073687965820),(1117,626472924476876542457211945160),(1118,8892393620597372199057),(1119,1585333595798102089),(1122,76473745650166568704188588),(1123,9003105606939157643476),(1124,1139547611231813809),(1125,128104850071694),(1126,8670987639222433071242),(1128,100617126535303),(1129,139104932790485),(1138,819754099772031030),(1165,16242180192),(1223,100617059377302),(1247,12322934001327489499206),(1248,16644964464),(1249,125359158403281),(1250,2031830),(1251,2031798),(1252,3383583),(1253,2629919),(1254,176473696845846),(1255,1117015863091576921),(1256,1445681871819456550),(1257,157784281153584),(1258,9150666047626010296409),(1259,1288079525166702614),(1260,10552654622728702066710),(1261,10201538584),(1262,16644833376),(1263,3547457),(1265,2398328957551734079502),(1266,103366643826715),(1267,1139536614840287388),(1268,3383599),(1271,1491065),(1272,3383611),(1273,2892091),(1274,71334297995510490581442641),(1275,2028448957264014187371642338213922),(1276,15033376864),(1277,1026940026280878283),(1278,15704465514),(1279,113261912465486),(1280,1026937277300465809),(1281,584376615431939793531317059724),(1282,3547423),(1283,1058448728514674830),(1284,103366643630123),(1286,100617059246215),(1289,1441214007528063023),(1290,1734183115005848895502),(1291,16644522042),(1294,12282380311),(1295,12482961466),(1298,1753209),(1299,1288079525166702606),(1300,16644751542),(1301,11142315338119512449038),(1302,91280762353385084899541006),(1303,1094477525801844870),(1304,14630723674),(1305,109962371203209),(1306,109413085282471),(1307,8892357580805304279174),(1308,1062978716488294539),(1309,1085496714558021771),(1310,166578092195854),(1311,623984045235470951836436512833),(1312,1288059732078305294),(1313,4611978784841981575194),(1314,725165861937872960),(1315,1139543212648366288),(1316,1771099121151404851214),(1317,136904768675993),(1318,1139547611231568050),(1319,1139543212648317130),(1320,2398346971950243561486),(1321,851266649557827642),(1322,3121505),(1323,1058470171004977293),(1324,1121530463808848073),(1326,1292601820317581404),(1327,2398346971400487747601),(1328,138552827887740),(1329,3514721),(1330,34155733486838174628380719),(1331,8855419025868774957083),(1332,3481903),(1333,2398346971951317434382),(1334,29319698112943135964520465),(1335,3514703),(1336,24181431311148993462222862),(1337,16644489246),(1338,157786428899408),(1339,3121473),(1340,3579082729848245289008),(1342,3383643),(1343,2892123),(1344,27808651491857247890653210),(1345,2580767),(1346,3121499),(1347,119861130215514),(1348,1134987379708313724),(1349,100953349646028680083324942),(1350,1414228693312036890),(1351,16980418780),(1353,136353267761230),(1354,792729753295634571),(1357,106393515834313753963986961),(1358,3416445),(1359,136905573982361),(1360,1121529912374952103),(1361,67707852753721205614714937),(1363,14315123807345938333762),(1364,16980418748),(1367,139104933011672),(1368,103366643826827),(1370,136903694655667),(1371,1058448728581857446),(1372,1062978718233223343),(1373,16644980800),(1374,16644489280),(1376,16241057856),(1379,133055941099616),(1380,16912449623),(1381,1139547611231699122),(1382,2892111),(1383,3416411),(1384,8929061886975671803965),(1385,2744607),(1386,2951834874649078087694),(1388,34155991763780352464134191),(1389,4612208486566060326968),(1390,116560246309013),(1391,8265123215508995563547),(1392,16309330130),(1393,842269899086741643),(1394,128105386942614),(1395,9150670557827808231592),(1396,16242098279),(1397,102265051201563),(1398,2040037),(1399,102816619372691),(1400,132505715417264),(1401,3481969),(1402,1914091971019407408),(1403,1135030266030686301),(1404,129206173802669),(1405,1135039063399211180),(1406,3383659),(1407,11585037196439035699226),(1409,6494024117452704669832),(1411,981884780365078567),(1413,9298244509318241452204),(1414,2398346977998832795674),(1416,309519165923789313520106602544),(1420,8633913992245169733770),(1421,1139543211641249949),(1422,1085492868750647503),(1423,927810247950049339),(1424,4549806655356813774617112663118893514687528970),(1425,129207784136843),(1426,129207784038539),(1428,1139543212648317098),(1430,1139544862318485724),(1431,1360165705768886314),(1432,103915594293390),(1433,932341341543014539),(1436,3579078226246335963158),(1437,1044949474571321408),(1439,837769598330101899),(1440,14020088508102268911676),(1441,13577366650333239574576),(1442,1135011022027169948),(1443,1026942225639629000),(1444,9150670557827808493768),(1445,940931152814725640233459130428),(1446,1090000867967975594),(1447,16711876713),(1448,1094477526070509718),(1450,1094477526070542490),(1451,139104060383445),(1453,1099011914909311159),(1454,123617277192009961460531234),(1455,1121530462063894697),(1456,119858982232154),(1457,8154384215269987958920),(1458,1589803657770450970),(1459,157786428899416),(1460,9298262516566905512115),(1461,1288077324264357913),(1462,1094498968359362743),(1463,100617461874835),(1464,2842911),(1466,1103497919666249878),(1467,1292566082363932698),(1468,26296350451642499535708185),(1469,139104597278893),(1470,1441220604597829661),(1471,4612172457219889520669),(1472,13356005721448725102666),(1473,9664389136),(1474,9297978704020017471542),(1475,3394610777814538117142),(1476,104576031414278396255133725),(1477,1288112512663248927),(1478,9335174031210616398039),(1479,134702725243050),(1480,157786428866640),(1481,3579064711049407315982),(1482,3579064710499651502097),(1483,1288061931101593622),(1484,515043509127709532471063355532),(1485,104576695564622343550132250),(1486,190771777732696),(1487,3579082731499056414746),(1488,1585329197751697487),(1489,3579064711049407315990),(1490,136905506873557),(1491,13577312604388730871887),(1492,8966176068551893532811),(1495,97318457368710),(1496,8929061901823508865193),(1497,4169432588352093806640),(1498,228704928890968),(1499,65289927305010855409795206),(1501,100617260744872),(1502,309517351944682982885281710094),(1503,15033172055),(1504,4612172457769041354808),(1507,9187577559523492823249),(1508,12765561280205473407007),(1509,8966176068551625236614),(1511,4612122915974116999197),(1512,76473561110659443088392348),(1513,309519165923820841466545766479),(1514,11843931153757664575536),(1515,1360178899841269774),(1516,111225344855148633803726895),(1518,4169450606599229603919),(1519,8707921672962785788108),(1520,190771777732688),(1521,111611974123661),(1522,14161469587),(1523,1121529913046130869),(1524,9298276025712023183453),(1525,1139547611231781084),(1526,133603213631638),(1527,9298276039463033012434),(1528,1085497266327126161),(1529,1139547611231387805),(1530,3579082724901046706193),(1533,851278747542053002),(1534,1288072926217846801),(1536,12282380423),(1538,1085496716772614289),(1539,64684283546847403920375894),(1540,1032515441575152628765896966170),(1541,134156726722611),(1543,2951834876848101343249),(1544,4169319985712931749905),(1545,12282150963),(1546,100617260769449),(1547,12214992912),(1548,37782510941183410327478320),(1550,29319698144468883715907598),(1552,14630469719),(1553,7464753749122787689680940827271182),(1554,9298240006267967611082),(1555,792729753094414482),(1557,76473450479738995181469900),(1559,136354073067610),(1560,157240564899862),(1561,76171514204273411884474535),(1562,16711876725),(1563,12765709898993713274909),(1564,1139543212648267957),(1565,10469695516),(1567,1932097572630626384),(1568,1139536064882999453),(1569,1878069771875745884),(1570,14020088509751939129436),(1572,132506990485680),(1573,1139544311555875029),(1574,1139544311555612853),(1575,1504253408134668358),(1577,209463475404888),(1578,4612208489316651565116),(1579,14362787926),(1580,65289816484907333759189128),(1582,10551947481162623344671),(1583,76171477324280667164786862),(1584,138555109589116),(1585,3579082725447916797974),(1586,1139543212648243401),(1587,846779546028187787),(1588,1058449279075721355),(1589,1139539910891774106),(1590,133603213631654),(1591,2434178864865468816020628893401122),(1593,55311713847557664968933407),(1594,2150183021712667094620374800023562),(1596,1139544860908757149),(1597,8265136760399987286172),(1598,16712106073),(1599,16617195810009183558124995084640542726),(1600,1121521666105204940),(1601,1121521666105114777),(1602,75264524660127665212891353),(1603,1139539913106604205),(1604,9335119983616638746824),(1605,1441220604597854264),(1606,1441220604597854256),(1607,139104932921525),(1608,1139539913106481325),(1611,136903694917813),(1612,842273747780214938),(1613,1135041812513849533),(1614,1139539913106366621),(1615,1139547610493419733),(1616,136905372663977),(1617,7969754636150751019153),(1618,76171514204273411079438536),(1619,1099011915446427863),(1620,1058458625931436205),(1621,123616834470152191827386402),(1623,1558361475654434842),(1624,76473745663678469782593736),(1626,136905506881717),(1627,132506990280785),(1629,100617126535334),(1630,1121529913046393045),(1631,9335137998015148269772),(1632,1094477525197996179),(1633,1089990971155439762),(1636,8965964399367460831366),(1637,139104932790453),(1638,1139547609687883957),(1639,75264044968212307621019794),(1640,1139544861915709645),(1641,12550824023),(1643,4169432588351825379376),(1644,1085496716369977517),(1645,12765561280206010277917),(1646,116009685147786),(1647,124807120543915),(1648,846779546028163211),(1649,106397794988025603334725646),(1650,4612122915974116933661),(1651,1116992773347090489),(1652,12214755382),(1654,1058448728716075162),(1655,37782510941179012280967216),(1656,14020088505352482938909),(1657,76473745654666869729501338),(1658,4464548965583463874585),(1659,123314123386407213708361757),(1661,123615100291544634567647238),(1662,14020966716625669070901),(1663,117269494144196338226946082),(1664,6977446036167375821851960610578439),(1665,122407096840658888262115334),(1666,1825580289944514897476308764278790),(1667,1441187618846318617),(1668,122105197422654854925770786),(1669,133605831155925),(1672,13355929156955920621615),(1673,71031845175179849388621963),(1674,1058449279075868826),(1675,1085463729074946190),(1676,981904030141407378),(1677,819751350858530950),(1678,1139544860908757171),(1680,1139547611030003880),(1681,3579082731499056414794),(1682,8670987648019868237962),(1683,3579064711052628934670),(1684,8117414157133615882380),(1685,70427603630808318149271692),(1686,128105319817359),(1687,1121529913046163637),(1688,32342160285471891861512206),(1689,136905574195369),(1690,544755278406032920444406988938),(1691,1288079523287638030),(1692,175934544551984),(1694,968374537145409671),(1695,1135011021960126620),(1696,98416425255046),(1697,8966135548799832473746),(1698,16616688737389691836617105506075492358),(1699,788210208669253766),(1700,1085495065357689003),(1701,73146875099734884410867846),(1702,136904768397491),(1704,13577312602189237706800),(1705,76171182131347188388020378),(1706,73146875099734884410867855),(1707,6973162020229423120398),(1708,11806479192865622056977),(1711,129207784546474),(1714,8707912655866718191784),(1715,9335174022962265628825),(1716,712768),(1717,1753152),(1719,16107880560),(1720,113259361722383),(1721,1491008),(1722,13825917006),(1723,15033876576),(1724,13577312602188029632529),(1725,16107618416),(1727,4169401058206027431950),(1728,712734),(1729,1753118),(1731,1753270),(1732,1585335794821431325),(1733,19647110851798349423779854),(1734,1085496717980573866),(1736,1490974),(1737,16912924796),(1738,12322934001327489499150),(1739,13825138766),(1740,14362984526),(1742,111228775972070390909116463),(1743,113253993013263),(1744,1089970077414260850),(1745,837768498281513018),(1746,1562793056464879630),(1747,8412526042313250930856),(1748,846779546095444138),(1749,98967590600734),(1750,98967590600768),(1751,8892118868581959295122),(1752,824256600088977543),(1753,102816283992218),(1754,6862977020473640075402),(1756,9150287705671201398812),(1757,9150566928848098377817),(1758,8264979100320718872634),(1759,1860030631871332366),(1760,1139543212648366256),(1761,12322906976431257542726),(1762,12322906976431257542670),(1763,136905574187175),(1764,2434136757675242934504849286643736),(1765,1139547611231781052),(1766,435806883542358030672054009992),(1767,9335151511563211866284),(1768,71032730812578761746538634),(1769,1058470170803527855),(1770,1053911039865626654),(1771,103916131229862),(1772,9335115476167445512380),(1773,9298280541963685331113),(1774,1085496717980590253),(1775,134702188167317),(1776,9298276039463032750258),(1777,130304678666394),(1778,9187577550176570228888),(1779,130303873360038),(1780,119311441518758),(1781,70729023428980979902275750),(1782,1085466478122246174),(1783,16443531443),(1786,1982494),(1787,32342344752912628957028366),(1788,9335151509912937783469),(1790,981896331680506002),(1791,9298212923638247186507),(1792,134704335896755),(1793,134702456807590),(1795,133606367969458),(1796,96768768655499),(1797,1089973376687440038),(1798,15828256725347812728861),(1799,626464157735231702525732356240),(1801,14362820666),(1802,1121522216330772632),(1803,6936818041062713122950),(1804,918845935957803149),(1806,4612208486566060294173),(1807,1585329197751664719),(1808,1008925627905581208),(1810,18112759891526742782501747786997104674),(1811,199567870754904),(1812,9298086833846011830353),(1813,37782916841612276182507549),(1814,981899631557959818),(1815,8671001163217602461900),(1816,1058471821681836238),(1817,129207985979598),(1818,73146875086226835918618791),(1819,16175112368),(1820,601694174053664785228046057536),(1821,1121530463741468822),(1822,792729752087707787),(1823,8707921672960638042284),(1824,1103480874954039442),(1825,824254950284607626),(1826,8265069165717538734161),(1827,9187528012779088347305),(1828,1121523862846480534),(1829,16643981427),(1830,9298240006267967209642),(1831,564555066033151200969620537478),(1832,9150611980242568675448),(1833,1116991675178483832),(1834,13355924648408021327914),(1835,981870491076845706),(1836,1058442681200779430),(1837,1049431082355728518),(1838,1067447680156934282),(1839,846779546229465235),(1840,118209782366361),(1842,1139541010403442861),(1843,1094477526070599854),(1844,846779546095444141),(1845,124806650757288),(1846,8412557571359201657000),(1847,68915413320611904489603206),(1848,8043694750228364476572),(1849,1058449279075877039),(1851,1012654900665982928595003260938),(1853,1085463728873414798),(1854,68915671624569631903293594),(1855,1094478076094898346),(1856,109413689245831),(1857,133603213631623),(1858,8412557571358731862166),(1859,8412557571358731853959),(1860,18777373889419200718953653516160606242),(1861,1121528812326428817),(1863,12282093703),(1864,75263934283242612441890950),(1865,9187491977930661314694),(1866,9298262511619103187123),(1867,842270998598623371),(1868,851276548451647627),(1869,100617260589203),(1870,1657454962584387632),(1871,8670987630975357599883),(1872,9298240006267967250602),(1874,118209782366355),(1876,1288077326948753422),(1878,846779546028318867),(1879,1026919682631098536),(1880,14429143118),(1881,927840490828922958),(1884,981870484633411611),(1885,10552519480646496935950),(1886,139104933011688),(1887,8265123242997524987979),(1888,32342160285471893740576790),(1889,16241279031),(1890,1008905284121591904),(1891,544755279439118145865691332752),(1892,85768014356507),(1893,6862891406993494630427),(1894,827014676003959742973000204302),(1896,1026919682631073894),(1897,98967590600806),(1898,56220659070828900197466159),(1899,32342123247851515010080785),(1901,1085495067438088337),(1902,34155733486838173420216342),(1903,12322780866295170981919),(1906,1441214007528095791),(1907,1441187618913443865),(1908,133050705985670),(1909,1135039063398908045),(1910,968367938397724810),(1911,134702725259445),(1912,2914801762269296582678),(1913,10588994098295986184221),(1917,100953939423923432374001678),(1918,1099011913835569335),(1919,8744693534779314937998),(1921,1982551),(1922,1441218405574606873),(1923,15237519564973598654478),(1924,100616455266439),(1928,157240296464410),(1930,1058442681200525451),(1931,12987070839973862924305),(1932,932341891634380939),(1934,1058458625931321514),(1935,117570471193471488694116358),(1937,7600761188634916823101),(1938,136905574064281),(1939,8892393618398617657520),(1941,1085496717511073962),(1942,14020088509750865256508),(1943,8966135553199758000274),(1944,100067437764742),(1946,104576031414278396255363103),(1947,1855545175393927247),(1950,18136064199188363872485390),(1953,37782510941179011878084630),(1954,1121528812259319953),(1957,76473450448192904250106013),(1958,132504641470601),(1961,131957033476264),(1962,788225053955334286),(1964,9335174031210750632114),(1965,6715407572583371309199),(1967,76171514199763211429159057),(1968,76473745654666868521377937),(1969,11584825526706189361181),(1970,1139547611231649980),(1971,96725650417215588662698010),(1972,23878683284360877517914143),(1973,8892357585753643548848),(1975,76473745672688417816322255),(1976,1139543212648169648),(1977,1292559484488859662),(1978,8458542304514273450104985848602655),(1979,842269349196734606),(1981,794830952076878642830650073119),(1982,1085497266528444561),(1983,14955417426364607916704153666395979791),(1987,792729753094332555),(1988,1288072927291629590),(1989,10551929466763308425241),(1991,824254950418817166),(1995,76473745663672971553325268),(1998,846779546565230738),(1999,8892357563211104788625),(2010,136128068075627420567365118791552516448262),(2012,8855446014478036377647),(2013,4612231007314788229149),(2016,1121528814205477009),(2018,8707921674059747000488),(2020,2914878330610391531537),(2027,1085481872895901865),(2031,824256598142697606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084276 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc4d08f711351 0x2b3c2c8852d0896 0x76e4e4879f0e22 0x292c4d485cf0189) (w 0x112c0b6812c818b 0x31429f859103b6 0x1e7c28a86891346 0x62628a81891392)) (q (w 0x4b4062844b0609 0xa7c39a8a631346 0x14542db86890646 0x3b42062c3630486) (w 0xbdc34082071ec2 0x332c351866111da 0x23c447587f91076 0x47c0b68361018a))) (q (q (w 0x6240e681cb1a6e 0x16dc05585150d3e 0x26a455789a4818b 0x442096c6890d0a) (w 0xc4c09688f10712 0x31428a8a4b0d46 0xadc15782450252 0x4c05980cf056a)) (q (w 0x1f12059c5b7002e 0xcb452581690472 0x2cc067c13d018b 0x2ce00980170a2a) (w 0x392c4dc4129938e 0x1be20c4c31d025b 0x6240944207803e 0x2522059c0b30026)))) (q (q (q (w 0x6262c281298cf6 0x2ca122c58116c1 0x5ec103429793de 0x27a40e5829d02fe) (w 0xe8452887571392 0x19e433d89a4840f 0xa7a17bc31d057f 0xa5a0eec1df03ba)) (q (w 0x2ce00980b305ee 0x25dc28a80cf0421 0x1d5c7b340cf8b02 0xa5e38889c90e96) (w 0x1a24481836f1351 0xbdc5c288d485ef 0x14fc0ed89a285ef 0x31744d286a71eca))) (q (q (w 0xabc15b89030302 0x16dc06686890d0a 0xbdc0ac82f706ce 0x2cc06780650a2a) (w 0x5664e380170026 0x240c0c0829718b9 0x1620edc5b70d12 0x1d5c1a7839f05fa)) (q (w 0xacc38889c90e96 0x81c0c08c5d0562 0x2ac43f88d911aa 0x13340a2815903b6) (w 0x4c05980cf00ca 0x372a02cc5b7002e 0x3120acc60f071e 0x3982062c13d0a2a))))) (q (q (q (q (w 0x4540b241db85ce 0x4564cd8ca31ca2 0x144c30984751691 0x26f47a581150a1a) (w 0xd9c1b6836f10aa 0x203c39d899b027a 0xac415a82b3136a 0x1d2c3ab82af056e)) (q (w 0x2ac38889c90102 0x242c4a8818118ba 0x16418c813d018a 0x16dc00b8145019e) (w 0x16605980130b0a 0x2352067c58513fd 0x108409841158cfe 0x19fc471887f11b2))) (q (q (w 0x272456787570f3e 0x31741b583690e22 0x33e12280cf022a 0xe7c21082fd1a11) (w 0x2b3c3ab879f069e 0x317438889c90e96 0x236446a82070302 0x2ac33f88e310fe)) (q (w 0x133412280cf13fe 0x33e2db81450b0a 0x240a08ac5811461 0x108468441318cf6) (w 0x27243cf8711159e 0xe9c453420798ba 0x7741034245874a 0x29a433d898b048a)))) (q (q (q (w 0x2ac62e87150102 0x4c40c083690312 0x1640678115027a 0x2062db80130166) (w 0x3174388874b0ac9 0x20409881810312 0x16406785b7022a 0x255a009c0130166)) (q (w 0x1ab202cc013177e 0x4c6bb4081860e 0x33e74a86a28167 0x3e43518e951cc1) (w 0x3144ee40f98a2a 0x4c02c80170166 0x1b3438181828027 0xbbc43b405981e6))) (q (q (w 0x2bbc43386831f3a 0x2ce6c38e130026 0x3ce296848d0a55 0x1a8c0b28ddf1cc1) (w 0x3e609e851501f2 0x8dc0af81fb1b55 0x39840b4832d1bbe 0x145466586a302ca)) (q (w 0x3e40614115827a 0x45608a80c28263 0x2cc4308d910262 0x2fc2059c0170026) (w 0x15144d441318c12 0x252c2fb894c82bf 0x3840338e5c8307 0x36420c4c63901c6)))))) (q (q (q (q (q (w 0x1a4c43c41dd8026 0xd9c07c887b0a52 0xbbc12440f98b02 0x3e607c8d8283f7) (w 0x5c07c81151b05 0x21840ee80b30026 0x2bb47af40b38026 0x2c008876e81f3)) (q (w 0x8dc3e24115801e 0x26c42a2897083bb 0xe4c14581ba840f 0x17b413f8e3e852f) (w 0x193c17a865085ef 0xbfe3308dc685eb 0xd1c0098d81048d 0x31406140b38166))) (q (q (w 0x4c00b80b31b22 0x2cc009886a8167 0x2ce0ab81688027 0x1ff20abc28d0bd9) (w 0x112c22a863905a2 0xc160098d728603 0xc1e48985811229 0x248a18ec67b1249)) (q (w 0x1a8218fc91d0d02 0x31448943218c92 0xc1400980170d0e 0x4e009891d063a) (w 0xc0200bc547107d 0x31622989210c2a 0x7a2182c5471711 0x2a14355431d85e2)))) (q (q (q (w 0xcc613e8eae8647 0x1a146744333847a 0xcf476188ec867b 0xfcc0ba8c108697) (w 0x151c53a8d3686f7 0xe961158f2e86fb 0xf4618683130ca1 0xff64868a2710f5)) (q (w 0x398220ac0110865 0x2182210c13d18b2 0x3b72219c8f70156 0x259c422893f0aae) (w 0x116e08f813d12c2 0x25ba22ec6811341 0x116c433445f8b02 0x1d3c31c445b827a))) (q (q (w 0x34947188eae88cf 0x4d40f2446b9cd6 0x123619483271802 0x128e1b08ab10329) (w 0x12ce40c86891051 0xe92267c5851ad5 0x22521d2c0111cd6 0x134e008800f0016)) (q (w 0x2e4208ac9930229 0x141c4a844f388a6 0x25b426944f5903e 0x13de283890a89a7) (w 0x115440785070fdd 0x140e2c7859109ea 0xfcc4798c6b123d 0x5b42c08915144e))))) (q (q (q (q (w 0x3e2c0e5843d1226 0x1ea43cf8a050ef6 0x1546340891c8a27 0x155622584531675) (w 0x23ca2aec5811225 0x198418f455f944e 0x14fc28386c1124a 0xe3c28985910b26)) (q (w 0x367c40e8911018a 0xa4c00984cf10c6 0x157c48a45618b12 0x244c0b685811932) (w 0x2aea2afcf8b0396 0x14fc360866d0cd2 0x332c49245638b1e 0x158c2b2c4f10a0e))) (q (q (w 0xe342af89c90f3e 0x218c6cf881d1222 0x16241498013099e 0x23cc5298a088adb) (w 0x24541058a27053e 0x47c0b68581065a 0x3e2c0e681cb1226 0x5522bcc737140a)) (q (w 0x1ff416985550b9e 0x164c22984551242 0x2abc18f45a19222 0x16842788507124a) (w 0x15b46d685790f52 0x207448886a70ac2 0x4c26788631b3e 0x15722b0c5890526)))) (q (q (q (w 0x15762c9891509f2 0x2074062837d0a26 0x3162c482930026 0xc1e7c58d37060d) (w 0x23cc48f817315fd 0xd9c1c289211872 0x163c2b184530a7e 0x1e7c388874b0b26)) (q (w 0x158441f83071392 0xa4c009881d1b3e 0x133c43189110b12 0xa4c009881d0aca) (w 0x8fc0c445138b12 0x24843fe82d30aaa 0x626225845308aa 0x36b40c4837d0ab9))) (q (q (w 0xc1c4e4879f0a26 0x158441f81d5018a 0x218c488881d1b3e 0x16241498013099e) (w 0x20cc28389bc818b 0xc1e27b881a8313 0x162427e85811b75 0x13de0938b96899f)) (q (w 0x144e4d88c05136d 0x164c2c785451c51 0x140c2a281888aab 0x20cc27c89668abb) (w 0x15562ae85548ac3 0x53a2aec0ab1a6d 0x114c4ea414f8076 0x16442b2c4f50ac7))))))) (q (q (q (q (q (q (w 0x25522b6c5890b1e 0x2b244b345799842 0x180627c88288b43 0x18a64a981830d61) (w 0x196e2c08d690589 0x1e7c2c78545122a 0x24446cf855f1392 0x3144318927103a)) (q (w 0x19ce2c482930026 0x6042a28b6716d5 0x160c2c28915058a 0x23cc40e89270ce6) (w 0xa4c00980c510c6 0xc445dd42c58b12 0x13c428389250d46 0xa4c009881d058a))) (q (q (w 0x1c4478842c58b12 0xb740b981090652 0xb1441f85570036 0x24644878887124e) (w 0x19ce062886311e6 0x244a32dc5890cb5 0x31745b589110b0a 0x15142c787a9140a)) (q (w 0x249c32d89150302 0x4c43188f3103a 0x1ff232dc5890526 0x112c22a8921180a) (w 0x21bc2c88ba1123e 0x1c444e48acf0f3e 0x24440c0854518ba 0x244c2c08585122a)))) (q (q (q (w 0x23cc40e865b09f2 0xa4c0098863124e 0xe54339465b8b12 0x31432d8dad058a) (w 0x20fc0c78c98858b 0x196e2a28557122a 0x244427c8b671f15 0x20742c085831226)) (q (w 0x1624149801310c6 0x28146188c988ce7 0x163c59c87a9107e 0x20fa33fc4f9024e) (w 0x24922afc55f1a6e 0x163c27885070d46 0x367c2af89c90f3e 0x19fc48985851222))) (q (q (w 0x3bbc32d8673122a 0x314431881d124e 0x157e2c482930026 0x63c4898cd306c1) (w 0x245441f8581070e 0x196e49385450aae 0xe1c1b0816d16d5 0x1ea441f82ef140a)) (q (w 0x49c2c78b391582 0x84a33fc91509f2 0xa6c14f8681044e 0x1ca417782431246) (w 0x1b2c1c3836106c6 0x48c41f816d02fe 0x73469b81cb01d6 0x163c3d48737140a))))) (q (q (q (q (w 0x245448788870632 0x1624009881d0cb6 0x21ba113c0c50526 0x1a6e0e5868596e2) (w 0x30146f1891f02da 0x115449087fd0602 0xc062c88ba10896 0xfd43b6844d0879)) (q (w 0x3ac091817f0da6 0x28143bd81cd0396 0x141418087a90f3e 0x24446cf82270a02) (w 0x245433f89130b0a 0x157c6d6865b0ce6 0xa4c009881d10c6 0x246448788870b12))) (q (q (w 0x46a113c2c5018a 0xb160dc81bf098e 0x248449280f90ff9 0x16445d0850708aa) (w 0x31744e4879f0b1e 0x161448a89110a8a 0x218c6b489130b02 0x1624009881d124e)) (q (w 0x23cc149822703fa 0xbbc18f40f9818a 0x28140e6811f0652 0x24542a2858f0f52) (w 0x47c76e4301924e 0x8e42e7832d1242 0x13c428389250d4a 0x24446cf85450602)))) (q (q (q (w 0x244c2c08585122a 0x207449388631ad2 0x16241498013018a 0x2b2a062c0f9044e) (w 0x174c29040f98456 0x89e75e8aaf1a16 0x1f9c4bc8dbb1535 0x25e2180c5030aaa)) (q (w 0x6044bc431f87fa 0x10ac2b943fd921a 0x4fc0a081ea898f 0x253c22a880c8aab) (w 0x26f400d88548abf 0x242c49d88b11332 0x19ce0558d7e8cb7 0x19fe486824b1361))) (q (q (w 0x268a096c2bf0259 0x1b364d986cb8d02 0x1b864a48681129d 0x1b963cf84551b7d) (w 0x39ba22ec45d1359 0x2502374c00f0016 0x72405584330302 0x36f447d46eb839a)) (q (w 0x1bde0ba88fa8de3 0x4d45b746f9907a 0x2eec71a8e0a8e03 0x2e5c4eb88468e07) (w 0x1c2e51e829a8e13 0x263238cc263022d 0x1a1c4af47298cf6 0x2d044b9473b9342)))))) (q (q (q (q (q (w 0x213434388448e87 0x206c27c88f88e8b 0x204c27c88448e9f 0x186c2168efe8eab) (w 0x19ec4bb461b8c3a 0x189c421461d92de 0x152313c847109e 0x1d8e06c80df07ca)) (q (w 0x3baa3bbc23f1cb5 0xa4c15c4791851e 0x9de0c582768573 0x2b9a3dec0ff1cbd) (w 0x16a43d847bf9c6e 0x19c610186708b53 0x180a3d8c5ab0f81 0x81467946038b56))) (q (q (w 0x156649685588f83 0x1f2230bc2050c2d 0x14dc1b147c5840a 0x1f265768c328a6f) (w 0x1032260ce370981 0x38dc7b5440d83fe 0x1f1616887c48fa7 0x121a3efc4550879)) (q (w 0xa0c75744878762 0x1fc62fb89808fdf 0x7a21e1c3c312dd 0x3d3402941e985da) (w 0x213427b887080a7 0x20064ae89031052 0x309a407c67b1351 0x171c4fb4813820a)))) (q (q (q (w 0x36e442445c98b92 0x20de32d89869033 0x336a41cc2550551 0x27c453e834f1816) (w 0x212e0ff8bb09083 0x3d8a427c1090e21 0x28145c5485786ea 0x1fec04e8d36910f)) (q (w 0x21ca445c8fb107a 0x30545dd488f945a 0x23066f582a69173 0x151c5d08a7f10dd) (w 0x60460848dd82ee 0x222e445886091c7 0x317247cc2ed1d49 0x85470449319506))) (q (q (w 0x24f61788ea4926f 0x39324a3c0ad1e29 0x634162495983ce 0x1d8a0c6c1f90112) (w 0x7524adc2a90502 0x259607080dd0106 0x25b607081b301b9 0x26362a28c531e59)) (q (w 0x27561b18389066d 0xcde4ea8257066d 0xd941b082431aad 0xd8417681e693ab) (w 0x4f460349e186c6 0x27464e883a093d7 0x1ea434b89df1425 0x27b615b859319ae))))) (q (q (q (q (w 0x1a5434c87cb0c5d 0x7440b04695856e 0x98420446998226 0xe8c34b862e8813) (w 0x1f2e24b86528d2f 0xe7a00bc0171229 0xda42e440818102 0x2bcc1d0862f06d6)) (q (w 0xdae4e487570e2a 0x7022d3c5a71b85 0xb2426945c98992 0x90c2fa85e293df) (w 0x27fe0568e7a93ef 0x1a4a504c1d90379 0x283e2a28a0b86de 0xa9a49bc2cd126d))) (q (q (w 0x2782508c2cd042a 0x2f946a549e199c2 0x286e1888d1c9433 0x282c4d44a2185f2) (w 0x282e50b867b123a 0x13e2e8804f07d5 0x25ba511c1d91d8d 0x28b633d8a0b02be)) (q (w 0x28f608181050cad 0x294e439886f10c9 0xeea52dc85b0ae5 0xfb44534a7b896e) (w 0xa7412185c10bde 0xd3a453c0ab0536 0x20f2548c74d1826 0x9741b24a9786fe)))) (q (q (q (w 0x199e33387ca9533 0x195a3e5c11b0381 0x2a961788a9b893a 0x1df645785b10ef9) (w 0x16c62d885b30c69 0x1cba1efc3df0795 0x18aa397ca13056e 0x215c47b48af856e)) (q (w 0x1b22555c8651086 0x17dc62146c98486 0x7ac0fc8958955b 0xfac11d805092b3) (w 0xdfc5a040518c76 0x1fe46bc88ea9563 0x2ac44b347f991b6 0x2ac6422895f12c2))) (q (q (w 0x21ba559c25d1a35 0xce446b45a78b4e 0x254c43789788673 0x82446a4abb9362) (w 0x1d0e3a18970957f 0x2a745678abb0a56 0x2b0e13486389583 0x16b43c4822f0e39)) (q (w 0x12546468cfd04da 0x12561cf86af095a 0x27244b88c5d1295 0xe8452187570496) (w 0x249c2fb8e2a8e3b 0x20fc48a891f1222 0x3d424a47899242 0x290e0c0852a81eb)))))))) (q (q (q (q (q (q (q (w 0x285a094c12912a1 0x159c23b86210b9a 0x131a2b3c9010ad6 0x3b5c3ff44c7890e) (w 0x2b16432894b1282 0x23a647486891341 0x2d022d3c1810b4d 0x21ac1b78bc9150a)) (q (w 0x260c4b489811d7e 0x1e5c5484ad7922e 0xfcc7648a8095cf 0x5dc1ba8a8095df) (w 0x114c5884aff87e6 0x31ba580cc191242 0x22a44c884ad0bfa 0x2d0479686b1045e))) (q (q (w 0x2c161b78cfd1916 0x24845a085f70fc1 0xfcc2938b01160a 0x29f43d489df10de) (w 0x1e8454e879f15fa 0xdbc3a147e18b1e 0x30fc3f44743922a 0x1d0e4b9874308a6)) (q (w 0x1f845e48a0f10c5 0x163c3cf8a7d07e6 0xd4407784949603 0x6044eb8a4306de) (w 0x2c0443988a5123e 0x281436d8a7d153a 0x1ea43cf87a113be 0x21d2077c7430b1e)))) (q (q (q (w 0x26ba24ac9731e6a 0x92c57f474393fa 0x92c1b78fc893fb 0x2c064b889151006) (w 0x1fca577c24b15dd 0xdbc5408fc90302 0x2f22582c24b07e6 0x2c144318a2716e2)) (q (w 0xad438e4b0587e6 0x247c404818106de 0x2c046b88b0510e6 0x3b9c09289cc8e3b) (w 0x27362d78e2e9013 0x3022580c68911bd 0x283c0f94b05951a 0xebc1d885729613))) (q (q (w 0x2c461258fc8961f 0x167c2934b139006 0xfcc12584050bca 0x167e57e8a7d13e2) (w 0x167c4c089351611 0x1d6454e86af0b5a 0xdbc31f8c8d0eae 0x28437285908b3f)) (q (w 0x1a244d440a188aa 0x1ffc15a8ac48bcb 0x1d62372c71d1222 0x32346d58ec5083e) (w 0xabc11e82c9196a 0x15cc21886391692 0x188458785a310b6 0x1b942db84c70b62))))) (q (q (q (q (w 0x1a145fe46e58a7e 0x218c48f87fd0302 0x1a1629f86e51222 0x1e844ef8a9d1695) (w 0xdbc22a85910f52 0x3ac44b489151006 0x14fc26386850dcb 0x283c43c46858afa)) (q (w 0x167c759471d90d6 0xb3c1688cb50b6e 0x18e45a482af05a6 0x15cc1db842b0862) (w 0x189429f85a310b6 0x167e342857d161e 0x16dc49ac24b1ed1 0x10c431c82af059e))) (q (q (w 0x168c42d85730856 0x167c43489711282 0x167e342857d06de 0x17d435586910615) (w 0x113422782cf0c72 0x16442c785b70896 0x28143cf87e318ba 0x604437879914fa)) (q (w 0x243c48b8863123e 0x167c48c89151222 0x1a142be863f0a7e 0x2c417881e68617) (w 0xabc23387a08b3f 0x1fcc22a8cef0b22 0x119e1b7886b10ca 0x131436d8a8d0ca5)))) (q (q (q (w 0x1ac42b987eb0972 0x1a1629f85f50862 0x1d5c3ac89f11609 0x18e41578c8d0d23) (w 0x131c23381810d0a 0x1a8a233c36f0a7e 0x283e2b98919898a 0x36aa546c2cf0262)) (q (w 0x18ec31c85cf0c16 0x2c162158a0e958b 0x1c7465a8ded158a 0x272462e471d88ce) (w 0xb3c64685b70eae 0x24c41a74ac5855e 0x194c65d82dd0b6e 0x8e42b984b9098a))) (q (q (w 0x18e431b87bf0856 0x15f409489c7158a 0x7ca498c18106de 0x16dc4a189451252) (w 0x189415782cf158a 0x7cc582863883e7 0x60434289310d1e 0xc2c31f84670e3a)) (q (w 0x2ff20f9c36f0afa 0x16da233c45514ea 0x249446b8a8d018a 0x119c3fe867b0d12) (w 0x247448b89110a7e 0x218c0c0857d0616 0x131c37241f383e6 0xc2e0f9857d0a7e)))))) (q (q (q (q (q (w 0x131e16982d109a5 0x283c342c42b0fb5 0x25dc1858cb5098e 0x25a448a836f0d26) (w 0x7ce2be853f03e6 0x2d22185c0ab0b6d 0x1b9621584c78862 0x1c76212868d0d09)) (q (w 0x1f6e00480ff176d 0xb3c34285a314b5 0x1e645028c5d0b6e 0x60423388111576) (w 0x26244a9887b12f2 0x328445b49318a7e 0x1e7c2c8844b0a26 0x2a342db8c5d1392))) (q (q (w 0x26a433d89bd196a 0x119c40889310bb6 0x15f44c486250a7e 0x25e443d818112a6) (w 0x1f3c35741f383e6 0x28b44bf47cf869e 0x2e82498c3470cf6 0x249443c841f0f42)) (q (w 0x24c44c38951136a 0x18740f9853f0afa 0xd4407a834e9263 0x1ea43d086db1582) (w 0x3d65d08a551742 0x16443c3c44f0f0d 0x1d7453e8a630a4e 0x8bc6374a2d8eae)))) (q (q (q (w 0x28b46458c8d19fa 0x17f41f987e10962 0x17ee35886af0bf6 0x1644255844d0f0d) (w 0x1fa453e8a630a4e 0xfcc3f085fb0fc6 0x1b6c076834e8bf7 0x1e6438889d70bf6)) (q (w 0x21d424a8181083e 0x3b631f88a91322 0x21cc0c0869101e9 0x18fc45289ab123e) (w 0x17dc191886e81eb 0x5940db80de8647 0x1ffc225881f03a2 0xabc04b811f028e))) (q (q (w 0x275c2c78f170b22 0x1e846458c8d144e 0x60420f86910e22 0x2534488886506de) (w 0x3b206fc53f1286 0x133456b80f505b6 0x2e8443540ed8d1e 0x90c1a8818110ea)) (q (w 0x109436d8a630bde 0x15cc3f587e90862 0x3b432c84c50d5e 0x24c42be857701be) (w 0x24c4351853f03e6 0x1fa45318ba081db 0x1a8c29f86590d5e 0x24c40768921122e))))) (q (q (q (q (w 0x7cc2be857701be 0xf0420887d481db 0x169c19184b10ae6 0x168c48f80ef10b6) (w 0x2474487863f0a7e 0x60448b892108a6 0x29f479b40f590c6 0x6de29f848b1486)) (q (w 0x9841e5855509dd 0x17ac2db86491a7a 0x10940db80c50bde 0x2c3c26285730862) (w 0x1a8c48b81f31242 0x247434488d701ea 0x3b41b7837110c6 0x13342be857701be))) (q (q (w 0x37e498868f03e6 0x1c44076c74b1ee9 0x6de0928edc81eb 0xe5a16dcdd510e9) (w 0x25a422986a30cb2 0x14fc48a836f0afa 0x37c4b989411262 0x2f845e440df83e6)) (q (w 0x26f21cbc3f306e3 0x115a24ac9a90cf6 0x34f45db44b18586 0x1a8c32485b70916) (w 0x23c46128c5d1486 0x26c45028a7d137a 0x1e7c33d8689023e 0x318c1f683f30f52)))) (q (q (q (w 0x114c0c083710b22 0x15f4587898910f6 0x26dc4bc853f1352 0x37e06f895303e6) (w 0x2b5a0f9c7291335 0x107c5da40ef81de 0x24944c388790b4f 0x17f63f889828bf7)) (q (w 0x282a2d3c5a710c9 0x17ee2fd89f9068e 0x250c4a085a71221 0xd3418d80f08b4f) (w 0x1a4412185ee8d23 0x322c358822f04ea 0x16b44ef86db153a 0x29e462a87a90f42))) (q (q (w 0x1094218836f0b1e 0x25ca13ac53f09e2 0x18722d6c94108a6 0x1654278853f0bf6) (w 0x1e9c31a45fb81be 0x18fc07785a68e53 0x169e1f98b8081df 0x15cc218872901dd)) (q (w 0x137457089c3097e 0x17ec266853f09e2 0x218a077c0df0b2a 0x32341a989150302) (w 0x163c3d489df0db6 0x3f1416e82e71aee 0x1a3434e85cf0ca6 0x14fc3e98635055e))))))) (q (q (q (q (q (q (w 0x2b844e1859509e2 0x38ea394c5ef0486 0x202447083291bde 0x2094435836f0302) (w 0x235a3c3c969122e 0x60434483531826 0x2454431891d0db6 0x1e1c2c782750f52)) (q (w 0x13c431f853f0e52 0x17ac2fd851509c6 0x2d1c07785ef0486 0x10c458784dd15c2) (w 0x37c25f85950ae6 0x25a462e886a81df 0x37c287849484eb 0x2e745e445fb81de))) (q (q (w 0x125607784948e53 0x25e455d818110f5 0x13c42c7879f14fa 0x9547e247878a7e) (w 0x21ec62e85b7131e 0x137427185ef0fda 0x1e1c4d4868911e2 0x12542c787a9140a)) (q (w 0x25e44a984f10a7e 0x267c5878b471312 0x17ec2b9843101de 0x215206fc0df097e) (w 0x3be3c0836d0cf6 0x12564e383471522 0x3b043cb85fb823e 0xdb4540478190de)))) (q (q (q (w 0x1a5634a89ec8f0f 0x4a23d3c2cf0555 0x30c0aa87430f02 0x13ba3c0c53f1d92) (w 0x163c24587a9110e 0x351a3eac181173e 0x16c43e6800f0016 0x16dc04b898f1382)) (q (w 0x114c5028c5d144e 0xdc408f87990896 0x6041f98ec110de 0x30c3a18c4d154a) (w 0x4a44ee85a3138e 0x1f362be80df0a7e 0x44e089813702c5 0x18720b1c57d13b9))) (q (q (w 0xd1c07747e18f9a 0x1fc63038c4881df 0x21d23ffc3af18f5 0x2d92443c86508a6) (w 0x199c2c8836705ba 0x2d242ba844b1bb2 0x1ffc29f86070dca 0x298c24a46678b12)) (q (w 0x268c4148ba1027a 0x3bc4e3867b19ea 0x318c53185fa892b 0x12544da84531742) (w 0x4a40618eb90cce 0x37c29f89e702aa 0x9842db44958b12 0xfb453485ef114e))))) (q (q (q (q (w 0x275c5c389cf0e2a 0x271c08f813d0aaa 0xd9c57345fb8302 0x13bc24586471486) (w 0x2f7c15787d50bf6 0x162430387f107ba 0x1f521eec181138e 0x13b409e8c630ac6)) (q (w 0x13b60c08589023e 0x1afc12a86691cd5 0x39aa2b1cbdf0bde 0x1ad4327865305ce) (w 0x263c2b1c5630c1e 0x290c1b385b70916 0x281453e8a9118ba 0x1ea43cf8a6307da))) (q (q (w 0x27042298ba106e2 0x30c0c083dd09da 0xeec29f8129138e 0x12542b889cd0ade) (w 0x187406f87e102c6 0x28521eec0df155e 0x3b241a744ed824a 0x163c5318a908adf)) (q (w 0x1e0424a89dc8bf7 0x125630e83dd0b2a 0x16dc4c783670ac5 0x60462e83ed1522) (w 0x4a406189c70e52 0x1ea45318a050f9a 0x13c429f89dd0b1e 0x12542b8859509c6)))) (q (q (q (w 0x18741ee84dd01be 0x15bc605852a892b 0x29f43d486db1d92 0x2e3424a45638f3e) (w 0x1f4a323c0df07ba 0x29e415785750856 0xd9c4b4853f09e2 0x37c33084bf17a2)) (q (w 0x24541ee84950a1e 0x194c706874c8ccf 0x3b14121830d06a2 0x291c2e785ef15f2) (w 0x1b960bb83670cc2 0x11441e085c70e41 0xe7c65581490eda 0x43c37289830742))) (q (q (w 0x1d5c38381a3021a 0x25fc48b81771082 0x225c4a188251092 0x143c278897b125e) (w 0x4361b385150cc2 0x13c408685630b1d 0xe42086c3670cc2 0x2be417f88df1bae)) (q (w 0x1ea44ef839f066a 0xd1c48a86670b1e 0x1454411836709e2 0x10c4212810d12d2) (w 0x2f442ba84110856 0x37c3238661097e 0xf7424a850f0a7e 0x15c44e68c40821b)))))) (q (q (q (q (q (w 0x12542888647021a 0x317a06fc0df07ba 0x4364e38b5b05de 0x285a087cf2312a5) (w 0x90c385414981be 0x2184779888a87bb 0x114647d890d107a 0x26ac43a8a671779)) (q (w 0x191e0c186aa892b 0x21d4475841909d9 0x15f42bb4419905a 0x23f41f980a08aef) (w 0x23dc48285b70ff6 0xba4128822a8143 0x1b966338cc88ccf 0x21bc02d809b00b1))) (q (q (w 0x1dec53e843d0a4e 0xfcc22a85910f3e 0xd8c333836080b3 0x61c0f38c268137) (w 0xb4c6d146678316 0x5045a8472185a2 0x1d40c381e68f03 0x131a3e6ce7f0fca)) (q (w 0x15cc1db842b161e 0x131e2d1885b0afa 0xb3c3fd8bf500b1 0x159c2b988fd0d0a) (w 0x23dc48288f507e6 0x67406f853f1106 0x1662d1885b0aee 0x4400780bb1a8d)))) (q (q (q (w 0xb3416482cf0016 0x15f42b983b70d0a 0x168c42d80591a5e 0x1c843424059898e) (w 0x28410488d517ce 0x37c29f857d0ae6 0x16426385a310b6 0x46c0ec819e8143)) (q (w 0x27541798f9f0456 0x3644055869b02da 0x35cc1578d7511d2 0x4c31c86210b9e) (w 0x10ac1db8d2f0a7e 0x2842be85730862 0x168c42d8577098e 0xca20cec0590b6e))) (q (q (w 0x3284455420989be 0x159e1778b6d0412 0x131c02c80a1033a 0x173c4f740598b46) (w 0x10c421586350d0a 0x1a242b388de8143 0x34bc2be85730142 0x16447d896f0c3a)) (q (w 0x16606f85a310b6 0x2d42050c18703d5 0x79c1af419d89d2 0x319c3728a2f030e) (w 0x2860c580a0898f 0x262216dc2db0f49 0x9dc00745678bfa 0xadc0558d8a84ef))))) (q (q (q (q (w 0x260c551886b104a 0x271a2fec91711c2 0x15dc50b84c71d06 0x2d6c4e344c781be) (w 0x1b962d183ab0c43 0x285c37284c70219 0x43606f85a310b6 0x2bf44df85bd0b4d)) (q (w 0x14fc5d0879f0ef6 0x241c47b890507e6 0x240c2be88fd121a 0x169e12e81e6898f) (w 0x5b43f186c906c5 0x17dc1f983230d56 0x2a8411e82a68d93 0x195c121822b0d4a))) (q (q (w 0x1b7457e848b0bc6 0x1aac1b383870fc6 0xfcc6bd85f70d92 0x196447485a31a5e) (w 0x2a8c56d46e58d46 0x1b241b3898d122e 0x23a43278d7b0cb2 0x364c37284f109ba)) (q (w 0x216c2b98d75076e 0x37c263857d0b46 0x14fc2bb8059021a 0x1c8655687a08dcb) (w 0x298c5d08ee5122d 0xd9c3f587e913be 0x1b262fb86c90d56 0x193c3eac4dd0d45)))) (q (q (q (w 0x23a46bd86c90cb2 0x35d437285b71b26 0x37c08684c70a7e 0x43602c85a30afa) (w 0x1f340d785a706c9 0x2fb20d7c2ef1a7a 0x1b265b685a789d2 0x37c02c84c7021a)) (q (w 0x2a940d7410d8b46 0x23ec4b785771602 0x6be2d180df021a 0x24542be87a512d1) (w 0x25e42fb89410a7e 0x25c44b981af1186 0x2ae202cc059021a 0x271a086c431084a))) (q (q (w 0x15cc25c84c51dfa 0x52402c857d021a 0x23ac5d088e0835f 0x35c414d44c791b6) (w 0xedc1dc85728dcb 0x12e42628efc8773 0x317c2d38efc8973 0x6bc4e382ef0972)) (q (w 0x37c55f41af8292 0x169e5d08d76898b 0x24623f0c16d0e15 0x4343f8c5731902) (w 0xba44f2482d8772 0x2ac735870b0706 0x10ac31a8d910b9e 0x17bc65482af0486))))))))) (q (q (q (q (q (q (q (q (w 0x10c421286850bd6 0x21066ba89190ae6 0xb542f78fc11d5d 0x1374654843110ba) (w 0x21045a38c811386 0x2c3c2bb882d0b6e 0x6bc2be8abf0772 0x1fc216ac0df00b2)) (q (w 0x2d3c5d945778772 0x35cc6bd8d77056e 0x21fc63f47f19aea 0x16ac2ff870b074e) (w 0x6dc19d8123044a 0x1e9453280ab0ce6 0x36442598eaf1dba 0x364c6bd885d056e))) (q (q (w 0x35d427884dd0bfa 0x16dc1218d730fe2 0x43465485ef0026 0xb542bb8431084a) (w 0x6bc06f853f157e 0x6de2be83b900b2 0x32846d1871d141d 0x39aa16ac0df196a)) (q (w 0x18d43f685eb0b9e 0x270c26e84310e3a 0x6bc16a8b471902 0x6dc1dc8059161e) (w 0x10cc14d42d58afa 0x390c19643a7856e 0x16dc1308555127a 0x2e843d48737074e)))) (q (q (q (w 0x10942f585ef0486 0xb5448385770862 0x14fc47b88f311fa 0x6dc02c81af01be) (w 0x399c34241af8afa 0x23e438c42d5821a 0x10c421285ef1d06 0x15f40d784b90ae6)) (q (w 0x71c0d7c1b700b2 0x82c395805c836f 0x17fc636871b0e6e 0x1e9419f833b0f52) (w 0x17615b8a651742 0x208c02e82d512e5 0x176c29f89151cc2 0xbbc4bc889312d6))) (q (q (w 0x434461894112d2 0x6dc25c857d0ae6 0x6bc02c80df11f6 0x21842198df680b3) (w 0x34c448f405d91ee 0xb0c4f1410d907e 0x157443841af813e 0x37645a441b7909a)) (q (w 0x17aa16acaa90c0e 0x312c2ba84250862 0x20141bd886a874f 0x25a442489811306) (w 0x3e673580f886f7 0x271c3308ca70d45 0x173c31a43b980b2 0x15de26e8a4c8abb))))) (q (q (q (q (w 0x10942f783550d46 0x19845e885750d76 0x12fc35145fd8afa 0x198426283b90bfa) (w 0x2fca1dcc059138e 0x13144e383b90716 0x1d473f43b980b2 0x1f940ca84c58fca)) (q (w 0x168c5528b5b0756 0x1f321d5c3b90292 0xeac2fec38b1d06 0xeae1dc80590292) (w 0x17bc131855517d9 0xe9c2ba8431084a 0x15f402c83b90972 0x1641d581490bfa))) (q (q (w 0x1fbc31c41498772 0x13c41678e7b196a 0x2e842c7844b120e 0x25c3cf8f8f0b22) (w 0x2e246fb85b714fa 0x2fd43fd890100ba 0x17647b83f310c2 0x20f42b88c81155d)) (q (w 0x24142be88fd00ba 0x1640a483b90a7e 0x17606f88fb1202 0x32045af8cb51b45) (w 0x19842b881591882 0x1fb41c841599202 0x2d1c26e8bd115f2 0x15f43ff86a3097e)))) (q (q (q (w 0x37c480805d02b2 0x1640a486610772 0x3bf41048aae80bb 0x52402e866105de) (w 0x21e202cc0590772 0x263c742405d906e 0x52674c872481bf 0x252422580b513e9)) (q (w 0x25bc4388df706fa 0x2d604b897f109a 0x18a434385851561 0x34dc6fb8711153a) (w 0x204c1b241598bb6 0x562104c2ef16da 0x21dc4c2837d196e 0x2d4340897510a6))) (q (q (w 0xd9c154809715ee 0x176c2d18209051a 0x2d66d483870712 0xc140acc57d1309) (w 0x26945748975129e 0xb3c4fb86388413 0x2e8422589b31cf6 0x5641f985470b22)) (q (w 0x25c055880d0b6e 0x1edc3cf8d3717fa 0x1e643ca8a7d140a 0x5d44d28ae90412) (w 0x16da0acc94f12ea 0x2a3c45d42098552 0xeae76a88d4874f 0x4621dcc0351d01)))))) (q (q (q (q (q (w 0x466265865501f6 0x21a44398aef10c1 0x34c441e442590ca 0x10c647d88f7120a) (w 0x88470480bb0555 0x21c45bc884c8973 0xaa2265c8291206 0x257a2fec2a71a5a)) (q (w 0x3b2a2ffc3f31df6 0x732314c1c913ae 0x9e42d44655813e 0x2922339c62f0c5a) (w 0xc641a546bb8416 0x1c6615b89228697 0x151c38dc58112e9 0x1cae1bf86ae8e3b))) (q (q (w 0x29423cac3150d45 0x214a3dbc09f0586 0x14143b647f18382 0x272c64547ff8a02) (w 0x15f41244813944e 0x20de70186a2905b 0x3a92420c7171521 0xfa4352488b85ca)) (q (w 0x37404681d4912f 0x164420e862c914b 0x107622c879f0f8e 0x229e41682930025) (w 0x2ac454c585129d 0x18aa45dc96310ee 0xcfc0fa8279169e 0x284c77287650676)))) (q (q (q (w 0x26543ab87c7083a 0x261449188ad1272 0x116457a48c3905a 0x1eb4553875b045a) (w 0x51c03086c70746 0x72c14d81210246 0x27a445d81cd053a 0x229c41788c31392)) (q (w 0x22b449c89950d1e 0x21dc4918f0309e2 0x8b6096882d130a 0x368222cc0ab087d) (w 0x1b544dd866d04d6 0xcec19f8b5d0d46 0x22b44ca83a30742 0x5b41218e7c8eb7))) (q (q (w 0x72c14d88531212 0x27244f48d37144e 0x1eb61a588ed132e 0x229e22685430b21) (w 0x1d5c3cf875b0eda 0x253c4ba80ab0f5a 0x4c41785850b02 0x8b44d9812d1942)) (q (w 0x24e44ca82931246 0x21dc278882d130a 0x1422116cf0312c6 0xeb43b6878f0eb6) (w 0x1a3c2788939132a 0x234433389e08a13 0x214c64b84150592 0x26ec646837f1212))))) (q (q (q (q (w 0x142420883bb0cd6 0xd9c35286a30b9a 0x23b427889970742 0x340436345098696) (w 0x5fc1d68aa70f1e 0x16044a78975114e 0x7340e580eb0b0a 0x1d5c3ae89c914c6)) (q (w 0x22b449c89950a12 0x258c43b882d130a 0x1a3c11685b71e06 0x18b21d6c12d1246) (w 0xcfc579841d1c4a 0x294438a89c90676 0x1f6a20ec1cd13c6 0x2ec3e283b10a16))) (q (q (w 0xca40068be50b0a 0xa8405a89ac8a13 0x20b41a588ed0b02 0x309c17c80b59246) (w 0x86c2d283290a12 0x92415482151b42 0x6ea284c34b11da 0x1c7435188531c82)) (q (w 0x164c2c884f10a7e 0x19c3cf855f03b2 0x309c4e489ff016e 0x4f409f81cd03ca) (w 0x261443b8509023e 0x25c10d8249105a 0x14261a588ed0552 0x140420982bb0759)))) (q (q (q (w 0x10fc2c985910782 0x27243bf879f0fbe 0x4f40e6882f0e2a 0x22b449c8995023e) (w 0x20b44c2834b11da 0x21dc12489a51246 0x5cc0dc88528577 0x13c428a8b9503b2)) (q (w 0xc4418789090d46 0xaec194830d1cda 0x21dc406855f129e 0x309c4ff80b700ce) (w 0x20b44c2899703ca 0x25c10d82150492 0x80c1a588ed0552 0x1424445850905f6))) (q (q (w 0x19e1a588ed0492 0x2b4438e81730bf5 0x320434281c110a6 0xc4418786a309e2) (w 0x23b44cb8325061a 0x261449189090696 0x1c743f843ad905a 0xeec1b78c550d0a)) (q (w 0x19b418a866f1376 0x1a8c2e686590626 0x9244cb84e30d4a 0x20b44c289231212) (w 0x5cc4278b968783 0x1a140e088530e3a 0xc5433789bb0776 0x1a8c2e683130cda))))))) (q (q (q (q (q (q (w 0x47c1e084f10d4a 0x242443b83ad0652 0x79412e806b00ea 0x20b44c289971116) (w 0xd2c476821b0492 0x16143ed43ad80ce 0x214c00d89ba8783 0x270c34e81c10d8a)) (q (w 0x3ec16e88770782 0x7947528be50206 0x312431c86371212 0x944140827f04a6) (w 0x19c1d68da10fde 0x26544cb82150436 0x20b44c288ad1272 0x6e1a588ed0492))) (q (q (w 0x3a3c033c13f0ed5 0x6c1558e09065a 0x6e1a588ed0492 0x1e7c064814d0b25) (w 0x272416181af0dde 0x20342af894f0e2a 0x25c05680b7039a 0x326491882d130a)) (q (w 0x53662785bd0bbd 0x5343ff8cab06d5 0x1ed43bf879f0b22 0x140438887151392) (w 0x16e45d3414d88a6 0x2bf453787c70876 0x17e41f885e30f72 0x7240548cfb0eda)))) (q (q (q (w 0x1414229814d039a 0x24e44ca88a90a02 0x248c4168985115a 0x90c4d98249134a) (w 0x1614124414d85f6 0xdbc46289ba835f 0x1cfc170834d06ce 0x1b6c0e680a9000a)) (q (w 0x2e8c3d48179140a 0x6bc4a784530b26 0x26b46d082fb029a 0x97413082531212) (w 0x382410a82a90486 0x32402b88ad1272 0x248c0a0813f0ed6 0x4f4417882d130a))) (q (q (w 0xd2c476824910ee 0x32600d89b3023e 0xbe40a6c3111b8d 0xca4196801b06d7) (w 0x341a588ed0192 0x2d473643ad95c6 0x16941a588ed132e 0x1c4037836b0492)) (q (w 0xca400d800d075a 0x23b4064832d042a 0x2b4c6ca40b58696 0x26b41f98a2706d7) (w 0x253c2c08d2512ea 0x261404b82a3035e 0x6c4d985a5105a 0x2d40f288f91212))))) (q (q (q (q (w 0x924064832d0436 0xe5a151c34b11da 0x1f2436189750a7e 0x26144a784530b02) (w 0xca419689b3105a 0x24241a588ed0492 0x1fbc12a89ad0b0a 0x368415182a91662)) (q (w 0x2d40f288f905ca 0x86c10a801b132e 0x9240648329065a 0x6e43b834b11da) (w 0x924033c14100cd 0x53a05ac34b11da 0x7d436886e701ce 0xcfc05482790b8e))) (q (q (w 0x1954316862f0606 0x2bcc1d083a3039a 0x1e8c4ef8a050dfe 0x114c5d185930f52) (w 0x20c3ca81c08193 0xd9c0d0816d10a6 0x28146d083a10392 0x1f4429f82c713be)) (q (w 0x27c3178bb3101a 0x1a9420e85c3047a 0x32427885010a0a 0x22b449c899508a6) (w 0x248c43b801b055e 0x15c4a7882d130a 0x2d4124813d105e 0xd2c476811f035e)))) (q (q (q (w 0xbec15d40b5934a 0x20342af8da1013e 0x26cc16782c9059a 0x6c0d7894f016a) (w 0x2d6416898510ee 0x26ec0458c410385 0x265c1d08c8d15a2 0x157a064c9091246)) (q (w 0x298c0a7c5930b0a 0x32040ec80c90eba 0x173435184f10a2a 0xc44186830f0ed6) (w 0x3684736888b1c92 0xabc4cb82cf0592 0x854194882d130a 0x92400d832d0436))) (q (q (w 0x3261a588ed016a 0x2d4194814d0659 0x536064834b11da 0x26b4429858502b1) (w 0xcdc59181930316 0x265c00682f90f92 0x8540a685a50652 0x2d412480c9065a)) (q (w 0x56643b834b11da 0x14540b388971881 0x32340e081d91376 0x3ec4848ad10372) (w 0x5640f288f90206 0x20342308bd50742 0x36841638285050e 0x92406489b3029a)))))) (q (q (q (q (q (w 0xcb419482150436 0x265c00d82af016a 0x23b4491882d130a 0x1c6c124401b8696) (w 0x3260b981ca816b 0x1b4a0a6c5450e35 0x18c36941598242 0x5ce2c8843d049e)) (q (w 0x39f20a6c14d0b1d 0x278c43b418f831e 0x4b20dcc923023e 0x3dcc0e6401b8036) (w 0x203443b809d0547 0xabc121801b119e 0x4b427188368577 0xd2c4768da10492))) (q (q (w 0x170436c42e584fa 0x2ac77884530536 0x233c4168985129e 0x9242c288770036) (w 0xabc121811f134a 0xaec17282d31366 0x10fc4a742bb823e 0x13043098c8085cb)) (q (w 0x7f42e78ca10c6e 0x26b43048c80872f 0x17d43f785e1106e 0x90c1a588ed132e) (w 0x112c23782e4875b 0x16fc1cb83ad0c72 0x2694124812d0b82 0xad438c880d1366)))) (q (q (q (w 0x1ed4534877f0536 0x73450a87110e2a 0x6c4678923132e 0xaee15d8243023e) (w 0x233c05581af129d 0xaec172c8770036 0xb9450a42bb90ee 0x233c15d820b10ee)) (q (w 0xaee121811f0036 0xeb6003800d0285 0x8b2209c4f31f11 0x20b44c285050a02) (w 0x2422116c01b119e 0xc24684441d86c6 0x150438d446182a2 0x27243cf858f0492))) (q (q (w 0x21dc08f82e5039a 0xa8a279c82d130a 0x34240fa8a5104de 0xe7a284c33b067e) (w 0x265428481b908c2 0x6c4678923115a 0x23b4124813d105e 0x1d5c38986fd0696)) (q (w 0x47c17281cd1392 0x113c45441b990ee 0x105c27981b90eca 0x24e44ca85930b1e) (w 0x1e7c124882d130a 0x47c17281cd1392 0x93c35741b990ee 0x10441dd866b1376))))) (q (q (q (q (w 0x1b543b285cd0cb2 0x14241cd86a50d46 0x24e44ca89970676 0x7343888a9d115a) (w 0x1414278811f05ca 0xacc41689850a02 0x1c644d989230562 0x4f441781b9045a)) (q (w 0x21dc1a588ed0492 0xe6e096801b119e 0x2bc31d877712c9 0x2614225844d129e) (w 0x150c38d4411905a 0x20b44c284110b22 0x27243cf814100ce 0xabc08f82e5039a))) (q (q (w 0x6e411687191366 0x23b4124813d105e 0x6c46788770696 0x185404282908823) (w 0x2d7417d89bb1b42 0xd9c20887ff0daa 0x26cc650839b073e 0xabc38c82b30562)) (q (w 0x4b40dc84f1045a 0xb940e689c90eae 0x924033813d105e 0x23b44568939132a) (w 0x248c41689850696 0xaec08f801b119e 0x8b40a7406790ee 0xd2c476813d105e)))) (q (q (q (w 0x248c15a882d130a 0x2740e689c90f3e 0x6c4678067101a 0x19e1248877023e) (w 0x18400f82291a89 0x72c14e829b01d6 0xc0c5028737039a 0x48415f8344810b)) (q (w 0x1b3c37986c70e8e 0xd2c4568939132a 0x9bc3fa8298829f 0x6c467834b11da) (w 0x169459441b980ce 0x20ba14cc9ad0453 0x20b419f82bb8026 0x248c4ef83a30036))) (q (q (w 0xbee2c0824885cb 0x7d45d18d030169 0x28c0dc82e5029e 0xe841818085014e) (w 0x22b449c89950746 0x277c00d88cf1246 0x26142c987a90e6e 0xf4c01d40a3905a)) (q (w 0xcec1cf830902a6 0x1b7c67f86fb0266 0x8403186c7000a 0x10f40e580eb1d52) (w 0x253c0558f8908b2 0x28c15a82b3035e 0x277c50286ff0ef6 0x26542c987a90f3e)))))))) (q (q (q (q (q (w 0x26141a588ad1272 0x6c4678923105a 0x150471385e28043 0x1f0c3b683f30c0a) (w 0x113422786d31a0a 0x99c3e086708077 0xa7c00f803b00ae 0x3dc41b189ad0486)) (q (w 0xde41bb89091376 0x22b449c899506d2 0x112c312882d130a 0xac415780ab0042) (w 0x3ac39b816d1246 0x6c4678a051f12 0x2b34220403b86ce 0x84c12785c10b1e))) (q (q (w 0x5c4031829f0ea2 0x2ac78f86d100c2 0x28147c480eb0e6e 0x1072031c7270daa) (w 0x7c14f82430692 0xec6848cff00c6 0x24e44ca839f06ce 0x113c055834b115a)) (q (w 0xacc41689850042 0x1cdc0b689230562 0x6c4678a051f12 0x1fd414f403b929e) (w 0xd1409186d100c2 0x34243798747057e 0x23b44568939132a 0xac415980670696)))) (q (q (q (w 0x248c075801b119e 0x28e19d82ba80c7 0x28147c4803b00c6 0x233c05589230e6e) (w 0xee416894f0036 0x6c491882d0145 0xd2c19688ec80c7 0x23474340a380ce)) (q (w 0x3c7c67b890910a6 0x3740318cff0daa 0x87c0138015005a 0x24e44ca89970146) (w 0x26141a588ed115a 0x233c15882b3105a 0x173c15789230036 0x368464080e480c7))) (q (q (w 0x374046808f014f 0x265c10f8027005a 0x214c05182490036 0x173c031839f0342) (w 0x18ec15789230b9a 0x1ea42c7812d055e 0x113c2af844b0076 0x20b44c28021129e)) (q (w 0x20b40a689848077 0x320465040638492 0x185430980a68147 0x17342e78639014f) (w 0x92403189bb0c76 0xec3ae8a63025a 0xabc010844b132e 0x17344cb80a68077))))) (q (q (q (q (w 0x2d7404040638b9e 0x26ec040c24f0daa 0x24e44ca85f500c6 0x248c4168985115a) (w 0x233c15882b30c72 0x26142c789230036 0x29e1578249105a 0x185430980a31b41)) (q (w 0x17d472480811376 0x4b412480a70c7a 0x2a743ab879f0b1e 0xec0e587111392) (w 0x265c15782b30562 0x23b44568939132a 0x112c03389230696 0x113c00d88cf0156))) (q (q (w 0x20b44c28021129e 0x78c2c08ae88077 0x15043a889751a22 0x1b543d5876d19ee) (w 0xc0c353882d130a 0xe8c1d080850f76 0x22b400d88cf1246 0x26e2040c9951272)) (q (w 0xd046d0882f1ace 0x248c4cb8225067e 0x178c1f980b4814f 0x1eec053808104de) (w 0x26541d183a1010a 0x2ac49188ad1272 0x612040c01b119e 0x1c143b68cf70a82)))) (q (q (q (w 0x7c03080050da6 0xa7414d8a2b01d6 0x27244f48f890396 0x184c4d680810eae) (w 0x24e44ca86070c2a 0x2ac4168985115a 0x162fa801b119e 0x3ac00f80610da5)) (q (w 0x3e240e5829d0536 0x20605589c913d2 0xcb41418e87043d 0x2d744848225031e) (w 0x2043ab83a1191a 0x93c2a2885312ea 0x265c00289bb19ca 0x23b44568939132a))) (w 0x6c46789230696 0x253c226844f00ce 0xec41689850042 0xb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,599235825539440329598922588191),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,15033811097),(11,981870487184056384),(12,119859250946183),(13,16241778802),(16,1089933787892678687),(20,3579082731498989117471),(29,73148904345132794380689439),(30,4612122917624860860447),(34,7969961806681882173575),(39,4888595568657767060404891605606545),(40,4888635183947949998675866315522182),(41,8892123369431062618246),(44,1094496220117393614),(46,76171477229690779526430770),(49,626472924439983059258467606642),(50,14429896782),(51,16241582194),(62,517249969260297448407461202620828797698114),(64,1022662088029662530512739385375),(66,71946493676245460195525294270208794638),(77,73450656103665879947215002),(80,1022419930287661190),(81,9187564041576308637865),(89,7969817691493806317718),(94,113261375783055),(95,1080994218401956011),(97,2031646),(98,100611824025647),(99,72845455256526777952116878),(100,1288061931101593614),(102,2914878327861679611935),(103,76171514087164425658622131),(111,8412557571358933221526),(116,139104932995102),(118,1032515439619671655611281924127),(119,1116978473857425467),(120,52174511276858908223245567086349860904),(121,57491443542417847953778846112267059206),(122,710651029405472784137509625887),(123,127242468005662085500534803),(124,76473745663674068514472104),(132,1032498818955813392054854328346),(134,579403089887133719754256408590),(135,9298086840439994327101),(136,75264229273503114548084790),(137,65289927079803932852248712),(138,1080962878159519856),(139,100615112966278),(140,40546383056589018126502645403584004248),(148,16644685902),(150,2031858),(152,1085496716571312273),(164,842269349196906635),(170,2031680),(171,1058470169930997930),(172,1012654900665982928595003195398),(175,1134963187700703323),(177,16644759648),(183,73450287285877996604506250),(185,263428181326936634102202956220396484785079512440356870),(193,8855491110951476633678),(196,9298275989428407902297),(198,4442313223062532302597888712786054),(203,119859250954395),(204,119857237680263),(206,8966086009753754329254),(207,6899861494274374975636),(215,1982671),(218,1135044011537268916),(219,10552240227784933892143),(227,14631223386),(237,1094492919233421465),(238,11678310537),(240,282280554095039643588122443794),(242,91819019944070),(243,94018043199622),(244,842273747645841542),(245,124804368777350),(249,2031845),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,117660295028915),(259,9298212975316300472413),(260,96768432914478),(262,2089335797133173826439968242941962),(264,14429896794),(267,792729753027223687),(270,100067236446375),(271,95668787273862),(272,100066833784966),(273,100067236438150),(275,626472924476808986263375126680),(276,1139543762806857898),(277,1026919683100868776),(278,1089933787959525401),(280,106697001820953851120255023),(290,355821206282387470),(291,14362820694),(292,1982678),(294,777516413555760094553181634604),(295,123315045737123898500644930),(306,837765199746654346),(308,8744810635517526139046),(313,942110),(314,86446461225628508497600559),(315,8412557569709195894923),(331,5111711970866114490478215791067284),(332,9335142504909417365610),(336,1058470169796780186),(337,1771099123350428106766),(348,131951059410991),(349,1089994266803847192),(354,465519862336850895076083253388),(362,9335169526511544369340),(363,594274089419844137426158207116),(364,131953275027600),(365,39881586266913896232825322364620627998),(368,11289920813158069854226),(373,1099011913835520147),(378,9003105606937009897652),(379,8707921672960839467182),(380,1089973376486105234),(381,1982683),(383,1139547611231813799),(384,871585959134110393705593700449),(386,104576031436796394391986205),(387,9150422813660022513722),(389,95662813470735),(398,1094475326778589318),(399,10552672637127211581454),(400,1121529913449144499),(401,309520072839559989372977274906),(408,1026919682966642856),(409,1049464069583937707),(411,76472970648196653763477643),(412,1116992773347082297),(414,1491059),(421,1982519),(428,932341341542989959),(430,534850549461091679044518412422),(437,10588940058398791647246),(440,29319845736435871566487583),(445,594281949282553203270517260367),(446,3579078221848289452046),(458,138551150198940),(459,9187564041576308408489),(462,136351656935452),(466,73450656238788712510881960),(467,76473745663681218024734920),(469,56221765911549398990848047),(470,117657945956491),(476,13356163207),(480,7969961829224555110547),(481,981834202629136455),(482,1094498968963309715),(483,12027736550504451858438),(488,133605830926517),(492,1053941280395296874),(493,125732122559049518329413640),(494,6309002671831384277006),(495,128106930692230),(496,16711819465),(506,2028466290842674116885172300431366),(507,2535581007247792759327058047754287),(508,12175328513094859710474),(509,12175328519691929477130),(510,9298140900131283918875),(514,11585037196439035723823),(516,1058470171944280203),(518,9335174016363987919017),(521,34155733468823774910734358),(522,1026921332435419304),(524,338961117984962610926864995696629237760014),(527,1032515439619671655611617468447),(528,65289927314005407328051336),(530,4746623651378161906564458701250590),(536,4746623651378161906564458566901774),(537,927843781712404495),(552,623987673119892091971343695919),(555,279805582076014257052965920785),(556,12322785372643577421855),(557,41875550155616336695268997042327437359),(558,16242262122),(559,14429241434),(563,3579082724898160984081),(565,71032435610616092207415434),(569,1026944424327389329),(571,1085492869623087313),(572,1067481219825541326),(574,1032515441575152628214060523546),(578,1080987069898670224),(579,1008923428546789520),(580,1080987070167130256),(582,100617260572810),(586,39881586497183740525574657477777268750),(589,1121530463943147702),(593,8043627195683594010770),(600,279805582076014260352239001617),(601,12215058456),(604,62266395117725985734262918),(608,9298280541963551113388),(610,1094478076094898315),(611,106394327572162326402138166),(613,56220806680834478296236074),(615,1116976276981891161),(617,981883686357368922),(623,119861331779735),(630,16624464202816157001129998),(634,9150512885652569923662),(635,10551929455767118389273),(638,1117015867252736089),(641,106394622638973023098249308),(646,1026940026482163865),(649,76170001260458759630487658),(653,1121521666642092236),(660,1135026959375114270),(666,15975704609030874193934),(667,8154375214670621786268),(680,942144),(682,1022435325195247754),(684,539779337260333621221463228444),(685,1139536064883155144),(686,1121528814205796521),(687,8929151952371149709393),(688,9298122867041077305433),(689,874059421176295198406792937531),(690,614090803299794664214959431761),(691,9298240005718076661856),(692,1139547611097038878),(693,1026944424931295389),(694,106394622792125097779667036),(695,11585257889863274291250),(699,9335174031209475530930),(700,14631485530),(719,601694174053664785226502627466),(720,16913186940),(721,1917155),(722,1982691),(723,12987516734271197511759),(724,297137347494716228791800496162),(726,8855419053355559501905),(728,16175112400),(731,1425454),(740,74054823978158554413744268),(741,13282196222757367775272),(746,136355549880488),(747,131957033337000),(748,136355079848104),(754,16912449591),(756,133054732099662),(760,9335174031210683580598),(766,1049438780548047018),(767,827014676298697814538881425422),(768,684603224963620951),(769,307042076882487431396084695084),(779,9187564032779745624237),(781,76171182140358783877128334),(782,16644784218),(783,1080994218401956012),(784,1117026864315777211),(785,1135039063399170220),(787,7342811698354348181614135569932316),(788,10552375365460568563734),(803,940906974040069923420387377230),(810,1288072926217814033),(813,623996740063539188497021026335),(814,10589552563342484930620),(815,13724918087124272185396),(825,500915584819723041118006952914951292125218),(826,1135041812513849524),(827,1135043461982617780),(831,9298212957725321977899),(834,132505983885488),(838,129206173704365),(840,6368958896100940945220405467365416),(841,4612231007314788229180),(842,4464621025927287545903),(843,111232981865750740874043440),(844,5792966772361025167496),(845,32342160285471891861487630),(847,16711983320),(857,8458074324795364698291946002014234),(860,1139543210836074669),(861,6161428719241707831310),(867,14351864145614343323654),(868,1094498968694907063),(869,16107069552),(870,16242311280),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,1445717610041507888),(877,3547451),(878,309519165923766794971811274812),(880,16242032718),(881,16644177936),(882,11142761241211866308650),(884,1026919682631073959),(885,86446239810705904330072086),(886,3318029),(888,8265123232005697019962),(890,1491031),(891,8043618117555973234715),(892,8043618171433854951451),(895,3547417),(896,100617461899411),(897,8929061901823508857000),(900,10552519480646496935958),(901,1771099123350428139534),(902,3547421),(903,3023135),(907,3514655),(908,1089933789570146351),(911,14499591248083033849922),(912,13023964329771623342172),(913,3187015),(914,846779546028261515),(916,29319845736440269612998687),(917,14020088509750529499165),(919,4169256925423617753102),(921,1134992872366907451),(923,3547439),(924,2434136767347830231678982132613144),(925,15705227370),(926,3219763),(929,16644915306),(930,14362574876),(932,8966176081197418266670),(933,3416379),(935,7896044216647773003834),(937,3350845),(938,7895909108658951888924),(943,4169432579004432842800),(944,9298239962829606625341),(945,435805674616520401644369838214),(946,14942313105852063088706),(947,80273610948638),(948,80273610948710),(949,1089951383434608754),(950,15052993570294320398402),(951,1080944184179867760),(952,2069018727022511956627962493747206),(953,702641815480746012),(954,15033327712),(955,128103306305670),(957,3383631),(958,76171477306278364961145032),(959,3481935),(960,8966085996559346221191),(963,227808473021317092718367973402),(964,623994323983066660774645071931),(965,3449175),(966,1085492868750647441),(968,138554573168781),(969,131957033336999),(971,3514715),(973,14020646961053199835196),(974,1053922586415644778),(978,34156139337732942140547119),(979,1085463728604979342),(984,277331515939597768003812868140),(985,32342123337935601111613454),(986,3416427),(987,34155069282443883503075345),(990,103366643605651),(991,1117025214578163880),(994,1121528812594897041),(996,9298280542513843822759),(997,4462655056206179551408873255616652),(998,8965964399369407144070),(999,7708093149182888012823166202634266),(1001,1085489020795486384),(1002,136905573982419),(1004,1441187618846343197),(1006,9298001285247925452954),(1008,5718706861473416863758),(1010,1094478076094898330),(1011,9298140877039728304144),(1014,1121529911972389045),(1015,1067478468093370536),(1019,111225787599529900205940815),(1020,911196412064095052748571549750),(1023,123314123386405014953541657),(1024,10552501482747172421734),(1028,2398346975798534291481),(1029,1080977169931051089),(1031,16912449657),(1033,37782289463144991978414094),(1035,684627416971264024),(1036,9150593952648576835612),(1043,810742502202212376),(1046,1982689),(1051,1121515066753458342),(1052,1058442681200779406),(1056,10589255339508490526746),(1061,1089973376687399081),(1067,11585118260681968443421),(1069,133605831188693),(1070,1121529911972421813),(1079,12765628834750780792858),(1086,3579064711052628901902),(1088,819735405792378934),(1090,837749804301860922),(1091,1080977166776803358),(1092,80273610948672),(1094,927821796849270862),(1095,91282533294896190184472590),(1096,963869287847886934),(1098,981864992377716826),(1100,1008886590141939808),(1101,68915671624569631903293579),(1102,133605831123122),(1103,7822338331537795268742),(1105,2951834876848101343246),(1106,4543774787473436254814842137985160),(1107,1585320401255915597),(1109,1094477526070575272),(1111,13577312604388730609711),(1113,1292583126337929242),(1115,1135006073687965820),(1116,100617260769454),(1118,8892393620597372199057),(1119,1585333595798102089),(1120,8633913992795529773222),(1123,9003105606939157643476),(1124,1139547611231813809),(1125,128104850071694),(1126,8670987639222433071242),(1128,100617126535303),(1129,139104932790485),(1134,34156102444244244965580829),(1137,34155512067359745776017425),(1138,819754099772031030),(1140,15704965226),(1148,118210050842771),(1165,16242180192),(1178,264943047090355745753311600671),(1179,1085468127255666827),(1182,133605092679827),(1187,1058442681200550027),(1196,9298240006262598221958),(1197,3570137421548684402711922130141318),(1202,554660008236408864685138469000),(1206,62871116281940435107168392),(1222,4612208489316584456252),(1223,100617059377302),(1248,16644964464),(1249,125359158403281),(1250,2031830),(1251,2031798),(1252,3383583),(1255,1117015863091576921),(1256,2398346971951317467174),(1257,157784281153584),(1258,56523849801464234482458638),(1259,1288079525166702614),(1260,10552654622728702066710),(1261,10201538584),(1262,16644833376),(1263,3547457),(1264,6936818045462168944774),(1265,2398328957551734079502),(1268,3383599),(1269,6752197464743073595478),(1272,3383611),(1273,2892091),(1277,1026940026280878283),(1278,309517351981630540618521763869),(1279,1085463728873414795),(1280,1026937277300465809),(1281,584376615431939793531317059724),(1282,3547423),(1283,1058448728514674830),(1284,554663635456612089288302166160),(1286,100617059246215),(1288,1085468127255675049),(1290,1734183115005848895502),(1291,16644522042),(1292,73147797450454318183530630),(1293,139102986346675),(1294,12282380311),(1295,12482961466),(1296,9335142493365619548306),(1297,4543804506497413293108400376414352),(1298,1753209),(1299,1288079525166702606),(1300,16644751542),(1301,11142315338119512449038),(1303,1094477525801844870),(1304,14630723674),(1305,109962371203209),(1306,109413085282471),(1307,8892357580805304279174),(1308,1062978716488294539),(1309,1085496714558021771),(1310,133605830647955),(1311,623984045235470951836436512833),(1312,1288059732078305294),(1313,12765561280206010277919),(1314,725165861937872960),(1315,1139543212648366288),(1317,136904768675993),(1318,1139547611231568050),(1319,1139543212648317130),(1320,2398346971950243561486),(1321,104580717400684026562592794),(1323,1058470171004977293),(1324,1121530463808848073),(1326,1292601820317581404),(1327,2398346971400487747601),(1328,138552827887740),(1329,3514721),(1332,3481903),(1333,2398346971951317434382),(1334,29319698112943135964520465),(1335,3514703),(1336,24181431311148993462222862),(1337,16644489246),(1339,3121473),(1340,3579082729848245289008),(1341,1026940026213728456),(1342,3383643),(1343,2892123),(1345,2580767),(1346,3121499),(1347,119861130215514),(1348,1134987379708313724),(1349,100953349646028680083324942),(1351,16980418780),(1352,15791237168294584082458),(1353,136353267761230),(1354,792729753295634571),(1355,6862891425685662310458),(1356,842270998598467723),(1357,1094498968694833299),(1358,3416445),(1359,136905573982361),(1360,1121529912374952103),(1362,1094498968694874259),(1363,14315123807345938333762),(1364,16980418748),(1365,94908277736062059536826418),(1367,139104933011672),(1369,6899902034916351762566),(1370,136903694655667),(1371,1058448728581857446),(1373,856730678146176996341057290266),(1374,16644489280),(1375,12483739706),(1376,69291121041790809157195973726378098714),(1377,72846414644858892733243558),(1379,133055941099616),(1380,16912449623),(1381,1139547611231699122),(1382,2892111),(1383,3416411),(1386,2951834874649078087694),(1388,34155991763780352464134191),(1390,116560246309013),(1391,8265123215508995563547),(1392,16309330130),(1393,842269899086741643),(1394,128105386942614),(1397,102265051201563),(1398,2040037),(1400,132505715417264),(1401,3481969),(1403,1135030266030686301),(1404,129206173802669),(1405,1135039063399211180),(1406,3383659),(1407,309517351981630540618521722909),(1409,6494024117452704669832),(1411,981884780365078567),(1413,9298244509318241452204),(1414,2398346977998832795674),(1416,32341680553021941620269073),(1417,4421921852669464786384378587996207),(1420,8633913992245169733770),(1421,1139543211641249949),(1422,1085492868750647503),(1423,927810247950049339),(1424,4549806655356813774617112663118893514687528970),(1425,129207784136843),(1426,129207784038539),(1430,1139544862318485724),(1431,1360165705768886314),(1432,103915594293390),(1433,932341341543014539),(1436,3579078226246335963158),(1439,837769598330101899),(1441,13577366650333239574576),(1442,1135011022027169948),(1446,1090000867967975594),(1448,1094477526070509718),(1450,1094477526070542490),(1451,139104060383445),(1453,1099011914909311159),(1454,123617277192009961460531234),(1455,1121530462063894697),(1457,8154384215269987958920),(1460,9298262516566905512115),(1461,1288077324264357913),(1462,1094498968359362743),(1466,1103497919666249878),(1467,1292566082363932698),(1468,26296350451642499535708185),(1469,139104597278893),(1470,1441220604597829661),(1471,4612172457219889520669),(1473,9664389136),(1479,134702725243050),(1481,3579064711049407315982),(1482,3579064710499651502097),(1483,1288061931101593622),(1484,515043509127709532471063355532),(1485,104576695564622343550132250),(1488,1585329197751697487),(1489,3579064711049407315990),(1490,136905506873557),(1491,13577312604388730871887),(1492,8966176068551893532811),(1495,97318457368710),(1497,4169432588352093806640),(1499,65289927305010855409795206),(1501,100617260744872),(1503,15033172055),(1504,4612172457769041354808),(1507,9187577559523492823249),(1508,12765561280205473407007),(1509,8966176068551625236614),(1511,4612122915974116999197),(1513,309519165923820841466545766479),(1515,1360178899841269774),(1516,111225344855148633803726895),(1518,4169450606599229603919),(1519,8707921672962785788108),(1521,111611974123661),(1522,14161469587),(1523,1121529913046130869),(1524,9298276025712023183453),(1525,1139547611231781084),(1526,133603213631638),(1527,9298276039463033012434),(1530,3579082724901046706193),(1533,851278747542053002),(1534,1288072926217846801),(1536,12282380423),(1538,1085496716772614289),(1543,2951834876848101343249),(1544,4169319985712931749905),(1547,12214992912),(1550,29319698144468883715907598),(1553,7464753749122787689680940827271182),(1557,76473450479738995181469900),(1559,136354073067610),(1562,16711876725),(1563,12765709898993713274909),(1565,10469695516),(1568,1139536064882999453),(1570,14020088509751939129436),(1572,132506990485680),(1573,1139544311555875029),(1578,4612208489316651565116),(1579,14362787926),(1582,10551947481162623344671),(1583,76171477324280667164786862),(1584,138555109589116),(1585,3579082725447916797974),(1586,1139543212648243401),(1587,846779546028187787),(1588,1058449279075721355),(1590,133603213631654),(1591,2434178864865468816020628893401122),(1593,55311713847557664968933407),(1594,2150183021712667094620374800023562),(1596,1139544860908757149),(1598,16712106073),(1600,1121521666105204940),(1601,1121521666105114777),(1602,75264524660127665212891353),(1603,1139539913106604205),(1604,9335119983616638746824),(1605,1441220604597854264),(1606,1441220604597854256),(1607,139104932921525),(1608,1139539913106481325),(1612,842273747780214938),(1613,1135041812513849533),(1614,1139539913106366621),(1615,1139547610493419733),(1616,136905372663977),(1618,76171514204273411079438536),(1623,1558361475654434842),(1624,76473745663678469782593736),(1626,136905506881717),(1629,100617126535334),(1630,1121529913046393045),(1631,9335137998015148269772),(1632,1094477525197996179),(1633,1089990971155439762),(1637,139104932790453),(1638,1139547609687883957),(1639,75264044968212307621019794),(1640,1139544861915709645),(1644,1085496716369977517),(1646,116009685147786),(1647,124807120543915),(1649,106397794988025603334725646),(1650,4612122915974116933661),(1651,1116992773347090489),(1654,1058448728716075162),(1655,37782510941179012280967216),(1656,14020088505352482938909),(1658,4464548965583463874585),(1659,123314123386407213708361757),(1661,123615100291544634567647238),(1662,14020966716625669070901),(1663,117269494144196338226946082),(1665,122407096840658888262115334),(1666,1825580289944514897476308764278790),(1667,1441187618846318617),(1668,122105197422654854925770786),(1669,133605831155925),(1673,71031845175179849388621963),(1674,1058449279075868826),(1675,1085463729074946190),(1676,981904030141407378),(1680,1139547611030003880),(1681,3579082731499056414794),(1682,8670987648019868237962),(1683,3579064711052628934670),(1684,8117414157133615882380),(1685,70427603630808318149271692),(1689,136905574195369),(1690,544755278406032920444406988938),(1691,1288079523287638030),(1692,175934544551984),(1694,968374537145409671),(1695,1135011021960126620),(1696,98416425255046),(1697,8966135548799832473746),(1700,1085495065357689003),(1702,136904768397491),(1704,13577312602189237706800),(1705,76171182131347188388020378),(1706,73146875099734884410867855),(1708,11806479192865622056977),(1711,129207784546474),(1714,8707912655866718191784),(1717,1753152),(1719,16107880560),(1720,113259361722383),(1721,1491008),(1722,13825917006),(1723,15033876576),(1725,16107618416),(1727,4169401058206027431950),(1728,712734),(1729,1753118),(1731,1753270),(1732,1585335794821431325),(1733,19647110851798349423779854),(1734,1085496717980573866),(1736,1490974),(1737,16912924796),(1738,12322934001327489499150),(1739,13825138766),(1740,14362984526),(1742,111228775972070390909116463),(1744,1089970077414260850),(1745,837768498281513018),(1746,1562793056464879630),(1747,8412526042313250930856),(1748,846779546095444138),(1749,98967590600734),(1750,98967590600768),(1751,8892118868581959295122),(1752,824256600088977543),(1753,102816283992218),(1754,6862977020473640075402),(1756,9150287705671201398812),(1760,1139543212648366256),(1761,12322906976431257542726),(1762,12322906976431257542670),(1763,136905574187175),(1764,2434136757675242934504849286643736),(1765,1139547611231781052),(1766,435806883542358030672054009992),(1767,9335151511563211866284),(1768,71032730812578761746538634),(1769,1058470170803527855),(1771,103916131229862),(1772,9335115476167445512380),(1773,9298280541963685331113),(1774,1085496717980590253),(1775,134702188167317),(1776,9298276039463032750258),(1777,130304678666394),(1778,9187577550176570228888),(1779,130303873360038),(1780,119311441518758),(1783,16443531443),(1786,1982494),(1787,32342344752912628957028366),(1788,9335151509912937783469),(1790,981896331680506002),(1791,9298212923638247186507),(1792,134704335896755),(1795,133606367969458),(1796,96768768655499),(1799,626464157735231702525732356240),(1801,14362820666),(1802,1121522216330772632),(1803,6936818041062713122950),(1804,918845935957803149),(1806,4612208486566060294173),(1807,1585329197751664719),(1808,1008925627905581208),(1812,9298086833846011830353),(1814,981899631557959818),(1817,129207985979598),(1819,16175112368),(1820,601694174053664785228046057536),(1821,1121530463741468822),(1822,792729752087707787),(1823,8707921672960638042284),(1825,824254950284607626),(1826,8265069165717538734161),(1827,9187528012779088347305),(1830,9298240006267967209642),(1831,564555066033151200969620537478),(1833,1116991675178483832),(1834,13355924648408021327914),(1835,981870491076845706),(1836,1058442681200779430),(1840,118209782366361),(1842,1139541010403442861),(1843,1094477526070599854),(1844,846779546095444141),(1845,124806650757288),(1846,8412557571359201657000),(1848,8043694750228364476572),(1849,1058449279075877039),(1851,1012654900665982928595003260938),(1853,1085463728873414798),(1854,68915671624569631903293594),(1855,1094478076094898346),(1857,133603213631623),(1858,8412557571358731862166),(1859,8412557571358731853959),(1860,18777373889419200718953653516160606242),(1861,1121528812326428817),(1863,12282093703),(1864,75263934283242612441890950),(1865,9187491977930661314694),(1866,9298262511619103187123),(1867,842270998598623371),(1869,100617260589203),(1870,1657454962584387632),(1871,8670987630975357599883),(1872,9298240006267967250602),(1874,118209782366355),(1878,846779546028318867),(1879,1026919682631098536),(1881,927840490828922958),(1884,981870484633411611),(1885,10552519480646496935950),(1886,139104933011688),(1887,8265123242997524987979),(1888,32342160285471893740576790),(1890,1008905284121591904),(1892,85768014356507),(1894,827014676003959742973000204302),(1897,98967590600806),(1901,1085495067438088337),(1902,34155733486838173420216342),(1903,12322780866295170981919),(1906,1441214007528095791),(1907,1441187618913443865),(1908,133050705985670),(1910,968367938397724810),(1918,1099011913835569335),(1921,1982551),(1922,1441218405574606873),(1923,15237519564973598654478),(1924,100616455266439),(1931,12987070839973862924305),(1932,932341891634380939),(1934,1058458625931321514),(1938,136905574064281),(1939,8892393618398617657520),(1941,1085496717511073962),(1942,14020088509750865256508),(1943,8966135553199758000274),(1944,100067437764742),(1950,18136064199188363872485390),(1953,37782510941179011878084630),(1954,1121528812259319953),(1961,131957033476264),(1962,788225053955334286),(1964,9335174031210750632114),(1965,6715407572583371309199),(1969,11584825526706189361181),(1970,1139547611231649980),(1975,76473745672688417816322255),(1976,1139543212648169648),(1979,842269349196734606),(1981,794830952076878642830650073119),(1982,1085497266528444561),(1983,14955417426364607916704153666395979791),(1987,792729753094332555),(1988,1288072927291629590),(1989,10551929466763308425241),(1991,824254950418817166),(1995,76473745663672971553325268),(1998,846779546565230738),(2010,136128068075627420567365118791552516448262),(2012,8855446014478036377647),(2013,4612231007314788229149),(2027,1085481872895901865),(2031,824256598142697606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084276 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c736802d018d 0x20bc196832903a2 0x214c4848225067e 0x265c6728c8d16ba) (w 0xd2c47688ad132a 0x19c00d882d130a 0x93c49183a30742 0xe841b386c31376)) (q (w 0x20b44c28939132a 0xa62053c53f1246 0x15044dd8d051456 0x3ac00f824300c2) (w 0xa6c3b68cf7049e 0x2047c481cb053a 0x29c3ab89c913d2 0x22b449c8995000a))) (q (q (w 0x233c055855f0896 0x253c226844f0036 0xec41689850042 0x277c04283a2800b) (w 0x142c78a790f52 0x26544a780ab0076 0x20b44c288ad1272 0x6bc00d88cf1246)) (q (w 0x7e64086a4800b 0x382002c00510ed 0x1bc6f14021914a 0x368450c876b0042) (w 0xca441b84ef020e 0x23b410f83cb0eee 0x4c09680670696 0x26b201dc01b105a)))) (q (q (q (w 0x378c602816d0d36 0xb46aa832f1cda 0x253c0558067132e 0x18c4dd854510ee) (w 0x20b44c2858112ea 0x18ec2e6803b0012 0x233c15a880d0c72 0x328415789230036)) (q (w 0x6bc096834b11da 0x142788f0312c6 0x84519832c8077 0x4c033834b11da) (w 0xca2030c01b105a 0xec0308da1156a 0xad4406863b0b9a 0x6c4678923055e))) (q (q (w 0x23b40968ca100ce 0xee00284f10696 0xec030c22d0575 0xee002801b105a) (w 0x18600d882d00c1 0x10f4091812107e9 0x1e7c502877b1f12 0x14142a285910f52)) (q (w 0x4c2c0882f12ea 0x12a409688d31376 0x18415a880d0f1a 0x253c055803b0896) (w 0x13c47818963035e 0x26544cb8877000a 0x248c4168985115a 0x16a2002c01b119e))))) (q (q (q (q (w 0x2141d0403b8466 0x722030c9df0746 0x18e090815101ce 0x2ac03087a90b25) (w 0x24e44ca8877045a 0x233c38c8923115a 0x26140d7894f08a6 0x14009882f1366)) (q (w 0x38f2002c82d0036 0x57408d401b801a 0x7040df84c3061e 0x341b1836100d6) (w 0x9b436a40678316 0x216229887c8103 0x29e2053c5070b1d 0x2d3205ac547056e))) (q (q (w 0x3f41b240c78a6e 0x1dfc21f40e585da 0xbb4072832881cf 0x86c17681e481d7) (w 0x245a099c32d0652 0x170c5e940c5818a 0x53635186a109e2 0x53e007800b1c9d)) (q (w 0x5460a782551a2d 0x54e1648d491a2d 0x5c613c827106a1 0x289a0c2cce70671) (w 0x36820c7c1811166 0x8ac7698acb0d02 0x16c430a81a19cd6 0x6820dcc6a50b9e)))) (q (q (q (w 0x68635285cf0b62 0x68435c8dcb035d 0x2c720d0cccb0372 0xabc71b81b991a6) (w 0x78e1b38dad0742 0x277c0f182050371 0x78e22585910f52 0x11b40f1897d0371)) (q (w 0x18c464f41b98342 0x11a45548dd9163a 0x6e665081a10372 0x78e384862911f5) (w 0x3dba0dccccb0371 0x2b7c40442138b6a 0x89648b88e1104a 0x8b6769868911c9))) (q (q (w 0x14fc1098bc70d79 0x2f7a0d0c1a10372 0x39a20dcc5eb0846 0x198437042138592) (w 0x32ea0d0c1a10d46 0x8f42ea4233842a 0x9be2f4893e84cf 0x3662138c2551ea9)) (q (w 0x146a14cc57f0afa 0xa6e351859519a2 0x5be1778e9b02dd 0x38a15ac4d70391) (w 0x17fc21e40438086 0xc4c18686528577 0x55e12a8156857f 0x2fd2172c5450b1d)))))) (q (q (q (q (q (w 0x1bc4218430987e6 0x21a446e8872861b 0x2194430886b10ea 0x4c2904339906a) (w 0x41429d84a08683 0xf441b08657113a 0xa24739434985d2 0x3d6c154434b851a)) (q (w 0xda62fa8bdc86cb 0xd7a1bbc5470a59 0x1fe446b437999be 0xf4627c85928737) (w 0x1b320bbc17706ed 0x264c74243779cfe 0xd5c19443d3842a 0x10465aa86cc87eb))) (q (q (w 0xf4e1e9827f07ea 0xfd61e987e50d99 0xf4c099807506ed 0x2d4436643d387ea) (w 0x168c5b643d387a6 0x97412f8c6d19ba 0xfd4072876e87eb 0x1dba20bc3d31d06)) (q (w 0x258209fc13f0282 0x26cc1e9813f0d06 0x31b4366413f882e 0x974037841087a7) (w 0x2b8c09f4411827e 0xc4c6e344118822 0x27042088285022a 0x9741bb83d3042a)))) (q (q (q (w 0x2f2441e413f827e 0x241a1bbc835108e 0x1efa1e9c9730302 0x215a208c1fd0c2a) (w 0x1a0400244179506 0x11063ab8ee4883b 0x291a023c04702cd 0x38a230cf71047a)) (q (w 0xcd46c540418082 0xaa411a8a06866b 0x4e44f5446984be 0x59c065816488db) (w 0xb0c4e98bfc8197 0x13ce4e187d28953 0x1b8448e87b7100d 0x2f744354509883a))) (q (q (w 0x7640568ee88a6f 0x8ca0adc02b02b6 0xb8c17781b5047a 0x14262848df48abf) (w 0xf9c06745a986ce 0xbbc0da85d70762 0xb2411540cf85c6 0x16f61718a11054e)) (q (w 0xc9412e8aed019e 0x3a441a0455f8abe 0x5040fd45bf89c6 0x6b40ea45c783d2) (w 0xa1c1b186c301b6 0xe2401083310512 0xae437240db85c6 0x175657d81b8835b))))) (q (q (q (q (w 0x3cb224ac49512e5 0x254a2efc3a114ee 0x17864db88111822 0x37d22f4c4291c31) (w 0x161437045f985de 0x201c4b7809d0d36 0xb4420e824908ba 0x1a429f85b70522)) (q (w 0x1b0c109816d0326 0x18541c48257066e 0x9222fdcaed03fa 0x17ec1158ca109c6) (w 0x2bb42e382e305de 0x9742de45fb8bf2 0x17ec13182288b7b 0x50a114c5c705de))) (q (q (w 0x16fa2fdcc811906 0xbb42fd85bf876a 0x173419285bd000e 0x2bb41778229036a) (w 0x1fa2ffc5c705c6 0x7d42c8841b0dda 0xcec3868a63034e 0x1fac3f4814b067e)) (q (w 0x1abc62a8e1d14be 0x25fc426855706fe 0x26a4450898b1052 0x92409e841d123a) (w 0x16dc135811f105a 0x17fc44d86a30cb2 0x8ac12b85f900ae 0xb8c11481b50b9e)))) (q (q (q (w 0x171c57685bd05de 0xdfc52f407f864a 0x24744d4884d100e 0x3a520d3c41d0297) (w 0x22ba114cb690b92 0x106e48b89830ace 0xa1411582cb0a11 0xbbc09f811f06ce)) (q (w 0xa941718aed00fe 0x142619285c704ba 0x114c20e8ba310e1 0x1a9427886e106f6) (w 0x37d22dec23d0596 0x1b841bd845318c6 0xa2416386c30a7e 0x5b42de822b019e))) (q (q (w 0xa942848e1718ce 0x1c192811f05c6 0x171c12e813f15da 0xa9603f82ef0b02) (w 0x1bc05685a913c1 0x171c003811f054a 0x4fe177807f027e 0xc9417785a51d3d)) (q (w 0x1c0a1813f0b8e 0x129209fc2ed0b8e 0x15f409f42a58976 0xbb42e380070286) (w 0x4f40fd413f8b6e 0x157c2e3413f827e 0x704009811a83f7 0x2bb435285d31882))))))) (q (q (q (q (q (q (w 0x17ec2b88066894b 0x1ac6e7866b094a 0x62c19b836303fa 0x19e576800718d2) (w 0x1c2fd83af0b7d 0x21c46fb884c894b 0x142620e845d12de 0x1b841bdcd7106f6)) (q (w 0x7542c080e30abf 0x8f411f80130286 0xbbc30c84350456 0x171c00382e305da) (w 0x1fc09f829315da 0x157a071c6a508f2 0x1bc0c985a981ba 0xd8c144828f07d2))) (q (q (w 0x38c05f861f0776 0x1a9423c86a30cd6 0xa4c1718067094a 0x171c03f8aed027e) (w 0x8aa05fc2ef05da 0x2fc648860d1c8e 0x1a8c33586a50d86 0x4fc14982e3094a)) (q (w 0x2fe17685c715da 0x16a2063c263018d 0x38e352823d047e 0x21d44d5869b12e5) (w 0x260434d89688b53 0x16a62d48bb310d6 0x2ac43a8bb310d5 0x1ddc06d45a98b52)))) (q (q (q (w 0x9ba06dc2e30456 0xbbc16c80db027a 0x8ac14882af0b52 0x1a42ba842b01c6) (w 0xd8c0b6806f0326 0x1a942e1866b000e 0x1a8c35a80c70a7e 0x19c05f8aed094a)) (q (w 0xb8c03f813f0526 0x36e17785c705da 0xeec2ad8b630abd 0xcdc11e85d3047e) (w 0x31c06d807106b6 0x1a9433580bf0d6a 0xbbc03384a50d46 0x2bb42e382e305da))) (q (q (w 0x19e03f813f0526 0x1174366814d1351 0xa4205fc91b083a 0x2fc37040c784ae) (w 0x19c03f853f16d2 0x130c08d40bf85de 0x7040df86a302ba 0x36e17182ed0452)) (q (w 0x62c06d806b06c5 0x38e03385c7017e 0xae20a6cb0306f5 0x5b403785a901c2) (w 0x1b8423f814d06c6 0x138c57b8ca5076a 0x4c0a181d50b02 0x8f42e9823f01c6))))) (q (q (q (q (w 0xa4c2e3800705da 0x6d42e1807f027e 0x386177806705c6 0x2194488810f14a1) (w 0x1c545798d9c81c7 0x254c4a181c90306 0xae2087c865129a 0xabc06381d50c36)) (q (w 0x1a457b810f0b52 0xd8c0b6806f0326 0x95c2e1811f027a 0x2b1c781845a818f) (w 0x1c0da80c70286 0x62c04480da818f 0x2fc070822b018e 0x171c17182ed05de))) (q (q (w 0x19c09f8aed00fe 0x31e29b8874817f 0x329407184f1034e 0x3741da82b91ae2) (w 0x8f42e9823f0c46 0x17d423c80cf03fa 0x1bc03b8069169a 0x2fc1318c6906c6)) (q (w 0xbbc03381b50b86 0x4fc2e3811f05c6 0x1d841d0406780fe 0x1d5c31580bf9242) (w 0x36e38a89c915e6 0x3864db82b7124d 0x19e177882d00cd 0x1c00985810285)))) (q (q (q (w 0x330c15286a281c7 0x33e5a280ce829b 0x25fc43880ab0a11 0x16942f686e1083a) (w 0x38c35180cf0d6e 0xd5417682e30526 0xbbc2e3813f00ce 0x2b6443140cf80fe)) (q (w 0x60e43a886510d6 0x260c4288b3912e5 0x27242208916834f 0x2502114cf890826) (w 0x8a442189431672 0x2d443441a7834e 0x21d44358863106a 0x47c06784f1034e))) (q (q (w 0xa4c03380e306ce 0xbb42e3807f027e 0x21ac2948182816b 0x60e76e86e0819f) (w 0x10743ab8ee51239 0x60a0d3cf891392 0x254c4a089430a8a 0x170c06786cd034e)) (q (w 0x38c05a838b036a 0x19c1b3811f05c6 0x171c03f813f0526 0xbbc41682ef05da) (w 0x2d6294886a80cf 0x21a4071c2b70bbd 0x21d4435886310f6 0x24440718940827f)))))) (q (q (q (q (q (w 0x38e4a689531286 0x20d443d837f027d 0x39144c1418390c6 0x2d416d41a79016) (w 0x2194435886310f6 0x16140a1422990ea 0x1c392826f8026 0xc942e380670afe)) (q (w 0x13941e6429185da 0xb662178448854b 0xebc1ff82a500f6 0x201a152c0070bf6) (w 0x107448e887114be 0xffc03d808705b7 0x1a9446985d30776 0x16dc1b3811f054a))) (q (q (w 0xd5c57683371666 0x171c033829106aa 0xb6a03dc2ef05da 0x2dc1b185b706ce) (w 0x1ec0378071015e 0x19c2e3811f05de 0x7ec14c826e80e3 0x1c033843900e2)) (q (w 0x354a033c2ed0b8e 0x6ba038c2631646 0x87c196407b85de 0x2be2e781b4810f) (w 0x2bc0038067010d 0x1202043c2ef05c6 0xedc34f85b10b32 0x14244bf41af8766)))) (q (q (q (w 0x160437081fb883a 0x2b7435181610a42 0x19c0eb84871d2a 0x173431c882d05de) (w 0x6d46f18053012e 0x36bc1648a3b1a2e 0x27fc0d780df04ee 0xbbc057808704ba)) (q (w 0x1c03382e305da 0x19c196405380f6 0x21e17787c900f7 0x2be489857d0189) (w 0x17b2029c053010d 0x161402c408784be 0x14c446340df8b02 0x2120d7c85b0c9e))) (q (q (w 0x2892137cbdd0b72 0x202a148c67b08be 0x26da152c44b0c72 0xb6e2c8895308a6) (w 0x18e444343378d5e 0x151418443578896 0x13dc541856e86f7 0x255c424886b12d2)) (q (w 0x21221d9c8fd104a 0x26044c4894313fa 0xede57b88fd12d2 0x214443a80ab0929) (w 0x30da1ffc94d136e 0x29f44e48175056a 0x1a1c3ab8871056b 0x9ec25a8c6e8857))))) (q (q (q (q (w 0x68c3958cfd0d62 0xad438387e3034a 0x2284438898b02ea 0xdfc5be83a1045e) (w 0x153433e86870d06 0x68e343842b123a 0x3cba0d2c2c70b6d 0x9ee1778b6d17ca)) (q (w 0x33b43a2821b0141 0xbbc26685a3140e 0x198c77e42b59e06 0x25b45d48a0119ba) (w 0x252411b87cd0142 0x22ac1948e67100e 0x2740558c6d1d06 0x13344e2874510e2))) (q (q (w 0x16bc78182ef0d0e 0xad42db85a3012e 0x2843a2409d812e 0x9ec78184cd1d06) (w 0x21c215ac4cd1e06 0xfd408f85b7142a 0x90c636820b0652 0x9ec04e82b516aa)) (q (w 0x3c0c26686f505de 0x2760d185230d0e 0x1fb419584df1969 0x147435242b585ce) (w 0x1a1c04e89028657 0x136c1df83f8813b 0x1db435684fb0bba 0x14bc2a4854b0cbe)))) (q (q (q (w 0x1f5c00184911486 0x9b436a81e10ef2 0x322c6468d07045e 0x2b3c54e878b0eae) (w 0x2dac38887131392 0x19f4341868b024e 0x3722001c36f0302 0x322c6468171045e)) (q (w 0x272454e87570d5a 0x228433e868b0e22 0x5c61b786871316 0x19640b88a1d13ad) (w 0xd4400188291e4a 0x22842668d87138a 0x25fc0c0898b1266 0x1a1c48e836f007a))) (q (q (w 0x1cf43a3417185ba 0x8bc17e834505c2 0x2dac6458c8d0256 0x27c438b875713ae) (w 0x1a0c34581710e9a 0x1a1c48e81810cfa 0x112c1ed876c82e3 0x5a42ce86d30072)) (q (w 0x15242a5805f0b86 0x14bc195851d0a7e 0x4bc26b88291486 0x47c26c812b09aa) (w 0x1e5c51389d716d6 0xd3c3a6874b0e2e 0x262c49988a102e2 0x271401e897f0302)))))))) (q (q (q (q (q (q (q (w 0x1a1c48e836f099a 0xd44001834e8073 0x20a45b587110e96 0xdbc3a2803903a6) (w 0xf44bf891d0346 0x24cc45084cd0302 0xe343898b10e2 0xe66d382151181)) (q (w 0x1a1c2bc80031351 0xf620b8b968007 0x14b41bb837512f1 0x1c443a58acf069e) (w 0x79a02fceb91d76 0xc9a095ce7f0f7a 0x173c31d407b80f6 0x5c610c807a825f))) (q (q (w 0x193a0f0c5b30fdd 0x37c0d7426d8cc2 0x4ae262812a835f 0x21a17ec54d15fd) (w 0x38dc27940878696 0xd2e28a8420868b 0xf020efc1df18e9 0x80c0c64107820e)) (q (w 0x13e1d8804e831b 0x256a1cbc201072d 0x97c15443bf83fa 0x13e23d804e8783) (w 0x39aa1dfc2c7077d 0x2a621c2c389070a 0xdac0e643db8326 0xe161c286c086d7)))) (q (q (q (w 0x22fc27f83f10ab1 0x14bc3228e5487e3 0x2ac41c85b687f3 0x16435e4417812e) (w 0x1662da85b3132e 0x2552210c11f0d75 0xaee15d843f0786 0xf0e1948421064d)) (q (w 0x3a210cda50a59 0x1bda215c46b1c66 0xf443844419d72 0x303a22dc84d1352) (w 0x10e44b48ebf0302 0x1176102851a8873 0x1174351866308ed 0xa1431c820508e2))) (q (q (w 0x35643f9445d851a 0x1c5c3ab831f0dd6 0x35c41a7874d13e2 0x1fec52f886088bf) (w 0x87c196811f08be 0x7640dd816d0032 0x4c5dd82dd0b02 0x252222fc5b7018a)) (q (w 0x1a1c48188071622 0x1a1422f82470e76 0x46c3c683bb163a 0x198c6c680c50026) (w 0x9fc1b382051bde 0xa3414286390516 0x16dc178845d072a 0x7f45dd82030e06))))) (q (q (q (q (w 0x342c26e8340872b 0xa5421e43418c9e 0x1b6c3bd8c8d069a 0x164c3d4879f13be) (w 0x26a44bf89031292 0x27ec28582470d0e 0x168c2f783ed0886 0x16dc22580c50682)) (q (w 0x27cc202429589e2 0x245c48f88f305ca 0x287a1a0c927122a 0xa521a6c2470006) (w 0xb7413f8367040a 0x117414682850c72 0x7f45dd82030e06 0xa562e683950d46))) (q (q (w 0x25bc2c281b70dc1 0x1ea4502841d0492 0x13bc12441b78b1a 0x2bdc0a681b709e2) (w 0x246c17d82ed00ce 0x28d41c388ab0b6e 0x22ac41681fd00f6 0xa1431c844b052a)) (q (w 0x19e0fe8bbb051a 0x18da0dbc44d07f5 0x19e033828d050a 0x1c0c557834517d5) (w 0x7f410180670712 0x2522033c28d050a 0x1a1c6c1897f183a 0x193c26e8247052b)))) (q (q (q (w 0x8144fd85ef0b46 0x1a74278844b04fe 0xa1431c85990c6e 0x2b418e42ed851a) (w 0xbb425b84870ca6 0x25c31c8599088a 0xa3414286370d3a 0xc76343876885db)) (q (w 0xbb21a2c4391009 0x9fc68b82a70436 0x2ea176c28500ce 0xc9432b43958f1a) (w 0x1a8c331839487f7 0xfec27743958436 0xfec2748b7487f7 0x39c4a443fb8d46))) (q (q (w 0x1a1c14a84d10e2a 0xca408f8d81039a 0x91c2c3853d1c02 0x11dc2d1868507f6) (w 0x6c51d80730776 0x198c51b8f27072a 0x312410282ed0d46 0x345c04b82a70436)) (q (w 0x19c31c844b04fe 0x2db2039c285051a 0xca474b81eb19ba 0x86c03982ef01d6) (w 0x19c142827f054e 0x45c752824880e7 0x1fc153821b01cf 0xa1413f807f1d2e)))))) (q (q (q (q (q (w 0x4ca03fc07300ce 0xe2403f832900a6 0x119405d407f80ce 0x9240838c8108ea) (w 0x18e46248d17040a 0x9fc153821b051a 0xbe40068067050a 0x1cc03f82030652)) (q (w 0x46c0dd81fa80ff 0x9242438e610dc2 0x6c05b89c302b6 0x80c073800d13fe) (w 0x25c10d828b040a 0x17b403f82a7064a 0x345c03986390b4a 0xa1413f828d00ce))) (q (q (w 0x6c28782488037 0x7ec0d0401b80e6 0x1a8c2438c9b071e 0x16942f6801b105a) (w 0x18e468b809700e6 0x19c142827f051a 0x6c05680e68037 0x1fc15383250436)) (q (w 0x19c039827f1a2e 0x345c31c8445050a 0xa1413f8067051a 0x6c03982fa8037) (w 0x1f3c10389808037 0x2a741a8867f0496 0x19e0e587110e96 0x25c44a08b131229)))) (q (q (q (w 0x39e218886080ff 0x19c38b85551521 0x1ccc2128eb91d76 0x15f42c28af701ce) (w 0x4ce2c084cd015e 0x109475c85a300cd 0x15f457b80e70e66 0x16dc26680af0b02)) (q (w 0xd0c41540678b0a 0x138c1258aaf135e 0x2bc5488351073e 0x17d4313415b899a) (w 0x56c1b3836d0d86 0x1c5c3a587b50eae 0x3ae475d87111392 0x37c2c08585061a))) (q (q (w 0x56e26680af0afa 0x92c1f985470f0d 0x21cc41a88611d92 0x686432886910d6) (w 0x2bc0d0815b00cd 0x16042be85b7099a 0x206470f40678b0a 0x3d9442888491086)) (q (w 0x381a0adc36706da 0xd3c54882dd09d2 0x15f406f858502b6 0x244400b810c82b7) (w 0x1f3a00bc915122e 0x1ccc086cabb0b46 0x1e7c00b815b15ee 0x1c5c3a58acf153a))))) (q (q (q (q (w 0x3ae475d87111392 0x15f42c28339061a 0x2a74086415b8b02 0x3aec388874b159e) (w 0x5c07387331d72 0x3df43f940e795ee 0x112c22a85f50b6e 0xdd42108b7f084a)) (q (w 0x20d44308ec907e6 0x21a4435887310f6 0x39e57b80e710ca 0x29e43580a710f1) (w 0x4365f586150ad1 0xce453e879f014e 0x21cc1f9834702ee 0x21ac41a854710ca))) (q (q (w 0x43443a417790d2 0x29e4358ba1014e 0x21d45d385c31d79 0x3d942fa828d0ad2) (w 0x4363d18af317d6 0x5b4539824316a9 0x171443841a18bc6 0x21d443c8865018e)) (q (w 0xd9c7828862818f 0x68443041bb8d86 0x21cc0bb8a5307e6 0x6ec2fa80c70c0e) (w 0x2bf408688790a0e 0x1ea43cf89df14fa 0x20d42a38865014e 0x218a053c86910d6)))) (q (q (q (w 0x31e2a388791f76 0x158c26e8efd10c1 0xb944c686590d46 0x21a42be886b0a8e) (w 0x20d4431837f0b02 0x2a7461a872a821b 0x198c08c41778f42 0x30143e285a3092e)) (q (w 0x115465087f31b56 0x2e842c888750896 0x4342788cb502ee 0x31c2a3886510c6) (w 0x161406f80a710f6 0x21a42be886b106a 0x29e6c888150b02 0x8aa063cb2508d1))) (q (q (w 0x31c6e8410d9436 0x18e471685ee818f 0x182c12a8a3b0592 0xdbc7bd8c8c8233) (w 0xdbc07a8a2682ef 0x68658f80ec81eb 0x2f7a0ddc0711ba1 0x3a8415441fb8c46)) (q (w 0x18d214acb250517 0x18240dc86390666 0x19ec0a542ed9abe 0x29c02a802100ba) (w 0x13bc00985b7023e 0x1c41e582a90382 0x34940038b251646 0x7f4144828d0506))))))) (q (q (q (q (q (q (w 0x37c311847f0f22 0x15f46258cbd05ba 0x2f7c24b864f0992 0x22741da85850b02) (w 0x285a010cd0b0762 0x13bc08f867b08b6 0x52e0e083cb00ba 0x34940368dfd000e)) (q (w 0x16042be85850be6 0x2c8c035814a85f3 0x161417c8265000e 0x2f020a5c2930afa) (w 0x2d443c88610686 0x8ca17cc81510f6 0x52c2db82fb859a 0x312c06f82ef0726))) (q (q (w 0x193c26482dd197a 0xec444e8107092e 0x84305842b1a16 0x16042c283b517be) (w 0x208c09288de8043 0x32f401089c68297 0x1c947988da88043 0x112c3be425d84ba)) (q (w 0x271a1cac5910ada 0xfcc39443fb997a 0xa444e789a90a8a 0x1acc3d044058cf6) (w 0x15140c0836f072a 0x285c2028977137a 0x30c0aa81290e86 0xd40038b18872b)))) (q (q (q (w 0x4f427783cb005e 0xbbc4ee83950026 0xec42be858507f6 0x227465e8d0b076a) (w 0x8424b864f0cb2 0x2a5a010cc4b0b02 0xe5663086930e66 0xfee43d83fd1575)) (q (w 0x66c0cb80690385 0x16dc0558066832f 0xa5c0de4405814e 0x206c1a1890a852f) (w 0x193c34e84ee8687 0x2341c381c0883b 0x10c67bb85b6884b 0x15142958a850c8d))) (q (q (w 0x1b0a21cc94112a6 0x200a1c4c3891cca 0x1fec3fe881119de 0x21ec67788628887) (w 0x23da22dc86910c2 0x117643289410302 0x17e2288d7100bd 0x10140538a3f0cb5)) (q (w 0x4c2c28af7076e 0x16042be85b7018a 0x250c0bb88f6876f 0x151467a44659282) (w 0x207c2a38cf488d7 0x25044a189511086 0x4c2db8405018a 0x11c62be85810b0a))))) (q (q (q (q (w 0x11d675c8b771d75 0x241c41e81750645 0x23dc47d890d120a 0xeac06d8eba8647) (w 0x70415c8d710306 0x2c8c59289650236 0xa3c692800d00e2 0x17d4146828903c2)) (q (w 0xebc1f083e917be 0x4c2e181fd0bae 0x2ecc42140db8b6e 0x10640a58adf02ea) (w 0xae46b882a30e16 0x17a452b80948307 0x7540c18d2b1606 0x8f411f82430b86))) (q (q (w 0x16dc0098af7014e 0x36c2158e4d0baa 0x16142be80df0042 0x2bcc61140958b02) (w 0x2e843cf87a30ef6 0x35dc20c8d750307 0x2f7a23cc5850afa 0x37423fc08f0f22)) (q (w 0x382240c0971ae2 0xdac538814b0a8a 0x1494583448788a6 0x1cdc502829f0396) (w 0x17ac2fa8ba70fa2 0x2d4032848707da 0x35dc240841908f2 0x90c11f823d012a)))) (q (q (q (w 0x36c72685d50856 0x16042c280130b6e 0x170c2be802101be 0x734292814a812b) (w 0x2e9c3e88a050396 0x36e1f685eb0bea 0x228c0a5854507f9 0x35dc22980db06d6)) (q (w 0x35ea06dc0b51af6 0x19406d8d770306 0xd9206dc57d0b02 0x36a0a5c42b04aa) (w 0x10662c285810376 0x472199c3331d41 0x12a223ccddf1536 0x23f4402836f0302))) (q (q (w 0x250c4c48983148a 0x12060e8886b12d2 0x26a448684b1124d 0x1f9c0e384878a8a) (w 0x3d449044918306 0x12564db8973120e 0x124624a84911ae9 0x219405a818310e9)) (q (w 0x11e40e884810922 0x1064776816702d2 0x6ec24d857d0042 0x382404b85850b02) (w 0x8e411f88cb1c9a 0x254199814b03fa 0x160471985c30d3a 0x305a04ac49b0b0a)))))) (q (q (q (q (q (w 0x60e6c88d75013e 0x8fe21a84290bd5 0xcce04b80dd0305 0x8fc19982cb0305) (w 0x357c12a8eaf0baa 0x161471986a51902 0x8ec75741838b02 0x28cc6af82ab04aa)) (q (w 0x292c0c18c810a22 0x160471980970d4a 0x16e447341838b0a 0x35ec50280851482) (w 0x164c3d48d910966 0xcce2298d7a810b 0x10640328d77010a 0x15f43528a4b09e2))) (q (q (w 0x127408386568833 0x60e0c18418820f 0x6b220ccb3f04c9 0x163c3d487370082) (w 0x1cdc597404183aa 0x8d411d87a9006e 0x2bdc020858f055e 0x2f2c1ad811b0382)) (q (w 0x195c20c82f306aa 0x13c426e84e309c2 0x90c11f8d770d4a 0x7f472685d503f6) (w 0x8406f85810b0a 0x60c2db857d0026 0x36545668ba08083 0x2ac6ba423b80ca)))) (q (q (q (w 0x35ec57b80a70476 0x2400c811b0382 0x8406f85810b0a 0xd6e2db857d0026) (w 0x13c4032808501b5 0x3740838d711016 0xd6c060805512b2 0x6e45ef83ed075e)) (q (w 0xa041418d77119a 0x96413e827f04b6 0x10ac2db857d0026 0x7a02ac5810b0a) (w 0x60c02080551abe 0x16142c08e33012a 0x5c47574041938e 0x34940f38c5f04b2))) (q (q (w 0x38cc03882ef16b6 0x2a7435583fc80ab 0x6b415c87310e16 0x29c0ea82d71ae2) (w 0x2c8c59281c115ee 0x9941c9823f0bea 0x37c2ea81fb1c7e 0x15f4009811b0b6e)) (q (w 0x840208aa500aa 0x21612185810b0a 0x1c2c567844106ed 0x35c40d682b90e62) (w 0x29c0ea83af1732 0x6e45ef83ed15ee 0xa0c466819b0382 0x9f413f825b0502))))) (q (q (q (q (w 0x37c121808503fa 0x15f4009811b0b6e 0x840208aa500aa 0x1172042c5850b02) (w 0x25656f83d30f4a 0x2540e58a5d0bc1 0x29c0ea87631ae2 0x17d414681c115ee)) (q (w 0x2c8c59283ed00da 0x17b475081fd000e 0x2147268d250be6 0x16dc08d80c500aa) (w 0x37c2c085850026 0x104552857d0042 0x1aac16d898880ab 0x1c444e48a9d0f3e))) (q (q (w 0x3aec37c81ca810b 0x8540a0832c812b 0x98421581e70183 0x2142fa85ed04aa) (w 0x36e2c085850afa 0x263c21582550515 0x78c04a811f012e 0x10455280a701b6)) (q (w 0x16142c080550376 0x41e591819a81b7 0x15f42c08af701b5 0x55e0ab839281b7) (w 0xa5c0ec847f0381 0x15f408d80db0307 0x2a94083802101be 0x16142c081bb02ae)))) (q (q (q (w 0x349206dc04100aa 0x263c2158255052a 0x15406d813d020f 0x1062c085850082) (w 0x1560dd810705e9 0x13a402a40db8026 0x196432785850b02 0xbbc4e340558082)) (q (w 0x6b20abc265020f 0x15b416b87a90e6e 0x27740c18af703aa 0x1c45918b250726) (w 0x90c351823f02ae 0x194472685d503f6 0x13a406d811b09ba 0x842c285810afa))) (q (q (w 0x1542db864f093a 0x55e06f80410cb2 0x1c410f832d05e9 0x15432784e9000e) (w 0x55c0fe80410cb2 0x7545cc805e80e3 0xfb41d78af7014e 0x23340dc8bdf0382)) (q (w 0xa0c13e82810032 0x34945fd81f904b2 0x16dc0ab81fd00e2 0x127406d811b00aa) (w 0x193c16e848b09d2 0x161402086590ca2 0x8406f857d0b02 0x79c0b886768083))))))))) (q (q (q (q (q (q (q (q (w 0x10aa02acaa516b6 0xbb45ef860b0146 0x16042c280411c66 0x83c05584ec80e3) (w 0x1da44468767102e 0xbcc32b40a39102 0x1cdc5eb40db893a 0x2f46b887a9006e)) (q (w 0x13a46bb804f0602 0x2fbc02483c909ba 0x36c05180710776 0x3494132824300aa) (w 0x2f7c305842b0042 0x16042c28e3305da 0x1042db857d0026 0x1263998474806f))) (q (q (w 0x35cc6b88451014e 0x139c02783931446 0x37c6a1848b09ba 0x16dc5ef860b0856) (w 0x38cc02082ed0776 0x84006811b0b0a 0x98c121857d0026 0x114202ac581006e)) (q (w 0x139c0278d710092 0x16042c2848b09ba 0x1c600f8bee8093 0xe4c0e080a70092) (w 0x98c0358055018a 0x2c8c2db80df0486 0x15f4009800d0236 0x8401b83bb0ba2)))) (q (q (q (w 0xbb45ef860b0856 0x1042c085851c66 0x139c027805e8093 0x2fbc16e848b09ba) (w 0x2bdc053801f1bc2 0x37c5d483930382 0x3408d8b230b6e 0xeec2e8857d0026)) (q (w 0x2f7c305842b0042 0x16042c28e3305da 0x17cc03683ed0082 0x902024c0370092) (w 0x13c028863307ca 0x15f400984dd09ce 0x10ac01083bb0ba2 0x38cc1768bdf0c16))) (q (q (w 0x88c02085810b0a 0x1c401b80070092 0x10ac01083bb0ba2 0x38cc1768bdf0c16) (w 0xde2c085850082 0x19dc2e88af10d49 0xb3401082f50776 0x182c2158037018e)) (q (w 0x10471982ed17be 0xb3411985850b02 0x2f7c305842b006e 0x16042c28e3305da) (w 0x8d46f440378082 0x1266ed80419942 0x2c2a028c2350659 0x2fbc274805115ca))))) (q (q (q (q (w 0x43a024c1fd0092 0xadc6a8405588ba 0x106c02a80ab092a 0x8a4375871515e6) (w 0x2fbc06286a50b86 0x47c27184e90b6e 0x1614636832d0072 0x8040fe857d0b02)) (q (w 0x17e01080370092 0x252c4a983f71299 0x10cc49489451286 0x20c0ec406b8156) (w 0x32340de81c1110a 0x1d5c0e5831f02da 0xa7439a89e90e2e 0x1c624a898280db))) (q (q (w 0x19c03882b700d9 0x16141c9822900d6 0x31400980df0b02 0x46c364857d0b6e) (w 0x82c10c82150026 0x1240fe8aa50afa 0x2db2024c021006e 0x8f402f406d833a)) (q (w 0x138c2748bef0d4a 0x12419680490042 0x17e1f58a028093 0x7646b882970265) (w 0x2f606f857d0b0a 0x7646b881c300cd 0xa1c14282d10b6e 0x37c2be85850592)))) (q (q (q (w 0x36ac0bb8dac818f 0x22dc6d184d31d8a 0x4c08d80c6821f 0x66a063c57d0592) (w 0x1aa4315413380de 0xa8c2d48af30cfe 0x1bac15b871514a2 0x31411480ab00e2)) (q (w 0xab43e285b700aa 0x66c03a813303b2 0x1560e081c302da 0x2440ec819b1a69) (w 0x1c203ac08d0112 0x4fc04b8a51056e 0x117c6a08965018a 0x175c15383e30b6e))) (q (q (w 0xd9c039828504fe 0x15f42c2807500aa 0x1b42c0803701be 0x8ac552811b023e) (w 0x193c32c804915c2 0x195c35287770b86 0x842748bef09c6 0x1561968141027a)) (q (w 0x16042c280e702b5 0x94c15640738afa 0x1cc04b80899632 0x2b3c1fd8aab080a) (w 0x29c0f187110e96 0x8ac16e805515ee 0x4f42748ae10cae 0x1614036832d023e)))))) (q (q (q (q (q (w 0x1242c080370afa 0xc94274865680ab 0x4fe02a832900db 0x2bcc05f869702a9) (w 0x1e8c40582af13be 0x140c68b82a90f52 0x8aa05fc3bf04a6 0x45c05f814183e6)) (q (w 0x27741db805d0436 0x161426e8e010d46 0x15f40ea858115ee 0x17616e8073012e) (w 0x1e2475c87331619 0x345c1548323055e 0x1e7417e8884817f 0x1dcc5448895111a))) (q (q (w 0x86c05f824304a6 0x35c43e2806a817f 0x196405f85b7018a 0x2b843278bef0456) (w 0x25c09f82dd00ba 0x842c280a700e6 0x1540248aa5006e 0x1762be858115ee)) (q (w 0x292c1f4864b176d 0x19dc1a58e610a2a 0x86c03680210b0a 0x1ce02a857d0026) (w 0x134c75987330db9 0x4541ec88b71b46 0x18ec7c382531c72 0x34402680d30bb2)))) (q (q (q (w 0x5940b38a9f03ae 0x193c0f2848b09ba 0x4c10d80730ca2 0x161457b811d00ba) (w 0xdc010857d0b02 0x1540368049154a 0x27c5a1831e809b 0x4a43a18a0515e6)) (q (w 0x16443d487a31382 0xb1c405844308b6 0x1764ee82af021e 0xa42039c2530281) (w 0x115c4db40bf8a8a 0x254c4d48979121a 0x17422d8be9017e 0xb1c68b880b0886))) (q (q (w 0x277415482af021e 0x2fe1f9818e80bb 0x21ec4bc890d1362 0x63c06140d192a6) (w 0x18740948a1707e6 0x241407a891e81a7 0x344069887312e2 0x2774039805d012e)) (q (w 0x193c0f2848b153e 0x160401b85850ca2 0x4c10d8049154a 0x13ba02ec0550afa) (w 0x1454525864b07be 0x86c02e86771cc2 0x842be85850026 0x2cc202ec05500da))))) (q (q (q (q (w 0x1ce0e182970266 0xaa40e082530335 0x3d444240d39662 0x2a2444a87671112) (w 0x43e04b80ad1132 0x45603a82c701a5 0x47634f84dd15c1 0x1cc0ec810f0229)) (q (w 0x29aa039c0750436 0x8a40358071056e 0x1f140e08367022b 0x3140038019017a) (w 0x1d403985b7043e 0x16042c2811d0dd2 0x1242be803701be 0x46c02680550416))) (q (q (w 0x2f6552802100ba 0xa1414687bf0229 0x31400c81c106ce 0x1d403985b7043e) (w 0xdbc23540738416 0x368c2698dad1ca6 0x277403988b7104e 0x13402e811b017a)) (q (w 0x8406f857d0b0a 0x1245528581006e 0x1540368bed00aa 0x13bc32586a28093) (w 0x13741f5404d9902 0xeec0268bef04ce 0xa241af8485086e 0x9447bb8213050e)))) (q (q (q (w 0x37c2be85851cd2 0x2b0202acb31040a 0x1e8475c87890e66 0x2bdc05385910646) (w 0x46c6bb80d31016 0xa0406e857d01be 0x1a943c983e306ca 0x246a1848b09ba)) (q (w 0x15417a86590cee 0x1614003840f0062 0xdc10e80350b02 0x884013802d0042) (w 0xfea02ec1fd0092 0x1e8c53e8af30fee 0x35ec6ba88e90f3e 0x1fdc2f240738b22))) (q (q (w 0x2bcc6bd8d750736 0x25ac39c40758f46 0x3442438553125a 0x2f6257809f092a) (w 0x164c05e845d0871 0x1f9c03ac20700ea 0x12044058073016a 0x514023816908f2)) (q (w 0xd9414080dd00ba 0x15f42e1868f099a 0x1a943c983e3079e 0x246a1848b09ba) (w 0x15417a86590cee 0x1614003840f0062 0x9c01680350b02 0x1240fe821d0442))))))) (q (q (q (q (q (q (w 0x116a02ec021006e 0x202c221807300ea 0x11c0b484790902 0xdc2c284cd028a) (w 0x137424586590b02 0x19dc34780091a86 0xf3c010804905ea 0x2bdc03940478afa)) (q (w 0x46c6bb81c11016 0xabc14382c7008e 0x37c2be879300ba 0x137435285c30032) (w 0xbd433b80091a86 0x1614003840f00aa 0xdc0188027006a 0xb459880210b02))) (q (q (w 0x7f4024821d0442 0x305c18481c6808f 0x1766ba8d9111d2 0x34403ac545038d) (w 0x2d43f38d75013e 0xd1447e405d80ba 0x17443589431302 0xb243e286170896)) (q (w 0x350c33b848b008e 0xd4207805505ea 0x240188027005a 0x161410e8221000e) (w 0x160401b80210afa 0x16da016c1fd0092 0x25c6b880318112 0x35dc3e2805c806b)))) (q (q (q (w 0x1cc03a8d92808f 0x16042c28d77008e 0xbd433b80370afa 0x11e2e180210092) (w 0x2407f83df0839 0x11c24586571a86 0x12417a86770b0a 0x3b941a040478042)) (q (w 0xa1413f83650b6e 0x7f404881c106ce 0x2bdc62283fa80ab 0x76414b405580aa) (w 0x35ec3e2803501ce 0x277c53e8a9d00aa 0x23a43d4879f0f42 0x320428a8d770b26))) (q (q (w 0x37c2be858509e2 0xb41028581006e 0x8417a86770cb2 0x28f432b80fb05ba) (w 0x4ca02ac0491a86 0xcdc2b3405d947a 0x27240428a9d0f3e 0x1ac01840738e22)) (q (w 0x1ccc0398095012e 0x2bdc19c83230f12 0x1f1401a80e68063 0x15f42c085850062) (w 0x19dc32c802d006e 0xc6010804905ea 0x46c004800d0175 0x195a006c1d9052e))))) (q (q (q (q (w 0x9fc24e81c101f6 0x23405882a7021e 0x17406f857d058e 0x202c02340358b02) (w 0xb240df84811496 0xbd433b8287050a 0x17401a800d0092 0xdc01680890b02)) (q (w 0x15f406f80210062 0x202c240406b8b0a 0x292c023844b1586 0xa9c13f8281037e) (w 0x17401a800d00d6 0x15f42c085850112 0x19dc016803701be 0xc4010804905ea))) (q (q (w 0x46c07d8a9a801b 0x1a941528046806b 0x65c26e8285051a 0x35dc14b8a3d1a86) (w 0x37c2c0858503b2 0xc402482f50cee 0x15f40068013006a 0x114c21c406b8042)) (q (w 0x1a946bb8d7b008e 0x28f46a1848b09ba 0x160401b858502da 0x19dc3e2857d0cb2) (w 0x1ac024802105ea 0x1a9426e805480e7 0x35ec0718453008e 0x1cc0e083671aee)))) (q (q (q (w 0xd403587c5011a 0xc400680130b6e 0x161417a86590cee 0x8406f857d0b02) (w 0x10940ea400d8092 0x3b3446f403183b2 0x37c2be8030808f 0xc60108035001a)) (q (w 0x10dc40580430775 0x20ea021c44b0c72 0x72c5208b0702ea 0x2ac39b8a05053e) (w 0x16442598d750f52 0x28c6bb840f0086 0x90c13e828104ae 0x7f404d83630b6e))) (q (q (w 0x11a021caf7040a 0x277c3bd80171dce 0x35d43d4879f0156 0x11e11285910966) (w 0x18e41ff84531ae9 0xd942db80470896 0xd9c69f8355044a 0x67c57b80a70086)) (q (w 0x16146d98de30062 0x160401b80df0afa 0x3406d81fd0092 0x71a018c021006a) (w 0x19445188e907e6 0x94415640438b02 0x11e04b8d710b6e 0x21cc05a83f30841)))))) (q (q (q (q (q (w 0x15f4032804310d2 0x37fc4bc40438b02 0x11c055843080ab 0x1f1460b4047812e) (w 0x11542298d7b138e 0x16146ba857d1aee 0x10c0238d7480d7 0xc40b68d9100d6)) (q (w 0x12401b80210b0a 0x99a018c00d005a 0x10dc286805f009a 0x8c017835f090a) (w 0xb1c16480bb0056 0xd941568287050a 0x379c0a48251081e 0xb400680310026))) (q (q (w 0x15f42c281fd040a 0x160401b802101be 0x1244e3400d8092 0x292c11e822c8057) (w 0xae00680490056 0x11e40d881a906c1 0x1a8c02281670c96 0x47428a8da709de)) (q (w 0x4ec2be80130042 0x2ec011802f138e 0x161401582ab1c12 0x15f4009800d0092) (w 0x382405881f68057 0x15f400982cb0556 0x34024802b045a 0x1a24440402b81b6)))) (q (q (q (w 0xaac70480b10ed2 0xb4c6ed402d8596 0x4441698b0a805f 0xfcc2a2823b1af6) (w 0x217c46f88f10156 0x16146ba89c70b02 0xbc6bd403191d2 0x2ac09283f306d6)) (q (w 0xc4344887112de 0x271c2598d7511d2 0x8b406d802d0b6e 0xdc024800d0056) (w 0x26a2015c5850b02 0x23c2016c96f06f6 0xb434488df06f6 0xb66ba8c171b22))) (q (q (w 0xdc2c2802b11d2 0x15f46bb80490b02 0x15f46bb402b8092 0x364c03a8c44805f) (w 0x13c42c987a1153a 0x371c55084530cb2 0x271c6ba88e91af6 0x8b411c82351616)) (q (w 0x16042c2802b005e 0xae0068049006e 0x71c2a287211741 0x35ec6c98d7511d2) (w 0x15f46bb85810b0a 0x376c169802c805f 0x15f46bb88e9045a 0x19dc01785850b02))))) (q (q (q (q (w 0x3401582f50cb2 0x3601080370092 0xae17a8661138d 0x2fac3df402d801a) (w 0x37c0fe8615018e 0xbe552800d0042 0x3cf4018c1810c39 0x1d0c061824b0156)) (q (w 0xcb408f8a170252 0x18dc3df83670472 0x1fa01bc5b70d86 0x4a43a180c3017e) (w 0x139c0278d71142e 0xeec115848b09ba 0xd9c35b86510c9e 0xe401b86130b6e))) (q (q (w 0x8431f8059005e 0x342c2858101be 0xeec3c68fd68087 0x35c45118066808b) (w 0x15f400980df0b0a 0x184c0218415008a 0x4c2db8035006e 0x16401080df0072)) (q (w 0x16042c2863f001a 0xde016802f0afa 0x383c1b38a510185 0x35c401a80c500ce) (w 0x47c09e85b703b2 0x161402882cd05a6 0x15f4006802101be 0xdc20a82af005e)))) (q (q (q (w 0x160431f800d00b2 0xde016802f0b0a 0x19841d38b5f0455 0xb401780371596) (w 0x3402c802101be 0xb62c285810c7e 0x1d0c06182b71269 0x3144e08a170252)) (q (w 0x30c639861c805f 0xe41578155142e 0xde0fe802f0b6e 0x15f4009813d131d) (w 0x2ac3f081c08087 0x30c15b80ef0496 0x270450b81290e86 0x285a023c0c506ce))) (q (q (w 0x764707815501de 0x11c2db80390596 0xd9c361861f086a 0x3402c80df006e) (w 0xb42c085850c7e 0x10c01a81fd0afa 0x137420640378042 0x3401b826d0073)) (q (w 0x2fac146822a806f 0x2102024cacb1eca 0x1b418680951d72 0xce415482a7012e) (w 0xe3c142827f08e2 0x15f42c0858506ce 0x13e0188a90809b 0x36545d083f11c3d)))))))) (q (q (q (q (w 0x25c44a0897312ee 0x298c51380c912d2 0x285c027871714de 0x16da02fc0970186) (w 0x17e02f82a9005e 0x19c0ea80d91ae1 0x77401a80190382 0xaa400985b7043e)) (q (w 0xa3c0f080210afa 0xb402686c30512 0xdc06f8049082a 0x160431f800d00b2) (w 0x7040ad40678b0a 0x1b0c1478021006a 0x12420a802d009a 0x3402c803701be))) (q (q (w 0x17404b85850c7e 0x1ecc3a1406b8b02 0xef430e81810252 0x574730864b09de) (w 0x160406181c1037e 0x5a039c0df0b0a 0x285c035807301de 0x1b0404b805d0186)) (q (w 0x784147828900be 0x12420a804d0d86 0xb431f8059006e 0x15f406f800d0d4e) (w 0xcb200bc5850b02 0xba00bc01700ce 0xd413485b7008e 0xa2400b813d00da)))) (q (q (w 0x105402686c3051e 0x37c2be80370092 0x18fc00680590042 0xac01685850b02) (w 0xbb46154017801a 0xb608f898e8057 0x1a545d1802f8b6e 0x19ec2298181139e)) (q (w 0x285c09480c30522 0xd64ee89c102aa 0x9bc5d180ab005d 0x1c3c5ec402f88a6) (w 0x229c744403798ba 0x1d5c3cf862d1a0e 0x114c38a89c915e6 0x8f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1135026967226802235),(2,1982578),(5,1026919682631073927),(6,1135040711928504500),(7,1026919682631073931),(8,1026919682631073939),(9,15033811097),(11,8966171586394890649780),(12,119859250946183),(13,1121528811051475117),(15,1121523865866657996),(16,1094498968695120052),(20,3579082731498989117471),(21,626470506330030860124707995828),(22,100617059377175),(23,30409518410610061401067947436135407642),(24,1117012558314987547),(26,5030631860631918042418619364868217),(27,2292179709580933188941698881151007),(28,76473745537563933502005417),(29,297137347494716231541116469282),(30,4611951758295274070038),(32,9187564034427335352489),(33,118209782292633),(34,72846193301954302332706961),(35,214769219655642217700539458774949489832066742915186713),(36,626472924476817994562544238760),(39,1059751635072706279659054522399),(40,100617193595030),(41,9298280512273448853643),(42,9298212975317508284491),(44,9335083945472898482290),(48,8782530966338704686193726175043598),(49,86448526675474818955157523),(50,14429896782),(56,5111768931523127941758061524541454),(58,981884782714298461),(61,136901748514982),(62,517249969260297448407461202620828797698114),(64,123616354638624696568184866),(67,1058470169796796589),(74,10552519497145680912398),(78,68725584355386),(80,1022419930287661190),(83,1094492917421244446),(87,100611085828143),(89,7969817691493806317718),(90,1135030266030170142),(96,968374536944033927),(97,2031646),(98,123157583757359),(101,7969682573058819367055),(102,2914878327861679611935),(103,623994323614131779296964239390),(109,1094498968694907027),(111,16309264599),(112,1135039055814598703),(113,5111761499046967536007330199470127),(114,842273747041968275),(116,139104932995102),(117,102816619511955),(118,1032515439619671655611281924127),(120,52174511276858908223245567086349860904),(121,57491443542417847953778846112267059206),(122,601676641603635984366515249166),(123,127242468005662085500534803),(124,76473745663674068514472104),(131,136355750830259),(132,1032498818955813392054854328346),(134,9335079442970366541992),(135,41875611047421568272379307654546317446),(137,65289927079803932852248712),(139,100615112966278),(140,8892389109301029232813),(148,16644685902),(149,8965964399369407094918),(150,2031858),(151,1121528812326486185),(152,1085496716571312273),(165,581897712522176038960985661608),(166,1121529362753675410),(167,8412526041763293757582),(168,72846451628415734097707150),(169,1085495065290580110),(170,2031680),(172,1012654900665982928595003195398),(175,1134963187700703323),(177,16644759648),(183,73450287285877996604579978),(184,1121499123834757255),(185,263428181326936634102202956220396484785079512440356870),(187,601676641603635984366515388447),(194,136351656902713),(196,9298275989428407902297),(198,542274563103812559742776262790),(203,544759510679549847462451773586),(204,119857237680263),(208,8458366505846131094670631514890271),(209,68725584355357),(210,97318390079534),(211,1080987069696835665),(215,134156727894237),(218,1135044011537268916),(219,817072466041644487908191199242),(220,8707921672962785812686),(227,14631223386),(237,1094492919233421465),(239,262473513392659557448776220682),(240,130304208887976),(241,10552519497145680912406),(242,91819019944070),(243,94018043199622),(244,842273747645841542),(245,124804368777350),(249,2031845),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(260,96768432914478),(262,2089335797133173826439968242941962),(264,14429896794),(267,792729753027223687),(271,95668787273862),(272,100066833784966),(274,554663030772336848386302378015),(275,626472924476808986263375126680),(277,1026919683100868776),(280,106697001820953851120255023),(281,100617126535337),(290,355821206282387470),(291,14362820694),(292,1982678),(294,777516413555760094553181634604),(295,123315045737123898500644930),(302,6936818044912413008006),(310,1139547611231699154),(312,1058442131310518414),(313,942110),(314,86446461225628508497600559),(315,8412557569709195894923),(317,8966135553199758074039),(332,1843278),(333,9335174031760439410913),(336,1058470169796780186),(346,9187573043275857567910),(348,131951059410991),(349,100953939995950404038418446),(351,133604757184693),(354,465519862336850895076083253388),(362,9335169526511544369340),(364,7637875395503328444557),(368,11289920813158069854226),(370,1585335794821455960),(373,1099011913835520147),(379,8707921672960839467182),(380,5111781306087596012039529260654622),(381,132503433502889),(383,1139547611231813799),(384,871585959134110393705593700449),(386,104576031436796394391986205),(387,9150422813660022513722),(389,95662813470735),(398,80273610948695),(400,1121529913449144499),(405,136904768757913),(408,1026919682966642856),(409,1080963972637270095),(410,2398324453952106733582),(414,1491059),(417,9150422813657874776121),(420,1094498968627798197),(422,138553096585402),(427,8707791041077680152606),(428,932341341542989959),(430,534850549461091679044518412422),(434,819751900950118568),(436,8744265654877335257167),(440,29319845736435871566487583),(444,1022420482056929455),(446,3579078221848289452046),(450,9335151504415446753448),(452,1139531664554606765),(458,5111781294601472425002213023907905),(459,1121528812796248233),(462,136351656935452),(466,73450656238788712510881960),(469,56221765911549398990848047),(470,117657945956491),(473,4543799557759496841587232302661682),(476,13356163207),(480,1058448728581857422),(481,6752309998102801276942),(482,1094498968963309715),(483,12027736550504451858438),(488,1585320400987488281),(493,986391134678147211),(494,6309002671831384277006),(495,128106930692230),(496,16711819465),(506,8965959893570219761815),(508,60154584807748857885839356254906302490),(516,1058470171944280203),(520,1139547061341257901),(521,34155733468823774910734358),(523,8670762443290964123663),(527,1032515439619671655611617468447),(533,8670951612624034693288),(545,623987673119838022937157697552),(555,279805582076014257052965920785),(556,12322785372643577421855),(557,76170370253860637744955422),(558,981897980947316763),(560,1139543212648169641),(562,40379844171522161284515845157509529631),(563,3579082724898160984081),(564,1058448728514699406),(566,824242854582894678),(569,1026944424327389329),(571,1085492869623087313),(574,1032515441575152628214060523546),(580,1080987070167130256),(582,100617260572810),(586,5111768931522906436673305997205518),(593,8043627195683594010770),(600,279805582076014260352239001617),(601,12215058456),(604,62266395117725985734262918),(608,9298280541963551113388),(611,106394327572162326402138166),(613,56220806680834478296236074),(615,1116976276981891161),(634,9150512885652569923662),(635,10551929455767118389273),(638,1117015867252736089),(646,1026940026482163865),(649,76170001260458759630487658),(666,15975704609030874193934),(680,942144),(682,1022435325195247754),(686,1121528814205796521),(688,9298122867041077305433),(690,614090803299794664214959431761),(693,1026944424931295389),(694,106394622792125097779667036),(699,9335174031209475530930),(700,14631485530),(719,601694174053664785226502627466),(720,16913186940),(721,1917155),(722,1982691),(723,12987516734271197511759),(726,8855419053355559501905),(728,16175112400),(731,1425454),(741,13282196222757367775272),(747,131957033337000),(748,136355079848104),(751,37783211944481458322112560),(760,9335174031210683580598),(765,75264044963701557141061766),(766,1049438780548047018),(768,684603224963620951),(769,307042076882487431396084695084),(782,16644784218),(784,1117026864315777211),(785,1135039063399170220),(810,1288072926217814033),(813,623996740063539188497021026335),(814,10589552563342484930620),(815,13724918087124272185396),(825,500915584819723041118006952914951292125218),(826,1135041812513849524),(827,1135043461982617780),(838,129206173704365),(840,6368958896100940945220405467365416),(842,4464621025927287545903),(844,5792966772361025167496),(847,16711983320),(867,14351864145614343323654),(869,16107069552),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,1445717610041507888),(877,3547451),(880,16242032718),(881,16644177936),(885,86446239810705904330072086),(895,3547417),(896,100617461899411),(903,3023135),(907,3514655),(911,14499591248083033849922),(913,3187015),(916,29319845736440269612998687),(919,4169256925423617753102),(921,1134992872366907451),(923,3547439),(930,14362574876),(932,8966176081197418266670),(933,3416379),(935,7896044216647773003834),(937,3350845),(938,7895909108658951888924),(943,4169432579004432842800),(946,14942313105852063088706),(948,80273610948710),(952,2069018727022511956627962493747206),(954,15033327712),(957,3383631),(959,3481935),(960,8966085996559346221191),(969,131957033336999),(973,14020646961053199835196),(978,34156139337732942140547119),(979,1085463728604979342),(984,277331515939597768003812868140),(987,34155069282443883503075345),(991,1117025214578163880),(996,9298280542513843822759),(997,4462655056206179551408873255616652),(998,8965964399369407144070),(1002,136905573982419),(1004,1441187618846343197),(1006,9298001285247925452954),(1014,1121529911972389045),(1019,111225787599529900205940815),(1023,123314123386405014953541657),(1024,10552501482747172421734),(1028,2398346975798534291481),(1029,1080977169931051089),(1031,16912449657),(1033,37782289463144991978414094),(1046,1982689),(1051,1121515066753458342),(1061,1089973376687399081),(1070,1121529911972421813),(1079,12765628834750780792858),(1091,1080977166776803358),(1095,91282533294896190184472590),(1096,963869287847886934),(1102,133605831123122),(1103,7822338331537795268742),(1105,2951834876848101343246),(1107,1585320401255915597),(1109,1094477526070575272),(1116,100617260769454),(1118,8892393620597372199057),(1123,9003105606939157643476),(1124,1139547611231813809),(1125,128104850071694),(1128,100617126535303),(1137,34155512067359745776017425),(1148,118210050842771),(1179,1085468127255666827),(1182,133605092679827),(1187,1058442681200550027),(1222,4612208489316584456252),(1223,100617059377302),(1248,16644964464),(1250,2031830),(1251,2031798),(1252,3383583),(1255,1117015863091576921),(1256,2398346971951317467174),(1258,56523849801464234482458638),(1259,1288079525166702614),(1260,10552654622728702066710),(1261,10201538584),(1262,16644833376),(1263,3547457),(1265,2398328957551734079502),(1272,3383611),(1277,1026940026280878283),(1279,1085463728873414795),(1282,3547423),(1284,554663635456612089288302166160),(1286,100617059246215),(1290,1734183115005848895502),(1291,16644522042),(1293,139102986346675),(1295,12482961466),(1296,9335142493365619548306),(1299,1288079525166702606),(1300,16644751542),(1303,1094477525801844870),(1304,14630723674),(1308,1062978716488294539),(1309,1085496714558021771),(1313,12765561280206010277919),(1317,136904768675993),(1318,1139547611231568050),(1319,1139543212648317130),(1320,2398346971950243561486),(1324,1121530463808848073),(1327,2398346971400487747601),(1328,138552827887740),(1329,3514721),(1332,3481903),(1333,2398346971951317434382),(1334,29319698112943135964520465),(1335,3514703),(1337,16644489246),(1340,3579082729848245289008),(1341,1026940026213728456),(1342,3383643),(1343,2892123),(1347,119861130215514),(1348,1134987379708313724),(1349,100953349646028680083324942),(1351,16980418780),(1352,15791237168294584082458),(1353,136353267761230),(1354,792729753295634571),(1358,3416445),(1359,136905573982361),(1360,1121529912374952103),(1362,1094498968694874259),(1363,14315123807345938333762),(1367,139104933011672),(1369,6899902034916351762566),(1371,1058448728581857446),(1374,16644489280),(1375,12483739706),(1380,16912449623),(1383,3416411),(1386,2951834874649078087694),(1397,102265051201563),(1398,2040037),(1401,3481969),(1403,1135030266030686301),(1404,129206173802669),(1406,3383659),(1421,1139543211641249949),(1422,1085492868750647503),(1424,4549806655356813774617112663118893514687528970),(1430,1139544862318485724),(1432,103915594293390),(1436,3579078226246335963158),(1450,1094477526070542490),(1451,139104060383445),(1455,1121530462063894697),(1461,1288077324264357913),(1462,1094498968359362743),(1468,26296350451642499535708185),(1469,139104597278893),(1473,9664389136),(1479,134702725243050),(1481,3579064711049407315982),(1482,3579064710499651502097),(1484,515043509127709532471063355532),(1485,104576695564622343550132250),(1488,1585329197751697487),(1489,3579064711049407315990),(1490,136905506873557),(1491,13577312604388730871887),(1492,8966176068551893532811),(1495,97318457368710),(1497,4169432588352093806640),(1501,100617260744872),(1503,15033172055),(1511,4612122915974116999197),(1519,8707921672962785788108),(1521,111611974123661),(1522,14161469587),(1523,1121529913046130869),(1524,9298276025712023183453),(1525,1139547611231781084),(1526,133603213631638),(1530,3579082724901046706193),(1534,1288072926217846801),(1536,12282380423),(1538,1085496716772614289),(1547,12214992912),(1559,136354073067610),(1565,10469695516),(1568,1139536064882999453),(1572,132506990485680),(1578,4612208489316651565116),(1579,14362787926),(1582,10551947481162623344671),(1584,138555109589116),(1585,3579082725447916797974),(1586,1139543212648243401),(1590,133603213631654),(1596,1139544860908757149),(1598,16712106073),(1600,1121521666105204940),(1601,1121521666105114777),(1602,75264524660127665212891353),(1603,1139539913106604205),(1604,9335119983616638746824),(1605,1441220604597854264),(1606,1441220604597854256),(1607,139104932921525),(1612,842273747780214938),(1614,1139539913106366621),(1616,136905372663977),(1623,1558361475654434842),(1624,76473745663678469782593736),(1626,136905506881717),(1631,9335137998015148269772),(1632,1094477525197996179),(1637,139104932790453),(1638,1139547609687883957),(1639,75264044968212307621019794),(1644,1085496716369977517),(1649,106397794988025603334725646),(1654,1058448728716075162),(1655,37782510941179012280967216),(1656,14020088505352482938909),(1658,4464548965583463874585),(1659,123314123386407213708361757),(1661,123615100291544634567647238),(1662,14020966716625669070901),(1663,117269494144196338226946082),(1665,122407096840658888262115334),(1667,1441187618846318617),(1668,122105197422654854925770786),(1669,133605831155925),(1673,71031845175179849388621963),(1674,1058449279075868826),(1675,1085463729074946190),(1676,981904030141407378),(1680,1139547611030003880),(1681,3579082731499056414794),(1683,3579064711052628934670),(1684,8117414157133615882380),(1689,136905574195369),(1691,1288079523287638030),(1692,175934544551984),(1694,968374537145409671),(1695,1135011021960126620),(1702,136904768397491),(1708,11806479192865622056977),(1711,129207784546474),(1714,8707912655866718191784),(1717,1753152),(1719,16107880560),(1720,113259361722383),(1721,1491008),(1722,13825917006),(1723,15033876576),(1725,16107618416),(1727,4169401058206027431950),(1729,1753118),(1731,1753270),(1732,1585335794821431325),(1736,1490974),(1737,16912924796),(1739,13825138766),(1752,824256600088977543),(1753,102816283992218),(1754,6862977020473640075402),(1756,9150287705671201398812),(1760,1139543212648366256),(1761,12322906976431257542726),(1762,12322906976431257542670),(1763,136905574187175),(1765,1139547611231781052),(1766,435806883542358030672054009992),(1769,1058470170803527855),(1771,103916131229862),(1774,1085496717980590253),(1777,130304678666394),(1778,9187577550176570228888),(1780,119311441518758),(1786,1982494),(1788,9335151509912937783469),(1796,96768768655499),(1801,14362820666),(1802,1121522216330772632),(1806,4612208486566060294173),(1807,1585329197751664719),(1808,1008925627905581208),(1812,9298086833846011830353),(1814,981899631557959818),(1821,1121530463741468822),(1825,824254950284607626),(1830,9298240006267967209642),(1835,981870491076845706),(1836,1058442681200779430),(1840,118209782366361),(1843,1094477526070599854),(1844,846779546095444141),(1845,124806650757288),(1848,8043694750228364476572),(1849,1058449279075877039),(1851,1012654900665982928595003260938),(1853,1085463728873414798),(1854,68915671624569631903293594),(1855,1094478076094898346),(1857,133603213631623),(1858,8412557571358731862166),(1859,8412557571358731853959),(1861,1121528812326428817),(1863,12282093703),(1865,9187491977930661314694),(1870,1657454962584387632),(1878,846779546028318867),(1879,1026919682631098536),(1886,139104933011688),(1888,32342160285471893740576790),(1897,98967590600806),(1901,1085495067438088337),(1903,12322780866295170981919),(1906,1441214007528095791),(1910,968367938397724810),(1921,1982551),(1923,15237519564973598654478),(1924,100616455266439),(1931,12987070839973862924305),(1932,932341891634380939),(1934,1058458625931321514),(1938,136905574064281),(1941,1085496717511073962),(1942,14020088509750865256508),(1943,8966135553199758000274),(1953,37782510941179011878084630),(1954,1121528812259319953),(1961,131957033476264),(1964,9335174031210750632114),(1969,11584825526706189361181),(1970,1139547611231649980),(1983,14955417426364607916704153666395979791),(1989,10551929466763308425241),(1991,824254950418817166),(1995,76473745663672971553325268),(1998,846779546565230738),(2010,136128068075627420567365118791552516448262),(2012,8855446014478036377647),(2031,824256598142697606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084276 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc023802d13b1 0xf3c0178501006e 0x26d441883bb0302 0x24ec4cc8977124a) (w 0x21e44a8890b134e 0x10c4ee80351162 0x2f7c2fa860f0856 0x15f42c285810056)) (q (w 0x10ac06081f68057 0x17ac17b827f0806 0xac6af860d0d86 0x8406f89c7154a) (w 0x3431f8059002e 0x122010c5850b02 0x8413685f10072 0x3402c80df002e))) (q (q (w 0x5e2c285810c7e 0x3433087d504d9 0x343108016801b 0xca400689c68043) (w 0x8627480210c96 0x3400b8b6d138d 0x66412e400d8042 0x7640e14017832a)) (q (w 0x1a8c28a80218236 0x5c03b840b076a 0xb1c14385a30d1a 0x15f42c085851cd2) (w 0x192417782f31cd6 0x41c1b180df001a 0x39c46028020802f 0x3c7421185d70852)))) (q (q (q (w 0x1a84640850b0a22 0xae2be85810d46 0x1a42f784290815 0x16bc015402d851e) (w 0x4c08382f31cd6 0x3432480170afa 0x5e00685a301be 0x39ac00b82590b45)) (q (w 0x168c0064017801a 0x15b411881548057 0x3592017c7bf030a 0x1a84285851113f6) (w 0x29c112802f0d46 0x2be40a580130b6e 0x34fc1468af70056 0xe1400b8367070e))) (q (q (w 0x16042c2864905de 0x39ac2d780df0afa 0x228c0714017801a 0x2e642db8d711016) (w 0x75405382250296 0x19dc27785150652 0xed432983cb0cb2 0x395c24e8639075e)) (q (w 0x1dc0f58e2d0816 0xa3457c819907da 0xb41b38387050a 0x16042c2825906be) (w 0x5b406f83890afa 0x3473580171b66 0x2faa00bc00d0b46 0x2442016cf65051a))))) (q (q (q (q (w 0xbe432895308ca 0x21d201ac1a111ed 0x238c60b403980e2 0xe46c881c7157e) (w 0x201440584428093 0x13404f8d90809b 0x1b0c1f6802f0092 0xb1c14482850d1a)) (q (w 0xac0a58119055e 0x15f42c085850026 0x5c0068e6b01be 0x1260a585a28057) (w 0x364c60b854508cd 0x364402cc1c70302 0x2afa02ecd770756 0x35dc0328d9100b2))) (q (q (w 0x1662be80170b02 0x202202fc3351049 0x244440f806786de 0x1a646d845d11ee) (w 0x16473582c70091 0x12600685850b02 0x71c55f80f51ae5 0x35dc6c980690156)) (q (w 0x161402485b71b22 0x15f401580170b02 0x37c01689c68057 0xae015800d1cd6) (w 0x1ca2024c02d13b9 0x32741f6884d0a8e 0x141c33d85a3190e 0x1662be80df0092)))) (q (q (q (w 0x1ca41b884110ac9 0x21543618547050a 0x321c64e860f07da 0x12401680590b46) (w 0x285c2c2857d01be 0x160430e80df005a 0xb406180df005a 0x276c418404981be)) (q (w 0x12606f802d0092 0x3d40bb82af082d 0x2074411881b1066 0x204202cc825103e) (w 0x2ac04f85b7058e 0x38a4229851280d3 0x5dc03488a30896 0x2012034c2af0302))) (q (q (w 0x9d45fe85b7058e 0x262464687571392 0x1a6157818100d2 0x4641638bf50099) (w 0x245c49385b70a8a 0x1a341f68069015e 0x1252034c5db055e 0x16dc2a281191742)) (q (w 0x1ae0578917124e 0x14142808603008d 0x27243cf8e1f1742 0x1d94684829c808f) (w 0x10fc28285010b82 0x18e42db844b0b26 0x11c03881190c16 0x3d445a899d1352)))))) (q (q (q (q (q (w 0x9142ed826b114e 0x1c543bf8a690302 0x27243ab8d070f3e 0x77a023c417144e) (w 0xb7402b8bbb0526 0xd3c02bc22f0aaa 0x32344098a9106a2 0x11c4bd898906de)) (q (w 0x1d5c3cf806b1a0e 0x1c444e487170e96 0x13340348417144e 0x168c02c85db04d6) (w 0x16142c0857d0092 0x51c0e440478302 0x1e842c7806b873e 0x15141b787590e22))) (q (q (w 0x250c4a98911006a 0x168c02c8181008e 0x16142c0857d0092 0x241c60287fa806b) (w 0x16445d0844b08aa 0x72c7da8060808f 0x281437580ab0246 0x16e4160862e80db)) (q (w 0x714681843f03ea 0xb1c3fd40718246 0x73432a8073882e 0x119c03981ca80ff) (w 0x241c229807f00e2 0x33f403685b70232 0x28143bd8af3153a 0x1e7c3d187a113be)))) (q (q (q (w 0x240c2a280470f52 0x23d447f890d11e6 0xd447e88f71106 0x1242d1805904d6) (w 0xd62c285810afa 0x11e20b81a51005 0x1b60e58bfd0156 0x322c68380571919)) (q (w 0x1d5c5488351069e 0x1c444e487170e96 0x168c2ed826b00da 0x16042c2894112d6) (w 0x153c590405786de 0x8bc32e86d50aa6 0x1d5c6458d07191a 0xdbc38a89c90efe))) (q (q (w 0x1b4409181cc80db 0x8bc15781f5082e 0x1c61358c8b191a 0x1cb43a082e10499) (w 0x48c36386d119fe 0x9ac1578417039a 0x83453540738bb6 0x1cb43a082e1049a)) (q (w 0x1fe0e681230da2 0x11e055809f008d 0x1d5c4f8807300fd 0xdbc2ed826b00e2) (w 0x11640db8ede80e3 0x5ca039ca6b0b82 0x16b470f807f8a0a 0x25ac496889312e6))))) (q (q (q (q (w 0x1fc2c940859282 0x1cc15786390896 0x21408c860b0b6e 0x1d5c3ae877b14c6) (w 0x33ec3bc80711a0e 0x1b402381cd0246 0x25dc02b817902fa 0x2454518896f06de)) (q (w 0x25ac4a0897911f6 0xd44b48893125a 0x176c18c826b0c7e 0x15f402485a300b2) (w 0x348a01ac5850b02 0x17bc32f83ed095a 0x1a4436a82430fae 0x11c117845a808f))) (q (q (w 0x19642fa86a309e2 0x322c67e86af0d62 0x1e844ef86db153a 0x21b442c85910f52) (w 0x218c43d836f10d2 0x1fca023c87910c2 0x112c4438455180a 0x20541b78cf5008e)) (q (w 0x21ec05a886110c6 0x168c01a886510d6 0x15f413585850c7e 0x398201ac5810092) (w 0x5c015803505e2 0x2a2a023c00d1cd6 0x1c5c537880b144e 0x13bc02789dd077a)))) (q (q (q (w 0x3984324864d153e 0x43c51c86110a1a 0x86c04b804703d6 0x4f42d782a70552) (w 0x168c12a85850232 0x39ac01580350026 0x5c2c0857d001a 0x25a478389728093)) (q (w 0xfb40348757013e 0xb1c01783a1009a 0x133402482af0d1a 0xd400985a30232) (w 0x39ac2be80170056 0xbe2c28581001a 0x4f473086491c75 0xbe1b7802e8093))) (q (q (w 0x21e44de890b124a 0x4c2d181190092 0xd42c285810afa 0x340158e6b002e) (w 0x5540178a16809b 0x4c2d181190092 0xd42c285810afa 0x340158e6b002e)) (q (w 0x13e1638946805f 0x218c43a82c30fe5 0xbc407405788b6 0x168c08c880b00ae) (w 0x5c01580350026 0x16040068e6b0afa 0xa9a026c04d0b0a 0x134163804f1c86))))))) (q (q (q (q (q (q (w 0x12412a82f113ba 0x15f400985a30232 0xac73580350b0a 0x12600b8581001a) (w 0x134435802f1311 0x34f402381eb009e 0x168c2be80130092 0x39ac00b802b006a)) (q (w 0x1924194402f801a 0xd409e802f16f6 0x37c73580170056 0x167c1534017801a) (w 0x8547c78555065e 0xae00b82cb001a 0x271a017c2cb042d 0x37c15385e717d6))) (q (q (w 0xb2c4a3800d0056 0x4dc34c4035802e 0x8e475e89c6808f 0xb2c4a3802b006a) (w 0x169c6ba4035802e 0x39cc04a89c90f3e 0x3302024caf70732 0x235a026c25f0142)) (q (w 0x3d47a18057824a 0x2afc6c981c70966 0x1662c080650666 0x34a4089808f0a19) (w 0x35dc02c804b03a2 0x1614024804d0726 0x16bc06f857d0b02 0xbc0fb802b03fa)))) (q (q (q (w 0x5c1658947001a 0xdbc02b4049806a 0x2afc259898d1e86 0x3742258d93038e) (w 0x371c6408659011e 0x12e2d784f1138e 0x35dc0258aa1138d 0x7f4006857d008e)) (q (w 0x11e00b82370b02 0x37340ea8a4b138d 0xf041558237008e 0x15f402480971196) (w 0xbc0fb802b03fa 0xd400b82cb128e 0xb2c4a3802b1af6 0x179c2fe402f802e))) (q (q (w 0x271a01ac6390c76 0xbc0988045174a 0x251c006802b0b5e 0xac6c880170596) (w 0xae00b82cb128e 0x2fac5d28b5f1911 0x342d780df0cc2 0x1164e3802f802e)) (q (w 0x5b44ef8d391a29 0x3d423387a9157e 0xb0c04f85451e2e 0x71c6bd8c171aee) (w 0x1146b98d931aea 0x36442be85810b0a 0x85463640478056 0x260c25888fc8093))))) (q (q (q (q (w 0x250c48b897f100a 0x273a025c86b12d2 0x115c5ca89a9005e 0x4a2026c1810afa) (w 0x33bc0268953005e 0xc82026c2c30b0a 0x8541198327047a 0x1b8c02680c280af)) (q (w 0x69c4e085810c3a 0x55450b85850afa 0x10c024804b00ae 0x5c2c08585008e) (w 0xae2be802b001a 0x5c01582fb138d 0x173c01784c0808f 0x11c00b82cd03fa))) (q (q (w 0x1924596402b8056 0x8e463683270726 0x8643c0404783fa 0xe4c2f38b550142) (w 0x11c6e086370732 0x5c0fe800d01be 0x133c07a8188808f 0x12c0188b928097)) (q (w 0xbe40948a170156 0x17d42f38e7f13ba 0xc60628dc10c6e 0x2ac3cf804b0b25) (w 0x1bac0948a171392 0x47c4ee80c3009b 0x17441968c6d05aa 0x31402380310472)))) (q (q (q (w 0x5c2c08585138e 0xac00985b7001a 0x13422d40318afa 0x47c4ee8649165a) (w 0x3140288e671172 0x271c15780130b6e 0x37c2c085850062 0xac2be800d002e)) (q (w 0x5b41ee85ee8063 0x17431a89d513f6 0x192464080650c12 0xb4c35086a51ae2) (w 0x15f42c08585055e 0x2e942e7800d0b5e 0x35cc260802f002e 0x4c2db81fd1b22))) (q (q (w 0x5c2e7857d0056 0xe5a02bc031005e 0x5c01880570082 0x1574304801e8063) (w 0xdbc1a140418b9e 0xbe44f18a511c52 0x399c6b8811f13ba 0x4c15782d300a2)) (q (w 0x28c407a89a880a3 0x12c2c78be90cf6 0x1e7c0948a170156 0xbe408f86eb1392) (w 0x8e473f832d13ba 0x179c028863b008e 0x4c2c085850bea 0x16dc2be80c508c2)))))) (q (q (q (q (q (w 0xc422580410056 0x10600685af002e 0x11e31c823d0c69 0x11c02085cf138d) (w 0x12e00b80310896 0x104025801f138d 0xc422580470c12 0x7e00680170b5e)) (q (w 0xc66b982b71af5 0x1066bd80750f49 0x12e47883351065 0x131a028c05f11c1) (w 0x21fc2a280610f52 0x16ac06688df11b2 0xc402580510082 0x16140328d911ae6))) (q (q (w 0x192018c57d0b02 0x1140188d910156 0x15f401580130b6e 0x16ec4d34031803e) (w 0x2ac3af872f0d2a 0xda020c453056e 0xbbc35e83430bea 0x187402083c30c92)) (q (w 0x4a405589c1056e 0x31406f85810b0a 0x4c00689dd0afa 0x16dc2be8031003e) (w 0xbc061802f0056 0xbbc2718328805f 0xadc43c845b0d4a 0x221c43a85c30b8a)))) (q (q (q (w 0x16144358871019e 0xde2be80c50b02 0x1063518dc71bd1 0xca419384e31541) (w 0x7f400680410c92 0x114c4e04041802e 0x3144ee804d0252 0x98c03b85ee808b)) (q (w 0xed431180451752 0x13a42aa86530cee 0x7f42c08585023e 0x15f4009802f006e) (w 0x10400b802b0b6e 0xca4006801f0062 0x2fa42c840178062 0x114c29a87a90d2a))) (q (q (w 0x47c0558039056e 0xbbc4ee80450252 0xbc01b8041002e 0x16dc00f8031018a) (w 0x16042c2802b0026 0x3600685a30afa 0x37c50d85771995 0x137465a4017801a)) (q (w 0x343328653003f 0x245a017c1630057 0x2a7c0c0882500ce 0xba417388fd11c2) (w 0x199400b8989005e 0x1604435896902c6 0x271a017c00d0afa 0x2a7c4e340318cca))))) (q (q (q (q (w 0x584271816a806f 0x137427481688073 0xe418a830f0ca6 0xdfc2ef4039801a) (w 0x31846178abd073a 0xdc32c86650cd2 0xabc017800d0b02 0xe741bf8c548083)) (q (w 0xaaa022cc61157a 0xe425c80270046 0x4c00681ff0b0a 0x8e2be81d70082) (w 0x9e006849d05d5 0x215432d831b1c39 0x29cc630839511de 0x168c06d4039957a))) (q (q (w 0xc4c18880390946 0x19642c0866515ee 0x15f400680370cd2 0x8841554039805e) (w 0x3bb40b380cb007e 0x13c401c894706ca 0xc543348af7008a 0x8c01b86590cca)) (q (w 0x7fc2c080130082 0x8e2be802f001a 0x2afa015c02b138d 0x1e846c981c701da) (w 0xba435184f10b1e 0x8c053802f0056 0x5c57b800d0cca 0xae2be8581138e)))) (q (q (q (w 0x1ccc41e837f1219 0xdc17484a2806f 0x5c2c0802b06ce 0x344e38665004e) (w 0x49463e8b38802f 0x235c48a881d107e 0x29c4e380170cca 0xbc00685810046)) (q (w 0x8e3348c78802f 0xb9455f841f0f41 0x1a8c2788d931ae6 0x8c0178211138e) (w 0xba418880df002e 0x65c0de4027801a 0x9e0138d908057 0x344e3801f10b9))) (q (q (w 0xd61678034803f 0x35ea01cca43157d 0x16dc2d18c17006a 0x112c22a8abf18ba) (w 0x28143cf85911742 0xd601c879914fa 0x137401a86a31525 0x364432886530916)) (q (w 0x7c2c2802f004e 0x16040e3800d0062 0x8442a28d92803f 0x5c011802f003e) (w 0x28c200bc0df001a 0x7e5f4867b02be 0x3417384e90651 0x28140f14023802e)))))))) (q (q (q (q (q (q (q (w 0x764180802b0f52 0x6240ba8108804f 0x163c6dc84cf060e 0x78c38889c90f3e) (w 0xdcc3d8403195ee 0x3b0435583a90956 0x18942958f2d114e 0x133c18384f50312)) (q (w 0x318c2c7856d07aa 0x1e7c3888a9d159e 0x5b400f81c91392 0x9c01880830382) (w 0x3e7408f85550186 0xc54334893d0652 0x194c3f686570cb2 0xb9c0ed8023057e))) (q (q (w 0x37c006802f002e 0x362c285810afa 0x5e2f581e10be5 0x7e3808a0d022d) (w 0x8e3078af91b95 0x2932013c2cd025d 0x194a017c1050206 0xc63348a1b14f6)) (q (w 0x39ac008889d113d 0xc4007822b0016 0x164c227824e8023 0x346c140318b1e) (w 0x15f44e240359bea 0xe62ca882d155e 0x82201fc6871051 0x168a020c0970156)))) (q (q (q (w 0x20b2022c8c70536 0x1984022404b955e 0xe4547857b0afa 0x27140258517105a) (w 0x28bc67640398afa 0x123c2498770808b 0x21bc293801d00b6 0x1dec53e8dc50876)) (q (w 0x3794510401d87e6 0x432025c07b064e 0x3a0c124404d951e 0x36d4576800a80a3) (w 0x2e410d800700a2 0xdc53c83b280af 0x1a1c265405995ee 0x24a02dc247006e))) (q (q (w 0x16c1628be305b2 0x7642c183930032 0x212c7c783b91d7a 0x246b58057047a) (w 0x90c00380511b6a 0x2e410d82ab06b2 0x15c6a6832680af 0x3d4c41b405b8436)) (q (w 0x282202ec21b03fe 0x375c02e87a71bca 0x64193830f0622 0x15c05c821b0b06) (w 0xf440a401980a2 0x15843aa84f90e9e 0x6401b80590766 0xabc1238d6b00b6))))) (q (q (q (q (w 0xb74196811f0556 0x86c0288583064e 0xb9c188804b0172 0x86c0048057064e) (w 0x4c00cc21b1e12 0x1af45798e9c806f 0x3af429f87150b86 0xc01489d70cc2)) (q (w 0xadc2c18f030af2 0x162400c85b71ad6 0xf60288247024e 0x12e02885830699) (w 0x6c02586151b95 0x30042d882e70016 0x15e10c82490097 0xe4c2b9802100b1))) (q (q (w 0x3af43318427055e 0x11c5f184f10482 0x3d1465085cf1a66 0x92415a804b03fa) (w 0x112402b832d004a 0x30041dc8e8f05ba 0xdc0048d6b00a2 0x262c285830afe)) (q (w 0x1a8c010c6630491 0x2fac4d4402589e2 0x37943508d590c62 0x3c0c3438663100e) (w 0x164c3d489df143e 0x16dc58e8025177e 0x91c00c80371c2a 0x11bc2c280511ad6)))) (q (q (q (w 0x262bf80090896 0x21c200cc58500a1 0x1a1c4148903007a 0x161401b8d6f048e) (w 0x2600c80090afe 0x25fc2c2868712ad 0x2aca004c57f0012 0x393200cc007016e)) (q (w 0x340024025810e 0xf6300897e806f 0x92023c2e71e5d 0x97c5c7402584be) (w 0x1460ac87fe8097 0x20a202bc66308e5 0xfc41040598d02 0x15042a18aa680b7))) (q (q (w 0x17e32b800480bb 0x332a030ca4d0009 0x168c13d40659902 0x16840d1824718ae) (w 0x15e401c857b001a 0x343a2800d0af6 0x1f740ff88aa80cf 0x1a65aa82ef04be)) (q (w 0x2a82036c00d1b0d 0x4ac749807715f2 0x31b4194816f01fa 0x664177857b001a) (w 0x1b44e2834d00d2 0x19c01c857b001a 0x1a7c02b86a2801b 0xb2c163814e80af)))))) (q (q (q (q (q (w 0x20b43318f2480cf 0x166434f847680d3 0x1c62be8d8680db 0xcac11e83e30bad) (w 0x223a039c06900da 0x1e0c39b8a05039e 0x6fc0dc82bb02da 0xe4c3248d710572)) (q (w 0x31b419385b7023e 0x1e4c0fe82330166 0x15ec33a800d0bae 0x165c22580390afa) (w 0x166c03980690b32 0x10bc21682991e4a 0x15fc19583e30906 0xc54600835c80e7))) (q (q (w 0x1ca03ac1ff0622 0x3c941f1807508ee 0x166434f859b0656 0x20b2034c07100d2) (w 0x15e2cc806900ae 0x1a601c857b0699 0x1a8c2be802100d9 0x46c01540218b32)) (q (w 0x3433182f10726 0x7fc0fe832718da 0x175c3c982491b0e 0x165c2be80390af6) (w 0x1a8c35280570b36 0x271401083e10b32 0xb2472c40218afa 0x15e17380048057)))) (q (q (q (w 0x12036c2e90009 0x194c00240718cca 0x1d6324800480e7 0x1203bc6610009) (w 0x18fc253407f8932 0x21624f80048107 0x12043c2ef0009 0xbc400240898cc6)) (q (w 0x23e5508004811b 0x12048c63f0b49 0x2fac002409396da 0x26e3f68004812b) (w 0x12051c7490009 0x32d400240a7918e 0x2c64558004815f 0x12059cd0b0009))) (q (q (w 0x39fc00240b59d06 0x2f663680048177 0x1205fcebd0009 0x3d9400240c19962) (w 0x31e55780048187 0x12064cbe70009 0x18fc3e440cb9e5e 0x33e7ac8004819b)) (q (w 0x4b2068c63f0491 0x18fc37040d38c7e 0x36e113800481b3 0x1206ec2ff0009) (w 0x1f3400240df878a 0x39e464800481c7 0x12076cb550009 0x3e5c00240ef874a))))) (q (q (q (q (w 0x3ee1a4800481eb 0x1207fc3f50009 0x18fc0da4103835e 0x42631f814c820f) (w 0x12086c47d0009 0x4ac002410f97da 0xb601680048223 0x12017c02f0009)) (q (w 0x3e400240238046 0x46008800481f3 0x12024c0490009 0x1140024047808e) (w 0x44e13d8004808b 0x2712002c00d0009 0xfe2006c0d3006e 0xb1c007411587e6))) (q (q (w 0x34dc43841178596 0x7fc690411b909a 0x49601c834c823b 0x4a62e6847b1179) (w 0x8140948c411635 0x94c78c41298c2a 0x3b9415b86d68257 0x1dc6328a58825b)) (q (w 0x1e6a060c6070182 0x1e8c57987f70bee 0x7ca097c7a1153a 0x244e2413195da) (w 0x4ce2c281010286 0x4cc09c831d08d9 0x3540b541338202 0x3abc2d1804681ab)))) (q (q (q (w 0x35478c812b128e 0xeb400980b71f1e 0xd7206ac1310afe 0x1c06a8489126e) (w 0x128425e83b11a32 0xeb400981010106 0x1e099857f0b0a 0x168c0d981ab1a25)) (q (w 0x3c02b8047062e 0x75c49b85d902a6 0x3e09883b10912 0x11e19285a30195) (w 0x3c06b8e09128e 0x346422480070d46 0x20c25084bb097a 0xeb400980b70202))) (q (q (w 0x1e099857f0b0a 0x101c03c80470559 0x15fc00980b7000e 0x16140418133075a) (w 0xf32003c5830202 0xcc2c184a10762 0x361c00384eb0202 0x4c41dd40078b0a)) (q (w 0x2e098800a801f 0x32fa019c1311901 0x4c464140478262 0x1e60988c8480af) (w 0x8aa041c1311881 0x4c466740cb8262 0x35e0988e7c81ab 0x3a12080c1311d0d))))))) (q (q (q (q (q (q (w 0x4c413b412b8262 0x4de098856a8267 0x53a09cc13102a1 0x4c4077413b8262) (w 0x4fe098833081df 0x3e20a0c1310bf5 0x4c400840f98262 0x19e09880668023)) (q (w 0x45a032c13100c9 0x4c406041178262 0x406080807a8183 0xdc49586871265) (w 0x51605083988263 0x3d8a0a4c6811265 0x524098414b86da 0x35ac2a880368263))) (q (q (w 0x2940bf81ca8293 0x4c40908e76829b 0x2e0b8800a829f 0x3f7a0a8c0370b0d) (w 0x2d4043818b030e 0x55601b857882a7 0x1e62e780791941 0x1a942ce85d3026d)) (q (w 0x361a09bc0050a3a 0x168c0534157806e 0xdc06380770a32 0xd340898d86814f) (w 0x29c01b81598b46 0x11a405f834c814f 0x4c05380371196 0x39cc0a2804482b7)))) (q (q (q (w 0xd340fe81ff1ba6 0x2dc05c80a7006e 0x4c0a8815b088e 0x1af4041839082bb) (w 0x2adc07a85e70d7e 0x37428c851f054e 0x9c0ae80c700ee 0x7f40ff815b088a)) (q (w 0x4c0538151006e 0x1140a2835e804f 0x9405c80b700ea 0x1a841a6846904be) (w 0x9c166823d01ce 0xdc0098151014e 0x4da012c1fd03fe 0x94010800503a6))) (q (q (w 0xdc01c81588043 0xc04e8ac8804b 0xdc0aa80390007 0xd9c15b8a50804f) (w 0x4444b080ab023e 0x2c03c85b70652 0x219c4898049010e 0x9c123893f18ae)) (q (w 0xdc01281fd03fe 0x168c06d400b8afe 0xdc05980f4804b 0x11606385a3004f) (w 0x361c062812d1add 0x3742e182a70146 0x17d42f38367017e 0x12fc25b8b570186))))) (q (q (q (q (w 0x11c07380270762 0x840058e21008a 0x2fa013c0c7006e 0x31c013852107ce) (w 0x9e0058021006e 0x11601380370b41 0xdc01380870699 0x3ee44e8404782ae)) (q (w 0x3ac1b38243131a 0x1964062834d06c2 0x1a842db84c101fa 0x8e411a82150282) (w 0x11c19383290416 0x5540fe81510012 0x55c02284f1004e 0xdc010800b1c42))) (q (q (w 0x23c05e834c8043 0x8401381fd006e 0x28a4013c1570043 0xe1c0774045806e) (w 0x11e01b80e30706 0x345a01ec03d12b9 0x95408c8cd9088e 0x3c044807280f3)) (q (w 0x1efc6248091011a 0x100429c821b03ca 0x377401582c900f2 0x182c0fe8a3b19b2) (w 0x1e63c18ce28057 0x202041c6871001 0x341c5bc83a1067e 0x247467b836d0fb2)))) (q (q (q (w 0x1a1c09888a11316 0x1e7c2c78757089e 0x2062c082471392 0x160c44380e910f5) (w 0x2240408a1e8113 0x91c4e4879f1b12 0x1a1c57540818b02 0x23e123886116d6)) (q (w 0xd5c1578a7910c5 0x1e8454e8cf10bea 0x2242ab8d8906ea 0x160c040808f09ee) (w 0x91c61d8581048e 0x1604123803f0b02 0x1ea45028082807f 0x1604123803f0b26))) (q (q (w 0x1a9411c807a807f 0x134069833d0103 0xd8c36183610506 0x14fc2a289a90716) (w 0x743cf404d92de 0x1414026844d114e 0x262c45084f10ffe 0x268a00ec13112de)) (q (w 0x349c6bf844b0c72 0xfcc41486d3003a 0x7a44d08013002a 0x378c6d982a104a2) (w 0x3b4c06b8133027e 0x25fc4b780911142 0x1f2a00ac1311932 0x142c2b8838b0116)))))) (q (q (q (q (q (w 0x8e435281070066 0x5c403d88f90ed2 0xc2a00ecc990086 0x3b4c06b801504a2) (w 0x240c4268c99003a 0x6040ba817f02f6 0x16042be887112de 0x5b406880d3067a)) (q (w 0x763658036802b 0x3c2019c05303d1 0x1b6c1d0839f045e 0x746b7404393be) (w 0x7240a6814e809b 0x20e09886d280a7 0x1c7a044c131154d 0x4c4363408b8262))) (q (q (w 0x28e0988602811f 0x3dfa03ec13100f9 0x4c43ff40a78262 0xc609880308167) (w 0x14202ec13100b9 0x54c07640518262 0xde01b80fa816f 0x346205cc5810b41)) (q (w 0x30e057809b17ca 0x254a058c1fd0161 0x285407080ab1db6 0x204405b824313a2) (w 0x7fc11c8a5f0732 0x82c10f8baf023e 0x2c405e80b50652 0x16dc493808706ce)))) (q (q (q (w 0x2d408883288163 0x2c605880bd810e 0x16144bc800312cd 0x17a001c9530b06) (w 0xf042d18055195e 0x2b3c3ab83a1055e 0x1bc38889c912f2 0x5b454481c907b6)) (q (w 0x3fc1b380ed01ca 0x2d419480bd023e 0xc0588927010e 0x15f4034400390f6) (w 0x168c068811280ab 0x96408089c480d3 0x1a40688005016e 0x1a602a857d0af6))) (q (q (w 0x1e1404c80a508c5 0x150c02e808b011e 0x39ac00b406f8a82 0x16041398150802f) (w 0x19204cc57d0b0a 0x1961c68ccd0ae2 0x387c18183d70075 0x1d5c3cf83a10746)) (q (w 0x9f414283628077 0x160406c81508163 0x23a05ec57d0b0a 0x19476940c582f6) (w 0x34c4268b1b1d16 0x16042c281510d02 0x54434089a90afa 0x201c2be85810b0a))))) (q (q (q (q (w 0xb9429f8547003a 0x16140a886810b1e 0x3ca032c57d0b02 0x724054812100de) (w 0x1a0445080150396 0x2a4079406f889e 0x29f403740d38396 0x1943d4879f140a)) (q (w 0x16042c281510896 0x19605e80990afa 0x54434080150179 0x1be2be85810b0a) (w 0x26a206bc681100d 0x4e409489a11736 0xd4c48140d99da6 0x36419482dd05c6))) (q (q (w 0x35c73d800d0486 0x2ac08f85b7131e 0x1bc5c981c9012e 0x54434080bd0132) (w 0x28142be85810b0a 0x1e7c53e87a90db6 0x52c481406f8b26 0x16dc32183ed1ba6)) (q (w 0x2ac295852d1342 0x213408d8547060a 0x1bc3408091002a 0x281436d8a7d003a) (w 0x1942c987a90f3e 0x2642c0858502a2 0x762be8149017a 0x2684121811506a5)))) (q (q (q (w 0x39a413880411206 0x25c76980671662 0xca2020c0ab0b6e 0x10408e832d019a) (w 0x2ac08f85b7131e 0x201c00a8b930392 0x1b6c53e8afd001a 0x114c3d4879f140a)) (q (w 0x26400e86251c3e 0x16140a88681017a 0x2e5200ec57d0b02 0x2f404c801d002a) (w 0x16042c281510d02 0x7bc1c0401d8afa 0x150c05980510ea6 0x222020c1230a8a))) (q (q (w 0x10f41e383ef0e46 0x16443cf877b087e 0xe8c1cf82bd0082 0x289c0e68123028e) (w 0x14044ef8a05029a 0x106229837d0a0a 0xaf42e580a3174d 0x9e401d40658582)) (q (w 0x1941d0862f0c5a 0xf1c4e480010eae 0x149439187af0396 0x1644044808b0a8a) (w 0x10fc21e8dc5114e 0x1043c187a90fa2 0x622985050a02 0x1f446e180a30c59))))))))) (q (q (q (q (q (q (w 0x275c1c0403b8f06 0xe841d1833b028e 0xee01d89df140a 0x5ec317870f0391) (w 0x7c40a780830b96 0x1ebc1e3803b03da 0x2cc04587230ea6 0x15142a3854300ba)) (q (w 0x29422985050a02 0x19ca01dc0010152 0xcec19f86a51162 0x277c57983a10746) (w 0x2ecc3d487a30b86 0x1414278803b0b22 0x29fc079403b88a6 0x3dc38940418b22))) (q (q (w 0x72424982df0216 0x2cc028808f0daa 0x54020854300ba 0xec16082bd1142) (w 0x114c00080a50152 0x628286790d02 0x268c4d48a4f1341 0x1061f6803b8122)) (q (w 0x2b3c3bf852f1b86 0x72424987110e2a 0x15140528051011e 0x2b54282805d0a86) (w 0x1440bf80c480a3 0x141402e8723078e 0x10f46e2804080a3 0x48c0e687150efe)))) (q (q (q (w 0x434080510152 0x54404c80bd0292 0x13342be85810b0a 0x1a04450801d0a8a) (w 0x15f42c0858502a2 0x228400a80d28083 0x1ea43cf8a0514fa 0x2f404c80410b22)) (q (w 0x16042c281510d02 0x10600e85050afa 0x19041f6807d0075 0x2a74295886f0a5a) (w 0x540298711159e 0x2640a480010d02 0x15f42c0858502a2 0x1414280858b099a))) (q (q (w 0x2f4020844d0166 0x54434088a1003a 0xcf42be85810b0a 0x15f42c0858502a2) (w 0x16140a8868112de 0x1a044c5857d0b02 0x15f42c0858502a2 0x13bc5f281088003)) (q (w 0x2834525851507be 0x54402c8013027a 0x42be85810b0a 0x16040a8833d001a) (w 0x542000c57d0b0a 0x15f42c085850eea 0x1a1c01e40018002 0x760008821002b))))) (q (q (q (q (w 0x342011c0230b45 0x64c0fc403b8002 0xce0198db30322 0x4343ac871100d5) (w 0x24023875506fe 0x5b4489858710ce 0x20405788911b66 0x15841238c57010e)) (q (w 0x255427884fd018e 0xf600e84f90002 0xf4019c0b50065 0x2bc0408891018e) (w 0x13c427c8c57048e 0xec00e800109fa 0x7400a8956803b 0x11c00240158002))) (q (q (w 0x315c123801d80d2 0x5201ec57b0002 0x2846d9404180aa 0x21c089800501de) (w 0x2c0008069015e 0x27453040518af6 0x2c01e80390002 0x2a1c02883470af6)) (q (w 0x104028857b0002 0xec00a84f1001a 0x341c36a80308017 0xac415987570f3e) (w 0x2ac7c58a511392 0x211200ac36f024e 0x161c59c8009008e 0x2554010803d12ae)))) (q (q (q (w 0x91c62b800d0016 0x4040a140318002 0x33c0428df9021e 0x21c006807700c2) (w 0xe60008c57048e 0x3fc2db80ab1429 0x82c0a180eb0486 0x34080807b0652)) (q (w 0x24fc62b8247010e 0xcc00080310b06 0x91c00680310072 0x43a018c00118ae) (w 0x315c1238031023e 0x352018c03b0002 0x2bc04d8e2117ca 0xb201cc00d0002))) (q (q (w 0x3400080771bca 0x401c80ef069a 0x494006803b0042 0xbc68c403d8002) (w 0xbe00080c700c2 0x2bdc04e858f12d1 0x27243cf802f0006 0x11c6d9816d16d6)) (q (w 0x161c01c800901de 0x3401080310016 0x401e8087068e 0x8401e801d0076) (w 0x42001c03b001a 0x323c710853107ce 0x407c80af0136 0x35ba004c57b001a)))))) (q (q (q (q (q (w 0x3042e1809506d2 0x25fc4a480bf1bca 0x160c0058001004a 0x4600680770af6) (w 0xb429980230205 0x3403b80110012 0x1fc1f3800e8013 0x1c404d8e210d42)) (q (w 0x340008ed3015e 0x1edc5c1400f8af6 0xbec1198d6f0596 0x22841b780150b6e) (w 0x25fc48189491316 0x1a1c093800b0002 0x23dc44180a68023 0x1bfc64581cd00c6))) (q (q (w 0x2e8c3d489df140a 0x765e7812707a2 0x1da40ec825313fd 0x3400d88d1031a) (w 0x168c06f82c90af6 0x3401f803b0056 0x228448180150b6e 0xc44c585831292)) (q (w 0x6e005857b12fe 0xcfc19d812f03bd 0x2e8c00e804302fa 0x35bc70f84530f52) (w 0x22841b780150036 0x25fc48189491316 0x4008800f04d6 0x1a2c093800d0016)))) (q (q (q (w 0x15ec0a485830a46 0xc434380090172 0x132008c0030076 0x8e42db84c10826) (w 0x252403d8215046a 0x34005800f12fe 0x1a1c004857b0b06 0xc00480110066)) (q (w 0x1a1c093803b001a 0xe0008d870062 0x360a004c0010185 0x16a001c0010006) (w 0x2cc2001c0030002 0x384a005caf9088e 0xb41a6400f8002 0x3bc12380290a7e))) (q (q (w 0x3c0048001004e 0x91c5df803b001a 0x361c00085790002 0x62004c0350002) (w 0x41400381950256 0x168c0258ced00e6 0x7fc101803700da 0x2c2d140078076)) (q (w 0xec00081130176 0x3ab40ca400b84a2 0x641b280b1050a 0x407782510016) (w 0x122003c0070076 0x1c0a8400f8076 0x2400180130076 0x1e01d800d004e))))) (q (q (q (q (w 0xdc036838306f1 0x2c6c340118076 0x1c008800101de 0x54400180130012) (w 0x3c02240078076 0x4c01d8009000e 0x14e402f40078006 0xec73580cb002e)) (q (w 0x28143cf80788013 0x115432a809f1392 0x160c6cb800b9706 0x3e0038001048e) (w 0x9843508f2b0bad 0x7c038851f00ae 0x4c01d81ff015e 0x1232008c003000e))) (q (q (w 0xec02781f9011a 0x8ca00ac003141a 0x4400a80090596 0x5600180070026) (w 0x79471d80750811 0xcb4004808d0056 0x1c01d898f0652 0x260018013141a)) (q (w 0x47c01a800f177d 0x91c00880150012 0x46c3800d0002 0x3e3c54a813a8013) (w 0x29b2007c0ad022e 0x201c26a84d908aa 0x25243b4800f0016 0x160c00082470d0e)))) (q (q (q (w 0x242d180df0192 0x3450680070076 0x46c180030026 0x361c0008247177e) (w 0x14ec07640098002 0xec0f581e70126 0x2c09a810e8017 0xec04383db1b62)) (q (w 0x361c00380030026 0x154003c0010012 0x168c131848c8013 0x40898087016e) (w 0x1c2bd803b0006 0xec00080051b0e 0x9000e 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h16 h59 h79 h92 h95 h96 h97 h111 h115 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2084276 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z909 82),Z1886,Z2776⟩,⟨⟨(R Z272 u2 2),Z3984,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1108 82),Z2059,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),Z2236,Z3441⟩,⟨⟨Z634,Z4136,Z634,Z634⟩,Z1525,(R u127 (R u111 Z2420 111) 127),Z3686⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z967 u115 115),(R u34 Z1924 34),Z2804⟩,⟨⟨Z310,(R Z4005 u115 115),Z310,Z310⟩,Z1156,(R Z2112 u97 97),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z513,(R Z4075 u96 96),Z513,Z513⟩,(R u59 Z1351 59),Z2271,Z3493⟩,⟨⟨Z681,(R Z4153 u115 115),Z681,Z681⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2512,Z3759⟩⟩,⟨⟨⟨Z173,Z3947,Z173,Z173⟩,(R Z1021 u92 92),(R (R Z1984 u47 47) u55 55),(R u59 Z2915 59)⟩,⟨⟨(R Z352 u79 79),Z4023,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1200,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,Z1412,Z2330,Z3560⟩,⟨Z722,Z1752,(R u59 Z2614 59),Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3965 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1065,Z2031,Z2992⟩,⟨⟨Z404,Z4041,Z404,Z404⟩,Z1259,(R u111 Z2201 111),Z3352⟩,⟨⟨(R Z612 u92 92),Z4120,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1496 u95 95) u125 125),Z2364,Z3620⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R Z916 u66 66) 82),Z1898,Z2782⟩,⟨⟨Z281,(R Z3988 u96 96),Z281,Z281⟩,(R u82 Z1115 82),Z2063,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,(R u18 Z1305 18),Z2247,Z3452⟩,⟨⟨Z651,Z4140,Z651,Z651⟩,Z1535,Z2435,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3934 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z972 18),(R u98 Z1938 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z318,Z4009,Z318,Z318⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3197⟩,⟨⟨Z524,Z4079,Z524,Z524⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2298 u47 47),Z3500⟩,⟨⟨Z698,(R Z4157 u115 115),Z698,Z698⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3764⟩⟩,⟨⟨⟨Z177,Z3952,Z177,Z177⟩,Z1037,(R Z2007 u119 119),Z2947⟩,⟨⟨(R Z378 u16 16),(R Z4028 u115 115),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1212,(R u98 Z2163 98),Z3318⟩,⟨⟨Z579,(R Z4108 u115 115),Z579,Z579⟩,Z1455,Z2335,Z3589⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1781,Z2654,Z3827⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3971 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1074,Z2043,Z2998⟩,⟨⟨(R u1 Z415 1),Z4045,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1268,(R u111 Z2209 111),Z3359⟩,⟨⟨(R Z616 u92 92),Z4124,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1501,Z2369,Z3637⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2736,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,Z1905,Z2789⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,Z1126,Z2077,(R u59 Z3074 59)⟩,⟨⟨(R Z483 u2 2),(R Z4067 u96 96),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1323 82),Z2257,Z3462⟩,⟨⟨Z663,Z4145,Z663,Z663⟩,(R Z1547 u96 96),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3938,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z984 18),(R u98 Z1948 98),Z2897⟩,⟨⟨Z332,Z4013,Z332,Z332⟩,Z1184,(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,Z1395,(R u111 Z2303 111),Z3538⟩,⟨⟨Z709,Z4161,Z709,Z709⟩,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3957,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1051,Z2017,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z396,Z4032,Z396,Z396⟩,Z1224,(R u59 Z2178 59),Z3325⟩,⟨⟨(R Z588 u16 16),Z4112,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1471 u31 31) u61 61),Z2342,Z3602⟩,⟨Z814,(R u34 Z1801 34),Z2692,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3975 u79 79) u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),Z2051,Z3013⟩,⟨⟨(R u1 Z423 1),Z4049,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,Z2223,Z3397⟩,⟨⟨Z620,Z4128,Z620,Z620⟩,Z1507,Z2375,Z3651⟩,⟨(R u18 Z890 18),Z1855,(R Z2751 u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3923,(R u1 Z92 1),(R u1 Z92 1)⟩,Z951,(R u34 Z1917 34),Z2799⟩,⟨⟨Z302,Z4000,Z302,Z302⟩,(R (R Z1151 u31 31) u55 55),Z2096,(R u59 Z3081 59)⟩,⟨⟨(R Z506 u66 66),(R Z4071 u96 96),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1341,Z2265,Z3467⟩,⟨⟨(R Z668 u79 79),Z4149,(R Z668 u79 79),(R Z668 u79 79)⟩,(R Z1552 u96 96),(R u111 Z2466 111),Z3741⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,(R u82 Z1000 82),Z1958,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z345,Z4017,Z345,Z345⟩,Z1192,(R u98 Z2148 98),Z3222⟩,⟨⟨Z546,Z4097,Z546,Z546⟩,Z1404,(R u111 Z2313 111),Z3547⟩,⟨⟨Z718,Z4165,Z718,Z718⟩,(R u98 Z1742 98),(R u59 Z2602 59),Z3808⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3961 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1058,Z2025,Z2965⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R Z1232 u96 96),(R u59 Z2190 59),Z3337⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,Z1481,Z2354,Z3615⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1814 34),(R Z2697 u115 115),Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3979 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),Z2055,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,Z2230,Z3424⟩,⟨⟨Z630,Z4132,Z630,Z630⟩,Z1513,Z2379,Z3670⟩,⟨(R u82 Z902 82),Z1875,Z2756,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3908,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z910 82),Z1888,Z2778⟩,⟨⟨Z275,Z3985,Z275,Z275⟩,(R u82 Z1109 82),Z2060,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4059 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1299 18),Z2240,Z3445⟩,⟨⟨Z639,Z4137,Z639,Z639⟩,Z1532,(R u127 (R u111 Z2422 111) 127),Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z969 u115 115),(R u98 Z1932 98),Z2805⟩,⟨⟨Z314,(R Z4006 u115 115),Z314,Z314⟩,Z1167,(R Z2114 u97 97),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z517,(R Z4076 u96 96),Z517,Z517⟩,(R u59 Z1361 59),Z2276,Z3495⟩,⟨⟨(R Z694 u16 16),(R Z4154 u115 115),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2537 u97 97) u115 115),Z3761⟩⟩,⟨⟨⟨Z174,Z3949,Z174,Z174⟩,Z1023,(R u111 Z1986 111),(R u59 Z2928 59)⟩,⟨⟨Z353,Z4024,Z353,Z353⟩,Z1202,(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4105,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1413,Z2331,Z3561⟩,⟨Z723,Z1763,Z2647,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3966 u79 79) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z2034,Z2994⟩,⟨⟨Z405,Z4042,Z405,Z405⟩,Z1262,(R u111 Z2203 111),Z3353⟩,⟨⟨Z613,Z4121,Z613,Z613⟩,(R (R Z1497 u95 95) u125 125),Z2365,Z3632⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R Z1900 u97 97),Z2783⟩,⟨⟨Z282,Z3993,Z282,Z282⟩,(R u82 Z1119 82),Z2064,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z462,Z4063,Z462,Z462⟩,(R u18 Z1306 18),Z2252,Z3456⟩,⟨⟨Z652,(R Z4141 u115 115),Z652,Z652⟩,Z1536,Z2446,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z973 18),(R u98 Z1942 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z320,Z4010,Z320,Z320⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z525,Z4081,Z525,Z525⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2299 u47 47) u61 61),Z3521⟩,⟨⟨Z700,Z4158,Z700,Z700⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3774⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,Z1038,Z2011,Z2948⟩,⟨⟨Z384,Z4029,Z384,Z384⟩,Z1214,Z2166,Z3319⟩,⟨⟨Z581,Z4109,Z581,Z581⟩,(R Z1468 u31 31),Z2337,Z3591⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1795 u97 97) u115 115),Z2671,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3972 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,Z2044,Z3003⟩,⟨⟨(R u1 Z417 1),Z4046,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1271,Z2211,Z3375⟩,⟨⟨(R Z617 u92 92),Z4125,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1502,Z2370,Z3639⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,(R (R Z2747 u119 119) u125 125),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3918,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z941,(R u34 Z1910 34),Z2793⟩,⟨⟨(R Z296 u66 66),Z3997,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1129,Z2083,(R u59 Z3075 59)⟩,⟨⟨Z486,(R Z4068 u96 96),Z486,Z486⟩,(R u82 Z1332 82),Z2258,Z3463⟩,⟨⟨Z664,Z4146,Z664,Z664⟩,(R Z1548 u96 96),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3939,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),(R u98 Z1949 98),Z2901⟩,⟨⟨Z333,Z4014,Z333,Z333⟩,Z1187,(R u34 Z2132 34),(R Z3202 u61 61)⟩,⟨⟨Z536,(R Z4091 u115 115),Z536,Z536⟩,Z1399,(R u111 Z2304 111),Z3540⟩,⟨⟨Z711,Z4162,Z711,Z711⟩,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3801⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,Z2019,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z397,Z4033,Z397,Z397⟩,Z1227,Z2179,Z3327⟩,⟨⟨(R Z591 u16 16),Z4113,(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3604⟩,⟨Z816,(R u34 Z1803 34),Z2693,Z3842⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3976 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1088 18),Z2052,Z3015⟩,⟨⟨(R u1 Z424 1),(R Z4050 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2224,Z3405⟩,⟨⟨Z621,Z4129,Z621,Z621⟩,Z1509,Z2376,Z3652⟩,⟨(R u18 Z894 18),Z1866,(R (R Z2752 u119 119) u125 125),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,(R u34 Z1918 34),Z2800⟩,⟨⟨Z307,Z4002,Z307,Z307⟩,(R (R Z1153 u31 31) u55 55),Z2102,Z3091⟩,⟨⟨(R Z509 u66 66),(R Z4072 u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u59 Z1345 59),Z2266,Z3488⟩,⟨⟨(R Z670 u79 79),Z4150,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1617,(R u111 Z2470 111),Z3745⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3944,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1008 82),(R (R Z1979 u47 47) u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),Z4018,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1196,(R u98 Z2151 98),Z3223⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,Z1406,(R u111 Z2315 111),Z3553⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u59 Z2603 59),Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3962 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1059,Z2026,Z2977⟩,⟨⟨Z401,Z4038,Z401,Z401⟩,(R Z1233 u96 96),(R Z2192 u47 47),Z3339⟩,⟨⟨Z598,Z4117,Z598,Z598⟩,Z1490,Z2361,Z3617⟩,⟨Z830,Z1824,Z2700,Z3855⟩⟩,⟨⟨⟨Z244,(R Z3980 u79 79),Z244,Z244⟩,(R u18 Z1095 18),Z2056,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2232,Z3427⟩,⟨⟨Z631,Z4133,Z631,Z631⟩,Z1514,(R u127 (R u111 Z2411 111) 127),Z3680⟩,⟨(R u82 Z903 82),Z1877,Z2761,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3909,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z912 82),Z1892,Z2779⟩,⟨⟨Z276,Z3986,Z276,Z276⟩,(R u82 Z1113 82),Z2061,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1302 18),Z2241,Z3446⟩,⟨⟨Z643,Z4138,Z643,Z643⟩,Z1533,(R u127 (R u111 Z2425 111) 127),Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u98 Z1936 98),Z2859⟩,⟨⟨Z315,Z4007,Z315,Z315⟩,(R Z1176 u95 95),(R Z2115 u97 97),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z518,(R Z4077 u96 96),Z518,Z518⟩,Z1381,Z2285,Z3496⟩,⟨⟨(R Z695 u16 16),(R Z4155 u115 115),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u97 97) u115 115),Z3762⟩⟩,⟨⟨⟨Z175,Z3950,Z175,Z175⟩,Z1025,(R u111 Z1993 111),Z2932⟩,⟨⟨(R Z374 u16 16),Z4025,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1205,(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨⟨Z565,Z4106,Z565,Z565⟩,Z1418,Z2332,Z3581⟩,⟨Z735,Z1765,Z2652,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3969 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1070,Z2040,Z2995⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1264,Z2205,Z3355⟩,⟨⟨(R Z614 u92 92),Z4122,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1499 u95 95) u125 125),Z2367,Z3633⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,Z924,(R Z1901 u97 97),Z2787⟩,⟨⟨Z287,Z3994,Z287,Z287⟩,(R u82 Z1120 82),Z2070,(R u59 Z3042 59)⟩,⟨⟨Z471,Z4064,Z471,Z471⟩,(R u82 Z1319 82),Z2253,Z3458⟩,⟨⟨Z653,(R Z4142 u115 115),Z653,Z653⟩,Z1545,(R (R Z2456 u47 47) u64 64),Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3936,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R u98 Z1943 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z329,Z4011,Z329,Z329⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z529,Z4083,Z529,Z529⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3524⟩,⟨⟨Z701,Z4159,Z701,Z701⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3793⟩⟩,⟨⟨⟨Z185,(R Z3955 u115 115),Z185,Z185⟩,Z1046,Z2013,Z2958⟩,⟨⟨Z388,Z4030,Z388,Z388⟩,Z1215,Z2170,Z3321⟩,⟨⟨Z585,Z4110,Z585,Z585⟩,(R (R Z1469 u31 31) u61 61),Z2339,Z3595⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1796 u97 97) u115 115),Z2690,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3973 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1077 18),Z2045,Z3004⟩,⟨⟨(R u1 Z420 1),Z4047,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R u111 Z2214 111),Z3378⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1503,Z2371,Z3641⟩,⟨(R u18 Z886 18),Z1852,(R (R Z2748 u119 119) u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3919 u79 79),Z88,Z88⟩,Z948,(R u34 Z1911 34),Z2794⟩,⟨⟨(R Z298 u66 66),Z3998,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1132,Z2088,(R u59 Z3079 59)⟩,⟨⟨Z497,(R Z4069 u96 96),Z497,Z497⟩,(R u82 Z1334 82),Z2259,Z3464⟩,⟨⟨(R Z666 u79 79),Z4147,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1549 u96 96),(R u111 Z2462 111),Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3940 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z336,Z4015,Z336,Z336⟩,Z1190,(R u34 Z2137 34),Z3220⟩,⟨⟨Z541,Z4093,Z541,Z541⟩,Z1400,(R u111 Z2306 111),Z3542⟩,⟨⟨Z713,Z4163,Z713,Z713⟩,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,Z2020,(R Z2962 u123 123)⟩,⟨⟨Z398,Z4034,Z398,Z398⟩,(R Z1229 u96 96),(R u59 Z2180 59),Z3328⟩,⟨⟨Z592,Z4114,Z592,Z592⟩,Z1478,Z2344,Z3613⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1810 34),(R Z2695 u115 115),Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3977 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),Z2053,Z3016⟩,⟨⟨(R u1 Z426 1),Z4051,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1282,Z2228,Z3412⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1510,Z2377,Z3653⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,Z2753,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3925 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z965 u115 115),(R u34 Z1922 34),Z2801⟩,⟨⟨Z308,Z4003,Z308,Z308⟩,(R (R Z1154 u31 31) u55 55),Z2106,Z3111⟩,⟨⟨(R Z510 u66 66),(R (R Z4073 u96 96) u115 115),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1349,Z2268,Z3489⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,(R (R Z1628 u31 31) u64 64),(R Z2487 u128 128),Z3756⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3945,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1009 82),(R (R Z1982 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨(R Z350 u79 79),(R Z4019 u96 96),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1197,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z548,Z4101,Z548,Z548⟩,Z1407,(R Z2327 u125 125),Z3555⟩,⟨⟨Z720,Z4167,Z720,Z720⟩,Z1746,(R u59 Z2608 59),Z3810⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3963 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1063,Z2028,Z2978⟩,⟨⟨Z402,Z4039,Z402,Z402⟩,Z1235,(R u111 Z2197 111),Z3341⟩,⟨⟨Z604,(R Z4118 u115 115),Z604,Z604⟩,(R Z1494 u95 95),Z2362,Z3618⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2710,Z3861⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,(R u82 Z1103 82),Z2057,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),Z2233,Z3434⟩,⟨⟨Z632,Z4134,Z632,Z632⟩,Z1515,(R u127 (R u111 Z2414 111) 127),Z3682⟩,⟨(R u82 Z906 82),Z1881,Z2762,(R Z3903 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3912 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z914 82),Z1894,Z2781⟩,⟨⟨Z277,(R Z3987 u96 96),Z277,Z277⟩,(R u82 Z1114 82),Z2062,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u65 Z452 65),Z4061,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2242,Z3451⟩,⟨⟨Z650,Z4139,Z650,Z650⟩,Z1534,(R u111 (R Z2430 u79 79) 111),Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),(R u98 Z1937 98),Z2875⟩,⟨⟨Z317,Z4008,Z317,Z317⟩,(R (R Z1177 u95 95) u119 119),(R Z2116 u97 97),Z3177⟩,⟨⟨Z519,(R Z4078 u96 96),Z519,Z519⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3498⟩,⟨⟨(R Z697 u16 16),(R Z4156 u115 115),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3763⟩⟩,⟨⟨⟨Z176,Z3951,Z176,Z176⟩,Z1032,(R u111 Z1999 111),Z2946⟩,⟨⟨(R Z377 u16 16),Z4027,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1211,(R u98 Z2161 98),Z3317⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,Z1447,Z2333,Z3582⟩,⟨(R (R Z746 u16 16) u47 47),Z1770,Z2653,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3970 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1072,Z2041,Z2997⟩,⟨⟨(R u1 Z411 1),(R Z4044 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1265,(R u111 Z2207 111),Z3357⟩,⟨⟨(R Z615 u92 92),Z4123,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1500,Z2368,Z3635⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z2733,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3916,(R u65 Z29 65),(R u65 Z29 65)⟩,Z935,(R Z1904 u97 97),Z2788⟩,⟨⟨Z288,Z3995,Z288,Z288⟩,(R u82 Z1121 82),Z2076,Z3071⟩,⟨⟨Z472,(R Z4065 u96 96),Z472,Z472⟩,(R u82 Z1322 82),Z2255,Z3460⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,Z1546,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3729⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3937,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u98 Z1944 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z330,Z4012,Z330,Z330⟩,Z1182,(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z530,Z4085,Z530,Z530⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3536⟩,⟨⟨Z707,Z4160,Z707,Z707⟩,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3794⟩⟩,⟨⟨⟨Z186,Z3956,Z186,Z186⟩,Z1048,Z2016,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z394,Z4031,Z394,Z394⟩,Z1218,(R u59 Z2173 59),Z3323⟩,⟨⟨(R Z587 u16 16),Z4111,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z1470 u31 31) u61 61),Z2341,Z3596⟩,⟨(R (R Z750 u31 31) u47 47),Z1799,Z2691,Z3831⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3974 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),Z2047,Z3007⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R Z2220 u123 123),Z3395⟩,⟨⟨Z619,(R Z4127 u115 115),Z619,Z619⟩,Z1504,Z2374,Z3642⟩,⟨(R u18 Z887 18),Z1854,(R (R Z2750 u119 119) u125 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3921,(R u1 Z91 1),(R u1 Z91 1)⟩,Z949,(R u34 Z1916 34),Z2795⟩,⟨⟨Z300,Z3999,Z300,Z300⟩,(R Z1150 u31 31),Z2093,(R u59 Z3080 59)⟩,⟨⟨Z498,(R Z4070 u96 96),Z498,Z498⟩,(R Z1337 u92 92),Z2261,Z3465⟩,⟨⟨(R Z667 u79 79),Z4148,(R Z667 u79 79),(R Z667 u79 79)⟩,(R Z1550 u96 96),(R u111 Z2463 111),Z3739⟩⟩,⟨⟨⟨Z139,Z3941,Z139,Z139⟩,(R u82 Z999 82),Z1955,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z342,Z4016,Z342,Z342⟩,Z1191,(R u98 Z2145 98),Z3221⟩,⟨⟨Z542,Z4095,Z542,Z542⟩,Z1401,Z2311,Z3543⟩,⟨⟨Z715,Z4164,Z715,Z715⟩,(R u98 Z1740 98),(R u59 Z2596 59),Z3806⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,Z1057,Z2021,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z399,(R Z4035 u96 96),Z399,Z399⟩,(R Z1230 u96 96),(R u59 Z2186 59),Z3335⟩,⟨⟨Z595,Z4115,Z595,Z595⟩,Z1479,Z2345,Z3614⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1813 34),(R Z2696 u115 115),Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3978 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1093 18),Z2054,Z3017⟩,⟨⟨Z429,Z4053,Z429,Z429⟩,Z1285,Z2229,Z3417⟩,⟨⟨Z628,Z4131,Z628,Z628⟩,Z1512,Z2378,Z3661⟩,⟨(R u82 Z901 82),Z1874,Z2755,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3928,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z966 u115 115),(R u34 Z1923 34),Z2802⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,(R (R Z1155 u31 31) u55 55),Z2109,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,(R Z4074 u96 96),Z512,Z512⟩,(R u59 Z1350 59),Z2269,Z3491⟩,⟨⟨Z679,Z4152,Z679,Z679⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2488,Z3758⟩⟩,⟨⟨⟨Z172,(R Z3946 u96 96),Z172,Z172⟩,(R u82 Z1012 82),(R (R Z1983 u47 47) u55 55),Z2912⟩,⟨⟨(R Z351 u79 79),Z4022,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1199,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z554,Z4103,Z554,Z554⟩,Z1411,Z2329,Z3559⟩,⟨Z721,Z1751,(R u59 Z2609 59),Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3964 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1064,Z2029,Z2989⟩,⟨⟨Z403,Z4040,Z403,Z403⟩,Z1245,Z2200,Z3351⟩,⟨⟨Z606,Z4119,Z606,Z606⟩,(R (R Z1495 u95 95) u125 125),Z2363,Z3619⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3983,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1107 82),Z2058,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u65 Z446 65),Z4057,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1296 18),Z2235,Z3439⟩,⟨⟨Z633,(R Z4135 u115 115),Z633,Z633⟩,Z1516,(R u127 (R u111 Z2416 111) 127),Z3684⟩,⟨(R u82 Z907 82),Z1882,Z2768,Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
