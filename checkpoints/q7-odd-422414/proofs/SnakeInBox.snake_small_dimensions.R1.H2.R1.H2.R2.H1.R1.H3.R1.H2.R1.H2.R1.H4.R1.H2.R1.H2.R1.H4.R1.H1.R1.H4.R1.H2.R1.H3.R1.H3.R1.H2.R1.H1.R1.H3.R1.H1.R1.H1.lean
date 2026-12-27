import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (lf 1008894837687255184) (lf 120410282221707) (lf 1657386792259289136)) (node (node (lf 918828891648401546) (lf 138553498501216) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913991695816810658) (lf 132506252353741) (lf 3350935)) (node (lf 1237015) (lf 133603213631667) (lf 122610245001371) (lf 3162443)) (node (lf 1286173) (lf 68723839311917) (lf 893029) (lf 9664380944))) (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 1482921) (lf 7315628109) (lf 134156727894194)) (node (lf 113810124972175) (lf 15906250925) (lf 133604958691475) (lf 3424537)) (node (lf 819742003734659206) (lf 16443154611) (lf 53332555702301) (lf 3473761)) (node (lf 6936696433977169445004) (lf 1441187618913452064) (lf 16175145129) (lf 128653061865496))) (node (node (node (lf 92919001325703) (lf 983104) (lf 92919001325703) (lf 92919001325703)) (lf 1384489) (lf 1504246261309030414) (lf 991319)) (node (lf 97316510998665) (lf 1450033) (lf 16443482325) (lf 3326245)) (node (lf 17044376608787) (lf 35737953558553) (lf 139103053717661) (lf 3244397)) (node (lf 999886538786652302) (lf 12027664485213765386246) (lf 68727060930667) (lf 138548935098396))) (node (node (node (lf 11476787339) (lf 15033172054) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 53331750412305) (lf 1711436585662906428)) (node (lf 10403094675) (lf 132503030849681) (lf 66526963769429) (lf 3473723)) (node (lf 102814874558603) (lf 103916399583387) (lf 123710025212121) (lf 3219847)) (node (lf 53330676293661) (lf 15638077641) (lf 1135037413930401964) (lf 12483584058)))) (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 811043) (lf 129206509461643) (lf 132507057660081)) (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 123709085524113) (lf 3383707)) (node (lf 47830836371475) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3457359)) (node (lf 85835946946058649289785356) (lf 139100906021045) (lf 16040878247) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 10846928731713944436742) (lf 15906480331) (lf 68727597867123)) (node (lf 113811198697611) (lf 1433647) (lf 1744981) (lf 3490077)) (node (lf 84628054252200188107210772) (lf 1098981675319574676) (lf 139103322218715) (lf 3162467)) (node (lf 8117414155484147122316) (lf 614467) (lf 1630362445917470794) (lf 10940022812))) (node (node (node (lf 110512261243017) (lf 14630469699) (lf 110512261243017) (lf 110512261243017)) (lf 7046766631) (lf 113813078204559) (lf 712759)) (node (lf 6493974569610265067656) (lf 35737416622097) (lf 5973401671) (lf 3326247)) (node (lf 32437539397651) (lf 66524816023605) (lf 15101321435) (lf 3375473)) (node (lf 35736342749213) (lf 1646665) (lf 110016382146554406048989228) (lf 102265185058846))) (node (node (node (lf 13624500363) (lf 16241279062) (lf 13624500363) (lf 13624500363)) (lf 90068884532266470469812234) (lf 62128917192777) (lf 139104597410012)) (node (lf 12013723795) (lf 1080961229026328744) (lf 123709622395033) (lf 3350935)) (node (lf 120407194820755) (lf 103366643761306) (lf 123710025113761) (lf 3506557)) (node (lf 53330676293649) (lf 15638012041) (lf 16175194319) (lf 704547)))) (node (node (node (node (lf 1335443) (lf 12214337590) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 1053955576194228362) (lf 1085498367650955440)) (node (node (lf 43433863667727) (lf 16107110512) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 8265082710607389065360) (lf 3178765)) (node (lf 87421443301523) (lf 7852171315) (lf 53332555817037) (lf 3359067)) (node (lf 86322065875085) (lf 139100905971869) (lf 130857454583974) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 138550948364346) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 14027432077) (lf 139104664576213)) (node (lf 7600770206283894702214) (lf 1360113478899384334) (lf 7852433429) (lf 3473695)) (node (lf 119307280507017) (lf 3691307031) (lf 139103053766861) (lf 3211625)) (node (lf 1288047087694594062) (lf 630851) (lf 130307900334251) (lf 113260167282716))) (node (node (node (lf 1006739467) (lf 13825130574) (lf 1006739467) (lf 1006739467)) (lf 7046897705) (lf 8781587041621250719886) (lf 8121131065)) (node (lf 7674638256168252850312) (lf 62126769446957) (lf 5839151127) (lf 3457327)) (node (lf 50029859659787) (lf 94300641405253634983526424) (lf 14967070879) (lf 3506545)) (node (lf 53328528793625) (lf 7047159881) (lf 132507057873101) (lf 119857371365406))) (node (node (node (lf 42333143965709) (lf 14630559834) (lf 42333143965709) (lf 42333143965709)) (lf 102815948431499) (lf 132505178595533) (lf 1139544861982818492)) (node (lf 14161436819) (lf 92487031301390908245950482) (lf 1558296054712647706) (lf 3506497)) (node (lf 120409073868947) (lf 35738222026797) (lf 1013431976446263456) (lf 85771570872336)) (node (lf 88521357598865) (lf 58829979639883) (lf 16040943791) (lf 15033720928)))) (node (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 1384611) (lf 6241755211) (lf 134706483716275)) (node (lf 87420906365063) (lf 12684992683) (lf 50033618231379) (lf 3457297)) (node (lf 100615582834823) (lf 4094074901) (lf 68725718605853) (lf 3539291)) (node (lf 121508719763613) (lf 1135011022027194524) (lf 66528037642281) (lf 10201071640))) (node (node (node (lf 1122313) (lf 14630469696) (lf 1122313) (lf 1122313)) (lf 12282355879) (lf 1695823) (lf 138554908754100)) (node (lf 82209907429036952849072136) (lf 1071953480082866342) (lf 14295916693) (lf 3195173)) (node (lf 972865490711134356) (lf 12282282134) (lf 123709890928797) (lf 3391851)) (node (lf 720663361889681550) (lf 1745097) (lf 1071986469458690218) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 131955220676686) (lf 10403029131) (lf 10403029131)) (lf 15637749927) (lf 1712209) (lf 66527500640313)) (node (lf 1812111379) (lf 97318524526737) (lf 53332287348809) (lf 3309875)) (node (lf 102815008792731) (lf 1414163272302936090) (lf 53332555800657) (lf 3252619)) (node (lf 35736342732825) (lf 14564270279) (lf 139104396091597) (lf 133051511095326))) (node (node (node (lf 95117487743115) (lf 138553095848026) (lf 95117487743115) (lf 95117487743115)) (lf 129205167055019) (lf 114912858284177) (lf 3187075)) (node (lf 99516339658901) (lf 102816485367955) (lf 122610379350171) (lf 3195205)) (node (lf 8043618172539944263826) (lf 68723570860061) (lf 16309379299) (lf 100065222246416)) (node (lf 123705863938201) (lf 99740291233316286277107722) (lf 1974385) (lf 16241680498))))) (node (node (node (node (node (lf 548871) (lf 100067235512366) (lf 548871) (lf 548871)) (lf 319523) (lf 129206375243915) (lf 132507192074449)) (node (node (lf 1171471) (lf 15704342629) (lf 1171471) (lf 1171471)) (lf 8633859947400709554314) (lf 123709085556881) (lf 3482023)) (node (lf 17044108140563) (lf 133602945163411) (lf 999920078253867210) (lf 3195211)) (node (lf 51129237069837) (lf 68723839311901) (lf 958565) (lf 119856431841296))) (node (node (node (lf 2617434119) (lf 12482953274) (lf 2617434119) (lf 2617434119)) (lf 1482925) (lf 6241755149) (lf 134156727763122)) (node (lf 113811198713999) (lf 15906349229) (lf 133605361344659) (lf 3522841)) (node (lf 1253401) (lf 12685058197) (lf 68725987057693) (lf 3490145)) (node (lf 8117288054694580748428) (lf 1441187618913386528) (lf 132506789159081) (lf 10201530392))) (node (node (node (lf 110511187370119) (lf 16912449600) (lf 110511187370119) (lf 110511187370119)) (lf 3288670247) (lf 1504245711217672206) (lf 991287)) (node (lf 114908697043081) (lf 35737416622125) (lf 14832803989) (lf 3162407)) (node (lf 17044376608779) (lf 66524816023607) (lf 139103053652125) (lf 3309933)) (node (lf 1318945) (lf 13893181639) (lf 62129722712141) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 827478) (lf 13624270987) (lf 13624270987)) (lf 58827026571307) (lf 62127843434513) (lf 1711436585126035516)) (node (lf 12013707411) (lf 132503030833297) (lf 66526963769417) (lf 3506491)) (node (lf 120407060603019) (lf 846779546229620890) (lf 123710025212113) (lf 3375485)) (node (lf 35736342700049) (lf 14027399305) (lf 1135039063399170220) (lf 1335360)))) (node (node (node (node (lf 1335431) (lf 11677925422) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 129207314768011) (lf 1085498367919587536)) (node (node (lf 25840603750411) (lf 131957099724906) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 132505178546321) (lf 3211529)) (node (lf 30238650327047) (lf 1482805) (lf 999919527894007962) (lf 3490127)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 15235342503) (lf 9664659472))) (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 13758980237) (lf 68727597867093)) (node (lf 96217938911367) (lf 11142049619144025096206) (lf 6241853525) (lf 3359007)) (node (lf 84628054252200188107210760) (lf 1499191) (lf 123709890977949) (lf 3309923)) (node (lf 8117414157133615890572) (lf 680003) (lf 1630362445917470762) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 15704342595) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825606697) (lf 122609439662223) (lf 1684412238985347126)) (node (lf 7674566190327676371080) (lf 62126769446959) (lf 5973401623) (lf 3162411)) (node (lf 50031738724379) (lf 35737953443865) (lf 15101321423) (lf 3408241)) (node (lf 53328528793629) (lf 5973352521) (lf 110016824868412175078228012) (lf 10603724830))) (node (node (node (lf 7453250302387237781643) (lf 983126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082665643) (lf 53331750363153) (lf 139104597409980)) (node (lf 14161207443) (lf 1080961229026328720) (lf 119311240331416) (lf 3375425)) (node (lf 102815008776331) (lf 102816283967642) (lf 1013431976714764496) (lf 3539325)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 16175194287) (lf 1335382)))) (node (node (node (node (lf 89070240874630) (lf 113261912113206) (lf 89070240874630) (lf 89070240874630)) (lf 434217) (lf 1053962173263995018) (lf 1085497268139327664)) (node (node (lf 87420906365067) (lf 138554572243056) (lf 87420906365067) (lf 87420906365067)) (lf 4094009357) (lf 8855378520966094717072) (lf 3244301)) (node (lf 100615582834835) (lf 4094107701) (lf 68725987057755) (lf 3391835)) (node (lf 103914386186389) (lf 139100905906333) (lf 130857051930790) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 548928) (lf 13355901063) (lf 13355901063)) (lf 12282306727) (lf 15906611405) (lf 139104664576181)) (node (lf 7600842263877932630150) (lf 1360112928808026126) (lf 14564368595) (lf 3490079)) (node (lf 119307280490633) (lf 100617327796375) (lf 121510733389981) (lf 3309929)) (node (lf 1288047087694561294) (lf 696387) (lf 130307900137643) (lf 10469687324))) (node (node (node (lf 1812062219) (lf 119860592590926) (lf 1812062219) (lf 1812062219)) (lf 7046766601) (lf 8781650092566125297806) (lf 8121032793)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 5839052823) (lf 3506479)) (node (lf 50031738740763) (lf 1531963) (lf 14966972575) (lf 3539313)) (node (lf 35736342749201) (lf 5973286921) (lf 132507057873069) (lf 123155906297886))) (node (node (node (lf 9887797121270329483274) (lf 128657491050586) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129205167038635) (lf 114912858316945) (lf 1958111)) (node (lf 7748434236364146507923) (lf 102816619602099) (lf 1558296054712582170) (lf 3522881)) (node (lf 120409073868939) (lf 35738222026781) (lf 1013430876934635680) (lf 86871082516496)) (node (lf 123705863954585) (lf 50033081278475) (lf 1958095) (lf 15704342563)))) (node (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 7315497035) (lf 134706483585203)) (node (lf 96216999387271) (lf 11611234445) (lf 63228026216531) (lf 3490065)) (node (lf 100615985488019) (lf 7852236853) (lf 68725987057749) (lf 3318163)) (node (lf 121506572181645) (lf 35738222010417) (lf 62129453998121) (lf 10201251864))) (node (node (node (lf 9740205152083657170950) (lf 15033172032) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11745419399) (lf 44535523139599) (lf 134706416484532)) (node (lf 79724190736521) (lf 1071953480082866318) (lf 14832836821) (lf 3227941)) (node (lf 972865490711134344) (lf 100617260679318) (lf 139103322218701) (lf 3457387)) (node (lf 999887088878043286) (lf 1745101) (lf 1071986469458493610) (lf 128653330300956))) (node (node (node (lf 11476770955) (lf 13825409102) (lf 11476770955) (lf 11476770955)) (lf 11879653513) (lf 53331750412365) (lf 2072701)) (node (lf 1812127763) (lf 132503030849709) (lf 66526963769431) (lf 3211577)) (node (lf 120407194837147) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3342711)) (node (lf 53328528777241) (lf 15638012103) (lf 139104396091565) (lf 10604183582))) (node (node (node (lf 95118293049483) (lf 128657893703776) (lf 95118293049483) (lf 95118293049483)) (lf 129204361715851) (lf 132506252353743) (lf 3195139)) (node (lf 117108525703317) (lf 133603213615283) (lf 121510733439179) (lf 3293509)) (node (lf 8043618172539944263818) (lf 35738221977629) (lf 133056612294818) (lf 102264245534736)) (node (lf 123705863938193) (lf 120410416455883) (lf 1657386792527921232) (lf 983075))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677466670) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 352291) (lf 129207314800843) (lf 132507057856721)) (node (node (lf 25840603766799) (lf 16107044965) (lf 25840603766799) (lf 25840603766799)) (lf 8633913990596238000266) (lf 132505178579089) (lf 3514795)) (node (lf 47830836387863) (lf 133603213598867) (lf 999920078253867162) (lf 3359055)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 15638225063) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 119859250413626) (lf 4764917767) (lf 4764917767)) (lf 98967590600866) (lf 14027432139) (lf 133605831098546)) (node (lf 96217938911371) (lf 15906218125) (lf 119860996235410) (lf 3375389)) (node (lf 48929945346057) (lf 16443220149) (lf 123709890978005) (lf 3514795)) (node (lf 8117414157133615939732) (lf 1441187618644951072) (lf 131957033337000) (lf 86871887822876))) (node (node (node (lf 92919001391241) (lf 13825065027) (lf 92919001391241) (lf 92919001391241)) (lf 3825541159) (lf 114912858300615) (lf 942167)) (node (lf 114910844559497) (lf 35737416622121) (lf 16443416725) (lf 3211559)) (node (lf 32437673631771) (lf 66524279136281) (lf 8265136760400524181660) (lf 3342701)) (node (lf 18144022470681) (lf 13893165191) (lf 62129722712109) (lf 95668115193886))) (node (node (node (lf 11476885643) (lf 15704342614) (lf 11476885643) (lf 11476885643)) (lf 58827831877675) (lf 62128917192781) (lf 139104664527069)) (node (lf 14161191059) (lf 132503030800529) (lf 66526963769369) (lf 3522875)) (node (lf 120409073885339) (lf 103366643826858) (lf 123710025212065) (lf 3391869)) (node (lf 53328528744465) (lf 15638143177) (lf 16175194347) (lf 13825064995)))) (node (node (node (node (lf 1204363) (lf 138550143057966) (lf 1204363) (lf 1204363)) (lf 1400995) (lf 1053962173398221003) (lf 1085498367919587504)) (node (node (lf 25840603750407) (lf 15704457322) (lf 25840603750407) (lf 25840603750407)) (lf 7315234859) (lf 132506252353681) (lf 3227913)) (node (lf 47830836371463) (lf 3825639475) (lf 1810525) (lf 3539279)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 130857454813382) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 14832771277) (lf 68727597867061)) (node (lf 113811198697607) (lf 1360113478899417126) (lf 7852466261) (lf 3408159)) (node (lf 119307280507029) (lf 31339772698647) (lf 139103053766869) (lf 3342691)) (node (lf 1302559) (lf 811075) (lf 1630362445917274154) (lf 102265050841116))) (node (node (node (lf 900812294652502150) (lf 983107) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288670217) (lf 8781650092566125297862) (lf 8121131113)) (node (lf 7674638247921714299016) (lf 62125695688721) (lf 5839151175) (lf 3359023)) (node (lf 32437673615379) (lf 66524816023593) (lf 15101321375) (lf 3457393)) (node (lf 18144022437905) (lf 7047094345) (lf 110016824881924623227781164) (lf 113260301500446))) (node (node (node (lf 1155085) (lf 16912449622) (lf 1155085) (lf 1155085)) (lf 96218878664843) (lf 62128917192721) (lf 139104597278908)) (node (lf 12013756563) (lf 1080961229026295952) (lf 1794139) (lf 3408193)) (node (lf 120407194820747) (lf 1548349) (lf 1013431976714764448) (lf 3383707)) (node (lf 88521357631633) (lf 1663051) (lf 1958123) (lf 14630469667)))) (node (node (node (node (lf 1105927) (lf 12214517814) (lf 1105927) (lf 1105927)) (lf 434221) (lf 1053962173398212746) (lf 1990771)) (node (node (lf 96216999387275) (lf 16241328242) (lf 96216999387275) (lf 96216999387275)) (lf 7315234829) (lf 8855446076609772716176) (lf 3293453)) (node (lf 87421443301511) (lf 3825639445) (lf 53332555816989) (lf 3473755)) (node (lf 121506572230805) (lf 851282596235411612) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 13825065024) (lf 13356032135) (lf 13356032135)) (lf 11342766215) (lf 15906480269) (lf 134706483601589)) (node (lf 7600842271574514024582) (lf 97318524510375) (lf 14832804051) (lf 3522847)) (node (lf 720660063086346376) (lf 12282380454) (lf 139103053766813) (lf 3342697)) (node (lf 1288046537603203086) (lf 11953940565911115726914) (lf 131407411962027) (lf 119857237147676))) (node (node (node (lf 2885902347) (lf 123159127523406) (lf 2885902347) (lf 2885902347)) (lf 11879653543) (lf 8781650092566125265038) (lf 8121032761)) (node (lf 1204243) (lf 62126769446953) (lf 12617969311018801217558) (lf 3522863)) (node (lf 87421711769747) (lf 1414163272303001642) (lf 1008928926708908190) (lf 3309941)) (node (lf 53328528793617) (lf 7047028745) (lf 139104127639757) (lf 128653464518686))) (node (node (node (lf 9887797121271134789642) (lf 131956025983066) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129204227498123) (lf 123709085573321) (lf 1949918)) (node (lf 86321931657363) (lf 100617462112403) (lf 1558295504352788506) (lf 3547567)) (node (lf 6862900449933387776138) (lf 68723839311931) (lf 1859683) (lf 10939924496)) (node (lf 123705863954577) (lf 99739700883462732043010058) (lf 1958063) (lf 15704809578)))) (node (node (node (node (lf 1543626759) (lf 12214796342) (lf 1543626759) (lf 1543626759)) (lf 1482915) (lf 7315529805) (lf 133605898215603)) (node (lf 113809185431687) (lf 15906218155) (lf 63228026183699) (lf 3522833)) (node (lf 100615985488007) (lf 12685058227) (lf 53332555767837) (lf 3375457)) (node (lf 121508719730837) (lf 35738221944865) (lf 13282196222757233557544) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 15704342592) (lf 84122371432583) (lf 84122371432583)) (lf 12282290311) (lf 1504246261309063238) (lf 138554908508340)) (node (lf 97316511015053) (lf 1071953480082833550) (lf 16443449557) (lf 3260709)) (node (lf 972865490711117960) (lf 35737953558581) (lf 123709890863261) (lf 3506539)) (node (lf 999887088878043278) (lf 14228750536) (lf 1071985919098699946) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 138552290541646) (lf 13624254603) (lf 13624254603)) (lf 15637815465) (lf 53331750412361) (lf 1711436585663037532)) (node (lf 3422773267) (lf 97318524493969) (lf 53332287348761) (lf 3359035)) (node (lf 102814874558611) (lf 103916399648939) (lf 1585320401323032608) (lf 3449251)) (node (lf 35736342732817) (lf 13490512009) (lf 139104127393965) (lf 138549069316126))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022219) (lf 123709085573265) (lf 3293443)) (node (lf 954862087250813074) (lf 133602810945683) (lf 121510733439131) (lf 3342661)) (node (lf 8043618171440365453450) (lf 68723839311925) (lf 827491) (lf 9664200720)) (node (lf 123705863905425) (lf 129206509478091) (lf 1657386792527921200) (lf 1335416))))) (node (node (node (node (node (lf 1138823) (lf 11677646894) (lf 1138823) (lf 1138823)) (lf 417827) (lf 120410416439435) (lf 132507057856689)) (node (node (lf 43432789811215) (lf 983141) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 132506252353737) (lf 3547567)) (node (lf 30238650327059) (lf 6863008549520194945170) (lf 999920078253801626) (lf 3408207)) (node (lf 51131384569869) (lf 103916399665309) (lf 15637995687) (lf 128652524994576))) (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 14832738507) (lf 2007157)) (node (lf 113810124955787) (lf 8707709976289488486540) (lf 133055538421906) (lf 3391773)) (node (lf 48932092846101) (lf 16443154581) (lf 123709890977997) (lf 3539297)) (node (lf 8117414157133615939724) (lf 581699) (lf 1925227) (lf 10469269532))) (node (node (node (lf 110511187435657) (lf 704579) (lf 110511187435657) (lf 110511187435657)) (lf 2751782921) (lf 122609573945543) (lf 942135)) (node (lf 114910844690577) (lf 62125695688745) (lf 5973401683) (lf 3309863)) (node (lf 50029859676187) (lf 35737953542169) (lf 9298167940976408625308) (lf 3285391)) (node (lf 18144022470673) (lf 113263121064070) (lf 68726792478765) (lf 100066161770526))) (node (node (node (lf 13624369291) (lf 16107044950) (lf 13624369291) (lf 13624369291)) (lf 58827831894059) (lf 53331750395921) (lf 139104664395965)) (node (lf 10403111059) (lf 797232803100295312) (lf 123709622493337) (lf 3277117)) (node (lf 102815008776339) (lf 103366643826842) (lf 123710025179345) (lf 3416479)) (node (lf 53330676293657) (lf 14564270217) (lf 1974511) (lf 13825761358)))) (node (node (node (node (lf 1335435) (lf 102266795671606) (lf 1335435) (lf 1335435)) (lf 1466531) (lf 981897982156300426) (lf 1085498367919390896)) (node (node (lf 43432789794823) (lf 138554169589866) (lf 43432789794823) (lf 43432789794823)) (lf 4094042157) (lf 8855446076609906966728) (lf 3326217)) (node (lf 47832447049751) (lf 4094074931) (lf 53332555817045) (lf 3424599)) (node (lf 121506840682651) (lf 139100906021021) (lf 130857454813350) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 12483231802) (lf 13355835527) (lf 13355835527)) (lf 11745435815) (lf 15906513101) (lf 112434528969722038816768052)) (node (lf 6420178585566483398790) (lf 1360113478899417102) (lf 6241820693) (lf 3440927)) (node (lf 88520954929289) (lf 3825655847) (lf 121510733455517) (lf 3178857)) (node (lf 1288047087694594070) (lf 598083) (lf 1630361895557480490) (lf 10469507100))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 3825541129) (lf 8191291231262545068174) (lf 8121131097)) (node (lf 7674638256168252850316) (lf 35737416605713) (lf 47834326425623) (lf 3408175)) (node (lf 32437673615371) (lf 66524816023577) (lf 14967070927) (lf 3482023)) (node (lf 35736342749209) (lf 5436416009) (lf 139104396091627) (lf 10603905054))) (node (node (node (lf 15944059559947) (lf 123159932829786) (lf 15944059559947) (lf 15944059559947)) (lf 129204361732267) (lf 123709085573325) (lf 139104060407996)) (node (lf 14161240211) (lf 1466419) (lf 1558296054712647754) (lf 3473729)) (node (lf 120409073901723) (lf 35738222026805) (lf 1013431976714698912) (lf 83572547584016)) (node (lf 123705863954589) (lf 50033081294923) (lf 16040943823) (lf 14631067738)))) (node (node (node (node (lf 1006706695) (lf 119858981978166) (lf 1006706695) (lf 1006706695)) (lf 10773348927599370633250) (lf 5436448843) (lf 7852679267)) (node (node (lf 113809185431691) (lf 16912449656) (lf 113809185431691) (lf 113809185431691)) (lf 11879686315) (lf 1728595) (lf 3326221)) (node (lf 100615985504407) (lf 7852204085) (lf 51133398294557) (lf 3490139)) (node (lf 121506572230797) (lf 1135011022429913260) (lf 66528037642313) (lf 102264782405656))) (node (node (node (lf 7305658333200028598407) (lf 704576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059360903) (lf 8707854109071898132620) (lf 139104664330421)) (node (lf 82209907429036952849072140) (lf 97318524477583) (lf 16443416787) (lf 3178789)) (node (lf 7969714099905612644488) (lf 12282380438) (lf 139103322218709) (lf 3359083)) (node (lf 122606352326807) (lf 1679561) (lf 1071986469458690250) (lf 123155772080156))) (node (node (node (lf 9597722763) (lf 13825253454) (lf 9597722763) (lf 9597722763)) (lf 11342766217) (lf 8781650092016033906830) (lf 8120901689)) (node (lf 1543675923) (lf 62126769446929) (lf 53332287348821) (lf 3162419)) (node (lf 87421711769739) (lf 1414163272303001626) (lf 1843297) (lf 3342709)) (node (lf 53330676293663) (lf 14027399367) (lf 139104127639725) (lf 131951999451166))) (node (node (node (lf 86321394720907) (lf 14630715482) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 132505178595529) (lf 3162371)) (node (lf 99516071190675) (lf 133602945179827) (lf 122610379350219) (lf 3178821)) (node (lf 8043492070650799079562) (lf 68723570860085) (lf 13060808269526108487714) (lf 95667175669776)) (node (lf 88521223381137) (lf 99740291179273090748661770) (lf 16040714415) (lf 16107044899)))) (node (node (node (node (lf 2617368583) (lf 12482773050) (lf 2617368583) (lf 2617368583)) (lf 1417385) (lf 5436448781) (lf 134156727894226)) (node (lf 96217938927759) (lf 12685025453) (lf 133605361361107) (lf 3375385)) (node (lf 711652314142883974) (lf 12148170901) (lf 68725987057741) (lf 3408225)) (node (lf 121508719730829) (lf 1441187618913452080) (lf 16175145161) (lf 123155503644696))) (node (node (node (lf 92918464454791) (lf 16107044928) (lf 92918464454791) (lf 92918464454791)) (lf 6715398561535624495238) (lf 1504246261309063182) (lf 991347)) (node (lf 114908697059465) (lf 1071952929991475342) (lf 14564368533) (lf 3309861)) (node (lf 1269787) (lf 35737953558569) (lf 139103322218653) (lf 3539307)) (node (lf 999887088878010510) (lf 1630279) (lf 1941613) (lf 10469965852))) (node (node (node (lf 10403045515) (lf 14630469718) (lf 10403045515) (lf 10403045515)) (lf 1044931881915957384) (lf 62128917192783) (lf 1711436585663037500)) (node (lf 10134659219) (lf 132503030849705) (lf 66526426882073) (lf 3391803)) (node (lf 120407060603027) (lf 103916399648923) (lf 1585320401054597152) (lf 3187075)) (node (lf 53328528777233) (lf 14564335817) (lf 1080994218401956012) (lf 12482723875))) (node (node (node (lf 112710479126669) (lf 15033368672) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 132505178595473) (lf 3326211)) (node (lf 954862087519248530) (lf 102816619585683) (lf 122610245066907) (lf 3293511)) (node (lf 8043618172539877081226) (lf 35738221912093) (lf 860261) (lf 113259361976336)) (node (lf 1008894837821505680) (lf 129207314784459) (lf 1657386792527724592) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20122e5c5810b95 0x1df2402c2cd05ae 0x1dde40287770596 0x216c402c45f0879) (w 0xef244cc89110fe 0xf5c229489b87be 0x214157489d88ae 0x22863b686aa913f)) (q (w 0x1db437548a38dd6 0x229e45183a2914b 0x54c0d748a9835e 0x1f6c41781d71157) (w 0x18405748ad90ee 0x22c62398452915f 0xe94379c6870de5 0xe9434286f09167))) (q (q (w 0x4fc1b348b58d66 0x22e62bc858c916f 0x157a45dc76d0d99 0x228438e48bd83ae) (w 0x1b72460c1b3117f 0x1c6c35f46dd8eda 0x230e1da82170df6 0x140a462c8a50d99)) (q (w 0x9642d248c7880a 0x232e212889a9193 0x11ce23984790779 0x1ad2466c6411119) (w 0x1c9434d46b58d0e 0xafa467c7510d37 0x9841b448d184f2 0x1b340d882af027e)))) (q (q (q (w 0xce2469c6890d56 0x1d2246ac119046e 0xb2c1d248d79176 0x1b443a786b091b3) (w 0x23761b987bc91b7 0x21fa46fc6411121 0x40419b48e18c82 0x2396320884091c7)) (q (w 0x75c473c1530361 0x202c320880691d3 0x1904324881c91d7 0x21ac321881491db) (w 0x99c15748ef91da 0x1f163e287c911e3 0x23ce0eb81d30f09 0x1e6c28a81eb0f65))) (q (q (w 0x157426d84e510be 0x180247ac1c30abe 0x1d241d2855f0cb2 0x4a32cc6eb0e3a) (w 0x6fa182c20f060a 0x1d7c36b48f783ea 0x1b5e10b82f10d6e 0x197a47cc375073d)) (q (w 0x17f21bbc62d06ee 0x6c2163c2c70b32 0xdb445b48fb91b6 0x1bac35883a10362) (w 0x1b3436886890d06 0x23f636e86ea916f 0x75c1ba83a106aa 0x24062e7860a91ff))))) (q (q (q (q (w 0x1ac434186d10561 0x12cc46549038366 0x141c282856d0ade 0x8e42c748cb8a92) (w 0xe8c45181b2920b 0x24262748570920f 0x242e3b287670e3d 0x24360dd81171029)) (q (w 0x294487c7eb0025 0x244e34487629223 0x1c8a48ac6491021 0x246637889178e4a) (w 0x24761d1891b8aba 0xac2384c74f0e11 0x1b3637586890d9a 0x1c14220491f8746))) (q (q (w 0x15c2490c71d0d12 0x1c943854923890e 0x1f1a492c6d30e17 0x1aaa3e3c7db0c86) (w 0x22fc2ae46ab9226 0x1d943b386ec9227 0x1a1437883a2924f 0x58c00949298e46)) (q (w 0x1db4388492b82be 0x1b8a497c71d125b 0x1d9c36f49318d0a 0x1c5a49ac6ad1267) (w 0x24ac41249319262 0x1fbc009492b8fc2 0x5940ae81610fdf 0x24b43b1492b9256)))) (q (q (q (w 0x20064008012926f 0x4a3f1c7e30025 0x1f8400947f18fe2 0x24e60aa81570fc3) (w 0x14dc49dc4750779 0x24f62b685710a76 0x15ba49dc5271275 0x139c1de853b08de)) (q (w 0x24f62a5893d09d2 0x24fe29d85370779 0x250629883fb0a0d 0x5e2368c6830da1) (w 0xef20bcc17b001a 0x1d74387417b88de 0x21b432088968e1f 0x245648a88369287))) (q (q (w 0x19d236ac6870da9 0x14c41de49458bea 0x205426d881c8a63 0x1d9c3b249479032) (w 0x1a1634286b28ecb 0x85c36d87610d71 0x238647088608d67 0xed23f5c7eb0449)) (q (w 0x190441749498dee 0x19043ed494b9046 0x1a04360494d8f9e 0x4440dd4681842e) (w 0xd924a7c1670d83 0x1c724a8c36700ca 0x254e2ae82b11176 0x2556105820f0675)))))) (q (q (q (q (q (w 0x16e24abc2790b75 0x152c33a49598af2 0x1c163b6870492b7 0x1d9c389495d8e3a) (w 0x258638486b092bf 0x176430749638882 0x8bc2d0859092cb 0x258e4b181b292cf)) (q (w 0x11542268063015d 0x8e42fa8590815f 0x25ae11c82be92d3 0x2a42fb845300d2) (w 0xdd41b987c092db 0x22d645a81b292df 0x221c359c6b306a1 0x25564aa801292e3))) (q (q (w 0x384261819501fd 0x1f9e3f3801292e7 0xaea18fc31f01fd 0x25de054897584ee) (w 0xcda4bcc2590c21 0x18424bdc11305fe 0x1d324bec3df07ca 0x167c1f5497f8d06)) (q (w 0xeec24a498188ee 0x1db439b44958772 0xde413383588edb 0x261616483a49307) (w 0xe844c3c8a50e6d 0x142c21384109313 0x249c1d0498b8a0a 0x263e3af8676931b)))) (q (q (q (w 0x264610b80050d6e 0xe8a4c9c2670565 0x124cac2af118a 0x16aa33bc6790cee) (w 0x1d2a33cc6890e6e 0xcc22a46898eca 0x1d2e14b82848e6f 0x1b7c4cbc7670d9d)) (q (w 0x266625a85468dbf 0x266e1a083430f45 0x202a47ec8fd06b1 0xef24cec82f04ce) (w 0x1a1c372499f88ee 0x19403385bc8d0f 0x26862df85b88dcb 0x183430783e10921))) (q (q (w 0x18403185bc9347 0x269e1a183a4934b 0x1bba4d4c5cf0b71 0xe94341c74d0d06) (w 0x26ae2e786688e9b 0x140c298c52d0a61 0x26be25e863a935b 0x1b8439dc74f0e75)) (q (w 0x19bc19286689363 0xa6414f82ba9367 0x26de12a82ba936b 0xd624dcc2670b59) (w 0x1ce24d8c5ad1362 0x167c30549bb8ece 0x235e46b82ae937b 0x182a39cc9970e71))))) (q (q (q (q (w 0x130433749978b7e 0x1c063af8700937f 0x15aa49dc5251275 0xb243c449c188f6) (w 0xaa416588099012 0x20263bb88089387 0x21024e2c5c10cc5 0x17042ff4345868a)) (q (w 0x272629383bc938f 0xef24e5c3790f5d 0x12f41de49cd8976 0x274614f8394939f) (w 0xef24e9c2ef0675 0x14944e449d5896a 0xbb410f82ea9393 0xbb613d82be85d7))) (q (q (w 0x17fa0bdc47502f5 0x1e4c00948d791ae 0x144c786f68f27 0xc9431e498f876a) (w 0x4a4ecc66713af 0x121c1de42198432 0x277604981bc93b7 0xdaa4efc3010675)) (q (w 0xf7c2b649e18602 0x52c3d943df8ade 0x7d40de49e390be 0x24a42ad49e58126) (w 0x279e236855e9253 0xcda4f4c7250ea1 0x130430f49eb8602 0x27be24f850513db)))) (q (q (q (w 0x27c62a681f3129d 0x1de640180850ef1 0x156a401c5ed12b1 0x27ce0d78959917e) (w 0x18924fac105035d 0xbd419b49f78602 0x27e63b386ac85eb 0x74c1ab89350361)) (q (w 0xf5c2c849fb86ea 0x15e430f49fd87c2 0x280649a835893ff 0x1042501c14513ea) (w 0x1046282850300ce 0x18ea502c3830741 0xd9a30dc3210c36 0x17042d44a0782de))) (q (q (w 0xa41ee804c9413 0x1c4e4fc87128053 0x27e60a984f31156 0x282e27484e70779) (w 0x13ca4edc48113b5 0xd92506c3f1028e 0x157a507c321064a 0x11840d88a11917e)) (q (w 0x5140d74a13810e 0x26de4db82be942b 0x285e033805f08a5 0x2866278892f0ab5) (w 0x6fa50dc5d50b6d 0x27a43914a1d83e2 0x27a618086208e47 0x6e250fc15b0379))))))) (q (q (q (q (q (q (w 0x288e0498a2183e2 0x25762af895d0879 0x2782512ca11035d 0x16842c74a2784fa) (w 0x157a515c2331453 0x8c419c4a2d88ba 0x1bf637e83b4945f 0x8942f182351451)) (q (w 0x28a64938662846b 0x6ba518c0830365 0x1bcc5024a33917e 0xbc2264a358e4e) (w 0x28d42ad4a3788a6 0x28e622f85fe946b 0x1bda51dc10f035d 0x1bde1da87290ebe))) (q (q (w 0x19d251ec0eb066d 0x1c1e34a3f8bda 0x3c42524a41881e 0xd41e34a438c42) (w 0x291e2c68a458b1e 0x164a524c3c50b25 0xd6a464c58d1192 0x54c2794a4b82a6)) (q (w 0x1bee37d83b4949b 0x187c31283210c79 0x2946242860e949f 0x1c5a490c9210abd) (w 0x229438847178e4a 0x14b629686688e23 0x16e42db8069081d 0x294e29b8668914b)))) (q (q (q (w 0x4fc2784a558c62 0x15bc25d857094af 0xd7414c827e94b3 0x27062a589c086bb) (w 0x19cc0dd805f037d 0x297604381b094b7 0x297e19b80310669 0x8fa071c0e3063d)) (q (w 0x8442bd423f8416 0xc261078308863f 0xa0213fc20d04fd 0x8341424281841a) (w 0xa0e1068282850b 0x2502183c20f060d 0x8343a5457b8a9e 0x250626089d88e97))) (q (q (w 0xf021aec20f06b9 0xea41fc43a7874e 0xfde1d483f68783 0x9a21fac3a907e9) (w 0x15fc2ce4269840a 0x16762c1862e87f3 0x1732178c20705e1 0x16042e445cd8b02)) (q (w 0x8a610182288b93 0x2602104c2090aed 0x17dc4bb45778786 0x25de2a689e48c5f) (w 0x28ba176c0a505d9 0x153c46349818232 0x1b5e10386d6918f 0x8d24b8c7fb12e1))))) (q (q (q (q (w 0x19f400242358016 0x19fe33f80048cfb 0x85a002c67b0009 0x1ae410b467b8d6e) (w 0x1ae635d82168d6f 0x85a35dc6bd042d 0x1be41da42178d7e 0x192e3ad864a876b)) (q (w 0x1a82353c7670d4d 0x1d3c34c46a18eba 0x1aa639286a88d33 0x1a8a34ec6f50d39) (w 0x1d7c39446a38dea 0x1afe3af86c28d7b 0x1c0a361c75f0d95 0x1d8400246cb8ec2))) (q (q (w 0x1ade3b086b6800b 0x1a321dac7610769 0x1d6435c468d8eb2 0x1aee3a386ba8d73) (w 0x1bfa34ac71b0d29 0x1c6c33e46f58e36 0x1be638d86fa8cfb 0x1a5a347c6e90d1d)) (q (w 0x1ba436446978dd2 0x19fe374867e8d93 0x4a105c20b0025 0x844009421d843a) (w 0x83610680128423 0x4a107c20f0025 0x1f0c009421b8436 0x1bee3fc80128dd3)))) (q (q (q (w 0x4a37fc7a90025 0x1fd400947038ffa 0x4e3ba80128e37 0x892005c00b0449) (w 0x44112400f801e 0x15f41d682088023 0x89625b861a8413 0x280a176c5f105d9)) (q (w 0x75450943ad838a 0x3c005820e8c37 0x1ca61b983a08e4b 0xa0a3a3c2990731) (w 0x1d3e1b583670532 0x6c23acc00d01de 0x1004283475b8e26 0x1d760a38a3a8803))) (q (q (w 0x18923afc4b513d9 0x6c23b0c621096e 0x179c33a476792c2 0x184415085e08eeb) (w 0x1c4c27a47a98c16 0x19b415185de8f87 0x17cc33a47f594a6 0x1ff60ac83668ff3)) (q (w 0x19fa4ecc05b0345 0x27960d9810d0212 0x68a1c0c3810d01 0x27b60ab81bd00ae) (w 0x280e08e811b0421 0x284e2cc85971185 0x69c06f832301f9 0x15ba191c1bb0346)))))) (q (q (q (q (q (w 0x14f42418a2f83f6 0x2986030828294a7 0x69a531c6890cbd 0x125c3114a65827e) (w 0x1d9e3b3843e94cf 0xcda534c08708c6 0xcda535c3030236 0x8f419c4a6d85de)) (q (w 0x29c637983a094df 0x110a539c71309e1 0x228c1d04a758e12 0x3ec0d24a77835e) (w 0x29ee14e85e294f3 0xb41054a7d8b7a 0x2a0617788e294ff 0x17262e486f90e85))) (q (q (w 0x27d2541c099037d 0x17042fd4a85839a 0x152c2f78674950f 0x2a2e09f81ae9513) (w 0x2a360a3851909e1 0x19a433783250c75 0x229421385b6951f 0x2a4e0f089289523)) (q (w 0x10fc4028021074d 0x150c1de402188be 0x201633783a78a82 0x163254ac1e70741) (w 0xf5c3054a978b3e 0xf843064a9987b6 0x17b445c4a9b8c1e 0x2a762bc8a4e9173)))) (q (q (q (w 0x17b454fc5790b6d 0xbdc31986209543 0x2a9611983389547 0x2a9e2e883ff0b6d) (w 0x16a2480c5e51201 0x1cd2554c4210832 0x17c06547358d02 0xe8448c855a9557)) (q (w 0xdd45388726955b 0x164c1ed858e94e3 0x2ac60b28366955f 0x2292549c3731525) (w 0x2ace2bc8a9f084e 0x6ba184c31d0611 0x5841b449139226 0x2ade0768336956b))) (q (q (w 0x1d6255cc9db0add 0x167c3d4475981e2 0xcd23d4c3b70bce 0x37c07f4abb8602) (w 0x10fa06fc13b027a 0x29cc0d7496192c2 0x1d5e340875694e7 0x14be299852f0779)) (q (w 0x16dc2de843314f5 0x242e485866294f7 0x163c2c68035047d 0x2afe2e885b6957b) (w 0x2b062c683d9148d 0x12ee25d842d1135 0x6ca44dc5d10c15 0x1412561c0b9024a))))) (q (q (q (q (w 0xdd41d1415f82be 0x286e1ff8a1a958b 0x2b1e2eb838d0cdd 0x2b261c382f306cd) (w 0x175c565c3930cdd 0x2b3e022813a959b 0x19ba568c9db1201 0xdd44944ad38bba)) (q (w 0x226e4ed889a9253 0x18924c6c98d0cc1 0xf9445c4ad58946 0x1bdc1044ad787b2) (w 0x2b6608c8a6e8def 0xd9a56dc42d0779 0x117c5434add8602 0x265e22c8996950f))) (q (q (w 0x187a56fc5db0cd5 0x7b40de4a439486 0xff41de40a18142 0x2b8e14e827e95c3) (w 0xfde4a4870107ed 0x2b962e982e30c1d 0x2b9e0d8814313c9 0x141a574c32506cd)) (q (w 0x54c0da4aeb8a5e 0xef42ea8a8e95db 0x2bbe0308452951f 0x2afa578c3c30899) (w 0x1a0255fc5ef07fa 0x6ca168c2d105aa 0xc3436b42d5821e 0x1be43aa859c95e7)))) (q (q (q (w 0x2bd638b84f28eab 0x1d522cec7570b39 0x198c32e831b095a 0xff61fe88b08637) (w 0x1c9a238c471133d 0x9c025465d9166 0x22c626d855e8eaf 0x57a459c23d1491)) (q (w 0x102413f415f8946 0x2bde21783bc933f 0x279c57cc7230c01 0x46c0dd4afb88da) (w 0x24c6498835895fb 0x19b257fc2ef0669 0x1c2c39e4b018c66 0x2c16150866a9607))) (q (q (w 0x157a485c90b0ab5 0x45c0df4af995f2 0xf9412e85a4960f 0x2c2e0a584f09613) (w 0x82a586c5791191 0xaf2587c03101d6 0x144c4944b118476 0xd3c32e855e9253)) (q (w 0x2c4e13082ae8cbb 0x207251ac5231469 0x246c5624b15869e 0xc4106491b8a26) (w 0x2c662bc85bc962f 0xdaa58dca291589 0x1a0c4e34b1d84fa 0x13941a78aac8d07)))))))) (q (q (q (q (q (q (q (w 0x5340a7867e963f 0xe8418b86609643 0x23f45624b2386fa 0x14e41de4b2586ea) (w 0x14545494b278a7a 0xdbc1a383a09527 0x259624289649653 0x2cae16182c5042d)) (q (w 0x1a02596c31d06d5 0x5941b44b2f869a 0x2cce1c383689663 0x12f625e84b30c3d) (w 0xda259ac09b0579 0xb2448d4b3784f2 0x15e425e4b3983d2 0x2cf605484569677))) (q (q (w 0x19b2259c4b30949 0x1d2c15f4b3f863a 0x3bc281474b857a 0x8bc2c74b418a0e) (w 0x5640f781bc9687 0x14342ad4b458a9a 0x156c49784ee968f 0x16e4214840e89df)) (q (w 0x294c505492f8b7a 0x69c07081aa9693 0x2a7c2bc8a7c81c3 0x2b041f283bc94fb) (w 0x2a7e2bc85ed1676 0xd92560c22f0571 0x260a5a5c36901da 0x51c0d849838296)))) (q (q (q (w 0x2d3e1e183bc969b 0x77c3d2457b8af6 0x2d4e1b6835896a3 0xac25aac5310a09) (w 0x2d6636a8b57844e 0x83a5adc5bf0bfd 0x12425aec0e90056 0x23f41d14491884a)) (q (w 0x2d7e074820e91fb 0x142c28384b515b5 0x187c190830695b7 0x1943a54b618c4a) (w 0xa2e145899096c7 0x1a0e16b86831589 0xafa5b2c2390671 0x8fa5b3c20d0416))) (q (q (w 0x8fe2c6859304b2 0x2da61b981dd0745 0x2b8e2de8ae30b6d 0x16425b5c7390b59) (w 0xf5c56d4b6d87ca 0x19ba5b7c45708a6 0x298c2fe4b5396a6 0x2dc636a82ac94c7)) (q (w 0x2b8a462c8c50559 0xbc2c94b738bca 0xb245624b75805a 0x47408d890e96ef) (w 0xcd408e8b5e96f3 0x127c5aa4b7b8672 0xf0c5b64b55877a 0xa9c0074b7d8be6))))) (q (q (q (q (w 0x16e421485bc854f 0x22404887728853 0x1f34042877e96ff 0x118c3004b7f96fe) (w 0x1f2c0ea877c9703 0x174c2dc4b839076 0xb2c3a64b858bca 0x2e1e22f843e8e9b)) (q (w 0x2e2641a80910f95 0x1f86007800b0fc1 0x6fa5c5c16f06d5 0xaea5c6c1150156) (w 0x82c15c4b8f8bea 0x2e46007800b041a 0xaec15c805f14fd 0x1f8600887e094ff))) (q (q (w 0x2e4e138816b06d1 0x2e425cacb4b14fd 0x2e541b44b918022 0x18ea5cbc26b172b) (w 0x1f8a5ccc66b0982 0x2e6e005800f0022 0x2e7611b81190675 0xae25cfc0ab0fc5)) (q (w 0x10bc2f04ba18bd6 0x2e7a5d1c60d0c22 0x5ac3f14b9f814a 0xa641b34ba582ce) (w 0xf1401b4ba786d6 0x2ea655783c6806f 0x2b1a5d5c5790b25 0x2b1e1c685d71732)))) (q (q (q (w 0xafa5ccc1f11505 0x12d42524b6396c6 0x26fe4df863a896b 0x1d2a5d6c0ed0675) (w 0x16e25d7c2bf04de 0x2ec62f8826f0bae 0x2ece13589b506d1 0x216231cc9bf0c71)) (q (w 0x1f024dfc46108da 0x6fa5dac5130a2a 0x18425dbc54d03e6 0x1c1421f4bb993b6) (w 0x18362e7860c9777 0x2ef6340872d0411 0x10fa21ec3f10879 0x2940094bbf87e2))) (q (q (w 0x24ba5e0c0ab013e 0x148c43c4bc38be2 0xda25dacbb50f6a 0x2f160b581bd00c2) (w 0x2d760de8b5d06cd 0x2d725e3c5f308ad 0x10cc2ef4b5d978a 0x59c08881b8978b)) (q (w 0x2f0e13c8bc29793 0x299a468c5f111a1 0x2f143364a678c4e 0x15242524bc58cd6) (w 0x2f365ba8b109797 0xef2116c22d1669 0xaf259ac4830912 0x19cc5e7c02b0062)))))) (q (q (q (q (q (w 0x2f4619c833516be 0x10b449f85310a89 0x2e5a5e9c4c1074e 0x2f5615182a10be2) (w 0x141a5ebc26f1709 0xea5ecc40b02c6 0xd9a00cc3d30032 0xc841928a0f00ca)) (q (w 0xa7415082b8941f 0x117c2ae4bdb8ce6 0xaf4030828497bb 0x2cc61c78b3097bf) (w 0x1ea61dc89db0f51 0x11041e9801b0075 0x6e23080b90abe 0x19ba4dec5e71379))) (q (q (w 0x5d25e9c66b17a6 0x179c3084be180ce 0x2f964ed856a97c7 0xef25f3c3f109e5) (w 0xe443364be98916 0x8a410982f097d7 0x37433e86c70db2 0xabc1aa8359003e)) (q (w 0x1bac45d86dd055a 0xd62109c267073e 0x22ec36e82af00a6 0xe7c10986eb00a7) (w 0x99c029421384ce 0xbc613385aa80a7 0x12921cfc5a51579 0x33236cc3c70012)))) (q (q (q (w 0x167c1de4bed8582 0x1d8431e4bef8ba2 0x14343374bf18c42 0x113c339845097e7) (w 0x11462f48610889f 0x2fd641784df0f2d 0x1e7a5fbc3e10b49 0x21fa5fcc4db09be)) (q (w 0x2fe65fc87a309ba 0x139643084e50f35 0x2eb608d8bad15f9 0x2fee1dc83bb0925) (w 0x13965fc84e510d5 0xae25fec3f1111d 0x177c3384bff80c2 0x19d2338c3bb0a6e))) (q (q (w 0x2ffc15e4c018be2 0x16421a808097ff 0x300e0d281ab0cde 0x30161db8a0b1245) (w 0x301e12e82590579 0x2e424bac0a512e9 0x59c1054c09845e 0x9dc5af4c0b82d6)) (q (w 0x8a2606c36706d2 0x1cc435f83b50006 0x15fc12483f90e5e 0x1dcc0f487d28e5f) (w 0x117c40948f391e6 0x14ac465481b9036 0x303e07c813c9197 0x304637e808b0cfd))))) (q (q (q (q (w 0xef2609c45f0abd 0x78448e4c158c6e 0x1794553491d86e6 0x255e2f88956954f) (w 0x625c1c8f31705 0x18c42964019848e 0x259e2f389668a5b 0x287a050c5530141)) (q (w 0x443924a1f8aa2 0x2b062fa8ac08e4b 0x18325ccc1151731 0x88c563460d8bca) (w 0x1d562c18754958f 0x226a1d4c3a907ed 0x153c5b743f78bca 0x29f62f68a7c9137))) (q (q (w 0x2c7a559c5ed1565 0x17b45864b1f83ce 0x1c0048174961b 0xdfc1a5867a82eb) (w 0x17d44b54b6f8cee 0x22e42bc8a4492d7 0x305e48b855a948b 0xae45ff829d0509)) (q (w 0x306e0aa8afc9833 0x29fa0edc1db0f5d 0x2abc2d24c1d80ca 0x2adc57e4c1f8b1e) (w 0x154433a4c218236 0x2d5429884009847 0x309608b81ba8803 0x16e42db806904fd)))) (q (q (q (w 0x1a414b827e984f 0xfe2614c8031542 0x131407e47358e6a 0x30ae2c4862081fb) (w 0x24c4bb80590195 0x2dec11b820a985b 0x46c08e8b66985f 0x1e1423188549863)) (q (w 0x23de04f88f69867 0xcd261ac53f0cd9 0x30e617b8c378472 0x30ee2dc84290bc5) (w 0x1c0a5b3c01116cd 0x30f6005800f0022 0x2ada5d4cba90b25 0xfc42d74ab78236))) (q (q (w 0x31060738176987f 0x141a4b0c3f112c1 0x39c1b34c438a92 0x311e2ed866e988b) (w 0x2b7a624c2331575 0xd92625c5db0c72 0x233c05c4c4d853a 0x3c0088210919f)) (q (w 0xbcc3924c4f8016 0x314e008820a98a3 0x31563df851910ed 0x255a35dc6bb0dcd) (w 0x19c0bb46e796b6 0x256a5adcb4b06d2 0x153c2854c578bee 0x50c0a0867e98b3))))))) (q (q (q (q (q (q (w 0x25ec46a86e898b7 0x271434489c698bb 0x317e17082ba8d13 0xe2c6284c618bd6) (w 0xd8a631c36b06d2 0x16ea1b1c38705e6 0xc041b24c658bda 0x31a6019833898cf)) (q (w 0xc0455d8031066d 0x31b6628833698d7 0x19aa118c0310462 0xac19c4c6f8c72) (w 0x5841b14c71805a 0x31ce073833686c7 0x31d661d82a10b71 0x314263bc25d183d))) (q (q (w 0x8dc6388335180e 0xce41198c5098f3 0x8cc5d44c7b866e 0x13c4533866098fb) (w 0x31fe2f9895a94cf 0x27a2640c38906cd 0x153c1e349e995d2 0x320e26981b295d3)) (q (w 0x230a5e6c6731799 0xa4c12783d309ae 0xe9445e855d0846 0x1c7405b80b90746) (w 0x1ac445086990dd6 0x3c005871a990b 0x8ac19c4c878022 0x322e1358b4a9913)))) (q (q (q (w 0x3236008800b0419 0x44007800b0fcd 0x32460a287b4991f 0x23c2649c1b111ce) (w 0x26c25b5c26716d6 0x54c64849b184ce 0x27e61f889f89923 0x1e924d4c5e51351)) (q (w 0x1eb264ac14b02a6 0x4144114c97828e 0x239a64cc7970f92 0x10fa64dc2af11b6) (w 0x326a492c2af124a 0x11fc2284c9d810a 0x327e01581ba88a3 0xfe2650c2cb0745))) (q (q (w 0x311410542498492 0xcdc0188325141e 0x240a018c321066a 0x10641d44a0f8122) (w 0xb2404288b48753 0x191c32488688833 0x18402b82a68c8f 0x270c3bb883e80af)) (q (w 0x1dde51488f8854f 0x282a4e1c5c105e1 0xc1a514c7b30a7a 0x96c1744ca3801a) (w 0x188a652c0cf0196 0x16d41414ca78602 0x27c62f45b58bea 0x24260f9890898bf))))) (q (q (q (q (w 0x217a498c93109e5 0x30d43d94ca98c82 0x30d61ba837310da 0x84a655c23917b5) (w 0x18fc321836f0692 0x1d2410486788c87 0x195433d85fd0d7a 0x33a33cc63f069a)) (q (w 0x307a35ec2a50542 0x9fc156821f044e 0x2a84401806904c2 0x32b615485790bda) (w 0x218443584e50cb9 0x2140d8465d8f36 0x99c64e4caf82a6 0x32c628d86f8993b))) (q (q (w 0x243a1bec37d0701 0x32ce5c6838182ae 0x6ea65ac3810379 0xb743f54b5d96ba) (w 0xc5c3aa4cb785b2 0xe8428f83178a36 0x32e62e089c50cbe 0x32ee28f851b0df9)) (q (w 0x32c2516c4e31459 0x18b45de4cb18a3e 0x2922314c65f0c52 0x94439a462d8476) (w 0x241411c8c769493 0xabc00f8228920b 0x27c5a2401f855a 0xbe617c8366977b)))) (q (q (q (w 0x146c30b84690ded 0x271432f89c70a3e 0x1bb4377876512fe 0xf442af46178746) (w 0x185a2fdc4690bf6 0xa342e546178b82 0xdc41b78b2e851b 0x1bde16583a311b2)) (q (w 0x271e2c78c07183d 0x284a597c0910f9d 0xddc2fe82650c56 0x25fc2d58aa90cbe) (w 0x1bb4377876d0eca 0xdd447c87770dd6 0x57448742658b82 0x19543288a6286ef))) (q (q (w 0x1dde55783bc8c57 0x7a360c1550d81 0x7a35fc67b0d7e 0x1be43648743051a) (w 0x165c27084210dfa 0x17fc2af855d0b32 0x1bc44bf89170c02 0x15e4323428d8dde)) (q (w 0x18fc2bc88688843 0x194c2af459790d6 0x1bc44bf89170c02 0x18ac13245998dde) (w 0x6f2315c3750b82 0x144c2ae4647813e 0x1d0e5ba8ba88d93 0x23e642f81530f9d)))))) (q (q (q (q (q (w 0x28da4eec15713b9 0x195c60b4a13880a 0x1da6330898d0ed2 0x1da4328864f1559) (w 0x25c20384528c9f 0x26360a786768ed3 0x7e40d18a290271 0x2fbc3074a378302)) (q (w 0x1e04246860e94c7 0x1d8c2fd8cb89553 0x1db437989170e92 0x17042d5873f0e7a) (w 0xb7c16d87ea8b57 0x152c23e8570955b 0x2cd25a4c54b1692 0x2fbe2b8856d0a72))) (q (q (w 0x1ecc60bca531416 0x74c0e488610f02 0x73c3cd81c303ae 0x32e616b8b8098ef) (w 0x7743cd86c10f65 0x2943c0890f03c6 0x1b060e1809f0156 0x6e265ec065121d)) (q (w 0x129265fc11102aa 0x32f2660c6250ec2 0x32f607382bb179e 0x7743cd8cb30f65) (w 0x6fc0de80e703c6 0x299a659c6c10386 0x2b02533c76512be 0x11b43644cc397be)))) (q (q (q (w 0x33162a688608d93 0x282a663c09f0f01 0xf2c4c74cc988de 0x14425880d7003a) (w 0x156c2ae8661083e 0x6340c581b1035e 0x1aa434289170ec6 0x148c1ab86e30dba)) (q (w 0x1faa028c379028a 0x183206bc3910726 0x2a6c1d343798b42 0x2fca20fc5db0cde) (w 0x245c2ff855d0b7e 0x183637786f112fe 0x2fce1f483e30c21 0x2832665c4e10df9))) (q (q (w 0x276c3074a0d8e26 0x333e54d8530999b 0x2c0606b8b010fd5 0x243a668c5151615) (w 0x4444884cd380c6 0x32ca488c1bb037a 0x32d2659c1e9198a 0x243a65accbf171a)) (q (w 0x32d448880a502aa 0x6f2488c1eb171a 0x6aa5c6c1bf197a 0x145448e4cb5897e) (w 0x15bc2738b34923b 0xb843c04cc58ada 0x335e534878099ab 0x270a66cc55310a1))))) (q (q (q (q (w 0x185e16583750c2e 0x17044e1c3f11361 0x2e640aa838099b7 0x1ecc3cd87810142) (w 0x154c0f081e703d2 0x25f421983bc8703 0xcb40d9497d8c1e 0x26360a6898c865b)) (q (w 0x33762f389fd1379 0x19b266fc0f1060d 0x17943074ce18c62 0x1e042468ce38b9e) (w 0xb0416582c910ce 0x7d4246856e99cb 0x15e4318877699cf 0x24fc2b647778bda))) (q (q (w 0x33ae46d82ae99d3 0x263416082611649 0x2dd400a8bcd12d6 0x208c3f488471752) (w 0x26362fa88ef0472 0x6bc0d9808f1641 0x14346698508979b 0x4fc590896b002a)) (q (w 0x187447f835704c2 0x40419d82ef0606 0x32ec4a4898d179a 0x25142a78851145a) (w 0x144c28f851b10be 0x1b7448b864f0472 0xe8437586f11142 0x1fa4431884703ae)))) (q (q (q (w 0x21ac411837510c2 0x1d2454348ff91de 0x70c3608b06931b 0x144c58f864f0f36) (w 0x21842fa8c2310be 0x23bc435882306ea 0x2d92543c8ff0f9e 0x2c7c3cd8bcd822e)) (q (w 0x2a1c2a8885f0a26 0xdd443088ff0f9e 0x23fe477886b1046 0x1dd4432861710cd) (w 0x208c4318847147e 0x1db447f88070c2f 0xdd40eb83a10dd6 0x2a1e430882310da))) (q (q (w 0xacc22182670781 0x2c843808023004a 0x6cc65d8949029e 0x21440488a2d0362) (w 0x147c28d885f0a9e 0x245c543864f0a26 0x1bc445088bb0e0a 0x211c0eb83a10dd6)) (q (w 0xdd443087e910c6 0x23fc403886b1046 0xfc4498402590da 0xb2c3ba88668783) (w 0x211c51f88650426 0x208c1ba832b0fd2 0x23fc40388ef0c2a 0x288c04c890e8a37))))))))) (q (q (q (q (q (q (q (q (w 0xfb457a451f8372 0x55c1ab8ae30dc6 0xbbc181851f027e 0x45c4118597066e) (w 0xc0c19b470191de 0x24c409f851f150f 0x1c04432826707e2 0x7840f487b30f02)) (q (w 0x1e6c08b864f0386 0x214442f8513163e 0x146c33985530aa2 0x23fc40380250f9e) (w 0x21b41ba886111de 0x217a012c86b1046 0x18fc434451b8aa2 0x9643580250e03))) (q (q (w 0x25aa47fc5791751 0x142457ac06900c6 0x2d7c5d481630c3a 0x8e45b28c370232) (w 0x148c42f87b30a9e 0x19cc327850d0a26 0x1e6c4118375128a 0x75c477886b069e)) (q (w 0x226a611c8610f9e 0x334e2de89a500ca 0x1db4432898d10cd 0x195430b8a3f0eea) (w 0x201c33a85f310a2 0x21ac3e781d71846 0x32c4595461790c2 0x1bac38e8ac5145a)))) (q (q (q (w 0x21b430b8024931b 0x219c2e988028c2f 0x98413382cb10ca 0x8cc1aa82b10fd6) (w 0xce417782f7044e 0x1b740d98101066e 0x2444c688a11176 0x217c30b854f10a2)) (q (w 0x308c403864f0a26 0x218c42387cf03ae 0x21b41ba88610fd2 0x21ac01283491046) (w 0x7ac486461791de 0x148c42f87b302b6 0x17c4aa498d8a26 0x24340df87810132))) (q (q (w 0x263432781c303d2 0x208c1ba88610656 0x243a4aac8ef022e 0x1e0428f8157047a) (w 0x70c0f081e90f66 0x154442f85130c9e 0x29ac08b833912aa 0xdd443088ef0c2e)) (q (w 0xd3c3cd882310da 0x21aa012c86b004a 0x263230bc8690c7e 0x1c0228dc5130a36) (w 0x16ea012c86b004a 0x2fa24aac2970542 0x2d5c19c498d890a 0x1bac08088bb17d3))))) (q (q (q (q (w 0xd52611c3a3120e 0xc442e48ced84ce 0x10742568755042a 0x1b743b286630cc2) (w 0x24a437586ed0796 0x144c1ba83a31236 0xb9417187ea842b 0xd5406e8af28623)) (q (w 0x154c33a40dd86b2 0x10760ab8c2e8797 0x25aa256c1011155 0x2d7a2e4c08304c2) (w 0x2d9419a8bff179e 0x268432f47558472 0x24a62f388669237 0x27c65f841d0371))) (q (q (w 0x9441b441d822e 0x239c2e48358804b 0x2a041ab45c982a6 0x228436e88ab1343) (w 0x2a060a983a30dd6 0x1d52579cbff17a1 0x23bc3808c39155a 0x2f3e4338aad90d6)) (q (w 0x24125e8c75511dd 0x23bc40387550b2e 0x195c57d4c2f8bf2 0x11b42cc83a50caa) (w 0xc7c61c8cb70f02 0x17e43aa82c1120a 0x20dc61788ef10d6 0x16664038bcf10c2)))) (q (q (q (w 0x26f2482c5791545 0x24143804afb8916 0x2f4a5e7c02511de 0xde454d87eb0532) (w 0x173c614880319c6 0x21ac1548bcf0e02 0x2a821bcc0250b32 0x16fc4288803133e)) (q (w 0x25fc14685fd08be 0x211c37586ef1176 0xaa4477832b10c6 0x17543bb428d8b4e) (w 0xe9c337866d0eef 0xe8c1b683730f66 0x163c5578595051a 0x196c41187eb0466))) (q (q (w 0x23bc48285790596 0x11942348cca851b 0x1bac32c855b0dee 0x1b4c45d850d122e) (w 0x98414c82ad0cde 0x175c60f8803044e 0x211c2bc828d043e 0x21ac41187e910c6)) (q (w 0xde438088670596 0x1664012883710c2 0x7ac0df428d90d6 0x1f3c4288553022e) (w 0xde604180850112 0x105c21d86cb07e9 0x157c54985af0d8a 0x1db40298917003e)))))) (q (q (q (q (q (w 0x1bc41a686571176 0x265410987b30dd6 0x211c1b680d70746 0x99c477832b0fd2) (w 0x195c2ad40539046 0x1cf43798917074a 0x16fc28682f10e7e 0x15d4029866b0cda)) (q (w 0x208c11086331546 0xbc2029c61511de 0x1db448b855f132e 0x84c37586f10cae) (w 0x106c2e643f58746 0x26ec20bc2f10b5e 0x1d14362801f0d9e 0xfd41b886810d6e))) (q (q (w 0x1684119858f0aea 0x190c02987eb0482 0xcac3f48863108e 0x99c435865b10c2) (w 0x18542fc88ef1046 0xd3436e80dc80a7 0x99c1d182130dd6 0xde41f8892487eb)) (q (w 0x11dc3c0865d10a2 0x26f442f82e308b2 0x1ecc1d38535083e 0xfd41b683730cde) (w 0x185402982870bb6 0xcac3f48863108e 0x208c133886b11de 0x1b5a029c86b0e02)))) (q (q (q (w 0x5261aa83590292 0x524370873b082d 0x1a042ba87b30e8a 0x218c1858aa30722) (w 0x196c477832b0fd2 0x52630a882304ce 0x27f41e3803f04bd 0x8cc30884510b22)) (q (w 0x122c308403f8b42 0x17644ea425f8b3e 0x524311866b0cda 0xfc3f582f70c66) (w 0xfe12f85f911de 0x19b42ec86310779 0xdcc3d983a70cde 0x14341e0414986da))) (q (q (w 0x14b4334885f13c6 0xe4c42883bd0c62 0x183c5e9847f090a 0x99c0a4803f0bb6) (w 0x1c0401fc25f1046 0xb2416282c30f02 0x219443580530582 0x171432a85fc80a7)) (q (w 0x18fc4bf83f50426 0x52616583a30dde 0x16fc32b8b470cdd 0x245c37582f1074a) (w 0x1b3c36988bb1376 0x1cb43628209003e 0x185413386810d6e 0xf0c1f6844e803f))))) (q (q (q (q (w 0x19bc2ba83a70b5e 0x20c11385bf183e 0x23c415682c710a2 0x1db44bf845908be) (w 0x1bac377860d1176 0x7c120834d074a 0xdc41b682cb04ce 0x5241b987b306de)) (q (w 0x23bc195886b10ce 0x211c43187e91046 0xa3443280530e02 0x94430883710d6) (w 0x17ec524401f8b32 0x1bac3a483a50bfa 0x14e36988bb122e 0x4d407a81930a3d))) (q (q (w 0x84e08b80d7008a 0x1faa143c597184d 0x21a45518a9f159e 0xa1c2ea863f0b2e) (w 0x18e2143c86b11de 0x175c566866b1566 0x19d42a882870446 0x23bc20e8213022e)) (q (w 0x4fc4e9835a850f 0xab404182270372 0x243a146c26711e2 0x24340df8b9900be) (w 0xb1e08b832b1836 0xa32185cafb1009 0x82146c6d50d0e 0x1bd41d388670792)))) (q (q (q (w 0x16fc395866f0616 0x16bc2d6863f0412 0xef2010c70d0e7e 0x4fc2ec83a714f2) (w 0x219c1ac830b04be 0xa3416082cb073a 0x99c1f880210d0e 0x208c435828710ca)) (q (w 0x10744038213022e 0x154442f838110a2 0x1e6c0f48781058e 0x70c0f087b303ce) (w 0x21840eb87cf11de 0x7e0128837003e 0x219a010c5f5100d 0x211c01085e70292))) (q (q (w 0xcac41187e910c6 0xb1a104c86b11de 0x1e6c3c087cf03ee 0x23c41a780890122) (w 0x84e4778823074a 0x117c32c860d1176 0x17cc43388510596 0xdcc3d980210bce)) (q (w 0x208c435820906da 0x21842f688650ce6 0x8600f8025106e 0x1ecc3cd82c70f01) (w 0x7840f381e90f9e 0x19cc01081c303ae 0x20dc4778861003e 0x8618e8334803f))))))) (q (q (q (q (q (q (w 0x1d52012c5490ee9 0x217a104cac50582 0x15342a487cf0b92 0x1b7433a88ef1046) (w 0x7c10486eb1142 0x20dc411886d06ea 0x246a104c80711de 0xd641d082610ca2)) (q (w 0x228449987650dd6 0x54c04881b10d5a 0x1534428885f0f9e 0x7c3ba8a89004a) (w 0x15e441b882306ea 0x197c32685fc804b 0x1d944bf8cad0b7e 0x1bac37686ef1176))) (q (q (w 0x9443382cb158a 0x21ac41b882306ea 0x15342a488f8804b 0xb041648aa8850f) (w 0x211c2df85c707ea 0x23bc19587e910c6 0x20dc4118375003e 0x208c1438674851b)) (q (w 0x18a417842c7803e 0xb14161873b0ec6 0xd6459286e10dba 0xa34163826706ea) (w 0x94432814910ce 0x1fa443188470c2a 0x208c1ba88ef0656 0x21b4104886b106e)))) (q (q (q (w 0x28ba012c86b0e02 0x25f42b842098a56 0x244473428d94b2 0xd6e28c8a66858f) (w 0x2b521bcc5a30779 0x2d9440343818606 0x239c45580910202 0x217c42888ef1142)) (q (w 0xfc434439d9046 0x18fc43288670f02 0x339416582c90586 0xb041a68bd1100e) (w 0x1bac01283a30742 0x1f3c41b886b073a 0x7c2a4854b0a9a 0xb7466b403f8cea))) (q (q (w 0x1ddc4328c1907e2 0x1c0447782391602 0x23bc55688671956 0x1f3c435885f10a2) (w 0x15242a582870a9a 0x1ecc29f866f186a 0x7c41b882306e6 0x19d401f836d004a)) (q (w 0xfd61f889b8873b 0x21946728b570eed 0x1ac44dd86d107ea 0x18fc0d888690d5a) (w 0x16fc1ce88070122 0x30d43d9853f0cde 0x21ac01f836d06e6 0x1f3c1438025106e))))) (q (q (q (q (w 0x217c2a588510a9a 0x208c00f86750a92 0x201c0a48864804b 0x218c42385f50bda) (w 0xdd4477832b0fd2 0x942f388671046 0xfe436886b106e 0x1cfc37986d50425)) (q (w 0x14fc33785bf07ea 0x5241b683730f66 0x17b443285f310a2 0x179c43385f5100e) (w 0x1fa4431884710d6 0x7c41b88ef0656 0x217c01f80250ce6 0x17d401242139046))) (q (q (w 0x201c1658928873b 0x9441b839d082f 0x17d420b42138426 0x16b421d85fe873b) (w 0x22ec3b6897f11e2 0x19e41d286eb0dde 0xdc41b7866f0b7e 0x17cc428814906da)) (q (w 0x219c2f6886504ce 0x211c2fa88070bce 0xcac41187e910c6 0x84c294802511de) (w 0x20dc435803f003e 0x5260fe8cc4807f 0x9441b839d007d 0xfe6598cd4804b)))) (q (q (q (w 0x1e6a109c95b003d 0x2ae43c084e703c6 0x1f3c0e18ce70ada 0xfc5c6439d98ee) (w 0x31dc3e781c30d82 0x105e1708754807f 0x17443078c290e01 0x1b7c1ac441b90d6)) (q (w 0x219420ec26711e2 0x105c40380910836 0x21b41ba88ef1416 0x208c143821310a2) (w 0x1e0424681cf0f36 0x20dc2a687cf03a6 0x97a109c01f004a 0xef40238c0f0622))) (q (q (w 0x84c2b985390a7a 0x1ecc3c0879b091a 0x1f3c0e481d3039e 0x70c00f86750a9a) (w 0x1e6a109c837004a 0xef420dc1d91212 0x149429387b313b6 0x31dc1ce87cf0a56)) (q (w 0x1234146443b8a92 0xfc40382c90f02 0xfe16081c3073a 0x105c43289c3100d) (w 0x23bc4118a0b0ba2 0x20dc012843b10be 0x7c246860f0b7e 0x14f412f83bc882f)))))) (q (q (q (q (q (w 0x123420b85730a72 0x73c3d987810f36 0x1f3c42881c903a6 0xfc2a6854b050e) (w 0x21b41ba82130582 0x7c01281c31046 0x121c20d403f906e 0x1f3c29f893f0f66)) (q (w 0x35a109cc77073a 0x182c337860f04ba 0x12342b98a0b0bb2 0x1ecc3c0879b0a7e) (w 0x1f3c0e481d3039e 0x20dc01f82130a9a 0xfe01281c3003e 0x1e6c0ab81d90f65))) (q (q (w 0x6fc0de814916f2 0x70c65986c10f02 0x2422109cc770f9e 0x7743cd8781166a) (w 0x149c3d983bd03b2 0x31dc3e7852b0a4a 0xcdc09880ca873b 0x6ac010831d056e)) (q (w 0x243a20bccb701f2 0x25419b8a3701da 0x33c01e81310266 0x282c03f841701a6) (w 0x31460744178ae6 0x68a21dccb70837 0x4f405f80c3197a 0x2cd407d843b0272)))) (q (q (q (w 0x70c47784170ace 0x74c3c081c90f66 0x15343e781cf0f36 0x20dc012801f0cea) (w 0x255407c8396817f 0x17c03181a3034e 0x6aa1cbcc71016a 0x3294065829f0266)) (q (w 0x17c51b4397872e 0xf40988133016a 0x1fc1cb80d3019e 0x291a099c5731416) (w 0x4f40228bf70b2e 0x159c2448b3501f6 0x201c66d88650266 0xdd40e188ef017e))) (q (q (w 0x217c411828710da 0x219c2a588510a92 0x1e040e487b3007e 0x1f3c0e7879b03a6) (w 0x9400f86750a9a 0x18ac43240bf906e 0x21a452185790aea 0x211c435863d0c7e)) (q (w 0x208c43687e910c6 0x303c01f88670a92 0x14f429c83bd008e 0x2fc2b081d30f02) (w 0x7243d981cf0f36 0x7c33a854d0f9e 0x4ce01281c3106e 0xb04069819b0279))))) (q (q (q (q (w 0x14f41de80470266 0x2fc2b085630a72 0x73c3d987810f36 0x15343e781c903a6) (w 0x70c00f88370cea 0x100c05a40bf804a 0x329458084371302 0x1fc5478acd0baa)) (q (w 0x24cc2df8b528267 0x23c41f886cf16d6 0x244099886504ce 0x13a42738a0b100e) (w 0x7c4778573082e 0x1ecc41188510386 0x1e6c0e987810392 0x20dc01287cf039e))) (q (q (w 0x30c06b81aa8267 0x2cd407d813d008a 0xb2c09940d78ace 0x1e6c06b8417100e) (w 0x74c0e787b30f02 0xa1c3e7885f0392 0x19d42a685490a96 0x7c41b88ef1046)) (q (w 0xfc43380250386 0x1224484403f817e 0x1f3c3cd87810a9a 0x1ecc0e481d903ba) (w 0x2fc01f853f127e 0xfe012801f106e 0x2edc2378c710165 0x52408b8a0b14b6)))) (q (q (q (w 0x15b42b78c770f9e 0xfc33982130386 0x23bc41b801f004a 0x2de4541890e817f) (w 0x1e043d989ed1836 0x13ac0f181d9097e 0xf7c2b680bf0f36 0x1f3c0e1801f11de)) (q (w 0x20dc01f867318ee 0xf8c09b40bf804a 0x14f40ca8571077a 0x35e3d98a290a72) (w 0x35c0c08ab702f9 0xcac08b890d14b6 0x31dc3e781c311de 0x9401f8673073a))) (q (q (w 0x219206bc837003e 0x219c16582650b2e 0x15d42fa85e7100e 0xd3c31f8869149e) (w 0x14e443684a510d6 0x7643d9853f1836 0x2fc1ce80d70f36 0x208c3f48863108e)) (q (w 0x1f3c0e1801f11de 0x20dc01f867318ee 0x224157401f804a 0x191444a40258592) (w 0x2fe180803f8c82 0x6dc47680d7866e 0x144c43b413383fe 0xb244d34213912e)))))))) (q (q (q (q (q (q (q (w 0x318c1358c5084cb 0x4fc08083371912 0x31e2143c1b10366 0x183c308823717b6) (w 0x144c43a84590fde 0x1c742ad89e70abe 0x25ec31782871142 0x98411382aa872f)) (q (w 0x4fc08083690672 0xe8c0d881b306da 0xaae37986d50d6a 0x8dc63182770fcd) (w 0x157c2308af30456 0x25ec14388a10e3a 0xaaa1cec54f02ca 0x105e47584038592))) (q (q (w 0x8dc3814397872e 0x214405862f057a 0x156c39383970106 0x25ec2aa88770a26) (w 0x105c39343978fb6 0x1184043855f073a 0x1f6c1cb854f10b6 0x2bca1cbc6411082)) (q (w 0xe5c4a1439d846e 0x24ac15a8c62872f 0xb7c6288b9d066a 0x279c289887505b6) (w 0x2ad220bc3530ab6 0x191437d443b84ee 0xc0415a83390232 0x11964bd836706d2)))) (q (q (q (w 0xce418082370df5 0x13c4080849b066e 0x144c232813f035e 0xd8c647446592f6) (w 0x1f9c16d82df04ee 0x105c230854f10b2 0x23544bd89e70abe 0x1fbc2a787e686c7)) (q (w 0x31741438465010e 0xa1e46a897b0876 0x9dc0808a31057d 0x1f2c3f182551912) (w 0xe1c14f83a31736 0x1ad4496828706da 0xd8c393871d0de6 0xa1e46a82c112f6))) (q (q (w 0xafc0808083120d 0x318c1b682551912 0xa7e13b81610876 0xa1c40088430fba) (w 0xa1e160897b11aa 0x144c1b1c64110ed 0xb9c14b8c62882f 0x1196320885a85cf)) (q (w 0x157c23084170a9e 0x21415587270ab6 0xa1c4a688eb0582 0xa1e4728943072e) (w 0x8ac13b816118c5 0xe5e1ce8af30e06 0x183c2df86450635 0x1574448845908ce))))) (q (q (q (q (w 0x136443b85130d92 0x1c9c26d8887109a 0x1324220439d8ed6 0x153c42d846108ef) (w 0x214155870d073a 0x1f6c1cb88eb0592 0xa7c381439789b6 0xa7e160897b11aa)) (q (w 0x2254173849b14ad 0xd421cecc6b1302 0x90437583a51646 0x5844f282e71142) (w 0x1b6c1ce8703009e 0x157423383b50dfa 0xcac0918877082e 0x1fec443884d12f6))) (q (q (w 0xaac3b587270e32 0xa7c47580850582 0xefc2c843519082 0x97412a84610882) (w 0x5942a782e710b6 0x214155870d06a2 0xe5c160829f11d6 0x135c42088970fb6)) (q (w 0x25ec14384db09b2 0x70c09981eb11da 0xa7e320878a8267 0x190461e41338266) (w 0x136c230885a85cf 0xdaa1cec55b0aba 0x2a2a20bc3670e8e 0xcdc1b588a10202)))) (q (q (q (w 0xb641d18c510dd6 0xafc15d822b0582 0x1c0c1c18277012a 0x190444b87bf0fb6) (w 0xaca04ac97b11aa 0x984245c1b311b6 0xcdc1b582270202 0xa741b4451f866a)) (q (w 0x22422cbc2a30a4f 0x216c2d5844f08fe 0x2442ba858b111a 0x98413e806900c2) (w 0xdac28f820b13d2 0xc0455d8c6b082e 0x23ac4bd8645007e 0xe0c3ed884d012a))) (q (q (w 0x7c432088970f7e 0x1ab204ac1c303ee 0x5cc0d7887714ce 0x31ac19b820b0202) (w 0xfc09f83011576 0x1f6c2918383012a 0x70c32088970f7e 0x23944bd81f103ee)) (q (w 0x240a04ac13311da 0x228c0d84133810a 0x25604a88e08b33 0x2145bf854f0f05) (w 0x16ae0568b108b47 0x136426b84670df9 0x157c2358cba8b8f 0xb4c1d245c98ab6)))))) (q (q (q (q (q (w 0x156c2688a3285a7 0x132c53945cd9432 0x11022e6c5cd098e 0x1c7435a87051906) (w 0x13244b145fb8e4e 0x13262fd855f0996 0x1bea1c2c6bb0709 0x8444fb864515b2)) (q (w 0x18ae04289068c53 0x18be3d285510f69 0x18aa31cc0ad057d 0x2143b8462b8592) (w 0x2d32321c75d05aa 0x1de440b855b117e 0x1e2a326c9470f56 0x19461ce855b09b6))) (q (q (w 0x26fc3bf845f0f11 0x33046248c4e8cb3 0x19e60a389f28cbb 0x21da35dc467131d) (w 0x156c1ce84db0a9e 0x6640c783668d83 0x1b2626d8286831f 0xd44393854f0ca1)) (q (w 0x21416483970556 0x136c26c84d70f16 0x1e34364889686a3 0x194605f88ec872f) (w 0x1b264cd8b150f29 0xd164cd83450f31 0x85a365c3471655 0x2440d946db8696)))) (q (q (q (w 0xaf2376c1050dbf 0x323237ac2dd0456 0x14544ac46f7801e 0x3c0bb46fb8eba) (w 0x2544106472b8022 0x16ea396ca5f06ca 0x19cc13985d716b6 0x17323a2c5530a9e)) (q (w 0x3a3a3c515028e 0x19ba3aec951071a 0xe9e1d383bd0bb2 0xd341a4837f042d) (w 0x136c37d476b8746 0x22442e7888c8ef3 0x20064c0800a8f2b 0x1d12402c38d1899))) (q (q (w 0x153c1b14745871a 0x16c4660803e9017 0x19bc0ae829d0506 0xe3c1b3836512a2) (w 0x1d1c3df45b1831e 0x21662a981c30fb6 0x216233cc5150cf1 0x194440585b10c82)) (q (w 0x238433980950a9e 0x138427186ba8b63 0x6c42ad855d02a2 0x42c08388a1122e) (w 0x99420c86eb0de2 0xc043804107810a 0x22dc58983648217 0x42c327865706da))))) (q (q (q (q (w 0x21420187270ab6 0x54643685130592 0x1ecc132c3830c9d 0x23bc0a8878103ee) (w 0x20dc0e1886d0a26 0xc4400465190d6 0x19b40ae890f100a 0x63c1b389510cde)) (q (w 0xe3c31f88690602 0x1f3c328886b03fe 0x16c4430854f10be 0xc6477855311d6) (w 0x6341d1806d17d9 0x25c35386eb06da 0x1ab4450845912a2 0x44c0d78913121e))) (q (q (w 0x70c080812f0232 0x7dc3d981470a2a 0x154c3e7854f10be 0x18fc4348301066e) (w 0x20dc43588ef0062 0xa0a018c5b110c2 0x149a036c36512a2 0x2244ca412f871a)) (q (w 0xe34623418d8592 0x1a42d98282831f 0x19bc112812f0a12 0xe3c0b2866d06ce) (w 0x28e2112cb310a6a 0x82c19a45278596 0x1946005800f0b63 0x1c94180812f18dd)))) (q (q (q (w 0x35a097c38d06ce 0x23b40188555036e 0xf463880cc81af 0x18ec1dc848f041e) (w 0xa942ee82a118ce 0x88c14e818f100a 0x123e337866d12f6 0xbcc39282310431)) (q (w 0x1c0a10cc3370672 0x86408c82318c82 0x25ec27c8173091e 0x86405f83668433) (w 0xd7c52f82308433 0x24428f423182e6 0xc04232894d05e7 0x864118803f0386))) (q (q (w 0x19cc04a855111d6 0x8940ff803112f6 0x35c2a88673012a 0x87c097409591da) (w 0x149c3918bdc81af 0x1e342898782825f 0x1ef40a388748433 0x261419682b08463)) (q (w 0xb2437986d50d6a 0x41e1a18106865b 0x15121afc8d30dd5 0x2d32242c60f090a) (w 0x1cac1b5448f941a 0x333c0c745458dee 0x177633985db05c6 0x332a1afc35f0749))))))) (q (q (q (q (q (q (w 0x156c62d86a788b6 0x245c0d88a2d0aba 0x1aee37586f11142 0x1c063398ccf0cdd) (w 0x1486290851d0df9 0x1a9e2ae86a70ab5 0x176c0c784c10909 0x1216171867315be)) (q (w 0xce428a822712a5 0x9841be818c8e47 0x2241af8369069a 0x1a6400d437d8592) (w 0xe8c3f586ef0482 0xdf41b683870716 0x28b42ae8cbb0d1e 0x594201870d0e4e))) (q (q (w 0x48c0f585550f9e 0x1fa443188470386 0x2144044886108c2 0x146c132401b8592) (w 0x70c00d81ff0f66 0x1e0441b88610656 0x7ac11285548037 0xdf65ac8338844b)) (q (w 0x15440db88f50e4e 0x6c436822503fe 0x1e0423080890592 0x21ac41b886111de) (w 0x254475803110a2 0xe0c291864e8037 0x1a9a112c86b10da 0xaac3408727145a)))) (q (q (q (w 0xdec1bf835f069a 0xac2155c09106da 0x1bac35d88bb0046 0x24415583a3120e) (w 0x173c085806c8557 0x219c16087010a37 0x147a327c8eb0596 0x25ec48781730216)) (q (w 0x147e1c487eb1302 0xb2c43385dd0c9e 0x218c42381c30556 0x2440fb87b30fd2) (w 0xaae47581f10f9e 0x1a0438e8a2d0a41 0xd7c0d8834d1142 0xdb41bd837f030a))) (q (q (w 0x19fc29041858122 0x28b406d81430046 0x22ec48b81b10562 0x241c37586f11142) (w 0x61604881850746 0x147c435851b0cdd 0x61416588670bba 0x24411282ab0a1a)) (q (w 0x7c43d985550f9e 0x2144435801b03ee 0x218c3f48861106e 0x23bc01881c3108e) (w 0x21e200dc09511d6 0xce2018c7b504ca 0x25633982e512f2 0x10620c2c1530b99))))) (q (q (q (q (w 0x99643b87830686 0x6c155c8ed003d 0x1eb4391882486bf 0x70c0f58551036e) (w 0xdfc12286b2836f 0xe8c1d282b106f6 0x61228dc6d30de2 0x2142d182198432)) (q (w 0x8643c1451f835a 0x132c2fd88bc8433 0x168e2308c850366 0x252a2eec393188d) (w 0x143c46145fb8036 0x119c4c2855b069a 0x3214375871d08d6 0x1e3426d88e71142))) (q (q (w 0x22243ff889710f2 0xdd41b78371109e 0x2c8426d85c88c9f 0x21c43f6884910f2) (w 0x23a40d888770f06 0x1bac37888a1122e 0x193c48383a3021a 0x86610c851f0592)) (q (w 0x614018c03110ed 0x70c10c81f7176a 0x147e26d8a928433 0x214657846d1909) (w 0x213444387fb0f16 0x32ba2e4c36f0c82 0x1904375878b1142 0x32743ca464f8746)))) (q (q (q (w 0x172433786410f16 0x614286864f06da 0xb2414f45c986c6 0x1efa2e4c5c90c9f) (w 0x61428a867f8c82 0x8642e481f706c6 0x7c47581c30bf6 0x866470854f0036)) (q (w 0x148408088c10ab5 0xd3411386810672 0xe94158837b06fe 0x168c42d45fb8746) (w 0x213444387fb0f16 0x6b45bf864106de 0x6b45bf81c31846 0x8644a5801f0c9e))) (q (q (w 0x168e00d88eb06be 0x19fa327c3730cfd 0x1bac45081b1028a 0x244232468f8746) (w 0x1a3e327868f0d4f 0xe844b8830d06ad 0x1ab445089330dd6 0xc363df81450362)) (q (w 0xb1432786a70c82 0x168c0fb868f0586 0x23ac0e181231296 0xd7c195801b003e) (w 0x253210cc8e10432 0x2a4a2d1c2190aa6 0x1ec4429877f0592 0x136c0f5855103e2)))))) (q (q (q (q (q (w 0x1a9e42d87cd1042 0xb242308089036d 0x1a9c3e481f10ef6 0x1ace0f5894c836f) (w 0x1e2c3b8851f0f05 0x21dc48e87be8a3f 0x147c23086410d77 0x1a9c35981ff0aa2)) (q (w 0xd7c10c85a3036e 0x6de00d88eb003e 0x6dc1afc1f11299 0xd7c14f41b78432) (w 0x7c47581b70592 0x6de47082190036 0x7a10cc5150309 0x6c0db835f91ca))) (q (q (w 0x6de34686928037 0x147e35886d117d1 0x31ac66089510421 0x43c40b45a38602) (w 0x75c611468d90be 0x205c34682648d27 0x144c1a8426583ae 0x19cc4bd8287072e)) (q (w 0xa1e1b181d7035a 0xe3c4bd85a3007d 0xa1e47588ef050e 0xe3c434897b0b45) (w 0x217c43581510c7e 0x23ac47781d7050e 0xa1e14f878082a3 0x21420a8c54f02a2)))) (q (q (q (w 0x5460a8829f88ca 0x1bac3d588a11699 0x75c20c8985021e 0x135c2ad4351810a) (w 0x119c23585210df2 0xcfc6428681042e 0x1064393837b06fe 0xb24087832d0c56)) (q (w 0x1dfc3d8881305aa 0x21143f2885716fe 0xb560eb81ad10a2 0xcb63d585150c99) (w 0x321437d86810b8d 0x221c3fd87bf06fe 0xcfc19e862b109a 0xd4408786430686))) (q (q (w 0xcf604282c903ae 0x21ac3d98515020d 0xcf442388630fd2 0x1de43b8410783ae) (w 0xcb408387810f16 0x23ac16a854f04ca 0x17ea083c15103ae 0x1ac445086d10dd6)) (q (w 0x22f4235852115ce 0x21dc132c6c109b6 0x21c43f688490f6a 0x23ac04282c903ae) (w 0x221c3fd851a85ab 0x2d342ad868509b6 0x48c16a867f0a2a 0x1c9c164854f0656))))) (q (w 0x75c47580850806 0x1be43b5898485ab 0x138c27084670dd6 0x2d342ad855d1142) (w 0x217c43587b30a2a 0xb5442388630fd2 0xb2404284030e4e 0xb562a781d711d6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(12,1188999232510689289),(13,1008928923755749529),(15,1523798),(16,103916131229862),(18,11142189240628413808657),(20,109412682498185),(24,623987672012821706583990345760),(27,7637699726526800527495),(31,1982551),(40,20771215915279992755492794126762762269),(41,3378726251891047644721581529802507937904869408),(43,71333560143779537324466315),(54,8633923006042299809964),(74,72846008816487621385699473),(80,932332544577454225),(87,4827763193918320733557128191672454),(95,102816619585623),(107,9334894775044746354842),(110,52174511276858908223245567086349860904),(111,65289816489413132611166344),(112,8117414157133615882380),(113,116560246309013),(126,1103480874954039442),(131,304930056784804626444221595073471016607775),(133,842273747645702230),(151,279807093454708262015361998880),(153,14508844000472858901004305),(164,1013431976714248337),(168,304930056784784814265658295626898638118943),(175,8966117539901095518355),(186,837756402579759239),(188,981886983952629915),(189,123709286916303),(194,29319845736439718850330655),(198,23878683284360327426474001),(199,1139543211641364653),(219,2203913),(237,702614872478982169),(260,8302034752697057648785),(261,91819019944070),(262,94018043199622),(263,98416089710726),(264,124804368777350),(265,1135026960918650973),(266,11419319741546961422224856298497859665496098856992),(267,14905419600110310195234),(268,29319808824921777947009053),(269,95117554827398),(270,99515601338502),(274,9297595909596831285277),(276,1324087979945549830),(278,8781442908838773792903),(280,8855419025868774957083),(282,623993719630873345601433862279),(287,8781668101465398689926),(292,1621361843598065703),(303,1085498365570318481),(306,1186329399424117551487823720494343653454093459942838140101703791419406),(308,10994736881380184383498),(319,837765199746654346),(320,1053944579064430763),(321,1053937981860438154),(322,1053944578930204810),(323,1179664),(325,16616688737389691836617105506075492358),(326,596759038323855116733842325664),(335,1687630),(339,1080959577744613423),(341,1523894),(355,86441553765684210439553055),(360,123616834470152191827386402),(361,11806208971938969419793),(362,303566268861131778638811580787011212271633),(371,98967590600791),(373,131953275027600),(374,1058442130840871051),(376,13355929156955920621615),(377,463044889616714080114094374943),(378,100617461874835),(380,846779546430816403),(386,1094477525801844870),(387,837769598330101906),(388,1089975025887764626),(389,9335137998562219237521),(390,1739621471822705211924155770380318643820101646),(392,1085466478122246230),(395,20771621613004175872298087096181604409),(397,517249969341432039186687935647780430217282),(399,16242262243),(401,4503239689706928515274841466798220),(418,10201014327),(429,1032515441575152628214060523546),(430,851278747542053002),(431,1523776),(433,14630469719),(443,6899789433930282745942),(444,1085495617529675945),(446,15975704609030874193934),(448,1094498968963309715),(450,2515266397298923014271456770277404),(462,106393072621545482937958417),(463,72544330844980315392688296),(467,9335137985368885264541),(468,262473514905463726972644950026),(470,26296350451642499535708185),(474,14499591248083033849922),(480,264946977058585754074440089626),(485,15973605535),(495,1013431976714641568),(506,109411771653779054783848495),(507,8892389116998885998797),(508,1621361843598065704),(510,71939757236698009872507022),(512,76473524208164645364777099),(513,8782746403266620561577615816794126),(520,70730351792736862400528588),(523,9298001285247925452954),(524,19647110815760756311769105),(525,534853270023877722919169892497),(526,32340979549718945017839630),(527,76473450493228900523810973),(528,15772442679),(532,1071985919098724522),(541,846779546028187787),(542,12322906976431257542726),(551,936862535504150670),(552,1085495067438088337),(562,13825138766),(568,132505379938511),(569,116562259992721),(571,12322825909438941618190),(578,42041723982076987791076143983481815185),(581,14206428078128464511811598),(583,264946977058585738679398146062),(584,8265082710607321956496),(586,1080987070167130256),(598,10552217703737335218207),(601,119861331779730),(602,121510666330258),(605,14832836817),(606,133605831155925),(612,29319661219454985995280398),(626,15033630809),(631,29319845736440270149992480),(655,10589255339507685122062),(659,111225344855148633803726895),(662,1139544312226996437),(663,121510733349021),(664,139103053766856),(674,539798381052122385608321777820),(699,1085486271345270920),(701,9335038906177552965786),(715,130304678666394),(716,1445673074652561422),(718,2434178864865468816020628893401122),(721,8966099507908252721298),(725,1071970522580246663),(728,824256598142697606),(730,1076485117055426698),(740,42041257288547611520076727950569111583),(741,13429788191944845393964),(742,29319845736439717038383130),(750,1139543211641249949),(774,794833976715789493584905240608),(779,1982550),(781,3579064710499651502097),(788,519991340534124161365844213847),(789,19647258389713345988182033),(790,1071980970021085319),(791,1004388484850630684),(796,8781582520427289559175),(803,8191142586633432547473),(805,1837534626315943990),(807,702609374988181563),(808,6752319076778701553810),(812,1080977169931051089),(814,601704752449770352158170251410),(824,626471413208890032881357258924),(827,14351864145614343323654),(828,29319808829410534100279318),(829,14315123789751604543522),(830,14942159955973048975366),(831,10469695516),(832,15089887040847405711394),(833,309519165923712737481087778833),(834,3514655),(835,3547451),(836,37783101309053563100954672),(838,981884780364947479),(839,4178562641941036065065438531551263),(841,453115373227921807321883467790),(842,3318029),(843,3350797),(844,3481873),(845,3514641),(846,3547409),(848,3449113),(849,3547417),(852,3514653),(853,3121439),(858,3547423),(859,14499591230488700059682),(860,14647165183078376472610),(861,539789009663046241232806699056),(862,8744693534779314937998),(863,50180385215554181418736295569766285346),(865,3186987),(868,100065759207481),(869,1000285777286411089550051131417),(870,1445681871819423758),(872,3481903),(874,3547439),(875,282280554095039643588122443794),(876,8043735295270669844679),(877,1000285777286411091199117246489),(878,3383611),(879,10551893420373096783894),(882,1071985919098314891),(883,911194900759269116913597939760),(884,711649014735487006),(886,86441406191725022686732313),(889,3547457),(890,8781474434036165386382),(891,98967590625448),(892,14942313105852063088706),(894,15052993570294320398402),(895,702641815480746012),(897,80273610948728),(898,3383631),(900,3481935),(901,3514703),(903,3449175),(904,2842945),(905,2842911),(907,3514715),(909,1053922586415644778),(914,98968060395688),(916,11806208973589243494429),(917,65893098771575330949005467),(918,846779546565230738),(919,36271648783038509220282407),(922,297137347420929252496962289698),(923,71939277558301695017074823),(924,2973999),(925,3481963),(929,1071980969953902735),(930,76473229064756467697295516),(931,3579078225696647274525),(933,71939720181062681064751242),(934,13614206068893428342816),(935,8633918497494601515146),(938,130854166069423),(939,900812295659192457),(940,1053958323832209555),(941,1562766664964194318),(942,9334894773395344654475),(943,133605831188693),(944,133605831123122),(946,3416445),(947,24181431311140196295327758),(948,71939277607841844432085131),(950,3383659),(954,1974494),(955,9335156016812308390054),(969,684627416971264024),(970,1139541005906608234),(980,1135039612953829577),(993,1292583126337929242),(994,747772005199160331514836926478),(995,12215107614),(1008,837768498281513018),(1009,80273610948672),(1011,927821796849270862),(1013,98967590600790),(1015,981864992377716826),(1016,1008886590141939808),(1018,626471413208890032881827225804),(1020,1818831),(1022,846779546229530781),(1025,133606502391978),(1026,1139541010403442861),(1028,1080959577744744497),(1037,8855364996965891448886),(1100,100954161383896490955063366),(1101,8781636581217151434894),(1102,8781650092016033931406),(1103,11142049619144025038865),(1104,3383583),(1106,71939794188743398680805580),(1107,1292568831210160160),(1108,19647258394216945615585302),(1109,10551947470165694996502),(1110,708167595791306944670606041110),(1111,6420237140058287759494),(1112,12987052816778589241376),(1113,1071980970021150855),(1114,19647110820264355939139598),(1116,133606435258566),(1117,3383599),(1122,1445681871819456550),(1123,1058466873409683663),(1124,1080994767620866246),(1125,1013430323420307610),(1126,15704342615),(1127,111526358554691710335696904),(1128,1058448728514674830),(1131,34156139261147557071765518),(1132,11806425149669892284448),(1134,8855139778499468304443),(1135,16107044951),(1136,1835104),(1137,12282380311),(1138,712768),(1140,86441775180659589822799886),(1141,1425454),(1142,1491031),(1143,182),(1144,11142315338119512449038),(1145,1008893187613794337),(1147,8302034728504513446033),(1149,1364608281359892494),(1150,19647258443765338347929626),(1151,8966189605740598313094),(1152,1139543212648366288),(1154,1139544312159592629),(1155,19647258394216945615552526),(1157,37782916796576830268604448),(1159,80273610948694),(1160,8191142586083542507606),(1161,29319845686869884500394006),(1162,1491008),(1163,3514721),(1164,2892097),(1167,19647258394225192422604814),(1168,29319698112943135964528654),(1169,8892344075504450085024),(1170,24181431311148993462222862),(1171,3121473),(1174,3383643),(1175,71939757254718455763255434),(1176,27808651491857247890653210),(1177,3416379),(1178,2580767),(1179,3121499),(1180,6862904954082770862138),(1181,1013431426891784399),(1182,1139534414675706009),(1183,139103322218696),(1184,16443482301),(1185,2064508),(1186,1818799),(1188,14315123807345938333762),(1189,1523770),(1190,1294366),(1191,8191196629828960985235),(1192,103366643826827),(1195,1062978718233223343),(1197,15973753039),(1198,29319698112943136233275424),(1199,3416411),(1200,10588913033502559690766),(1202,9335137999662871871633),(1203,132504440135849),(1204,127556637876399),(1205,100617059385486),(1206,8191291231261269811339),(1207,1134992872366907451),(1208,36269877760486248263516184),(1209,121508115734677),(1210,8781492448984833450123),(1211,1013397337668722827),(1213,102816619372691),(1215,3481969),(1216,100616656593031),(1217,94905289007702009469853725),(1219,2974017),(1220,1634842402890383392),(1221,70730351788228314701971594),(1222,132505379938449),(1223,2028448957264014187361744988487686),(1224,2028404384168011861222355525255174),(1225,11142315338119445266446),(1226,19647258394225192691040270),(1228,9298167940976341516444),(1230,837765196256469035),(1232,11585379470010715684887),(1233,596759038729692485308101558416),(1234,1071985919098216587),(1236,1139543212648317098),(1237,1139544862318485724),(1238,9335052420824927125704),(1239,134706416525492),(1240,32644945066126123295170586),(1241,139104060407989),(1242,1071960626908471438),(1243,1071952929991499918),(1245,3416427),(1248,1085491220020134095),(1250,14020088508102268911676),(1251,8855509136348458303630),(1252,123709890977992),(1253,702630265642000443),(1254,121510599164104),(1255,134704738697416),(1256,851282596235452572),(1259,138554908508349),(1260,66497229585940075653529739),(1261,132506252378321),(1262,8191075032089131884683),(1263,1094477526070509718),(1264,1094477526070542490),(1266,8296213655892576140887563882840074),(1267,12987016787981636993041),(1269,133603213631638),(1270,67103500276667713489895563),(1271,8966135555399117086874),(1272,1013412731167121555),(1274,10551929440923711389721),(1275,1094498968359362743),(1276,264946977058585753522872246294),(1277,309504657042854804172140847118),(1278,130855911104678),(1279,134156727967954),(1280,1292566082363932698),(1281,1022417731398590602),(1282,11806479192865420607517),(1283,986391685037965471),(1284,13356005721448725102666),(1285,123709622419609),(1287,23878056036510077672480790),(1288,1292586425275514912),(1289,71939757236704607144108167),(1290,10551803340134145040406),(1291,8781650092566124912779),(1293,9335124487216131956941),(1294,8191070525190499868814),(1295,986376289995956366),(1296,5866758253904959512718),(1297,5866758253904959512715),(1298,29319698112917294823981078),(1299,8966176068551893532811),(1300,8302030247994227081244),(1301,1085498367248097449),(1306,37782510927659966457446429),(1309,10551929453568162258970),(1310,116010759110803),(1311,1925342),(1312,8043708269824413597895),(1313,1099011914909565140),(1314,8966189605742343471304),(1315,1071984269831291080),(1317,11584965138294637936671),(1318,12765561280205473407007),(1320,8892402629995448893585),(1321,1013431975707648145),(1322,1139544312227045589),(1326,10551893412126692425745),(1327,12282380423),(1328,1053937981860438159),(1329,72846562340434513288102064),(1330,8117414157133615824923),(1331,1032515441575152628765896966170),(1332,34155069322960886986653713),(1333,133602944999571),(1334,12282150963),(1335,12282151047),(1336,13023964301730452537376),(1338,1914073277308387342),(1339,19647258430245742634549270),(1341,76171182144862937690120394),(1342,9298253519816232632522),(1343,8781442908838840983698),(1344,453113559839192391425502478367),(1345,8191075032088662122631),(1346,10551929440373620023313),(1347,133602944925843),(1348,15772426447),(1350,12765709898993713274909),(1352,71939794188743398882230478),(1354,11806353092076122865689),(1355,1085498367248244934),(1356,1085498367919333575),(1358,1135040712532459730),(1359,1094503916631605452),(1360,133606502392010),(1361,1139544311555612853),(1362,12282306710),(1363,1085496717980950733),(1365,62870046276201970373058696),(1367,130857051955366),(1368,986391685037965469),(1369,8966180598542350631118),(1372,8892344075504718610592),(1373,133603213631654),(1374,8781695138456325701800),(1375,1085496717980852429),(1376,96768768688297),(1377,47525417885100442990887960881211252750),(1378,11806479192865622065184),(1379,1139543762403811501),(1380,842273747780214938),(1381,1139540462862180509),(1382,1139539913106366621),(1383,7969754636150751019153),(1384,9335137998015416770772),(1385,1139531665762648237),(1387,133606435135689),(1388,12282175623),(1389,8191340771957957787802),(1390,1094478076094898330),(1392,1058462474557808840),(1393,71939757254709658328088714),(1394,8892402629445894381713),(1396,1004423126850265222),(1397,8191340768109532520602),(1398,10551947470165627813902),(1399,71939277558301698439864459),(1400,8781650092566125297865),(1401,8781654582419776725158),(1402,111612712575115),(1403,130306356682952),(1404,34155991763778153507848224),(1406,8191178615430451511443),(1407,12282282035),(1409,2974031),(1410,1139544858761240749),(1411,8191178615430451503246),(1412,131957033476273),(1413,12765561280206010277917),(1414,1094506666618585286),(1415,116009685147786),(1419,770207355635908746),(1420,1094505567106973866),(1421,309517654212968340240143351840),(1422,1058448728715903115),(1423,4464548965583463874585),(1425,114859759342597481028821024),(1427,123709890822301),(1428,11806208973589042167833),(1429,122105197422654854925770786),(1430,851283146058317978),(1431,711616025426518031),(1433,842272647530389658),(1434,123709286916241),(1435,1058449279075868826),(1436,309514329630138468605683425297),(1437,133606435135701),(1438,71939277553795349765021835),(1439,1139544860908757171),(1440,999920078253801619),(1441,1071984269831037097),(1442,1013412731167154318),(1444,8301967166263631487121),(1445,103366643761299),(1447,116562125750471),(1448,5829873742162616893457),(1450,76473524208164645633589402),(1454,8191201148272062488730),(1455,98416425255046),(1456,8966135548799832473746),(1457,71939720181062681064857742),(1458,12282355862),(1459,589313866818858806467603021958),(1460,11806208973588706598929),(1461,32644945066125572801159182),(1462,1071976021816295590),(1463,1115127105272613118710286232465629873531076614),(1464,1950085030084952102),(1465,72846451619420630209118346),(1466,130857051480199),(1467,96718677547955175890878481),(1468,824246153117778006),(1469,100616455315594),(1470,119310904795302),(1471,927828394320977935),(1472,13577312602188029493265),(1473,123155906691105),(1474,1085496717980573866),(1475,12322934001327489499150),(1476,927828388952268815),(1477,986391134678106271),(1479,96768768688270),(1480,8781460923787441963176),(1481,846779545893986443),(1482,8781496958631842013354),(1483,8781496958631842013357),(1484,999886538719502471),(1485,98967590600768),(1486,824256600088977543),(1487,788217355763310656),(1488,1085464278964977830),(1489,76171219038350535755694252),(1490,842260551895662656),(1491,102816283992218),(1492,1071980969953902726),(1493,1094505567106941094),(1494,8191178618729053544595),(1495,71937949244090909535092874),(1496,1139539913509036205),(1497,8781492448434943377550),(1498,1135026963334570077),(1500,8892402627797768110256),(1501,1860030631871332366),(1502,8301877102517555536017),(1503,12322906976431257542670),(1504,788217355763310608),(1505,71032730812578761746538634),(1506,9335151511563211866284),(1507,999912930287337614),(1508,6899802946929194852494),(1509,1013432525933666450),(1510,100617059295385),(1514,1067482316853862573),(1515,1085496717980590253),(1516,8670969634721742692491),(1519,589330187723269991831885406374),(1520,7490215850328657715346),(1521,132506722107568),(1522,8892344075504718643412),(1523,12765628834750780792858),(1525,1139544860908757149),(1527,8302034751044568981649),(1528,1135040711928217778),(1529,1085498365570318473),(1530,837753099548024890),(1531,131957033410728),(1532,123155503587415),(1533,1080981022584717456),(1534,9298212923638247186507),(1535,1071953480082833547),(1536,15772401839),(1537,626464157735231702525732356240),(1538,8892344075503443116185),(1539,1071984816164249742),(1540,8781460923787441963175),(1541,842264950210781318),(1542,6936818041062713122950),(1543,7969808679346547925128),(1544,136126905203972540194209550650157849239558),(1545,12987016787981637378080),(1546,1139545409590984885),(1547,8302034720258042044561),(1550,8781442908837834277003),(1551,1080994767620604070),(1552,999899733328912531),(1554,8191178615430451511449),(1555,71939794188743396533059756),(1557,1099011915781652647),(1558,68009751919520915536306312),(1560,71937838563618769689755786),(1561,8265069165717538734161),(1563,12282380463),(1565,76171182144862937689718954),(1566,98967590600824),(1567,13355924648408021327914),(1568,8043492070650799120522),(1569,1013430877135913114),(1570,846779546229465235),(1572,133603213631657),(1573,9335142504910625865901),(1575,124806650757288),(1576,842273747646120104),(1577,6641602578041531351174),(1578,981870489063325789),(1579,15101190319),(1580,986403781008244890),(1583,8892402596457995296913),(1584,1085463728873414798),(1585,6899906535768945041562),(1586,129758144315562),(1587,1094478076094898346),(1588,109413689245831),(1589,133603213631623),(1590,842273747176325270),(1591,1139543762470928564),(1592,12282093703),(1593,100617260589203),(1594,76171182144862937689759914),(1595,999846400638591007),(1597,102816619528342),(1598,8781668105863512268934),(1599,1843407),(1600,1139513522210095258),(1603,1053941280395296874),(1605,846779546028318867),(1607,927840490828922958),(1608,981870484633411611),(1609,86446239585456102966550542),(1610,711654509138894875),(1611,6862891406993494630427),(1612,837756402310529047),(1613,225322920576877649162462814222),(1614,264946673646399610962649014289),(1615,8191075032088930541703),(1616,11806425149670160719904),(1617,837769598330101899),(1618,594274089419844137426158207116),(1619,1099011913835569335),(1620,14630723674),(1621,1067475719515660461),(1623,86441553675605619815735313),(1624,122408351372412926619615298),(1625,6457076545422457315345),(1626,66498926925102680015872140),(1627,810745251450986582),(1628,13577312602188029632529),(1629,123315045737123898500644930),(1631,5903674262249740066958),(1632,1094498968896159890),(1633,589330187723269991831885389990),(1635,788217355561517072),(1636,1013429227197423769),(1638,8892402629996791365808),(1640,12765583798204147130397),(1641,71939757254719005586440331),(1644,122606217510990),(1646,132506990485670),(1647,950361788171845811),(1648,1139544311153205436),(1651,8892344075504718176401),(1652,9335065933273479315616),(1653,1292559484488859662),(1654,11585037196439035723823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e043c187470ee1 0xb560eb854f05aa 0x100c393826510b5 0x1dfc3d884ed0592) (w 0x21143f2885716fe 0x41c16a855510a2 0x75c47581ad02a2 0x5461088cc0820f)) (q (w 0x22a2132c30118d6 0x168c19b836d0202 0x244a16ac1d70602 0xb0408080cf08b2) (w 0xcb618082d5066e 0xe3419ec27106d1 0x27411e8036867f 0xdda01bc03d0232))) (q (q (w 0xdc108409d82c2 0x5842a783011982 0xfc30b403782ba 0x197201bc0370687) (w 0xd9c1c583370226 0x69a1a8cac90602 0xd4401f437780fa 0x153c1a886170a9e)) (q (w 0xfc4874037806e 0x1d7402280c886a3 0x168c16a83890582 0xe244a842d58602) (w 0xcb21bfc72b18a2 0x17341b1432d83ae 0xd8e30b8bb503ae 0xc21cbcbb5065a)))) (q (q (q (w 0x1641964031976a 0x6b44bd8177012e 0x2ed41b1813f0a9e 0x2322196c54f027e) (w 0x31bc35e844708f2 0x1d141c6831f090a 0x6b4339837f0446 0x16421bfc0970a9e)) (q (w 0x111c201c25504ba 0xdfc02280cb0192 0x5dc04b805905aa 0x4fc0d6867312f6) (w 0x23bc01b854f065a 0x243a064c01b020e 0xb564bd87030c82 0x38a173c2e70fd5))) (q (q (w 0xcb609d8135097e 0xdfe01e811914be 0x8c439382cb16e1 0x113c22c847f0aba) (w 0x16c034858b072e 0x33041b5822704c2 0x153c5da83011576 0xdfc16a809712f6)) (q (w 0x19fc3d9423183ae 0xd8c018814705ab 0x23ac2a781d70462 0x6c08388ef006e) (w 0x8cc37b40318192 0xc0455d836b1902 0x9941a84231867e 0x3c6288c80867f))))) (q (q (q (q (w 0xcfc118834286a3 0x153c01b897b06fe 0x8c63928544806f 0x6c06480370061) (w 0x1f9a018c8ef020e 0xa7a01bc17302e2 0xa6c0d040318062 0xcf2064c38b06d2)) (q (w 0x24434941078716 0x75c05f82f2867b 0xcfe0b280bf91d6 0x42e0eb810b05e5) (w 0x594477833f10d6 0xc421c855511d6 0xc8439242f3835a 0xce4013832c867f))) (q (q (w 0x18a2013c11914be 0x9c4bd84ff02e6 0xbcc47780bf0036 0x6b401884390aaa) (w 0xb2c0c78866804f 0x4644c0851f18da 0x5cc0b881b1121e 0x42c0eb813f09f2)) (q (w 0x1ecc112886b0122 0x155417988ef004e 0x23ac0d680310872 0x1fc0d1402783ae) (w 0x2fe1c983768063 0x4f2085c02b0269 0x11c06941738096 0xe4c2a18ad2831f)))) (q (q (q (w 0xbce1648c9c844b 0x16c2196c7250ca1 0x95c19c4363841e 0xdde289818484af) (w 0x252c3208877112e 0xfe21bfc54f03ae 0x1bac30083a504a2 0x1ccc35888a112fe)) (q (w 0x132c2ac86f9115a 0x143c443884d09b2 0x85a1cbc8770a22 0x1be42fe83a504a2) (w 0x2284234897f0dd6 0x6b44568a250d62 0x1fec443884d03ae 0x119e4ce888c888f))) (q (q (w 0x91439282ad159a 0xcac4b883370482 0x11a460888e88483 0xe94375860d1142) (w 0x40408681090482 0x18cc2df8053088e 0xdc41b7866d0cde 0x1fec443884d06da)) (q (w 0x1efc288850f02a6 0x14341cb803f0a2a 0x23ac0eb8877030a 0x75c5404053835a) (w 0x1145be8576821b 0x176461e83bd0466 0x224431986310bb6 0xdb4029866d0cde)))))) (q (q (q (q (q (w 0x1724091803f021a 0x61428688eb06fe 0x14e2a7887703ae 0xe44086c2f70651) (w 0xef461e80fb0c62 0x114401f825f0b42 0x11fc30785db0bb2 0x14c16082cb1122)) (q (w 0x21dc0c285150f7e 0xdfc2a785c90ce6 0x252c32081d711d6 0x14e01388ef003e) (w 0x9141b8836f12e1 0x75c5078907116a 0x18cc61e42418122 0x14d405f866d06ff))) (q (q (w 0xcf41b68375112e 0x147c04a81b1027e 0x1e2c44882410202 0x132422c846108be) (w 0x75c091868f007e 0x23ac42d80910656 0x19b42ed837e812b 0x193c1ba852f112e)) (q (w 0x906165889106da 0x15640d986ab0635 0xe8218dc6450996 0x1bac331865f062e) (w 0xc5e35688a10eca 0x53c4f28cbb1215 0x75c18d83170362 0x18cc08643178c8a)))) (q (q (q (w 0x176c61e80f90722 0x9041868317112e 0x183c30885bf0b42 0x97c22c845b08ba) (w 0x22443c5803f0992 0xb2c16182c9058a 0x216c04880950582 0x19cc42688870ff6)) (q (w 0x252c19581d70246 0x14c2aa864111d6 0x6c013801f11de 0x19cc4b24027835a) (w 0x14e013887e807f 0x14a04ac67315c9 0x9e01388610c82 0x31f2029c0770195))) (q (q (w 0x1d0a086c6730af2 0x19cc49741238ce6 0x7840f487708483 0x1cb418087d8861b) (w 0x86a18bc7cf0c8a 0x45c63d8ad91726 0x252c013897b062e 0x1744528431791de)) (q (w 0x2640dc431b8ce6 0x313c120433d822a 0xe5e1c387ea86ff 0xdfe37b800f06fd) (w 0x4f2223c5510aa6 0xe443f0445181f6 0x8f4605446b8726 0xd0c18089df082e))))) (q (q (q (q (w 0x45c63d82230716 0x45c63d4485929a 0x9c242838d129a 0x288a18bc8ef062e) (w 0xc5c4a5448582ae 0x12fe0238052862f 0x19cc2dc8299184d 0x187c66f86208993)) (q (w 0x138e4c0810c89c3 0x1504498814b0f7d 0x128407944f98a1a 0x26438180fb05de) (w 0x6e451187bf06aa 0x1cfc09f814b0d0e 0x19a42df83f51362 0xfc4133863109f2))) (q (q (w 0x1efa079c55310b6 0xdb41b9866d0a82 0x1e5455989aa86ab 0xd5443b80f3111a) (w 0x97c01f83bd0c62 0xd0c448878b022e 0x19cc2a9855111de 0xb2416582c10c82)) (q (w 0x2a1c38140f3929a 0x4fc0dc8a230132 0x21dc13383f11262 0x45c2a9885b0aa2) (w 0xbdc2e9844686ab 0x15e419b88a51456 0x144c1aa888d0636 0x22443c5811706ea)))) (q (q (q (w 0x23bc4a1834310ee 0x190433985530aa2 0x3cc16482cb0582 0x23ac18b8353003e) (w 0x9c4a6801b004e 0x1aec22c80ce81e7 0x24c03c848505c6 0x245c286839c80f3)) (q (w 0x55c1c986d3034e 0x22435d82b100f6 0x1e43c581e908c2 0x8cc17b8703065a) (w 0xcdc56c8a6b044e 0x154c42d85510672 0x16fc0974079822e 0x69c0f480570a1a))) (q (q (w 0xe4c3c582eb0372 0xcb4242807b02ae 0x29ac11982f70e06 0x216c19c833715b2) (w 0x1aec44881170aa6 0x154403c889108be 0x19042a9885b0686 0xd4c00f80f311de)) (q (w 0x15e00d88eb062e 0x9fc20784250129 0x22342bc824116e6 0x1efc3c5848506aa) (w 0x17e410a81e103d2 0x221c426855306a6 0x21dc2898375022e 0x299449840798aa2))))))) (q (q (q (q (q (q (w 0xd741f6840f084e 0x2b8c130827f0536 0x12142bc8241066e 0x1aec344878b111a) (w 0x1e4448845f1672 0x15c4a183750a26 0xd0c43b885b022e 0x19cc2a9855111de)) (q (w 0x1904322801b11d6 0x3cc18b8353003e 0x6e4708027129a 0x16fc1b286190cd5) (w 0xc7c2d785a904c2 0x95c09d40278aea 0x1e615185b880af 0x1eba04ac3b71619))) (q (q (w 0x99c52540f38396 0x8560e58678825f 0x95e4208641106d 0x32bc3c3401b8036) (w 0x223214dc82b0faa 0x1dc2175c82f04ce 0x33020e5c1cb03aa 0xc9431043178e4a)) (q (w 0x260c43b431b863a 0x20bc44688970f7e 0x20b4133888a865b 0x72c5a8877286ab) (w 0x9842df88d68397 0xe760e387b686bb 0x5da14dc29b10e5 0x1e620bbc36712a2)))) (q (q (q (w 0x1e42223c1d703a2 0xc5a242c1d703ce 0x1fba18bc011189e 0x13e6008800f0016) (w 0x146e32081050f45 0x284228fcc41066d 0x1a74561452188be 0x148c3df452f8d6a)) (q (w 0x32a443b4523912e 0x151646f88668a87 0x15660d8871317cd 0x2143c181530ef5) (w 0x1efa2bbc1b3035e 0x1fec443889700a2 0x223a028c82f109a 0x2eea2c5c83104ce))) (q (q (w 0x314a2d1c71d08c2 0x2f122d7c00f0016 0x51c41245b1960a 0x44c17a45c78f5a) (w 0x285445587b485eb 0x8cc12e858e8b93 0x174610685bc8b9b 0x6f22e9c8fb055d)) (q (w 0x2dea2fdc09302da 0x2a0a306c363047a 0xf544c74629823a 0x5a60b48afc87ab) (w 0xa9a31fc0a70381 0x179c51542a78552 0x19362f68b188c87 0x11aa083c161020d))))) (q (q (q (q (w 0x17ac62f446b871e 0x97e2f3825e8c9f 0xff2328c54d19cd 0x7ac65f43fd8bde) (w 0x18e62fb86388cbb 0x17ea335c1ed13b9 0x17b452245fb8aa2 0x3a60748c448cf3)) (q (w 0x2bca33fc5f50ea9 0x88c06b468f8ce6 0x1a4e29b87f481af 0x312a353c57f0e69) (w 0x17d460446ab8446 0x1aee0fb8b488d67 0x18aa35ec1f7182d 0x74c20c462b83a6))) (q (q (w 0x14be0e6852e8833 0x23da013c5a7004d 0x18c434945a78a9a 0x1b060f08a348d27) (w 0x83220fc393083d 0x1bda08dc11d0236 0xefc1f546ef853a 0x1bee2e0887a87d7)) (q (w 0x1832380c1051429 0x2fd441147239842 0x14e465a856c8e57 0x15b42738ab88a73) (w 0x1cb61518c3a89cf 0x3c008820b1751 0x1e8239acc4f0016 0x15ba3a1c86509be)))) (q (q (q (w 0x17d460f47458a52 0x136c41347478472 0x2fcc02544db9046 0x1e141ce87d28097) (w 0x17d415c41cb8396 0x17c42dc439d8472 0x146028887e8be3 0x8a23aac13f1885)) (q (w 0x1adc36b86c50002 0x16041784001840e 0xc3c12180010afa 0x4bc1ac82b3051e) (w 0x26ec368826711e2 0x54c35686b11266 0x4be3e287d48003 0x20ba103cbdf0571))) (q (q (w 0x4163424389b6 0x8ac5ff42b38122 0x15f61068c3a861f 0x121622384850f95) (w 0x2f020f2c1e50ef9 0x1e5a35bcb9f03d2 0x2bf2362c81f03ce 0x7c44a7476b83da)) (q (w 0x1dfe04f8a1c8ef3 0x2baa3c6c4051681 0xe341a847c582c6 0x9c41a847e186d2) (w 0x5645ae43518fc2 0x59c0ac86fe8fc3 0x1f9e46283a28fcb 0x114a3f6c6f311b1)))))) (q (q (q (q (q (w 0x1fbe04b84090bde 0x2be439386550fd9 0x18023f6c2cb0abe 0xb2c32986570e9a) (w 0x7960f287988caf 0x1d3607a81f70269 0x1fd620285ef15c5 0x1802079c0f30f95)) (q (w 0x68232ac3a50caa 0x75c3d247ff83ee 0x1ba2079c0f303c2 0xd62400c7e303ae) (w 0x7ac612480b88ce 0x208e0348aee9027 0x19d2169c34d05a5 0xb7c187434d8bd6))) (q (q (w 0x83c4d48bf0861f 0x2116108820d043a 0x2cfa078c0f11479 0xdcc1ac48498642) (w 0x215e238844c909f 0x3b607680ef0c49 0x21660f481e70edd 0x21c63ea8be70f99)) (q (w 0xc343d781df0ef9 0x17a423f876883bf 0x1b8c5368356861b 0x1da61778cec8dc7) (w 0x8dc05685f70e95 0x18fe0b6863e815b 0x1b3646c82cb0d99 0x11be237869302f5)))) (q (q (q (w 0x104243cc1dd0edd 0x1dc2208c3bb093e 0x1e3a444c1d903c6 0x86c2be487990f2) (w 0x17042d6457d8422 0x22564e484109117 0x23aa451c16b12ed 0x222443c48a992d6)) (q (w 0x1e5c0ec87ac90f3 0xd161a288109113 0x2492206c4270819 0x1dc245bc3f104ce) (w 0x13c23b8c1d30392 0x22ac38988bd82a6 0x21ec0eb883c8e27 0x23060f48786917f))) (q (q (w 0x1ed23eac8bf0fa9 0x1f2a3cec79d03b2 0x22fe3d78799038a 0x1e82461c1cf0f1d) (w 0x248a462c83d03ce 0x632469cb2703de 0x21ea46ac78304ce 0x168c2ae48c19182)) (q (w 0x1e122d1c4610112 0x216642c879f03c6 0xf0246bc1e70fe1 0x23aa1e0c88d08ce) (w 0x24dc5f348db928a 0x72446148df938a 0x1bee37d887c9187 0x21d2473c5c107e9))))) (q (q (q (q (w 0x282243ac85308be 0x7f42b848f587e2 0x231443d48f78912 0x23e6032896a918b) (w 0x1f4a32bc6570fd9 0x3cc41d87b70392 0x8e417082bc81e7 0x1f3422f87d68fdb)) (q (w 0x21640f2883a91f7 0x2166332862283cb 0x20fa481cc9506ad 0x25a447548dd91ba) (w 0x242e33f88ea9213 0x230c3c881d90f49 0x249c65048bf917e 0xc16182874e9187))) (q (q (w 0x2b74032815d0419 0x574108474f98ce 0x1bec440490d82c2 0x230e46189c48df7) (w 0x15c248dc2770419 0x1dca48ec48903ea 0x1f6a491c7a503ba 0x9a493c87f03ae)) (q (w 0x319a013c71d0eda 0x248a494cadd00ca 0x1443ed47718ee2 0x248e1f885ac80a3) (w 0x19d2495c2bb11d5 0x123c3d6492f8a9a 0x123e41288211056 0x24c624086051149)))) (q (q (q (w 0x24de0d788ab192d 0x19824a3c0870365 0x1dc0d149518706 0x21c16b890692a7) (w 0x25662fa88ea92ab 0xe8c65082c11215 0x2596217866e92c7 0x16660a2859916d1)) (q (w 0x1fe24b4c09708a9 0x14442ae49798a9e 0xa940d4497b88b6 0x260e0a281b092fb) (w 0x6ca4c2c16518c5 0x265e042898f99d6 0x266e003800d023d 0xab2290c5210dbd))) (q (q (w 0x914145499f848a 0xabc06d80550046 0x1b540d981b10562 0x6ea02ac3130d6a) (w 0x1a9a145c15903da 0x267c35f46a784a2 0xe9402a83a28d7f 0x3640d740558de6)) (q (w 0x2c7206cc1030252 0x25c029410382d6 0x4c455581a280a7 0x3460e4131825a) (w 0x184c03e85e0933f 0x2c9c1f383e501a6 0x194446985e50a7e 0x15ca1f2ca53091a)))))))) (q (q (q (q (q (q (q (w 0x184e0fe85e59416 0x227a469c3831941 0x5bc283489f859a 0x18e4054820e934f) (w 0xbfc073836a841f 0x18e60e6879885ff 0x9dc5d989b7001d 0xeec2d083f68f33)) (q (w 0x26a61bc8ad087ef 0x103a4d5c3f11119 0x2c5b34427884e 0x2a403549b1801e) (w 0x26de2038a171046 0x15ba1a2c6c90689 0x1bb2364c1f5166a 0x7ec2b649b9839e))) (q (q (w 0x247467449bd8a7e 0x7bc2b6491d83ea 0xb3c34049bf8a7e 0xd460b58350859f) (w 0x17262e489371049 0x24de2f582db172d 0x1a3a48ec54d1239 0xf5c2c649c38456)) (q (w 0x152c14f458d948e 0x14dc3328a42938b 0x15e42a4854b1566 0x48c603858e93a7) (w 0x27d2091c673183e 0x1434278458f839e 0x20141b3866f027e 0x1bcc4b149d5871a)))) (q (q (q (w 0xfc40e484f50e32 0x224c44787c11086 0xdb41c6838b0fba 0xc04639826493bb) (w 0x27545fe84f484cb 0x21924eacba7027e 0x1c5439d8c3f119a 0x27741b2826113aa)) (q (w 0x2e9c09f89c50a9a 0x6ba38ac5750602 0x1bac450873b89a2 0x1f0442181c912c6) (w 0x110a3e0c36d0716 0x1ad438581b5099e 0x203439f873d0122 0xd94130826b187e))) (q (q (w 0xfc45d3813f0f82 0x1f74449886d111e 0x9ae2ba89c50a9a 0x1c54135875d04c9) (w 0x9ae1808ba70a92 0x3302221c5490a85 0x2e9c221826b01da 0x196c1a185490602)) (q (w 0x188a135c21f0446 0x1e218ec325063a 0x23aa03cc67304de 0x331c3e744cf96ca) (w 0x219238ac1c903ba 0xfb41f8897f0dce 0x74c0d88a690d62 0x1b9e2318837003e))))) (q (q (q (q (w 0x13b421c84211785 0x108640a801f02d6 0xe8c05b818709e5 0x1c1c379869d12be) (w 0x21941f8843f0e1a 0x219c231813f0842 0x5643d988371966 0x12741ea4187803e)) (q (w 0x2e0403780710a2e 0x2dc05c84f309ea 0x1c1434e895f0e92 0xfc421f870d0e0e) (w 0x277c468886910ca 0x2ac0c38b79046e 0x5ac3d9890f002a 0x218c659815902ce))) (q (q (w 0x20dc00f88470fd2 0x564338463027e 0x219c00a86e70f9d 0xabc4758b37027e) (w 0x93c33d86c304d2 0x2e41b683130526 0x1a741d183a5016e 0x1fa443186f30daa)) (q (w 0x118c2fc8353106e 0xfc443283f3003e 0x1d446985ca802b 0x85c35c86950e82) (w 0x1be14a83a50626 0x1c6157826118c9 0x1a6c128806f016d 0x22ec37583a3074a)))) (q (q (q (w 0x255c40380710da6 0x1d4c5c085ff0b7e 0x20dc3f48863002a 0xfbc1f6801f08c6) (w 0x561f8886507e6 0x40c13e864d0611 0x204c0dd8115121e 0x5642a689f10fc2)) (q (w 0x1f3c3d9879b10c2 0x74c0ee81e303d2 0xfc443280150386 0x5600f883707da) (w 0x17fc2df88030c2d 0x249438282610e92 0x3162037c463087e 0x1f843e74071880a))) (q (q (w 0x342081c1c318ee 0xbe204dc09b007a 0x10ec04d890f013a 0x1143a6418785c2) (w 0x24dc606890f0dee 0x17ac21d8b95030e 0x70c170809b013a 0x25d44f8820c830f)) (q (w 0x1c5443087cf18c2 0x61c3d981e10392 0xb8404d85eb106e 0xd840de409b8386) (w 0x21843e78c610a9a 0x70c0f081c90e2a 0x10d413c85e0830f 0x11412c80d31742)))))) (q (q (q (q (q (w 0x1ecc1c3838f0fd6 0x26c1518837030e 0xb84308860f0386 0x2c5c0dc409b8bd6) (w 0x27c4ba865d057a 0x1ecc3e781590c9e 0x218441b81e103ae 0x70c00f809b091a)) (q (w 0x1f3a04dc2e10bd6 0x73c43087b3177a 0x1e6c41b81e703b2 0xa3204dc01f0136) (w 0x12342a6865107ca 0x73c43087b30f9e 0x20dc0e181e703b2 0x85e2a686bc830f))) (q (q (w 0x2e643358779121d 0x243a10bc2170036 0x15344f88b991146 0x7840e488610f9e) (w 0x1faa11bc837003e 0x33c02280611666 0x184a127c07701a6 0x34421a8047164e)) (q (w 0x165c12740d1819e 0x152c10b809d016a 0x282a134c01b01a2 0xac069813b086a) (w 0x183c0688269007a 0x31dc339801b091a 0x8dc3d982170f9e 0x26c0e181870f36)))) (q (q (q (w 0x4da068c837003e 0x2f401581ab0ac2 0x282c60740bd807a 0x2f4065818780fe) (w 0x2f607c8387007a 0x2740d080c1030d 0x73c3cd80f9017a 0x20dc0e1854d0f9e)) (q (w 0x7c0688311070e 0xe1c41b8103091a 0x2f600f80d10622 0x75c3cd82170f9d) (w 0x26c05e886103ce 0x1e6a04dc837003e 0x1ecc05ec1d9046e 0x20da04dc8370136))) (q (q (w 0x2de447740bd817a 0x7c2a689770516 0x4da060c0bd0f66 0x2ee60681a10176) (w 0xe1c3f580450279 0x1ecc00f81c30176 0xc450540bb817a 0x2ec05a40d18ac2)) (q (w 0x1e6c48780f50192 0x2f43d981c3039e 0x2d600f88370f9e 0x63a018c53d0061) (w 0xe1c5938563196e 0x4da05dc1a10346 0x2c9c0cf8047181a 0x184c061813c8207))))) (q (q (q (q (w 0x7c05d81030187 0x3d40188c7701a2 0x1f3c0e7879b121e 0x2f43d988370182) (w 0xc406140bb8386 0x3a409b403181ea 0xc4593819f008e 0x243c07a80d1003e)) (q (w 0x2f43d981cf0f36 0x3043e78c770386 0x158c6524031906e 0x2d405d80310346) (w 0x243c07a80c901a2 0x2f43d9801f0386 0x1e6c63b854b0136 0x20dc06087cf039e))) (q (q (w 0x2c9c023813c8063 0x1e6c0e180d10346 0x2f43d98077039e 0x20dc06087cf18ee) (w 0x4c419c88ee816b 0x1841b4819d0ae6 0x93c12a825b0196 0x3ec07c8b350fd6)) (q (w 0xc403b8107016a 0x2f43d9801f0386 0x3043e781cf0f36 0x2c242c84031906e) (w 0x19cc04d8573016b 0x34c016802f18ee 0x3ec59a803d0196 0x3043e781cf0f36)))) (q (q (q (w 0x70c05e87b3106e 0x28a409d40bb8062 0x70c065802b0176 0x3ec59a8031007a) (w 0x3043e781cf0f36 0x2ee05e87b3106e 0x2ec03f819b0c25 0x2f43d980fb166a)) (q (w 0x3043e781cf0f36 0x34409e40bb906e 0x1e6c018803d0176 0x3043e78c77039e) (w 0x2f43d988370386 0x70c2b3813c8063 0x73c3cd803d18ee 0x27441b81590f9e))) (q (q (w 0x7c05e87b30062 0x1fc08580ca8177 0xf40e180bb0c26 0x5643e781cf0f36) (w 0x1ecc018809d106e 0x32a05dc01f017a 0x158c0cb81370056 0x31dc0e180bb1452)) (q (w 0x1f3c0e7879b007a 0xc404e883702b2 0x2ee00f80bd0f66 0x15cc017802d0169) (w 0x65459a80cb01a6 0xf405d80fb0322 0x31dc0e786730f36 0xc404e81590f9e))))))) (q (q (q (q (q (q (w 0x20dc00f809b0386 0x1e62018c0bd0f66 0x4544878c0d070e 0x27c33981b90cba) (w 0x1f3c10b81591222 0x21840f381d70f36 0x20dc05e87b30062 0x20da018c1c3003e)) (q (w 0xc43c0886103d2 0x6ec0ac801e807b 0x20da04dc1c3022a 0x26c05ac7cf03a6) (w 0x2d204dc0310f02 0xc43c0809b0a9a 0x77441b409b807a 0xc43c0809b0f66))) (q (q (w 0x1e6c0f188368137 0x26e01887810136 0x2d66028b2709cd 0x1534514812d13d9) (w 0x21b41b686888177 0x1bc4df87e110ca 0x1434295885f002a 0x219c23180bb0ada)) (q (w 0x201c42882c9016a 0x6ec4878083014e 0x15344a78b451966 0x1e6c3d987cf013a) (w 0x20dc0f181dd03a6 0x1e0401e809b003e 0x4d200ac1c30062 0x156a018c0410232)))) (q (q (q (w 0xe2c1cb403d8a26 0x1be2d08be28083 0xba204dc4c301fd 0xf1a04ec2210446) (w 0x13fc252402f805e 0xd9c312876101de 0x2cba053c2fb0636 0x6a05dc9c50a9a)) (q (w 0xfec5a740bd8a9a 0x306239845308aa 0x23da061c46d0ab9 0x52449f80c989d2) (w 0x3be28a84f281a3 0xba05ac1f90169 0x1acc4b382bd13fa 0x89c4fe40ff9722))) (q (q (w 0x157439386d50562 0x135c26c86fc8207 0x42e26e855e820f 0x2642077c14b01dd) (w 0x93400b828f0632 0x4ac1d280d90252 0x15e412040178366 0x140c5f0850481b3)) (q (w 0x4c60e48728822b 0x2aea00bc0170741 0x15e41a141878472 0x21040e487be831f) (w 0x540cac6410323 0x66e223883a832f 0x334a0cec2cb0559 0x1d644c5419f880a))))) (q (q (q (q (w 0x6a20b8c00d02e2 0x7bc1ef41a18972 0x14fc0fc856e842f 0x4e41f389cc846f) (w 0xe3c3fe4135826a 0x141c4cc850a849f 0xb5c4538a5c84b7 0x9f60e9895484d3)) (q (w 0x66a145c2db0e49 0x12143cf87d3039e 0xa3613b896a8337 0x254a147c01b023d) (w 0x70c0798b8302c2 0x1964619887c81e7 0x9e613c85f08527 0x22840a3873b1519))) (q (q (w 0x19428f42ad925a 0xb8656e8c670602 0x190437582ad0fb5 0xb0c258859c85d3) (w 0x23ac0c589511646 0xab433f86a50ec6 0x207444387fb028e 0x190432286490fb6)) (q (w 0xe8c12582c10a32 0xba44208a050706 0x40d842ad8c82 0x31ac3a742e982a6) (w 0x19043df838b05f3 0x110217dc343055a 0xf34353430988c6 0xbec40e43118bfa)))) (q (q (q (w 0x330217dc6410c92 0xc6618089f701e2 0x1efa0c3c1870685 0x2aec11986f7070e) (w 0xc04036864113c2 0x24343df406d8686 0x63c0368abb047a 0xc641a18641030e)) (q (w 0x13b417d88ed0686 0x2dd45d7406d855a 0x8e42fa8ba9000e 0x1904036882e85f7) (w 0xd86401888c80db 0xd9e22b842508a9 0x1dec3e48c990265 0xf3632087a2872f))) (q (q (w 0xf5601a803313bd 0xf9617f829901d1 0xfce63380e90419 0x3ac1f285b513ed) (w 0xbfe4f5800d05fe 0xd6c4298c6b006d 0x1f340e481af0d5a 0xdb441a87b110ba)) (q (w 0xc041c58417027e 0x4042f98223071a 0x5bc08e8150806f 0xe2c20b803702d6) (w 0xbfc1808223071a 0xc946158020806f 0x17cc6248c8e82a3 0x19d44f58151006e)))))) (q (q (q (q (q (w 0x31ac1f940378602 0xde4f580371252 0x215a0a8c3791771 0x154414743258bd2) (w 0x188a1adcc430a0e 0x2ba1bcc631093e 0x30dc00d40af92d2 0xe3c55843e58a92)) (q (w 0x1f2c0e3877c87f7 0x1c6a210c7710f5e 0x15440b444258bf6 0xc3e2f5830e82d3) (w 0x1f92186c54f0619 0x15444d3443b82d6 0x111e1398b848883 0x1c0222ac3bb0d25))) (q (q (w 0x17dc59e41c5838a 0x12762a7863e890b 0x1d12258c1550ed5 0x153410b44c38a92) (w 0x135e2f985aa842f 0x2d0a1f9c92907e5 0x17dc4db44e78bea 0x9e65ea827889d3)) (q (w 0x1b22147c54b051d 0x7242cc44ff8a9a 0x67e2f7819e8a0b 0x2ba28bc05f11f1) (w 0x180c49840af800e 0x14f60b587988a3f 0xa3a274c54f09d1 0x11ec28f428f8aa6)))) (q (q (q (w 0x14f6052853c8a3f 0x21416488a70361 0x166616489968b2f 0x16761c68389189d) (w 0x15aa2d5c54917c9 0x114a237c9c108de 0x20e22dac89d15ee 0x172e439885311aa)) (q (w 0x1c922f0c6c5104d 0x168427345eb9092 0x2fc22f8cbd706fe 0x9e45d880d91946) (w 0x17c41bf874704de 0x1d6c27842798af2 0x17c62f188a489e3 0x19cc12086e506d1))) (q (q (w 0x5e402c81aa86d3 0xd3c417405982fe 0x97456041798f2e 0x105421b44e789ce) (w 0xe34402866e882b 0x214c0a988208bef 0x9bc06c45fd8f9a 0x10d421585b68c07)) (q (w 0x171c0d8442b8ce6 0x17c0bf45c79926 0x1d2c13682be82ff 0x249c42046178ce6) (w 0x16a4581843e8c7f 0x1f5c16b8772887f 0xb74339822c8c9f 0x183c12e860a845b))))) (q (q (q (q (w 0x4044f5460b8ce6 0x19cc3598cc28ca3 0x18cc44b4659843e 0x1eb41c188308cbb) (w 0x18cc5f5468992de 0x1a5611d874a8d27 0xa2a02cc0590349 0x83c15f428b85be)) (q (w 0x1ace0f68628841f 0x83a35cc3751635 0x8e40898b5f04f6 0x16f2107cb65186e) (w 0x15ca361c5b70dde 0x15c62b886731522 0xa2362c4070f89 0xa606780cd03ee))) (q (q (w 0x1edc41d81dd0f09 0x1a2440f41df83be 0x157c22e8cba8d93 0xdcc48146e78ab6) (w 0xa0c63347018f4a 0xe3c17c42839252 0x1c1e16f89c285f3 0x294c03f854b0829)) (q (w 0xf7c4e744158906 0xfaa241c53f137a 0x2e418485950072 0x25fc34c87091972) (w 0x16ea01cc2d708c6 0xfb43ec826110b2 0x126c438835905de 0xdcc38084f3092e)))) (q (q (q (w 0x1f243e58b0b0296 0x24b436e850d0f4a 0xfae2a6894c8613 0xd0a24dc0e902ed) (w 0x3dc25284f38c46 0x4f406f832701c6 0x159429b853f0a92 0x1bac5b440df8ac2)) (q (w 0x1f2c3d287c90612 0xe4568882c8613 0x297404386b1091e 0x51c64a87ac891f) (w 0x11c247877a8b2b 0x207c49f814707d2 0x152c3d688210f92 0x14dc29f850d0a92))) (q (q (w 0x110c2a685610ac6 0xd24167448f81be 0x1ca428286fd05a6 0x1ef444287f71122) (w 0xb0428287ba859f 0xfbc16786111202 0x1bac1d58499149a 0x1564278895f0072)) (q (w 0x21c35686b11142 0x19cc14383c914ba 0x32542b085630a1a 0xfa429f854d0886) (w 0xe64e280df008e 0xc24160804b0c9d 0x11c02180390ee6 0x152c2a686730092))))))))) (q (q (q (q (q (q (q (q (w 0x7c06f84430a7e 0x7c472893f091e 0x1084023893e8073 0x86c11840478a7e) (w 0x25cc182404b843a 0x1bbc139813518de 0xe340748c8b1696 0x12c2b2853b0462)) (q (w 0xe449f80490086 0x152429f80df008e 0x3a409c421b8a9a 0x12c10d838901ee) (w 0x15842b2853f0a92 0x1242a680470072 0x12e06f893f0086 0x38c62881210269))) (q (q (w 0x38e111838902ee 0x319c3558ac704d5 0xe3404d81350242 0x34071823104e2) (w 0x14dc29d85650086 0x24fc29f80490a92 0x153406f80470072 0x165441240398096)) (q (w 0x24a413240439922 0xc5c1c688ef01ae 0x119a023c3430a92 0x1265bf85d30c82) (w 0x146c4a589f91119 0x271400f86410a86 0xe445f850d0097 0x152429f83eb008e)))) (q (q (q (w 0x15e42b840478a9a 0x158c2a580470bae 0xd0c18b85610aca 0x152402540478a92) (w 0xfac01c88bf0a1a 0x277a01cc54d0a7e 0x329c11984a501d6 0xe429b854911de)) (q (w 0xcea025c343008e 0xc04141849b0456 0xe4025866711de 0x87c29f85490a9a) (w 0xd0a01cc343008e 0xca201cc03913a6 0x18cc31184a501ca 0x11c17b88ee808f))) (q (q (w 0x11e29b85490072 0xc7425280f111dd 0xe429b8549008e 0x3541b140398686) (w 0x266c17786d714be 0x1b8c1d189030512 0x21dc3df8373075a 0x1a141a28179110e)) (q (w 0x228437586ad1266 0x22fc021801f13ea 0xd3c1a583470682 0x20ba023c54d0a92) (w 0x11c32087bf0262 0x7c4fa88a10dd6 0x153445f85490086 0x7c472801f0c8a))))) (q (q (q (q (w 0x11c1e6801e808f 0xa641518802808f 0x15e418d404b872a 0x2232025c3430096) (w 0x1904324819105d2 0x26e00f85431296 0x8e447740d58122 0xa6406a88eb0572)) (q (w 0x1854339839513a2 0x12c1a18549138a 0x129417a88ee81ab 0x152402380d5063a) (w 0x12e025834308aa 0x19cc04180911255 0x35e59a861281ab 0xdcc4b140df8842))) (q (q (w 0x23942a288ef01c7 0x1bac16a801f1296 0x6542a485c71142 0xb7406740e9803e) (w 0x10bc21a828703fa 0x271404888eb010e 0x12c33780e90106 0xa1a067c0470072)) (q (w 0x271404380cf01ae 0x12c336863101d2 0x33e02383430072 0xc5c37782a101a9) (w 0x18cc07480cf01ab 0x2714025866f0cda 0x12e1a180390a92 0x122067c2df02a1)))) (q (q (q (w 0x23ac0a880d70582 0x176431880df019e 0xe54337866d0b9e 0x152c3398221043e) (w 0x1524021801f0072 0x12c1a180470a9a 0x33e24686128093 0x23ba04dcb7f0135)) (q (w 0x33c04d88eb186e 0x173c2ec85db0bd6 0x15342a480390a96 0x12c1a18615008e) (w 0x274466640478092 0x11c33789b314aa 0xe433983430096 0x48a023c54d129a))) (q (q (w 0x19cc2bc8c27045e 0x19b419381a48093 0x1bd405f84f90722 0x23ac3c1808303f6) (w 0x73c4dc89470366 0x17f40a988171072 0x15242a58673027e 0x11c2a6801f0072)) (q (w 0x69463988108097 0xe44336832700b2 0x23aa04dc5eb1736 0x20445c4877d0dea) (w 0x35456540df8106 0x70c41a80df0136 0x163c4fa81b5150a 0x152c33981050096)))))) (q (q (q (q (q (w 0x1a4c2a6801f0a92 0xfac01c80470686 0x22344ce89228097 0x26e2df8acd1956) (w 0x16a4233857509cd 0x223414283f10b5a 0x8cc55287771336 0xa7c2a1809b062e)) (q (w 0x19bc33685bf11de 0x26e00f86410d26 0x54c1198aff06ad 0xe4c18b88ef0a86) (w 0x24cc4dd809b06da 0x15342a5804b0d5a 0xd0c02383eb0d26 0x19043d185490072))) (q (q (w 0x29544d4404b803e 0x1924025409b8b9e 0x42025c94b003e 0xa940408137008a) (w 0x6940d5800d01ce 0x26bc1dd80fb00b2 0x1fc06b40118c76 0x7e401c81ab1806)) (q (w 0x2532040c0470096 0xac43698685036a 0x4ec2c88101044e 0x2dfc15383e107c6) (w 0x35c475857307ae 0x4fc53f8a0b077a 0xa9414e81a701c2 0x19cc2ee82250542)))) (q (q (q (w 0x12c0fc854d0a96 0x19b4318866f008e 0x2a9447740d58072 0x177c2178573025a) (w 0x276c2f240df83f2 0x18c433780df0bb2 0x12c0fc8c030cda 0x2d8206fc0470072)) (q (w 0x152c06f857909c6 0x7e460180f51796 0x19b431880470096 0x4406a83170072) (w 0x12c0fc866f0cda 0xe42a68549008e 0x69c070817e81bf 0x35c21784350196))) (q (q (w 0x35418b80df008a 0x19bc33680110c62 0x7e42a680390a92 0x1642008c0470096) (w 0x34c12e8255005e 0xedc21784350196 0xbc06785de805f 0x7e401c854b0ce6)) (q (w 0x12c02280470726 0x32c0318436805f 0x35c59a807f082a 0xe42a4802f14aa) (w 0x12c022804703f2 0xfdc2ea8048805f 0x282c22840498a96 0x114017804901ae))))) (q (q (q (q (w 0xe4c02581f90072 0x2a94407402f808e 0x207c13e8101021e 0x404552868c808b) (w 0x9a2024c83904fa 0x1240a988e503a6 0x1514143801f008a 0x15342a489c5129a)) (q (w 0x182c2ec8a0a808b 0x12c0fc80390ae6 0x74c14d4049808e 0x1a143858bbf107a) (w 0xbc43ca407f810e 0x7c39e894b0c82 0x74c2e540cb8b7e 0x32c03f88251072))) (q (q (w 0x16342ba80ff11d6 0x181430484590bf2 0x26c4a6829f050e 0x1244ed848114aa) (w 0x19cc18b802f008a 0xdb42a685490a96 0xd0c02380110726 0x19b431b80808023)) (q (w 0xe4111839101f2 0x4600880470096 0x17ac37b846b06c9 0x23ba017c3530462) (w 0xe2401783431892 0x153400885490072 0x1161ea83c6805f 0x11e1b2861906d1)))) (q (q (q (w 0xbc47782f905c1 0x442a4854d0686 0x1261808342805f 0xe4008802f0bee) (w 0xbe51f801191de 0x24a417f8c6b0419 0xe341a1867518ce 0x137c3c840398022)) (q (w 0xd3c3d7404b8fb6 0x2060808b6480ff 0x1efc4178145035e 0x207451d801e8137) (w 0x1efc41781450136 0x6c0e287a28137 0x24442d854b10d6 0x20bc4c1809b11d6))) (q (q (w 0x34443f409b8f7e 0x7740f087a30f16 0x7a43c540cb83b2 0x7b43c540cf90fe) (w 0x1e3a06ac7bf01a7 0x194c124407f80fe 0xf4c467860081af 0x15e407640df87a2)) (q (w 0x8f4634859281c3 0x17b4372870311de 0x39e1a180e10af2 0x6ba074c1d30b2d) (w 0x51445086dd1342 0x1ca078c8ef1296 0x6240c586910846 0x22c08483150cee))))))) (q (q (q (q (q (q (w 0x6c40d78971011a 0x1ce3fd884d0b1e 0x16fc3ca865f112d 0x2341308360811b) (w 0xbbc2bc86210c4e 0xd641ab826708ce 0xb0c03986ad1266 0xe8c1d08ca1058a)) (q (w 0x3c437586a50ec6 0xcac1a1814501d2 0x23ac43588ef1082 0x24644b140739296) (w 0x3a62a08ce0811b 0x11ba078c1d90f6d 0x17b45d540f58022 0x32606489c881ef))) (q (q (w 0x3fe2db835d0b79 0x43e3be80b50c71 0x73c0e980b50edd 0x2b5c1de410f821e) (w 0x327c50f41239676 0x22ca096c15b0aa2 0x21402a41318be6 0x31ac18f41358592)) (q (w 0x3dc1a141398262 0x4e411e83c501ef 0x1e8c0e787da8273 0x5de015873682a3) (w 0x2be2056c0070159 0x153c509417f8596 0x208c2dd41898bde 0x1bfa0c8c5ef0812)))) (q (q (q (w 0x3420cac7e30392 0x8ec4e340d18022 0x246460941a596ea 0x1cb42dc41ab91b2) (w 0x15bc664856c836b 0x77619588ee8393 0x1c0a0f4c3c1105d 0x2cb20f6c15702aa)) (q (w 0x86e606853d04ee 0x191a111c4dd09dd 0x7cc612422583ea 0x92617b8cc08463) (w 0x15e407086e502f9 0xadc0528b7a82fb 0x1f6c0ee881d12d6 0x7741ce881c84bb))) (q (q (w 0x976233826104ba 0x120c29c807d0ce1 0x442b78a53166a 0x14345407d8a7e) (w 0x67e0cf87f4800b 0x482134c4c512f9 0x135c0068bff0472 0x7360e689468243)) (q (w 0x30dc33f82f70515 0x9c62948c4284d7 0x23fa000c00115d9 0xbbc61b42778bda) (w 0xa2629f856c850b 0xa2e2bc8aa7153d 0xa6e0ab81550419 0x2522150c3cd0f35))))) (q (q (q (q (w 0x216a151c50f0a22 0x260a152c78b010e 0x2140a281c71402 0xade3128342838f) (w 0xd0a15cc65d0685 0x54442042cf912a 0xb7e0cb894c85a7 0x214c3d882ad10a1)) (q (w 0x1fb43c042e190ba 0x244043886711d6 0x21942ac88df0106 0xab41c1851911de) (w 0x443398943028e 0x4417082570a86 0xb5416f854b0a92 0x1f4415687dc828f))) (q (q (w 0x51c156c7a50f9e 0x51e008854905be 0x442a482df0559 0x19fc03982d4855b) (w 0x228437583a30582 0x7c16f86410136 0xc6400882570d12 0xab42a481470af2)) (q (w 0x22943038b8e80e7 0xeec13d89a51192 0xbf4521821d0772 0x15e433982790642) (w 0x87613b8587045e 0x15e433980950be1 0x111c2d08316812b 0x23ba053c579014e)))) (q (q (q (w 0xb644d8407380e6 0x1ca13cc67305ba 0x11c13dc54d0716 0x11e2a4854b04e6) (w 0x7360e6808712c1 0x1dba139c6730e69 0x1e420e7c773039e 0x73e0e781e303a6)) (q (w 0xab62bc851f0cf1 0x165c1778c3711d5 0xb861ba808713f6 0x239417081530a85) (w 0x74c47242e1803e 0xcea170c01f05c2 0x15e02b81370eae 0xfac4a182e1050d))) (q (q (w 0x152c14f85490022 0x278209bc8ef1296 0x44c108890d13b2 0x276c07d80570232) (w 0x15a42b38563090e 0xc64180854d00e6 0x15e47781370a92 0x44c4eb8bcb194d)) (q (w 0x3ee00889eb15ba 0x2fec07d816104c9 0x152c2a6807300ae 0xd0c47781370a92) (w 0x219432881cc80af 0xc6403685790f36 0xa1c1a983431286 0x271412b81cf026e)))))) (q (q (q (q (q (w 0x1524008845911de 0x15242a180570a9a 0x23ba02bc54d129a 0xf1a07dc01f0632) (w 0x1634464858718d2 0x12342a5867311de 0xd5a089c0570912 0x44a09bc15306ea)) (q (w 0x2ec4844161831e 0x1704624843f17ee 0x219c432804507e2 0x122400f88ef10be) (w 0x15c24689c50aea 0xc7c2a5854908b2 0x313a05dc11302c2 0x8f43a7827b070e))) (q (q (w 0x1cc6248bf70b22 0x152c2a68673008a 0xc7c02b8489091a 0x133421e40458226) (w 0x54c385871709ea 0x23d41f8894b0e7a 0x15d44778045119a 0x58422c89c507d6)) (q (w 0x15242a180bb0226 0x250c02b848d0a8a 0x18d44ff40458022 0x200c1a14057953a) (w 0x44e17b83428177 0xd0a0b0c2fd0685 0x18641a141cd8c3e 0xb8630e834284f7)))) (q (q (q (w 0xd0a174c6310685 0x12841a142f1893e 0xbde30a84a685eb 0xd0a17cc4a30685) (w 0x27bc1a142fd8606 0xc0e51383428603 0xd0a182c9df0685 0x2a741a1430988aa)) (q (w 0xc6e45c8342862b 0xd0a18fca6b0685 0x1d841a143278ebe 0xcee29683428653) (w 0xd0a1a0caa10685 0x2c341a143459486 0xd5e25e83428693 0xd0a0afc15f0685))) (q (q (w 0x2d541a1435d94fa 0xd9633c834286c3 0xd0a1b4c4010685 0x2aec1a1438398d6) (w 0xe3662483428713 0xd0a1cacca70685 0x2a8c1a1439d920a 0xeb666083428757)) (q (w 0xd0a1e0ca670685 0x18541a143d38c9a 0xfa6270834287ab 0xd0a086c10d0685) (w 0x21141a143818702 0x3b6076834287df 0xd0a1fbc4110685 0x1d3c1a144019252))))) (q (q (q (q (w 0x10564f083428823 0xd0a18bc3170685 0x3641a1426584ca 0x108e56e834281b3) (w 0xd0a18ec31d0685 0x3d41a14037806e 0x10d64f5834281eb 0xd0a1f9c3f30685)) (q (w 0xde41a142ff85fe 0x10de301834286f3 0xd0a21ec6930685 0x3a41a142838506) (w 0x926124834281d3 0xd0a070c0e10685 0x5f41a141238246 0xc6618c834282fb))) (q (q (w 0xd0a135c26b0685 0xa2c1a1427784ee 0x87610e83428517 0xd0a04ac0950685) (w 0x1cc1a140a7814e 0x11e023834280e7 0xd0a156c2ad0685 0x15c1a140fb81f6)) (q (w 0x326064814880af 0x3a1a1c8dd1059 0x271a21fc2dd05b2 0x176460a44438bea) (w 0x1efa223c66f0cda 0x17fa228c87f19a2 0x79c15043118622 0x11ae22f895c88ab)))) (q (q (q (w 0xc8e1de84310645 0x17d416e809f0579 0x13745084431845e 0x1140a4446f8dda) (w 0x7ec5f741498c26 0xe3c4b282368903 0x32c3df44838022 0x33c42040cb9082)) (q (w 0x1eb40f08826819f 0x2a6454b4487903e 0x1efc0a588768913 0x123e320863e8297) (w 0x2db224cc6410029 0x79c07843d987b2 0x3c40ed883a81e3 0xb418240f18542))) (q (q (w 0x1052016c9150056 0x1f8c0308915174a 0x39415b402d805a 0xcec24483bc81cb) (w 0x76e0c78aa70b9e 0x29405586b70fe1 0xade04f8a208157 0x18b219dc21310fd)) (q (w 0xfc443b449b8bea 0x1a244e58842893f 0x8262a482088943 0x2e0c04b88010fe1) (w 0x129e21c80368947 0x12f604b8473089d 0x15dc262c1530f85 0x22aa26bc7830ef6)))))))) (q (q (q (q (q (q (q (w 0x1a44b544c5898a 0x20e4262881e89bb 0x27f417883bc89c3 0x17cc2a7817706ce) (w 0x157c47041778056 0x152c22c871d09ca 0x22ac22b844f1142 0x3dc2a1894b0826)) (q (w 0x4640bb84a50776 0x164c10881390056 0x253407581010be6 0x824259402b961e) (w 0x73c2a5848108fa 0x5de075819b117e 0x6543f886bb0025 0x75c0e981770232))) (q (q (w 0x253407582570056 0x153c29581c88057 0x113c23c8ada8233 0x58c08c84a31706) (w 0x1c2a78407032e 0x19c5e341198386 0x128c5c180770346 0x5de16f81c3000e)) (q (w 0x65602e80670345 0x5de0e1856d02ed 0x26d44cf841b001d 0x113c03b80590346) (w 0x128c5c180f30dea 0x5dc339854b0036 0x129425c82df032a 0x70c08c84b3096a)))) (q (q (q (w 0x31409e40f3800e 0x266c00d86730242 0xc3c0b940c58a96 0x12cc00380c5092a) (w 0x3ac25284b90772 0xac2a5899b0036 0x4661358494818b 0x31408c80c70cfd)) (q (w 0x2a407584a5089e 0xac2a5899b0036 0x152c00d80a909ba 0xaa062c02b1336) (w 0x99c42740c795ea 0x20e443988250f6a 0x1ab4499895f09ea 0x1382021c5c90086))) (q (q (w 0x7dc1b684d70c56 0x23ac02181950352 0x102402e8067018e 0x3cc24b810107da) (w 0x12e425a894d1336 0xac06284a7094a 0x25c5e3404381d6 0x98c036838480cf)) (q (w 0x4cc2cc8313048a 0x1dec31582c90832 0x1f7c40f882b00ce 0x23ac00f88251052) (w 0x441c40c7890a 0x23ac04282670b32 0xdb4074888e8233 0x46441e862b16ee))))) (q (q (q (q (w 0x2284375848511d6 0x23ac1958577050e 0x19c0c080c7090a 0x48645783d2818f) (w 0x19c06385ef08ae 0x482033c485000e 0x1c2f78457012e 0x11444a540c7890a)) (q (w 0x190424b80f510ee 0x23ac320832d003e 0x1ab44af8933090a 0x129403380c70b92) (w 0x7c02184b3096a 0x3cc17b80c5094e 0x253401580eb1336 0x1662015c9790202))) (q (q (w 0xa1c42083d308ce 0x23ac021c01f0c82 0x101c04b80a900c2 0x19e2f9889a80c3) (w 0x18627e840700c2 0xf5c1ee80531705 0x70c0cb86c50a56 0x10a029c54f00c2)) (q (w 0x23ac16f85f30182 0x145c02f806502c6 0x153c17880530a0e 0x4042a784a7080e) (w 0x254a029c02b129a 0x246c00d406183ee 0x172401b841518fe 0x10e40d7813f00c2)))) (q (q (q (w 0x31e146801a818b 0x3ce00f8149006e 0x10e401b8c7f018d 0x1940308450818f) (w 0x6c4b588771296 0x177a07ac0970a96 0xe4c33480e708fe 0x84c030845301d2)) (q (w 0x1314389845107da 0x52443b894b11c2 0x12dc25c83bb092e 0x202c4a54121812e) (w 0x11f40fe85728267 0x3d431f8120827b 0x4f432080c70be6 0x3cc24b84b90966))) (q (q (w 0x12d425283bb012e 0x18fc06240f58872 0x190407a87190d6a 0x3cc25c84b3027a) (w 0x12d425283bb012e 0x74c12b40c58872 0x7e402c40f3850e 0x258c1b6837305aa)) (q (w 0x25aa02cc8a10dd6 0x23ac0fc81a300b6 0x15dc2e4813f0106 0x252a07ac1af0366) (w 0x239407a854500b2 0x2704253801f01e6 0x12e425a84b30a96 0xfb42624059894a)))))) (q (q (q (q (q (w 0x23ac2a1894b0086 0x30da021c96d1046 0x112c11c844305c2 0x125c24a80430036) (w 0xea2021cb830be6 0x221c262811909b2 0x150c14388e1117a 0x1c3c26a82430c82)) (q (w 0x15dc35686af12be 0x10c135801f11d6 0xefc19584970872 0x10e5c184a9009e) (w 0x10e401b844b018d 0x3ce40483a2818f 0x31402c80c70085 0x40402984a505ee))) (q (q (w 0x3ac019811f129a 0xac01983630056 0x1284364402b81d6 0x10e45688408067) (w 0x1f8a029c02b11dd 0xf2c029405983a6 0x13ec25a40538be6 0x31e32b881c818b)) (q (w 0x30c39381351079 0x1fcc42585070a1a 0x1d2061c1d51106 0x1a1405b81b10306) (w 0x35c15840758d36 0x1a5c39880750da6 0x17142e186fd076a 0x12ac2ff86010b02)))) (q (q (q (w 0x6206bc2cd01be 0x80c01180db000a 0xac40d981b10172 0x1b5435a869d0a5e) (w 0x279c2ae80d70ea6 0xcc41144005859a 0x36c123867d0d8e 0x6c405c82030046)) (q (w 0x1ad434e82b10366 0xb3400287270daa 0x1d40db803a800b 0x180414a8253024a) (w 0x6cc4f3855d0bfe 0x245c3a480b70172 0x1b4c45d869b0d0a 0x6dc03a4023859a))) (q (q (w 0x279c2ae81250032 0x6634289170366 0x195c46c832f0e5d 0x1bc43a886011066) (w 0xee1d983af0762 0xec34d80190171 0x8c158889f04c6 0x141d88003075e)) (q (w 0x2afc0914003859a 0x444a24005831e 0x211c320884c8033 0x102c3728c428047) (w 0x16002828a8077 0x120c2b780b50925 0x441ef80d1127a 0x11c18340758a7e))))) (q (q (q (q (w 0x2b8a023c321067e 0xeec1a4840f014e 0xeb402383450772 0x63c2f68a890cea) (w 0x8ec11e831b04b2 0x26003800901ee 0x17b40c78945047d 0x8741d640478012)) (q (w 0x298c04a40b7831e 0xdfc15a81610652 0x2dc00684370482 0x11c022854b0022) (w 0x9640c785ed047e 0x11600480f70636 0xbf407680e50351 0x16cc106842b0992))) (q (q (w 0x2b8c120840f084e 0x3140d040478632 0x7e407e40959796 0x18f205bc1a70352) (w 0x2540e680b7064e 0x1740348b85036a 0x1b9412486c30b5e 0x440398047001a)) (q (w 0x63c2f6854d0a96 0x8e4004831b04b2 0x2651f80f7008a 0xc5400886650ad5) (w 0x103c1a2800d094a 0x2ec1de83c307ae 0x17b4214812307a6 0xd92022c009031e)))) (q (q (q (w 0x169401a820b0812 0x17b42f1821f183e 0x27045204047831e 0xf4c05d82f5008e) (w 0x242f684290246 0x63c02283270772 0x270411a83c680bb 0x10a409180bb170a)) (q (w 0xc9c1dc80090bda 0x17402b818f008a 0x10a41e980bb008e 0x1141dc80090bda) (w 0x87c1cf4057831e 0x27042f18c750576 0x3417e840f0892 0x48c1e980bb00ae))) (q (q (w 0xee400485ed0852 0x63c02283270652 0xf0c5704045805e 0x17636c831480af) (w 0x17b402b88a5076e 0xd040178009031e 0x152c222856a80af 0xeec1ab8327114a)) (q (w 0x63c2f6834100ae 0xaf457140578012 0x2dd401a8607014e 0x15ac1e38365000e) (w 0x27041dc80090bda 0x16cc01783bb06ba 0xd5c193804500ae 0xd744e082ad031e))))))) (q (q (q (w 0xee41dd8357064e 0x15c2d9802f031e 0x1740044035808a 0x9fa02ec035005e) (w 0x2af41d68319001a 0xd1412a82b5067e 0x2abc1ed835d1772 0x240c785ed076e)) (q (w 0x15c14e85b3005e 0x172004c035008a 0x262f6800912b6 0x183a017c54d00e5) (w 0x190400f4035931a 0x57448683ac808b 0x15e1c1804902ca 0x245c0c581270ab5))) (q (q (w 0x52c1b986e30d52 0x6ba02ec7bf1082 0x76439440739402 0x29e3b68c3e812b) (w 0x26d4035840d034d 0x155405281eb02ae 0x6c136807b0ce6 0xe1c1c5831680f7)) (q (w 0x97406e40b78822 0x1904343832b030a 0x92c3308583003e 0x1c7c3b286630522) (w 0x1bcc1d083a30a26 0x252c12b84550e4e 0x173 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459641489936854962546992660494),(1,18777515898474075305395778156616597514),(2,132506923524313),(4,15772426458),(5,98967590600839),(7,98967590600843),(8,16980386015),(9,657604719695413264),(10,704545),(11,239478555724302879372056982676053456799775627191435274),(12,16980385967),(13,123160269013145),(15,1523798),(16,103916131229862),(17,67),(18,11142189240628413808657),(19,106697038655912803757285450),(20,515043206896254627164032450700),(21,950373333110866071),(22,842260551291756608),(23,15101321372),(24,6752269527285920596103),(25,138550948626493),(26,8892402629995918655633),(27,122058341539918),(28,1139534413333717165),(29,71939757254722304993878155),(30,12987070831177367224352),(31,9335137991416534663313),(32,851283145185796182),(33,86446239720618523519361046),(34,1523833),(35,5111761502976603630094018831507602),(36,12550856883),(37,711652309981650974),(40,623989486508630527713980334112),(41,14161666199),(42,71946493676246668789299004826024402958),(43,102816619405467),(44,5387070839941260107793),(46,296756633209889236543455203638026761928729),(48,66496713050082214595928203),(51,986402131404865678),(54,5829734127279257632800),(55,132505111232681),(56,1058466323049865370),(57,18136064199188913963876374),(58,9335065914028267380889),(60,8670987650767506497709),(61,4746638511797748881335166994423947),(62,626470204061668936626499461265),(63,702645112874147868),(64,12282355735),(70,13024225536897521778720),(74,11806208973589243469849),(77,86446424188058161102716959),(78,131953543487662),(80,932332544577454225),(83,15237492543926395592746),(85,8264929562377642434593),(86,8634008573885799587975),(87,589326561757607511420547874955),(90,1085491220153868441),(91,8043622689884272304262),(92,58656931858425675961541732778686242876),(93,15839617194),(94,122607224742041),(95,76472675437228434505547921),(96,71939277607844043455340686),(97,318541185957229310740592326436336657752081),(98,121510196502674),(99,450644330033311207345061486624),(100,1013431976647139473),(101,1139532761985384481),(103,123154966970401),(105,725166961718132752),(106,725166959234351120),(108,8670974137220986126474),(112,15771852947),(113,96720817586443807652839453),(115,15771852920),(116,139102516641949),(119,12765583798203610259485),(120,123155772538913),(121,96722920790031218923503648),(123,15772205222),(125,15168389206),(127,4827795385799323491411717003796494),(129,39548772395889626056416614209974173710),(131,123314123386405015691821122),(133,12986944724889504055321),(134,8670974130622372847750),(135,72846082666500015677251615),(137,12282405043),(138,549711876443407409131537268882),(141,824252750724522122),(145,15772360908),(150,986376289995956359),(151,747786512751789650465547075598),(152,124258706972807),(153,94909310753740082540675098),(155,94905288935630121780789279),(156,113812004331655),(163,1053966022829392028),(165,981870488727281691),(168,711652312061845537),(175,999920078253432979),(180,986388934446801043),(184,70730351788226114403811475),(186,837756402579759239),(188,837753097937174585),(189,123709286916303),(190,8781708644857429590171),(191,279805884528870633537433624608),(194,29319845736439718850330655),(195,12550856879),(196,1058466322915647623),(198,23878683284360327426474001),(199,1925347),(200,8707921670763091452043),(205,123155906756641),(206,11142342363015744405542),(207,8670987648569691291822),(210,1080994767620661383),(213,279803768576604373966018437152),(226,10551929455767118389273),(227,18136064221712409658892305),(229,1008893188419747873),(237,1139543212849717467),(238,55),(239,123155772473377),(242,123155504037921),(244,4746544413541805826861177466486810),(246,716158662817661048),(259,71939720181063231424790694),(262,94018043199622),(263,71939757169130819309215878),(264,124804368777350),(265,1135026960918650973),(266,3579078226246335963158),(267,1013430875927601309),(268,29319808824921777947009053),(269,589315982438984577577525534854),(273,240188176272914189469111025689),(274,8302034728504513478801),(278,1004398935513636999),(280,8302034732902559989913),(283,9335065933272942092441),(292,1017933374835564690),(295,1139513522008613021),(299,64),(301,623989487837070846992120512666),(303,132504641470609),(306,981887535386157194),(308,606662256222175263997708968090),(309,16174735535),(312,1139534415481356442),(313,1004415978682286248),(315,129206442049670),(316,8228058602125911007374),(317,16443531443),(318,34155069282443883503075345),(320,1053944579064430763),(321,8633923006042635354284),(322,12282355763),(323,1179664),(324,9335065933273478987933),(327,8228180197664971964550),(329,1080987069696835665),(333,770202957992124550),(335,1687630),(336,1245208),(337,117269494288334069109948482),(338,927820696128839695),(339,131951059410991),(341,1523894),(345,2312459641490674747247342876098591),(347,6457076582811759198353),(348,134702322122872),(355,86441553765684210439553055),(359,70730462482208504113905864),(360,123616834470152191827386402),(361,86871620124705),(362,1277980),(367,10604478497),(368,15235440819),(371,12081004712),(372,16980549845),(373,1053944575439527979),(374,1058442130840871051),(376,14698586323),(377,264946673867810079443064709137),(380,14698569875),(381,8338856165106819391661),(382,12282388627),(383,131404190376083),(384,1017935576275001498),(385,1058448729051447435),(386,102816619479190),(388,1139542662825386197),(389,9335137998562219237521),(390,1085487920612253835),(392,7464223873909382364845528995692578),(394,138554237419730),(395,119858848432296),(396,124259445203127),(397,15772483782),(398,14094409909),(399,12282224787),(401,36890539538093969251068308095581241496),(402,8892330559207405863110),(413,1135030266030391389),(414,5903674260600472608903),(417,1080966175620202557),(420,131957167554758),(422,16175055023),(424,9334894775043940933771),(426,8855491099955487432747),(429,544759813427459538689281114246),(430,1135039063264952522),(431,1523776),(432,9335052420824524456090),(433,100615112966278),(436,9335052420824255643787),(443,37782510941182860168790047),(444,139102919499954),(446,15975704609030874193934),(448,124259512279187),(449,12550856839),(452,12550856870),(454,12550856873),(458,134154512982199),(459,3772919421276118947905363673137184),(462,139103992996021),(467,9335137985368885264541),(469,139103389016245),(470,124259445129362),(480,126037084298715869127082010),(486,10201260056),(489,15772237994),(490,115),(492,130856447975590),(495,1013431976714641568),(498,1004423125709242521),(500,1099002566376079540),(501,15101321246),(503,1085496712611577990),(505,846779546565009542),(506,109411771653779054783848495),(507,8634076146574324048078),(508,1621361843598065704),(509,1139531114798792861),(510,8670969627573977489550),(512,103366643867787),(513,130855172710569),(520,846779546565058694),(522,102816619511962),(523,9298001285247925452954),(524,2398328957001978265617),(526,32340979549718945017839630),(527,9335137999660925690013),(528,86871888756769),(529,103366643867802),(530,579422132977856125801994436714),(536,96218610131089),(538,12550856854),(541,842260551895662620),(542,139102986346653),(543,810745251450986635),(544,990912328102273183),(547,9335137989766931775669),(554,83569393803297),(562,13825138766),(563,1053944579064004651),(565,34155733468823776722993184),(567,240186664709775253519741476889),(568,132505379938511),(569,116562259992721),(571,12322825909438941618190),(579,1008908581581832225),(580,1085498367919538377),(581,14206428078128464511811598),(583,123155906224161),(584,8265082710607321956496),(588,991265),(589,124258706907271),(590,986402128519151755),(591,981850696645730379),(593,67707483562114764608946209),(598,10552217703737335218207),(600,8191178614880561422481),(602,121510666330258),(605,14832836817),(606,7822351843439678726283),(607,515043810768819082324989821067),(609,1139534415481405600),(610,27506087995559712257204246),(615,12282150958),(621,1008908579233275962),(626,15033630809),(628,8080610766818475344011),(631,29319845736440270149992480),(633,16376283314),(639,1013430876665798801),(642,19647221500728248306376718),(651,100617059262603),(653,83568722436119),(656,279803768576604364068803043350),(657,1134992876058189917),(659,111225344855148633803726895),(664,139103053766856),(673,1785946),(674,1966192),(701,9335038906177552965786),(702,76171182144862932320731270),(709,9298212957725321977899),(710,1071984269831315662),(715,19647258389713345988214801),(716,19646778751849431402987537),(718,1139535512979595432),(721,29319845682389375690997777),(723,1013406134097330321),(725,8892344074405139906772),(727,98967590600871),(728,9335151511563211866289),(730,71939831023677053624467598),(742,1071980968410489001),(744,71939757254709655643439238),(745,14508844018487257410519054),(750,1139543211641249949),(752,1008908581313396769),(763,1139531664554606765),(765,986376289995858059),(774,100615985447050),(779,70730388533078430749868174),(781,3579064710499651502097),(788,8191178615430451437703),(791,1004388484850630684),(799,123155906494497),(801,132506319249577),(803,8191142586633432547473),(805,1837534626315943990),(810,911220587444230069240163860512),(811,36574175444396339576037408),(812,70730388533081179730337961),(821,999886538987937931),(827,14351864145614343323654),(829,14315123789751604543522),(830,14942159955973048975366),(831,12282364079),(832,15089887040847405711394),(833,309519165923712737481087778833),(836,1135009371148263485),(839,1004403334030155942),(842,71939720181062679454105735),(848,3449113),(849,3547417),(851,36271648728984866989113378),(857,8191178614880561406087),(858,3547423),(860,37782916774043986778521632),(862,1013431972486389905),(863,50180385222982426264936842372453842978),(864,4612122915974116999197),(865,8781708649256550039720),(866,8191340770858311590027),(869,1000285777286411089550051131417),(870,34154552733070276633559054),(872,3481903),(874,3547439),(877,1000285777286411091199117246489),(878,3383611),(879,10551893420373096783894),(883,8276094665860160089353458796740640),(884,711649014735487006),(886,86441406191725022686732313),(889,3547457),(891,98967590625448),(892,14942313105852063088706),(893,9298240005718076661856),(894,15052993570294320398402),(897,80273610948728),(898,3383631),(899,1085490118025142441),(904,2842945),(909,1053922586415644778),(913,999899733328912522),(917,102264782659642),(924,2973999),(929,1053925883809448025),(931,1080988167665213608),(933,71939720181062681064751242),(938,1013430877135912987),(947,24181431311140196295327758),(948,11585361481450796834863),(950,3383659),(954,1974494),(959,8191142586083274047633),(966,8670969634721743102099),(969,684627416971264024),(974,8043483061248158343201),(980,1135039612953829577),(995,12215107614),(1002,1053965468711075873),(1011,19647258394225192691089440),(1015,8670969628123867521163),(1020,1818831),(1023,56825306493165181198278796),(1028,1080959577744744497),(1033,8191178614880561479833),(1037,8855364996965891448886),(1041,8781650092566125043851),(1063,11584848044703789326362),(1082,8855419053355559501905),(1084,702645114417717281),(1092,6862891440529069260833),(1093,13356005721448724906026),(1100,100954161383896490955063366),(1101,8781636581217151434894),(1102,8781650092016033931406),(1104,3383583),(1108,100616723611694),(1109,10551947470165694996502),(1112,12987052816778589241376),(1114,19647110820264355939139598),(1115,264946674421302480245042307086),(1117,3383599),(1119,86871888822305),(1120,8634085111984552419361),(1121,309519165923766780676683456544),(1122,1053965468308422689),(1123,1058466873409683663),(1125,1013430323420307610),(1126,15704342615),(1131,67705232969259177191153689),(1132,11806425149669892284448),(1133,1818670),(1134,1080949679992578107),(1136,1835104),(1137,12282380311),(1138,712768),(1139,896306371543924372040243961903),(1140,86441775180659589822799886),(1141,1425454),(1142,1491031),(1143,182),(1144,11142315338119512449038),(1145,1008893187613794337),(1149,8855364983771751915550),(1150,19647258443765338347929626),(1155,19647258394216945615552526),(1157,12282363950),(1161,29319845686869884500394006),(1166,1139534415279677585),(1167,19647258394225192422604814),(1168,29319698112943135964528654),(1174,3383643),(1175,15973752991),(1177,3416379),(1178,2580767),(1180,6862904954082770862138),(1181,1013431426891784399),(1184,16443482301),(1185,2064508),(1186,1818799),(1187,10551893412126692392977),(1189,1523770),(1190,1294366),(1191,8191196629828960985235),(1196,1957934),(1198,29319698112943136233275424),(1201,11806740428032691372064),(1205,100617059385486),(1206,8191291231261269811339),(1211,1013397337668722827),(1213,12986944727088460570656),(1215,3481969),(1216,100616656593031),(1217,10551803340134145040398),(1218,8080516178031825715357),(1219,2974017),(1220,1634842402890383392),(1221,70730351788228314701971594),(1223,14508844018487257410486286),(1225,11142315338119445266446),(1226,19647258394225192691040270),(1229,86871620378763),(1233,596759038729692485308101558416),(1234,1071985919098216587),(1237,1053908289609916491),(1238,9335052420824927125704),(1246,9335065933273478963345),(1250,15101321294),(1252,123709890977992),(1267,12987016787981636993041),(1277,309504657042854804172140847118),(1278,130855911104678),(1281,1022417731398590602),(1283,986391685037965471),(1291,8781650092566124912779),(1293,9335124487216131956941),(1295,986376289995956366),(1297,5866758253904959512715),(1298,29319698112917294823981078),(1311,1925342),(1328,1053937981860438159),(1335,12282151047),(1336,13023964301730452537376),(1338,1914073277308387342),(1339,19647258430245742634549270),(1341,76171182144862937690120394),(1344,453113559839192391425502478367),(1354,11806353092076122865689),(1362,12282306710),(1363,1085496717980950733),(1367,130857051955366),(1378,11806479192865622065184),(1381,1139540462862180509),(1382,1139539913106366621),(1383,7969754636150751019153),(1388,12282175623),(1389,8191340771957957787802),(1393,71939757254709658328088714),(1396,1004423126850265222),(1400,8781650092566125297865),(1406,8191178615430451511443),(1411,8191178615430451503246),(1423,4464548965583463874585),(1428,11806208973589042167833),(1429,122105197422654854925770786),(1434,123709286916241),(1440,999920078253801619),(1457,71939720181062681064857742),(1458,12282355862),(1461,32644945066125572801159182),(1463,1115127105272613118710286232465629873531076614),(1473,123155906691105),(1475,12322934001327489499150),(1477,986391134678106271),(1484,999886538719502471),(1486,824256600088977543),(1489,76171219038350535755694252),(1490,842260551895662656),(1491,102816283992218),(1492,1071980969953902726),(1494,8191178618729053544595),(1496,1139539913509036205),(1500,8892402627797768110256),(1508,6899802946929194852494),(1510,100617059295385),(1516,8670969634721742692491),(1522,8892344075504718643412),(1531,131957033410728),(1532,123155503587415),(1535,1071953480082833547),(1536,15772401839),(1545,12987016787981637378080),(1551,1080994767620604070),(1554,8191178615430451511449),(1555,71939794188743396533059756),(1558,68009751919520915536306312),(1560,71937838563618769689755786),(1563,12282380463),(1566,98967590600824),(1567,13355924648408021327914),(1575,124806650757288),(1578,981870489063325789),(1579,15101190319),(1592,12282093703),(1598,8781668105863512268934),(1603,1053941280395296874),(1612,837756402310529047),(1613,225322920576877649162462814222),(1616,11806425149670160719904),(1621,1067475719515660461),(1623,86441553675605619815735313),(1624,122408351372412926619615298),(1644,122606217510990),(1646,132506990485670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x95c05c83751295 0x100413284228173 0x1512068c4ed06da 0xe245d385851746) (w 0xf044b182c1027e 0x12418c80d10746 0x1c9c38f86f30172 0x144c32d84ed0ce6)) (q (w 0x156a05cc25708aa 0x95c22a80b909ca 0x141205cc5130aae 0x8e412b868f0582) (w 0x7c00d86491032 0x1f4c3db8827010e 0x153c42a87850aa2 0x22c404d40878a92))) (q (q (w 0x1c3438286b50e3a 0x514230861b08ee 0x1f6c3df878b054a 0x72c00f854f105e) (w 0x190404385490aa2 0x21e2a7829f003e 0xdc4047867d0db5 0x5340a78b29002e)) (q (w 0x289412b89630366 0x1eb43d387ab020a 0x7c276862f0f72 0x1c9c35186b50de6) (w 0x95a04dc0230abe 0x3460e287c701c6 0x23c00b837b16dd 0x95c4b181410286)))) (q (q (q (w 0x32644078a250366 0x34441487c90fbe 0x192435186f30136 0x1c9c35a8551003e) (w 0x1fba00bc0230abe 0x8c37c408f88e6 0x34601186fc8137 0x32c206bc0230ced)) (q (w 0x8c02a40db8046 0x376011810680ab 0xa8a06fc0230dcd 0xdb421140238046) (w 0x3960b5821a81c7 0x26f202bc0570829 0x4411b40eb8022 0x106020801e81db))) (q (q (w 0x8c207ac01107bd 0x153411240fd8a9a 0x3262a480c8820f 0x5f208cc2210cb1) (w 0x179c24441218bda 0x49e0e8846e824b 0xb3a09ac5f50349 0x17bc107413d8a92)) (q (w 0x39600380e48283 0x5b424e80530a15 0x285a029c4070a9e 0x165c3c484730be6) (w 0x4fc41f87d70686 0x4ca0a1c51711d6 0x23ac65086eb0dba 0x1a220a4c01f0c82))))) (q (q (q (q (w 0x5260a4836d0cde 0x1f2c41d80850005 0x5ec0a4877d107a 0x114c2da80c108b2) (w 0x101c02785f307a6 0x13f402f8065027e 0xbc40b182df0286 0x23ac21c803700a6)) (q (w 0x114a001c54f0a2e 0x17c00185e908e2 0xe17884070a9e 0xa1c4a581450b2d) (w 0x13e47582d5129a 0x207c3d78267038d 0x13c3be883d0f96 0xf0c36282df0066))) (q (q (w 0x10e401b83d30af6 0x11c4411830d00a6 0x153c28582f1064a 0x17a444d80a911d6) (w 0x11cc25f404f880e 0x14ac479819b0946 0x153c0e182df0d8a 0xa02042c00d000e)) (q (w 0x1ac27480cd052e 0x23c25e807707ba 0x101c2a7809708e6 0x23e203806680d7) (w 0xf0c22684590205 0x1ae444040c18be6 0xdc06086fb104e 0xd7440488eb0872)))) (q (q (q (w 0x1ac04780830152 0x143421c80370a6a 0xbc412b8085009e 0x153c20385070a16) (w 0x1efa035c3b700a6 0x23741b986cd00fe 0x4ec1138397123e 0x113425d83e313fa)) (q (w 0x23ac40485f30786 0x10e401b80830152 0x1ac047809703fe 0x95c042804f0056) (w 0x101c283850b05e2 0x21ea015c0530a9e 0x230c09787870186 0x1bac1aa858b1176))) (q (q (w 0x25c40480f3132a 0x101c283850d0106 0x64403388eb0a9e 0xef44b680330866) (w 0xac1b48adb0d8a 0x2140278439006e 0x141c28582f104ae 0xae029854f080e)) (q (w 0x2a42f983c3015d 0xac0bd89c9011e 0x101c285850705e2 0x2272015c0530a9e) (w 0xac02f84070be6 0x1904028404f8a9e 0xef426084f305de 0x17cc229801f085a)))))) (q (q (q (q (q (w 0xb7c02789ad1392 0x58c02f8003022a 0x10e401b80530056 0xe203800d0a9e) (w 0x365c1810f0841 0x1742001c00311dd 0x844001854f0f1a 0xae2a78b410006)) (q (w 0x1241c183f3066d 0xfe404d8732809f 0x18042ff82510b86 0x1534320815080a3) (w 0x1d2c2334053803e 0x190428d800900e6 0x1524339800700a6 0x54c11e8c71003e))) (q (q (w 0x250c1ba83eb15b2 0x150c4a5801106be 0x1ffa029c3830a92 0xaa033c43f01f2) (w 0x15ba035c189080a 0x22d412b40738a92 0xc4c1e886a680ff 0x1c741d183a51826)) (q (w 0x2cac48540858dd6 0x324210408f8582 0x1640094097917e 0xe4400740138dd2) (w 0x1a04068400f8726 0x2a609c80ac80b3 0x2f2056c12d0849 0x19ac511867301ca)))) (q (q (q (w 0x27c05e40af82b2 0x2bc38d8bc9129e 0x2f2057c159067a 0xc72060c1bb056e) (w 0x3e403087ff096a 0x2f4218807b190e 0x2b438d866b00ee 0x18605080c10222)) (q (w 0x1840ab81550e35 0x19cc34a80bc80c3 0x1840038b990132 0x23040f087bb015e) (w 0x155c41e87d5118a 0xb9418b40618386 0xddc036407b85c6 0x1bac05387428133))) (q (q (w 0x9841b683a1031e 0x20dc02b8411069e 0x21440298575005e 0x21ac00f885f01f6) (w 0x13942a5854911de 0x244d584c48143 0x1534025872b098e 0x152443b854b10b6)) (q (w 0x153403640ad89ca 0x137c43b8011112e 0x41405683530a92 0x153405084df0096) (w 0xb4a025c2a109ca 0x5426f84e50a9a 0x12c00a83cd0096 0x2861c784108097))))) (q (q (q (q (w 0x1ecc10a81010869 0x63c05c886d0142 0x12c2aa87cf0272 0xf5400f885f01f6) (w 0x156c1b68026815b 0x93c3d98515163e 0x2e4432886d07e2 0x20dc435804b031e)) (q (w 0x2b466c801f0092 0x9e1ea80fb10be 0xce419a82fd051d 0xb9c2e682330cfe) (w 0x19cc0c78acd0262 0xdc435f40ad887a 0x23ac09984670736 0x2be3fd88871296))) (q (q (w 0x2d9461b82fd023d 0xcac05680af0152 0xf3c12680588153 0x29dc09583a506e2) (w 0x1b443758b290152 0x144428789330d42 0x1efc51289430a1a 0x1ab435786b11142)) (q (w 0x8540a98377030a 0x95c44387fb0086 0x12c32085431296 0x16601381050aaa) (w 0x8544a180a10f7d 0xd4c320854300da 0x253408280590272 0x166013804b0aaa)))) (q (q (q (w 0x16bc2eb82750175 0x1c1ce8277021a 0x2861b883a280db 0x34404d86811656) (w 0x156c4bd845d0a1e 0xd2c375871d0216 0xccc5d440a9868e 0x15d404981b9075a)) (q (w 0x9461f878b01aa 0x119c05488bb0eda 0x221c2a9867311d6 0x1efc0f6888d0ff6) (w 0x24e18f860d000e 0x1bdc23583bf0805 0xafc44881130c2e 0x9ac33f8c37014a))) (q (q (w 0xc7c30686730472 0x2a449680ee814b 0xfc405288eb0126 0x24e3fd8887111a) (w 0x1742d180d30371 0x84c19988eb07da 0x9241d682390d86 0x269413b810d00da)) (q (w 0x1c049818f01ce 0x150c339831f0c1a 0x19044a58553053e 0x1c0c17e833680bb) (w 0x1b406c811b14de 0x12c05240938aa6 0x23c257809a814b 0xe94094855b12f6))))))) (q (q (q (q (q (q (w 0x1bac34f871d1652 0x1e2c2df830a811f 0x22ec3b6802507ea 0x3a41d383c9011e) (w 0x29a047c7fb110e 0x2a5463e86eb0aea 0x1c339836d001e 0x154c18f808f0c1a)) (q (w 0x23ac23381ab1122 0x22341f8804b014a 0x3bc3888094801f 0x30f403d806e811f) (w 0x118421e85dd0f16 0x2574448850d08b2 0x134426981ab0446 0x1efc052800f11d6))) (q (q (w 0x24c44683f1011e 0x154c14f85430c82 0x16412b805d1296 0xf2007c04b004e) (w 0x174007889714e2 0x19042a1894b04ae 0x3e02c80270096 0xba42df807b0069)) (q (w 0xe5444c85a90572 0x125c26687050eda 0x168c277871d0f16 0x93c3df85150ab6) (w 0x2e447583f11286 0xa7c0c78c37111a 0x12c33986410a86 0xc642ba80490aa6)))) (q (q (q (w 0xf540138059001e 0x148409a88ea801f 0x76c1c088910e06 0x216c339818f00da) (w 0x4142a887db0a9e 0x9e43585510fb6 0xb9c2988021088d 0x183c037825f0bb6)) (q (w 0x11643c582270582 0x49c2cc848b131e 0x9ac47584670122 0x216c01388410ce6) (w 0x15443ed81050a9e 0x9e201ac86b0096 0x10f433f878b0106 0x1ad429a89470366))) (q (q (w 0x117c39388eb002e 0xd44488c130a42 0x4142a7885b0096 0x21ac00785510fb6) (w 0x2ca434080de802f 0xb0c16286eb0e3a 0x24437689071142 0x304a01ac375020a)) (q (w 0x23ac1358891011a 0x5c4a18375006a 0x1fec443804b105e 0x1f6c2a7885b1082) (w 0x5e435800f0aa2 0xd648386cb1529 0xd42fb836d0505 0x156c286851d0136))))) (q (q (q (q (w 0x116c22e86eb0e3a 0x24437681271142 0xfec3df818711d6 0x21043fd8887004e) (w 0x1f6c082854f10b6 0x9e024886b0aa2 0x36c0b280e30069 0x1bac38e855b0a46)) (q (w 0x1bb409388a108ba 0x250c0c388eb0122 0x1f6c0828017004e 0x221c3fd884110b6) (w 0x15442a7804b10d6 0x97c1de4017801e 0x1fc3c082c1007e 0x151447188370832))) (q (q (w 0x30dc47580910356 0x1f3c41b804b06f2 0x1242a788510aa2 0xe340204027803e) (w 0x1b043d981650846 0x3c02580271286 0x7c00b8837069e 0x3e47080170c82)) (q (w 0x3c12b81e711c1 0x1524004400f91de 0x262461f4017801e 0x10442ba826106da) (w 0xd3c07d814700ae 0x21444328053106e 0x23bc435801f10be 0x152c2a68549002a)))) (q (q (q (w 0x3c00b8645004f 0xb0411c868e806b 0xdd41598a8111d6 0xfe1c680b6807b) (w 0x223443b803d105e 0x14c01ec81d112e 0x216c0088549103a 0x51c42087db0a96)) (q (w 0xd416986490a9a 0x3c00b80270a9a 0x3c00b80270c82 0x6b404c400f8542) (w 0x8e40898334802f 0x21dc10c87be804f 0x7c32088e1105e 0x2a04160868e806b))) (q (q (w 0x32ac56540418456 0x173413d85b08097 0x30dc33f814106da 0x12c17389810082) (w 0x150c0c2850d0676 0x19cc12b864111c2 0x3c00d802704d6 0x155401a894b003e)) (q (w 0x123c00f40418556 0x23b2020c94d0082 0x7c007801b004e 0x23b45e6800e80b3) (w 0x10400f800f0036 0x6c0c388ee8083 0x106020805d801e 0x1d1c62782d90d1d)))))) (q (q (q (q (q (w 0xaac036c23904d6 0x10400780870036 0x9dc103406f80b2 0x87c11782dd045a) (w 0x153c007801b0ce6 0x21c037807b8082 0x18f2037c041001e 0x16e428084f704d2)) (q (w 0xbec1f480791762 0x19cc0c786c304de 0x153c139800f0036 0x27ec3c540798082) (w 0x4fc320882f0fb6 0x2e7417782e10a12 0x14cc24889430162 0x183c66e841f17fe))) (q (q (w 0x7c2a882db1346 0x1042a782fb04ae 0x185c04186731956 0x1fe007801b0472) (w 0x3c00d85350095 0x1a0c3c5404b8082 0x19044178891111a 0x1fc149804b1286)) (q (w 0x6c12b806d1706 0x9cc00f8551001e 0x16403c80410a9e 0x12e00f88ed00de) (w 0x9f202cc5350cd1 0x1f6c3c5889106ea 0x250c2328641105e 0x2ba41db85df00b2)))) (q (q (q (w 0x19fc13b827b0806 0x1c1c63e810107ca 0x19cc12b8aa51302 0x7c02085510a9e) (w 0x3c00d822f043e 0x1bc00f88ed00f6 0x2482007c05d0096 0xf200dc4cb09a6)) (q (w 0x4400f89c50c82 0xcac1ea85490012 0xbc12b800f00a6 0x3c2a6894d001e) (w 0x1b416e8118807b 0xf601e82aa8083 0x3c2a48053007d 0xbc01e803f91de))) (q (q (w 0x24020403d801e 0xa1c013800f0a92 0x9e01e825703a6 0x4cc2698a750dc1) (w 0x54c1ba83f10002 0x150c4a58943111a 0xf400a83d50c82 0x24400780110a92)) (q (w 0x241af832b11d6 0x23bc013800f0a92 0xfc007854b053e 0x15344a6800f005e) (w 0x3e6008001801e 0x1ab44998285026d 0x313a008c0811156 0x1dd2013c5dd087a))))) (q (q (q (q (w 0x28fc03e402f8002 0x2d9201ec00103f6 0xe9437588a1095a 0x1060178544807f) (w 0x23ac025c0011289 0x209c22f865700a7 0x180202cc821105e 0x192a02ec45f010a)) (q (w 0xdbc02e82d101ba 0x25fc375896306e2 0x289435888a10a22 0x54c19588ab1226) (w 0x244267406d88be 0x1b4080801f0036 0x1fec42d887f08be 0x23bc02c8045110e))) (q (q (w 0x21d432b88da8037 0x400d887710de 0x6e02083d5005e 0x6c00880191285) (w 0x3b43dd40119296 0xdcc2c584590f42 0x2b1464d8655069e 0x24446c8ca1111a)) (q (w 0x4447582b30596 0x1ac4450897f0dd6 0xf5400d80090082 0x23aa008c94b0656) (w 0x4416388ab0102 0xbcc47540119296 0x150c008829e8033 0x16fc05d401191de)))) (q (q (q (w 0xdbc35f831104c2 0x1bac4b188d906e2 0x1ac4450897f0da2 0xb9a00dc2cb0656) (w 0x7dc1ce80bf159e 0x61428d88970a1a 0xd40738123002e 0x20c3c583fd003e)) (q (w 0x10c4748caf0202 0x21fc00788eb0036 0x15144a588870ff6 0x40d6802f0022) (w 0x13640284017808a 0xb5c23689e7007e 0x228438e86b112fe 0x266a00dc1850a1e))) (q (q (w 0x1d2c032805b00ce 0x28c4b58b65057a 0x8e400f801b0f16 0x223444385f3035a) (w 0x258c1b987bf06da 0x236200dc8a10dd6 0x23ac23382cb0d7e 0x258c1b8836f0036)) (q (w 0x1ac445086d10dd6 0x6e3fd88870656 0x19ec234859b02fd 0x35c1b8836f0046) (w 0x424165808b11fa 0x23ac23384cb030a 0x40400e8b65003e 0x21fc00d804311d2)))))))) (q (q (q (q (q (q (q (w 0x252c0a988870ff6 0x6b401780110a8a 0x1e2a00bc045002e 0x1efc01e8c570032) (w 0xdb41ba8373112e 0x4045b284668033 0x228436e88ab06b2 0x223400c89630dd6)) (q (w 0x15144a5804502a6 0x4401780170012 0x461af88ef0a86 0x238414386bd05a5) (w 0x6b416f80150c82 0x4400081d303ae 0x660eb88e0802f 0x4400a801711c9))) (q (q (w 0x5e3a4805c8023 0x1541f6870d170d 0xa200dc2cb01fe 0x26943c5825b00ee) (w 0xfbc16082c90816 0x1634113823d123e 0xef42cf8aaf0636 0x190c1c08aa70602)) (q (w 0x42f681db031e 0x23ac1ba809101ce 0x17b40ed800f112e 0x8e2f681da803b) (w 0x7c4a586410039 0x6a00ec8ef0022 0x221c3fd889108be 0x3c47580450122)))) (q (q (q (w 0x6e00e818f0bda 0x5e37580a1002d 0x6e14f801b11c1 0x83417c80e100e1) (w 0x63c1e9819f0936 0x4400d84050006 0xb0448f400386be 0x2abc0198bb9044e)) (q (w 0x2724292852b0b3e 0x140c1f687668037 0xc041788459027e 0x24400d85ab0ad6) (w 0x4011818f0bda 0x141a688eb053e 0x1600080110006 0x124c63e80eb02e9))) (q (q (w 0x16341f08bf706c2 0x14a450d81230ad6 0x6e000818f0bda 0x149453d80c50629) (w 0x309a00ec18f0bda 0x2abc60f8047043e 0x15f41ff823d01ee 0x63c1c085ed15c6)) (q (w 0x7401d800f801e 0x17b41c080050036 0x63c0d680110006 0x24ec578400591de) (w 0xd2200ec0011392 0xac23a83c508f6 0x14202801d00d6 0xd7c00880030bda))))) (q (q (q (q (w 0x1ca002c0190007 0x70c0d6800d091a 0x6c007400d8002 0x14ac5ec800d11de) (w 0x6b40018005012e 0x5ea007c0010022 0x3c463806b05e2 0x6b400280970a56)) (q (w 0x1600185ed0022 0xc00284991081 0x5c45d82ae8007 0x224423380910596) (w 0x1fec42d882f10fe 0x24d4099400591d6 0x20bc0a283731306 0x14c42ee87be801f))) (q (q (w 0x176c0488125001e 0xeac1a682e711d6 0x1200cc0010c86 0x6b431f802f128a) (w 0x1fe2002c0010006 0x114002801b8002 0x80c0ce87f6800b 0x16002835e803b)) (q (w 0x2d411983d909d5 0x3c00c87bf004e 0x7c14f86410122 0xc29483f717ca) (w 0x141a688eb0bce 0x1efa00cc0010022 0x190404880b5001e 0x2f9400f829f09d6)))) (q (q (q (w 0x643d4813d1392 0x14001834d11d6 0x232a00cc0010022 0x1efc28d813f03f2) (w 0x119c007898f0ba6 0x151432080910596 0x12c475801f053e 0x6400880050006)) (q (w 0xc4005400f86be 0x4c33783930326 0xef42758163085e 0xa2421e88cb166a) (w 0x57c0e184c301ea 0x2e00082df0a56 0x2dac20e83ed0ea9 0x170447580910596))) (q (q (w 0x151444683750096 0x19044a1829f1296 0x2c00680150a56 0x3c16f852b07ee) (w 0xc0d68011000a 0x3c00a88e50002 0x1f2001c8ef0036 0x433a400583f6)) (q (w 0x360008a3e8017 0x42b783df0925 0x46030887a801f 0x142a009c0010add) (w 0x40df40198002 0x9e00081c08047 0x6f2014c0010375 0x457e402b8002)))))) (q (q (q (q (q (w 0xd60008bac8063 0x1c8a01dc0011315 0x4335403d8002 0x10e0008628807f) (w 0x12c2022c0011849 0x440940478002 0x14600086468097 0xda02ac00102e1)) (q (w 0x43bf40378002 0x17600086b280b3 0xc8a030c001160d 0x406540658002) (w 0x19e15480b28003 0x23aa035c23911d5 0xbb4475406d813e 0x1c661888ea80df))) (q (q (w 0x2982039c5a711d5 0x14447540778552 0x156154805480a3 0xd6a03cc2a90139) (w 0x164475407b8552 0x1f6154828280b3 0x23aa03fc2a903d1 0x2ac4754081820e)) (q (w 0x21e5b188ea810b 0x77c0aa81110051 0x20b40d588208117 0x21404581e4811b) (w 0x72042c06d0386 0xc4a6401d840a 0x121c49c804a8117 0x1f6a025c8ef0bc2)))) (q (q (q (w 0x1f5c3e9845f0cae 0x14c00187cb0f9a 0x45c02c40038036 0x77440d80c680b3) (w 0x23e029835f0036 0x1dea049c01b053d 0x20c044802303e2 0x5e4458872706fa)) (q (w 0x6c41784db011a 0x117c00182cb003e 0x14c1af808f0126 0x35409f884e811b) (w 0x940418023004e 0x5c45d86dd11e2 0x19043fd82eb111a 0x7c046800d0596))) (q (q (w 0x14c1af80930006 0x99c05d88cc802f 0xdc42df86bf04c2 0x328400e85270626) (w 0x15fc37986d512fe 0x5fc0bc87270e42 0x45c5fc81ab1826 0x23c049845f002e)) (q (w 0xb2c00f800303ba 0x23842a2805306be 0x2b144c388e68007 0x1da419a40178596) (w 0x1f9c37582270dba 0x7613382cb1942 0x4c07e83bb00c9 0x14ac0ad800f042e))))) (q (q (q (q (w 0x10c1b1400f83de 0x4e0fa81690bf6 0xa403d806300cd 0x14ac0ad8a1f025a) (w 0x17c01e402383de 0x960f980fd00c2 0xdb41b9800505a9 0x223400b801d1286)) (q (w 0x7c14f85430c82 0x252c477801b0026 0xc029808b06be 0x3c16a4005801a) (w 0x22dc00e887706e6 0x19042318089111a 0x1400f829f050e 0xd7c165894b001a))) (q (q (w 0x14c001801b11de 0x3c2001c5450116 0x16402888a90536 0x160e18043010a) (w 0x3e023803f06c5 0xd6432080010065 0x99c4c986cf1266 0x5a411381210022)) (q (w 0x20c02f8363006a 0x3c40228061027e 0x3c00a804b000a 0x23bc04581c30086) (w 0x1bc04340018006 0x204035806d00e2 0x22002c95900e6 0x23bc04580010026)))) (q (q (q (w 0x22c01280008013 0x30b401e401191de 0xc2459a84eb07ce 0x315403f4017923a) (w 0x190414f89430296 0x22243ce80170066 0x14004801106be 0x10c00780010026)) (q (w 0x22c00a81c30036 0x33a000c00311de 0x400180150c82 0x16477808b004a) (w 0x190414381e30f45 0x54000800506be 0x235a000c02f0006 0x7941508043007e))) (q (q (w 0x17400740038386 0x261c38000800b 0x2007c1650001 0x5ac000401182de) (w 0x5e0ac80008027 0x200ec1670001 0x124000401f86d6 0x9e1c58000804b)) (q (w 0x2014c3030001 0x2e940004033860a 0xf61c48000806b 0x201fc38d0001) (w 0x10ec0004047872a 0x12e20b80008093 0x2028c4150001 0x11040004059930a))))))) (q (q (q (q (q (w 0x17e1a8800080bb 0x2030c4230001 0xdc000405580aa 0x18e2ce8000806f) (w 0x2032c4350001 0x281c000406787e6 0x1b617f800080d7 0x201cc0390001)) (q (w 0xc64000406f80fa 0x1ce5c5800080e3 0x2016c02d0001 0x15c000407580ea) (w 0x6027800080af 0x13e446888b112d 0x13c42d849f1119 0xe00180f0809f))) (q (q (w 0x16400480270ded 0x64034801e8013 0xc01640198076 0x70c0158031008a) (w 0xd40ec87928007 0x7600e80130092 0x14c36f810100c9 0x89c01e401f806e)) (q (w 0x1b4402982cb0562 0x14c00f80910d62 0x9e020801f806e 0x9c00a864105a5) (w 0xb64a6825711de 0x94039811b00c9 0xd62c4803c8063 0x33201dc03f00bd)))) (q (q (q (w 0x10b41108079009a 0xec2a38399076e 0xac17881990402 0x1dc02d801900ba) (w 0x1c014829900d2 0x44018807300d6 0x23bc012802d00a6 0x41198062800f)) (q (w 0x1c4778071007a 0x6603288ee8003 0x840258005050d 0x9840c6800b0b12) (w 0x280c1b6801300a2 0x1c400c811d00ce 0x9412b802d0002 0x1c02988ef006e))) (q (q (w 0x3c400b80028003 0xbc477802d0002 0x1cc03482708003 0xe01280110062) (w 0x14414382610319 0x250450184ff0026 0x12942c480470066 0x1bc1b6800300e2)) (q (w 0xe4036800d0612 0xdc12b802d0016 0xe000805311de 0xe643f382270041) (w 0xa641b68023054e 0x1ac02a897704c2 0x94008803100e6 0x24ba002c00d00a6))))) (q (q (q (w 0xc0028071006a 0x44778257005a 0xac14c80768003 0xe029805100c2) (w 0x5c00e804310f1 0x40e1800d0006 0xb412b88ef005e 0x9c12b40018036)) (q (w 0x23ec32b400391de 0x10e43ed802f0fae 0x1f2c3e98053006e 0x52001c8ef0006) (w 0x1512001c003091e 0x164778257003e 0x1e007800900c1 0xb2c0278739055d))) (q (q (w 0x1c12b85450c82 0x1d402b803f04c2 0x140e1801505be 0xc21c8001005e) (w 0xdc0298091001a 0x192001c94d11de 0x400188ef022e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h92 h95 h96 h97 h107 h114 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z829 u96 96),Z1887,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z296 u66 66),Z4140,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1071,Z2051,Z3328⟩,⟨Z512,Z1274,Z2317,Z3661⟩,⟨Z671,Z1515,(R u34 (R u18 Z2560 18) 34),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z907 82),(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z335,(R u82 Z1115 82),Z2100,Z3434⟩,⟨(R Z564 u107 107),(R u82 Z1323 82),Z2344,Z3761⟩,⟨Z718,(R (R Z1629 u31 31) u64 64),(R u115 Z2680 115),Z3935⟩⟩,⟨⟨⟨Z175,(R (R Z4077 u96 96) u124 124),Z175,Z175⟩,Z970,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3024 59) 63)⟩,⟨Z391,Z1182,(R u98 Z2160 98),Z3496⟩,⟨Z619,Z1400,Z2374,Z3813⟩,⟨(R Z776 u95 95),(R Z1770 u51 51),Z2755,Z3960⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4115 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,Z2020,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z437 65),Z1218,Z2235,Z3594⟩,⟨Z652,Z1481,Z2462,Z3868⟩,⟨Z793,(R u98 Z1837 98),(R Z2804 u114 114),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z840 1) 18),Z1894,Z2901⟩,⟨⟨Z310,Z4151,Z310,Z310⟩,(R u18 Z1077 18),Z2055,Z3341⟩,⟨Z525,Z1285,(R Z2327 u125 125),Z3684⟩,⟨Z692,Z1533,(R u115 Z2633 115),Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z941 u51 51),(R u98 Z1937 98),Z2966⟩,⟨Z342,Z1129,Z2117,Z3456⟩,⟨Z588,(R Z1337 u92 92),Z2358,Z3765⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨Z187,Z4083,Z187,Z187⟩,(R u18 Z974 18),Z1997,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z400,Z1190,(R u59 Z2178 59),Z3506⟩,⟨Z624,Z1407,(R u127 Z2411 127),Z3826⟩,⟨Z780,Z1799,Z2776,Z3965⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4121 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1048,Z2028,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R Z1230 u96 96),Z2267,Z3613⟩,⟨Z657,(R (R Z1497 u95 95) u125 125),Z2470,Z3878⟩,⟨Z797,(R u98 Z1841 98),(R u127 Z2840 127),(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4035 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z866 65) 82),(R Z1901 u97 97),(R Z2910 u128 128)⟩,⟨⟨Z320,(R Z4163 u124 124),Z320,Z320⟩,(R u18 Z1089 18),Z2059,Z3372⟩,⟨Z539,(R u18 Z1297 18),Z2331,Z3733⟩,⟨Z702,Z1545,(R (R u115 Z2645 115) u123 123),Z3919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,(R u98 Z1944 98),Z2997⟩,⟨Z348,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3464⟩,⟨Z600,(R u59 Z1361 59),Z2363,Z3794⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1715 34),Z2733,Z3949⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4103 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z985 18),Z2007,(R u59 Z3075 59)⟩,⟨Z404,Z1197,(R u59 Z2186 59),Z3540⟩,⟨Z633,Z1418,(R u127 Z2424 127),Z3831⟩,⟨Z784,(R u34 Z1813 34),Z2782,Z3971⟩⟩,⟨⟨⟨Z262,Z4125,Z262,Z262⟩,Z1057,Z2040,(R Z3229 u128 128)⟩,⟨(R u65 Z452 65),Z1259,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z663,Z1502,(R Z2486 u128 128),Z3896⟩,⟨Z808,Z1866,(R u127 Z2847 127),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z901 82),(R u34 Z1910 34),Z2947⟩,⟨Z331,(R u82 Z1107 82),Z2065,Z3395⟩,⟨Z546,(R u18 Z1305 18),Z2339,Z3741⟩,⟨Z713,(R Z1552 u96 96),Z2665,(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4069 u96 96),Z141,Z141⟩,(R u115 Z961 115),Z1958,(R (R Z3013 u114 114) u124 124)⟩,⟨Z378,(R Z1177 u95 95),(R u98 Z2152 98),Z3489⟩,⟨(R Z614 u92 92),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2368,Z3803⟩,⟨(R Z771 u95 95),(R u98 Z1736 98),(R Z2748 u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4110,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1000 82),Z2011,Z3091⟩,⟨(R u1 Z411 1),Z1211,Z2228,Z3560⟩,⟨Z647,(R (R Z1471 u31 31) u61 61),Z2446,Z3854⟩,⟨Z789,(R u98 Z1827 98),Z2793,Z3978⟩⟩,⟨⟨⟨Z276,Z4132,Z276,Z276⟩,Z1064,Z2044,Z3318⟩,⟨Z497,Z1267,Z2306,Z3633⟩,⟨Z667,Z1510,(R u115 Z2525 115),Z3901⟩,⟨Z816,Z1877,Z2859,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4017,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z833 1) 18),Z1888,Z2891⟩,⟨⟨Z300,Z4143,Z300,Z300⟩,Z1072,Z2052,Z3335⟩,⟨Z513,Z1277,(R Z2323 u125 125),Z3663⟩,⟨Z680,Z1516,(R u34 (R u18 Z2561 18) 34),Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4054 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z910 82),(R u34 Z1923 34),(R (R Z2961 u123 123) u125 125)⟩,⟨Z336,(R u82 Z1120 82),Z2109,Z3439⟩,⟨Z565,(R u82 Z1331 82),Z2345,Z3762⟩,⟨Z719,(R (R Z1630 u31 31) u64 64),Z2692,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z176,(R Z4078 u96 96),Z176,Z176⟩,(R u18 Z971 18),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3025 59) 63)⟩,⟨Z392,Z1184,(R u98 Z2161 98),Z3498⟩,⟨Z620,Z1401,Z2375,Z3816⟩,⟨Z777,(R u115 Z1778 115),Z2756,Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4116 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1027,Z2021,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z440 65),Z1224,Z2240,Z3595⟩,⟨Z653,(R Z1494 u95 95),Z2463,Z3873⟩,⟨Z794,(R u98 Z1838 98),(R Z2805 u114 114),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z859 65) 82),Z1898,(R Z2906 u128 128)⟩,⟨⟨Z314,Z4158,Z314,Z314⟩,(R u18 Z1081 18),Z2056,Z3352⟩,⟨Z529,Z1288,(R Z2328 u125 125),Z3686⟩,⟨Z694,Z1534,(R u115 Z2636 115),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,Z948,(R u98 Z1938 98),Z2977⟩,⟨Z343,(R Z1150 u31 31),(R u34 Z2128 34),Z3460⟩,⟨Z590,Z1341,Z2359,Z3773⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4093,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z981 18),Z2002,(R u59 (R Z3042 u51 51) 59)⟩,⟨Z401,Z1191,(R u59 Z2180 59),Z3517⟩,⟨Z628,Z1411,(R u127 Z2416 127),Z3827⟩,⟨Z781,(R u34 Z1810 34),Z2778,(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z244,(R (R Z4122 u107 107) u124 124),Z244,Z244⟩,Z1051,Z2029,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R Z1232 u96 96),(R (R Z2273 u107 107) u124 124),Z3614⟩,⟨Z658,(R (R Z1499 u95 95) u125 125),(R Z2482 u128 128),Z3879⟩,⟨Z804,Z1850,(R u127 Z2841 127),(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4038,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z891 18),(R Z1903 u97 97),(R Z2911 u128 128)⟩,⟨⟨Z328,Z4164,Z328,Z328⟩,(R u18 Z1093 18),Z2060,Z3375⟩,⟨Z541,(R u18 Z1299 18),Z2332,Z3735⟩,⟨Z703,Z1546,(R (R u115 Z2646 115) u123 123),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4065 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u115 Z952 115),(R u98 Z1948 98),Z2998⟩,⟨Z349,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3465⟩,⟨Z606,Z1381,Z2364,Z3799⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1716 34),Z2736,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4104,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z986 18),Z2008,(R u59 Z3079 59)⟩,⟨Z405,Z1199,(R u59 Z2190 59),Z3542⟩,⟨Z634,Z1447,(R u127 Z2428 127),Z3832⟩,⟨Z785,(R u34 Z1814 34),Z2783,Z3972⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4128,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1058,Z2041,(R u127 Z3260 127)⟩,⟨Z455,Z1262,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z664,Z1503,(R Z2487 u128 128),Z3897⟩,⟨Z810,Z1867,(R u127 (R u115 Z2849 115) 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z902 82),(R u34 Z1911 34),Z2948⟩,⟨Z332,(R u82 Z1108 82),Z2076,Z3397⟩,⟨Z550,(R u18 Z1306 18),Z2341,Z3756⟩,⟨Z715,Z1617,Z2666,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4070 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u115 Z962 115),Z1962,(R (R Z3015 u114 114) u124 124)⟩,⟨Z380,(R Z1179 u95 95),(R u98 Z2154 98),Z3491⟩,⟨(R Z616 u92 92),(R (R Z1393 u95 95) u123 123),Z2369,Z3806⟩,⟨(R Z773 u95 95),(R u98 Z1739 98),(R Z2750 u125 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4112 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1008 82),Z2013,Z3177⟩,⟨(R u1 Z417 1),Z1212,Z2229,Z3582⟩,⟨Z648,(R (R Z1473 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3857⟩,⟨Z790,(R u98 Z1828 98),Z2794,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z281,Z4136,Z281,Z281⟩,Z1065,Z2045,Z3319⟩,⟨Z498,Z1268,Z2307,Z3639⟩,⟨Z668,Z1512,(R (R Z2539 u97 97) u114 114),Z3902⟩,⟨Z818,Z1880,(R (R Z2880 u55 55) u64 64),(R Z4013 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4019 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z836 1) 18),Z1892,Z2897⟩,⟨⟨Z308,Z4145,Z308,Z308⟩,Z1074,Z2053,Z3337⟩,⟨Z519,Z1280,(R Z2325 u125 125),Z3680⟩,⟨Z681,Z1525,(R u115 Z2624 115),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z340,(R u82 Z1121 82),(R (R Z2112 u97 97) u107 107),Z3451⟩,⟨Z574,(R u82 Z1332 82),Z2356,Z3763⟩,⟨Z720,(R (R Z1631 u31 31) u64 64),(R (R Z2699 u114 114) u124 124),Z3940⟩⟩,⟨⟨⟨Z184,Z4079,Z184,Z184⟩,(R u18 Z972 18),Z1985,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z398,Z1187,(R u98 Z2163 98),Z3500⟩,⟨Z621,Z1404,Z2377,Z3817⟩,⟨Z778,(R u115 Z1791 115),Z2757,Z3963⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4119 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1032,Z2025,Z3220⟩,⟨(R u65 Z441 65),Z1227,Z2242,Z3596⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),Z2465,Z3874⟩,⟨Z795,(R u98 Z1839 98),(R u127 Z2834 127),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4033,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z862 65) 82),(R Z1899 u97 97),(R Z2907 u128 128)⟩,⟨⟨Z317,(R Z4160 u124 124),Z317,Z317⟩,(R u18 Z1083 18),Z2057,Z3353⟩,⟨Z530,(R u18 Z1290 18),Z2329,Z3688⟩,⟨Z695,Z1535,(R (R u115 Z2641 115) u123 123),Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,Z949,(R u98 Z1942 98),Z2978⟩,⟨Z345,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3462⟩,⟨Z595,Z1349,Z2361,Z3774⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3945⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4099 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z982 18),Z2005,(R u59 Z3073 59)⟩,⟨Z402,Z1192,(R u59 Z2184 59),Z3536⟩,⟨Z630,Z1412,(R u127 Z2418 127),Z3829⟩,⟨Z782,(R u34 Z1811 34),Z2779,Z3969⟩⟩,⟨⟨⟨Z247,(R Z4123 u107 107),Z247,Z247⟩,Z1052,Z2031,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R Z1233 u96 96),Z2276,Z3615⟩,⟨Z659,Z1500,(R Z2484 u128 128),Z3881⟩,⟨Z805,Z1852,(R u127 (R u115 Z2843 115) 127),Z3997⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4039 u107 107),Z88,Z88⟩,(R u18 Z894 18),(R Z1904 u97 97),Z2912⟩,⟨⟨Z329,(R Z4165 u124 124),Z329,Z329⟩,(R u18 Z1095 18),Z2063,Z3378⟩,⟨Z543,(R u18 Z1302 18),Z2333,Z3738⟩,⟨Z704,(R Z1547 u96 96),Z2647,Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4067 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z953 115),(R u98 Z1950 98),Z3001⟩,⟨Z352,Z1156,(R u98 Z2148 98),Z3467⟩,⟨(R Z612 u92 92),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2365,Z3800⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2739,Z3951⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4105,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z997 82),Z2009,(R u59 Z3080 59)⟩,⟨Z406,Z1200,(R Z2192 u47 47),Z3543⟩,⟨Z645,(R (R Z1469 u31 31) u61 61),(R Z2430 u107 107),Z3848⟩,⟨Z786,(R u34 Z1815 34),Z2787,Z3976⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4129,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1059,Z2042,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z486,Z1264,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z665,Z1504,Z2488,Z3899⟩,⟨Z812,Z1874,(R u127 (R u115 Z2850 115) 127),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4048 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z903 82),(R u34 Z1917 34),Z2958⟩,⟨Z333,(R u82 Z1109 82),Z2083,Z3399⟩,⟨Z555,(R u82 Z1319 82),Z2342,Z3758⟩,⟨Z716,Z1620,(R Z2671 u51 51),Z3930⟩⟩,⟨⟨⟨Z172,(R Z4074 u96 96),Z172,Z172⟩,(R u115 Z963 115),(R (R Z1979 u47 47) u55 55),(R (R Z3017 u114 114) u124 124)⟩,⟨Z382,(R Z1180 u95 95),(R u98 Z2157 98),Z3493⟩,⟨(R Z617 u92 92),Z1395,Z2370,Z3808⟩,⟨(R Z774 u95 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2752 u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4113,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1009 82),Z2016,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u1 Z423 1),Z1214,Z2230,Z3589⟩,⟨Z650,Z1478,(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨Z791,(R u98 Z1829 98),Z2799,Z3980⟩⟩,⟨⟨⟨Z287,Z4137,Z287,Z287⟩,Z1069,Z2046,Z3325⟩,⟨(R Z509 u66 66),Z1271,Z2309,Z3641⟩,⟨Z669,Z1513,(R u34 (R u18 Z2551 18) 34),(R Z3903 u96 96)⟩,⟨Z821,Z1881,(R (R Z2881 u55 55) u64 64),(R Z4014 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4023 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z838 1) 18),Z1893,Z2898⟩,⟨⟨Z309,(R Z4149 u124 124),Z309,Z309⟩,Z1076,Z2054,Z3339⟩,⟨Z524,Z1282,(R Z2326 u125 125),Z3682⟩,⟨Z691,Z1532,(R u115 Z2630 115),Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z917,(R u98 Z1936 98),Z2965⟩,⟨Z341,Z1126,(R (R Z2116 u97 97) u107 107),Z3452⟩,⟨Z581,(R u82 Z1334 82),Z2357,Z3764⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),Z2700,Z3941⟩⟩,⟨⟨⟨Z185,(R Z4081 u107 107),Z185,Z185⟩,(R u18 Z973 18),Z1989,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z399,Z1189,(R u59 Z2173 59),Z3505⟩,⟨Z622,Z1406,Z2381,Z3823⟩,⟨Z779,(R (R Z1794 u97 97) u107 107),Z2762,Z3964⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4120 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1038,Z2026,Z3222⟩,⟨(R u65 Z443 65),(R Z1229 u96 96),Z2262,Z3602⟩,⟨Z656,(R (R Z1496 u95 95) u125 125),Z2466,Z3875⟩,⟨Z796,(R u98 Z1840 98),(R u127 (R u115 Z2837 115) 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z864 65) 82),(R Z1900 u97 97),(R Z2909 u128 128)⟩,⟨⟨Z318,Z4161,Z318,Z318⟩,(R u18 Z1087 18),Z2058,Z3359⟩,⟨Z531,(R u18 Z1293 18),Z2330,Z3719⟩,⟨Z701,Z1536,(R (R u115 Z2642 115) u123 123),Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4063 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z950 115),(R u98 Z1943 98),Z2989⟩,⟨Z347,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3463⟩,⟨Z596,(R u59 Z1350 59),Z2362,Z3793⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1714 34),(R (R Z2726 u55 55) u61 61),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,(R u18 Z984 18),Z2006,(R u59 Z3074 59)⟩,⟨Z403,Z1196,Z2185,Z3538⟩,⟨Z632,Z1413,(R u127 Z2422 127),Z3830⟩,⟨Z783,(R u34 Z1812 34),Z2781,(R Z3970 u107 107)⟩⟩,⟨⟨⟨Z249,Z4124,Z249,Z249⟩,Z1053,Z2039,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1235,(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨Z660,Z1501,(R Z2485 u128 128),Z3895⟩,⟨Z807,Z1854,(R u127 Z2846 127),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R u59 Z2914 59)⟩,⟨⟨Z330,(R Z4167 u124 124),Z330,Z330⟩,(R u82 Z1103 82),Z2064,Z3380⟩,⟨Z544,(R u18 Z1303 18),Z2336,Z3739⟩,⟨Z706,(R Z1548 u96 96),Z2664,Z3924⟩⟩,⟨⟨⟨Z139,(R (R Z4068 u96 96) u107 107),Z139,Z139⟩,Z960,Z1955,Z3010⟩,⟨Z377,Z1161,(R u98 Z2151 98),Z3488⟩,⟨Z613,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2367,Z3801⟩,⟨Z757,(R u98 Z1735 98),(R Z2747 u125 125),Z3952⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z999 82),Z2010,(R u59 Z3081 59)⟩,⟨(R u1 Z408 1),Z1202,Z2224,Z3553⟩,⟨Z646,(R (R Z1470 u31 31) u61 61),Z2435,Z3849⟩,⟨Z787,(R u98 Z1826 98),Z2788,Z3977⟩⟩,⟨⟨⟨Z275,(R Z4131 u124 124),Z275,Z275⟩,Z1063,Z2043,Z3317⟩,⟨Z488,Z1265,Z2304,Z3632⟩,⟨Z666,Z1507,(R Z2512 u51 51),Z3900⟩,⟨Z814,Z1875,(R u127 Z2852 127),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4050 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z906 82),(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z334,(R u82 Z1113 82),Z2096,Z3432⟩,⟨(R Z560 u107 107),(R u82 Z1322 82),Z2343,Z3759⟩,⟨Z717,(R (R Z1628 u31 31) u64 64),(R u115 Z2679 115),Z3931⟩⟩,⟨⟨⟨Z173,(R Z4075 u96 96),Z173,Z173⟩,Z964,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z386,(R Z1181 u95 95),(R u98 Z2158 98),Z3495⟩,⟨Z618,Z1399,Z2371,Z3809⟩,⟨(R Z775 u95 95),Z1746,Z2753,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4114 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1021 u92 92),Z2019,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z434 65),Z1215,Z2233,Z3591⟩,⟨Z651,Z1479,(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨Z792,(R u98 Z1836 98),(R Z2802 u114 114),Z3985⟩⟩,⟨⟨⟨Z288,(R Z4139 u124 124),Z288,Z288⟩,Z1070,Z2047,Z3327⟩,⟨(R Z510 u66 66),Z1273,Z2315,Z3649⟩,⟨Z670,Z1514,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨(R Z827 u96 96),Z1886,(R (R Z2883 u55 55) u64 64),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
