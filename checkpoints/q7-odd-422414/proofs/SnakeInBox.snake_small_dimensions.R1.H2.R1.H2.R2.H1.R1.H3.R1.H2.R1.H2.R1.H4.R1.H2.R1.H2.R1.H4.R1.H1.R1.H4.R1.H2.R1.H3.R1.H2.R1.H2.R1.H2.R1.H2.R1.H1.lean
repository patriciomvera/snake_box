import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12282388647) (lf 128108608643271) (lf 10603487262)) (node (lf 12013723795) (lf 35737953509409) (lf 139104933028083) (lf 136351656640566)) (node (lf 35736342749201) (lf 44535523106831) (lf 3260709) (lf 16912449637)) (node (lf 102815948431499) (lf 1540278906820018198) (lf 3285391) (lf 102815948431499))) (node (node (lf 10134610055) (lf 136901614297257) (lf 136904835915977) (lf 136350046027806)) (node (lf 47832447049751) (lf 1876181) (lf 1693419987324829752) (lf 113262583201856)) (node (lf 123708011454621) (lf 62128917192781) (lf 3522871) (lf 138555109113976)) (node (lf 11879702695) (lf 66526963769369) (lf 3187075) (lf 11879702695))) (node (node (lf 13624500363) (lf 12550824091) (lf 139104396091597) (lf 1335402)) (node (lf 87421711769739) (lf 127008023044231) (lf 8389566525) (lf 123159127523406)) (node (lf 1417385) (lf 132505178579089) (lf 3162439) (lf 1417385)) (node (lf 132503030800529) (lf 1654938) (lf 133050571571216) (lf 132503030800529))) (node (node (lf 113811198697607) (lf 139101174472861) (lf 132506990543024) (lf 11677810734)) (node (lf 51131384569877) (lf 15638077641) (lf 3514795) (lf 138552827412566)) (node (lf 1384489) (lf 133605092909203) (lf 3539287) (lf 1384489)) (node (lf 4094107701) (lf 1859683) (lf 16241279000) (lf 4094107701)))) (node (node (node (lf 1204363) (lf 1515577) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 14161436819) (lf 12953460897) (lf 139104664576181) (lf 113262180548666)) (node (lf 35736342732825) (lf 1504245711217672206) (lf 3309863) (lf 133056342933606)) (node (lf 4094042157) (lf 118761685926038) (lf 3482023) (lf 4094042157))) (node (node (lf 13355901063) (lf 1116998273120780468) (lf 136905372803241) (lf 12215148598)) (node (lf 118209782145159) (lf 98530627489893313900199942) (lf 136905574121656) (lf 15369502784)) (node (lf 319523) (lf 101553901283135817486237712) (lf 3375425) (lf 319523)) (node (lf 35737416622121) (lf 136904298930391) (lf 9663873040) (lf 35737416622121))) (node (node (lf 25840603766799) (lf 35738221977629) (lf 1135037413527748780) (lf 16241680498)) (node (lf 12550643867) (lf 1646665) (lf 16980541628) (lf 131955220676686)) (node (lf 1876141) (lf 132506252353681) (lf 3359055) (lf 1876141)) (node (lf 92487031319405306755432466) (lf 68725987057741) (lf 10603446296) (lf 92487031319405306755432466))) (node (node (lf 97317584773263) (lf 1581243) (lf 7852679219) (lf 138550143057966)) (node (lf 1288047087694594070) (lf 13893214411) (lf 3424537) (lf 15033253984)) (node (lf 3288670217) (lf 7852433491) (lf 3440993) (lf 3288670217)) (node (lf 12416622771) (lf 827491) (lf 10940022812) (lf 12416622771)))) (node (node (node (lf 1105927) (lf 66524816023607) (lf 66528037642343) (lf 117658348077086)) (node (lf 1237015) (lf 581699) (lf 9298276040563618513076) (lf 15369453626)) (node (lf 35736342700049) (lf 114363102445710) (lf 3522863) (lf 16241279082)) (node (lf 15906349229) (lf 66526426882133) (lf 3309941) (lf 15906349229))) (node (node (lf 1138699) (lf 4094124083) (lf 9150634525732254580904) (lf 12886237248)) (node (lf 84628054252200188107210772) (lf 127007486189767) (lf 1024107) (lf 133053792796736)) (node (lf 1368227) (lf 123709085573321) (lf 3522881) (lf 1368227)) (node (lf 62126769446957) (lf 1008925627905638600) (lf 100065222246416) (lf 62126769446957))) (node (node (lf 25840603750407) (lf 68723839311901) (lf 1657386792527921200) (lf 100067235512366)) (node (lf 10671579275) (lf 7047094345) (lf 3195139) (lf 123159664394326)) (node (lf 30239724216359) (lf 1728595) (lf 3211601) (lf 30239724216359)) (node (lf 133603213631667) (lf 1843297) (lf 12482723864) (lf 133603213631667))) (node (node (lf 1812111379) (lf 1532087) (lf 133605898215603) (lf 117659958689846)) (node (lf 1318945) (lf 1679437) (lf 3359007) (lf 138553498501216)) (node (lf 15637749927) (lf 14564368595) (lf 3539297) (lf 15637749927)) (node (lf 16443220149) (lf 1908965) (lf 105563585773596) (lf 16443220149)))) (node (node (node (lf 2617434119) (lf 35737953443865) (lf 108807456308923179341512744) (lf 126454441230366)) (node (lf 47832447000599) (lf 1679561) (lf 66527500640313) (lf 133053390143546)) (node (lf 123705863954589) (lf 53331750412361) (lf 3326259) (lf 136355548954736)) (node (lf 1360113478899417126) (lf 66526426882073) (lf 3424633) (lf 1360113478899417126))) (node (node (lf 10403045515) (lf 3959775259) (lf 7181459531) (lf 15033172003)) (node (lf 32437673631771) (lf 127007083520135) (lf 876603) (lf 868419)) (node (lf 10773348927599370633250) (lf 123709085573265) (lf 3227973) (lf 10773348927599370633250)) (node (lf 132503030849681) (lf 1117015867454554312) (lf 117657408552976) (lf 132503030849681))) (node (node (lf 113809185431687) (lf 139100906021037) (lf 132507057856689) (lf 117659421818926)) (node (lf 6862900449933387776138) (lf 14027399367) (lf 3326211) (lf 14362165334)) (node (lf 127005338443943) (lf 16309199059) (lf 3359063) (lf 127005338443943)) (node (lf 8929043885775664726162) (lf 15101264080) (lf 15033171992) (lf 8929043885775664726162))) (node (node (lf 3422773267) (lf 1499295) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 53328528793629) (lf 13758980237) (lf 3522847) (lf 16107044965)) (node (lf 15637749897) (lf 1761367) (lf 3457383) (lf 15637749897)) (node (lf 1396146674501828630) (lf 57731273252903) (lf 131951865233436) (lf 1396146674501828630))))) (node (node (node (node (lf 1138823) (lf 12282388631) (lf 127008828350631) (lf 10940039198)) (node (lf 14161207443) (lf 1441187618913452064) (lf 136905641320661) (lf 138550679928886)) (node (lf 53328528793617) (lf 1504246261309063238) (lf 3309861) (lf 16913309820)) (node (lf 783720904639398026) (lf 119311441748167) (lf 3375473) (lf 783720904639398026))) (node (node (lf 11208351879) (lf 136902151184565) (lf 136904835915945) (lf 138549069316126)) (node (lf 118208171532435) (lf 125358554317000) (lf 136905641238745) (lf 117660629778496)) (node (lf 123708011454609) (lf 62128917192777) (lf 3244349) (lf 123708011454609)) (node (lf 792729753094504590) (lf 123709622509781) (lf 3219847) (lf 792729753094504590))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 139104396091565) (lf 16107044899)) (node (lf 10671595675) (lf 963883583378350214) (lf 139104664527037) (lf 13825253454)) (node (lf 1482921) (lf 132506252353737) (lf 3211591) (lf 1482921)) (node (lf 132504104607889) (lf 14094516378) (lf 136349106503696) (lf 132504104607889))) (node (node (lf 113811198828687) (lf 139100905971869) (lf 132506722107568) (lf 131953073193006)) (node (lf 103914654638235) (lf 15638143177) (lf 3547567) (lf 15033213024)) (node (lf 3288670247) (lf 16309182611) (lf 3244381) (lf 3288670247)) (node (lf 4094074901) (lf 106994141370980030466244642) (lf 16643981336) (lf 4094074901)))) (node (node (node (lf 1335435) (lf 35737953558581) (lf 127558852591782) (lf 105563719991326)) (node (lf 29139004497941) (lf 106115557171377) (lf 139104933028053) (lf 117660227125306)) (node (lf 53328528777241) (lf 114363102478534) (lf 3326247) (lf 136354877866086)) (node (lf 15906218155) (lf 118761685827734) (lf 3506545) (lf 15906218155))) (node (node (lf 13356032135) (lf 1116998273120780456) (lf 132506789159081) (lf 12482723875)) (node (lf 819742003734659206) (lf 98531217785703672605851654) (lf 136905573990584) (lf 126456722931776)) (node (lf 352291) (lf 123709085573325) (lf 3440961) (lf 352291)) (node (lf 35737416622097) (lf 136903762043081) (lf 85771570872336) (lf 35737416622097))) (node (node (lf 43432789811215) (lf 68723839311925) (lf 1974385) (lf 16644333688)) (node (lf 102815008776339) (lf 5436416071) (lf 16980476092) (lf 133054732320846)) (node (lf 1876149) (lf 8855446076609906966728) (lf 3440975) (lf 1876149)) (node (lf 133602945179827) (lf 53332555702301) (lf 1335320) (lf 133602945179827))) (node (node (lf 6493974569610265067656) (lf 1581239) (lf 134706483716307) (lf 102266795671606)) (node (lf 1288047087694594062) (lf 13758980235) (lf 3490073) (lf 131956428636256)) (node (lf 7046832169) (lf 7852466261) (lf 3473761) (lf 7046832169)) (node (lf 12685058227) (lf 860261) (lf 95667980976156) (lf 12685058227)))) (node (node (node (lf 1006706695) (lf 66524279136297) (lf 62129454243913) (lf 123155906297886)) (node (lf 17044108140563) (lf 680003) (lf 9150688575524852891828) (lf 126456320278586)) (node (lf 53328528744465) (lf 113813011087502) (lf 3162419) (lf 16643981418)) (node (lf 15906218125) (lf 66526963769431) (lf 3342709) (lf 15906218125))) (node (node (lf 1812062219) (lf 4094124075) (lf 9150666052578913616040) (lf 13825064995)) (node (lf 84628054252200188107210760) (lf 113812943986823) (lf 1024059) (lf 136352327729216)) (node (lf 1400995) (lf 132505178595529) (lf 3547567) (lf 1400995)) (node (lf 35737416572945) (lf 1117015867454570708) (lf 102264245534736) (lf 35737416572945))) (node (node (lf 43433863667727) (lf 95509714816837451367415836) (lf 1657386792527724592) (lf 102266258800686)) (node (lf 12550660251) (lf 7047159881) (lf 3227907) (lf 14362124374)) (node (lf 56628540203047) (lf 12470512450370236071954) (lf 3162451) (lf 56628540203047)) (node (lf 133602945163411) (lf 1585320401323098144) (lf 12885426200) (lf 133602945163411))) (node (node (lf 3422724115) (lf 1532079) (lf 134156727894226) (lf 123157516910646)) (node (lf 18144022470681) (lf 6241787981) (lf 3440927) (lf 15435874405)) (node (lf 12416589993) (lf 16443416787) (lf 3342691) (lf 12416589993)) (node (lf 1499191) (lf 1941733) (lf 117658213859356) (lf 1499191)))) (node (node (node (lf 4764917767) (lf 66524816023577) (lf 136905372803303) (lf 10604068894)) (node (lf 30238650327059) (lf 1745097) (lf 1693419988130267224) (lf 136351925076026)) (node (lf 123705863954577) (lf 62128917192783) (lf 3359031) (lf 138554572243056)) (node (lf 1360113478899417102) (lf 53332287332377) (lf 3449251) (lf 1360113478899417102))) (node (node (lf 11476787339) (lf 12685107379) (lf 7181459499) (lf 15033720928)) (node (lf 32437673615379) (lf 127008023109831) (lf 1702428836518248506) (lf 16241279043)) (node (lf 1384611) (lf 132505178595473) (lf 3260741) (lf 1384611)) (node (lf 132504104607917) (lf 14161633435) (lf 123154966773776) (lf 132504104607917))) (node (node (lf 113810124972175) (lf 139100906021021) (lf 132507057660081) (lf 123156980039726)) (node (lf 1286173) (lf 14564270279) (lf 3350935) (lf 131955757547606)) (node (lf 127005875314855) (lf 14295916691) (lf 3424599) (lf 127005875314855)) (node (lf 3825639475) (lf 15101264032) (lf 15435874328) (lf 3825639475))) (node (node (lf 5570256915) (lf 1433759) (lf 133605831098546) (lf 12214681654)) (node (lf 18144022437905) (lf 15906513101) (lf 3178789) (lf 16241279077)) (node (lf 1400875) (lf 1540279456911474758) (lf 3211625) (lf 1400875)) (node (lf 1396146674501730326) (lf 1612345848116297798) (lf 133051376877596) (lf 1396146674501730326))))) (node (node (node (node (lf 1204359) (lf 12282290327) (lf 127558852821190) (lf 95668115193886)) (node (lf 12013756563) (lf 1441187618913386528) (lf 136905641320629) (lf 105565599039546)) (node (lf 53330676293663) (lf 1504246261309063182) (lf 3326245) (lf 15435907174)) (node (lf 1417261) (lf 118761685926086) (lf 3441009) (lf 1417261))) (node (node (lf 13355835527) (lf 136902151184553) (lf 128108608430249) (lf 11678277678)) (node (lf 118209782145171) (lf 1630279) (lf 136905641238713) (lf 123158187999296)) (node (lf 864779649745649808) (lf 53331750363153) (lf 3277117) (lf 864779649745649808)) (node (lf 1450033) (lf 136903762043093) (lf 3342715) (lf 1450033))) (node (node (lf 918828892453707914) (lf 1548349) (lf 132507057627309) (lf 16107462768)) (node (lf 10537361555) (lf 1035941177416278150) (lf 16980541676) (lf 126457662455886)) (node (lf 1876137) (lf 123709085524113) (lf 3293511) (lf 1876137)) (node (lf 7084346957107568115856) (lf 68725987057749) (lf 138548129792016) (lf 7084346957107568115856))) (node (node (lf 6420178585566483398790) (lf 139100905906333) (lf 1990771) (lf 133052584837166)) (node (lf 846763051944411276) (lf 8560262142083443769480) (lf 3326217) (lf 15369764960)) (node (lf 3825541159) (lf 1089988771796639890) (lf 3318163) (lf 3825541159)) (node (lf 7852236853) (lf 126459139874978) (lf 16912449560) (lf 7852236853)))) (node (node (node (lf 1335443) (lf 35737953558569) (lf 127008761233574) (lf 10603749406)) (node (lf 46731190542357) (lf 106115557171361) (lf 139104933028021) (lf 123157785346106)) (node (lf 53328528777233) (lf 936862535504150670) (lf 3359023) (lf 138553901154406)) (node (lf 12685025453) (lf 118211594469526) (lf 3539313) (lf 12685025453))) (node (node (lf 9740205152083657170950) (lf 1116998273120764072) (lf 136904835670185) (lf 12483584058)) (node (lf 963870386419851410) (lf 98531217821732469624815622) (lf 136904768684216) (lf 12885770304)) (node (lf 417827) (lf 132505178595533) (lf 3473729) (lf 417827)) (node (lf 62126769446959) (lf 136904298930389) (lf 86871082516496) (lf 62126769446959))) (node (node (lf 43433863553039) (lf 35738221912093) (lf 62129454063665) (lf 16912449571)) (node (lf 10671579283) (lf 7047028807) (lf 3162371) (lf 136353267253326)) (node (lf 1026919682631073954) (lf 8265082710607389065360) (lf 3457359) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 68725987057693) (lf 11677319192) (lf 133603213615283))) (node (node (lf 7674638247921714299016) (lf 1581231) (lf 134706483716275) (lf 105565330604086)) (node (lf 1288047087694561294) (lf 13893197963) (lf 3522841) (lf 133055940280416)) (node (lf 11879653543) (lf 7852499029) (lf 3490145) (lf 11879653543)) (node (lf 16443154611) (lf 958565) (lf 100066027552796) (lf 16443154611)))) (node (node (node (lf 4764803079) (lf 66524279136281) (lf 66527500754985) (lf 10604027934)) (node (lf 30238650343447) (lf 811075) (lf 9298276040562678857908) (lf 12483117114)) (node (lf 53330676293657) (lf 1712209) (lf 3277107) (lf 16912449642)) (node (lf 1433647) (lf 53332287348761) (lf 3252619) (lf 1433647))) (node (node (lf 2885902347) (lf 4094124059) (lf 7315742795) (lf 14362001443)) (node (lf 1269787) (lf 127008023060679) (lf 942187) (lf 138551351017536)) (node (lf 1466531) (lf 114912858284177) (lf 3178821) (lf 1466531)) (node (lf 62126769446953) (lf 1117012018962530504) (lf 105562780467216) (lf 62126769446953))) (node (node (lf 113809185431691) (lf 139101174472891) (lf 1657386792259289136) (lf 105564793733166)) (node (lf 12550627475) (lf 5973286921) (lf 3285391) (lf 15369683030)) (node (lf 88858040197222780681601030) (lf 14430150867) (lf 3277139) (lf 88858040197222780681601030)) (node (lf 133603213598867) (lf 1585320401323032608) (lf 13825064984) (lf 133603213598867))) (node (node (lf 1812127763) (lf 1532063) (lf 134156727894194) (lf 12214640694)) (node (lf 18144022470673) (lf 14027432139) (lf 3473695) (lf 868453)) (node (lf 15637815465) (lf 16443449557) (lf 3359079) (lf 15637815465)) (node (lf 31339772698647) (lf 2007269) (lf 123155772080156) (lf 31339772698647)))) (node (node (node (lf 9597689991) (lf 136901614297269) (lf 132506789404873) (lf 131951999451166)) (node (lf 47832446984211) (lf 1876169) (lf 1693419988130267192) (lf 138550948364346)) (node (lf 123708011454623) (lf 53331750412305) (lf 3424567) (lf 136355683172466)) (node (lf 1360113478899384334) (lf 66526963769417) (lf 3506553) (lf 1360113478899384334))) (node (node (lf 13624270987) (lf 12685107355) (lf 7181262891) (lf 15436374118)) (node (lf 32437673615371) (lf 118211393151111) (lf 2072701) (lf 16912449603)) (node (lf 1417379) (lf 132506252353741) (lf 3293509) (lf 1417379)) (node (lf 132503030833297) (lf 1720522) (lf 126453501706256) (lf 132503030833297))) (node (node (lf 113810124955787) (lf 139101174472885) (lf 132506990739664) (lf 15369355310)) (node (lf 33537051025429) (lf 15638012103) (lf 3449251) (lf 133055269191766)) (node (lf 127005875298439) (lf 16309215443) (lf 3473751) (lf 127005875298439)) (node (lf 4094074931) (lf 15101198496) (lf 868376) (lf 4094074931))) (node (node (lf 5570453523) (lf 864793395251757214) (lf 2007157) (lf 131953610063926)) (node (lf 35736342749209) (lf 15906480269) (lf 3195173) (lf 16242221170)) (node (lf 58827026571307) (lf 1540279456911474710) (lf 3309929) (lf 58827026571307)) (node (lf 1396146124410372118) (lf 1612345848116297766) (lf 136349911810076) (lf 1396146124410372118))))) (node (node (node (node (lf 1335431) (lf 828762948696850582) (lf 127558852821158) (lf 100066161770526)) (node (lf 14161240211) (lf 1441187618644951072) (lf 139104664576213) (lf 12482797626)) (node (lf 18143888220177) (lf 1504246261309030414) (lf 3211559) (lf 131956831289446)) (node (lf 4094009387) (lf 972895731106496662) (lf 3457393) (lf 4094009387))) (node (node (lf 11208417415) (lf 864792845495992488) (lf 136905372803273) (lf 12214255651)) (node (lf 118208171532423) (lf 56630687948871) (lf 136905574121688) (lf 12885729344)) (node (lf 1008911880453079196) (lf 62128917192721) (lf 3350935) (lf 1008911880453079196)) (node (lf 35737416622125) (lf 123709622509769) (lf 3383707) (lf 35737416622125))) (node (node (lf 1171471) (lf 35738222026781) (lf 1080994217999302828) (lf 16241279011)) (node (lf 10537361547) (lf 1035945575462789254) (lf 139104597409980) (lf 13825294414)) (node (lf 1482925) (lf 132505178546321) (lf 3342663) (lf 1482925)) (node (lf 1466419) (lf 53332555767837) (lf 10469212184) (lf 1466419))) (node (node (lf 82209907429036952849072136) (lf 7084401006900703232156) (lf 7852679251) (lf 136351119769646)) (node (lf 1302559) (lf 1663051) (lf 3457297) (lf 126458870415456)) (node (lf 3825606697) (lf 6241820755) (lf 3375457) (lf 3825606697)) (node (lf 7852171285) (lf 133056209641634) (lf 86871887822876) (lf 7852171285)))) (node (node (node (lf 89070240874630) (lf 35737953558553) (lf 1908841) (lf 113260301500446)) (node (lf 116560313360530) (lf 869298094524989600) (lf 139104664330421) (lf 12483076154)) (node (lf 53330676293661) (lf 114363102478478) (lf 3457327) (lf 16107044970)) (node (lf 15906250925) (lf 1777753) (lf 3277173) (lf 15906250925))) (node (node (lf 110510650499207) (lf 1531963) (lf 8855486620552901755048) (lf 12885426211)) (node (lf 963870386419851398) (lf 118211393167559) (lf 1024115) (lf 131954281152576)) (node (lf 811043) (lf 114912858316945) (lf 3506497) (lf 811043)) (node (lf 62125695688721) (lf 136904298930377) (lf 95667175669776) (lf 62125695688721))) (node (node (lf 25840603750411) (lf 68723839311917) (lf 1657386792527921232) (lf 16912769148)) (node (lf 102815008776331) (lf 4899528713) (lf 3187075) (lf 138552290541646)) (node (lf 1368103) (lf 8855378520966094717072) (lf 3539279) (lf 1368103)) (node (lf 133602810945683) (lf 12839492372788570325020) (lf 12214255640) (lf 133602810945683))) (node (node (lf 1204243) (lf 1581215) (lf 134706483585203) (lf 113261912113206)) (node (lf 720663361889681550) (lf 113263389532298) (lf 3244315) (lf 136354475212896)) (node (lf 12416524455) (lf 7852433429) (lf 3514795) (lf 12416524455)) (node (lf 12685090997) (lf 1876195) (lf 102265050841116) (lf 12685090997)))) (node (node (node (lf 4764852231) (lf 35737953542169) (lf 66528037642313) (lf 15369224222)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 2039929) (lf 131953878499386)) (node (lf 53330676293649) (lf 53331750412365) (lf 3309875) (lf 133057014022256)) (node (lf 26941189316623) (lf 66526426882121) (lf 3375481) (lf 26941189316623))) (node (node (lf 13624254603) (lf 3959840795) (lf 7315742763) (lf 14362632278)) (node (lf 17044376608779) (lf 118210990497927) (lf 942139) (lf 14362001475)) (node (lf 1859747) (lf 132506252353743) (lf 3195205) (lf 1859747)) (node (lf 62126769446929) (lf 1117015867454570696) (lf 113259361976336) (lf 62126769446929))) (node (node (lf 87420906365063) (lf 139100906021045) (lf 132507057856721) (lf 113261375242286)) (node (lf 12550627467) (lf 7047028745) (lf 3293443) (lf 126458199326806)) (node (lf 88859811084653856798556166) (lf 133605092925651) (lf 3342675) (lf 88859811084653856798556166)) (node (lf 6863008549520194945170) (lf 1585320401054597152) (lf 14362001432) (lf 6863008549520194945170))) (node (node (lf 5570224147) (lf 1499311) (lf 134156727763122) (lf 15369420854)) (node (lf 35736342749213) (lf 15906480331) (lf 3490079) (lf 1876074)) (node (lf 15637881001) (lf 16443416725) (lf 3424615) (lf 15637881001)) (node (lf 1396146674501828646) (lf 1892455) (lf 10469851164) (lf 1396146674501828646)))) (node (node (node (lf 11208302727) (lf 136902151184567) (lf 132506789404841) (lf 133051511095326)) (node (lf 30238650327047) (lf 1745101) (lf 1693419988130136120) (lf 12885450816)) (node (lf 123705863938193) (lf 62127843434513) (lf 3506487) (lf 138554706460786)) (node (lf 1360112928808026126) (lf 53332287234073) (lf 3539321) (lf 1360112928808026126))) (node (node (lf 13624369291) (lf 103916399648923) (lf 1941613) (lf 868387)) (node (lf 10404224881745549475850) (lf 127007486173319) (lf 8389566557) (lf 117661569302606)) (node (lf 1482915) (lf 123709085556881) (lf 3342661) (lf 1482915)) (node (lf 132504104607913) (lf 1720474) (lf 9664544784) (lf 132504104607913))) (node (node (lf 113810124955783) (lf 139101174472877) (lf 132506990739632) (lf 126455514972206)) (node (lf 51129237069845) (lf 14564335817) (lf 3482023) (lf 136353804124246)) (node (lf 6715398561535624495238) (lf 14430134419) (lf 3490135) (lf 6715398561535624495238)) (node (lf 7852171315) (lf 123709555343520) (lf 16107044888) (lf 7852171315))) (node (node (lf 10403111059) (lf 1581121) (lf 112434676543674628493180980) (lf 133053121708086)) (node (lf 53328528793625) (lf 1695823) (lf 3227941) (lf 16644874360)) (node (lf 58827026554891) (lf 1540279456911376406) (lf 3342697) (lf 58827026554891)) (node (lf 12416639143) (lf 1612345298024710182) (lf 138548935098396) (lf 12416639143))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1952391c35d0709 0x16d2392c1af036e 0x1c9639285af035a 0xa8a393c31b0605) (w 0x1240cd472985be 0x15d62d385748e57 0x14a4278c5a709e1 0x1bba397c0e90e5b)) (q (w 0x14a2398c6e70822 0x138c29847338b4e 0xa1c270852e8a63 0x166c2cc473589ee) (w 0x127439cc52b0e6f 0x166c2c2473b850e 0x138c2cf45858b32 0x143239ec4f9093e))) (q (q (w 0x13c42cb473f8b4e 0x16642cd85688e83 0x1d1624f83d70e87 0x126a3a3c10507ad) (w 0x13c42b347498822 0x165a3a6c0ed0e97 0x166424f474f8b4e 0x137c2bc459989ba)) (q (w 0x1436399850c8af3 0x175a399c74f0a35 0x5c4219474f8742 0x1d4e01083108ea3) (w 0xc44394c2f50e51 0x1d5e2d385828eab 0xcbe19783350545 0x66227cc4e309f1)))) (q (q (q (w 0xe642ec475982a6 0x1d760d682868eb7 0x1d7e287858909e9 0x11523aac7550625) (w 0x160c14383d70932 0x3a24cc5290ace 0x144a3b0c13503aa 0x8440fb45138b42)) (q (w 0xb6416f838a8ec7 0x12842c284508ecb 0x1d9e3af80ea8b0b 0x1da607f809501d9) (w 0x1ca20f4c1e903ad 0xf6c1ee876b86e2 0x11da3b6c3c1077e 0x1cb4076476f8902))) (q (q (w 0x109c2534771850a 0x9bc13686048ee7 0x1dde2b7856c8eeb 0x16242a647798a5e) (w 0x137626e851c8a9b 0x3a28ec74b07a9 0x18c4007477b8c9e 0x18ee31d800e8c63)) (q (w 0xc2a316c62d001d 0xba41e0477d8576 0x1de63bc82848eff 0x674287c4df0a1d) (w 0xcac15147818a5a 0x146e2d3851a8f07 0x14a23c2c739093d 0x1e260fd87878a36))))) (q (q (q (q (w 0x7ec3c5c4e10a3d 0xfd4262478d89ee 0xef4394878f87e6 0x166c2ad479187ba) (w 0xdfc3c9c4f30ab7 0x15662d385588f2b 0x137427947978b2e 0x18a6314800e8f33)) (q (w 0x1b7a271c4e30a21 0x144635186710422 0x19cc33883930d01 0x138627084f68f37) (w 0x19cc35282110ddd 0x72426a851489ef 0x18dc0a644d58a02 0x14d414b46378daa))) (q (q (w 0xfcc1fa84c68f3b 0x1c0c327814c8f3f 0x4e426d85048c9f 0x141617683c089b7) (w 0x11d23d0c4810955 0xe223d1c3ef07ea 0x120423a47a586be 0x1ea63c082848f4f)) (q (w 0x159c2d3c5a70a91 0x1c3420d871a8f57 0x1ebe24084a68f5b 0x11823d8c54d09e9) (w 0x107c20547b38882 0x15723dbc1590f6b 0xf403247b98af2 0x3b2032c3110616)))) (q (q (q (w 0xbb41de47bb8f2a 0x1cd639a80ec8f7b 0x11ca312c625001d 0x3b23dfc3ef07ea) (w 0x118a3e0c19d0ebe 0x12a23e1c16d02e2 0x118a3e2c3f107ea 0x161a3e3c2df05c6)) (q (w 0xe4c33347c989be 0xafc18847cb8cb2 0x8ac0a182288f9b 0x8a60d582868287) (w 0xc42115c3550545 0xfcc22447cf862a 0x13ec2d084cc8893 0x5fc3e8c1390002))) (q (q (w 0xe8424f417d82fa 0x1f4e10785d682ff 0x1f560cd850d0509 0x133626784cd0001) (w 0xc42267c2d9058d 0x1ccc25047d78052 0x133c18747d983f6 0x91414144cf8626)) (q (w 0x83c10885e28fb7 0x194410886548fbb 0x1f8606983be8fbf 0x127a3f1c3330545) (w 0x8540bf47e5842a 0x1f9e0a983fe82ff 0x12823f4c211050d 0x1d5c2a447eb8822)))))) (q (q (q (q (q (w 0x137e26f852c8a93 0x161a3abc47d0989 0x91426444df89be 0x11523f6c47d0b0f) (w 0x84430547ef864e 0x1fce1ba84928fe3 0xa0c3fac78703f1 0x1d5e21f87568fef)) (q (w 0xefa3fcc47d0991 0x7c426247fb81aa 0xdcc1b247fd8996 0x200619983108fff) (w 0x117222dc45b088d 0x16842a94803883a 0x127a29ac5350aa7 0xcdc1ec480588fa))) (q (q (w 0x17c0318624900f 0x202610a86b280c7 0xe2415783a30545 0xb6c162480b871a) (w 0x15da406c38d0712 0xaec18945778b36 0x204601c830e901f 0xe22409c2af0615)) (q (w 0x1dac1c5481585b6 0x11840ba84308ed7 0xdd4151481788ba 0xe8c1d382a29033) (w 0x207615e838c9037 0x8b240fc3af0545 0xe6424f422d8282 0xc36174830c9043)))) (q (q (q (w 0x10ba411c173044d 0x10be25384ab02ee 0x3a3c1c3310f05 0x4ec00745cb8b96) (w 0x20961a182a28277 0xf6a413c3e108e9 0xa6414f8829876a 0xf7416f83da9057)) (q (w 0x20be12284ca905b 0xf92418c3750989 0x1de41e943e587de 0x20ce19383d68ef3) (w 0xe2241ac56f0b15 0xd641df483786ba 0x20ee1ca83d29073 0x20f621683ab094d))) (q (q (w 0x5de25381770955 0x4e240ac8150719 0x77c23484d589aa 0x3a43c9837c907f) (w 0x210e1ae83bc9083 0x2116042823f01b1 0xf72423c09701d1 0x1312091c123067e)) (q (w 0xbba424c4c90322 0x212e1df83bd007e 0x21360fc879901d9 0x124a427c2510505) (w 0xa0a428c1ed08de 0x47c1a748538f0a 0xa7c14d83d907b6 0x215e20d846290ab))))) (q (q (q (q (w 0x12840d2840f08c5 0x207a42cc21b050e 0xcf4412481f875a 0x1d2e3a583d6904b) (w 0x3d62d480f50b8d 0x204242dc2bb0719 0x20d42b64811807e 0x104c191844e8adb)) (q (w 0x20d60e384768827 0x20d23c5c78b0abd 0x20d624f81f908fa 0x3a442ec79903f1) (w 0x218604c85cc90bf 0x218e1be879301d9 0x3a2432c74b01d1 0x219e05087958f2a))) (q (q (w 0x1732434c31907ad 0x14fc14b486b812e 0x1dd63ba86548a7f 0x1732436c457094d) (w 0x1732437c651042a 0x15bc2af4871872a 0x21ce13a86048abf 0x1952290c5330a41)) (q (w 0xa41c4487590b2 0x941854029870a 0x21c432c4877861e 0x21e6050860490e3) (w 0xb1601482c50709 0xb1e1858877058d 0x10ba43dc31b08a5 0xea41ec442f8752)))) (q (q (q (w 0x21fe17b83bc90fb 0x3a2440c3b507b1 0xbec1ec48838142 0x221e10d85cc910b) (w 0x11fc29e85650b21 0x5bc2564889852e 0xa5a445c423080e 0x1d4420645398a72)) (q (w 0x106c2534751880a 0x223e0118310911b 0xe12448c4810989 0xa5a449c2a50772) (w 0x7b424a453d8a7a 0x126a44ac47308f6 0x1f7c14148978e86 0x3fc08a87749133))) (q (q (w 0xd4c29a82969137 0x227605081f88a6b 0x173244cc8990ca9 0x121c262489b9136) (w 0x21864308650913f 0xe12440c2f51101 0x106c22e48a18576 0x229610782869147)) (q (w 0x57a1f2c13707c9 0xfd4249415f8262 0xf9e09b83e68927 0x60a0ecc13503b1) (w 0xfd424841838266 0x75e09a81d68923 0x111a24ac3f50929 0xfc4219444787e6))))))) (q (q (q (q (q (q (w 0x10c61f884308867 0x18a0f4c13503d1 0xfd43f9405d80ba 0x1fce1fa885080c7) (w 0x11fa20cc3eb0831 0xa44156447f87da 0x72609681c8855b 0xd4a0aac12902a9)) (q (w 0x4a40ab43538526 0xaae14882aa82af 0xf8a154c2910551 0xfcc22d412f825e) (w 0x116e1f6883e87c7 0x20bec12b02f9 0x136400044d789ae 0x1346268800089b3))) (q (q (w 0x4e2000c4d30001 0x13f409c44d389f6 0x13f627f813889f7 0x4e227fc5010271) (w 0x14dc14b41398a06 0xa5e29d82968a03 0x13a225dc5a50975 0x162427344e98b36)) (q (w 0x13ae2b784ea89cf 0x1502276c53309d9 0x168c26845038b42 0x13ee2d184fa89a3) (w 0x2280c5a30a01 0x165427e40018b2a 0x14ce2ca853889fb 0xa5a27fc58109fd)))) (q (q (q (w 0x15942a242978b02 0x135e2b284d68a6f 0x139229cc5650a79 0x149c28544e58a4e) (w 0x146629385188a17 0x3a26cc52709b1 0x4fc00741318262 0x4de09b800e827f)) (q (w 0x3a099c133001d 0x4f40074135826a 0x149e301800e827b 0x3a29dc63d001d) (w 0x1914007453d8c92 0x15162f4800e8a83 0x3a2b2c64b001d 0x1c0a6400f8c82))) (q (q (w 0x2e005814c800f 0x4ba006c00d0299 0xf9a097c3e9052a 0xdcc3f9414d87de) (w 0xf8e17d83e2852b 0xfea1f3c12d08b5 0xe4429c43e98f72 0x10c42314391872e)) (q (w 0x10c6224818f0282 0x116e24384b10cd1 0x15be00580070269 0x145a2c0c441102d) (w 0xbac1e0458989ae 0x127c3cb837c8b2b 0x168617482c68b37 0x13222d1c4b90ca5))))) (q (q (q (q (w 0x83c334865504aa 0x158429081f90962 0x744328809906fa 0xe4409c45a5838e) (w 0x11d41b9847a8723 0x180e3d880ea8bd3 0x3ac302463d8612 0x118c0c784488c83)) (q (w 0x168c330464588ba 0x116c23b83bf0482 0x116e32e82a30cc2 0x13142648191088d) (w 0xa8c1ac845a8c93 0x93c26d445b8cba 0x192e241888c849f 0xed23cbc7c908a5))) (q (q (w 0x47c1ee47b9853e 0x60a41fc33f0fe7 0x1ce425048518076 0x103c453c2870e73) (w 0x22a6230845d034a 0x1892144c28908c1 0x22ae005800d000e 0x22b60e3835108ed)) (q (w 0xc7c301c6030609 0x71c41348af8096 0x22be07d88ae904f 0x19a4458c2550995) (w 0x22ce33085a30962 0x3dc02580a10e69 0x18142f586510fbe 0x195406980c904e2)))) (q (q (q (w 0x198445987250b46 0x195c1ae86590b5e 0xcac1de83c10cc6 0xcfc17a82fb067a) (w 0x198a459c66708b6 0xbdc32b88af0512 0xef405a82e705d2 0x17341da835d077e)) (q (w 0x48c08e85af0c0a 0xa261ec83dd053e 0x114a457c2f70995 0x12c18f8305086a) (w 0x14b43e485290b4e 0x22cc3dc83d8916b 0x12c433047b988b6 0x2940548624916f))) (q (q (w 0x22de45b86689173 0x132c23e824510a5 0x86c17b88b7098a 0x1ee41ae85cd077a) (w 0x3c41c782890caa 0x199c22d83dd07b2 0xd441df42899166 0x22ce13886528f73)) (q (w 0x21f41ae82f50779 0x22f604b88409177 0x22f430280d30b45 0x173407880b50cc2) (w 0xf741ec8351071e 0xbdc17d83bd0782 0x22ec32c88b71122 0x172144c45b0512)))))) (q (q (q (q (q (w 0xb041c6445b86c6 0x192e1d6864a9177 0x22aa2cdc0990b35 0x22fe32e8223044a) (w 0x152622785490605 0xa1a459c8b310dd 0xdcc2644887910e 0x230e12d84c89183)) (q (w 0xdf2462c0910715 0x10fc22748c78132 0x8542cd444f898a 0x25c07d88628b37) (w 0x1fb424f48c98732 0x23362cb88cb8506 0x233e2b085590a62 0x15ee27d857b0831))) (q (q (w 0xe24014807f0c49 0x23461de83bf007e 0x22f427984670b31 0x12d43304599908e) (w 0x204443b862491a7 0x12c46448d58776 0x235e08e85cd0c0a 0x13c439b852910b1)) (q (w 0x33431248d989e6 0x122c32448db81a2 0x237e05a83be91bb 0xa24469c8d30cc9) (w 0x238e24584c491c3 0x23961a882e70779 0x239e14384df08a9 0xe320f8c1f10925)))) (q (q (q (w 0x7c426548e9804a 0x197445541f1898a 0x23ae22084c49157 0x7c2476c29f0771) (w 0x107420248319062 0xb8422f48ef856a 0xd5c23948f188c2 0x56e0ad840a91e7)) (q (w 0x11d2479c48711e5 0x212a47ac1cb0912 0x5541ff48f78882 0xdfc03b835282ab) (w 0x3e43ba407786f6 0x158c1e74775821e 0x2a445d43cf8a66 0x158e16d83b88a67))) (q (q (w 0x102a45dc35d11a1 0xad420e8815040a 0x103416e8406840b 0x234611e84ca902b) (w 0xefc1de884b05ee 0x194c258866905fe 0x233a47cc6610972 0x9a432a87df020a)) (q (w 0x9d430280a106fa 0x196433382710ca2 0x194c25886690f96 0x23e41a886610972) (w 0x23ee020818291f3 0xa6447648fd8316 0xd7445d884b11db 0x23e41e882ff11a6))))) (q (q (q (q (w 0x147628e80e891f3 0x23fe1e0808706c9 0xf6a480c82507b9 0x23821d1c9010746) (w 0x2382480c3d90686 0x240e47c865b105a 0x196a482c44103e1 0x221a483c8f911c2)) (q (w 0x1c94229858d0a62 0x9a407886670caa 0xf02443c4b70ca6 0x24043890985de) (w 0xbfc485c84b06ca 0x2436483829b0532 0x19940f8843f110d 0x198c18a829b1206))) (q (q (w 0xe9c1ec83451202 0x196c48388b7121a 0x21ac1be41f191f2 0x1fb41414665871e) (w 0xd4423785a48fdb 0x90c12a88748b4b 0x14c42cb82ef0082 0x2d42b085590782)) (q (w 0x9d430288bd0cca 0x194c42583510b4a 0x19642e686610972 0xd0c480838f074e) (w 0xa6445b866705fe 0x23e432d81f10512 0x21ba435c90301e2 0x181445a828704e2)))) (q (q (q (w 0x235c32a872504ea 0x212c25c83510ca6 0xf641a285af0cc2 0xa2414c866705fe) (w 0x3c447c865b03e2 0x21d643586631206 0x7c443a88bb0cb1 0x127c3ab845290eb)) (q (w 0x14ac29687370f92 0x1c9418f821b050e 0x46c08e85af0caa 0x233c32a475781e2) (w 0x90c138825510de 0x2d41e082ef0082 0xd4433288bd0b4a 0xe3c07882991096))) (q (q (w 0xa242e683a70cb2 0x198425c86530cc2 0xe3c2e687570c0a 0xbfc435866310ea) (w 0x196c0f888b70cce 0x164a0f8c90311f2 0xac0af42ef89b6 0x7fc015c407080a)) (q (w 0x7fe203888b095a 0xa8a2d2c4270545 0x220a1d2c3ab074a 0x23fc1de466591be) (w 0x21ae0f788aa8eaf 0x113a43ac0c5077d 0x1322227c40f0946 0x132a443c48d04ae)))))))) (q (q (q (q (q (q (q (w 0xa6c47048b584ca 0x238617a887c91af 0x22aa430c22110c1 0x118a132c26304ca) (w 0xd8c23d48f9862a 0x240620d83e491ff 0xe92481c09501d1 0xf5a483c35d10fe)) (q (w 0x17ac2c587750eee 0x198c132831b089e 0x9961c7841b0846 0x113e24281cd08ed) (w 0x21ca2c5c9071121 0x74432881f90142 0xdf22f5c209038e 0x146c2ac81f9115a))) (q (q (w 0x194408a82830a52 0x195443082210b9a 0x8240f788bf1156 0x9140c882650952) (w 0xe3c32d88910992 0x22dc2c586590902 0x99632e81f111a6 0x224422087270cc5)) (q (w 0xb8c1fd82a30872 0x194c2f584a9081e 0x14842a685790972 0xdc41bd85610aba) (w 0xa9c239847506a2 0x1964132865f07ca 0x22dc24086610b16 0x7c4469865d071e)))) (q (q (q (w 0x41443942658cb6 0x10e622184c687f7 0x17ae15184411121 0x644435465f86b2) (w 0x5dc25588910992 0x234c13288b70902 0xb841ec426583e2 0x1dd621386448e4f)) (q (w 0x22dc2408727094d 0x234c1328289075e 0xaec20241f183e2 0xc2c16d82c684cb) (w 0x11c02e8640858f 0x1c9e174875680bb 0xf0c05a88db0c81 0xa94023837b06a2))) (q (q (w 0xf0e185830f10ee 0x190615e87530715 0x18923a9c3730545 0x231a430c05900aa) (w 0x2374151486b872a 0x1c9e14f872690e7 0xaaa456c8e30545 0x6e1be837b0036)) (q (w 0x235201dc03b061d 0x1d0c1e948bf810e 0x6c40da84da8e87 0x6d605080ec8363) (w 0x11ca463c02302bd 0xbec45f48d586ba 0x22e4176884291b7 0x20d245cc1f10cae))))) (q (q (q (q (w 0x12e432982690fbe 0x15c42b485210e6e 0x17c32888790ca2 0x7c432b876103a2) (w 0x11f43ef849e906b 0x1cdc41a847704e2 0x12e432982690ad2 0x102c20787ee906b)) (q (w 0x218401185af0e4a 0xbb441a83630c4a 0x15c427c83c30622 0xfec2b587c90ab2) (w 0x12e432982690caa 0x7c432b86610ace 0xfee207840a8787 0xe222b5c085077d))) (q (q (w 0x11ca32ac361014a 0xbdc22e47258906 0xcb420d877d0fdf 0x1f8e19687e2906b) (w 0x1dd615183330ee9 0x118a409c3331025 0xbdc218487982e6 0x1fbe3f786448863)) (q (w 0x11da218c431102d 0x22ac3128489039e 0x102c22187c30046 0x168a0e7c41d08ba) (w 0x8fc1df48dd84e2 0x121c1ac84c908f2 0x91412a889888f3 0x15b62b683d69133)))) (q (q (q (w 0xf5c02382a50f9d 0x15643bb80ed06fe 0x167c2cb859d09f2 0xd6e1ad83be8b3b) (w 0x21d23e7c7cf10c9 0xafc205487586c6 0x223c20548e382ba 0xa8c15f8333083a)) (q (w 0xbb417483590c4a 0x223e32e83c1077e 0xaec1c580831141 0x24360b6840a920f) (w 0x243e043807f10b5 0x241244bc89707ad 0x3343024905853e 0x11c05a805d01d6))) (q (q (w 0x244617d82a280bb 0x1812489c46b0ea1 0x189405380210f9e 0xaec42d890f0122) (w 0x1d040bf47cf816a 0x22e4302865101d2 0x18941c680a70122 0xee423e8085055e)) (q (w 0xf94479847308f6 0x199c05a85cd0f9e 0xe3c2c587bd077e 0x196c32e88bb06ba) (w 0x7c432b88b711a6 0x1dfc46d887e855f 0x1d062648191088e 0x13123e7c4811122)))))) (q (q (q (q (q (w 0x22fc1de47418e82 0x168a45cc2e90efe 0x21841b183bf01aa 0xc441e188330b5e) (w 0x197445c82a30562 0x198415786590cb6 0xf0e0f8865711a6 0x1cdc25c88b3093d)) (q (w 0xf0c18a83d70ad2 0x199c3a0847d090e 0x198432d86630f9e 0x7c432b88d3116e) (w 0xafc0ae87b48787 0x7ac31281d71156 0xefc23b823d010a 0xccc45f415d8f7a))) (q (q (w 0xd641b182a3111e 0x1324221844102ba 0x73a0aec65d098a 0xc4420282ed08d6) (w 0xa8c158841d0616 0x1f8c243865d1172 0x19741e1815d090e 0x234c0f88657116e)) (q (w 0x120444687ce82bb 0x195c0ae838f0f96 0x234c45b865b03e2 0x8ec2d1415d855e) (w 0xf94264866108ea 0x5760ae88b711a6 0x19820e7c0a10b39 0x73c24f43c391ba)))) (q (q (q (w 0x9a413a87df0c0a 0xf0c32884b90ca6 0x19840f886570cb6 0x199c23e82af0cb2) (w 0x22dc469815d0902 0x73e159831082bb 0x196c157887102b9 0x1d5a0aec65b1136)) (q (w 0x22643fc42af8752 0x13c439b8529093e 0x116c30243c389e6 0xf0c02e80ed077e) (w 0x9c4328886f0132 0x199c1ee80f1071e 0x17341d783a70cb2 0xa2416d8311008e))) (q (q (w 0x1e0c45b83d911a6 0x7c432b815d11ae 0x17633085a30cba 0x21320aec4a30989) (w 0x57422e41f1812a 0xbe4021415d8882 0x9c04181308087 0xbe615e838a8513)) (q (w 0x173a1d3c4b10cf5 0x1a021e1c6810732 0xeec189445b8436 0xe2c1b887548947) (w 0x19aa2cec81d057a 0x14340cd45a38966 0x2ec05e84d88b5f 0x18161a087b28b9b))))) (q (q (q (q (w 0x19dc006800b0c51 0xdc42394625800e 0x9ec303465386ea 0x196e04b85ce8caf) (w 0x19b20f5c1eb0991 0x132232ec60704de 0x25c3dd426384c6 0xbbe177847e8cc3)) (q (w 0xc12331c3750769 0xa6c1db46678f56 0x19dc31243b38766 0x189619c83dc876f) (w 0x1d060d68411114d 0x1eae0c6818f0995 0xa8a3d9c18d08c1 0x1eee3bf87b58562))) (q (q (w 0x16440e484b308fd 0xc4228bc1df0a2e 0xe2a3e5c2bd00b2 0x1f62144c3850512) (w 0x1014206840f029e 0x1f7e17a834c8f9f 0xc423c4c789050d 0xd7c406476b8ed6)) (q (w 0x20361ae847a8ff3 0xd7423981ed08f5 0x21be0c387d090c3 0xd7443081d708f5) (w 0x1e26107878890e3 0x1014206817102bd 0x1bac19d85ba911f 0x1f3244cc1ad0356)))) (q (q (q (w 0xb8c205405f80be 0x229e15d840c9137 0x223a455c2b50545 0x1f1437f48b38576) (w 0x22960d688a4916f 0xaec407876b10b5 0x143628681988ed7 0x5dc0f7828d044d)) (q (w 0x94206428d8956 0x54c37348b98046 0x200615988009177 0xc4245fc8390545) (w 0x1916199864505ba 0x101a460c8c1077d 0xac444d48d38836 0x236e11d84c891af))) (q (q (w 0x16b246ec4b30d9d 0x16da48ac04d00a6 0x245648a860f0092 0x19ca48bc31f08a9) (w 0x199c1eb48bb9176 0x2841be46678636 0x246e1e683d29233 0x213248ec0950e69)) (q (w 0xc6c182491f8142 0x1a84029860a9243 0x2c003853c9247 0x1c31649258dfa) (w 0x249e00686910016 0x185c003800b0a4d 0x1122494c617001a 0x117c231892b85f6))))))) (q (q (q (q (q (q (w 0x1d0e3a1849e925b 0x24be35582a70d45 0x118a248c4cb0921 0x8940034931904a) (w 0xa405549338446 0xd1415140ab8712 0x1642934935867e 0x1044228493780aa)) (q (w 0x540164939835a 0x19c1eb830705aa 0x106c22f4015863a 0x19e22187b2805b) (w 0x186a16ac4430995 0xfc06c47b38972 0x21e621488789277 0xf6249ec1150b91))) (q (q (w 0x23e41eb493f904a 0x454141852f0eee 0x5cc122860b0b92 0x12a42648209044a) (w 0x186a47cc38f0852 0x12044a0c61f096a 0x57247cc8f91287 0x23e4309881f067a)) (q (w 0x250c0bb415d8c2e 0x576443892902ba 0x12ac24681ef0991 0x1ecc30448f9891a) (w 0x12a20aec15d0f67 0xd1c1514929844a 0x251606483be9287 0x251e2f3810b0b91)))) (q (q (q (w 0x166a2b5c0890ad5 0xe642e8459b8732 0xb8421949498d36 0x1d6e1c9875a85c3) (w 0x1d6c2f183950ddd 0x1b7c3a786d08eb7 0xe5435f474f8eb6 0xb74162475b8baa)) (q (w 0xe542ee42dd870a 0xd2448a494b8dd2 0x2642e4494d866e 0x191614c8644929f) (w 0x240a4a8c4291259 0x34007490381e6 0x88c37b89330016 0x206c1ef4933844a))) (q (q (w 0x254e029866e87bf 0xa8a32dc65b0ce1 0xbec40c448f891e 0x206616f84cb0992) (w 0x10a1f1c18f07c5 0x16c49b4043806e 0x15be006856e80b7 0x225228bc4690a2d)) (q (w 0x5044a847bf8f7e 0x168614c85a0912b 0x2ba157c3ad055d 0x249a056c0ad000a) (w 0x125423a40af8d22 0x8447444958bd2 0xfc41f9845e91d3 0x1b3c153870c924f))))) (q (q (q (q (w 0x254602084ce926f 0x10ca4aac10b0be1 0x22fa219c407102a 0xddc04745958b2a) (w 0xdde08985c8811f 0x255e38284110e25 0x1124acc2670991 0xe642e4404585fa)) (q (w 0x110c248843885fb 0x2c00681368923 0x14924adc3ef000e 0xf0c338452589fe) (w 0x257e1ae802892bb 0x1f624b0c0c90781 0x1f6610a83990132 0x12a4494822312b5))) (q (q (w 0x874110895a9253 0x2c003800e843b 0x4ca4b1c6f7001a 0x19ba099c00d000e) (w 0x117a4b2c6c502a6 0x118a4b3c4a90986 0x10a44b4c4ad1032 0x25a24b5c145037e)) (q (w 0x132a4b4c497116e 0x132424582a30882 0x125c45b8969084e 0x131c22c84a892d3) (w 0x106c015445992d2 0x249425a896292db 0xfd4240848d001a 0x25a40dd896b08b2)))) (q (q (q (w 0x95425b80ae88b3 0x256c2b787a7124a 0x97c24b88b7001a 0x12a245bc45904ba) (w 0x10a44b349698902 0x6fe22c88b7037e 0x258c25c8269015d 0x6fc11282230886)) (q (w 0x249425a893288b3 0x256c09a88b78f4e 0x24ce0df8223044a 0x8bc45bc1e9116d) (w 0x88c112895b043e 0x9542634967837e 0xfd44b3869112d7 0x8941118933000e))) (q (q (w 0x22da348c459037e 0x1a4400583f512d6 0x8944ad821f08b2 0x117a10fc1bf0446) (w 0x87c00683f10516 0x6fc111822508b2 0x87c00683f5098e 0x6fc112822308b2)) (q (w 0x117c2528438843f 0x87c12f81bb037e 0x12d434a41bb88b2 0x2542eb41bf896e) (w 0x1c31d421f8142 0x16a2003c00b001a 0x1a2a085c10d0216 0x4362e88609012e)))))) (q (q (q (q (q (w 0x16ea10fc21f0cb5 0x1a145c0fb01fe 0x3449240078dca 0x1a040a9870a801b) (w 0x116619d84628873 0x1c8a252c35d077d 0xc22263c2d905be 0x1a46153865b80a6)) (q (w 0x209a372c0a103f5 0x12743b183fd08fa 0xff639b84dd0aee 0x1762413c1ad0509) (w 0x3f414148b781fa 0x22dc3524925841e 0x6ac02487349267 0x146628c859292cf))) (q (q (w 0x25ae1fa83f1094d 0x1fd610787f51149 0x8b2452c0810711 0x124308422d828e) (w 0x92e125824e92df 0x93e1e483c50a7d 0x18421cec39d10d1 0x3f42eb43c5843e)) (q (w 0x25c61b187fa90d3 0xaa02cc0590f99 0x106c254402b82da 0x118c200831092e7) (w 0x6dc48b4401866e 0x25d63258824922f 0x1b62266c09f0999 0xcd40e749778972)))) (q (q (q (w 0x1e0c1ec49798546 0xf6c40c83dc92f7 0x25fe24084c892fb 0x1a2a266c09b0999) (w 0x1104151497792ee 0x260e24587e29303 0x24a24c2c58f08fd 0x13c26b49298846)) (q (w 0x121c264498780a2 0x262e1a483dc9313 0x19c23f9c3490fe5 0x75a4c6c6a30fa6) (w 0x66a4c7c47306c6 0x11142d249918ebe 0x250a222c46108c6 0x111622283418682))) (q (q (w 0x16960e081bd0c6d 0x1274250836b08fd 0x10741a3846286d7 0x250e21582a2868f) (w 0x17b247fc1d311fd 0x16240e449938422 0x1fa60d587e88b13 0x2fa3a6c74d07ad)) (q (w 0x67a000c00109de 0x162205fc0ed0ebe 0xa1a03cc12d00f2 0x220a0d9c20d0366) (w 0x94a277c0a110ba 0x1243b845258a4a 0x12c425787108b13 0x1f9e15387e68ebf))))) (q (q (q (q (w 0xb242ec5591231 0x16224cac191031a 0x106c33e45898356 0x12c437449978cf2) (w 0x266e25886829333 0xcec21481c108c5 0x254e4a98606933b 0x116e3ee845b0b9d)) (q (w 0x20263ee88090ba5 0x253e1bc821f129d 0x25c4cfc05301d9 0x2e00581329343) (w 0x1e12c8257000d 0x4ce0de81c10add 0x1b2e36384b50d95 0x1f52006c6fd0019))) (q (q (w 0x13d24d1c1ab009a 0x6b443d47978f2e 0x269625a86f690f7 0x269e1e583c70a7d) (w 0x126a4d4c07d07cd 0x12b24d5c3ed07d6 0x1e1c37249ad8836 0xab616582ac935f)) (q (w 0x1c3a165c41f08c5 0x12824d8c71b0962 0x17f24d9c2110726 0x121425445fd9326) (w 0x264e07c85f08953 0x26d605784b912c5 0x6fc34c84b90e21 0x1b7425a86d8837f)))) (q (q (q (w 0x26e625a8714936f 0x26ee34484b90d8d 0x26f612f825d12b5 0x26fe34d84b90e25) (w 0x1a7234ac4b30d29 0x19ea4e0c4b90962 0x188a4e1c66b0972 0x1822311c61b0962)) (q (w 0x524e2c68900a6 0x1c7a00ac9a709ca 0x1a62272c4b70966 0x12be272869d095e) (w 0x139608280ff0ba5 0x171a34cc1051279 0x3e64a380ff01f2 0x1b3249ec31b0e95))) (q (q (w 0x1a6a4a3c5d50742 0x44c2d549c78742 0x1742085c10b0b8e 0x40c1bb49c7938e) (w 0x16b407f85a886ef 0x270434a437786ee 0x27262b787a68d2b 0x25fc424825d137a)) (q (w 0x10b41d8425d8902 0x10b64b487a10ca6 0x26f638784b90d2d 0x198602982a70cc1) (w 0x1c7e3af89b90e3d 0x26e64e086950e29 0x270634984b90e09 0xe324e5c6530f7d))))))))) (q (q (q (q (q (q (q (q (w 0x2a409b44038806 0x14c33349cd814a 0x273e17b83c08ccf 0xe2a3a6c31b0e99) (w 0x158c1c649d18576 0x12e42ee45638712 0x1d9c0cd49d38ba2 0x252e4a586d88ecf)) (q (w 0x1124eac0d10949 0x12f434a40458326 0x1a560f9894e8327 0x1622248c1470921) (w 0x4044b345898202 0x11160a48444929f 0x11124b3c4870c91 0xc741824445837a))) (q (q (w 0x2e0c5800a93af 0x52c2648905091d 0x1a4c15386888317 0x27661cc85e4891f) (w 0x16aa4edc9490d15 0x3d42e445ab81f6 0xf74394875681eb 0x3d407985aa93bb)) (q (w 0x1b641cc85dc8b57 0x1a2c1c9868c93bf 0x1b5c1cc85da8d17 0x278e07985f493c3) (w 0x17ea462c2a51189 0xf6a4f2c5e101e6 0x16b24f3c33f1036 0x16ac07a85e7020e)))) (q (q (q (w 0x1b6c1c986ea81eb 0x25c4e941078e32 0x1a2e345869a8b57 0x276c4df84b913bd) (w 0x27a625c86e893b7 0x40c41949eb8d1a 0x1e9605287a49067 0x27b627286990c15)) (q (w 0x26e24f7c1130b69 0xd8c1df49f184e2 0x27d61f2847a93e7 0x1de24fbc27913d9) (w 0x3b225fc4c1097e 0xc6c029849909e2 0x269437e4499835a 0x143628682848ef3))) (q (q (w 0x141435089230e99 0x2442e9860b0742 0x141424c85d48e9b 0x2443a0821b0b92) (w 0x12642828946934b 0x251e04883a10b92 0x186428284990d89 0x9e43a68947134a)) (q (w 0x1266048805d04d6 0x1ab22b6c56d08a9 0x26ea3a6c6850972 0x6b42b6831b0a0a) (w 0xd740df49478822 0xe3c1c989770712 0x1b124a3c05d128e 0xf0417382ed0cce))))) (q (q (q (q (w 0xd7425b87088ccf 0xe3c1c989770712 0x251c34986190cce 0x9ac24c82790e9a) (w 0x174a24cc27100ba 0x27dc24c466793de 0x9ac3a6449984d6 0x81a4d2c271128f)) (q (w 0x274a4f7c1350262 0x27e602e87410436 0xe844bb87a50b95 0x1e964fc838f0726) (w 0x14ec25b89f30e11 0x126413887a50d26 0x126613589f7134a 0xe3c1c9838912ed))) (q (q (w 0x1e964c9860a8a77 0x26ea4c9c4b90b7d 0x15b418a831b061e 0xe401f81ad0822) (w 0x9ac02e82710e9a 0x15b613889c10932 0x9c42b683a113a5 0x269603f85ca8adb)) (q (w 0x6fa2e5c0cd0b95 0x364042808713ea 0x36406289ee81b3 0x82410d89a50b96) (w 0x36602e89c10e82 0xd7431684b70a79 0x25dc4d2853b010e 0x15b406c83930742)))) (q (q (q (w 0x9ac13884990e9a 0x30606085c681b3 0x30606080c70bcd 0x9e429380c50bcd) (w 0x43c08281150182 0x9ac24c874d01b2 0x9c44de40c184e2 0x11da060c0c1018b)) (q (w 0x12d435840d986ae 0x23fc0df44998d5a 0x9dc06044b787ca 0x43c08285e68183) (w 0x9ac4fb410f8f4a 0x30413889be8a77 0xee020803a8183 0x7aa020c5810545))) (q (q (w 0x12d42f041eb83da 0x12d438241ed8bba 0x9c40df456d8e12 0x1a4413c87b28b03) (w 0xa9c1bd855d0a9a 0xb9c02e82ed1376 0xd441ae89770782 0x26d22e5c2711382)) (q (w 0x172c384c13d0276 0xefc1ae89770726 0x27c447a8271096e 0x172e13b83e50b02) (w 0x123a185c7e30615 0x133a247c9370966 0x11ea3d2c03f0072 0xef2043c085010e)))))) (q (q (q (q (q (w 0x13cc2ad837b06a2 0x3443d9805301d6 0x18b247ac0b5007e 0x23d2316c00f0972) (w 0x27043d289bb054e 0x1744bb83930c5a 0xef23d2c5cb04e2 0x203447ac135007e)) (q (w 0xf9404387a506ba 0x172e13b85cb0b02 0x45e08b81150b51 0xf6229dc53b0b95) (w 0x21244ac43318662 0x1e96174881e8b97 0x36247fc0fd0ba9 0x120c21740d9890e))) (q (q (w 0x1e0c1ab880a885f 0x1ffc324480b8656 0x269606b83c092b3 0x1d5a4f7c2eb0779) (w 0x1fba3abc29f05ee 0x1172218c43107e2 0x1fe21f8c3f107e6 0xbac4d247ef814a)) (q (w 0xbb440883c08ff3 0x1d740d687809023 0xa2409b88a68f03 0x1fea144c2bb120e) (w 0x27bc425490786be 0x206c17d883093df 0x2440fc48318752 0x27ce174881a93e3)))) (q (q (q (w 0x26924fac0950bb9 0x1a541e249a585da 0xcac4b38782878b 0x57a4fbc3370657) (w 0xb943e181a1003e 0x7e20e84630816 0x212a0afc4411151 0x25da0d0c29f06b2)) (q (w 0x17c09b47c384ea 0x4ec219405f87ca 0x22ac391413b8262 0x51411387c48867) (w 0x5b444a48ab8296 0x22564b6841b080e 0xa36240828d12fd 0x32e06580cf0a81))) (q (q (w 0x2242067c2d90709 0x202433649f985f6 0x94010838a9013 0x1764145861293f7) (w 0x414356428b86ee 0x27f630d83778dd2 0x17c42e980f30c15 0x171e07e85c693ff)) (q (w 0x1cba3e7c2150f9d 0x16ea397c925012a 0x45e08b85d90222 0x4042d4c0fd0b51) (w 0x171e07b85c69403 0x1a942fa80f70c25 0x22dc309410f821e 0x3a245bc9ed0d4a))))) (q (q (q (q (w 0xc6c30e49ed8f1a 0x199c3524a038c1e 0x116c1434667822e 0x172408485e6940b) (w 0x1ad22e3c9ff0b8e 0x2aa4ffc5ff01ee 0x70405748a5914a 0x5bc2054a07837a)) (q (w 0xff610883fc9413 0x282e38381530cf9 0x1cd23c6c78d133d 0x14aa506c04b036e) (w 0x9cc3284a0f89d2 0x284e13a810e9423 0x1e321fec15307f9 0x186c382815313ea))) (q (q (w 0x256c4e449f580ba 0x285613b805c9393 0x17aa50bc26f0c3d 0xf1430345eb8f1e) (w 0xfa41bd43c5843e 0x12043b985ea87d3 0x1e4e3c983808ee7 0x76012801d05c9)) (q (w 0x1b5c30c891f0cf1 0xb964b785b8804b 0x3b24b7c04b01d9 0x13e44cf4a198092) (w 0x287627c896e9437 0x14fa462c8c5060d 0x1ac21cdc39b073e 0x1cb4075439f84de)))) (q (q (q (w 0x1cb602a83108a7f 0xbe250fc2f70545 0x49c03542f98152 0x49e138867e80d7) (w 0x12b425584270ea5 0xc1e0298306884f 0x1243a9c99101d9 0x288608a85e09323)) (q (w 0x2c249ec93d133d 0x21ba507c75d141e 0x1d401a801902ca 0x3b4075819d0336) (w 0x5960f084f909c6 0x1d400c803509b1 0x267c075819d0336 0x6602984f10e7e))) (q (q (w 0x215a01ac4430019 0xa1203ac8a3031e 0x596298828702ca 0x24c058807101d1) (w 0x24e510839e80e3 0x24c30f80ff0bc1 0x63e4a284ae8127 0xdc40c782611031)) (q (w 0x1bb407883db126a 0x3c41ee86fd0126 0x285a0c7c0930dda 0x17840c785c101f6) (w 0x63c4f28a16831f 0xdc406183be831f 0x17ec1ed83dd126a 0x444084861f0b82))))))) (q (q (q (q (q (q (w 0x63c35885e101fa 0x1bf407880930dda 0x63e13a861e8127 0x1cdc29487ed1041) (w 0x78610d84f309e2 0x13c439b85291195 0x14a4466439f89e6 0x136613486b0895f)) (q (w 0xdb40f383211111 0xf5c1e98417097e 0x1cdc3bb84a1093e 0x1d74507852b0a5e) (w 0x1c420f3c1ad0436 0x8e425d4321886a 0x640cd80eb087a 0x16342c184e309f2))) (q (q (w 0x191c35d832108a6 0x722190c3050126 0xefa20bc47f0a32 0xdc40df8435847a) (w 0x211a25dc3750992 0x1b9225fc39911b2 0x1caa271c4f309ba 0x2542f04519835e)) (q (w 0xa0c0b1824a8bf7 0x15641be461f850e 0x1fb607d85d28e57 0x18823c5c78b06fd) (w 0xdc022484782ba 0x254201bc30f00da 0x1b60c188510006 0x2022428c3c501d1)))) (q (q (q (w 0x38c133480988b6 0x46c49a83dc81c7 0x21be07e89a08237 0xf041a880b51081) (w 0xf6a444c2f710fe 0x28742a748cb823e 0x223416e84a6919b 0xb9c05a860285bb)) (q (w 0x21b2301c3bd077e 0x2394184486d8916 0x13d42ad854d0702 0x23660da80a109e6) (w 0xefc17380b50c79 0x110c45a48e5877a 0x1ebc0a6888a916b 0x12d4006488b8852))) (q (q (w 0x21e4246896312a3 0x117425684a70886 0x1e9c4a8448d8f5e 0x12b64ad856f12c6) (w 0x123421483f10886 0x10a41f884ac92a3 0x19c265448d891a 0x123647c8951091a)) (q (w 0xcb4199896b1159 0x130c253432d891a 0xcb6246832d08ae 0x1e7c265886d0fc5) (w 0x260a196c48d065a 0x45c352445787ea 0x3f43c441178216 0x3f4397448d812a))))) (q (q (q (q (w 0xe6404b837c8e5f 0x21b619d84608f13 0x3aa456c27300b9 0x1a8a47cc61105ca) (w 0x9d4308495184d2 0x9a44bb486990d2 0x260c43486a29307 0x88c254486992ee)) (q (w 0x96425886e08447 0x1462254c6d90c6e 0x1f242878453086e 0x16ba28cc1af09ea) (w 0x16be0d6875d00a6 0x27c18482ad0609 0x644cf843d0a8e 0x13c40d680530b5e))) (q (q (w 0x1d7429480198b4e 0x16be0d6848c855b 0x104c15449e58bae 0x1b6421d843707fe) (w 0x7ec04d84d10a86 0x146c2ba87c90332 0x1d74294852d0e7e 0x54c43486b70c6a)) (q (w 0x6b40298051009e 0x9d44f286108553 0x54c4bb82690d46 0x13321ffc6590ce2) (w 0x1f4c3c040b7816e 0x19c40a988690d46 0x34c3b644138cb2 0x133625886d88877)))) (q (q (q (w 0x184443483c50f81 0x260c35181ad0f86 0xac41fd44d18cb2 0x2d421b88bf08a2) (w 0x64075819b0d7e 0x1d7429484f10e7e 0x19c4268814f131a 0x16341ff86d70daa)) (q (w 0x1f0c30886d302ca 0x1a8c0d686350d6e 0x1b644c1865910d2 0x1afc05a877e8337) (w 0x14a4278801901d6 0x21a435b86350eba 0x221c21184a88033 0x64288896912fe))) (q (q (w 0x19c44bb86d90336 0x1f0c30883ff0dae 0x1b844c186590d46 0xba43da4019899a) (w 0x66e197830f0622 0x66c1fdc29f12cd 0x114602380530d7e 0x196422586d50032)) (q (w 0x1f0c30883ff0dae 0x664db84cd0dc2 0x175c1e2820f0e69 0xffe308867110d2) (w 0x6b400c84a985ca 0x19643e189830d46 0x19640d684a88033 0xf62268c97704ea)))))) (q (q (q (q (q (w 0x1afc19c830f0f4a 0xffc0a1899f008e 0x9fc36a8869078a 0x14a427881ad0c22) (w 0x196400c82090eba 0x50e3e184d110d2 0x9fc33882a90825 0x6632c80190412)) (q (w 0xffc4db86d508a1 0x50c36880190dae 0x6b426887c30c22 0x25dc4a886590896) (w 0x50e26686e08033 0xc6c1eb40198032 0x25dc13980188553 0xffe0b5857a8033))) (q (q (w 0x104e0d285a50951 0x11740d2840f0e75 0x34c47c445188c2 0x5222ec869016a) (w 0xe740d583d502fe 0x1afc2dc86d1009a 0x169c39b84e70eee 0xc543f18341104a)) (q (w 0x14a4295852d0a5e 0x130c14185f308a2 0x1adc369824504b6 0x5623e86d510d2) (w 0x6941cec34108c5 0x21a43f482870b72 0x10a44b444518daa 0x6436d82090a22)))) (q (q (q (w 0xb52254c983136e 0x6436d82d584b2 0x9041df44cd92ee 0x23ec1e044d188de) (w 0x16941ce44e78486 0x13c426884e708ba 0xa8c21584510a52 0x1b7c28884cb0882)) (q (w 0x122424084870c6e 0x6436d86d50ce2 0x19644c186a3136e 0x1324266897704e6) (w 0x117c3e38980873b 0x1ebc23b817306e2 0x1146240842912d2 0xb9435f89d70da1))) (q (q (w 0xccc1a182e70b72 0x110445f83c1068e 0x1b5422f846307ca 0x1b6c23a84130b4e) (w 0x196413a89b70032 0x14a411d823d04e6 0x95c31b84a90506 0xe7412284cd12ee)) (q (w 0xb964c186a310d2 0x1b5a00ac4870029 0xb94207841f07fa 0x14ac22886df002a) (w 0x18dc0b084a90506 0xe7412282570476 0x1a8c1398659099a 0x1b5433888691306))))) (q (q (q (q (w 0x25dc4db80190db6 0x1fac33c40158286 0x165c42c40198d02 0x119c03b41438a52) (w 0xb962ab837b06d2 0xd0e1af835d03b1 0x1f421cec89f0f05 0x5a4009818903c6)) (q (w 0x2cc14380710162 0x24ec1df416981da 0x5a414141e3877a 0xff607e85de82d3) (w 0x104e2fb80f70d59 0x114634d82110d09 0x1ac438e82110eb9 0x6b40cc445d8cfe))) (q (q (w 0x119e26f887a8333 0x3a2254c76b0db9 0x2d41a882a50f26 0x13361e083bd0626) (w 0x1bf404880a10951 0x137e1aa884a8953 0x1446130812112f9 0x1f522a1c7690bc1)) (q (w 0xa122abc767046a 0x8cc11c853f8a7e 0x3aa119c0530aae 0xc9e02483270f2e) (w 0x6fa2abc1ad0465 0x119c413457584d2 0xd2e42a834a88cf 0xc822bdc20f1239)))) (q (q (q (w 0x191c02981650a9e 0xc8604986fb0d76 0x54c2d2c5af0bc1 0x7c607e81f08b73) (w 0x7d63b881f50f51 0x7ea0f8c20f03e1 0x17ce04a85d7841e 0x6d2308c1011431)) (q (w 0x1ad231ac0a10f26 0x196a31bc71b035a 0x171a32cc99f0f62 0x12cc386465b84b6) (w 0x184402e46718d26 0x89c4b9469384e6 0x5040a384450906 0x5244ba80748283))) (q (q (w 0x1a8e02988ac8907 0xdd43e388250761 0x249c4b989ad10ae 0xe5404c837e8763) (w 0x1ade19b83dc8d63 0x24ca35fc8ff0c1d 0xcc448544e589ca 0x1362198c2a3103e)) (q (w 0x3b427984dd0be6 0x1b4e1cf89028da3 0x6fa36ac39f1105 0x7ac0ec46d784e6) (w 0x1b664a1893083b3 0x26dc1ec894d0369 0x13c436c83550976 0xa0c1df800d0a52)))))))) (q (q (q (q (q (q (q (w 0x91411e825704b2 0x24c33f805d0ef2 0x1b5c2c082751282 0x24fa36cc71f037e) (w 0x212a36dc2a30f8e 0x132425d8373100e 0x160433f82110db2 0x1c7c48286db0e3a)) (q (w 0x1b660df84d90ef2 0x1b5610883930da9 0xa43e384bb0771 0x2d429e86d5002a) (w 0xefc3fd884b0f7a 0x1bb438e80930cfe 0x9d44a089050db2 0x9a424c871f0b02))) (q (q (w 0x54c36846d5837e 0x15b40f680530122 0xadc47786cb0716 0x1f1c09f87ff1026) (w 0x124c06a80d70776 0xa541b984e70546 0x53426484910daa 0x24c33f805d0ef2)) (q (w 0x160413a8941120a 0x4fe38f81bf0dae 0x21b422c8179006d 0x11c02485c10676) (w 0x150a01bc67f0a86 0x13c401b86cb00a6 0x3410882830a52 0x95c12c825b0932)))) (q (q (q (w 0x250409f824504aa 0x17438f81bf04ea 0x24c2c0867f0dae 0xde36c86ed0e3a) (w 0x24540d5857b03d9 0x118c22b83410b82 0x1264049867f0852 0x2504264848b0376)) (q (w 0x1742c0803704ea 0x1c7c0df87790dae 0xdc44384cb006a 0x242a01ac1bf0e3e) (w 0x4fe14d8333107a 0x4fc15184bb094d 0x118c22f82fb0986 0xd412c800d0852))) (q (q (w 0x6fc3bc8037110e 0x15ec24c40358e3e 0x6fc13885750cfe 0x17402980378126) (w 0x4fe36b8035034a 0xde01a81a5006d 0x15b4158896d0315 0x9c433f848d02a6)) (q (w 0xc4424c800d04ae 0xcec0e181bd0382 0xdc02380490b82 0x6fc0a6813f0d96) (w 0xd40d2805d0e3e 0x6fc0c785e10dae 0xd606b853c801b 0x117201bc6d10bc1))))) (q (q (q (q (w 0x1024210813f84d2 0x3438b81bf029a 0x15b415c81f30126 0x13c40a781530a52) (w 0x17ec04980ed006e 0xcbc1884037837e 0x12436585c10566 0x1de401b804700a6)) (q (w 0x49c0df88ad0536 0xde0df818f037e 0x284029882f0ee1 0x1f8424c8941035a) (w 0x1d5c1b286cb1162 0x1c5c0df829f0e4e 0x1c7c0028093001a 0x25641df4127936e))) (q (q (w 0x14a409f4179800a 0x5e405a888309e2 0x49c43982751282 0x6fc4db86d700ba) (w 0xdc049800d0e2e 0x49e33f871f0ef2 0x170419782bd0619 0x11c02980490d96)) (q (w 0x1bb209fc29f0ef2 0x14a4490845d10fa 0x13c42a7843d0d96 0x3ac0b2876710ee) (w 0x191c09f82f705f6 0x24c38886fb0d76 0x234413a8941024e 0x9a424c81ad0e3e)))) (q (q (q (w 0x1c5c02e81bf016a 0xdd4014413f801a 0x132409f82a306aa 0x1de401b81bf047a) (w 0x1bb209fc1270e3e 0x6b419088e10636 0x1ff424c84c50926 0x1dfc17b86cb1162)) (q (w 0xefc1e083550546 0x17413a8941027e 0x3438b81bf0ebe 0x49c38f8779006e) (w 0xde2c081bf04e6 0x1fea01ac0d50069 0x6fc01b853d0112 0x1d4c05b8252824f))) (q (q (w 0x148c0bd87670faa 0x134c27e8243130e 0x8bc0c282590272 0x5f205bc20b041a) (w 0x9140fa850d00a2 0x82c05b81830486 0x191c3af871f041a 0x24c38886fb0d76)) (q (w 0x6b40ca81bf006a 0x160433f800d0e2e 0x1be01b853d00de 0x19fc00685b90e2d) (w 0x12a40fd40b78b02 0x11c029851b0d96 0x1bc3ae87810a52 0x19fc049800d0e2e)))))) (q (q (q (q (q (w 0x1dfc161406f8b02 0x53c40a8873120e 0x2dc2b6888f00de 0x14f413a8941024e) (w 0x6540068779029a 0xdc01a871f0b02 0x1fe4439406f837e 0x108416d81fe816f)) (q (w 0x16944a04127911e 0x15b40a9871704ea 0x3403780b7024e 0x65438f81bf0ef2) (w 0x160433f814d006e 0x24e421b875880df 0x1fe411540b7835a 0x242a093c2b5077e))) (q (q (w 0x49c16182990536 0x6fc01b80350ef2 0xdc0a689a5111e 0x2dc2b68195037e) (w 0x14a439f852d0f92 0x1c7413f809308ba 0x1c5c2c0867f00de 0x1eea093c711001a)) (q (w 0xd4431a413f86b6 0x1b2c1df8053055a 0xa9413a8941027e 0x15b4093853d111e) (w 0x14b439f87c9016e 0x1c7422e82110a52 0x9fc2c0867f00de 0x1aec3238779029a)))) (q (q (q (w 0x24c00687170e22 0x6540df8037006a 0x6fc45681bf09b2 0x132c3ab8330801b) (w 0xf4a01ac4c90916 0xe4c1eb40378726 0x24e029816480df 0xce449a833f09bd)) (q (w 0xf6c1ec8275024a 0x1de44ef83a10dd2 0x1c7c0df825b04aa 0x2de1c7800d096a) (w 0xd241a2833f10e5 0xf6c1ec8275024a 0x15b40cd86c6824f 0x54c4cf85bf008e))) (q (q (w 0x17cc04a894f01da 0x5dc24582751282 0x1de41c780b70e26 0x146c12b825912c6) (w 0x14a427886d700ba 0x160433d820f0506 0x95424c8109048a 0x1c7c0df825b0bee)) (q (w 0x2c205bc00d096a 0x2504397809501be 0xa0c29584e904ea 0x9142c0867b041e) (w 0x17dc12a84990212 0x12d438f81bf04b6 0x1b2a06fc0b7001a 0x250417489b71342))))) (q (q (q (q (w 0x9d440f83a9055e 0x37c1e986e9024e 0x17429787770ef2 0xa0c29484f10dae) (w 0x9142c0867b041e 0x17dc12a84990212 0x12d438f81bf04b6 0x15b206fc0b7001a)) (q (w 0x1d8c0a78153080e 0x214c2508469081e 0x17405b80df0e26 0x14ac28d87370dae) (w 0x83c08482830a52 0x95424c8245029a 0x1c7c0df825b0bee 0x3425a85810cf6))) (q (q (w 0x37e15388d8816f 0x3425a80b70bb9 0x13cc39b8820816f 0x277c10d8598824f) (w 0x2d400684b503da 0x26dc0df80d31282 0x384141413f8e26 0x20c44ee41798162)) (q (w 0x5f61ed83dd06ea 0x7b440486d30e25 0x1c7c1c783a90307 0x2d413f85810cf6) (w 0x12d406485f701ee 0x6fc0698941001a 0x24d419c84de830b 0x61444283d9024a)))) (q (q (q (w 0x132c06480d304fe 0x2dc264817d037e 0x4fa0bec71f0ef2 0x3dc3bc817d006a) (w 0x3425a80c90bee 0x2dc0df80d31282 0x5e441d40358e3e 0x159c0f6894b041e)) (q (w 0x13cc27884e90a52 0x19ec4db80a11106 0x17dc07b80b50b02 0x6fc06989410192) (w 0x3425a80350dd2 0x5f61d2832c827f 0x19ec0bfc17f0bb9 0x61600684b50b02))) (q (q (w 0x24402384a3070d 0x62e05a80e901d6 0x62c27987370309 0x250406485f701ee) (w 0x2dc264847d01a6 0xaf401a86e90e3e 0x6fc06a80d7001e 0x61600684b5027e)) (q (w 0xe3c1cf890303d9 0x5f43898211030a 0x160433d87790e3e 0x3242fb80f7016a) (w 0x34c4a0800d096a 0x60a0bec13f037e 0x19ec38f838f0756 0x3dc05a827f0b02))))))) (q (q (q (q (q (q (w 0x3425a80c90bee 0x4fc0df80d31282 0x11f40bf87128307 0x9cc10489f482ff) (w 0x160433d81bf084e 0x12d41aa82a311de 0x5360a68779001a 0x167c27c89030bb9)) (q (w 0xa8c0c1814d02fe 0x5f436588f706aa 0x2d42c0867b0ef2 0x34c4a085f701ee) (w 0x1c7c05b84c90996 0xd437481bf0192 0x53609f800d096a 0xd54151802f00d5))) (q (q (w 0x18a017c9fb0052 0xc9c2df802f074a 0x1eac0a3805d035a 0x534387844704e6) (w 0x3c05a827f0ef2 0x25042fb80f701aa 0x11421f84c901a6 0x35c38f80b70996)) (q (w 0xd437481bf0192 0xbe09f800d096a 0x6b443d80930b19 0x9cc43b805d0d96) (w 0x3c35c863f0dea 0x17dc07b80d501ae 0x10fc06989410192 0xbdc17d80350dd2)))) (q (q (q (w 0x132c01784410e1e 0x12d438f80b7037e 0x9cc47e402f801a 0x2240ec40358486) (w 0x132c1df83c1006a 0x2dc0df871f005e 0x9a4356402f8b02 0x12d40df802f008b)) (q (w 0xfcc005400d801a 0xe4c4f4868a8017 0xf92017c49712ee 0x18e406835d0806) (w 0x37431586870001 0x8d4019806b8026 0x3b403880b30162 0x14c427c84ed0506))) (q (q (w 0x3f4420837d0ac2 0x18ac0004089812e 0x8d4019801301ba 0x3b403880b30162) (w 0x167c27c84ed01d2 0x12044df849f10a6 0xd44149847708fa 0x26e400680970112)) (q (w 0x9c413c87b301fa 0x24e45783bc8003 0x2de2b183891036 0x2c4018823500d5) (w 0x273407480ed0166 0x13b403880b70122 0x214c2cf824509f2 0x11f424089bf093e))))) (q (q (q (q (w 0xd7406c83ef08ee 0x3f40008977101a 0x1ecc4dc800d0e9a 0x82413889d304f2) (w 0x4dc15d89ee8063 0x19544af872307ca 0x1ae006880d06ba 0x1e9c24088490439)) (q (w 0xc41c7806b13b6 0x9c44dc800d04d6 0x25c07e88888063 0x97432489770e9a) (w 0xf94448858b0846 0x1e9c24087c5071e 0x26e400687a112d2 0x9c44e982790f66))) (q (q (w 0x86c00040b78062 0x274c4bb89db0003 0x2dc135874d137e 0x1d744de40d384e2) (w 0x167c298827700ba 0x11dc1c7847d093e 0x86c069835d00d6 0x26fc135874d01fa)) (q (w 0x9e43d9800d016e 0x22ba05bc27113a6 0x214c1de82a3048a 0xf9423b847d040a) (w 0x20341ae80d907de 0x2dc006800112ee 0x9e43d980fd1372 0x613889d30436)))) (q (q (q (w 0x9c41c7806b13b5 0x1ac000894680d7 0x1e9a000c271137e 0x2dc00089691202) (w 0x9c44dc800d0062 0x121c1ac84768003 0x19639680648063 0xddc08284b90d19)) (q (w 0x264c2d9406b8e9a 0x14c4dd819b016f 0xf941f780470092 0x376018800c81a7) (w 0x210c415413f9372 0x3409f87290546 0x26e43c783db105a 0x51c4fc881e828f))) (q (q (w 0x26e400683db0f1e 0xa8c3e38772828f 0x212417d83e3088e 0x120444880310f1e) (w 0x274a018c9b9001a 0x19241a080b70226 0x44e17d89b90f1e 0x5363a6826f0f65)) (q (w 0x5f63a6811513a5 0xd4442e417f84de 0xcbc24f884b0b2e 0x40c14780b70412) (w 0x130c0bf87b300d6 0x541c9811308fa 0xbec1f182a3098e 0x27ac4e180f1001a)))))) (q (q (q (q (q (w 0x1ae4dc878f137e 0xcbc081c3511095 0x9844e9810b0b36 0x131c00a817d1372) (w 0x27ac4e1800d0546 0x131423e84cb0f1e 0x166c4e9410b9372 0x210c1de801506a2)) (q (w 0x131423e810b05ea 0x270c4dc800d00d6 0x4018813f137e 0x17da035c0f1028e) (w 0x532085c5ef0972 0x44e4e9811501fe 0x1ac08983dd13d5 0xd41e0406b81e2))) (q (q (w 0x44e12d80c90996 0x43a0a6c2551425 0x44c087c27504d2 0x5f603580f107ba) (w 0x5343c7843b0b8d 0x53608980f104aa 0x132426584871221 0x5343cf810f105a)) (q (w 0x5f4078800d0226 0x9a4035410f80d6 0x3c258877a829b 0x1ad408286f0801f) (w 0x1fba0bec3770962 0x1ef44f7417f800a 0x61607e857a8307 0x10ba0c5c3f1102d)))) (q (q (q (w 0xfac1ff418f8536 0x19600180648377 0x187a0dec29b0695 0x4240bc41bf8252) (w 0x6be0d7832682f3 0x63a0e1c3a103cd 0x404506418f8542 0x6f614f81bc83b3)) (q (w 0x3c400687a30ed9 0x1ac13a862302fa 0x104a0bec10f029a 0x5f406489ff0962) (w 0x43c0a682750c46 0x6ac29f406b80d6 0xb041f2410f8092 0x20340bec38d029b))) (q (q (w 0x3a400a809106ba 0x1ac000800d1106 0x18603084cc83cf 0x19ec128872f0bb9) (w 0x435687150bee 0x7b64dc80c9016a 0xc2c31b80610cd1 0xeec1c082a5126e)) (q (w 0xf9423d85e906a2 0x156c381806b001a 0x35400781e709e6 0x28405a89b901ae) (w 0x40f684b10d06 0x17140a0892c80c3 0x6b40d586370f5a 0x1841fb827300ba))))) (q (q (q (q (w 0x1ad44dc8001034a 0x18600681ed0962 0x7241c780730161 0x13fc00a851512be) (w 0x624124816300c2 0x17cc04a81f9050e 0x11942f2820f124a 0x1ad4117806b001a)) (q (w 0x1c0432680c90bfe 0x14a427984dd09d2 0x12c434181e709e2 0x354007800103da) (w 0x18605a89b901ae 0x257c23b838f1009 0x6b40ab41f586ba 0xe041cb83f90376))) (q (q (w 0x7241b5807d1232 0x13ec28a858f0a0e 0x1b94277816309fe 0x9240fa80150142) (w 0x84414382830312 0x156c29480610e42 0x13cc278873709ba 0x1a0c326870103ce)) (q (w 0x7b425886b50bfe 0x1ac00684650002 0x4406480b5045e 0x26e406b80d5001e) (w 0x106449e82aa80c3 0x1f40fe83f902ae 0x15f42aa850306a6 0x14e414b879d0a16)))) (w 0xf4c1e58367134e 0x9a44dc41ed859a 0x26a424f406180c2 0x1f586fa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1499314),(3,9335061411529963667552),(5,130304208887976),(6,242),(7,138548264124550),(10,14362787926),(12,931005871429744064899861381174),(13,846849518089030855946956030024),(14,8560262142083443318919),(15,72846304000435343800713398),(18,4665484102188652763256395961466894),(20,118761685926023),(21,70126220951324129169359015),(22,1121528814205984944),(23,1008923976758403161),(24,136903224934578),(26,8744671025029327503514),(27,12987052816778924843040),(29,114363102224523),(32,626472622171585122908642083016),(33,111611974123661),(34,12550225984),(44,1040445877024596103),(45,932325396946477086),(46,1425454),(47,8375758671996754477194),(48,138550411747359),(49,1094492918897762454),(50,7674777888649368551563),(51,1139543210836074669),(53,1458209),(54,8486466158037782855851),(55,12987052816778589241376),(56,708186330525489717430808944659),(58,1121528813870252205),(59,103375628089503363965288518),(60,282270278373146871828672757766),(67,133605830647955),(68,460540294192295783837110362137),(71,134702255218834),(73,139102315454652),(85,7969961829223346978962),(86,117659959279767),(87,837768498281513018),(91,12483428368),(95,14206428078128464511811598),(96,9150666050926625734753),(98,16107626608),(101,8855279415932480438384),(103,972895731106586825),(105,8375776674842874732559),(108,1139544310817661106),(110,16980287666),(111,31133049944360135990435854),(113,58035413048530560877863067),(122,86871888756769),(124,86871888371745),(129,13826097235),(131,9150666047630171045977),(133,12483526684),(134,963872585442344983),(135,19647258389713345988214801),(137,139100771729565),(139,1008911880117420065),(141,1026944424326979729),(145,123708817023121),(147,10588976097641707798553),(151,194621209395299),(152,91819019944070),(153,8892357563211104788625),(154,98416089710726),(155,124804368777350),(156,14905419600110310195234),(157,74962256293718157952106630),(158,95117554827398),(159,14295711922),(160,616567590700032046229385224337),(161,1020135437826175646525613670425),(163,1013424827607171232),(166,124808999788679),(170,7261830577983853547571568783458310),(171,10847144907794660253702),(173,1044962120432017577),(174,9335174030106943537182),(175,5132046379694514500566031740108832),(178,71946493676246668789299004826024402958),(180,239478555724302879372056982676053456799775627191435274),(187,136905573990569),(188,6491064347701306574378929165115414),(190,1022435327007178887),(191,1035946125621125267),(193,1720459),(194,2398324453952106733582),(197,9150670557827942711496),(199,75264598469620858474914005),(201,1523837),(204,11142342363015744405542),(205,8523422699330978586766),(208,16309199054),(215,279807093454505574191325200401),(216,123616834470152191827386402),(217,11806208971389213605905),(218,10551929453568162258958),(221,277330306866150144393750085666),(222,8855410050012112601245),(223,1012731670813146649329471381536),(225,164715609380834053906844411840907626881046),(228,11289920815357093109778),(231,936862535436583047),(235,837769598330101906),(236,34155069282441684479819793),(240,86749762154834328348262425),(241,945858186933665938),(243,10552339325116261589018),(244,837771247731761298),(245,16980025523),(246,144819968955466436776266768828562584764849401884943829866834477062),(248,2398324455051618361358),(250,511841506800300719987525046715560516452374),(258,8892371093253520957623),(271,117659958239255),(273,1121529913448865973),(276,11806208971939372072977),(278,136352328261805),(281,23878683279857277890461727),(293,123617277192009961460531234),(295,123315045737123898500644930),(302,9335174031210213548200),(305,139104596959389),(306,1044962122311327951),(324,8523368657784717525126),(325,123155906691105),(326,9335174031209408151713),(330,136355885244595),(331,14794739153262386675778),(340,12987016787981637378080),(341,12027736546106405347334),(354,8486475169637500305608),(355,8486479672687237652682),(357,1085494517749383337),(362,139104395681965),(366,75264635367604908268863694),(368,1117024664621293736),(370,15054083459546891345990),(375,2515308503280075497716417898545186),(380,972895730905047175),(382,711635267551420446),(387,12322785372643577421855),(405,76473524289234388137943247),(406,1139547611097399503),(407,1026937277300465809),(416,1085492868750647441),(417,968389930576674995),(419,1085494517279621265),(437,931043344219167655751412285492),(456,20106601897586841678289148997976522786),(461,123314123386405014953541657),(462,76473524271219989628461263),(463,86749762154834878104272928),(465,1085492869623111840),(466,1121521666105204940),(467,12214837302),(472,9187564043225508806832),(473,136354476007638),(475,819754099772031030),(481,1116992769119412278),(482,117659959279639),(487,307039356319737415769300418588),(495,8412728725739174199456),(498,1884387),(499,4316799350066922192914),(500,31435871780660690543067206),(509,139104530333909),(510,1080925487582421023),(512,72846304049984285953097870),(523,307044495029234019142147137554),(524,13282160193960348811304),(531,75264524628593670587252920),(534,626472924476808986263375249577),(536,76171477306276165937881288),(537,73450766964290252902662348),(538,14094409915),(540,9150620988537844391975),(546,1121528812594897041),(548,138554371571884),(551,1121529911972421813),(552,9150449853946866901047),(557,136351656190009),(563,279807093454649707523289243680),(572,1139544311555858619),(575,13724936101522781667380),(577,9187573055923462873261),(582,2398324453952576544793),(583,9298194954326089850951),(586,9298276039463032750258),(594,16309215386),(598,9335174022960654942376),(599,124528694017792039813840928),(603,126456320942227),(607,4888575734109611359928573638164505),(615,8486466158039661658246),(616,134706483388595),(617,14315123789751604543522),(618,2312442300355490579888528234397714),(619,14942159955973048975366),(621,15089887040847405711394),(622,3449143),(624,3514655),(625,10588822942266880737311),(626,123158187483167),(627,6936818042713322913946),(628,3449113),(629,3514649),(630,3547417),(631,26296202859679909463449626),(632,3383583),(635,9150593972441799458873),(636,3547423),(637,14499591230488700059682),(639,14794739135668052885538),(640,14499591248083033849922),(641,3187015),(642,13892796555),(647,3481903),(648,1139536065151377565),(649,3186995),(651,1819518576525467666),(652,86744597003439445391958033),(653,3383607),(654,29319845686869884500394006),(656,3547447),(658,2515266397298923014271456770277404),(659,711649014735487006),(664,3547457),(665,1040449725516931207),(666,282280555201983913344918634514),(667,3318087),(668,14942313105852063088706),(669,1035928528602734689),(672,1080944184179867760),(674,702641815480746012),(676,34156139369251542462447686),(678,3481935),(681,3187027),(683,34155069282443334821085215),(684,3383639),(685,3449175),(687,3514711),(689,9150593985088197378198),(690,1116972981198831736),(693,1466515),(695,1026919683100868776),(699,3449191),(700,3481959),(706,36574175493949131160223792),(707,16980541501),(708,2398346971400487747601),(709,9335174031210213744855),(714,1094500067199631499),(717,4464634531228745654297),(718,8412683685340961161351),(720,1035945575999725773),(721,102266796220470),(723,3383631),(724,648554082684100624),(725,102260420108311),(727,34154552728566677006180377),(739,105563720744993),(741,9335151485171711508636),(742,123615100291544634567647238),(747,11437274089914821189654),(757,9335174031211086119112),(766,9150404801458388541468),(769,7747992842361058353166),(770,1139543210634641553),(776,10551830369978246414353),(785,16912728094),(786,123708950970513),(788,819735405792378934),(790,102264380407942),(792,864771402066083904),(794,26297162157928485549760526),(795,9298239982621621100591),(797,1008886590141939808),(798,23879015370781403396653070),(800,972895730972352647),(802,1135039611141693582),(804,139104597442764),(805,9187573055923462873301),(807,1135006073687965820),(809,133605831155925),(811,100067302621214),(812,23879015370789649801011222),(813,9334917296341887729697),(814,100059853537310),(815,76473745663681218561597640),(816,255042247670909137507758366745),(817,1117027412326662344),(818,10552483413916058386463),(819,123158188392481),(824,138553901662310),(837,9150593984536695742522),(840,100949106358957323512569887),(841,10552379819028390264849),(842,86867257516055),(844,86867928686625),(849,102809639051279),(856,12618009843414642122777),(859,132506252337312),(863,927828389891940385),(877,8892357587952331227312),(882,11437373169657520111647),(900,837768496536436870),(914,1121529913046376658),(917,1860035030454779926),(919,2398346975798534291481),(920,9150621011627119288416),(921,3088695),(922,19647110820264355939139598),(923,3449209),(924,1445722007819452472),(926,1292599621294161976),(927,3383599),(928,299615645461891771489036132384),(929,36574286124867380446691360),(930,36574286124865180886564896),(931,12986944725439260139551),(932,13872496542763753201752),(933,1292586425275514912),(934,12886425664),(935,136354475982937),(936,74962256293719262832951494),(937,14508844018487257410486286),(938,8412692695292820635790),(941,963883576465236046),(942,11806425149669892284448),(944,1094477525801844870),(945,11437526296992653131814),(946,118211527385238),(950,125359426371738),(951,1139547611231568050),(952,19647258394216945615552526),(954,76171514199763214113824972),(955,3514721),(958,1040449725382910154),(959,13893214362),(961,1026944424327389391),(962,1445722008624758840),(963,2629943),(964,12618117929806504124441),(965,1400667868462891030),(966,195611453197918226425913270294),(967,2072805),(968,9335065930524431892640),(970,26599578080260235488083990),(972,2547999),(973,9150593984536427307062),(974,14315123807345938333762),(976,1139547611231617208),(977,16309330098),(979,1139547611231699122),(983,1139547611231748312),(985,12483543070),(987,1085494517078286505),(988,1261651),(991,9298276039463033012434),(995,132505715417264),(996,3481969),(997,968388282986668167),(998,1040445877024571527),(999,571996609764109550677863374870),(1000,2028404384168011861222355525255174),(1003,936862532081139847),(1004,4464580488031405129753),(1005,1441255788969918496),(1006,136343804387383),(1007,8265082710607321956496),(1008,14094393503),(1009,1085492868750647503),(1010,13872496542762075086873),(1011,108202661326189092844003375),(1014,864726315042070545),(1016,7084261359569871495198),(1017,132506251927697),(1018,279794095952431733781381193750),(1019,19647258430258388293386262),(1022,16980476085),(1024,1085481323139809415),(1025,1085497268072218825),(1027,132506252411087),(1028,136352328237113),(1029,73450656270314461604733078),(1030,133605831139506),(1031,1040449725315760270),(1032,13960339595),(1036,1139536064614637756),(1037,1026944424662982860),(1038,968389382498336903),(1039,1121521666642092236),(1040,13872496542762007986201),(1041,864792845495992497),(1042,1085492869623087313),(1043,11806425149670160719904),(1044,9150598488138068852896),(1046,15101141152),(1049,12987016787981636984849),(1050,9187564043225576104141),(1051,133605160050838),(1052,16309199002),(1055,123708816728209),(1056,26599578134303431016529942),(1057,16309215434),(1058,6973675491067398676618),(1059,9335137963375833579550),(1060,16980541613),(1061,14094549196),(1062,16926990841650492131688462),(1063,11806479192865420607517),(1064,86446092128651529427345434),(1065,36574286084320138514333728),(1067,1121528813870252208),(1069,1040449725517127830),(1071,16926990841650492131721238),(1072,133605831139509),(1073,26599578134303431016497166),(1074,29319698112917294823981078),(1075,26599578080272879938953242),(1076,14362001441),(1077,12618009843415447429145),(1078,1085497266461343889),(1079,86441406191734919298015257),(1080,8966135551548611543186),(1081,9335174029560946196680),(1082,16308740243),(1083,114363102478471),(1084,1121528812326559913),(1086,136904298914000),(1087,15906521293),(1088,74961702814827060378820808),(1089,10551929453568162258970),(1090,130307229155533),(1092,71636418373601597629653014),(1093,9335174030110903435433),(1094,1121530463808970968),(1096,139104933011692),(1097,74961665925842512922607687),(1098,76171514199764864320585902),(1099,36574286156395326617550880),(1100,67707557569739948162424879),(1101,1040450824424702118),(1102,11437373169657520209951),(1103,139104530301141),(1104,1040450275608510671),(1105,1121528814205984976),(1106,7969961829223347151006),(1107,1040455773166624934),(1108,596758433233301074223644999712),(1109,136904567161014),(1110,1531950),(1112,139104060186811),(1113,69823804979453883109982342),(1114,139104395567261),(1115,123158188507169),(1116,127008760782983),(1117,8486511180284925698087),(1118,26599578134303431016529945),(1119,1094500067468443802),(1120,139102516641946),(1121,139104597008541),(1122,100953275899579284265820174),(1123,819750800968704143),(1124,36573216146123571549315086),(1125,123709554925713),(1126,12359674331350228451345),(1127,103674723629439686550159392),(1128,139104060137627),(1129,1121528813870399654),(1130,134156727894231),(1131,1040450824827379878),(1133,139104597008563),(1134,138552290164795),(1135,1720347),(1137,1044962121035997319),(1138,7747988333813628657678),(1139,34155991687204313848217632),(1140,118211594018951),(1141,139104597450957),(1142,136354476007629),(1144,132506990485680),(1145,1139544311555875029),(1146,945854338441560198),(1147,1139543212782403790),(1153,10551785325185745502233),(1156,113263389130890),(1158,1044962120431968425),(1159,1040449725315375251),(1161,5030644245775963120674594247737542),(1163,13577312602188029632529),(1164,12617969311018801094687),(1165,12987070831177165439005),(1167,26296202859679909463449614),(1169,7600923336362504347663),(1170,11806208974138932191257),(1172,75264635322574957832405161),(1173,138554371612844),(1175,8486466149785069477952),(1176,8892375604000980631728),(1178,1026944424327389329),(1179,9298194954321929101383),(1183,1085492869623120084),(1186,14094393501),(1188,1116994968142667834),(1191,2398328957001978265617),(1193,7600878300365559554063),(1194,7084252339176946802713),(1195,1117019159009247337),(1197,124806650757288),(1198,1117010367546597430),(1199,133605160050823),(1200,13557522589),(1202,8486430115490425069607),(1204,1139547611231748280),(1205,16711983320),(1206,75264524642109965081100456),(1207,10551893412126692392977),(1208,16308986003),(1209,1121530463808970936),(1211,14362820694),(1212,68916594069878398591811719),(1213,1026944424595849423),(1214,1139536065151336608),(1215,139104933011644),(1218,14757953769650516557876),(1219,122406174417886809864421391),(1220,139104530112700),(1221,132506251952273),(1223,73753441132027985081565363),(1224,14508844018487257410486289),(1226,1121528813870096557),(1227,9187527987483609186358),(1228,15033409632),(1229,138550679789622),(1230,1121528812259319953),(1231,10551893420373096783894),(1233,23878683284360327426474001),(1235,123314123386407213708361757),(1237,206716307021912),(1239,11843201539279130247199),(1240,16913399920),(1241,113643491624268673533354039),(1242,102266662387880),(1244,2064570),(1245,13825949774),(1246,16107651184),(1247,16644522104),(1248,15436562534),(1249,12483739702),(1250,7600896314764337471503),(1251,1116994968679555130),(1252,76473745663674068514472104),(1253,9298276039463033053394),(1255,15906480282),(1256,1040450275608486038),(1257,1523736),(1258,133605092483211),(1260,1134975283939188823),(1261,136353804664921),(1263,117655865213017),(1264,1035945570160394329),(1265,8264843959342521901081),(1267,8412728725739240947857),(1269,15033909344),(1270,16926990787607296603275286),(1272,1396198901371297842),(1273,8412728726839155613899),(1275,9335147001365910921423),(1278,1008911880251326497),(1280,79169199546399),(1281,8855364983771751915550),(1282,11807033199941621514272),(1283,8892168412026620747834),(1284,1044962120432033961),(1285,8855473083357954695207),(1288,102816551452718),(1290,1499182),(1293,15975236178043704958998),(1295,1067478470241116360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17920ffc99b0cf5 0x4c03c420b8f12 0x166c059889d03be 0x179401980a1042a) (w 0x148444181b513b2 0x82c2b084f909da 0x119439083bf06a2 0x26e4117806b001a)) (q (w 0x1af400081ff00c2 0x82e03083be8027 0x69431b834110ad 0x14c31a8771126e) (w 0x1ad438180a10d9e 0x16402a800e841b 0xe0202ac32f0336 0x15640cdc311054a))) (q (q (w 0x209c3b88529008e 0x16843ba89b10c6e 0x1714106832f00aa 0x1c0c05083790b12) (w 0x9a435a827300ba 0xba44bc420d9372 0x11c02483c10b8a 0x54c0c0813d017e)) (q (w 0x9cc381870d00da 0x6ac4c8404982f6 0x18dc22284e680db 0x1b3c02a8048817f) (w 0x171405f875300a6 0x914121817b00da 0xd441b18359041a 0x9a402e86b50416)))) (q (q (q (w 0x34381801304e6 0x1841bc89b900d6 0x4e00081ff0142 0x168400782b30545) (w 0xcbc02a803b0622 0x1d4c02380530d8e 0xd641b186f702f6 0xcbc0cd400f801a)) (q (w 0x14c29486c70ab2 0x9143b88285008e 0xd441ac800f0486 0xde44dc806b001a) (w 0x40ff80a100c2 0xefc00984b10dee 0x504495400f80c2 0x106201dc02d10ae))) (q (q (w 0x7d42bf849d072e 0x1b9444e81bf0982 0xec38982110506 0x26e4117800d07ee) (w 0x1ab437a81ff0142 0x137439b89b10962 0x13c429484f30ab6 0x1b1c2d084268077)) (q (w 0x844153838f0e26 0x1b9431a89190412 0x20e40a983510682 0xec1f2870508f6) (w 0x3b427984dd0ab6 0x1841bc806b001a 0x1bdc00081ff0142 0x26c40d381a9034a))))) (q (q (q (q (w 0x12c4356800f035a 0x644224403b8026 0x21b418782e9006a 0x11c02986c70676) (w 0x6940d689b10076 0x1844dc86ad001e 0x26e413480130962 0x26e40368044801f)) (q (w 0x4c258800f0b7e 0x1ac00081ff0142 0x9a42c486ac8077 0xec0bd8243048a) (w 0x1844dc800f0b7e 0x12c400081ff0142 0x3e4dc88ad0026 0x3c00a835d0415))) (q (q (w 0x1bc2007c00d0002 0x12c439040139332 0x9d4311403b8e26 0x105a007c9b9001e) (w 0x7e40ef836f00e6 0x26410a87e50162 0x158429084ed0732 0xf92022c5590b2e)) (q (w 0x14e428b40498846 0x26ec18a805e80ab 0x14bc3bb82a907ae 0x17e00280030eba) (w 0x1f1c26481ef1045 0x26f432f8973111a 0x274c107839500be 0x9fc45584811386)))) (q (q (q (w 0x341f2827b00ba 0x14a41c7872a80bf 0x914018828307b2 0xd4402f89eb0992) (w 0x343d3848108ee 0x83c04c800f00d6 0x413a89c313a6 0x14540d984fe8063)) (q (w 0x167c34781c90a62 0x214c124824d048e 0x30c23e810b1042 0xefc23b812900fa) (w 0x2dc1a881fb03f2 0x12bc08d837d0a36 0x34232878f119e 0x83c04c800f00d6))) (q (q (w 0x26fc00089c313a6 0x9d401889db027e 0x30c085405f86f2 0x14c427683bf02f2) (w 0x166c3a1859f06a2 0x18610780991042 0x1484141823103f1 0xdf42b080450a62)) (q (w 0x18423e847706a2 0x26fc4ed805f13d6 0x274c04c820f0062 0x12f4035800d08ca) (w 0x9d44e18379001e 0x12e434740318002 0x12e4343405f8dea 0x33438440618d72)))))) (q (q (q (q (q (w 0x11dc1df81830912 0xdf205fc00f001a 0x276c04c811b919e 0x84405f835113a6) (w 0xde4007806b137e 0xc413a80011386 0x14c43ed897e817f 0x27ac4e9886b0ac2)) (q (w 0x1ebc4b483af0412 0x4dc06885950842 0x11dc1f2835106c6 0x2fc3d384810f46) (w 0x3c035800d0062 0xc613a80011386 0x9741f288491251 0x1e3c00687a70902))) (q (q (w 0x1cc02a40bf801e 0x2c40fc836d05a2 0x26fc10a859b0942 0xf4c1eb82f3017e) (w 0x13b429085670b2e 0x1ac43585610ab2 0xc43a6806100be 0x413a89c30132)) (q (w 0x1cc29a4055872a 0x2c40fc86b1059e 0x13b429085590166 0xbcc1b3859f0b2e) (w 0x11f43a28743093e 0x11944df8477042a 0x18402f806b001a 0xe5400089c30132)))) (q (q (q (w 0xd443b7813d86a2 0x9d4007800d00aa 0xf7202ac27513a6 0x27ac08e813f828e) (w 0x9d4018874d00aa 0x54c20887d88063 0x8dc290889c80ab 0x246445e8561008a)) (q (w 0x1ac0068465027a 0x44e1800f097a 0x85424b80310f66 0x26fc1c989d3023b) (w 0x270c09f89eb017e 0x270a09ec2690002 0x26fc1c98001023a 0x9a44e98269017e))) (q (q (w 0x199423e8126823b 0x1ecc035800d08ee 0x26fc4e982150062 0x413489c3017e) (w 0xdf405c8044824f 0x42c09383511082 0x27ac09089d313b6 0x28405f89bf023a)) (q (w 0x4f413489c30f66 0x1ac00684650002 0xc41bc800f097a 0x2261cc8088817f) (w 0xc43d9835113a6 0x1d3400089c30422 0xde44ed411d817e 0x7743e84127892e))))) (q (q (q (q (w 0x1ec01980170252 0x24641bf818902c6 0x220c0da81fb03f2 0x13e42908559050e) (w 0x127c2cf85970a62 0x11dc23e812710a6 0x1ac0068211023a 0x2fc3a6806100be)) (q (w 0x270c01887b30142 0x24944e940178002 0x158429884c9048a 0x3424080a106fa) (w 0x7bc0c889b480f7 0x1e840bb84c91122 0x11dc1a8807b071e 0x1d3400b89bf0902))) (q (q (w 0x400689c30f66 0x5e05f8031001e 0x1ee12c825712b5 0x12040bb811d8992) (w 0x5c007800d0f4e 0x4f6264800e824f 0x16242e181c1068d 0xa8c324827300ba)) (q (w 0x9141f283590dfe 0x1dfc366413f80f6 0xe0422980b50602 0x13c42ac87c91106) (w 0xa143b885290a5a 0x6b445641418142 0x4fc47587190282 0x1a040508351087e)))) (q (q (q (w 0x11d409e84c5048a 0x5c007806b001a 0xc431080bf0d66 0x4f6000838f024e) (w 0x178a09fc72f0bc5 0x146430841418b5e 0x1f8c19787190b86 0x1d3a0a3c6ff062a)) (q (w 0x1c4c1bc814707b2 0x9cc02e83590142 0x434080bf0d66 0xe3c09380310c42) (w 0x1e320bcc00d002e 0x1c2c206814f0fba 0x14c31a82a5054e 0x1a0405086b306a2))) (q (q (w 0x5e4366417b80ba 0x4f4235827302f6 0x341c781270c42 0x2fc018806b0002) (w 0xacc2b2413d802e 0xf0418882a305da 0x267c36681470efe 0x6d402388ad0dfe)) (q (w 0x21042b080b509f2 0x28448c836306b2 0x188434086b30e26 0xc40358001001a) (w 0x4f41a88017017e 0x14c42c3828282f3 0x8241e2837d0ac2 0x108c08e417b86f2))))))) (q (q (q (q (q (q (w 0x182c0bd89690303 0x2fc018806b0002 0x120409e8351002e 0x340bc87a707ca) (w 0x12040c0417b801e 0x344bf800e8303 0x2d44e784c48337 0xf1416d88410546)) (q (w 0x66c03d816f0816 0xdc40bd818112d2 0x120409387a307ca 0xd4409e81790f4e) (w 0x3c0358001001a 0x49e00b803106f2 0x17209ec76f0769 0x102c0a781590282))) (q (q (w 0xb7c16d88030e32 0x1ec261813d084a 0x1a0405f86b3002e 0x121c01886210002) (w 0x3c1bc876f08ee 0x34093847b07ca 0x4c4011875480f7 0xa640c189711096)) (q (w 0x11ec1f2840b05b6 0x4f616d82e3001a 0x3c243876f0dfe 0x24c1514141801a) (w 0x1bfc00b807b0282 0x49c3b78477090e 0x4fa03dc00d001e 0x21fc05a84cb048a)))) (q (q (q (w 0x1a040188621077e 0xa8c05f86b30002 0x1dbc37f8477090e 0x24e006800f024e) (w 0x24c14c81271095 0xa64425413f85fe 0x6bc2e1414185fe 0x7c02c86ef0e32)) (q (w 0x17421f814707b2 0x2d409b827311a2 0x41df818312e2 0x3c3b7871300d6) (w 0x3423d83e50562 0x1ec049813f0d9a 0x28405f86b3002e 0xc431080010d02))) (q (q (w 0x49c3b78477090e 0xef202cc00d001e 0x1ee42582991102 0x2022049c7f10c0d) (w 0x125c05f81278002 0x286c2cf413f80b2 0xe4c139849f00ba 0x51e33686a50142)) (q (w 0xa0c16981dd0375 0x1cdc294849d093e 0x13c409481a7035a 0x1e3439a891f09e6) (w 0x5660508053133e 0x19f20bcc3f7115a 0x1d1418a831b02be 0x51c0bc879b0ce6))))) (q (q (q (q (w 0x280a0a3c49706f2 0xe4c3a2831502be 0x4fc0a3860b0c26 0x2fc03580010546) (w 0x11ec03d83e508fa 0xbfc23b83f5090e 0xc400b8059092e 0x504006800f06f2)) (q (w 0xfb40f2839080f7 0x1cd40ac82830312 0x1e340a8812900a6 0x2844cf84f10a52) (w 0x221423584c4827f 0x4fc35586a5081a 0x156c48c838f0726 0x13cc0a78291054a))) (q (q (w 0x1e34178863501be 0x1741518053133e 0xd641a882730f46 0x2fc007806b0142) (w 0x3403d8059002e 0xf0c467837a81bf 0x23441e0413f892e 0x1e6c1ec888505ea)) (q (w 0x22a44894141871e 0xf0417b82f5098a 0x5041cf80eb016a 0x19e4139805d00a6) (w 0xa8c09f82a5054e 0x406f86770cda 0x2fc1bc800f00d6 0xd4402c8497002e)))) (q (q (q (w 0x37e006807b06b2 0x3c035821f0235 0x1ec1a8805906f2 0xf0c05f80010cda) (w 0x4fe02c84970002 0x1ac0a0c6a30c69 0x4fc03d8351002e 0x41c2028730828f)) (q (w 0x103c1c9849706f2 0x53c3c6805c820f 0x1c1a0acc40904e6 0x56449785bd03b2) (w 0x103c08383d9068a 0xa941c780a106f2 0x267c4564107854e 0x12742cf815989f2))) (q (q (w 0x11f42358147020e 0x3c035800d0c92 0x1ec02c8017017e 0x4fc05080df0532) (w 0x1c3db805c820f 0x11ac0a784c90f1a 0x1b9c20e84050816 0x50405082a5054e)) (q (w 0x3c0358107127e 0x1ec1ac8351002e 0x4fc06f829d001a 0x1e02c8393071e) (w 0x1c48c81590ac1 0x5c035813f0142 0x46a003c07b06a2 0xbf430583510d2a)))))) (q (q (q (q (q (w 0x1ac00080070c0e 0x16405f8031001e 0x2fc000880900f6 0xf62003c059092e) (w 0x174a03dc8070656 0xe3c25e8919008a 0x121c092879081bf 0x1ec06f835108ee)) (q (w 0x1ac00684650226 0x5c1178031001e 0x1aa4000866d00b2 0x37e05f80070d42) (w 0x127c24d821303d9 0x13c439b84dd0ace 0x220c433801109e6 0x11f42f880b50c62))) (q (q (w 0x11dc4a283bf0306 0x1a7c035846506a2 0x433680a10d4e 0x5c4b880590726) (w 0x22fa083c00d017e 0x1abc31888010efe 0x6d441982ed008e 0x2d427c85670782)) (q (w 0x246442085610ab2 0x1ac0068971020e 0x19b405086a9002e 0x16d400386a10002) (w 0x2fc06f86a50726 0xe3c39e40df80b2 0x2d403d88831012 0x11dc1df86a508fa)))) (q (q (q (w 0x1ac0068351020e 0x19b402c8497001e 0x1c35086a90002 0x73c3184107817e) (w 0x6d41768335008e 0x13e43bf83c1117e 0x24644208561016a 0x19b405086a900d6)) (q (w 0x5c4b880df0002 0x3405f80070d42 0x1ec35240df820e 0x1a8406f838f0726) (w 0x2fc007800d0d52 0x16ea06fc00700b2 0x11c0e7832f0d26 0xe4c00b806b036a))) (q (q (w 0x125c000879b0142 0x132a083c37900b2 0x14a41418245006a 0xbb431d810709e2) (w 0xefc1e088bf06b2 0x25c406f806b0efe 0xe3c03d84f7002e 0xe4c05f800d001e)) (q (w 0xd602c84970002 0xe02083c3f90555 0xdac0e4810700fa 0x134c29b85930a26) (w 0x9340b1813909b6 0x14a4141828703ba 0x13c400887370ab6 0x27b431d85f509e6))))) (q (q (q (q (w 0x35c064888309de 0x13dc0508035016a 0x1ec37186390f36 0x12f403584650002) (w 0x8bc05f8379001e 0xe3c06f8007092e 0x25c402c83970726 0x1e3c2ea800d002e)) (q (w 0x1c02c800f0732 0x1ee06e800e806b 0x1f61df80b510a1 0x1f41a8821f06f9) (w 0x20241bc88cf073e 0x3c0358001006a 0x16424b80bf0062 0x1e1c3b1403581be))) (q (q (w 0x9240ef83f90506 0xd4403b847f0036 0x11dc28185530b22 0x11f43ce8539079e) (w 0x127c179836d05a2 0x167c01b83d70942 0x3423285610ae2 0x1c00784bd00d6)) (q (w 0x1854306860b0c0e 0xc405f80350126 0x1de02c83930002 0x136c2a881b30651) (w 0xbcc4d385010362 0x181430e407d878e 0xc9419182a30b5a 0xdc1eb807d0592)))) (q (q (q (w 0x185430686010c2e 0x1d8a01bc1a50726 0x6c04e83f907ce 0xb941a882cd06fa) (w 0x11f426d84770a8e 0x1cdc250849f02d6 0xdc2b385690ab2 0x8bc007800d0492)) (q (w 0x1804303807b002e 0x14841c980070c2a 0x14c414182870312 0xd4049860b00ee) (w 0x401880bf00b2 0x16c0e7401b80d6 0x21dc17482a3024a 0x185c3c188110a4e))) (q (q (w 0x184c3c1897107ba 0x183c08985e70036 0x1c03d80350c2e 0x2fc018800f001a) (w 0xd7423b4007802e 0x6e24f801788fa 0x400380150b2e 0xf944064031801a)) (q (w 0x7dc0cb815707ee 0x119427d84d50a0e 0x340008007002a 0x122400584ca806b) (w 0xd7403184770346 0xd40b081a900ba 0x24404d809f008e 0x13c428d80e901d6)))))))) (q (q (q (q (q (q (q (w 0x92412681a50062 0x1ac1418287048a 0x40038015001e 0x1cdc00d400b801a) (w 0x1c00a800b0a56 0x4da005c00d0002 0x79c25280d701aa 0x167c27c880d0037)) (q (w 0x54005868f1356 0x2e0068001000e 0x1ac123801710a5 0x340008007002a) (w 0xc61608136802f 0x12941c680d701aa 0x167c27c80e90122 0x11dc1f2847d093e))) (q (q (w 0x2c335835d101a 0x1c00a806b002e 0x4da005c00d0002 0xefc1de82eb00fe) (w 0x257c1c483e50866 0x3c06c835d101a 0x400380150f46 0x2c1c78035801a)) (q (w 0x3540f381368017 0x1294270880d01ae 0x1d8c25c851f0c56 0x4b409486270c7e) (w 0x400380150016 0x125c093400b801a 0xb04293403784fe 0xd74252838d01ae)))) (q (q (q (w 0x1cc05885c880b7 0x7ec0fc816309aa 0x180429084ed071e 0x35402d40778c2a) (w 0x181c03b8091094a 0xc202dc46504ea 0x2754252838d019a 0x1cc26a403186ba)) (q (w 0x7e44e981630162 0x18ac018809103f6 0x16c4e1805f0f66 0x14c42768521050e) (w 0x214c2cf8249049a 0xe3c23e8017093e 0x203401a847707ca 0x54035846506ba))) (q (q (w 0x2c0068001000e 0x3441df400b806e 0xc405380a3026e 0x541ae880d07ca) (w 0x5e0068001000e 0x79c43a8183026d 0xd744e187b30216 0x40038015101a)) (q (w 0x6c2f64031801a 0x13e401881130bce 0xe3c23e849f0b3e 0xd74406803508ee) (w 0x40038015001e 0x2c00b8037001a 0x4f450f84ca8017 0xd43d180d91086))))) (q (q (q (q (w 0x4003801506ba 0x10d400bc00f001a 0x4003801506ba 0x1f944e9401b801a) (w 0x34c07584f30e6e 0x1741c7826f0f66 0x6c4e1874d04da 0x203401a847708fa)) (q (w 0x364035800b06ba 0x40038015001e 0x5c4df400b801a 0x1c00a835d0ede) (w 0x10d4006800f0002 0x3c1ae876f137e 0x340008007002a 0x541ae88df0016))) (q (q (w 0x60068001000e 0x1762005c2a70cb1 0x1a6a007c0f913c6 0x11ea00bc5d10436) (w 0x15ba00dc36103aa 0x1e9c4bf88910322 0xd6228866a8063 0x11041a082d90699)) (q (w 0x224201bc45f08c6 0x98a02dc97f0322 0xa9c1bd405f8912 0xa8c24388da80d7) (w 0x1ce1ec838505b2 0x1de06880cd0c61 0xfa203dc5a30d05 0x263a03ec671091e)))) (q (q (q (w 0x1fe006800107ca 0x24e2f284b30ba1 0x198204dc8dd0d11 0x38c1ee409d81fe) (w 0xbec216826b0782 0x21cc1f2807f05ee 0x25a417184290846 0x5dc2c5897f1122)) (q (w 0x16c00081eb0ade 0x344dc84810f1e 0x7a443a826680ff 0x15bc03f82250442) (w 0x25fc02d800103d6 0x1fe4dc878f001a 0xf4c1eb8319049d 0xe4c4af8976813f))) (q (q (w 0x95432d40a3871e 0x34e064876c817f 0x206c49a83490379 0xf7a06fc83f07be) (w 0x37e06f883f0672 0x5da00cc95d0031 0x71c00040e38902 0x44e07189c8820f)) (q (w 0x1df4188803d0511 0x1afc350403d8c82 0x340e68000824f 0x25ac0f789c8825b) (w 0x38e4bf87a101c6 0x242209cc1090be9 0x9c403f413d91d6 0x5061ae88e8827f)))))) (q (q (q (q (q (w 0x25b2071c05b01c5 0xb6469802d02da 0x51e50087ed0b69 0x55e2f180fd0c41) (w 0x5661358279116d 0x1672010c0210fad 0x2d425f41618282 0x253c05b833b077e)) (q (w 0x25dc044809706a2 0x3f410d800d02c2 0x5244da41618f66 0x9e41018161028a) (w 0x26fc4e9827700ba 0x413881cb0e9a 0x58609f826b001a 0x58e1c782f913b5))) (q (q (w 0x1d7429587370942 0x1ecc4e9821b01fa 0x9ac3a6840f04f2 0x5844de813f137e) (w 0x5ae006800103a2 0x40e8813f02c5 0xe741ee4163801a 0x1d0421f80f102b2)) (q (w 0x274c10d81630b0a 0x9ac3a681ad1372 0x26f409f89bf0822 0x584006800103a2) (w 0x4fe0b588e31382 0x26d40a2827700ba 0x3400081cb03a2 0x5640a4813e82b3)))) (q (q (q (w 0x40e8827700ba 0x1ce43ae413f801a 0x20acc21b0732 0x8b4103416183a6) (w 0x9c40b0862c82c7 0x172a09fc00d027e 0x44dc81cb052a 0x9ac1de83c1018e)) (q (w 0x4fc176827100fe 0x272c014413f801a 0x5861c789188053 0x1672015c02b080d) (w 0x229c45988c7004e 0x33e06782c4804f 0x1aca06fc11f01bd 0x2544cf415782ae))) (q (q (w 0x5de10a81fa82d7 0x62a0bac1751219 0x17720bcc2990882 0x13220bdc5e50962) (w 0x34000823b09a2 0x60425885e48303 0x132a0c4c9d30bba 0xd5c067418b847e)) (q (w 0x33e40383d9127e 0xf619b82bb0079 0x1cc040820303ad 0x3641ab81eb0712) (w 0x1ce1ec893f067a 0x11520c8c27513a5 0x25ba0cbc49d0502 0x320cdc04b118a))))) (q (q (q (q (w 0x64434c41a392fe 0x203400641918bb2 0x174c13489d2835f 0x12c33741b18322) (w 0x15ac0eb41b38b62 0x6720ddc00103d6 0x13740a886e502ce 0x54627a850f09e6)) (q (w 0xc3a0b3c0950311 0x11ec006419d866e 0x6fe1a883e1037b 0x320e0c26112f9) (w 0x1d8400641c98ede 0x2400280010397 0x73609080d28013 0x1b1a0e8c809109d))) (q (q (w 0x174a0eac6cf0962 0xe3c1be41918322 0x7762d485ac83b3 0x77408881010b91) (w 0x7764ab870e8223 0x320efc35d0019 0x11cc00641e7890a 0x7b623b800c83d3)) (q (w 0x320f7c46d0019 0x120400641f788e2 0x81e243800c8407 0x32105c3590019) (w 0x11bc006420d86c6 0x74e0e9800c8427 0x3210dc7bf0019 0x227c006421d9122)))) (q (q (q (w 0x8861fd800c843f 0x32112c64b0019 0x162c006422b91e6 0x8c6329800c845b) (w 0x3211ec4790019 0x21c4006424390ea 0x936430800c8493 0x32127c8bf0019)) (q (w 0x125400642518f4e 0x9564af800c84a7 0x3212ec8d50019 0x113c006426192d2) (w 0x9b6252800c84c7 0x3213dc7a10019 0x63c006427f885a 0x36606c800c831f))) (q (q (w 0x32140c80b0019 0x6840064087810e 0xa16421800c8343 0x32144c28d0019) (w 0x17ac006428d8f5e 0x88e111800c851f 0x32148c4d10019 0x18c00642938906)) (q (w 0xa56232800c80c7 0x3214ec7250019 0x44c006405b80b6 0x17e02f800c8227) (w 0x32018c0310019 0x6c00640a38146 0xa864c4800c8037 0x32071c0e30019))))))) (q (q (q (q (q (q (w 0xa400642ab906e 0xab64fb800c8053 0x320a0c1410019 0x1cc00640cf819e) (w 0x464061876c801b 0x77c17a884a80e7 0x45432e42af850a 0x3cc32e42b381fe)) (q (w 0x3ce2e785ed0212 0x19b408a80730ce5 0x3cc2e7867704de 0x19cc0e0866c856b) (w 0xad430380ff01fa 0x3c433b85cf01e6 0x3f403986068383 0x3cc33b85cf0cda))) (q (q (w 0xad40e6807a856b 0x3ce07981c10cee 0x173a0e0c35103d1 0x3ce07986730566) (w 0x232c49a83711289 0x88403d42b38cee 0x19dc1a489350566 0x7fa03dc11f07ba)) (q (w 0x34c08c83c50236 0x7341a8866d1012 0x544ae89c3128a 0x46634080f30cee) (w 0x25841aa89f312f5 0x46433b89c3128a 0x19b440487da8233 0x12c32b86508237)))) (q (q (q (w 0x25144e1404d809a 0xa6408141cd83be 0x73400a83b51192 0x181c34085cf0342) (w 0x1ec2d8867700e6 0x1ec2d8804d0232 0x1ca026c1190cde 0x103c47340738cee)) (q (w 0x12ac25381b70412 0xf44bd83730cfa 0xc5407986771142 0x169c0cd403d90fa) (w 0x82439a410389e2 0x88c1e289730cda 0x6940b683b703ce 0x894149840b1262))) (q (q (w 0xa941538679132e 0x112c30380f30cee 0x894067416d802a 0x462067c3a9127e) (w 0x7844b7419b80fe 0x3cc1bc85cf078a 0x1ec2d8866f0d02 0x19b403986070336)) (q (w 0x1fc2d186830a22 0xabc1ec41b78cee 0x5403f819b009a 0x19dc069419b836e) (w 0x253c50840d38336 0x14a20dbc607078a 0x194418a82290206 0x6dc079827307b2))))) (q (q (q (q (w 0x46402688090cde 0x16c40cd80730c0e 0x34c090866d00f6 0xc241738960809b) (w 0x25bc27a854d0336 0x5b41e285b101e6 0x6cc0268677019e 0x19bc039860700f6)) (q (w 0xeb414781fe819f 0x33c19b83d9075e 0x63c4bd404d809a 0xf633b83a9007a) (w 0x85c0c383a70a49 0x253c03685890432 0x9cc328803d078a 0x3cc31386750232))) (q (q (w 0x8bc039860701b6 0x19b403d85b10336 0x13406985cf0242 0xc141e288cc807b) (w 0x25844a282e703be 0x181c0d9819b01e6 0x19f401e866f063e 0x1cc03d85b1009a)) (q (w 0x132411d81d6807b 0xbc44b404d83d6 0x45c14289bf13d6 0xd0441287df081e) (w 0x19c22f83150fc6 0x97c0c6847d11e2 0x132c45a82d51092 0x16c221821f0292)))) (q (q (q (w 0x3c07c8612805f 0x19e16d889a801f 0x1a92036c1150271 0x1b60c8806d12aa) (w 0x924039c08704d9 0x21fc0c583be80f7 0x77c1d4881b0436 0x972043c231035e)) (q (w 0x33e03d81af0522 0x19f41e6831b0a39 0xee410e88a30d06 0x34e30380f307a2) (w 0x3cc13481d10cd9 0x22c408d84ca81b7 0x13c429480db0d06 0x19cc1d480f301d2))) (q (q (w 0xb041c6809101a6 0xba417a866f07ca 0x33c14c829f10fe 0x9541df80b5050a) (w 0x1f8430389450bda 0xc5443240d383be 0xefc05a884b0f9a 0x3cc04883e501b7)) (q (w 0x181c1c78141019e 0x206c33981df0fc2 0x34e12a867701a6 0x9cc32889530c79) (w 0xe3440e82a50cde 0x3cc3f0860701a6 0xefc05a828505ce 0x77c0be40d383be)))))) (q (q (q (q (q (w 0xaa433e40f9819e 0x21fc476866f1146 0xc541f280db0f9a 0x13c4339856710ca) (w 0x181c0f180e9007a 0x34c07c8091014e 0x140a08255071e 0xefc05a80cf01e6)) (q (w 0x244e1400583be 0xefc01f80050c52 0x1b02002c1df050a 0x844141403d8eb6) (w 0x193c25886f6807f 0x5240a581450f1e 0x77c09f80ac819f 0x75a069c279015b))) (q (q (w 0x36e00089b903d6 0x34c056808304ea 0x2b606780de8107 0x1db2069c0cf0545) (w 0x33c40d40df819e 0x3e6067875081e7 0x207a081c0cf0ea9 0x33c3ba4115819e)) (q (w 0x46606783a4822f 0x8b208dc0cf0745 0x33c2b74121819e 0x516067824e8273) (w 0x24fa0a4c0cf1269 0x33c3f1414b819e 0x5f6067881882db 0x1020c3c0cf13cd)))) (q (q (q (w 0x33c1404041819e 0x63606789f28317 0x12b2099c0cf0265 0x33c089418f819e) (w 0xc606780308227 0x9a01bc0cf006d 0x33c1564027819e 0x66e06786da8323)) (q (w 0x21a006c0cf0019 0x2640bb4087819e 0x33e27b889c8133 0x27420bbc24b0505) (w 0xefa041c8a10106 0x46404141b383ee 0x1af20e6c835036f 0x9820c0c4b10302))) (q (q (w 0x72421183831412 0x95c11d818f0226 0x60435c411384b2 0x82c14e406180c2) (w 0x23e04780e48303 0xf62072c35f077d 0xcec3e5418f8292 0x16d407d860a83a3)) (q (w 0x98207dc1110ba6 0x3ca024c27f0092 0x41c0fc41118246 0xb0447a412389ba) (w 0x77c136838d010a 0x9d430e40858002 0x79e1ca83d683af 0x35606a80d70a81))))) (q (q (q (q (w 0x18720f5c733093d 0x18426b421987fa 0x87e03082968437 0x261a111c0610b99) (w 0x18403c422580c2 0x596030816480f3 0x70a114c0610735 0x1840b441c380c2)) (q (w 0x186030809e82d3 0xf4a04fc0d504d9 0x13a42b380b101c2 0x1cbc48184f309e2) (w 0x177c082820f012a 0x9b405a80c90bf2 0xe3c37582690d5e 0x75c138867d04aa))) (q (q (w 0x1f7409140e1813e 0x2a427983a90cfa 0x2d406a80e904aa 0x9a435780f704da) (w 0x77c07089450bf2 0x32c1df40d58122 0x77c06a861d014e 0xe340a680868197)) (q (w 0x384065809f0556 0xe5404e408783be 0x16fc08786ac813b 0x1ec267409f8c36) (w 0xe409f82ed0006 0x32e1f2850501ae 0x141406880c7001d 0x35419c80f481ab)))) (q (q (q (w 0xe418780d1018e 0x1eca063c2ed0a0a 0x35628280d101ae 0x644433839313d5) (w 0x26e44e1807f137e 0x5418780d7016a 0xc4c152813f101e 0x141401c82ed0196)) (q (w 0x1ea01cc0d5018e 0x21bc2e8401b8036 0x702063c6890c12 0x32e3a4806b08fa) (w 0x182206ac2190d5d 0x1d2a070c685020a 0x9a43d940f58726 0xf440d8826f01fe))) (q (q (w 0x3dc13489ea81ef 0x4441ed40f7815a 0x9bc07b800f01e2 0x3de17a8284801f) (w 0xa2c1ed83dd01e6 0x3e078826f001e 0x3fe09b813504a5 0x1b2082c18707b9)) (q (w 0x15c07781050186 0x15e053800f01e2 0x46c3b280f7069d 0x3c33380a70316) (w 0x199c1ee805701e2 0x15e00780f100ae 0x3ea036c0e10d19 0x3c45b85c7015a))))))))) (q (q (q (q (q (q (q (q (w 0x39202bc057014f 0x4240c440cd819a 0x34406180770a8a 0x33402b800f077e) (w 0x212007c0a703be 0x87c4c240578122 0x23404582d705e6 0xf4c48d87e50942)) (q (w 0x165c05880b307ae 0x147c28d84eb0eee 0x414a81c703f2 0x6fa03bc3a1042a) (w 0x54c3f381fd038e 0x23609185688117 0x5a2053c3150285 0x2c627584e10a52))) (q (q (w 0x2ce0958129033d 0x30e18e80f512dd 0x256a066c4e30369 0x3ca068c8b500be) (w 0x56a070c38f02be 0x17c05740e5883e 0x4c445340af916a 0x3ce2ab8a1481df)) (q (w 0xf5207ac14907b9 0x18207bc3170792 0x85c26d80618452 0x234037410581ee) (w 0xfc11a8882811b 0x844091852b09e6 0x43e0d685de8213 0xfe01f81230a55)))) (q (q (q (w 0x446078898b028d 0x14c0d0889311c9 0x77c13b820500ba 0x23dc15784608237) (w 0x1edc068413183be 0xd440f140d184fa 0x74c08680e710c6 0x25dc34580530002)) (q (w 0x39c13b811b00ba 0xc74183410d8d12 0x281c0b280b70a9e 0x3941528037034a) (w 0x6840578053083e 0x1a3c13b805d00be 0x26e434686890c56 0x271450a40af821a))) (q (q (w 0x1a2407381df0c06 0x14c0d68164821b 0x1bc2b8827700ba 0x1a5c18d810d12ee) (w 0x18ac344868d015e 0x34a057c9bf0d1e 0x27c30283470342 0x8cc05c8247034a)) (q (w 0x9dc02e810b0972 0x27e4dd89b901ce 0x69420f803701c9 0x68402f8233136a) (w 0x26ec057809f116a 0xde4dc827700ba 0x60c09a8137035d 0x31204fc1df0486))))) (q (q (q (q (w 0x9dc02e89bb0aae 0x39c45b8037015e 0x21404080da806f 0x2d40a240af8002) (w 0x6e444183470c0a 0x48c4dc85b309e6 0x2bc4bb80a10186 0x26fc344866b006a)) (q (w 0xb0406840af806e 0x217a061c07b013e 0x42c0e380910172 0x39c0618001010a) (w 0x30e4dc80050422 0x270c068c0a10211 0x2bc06180e592ee 0x25da057c037137e))) (q (q (w 0x2bc13e40c384da 0x2be4f5803701ce 0x2142b480910245 0xd433589c70552) (w 0x25dc050808c8213 0xd434b831b0212 0xdc4df86890cd6 0x8d401f408d815e)) (q (w 0x2140e3809110be 0x39400282110002 0x27ac01b89bf011a 0x1b425c89fc806f) (w 0xde073803700db 0x23609481990c85 0x132057c13f006d 0x1ec04281ef0102)))) (q (q (q (w 0xccc081801e8103 0x1dfc0a288c10562 0xfc05a8047048a 0x25dc05084ef123e) (w 0xd400081c70102 0xdc05789bf0cd6 0x344040897681cb 0x26fc07289c30002)) (q (w 0x7a040c9b9015e 0x8200fc2b10666 0x243c4328137062a 0x244041838f016a) (w 0x77c42d802184da 0x270a072c03900f6 0x165c4d94109815e 0xa1c037851b089a))) (q (q (w 0x71c2958569113a 0x34434b80010246 0x25dc08480a10422 0x26fc057803701ca) (w 0x39c03689eb0102 0x11c3e640378e9a 0x82c431863102da 0x1b601c8351041a)) (q (w 0x58a040c0670769 0x211413380a500c6 0x27c3fe84cb03c6 0x212c299818310fe) (w 0x202031c1df04da 0x18c0a580010402 0x20601b81a101ce 0xe7a04fc10f00b9)))))) (q (q (q (q (q (w 0x5e0638949002e 0x26fc4dd80c50aae 0x9dc4bb805d0102 0x1d344dc80e700c6) (w 0x3c4416882880c7 0xdc03181a1001e 0xe3c0c74037827e 0x26e401b81ba80c7)) (q (w 0x2060c68284806f 0x189407d40a58106 0x6ec4dc40af81e2 0x34608f80f4818f) (w 0x9b2072c0a90a75 0x5c02e40f5816a 0x1a7400bc0e704ee 0x1a6c07a8977027e))) (q (q (w 0x132410983be8213 0x2242e8410b848a 0x42401a83bf06a2 0x2d434d80f512ee) (w 0xefc109813c806b 0x2d429d80030002 0x268c05b4003827e 0x27ac2fb86c70fe6)) (q (w 0x9dc02e89bf0006 0x8e411a80b90972 0x1a440aa4003827e 0x157420a854d0af2) (w 0xd44173806b00fa 0x142409783bf0782 0x88c10d848f0ae6 0x9b400880a312ee)))) (q (q (q (w 0x2f425c80b50a76 0x193438681f30176 0x1712008c13f0136 0x9dc3f9805d1346) (w 0x17fc04d80110de2 0x8d405c80030e42 0x1c62001c13f0472 0x4609f86cd01e6)) (q (w 0x27a035c0f30e0d 0x174119800b012e 0x2e173806b04ee 0x104402e81590ba9) (w 0x2c36486c504ee 0xefc0ef83c112ee 0xc09f80b50022 0xe01a8295006e))) (q (q (w 0x17b43fb80a10185 0x90c06d400b8bfa 0x8dc11a80030016 0xe05a80350172) (w 0x4d410381cf0081 0x4d2005c1bd03d2 0x77c05481bd0306 0xa94472401187ca)) (q (w 0x14c0088035871a 0x460ef827700ba 0x42035c0ad03c5 0x4609f868902fe) (w 0x444bb80170d35 0x39401a4011827e 0x1fcc0f1401783be 0x6ac2df801713d6))))) (q (q (q (q (w 0x39c4df89bb0466 0x77c13b805d0972 0x26ea01ac13f02fe 0x17409f803500a6) (w 0x19844e9403584ee 0x26fc4e089bb13be 0x17425c813f006e 0x4401a897704ee)) (q (w 0x18c3a44035806e 0x8ac00b847d13d6 0x26ec4e083e504ba 0x277c0654017827e) (w 0x245c2df801712ee 0x13d439b855b0f92 0x27041f280eb09e6 0x225a00bc13f1376))) (q (q (w 0x17606080a30636 0x11f402e806b13d5 0x26fc1f281df04ba 0x4fc4dd80c5096e) (w 0xa9c2d5879480bb 0x16fc02e897713be 0x26ec0ee80170096 0xd44df89c1018a)) (q (w 0xc01b80110972 0x464dc80e7027e 0x71c10884ef12ed 0x26fc00089c300f6) (w 0xdc001801107ca 0x1914218819c8007 0x64c0014011866e 0x5e27280038e9a)))) (q (q (q (w 0x65a01ac0e7015d 0x1cdc2c184c508fa 0x15242a585a7087e 0xa9c1de82e70606) (w 0x55c093820b0822 0xf7406880d5062a 0x171c007886901e2 0x176c08880b70126)) (q (w 0x40407e80e7002e 0x5c01a80370006 0xe03f874d0006 0x77c101812105b9) (w 0xd609b80ee802f 0x77c42d80390041 0xde13580c68043 0x7f40fd81db00f1))) (q (q (w 0x3b4019815300a2 0xce27c852101d2 0x79a025c2e90509 0x4dc09d4051862a) (w 0x18e0ca81c480bb 0x2252035c19512d9 0x6540324079832a 0xb60ca802c80cb)) (q (w 0xaa013c195004d 0x10fc10e402b832a 0x9140d1407b88ce 0x4641d8407b80f6) (w 0xac220888b02de 0x106c203802d00d6 0xb60e680168057 0x7240338371051d))))))) (q (q (q (q (q (q (w 0x227437281c7029e 0x106c1308209051a 0xb60f9802d002a 0x19e0b685a1022d) (w 0x18a001c0370005 0xc3d9403780d2 0x572001c0c704f2 0x3dc030406380b6)) (q (w 0x1d44ca817c80c3 0x1ae20d815d051a 0xa03ac22f0005 0x72c001407d84d2) (w 0x22606b800280ff 0xa049c0c90005 0x96c0014097847e 0x27e13880028137))) (q (q (w 0xa050c8ad0005 0x90400140a384ea 0x2b611d80028153 0xa057c8d10005) (w 0x98c00140b7847a 0x2600480028173 0x7d205dc2910005 0x1d402240bd80ea)) (q (w 0x3060968002808b 0xa061c11d0005 0x230c00140bf817e 0x31e0898002818b) (w 0xca001c0870005 0xa407f403380ea 0x6e0ef801b049a 0x6a014c0970345)))) (q (q (q (w 0x212a00dc1df0306 0x1324265821310fe 0x1d60448093108a 0x942043c4b10d69) (w 0x6433e40298052 0x22606786728033 0x213204bc9af0505 0x22c1c040c98122)) (q (w 0x4ac046862e8117 0xe6410a81ea811b 0x5c401340998132 0x5da013c8a704ca) (w 0x1840d381a9020a 0x32e3c2828680c3 0xae050802b00f1 0x1e64b285d70ba9))) (q (q (w 0x173a045c2a70115 0x21340128673013a 0x2fc15080d0804b 0x19ba05fc5c701f6) (w 0x19f2067c5d5041e 0x1cd427981ad0246 0x3460508053133e 0x176c37980610e19)) (q (w 0x1cd43c688bb02a6 0x13c42b3852900a6 0x18434140d5933e 0x35433a86730b9e) (w 0x143c29485670166 0x1cd44cf84f509e2 0x22c2ed406180a6 0x156c26e80a1041e))))) (q (q (q (q (w 0x27433c408b8aee 0x13cc04586730b9e 0x2022045c0a1133e 0xd0c0fc80ab0242) (w 0x40608009038e 0x13cc26e8095013b 0x1a84336860b02d6 0x132059c0a10ba6)) (q (w 0x5400380090176 0x1ab404388b70166 0x17640c28672809b 0x5c00181ad00f6) (w 0x1203dc0a100a6 0x404281c70192 0x14c03d8809010b 0x41c3fa40b38142))) (q (q (w 0x30409981308193 0x16dc06486c90002 0x19bc0678095129e 0x2ce05080b30baa) (w 0x35644e875d0cf9 0x80c02480c30061 0xb2c122817c8063 0xa0c06a888b02e6)) (q (w 0x2840188209044e 0x29c3404049802a 0x34444e87470b9e 0x124404874f0112) (w 0x71c26e85290ace 0x1c06084f309e2 0x12600a80a1133e 0x18141a380a90289)))) (q (q (q (w 0x3042db86c90266 0x33c4a780c9000e 0xf1402485d50cde 0x22dc05080b3002a) (w 0x83c0424049809a 0x28402981ff02f6 0x12402688b703aa 0x5ec0e381f0810b)) (q (w 0x75402981ff000e 0x21400a80898142 0x272024c04d0092 0x216050899f0f32) (w 0x21404881df0ac5 0x1ec02483e50456 0x1ee00288b7009a 0x33c04a80f513d9))) (q (q (w 0x1ec2ea866f12ca 0x12402688b70142 0x184107817a80f7 0x18404a817a80c3) (w 0x1ec0ea81ff0142 0x186024804d116e 0x22c00381c70049 0xf1400a80a100a6)) (q (w 0x146c02780b0804b 0xf403c80cd0a3e 0x17543378965019e 0xf1401286c30c66) (w 0x2840248061002a 0x9b2012c04d116e 0x21aa01ec0010152 0x1c02280a90f72)))))) (q (q (q (q (q (w 0x187425e802f108e 0x541e280c90c46 0x17243098607007a 0xa5445b804d004a) (w 0x59c04240258142 0x12633686a1007b 0x3201ec03d0009 0x5c1a486cd01c2)) (q (w 0x253c06485b70006 0xf433780cf02ce 0x12401281890142 0x5e04386ac801b) (w 0x754029810703e1 0x624050801703fe 0x584144400d801a 0xefc06f880906a2))) (q (q (w 0x71c03a855b109a 0x5c0b5800709e6 0x19b435085d31246 0xf1400a80250142) (w 0x222408a403d801a 0x116c13d821d071e 0x71c029884d0412 0xa22024c0a1000e)) (q (w 0x37c340835103b2 0x173c03a81e1077e 0x1c279855b0092 0x12604480a1133e) (w 0x71c03a810b0fed 0x12433780cf000e 0x54012803d0112 0x5ea006c00d078a)))) (q (q (q (w 0x2fc00b803d81fa 0x9b2006c025001a 0x1322024c00100ea 0xfc12280070176) (w 0x18740318621041e 0x12400a83c50192 0x188c30385c90142 0x12405f86228093)) (q (w 0x27c012800d0c16 0x824018400d8146 0x14840e386b503f2 0x15c400380c10962) (w 0x1ab42e986a503ce 0x23ac08a80e2804b 0x15c06440318406 0x28400785d90ce6))) (q (q (w 0x1263c581f8801f 0x1aca026c1ef0991 0x19b435786ab00aa 0x89428b404f8ba6) (w 0xdf41b4873500e2 0x278406586190bb6 0x7e40fd843902a6 0x1cdc274808d0032)) (q (w 0x13c439f851b0ab2 0x6b43ae85290a56 0x54404804f078a 0x14e05680d88033) (w 0x1a9202ac0c70345 0xd202bc60b0042 0x19418880090282 0x14bc3bb83d7062a))))) (q (q (q (q (w 0xc02b875d001e 0xe3c15d80a1004e 0x3404f88090106 0x3402a80a5001f) (w 0x15605681a2806b 0xd41f2820304b9 0xe842cf84a080c3 0x1acc04a80330822)) (q (w 0x174c33686a50d56 0x27c40480a10c16 0x27c42b14033852a 0x71c00281df0a36) (w 0xcc3ae80010a52 0xce04f88090142 0x40ef80811149 0xf9411580610066))) (q (q (w 0x3404f8003006a 0x27c02b80268007 0x2019c0a1001a 0x842dd81d100fe) (w 0x28404f8027129e 0x77c42d80910072 0x91402680008043 0x9c0108621007e)) (q (w 0x27c00281cd0142 0x60ef885b0122 0x160b6805302f9 0x73440480010065) (w 0x6340068003013e 0x3404180050efa 0x48419640018006 0x2c474807e800b)))) (q (q (q (w 0x1401c81df035e 0xf94115807302da 0x600680030002 0x5424b805500b1) (w 0xefa001c09f0002 0x24642f883510126 0x1a94359804500ee 0x182c35385d30cda)) (q (w 0x217a002c4bd013e 0x1c0e381f711be 0x19cc0e186808017 0x28433a85cf0cfa) (w 0x32430e4027852a 0x109417040338b92 0x22e420280f90622 0xe4005807f057e))) (q (q (w 0x140138033000e 0x2841e280150e9e 0x27c00080031012 0x172002c295001a) (w 0x19418880090046 0xf641da82b111ae 0xc00281910442 0x16000800d0142)) (q (w 0x80c014877f0c91 0x2e006800507ca 0x24641b481e505dd 0x11404c81a70352) (w 0x282c24680970732 0x177c37c86430e32 0x13c00c861d0cfa 0x284002800b1012)))))))) (q (q (q (q (q (w 0x27c0008015097a 0xc5443c4005852a 0x72405c80250272 0x27c00a866d00da) (w 0x16c10189730062 0x2304081400b801a 0x11c05a82a5048a 0x3b4074837f0506)) (q (w 0x146c270855f0a52 0x89a00cc38f0a3e 0xb42d8899d0182 0x25cc104809f0032) (w 0x54005894f0406 0xe3c006809f0142 0x1ac10189730412 0x27c00083c5065a))) (q (q (w 0x372005c00d000a 0x6606981450152 0x6422080af0efd 0x2c00283b3003e) (w 0x66006809f0002 0x1f1c0818175006d 0x7b200fc29b0562 0x198c1b884c9015a)) (q (w 0xf64017801f076a 0x2c00c81910d6e 0x1400680010142 0x10ac00e88008017) (w 0x1c060813900fe 0x5b40208039005e 0xf940028015016e 0xecc006809f0016)))) (q (q (q (w 0x31200cc0030002 0x26c049805f011e 0xc4403481250086 0xbc0cd800905b6) (w 0x201c05b82c7076a 0x5e435b83e50002 0x2c00680190322 0x22da000c0050006)) (q (w 0x6da000c001017e 0x26c2001c00d0096 0x160bd80a10192 0xf1400b809f03fe) (w 0x404f80030013 0x2e00080168007 0xac00380a90365 0xc04f81cd002a))) (q (q (w 0x12c08c4003801a 0x27c0ef80730156 0x27c1f28009002f 0x260018001001a) (w 0xf940c0801700cd 0xc000800d0012 0x294010800e8007 0x3404f80031012)) (q (w 0x1bc44c40098016 0x6943e68401062a 0xafc50280470f9e 0x1fc295856903e2) (w 0x1c1cc8123038e 0x284002803b02f6 0x541e281ff013e 0x202400080390012))))) (q (q (q (w 0x2c006809f0006 0x6a004c0010c46 0xc004800107ca 0xe6405e400f813e) (w 0x10e40d387370ab6 0x33439a84f302a2 0xc4200bc1b5123e 0xa94009877700a2)) (q (w 0x227402480110a3e 0x5c1cc81c7008e 0x1401d817b000e 0xf140ff809f0142) (w 0x2024000800f002a 0x27c00180090016 0xe0008623001a 0x2c00180010079))) (q (w 0x1f405180010c46 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h59 h61 h76 h95 h97 h109 h110 h117
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1378 95),Z2623,Z3961⟩,⟨(R u65 Z446 65),Z1623,Z2992,Z4048⟩,⟨Z785,Z1965,Z3493,Z4151⟩,⟨Z1057,(R (R Z2196 u47 47) u59 59),Z3823,Z1057⟩⟩,⟨⟨(R u65 Z125 65),Z1429,Z2681,Z3979⟩,⟨Z531,(R u98 Z1742 98),(R (R Z3096 u59 59) u64 64),Z4067⟩,⟨Z819,Z2025,Z3579,Z4167⟩,⟨(R u95 Z1160 95),Z2242,Z3866,(R u95 Z1160 95)⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1485 95),Z2793,(R Z4008 u117 117)⟩,⟨Z646,Z1792,(R u61 Z3184 61),Z4105⟩,⟨(R u82 Z906 82),Z2053,Z3642,(R u82 Z906 82)⟩,⟨Z1227,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3915,Z1227⟩⟩,⟨⟨Z345,Z1542,(R (R Z2909 u119 119) u128 128),(R Z4029 u117 117)⟩,⟨Z690,(R u98 Z1837 98),Z3337,Z4123⟩,⟨Z970,Z2106,Z3724,Z970⟩,⟨(R u18 Z1299 18),Z2488,(R Z3937 u76 76),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,(R Z2644 u123 123),Z3965⟩,⟨(R u65 Z452 65),(R u95 Z1640 95),Z2998,Z4053⟩,⟨Z789,(R (R Z1984 u47 47) u55 55),Z3505,Z4155⟩,⟨(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3830,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1443 u76 76),Z2691,Z3984⟩,⟨Z558,Z1768,(R (R Z3119 u123 123) u128 128),Z4072⟩,⟨(R u18 (R u1 Z833 1) 18),Z2034,Z3614,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1187,Z2255,(R Z3895 u76 76),Z1187⟩⟩,⟨⟨Z308,Z1512,(R Z2804 u117 117),Z4012⟩,⟨(R u109 Z654 109),Z1799,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4110⟩,⟨(R u82 Z912 82),Z2057,Z3680,(R u82 Z912 82)⟩,⟨Z1260,Z2343,(R Z3919 u76 76),Z1260⟩⟩,⟨⟨Z387,(R u127 (R u95 Z1583 95) 127),(R u61 Z2919 61),Z4033⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z1880 109),Z3434,(R Z4136 u117 117)⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3760,(R u18 Z982 18)⟩,⟨(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),Z3942,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z88,Z1401,Z2652,Z3970⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),Z3013,Z4058⟩,⟨Z794,(R (R Z2009 u111 111) u119 119),Z3543,(R Z4159 u117 117)⟩,⟨(R u82 Z1120 82),Z2226,Z3848,(R u82 Z1120 82)⟩⟩,⟨⟨Z194,(R u61 Z1454 61),Z2697,Z3988⟩,⟨Z588,Z1778,(R u63 (R u61 Z3126 61) 63),Z4076⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,Z3619,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1197,(R Z2271 u76 76),Z3901,Z1197⟩⟩,⟨⟨Z317,Z1516,(R (R Z2881 u55 55) u64 64),Z4017⟩,⟨(R u109 Z659 109),(R u34 Z1811 34),Z3319,Z4115⟩,⟨Z922,Z2064,Z3690,Z922⟩,⟨Z1274,Z2435,(R Z3924 u76 76),Z1274⟩⟩,⟨⟨(R u1 Z411 1),(R u127 (R u95 Z1592 95) 127),Z2958,Z4039⟩,⟨Z777,Z1905,Z3460,Z4140⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3764,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z3946,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1411,Z2670,Z3975⟩,⟨Z522,(R u98 Z1735 98),Z3091,Z4062⟩,⟨Z807,Z2016,Z3561,Z4163⟩,⟨(R (R Z1151 u31 31) u55 55),Z2233,Z3860,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u61 Z1467 61),(R u61 Z2717 61),Z3999⟩,⟨Z621,Z1782,(R u63 (R u61 Z3139 61) 63),(R Z4093 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2046,Z3635,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1218,(R Z2275 u76 76),Z3907,Z1218⟩⟩,⟨⟨Z333,Z1535,Z2898,Z4023⟩,⟨Z665,(R u98 Z1826 98),Z3327,(R Z4119 u117 117)⟩,⟨Z950,(R u109 Z2096 109),Z3716,Z950⟩,⟨Z1285,(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z3931 u76 76),Z1285⟩⟩,⟨⟨(R u1 Z423 1),(R u127 (R u95 Z1598 95) 127),(R Z2963 u125 125),Z4044⟩,⟨Z781,(R u98 Z1938 98),Z3467,Z4145⟩,⟨(R u82 Z1012 82),Z2170,Z3789,(R u82 Z1012 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2604,Z3957,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1379 95),Z2636,Z3962⟩,⟨(R u65 Z447 65),(R (R Z1629 u31 31) u64 64),Z2994,Z4049⟩,⟨Z786,(R (R Z1979 u47 47) u55 55),Z3495,Z4152⟩,⟨(R Z1072 u117 117),Z2198,Z3826,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1433,Z2682,Z3980⟩,⟨Z551,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3111,Z4068⟩,⟨Z823,Z2028,Z3601,Z823⟩,⟨(R Z1178 u119 119),Z2250,Z3868,(R Z1178 u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1498 u125 125),Z2794,Z4009⟩,⟨(R u109 Z648 109),(R Z1794 u97 97),Z3221,Z4106⟩,⟨(R u82 Z907 82),Z2054,Z3644,(R u82 Z907 82)⟩,⟨Z1228,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3916,Z1228⟩⟩,⟨⟨Z346,Z1545,(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨Z700,(R u98 Z1839 98),Z3339,Z4133⟩,⟨(R u18 Z971 18),(R u109 Z2109 109),Z3745,(R u18 Z971 18)⟩,⟨(R u18 Z1305 18),Z2513,(R Z3938 u76 76),(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1395,(R (R Z2645 u119 119) u123 123),Z3966⟩,⟨Z471,Z1643,Z3003,Z4054⟩,⟨Z790,(R (R Z2005 u111 111) u119 119),Z3506,Z4156⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3831,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1445 u76 76),Z2692,Z3985⟩,⟨(R Z559 u76 76),Z1769,(R (R Z3120 u123 123) u128 128),Z4073⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,Z3616,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,Z2257,Z3896,Z1190⟩⟩,⟨⟨Z309,Z1513,Z2859,Z4014⟩,⟨Z656,(R u34 Z1800 34),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4111⟩,⟨(R u82 Z914 82),Z2058,Z3683,(R u82 Z914 82)⟩,⟨Z1265,Z2344,(R Z3921 u76 76),Z1265⟩⟩,⟨⟨Z400,(R u127 (R u95 Z1586 95) 127),Z2946,Z4034⟩,⟨(R (R Z748 u31 31) u47 47),(R u109 Z1887 109),Z3437,Z4137⟩,⟨(R u18 Z983 18),(R u34 Z2131 34),Z3761,(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),Z3943,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1403,Z2653,Z3972⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),Z3015,Z4059⟩,⟨Z795,(R (R Z2010 u111 111) u119 119),Z3553,(R Z4160 u117 117)⟩,⟨(R u82 Z1121 82),Z2229,Z3849,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u61 Z1456 61),Z2699,Z3993⟩,⟨Z590,Z1779,(R u63 (R u61 Z3128 61) 63),Z4077⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,Z3620,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1199,(R Z2272 u76 76),Z3902,Z1199⟩⟩,⟨⟨Z320,Z1525,(R (R Z2883 u55 55) u64 64),Z4018⟩,⟨(R u109 Z660 109),(R u34 Z1813 34),Z3321,Z4116⟩,⟨Z935,(R Z2089 u45 45),Z3697,Z935⟩,⟨Z1277,(R (R Z2458 u47 47) u64 64),(R Z3925 u76 76),Z1277⟩⟩,⟨⟨(R u1 Z414 1),(R u127 (R u95 Z1594 95) 127),(R (R Z2959 u123 123) u125 125),Z4041⟩,⟨Z778,(R u34 Z1916 34),Z3463,Z4141⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3774,(R u82 Z1007 82)⟩,⟨Z1341,(R u98 (R u82 Z2586 82) 98),Z3950,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1413,Z2678,(R Z3976 u117 117)⟩,⟨Z524,(R u98 Z1736 98),(R (R Z3092 u59 59) u64 64),Z4063⟩,⟨Z812,Z2019,Z3572,Z4164⟩,⟨(R (R Z1153 u31 31) u55 55),Z2236,Z3861,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1474 95),(R u61 Z2718 61),Z4000⟩,⟨Z630,Z1789,(R u61 (R Z3149 u45 45) 61),Z4097⟩,⟨(R u82 Z901 82),Z2047,Z3637,(R u82 Z901 82)⟩,⟨Z1223,(R u109 Z2320 109),Z3909,Z1223⟩⟩,⟨⟨Z335,Z1536,Z2901,Z4025⟩,⟨Z671,(R u98 Z1827 98),Z3328,Z4120⟩,⟨Z952,(R u109 Z2097 109),Z3719,Z952⟩,⟨(R u18 Z1290 18),(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z3934 u76 76),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u127 (R u95 Z1599 95) 127),(R (R Z2964 u123 123) u125 125),(R Z4045 u117 117)⟩,⟨Z782,(R u98 Z1943 98),Z3488,Z4147⟩,⟨Z1023,(R (R Z2191 u47 47) u59 59),Z3794,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3958,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1384 95),(R (R Z2641 u119 119) u123 123),Z3963⟩,⟨(R u65 Z449 65),(R (R Z1630 u31 31) u64 64),Z2995,Z4050⟩,⟨Z787,(R (R Z1982 u47 47) u55 55),Z3496,(R Z4153 u117 117)⟩,⟨Z1076,(R (R Z2217 u111 111) u123 123),Z3828,Z1076⟩⟩,⟨⟨(R u65 Z127 65),Z1438,Z2683,Z3982⟩,⟨Z554,Z1746,Z3112,Z4070⟩,⟨(R Z824 u76 76),Z2029,Z3602,(R Z824 u76 76)⟩,⟨Z1182,Z2252,Z3872,Z1182⟩⟩,⟨⟨(R Z298 u66 66),Z1500,Z2795,Z4010⟩,⟨(R u109 Z651 109),(R Z1795 u97 97),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4108⟩,⟨(R u82 Z909 82),Z2055,Z3649,(R u82 Z909 82)⟩,⟨Z1229,Z2341,Z3917,Z1229⟩⟩,⟨⟨Z347,Z1546,Z2912,Z4031⟩,⟨(R Z722 u110 110),Z1850,Z3359,Z4134⟩,⟨(R u18 Z972 18),(R Z2114 u97 97),Z3756,(R u18 Z972 18)⟩,⟨(R u18 Z1306 18),(R (R Z2537 u97 97) u117 117),(R Z3939 u76 76),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1399,(R (R Z2646 u119 119) u123 123),Z3967⟩,⟨Z472,Z1644,Z3004,Z4056⟩,⟨Z792,(R Z2006 u111 111),Z3536,Z4157⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3832,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1446 u76 76),Z2693,Z3986⟩,⟨(R Z561 u76 76),Z1770,(R (R Z3122 u123 123) u128 128),(R Z4074 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,Z3617,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1191,Z2261,Z3897,Z1191⟩⟩,⟨⟨Z310,Z1514,Z2878,Z4015⟩,⟨(R u109 Z657 109),(R u34 Z1802 34),Z3317,Z4112⟩,⟨(R u82 (R Z916 u66 66) 82),Z2059,Z3684,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,Z2345,(R Z3922 u76 76),Z1268⟩⟩,⟨⟨Z402,(R u127 (R u95 Z1588 95) 127),Z2947,Z4035⟩,⟨(R (R Z749 u31 31) u47 47),(R u109 Z1893 109),Z3439,Z4138⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3762,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z3944,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1404,Z2656,Z3973⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),Z3017,(R Z4060 u117 117)⟩,⟨Z796,Z2011,Z3559,(R Z4161 u117 117)⟩,⟨Z1129,Z2230,Z3854,Z1129⟩⟩,⟨⟨(R u1 Z211 1),(R u61 Z1457 61),(R u61 Z2708 61),Z3995⟩,⟨Z618,Z1780,(R u63 (R u61 Z3135 61) 63),Z4078⟩,⟨(R u82 (R u65 Z864 65) 82),Z2044,Z3632,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1200,(R Z2273 u76 76),Z3903,Z1200⟩⟩,⟨⟨Z330,Z1530,(R (R Z2884 u55 55) u64 64),Z4019⟩,⟨(R u109 Z663 109),(R u34 Z1814 34),Z3324,Z4117⟩,⟨Z938,(R u109 Z2091 109),Z3703,Z938⟩,⟨Z1280,(R (R Z2459 u47 47) u64 64),(R Z3928 u76 76),Z1280⟩⟩,⟨⟨(R u1 Z417 1),(R u127 (R u95 Z1595 95) 127),(R (R Z2960 u123 123) u125 125),Z4042⟩,⟨Z779,(R u98 Z1932 98),Z3464,(R Z4143 u117 117)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3784,(R u82 Z1009 82)⟩,⟨Z1349,(R u98 (R u82 Z2587 82) 98),Z3952,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1424,Z2679,Z3977⟩,⟨Z528,(R u98 Z1737 98),(R (R Z3093 u59 59) u64 64),Z4064⟩,⟨Z813,Z2020,Z3575,Z4165⟩,⟨(R (R Z1154 u31 31) u55 55),Z2240,Z3863,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1476 95),(R u61 Z2720 61),Z4006⟩,⟨Z632,Z1790,Z3177,Z4101⟩,⟨(R u82 Z902 82),Z2051,Z3639,(R u82 Z902 82)⟩,⟨Z1224,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3912,Z1224⟩⟩,⟨⟨Z341,Z1539,(R (R Z2906 u119 119) u128 128),Z4027⟩,⟨Z677,(R u98 Z1828 98),Z3333,Z4121⟩,⟨Z963,(R u109 Z2102 109),Z3721,Z963⟩,⟨(R u18 Z1293 18),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R Z3935 u76 76) u117 117),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u95 Z1600 95),Z2965,Z4046⟩,⟨Z783,(R u98 Z1950 98),Z3489,Z4148⟩,⟨Z1027,(R (R Z2193 u47 47) u59 59),Z3799,Z1027⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3959,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1391 u123 123),(R (R Z2642 u119 119) u123 123),Z3964⟩,⟨(R u65 Z450 65),(R (R Z1631 u31 31) u64 64),Z2997,Z4051⟩,⟨Z788,(R (R Z1983 u47 47) u55 55),Z3500,Z4154⟩,⟨(R u18 Z1081 18),(R Z2218 u111 111),Z3829,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1441 u76 76),Z2690,Z3983⟩,⟨Z556,Z1763,(R (R Z3118 u123 123) u128 128),Z4071⟩,⟨(R Z826 u76 76),Z2031,Z3613,(R Z826 u76 76)⟩,⟨Z1184,Z2254,Z3881,Z1184⟩⟩,⟨⟨Z300,Z1503,(R Z2802 u117 117),Z4011⟩,⟨(R u109 Z653 109),(R Z1796 u97 97),(R (R Z3225 u125 125) u128 128),(R Z4109 u117 117)⟩,⟨(R u82 Z910 82),Z2056,Z3651,(R u82 Z910 82)⟩,⟨Z1235,Z2342,(R Z3918 u76 76),Z1235⟩⟩,⟨⟨Z378,Z1547,(R u61 Z2918 61),Z4032⟩,⟨Z724,Z1852,Z3395,Z4135⟩,⟨(R u18 Z981 18),(R u34 Z2122 34),Z3758,(R u18 Z981 18)⟩,⟨(R u18 Z1308 18),(R (R Z2539 u97 97) u117 117),Z3940,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1400,Z2647,Z3969⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1658 u128 128),Z3010,Z4057⟩,⟨Z793,(R (R Z2008 u111 111) u119 119),Z3540,(R Z4158 u117 117)⟩,⟨(R u82 Z1115 82),Z2223,Z3847,(R u82 Z1115 82)⟩⟩,⟨⟨Z174,Z1447,Z2696,Z3987⟩,⟨(R Z563 u76 76),Z1777,(R u63 (R u61 Z3125 61) 63),Z4075⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,Z3618,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1192,Z2266,Z3900,Z1192⟩⟩,⟨⟨Z314,Z1515,(R (R Z2880 u55 55) u64 64),Z4016⟩,⟨Z658,(R u34 Z1803 34),Z3318,Z4113⟩,⟨Z917,Z2060,Z3688,Z917⟩,⟨Z1271,(R Z2354 u45 45),(R Z3923 u76 76),Z1271⟩⟩,⟨⟨Z406,(R u127 (R u95 Z1589 95) 127),Z2948,Z4038⟩,⟨(R Z772 u111 111),(R (R Z1901 u97 97) u117 117),Z3445,Z4139⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3763,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R u98 (R u82 Z2577 82) 98),Z3945,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1406,Z2664,Z3974⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),Z3071,Z4061⟩,⟨Z797,Z2013,Z3560,Z4162⟩,⟨Z1135,Z2231,Z3858,Z1135⟩⟩,⟨⟨(R u65 Z227 65),(R u61 Z1466 61),(R u61 Z2709 61),Z3996⟩,⟨Z620,Z1781,(R u63 (R u61 Z3137 61) 63),Z4081⟩,⟨(R u82 (R u65 Z866 65) 82),Z2045,Z3633,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,(R Z2274 u76 76),Z3906,Z1202⟩⟩,⟨⟨Z331,Z1533,Z2897,Z4022⟩,⟨(R u109 Z664 109),(R u34 Z1815 34),Z3325,Z4118⟩,⟨Z940,Z2093,Z3706,Z940⟩,⟨Z1282,(R (R Z2460 u47 47) u64 64),(R Z3929 u76 76),Z1282⟩⟩,⟨⟨(R u1 Z421 1),(R u127 (R u95 Z1597 95) 127),(R (R Z2961 u123 123) u125 125),Z4043⟩,⟨Z780,(R u98 Z1937 98),Z3465,(R Z4144 u117 117)⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3787,(R u82 Z1011 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2594,(R Z3956 u117 117),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1427,Z2680,Z3978⟩,⟨Z529,(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),Z4065⟩,⟨Z818,Z2021,Z3578,Z4166⟩,⟨(R (R Z1155 u31 31) u55 55),Z2241,Z3864,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1479,Z2753,(R Z4007 u117 117)⟩,⟨(R Z643 u45 45),Z1791,(R u61 Z3183 61),Z4103⟩,⟨(R u82 Z903 82),Z2052,Z3641,(R u82 Z903 82)⟩,⟨Z1226,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),(R Z3913 u117 117),Z1226⟩⟩,⟨⟨Z344,Z1541,(R (R Z2907 u119 119) u128 128),Z4028⟩,⟨Z678,(R u98 Z1836 98),Z3335,Z4122⟩,⟨Z964,(R u109 Z2103 109),Z3722,Z964⟩,⟨(R u18 Z1297 18),(R (R Z2486 u111 111) u128 128),(R Z3936 u76 76),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z443 65),Z1606,Z2990,Z4047⟩,⟨Z784,Z1958,Z3491,Z4150⟩,⟨Z1039,(R (R Z2195 u47 47) u59 59),Z3800,Z1039⟩,⟨(R u95 Z1372 95),(R (R Z2620 u55 55) u59 59),Z3960,(R u95 Z1372 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
