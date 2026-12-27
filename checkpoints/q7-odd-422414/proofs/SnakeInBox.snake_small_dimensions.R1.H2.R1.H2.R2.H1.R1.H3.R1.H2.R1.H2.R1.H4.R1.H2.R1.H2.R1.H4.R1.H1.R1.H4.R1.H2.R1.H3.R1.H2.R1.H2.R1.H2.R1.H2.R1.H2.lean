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
private def s2404126 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524493969) (lf 1540278906820018198) (lf 3490145)) (node (lf 26940249612303) (lf 33539064487963) (lf 1612345848116297798) (lf 16241279000)) (node (lf 12550627475) (lf 1679561) (lf 7852679219) (lf 105565330604086)) (node (lf 1859747) (lf 114363102478478) (lf 3514795) (lf 133057014022256))) (node (node (lf 13355786375) (lf 133602945179827) (lf 66526963769417) (lf 3441009)) (node (lf 5570453523) (lf 35738222026781) (lf 136905372803303) (lf 10940039198)) (node (lf 17044242358287) (lf 127007083520135) (lf 136905641320661) (lf 123157785346106)) (node (lf 10847144904496058220550) (lf 123709085573321) (lf 3309861) (lf 10847144904496058220550))) (node (node (lf 5033287691) (lf 12416622741) (lf 1654938) (lf 3383707)) (node (lf 47832447000599) (lf 139101174472861) (lf 15839543498) (lf 1425443)) (node (lf 53328528793629) (lf 14027399305) (lf 1693419987324829752) (lf 136352327729216)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 3522881) (lf 15637749927))) (node (node (lf 87420906365067) (lf 12282388631) (lf 15101198496) (lf 136349106503696)) (node (lf 84628054252200188107210760) (lf 1581121) (lf 132507057627309) (lf 16912769148)) (node (lf 88521357631633) (lf 6241787981) (lf 8389369917) (lf 123159664394326)) (node (lf 12685025453) (lf 1744981) (lf 3457359) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 132503030833297) (lf 118761685926038) (lf 3309923)) (node (lf 114909770817679) (lf 12685107379) (lf 128108608643239) (lf 10940022812)) (node (lf 33537051025429) (lf 125358554317000) (lf 134706483716275) (lf 123157516910646)) (node (lf 1482915) (lf 53331750412365) (lf 3424537) (lf 138554706460786))) (node (node (lf 11208417415) (lf 133602945163411) (lf 123709622509769) (lf 3539313)) (node (lf 14161207443) (lf 68723839311925) (lf 136904835915945) (lf 105563719991326)) (node (lf 1288046537603203086) (lf 127008023044231) (lf 134706483601589) (lf 131953878499386)) (node (lf 127004935774343) (lf 123709085573265) (lf 3277107) (lf 127004935774343))) (node (node (lf 11476885643) (lf 16443154581) (lf 53332555767837) (lf 10939924496)) (node (lf 47830836371463) (lf 9298023808194401697964) (lf 15168258218) (lf 12482723875)) (node (lf 35736342749201) (lf 43435877294091) (lf 136905574121656) (lf 15033172035)) (node (lf 8560118009301034123400) (lf 63227757748243) (lf 3260741) (lf 8560118009301034123400))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 16309346531) (lf 1335320)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 62129454063665) (lf 1425475)) (node (lf 106113677893777) (lf 15906480331) (lf 16980541628) (lf 136354475212896)) (node (lf 11745452199) (lf 6241853525) (lf 3342675) (lf 11745452199)))) (node (node (node (lf 89070240874630) (lf 7084346957107568115856) (lf 53332287348821) (lf 3457383)) (node (lf 7674638247921714299016) (lf 12550824107) (lf 127558852591782) (lf 105563585773596)) (node (lf 103914386186389) (lf 47834057990151) (lf 134156727763122) (lf 131953610063926)) (node (lf 1482925) (lf 53331750412305) (lf 3359007) (lf 1482925))) (node (node (lf 9740205152083120300038) (lf 4094074931) (lf 136904298930377) (lf 3424633)) (node (lf 117110136348821) (lf 95509714816837451367415836) (lf 136904835670185) (lf 123155906297886)) (node (lf 10671579287) (lf 1646665) (lf 9298276040563618513076) (lf 12885450816)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 3506487) (lf 6715398561535624495238))) (node (node (lf 918828891648401546) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 105562780467216)) (node (lf 118209782145159) (lf 1581215) (lf 16980517101) (lf 1335363)) (node (lf 35736342732825) (lf 1679563) (lf 1024059) (lf 16643981379)) (node (lf 11745452171) (lf 16309199059) (lf 3342663) (lf 11745452171))) (node (node (lf 113810124955787) (lf 66524816023593) (lf 893029) (lf 12885426200)) (node (lf 87421711769739) (lf 12953526433) (lf 132507057856721) (lf 1425509)) (node (lf 864779649745649808) (lf 1695823) (lf 3187075) (lf 16643981413)) (node (lf 792729753094504590) (lf 14295916693) (lf 3490135) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 32439284424723) (lf 53332287348761) (lf 3244397)) (node (lf 1204243) (lf 846779546229620890) (lf 62129454243913) (lf 133051376877596)) (node (lf 846764701413228692) (lf 127007486189767) (lf 66528306159701) (lf 105565599039546)) (node (lf 1368103) (lf 62128917192721) (lf 3522847) (lf 1368103))) (node (node (lf 110512261111943) (lf 7852236853) (lf 1117015867454554312) (lf 3187075)) (node (lf 47830433718291) (lf 139100906021037) (lf 15906660555) (lf 131951999451166)) (node (lf 1318945) (lf 15638012103) (lf 2039929) (lf 15369502784)) (node (lf 3825606697) (lf 132506252353681) (lf 3375425) (lf 3825606697))) (node (node (lf 43431850270731) (lf 101717107957911) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 963870386419851398) (lf 1499311) (lf 16980484269) (lf 16241279011)) (node (lf 35736342700049) (lf 1663115) (lf 8389566573) (lf 131955220676686)) (node (lf 7315267629) (lf 14430134419) (lf 3342667) (lf 7315267629))) (node (node (lf 113811198697607) (lf 136902151184565) (lf 1941733) (lf 15033171992)) (node (lf 12550643867) (lf 680003) (lf 132506990543024) (lf 16241770610)) (node (lf 811043) (lf 1504246261309030414) (lf 3326211) (lf 131956831289446)) (node (lf 35737416572945) (lf 47834326425623) (lf 3375457) (lf 35737416572945))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030849705) (lf 119311441748167) (lf 3514795)) (node (lf 44533509398537) (lf 4094124083) (lf 1612345848116068390) (lf 16643981336)) (node (lf 12550627467) (lf 1745097) (lf 64329148424243) (lf 12214362166)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 3547567) (lf 136355548954736))) (node (node (lf 10134610055) (lf 133603213615283) (lf 66526963769369) (lf 3457393)) (node (lf 14161191059) (lf 68723839311931) (lf 132506789404873) (lf 11678236702)) (node (lf 1288047087694594070) (lf 127008023109831) (lf 136905641320629) (lf 12483076154)) (node (lf 96218610196615) (lf 132505178595529) (lf 3326245) (lf 96218610196615))) (node (node (lf 10403045515) (lf 16443187381) (lf 14094516378) (lf 9663873040)) (node (lf 30238650327059) (lf 139100905971869) (lf 15839543466) (lf 1425571)) (node (lf 18144022437905) (lf 15638143177) (lf 136905641238745) (lf 138551351017536)) (node (lf 12416589993) (lf 1728595) (lf 3547567) (lf 12416589993))) (node (node (lf 96216999387275) (lf 1515577) (lf 123709555343520) (lf 138548129792016)) (node (lf 1269787) (lf 35737953509409) (lf 9298240007367613317292) (lf 12215238710)) (node (lf 123705863954589) (lf 7315628109) (lf 139104664527037) (lf 131955757547606)) (node (lf 15906349229) (lf 5973385299) (lf 3490127) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 132504104607913) (lf 118761685827734) (lf 3342691)) (node (lf 97317584773261) (lf 12685107371) (lf 128108608413863) (lf 11678220316)) (node (lf 51131384569883) (lf 1630279) (lf 134706483585203) (lf 12214640694)) (node (lf 1417385) (lf 53331750412361) (lf 3522841) (lf 138555109113976))) (node (node (lf 13355901063) (lf 133603213598867) (lf 136904298930391) (lf 3342709)) (node (lf 12013756563) (lf 35738221912093) (lf 136905372803273) (lf 10603749406)) (node (lf 88521357615255) (lf 963883583378350214) (lf 139104933028053) (lf 133053390143546)) (node (lf 127005875364007) (lf 132505178595473) (lf 3359031) (lf 127005875364007))) (node (node (lf 13624369291) (lf 1499191) (lf 68725987057741) (lf 11678122000)) (node (lf 47832447049751) (lf 1581243) (lf 1941613) (lf 12483584058)) (node (lf 53328528793617) (lf 1486229663507824650) (lf 136905573990584) (lf 15435874371)) (node (lf 11745468587) (lf 12470512450370236071954) (lf 3293509) (lf 11745468587))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 1089997568963535010) (lf 1425432)) (node (lf 32437673615379) (lf 1441187618644951072) (lf 1657386792527921232) (lf 13825851470)) (node (lf 123705863938193) (lf 15906513101) (lf 16980476092) (lf 138553498501216)) (node (lf 96218744414351) (lf 6241820693) (lf 3359063) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 1466419) (lf 66526426882133) (lf 3506535)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 127008761233574) (lf 10469531676)) (node (lf 103914386186381) (lf 98531217785703672605851654) (lf 133605831098546) (lf 133053121708086)) (node (lf 1876141) (lf 62127843434513) (lf 3440927) (lf 1876141))) (node (node (lf 9740205152083657170950) (lf 7852171315) (lf 9150593986187843240136) (lf 3449251)) (node (lf 116560313360530) (lf 106115557187741) (lf 8855486620552901755048) (lf 10604027934)) (node (lf 10671579279) (lf 7047159881) (lf 9150688575524852891828) (lf 113262583201856)) (node (lf 8486322021408760414342) (lf 132506252353737) (lf 3522871) (lf 8486322021408760414342))) (node (node (lf 918828892453707914) (lf 1396146124410372118) (lf 1843297) (lf 9664225296)) (node (lf 819742003734659206) (lf 1532087) (lf 16175177933) (lf 13825761358)) (node (lf 53328528777241) (lf 1695947) (lf 942139) (lf 16912449603)) (node (lf 12550758539) (lf 14295916691) (lf 3162443) (lf 12550758539))) (node (node (lf 113811198697611) (lf 66524816023577) (lf 958565) (lf 548888)) (node (lf 10671595675) (lf 12953460897) (lf 132507057856689) (lf 1876142)) (node (lf 1008911880453079184) (lf 1504246261309063238) (lf 3227907) (lf 16644874360)) (node (lf 1450033) (lf 16443449557) (lf 3539287) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 63225878470707) (lf 66526426882121) (lf 3342701)) (node (lf 1812111379) (lf 1548349) (lf 66528037642313) (lf 136349911810076)) (node (lf 846763051944411276) (lf 113812943986823) (lf 68727597867093) (lf 12482797626)) (node (lf 56628540153895) (lf 123709085573325) (lf 3178789) (lf 56628540153895))) (node (node (lf 110512261177481) (lf 12416622771) (lf 14161633435) (lf 3219847)) (node (lf 30238650343447) (lf 139100906021021) (lf 15906660523) (lf 133051511095326)) (node (lf 18144022470681) (lf 13490512009) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 7046897705) (lf 8855446076609906966728) (lf 3440961) (lf 7046897705))) (node (node (lf 43432789811215) (lf 12416639143) (lf 1585320401054597152) (lf 15369109520)) (node (lf 31338296188951) (lf 1499295) (lf 15906480301) (lf 16241680498)) (node (lf 53328528744465) (lf 1679437) (lf 8389566557) (lf 133054732320846)) (node (lf 11879686315) (lf 133605092909203) (lf 3391821) (lf 11879686315))) (node (node (lf 113811198828687) (lf 136902151184553) (lf 2007269) (lf 1875992)) (node (lf 10671579283) (lf 811075) (lf 132506722107568) (lf 16644423800)) (node (lf 1368227) (lf 1504245711217672206) (lf 3350935) (lf 133056342933606)) (node (lf 62126769446953) (lf 1540279456911474758) (lf 3408225) (lf 62126769446953))))) (node (node (node (node (lf 1138823) (lf 132503030849681) (lf 118211661586583) (lf 3539297)) (node (lf 82209907429036952849072136) (lf 4094124059) (lf 1612345298024710182) (lf 16912449560)) (node (lf 6862900449933387776138) (lf 1745101) (lf 7718199347) (lf 113261912113206)) (node (lf 1384611) (lf 113813011087502) (lf 3326217) (lf 138554572243056))) (node (node (lf 11208351879) (lf 133602810945683) (lf 123709622509781) (lf 3482023)) (node (lf 10403111059) (lf 68723570860061) (lf 132506789404841) (lf 100066161770526)) (node (lf 1288047087694594062) (lf 118211393151111) (lf 139104664576213) (lf 15369453626)) (node (lf 127005338443943) (lf 114912858284177) (lf 3309863) (lf 127005338443943))) (node (node (lf 11476787339) (lf 12685058197) (lf 14094516378) (lf 85771570872336)) (node (lf 47830836371475) (lf 139100905906333) (lf 15839346858) (lf 12214255651)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 136905641238713) (lf 13825065027)) (node (lf 15637815465) (lf 63227757764691) (lf 3178821) (lf 15637815465))) (node (node (lf 113809185431691) (lf 35737953558581) (lf 1859683) (lf 10469212184)) (node (lf 17044376608787) (lf 1441187618913452080) (lf 1974385) (lf 12483674170)) (node (lf 123705863954577) (lf 100344827939109294114947084) (lf 16980541676) (lf 133055269191766)) (node (lf 11879702699) (lf 6241820755) (lf 3539279) (lf 11879702699)))) (node (node (node (lf 1335435) (lf 132503030800529) (lf 118211594469526) (lf 3359079)) (node (lf 6493974569610265067656) (lf 12685107355) (lf 127558852821190) (lf 100066027552796)) (node (lf 88521223397517) (lf 47834058006599) (lf 134156727894226) (lf 15369420854)) (node (lf 1482921) (lf 62127843434569) (lf 3244315) (lf 1482921))) (node (node (lf 13356032135) (lf 6863008549520194945170) (lf 136903762043081) (lf 3252619)) (node (lf 14161240211) (lf 68723839311917) (lf 136905372803241) (lf 113260301500446)) (node (lf 88521357615247) (lf 1035941177416278150) (lf 139104933028021) (lf 136351925076026)) (node (lf 127005338427527) (lf 132506252353741) (lf 3424567) (lf 127005338427527))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 53332555702301) (lf 100065222246416)) (node (lf 118208171532435) (lf 1581239) (lf 68727060930637) (lf 12885426211)) (node (lf 53330676293663) (lf 13893214411) (lf 136904768684216) (lf 16107044931)) (node (lf 12550774955) (lf 14430150867) (lf 3342661) (lf 12550774955))) (node (node (lf 113810124972175) (lf 66524279136281) (lf 827491) (lf 12214255640)) (node (lf 32437673615371) (lf 12953559217) (lf 1657386792527724592) (lf 14362722390)) (node (lf 123708011454621) (lf 14027432077) (lf 139104597409980) (lf 16241279077)) (node (lf 11745452175) (lf 14564368595) (lf 3424599) (lf 11745452175)))) (node (node (node (lf 1006706695) (lf 32439284441139) (lf 53332287348809) (lf 3211625)) (node (lf 7674638256168252850312) (lf 12550758555) (lf 1908841) (lf 123155772080156)) (node (lf 103914654638221) (lf 98531217821732469624815622) (lf 2007157) (lf 136351656640566)) (node (lf 1876149) (lf 62128917192781) (lf 3473695) (lf 1876149))) (node (node (lf 92918464454791) (lf 4094107701) (lf 1008925627905638600) (lf 3506553)) (node (lf 1237015) (lf 139101174472891) (lf 9150634525732254580904) (lf 15369224222)) (node (lf 10671546511) (lf 14027399367) (lf 9298262528114529304756) (lf 117660629778496)) (node (lf 1384489) (lf 123709085524113) (lf 3277117) (lf 1384489))) (node (node (lf 1171471) (lf 12416639155) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 963870386419851410) (lf 1532079) (lf 16175177901) (lf 15435874339)) (node (lf 35736342732817) (lf 13893197963) (lf 207816020082746) (lf 123159127523406)) (node (lf 6862972516324592599178) (lf 133604958691475) (lf 3244363) (lf 6862972516324592599178))) (node (node (lf 96217938911367) (lf 136901614297269) (lf 1876195) (lf 13825064984)) (node (lf 10537361555) (lf 581699) (lf 132506990739664) (lf 15436464230)) (node (lf 319523) (lf 12322785372643846045710) (lf 3285391) (lf 16912449637)) (node (lf 35737416605713) (lf 1098997070630109332) (lf 3244381) (lf 35737416605713)))) (node (node (node (lf 4765048839) (lf 63225610002451) (lf 66526426882073) (lf 3285391)) (node (lf 5570224147) (lf 35738222026805) (lf 108807751456828358694338600) (lf 138548935098396)) (node (lf 846764701413179532) (lf 127008023060679) (lf 112434676543674628493180980) (lf 113262180548666)) (node (lf 56628540137479) (lf 132505178595533) (lf 3195173) (lf 56628540137479))) (node (node (lf 109962438189190) (lf 16443154611) (lf 1720522) (lf 3342715)) (node (lf 47830836387863) (lf 139101174472885) (lf 15906463915) (lf 136350046027806)) (node (lf 18144022470673) (lf 14564335817) (lf 1693419988130267192) (lf 131954281152576)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 3473729) (lf 11879653543))) (node (node (lf 43432789794827) (lf 12416639127) (lf 15101264080) (lf 131951059927056)) (node (lf 48929945346057) (lf 1433759) (lf 139104396091597) (lf 16643981347)) (node (lf 53330676293657) (lf 6241755211) (lf 8389566525) (lf 136353267253326)) (node (lf 12684992683) (lf 16309182611) (lf 3359055) (lf 12684992683))) (node (node (lf 6420178585566483398790) (lf 864792845495992488) (lf 1892455) (lf 15435874328)) (node (lf 10671579275) (lf 696397) (lf 1990771) (lf 16912859260)) (node (lf 1400995) (lf 114912858300615) (lf 3449251) (lf 136354877866086)) (node (lf 62126769446929) (lf 1540279456911474710) (lf 3440993) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 118761685926086) (lf 3162467)) (node (lf 114908697059469) (lf 3959840795) (lf 128108608643271) (lf 86871887822876)) (node (lf 1286173) (lf 1876173) (lf 134706483716307) (lf 117659958689846)) (node (lf 1417379) (lf 1712209) (lf 3522833) (lf 136355683172466))) (node (node (lf 13355835527) (lf 133603213631667) (lf 136903762043093) (lf 3506545)) (node (lf 12013723795) (lf 35738221977629) (lf 136904835915977) (lf 102265185058846)) (node (lf 1288047087694561294) (lf 127007486173319) (lf 139104664576181) (lf 126456320278586)) (node (lf 127005875314855) (lf 132506252353743) (lf 3326247) (lf 127005875314855))) (node (node (lf 13624270987) (lf 16443220149) (lf 68725987057749) (lf 86871082516496)) (node (lf 30238650327047) (lf 7084401006900703232156) (lf 129757540335786) (lf 12215148598)) (node (lf 53328528793625) (lf 1663051) (lf 136905574121688) (lf 14362001475)) (node (lf 15637881001) (lf 47834460741651) (lf 3227973) (lf 15637881001))) (node (node (lf 87420906365063) (lf 35737953558569) (lf 13060808269526108487714) (lf 10603446296)) (node (lf 17044376608779) (lf 1441187618913452064) (lf 62129722695729) (lf 12886327360)) (node (lf 123708011454623) (lf 14027432139) (lf 139104597409980) (lf 133055940280416)) (node (lf 11879702695) (lf 7852433491) (lf 3277139) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 132504104607889) (lf 1777753) (lf 3424615)) (node (lf 7674566190327676371080) (lf 103916399583387) (lf 127558852821158) (lf 102265050841116)) (node (lf 103914654638235) (lf 56630687948871) (lf 134156727894194) (lf 126456051843126)) (node (lf 1876137) (lf 62128917192783) (lf 3326235) (lf 1876137))) (node (node (lf 7305658333200028598407) (lf 8929043885775664726162) (lf 136904298930389) (lf 3375481)) (node (lf 14161436819) (lf 68723839311901) (lf 132506789159081) (lf 117658348077086)) (node (lf 10805829787) (lf 1035945575462789254) (lf 139104664330421) (lf 138550948364346)) (node (lf 127005875298439) (lf 123709085556881) (lf 3473719) (lf 127005875298439))) (node (node (lf 42333143932939) (lf 1396146674501828630) (lf 68725987057693) (lf 102264245534736)) (node (lf 118208171532423) (lf 1581231) (lf 13429788191944442740780) (lf 12886237248)) (node (lf 18143888220177) (lf 13893214411) (lf 1024115) (lf 16241279043)) (node (lf 11611234443) (lf 133605092925651) (lf 3162439) (lf 11611234443))) (node (node (lf 113811198713999) (lf 66524816023605) (lf 860261) (lf 12482723864)) (node (lf 10404224881745549475850) (lf 12953526449) (lf 1657386792259289136) (lf 15033811040)) (node (lf 123708011454609) (lf 15906480269) (lf 3162371) (lf 16242221170)) (node (lf 11745419407) (lf 16443416787) (lf 3473751) (lf 11745419407)))) (node (node (node (lf 1543626759) (lf 63225610018867) (lf 66526963769431) (lf 3342697)) (node (lf 7674638256168252833928) (lf 102816351084699) (lf 66528037642343) (lf 131951865233436)) (node (lf 720662262378037388) (lf 118211393167559) (lf 68727597867123) (lf 138550679928886)) (node (lf 1026919682631073954) (lf 62128917192777) (lf 3490079) (lf 1026919682631073954))) (node (node (lf 110510650499207) (lf 7852204085) (lf 1117012018962530504) (lf 3539321)) (node (lf 17044108140563) (lf 139100906021045) (lf 9150666052578913616040) (lf 126454441230366)) (node (lf 720663361889681550) (lf 14564270279) (lf 9298276040562678857908) (lf 123158187999296)) (node (lf 7046766631) (lf 132505178546321) (lf 3350935) (lf 7046766631))) (node (node (lf 17043571204107) (lf 101717107957927) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 963870385950048390) (lf 1532063) (lf 16980484301) (lf 16107044899)) (node (lf 53330676293661) (lf 13893197963) (lf 2072701) (lf 15369617486)) (node (lf 4094042157) (lf 16309215443) (lf 3293515) (lf 4094042157))) (node (node (lf 113810124955783) (lf 136901614297257) (lf 1908965) (lf 14362001432)) (node (lf 10537361547) (lf 614467) (lf 132506990739632) (lf 16107552880)) (node (lf 417827) (lf 1504246261309063182) (lf 3293443) (lf 16913309820)) (node (lf 62126769446957) (lf 1761367) (lf 3318163) (lf 62126769446957)))) (node (node (node (lf 9597689991) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3375473)) (node (lf 5570256915) (lf 35738222026797) (lf 108807751488355205353373736) (lf 10603487262)) (node (lf 1302559) (lf 118210990497927) (lf 139104933028083) (lf 117660227125306)) (node (lf 10846928731713944436742) (lf 114912858316945) (lf 3260709) (lf 10846928731713944436742))) (node (node (lf 1812062219) (lf 12685090997) (lf 1720474) (lf 3416479)) (node (lf 47830433718279) (lf 139101174472877) (lf 15235375275) (lf 138549069316126)) (node (lf 35736342749213) (lf 15638077641) (lf 1693419988130136120) (lf 133053792796736)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3506497) (lf 12416524455))) (node (node (lf 43432789794823) (lf 12282388647) (lf 15101264032) (lf 133050571571216)) (node (lf 84628054252200188107210772) (lf 864793395251757214) (lf 139104396091565) (lf 16644333688)) (node (lf 53330676293649) (lf 7315497035) (lf 8389501021) (lf 138552290541646)) (node (lf 15906218155) (lf 1089988771796639890) (lf 3440975) (lf 15906218155))) (node (node (lf 7600842271574514024582) (lf 1531963) (lf 57731273252903) (lf 16107044888)) (node (lf 12550660251) (lf 11953940565911115726914) (lf 7852679251) (lf 102266795671606)) (node (lf 1466531) (lf 114363102478534) (lf 3482023) (lf 138553901154406)) (node (lf 132503030849709) (lf 1540279456911376406) (lf 3473761) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a3c6c3d7080d 0x7f4373478f88e2 0xdca3c9c64b0f23 0xcf41844795871e) (w 0xe1419a83808f2f 0x1e6e3c984ee8f33 0x1642306c6410c19 0x1e762dc85918c82)) (q (w 0x19042dc479f8246 0x1f6022807c8f43 0x1bc3d1c39f0701 0x17062c185c08f4b) (w 0x165c17585810b7d 0x1ea631986308f4f 0x18cc31047ab8b76 0xcf421c46218c62))) (q (q (w 0x1eb6234848c8873 0x1ebe31886330bf9 0x1ece29f87b188b6 0x14ea3dac14d08b5) (w 0x16442fc47b7892e 0x18ba3ddc1270f73 0x18c429f47bd8c82 0x183431746318afa)) (q (w 0x1ae41cc86468f7f 0x18462bf86108f83 0x10f23e1c4230ced 0x70425b47c586a6) (w 0x1f2601183828f8f 0xe0c3cbc3670f2d 0x1f36320861e8f97 0xe7e1cf83a50611)))) (q (q (q (w 0x18622c1c5830b31 0xbfc26785c70c5a 0x166628384c0899f 0xe1230cc41d0cf1) (w 0xc2c1c147cf8616 0x1f4e18583fa8fa3 0x1f561cc815b08b5 0x1e6a3e5c7cb0709)) (q (w 0x52432c479b892e 0x8ac00847d7829a 0x9ac12647d982fe 0xcd419e840a849b) (w 0xcb41ce83088fb7 0x2ec09347dd866a 0x8ec11647df828e 0x7740ef85668fc3))) (q (q (w 0x1f9626884f48fc7 0x11843f3c3ed0f2d 0x1fa6220843f08be 0x49a3f5c4d10981) (w 0x1cba3f6c2e90f3a 0x1c623f7c7430566 0x1fbe3f782c10576 0x1fc616882cf0d45)) (q (w 0x16fc3f9c6030c01 0x1fde31285e08feb 0x16b22f1c6030bc5 0x1ee422c457d8afa) (w 0x3d407b80108b5b 0x1fee07c86cb0ff3 0x423fec6e10021 0x1b2c00846cf8d9e))))) (q (q (q (q (w 0x1ffe191837e8d97 0xc22400c34d0881 0x1ce439988038736 0x16ae32085aa900b) (w 0x16e2403c7ab0a7d 0x16042d848098b56 0x15922c0c59704a2 0x1e5c2cbc47908f6)) (q (w 0x17b2405c461087a 0x203e2c9880d8c66 0x19042f5481187fe 0x164a40ac62f1027) (w 0x1b1c00848178afa 0x206640685de8d8f 0x17aa40dc8130bf1 0x9ac3b447a18f42))) (q (q (w 0x16a240ec7090e6e 0x87e2cf821f0aea 0x65a2bac5c505fd 0x168a2d4c7770dc2) (w 0x11022bdc1830af6 0x147c2a545a386aa 0x11d423d850e8dc3 0x207e28f850e8eef)) (q (w 0x130a410c0490021 0x19042ee482388d2 0x1652413c5f9104b 0x20ae1bc88298fee) (w 0x49a416c6110bdd 0x20be35186eb1056 0x1bb4418c811024d 0xd5421e48338d46)))) (q (q (q (w 0x20de0d58490906b 0x154435d82270d4d 0x1a7241cc6bf0a9e 0x1caa41dc2a30542) (w 0x1bf241ec6990542 0x49a41fc68b055e 0x1b0c00847a78f4e 0x1b4e36980109083)) (q (w 0x13ea3eec7dd09f5 0x12d2421c1bd0382 0x211627c84f7067e 0x211e23b847b0a91) (w 0x212619e834309f5 0x1312425c57f0c45 0x105c37d484d8096 0x78c262484f8dda))) (q (q (w 0xdac271485183ba 0xc141e0485388f2 0xc9c1c143c18606 0x215e1e6830890ab) (w 0x216606780cd0021 0x15ba42dc3870705 0xc2cd885d8c72 0x125429e485f8306)) (q (w 0x146628c853e90c3 0x15be2b8856f0005 0xe141c08335065d 0x9a413586828ae3) (w 0x1b8c13586e690c7 0x219e07f843e90cb 0x3e43fc807903a9 0xe8c18447f9808a)))))) (q (q (q (q (q (w 0x21ae23284c090d3 0x11ae0c0847508d5 0x21b6024804b0991 0xef2437c3530709) (w 0x21c627b84f9067e 0x21ce02280470991 0x130a43ac4970a81 0x1f342ee487789a2)) (q (w 0x15fe2bf85bc8f9b 0x188a43cc5150ac9 0x13b4175857f8afe 0x145414d85688c47) (w 0x21f6268856490f7 0x93a43fc26b0d51 0x220617388099012 0x15a243cc4cb10f1))) (q (q (w 0x91c2b248838a2a 0xfbc1ef48858ad6 0x2226265856a910f 0x11722e9c6390ba5) (w 0x1ec420488b874e 0xd4c222407b80ee 0x223e2958568911b 0x1d02448c8130c3d)) (q (w 0x1094184489384da 0x22562068409062e 0x102444bc3370659 0xf5c2224899881a) (w 0x183e319860e9137 0x201244ec3230709 0xe02402c7330742 0xa94348489f8086)))) (q (q (q (w 0xa4016840c854b 0x228e05284089143 0x1772452c3370811 0x1f9c20547bd8f7a) (w 0x13e40e284b48fcf 0xfcc18444b589ea 0x10942148308914f 0x22ae0f082c69153)) (q (w 0xc22456c3250819 0x11742058367066a 0x22c62188308915f 0x151c2a682430a69) (w 0x22ce20e853e8a6b 0x151c2a581c70965 0x22de07c8170916b 0x42401c3a11005))) (q (q (w 0x15f412746698cd2 0xc42e85c49173 0x86442f485d85fe 0x6140084219842a) (w 0x217e1d98308830b 0x117a45dc4950a91 0x159245ec461067a 0xec18448bf87e6)) (q (w 0x2a406b403b831e 0x230e30186269183 0x1102462c3d70811 0xf4421f48c786a2) (w 0x232e1a9837e9193 0x2336258842d0a8d 0x71e2a381c70a95 0x60a452c8a50819))))) (q (q (q (q (w 0x8cc280821f843e 0x48c40783fc8467 0x159425c850c919f 0x234e1eb843c91a3) (w 0x118246ac0bd0245 0x124246bc16f075e 0x143246cc33f066a 0xabc17348db88d2)) (q (w 0x201e40382e691bb 0x237e22f816b077d 0x2386182830308ba 0x143424a85150a75) (w 0x82c27b48e3891a 0x8419d803c91cb 0xcee40d845a807b 0x125427d48e787fe))) (q (q (w 0x9cc175854103e6 0x22c621788b091d3 0x116a42fc3ad10bd 0x23ae09287b98f72) (w 0x48a476c05b0722 0x1ec42a048ef81d2 0x20423d8c4970846 0x23c646a80bd0832)) (q (w 0x23ce321813d0cc9 0x227a47ac3230819 0x1e4c175489f8096 0x23e626b84c091ef) (w 0x13aa300c8c30c01 0x1be21cbc499072e 0x19aa24cc54f07ae 0x209c1b948c3828e)))) (q (q (q (w 0x205c12748fb88b6 0x19aa47ec123102f 0x203c09348ff8182 0x48a481c3fd1203) (w 0xe3c27547b98f72 0x20464088122920b 0x129424749078196 0x242e1c5845a9213)) (q (w 0x192c486c15b0cd5 0x244615d868a921f 0x1a8a489c0bd0cd5 0x108c33549159186) (w 0x17362e682fe922f 0x36e1ff80db0cd5 0x19aa48cc91307fd 0x6a4484491b883a))) (q (q (w 0x123a484c19709c6 0x9cc373491d805a 0x12043df8540923f 0x1efe37a86f7092e) (w 0x151a490c7f10dcd 0xa8c372492389e2 0x9b433549258dce 0x57447349278dc6)) (q (w 0x106433549298182 0x24b630185f09257 0x1b92497c1d30fb1 0xb5c35149318aa2) (w 0x1edc31084ea9267 0x188637a86f7092e 0x10222d9c5c30b65 0xdfa49ac4070056))))))) (q (q (q (q (q (q (w 0x9c1bf4937870e 0x24ac37649398702 0xc9401183849277 0xb5c492493d915a) (w 0x249249fc6a30fe2 0x24c2492c2d3059a 0x250e37e89418526 0x188637b838f0c41)) (q (w 0x144c46485251285 0x250e21e84b90a1a 0x2516275860108a9 0x101a4a3c29703a9) (w 0x192a196c935065a 0x20409c81f30126 0x1b4351408180aa 0x24e419740938c96))) (q (q (w 0x9dc2a6432f86fe 0x251e02489469293 0xc244a5c3690879 0x22d24a1c6f31286) (w 0x22441fd48b587de 0x22461c7830f09d6 0x116c276808106f1 0x18cc2fc861f0bbe)) (q (w 0xfec2f585ed0c82 0x48a040c92b071e 0xf0c040494d8196 0xdbc19786eb061e) (w 0x1bdc377836906d6 0x1bcc1e8830909a6 0x1bd44a183d70dda 0xdac22e40818996)))) (q (q (q (w 0x253e1e7842b0612 0x22d618488b11169 0x3fc07188d50d45 0x164c2a886e50882) (w 0xc3c1fd85ed0c66 0x103c335832f0dd6 0x1bf4230845d0272 0x22d41b484d706d6)) (q (w 0x2044a786ed0786 0x17b637a86f31286 0x22c41f7892308b9 0x1bcc2f684d30612) (w 0x19aa040c0811286 0x18e42e245ed84e6 0x146c23382ff0c0e 0x13ac3db8481071a))) (q (q (w 0x180c30f862f0c26 0xfec2f585f10c82 0x1bac48d830f092e 0x1bf424c86ed065e) (w 0xd6c1b484d706d6 0x13f437886c10dd2 0x1bdc4a183c30996 0x20637a80810df6)) (q (w 0x2041c6c3d10611 0xe32040c9430de6 0x1bcc04085c589a6 0x125c24040819286) (w 0x123c0df854c8bd7 0x136c0cb45f18952 0x180e1f785230612 0x181e25481a7091d))))) (q (q (q (q (w 0x6a41ee88210881 0x12a41b4848f0992 0x1b0c1f786030612 0x20423489430de6) (w 0x13244a384408353 0xf44184836909b6 0x6a4287860388d2 0x1bcc4a1808108d2)) (q (w 0x171c17f41a98d86 0x123c016832a8b8f 0x124a45ac48d1043 0x1f1c2494947864e) (w 0x12dc48e47c7891a 0x14dc024818d0022 0x135c28784c90882 0xf74184860306d2))) (q (q (w 0x1b0c0d487c707a2 0x20423489430de6 0x6a625085468103 0x250c37985c50101) (w 0x171641f82e68103 0x2452301c51f0ac9 0x1312361c6c310b2 0xa544984859868e)) (q (w 0x24761a8843c922b 0xcba4a1c6f30612 0xb5c372494f869e 0x148c110851092a3) (w 0x2466207891892a7 0x25561ff881b08a9 0x14da2e5c5cb05fd 0x255e2868513047a)))) (q (q (q (w 0x2566139815105cd 0x133a4adc57f05d1 0x1ebc29d495d83b2 0x258643282e692bf) (w 0x24824b1c14108ad 0x127a4b2c14702ba 0x6de2408485036e 0x24e0a6815f0125)) (q (w 0x10fa24fc2e90dcd 0xa5c49849419282 0x180c4a086fc852f 0x250c29085110102) (w 0x259e065824e9263 0x1ef63ca87bd0f6d 0x18bc2f780db0a7d 0x17742f086410c4a))) (q (q (w 0x12d41c3837311f6 0x213c18787bd0dee 0xd4c375832d0dda 0x204379843d068e) (w 0x145437a89310df6 0x10f206dc94307e6 0x1174203832d06fa 0x9cc41f88068bbb)) (q (w 0x5bc33586e7083a 0x117418288e1077e 0x22da2f0c45f0272 0x1b9421f82cb05ae) (w 0x1f142f083b90aa2 0x117422f85dd0dda 0x24c437d80db0dde 0x149437e83f30a2a)))))) (q (q (q (q (q (w 0x250428840db9286 0x20406d85650dfa 0x17764b2866a81b7 0x178637a85eb0ded) (w 0x1b8a312c5250ac9 0x23fc37146418196 0x23fe1878794916f 0x1bf428982971191)) (q (w 0x101a14bc50d0a4a 0xa5c41149318646 0xa5e06d808108d2 0xa5c4a0c3510611) (w 0x36c23484c10de6 0x128427a40db8102 0x250e1398806852f 0x4924b4c05b0249))) (q (q (w 0x6c2415c05b1056 0x11ec29941b182f6 0x8be0bf822e8a67 0x6ca0eac17d03a9) (w 0x11ec29841b382f6 0x8b60bf822c8a63 0x12ca29bc47b0a6d 0x11dc25b44b388ee)) (q (w 0x138e23c84e2896f 0x1ea3f0c17f0fc1 0x11cc28e407180e2 0xc5617a831480f7) (w 0x12721a5c2f70695 0x5d40cf449d88de 0xf2e17c83ca833f 0xc4a0d0c1750341)))) (q (q (q (w 0x5e4233431385ea 0x14760be87f888cf 0x24a2119c4730465 0x2448444738832) (w 0x15de2bb80028ff3 0xa2bcc5790005 0x166c0c140038ae6 0x166e2ce81828ae7)) (q (w 0x60a2cec59f0305 0x172417f41838b42 0xd962ed836485ff 0xd922aac63d0aa9) (w 0x18cc2c443658c7e 0x161e2e185868b13 0x173a2c5c5c30b15 0x18ec2cd459f8c72))) (q (q (w 0xe31680028b37 0x16722d0c62d0b8d 0x187417f459d8c3a 0x170e2fb85d685ff) (w 0x172a2bbc5f70aed 0x16dc2c245c78bee 0x163e2db858e8b0b 0x15e22d3c5b70b4d)) (q (w 0x5ec00845798b6e 0x6260c4801082f7 0x420c0c1810021 0x5fc008417d82fa) (w 0x61e0c3801082ff 0x422dbc6d10021 0x1b6c00845c98d42 0x173e34480108b97))))) (q (q (q (q (w 0x422ebc6df0021 0x240cb40118c92 0x3600681968013 0x119a007c00f032d) (w 0x8ca0cbc46d05f6 0x124426423382ee 0x11b60a588ec88cf 0x1fe22edc14711e1)) (q (w 0x20b424045f788f2 0x1bcc1c680da8c3b 0xe040228840871b 0x131448a84408c5b) (w 0x141c2b286fd06a2 0x36c04083510982 0x9643f04633871a 0x34004817e84b3))) (q (q (w 0x18ee2e082e88c73 0x30435182db0dc5 0x16c419463d817a 0x14fc40a83fc8c7f) (w 0x143c1f785128c93 0x1a8641481248d13 0x49435146d186f6 0x1e4c41f82e88db7)) (q (w 0x1fe6151895a8dbf 0x118240ac84b09d9 0x23b61d7884d82d6 0x15023e9c3c30fa5) (w 0x7cc24a82eb0f56 0x2102478c4f909ea 0x2426006800f0012 0xdda48ac1990921)))) (q (q (q (w 0xb3432046a18d42 0x3e437246418fe2 0x2374173868b0546 0x1a2c07986a28547) (w 0xa8c46ec151028a 0x10fa151c66b04e6 0xff4494c0e30786 0x25ae05e88ce92b7)) (q (w 0x19222e2c5c10b89 0x9ec48446498182 0xb9a4b6c6f304f2 0x1f341b9479d8f3a) (w 0x17b4175496f89d6 0x25c61f785688bdb 0x1b9405d821b11f9 0xb2c33586e3124e))) (q (q (w 0x86e09c87f1059a 0x25ce26481df09c5 0x19224bac0b50815 0x50c481464984da) (w 0x1bf2481c41d017a 0x21ec29f497790fa 0x1704317897985ce 0x21024bdc5f31026)) (q (w 0xd4c220497d808e 0xffc02a87d092ff 0x24d405288408fa3 0x10fc02589818812) (w 0x26161e68983887a 0x262637989878612 0x25ac2c984ff0c61 0x25ec2e2463191aa)))))))) (q (q (q (q (q (q (q (w 0x10fc1e183fd0be6 0x2f4139863101c6 0x5bc35186e70cd6 0xc241df88e102ca) (w 0x4e431986f90de6 0x11744c486ed1236 0x38c4bf45c588be 0x17cc2c188d51317)) (q (w 0x21ba4c6c0bd07fa 0x25ec1fd898f8616 0x1b9c139854f0dfa 0x2634351816700e2) (w 0x1f141e183d30cd6 0x2624376891b0b8a 0x1bcc184845f0272 0x21022e2c6330df2))) (q (q (w 0x262621d889f1272 0x14fa2e2c5c50df5 0x5c2281c24f0a06 0x1bf4268856b021e) (w 0x4942c885b90546 0x1bac09786a300b6 0x192c22f81391116 0x1b9c071845d0772)) (q (w 0x1be421f80e30436 0x240a097c45f0c66 0x59c33586a300b6 0xfbc2a7897682e3) (w 0x1be43798309025e 0x4be37d85c50c66 0xad410dc5530dc9 0xa8e2a786fd0ad2)))) (q (q (q (w 0x18c435180ff0435 0x86e071827311ba 0x10fc10d82a30dcd 0xa8e0a188d48437) (w 0x210210dc40f0435 0x86c33545c590aa 0x10941f683f30dda 0x1bec3798309025e)) (q (w 0x2422097c6330df2 0x15942b484d9047e 0x1bcc29581c70a96 0x2156071843e8437) (w 0x222e1a380e30881 0x86c46ec54f0df9 0x1bcc184812f085e 0x1592097c6330df2))) (q (q (w 0xd1c21e49778a56 0x15fc277498d8786 0x1e4c2f6457f85d6 0x264609c816d0dce) (w 0x14ca4c9c2470ad5 0x5ac4c84995848e 0x265e013840c9323 0x26562b289950ad5)) (q (w 0x784484c6f31211 0x6600c83149333 0x15aa4cdc05f10b9 0x1a2c373899d8582) (w 0x24224cfc141029a 0x22fc4ca49a18412 0x26960ae82e69347 0xc744d3c4a30919))))) (q (q (q (q (w 0xcd427a49a988d2 0xcfc27b49ab8672 0x641b949ad89f2 0x83c27d401986ee) (w 0x26c62348956935f 0xc441ff801706f5 0x26d623484c09367 0x1ee2a0823700f5)) (q (w 0x26de29283cf0a19 0x143a03dc07b0a75 0xdca4dcc2210a4e 0x15e24ddc36106ba) (w 0xde41b98041002e 0x26c43e987ac937b 0xf2a3e9c3030946 0x26fe1fd83ff013a))) (q (q (w 0x2741e589bd0bd1 0x1eb204ec3fb07fe 0x1eb24e0c0810946 0x242418484a51356) (w 0x774123852506a2 0x15ac2b28823136a 0x11024e1c6f309a2 0x271e07b89c586b2)) (q (w 0x179c06d833105fd 0x1bc41fd89bf0786 0x210217fc6f90dd2 0x1eb41ee85e78642) (w 0x55c0a08920937f 0x16842fa84509243 0x17d61a884c088a3 0xfcc4c249c989a6)))) (q (q (q (w 0x272e268887d132a 0xde41b980410695 0x13bc1b1895c939b 0x260a4aec49709d6) (w 0x15ec30b498387ae 0x27461a8838c939f 0x1eb44e084a3136a 0xb9c3fa84569383)) (q (w 0x26c418180da93a7 0x7740ea49d58de6 0x2766490868a93af 0xff24edc0f71135) (w 0x16cc409824f0a0a 0xe1c22d86050bf2 0x1a8c065814d11e2 0xb5c37388650dc6))) (q (q (w 0x1bf426882cb05a6 0x23c62a986e50a9e 0x140424a89150499 0x1b8c432853f0a82) (w 0xb5c3da86a2849b 0x277631a89158fe6 0x1b9a4e2c1031389 0x13c1b2424d849a)) (q (w 0xac42b7844d0692 0x16d42e383110172 0x16740c183fb07fa 0x139c27f849b0ae6) (w 0x146411c81d703f6 0xb9c175853f0a82 0x17f42e088130f52 0x116c30285f90bf6)))))) (q (q (q (q (q (w 0x1b9c335815d04e6 0x23c437b838f0596 0x1bec36086e90de2 0x1b942a7884f0dda) (w 0x1762027c6f90aa6 0x74c2f340b9937a 0x11a44da84c90102 0xd642f3838c83a7)) (q (w 0xf7437281d306a2 0x270c37e89d50aa2 0x157417341d39382 0x24540a6853f0b7e) (w 0x1b9c43286a313ba 0x1b9416982cb05ae 0xc0427141d78aa2 0x26d4264808103be))) (q (q (w 0x75c37e423988d2 0x1bdc1c7884f0df6 0x124a0ebc04f03a6 0x8b4420825f0642) (w 0x1434055823d06b2 0x36c289843f087a 0x1454287431188d2 0x124c24a825f0a76)) (q (w 0x1ea41fd830b0f5a 0x1ed42fc85fd1026 0xb6c16686a30dce 0x12543d6425f88d2) (w 0x1ea4185854106cb 0x116c4bd85fd07f6 0x1fc437388650bba 0xc841b2449b84be)))) (q (q (q (w 0x15ac265808109d6 0x116c0a0868b0582 0x17bc406884b0bfa 0x47c06582df07fa) (w 0xf0c12f86e30936 0x124264425f8622 0x126e1ac83658882 0xc441ee825f1082)) (q (w 0x238a12fc38f08d2 0xff43d4830b0786 0x25ec06585fd07fe 0x2194351814d0f6a) (w 0xb2c37182d70dce 0xe3c12f846905a6 0x1bec0e986f703ae 0x74e027884f0dda))) (q (q (w 0x75e2498339091d 0x268212fc28d0ad5 0x1f944d68527095e 0xe3c37b84d110fa) (w 0x11b447d864b070e 0xb3435186e7029a 0x14543de428d85b6 0x36a188c6f711a2)) (q (w 0xb7a146c347051a 0xbb40f082c701e6 0x21f42b589ad0a4e 0xd1c06d831109a2) (w 0x38c146843d087e 0xa3637a843f087a 0x26b429384af1331 0x134443e87e50ad6))))) (q (q (q (q (w 0xbb61c3838f0dee 0x1b942a8828d0df9 0x1b8a146c6f5061e 0x1a8c0a082d3120e) (w 0x38c07c80ff0d16 0xa3437a830f087e 0x1bb4427804f03a6 0xf9c3db428d8df6)) (q (w 0x204c3d4809d07f6 0x11542fc85fd104a 0x258a188c30f071e 0x3fc34586a3089e) (w 0x7cc04a43e781f2 0x157417382e50272 0x170437388650a7e 0xb96409862f0be6))) (q (q (w 0x24426a816900a5 0xb9410789ad012a 0xe1c1c8864b006e 0xdcc1c686f700aa) (w 0xd1c1a888ff06f6 0x2714420844105a6 0x1fdc02783dd0df6 0x154437283e70bde)) (q (w 0xfec40685fd0dfa 0x1bd4187828d0786 0xde42786ed03a6 0xd1c1c682ed06e5) (w 0x14e1878441118e 0x83e268859910f9 0xb9630485c31399 0xe3c18881971376)))) (q (q (q (w 0x10ec10786f70bc2 0x13f436086e900a6 0xfec2f786110fee 0x14e37a830f0786) (w 0xda107c05d10b9 0xa3402786fb00a6 0xde37681d3109e 0x1032027c5dd08ad)) (q (w 0x23ec3dc830b016a 0xd1c34586a30282 0x10f407180f901fe 0x1ea41264053887e) (w 0x1ed430285fd0b66 0x1b9416982d70d46 0xca416586e70aa6 0x116a0e9c5530dca))) (q (q (w 0x15a43f982bb13b2 0x188427585150c4e 0x125c1c789950996 0x74c37d86f70dea) (w 0x14c1ec83cd1082 0x272c37b838f0df6 0x1bf42a986e5138a 0x74e01b86f90a9e)) (q (w 0x74a126c3290815 0x1a8a0e9c6fb122e 0x21041c780cf0f72 0x2d405286c30dee) (w 0xcf41a1840d0fca 0x154437e80db066e 0xf9a146c0e3081e 0x48c37e85910bf2))))))) (q (q (q (q (q (q (w 0x103437b80b50fca 0xcdc19e8343071e 0x260c20780db00a6 0x3e4345814101c6) (w 0xf5c21f80ff0d46 0x10f4025828d0dca 0x74c1eb8983087e 0x26ac2034037806e)) (q (w 0x1e3c17e807a80a7 0x8dc2bd861b0c56 0x1edc2a081d90372 0x17f442587a909de) (w 0x125c22a89450bfe 0x3fe2d6812280f7 0x6e619e83430fc9 0xf7a029c4d100a6))) (q (q (w 0x24740e9c441015a 0x11820ecc30506a2 0xb2c373423790be 0xc8442181b0851b) (w 0xbb623489c103ae 0x1b9a188c3c307f5 0x20fc4ac44e78dbe 0x55427344ff8d16)) (q (w 0xb2c325868b0dce 0x1b9c27f866a89cf 0x16b63d686f48b33 0xed419f83350f36) (w 0x16622e1c633070e 0x1bcc11b45999322 0xffa2e3c6330606 0x7cc06082eb0f42)))) (q (q (q (w 0x117448d88490cd6 0x4e437186330766 0x1be416986fb124e 0x18fa2f3c0370dde) (w 0x19ac32580cb083a 0x1b9c0b3816f0d46 0xc3c2e381390bce 0xb4c37182ed0dea)) (q (w 0x1b9437686fb0766 0x153c37c86330aa2 0xbb601b86ef0dfa 0x19ac31b85c109fd) (w 0x18ca27fc40f0a82 0x26fc4d845c7917a 0xc422f3c3030de6 0x3e4317843f1026))) (q (q (w 0x19ac13984ff0a82 0x171c37c4311881e 0xdc37786fd0a9e 0x170c1a1845c89ff) (w 0x170e31986fb0bce 0x11741c383b50f35 0x1bd418784970622 0x1be431986ed0b86)) (q (w 0x16f442586e70a9e 0xbb437b84ff0b32 0xdc37789c50df6 0xc4637e85510dca) (w 0xf0c18789d50de9 0x16c1c98171105e 0x1a8c335864b017a 0x4e4188816702de))))) (q (q (q (q (w 0x1be417686f709fe 0x1bec1b886ed0a9e 0x5c637e80370dde 0x8de11b842508bd) (w 0x11741d983ad025d 0xc462a786f885db 0x10a44c143b38dfa 0x1bbc0b883b30c66)) (q (w 0xd1c2204171806e 0xdac182899489ff 0x5c445e8461025e 0x26522ccc0370dde) (w 0xc140b885c389ae 0x17ee26e89948bcf 0xdc37785e7025d 0x18a42e085ec8bcf))) (q (q (w 0x1bec373879309da 0x1b9416585ed8272 0xe1c1da86098aa6 0x1be4176845d0dee) (w 0x5c44ca84cb0b32 0x179c18180370dde 0x2f44ad86308c37 0x192c1c985ec8c43)) (q (w 0x25ec31086a302ca 0x132c09c86e704e6 0x19ac1818171132a 0x103c01b86ef0bce) (w 0x1be437d85990c36 0x1bdc2a986e50596 0x1be40b8899509a2 0x17b637685e70606)))) (q (q (q (w 0x1be44ca84cb0c11 0x1bdc1c383030b32 0x10a422e83b505da 0x1bbc2f381710bda) (w 0x1bbc2e38599806e 0x2fc0cf45c7806e 0x120c2d381fb0182 0x183430582eb07fe)) (q (w 0x18bc0cb85c11026 0x9cc2a087bf0c6e 0x1bdc37a849702a2 0x1a2c373866b083a) (w 0x67e43d82e6817f 0x18cc0b881b905d9 0x120e01b86ef0b32 0x2fe0b18167017d))) (q (q (w 0x1a8c02d8913105d 0x1eb437a830f017e 0x4e427e86fb06e2 0xcfc1c384830b8e) (w 0x18cc1da864b066a 0x117401b86ef0b32 0x1bb205fc0370dde 0x2fe2cc80bf1306)) (q (w 0x212c29f887909d9 0xbac2dd85bd0f52 0x1b9c3c9839304e6 0x4e40b281670c96) (w 0x15040b7891e82cb 0x204c02d862f0c96 0x125c18789191066 0x59435180bd0272)))))) (q (q (q (q (q (w 0x171c24186f7081e 0x10a437686fb02e2 0x166431980bf0cd6 0xd0c2d680370dde) (w 0x166431980bf066e 0x2fe495845a806f 0x210418f80cf0815 0x127a0b2c35910ae)) (q (w 0x12ac4d688e503e6 0xd440ee83091212 0x130c295852d0536 0x134443e856b0982) (w 0x174c2ba41718de6 0xd7424fc9cd0907 0xe3c47f8415061e 0xf640b243e987d2))) (q (q (w 0x1bcc21f8441118e 0x248448881d482cb 0x1304261835903ba 0x1f922ccc4d10ad6) (w 0xe1c1c786f70956 0x123401681b08b4f 0x103c22d45c7891e 0x1a8c2a989508bcf)) (q (w 0x96c2e345ed8df2 0x96e24785f10a9a 0x182617582630a91 0xf261e480c50801) (w 0xc2230dc4d30981 0xe2410746218956 0xdcc1bd83c50716 0xc3c4d983c907f6)))) (q (q (q (w 0x10b42138308841f 0x18ae02481d4878b 0x18c626084c909b6 0x210418e83d9080d) (w 0x1bcc1a883590612 0x111c20884548c7f 0x123419b88b48d87 0xf0c42a894c8dbf)) (q (w 0x104402e899a8f1f 0xc3c1e4820f06f6 0x18aa107c3890716 0x134c27a4389852a) (w 0x18ae0e189088793 0x13dc296854d03c2 0x134443e84a10ad6 0x74e0e9843c8f37))) (q (q (w 0xca425380290921 0xd4431f8309049a 0x8fc484463f8de6 0x1364428856a8f43) (w 0x1efe26b83088f7b 0x2394302863b0dcd 0x7841c3890908b6 0x14b44cf829b03e6)) (q (w 0x12842b584f709ea 0x18ee20784d110fa 0x13220b8c59902e1 0x10fa1c4c7bd0712) (w 0x83c1b9459981ea 0x83e187892d0bc6 0x23e22d2c5770b49 0xae42b5482f86a2))))) (q (q (q (q (w 0xadc2b4483389b2 0x40442042b78a5a 0x18fc19489c50882 0x1b9c18584730dda) (w 0x25b433586e30922 0x12a42a68277037e 0xe3c41982b71212 0xdc10d879b0dee)) (q (w 0x16fc1a3820e8c7f 0x1bc426881710982 0x5c601b86c10dd2 0x23fc3fb85ff017d) (w 0x11cc37140bf871e 0x25b413b86e70cd6 0x11ce1a381d2841f 0x1bdc376821b017e))) (q (q (w 0x1bd437c846b02e2 0xdc37786ed0c7e 0x1bf437286ef1186 0x15ac14784c6817f) (w 0xa3e1a888c709ae 0x10fc14c83d9045d 0x8bc21d8980845f 0x154c37289c5097a)) (q (w 0xe24220422f8df2 0x1bf42b1822e8533 0x130a117c6f90a9e 0xa64117856b0516) (w 0x154c372854f0dfa 0x12c42a682770df2 0x26140e3828f0612 0x20cc15b8909017e)))) (q (q (q (w 0x18fc23580370de6 0x153c37e85530dca 0x242205fc6ef0df2 0x2fc2f6420f841e) (w 0x1ee4409895a817f 0x5343da80cb0bf2 0xb2c16986e70dc6 0x103c31d86f7071e)) (q (w 0x239a117c6ed006e 0x19ac145c147017a 0xc3c0b886f7071e 0x1bb411786f508d6) (w 0x97a0b8c40f0df2 0xf14117c8c709ae 0x2fc01b86f302e2 0x153c2a986fd0dca))) (q (q (w 0x2fe37c86ef0bda 0x5c6181833f0a69 0x4bc1b9830308e5 0x97e37681d9061e) (w 0x592147c5790bb1 0x1642d2412b8256 0xddc00e81a1043a 0x944127825f06e6)) (q (w 0x3042dc85ab104a 0x1e4c371866b05d6 0x98c4b682770dce 0x117c09c86c10dd2) (w 0x6d41c382ed0dee 0x1b9415b88331212 0xed432586ed0aa6 0x74c1a3803708ba))))))))) (q (q (q (q (q (q (q (q (w 0x1bf40ec812f0606 0x153405f86f90a9e 0x11740ec812f067e 0x1e9a00ec0bf006e) (w 0x1b9c3c9805980b6 0x4ac131896d0d46 0x1f6c2a6864b016a 0x8bc097833f076a)) (q (w 0x117409c86f7003a 0x1b94419845f05da 0x1be42a785530dfa 0x76200ec0bf006e) (w 0x2fc00e88b10856 0x15aa00ec0370de6 0x4ae26c80bf858a 0x4be1818305025d))) (q (q (w 0x22da0b2c7f909dd 0x23dc37341a184ee 0x8be42f83c883b3 0xcdc36f840301b5) (w 0x101a12fc7ad08d2 0x171a15bc0db0672 0xf5c15b42ed8be2 0x129c4e88238856f)) (q (w 0xf261ee85128713 0x180a12dc46904b5 0x2ec09144738102 0xf5c4a583c4898f) (w 0xf5c21680da8a6b 0x12022d2c01d006e 0xfec2f7861110d6 0xd444da86f5061e)))) (q (q (q (w 0x36c040838d0786 0x103c24a83430bb3 0x17b62d286ed003a 0x19ac14588670d45) (w 0xe5c24145ff881e 0x1b0c1ae855f139a 0x212c2fe88ff08aa 0xfec2f7880d0fee)) (q (w 0x154437285ff0786 0x1bbc37486f1071e 0x97c37a830f081e 0x1bb41b8801d0bda) (w 0x18f4335435d8b4a 0xdca241c40f07fe 0x57430444ff89fe 0x1b9c484866b0a46))) (q (q (w 0x13540f989af041a 0xe4427a84fb0c96 0x1b941f384ff070e 0x17043fb85fd0aa2) (w 0x120c2f985ef101a 0x1bd4187835d0dee 0x1bbc01b837104be 0x1694376801d081e)) (q (w 0x1b0c04e435d8bda 0xd761ae86fc8907 0xd7401b842d08e5 0x8fc10745a5803a) (w 0xc3c301856909b2 0x169c2a4825f0dea 0x169437684730686 0xdc28f86ef06e2))))) (q (q (q (q (w 0x180a107c01d06ba 0xc3c2d6425f8a6a 0xf1c05c435d8616 0x204c17f89cd07f6) (w 0x25142fc84cd104a 0x1b04374845512aa 0x1bd4187892b071e 0x1bf427e84e50712)) (q (w 0x11ce15b86ed092a 0x1254255892b0bb1 0x120a266c2b70dda 0x209440987f307d2) (w 0xc3c275861f0c4e 0xe3c23986f50abe 0x1bb426686f70712 0x1ba43788495056e))) (q (q (w 0xe2637e84fd0d82 0xbf41e3828f0695 0x2741fd8041002e 0x2094409879506f2) (w 0xe3c22a89550bf2 0x1060a68932802f 0x1b04374892b002d 0x260c376835d09fa)) (q (w 0xdc377820f0712 0x73442c4017803a 0x2094484837309aa 0x11544aa85f90342) (w 0x13ec26a862a8343 0x24ac0d041cd89ea 0x153429181cd070e 0xd7400b86f70a8e)))) (q (q (q (w 0x154437289830dda 0x1bbc10783890dfa 0x1bd200bc037003a 0x127c1a383970472) (w 0x1bc43fb884b0f2a 0x6861c784e50dd2 0x6842f7892b05fd 0x112c223855f09fa)) (q (w 0x5c4c186ed06ba 0x1bbc10783890dfa 0x13fa0d0c01d006e 0x24ac17f85ef0fee) (w 0x153429181cd070e 0xd740d086f70a8e 0x260c34586ed01f2 0x5c22784470896))) (q (q (w 0x1bf42a886e50712 0x1bbc01b801d09fa 0x137c2b34017841e 0x15a40f187a08343) (w 0x147c0e3854b0c06 0xdc00e820f002e 0x78e19f845c802f 0x5c00e86330862)) (q (w 0x10c44c1420f806e 0x10c422e428f8c66 0x7401b80170c66 0x192c02d89328713) (w 0x20941bc8389076a 0x1b9414786ed06ba 0xdc00b86330aa2 0xa3e00e820f0dfa)))))) (q (q (q (q (q (w 0x117c09c816d03b1 0x16e422e83b509ce 0x83c2a68263051e 0xdc00e86330862) (w 0x5c37e85510dca 0x83e1c3845c83b3 0x74319843103b2 0x7320ecc037002e)) (q (w 0x7362a3854d0a46 0x76437b885f0956 0x18cc218812f0de6 0x76601b8017003a) (w 0x76428f81e30a8d 0x7400b86330862 0x4cc36d4017806e 0xfec1e1844501c6))) (q (q (w 0x18142fc85831026 0x177400ec05508ae 0x1bac1bf83810616 0xde376840f002e) (w 0x7661bf8337065d 0x1b6a0f1c3ed0f89 0x1f2c038c05500e2 0x100c22b86050b06)) (q (w 0x10f4071896507b2 0x109c1a688010cd6 0x5c37586f3078a 0xd4c01b428f881e) (w 0x74a01bc0170dd6 0x78c21a435d869a 0x1bac1478037067a 0x75201bc6ef002e)))) (q (q (q (w 0x1f24205428f83be 0x1944204389864a 0x1eec22c439780d6 0x4d432586a30296) (w 0xe141c38055072e 0x5c375835306fe 0xc8c1ec840b016a 0x1bac37683e99262)) (q (w 0x86c0e94427802e 0x112e1f787c4888f 0x1be42a784470df9 0x1bac213835307ee) (w 0x109e01b86ef002e 0x74c21e83d3072d 0xc141ae44478702 0xf6414a844486bb))) (q (q (w 0xe04022884103aa 0x5c44c342958712 0xa5414c836b0de6 0xd4c26084c903be) (w 0xa5600b86eb0dda 0xd4c197830303a5 0xc24225892288e7 0xa641b5817110a6)) (q (w 0x130426481df08e6 0x5c623586f306a6 0x5c2239c9770611 0x1bac235829507ee) (w 0x5c601b8427002e 0xc2214ac0e300e1 0x1141c044278b86 0x1baa022c3570992))))) (q (q (q (q (w 0x109a1f4c01707d2 0x120e19e87c507da 0x1ffc266c46b0531 0xfa426644e586a6) (w 0xc4437e84e50906 0x5c37583530de6 0x2434223864a8907 0xdfc1c0830b003a)) (q (w 0x111e37680170dd6 0xf041fd83970f9d 0x110421383c3015a 0xf061a986f30f8a) (w 0x111409381330d45 0xfe602a83c307f2 0x161413982710065 0x1e442e882eb010a))) (q (q (w 0x6c32083130dce 0x243400e83f907fa 0xe941c2864b00aa 0x204c1e083310632) (w 0x17e42e085830b0e 0x111c1c384550c0a 0x1bf437686f708fa 0x1bac1a9884f0622)) (q (w 0x1bbc0b886fb002e 0x120c18886fd099a 0x1bac1a981710dde 0x78c21c401b802e) (w 0xd4c37787ff07d2 0x237200ec0170dd6 0x7423584c109a2 0x1bac1a986f902e2)))) (q (q (q (w 0x23c200ec01b002e 0x6c00e86ed109e 0x1be40b886fb0dde 0x761a7861a8037) (w 0x1f1422083d90529 0x2b44c4403386a6 0x5c61a987c50882 0x2b41fd80710f9d)) (q (w 0x1f1422083c301c6 0x1ebc22b429586a6 0x7dc0fd857a8623 0xe9606581268627) (w 0x24f408081031081 0x154437284991136 0x5c14a86ea8783 0xfa4020828c87d3))) (q (q (w 0x1b941a983c10dda 0x17e42c188130aa2 0x1bac37e86ef0c0a 0x36a020c01b002e) (w 0x104027428d862e 0xf5418440418dde 0xc6442080db0783 0x151a1f4c6f3064e)) (q (w 0x147c379825f056e 0x1bb42ee829484bf 0x17e42c1881304be 0x13c00b86eb0c0a) (w 0xade1eb850c84bf 0x6c37d825f0081 0xd4c11c40418dde 0x8e600d80170dd6))))))) (q (q (q (q (q (q (w 0x1bac12fc3d70f89 0xbfa1fcc01b002e 0xe1c1ca837f0616 0x1edc2ac851b128a) (w 0x17e42fe88130f52 0xe5a17fc353092e 0x11141c0864b07ba 0x11541f383870732)) (q (w 0xd4c2a886e505fe 0x1bdc27e80170dd6 0x8e41fc86ed0dea 0x10400d86ef0dfa) (w 0x1eb419f837e8473 0xd4c417838d0632 0xbfe00b86eb08d2 0x1a8c0a085990d15))) (q (q (w 0xe561cb806d07ba 0x8e21f3c0ab087d 0x1ea17fc01b05fe 0x17841a9830b126e) (w 0x1edc28a850d08ca 0x17e42fe860d0f52 0x1bdc27e86c10de2 0x155c02784398dea)) (q (w 0x13e00b86eb07ae 0x1ee36086f100f5 0xe641c183970c95 0xfec185807b070e) (w 0x10e440983c307ba 0x13f400b86eb0bf2 0xe0203dc6f70dea 0x192c1ca839786a6)))) (q (q (q (w 0x115c22a83870732 0x1bdc00b86eb00f6 0xbfc02786ed0aae 0x6c37780410472) (w 0x1bac12f893a8083 0x1bbc00d8041002e 0x13e1ab83808083 0x101a03dc5210a19)) (q (w 0xd3c3d14239851a 0xbfe1f680da851b 0x21a21cac34f06fd 0xe243164439873a) (w 0x20418484c5073a 0x8e41ed83cf0de6 0x1bf424c8238888b 0xdc00b86eb0036))) (q (q (w 0x96e250825a888f 0xe32241c301129d 0x96c24181cd0956 0xe741d1838c839b) (w 0x73600b86eb039a 0x73224cc3d10a19 0x10400d8037088e 0x22fc18440378df6)) (q (w 0x21f20e6c4d10372 0x6c37d80370a3e 0x9424940378082 0xf3c06d44479082) (w 0x1712266c6f30612 0x10fc07180ab00e2 0xfcc1f68511106a 0x10ca038c0170dd6))))) (q (q (q (q (w 0x6c37980710fa6 0x14e41fc86ed0082 0x204c3028583006e 0x103c37784570bf2) (w 0x5c1a986ea80e3 0x5c375807103b2 0xbfc219407187f2 0x1b9c4d7890e83b3)) (q (w 0xcdc1a183830126 0x5c375807103b2 0x14e4020801b0dde 0x762038c3f9006e) (w 0x6c1fc80710746 0x14e400b86eb0082 0xd3c2664071806e 0x25f41bf4093888a))) (q (q (w 0xe8c18b83890706 0x1bac11c83db0126 0x111c1c14093802e 0x11418483e907aa) (w 0x36c3798469003a 0x20437980db896a 0x2041ce838c8103 0x20629c80170dd6)) (q (w 0x1a8c49f82db12c1 0x1f4409341d98dce 0xba211cc7f10c82 0x32c0f986e3124a) (w 0xce418d83ff0fba 0x5c37586f30616 0x1b9c0ec88cb0606 0x1bf437987d30472)))) (q (q (q (w 0x170400b86eb0746 0x17e440986050b06 0x213c376853908ae 0x177404980810a72) (w 0x10400d86ef00e2 0x134406d4071806e 0x14e400b86eb0de6 0xc24292887c8103)) (q (w 0x1bac3798081073a 0x232c3754081802e 0x1bac04083a3002e 0xce43f24093802e) (w 0x1bac04083a30126 0x10401b8071002e 0x180422d401b8036 0xc9c1c2403789d6))) (q (q (w 0x160c40982948083 0x1bbc22d86050bf2 0x5c3758171070e 0x2d442d87b880e3) (w 0x210419288ad0046 0x38c07980f50d46 0xf5c2078835087e 0x1bac227868b1306)) (q (w 0x6c37e83b3002e 0xf742cc401b8dde 0x24e03886ec8103 0x6c376892b0036) (w 0xfcc498401b8dde 0x257c22d40db87de 0x8e618285fa83b3 0x8c2fc85e70499)))))) (q (q (q (q (q (w 0x10c01988410b22 0xe1c1ec8441070a 0x1bbc0b887c506a6 0xce00b86eb0646) (w 0x74c207821b109d 0x1bac377835300e2 0xcc376801b002e 0x1bac1a982988067)) (q (w 0xcc235801b002e 0xce283887c8037 0x6a038c0a3022d 0x6e00b86eb04be) (w 0x1bbc00d893b0126 0x5c200dc6ef0bba 0x6c379812f1006 0x159200bc0170dd6))) (q (q (w 0x6e26e84f50a86 0x5ea049c4690f8d 0x19b208bc0290152 0x1c52097c715083a) (w 0x11a4264417184e6 0x97e2a886fe8437 0xa56211827313a5 0xa6607580ed0af1)) (q (w 0xbfe1f983ed0a19 0x19b218bc2dd0d49 0x11a417f431b817a 0xdfe1b584c4864b) (w 0xe2635282d10e01 0x1ed21c6c1e509f1 0x2b421e43a39036 0xb0c2b443b38882)))) (q (q (q (w 0xfe605e883087d3 0xdda219c3f3086d 0xea42304437904e 0x6ce0e081b2888b) (w 0x111e4da846912e5 0x1b7c266c3430611 0x143a272c469064a 0x13e2273c2230a46)) (q (w 0x2c06b44ff83c2 0x146e1b5804481af 0x14d620381170815 0x5fa2acc3670779) (w 0x8f4116455f814e 0x1696289850d0af7 0x144a2d3c7e70705 0x8f428945ad87ae))) (q (q (w 0x144a2e1c3d70a1a 0x170e1eb85c3045a 0x123424981c10361 0x132414784c08363) (w 0x17161a18490851f 0x33633b80cd0cd1 0x23d22e8c8470ee5 0x169e191889d0b4e)) (q (w 0x10342048027112d 0x9401384928bb3 0xc7618e840a8bbb 0x35a2f0c0f30881) (w 0xe1c27640d7800a 0x17b646483088bcf 0x18e22fdc4a1091d 0x11dc14884c309b2))))) (q (q (q (q (w 0x71c2a387e10476 0xa242b445ff8a96 0x1522144c51f0a1e 0x8b43f08195099a) (w 0x2bc2ff8289099b 0xa2628f850f0a1a 0x159a2ffc4d70ac9 0x11dc31c84d90572)) (q (w 0x71c2a387e10476 0xbfc14446018a96 0x143405785ff0c02 0x138a144c51f0a1e) (w 0x9f40c581c309f6 0xc243cb83430a92 0xb2c26184c908f2 0xa24266829109ce))) (q (q (w 0xbfc287850d015e 0x130c1b484c8899b 0x1ca42a887848c03 0x20ac0b286be8c13) (w 0x190a0b2c39303fa 0x594323865712d6 0x186e2a8875e82cb 0xe4c415416582ca)) (q (w 0x1c7432786a70c57 0x18ce2a887428c5b 0x4e4304862d02ca 0x1104048846101c6) (w 0xc2c194803d086a 0x17740d682dd0926 0xf0c0be81d51272 0x8b40c8818d081e)))) (q (q (q (w 0xcaa01ec0af0522 0x74402281b10806 0x79401e4165800a 0xa44116819103aa) (w 0x5940ea82cf015e 0xda41b784d30966 0x6440c6830106d6 0x2bc3008291045a)) (q (w 0x1f842a485f5092a 0xa2426686010522 0xbfc287850d015e 0xde1c78036807b) (w 0x10de1c7843708b5 0x1942266c0cb07f9 0x17d639b86a90296 0x1e9a227c44f08ad))) (q (q (w 0x1354261462d8176 0x1f84165827c8c77 0xf40e3854b0476 0xf6287850d015e) (w 0x110211dc38f06ed 0x172a31ec04d0092 0x18fe3b7800d0012 0x1c9400680090d95)) (q (w 0x342e44641801e 0x1ad400786b50012 0x3400786ce8c97 0x14fa32bc7390012) (w 0x75c19543118622 0x1a2e23484928cd7 0x1b0639d830f0e69 0x130a361c469091d)))))))) (q (q (q (q (q (q (q (w 0x1b7e0e586db89b2 0x1d62298c56b0a61 0x13da372c3910732 0xdb408e46eb89a2) (w 0xf6c44c411d88c2 0x1bbe187870486db 0x34e204893501a5 0x1bc61d783b50611)) (q (w 0xdac19f84f10775 0x1bce0ef864a89e3 0x1bd610181ff0c95 0x199a37bc1cb0c75) (w 0xc141de46fb8846 0x19403585c88dfb 0x1dce1c7845880d7 0x123c24683351085))) (q (q (w 0x83432544af895e 0x20641b947918412 0x36c21c479b87f6 0x88c344830881b7) (w 0x154435d86a71392 0x21f23d0c6b50a9e 0x1afc3d1c4d11326 0x128427b47a18f42)) (q (w 0x13fe26f84fe8f5f 0x26b23dbc4df0ad5 0x1eee26f87b703c2 0x14943e4c5530d75) (w 0xae4353885f0aca 0x1f2e35a84df0ad6 0x1eec3e585590f79 0x1abc20b81d88f7b)))) (q (q (q (w 0x1af4422851501b6 0xe741c384730aca 0x12541d386b10d6a 0x191c0aa87bd09ee) (w 0xb1434381e10316 0x1eec2b582bf0d52 0x12c08240db89be 0x125437d81d8873b)) (q (w 0x159428a86bd09ee 0xec4358815708e6 0x1a1c35480db0772 0x15ac16281e1057e) (w 0x137c35a83870f76 0x7660ae866681b7 0x15a237dc85f08b9 0x159a3ddc52d047e))) (q (q (w 0x1eec2a547bd89a2 0x1f2e1db83088f77 0x1afa3e7c0f9087d 0x154435347d18aa2) (w 0x1a1c0a986668fa7 0xd0c19b87ac8fbb 0x8b4005828e8fcf 0x192c3fcc1a7034a)) (q (w 0x14342898523125e 0x18f42e447ff88d2 0x5942e4463d815e 0x148c32581a707ba) (w 0x18043ff863d0a1e 0x26d426d836b08d2 0x1ad41928309069e 0x143431e850e82cb))))) (q (q (q (q (w 0x150c0b2848e8c7b 0xc6419384690c7a 0x150e2f8864a82cb 0x146a31ec4690a46) (w 0x146e1ab89b508d2 0xa2411086070c95 0x17241ab851b088e 0x18f428781a9015e)) (q (w 0x596193846902ca 0x26d42e4834f0781 0x1ad40b281df039e 0x17220b2c319064e) (w 0x18041ab830907aa 0x11a435a81650992 0x123a0b2c319064e 0x1ffc32583c18952))) (q (q (w 0x18041a789b509b6 0x143429085230612 0xc9c23486b502ca 0x1142e441658632) (w 0xdac26b895707ba 0x1ad4182834f136a 0x1fe4247404588d2 0x77c497864b094a)) (q (w 0x11a44da84c9088e 0xf561e887c4869f 0xc640b280450612 0xf9a022c6b5064e) (w 0x20e41164165815e 0xf4428685290a4a 0x172419083510612 0x13423486b502ca)))) (q (q (q (w 0xf6c2e441658522 0xf742e443198652 0x144c34489410642 0x11a435a804d02ca) (w 0xf741ac85c882cb 0x192c0d286a28a37 0x144c4ab823d09b2 0xc840eb851b0a1a)) (q (w 0x59426186b50606 0x18ec25b463d88d2 0xca42fb88b50316 0x14a429283e70b92) (w 0x1141ac83d10a1a 0x18f418486890986 0x11a435a81650c02 0x1434294834e82cb))) (q (q (w 0xc1434483cf136e 0x1efc4ab434f88d2 0x1ad41948319069e 0xd3e0b289b508d2) (w 0x143429485250bed 0x16821f3c30507a2 0xfec2ea84130836 0x187c4128813139a)) (q (w 0x244323839309d6 0x12dc4ab81c50786 0xdbc1b584d70d72 0xf9c184835b1392) (w 0xcac24a85dd0042 0x1aac35a86af116a 0x114356830b0d66 0x26d40ef84cb0d7a)))))) (q (q (q (q (q (w 0x8623481650992 0x8444d8049069d 0x8623481650992 0x13241a7c1d10d45) (w 0x110a1adc46902ca 0xdbe1ee85130156 0x199c1f3c41d0c91 0xd6c1b785c88827)) (q (w 0x11a40b280210642 0x13240ef85428043 0xcdc190851b136a 0x596010852308d2) (w 0x18044da84a90de5 0x5941848941116a 0x11423486b50632 0x11601085230a42))) (q (q (w 0x12a4247802d0ffd 0x11a44da81df0c96 0xc2430083510042 0x8429185210d6a) (w 0x1f643e9416588d2 0x11428981650642 0xf2022c6bf08d2 0x11a40b2c50f0442)) (q (w 0xa3c19289408633 0x8b412a82d90a96 0x11a4286850f015e 0xd6c113803c86b7) (w 0x2bc2e483210632 0x1ad4022850d0a1e 0x208a022c02108d2 0x181c32584d90fc6)))) (q (q (q (w 0x147c144850f0442 0xd64264422788d2 0x89c02281cf0633 0x181c32584690042) (w 0xc8623480210442 0xcdc25382d505d9 0x8b449786010612 0x11a435a85210a46)) (q (w 0x89c022800b000a 0xc8401e83210042 0x132201ec02108d2 0x89c02280050a36) (w 0x11a401e85130042 0x841138045069e 0x134c25183088043 0x12dc1808446807b))) (q (q (w 0x1a242918527007a 0x6c432582210a1e 0x1340e881cf136a 0x124c0e086b5000a) (w 0x11601087ad08d2 0x75405781ad0b91 0x148c273850d0a1e 0x17240d681d4839f)) (q (w 0x143428780af0446 0x6ac16981d48443 0xf6c20986ae8447 0x1a9435181ad0b92) (w 0x149c4ab83c30446 0x88435e85150a52 0x124c35a8191039e 0x116022802108d2))))) (q (q (q (q (w 0x1a8a06dc0db09f1 0x704022864b0396 0x843d684690926 0x1a8c0d6851a808b) (w 0x136432585270a1a 0x843d684930382 0x11a402284c30992 0x6ac16a822c839f)) (q (w 0x14dc28786a30322 0x124c0e084b70606 0x138c0c880210f5a 0x11426181cf0c02) (w 0x148424c41ab88d2 0x1ad40d584a70612 0x11430080210f5a 0x1e8432541ab88d2))) (q (q (w 0x7040d584a30c76 0x11401087ad0926 0x89434441ab88d2 0x1ad431d803d0c96) (w 0x843d684930382 0x6ac23480450986 0xc0c2908092839f 0x255c25383088443)) (q (w 0x143432584d90442 0x70435a80af044a 0x130c01087ad0926 0x6ac23480450c02) (w 0x136429b40af839e 0x149c27141ab8c96 0xc2425381ab0322 0x73c057850f0d12)))) (q (q (q (w 0x70402284c30c02 0x11a401087ad0926 0x1f4435340218d6a 0x1cb420e866e808b) (w 0x6ae19f84b6815f 0x1da20e0c4170c31 0x73e0e086830832 0xefa110c7c30ec1)) (q (w 0xcb2111c303060a 0x15ea112c4070672 0x102428680a704c2 0x89e34482ff079e) (w 0x199a010c0210d75 0x4ec26342618182 0x191c0af86b085db 0x135c2b543218fae))) (q (q (w 0x1c441c78704869f 0xdbe454846286b7 0x229a18dc31b0e0d 0xcf42b5856906d6) (w 0xc8619085f486d7 0x1aa0e0c1c10441 0x3c31c406b80da 0xf623c803c80db)) (q (w 0x362110c4190515 0xa5206ac0d5000e 0x1c9432040d982ba 0x1a2429b850e8517) (w 0xf6e0118996852b 0x104e00280070209 0x208220dc0bb0cdd 0x6ca221c7ad08d2))))))) (q (q (q (q (q (w 0x198a0d9c02d0916 0x13da231c75f0722 0x1dfa245c47708f2 0x1a4224cc75f061e) (w 0x75c25b44a382a6 0x1340ea44c7891e 0x1272273c4c30982 0x91c2a4450d939e)) (q (w 0x14de0ad86668a37 0x150e261860109c5 0x15ee3bd84970f0d 0x15c22d0c66b0925) (w 0x36a2e4c00506ae 0x14c40d040db89be 0x3c0c0453189be 0x175623a8009001a))) (q (q (w 0x1d6a2eec00f02f5 0x16d22fac65f0726 0x4bc383459d8b3a 0x16d624b853c825f) (w 0x24d2020c0790081 0x3e4220460787ae 0xcfc19e854c8c33 0x69e0d385a08c73)) (q (w 0x27231dc30f0d59 0xd4c197409d861e 0x9d413b85d4865f 0x124026889a84eb) (w 0xfdc06780cc809b 0x3c004817c819b 0x3400486d28c7b 0x13da320c757001e)))) (q (q (q (w 0x13ea324c5490ac6 0x12b4335c54d06d6 0x19aa344c18f0416 0x15aa335c5390ba2) (w 0x15a4295830909ba 0x14e42e8866b0956 0x159c279854889bb 0x12842e344f389ba)) (q (w 0x240be88768acf 0x14b42ea800f001a 0x81c34484f308f6 0xb3c484447b89ba) (w 0xad42a9828a89bb 0x1754036881f0c7e 0xafc29c85d1001e 0x152215ac47b057a))) (q (q (w 0x12b432442bd8a3e 0x82e23d82b50416 0x82c13d827909b9 0x13dc2a281a0856b) (w 0xad415f82070416 0x2ec33b41a189a2 0x2f438f42078196 0xc6a105c66f0d4e)) (q (w 0x51c32c42b5840e 0x34008431b8286 0x11ee007863e8023 0x10fa26ec3ab09f5) (w 0xcf43c644f387ae 0x51433c4545866a 0x9a40a282e68ba3 0x19262e887368c7f))))) (q (q (q (q (w 0x2692335c00b0459 0x9cc4d246898b82 0x1ace210890a8d47 0x1aba35ac1ad128d) (w 0x3e44bf46d3856a 0x1d5e0a286768de7 0x133a3afc3b30301 0xd4c1d9436386c6)) (q (w 0x1d861a98938899f 0x15ba027c065009d 0x6941e0406581da 0xf061dc84f881db) (w 0x1e8626983510989 0x120a129c19904a5 0x202431f47bf8736 0x1c1c33b82b504d2))) (q (q (w 0x31e063856e8f87 0x13b23e8c4a50dd5 0x1f4e2de884b1112 0x48a3ebc51510c1) (w 0x22e23ecc591050e 0x48c141c5930506 0xc223fcc2850fc7 0x1f6412747ff869e)) (q (w 0x2026401845c9003 0x18fc2dc87d90f85 0x19dc13482b50ff2 0x1cd438f86af0e0e) (w 0x117c1b584608e0f 0x1fe62a987648f87 0x1c1a40cc1ad03e1 0x1c1e39a86af0eae)))) (q (q (q (w 0x15a240dc51510f9 0xb7438348218a3e 0x3ac0324707859e 0x30e06180c680cb) (w 0xa22063c7070dd9 0x14942b440eb88d2 0x20ae26884f88e0f 0x2132418c3b908c1)) (q (w 0x30c2b948338772 0xd4c1b2828e906b 0x13ec27086209073 0xec43e544e189f2) (w 0x1bb2270c4e10763 0x11ca310c0c705b2 0x11a44dc47cb9392 0x21060ee856a907f))) (q (q (w 0x200a423c4d90c05 0x8a41e4484987aa 0xf2631c845c8453 0x1a32427c8b108bd) (w 0xc2c248485184d6 0xc2c680ee90a7 0x3bc2c785e88007 0x100204fc09f0796)) (q (w 0xbaa077c2f505f2 0x205c4a642f983f2 0x1674158458d8196 0x136e26d84c48563) (w 0x163e02e805f0005 0xc3420a838b11cd 0x61b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(11,174),(12,827042477460455760500823244872),(13,9335174030109963845837),(14,132506319446221),(16,127004197142558),(25,1139544312562606291),(27,34156139369260888915304480),(29,954875282531164297),(30,1085497817962438868),(32,1040445326933483655),(34,138550948642846),(38,133605092581515),(39,114363102011531),(41,1139543211306008777),(44,195614173317910347790000766993),(50,117570471193471488694116358),(53,932325396946477086),(54,1026919683100868776),(56,7785246661367808811148),(61,1121529913046376658),(62,6420237140058287759494),(64,16308740243),(73,74962367014717751138255046),(78,465561775529117575319551556915063255744546),(79,34457485285851971472023562),(87,1116994968142667834),(92,6775144348107096136484854834585618),(95,139104060022941),(97,117570471175457090184601610),(99,117660227911766),(102,968361341193633816),(105,7969961829223346978962),(106,117659959279767),(107,117659959222411),(108,4464548965583463874585),(109,9335137965575863779358),(117,1139547611231740086),(118,1121523315976298665),(119,188022327369750),(127,29319845686869884500394006),(139,116009685147786),(142,8301958174457740894356),(149,16979959965),(151,1117010367546597430),(178,1121530463943147701),(184,9150404751430072582169),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,23757471843),(207,11807055682205630529568),(208,139104932995265),(211,69823804974949733793865862),(212,1121530463808970968),(213,1117024664621293736),(216,8523413684433464967302),(217,128106460790951),(219,7302553858654636807934968194465862),(220,139104395927753),(224,123159664599129),(227,136905573990569),(230,1139543212178481356),(231,136354474958935),(233,133055269994698),(234,837765199746654346),(235,127008761258150),(236,711622071800832030),(241,14564368591),(259,117651435413527),(261,963872585442344983),(263,15101263953),(268,16616688732438838669006218255830958086),(269,133606166577322),(271,2312442300355490579888528234397714),(272,3579060207452397232153),(273,1080981022584717456),(274,8597218685024632193230),(275,1094498968695120058),(276,133605830877331),(278,837769598330101906),(279,8892375604000980631757),(281,4316799350066922192914),(283,1085492869623111840),(284,1139547061408899277),(285,12322934001327489499150),(294,1040450275608019079),(297,1396207697397170198),(300,837771247530205330),(301,9187573055923462799534),(303,102266796220470),(304,711616573571579927),(314,1121521114201645228),(321,10588705850325903794198),(324,1139547611231699126),(325,837768498281513018),(326,113813211979918),(327,1017924578943811722),(330,9298276039463032750258),(331,1121528814205984976),(332,123615100291544634567647238),(337,10551929440373620023313),(338,7084252354570109820987),(344,2515266397298923014271456770277404),(346,117659958239255),(347,134156727894231),(350,1139547611231748280),(370,13098692538595090726982),(374,10551785325185745502233),(380,11806208971938969419793),(383,133605831155925),(390,3579060206902842753046),(392,36574286124867380446691360),(393,123616834470152191827386402),(394,12027736550504451858438),(395,100067302621214),(396,15167996043),(397,1008885483583037465),(398,1040450275608436886),(400,1008911880251637793),(402,133606166700245),(406,8486475169637500305608),(407,1035945575999725768),(413,1544788004408262688),(421,181424519471114),(423,16980222140),(429,8855364996965891448886),(430,133055269953741),(433,307042076661126502511570075692),(434,15168258187),(437,1139536064614637756),(438,73450730012249808406995078),(439,8412728725739174199456),(447,114912724074666),(452,100059853537310),(454,1085497266528444587),(458,114363102503110),(459,13960339598),(462,7490215850328657715346),(463,1026937277300465809),(465,12654903332112488210463),(466,10551929453568162258958),(472,1085492868750647441),(473,1654931),(480,1085497267669303441),(482,1121521666105204940),(484,1121520016770539704),(485,1522279351851835410),(490,16309199055),(493,118211594018951),(499,4464634531228745654297),(500,139104596959389),(508,26599578080260235488075790),(521,837756402579759239),(525,837701420219359255),(531,9335169527060830519496),(537,1117027412326662344),(539,34155733468823776722681870),(540,1085492868750647503),(545,8966162581944348033224),(546,123708950970513),(547,9298253519815964197066),(549,16443416783),(551,12987070831177165439005),(552,307039356319737415769300418588),(561,9298086833846011830353),(563,15838961803),(565,16242229475),(566,3579064710499651502097),(569,9335174027361922941128),(573,8929251051358054056050),(577,1035945575999725773),(581,16175112368),(588,9298194954321929101383),(589,1851531),(590,13282196222757367775272),(591,6774572421017909044438524787998786),(593,7084252339176946802713),(599,1085494518957547689),(601,1080992019110232232),(602,74962293209726508034818248),(603,1117024664621220008),(611,9150666051479267508390),(614,12617969311018801094687),(615,1695891),(621,112713499254954),(622,1085495067438088337),(624,75264524628591469214933137),(625,1135039063399170220),(626,73450766964290802591318220),(627,1062973769357050028),(632,1067481219825541326),(633,16309215386),(639,1139543210836074669),(641,7626953570371634206016490371997718),(646,2434149150677748454006948261855266),(652,13872496542212319518776),(653,1121523863249158325),(654,7637726759670443630735),(664,76473708765689468830515373),(665,1117027414004367540),(666,972895730300936330),(667,711622069653323793),(673,1135039062660710570),(674,133605092892873),(682,224308694499386),(684,8265082710607321956496),(687,98416425255046),(691,75264524642109965081100456),(695,14351864145614343323654),(696,8486466158039661658246),(697,14315123789751604543522),(698,14315123807345938333762),(699,14942159955973048975366),(700,15089733908562725388294),(701,9150675058121249792105),(702,3449143),(703,34155991687204313848217632),(704,1292563883072208918),(705,3547423),(706,3350793),(707,3547409),(708,3449113),(709,3547417),(710,26296202859679909463449626),(711,1602473784304346536324238242103311),(712,3383583),(715,2072805),(716,14094147731),(717,14499591230488700059682),(719,3187015),(720,8523413693231168536710),(721,13892796555),(722,8966135548799832473746),(723,8523422700980246069390),(724,1135006073687965820),(725,3383607),(726,133605831139506),(729,3547447),(730,13872496542763753201720),(731,80273610948675),(736,3547457),(737,8966135551548611543186),(738,1040450824424702118),(739,8560329705972183711912),(740,1035945575932084363),(741,1089951383434608754),(742,15052993570294320398402),(743,702641815480746012),(744,1008859097451470879),(745,3187019),(746,124806650757288),(747,1116972981198831736),(748,8486470663288824971407),(749,3579060201952221806617),(750,68915413320611904489603206),(752,13557293213),(753,3514703),(755,1657439569421631536),(757,13208413754460270772294),(758,1094500067468443802),(760,1121523315976634537),(762,8929151952371149840465),(763,623993417178057513059625566343),(765,1121528813870399654),(767,16980541645),(768,15168282794),(769,139104933011692),(771,133605160050823),(772,138554572750960),(774,3383655),(775,3449191),(776,3481959),(780,13557522589),(781,138552290164795),(782,1544791853705740358),(784,14362820694),(785,34156139261156903524630560),(786,139104530301141),(789,34155069304946488477171729),(790,160949132097932079029763121166),(792,8338851670303486361755),(793,138551350526011),(796,136903225057464),(797,7600770183740147687454),(798,8412526040113959207050),(799,11806208974138932191257),(800,927840490828922958),(804,1008911876089978911),(805,810742502202261534),(811,864790096045736000),(820,80273610948632),(821,837769598330101899),(836,15975317252734481530905),(837,133606166544550),(848,24181431311140196295327758),(849,11806461196059701379097),(857,12987052816778052313120),(858,1040455772629491847),(864,8486466149785069477952),(865,133606233923750),(867,819735405792378934),(869,837749804301860922),(871,864771402066083904),(872,23879015370781403396653070),(873,963870386419318807),(877,139103388934314),(879,139103388950701),(880,1139547611231617208),(882,1080977166776803345),(885,139104396050608),(887,7600878270131204579382),(888,1026944424327389329),(889,13893066909),(890,8892141388779454971934),(891,132506319184045),(893,1085492869623120084),(894,8265100726655300206736),(899,139104530112700),(939,963817603619627039),(943,124808126873734),(944,13960339591),(953,12987016787981905813536),(955,16309330098),(966,133605160050886),(967,10551929468962868559903),(968,8892141388778314014750),(969,864786795631353905),(970,12322934001327489499206),(971,1026940026280878283),(972,113813011112078),(973,26599578134329822517215302),(974,1292568831210225696),(975,1445673074652561430),(976,16174915754),(977,16980517045),(978,932357836364963985),(979,19647110820264355939139598),(980,3449209),(981,3088705),(982,133606233923782),(983,1121528814205984944),(984,299615645461932312132019552281),(985,36574286124865180886564896),(986,12986944725439260139551),(987,139104395690157),(988,29319698112917294823981078),(989,1139547611298726069),(990,139104597450940),(991,1035951623716331725),(992,8855148803293056737310),(993,1139536065151336608),(994,1720527),(995,74962256293719262832951494),(996,133051510644766),(997,76473745654671270527910088),(998,3023183),(999,14094393501),(1000,1139543212379472041),(1001,11843949209388933840944),(1002,12987016787981636935697),(1003,1693488165703065656),(1004,15237276345301798739990),(1005,118211527385238),(1006,711654509541335070),(1007,10551974489564368805902),(1008,837771247731761298),(1009,151046518514938761147261861910),(1010,139104396050640),(1011,133606166700233),(1012,125359426371738),(1013,139104396001482),(1014,19647258394216945615552526),(1015,851266649557827642),(1016,1581086),(1017,3514721),(1018,2892097),(1019,3481935),(1020,133055268962363),(1021,86322065752122),(1022,1134987379708313724),(1023,1139536064279019708),(1024,1022632166377712273343293677590),(1025,1026944424327389391),(1026,8301989711202151415872),(1027,36574286084320138514333728),(1028,1026944424595849423),(1029,9335065930524431892640),(1030,3449175),(1031,2810143),(1032,26599578080260235488083990),(1033,3383639),(1034,1914091971287842864),(1036,8523188491806907154567),(1037,16980516981),(1038,9150593972441799458873),(1039,1139547611231699122),(1040,139104933011644),(1041,133606502359210),(1042,3383631),(1043,2892111),(1044,2744607),(1045,139104395854000),(1046,2941271),(1047,16980394189),(1048,132506251952273),(1049,132506251927697),(1050,16616688722534411402086030355577626634),(1051,1044962120432017583),(1052,124258706997422),(1053,1134992872366907451),(1054,8929061886975671803965),(1055,1139544311891157173),(1056,139104060022955),(1057,132505111175335),(1058,74962293209726508034556072),(1059,139104933011629),(1060,1094500068877803727),(1061,3481969),(1062,123709018054801),(1063,1121521666641985696),(1064,6715317470896962609180),(1065,127558852329543),(1070,2028448957264014187361744988487686),(1071,1085492869623087313),(1073,136343804387383),(1078,15167873163),(1079,13893157006),(1080,72846488503903778604712080),(1081,15167774859),(1082,13872496541113814548536),(1083,139104396001450),(1086,16980541681),(1087,7084261359569871495198),(1088,19647258430258388293386262),(1089,16980082805),(1090,16980476085),(1091,1103514963975757970),(1093,614427),(1094,14094557338),(1095,139104932765884),(1096,2292179711696996176202508521848911),(1097,9150449786876590481433),(1098,68917073721256414755258518),(1102,1040449725315760270),(1103,114363102093451),(1104,118211594215559),(1105,972895731106144403),(1106,118211594494102),(1108,1026944424662982860),(1109,7084401006900703273116),(1110,968389382498336903),(1111,68917073725762763497234582),(1112,1121521666642092236),(1113,13872496542762007986201),(1114,8560329705974331457736),(1117,136905573728361),(1118,15101141152),(1120,963886330949066886),(1122,133605160050838),(1123,1679514),(1124,16309199002),(1125,13960339654),(1126,1121530462063894697),(1127,26599578134303431016529942),(1129,16309215434),(1130,10551929440923711389721),(1131,123708817023121),(1132,127007620407462),(1133,134156727935186),(1135,594279228904270660270693089437),(1136,8855450584058294812829),(1139,29319698144468883111936022),(1140,7626978365443625745080110658355225),(1141,29319698112917294823981070),(1142,123708816728209),(1143,10551803340134145040406),(1145,702640708921843736),(1149,29319698112943136233275424),(1150,16926990841650492131721238),(1151,100949475365906288218857546),(1152,1544752266454679566),(1153,36573216146123571549315086),(1154,13577312604388730871887),(1155,26599578080272879938953242),(1166,1720525),(1172,679963),(1174,3514711),(1176,1040450275608510671),(1178,118761685926023),(1180,114363102478471),(1184,125358554308808),(1185,36574286084320138514137113),(1188,1121523865061089449),(1190,10551929453568162258970),(1193,1121529911972389045),(1197,1540279456911024150),(1198,500916249596007452038377671161135122415682),(1203,11437373169657520209951),(1204,10551893412126692425745),(1205,26599578134303431016529945),(1207,34156139369251542462447686),(1208,139102516830396),(1210,118761685827607),(1212,931027632942772622292937015328),(1213,103674723629439686550159392),(1215,1695898),(1221,1695771),(1222,680011),(1223,13892698183),(1226,1139547061408858324),(1230,139104060186781),(1233,1139547061408858329),(1235,1085494518957547718),(1236,1094507216106086601),(1237,132506990485703),(1238,132506990485680),(1240,76171477315283916290687186),(1242,133606502359242),(1251,1286283),(1252,16175087821),(1254,12323911273100780077126),(1259,851282595832750218),(1261,1094492920508293259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9432a838f0cb9 0x105625484908717 0x2202254c4190ce1 0x13ea2cec2690182) (w 0x5c43364655841a 0x224c338417190c6 0xad4130465d90c6 0x3431e426187ee)) (q (w 0x11ee3b7847a8c7b 0x1312372c8150b29 0x11242e6481586b2 0x2841194449889a) (w 0x8ce250854c8143 0x156e2b0855b100d 0x3e004800f0021 0x1b42008c5530eb5))) (q (q (w 0xfd22b0c2f505ee 0x204c04e4817881e 0x105c2a04855904a 0xc3c242485784d6) (w 0x2146428869a90b3 0x216e382826b0eb9 0x218616282c30515 0x1a42431c5230a91)) (q (w 0x154c38c48658282 0x21a615f853090cf 0x1c9c39485b50e59 0xa2c2a885a890d7) (w 0x1e262a8878890f3 0x153c395487b8aa6 0x19c2444c87b0e5e 0x762449c14d028e)))) (q (q (q (w 0x50433241d9829a 0x1de20a0c7dd028e 0x108c39647dd861e 0x3e32d800e8847) (w 0x196e10d81df1369 0x14da211c4230cdd 0x51c32145378296 0xa3a29bc5370c8e)) (q (w 0x1b440f489786a6 0xbfc2588434903f 0x21a217fc2bd0dc2 0x134427348698322) (w 0x226e2a8878a9133 0x1772191c3230815 0x19d2004c00d0012 0x1fe438f400d871e))) (q (q (w 0x229e0be84c88bbb 0xe2a2d4c54f0b51 0x9821c5c3870706 0xaec43042618496) (w 0x21860d088688577 0x2112117c307045d 0x11bc28643078916 0x122e0c8853088df)) (q (w 0x8621b1c47106c5 0x64c270417782ee 0xe441bb42198412 0x138618186fc88e3) (w 0x1ada0efc1df0c79 0xc3c38e450d8c76 0x154c32745318e4e 0x154c337463b8cbe))))) (q (q (q (q (w 0x1912422c6810dfb 0x23cc33348698286 0x1ae409d8696916f 0x22dc09d88688d2f) (w 0x22e64d1845e90d3 0x1d1a45fc48d0e4d 0x105c39048c381de 0x16c1fc48d18e3e)) (q (w 0x1a5e34b867e91bb 0xcb2471c13b0d29 0xcb61eb891d1152 0x2396340813b0d31) (w 0xebe1d788a908bd 0x22dc343814f0c8d 0x1f24353486990d2 0xa2c2a9847a8f93))) (q (q (w 0x23c62a98726916f 0x23ce39085530ecd 0x1e0447ac5530e51 0x23e62a9872c91ef) (w 0x1fe446849098f0e 0x1fe64798909082e 0x150a468c8d10e59 0x764354454382fa)) (q (w 0x56c328490b9126 0x25408a809082b7 0x1c640ae866e822b 0x243e1ee843e921b) (w 0x1cfa488c2d9002d 0x4438e49138aa6 0x56e0ad86708023 0x15aa432c8650d51)))) (q (q (q (w 0x74418c49158972 0x55c0a686868633 0xbe2432c865122f 0x154047427184e2) (w 0x21dc0ee848a811f 0x21dc14a42f99132 0x6040be818902fe 0x21dc0ee88989233)) (q (w 0x1b0636087329237 0x14c248fc2731089 0x15c224cc4990aa2 0x144a298c04b0086) (w 0x190a2b8c0ab015a 0x13a0afc15f02ba 0x43c2b4404f8756 0x248e0a286749243))) (q (q (w 0xe6c40183cf1129 0x11dc23c84f4912b 0xd5444f844088ef 0xd361a688a8913f) (w 0x10fc20480a501a5 0x24961b489a281a7 0x190a130c2610da5 0xf5c48e415582aa)) (q (w 0x10942cb84271152 0x5440ac86448da7 0x5560aa86648c8b 0x61e0c081870a85) (w 0x21ba051c0a30165 0x19140aa4543864e 0x19bc0a8868e82ab 0x249e32e87008c8b)))))) (q (q (q (q (q (w 0x102e01380230815 0x162495c0bb0d09 0x193c0fe80bb04d2 0x5b40b587190cde) (w 0xc6c35840598272 0x1aa218dc5370cf2 0x14de34886710276 0x1e7a497c1450cc9)) (q (w 0x1962499c63f0176 0x57e0af867902b2 0x190a32cc2cf002d 0x24de0a48643828a) (w 0x24ba053c0a704b1 0x4fc3584259827e 0x219643287370d2a 0x242c39b85d10d61))) (q (q (w 0x16062c081228ba3 0x1ae2485c4d11359 0x15ca497c6ad071e 0x56c39b426f84de) (w 0x5c4175415b82be 0x199c0a886869277 0x15fa12cc53704b2 0x83414545378726)) (q (w 0x243439042098412 0x10560d28414841b 0x243619481ad0925 0x1e9e02d81fd0f4d) (w 0x15aa49ec2d50dc5 0x175440f493f89a2 0x1e76139879c903f 0x7cc02a819903e1)))) (q (q (q (w 0x16cc175812704a2 0x22c24a2c5c10b06 0xb4435d401b8036 0xad413086a4928f) (w 0x187630e83fa84c3 0x5a12ac2550fc1 0x203c20047e185ba 0x9c00f8344901f)) (q (w 0xd1602d8126803f 0x252e02d81fd0fd9 0x1cfa13ec24304f9 0x1fd422d494f85a2) (w 0x8ee414823a92a3 0x197a3e9c7d305d5 0x5743404955840a 0xfac04d885c92af))) (q (q (w 0x6ee0dd846e87d7 0x2dc06f809b0245 0x2de4ab894e8137 0x2dc35d81470d01) (w 0x11be3e78888816f 0xfb423782c106d5 0x1d9c09c845f0de2 0x4e4230876f016e)) (q (w 0x251a1b5c0b70ece 0x1a041b5865f0286 0xdac472894686d7 0xfb4079843e86d7) (w 0x1a6422f84610de2 0x5640a886bb0cbe 0xdac39f8681028a 0x1dbc09c80b70ece))))) (q (q (q (q (w 0x23543ce873e816f 0x1e1c3b2829b0582 0x10bc21285690d02 0x10343b2436b87e6) (w 0x1a0405a80b711aa 0x23ec302830b0b06 0x1d9c1c7845b0f72 0xd4c3c0875b06d6)) (q (w 0x38c07986bb10fa 0x2dc21e843f068e 0xfb423783f3081e 0xde2bd803686d7) (w 0x46c08c816100a1 0x1a8c1c789508f3b 0xf1434087670f0e 0x2176207876f1152))) (q (q (w 0x1332472c2dd0df1 0x1dec41b87130f1e 0x17e418785831026 0x5c22d88fb0c0a) (w 0xcdc1a18781071e 0xd443ad8309039a 0x103c05b876f06a6 0x239435d836b068e)) (q (w 0x1be241bc7670eca 0x20dc4a3c88905aa 0x253e2c18126906f 0x25ac1fe858f1201) (w 0x2643ad8681017a 0x21ec1e183df06a6 0x2dc36c874f08de 0x1aec1b5840f020e)))) (q (q (q (w 0x1e1a237c76511ca 0x17d43c088e90036 0x1ea43fb85b906ee 0xd142c985950b22) (w 0x103c3b7875b00b6 0x22ca00dc0bd0cbe 0x16443d485b9033e 0xa8a0cfc2730b26)) (q (w 0x9cc0cf897b12b6 0x6c1ae88b10f0e 0x197c39f8681017a 0x11bc230816b02da) (w 0x103c05b8765106e 0x1e5c1a388e50d76 0x249200dc36b0ede 0xa8e3b788a90856))) (q (q (w 0x172c3c0890d006d 0xf640e684b9002e 0x38c1c1875b087e 0x2dc093812300aa) (w 0xa8c3b38797081e 0xda418483370996 0x16e44bc40378ede 0xd762c985910f52)) (q (w 0x11be38982d90df1 0x9cc1ae80370176 0x239435d840f016e 0x268c340836b0f0e) (w 0xfc1f540378036 0x48c06f80e1002a 0xd842c1858b0fbe 0x14fc3d983110c6e))))))) (q (q (q (q (q (q (w 0x1c4c28a826d0176 0x1cfc16082cd0ad2 0xc241988681006e 0x1dbc3c389a306d2) (w 0x2dc36c874f0eda 0x239435d836b081e 0xde00d82a30ece 0xdc151c3510789)) (q (w 0x1eca00dc01b0ede 0x6c4a340378732 0xda630c88888037 0x1eca1f5c2cf0df1) (w 0x21741c7829b1106 0x1e1c46582730eb6 0xcf43c086810ece 0xc240e688a9078a))) (q (q (w 0x109a3cbc40f0ede 0xd3c161847b082a 0x1e5c180882f08d6 0xfac39f812b0df2) (w 0xda421e81d30806 0x2dc3b7836b0036 0x20bc184434f938e 0xda63b7843d079a)) (q (w 0xe1c1c7845d0ecd 0x116c413837886d7 0xcdc4654797871e 0x2f433847df867a) (w 0x20de0a18670904f 0x4a23e6c7cd06ed 0x220e413885d901e 0x24b41b9898d0801)))) (q (q (q (w 0x16be2d785b10fee 0x38c1b988291299 0x16c621e843f068e 0x117a0b8c171124d) (w 0x38c350482982d6 0x239621e843f068e 0x1fdc200898d06f5 0x32c2c98595101a)) (q (w 0x38c36848e9874a 0x240621e843f068e 0x2fa3e5c4d10f95 0xf4c1fa40bf89be) (w 0x24ca0c4c2450312 0xcd42464245828a 0x216c39948b5916a 0x24360a288d490b7))) (q (q (w 0x5a492c3ab09f1 0xb5c357492785aa 0xb2c31047578eae 0x24b43ab8734925b) (w 0x13a422d47578c42 0x16e42fc854105d6 0x13a62c985910f52 0x218a28dc23f0a35)) (q (w 0x9f42a6427984f2 0xfbc21f427d8a8e 0x24b61c7845a90c7 0x11742b4852b1005) (w 0xae615c87b69267 0xa4e2858293087d 0x31e06382d50dd9 0x1c3a285c5eb0e75))))) (q (q (q (q (w 0x2732376c71510ea 0xfec17e83c70172 0x17e4412881310aa 0x9ba05cc30f08b6) (w 0xba417381f503f2 0x7e621486d283eb 0x9be21e839d087d 0x19fa17ec79f05cd)) (q (w 0x9ac38c439d828a 0x2dc1d243c78e5a 0xc1a369c7130d76 0x1a02183c18b09be) (w 0x12f40f8479f8f62 0x10041f183ca8f6f 0x9a434043cb87fe 0x218e431887c87c7))) (q (q (w 0x48a2d3c5a70ec9 0x38c1e1830b101e 0x21d6220843d070a 0x5dc2b9826512cd) (w 0x253402e805f00ca 0x1b643b6874f0da6 0x1c4c3f086bb016e 0x5de14e818280cb)) (q (w 0xe041c181b30f6d 0x81403784dd124a 0x1e220c1c3ab05b2 0x232c23584870fca) (w 0x60c1d5872b112e 0x32c2d3404f809e 0x25520c1c76f016a 0x125407186eb12d2)))) (q (q (q (w 0x14541f7853d087e 0x1f8435d80b710fa 0x16ec3d485b90b22 0x1ebc23587ca8367) (w 0xe0e48584d10ede 0xeae160816d0f85 0x22f421882f10791 0x10e4225887c85e3)) (q (w 0x24e40f6807c8793 0x131402783c9072e 0x13443f0876f06a6 0x221423d404f9112) (w 0x71426886f903fe 0x1f644487e51056 0x239402a81f10df1 0x265423d83ef03ba))) (q (q (w 0x12242b5887d0f46 0x2dc1c184f70fa2 0x13761c3875b09a2 0x80c0ff87a3116d) (w 0x169e395887b0df2 0xbe437b87a30c79 0xe0c3e884dd10ee 0x1cac43d876f0b4e)) (q (w 0x1f402787e10f92 0x9ac0d982e680fb 0xc2416c829b0e26 0x242c3c382f90ad6) (w 0x1cfc05b876f0706 0x13c3ad84d107d6 0x21ec03e846b105e 0x79444c404f8e56)))))) (q (q (q (q (q (w 0x11ac43b804f03b6 0x13e395887b00fa 0x1f602e88350245 0xa1414f829d04ce) (w 0x209417482eb06ee 0x18a430f85c10b06 0xd7447741b389da 0x2ec13486990f0e)) (q (w 0x1a040b5840f1162 0x17d43b3846106d6 0x6cc1c381db871e 0xd1c1a984cb0eb6) (w 0xb6426484c30e26 0x1b640f986f903ca 0x2dc3b7876d0e9e 0xfac39f87e10f92))) (q (q (w 0x21ec417804f0f02 0x1dbc0ed435d8e56 0x76e3ad887b016e 0x1d94128842d12e9) (w 0xc3c23f84730616 0x20943bd857b06e6 0x12542dc848f0b56 0x2dc3b7857f05d6)) (q (w 0x132c26181e907c6 0x1db43a786d90366 0x21ec417804f0f02 0x1cfc37c82d90e26) (w 0x2dc3f087c907d6 0x1f409241b38e56 0xa1414f829d04ce 0x17042c182e905d6)))) (q (q (q (w 0x130426584ed0c52 0x1c4c0ed81b3068e 0x1d3c36c86f905b2 0x1f843e480b70eda) (w 0x13c3c083eb0e7e 0x1d6c395887b105e 0x6141f7859880fb 0x22dc08a80350076)) (q (w 0x15ac4428565058e 0x20bc1f584c303da 0x21ec36f831906ba 0x43404a403b8e56) (w 0x4142e580350122 0xd743f084410766 0x9ac3cf877a8123 0x1d9c2968787098e))) (q (q (w 0x4141a7882907d2 0x24423d84410766 0x1f8425e81e903da 0x1e041f5873f016e) (w 0xb643898319009e 0xec395887b0dbe 0xa1c14288808077 0x1a0405d82690b02)) (q (w 0x1c4c05b81f10332 0xf643b2409185b2 0x160c2d9843f00ca 0xddc2e585e501ea) (w 0xb64048805500d2 0x25612286808123 0x43634c883d01d2 0x1f843e482d90e26))))) (q (q (q (q (w 0xfac39f86f90e56 0xec26483470122 0xb6418c871303b6 0x7dc0fd865f0df2) (w 0x1f843e4807d03fa 0x13c3c083eb0e7e 0xd74395887b105e 0x1c421f403b8eb6)) (q (w 0x1a435085cb01c6 0x2dc02a80870112 0x160c0324071870e 0x23fc06585af0bca) (w 0x7c429a8765061e 0xcd4246877b00e2 0x20a43b383bb09e2 0xe1c3ad87810036))) (q (q (w 0x1f2408683470496 0xd74395887b105e 0x197c0fd81f70632 0xe1c1a381b303fa) (w 0x13c3c0875b0076 0x92c16f84c30e7e 0x2202032c7e107d6 0x1a042dc80bb0fb2)) (q (w 0xd040e4826305ce 0x6c41483bb067e 0x221414d88b7058e 0x19425e81e90ad6) (w 0xd1c0d981fd0cbe 0x1e0439f87c9016e 0x1d6c1ae882f009e 0x1b7c18c803b070e)))) (q (q (q (w 0x1f841f5824b05be 0x91200dc72b10f6 0x1a0409182690506 0xcd41a0802f016a) (w 0x19622080e3016e 0xd3c03288df0775 0x11041d981050b96 0x1cfc3f087c90e56)) (q (w 0x7a40f6804f07d6 0xb7c18c801b0992 0x20bc1f587e10496 0x11bc01d872b10f6) (w 0xee1a983648037 0xda43b280cb10e9 0xb640f687130f32 0xd4c264803b051e))) (q (q (w 0x1cac43d80b70036 0x1d9200dc7e10f92 0x2dc0c1889d10ea 0x1e4039875e80cb) (w 0x1f2416c871300ca 0xd4c00d846b0fc2 0x20642e540658df2 0x15ac4e380f50976)) (q (w 0x38c04a829b107a 0x1c4c00d846b10f6 0xfac39f86f905b2 0x7cc39587e10f92) (w 0x15ac25c844080e3 0x6c395887b0536 0x22140d288b680e7 0x110425f84b903e2)))))))) (q (q (q (q (q (q (q (w 0x25407486990256 0x11ac43d807100e6 0x1be416c87130036 0x1f843e483eb0e7e) (w 0x214a038c1f30e56 0xc244ca88e9094e 0x12e41ec83d30eca 0x2dc3b78441087e)) (q (w 0x1c4c43d88c708d6 0x6040f7805505b2 0x197c038806300d2 0x1943ad86f903fa) (w 0xfac39f804f0f02 0x6c39587e10f92 0x3d441e809480fb 0x60403e80e3010f))) (q (q (w 0x197c038806300d2 0xb64389801b03fa 0x1cfc02787810df2 0x1c63f087c907d6) (w 0x1be416c80870e25 0x1f843e483eb0e7e 0x2d4091407d81c6 0x221c314824d0b06)) (q (w 0x172c1b5843d09da 0x3dc1a784cb0972 0xa6c41e85690ad6 0x21ec071807d012a) (w 0xb64389801b08d6 0x1e04032875b0df2 0x1f241f5873f009e 0x1c439580b70fc2)))) (q (q (q (w 0x22dc0d2849080fb 0xdcc44284950616 0xdac1a384b909de 0x1a64095834f0882) (w 0x16f407488251096 0x1cc17480950b72 0xb64389807100fa 0x11ac032875b0df2)) (q (w 0x1cfc02787810036 0x2dc43d87c907d6 0x13b200dc72b0fc2 0xd4c470404f8f9a) (w 0x1961f7844110fa 0x1c60a2819f1219 0x1f92039c8e10775 0x1eca03ec82b038a))) (q (q (w 0x21e422842304e6 0x1ed429780b1102d 0xb3c1008719116e 0x16c3f9863b002e) (w 0xe3c276804f0c4e 0x10f43e283470e3a 0x1ca426c84cb03e6 0x1f244b8804f89a2)) (q (w 0x22c028408981e6 0x10fc1f8811b0232 0x6c2a984d90112 0x1172044c56b060a) (w 0x112c1f984d100e6 0x22447985690ad6 0x1c943ff4089860a 0x1a40d181f08117))))) (q (q (q (q (w 0x11b431d801700d3 0x23cc49a87c90ff2 0x38c3fd80f3097a 0x10f438e88b711c2) (w 0x14ac29783f3087e 0x134426c83ef0896 0x22c044856b0ad2 0x1c9a044c01b0aa6)) (q (w 0x1e6c185830f0f8e 0x1fe4479871d071e 0xd4c25c81c70bba 0xfb41e68065068e) (w 0x1c9421f84410786 0x25a032c4d10e52 0x11b41dd863b006a 0x13441828453009e))) (q (q (w 0x1c4422404f8e3a 0x22a445885dd1212 0xfd4207804f11e6 0xc1439283530876) (w 0x3cc3e487fb01c6 0x25ac422404f80ca 0x17743fc88f3029a 0xfb41e6845f038e)) (q (w 0x1f24027843d0786 0x3cc088810f0226 0x1fbc2b1806501c6 0x1592027c2bb0aae) (w 0x247c403406587de 0x10da038c3f50a2a 0x73439483bb011e 0x11b431d803500e2)))) (q (q (q (w 0x1f1438e83050e4a 0x1fe201ac14d08a6 0x114c01a840f126a 0xd621e83471212) (w 0x19401a88b911e5 0x44408781130f92 0xa6c07187fb01e6 0x11cc15d85570fde)) (q (w 0xd61828725009e 0x13c01a8065087d 0xd600d85530112 0xb6437f82451089) (w 0x13143e481d5009f 0x231c1a880e301e6 0x1fbc01a830909ae 0x155c044829b058a))) (q (q (w 0xd600d85530e4a 0x10340ea843b0989 0x91437f80d105b2 0x196071831f108a) (w 0x16c4485808d0715 0x130c18781e503da 0xb6423587270dfe 0xc0c4ca8017082a)) (q (w 0x22f4479814d0072 0x211201cc71d0f92 0xd4c01c830b0bb6 0x1942ee81d307be) (w 0x23cc3e480e30606 0x3d40878113117a 0xd409587fb01e6 0xaec2ab87ef0536)))))) (q (q (q (q (q (w 0x1bfa01cc01b0aa6 0x13c00b4065848a 0x154c2ab87ef0536 0xb64032404f8036) (w 0x8742c7812680cb 0x9a42dc88810b22 0x5142a9863f0176 0x2642c7843680e3)) (q (w 0x6e447983df0e52 0x25242078431085a 0x21140a280710dfe 0x1b2438d89950962) (w 0x1ed2044c3030aa6 0x211421186a30fea 0x224027408b9212 0x1fbc14d8035020e))) (q (q (w 0xd1c21f82bb0aae 0xe422083530e3a 0x1f2201cc01b0aa6 0xe601c804f8fc2) (w 0x21a044c0f30f39 0x11041a9871d071e 0x2243e4814d1212 0x21e0438908811b)) (q (w 0x1e6201cc0390ad5 0x1c7402a808f86a6 0x246274838f024a 0x196438c8273010e) (w 0x108c484811901c6 0x24204ac845028e 0x234139808701c6 0x21140a384231212)))) (q (q (q (w 0x21e18080890f92 0x1bfc31d826d006d 0x21c38c82cd02d2 0x1ca42118147012a) (w 0x145400d855309a2 0x92404487c91212 0x4ac01c85630a66 0x211401a83010606)) (q (w 0x2d42078322806f 0x14fc435871d0e3e 0x1ea44b488d50246 0x38c2dc85bb0b22) (w 0x7f408d827305d6 0x5b431d80510e32 0x23cc45e816b0272 0x2243e48845006e))) (q (q (w 0xc0448485330492 0x1ca401a83030256 0x145400d855309a2 0x1bfa01bc0390ac6) (w 0x252438e87c900b2 0x22f4458893302c6 0x14625883010e4a 0xac42be8217049d)) (q (w 0x154c09182450b26 0x1a436540878176 0x10fc22083d9097a 0x7dc00b808701c6) (w 0x70c38c81730fa6 0x41c2a6826304f6 0x1ca436487230aae 0x51c08f81b509a2))))) (q (q (q (q (w 0x2362a989490dfe 0x12e418785f10e4d 0x2462ee81d30442 0xe3c42284b1011a) (w 0x14b445b805111e6 0x158c01b83030256 0xe42688729006a 0x22fa046c01b0aa6)) (q (w 0x74c11084b9061e 0x25621683370bba 0x23cc258838f011a 0x4ac29688b700a2) (w 0x1ca42b180370606 0x154c01a803909a2 0x102a046c8450036 0x74c3cc87fb078a))) (q (q (w 0xc0c18083530882 0x4641ec80b2812f 0x7dc04380e3087e 0x98c13d87190fa6) (w 0x1c8c2ab81070a9a 0x1bfc0a381b50d92 0x22dc04885531292 0x1344394838f0256)) (q (w 0x23404a88450aa6 0x25c38e838f0962 0x22dc02888f30e4a 0xdc181812b0a5a) (w 0x134439480350ac6 0x211400d85530072 0x224051843e80a3 0xc0402887c901e6)))) (q (q (q (w 0x158c01a83030256 0xde01b852d0072 0x22c28c836108a1 0x1c6c391842301b2) (w 0xb9c2dd87a90aa6 0x21140a2890904e6 0x11740fe85e680a3 0x22f40b584290c76)) (q (w 0x16f4425805111e6 0x2334484827305ce 0x21140a28331020e 0x235403886fe80a3) (w 0x16e400b859105b2 0x514364871b05d2 0x192038c5530e3a 0x196364871b0b1e))) (q (q (w 0x12c420789490dfd 0x16e448483fd0c7e 0x164c2c8819f101a 0x10fc1e18065024e) (w 0x1a40c287fb0132 0x18ec03881f3002e 0xd4c25e871d1296 0x1442ee81d30416)) (q (w 0xa6c3f782bb028a 0xd41818557020e 0xe426887290996 0x47c01b801b0aa6) (w 0x13c01b8569108a 0xde134862c806b 0xe6280850507cd 0x13e065880f0749))))))) (q (q (q (q (q (q (w 0x1a14028c54f0d01 0x23b40b5884e80cb 0x21e1b3837e80e3 0x1dfa006c15d0019) (w 0xde2044c7270aa2 0x3041ff408b8726 0x5f2048c419011b 0x1429840958156)) (q (w 0x25e1d38460800b 0x1922051c9230d59 0x22cc33840b19126 0x1ea42dc82e70e82) (w 0x1cd2068c5930b22 0x366354867112d6 0x115a083c1ad03ad 0x105c22d410d882e))) (q (q (w 0x4461e6843e821f 0x44e4b385050999 0x13ea08ac30f11d1 0x1b944b44119895a) (w 0x11e40ef411b83fa 0x1b2438d8002829b 0xa1401f80150212 0x49c04d80e101be)) (q (w 0x17042c1858b05ce 0x51446783fd0be6 0x222c1bd4003817a 0x160c3fb8125002b) (w 0x26e1fd85f30bde 0x1a206fc305045d 0x51401b40698402 0x42623b84b4806f)))) (q (q (q (w 0x1ca0b4c2470311 0xe4c08d40738606 0x5ce0a487a68237 0x1ca0c1c42b03f1) (w 0x52408d4073860a 0xff4050853e8237 0x6264bd83fc8143 0x49a001c41d0005)) (q (w 0x21fc35241a38476 0x165c1d681cc8367 0x16c32541b588c2 0x1544390400f801e) (w 0x113c2e741b98ed6 0x11c22041c58ffa 0x23ea0e4c043008f 0x238c33c41db8832))) (q (q (w 0x2ec33a41df8282 0x19bc139872c83d3 0x7be33581d483db 0x1bfa0d9c1b30d79) (w 0x9ac3c141f9878e 0x1ec2100c7110e7a 0x7f4323420b84e6 0x7f43e942178d72)) (q (w 0x1a3c157872e843b 0x149c1f4422f9076 0x91e18783fa8477 0x232a124c26b1101) (w 0x534264424d9092 0x3ec367414d8982 0x1f743ac426781fa 0x1c3c06586b68507))))) (q (q (q (q (w 0x22dc13d82c68563 0x154c38942bb847e 0x64c45b43318dfe 0xb1a1a7c195031e) (w 0x221402481dd006a 0x135c46384c50ad6 0x1f221aec88906a2 0x204c00b811305ba)) (q (w 0x9a430285f90b66 0x1ca4422820d125a 0x22c40e685dd11e6 0x222438c835d078a) (w 0x6c2a9840f069e 0xd2089c9110662 0xf1201ac889138e 0x1240e984c509ae))) (q (q (w 0xd6421e844107da 0x15ac4eb84c483a7 0x44a1b0c35109ae 0x74c1b041138cb2) (w 0x1f7c184835d059e 0x2224089801103c6 0xb3c1b04113869e 0x1314463835d0092)) (q (w 0x74e1a8888909ae 0x222429681130f75 0x136415d854a86bb 0xc24239852b111e) (w 0x74c089834f1112 0x1b6c45b4361806a 0x1364420846b1112 0xd8425384b1116e)))) (q (q (q (w 0x9f21b0c35d1112 0xd84089856b057e 0x22241ae88b709b2 0xafe489871884fb) (w 0x87213ec91104f9 0xb740ea421d8732 0xecc2208049020a 0xd1c0d141d5897a)) (q (w 0x2ec0c280110766 0x1f2402a806300de 0x5c16e81f100d2 0x46444821d0c76) (w 0xe1c31d81fd0c45 0x44479845d076a 0x2dc2a986448023 0x7540084063806a))) (q (q (w 0xcc447b856b0996 0x98c1b081131292 0xc2442281c3037e 0xd40c582bb111e) (w 0x18c1a781d31112 0x153413e827b057e 0x15aa008c11306c2 0x134423989ad1156)) (q (w 0xd41ae80110342 0x46444834f03a6 0x112031c25f0e2d 0x1a602d801705ba) (w 0x8641db865510f1 0x187205bc4ab0606 0x3aa089c0890932 0x63428d84b3107e)))))) (q (q (q (q (q (w 0x6161a186e081d7 0x68634285510cdd 0x1c8a0d1c2db0089 0x2220dfc7750aa2) (w 0x74e23284690902 0x684106815d0c65 0x1cf41c7873283fb 0x1884216878c841b)) (q (w 0x4418587ad0932 0x8761ac89da8433 0x182213ec61b0e39 0x126431042bb871e) (w 0x2240cc88a1090a 0x12643c68620857f 0x148c2a343038616 0xd3e00884ab016e))) (q (q (w 0xd7623485f10299 0x6540c7819310f1 0x466101811886c3 0x7521b2c8bb0225) (w 0xe5c4da821b0a3a 0xc2421a839b0906 0xd4c3ef81e30882 0x596291816483ab)) (q (w 0x241c09c811d04b1 0x5c16e811d808a 0x9e413a824100c6 0x126424a85490a36) (w 0x59423284690226 0x110448e80e30786 0xc041828351086a 0x6440ea8523081e)))) (q (q (q (w 0x906008836107ee 0xc40db85850c2d 0x116c070830d0722 0x9e413181fd125a) (w 0x12540cd819d0a92 0x18442fc81d3090a 0x17cc2f788130b16 0x6fc29c80c10122)) (q (w 0x9f429181a1081e 0x75427284990112 0x22c40dc83f70322 0x59423283610482) (w 0xf0c1b240318022 0xc4031895304ea 0x148c207816508ca 0x6440ea824109ca))) (q (q (w 0xc61fb83610022 0x10d4184865b0f7d 0xd4c3ef81e303aa 0x136c0e58016833b) (w 0x6de1b088b106a2 0xb3c16e82c90239 0x2b405980e3002e 0x22c448e842f118e)) (q (w 0x2ce0188361081e 0x6dc059891100c5 0x441fb819d0932 0x3b40a640b386c2) (w 0xd4405984690c62 0xd8400888b1118e 0xb6411640b38062 0x1444018843f0156))))) (q (q (q (q (w 0x2cc21a83f307a2 0x2ce00b801107ee 0x3b632785510cc5 0xb7408ec2210089) (w 0x6e413e81a1071e 0x6741a182190862 0x2cc008836107ee 0x7fc43c414d802e)) (q (w 0x534304811909f6 0x2cc1a1833d002e 0xa8c46940318062 0xd8400880310c42) (w 0x2940c085128063 0xd64204843f0abe 0x2ce46983d7126a 0x18c02283210229))) (q (q (w 0x97409882ef00d2 0x26b437d854d01da 0x18841b084ab016e 0x2de00880310166) (w 0x153412e813101a9 0x10fc00880310166 0x6e42f188fe8233 0xcfc0e9845d0c26)) (q (w 0x2dc3048119092a 0x9f41a380b30c42 0xc0c04484b9087e 0x148c018835308d2) (w 0x4428885210612 0x68205bc36106a2 0xc405986210122 0x682048c1b90022)))) (q (q (q (w 0x24403182db023a 0xe3c47f85df101a 0x2cc310845d0372 0xc0c044827d068e) (w 0x246018801106a6 0x11409480bd0341 0xafc01780550266 0x17942ef85830c1e)) (q (w 0xe1c1a0833506e6 0xd1c05986210122 0xc0c21f80e304fa 0x1484184803106a6) (w 0x11941b083510022 0x144423483590302 0x5a048c0b70022 0x15340e1887903fe))) (q (q (w 0x24430484ab135a 0x144429085230612 0xc425c835106c2 0x7f40ed40918022) (w 0x9542a540b78342 0xc400880910a12 0x6e41a782ba8123 0xe1c034845d01da)) (q (w 0xd1c018837306f6 0x2da08cc35304fa 0x6e41a9827d068e 0x3b41a78608816f) (w 0x6e405b8391071e 0x4401880b30c42 0x11205bc35304fa 0x95c46a802f025a))))))))) (q (q (q (q (q (q (q (q (w 0xcd431c8139014e 0x2dc22e845f0682 0x188408c85e50b06 0x38c00880310166) (w 0x862017c1a1059a 0x2cc3108499094e 0xbc053c0110062 0x144c2d2830902fe)) (q (w 0x441b0809100f6 0x10fc1a9835906a2 0x117437880ec805f 0x176c36881b900b6) (w 0x18841b081a104b2 0x38c13e83470166 0x148407d80450102 0x11a418180ab0a22))) (q (q (w 0xd4c21f802f0ae2 0xb3403dc0110062 0x176c17886948123 0x68403d858305da) (w 0x24403181190bca 0x11a429083030612 0x3ec2b88511008a 0x38c01780810156)) (q (w 0x2cc3108361087e 0xd4c1a880110062 0x2f40d18062805f 0x177c40684010182) (w 0xc405986210232 0xf4418480a70786 0xd841a88011005e 0x18c4017c1a106a6)))) (q (q (q (w 0xd8400883d10612 0x9f40fe892c80f7 0x3b403d87a50fe2 0x74c4e486090faa) (w 0x17bc40986110bf2 0xf442ed83fb0612 0x110421e80e30786 0x6e420c802f06c2)) (q (w 0x4401880b30c42 0xb9203dc4950342 0x17bc0cb835f0fee 0xfec08988910f36) (w 0x9f41c7843d0786 0xcfc04486091196 0x1ec25384ab0672 0x106401784fd092a))) (q (q (w 0xc405986210372 0x1a7203dc1a10022 0x1e12044c68f0aa2 0x9f44968463069e) (w 0xe5a048c45b0062 0x7141c38091003e 0x2240a9844f08b6 0x204c07980fd0bf2)) (q (w 0xf0c2ed83fb008a 0x110421e83b301c6 0x2cc3108419005e 0xc2200fc0110062) (w 0x13d42a384d30a42 0x441c3838f0c12 0xcea048c03106c2 0xf0c04483fb02a6))))) (q (q (q (q (w 0x114220843d01e6 0x86a044c4190442 0x227c1d9893902fa 0xe1c048827d065e) (w 0x6e403d801f0112 0x4401880b30c42 0x100200fc1a1005e 0x1e4c04283fb01ba)) (q (w 0xb740b38587101a 0x22c02285e50bbe 0x3b413e80690c56 0x1bec37888030c12) (w 0x4e407183c307a2 0x117c220843d070e 0x18841b0801f08ba 0xbc00880310166))) (q (q (w 0x5941ae401f8342 0xd84126849908d2 0x4401880b30c42 0x5f2034c30b005e) (w 0x21b43188493035a 0x1eb4250821b088e 0x23ac022407b88d2 0xe7c02a80770636)) (q (w 0xe1421c8187070e 0x1ec18180051196 0x10f41d980e307a2 0xc2c01783610882) (w 0x7c03481b90832 0x4401880b30c42 0x1a2435840058342 0x233c06c85f30cce)))) (q (q (q (w 0x98407183c307fa 0x1784220843d0ba2 0x9dc16382890972 0xa6c423826304f6) (w 0x22c4207818d1042 0x135c0e383c50c42 0x165c008851f0c06 0xfb421e401f800a)) (q (w 0xbfc1a184b90612 0xf14458801f057a 0x135c28f8597038e 0x7e00880050c06) (w 0x8fc28d818501d5 0x165c268801f103e 0x1442386031042 0x1bbc15840058022))) (q (q (w 0x14341fe83fb099a 0x3e43f4401187f6 0x1bc41dc8072803f 0xbe476836f1152) (w 0xbc47683a906dd 0xc62a986a6805f 0x17aa007c00f0c81 0x80c3e840698c1e)) (q (w 0x1de06f88a880e7 0xdb203dc0a30e65 0x11a42b84085800e 0x19e40ab86708113) (w 0x54434a408b8cca 0x28e11c81cc8123 0x29e0f187df0611 0x1f6415807d0421)))))) (q (q (q (q (q (w 0x1b3a03ac075002d 0x1d4023c047121e 0x2dc03a8266816f 0x103c4c588ea80eb) (w 0x23aa05bc8cb070e 0x1cd44bf80e30952 0x1cdc1c380b70f1a 0x1ce402a824d1196)) (q (w 0x2de01380750d52 0x19c206cc3d707b5 0x1aa402a84a907f2 0x364360873500ea) (w 0x2dc01280270d16 0x3ae1e1890081bb 0x1cd435480550136 0x154075409b81b2))) (q (q (w 0x1ccc06c86c10d52 0x9c3458075016e 0x15448040eb804a 0x220c35440f98d52) (w 0x177c03487408227 0xd1c0cb837b000a 0x38c14c84410c16 0x1ce437d873d0226)) (q (w 0x1cec00986cd0e62 0xf4438c87350d52 0x13c38082d301f2 0x1cdc04d840f01d6) (w 0x2dc39986c101ba 0x1d435484fd00aa 0x9c34580d90e6a 0x540944013804a)))) (q (q (q (w 0x17cc2f785830fee 0x117c207882707fe 0x1ce412687330d82 0x4e434587350d52) (w 0x1d406c80130ba2 0x4e02a8025004e 0x10fc02180f50d9d 0x271c36740158026)) (q (w 0x56009801507ba 0xeca012c013008d 0x1b0412c86d1068e 0xfdc35480550e66) (w 0xf743e286cf08fa 0x9407180430d9e 0x5603a8013002a 0x208c32b84d90c65))) (q (q (w 0x8ac0f581a50e32 0x144c2d0807f047a 0xf74044888d11b6 0x1cec23488730d9e) (w 0x1d400983f7002a 0x1b3c04484f2802b 0x1cd4009846910e6 0x1f142ec4025802a)) (q (w 0x4c02186cf014a 0x9400a873507ae 0x4e00a873509e6 0x17ec3d781bd0acd) (w 0x24dc41b8650802b 0xc943f38308804b 0xf5c2ac843c804f 0x51435e40478a8a))))) (q (q (q (q (w 0x7044a1404f8d06 0x3c4030813680d3 0x242ea85fa80c3 0x1d605d86828013) (w 0xba030c16100c1 0x13c3a0402f82d6 0x6e16a801a809f 0x38203fc417089d)) (q (w 0x105c1ff40838106 0x13fc245409b861e 0x6c37c407d80fa 0x23620e808c8037) (w 0xd2a01fc03f013d 0x174c18a80190002 0x25742ba849f0b3e 0x1164359841f089a))) (q (q (w 0x209442587f308b6 0xe3c2dc85bd0b7e 0x662f483ca8003 0x27e16682d90dcd) (w 0x247205bc1430689 0x19ec45483950806 0x19ec33a88030cea 0x10a419640d9884a)) (q (w 0x36606c83710cf6 0x36433d842700c9 0x19621584250852 0x19c206cc4691391) (w 0x7cc16982f31276 0x18dc2e086fd0272 0x109c34285170a76 0x103c11b80d90036)))) (q (q (q (w 0x125421586830852 0x22a426984f901be 0x19433d842510be 0x24c20189b081b3) (w 0x10ac33d855700a2 0x36403284250852 0x1440c1868480a3 0x196059801a80a3)) (q (w 0x36629e82e309dd 0x249c42280510165 0x11a44e484e480a3 0x37e345801a81bb) (w 0x25fa030c0d700c1 0x764170808b01e6 0xcc27340d78cf2 0x68409584d1087e))) (q (q (w 0x76407982dd006a 0x19f408b868a8067 0x19c185830f026e 0xd1c1e186690f36) (w 0x178421f81cf0102 0x19fc0068035000a 0x18407982d70066 0xb8404582db0cee)) (q (w 0x4e40af867903b2 0x19a2006c0d70cea 0x10fc09b83d900ce 0x3cc00689c7019a) (w 0xb840af81d90116 0x682006c6790272 0x170c25c899d0596 0x211416582cd0102))))))) (q (q (q (q (q (q (w 0x234c42240338596 0x22e2d6801a80c3 0xce165803300c1 0x77a030c0270165) (w 0x19c416886670066 0x16c3ae4033801a 0x6d422f40b38cc2 0x35e05d8050819b)) (q (w 0x81a070c2c10f85 0x5b400f40d781ae 0x216042801a803f 0x191a006c00d0ce1) (w 0x52433340eb8c86 0x1cf2075c0eb02b2 0x14a446d40f18a16 0x208c00d40f99362))) (q (q (w 0x4661eb801a8227 0x6a08ec5270035 0x144400d41298a1e 0x4b6234801a8257) (w 0x6a098c5070035 0xf3c00d41338a4a 0x54e1e8801a829b 0x11aa0abc3dd0035)) (q (w 0x232400d415989fa 0x586312801a82bf 0x6a0b2c4fd1329 0x96c00d41679352) (w 0x61627e842682ff 0x6a049c0930035 0x20400d4197864a 0x6762e1801a8103)))) (q (q (q (w 0x6a0d1c5ed0035 0x110c00d41a5852a 0x6d6303801a835b 0x122a0dbc2b70035) (w 0x89c00d41bd89fa 0x7062d2801a837f 0x6a026c04d0035 0x151400d41c389e6)) (q (w 0x71e10d801a838b 0x22220e5c8db0035 0xcb400d41cf89fa 0x75627e886083a7) (w 0x6a0ecc4fd11e5 0x13f417c41db8452 0x7ae27e823883c7 0x6a0fec9190035))) (q (q (w 0x15c400d4207912a 0x866469801a8423 0x6a10dc6c30035 0x1ddc00d42218526) (w 0x8a6423801a844f 0xcc2115c23b0035 0x13f401a423989fa 0x87610e801a806b)) (q (w 0x6a11dc7070035 0x9c00d40898112 0x4e009801a804f 0x6a03ec4fd00f9) (w 0x11c00d423d918a 0x8fe1ea801a808f 0x6a051c4fd0145 0x18400d40dd81ba))))) (q (q (q (q (w 0x6e07c801a80c3 0x1fa207cc9270471 0xeea0b1c16301e6 0xc240328425039a) (w 0x71610c81c506ce 0x9060a3815d0711 0x1a340a8813b0711 0x58c384413b8cda)) (q (w 0x1c34168870102ba 0x1c02126c13b0cda 0x51c0a2870901c2 0x19b409d824d0d4a) (w 0x1a92070c1390e1a 0x19b4380814502c6 0x18a126c13b0e1a 0x384386824d003e))) (q (q (w 0x904336401f8276 0x1f3a00fc01f0e12 0x1c3441486f107da 0xb9c3d586ec81c3) (w 0xb040cb870102e2 0x384031823b0536 0x7c1dc86f10e22 0x3e40178071025e)) (q (w 0x5ac230870d1052 0x117c45e843280e3 0x3860b682c10ad2 0x17841e180030d49) (w 0x1c040b883530f8a 0x31c336871501c2 0x2022070c6f300c6 0x1f3c30c83cd069a)))) (q (q (q (w 0x8e40c18064825f 0x384386812f00c6 0x7c1fc86a481c3 0xc5c371412f818e) (w 0x2474013413b80b6 0x240c18783c30e1e 0x103c38680c7025e 0x862097c6a501f2)) (q (w 0x1c3409788a906a2 0x1c1438a866d01f2 0x1c4326870d02c6 0x1c4326813b01c2) (w 0x58a097c0e10e0a 0x14070413b8e1a 0x9840cf834481c3 0x1c5400f83f70cda))) (q (q (w 0x384038864d0e0a 0xeac380813b0d4a 0x1c34002825f0e2e 0x4bc0e2845c80e3) (w 0x97c38b80f901c2 0x1c4063870d000a 0x7841834071927a 0x44c26f856b01c3)) (q (w 0x8a426f856b03ba 0x4be15c800481f3 0x3e409780e10379 0x33416e886481c3) (w 0x5c4068413b8272 0x36c02a80c7074a 0x4ec16e81f1080e 0xb1414d81d50496)))))) (q (q (q (q (q (w 0x130c24484870146 0xfbc28a84f703ba 0x21f44d681eb0612 0x7840c980e109be) (w 0x5c07c812f037a 0x36e4d589a681a3 0x9ac29e87ab05cd 0x77c0a086b081c3)) (q (w 0x4be19b85c481f3 0x1cda048c15d0121 0x3600680910946 0x2460ce82110385) (w 0x2440458221036d 0xe3c25a87108277 0x1c241e288fb070e 0x1c140e983510972))) (q (q (w 0x22b4185831f0652 0x464386801f081a 0x103c10c83470276 0x734031413b836a) (w 0xd44382892d0e22 0x103c10c870d06a6 0x9bc0388709036a 0x48c2c885f9000e)) (q (w 0x7c49e80cf0d4a 0x10fc071813b016a 0xfcc4a040078232 0x103411e812b066e) (w 0x1c36380a50156 0x1c3410c843f0096 0x36c18440078232 0x4b44e484d102c2)))) (q (q (q (w 0x12e00382b4803f 0x22095c51707cd 0x7fc11981a90486 0x9ac17340098406) (w 0x3ec07e86ca8277 0x8bc152874282bb 0x5b61c384ea82c7 0x11e423a82910985)) (q (w 0x165c2d48361044e 0x5c60c98195031e 0x58e0b1822f0e31 0x3520c7c3a307f9) (w 0x72443740d59222 0x5f40c084c88327 0x21bc1a980230326 0x8e06a84050152))) (q (q (w 0x8a054c2d50e35 0x101446040d585b6 0xe12015c0d50056 0x8c1a9802b026a) (w 0xae0b8802e8047 0x1fa2017c1710611 0x5c440140d582e2 0x64e0b888a8826b)) (q (w 0x217a0cac171115d 0x5c411b419782e2 0x6160b88184833b 0x1b2049c1710125) (w 0x5c40d1406d82e2 0x6a60b886f08347 0x10e20dbc1710df5 0x5c41d741bd82e2))))) (q (q (q (q (w 0x7360b882068393 0xe7a0e9c1710761 0x5c41e441d582e2 0x1de0b8807683bb) (w 0x2022013c171004d 0x5c405341df82e2 0x28e0b880a2814f 0x6a030c17100c1)) (q (w 0x5c406e401b82e2 0x7160b881c481bb 0x7a0f0c1710755 0x5c4004401f82e2) (w 0x1e8c37a882a8013 0x116c35f83870f82 0x230a03fc41700fe 0xc8a0b8c7470196))) (q (q (w 0x1aaa011c9310046 0x30433941f185ae 0x243414089668183 0x1cc433982690c7e) (w 0x81e0a3867283ff 0x17cc2c188ef0151 0x20a108c0cb01de 0x117401b8269081e)) (q (w 0xdd41c382cf0e62 0x164c2ca85890fee 0x194c02d8143016e 0xbd433980d71066) (w 0x3a42b0403785ee 0x16c09e82d50e36 0x1d1c07181108107 0x19cc1578211048a)))) (q (q (q (w 0x5bc01e87530e62 0xf0427d882b0272 0x194c1dc820508c2 0xde01b86930106) (w 0x20e15082450ce5 0x1c6c07482cf0e62 0x1c6a05bc69305aa 0xef209ec2d50aa2)) (q (w 0x79c0048087025e 0x1ebc14b820503ca 0xa6c49f400989a2 0x206c07040878276) (w 0x13dc49f84950536 0xd408940e189a2 0x243a880e103ca 0x1d4c26882cf0e62))) (q (q (w 0xdc1b882d5027a 0xdc3a48207016e 0x160c2d981fe8013 0x32c07785f30b82) (w 0x9a011c0230e8e 0xd400ec12d003a 0x243a2827f0046 0x3a404140098152)) (q (w 0x2434982d50e36 0x182004c2cf0e62 0x1ba2011c12d1392 0xde0f880098012) (w 0x59c0df89c9005d 0x57a030c037025a 0x694017822d0156 0x139c0c880d11392)))))))) (q (q (q (q (q (q (w 0x4b412580db002a 0x2435582dd006e 0x86c1be8842802b 0x71c25284af0656) (w 0x17dc0f7806d0362 0x134c268812d034a 0x54c01e406d89aa 0x1b40c6801b0b8e)) (q (w 0x1344269802702fe 0x1aac12582dd002a 0x18401b812d0012 0xb5c38d40158aa6) (w 0x2600486ab002a 0x48a00ac1190f89 0x6f200dc0cb1316 0x1d2201bc397047e))) (q (q (w 0x1bc329814b012e 0x160c00d8139006e 0x1aac06588c30be6 0x1d4a00dc74705ba) (w 0xb543f2871b0aa2 0xdcc2408387092a 0x230c2f787f70c22 0x1d2c17d82f705ea)) (q (w 0x4f43a940378012 0x30401b40618dd6 0x6e3a3801b0e8a 0x8140cb81bd008d) (w 0x18426881610fca 0xb5438d85510ea6 0x18624a80378036 0x18bc2a080050ea1)))) (q (q (q (w 0x1204112860d081e 0x18408c8015006e 0xbec17a801b05aa 0x2a42a980090e96) (w 0x6e2a9871a8013 0x19ca004c0090dd1 0x19ca01bc73104d2 0xda030c75104da)) (q (w 0x18201bc0090596 0x260048037000a 0x1d1c17a808d0ce5 0x18616a86e8806f) (w 0x1d442f5882d006d 0x1d3417d82f5000a 0xb74374406d8012 0x1d4416a800480df))) (q (q (w 0x5c42f786110bd6 0xbd400a806f0d56 0x1d343a586e905f6 0x18400d406f8012) (w 0x192030c06f0037 0x1d24037c91d0326 0x184c08c85e30f2a 0x143a885eb00da)) (q (w 0xbdc17a871b0aa6 0x243a6874b05f6 0x1ba416a80610e8a 0xdcc107874880c3) (w 0x1b617b82f50f2a 0x20e04481571119 0x1b43a286b50b6e 0xdc01385ef0fee))))) (q (q (q (q (w 0x1d4c0488319105e 0x1c6c00285510ea2 0x1d34125812d05aa 0x18400d86e90012) (w 0x4b416a80908013 0x2416c87028037 0x7406e40098dd2 0x5ec1ab81ac803b)) (q (w 0x62c26384b7005a 0x62016c12d09c6 0x74c27c40198af2 0x1861f9856c806f) (w 0x10fa036c927039d 0xecc082408d87b2 0xf340d440978882 0x2c0c1845d04de))) (q (q (w 0x19440a186a88017 0x64a054c0eb0ce2 0x46403740ab91ae 0x86c3eb812880df) (w 0x9441098199025a 0x2de2be87a9049e 0x30601780270639 0x36e19481190819)) (q (w 0x9c060814d0811 0x70c04a808a8183 0x36c0608601009a 0x216436a404d825a) (w 0x8e204ac17502f2 0xca406f40c185b2 0x23d2014c0db0052 0x1f1404240db8202)))) (q (q (q (w 0x37605680a5010b 0xa0c02e805f0031 0x164c40687c50eb2 0x3743b180cb129a) (w 0x2b407186d70132 0x244438880fb0d72 0x1d6200cc00901b6 0x1d8a06ec7c5022a)) (q (w 0x29400c80dd010a 0x1de407d86b9015a 0x1a5c06d89110e22 0x23d404480f501f6) (w 0x23d40ab843f0202 0xe7435c4019924e 0x2960048576810b 0x15ba056c0090b99))) (q (q (w 0x2404e40db8012 0x30e00480c2813b 0x112206ec00906c5 0x2442a40eb8012) (w 0x2e600480b881df 0x2532000c0090001 0x862004c0cb101e 0xd5401d85c902b2)) (q (w 0x3e201dc5a30086 0x3d62d180fd01ee 0x3dc07a83a910d1 0x168c021838101fa) (w 0x3f401840f586aa 0x1240e385a30206 0x3de1aa85a30076 0xd5401d8049038d)))))) (q (q (q (q (q (w 0xf0c3e240498b46 0xe1418580e30012 0x227406380f701ea 0x168c02183551222) (w 0x40c02482390076 0x229a01dc9110b46 0xec0c0803b099e 0x9ac28140438766)) (q (w 0x216042873c8093 0x3d63b083530085 0x13aa07bc12d0381 0x74440a41018c3e) (w 0x8d419981ba8207 0x17e417482eb125a 0x2ec47e41138b72 0x37448240bb84da))) (q (q (w 0x3760fd81f7093a 0x4a60a082cb0069 0xb2c10c84b90121 0x4a616681290ad6) (w 0x51c09482cb0089 0xacc16080448253 0xb440a381410252 0x4be13f80348253)) (q (w 0xce22981290065 0xb0410c89150121 0xb3413f812f0372 0x4a416587208253) (w 0x117a019c02b0066 0xcc07c81390156 0x1b410c403385a2 0x11840c9836703c2)))) (q (q (q (w 0xcc434831b08be 0x117a019c13905a2 0x56c09c806d0306 0x1182036c0670066) (w 0x53c34840ab8392 0x14407981550ca2 0x1b409b803302b6 0x3207cc139019e)) (q (w 0x3e4055c0ab01e6 0xcc09c806d026e 0x2ac09b406d819e 0x33c019813900ce) (w 0xefc1b3821880cf 0x33c0e6819d0fb6 0x4e4019815b00da 0x19c0ad846100ce))) (q (q (w 0x2a2033c0330272 0xcc2e882590056 0x232033c0670057 0x544028406d81f6) (w 0x3f407982670b9e 0x1b40338033087e 0x19c2a9815c80a3 0x4e406a80510232)) (q (w 0x19e452802e80a3 0x1b6347813f0d4d 0x70a028c0510055 0x14400680f3006a) (w 0x219a006c0330056 0xce01a855300da 0x3600682d70055 0xfa015c29f05d1))))) (q (q (q (q (w 0x235409382850216 0xc4431b83e50b06 0x72c28a853f00d2 0x2f413980030786) (w 0x14605b85fc807f 0x18142fc85b31001 0x203402483fc80d3 0x432024c7a90afa)) (q (w 0xb0c3de406d8bfa 0x81401b408d823a 0x33e065804a8157 0xd12056c41f0159) (w 0x3ce2dc864f0b22 0x2d4065804d0c41 0x1d74043870481f3 0xa7c0bb40fb8e66))) (q (q (w 0x36c05281f504e2 0xe3c08984ee814b 0x4360d4846081fb 0x7ac4858863005d) (w 0x1f427081648227 0xa2a03ec1cf09a2 0x1f403980d10f46 0x154c48886ff039e)) (q (w 0x8243e8828a80e7 0x73c03ec0d10f46 0x154c03989110dfe 0x43f9810e80e7) (w 0x253a000c38f0b7e 0x30c06d860500be 0x42c07380e50ee6 0x1ee421080ea80bf)))) (q (q (w 0x108405640db81fe 0x17435088eb0692 0x15cc02f80db0186 0xaac15381fb0626) (w 0x1a3c000813b05d6 0x244437f81f9006a 0x1cb436487230aae 0x1ca438e8721071e)) (w 0xc1cf00e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,337598493987719085750959507885937895145503),(1,460550267830307604527801688089),(2,2039994),(3,118209714733110),(4,26297162157928485549760538),(5,626465669888693450087720951947),(6,1761313),(7,62266321312731443424788495),(8,846820507706706249576388157522),(9,105562713768000),(10,14430101618),(11,174),(12,16107331696),(13,1040449723637817458),(14,1085494518353674354),(15,139104396042354),(16,127004197142558),(17,132506655055986),(18,105562780213279),(19,127008157302898),(20,127008022519922),(21,11806208973588706730016),(22,2810231495004491463405781011349945597398499442),(23,14228750536),(24,102265185525790),(25,864793393640661025),(26,12483534963),(27,1085497266796888209),(28,4464630027627306311705),(29,1695883),(30,1085497817962438868),(31,21102927863739759401036717481988882649444933427225),(32,1040445326933483655),(33,13893189766),(34,138550948642846),(35,8265109733854554488946),(36,1042382087327481035551121268758),(37,819717807968346135),(38,127008022642802),(39,1116998271308333089),(40,106696226521751309313826838),(41,1139543211306008777),(44,4564002723181297032928555589623839),(48,1139540462661181628),(49,138550948839478),(50,14497276018),(51,968390482211733654),(52,106689880549023540245159958),(53,932325396946477086),(54,15495810010803423862816),(55,15101255794),(56,123707273224246),(58,1116958681976791063),(59,1085495068646383831),(61,927847086958428193),(62,76473450461702601539272759),(63,58489581627449515658326957772192858141),(64,10537295986),(65,127007485747314),(66,1080969474289303585),(67,96723400707105666021908512),(68,127003996086386),(69,124259243802738),(70,1139543209023873138),(71,13893181582),(72,1017931725769457778),(73,9150666051477522923634),(74,1612415116274950179),(75,909829389914701962),(77,103367622153040725921095702),(78,56831271426894235268499945912483307554),(79,1499200),(80,511841506800300719987525046715560516452374),(81,1139547061341593715),(82,435581536260639390488881671462789463490566),(83,14564319436),(84,105563720646689),(85,1085497266796880017),(87,1116994968142667834),(88,123158187483167),(89,9150512881256066441231),(91,127247965455200005283831830),(92,18943588268311194510422012576793886743),(93,36572035410388216220696601),(95,139104395567261),(96,102266326376502),(99,14362787926),(102,139104395993248),(103,819717810182938647),(104,139104395567159),(105,972895731106365598),(106,15100805274),(107,123698749366295),(108,7627097171416228316218063256559649),(110,33618551961546497335737333498226522429609283690545),(111,127006881923186),(112,76473450213968882537259040),(118,138550948528144),(119,8376917447770183825685918350172194),(120,886437612163876186140134916160),(121,794813725584844326228759666710),(122,1704143),(123,8523341620242357043314),(124,8523233494260357783575),(125,6490997545790706012679844773085216),(126,4594454426482128090202614164124268826668056608),(127,29319845686869884500394006),(128,1855545176132223056),(129,15839125643),(131,1040455772226838663),(132,9150670557827942711496),(134,123709286514833),(135,12987052816778589241376),(136,14430150810),(137,9335169526507584569459),(138,31133049944360135990435854),(139,116009685147786),(140,14430134386),(141,34156139256653302219358225),(149,37783396492984790827851801),(150,15504007282),(152,134705409843314),(153,139104664330354),(154,123709286916303),(157,11806461178467179749408),(169,14295916658),(172,15436898419),(175,14295449714),(176,139104060350578),(177,1135012671697158205),(180,7969952810479152873606),(182,1657439569421631592),(185,34155069282441684479819793),(190,94018043199622),(193,139103322185943),(194,1139547059395297395),(195,1135039057291722886),(196,5131749237812957813606754799583254),(199,240186967199498103152007438358),(201,123709622509772),(202,8302007728900538982550),(203,132506252378321),(207,86749762154834328348262425),(208,16912957464),(209,112163609067634),(211,69823804974949733793865862),(212,123709286916241),(213,1117024664621293736),(217,9150449851754554531870),(218,118761685311602),(219,132506252411092),(225,14429667442),(226,1139528917252161650),(227,127007150391410),(231,16912957555),(233,132505379938449),(234,116562259992721),(235,127008761258150),(236,123157785501792),(237,124257096065138),(238,139104395862223),(239,123709555376335),(241,76473708761177622731669619),(244,927784407883046935),(246,1116994966531817529),(252,9150449853955188408377),(254,9150670508343744839794),(256,9150666030035837517881),(261,299615645461932312132623532057),(262,8855365002463449587776),(267,8855148803290908991518),(268,14430060658),(270,118208037216370),(271,2312442300355490579888528234397714),(273,1080981022584717456),(277,139100368904306),(284,102266796138550),(286,118761685434482),(287,14295883890),(291,12618036865563303231567),(292,36572404390318332344270870),(297,1396207697397170198),(300,105563720744993),(326,113813211979918),(327,1017924578943811722),(382,19647258430245742634549270),(387,9335169526511208628397),(390,3579060206902842753046),(393,123616834470152191827386402),(396,15168037003),(400,1008911880251637793),(429,8855364996965891448886),(454,1085497266528444587),(459,13960339598),(521,837756402579759239),(525,837701420219359255),(546,123708950970513),(549,16443416783),(563,15838961803),(568,12322861933837510909966),(589,1851531),(611,9150666051479267508390),(627,1062973769357050028),(667,279805883864684250897179738129),(673,127007485706375),(682,224308694499386),(685,37783396393906147640672288),(687,98416425255046),(704,16926990787607296603275286),(705,3547423),(710,26296202859679909463449626),(712,3383583),(717,14499591230488700059682),(718,26296534923593984359268377),(729,3547447),(730,13872496542763753201720),(736,3547457),(744,123158188507169),(747,1116972981198831736),(767,16980541645),(772,138554572750960),(774,3383655),(775,3449191),(784,14362820694),(793,138551350526011),(811,864790096045736000),(812,193),(814,136352327213111),(858,1040455772629491847),(864,8486466157489234174016),(871,864771402066083904),(890,8892141388779454971934),(939,14362001441),(967,10551929468962868559903),(968,8892141388778314014750),(971,34155733468823776454246414),(976,16174915754),(977,16980517045),(980,3449209),(988,29319698112917294823981078),(991,1035951623716331725),(994,1720527),(1008,159),(1009,151046518514938761147261861910),(1010,139104396050640),(1013,139104396001482),(1014,19647258394216945615552526),(1017,3514721),(1026,8301989711202151415872),(1029,9335065930524431892640),(1030,3449175),(1032,26599578080260235488083990),(1033,3383639),(1038,9150593972441799458873),(1042,3383631),(1044,123709554925713),(1045,139104395854000),(1047,16980394189),(1048,132506251952273),(1052,124258706997422),(1061,3481969),(1062,123709018054801),(1064,9150404801458388541468),(1067,113643491624268673533354039),(1069,9150512907648506642489),(1070,26297162157915291007500302),(1075,105565599457344),(1077,931005871798895159290219675704),(1078,15167873163),(1079,13893157006),(1080,72846488503903778604712080),(1086,16980541681),(1088,19647258430258388293386262),(1101,138555109081147),(1105,972895731106144403),(1106,118211594494102),(1109,7084401006900703273116),(1114,8560329705974331482318),(1118,15101141152),(1123,1679514),(1125,13960339654),(1128,9150593984536695742522),(1132,127007620407462),(1134,217903743965704379781087436817),(1138,7747992842361058353166),(1139,29319698144468883111936022),(1144,126456320385126),(1146,131953878524016),(1148,136351925076083),(1150,16926990841650492131721238),(1157,139104395796656),(1160,183),(1163,711654509541597217),(1165,9335137993064728445102),(1166,1720525),(1168,1139544856949137563),(1171,187),(1172,679963),(1173,1134975279509528599),(1174,12987016787981637378080),(1175,8855364983771751915550),(1183,16980517052),(1186,8782716688776668839248514517295126),(1190,10551929453568162258970),(1207,34156139369251542462447686),(1215,1695898),(1223,13892698183),(1251,1286283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x202ec61f01f9 0x2dc03640018aa6 0x1bfc0fc80cf0ab6 0x1884468872f1222) (w 0x1cb40008023003e 0x144087405f8e42 0x1bfc0fc862101f2 0xe3c00b82d90036)) (q (w 0x1cb4390805f0e52 0xa144a6401b8002 0x1462dd85930276 0x18c02fc26b016e) (w 0x188448880cf1136 0x6c000801f0046 0x41c04085d68047 0x38c07481a30d36))) (q (q (w 0x16e4015805c80db 0x85413288808057 0x7ec30a859b053a 0x212c01580dd03ee) (w 0x3fc2ca85910822 0xc64036894d0f72 0xe3c2ab882f002e 0x1b7438a87831136)) (q (w 0xc34096847d0ee2 0x3dc1e181888057 0x188420b80190402 0x1ee200cc12d0122) (w 0x641c7818f1252 0x244310802b082e 0x1a44964019825a 0x64031860904d6)))) (q (q (q (w 0x1884067802b082e 0x4b401189110122 0x188200cc01b0002 0x24407c80b700a2) (w 0x1da44888709103a 0x4096801b0032 0x157c43681c28033 0x4b402680290116)) (q (w 0x105c01f86748037 0x1d543ae801b0c42 0x3d2000c0010032 0x32c024401983ba) (w 0xa601a80968047 0x401d8353023e 0x1ad4041817c8057 0xac09681c71072))) (q (q (w 0x600083530076 0x7c319402b90ce 0x438c802b003f 0x126000809e807f) (w 0xa1c2d9825301bd 0x239c3dc86050616 0x3e43108417021e 0x4b402487010122)) (q (w 0x1c6401f820d0056 0xfe00087370e82 0x110402080890d9d 0xec015812d1072) (w 0x6000803f06a6 0x64c01e838d0f41 0xae0db819700ee 0xac21283cd01a5))))) (q (q (q (q (w 0x164c3c7402b85be 0x2bc33780230256 0x1f407940238e5e 0x1bfc0658023010e) (w 0xac47c86210e3a 0x154c000811f1222 0xd6408b88d88047 0x110421f8195030a)) (q (w 0xae0c1845d0222 0x2c265811b0c9d 0x2e071811f08ce 0x25c082843b1145) (w 0x117c02c802b0016 0x1bfc0e7811f0306 0x8c000871d0e52 0x2ea005c5531222))) (q (q (w 0x19bc0c480391252 0x7e40e780cb015e 0x2c31085530dfe 0x104a005c91111f2) (w 0x68c1df81a71052 0x117445a833f0356 0x6c096882f004e 0xb40c584e68047)) (q (w 0x6bc06f81d7098e 0x6c147818706a2 0x6e16c812d03b6 0x3da015c0230936) (w 0xb60af81530112 0x4b4048801d036d 0xcfc45a401d805a 0x20bc013802f08ba)))) (q (q (q (w 0x2dc2dd4027825a 0x21340b140398276 0x5cc32781a90072 0x1cb439486ff03f2) (w 0x9ac01c403d8e3a 0xe644d816300c6 0x226c01c805f00e1 0xb400e8027007a)) (q (w 0x4b40488621019e 0x2e000800b1222 0x110404b844b1241 0xec1a9845f03be) (w 0xe9c01a8092803b 0x10c04b83a1064e 0x2c1a9803b01ea 0x219c005c11f0002))) (q (q (w 0xac00f87188073 0x4b4005811f0002 0x9c319401f8072 0x7c048802b805a) (w 0x1c640008039025a 0x219c0a9401f8016 0xd4c21e80f5026a 0x6000800b003e)) (q (w 0x92005c11f0ba2 0xca00fc1391062 0x6a012c001023e 0x524076401b8046) (w 0x6c006802d004e 0x2c12c89c7003e 0x434012811f0002 0x271c09c801b005a)))))) (q (q (q (q (q (w 0x40058259003e 0x4d2011c025023e 0x8c3e280f502a6 0xaa011c00b004a) (w 0x271c00687190036 0x9640058025003e 0x150c08f80010046 0x9400980810d9e)) (q (w 0x40118259138e 0x70c3104001823e 0x4e422280a88017 0x56406081e28037) (w 0x5a416340238002 0x24fc43881d30826 0x28c268882b0226 0x193c02d8470804b))) (q (q (w 0x209401a8025040a 0x1cb439080870b72 0x344417811f0e3a 0xd1c0f181030046) (w 0x40ac84d10982 0xd4c3f540238aa6 0x8e011800102b2 0x1c741c7820b0cdd)) (q (w 0x8c47c87290e4e 0xd4c01440238002 0x154c08f80230076 0x5b2011c1cf03b2) (w 0x29c00e40258996 0x22ac18382c6803b 0x2512013c7a3127e 0x8e404b80d7097a)))) (q (q (q (w 0x18dc00b82d90632 0x154c0ac81ed10d6 0x14542b5811f006a 0xa614d81cf0ad2) (w 0x103c2b2802508b9 0x212c2da85410a2a 0xb9c2dd85bd0f52 0xa40f68025892e)) (q (w 0x23c40e7802711ea 0x447c8553006a 0x80c32b40238046 0x8e01188668053) (w 0x1a015c16b0219 0x38c0e1402d810e 0x1e5c09088e6806b 0x19ba01cc417071e))) (q (q (w 0x7e421f83c30006 0x1cb401a86211222 0x68a001c0e30046 0x246a01ac8c71216) (w 0x134443e856b0262 0x2204065800a8077 0xf6428868d0017 0x80c102800f0fd9)) (q (w 0xd401d80cf03e6 0x70c05f862106a6 0x47c21f822b0882 0x18c135800a801f) (w 0x1674341400b8f16 0xd6c087403f8e2a 0x204c2e085f90276 0xd4c20b80110be6))))) (q (q (q (q (w 0x92403887088023 0x188401f8011019e 0x3c22081c30786 0x244401e800b087e) (w 0xc0748287050a 0x8c000811f01c6 0x3e19c81088017 0x1f92008c0570149)) (q (w 0x382007c4d1001e 0x1f8c17e403d840a 0x13440298108807f 0x1041c388e48083) (w 0x12e403080668093 0x4ec21e829b06a2 0x4640038091047a 0x12608c8048809b))) (q (q (w 0x8c02481150c41 0x244438a80010efa 0x2cc05580168093 0x8c26881610092) (w 0x1c4013404986e2 0x33c387809b0e12 0x18842c9880d010e 0x8c2c885b9005a)) (q (w 0x11c020402d8002 0xf408c806f008f 0x4067804b0c42 0x48c00b83710046) (w 0x24440058049005a 0x77400788ca805b 0x712007c00101f6 0x10608c80410032)))) (q (q (q (w 0x10602080cf0c41 0x3c2dc85910246 0x2c0118001005a 0x103c032400f9222) (w 0x1d4091402d925a 0x1da401686050b06 0x1ca2024c06f0f06 0x2d401f8721005a)) (q (w 0x1bc2dc85f9009a 0xba025c00704d6 0x10f41a884b902c2 0x164409180b5114a) (w 0x1c04880490096 0x197401f40498232 0x2c488872d0e2a 0x155411883128097))) (q (q (w 0x163417587230e52 0x19b4135813b007e 0x16e404a804b033e 0x48c2c985910c1e) (w 0x40248621019e 0x3c01189110016 0x1e44c7885c801f 0xf0c1a98043002e)) (q (w 0x1544c740438f8a 0x1f141e180430802 0x2534021c593101a 0x1d7400a86210196) (w 0x7a401f40498e2a 0x1c00a826b0e3a 0x216c067803e800f 0x12e01187050e3a))))))) (q (q (q (q (q (q (w 0x3d2021c0430245 0x72026c10f070e 0x8fc0ea401d8f7e 0x15400883970c9a) (w 0x18142e08583024a 0x1b1400e8709009a 0x32c06286ff0e16 0x188402580430192)) (q (w 0x40078049000e 0x47c01189110016 0x9ac495803e800f 0x1c397878b0e2e) (w 0x7f2003c00b1222 0x21ac04c840f036a 0x1ea410e821f0a7e 0xaa4156855d0336))) (q (q (w 0x160447e859302c6 0x1c2ab812305fa 0x1c9c39686c90e46 0x8c00181f90dfe) (w 0x1bfc20d80011222 0x2bc050400b9222 0xab40cd87a9101a 0x163417e85810b26)) (q (w 0x2c31080cb129a 0x1c9c37f81f90006 0x448880070e5a 0x11a001c0070aa2) (w 0x2fc01440078232 0x23401a843f0076 0x1c6407180e90d22 0x1c05582de8017)))) (q (q (q (w 0x164c406809b0c42 0x2c48880410246 0x15443a184d102c2 0x1cec3a08719023e) (w 0x1ccc39b80230002 0x1b0401c400b8006 0x38c0e187330c42 0x119418580f0801f)) (q (w 0xb6405a8091081a 0x160c30680170246 0x46401686050bf2 0x1ccc39e8023001e) (w 0x4600187410002 0xa620b80b90f71 0x3c01480110c41 0x1ccc005873d041a))) (q (q (w 0x1cec3a086cd0046 0x2e00187370002 0x24441e180090e01 0xc2c10c87c50c42) (w 0xd4c4bf886f01c6 0xc011800b0026 0x194420e88dc8013 0x354348816b0ce2)) (q (w 0x2042005c0e301d2 0x2c33880bd083a 0x1c6403786210d82 0x43a080230e66) (w 0x2012005c0030012 0x4c1b88397047e 0xc01180090016 0x6a004c0b10007))))) (q (q (q (q (w 0x145406c400b823e 0x132c3d4861f0aca 0xdcc4b785df104a 0x17fc098882e801f) (w 0x88c017880b0023 0x3b423088bd08be 0x3a009c0330272 0x125c187843d068e)) (q (w 0xe1c027807b02a6 0x4e4230802b010a 0x3e12c800d0eae 0xcc00f80130342) (w 0x51408f80090cfa 0x2c00080030292 0x2472005c0030012 0x132c08040118022))) (q (q (w 0xbc1f0816101de 0x117c1c3840f0022 0x15443a18461117a 0x7c39e84970066) (w 0x343ab81390e66 0x1cec3a087190d9a 0x47c001800b0002 0xc004801b0012)) (q (w 0x8fc0174003823e 0x5a004c28d011e 0x1fc00b400b8dea 0x5e01e80168027) (w 0x2200dc00d0ead 0x245c190808100d6 0x215c31a87f3009a 0x1ac41258015018e)))) (q (q (q (w 0x1adc24b86590d52 0xc35e86b90062 0xf9412340098cb2 0x24b422a801b013a) (w 0x18d441288130fe6 0x5624b85410c5e 0x103c20b80650d5d 0x24356892f002a)) (q (w 0x1ac434f86b90062 0xc0d986b70d7a 0xc2004c24b0cb2 0x38200ac6590006) (w 0xda005c08d0016 0x245c190808d0f22 0x6e26886a90d62 0x5c0038013018d))) (q (q (w 0x21c2df87f30d62 0x58400d800b0d0e 0x2400a801909a2 0xc35e86a90496) (w 0x196400180450cb2 0x85c29b40078fc2 0x1a1c099802b0c8e 0x9414d82a10ad2)) (q (w 0x9a004c6b9092e 0x7435680090016 0x1c022803100de 0x6cc35486b70d4e) (w 0x2612586590006 0x22f40078011077d 0x1140668461003a 0x2409c800d0066)))))) (q (q (w 0xc35486b7000e 0x1af2003c7e10cb2 0x1c32c80030fc2 0x263f086a6800f) (w 0x22003c005000d 0x1c2a986590002 0x43f080208013 0x1400480070cb2)) (q (w 0x448886a48003 0x143f086590006 0x124e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h76 h95 h97 h109 h110 h117
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1214,(R (R Z2196 u47 47) u59 59),Z3762⟩,⟨Z361,Z1453,(R (R Z2615 u55 55) u59 59),(R Z3937 u76 76)⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),(R u61 Z2919 61),Z4035⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),Z3337,Z4162⟩⟩,⟨⟨(R u65 Z118 65),Z1265,Z2240,Z3828⟩,⟨(R u1 Z426 1),Z1503,Z2678,Z3962⟩,⟨Z735,Z1782,Z2994,Z4056⟩,⟨(R Z940 u23 23),Z2042,Z3495,(R Z940 u23 23)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1328 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3881⟩,⟨Z522,Z1542,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3981 u23 23)⟩,⟨Z781,(R u98 Z1838 98),(R (R Z3096 u59 59) u64 64),Z4077⟩,⟨(R u82 Z1000 82),Z2063,Z3619,(R u82 Z1000 82)⟩⟩,⟨⟨Z328,(R u95 Z1379 95),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3916⟩,⟨Z590,Z1606,Z2795,Z4016⟩,⟨Z805,(R u34 Z1916 34),(R u61 Z3187 61),Z4115⟩,⟨(R u82 Z1113 82),Z2117,Z3684,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1224,(R (R Z2219 u111 111) u123 123),Z3773⟩,⟨Z388,(R u95 Z1474 95),Z2624,Z3942⟩,⟨Z677,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2947,Z4041⟩,⟨(R u82 Z903 82),Z2013,Z3434,Z4166⟩⟩,⟨⟨(R u65 Z128 65),Z1277,Z2254,Z3832⟩,⟨(R u65 Z447 65),Z1513,Z2682,Z3966⟩,⟨(R (R Z750 u31 31) u47 47),Z1792,Z3001,Z4061⟩,⟨Z953,Z2046,Z3559,Z953⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1334 82),Z2342,Z3899⟩,⟨Z530,Z1548,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3985⟩,⟨Z785,Z1856,(R (R Z3119 u123 123) u128 128),Z4085⟩,⟨Z1021,Z2080,Z3637,Z1021⟩⟩,⟨⟨Z332,Z1400,(R u117 Z2525 117),(R Z3921 u76 76)⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),Z2878,(R Z4020 u23 23)⟩,⟨Z817,(R u98 Z1937 98),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4139⟩,⟨(R u95 Z1166 95),(R u34 Z2128 34),Z3706,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1229,Z2224,Z3789⟩,⟨Z402,(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),Z3946⟩,⟨Z703,Z1764,(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨(R u82 Z910 82),Z2020,Z3460,(R u82 Z910 82)⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1293 18),Z2266,Z3860⟩,⟨Z504,Z1525,Z2693,Z3972⟩,⟨(R u95 Z762 95),Z1799,Z3013,Z4065⟩,⟨Z964,Z2053,Z3578,Z964⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3903⟩,⟨Z558,(R u127 (R u95 Z1589 95) 127),(R u117 Z2781 117),Z3991⟩,⟨Z789,(R u117 (R u109 Z1886 109) 117),(R u63 (R u61 Z3128 61) 63),Z4099⟩,⟨(R u117 Z1065 117),(R u109 Z2096 109),Z3651,(R u117 Z1065 117)⟩⟩,⟨⟨Z341,Z1412,(R u34 (R u18 Z2560 18) 34),(R Z3925 u76 76)⟩,⟨Z646,(R u95 Z1638 95),Z2897,(R Z4026 u23 23)⟩,⟨(R Z824 u76 76),Z1958,Z3318,Z4149⟩,⟨(R Z1178 u119 119),(R u98 Z2152 98),Z3722,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1247,Z2230,Z3813⟩,⟨Z406,(R Z1498 u125 125),Z2653,Z3958⟩,⟨(R Z720 u110 110),Z1778,Z2968,Z4050⟩,⟨Z917,Z2031,Z3467,Z917⟩⟩,⟨⟨Z177,(R u18 Z1306 18),(R Z2275 u76 76),Z3866⟩,⟨Z516,Z1535,(R u117 Z2732 117),Z3977⟩,⟨Z777,(R u98 Z1828 98),Z3071,Z4072⟩,⟨(R u18 Z981 18),Z2057,Z3614,(R u18 Z981 18)⟩⟩,⟨⟨Z304,Z1370,(R (R Z2459 u47 47) u64 64),Z3909⟩,⟨(R Z563 u76 76),(R u127 (R u95 Z1597 95) 127),(R u117 Z2788 117),Z4011⟩,⟨Z794,(R u117 (R u109 Z1898 109) 117),(R u61 Z3182 61),Z4110⟩,⟨(R u18 Z1089 18),(R u109 Z2103 109),Z3670,(R u18 Z1089 18)⟩⟩,⟨⟨Z345,Z1433,(R u98 (R u82 Z2586 82) 98),(R Z3931 u76 76)⟩,⟨(R u109 Z654 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),(R Z4031 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1983 u47 47) u55 55),Z3327,Z4154⟩,⟨Z1199,Z2185,Z3758,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1215,Z2198,Z3763⟩,⟨Z372,(R u61 Z1454 61),(R (R Z2619 u55 55) u59 59),(R Z3938 u76 76)⟩,⟨(R u109 Z664 109),(R u98 Z1736 98),Z2922,Z4036⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),Z3339,Z4163⟩⟩,⟨⟨(R u65 Z125 65),Z1268,Z2242,Z3829⟩,⟨(R u65 Z441 65),Z1504,Z2679,(R Z3963 u23 23)⟩,⟨(R (R Z747 u31 31) u47 47),Z1789,Z2995,Z4057⟩,⟨Z949,Z2043,Z3496,Z949⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R (R (R u109 Z2327 109) u110 110) u125 125),(R Z3895 u76 76)⟩,⟨Z524,Z1545,(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3982 u23 23)⟩,⟨Z782,(R u98 Z1839 98),Z3111,Z4078⟩,⟨(R u82 Z1007 82),Z2064,Z3620,(R u82 Z1007 82)⟩⟩,⟨⟨Z329,Z1394,(R (R Z2486 u111 111) u128 128),Z3917⟩,⟨Z618,Z1623,Z2805,(R Z4017 u23 23)⟩,⟨Z807,(R u34 Z1922 34),Z3221,Z4120⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3686,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1226,(R (R Z2221 u111 111) u123 123),Z3774⟩,⟨Z393,(R u95 Z1475 95),Z2630,(R Z3943 u23 23)⟩,⟨Z681,Z1746,Z2948,Z4042⟩,⟨(R u82 Z906 82),Z2016,Z3439,Z4167⟩⟩,⟨⟨(R u65 Z129 65),Z1280,Z2255,Z3849⟩,⟨(R u65 Z449 65),Z1514,Z2690,Z3967⟩,⟨Z751,(R Z1794 u97 97),Z3003,Z4062⟩,⟨Z961,Z2047,Z3572,Z961⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2343,(R Z3900 u23 23)⟩,⟨Z531,(R u127 (R u95 Z1583 95) 127),Z2753,Z3986⟩,⟨Z786,(R (R Z1877 u45 45) u53 53),(R (R Z3120 u123 123) u128 128),Z4091⟩,⟨(R u117 Z1053 117),(R Z2089 u45 45),Z3639,(R u117 Z1053 117)⟩⟩,⟨⟨Z333,Z1401,(R Z2538 u97 97),(R (R Z3922 u23 23) u76 76)⟩,⟨Z630,(R (R Z1631 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R Z4022 u23 23)⟩,⟨Z818,(R u98 Z1943 98),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4140⟩,⟨Z1167,(R u34 Z2135 34),Z3716,Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1235,Z2226,Z3791⟩,⟨Z403,(R u95 Z1485 95),(R (R Z2646 u119 119) u123 123),Z3947⟩,⟨Z705,Z1769,(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨(R u82 Z912 82),Z2021,Z3463,(R u82 Z912 82)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1297 18),Z2270,Z3861⟩,⟨(R (R Z509 u66 66) u76 76),Z1529,Z2696,Z3973⟩,⟨(R u95 Z764 95),(R u34 Z1813 34),Z3015,Z4067⟩,⟨Z967,Z2054,Z3579,Z967⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1367 u31 31) u59 59),Z2435,Z3904⟩,⟨(R Z559 u76 76),(R u127 (R u95 Z1592 95) 127),(R u117 Z2782 117),Z3994⟩,⟨Z790,(R u117 (R u109 Z1892 109) 117),(R u63 (R u61 Z3137 61) 63),Z4101⟩,⟨(R u117 Z1069 117),(R u109 Z2097 109),Z3661,(R u117 Z1069 117)⟩⟩,⟨⟨Z342,Z1413,(R u34 (R u18 Z2561 18) 34),(R Z3926 u76 76)⟩,⟨(R u109 Z648 109),(R u95 Z1640 95),Z2898,(R Z4027 u23 23)⟩,⟨(R Z828 u76 76),(R (R Z1979 u47 47) u55 55),Z3321,Z4150⟩,⟨Z1182,(R u98 Z2157 98),Z3724,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1248,Z2231,Z3817⟩,⟨(R u1 Z411 1),Z1500,Z2664,Z3959⟩,⟨(R Z722 u110 110),Z1779,Z2977,Z4051⟩,⟨Z926,Z2039,Z3488,Z926⟩⟩,⟨⟨Z186,(R u82 Z1316 82),(R u109 Z2320 109),Z3868⟩,⟨Z518,Z1536,(R u117 Z2733 117),Z3978⟩,⟨Z778,(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨(R u18 Z985 18),Z2058,Z3616,(R u18 Z985 18)⟩⟩,⟨⟨Z309,(R u95 Z1372 95),(R (R Z2460 u47 47) u64 64),Z3911⟩,⟨Z571,(R u127 (R u95 Z1598 95) 127),(R u117 Z2789 117),Z4012⟩,⟨Z795,Z1905,(R u61 Z3183 61),Z4111⟩,⟨(R u82 Z1103 82),Z2106,Z3672,(R u82 Z1103 82)⟩⟩,⟨⟨Z346,Z1438,(R u98 (R u82 Z2587 82) 98),(R Z3933 u76 76)⟩,⟨(R u109 Z657 109),(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4032 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1984 u47 47) u55 55),Z3328,Z4155⟩,⟨Z1200,(R (R Z2191 u47 47) u59 59),Z3759,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1218,Z2211,Z3764⟩,⟨Z378,(R u61 Z1457 61),(R (R Z2620 u55 55) u59 59),(R Z3939 u76 76)⟩,⟨Z665,(R u98 Z1739 98),(R u61 Z2931 61),Z4038⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),Z3359,Z4164⟩⟩,⟨⟨(R u65 Z126 65),Z1271,Z2250,Z3830⟩,⟨(R u65 Z443 65),Z1510,Z2680,Z3964⟩,⟨(R (R Z748 u31 31) u47 47),Z1790,Z2997,Z4058⟩,⟨Z950,Z2044,Z3505,Z950⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3896⟩,⟨Z525,Z1546,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3983⟩,⟨Z783,Z1850,Z3112,Z4079⟩,⟨(R u82 Z1009 82),Z2067,Z3632,(R u82 Z1009 82)⟩⟩,⟨⟨Z330,Z1395,Z2488,(R Z3918 u76 76)⟩,⟨Z619,(R (R Z1628 u31 31) u64 64),Z2859,(R Z4018 u23 23)⟩,⟨Z812,Z1929,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4121⟩,⟨(R u95 Z1157 95),(R u34 Z2122 34),Z3688,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1227,(R (R Z2222 u111 111) u123 123),Z3784⟩,⟨Z400,(R u95 Z1476 95),(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨Z699,Z1751,(R (R Z2959 u123 123) u125 125),Z4043⟩,⟨(R u82 Z907 82),Z2017,Z3445,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1282,Z2257,Z3854⟩,⟨(R u65 Z450 65),Z1515,Z2691,Z3969⟩,⟨Z752,(R Z1795 u97 97),Z3004,Z4063⟩,⟨Z962,Z2051,Z3575,Z962⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),Z2344,Z3901⟩,⟨Z551,(R u127 (R u95 Z1586 95) 127),Z2767,Z3987⟩,⟨Z787,(R u109 Z1880 109),(R (R Z3122 u123 123) u128 128),Z4095⟩,⟨(R u117 Z1058 117),(R u109 Z2091 109),Z3641,(R u117 Z1058 117)⟩⟩,⟨⟨Z335,Z1404,(R u34 (R u18 Z2551 18) 34),(R Z3923 u76 76)⟩,⟨Z632,(R u95 Z1634 95),(R (R Z2883 u55 55) u64 64),(R Z4023 u23 23)⟩,⟨Z819,(R u98 Z1944 98),(R (R Z3228 u110 110) u125 125),Z4147⟩,⟨(R u95 Z1169 95),(R u98 Z2145 98),Z3719,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1236,Z2228,Z3794⟩,⟨Z404,(R u95 Z1487 95),Z2647,Z3952⟩,⟨Z711,Z1770,Z2965,Z4048⟩,⟨(R u82 Z914 82),Z2025,Z3464,(R u82 Z914 82)⟩⟩,⟨⟨Z173,(R u18 Z1299 18),(R Z2271 u76 76),Z3863⟩,⟨Z512,Z1530,Z2697,Z3974⟩,⟨(R u95 Z767 95),(R u98 Z1826 98),Z3016,Z4068⟩,⟨Z970,Z2055,Z3602,Z970⟩⟩,⟨⟨Z300,(R u95 Z1368 95),(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨(R Z561 u76 76),(R u127 (R u95 Z1594 95) 127),(R u117 Z2783 117),Z4005⟩,⟨Z791,(R u109 Z1893 109),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4105⟩,⟨Z1070,Z2100,Z3665,Z1070⟩⟩,⟨⟨Z343,Z1424,(R u98 (R u82 Z2577 82) 98),(R Z3928 u76 76)⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4028 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1980 u47 47),Z3324,Z4151⟩,⟨Z1196,(R Z2166 u110 110),Z3745,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1251,Z2233,Z3823⟩,⟨(R u1 Z421 1),Z1501,Z2671,Z3960⟩,⟨(R Z723 u110 110),Z1780,Z2990,Z4053⟩,⟨Z937,Z2040,Z3489,Z937⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1323 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3872⟩,⟨Z519,Z1539,(R u117 Z2736 117),Z3979⟩,⟨Z779,(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),Z4075⟩,⟨(R u82 Z997 82),Z2059,Z3617,(R u82 Z997 82)⟩⟩,⟨⟨Z315,(R u95 Z1373 95),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3914⟩,⟨Z574,(R u127 (R u95 Z1599 95) 127),Z2793,Z4013⟩,⟨Z796,(R u34 Z1910 34),(R u61 Z3184 61),Z4112⟩,⟨(R u82 Z1107 82),(R u109 Z2109 109),Z3680,(R u82 Z1107 82)⟩⟩,⟨⟨Z347,(R Z1441 u76 76),Z2594,(R Z3934 u76 76)⟩,⟨(R u109 Z659 109),(R u34 Z1723 34),Z2912,(R Z4033 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1985,Z3333,Z4156⟩,⟨Z1202,(R (R Z2193 u47 47) u59 59),Z3760,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,(R (R Z2217 u111 111) u123 123),Z3765⟩,⟨Z383,(R u61 Z1466 61),Z2623,Z3940⟩,⟨Z671,(R u98 Z1740 98),Z2946,Z4039⟩,⟨(R u82 Z902 82),Z2011,Z3399,Z4165⟩⟩,⟨⟨(R u65 Z127 65),Z1274,Z2252,Z3831⟩,⟨(R u65 Z446 65),Z1512,Z2681,Z3965⟩,⟨(R (R Z749 u31 31) u47 47),Z1791,Z2998,Z4059⟩,⟨Z952,Z2045,Z3506,Z952⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),Z2341,Z3897⟩,⟨Z529,Z1547,(R (R u117 Z2751 117) u125 125),Z3984⟩,⟨Z784,Z1852,(R (R Z3118 u123 123) u128 128),Z4081⟩,⟨(R u82 Z1011 82),Z2068,Z3635,(R u82 Z1011 82)⟩⟩,⟨⟨Z331,Z1399,(R Z2513 u53 53),(R Z3919 u76 76)⟩,⟨Z620,(R (R Z1629 u31 31) u64 64),Z2872,(R Z4019 u23 23)⟩,⟨Z813,(R u98 Z1932 98),(R (R Z3225 u125 125) u128 128),Z4138⟩,⟨(R u95 Z1160 95),(R u34 Z2125 34),Z3703,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1228,Z2223,Z3787⟩,⟨Z401,Z1481,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z700,Z1763,(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨(R u82 Z909 82),Z2019,Z3449,(R u82 Z909 82)⟩⟩,⟨⟨Z139,Z1285,Z2261,Z3858⟩,⟨(R u65 Z452 65),Z1516,Z2692,Z3970⟩,⟨(R u95 Z753 95),(R Z1796 u97 97),Z3010,Z4064⟩,⟨Z963,Z2052,Z3577,Z963⟩⟩,⟨⟨Z256,(R (R Z1364 u31 31) u59 59),Z2345,Z3902⟩,⟨Z556,(R u127 (R u95 Z1588 95) 127),(R Z2778 u53 53),Z3988⟩,⟨Z788,(R u117 Z1881 117),(R u63 (R u61 Z3125 61) 63),Z4097⟩,⟨(R u117 Z1059 117),Z2093,Z3642,(R u117 Z1059 117)⟩⟩,⟨⟨Z336,Z1407,(R u34 (R u18 Z2557 18) 34),(R Z3924 u76 76)⟩,⟨(R Z643 u45 45),(R u95 Z1637 95),(R (R Z2884 u55 55) u64 64),(R Z4025 u23 23)⟩,⟨Z823,(R u98 Z1950 98),Z3317,Z4148⟩,⟨(R u95 Z1172 95),(R u98 Z2151 98),Z3721,(R u95 Z1172 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1239,Z2229,Z3800⟩,⟨Z405,Z1490,Z2652,Z3957⟩,⟨(R Z719 u110 110),Z1777,Z2966,Z4049⟩,⟨(R u82 (R Z916 u66 66) 82),Z2028,Z3465,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z174,(R u18 Z1303 18),(R Z2273 u76 76),Z3864⟩,⟨Z513,Z1533,Z2699,Z3975⟩,⟨(R Z772 u111 111),(R u98 Z1827 98),Z3017,Z4070⟩,⟨(R u18 Z974 18),Z2056,Z3613,(R u18 Z974 18)⟩⟩,⟨⟨Z302,Z1369,(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨(R Z562 u76 76),(R u127 (R u95 Z1595 95) 127),(R u117 Z2787 117),Z4009⟩,⟨Z793,(R u117 Z1894 117),Z3177,Z4107⟩,⟨(R u18 Z1087 18),(R u109 Z2102 109),Z3668,(R u18 Z1087 18)⟩⟩,⟨⟨Z344,Z1429,(R u98 (R u82 Z2583 82) 98),(R Z3929 u76 76)⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),(R Z4030 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1982 u47 47) u55 55),Z3325,Z4152⟩,⟨Z1197,Z2170,Z3756,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1260,Z2235,Z3826⟩,⟨(R u1 Z424 1),Z1502,Z2673,Z3961⟩,⟨Z724,Z1781,Z2992,Z4054⟩,⟨(R Z938 u23 23),Z2041,Z3493,(R Z938 u23 23)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1325 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3875⟩,⟨Z521,Z1541,(R u117 Z2745 117),Z3980⟩,⟨Z780,(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),Z4076⟩,⟨(R u82 Z998 82),Z2060,Z3618,(R u82 Z998 82)⟩⟩,⟨⟨Z318,(R u95 Z1378 95),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3915⟩,⟨Z588,(R u95 Z1600 95),Z2794,Z4014⟩,⟨Z797,(R u34 Z1911 34),(R u61 Z3185 61),Z4113⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3683,(R u82 Z1109 82)⟩⟩,⟨⟨Z352,Z1447,Z2604,(R Z3936 u76 76)⟩,⟨(R u109 Z660 109),(R u34 (R Z1729 u2 2) 34),(R u61 Z2918 61),Z4034⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2005 u111 111) u119 119),Z3335,Z4157⟩,⟨Z1212,(R (R Z2195 u47 47) u59 59),Z3761,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
