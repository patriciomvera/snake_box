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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953878499386) (lf 90119) (lf 90119)) (lf 15637815465) (lf 15906480269) (lf 1024059)) (node (node (lf 2080497671) (lf 138554706460786) (lf 2080497671) (lf 2080497671)) (lf 63225610002451) (lf 16443416787) (lf 3473719)) (node (lf 819742003734659206) (lf 3959840811) (lf 15101198496) (lf 3506545)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 132507057627309) (lf 136349911810076))) (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 62128917192783) (lf 3162371)) (node (lf 44532435656719) (lf 7852204085) (lf 118211594469526) (lf 3342661)) (node (lf 10671595675) (lf 35738222026781) (lf 1612345848116297798) (lf 3342715)) (node (lf 123708011454609) (lf 127008023060679) (lf 7852679267) (lf 136350046027806))) (node (node (node (lf 92918464454791) (lf 138552290541646) (lf 92918464454791) (lf 92918464454791)) (lf 166029477330958) (lf 123709085556881) (lf 3522841)) (node (lf 5570224147) (lf 1396146124410372118) (lf 136903762043093) (lf 3473751)) (node (lf 103914386186381) (lf 139101174472885) (lf 108807751488355205353373736) (lf 133050571571216)) (node (lf 1417385) (lf 14027399367) (lf 68727597867123) (lf 1876131))) (node (node (node (lf 11476885643) (lf 15435874405) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 14295916691) (lf 3326247)) (node (lf 47830836387863) (lf 66524279136281) (lf 14094516378) (lf 3359079)) (node (lf 10671579279) (lf 1441187618913452080) (lf 15906463915) (lf 15435874328)) (node (lf 127005875298439) (lf 1679563) (lf 9150688575524852891828) (lf 123157516910646)))) (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3959791659) (lf 1504246261309063182) (lf 8389566573)) (node (lf 87420906365067) (lf 133603213615283) (lf 1540279456911474758) (lf 3277117)) (node (lf 48930482233367) (lf 12685107371) (lf 16309346531) (lf 3309941)) (node (lf 35736342700049) (lf 1745101) (lf 1657386792527921232) (lf 100066161770526))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 12684992683) (lf 62128917192777) (lf 3293443)) (node (lf 114910844559501) (lf 12685058227) (lf 53332287348809) (lf 3244363)) (node (lf 10671579283) (lf 68723839311925) (lf 128108608643271) (lf 86871082516496)) (node (lf 352291) (lf 118211393151111) (lf 7718199347) (lf 12482723875))) (node (node (node (lf 1138699) (lf 126458199326806) (lf 1138699) (lf 1138699)) (lf 3288702993) (lf 132505178546321) (lf 3359007)) (node (lf 14161191059) (lf 12416639143) (lf 136904298930389) (lf 3318163)) (node (lf 1302559) (lf 139100905906333) (lf 136904835915977) (lf 10603446296)) (node (lf 1876141) (lf 14564335817) (lf 112434676543674628493180980) (lf 16107462768))) (node (node (node (lf 24740957921293) (lf 16643981413) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 133605092909203) (lf 3326251)) (node (lf 47830836371475) (lf 66524816023577) (lf 68725987057741) (lf 3539303)) (node (lf 18144022470681) (lf 12953559217) (lf 15839346858) (lf 16912449560)) (node (lf 1384489) (lf 1663115) (lf 66527500640313) (lf 131953610063926)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 11611234443) (lf 114363102478534) (lf 8389369917)) (node (lf 113810124972175) (lf 133603213598867) (lf 119311441748167) (lf 3473729)) (node (lf 1269787) (lf 103916399583387) (lf 893029) (lf 3424633)) (node (lf 88521357631633) (lf 1630279) (lf 132507057856721) (lf 113260301500446))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 114912858316945) (lf 3482023)) (node (lf 7674638256168252850316) (lf 16443220149) (lf 66526426882073) (lf 3440975)) (node (lf 12550627467) (lf 95509714816837451367415836) (lf 127008761233574) (lf 105562780467216)) (node (lf 1400995) (lf 1035941177416278150) (lf 134706483585203) (lf 548899))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 4362477585) (lf 8855378520966094717072) (lf 3522847)) (node (lf 12013756563) (lf 35737953558581) (lf 1117015867454570708) (lf 3490145)) (node (lf 10551681742394114621454) (lf 1581215) (lf 136905372803241) (lf 12482723864)) (node (lf 3691323431) (lf 14564270217) (lf 139104664576213) (lf 16644333688))) (node (node (node (lf 17043571204107) (lf 131956831289446) (lf 17043571204107) (lf 17043571204107)) (lf 1080961228892078224) (lf 5973385299) (lf 3506479)) (node (lf 47832447049751) (lf 136901614297257) (lf 1843297) (lf 3342697)) (node (lf 18144022437905) (lf 12953460897) (lf 16980517101) (lf 102265050841116)) (node (lf 3288670217) (lf 7315497035) (lf 1693419987324829752) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 133053792796736) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 1712209) (lf 139104597409980)) (node (lf 927828394321764490) (lf 3825639475) (lf 972895731106496662) (lf 3178821)) (node (lf 32437673615379) (lf 846779546229620890) (lf 1941733) (lf 3162491)) (node (lf 123708011454623) (lf 98531217821732469624815622) (lf 132506990739632) (lf 15369224222))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 3288653839) (lf 132506252353743) (lf 3457297)) (node (lf 1812111379) (lf 30239992635415) (lf 66526963769417) (lf 3162451)) (node (lf 51131384569883) (lf 139100906021045) (lf 66528037642313) (lf 123154966773776)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 134156727763122) (lf 14362001443))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 62126769446957) (lf 12470512450370236071954) (lf 3260709)) (node (lf 1237015) (lf 35737953558553) (lf 14161633435) (lf 3228003)) (node (lf 1288046537603203086) (lf 105565600006302) (lf 9150634525732254580904) (lf 14362001432)) (node (lf 56628540137479) (lf 43435877294091) (lf 139104933028021) (lf 105565330604086))) (node (node (node (lf 5301739535) (lf 133057014022256) (lf 5301739535) (lf 5301739535)) (lf 32439284441139) (lf 7852499029) (lf 3309875)) (node (lf 118209782145171) (lf 1531963) (lf 1585320401054597152) (lf 3375473)) (node (lf 53328528793617) (lf 614467) (lf 16980484269) (lf 123155772080156)) (node (lf 12416524455) (lf 7315628109) (lf 136905574121656) (lf 123157785346106))))) (node (node (node (node (node (lf 155659) (lf 133053390143546) (lf 155659) (lf 155659)) (lf 15637881001) (lf 1062963875027697804) (lf 942139)) (node (node (lf 43432789794823) (lf 138555109113976) (lf 43432789794823) (lf 43432789794823)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3506487)) (node (lf 963870386419851410) (lf 3959840795) (lf 123709555343520) (lf 3539313)) (node (lf 35736342732817) (lf 1679561) (lf 9298240007367613317292) (lf 138548935098396))) (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 53331750412305) (lf 3187075)) (node (lf 82209907429036952849072140) (lf 4094074901) (lf 1777753) (lf 3162439)) (node (lf 10537361555) (lf 68723839311931) (lf 1612345848116297766) (lf 3383707)) (node (lf 864779649745649808) (lf 118210990497927) (lf 7852679219) (lf 138549069316126))) (node (node (node (lf 110510650499207) (lf 123159664394326) (lf 110510650499207) (lf 110510650499207)) (lf 166029074677774) (lf 132505178579089) (lf 3162395)) (node (lf 3422773267) (lf 12416639155) (lf 123709622509769) (lf 3490135)) (node (lf 846764701413228692) (lf 139101174472877) (lf 136905372803303) (lf 136349106503696)) (node (lf 1482921) (lf 14564270279) (lf 66528306159701) (lf 15435874339))) (node (node (node (lf 13624369291) (lf 16107044965) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 133604958691475) (lf 3162411)) (node (lf 30238247673863) (lf 35737953542169) (lf 14094516378) (lf 3424615)) (node (lf 10671546511) (lf 1441187618913452064) (lf 15235375275) (lf 16107044888)) (node (lf 819747502366670982) (lf 1695947) (lf 9298262528114529304756) (lf 12214640694)))) (node (node (node (node (lf 1138823) (lf 113262583201856) (lf 1138823) (lf 1138823)) (lf 3959775243) (lf 1504246261309030414) (lf 8389566557)) (node (lf 113809185431691) (lf 102816619585683) (lf 1540279456911474710) (lf 3350935)) (node (lf 48929945346057) (lf 12685107355) (lf 1089997568963535010) (lf 3342709)) (node (lf 53328528744465) (lf 1876173) (lf 1657386792527921200) (lf 102265185058846))) (node (node (node (lf 11208302727) (lf 16241279043) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 62128917192721) (lf 3326211)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 66526963769431) (lf 3293515)) (node (lf 10671579275) (lf 35738221912093) (lf 127558852821190) (lf 10939924496)) (node (lf 417827) (lf 127007486173319) (lf 63228563054643) (lf 12483584058))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 7583703085) (lf 132506252353681) (lf 3440927)) (node (lf 10403111059) (lf 12416639127) (lf 136904298930377) (lf 3375457)) (node (lf 18144022454287) (lf 7084401006900703232156) (lf 136904835915945) (lf 286744)) (node (lf 1876149) (lf 15638077641) (lf 139104933028083) (lf 16241279011))) (node (node (node (lf 918828891648401546) (lf 16644874360) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607889) (lf 16309182611) (lf 3359023)) (node (lf 47832446984211) (lf 94298575369917379513745432) (lf 53332555702301) (lf 3178857)) (node (lf 18144022470673) (lf 12953559201) (lf 15168258218) (lf 86871887822876)) (node (lf 3825541159) (lf 1679437) (lf 1693419988130267224) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 12550758539) (lf 114363102478478) (lf 68727329366077)) (node (lf 113810124955787) (lf 6863008549520194945170) (lf 119311441748119) (lf 3506497)) (node (lf 17044376608787) (lf 12550824107) (lf 958565) (lf 3449251)) (node (lf 123705863954589) (lf 47834058006599) (lf 132507057856689) (lf 117658348077086))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 123709085573321) (lf 3514795)) (node (lf 7674638256168252850312) (lf 16443154581) (lf 66526963769429) (lf 3457359)) (node (lf 6862900449933387776138) (lf 106115557187741) (lf 1908841) (lf 9664225296)) (node (lf 1466531) (lf 1035945575462789254) (lf 133605898215603) (lf 1335363))) (node (node (node (lf 5033517067) (lf 15033213024) (lf 5033517067) (lf 5033517067)) (lf 7583834161) (lf 8855446076609772716176) (lf 3178789)) (node (lf 14161240211) (lf 31339772813337) (lf 1117012018962530504) (lf 3514795)) (node (lf 1288047087694594070) (lf 1532087) (lf 132506789159081) (lf 12885426200)) (node (lf 56628540153895) (lf 15638012041) (lf 139104664576181) (lf 16912449571))) (node (node (node (lf 43431850270727) (lf 133056342933606) (lf 43431850270727) (lf 43431850270727)) (lf 1080969475564863632) (lf 6241820755) (lf 3522863)) (node (lf 47832446984199) (lf 136902151184565) (lf 1585320401323098192) (lf 3244397)) (node (lf 35736342749209) (lf 106115557171377) (lf 16175177933) (lf 105563585773596)) (node (lf 7046832169) (lf 5167996941) (lf 136905641238745) (lf 12482797626)))) (node (node (node (node (lf 1006706695) (lf 136352327729216) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 53331750412365) (lf 16980541628)) (node (lf 927828394321764486) (lf 4094074931) (lf 118761685926038) (lf 3195205)) (node (lf 32437673615371) (lf 1548349) (lf 2007269) (lf 3187075)) (node (lf 106113677893777) (lf 118211393167559) (lf 132506990543024) (lf 126454441230366))) (node (node (node (lf 7305658333200028598407) (lf 131955220676686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2886000655) (lf 123709085573265) (lf 3522833)) (node (lf 3422724115) (lf 1396146674501828646) (lf 53332287234073) (lf 3342675)) (node (lf 51131384569877) (lf 103916399599773) (lf 66528037642281) (lf 15369109520)) (node (lf 1384611) (lf 7047094345) (lf 1099011914909499570) (lf 14362632278))) (node (node (node (lf 10403045515) (lf 133055940280416) (lf 10403045515) (lf 10403045515)) (lf 35737416572945) (lf 14430150867) (lf 3309861)) (node (lf 17044108140563) (lf 66524816023607) (lf 1720522) (lf 3260771)) (node (lf 88521357615247) (lf 1581121) (lf 9150666052578913616040) (lf 15033171992)) (node (lf 88859811120682653817520134) (lf 1486229663507824650) (lf 136905641074869) (lf 12214362166))) (node (node (node (lf 2080497675) (lf 136355548954736) (lf 2080497675) (lf 2080497675)) (lf 63225610018867) (lf 6241820693) (lf 3326259)) (node (lf 118208171532423) (lf 4094124083) (lf 15101264080) (lf 3441009)) (node (lf 53330676293663) (lf 680003) (lf 15906480301) (lf 126454307012636)) (node (lf 11342766217) (lf 14027432139) (lf 136905573990584) (lf 12483076154))))) (node (node (node (node (node (lf 548875) (lf 136351925076026) (lf 548875) (lf 548875)) (lf 15637749897) (lf 1695823) (lf 207816020082746)) (node (lf 5301723143) (lf 133602945179827) (lf 1098997070630109332) (lf 3522871)) (node (lf 963870385950048390) (lf 3959775259) (lf 1859683) (lf 3178869)) (node (lf 53328528777233) (lf 1745097) (lf 1974385) (lf 10603487262))) (node (node (node (lf 4764917767) (lf 827459) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 62127843434513) (lf 3227907)) (node (lf 82209907429036952849072136) (lf 7852236853) (lf 53332287348821) (lf 3211591)) (node (lf 10537361547) (lf 68723570860061) (lf 1612345848116068390) (lf 9663873040)) (node (lf 1008911880453079196) (lf 127007083520135) (lf 64329148424243) (lf 12214255651))) (node (node (node (lf 110512261111943) (lf 14362124374) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 132506252353737) (lf 3244315)) (node (lf 5570256915) (lf 101717107957927) (lf 136904298930391) (lf 3539287)) (node (lf 846763051944411276) (lf 139101174472861) (lf 132506789404873) (lf 138548129792016)) (node (lf 1876137) (lf 15638012103) (lf 68727597867061) (lf 15436374118))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 16309215443) (lf 3244331)) (node (lf 47832447000599) (lf 66524816023605) (lf 68725987057749) (lf 3457383)) (node (lf 720663361889681550) (lf 1441187618913386528) (lf 15839543498) (lf 16241279000)) (node (lf 1035927981128999074) (lf 13893197963) (lf 9298276040562678857908) (lf 15369420854)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 10994520700901422022666) (lf 1504245711217672206) (lf 8389566525)) (node (lf 87420906365063) (lf 133603213631667) (lf 1540279456911376406) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 103916399648939) (lf 827491) (lf 3252619)) (node (lf 53330676293657) (lf 1876181) (lf 1657386792527724592) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 16643981379) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 123709085573325) (lf 3350935)) (node (lf 7674566190327676371080) (lf 12685090997) (lf 53332287348761) (lf 3342667)) (node (lf 12550660251) (lf 68723839311917) (lf 127558852821158) (lf 100065222246416)) (node (lf 811043) (lf 127008023044231) (lf 134706483716307) (lf 12885426211))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 4362477609) (lf 8855446076609906966728) (lf 3473695)) (node (lf 12013723795) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3440993)) (node (lf 18144022421519) (lf 1581243) (lf 128108608430249) (lf 1335320)) (node (lf 1026919682631073954) (lf 14027399305) (lf 136905641320661) (lf 16241680498))) (node (node (node (lf 918828892453707914) (lf 16912449637) (lf 918828892453707914) (lf 918828892453707914)) (lf 864788446778294416) (lf 1089988771796639890) (lf 3440943)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 68725987057693) (lf 3211625)) (node (lf 35736342749213) (lf 12953526449) (lf 1941613) (lf 10940022812)) (node (lf 7046766631) (lf 5436448843) (lf 1693419988130267192) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 837764100167843978) (lf 114363102445710) (lf 139104664527037)) (node (lf 113810124955783) (lf 8929043885775664726162) (lf 118211661586583) (lf 3522881)) (node (lf 17044376608779) (lf 12550824091) (lf 1876195) (lf 3473785)) (node (lf 106113677910161) (lf 56630151028807) (lf 132507057660081) (lf 123155906297886))) (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 132505178595529) (lf 3547567)) (node (lf 7674638256168252833928) (lf 1499191) (lf 53332287332377) (lf 3490127)) (node (lf 1286173) (lf 139101174472891) (lf 66528037642343) (lf 113259361976336)) (node (lf 1859747) (lf 1646665) (lf 134156727894226) (lf 13825064995))) (node (node (node (lf 10403029131) (lf 15369764960) (lf 10403029131) (lf 10403029131)) (lf 7583703057) (lf 1728595) (lf 3195173)) (node (lf 14161436819) (lf 66524279136309) (lf 1117015867454570696) (lf 3539297)) (node (lf 1288047087694594062) (lf 1532063) (lf 136904835670185) (lf 548888)) (node (lf 3691307015) (lf 8560262142083443769480) (lf 134706483601589) (lf 16912769148))) (node (node (node (lf 2080514063) (lf 136354877866086) (lf 2080514063) (lf 2080514063)) (lf 1080969475564830864) (lf 7852433491) (lf 3162419)) (node (lf 84023517438318590189256710) (lf 136902151184553) (lf 1585320401323098144) (lf 3309933)) (node (lf 53328528793625) (lf 869298094524989600) (lf 16175177901) (lf 113260167282716)) (node (lf 7046897705) (lf 6241787981) (lf 136905641238713) (lf 113262180548666)))) (node (node (node (node (lf 1543626759) (lf 138551351017536) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 62127843434573) (lf 16980476092)) (node (lf 927828394254614662) (lf 7852171315) (lf 972895731106496662) (lf 3227973)) (node (lf 10404224881745549475850) (lf 35738222026805) (lf 1892455) (lf 3219847)) (node (lf 123705863938193) (lf 127007486189767) (lf 132506722107568) (lf 131951999451166))) (node (node (node (lf 13745036271623) (lf 133054732320846) (lf 13745036271623) (lf 13745036271623)) (lf 166029477363750) (lf 132505178595473) (lf 3162391)) (node (lf 1812127763) (lf 1396146674501828630) (lf 66526963769369) (lf 3359063)) (node (lf 103914654638235) (lf 139100906021037) (lf 108807456308923179341512744) (lf 126453501706256)) (node (lf 1417379) (lf 5436416009) (lf 133605831098546) (lf 15033172003))) (node (node (node (lf 11476787339) (lf 136354475212896) (lf 11476787339) (lf 11476787339)) (lf 62126769446953) (lf 133605092925651) (lf 3326245)) (node (lf 30238247673875) (lf 31339772715033) (lf 1720474) (lf 3309923)) (node (lf 10805829787) (lf 35738222010417) (lf 15906660555) (lf 827416)) (node (lf 127005875314855) (lf 13893214411) (lf 139104664330421) (lf 113261912113206))) (node (node (node (lf 43432789794827) (lf 138554572243056) (lf 43432789794827) (lf 43432789794827)) (lf 32439284424723) (lf 7852433429) (lf 3359031)) (node (lf 118209782210711) (lf 4094124075) (lf 123709555343520) (lf 3457393)) (node (lf 18143888220177) (lf 811075) (lf 139104396091597) (lf 131951865233436)) (node (lf 15637749927) (lf 15906480331) (lf 136904768684216) (lf 15369453626))))) (node (node (node (node (node (lf 548883) (lf 138550948364346) (lf 548883) (lf 548883)) (lf 1400875) (lf 1504246261309063238) (lf 2072701)) (node (lf 5301854223) (lf 102816485367955) (lf 1761367) (lf 3211577)) (node (lf 963870386419851398) (lf 12685107379) (lf 13060808269526108487714) (lf 3277173)) (node (lf 53330676293661) (lf 1876169) (lf 62129454063665) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 62128917192781) (lf 3285391)) (node (lf 97316511015053) (lf 12416622771) (lf 66526426882133) (lf 3162443)) (node (lf 12550643867) (lf 35738221977629) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 319523) (lf 127008023109831) (lf 7718330419) (lf 12215148598))) (node (node (node (lf 110512261177481) (lf 15369683030) (lf 110512261177481) (lf 110512261177481)) (lf 4362477613) (lf 123709085524113) (lf 3326235)) (node (lf 5570453523) (lf 101717107957911) (lf 136903762043081) (lf 3244381)) (node (lf 846764701413179532) (lf 139100905971869) (lf 132506789404841) (lf 10469212184)) (node (lf 1482925) (lf 13490512009) (lf 66528305913909) (lf 16107044899))) (node (node (node (lf 15944059559947) (lf 16242221170) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607913) (lf 14430134419) (lf 3309867)) (node (lf 30238650327059) (lf 66524816023593) (lf 53332555767837) (lf 3506535)) (node (lf 1318945) (lf 1441187618644951072) (lf 15839543466) (lf 16643981336)) (node (lf 1035920284480454790) (lf 13893197963) (lf 2039929) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 12550774955) (lf 114912858300615) (lf 8389501021)) (node (lf 113809185431687) (lf 133602945163411) (lf 1540278906820018198) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 103916399648923) (lf 860261) (lf 3375481)) (node (lf 53330676293649) (lf 125358554317000) (lf 1657386792259289136) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 132505178595533) (lf 3449251)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 66526426882121) (lf 3359055)) (node (lf 12550627475) (lf 68723839311901) (lf 127558852591782) (lf 102264245534736)) (node (lf 1368227) (lf 963883583378350214) (lf 134706483716275) (lf 12886237248))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 7583703081) (lf 8265082710607389065360) (lf 3490079)) (node (lf 14161207443) (lf 1515577) (lf 1008925627905638600) (lf 3473761)) (node (lf 17044242358287) (lf 1581239) (lf 136905372803273) (lf 12214255640)) (node (lf 1368103) (lf 15638143177) (lf 136905641320629) (lf 16643981347))) (node (node (node (lf 1171471) (lf 16913309820) (lf 1171471) (lf 1171471)) (lf 1080969475564863656) (lf 1744981) (lf 3457327)) (node (lf 47830836371463) (lf 136901614297269) (lf 12839492372788570325020) (lf 3309929)) (node (lf 53328528793629) (lf 12953526433) (lf 13429788191944442740780) (lf 100066027552796)) (node (lf 3825606697) (lf 6241755211) (lf 1693419988130136120) (lf 138550679928886)))) (node (node (node (node (lf 89070240874630) (lf 131954281152576) (lf 89070240874630) (lf 89070240874630)) (lf 1417261) (lf 113813011087502) (lf 16980541676)) (node (lf 711647915559436422) (lf 1482805) (lf 118761685926086) (lf 3547567)) (node (lf 32437673631771) (lf 12550758555) (lf 1908965) (lf 3539321)) (node (lf 123705863954577) (lf 56630687948871) (lf 132506990739664) (lf 10604027934))) (node (node (node (lf 13355901063) (lf 15369617486) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 114912858284177) (lf 3326217)) (node (lf 1204243) (lf 31339772796951) (lf 66526426865689) (lf 3539279)) (node (lf 33537051025429) (lf 103916399665309) (lf 66527500754985) (lf 117657408552976)) (node (lf 368681) (lf 5973286983) (lf 134156727894194) (lf 13825761358))) (node (node (node (lf 11476770955) (lf 126458870415456) (lf 11476770955) (lf 11476770955)) (lf 35737416605713) (lf 47834460741651) (lf 3227941)) (node (lf 116560313360530) (lf 35737953558569) (lf 1117015867454554312) (lf 3162467)) (node (lf 1288047087694561294) (lf 1499295) (lf 8855486620552901755048) (lf 13825064984)) (node (lf 6912663591) (lf 1663051) (lf 139104933028053) (lf 102266795671606))) (node (node (node (lf 43432789811215) (lf 138553901154406) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 6241853525) (lf 3277107)) (node (lf 118208171532435) (lf 864792845495992488) (lf 1585320401323032608) (lf 3285391)) (node (lf 35736342749201) (lf 581699) (lf 16980484301) (lf 117658213859356)) (node (lf 11879653543) (lf 7315529805) (lf 136905574121688) (lf 117660227125306)))) (node (node (node (node (lf 2617368583) (lf 13825065027) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 53331750412361) (lf 139104597409980)) (node (lf 1187857) (lf 4094107701) (lf 118761685827734) (lf 3293509)) (node (lf 87421711769739) (lf 35738222026797) (lf 57731273252903) (lf 3244411)) (node (lf 123708011454621) (lf 113812943986823) (lf 1990771) (lf 133051511095326))) (node (node (node (lf 9740205152083120300038) (lf 136353267253326) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 166029477363726) (lf 132506252353741) (lf 3424537)) (node (lf 3422740499) (lf 1396146674501730326) (lf 123709622509781) (lf 3424599)) (node (lf 103914386186389) (lf 139100906021021) (lf 108807751456828358694338600) (lf 131951059927056)) (node (lf 1482915) (lf 7047159881) (lf 2007157) (lf 15033720928))) (node (node (node (lf 13624270987) (lf 138553498501216) (lf 13624270987) (lf 13624270987)) (lf 62126769446929) (lf 16309199059) (lf 3162407)) (node (lf 30238650343447) (lf 66524279136297) (lf 1654938) (lf 3342691)) (node (lf 10671579287) (lf 35737953509409) (lf 15906660523) (lf 1875992)) (node (lf 127004935774343) (lf 13893214411) (lf 9298276040563618513076) (lf 117659958689846))) (node (node (node (lf 5301723147) (lf 136355683172466) (lf 5301723147) (lf 5301723147)) (lf 63225878470707) (lf 14564368595) (lf 3424567)) (node (lf 118209782145159) (lf 4094124059) (lf 15101264032) (lf 3482023)) (node (lf 35736342732825) (lf 696397) (lf 139104396091565) (lf 133051376877596)) (node (lf 12416589993) (lf 15906513101) (lf 1024115) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ba442c465092d 0x94c39848878a22 0x1084203488984aa 0x223617487629117) (w 0x104a447c3c9071d 0x8fa448c4170782 0x1c8c370489380ea 0x192639186488dc3)) (q (w 0x225e0a988958d1a 0x1b8c44cc7130cd9 0x215c29a885c9137 0x227e391868c913b) (w 0x104a04bc05d012d 0x18d434a48a18862 0xd9c31986928d2b 0x1c4c38848a38c9e))) (q (q (w 0x17b4453c68f114b 0x1c4438986fa9153 0x22b61e484d69157 0x19aa457c5090a55) (w 0x1c4c36648b18e46 0x22ce27c87118e22 0x5ec27c48b58bde 0x22e629a85ea916f)) (q (w 0x55c45dc6490d95 0x22fe391870e917b 0x1c3a460c7230d95 0x22e429088c38dc2) (w 0x18c437248c58a6a 0x19ae44f866a918f 0x1d6245fc8bf0cf9 0xf8c26d48c9897a)))) (q (q (q (w 0x23360fe855a9197 0x1054447c3fb111d 0x234639186f8919f 0x234e2188437071d) (w 0x1bca328c6350ca1 0x15bc32b88d58e1a 0x235434e48d78372 0x8f22b7c3810ade)) (q (w 0x16b42b248d583ae 0x1be246dc4db11b3 0x12c43ad48dd9162 0x2386129836691bf) (w 0x238e33786ff0c99 0x105a472c3210ef9 0x5dc39c48cf919e 0x17a42c748e782f6))) (q (q (w 0x1b2c37c836709f2 0xa4400b48e98d1a 0x10ec20a48eb8366 0x19d638d867491db) (w 0x1792477c2db0575 0x14ec2c548f1855e 0xf2424f48f3849e 0x238c0aa48f58782)) (q (w 0x5d406f815691ef 0x23ee153829291f3 0x23f6114822d0c31 0x223a47fc5710b2d) (w 0x13fc280890188fe 0x16e2481c4df09ba 0x15c42b249058b96 0xd9444a8156920f))))) (q (q (q (q (w 0x207419988069213 0xd1419f87f09217 0x1b4c368490b9216 0x1aca487c693121b) (w 0x111428146b38dfe 0x1ad636986b49223 0x18bc33f49138ce2 0x245e45d84f6922b)) (q (w 0x1eac0918125002d 0x1f5400b4919824e 0x1ebe3d780169237 0x5a3dfc7bf002d) (w 0xe9c20847ab8f56 0x247e4878364923b 0x904337c6310cdd 0x10b41c749218d22))) (q (q (w 0x2496409880b1247 0x1f061c787c1002d 0x17ba493c7230cf9 0x249c3464929914e) (w 0x1a0a496c2bf1257 0x193c15f892f8c66 0x146428d86169263 0x140426d888f1267)) (q (w 0x1afe38986be926b 0x24e624689378c96 0x1c3c49dc7230d79 0x24fe48a864a927b) (w 0x25062c786350e05 0x250e327892f0581 0x19ca3d3c7a7002d 0x1afc35846358c6a)))) (q (q (q (w 0x1f7c16d884e928b 0x12ac3f64947901a 0x1b2a4a4c7e10fbe 0x18cc327494b9276) (w 0x1af644f86bc929b 0x6e4343871d0ca9 0x9043198670913f 0x189c33b46338c9e)) (q (w 0x732313c6590506 0xe02327c8470f76 0x146c30c47bb8d32 0x1f540e6494f8a32) (w 0x18b432e47d590de 0xf9426f462d8372 0x21be2e585fa8cbb 0x254628a851b0b6d))) (q (q (w 0x1eba4a9c4670935 0x16da4aac80b0126 0x14242b349578b96 0x256e490836492b3) (w 0x1aba4aec129002d 0x257e36587238e46 0x21f20a8c93f02a1 0x14924b0c8770a86)) (q (w 0x172c2fb49638dc6 0x259e359864c92cb 0x18bc4b149698816 0x212c2a188488c5f) (w 0x25ae46386c092c7 0x55a33fc8990cfd 0xf9426d48999272 0x1e7c146878a92db)))))) (q (q (q (q (q (w 0x25be3d185ff0c02 0xc8e19183210f05 0x25c63ff83210ef5 0x25ce3bf83211005) (w 0x55a4bac5350a49 0x227c17649779146 0x1ede3db801685db 0x227e28a851b0b69)) (q (w 0x25e612088e302ad 0x16720f3c1af03cd 0x15624bdc1f703fa 0x25f62cd85990796) (w 0x1ffc3cd81170ef5 0x145c28d85f892ff 0xf241e7859c9303 0x261631886fc9307))) (q (q (w 0x15a24c3c0630ad1 0x160a4c4c229046a 0x114a4c5c51907fe 0x10524c6c3850712) (w 0x9441b3498f8756 0x264e22a84e29323 0x9b24cac8dd0b15 0x116c1c7499783fe)) (q (w 0x266e1d484169333 0x1d624cec4190829 0x19fc121499f831a 0x268e38d86209343) (w 0x26960dc80090ca6 0x17ba4d3c5330bd9 0x24439745c38b86 0x17ba4d4c7f50f16)))) (q (q (q (w 0xb643ac49ab897a 0x8fc3358364935b 0x188c3108008935f 0x188e1e083b28c43) (w 0x17c24d8c0370829 0x104a45fc2bf117e 0x1d62311c4170c46 0xb6c3b349b385d2)) (q (w 0x6bc0f249b585b2 0x26de09684dc83cb 0x1d2224cc3910931 0x49c10a49b985c2) (w 0x10d41c749bb80ba 0x26fe17085ee937b 0x149a4d5c2e11355 0x145428549c183ae))) (q (q (w 0x18c4340450b836a 0x184031856a9387 0x271e1f18416938b 0x272602e805f0ad5) (w 0x17c24e5c2db06cd 0x15c42b349cd8a6a 0x1abe46886ae939f 0x185a318c6310d21)) (q (w 0x18c437e48d18b7e 0x163437ec3670c63 0x274e170875693a3 0x16fc4eac31b0c35) (w 0x27662b8861693af 0x1e324edc2e10eb1 0xb643ad49dd85b6 0x4bc23384e293bf))))) (q (q (q (q (w 0x278e24185e093c3 0xd8c4f2c92b0579 0x37c0a882bc93cf 0x15b4468415185c2) (w 0x27ae09784dc93d3 0x27b630e82b10c2d 0x185a372c9c30dc9 0x120423649c38ada)) (q (w 0x27c62b6861c93df 0x237411f49f38636 0x27de122859c93eb 0x1a6435cc71b0d71) (w 0x1a9e38d86a693f3 0x138a4fdc43909f5 0x175c30d49fd87c6 0x94c128873e93ff))) (q (q (w 0x280e49d86f89403 0xe3a502c2e11035 0x128424d839b097e 0x281e1e183b08737) (w 0x138a504c4a10936 0x1c4c3714a0b88ca 0x26564ca82408dc7 0x2492506c3a7082d)) (q (w 0x104a492c80b0866 0xc943b94a0f80b6 0xd401c84a0864b 0x202c04a89549423) (w 0x284e1e1849a92ab 0x1562480c901093d 0x15662cb859b0402 0xe3a50ac483071d)))) (q (q (q (w 0xd2a50bc4bf0986 0xea42504a19845e 0x28760c985009437 0x127c1fd83c1071d) (w 0x19fc11e4a1f89f6 0x2886265838e8cff 0x178a511c3c3071d 0x28962fb85fd055e)) (q (w 0x17ba513c3570fb1 0x7041394a298962 0x57427f427384ea 0x28ae49386f884eb) (w 0x28b629286e5057d 0x17dc2fd82030aad 0x248e2198922945f 0x19ca4fac9f50b19))) (q (q (w 0x1d3400b46739282 0x250648a82bc8e9b 0xe0400489a30d31 0x9e413e89a48d33) (w 0x6ee0dd80169347 0x16da222c445071d 0x134c27f4a318a0a 0x17e2519c3830712)) (q (w 0xf2427f4a358a66 0xc6c30e4a378a02 0x28ee24186169473 0xe3a51ec1d70ec1) (w 0x412023c1c5008e 0xf0c1d74a3f819e 0x290e48f84f49483 0x1c02522c42b09f1))))))) (q (q (q (q (q (q (w 0x119424d47018da6 0x29261f084de948f 0x1042525c45f09b9 0x12b427a4a4d87c6) (w 0x155426385f6949f 0x17dc10185fa94a3 0x284e50984a094a7 0x1cb252ac92b06cd)) (q (w 0x189c0dc4a5780ea 0x296614e85a30c4f 0x296e301846510f1 0x29760a989370915) (w 0x4ca52fc46509b5 0x54a530c0d1061e 0xa342de4a6381c2 0x684220850094cb))) (q (q (w 0xf2c1e0852e94cf 0x29ae28485b494d3 0x29b630d82350c2d 0x29be15e893f02ad) (w 0xd8a538c32f06c5 0x6742284a739252 0xe241c284fb09fe 0x29de133859894eb)) (q (w 0x13e253cc5430b39 0x29f62468a7b9296 0x17c412285330b39 0x288253fc2e906ce) (w 0x10fc2224a218992 0x2a0645d84f8888b 0x1dc2118a8382aa 0x2a1e08b8152950b)))) (q (q (q (w 0x14d425e88b30be1 0x38425689389167 0x5ac3a34a8994c6 0xe9c2504a8b8e4a) (w 0x283e0318a0e951b 0x1b42547c5770ac9 0x257c20346d18e02 0x24bc361470189f2)) (q (w 0x24fe49f82bc925f 0x24dc0ab4a9182a6 0x54a54ac48b1527 0x10842c44a979502) (w 0x24e649c81529533 0x151c2964a9b81e2 0x2a7e20f84f8953b 0xe02550c1f703cd))) (q (q (w 0x77c54e46a18d42 0x19f254ec1cd0b06 0x16442fb467d9182 0x1b0e36986c29183) (w 0x29c2369c21311d5 0x1a12551c6d50d2a 0xdc24d46858d2e 0xcc2084aa5892e)) (q (w 0xbc20b4aa78826 0x125a554ca1b0752 0xeca1d8caa50762 0x17f21d9c411154e) (w 0x10842c64aab85e2 0x2abe26284fa955b 0x1222558c3fd09b5 0xe5c2c48ab39406))))) (q (q (q (q (w 0x3c40a94ab58842 0x2ae629a8520956f 0x152c29681f90bf9 0x152c0ee852c9577) (w 0x1a7634e8380957b 0x2afe2968039075d 0x23342984ac18a56 0x150c2fb48cd8a56)) (q (w 0x2b162e586169587 0xeca563c3e109b5 0xe3c4918ac987be 0x173c14285b89597) (w 0x12344a584f2959b 0x1a7e34f8380959f 0x16d42de82ab0bc9 0x88e111856e95a3))) (q (q (w 0x1502569c7110bd5 0x7b6290852703da 0xaf24fcc9f90701 0x2a8c27a4ad581e2) (w 0x2b5e2e886169547 0x125a56cc3971115 0xf841c74adb874e 0x2b7e2a1859695bb)) (q (w 0x552570c2e914e5 0xb641b34ae380ee 0x1dc4b4815495cb 0x78e0d781e292d3) (w 0x178a2f0c51b0bc1 0x6cc14a45e38a36 0x8560d88214852b 0xa4a2efc51b0bbd)))) (q (q (q (w 0x146c47842938366 0x179628d85e491e3 0x156a2abc5170aad 0x14642c1455b8a2e) (w 0x23ee0d988fa8b07 0x14f24f1c51b13c5 0x144c2e4453d8a1e 0xe661bb83988b93)) (q (w 0x8321edc37907b5 0x143c29f420d8352 0x150628785408a7f 0x1162141c1ab0505) (w 0x69c0ed445986f6 0x141e0d6850683b7 0x2572573c9db109d 0x6c44dd495d8fa2))) (q (q (w 0x29662898a589377 0x2254ec00f1539 0x18ac00446298c52 0x2631280088c57) (w 0x6e2312c6530371 0x195c0dc46538caa 0x195e32c81b88cab 0xe020dcc65b0371)) (q (w 0x1c7c30243818d36 0x196e39086048cb3 0x18fa302c7190c09 0x1bfc31c463f8e26) (w 0x18ee34b863a8c73 0x1b5a320c6970c81 0x1c6c35146978e36 0x18f638d863c8d37)))))) (q (q (q (q (q (w 0x197a321c71b0c85 0x1c6c331465f8e36 0x181638d86048cc7 0xe02329c71d0ca5) (w 0x1c3436c43818e3a 0x2638680088d47 0x1a7232ac70d0ca9 0x1bdc36d469d8e1a)) (q (w 0x195e37b86568daf 0x18a2355c6c90d55 0x1b2434f46298d92 0x18de34586368d3f) (w 0x1982323c68b0c8d 0x1a2c33446618d16 0x19ee345867a8cd3 0x5a315c68b0c55))) (q (q (w 0x6fc00b41af835e 0x6d60da8016837f 0x5a0d8c1b1002d 0x6f400b41b38366) (w 0x1a2e3d98016837b 0x5a364c787002d 0x1f3400b46d98f8a 0x1bde3e480168db7)) (q (w 0x5a37fc76d002d 0x1cac00b470d8fa2 0x3e00781cc802f 0x732009c0130399) (w 0xdf42834015802a 0x6ac52c41cd8a1a 0x143603089868a0f 0x2a22389c1791509)))) (q (q (q (w 0x146454e471982ea 0x1c764b585208e37 0x23ea38fc1e10525 0x3c0d942c7858e) (w 0xc841b147218026 0x15623b6c2e90e57 0x18c42c647878afa 0x18a433c47b386ca)) (q (w 0x17bc49e848a8f8b 0x16dc24085bc8f93 0x1f464b381548f9b 0xcb43164987881a) (w 0x2a162e68ac294b3 0x1632544c1e1035d 0x6742804a9d930a 0x17c2575c44115d3))) (q (q (w 0x2bbe1b38aed914e 0x166c2cb82450a66 0x1f463e8840895e3 0x28c2579c077084a) (w 0xcd430e4a3184ee 0x2bde1fe861c95eb 0x18742df831b14e5 0x44422a84dc95f3)) (q (w 0x297257ec48b15f7 0x13245424aff81c2 0x1f2607287c8950b 0x101a580c89506c5) (w 0x186a581c5890d5e 0x8b42c14b058902 0x2c262b28b078ad6 0x122a585c0d9093d))))) (q (q (q (q (w 0xb843e44b0d81ca 0x3840b88a948f93 0x275c2f74b0f8962 0x1a543878b1186c6) (w 0x14f2589c6c51276 0x137a58ac6530dda 0x2c660888b1787c6 0x17ba58dc391138d)) (q (w 0x298a58ec2bd0b4a 0x44426f4b1f82e2 0x185a591c3d71643 0xf5c26d4b258bae) (w 0x2c22594c455164f 0x150c5604b0987c6 0xd9c318858e9657 0x2cbe22d849a965b))) (q (q (w 0x1782598c2b10c39 0xcc2504b338562 0x185c599861c966b 0x2cde20c85969667) (w 0xe62521c1871485 0x7d429e40218042 0x2cee1a2861c9673 0x2cca59ec38909ad)) (q (w 0x6341b14b3f9476 0x2d0e2a2852a9683 0x2d161e283c10b2d 0x2d1e2cd83cb0b31) (w 0x862048021080d 0x15925a4c50915a1 0xa842e44b4b8a12 0x11742da4b4d8be2)))) (q (q (q (w 0x2d342f54b4f8ba2 0x2d462e985b6969b 0x743154b53850a 0x2d562058407009e) (w 0x122424680c108b1 0x11645aa86ba96af 0x306244848d0182 0x4945acc3e909bd)) (q (w 0x17ac59c85ee96b7 0x2d761aa82149673 0x13be34e86c709dd 0x15cc363c3e10ac9) (w 0x101c02783da96bf 0xf0c26b4b618816 0x3e42dc84a10906 0x163c1fc822296c7))) (q (q (w 0x1bc2111c5350b12 0x243c27a4b658c5a 0x8a410a4b6786c6 0x2dae0928a0a96d3) (w 0x1ab25b6c13116b1 0xf5c2044b5596aa 0x137c030856a96df 0x14b25b9c3e916e3)) (q (w 0x18725bac531078a 0xc845214b778616 0x15c446c89d89487 0x1b743558b6096f3) (w 0xe4406c84a096f7 0x2dfe1d6849e96fb 0x125a59ec3831679 0x245c0a94b81968a)))))))) (q (q (q (q (q (q (q (w 0xf241e788fe922f 0x2e162d182bc9707 0x2e062b88b831701 0x2e1e2e982890b6d) (w 0x2e2626f80d308d9 0x2e2e1c483e1158e 0x12225c6c4450a01 0x83c2c14b8f88aa)) (q (w 0x2e3e49d8b8e9723 0x2e462b58b910ac9 0x2e4e5c684bf09fd 0x24425cac3d709bd) (w 0x15dc59949119706 0x2e662be8b32972f 0xd8a5cdc5450a15 0x3ec5bf49d793ae))) (q (q (w 0x2d8435387ba973b 0x14ac01c81e2973f 0x17f41648ba18a5a 0x17e25d1c52d1576) (w 0x15cc2b24ba5859e 0x2ea62a7838e974f 0x2eae26384c1071d 0x15ec5d6c0610429)) (q (w 0x14aa5d7c5650ad6 0x3fc5bf4bb18a92 0x14ac1e18ac09767 0xe142a78a24976b) (w 0x2ede2b98596944b 0x18725c4cb8909b5 0xe3a5dcc5791312 0x48c26e4bbb8aee)))) (q (q (q (w 0x2a3e1f08a8e977b 0x2efe2bc833d0c39 0x2f062ec83390c35 0x2f0e0ba80e114f9) (w 0x2dde524857716ed 0x18ac3564bc59756 0x2f2603b8976978f 0x15e45e5c3490c39)) (q (w 0x2f3e2a58aaa979b 0x15442cc81ff0bf9 0x111447f4bd18ae2 0x2f5620c859c97a7) (w 0x2e825dbc445176d 0x11ac2de4bd79576 0x2f6e2848ba297b3 0x34416183150525))) (q (q (w 0x37c0a94bdd854e 0xe0c1c484ce97bf 0x11945588baa97c3 0x2f1c1ed4ab1958a) (w 0x13c00e837f08ae 0x222c20580c10912 0x2b3c36587231276 0x1862279c42109e6)) (q (w 0x15f45624acf8afe 0x13ea5e3c45f071e 0x8042ab4be38832 0x2f9e2b9838e97cb) (w 0x232a5f4c3a70a55 0xf745c44beb88fe 0x2fbe1ef838e97db 0x28ba5f8c22d0429))))) (q (q (q (q (w 0x232a517c3850bae 0x12b45864bf38902 0x2fb61c48bec961b 0xe3a592cb25071d) (w 0x1742094b97972e 0x2fd61f3856b00bb 0x15c45c18a3b0999 0x2e9e1ef8ba6899b)) (q (w 0x18b2388c71109e9 0x148a12cc25904ba 0x55a29bc53703a6 0x106447f4bf781e2) (w 0x2fee231838e97f3 0x162a5fec03103c5 0x16d25ffc533048a 0x34426e4c0188ca))) (q (q (w 0x30161f184129807 0x126a603c3e70825 0x16d2604c46901f2 0x4bc2714c0b8b9a) (w 0xf7c4504c0d88d6 0x24741fe85969143 0x1042607c42f0a86 0x10bc4de4c1187be)) (q (w 0x2f6e2a18bda937b 0x16d2564c3831591 0x28ec1c74c1388be 0x167260ac5711706) (w 0x172c4ec4c1783fe 0x29de2a38a769833 0x186c2dd830f09b9 0x1c22187c5d108be)))) (q (q (q (w 0x1b4427c4c1b8d3e 0x267260fc589183b 0x118426e499d8722 0x2ef62358bbc88c3) (w 0x3086240848315b5 0x308e06980cb1519 0x13e2612c3e70429 0xe245cc4ad395a6)) (q (w 0x2ec61ce8bb09733 0x2762613c3ff071d 0x1b442c74c298b5a 0x1052368c42b148a) (w 0x17642fd439f873e 0x30b624185f89857 0x29ba617c5f30c2d 0x174c30d4c3181be))) (q (q (w 0x30d62e986189867 0x30be2be8c2f0b2d 0x178a61bc2f50bf9 0x14242db4c398906) (w 0x30f628488cc9877 0x30fe01a80cf035d 0x832620c3a9093d 0x138a621c6250cc6)) (q (w 0x2a8a622c3e308d6 0x12c43a74aa389da 0xba43f64c478fda 0x312e0c0874e9893) (w 0x233a626c5090ad5 0x286c1d4849f08fe 0x314630087d6989f 0x2d9a629c43d0825)))))) (q (q (q (q (q (w 0x8fa5b3c4bd05d2 0x46c3154c558cd6 0xca41b14c578232 0x9343124c5985ca) (w 0x9340dc4c5b848e 0x4c3d34c5d848e 0x317e00787e5002a 0x16d2630c1750e9d)) (q (w 0x1872631c48308fe 0x3843a74c65867e 0x31a62848c6298cf 0x186a635c3ff0ad1) (w 0xd443ec4c6d8552 0x252c45b4c6f8f12 0x137c06984da9297 0x31ce1a3861a98e3))) (q (q (w 0x226263ac3510f11 0x120c269489981c2 0x31e64af840898ef 0x1346268838509a9) (w 0x317a26acc1b1699 0x10ec2804c1b8fca 0x94c29a8aee98bf 0x17c4461852495df)) (q (w 0x8bc119861c9187 0x23c04587a698f7 0x2d2c2848b0698fb 0x31fe1e7838e960f) (w 0x32062848c69176a 0x320e14485cf0b6d 0x412642c22f0b35 0x18042e441058022)))) (q (q (q (w 0xa7433c87090506 0x101c1f885888cf3 0x1be437386b5083a 0x6143b547098dc2) (w 0xea40478414990f 0x322e1ff8bf49913 0x323624b8c3f093d 0x14c429981cf117d)) (q (w 0x19cc1204c8f8a56 0x32461fd844e8ce7 0x6ca496c92d06cd 0xaac1494c93819a) (w 0x105264ac5bd0b6a 0x119c50449019202 0x326645285ec992f 0x16f264dc4650b79))) (q (q (w 0x327623285b50556 0x16f264fc21b1349 0x32762328c9d0526 0x78a496c2d91259) (w 0x3286295853103fa 0x1ce24efc9df0fc1 0x2544c744318862 0x15ac5f88564931f)) (q (w 0x328e1e7852e97e3 0x32963ac80f70e99 0xe3a653c3a70a61 0xe9c6504ca98742) (w 0x32b61f1856a9957 0xf5c657c56d0ad1 0x32ce4c0886a9963 0x24b265ac6630c49))))) (q (q (q (q (w 0x9fc15d4cb784a6 0x2b961298ae49973 0xe9c50689011519 0x19ae335823c9203) (w 0x127a65dc3a70a5d 0xaea65ec3cf078a 0x281a65fc68d124e 0x281e250849b0066)) (q (w 0x14c2660c4a31171 0x127a661c0310066 0x48426f4cc58742 0x4160058104998f) (w 0x1632664c207195d 0xd5c3f04ccb8832 0x333e0eb8856999b 0x1372668ca4b071d))) (q (q (w 0x150c2964b05960a 0x2f5c0fc8c2c99a7 0x328a616c52d1742 0x260c5f34ca3873a) (w 0x19c03489a497cf 0x1a62a7859680cf 0xc4c2b385790e41 0x17dc47d82a70a2e)) (q (w 0x186a66ac5fb14a6 0x335e2e585b7060e 0x23ec0e58c7f0bf1 0x335466b8c7f8526) (w 0x172c2db85b501aa 0x335e2bb861699ab 0x1c842bc833d0c31 0x17dc47d82a70a2e)))) (q (q (q (w 0x335266cc5fb14a6 0x35466b8cd918c6 0x33562e585b70b6a 0x7040ff859d0b05) (w 0x223c1e785f905ee 0x159c2b58519071e 0x31fc1898c83069a 0x16dc2da80d519aa)) (q (w 0xff42b54c7f98c6 0x180443e4cd98ace 0x18044204cdb9002 0x25a6212896899bb) (w 0xeba66fc6011039 0x2c5fa8ca10922 0x15cc2ab821519c3 0x71c0e1838307fe))) (q (q (w 0x35466c83130526 0xc4c47d85f90d8e 0x16d406a8c7f19b2 0x21c39446c78b6e) (w 0x1d439a4c7f80f2 0x163a671cc7f0f22 0x108460f4ce5884a 0x333e66787e0983f)) (q (w 0x31e62108c7909f1 0x1cc2673c0f10915 0x33a6407878d02f2 0x1fd43c881170ee9) (w 0x1e7408b877c99d7 0x13b427a4ced9002 0x33c606f897699df 0xbda679c5750acd))))))) (q (q (q (q (q (q (w 0x17ec15388fb069a 0x16d406a86c714a6 0x3c453742a78b6e 0x33d621084088d8f) (w 0x20ec43883970819 0x33e6129880a99ef 0x19467dc06109bd 0x18be31786b099fb)) (q (w 0x1e3267fc39715b2 0x1d22680c80b010e 0x18a43334d03895a 0x4c00786da8ccf) (w 0x3c3d54d0590ce 0x341e00a87fd0026 0x1e6400780130d91 0x1eba684c799002a))) (q (q (w 0x204c0078013002a 0x1c4638885ee9a17 0x14c2686cb75075d 0xe5c4064d0f8a12) (w 0x14242964d11902a 0x345637085229a27 0x177a68bc5790acd 0x15d44be45df8c3a)) (q (w 0x11142ce4d198392 0x62c21588b29a37 0x347e39184089a3b 0x2822690c5710b31) (w 0x172c30c4d2388d2 0x349e1cb87dc9a4b 0x34a624d8aa50201 0xe3a695ccbf06c1)))) (q (q (q (w 0x3422696c441088e 0x15d42b44d2f845a 0x34ce25e87489a63 0x13da227c389089d) (w 0x14d42c54d358842 0x25ea69cc2531a6f 0x154c296852b0782 0x98c1348d089a77)) (q (w 0x12244a284069a7b 0x308661089bc928b 0xa2469fc7cd071d 0x18043cf878b16be) (w 0x27626a0c7990bfe 0x1e8c598c5711662 0x150c2cc4d419a82 0x32162bf8c849a87))) (q (q (w 0x2d1a6a2c57f0c39 0x351e2bf8d45045e 0x17446a4c6030f3d 0xcf43c584450c2e) (w 0x352e3cc857f0c3a 0x1e246a6c2d90e91 0x352c6488bb89a9f 0x12ac5694d4b9a8e)) (q (w 0x25f42df8c210f26 0x106459286170f42 0x10e43ca8799085e 0x60c6a585990a66) (w 0x1dac11781c10e52 0x18741a1878d0692 0x4ca610c57f1a8e 0x34cc5694d4b80c6))))) (q (q (q (q (w 0x16fc3d085990a66 0x1e540c38b250c2e 0x1e34610844b0886 0xd2411783430ed6) (w 0x1e6420c8d470c3a 0x154460b4c218afe 0x351e0c68748982f 0x13e26a8c44509f5)) (q (w 0x2cde349890d166e 0x61c59b8d4d06c5 0x187418d833f0ed6 0xd4c25187890ae2) (w 0xd343c64b378aa2 0x10fc6174b37966e 0x1e6459b87951442 0x2cde5e08d0917a2))) (q (q (w 0x2cdc3c585cb1a91 0xab430d4b3794a6 0x15c430c4d538bb2 0x354e6a985fa9aab) (w 0x2cdc6848d578bb2 0x2cdc2f989d8966f 0x63c48f84f89ab3 0x28ec18d84450f2a)) (q (w 0x106425187990c3a 0x99c2ca87290f1a 0x165647f82451a7a 0x1b5434a8ba506c5) (w 0x17e248fc18d09f2 0x247c3c68ba585ea 0x1e542eb861b0636 0x15f4510838f0e92)))) (q (q (q (w 0x128c3cc85950b32 0x342447f83c90832 0x17e22cacd59166e 0x16542ec861b055a) (w 0x11241c745959ab2 0x2cde09384dc923f 0x1e2a6acc6010f45 0x6043a44d5b8c02)) (q (w 0xf0c4574d5d8ed6 0x445f84d5f879e 0x34246b0c1dd0526 0x16d42de85cf0da6) (w 0x33f43644d638a12 0x33843644cfd81aa 0x173c68481dd08d6 0x33646b18cfd0b6e))) (q (q (w 0x2d2c2bd83ff0a12 0x1e64634838f07be 0x16d467e85b699c3 0x17cc670852c99fb) (w 0xe741d5850919fa 0x33f655d8d0899c3 0x322a6b2c5090b9e 0x322e1f38b4b0a12)) (q (w 0x33541428abd1a11 0x1b241f38c8b160e 0x35942db8ac301aa 0x322e1d5850919c2) (w 0x2d2c36483df17f5 0x1e64645822d0422 0x1b225fdc39d0756 0x33641f3838f08c6)))))) (q (q (q (q (q (w 0x14243cc8bfb0ad6 0x14b2231c39d0756 0x15ec6b18d090a96 0xe3c66c83df1696) (w 0x118c2da85cd0b9e 0xe741d585090f32 0x11ac5fa86c888c7 0x2d2c1ff857715a2)) (q (w 0x14243cc838907be 0x151c6b0852c97eb 0x2c1c11686d31a12 0x2fee2848b4b0ad6) (w 0xe3c645c45f1195 0xeac1ce846317ea 0x26e42f644638f32 0x2fd606a8c029373))) (q (q (w 0x17542e8896f0525 0xf841c7845f0b6a 0x1e645fa86c9074a 0x25be18980650a12) (w 0x2fd61d684690d91 0x2b741d2846b0d91 0x1944b785bd0f9a 0x1b224b7c5090f32)) (q (w 0x902670c46b07d2 0x22242068d619226 0xa4c057834d18fe 0xf5c00889c900b2) (w 0x16460186c880b3 0x1e7468481f703ba 0x2b4415585710af2 0x73c67085b50b7a)))) (q (q (q (w 0xf041d283c716ea 0x1e441c88799070a 0x14244b7856708c6 0x704679855a80b3) (w 0x1b241d6871b1582 0x16d42ea85d11806 0x159c23183e908be 0x336402c838f0f9a)) (q (w 0x166284879912de 0x2d3c2da85d517f5 0x14241c487cd08ba 0x25bc5dd8ad092df) (w 0x14243cc83ad17ea 0x1c6a4b7c0591696 0x117c2da85d50ba2 0x12bc34e4bbb8712))) (q (q (w 0x2d8424486a9094e 0x162437c87231276 0x11540578729084a 0x1e742ad8ad10402) (w 0x2d7c20083ff0aee 0xb45dd838f07d6 0x2b041d785331986 0x1e5c3c787990f26)) (q (w 0x1e8423187910722 0x15ac5a5822d0ada 0x25ba016c50900b2 0x15ac0168a0b00c2) (w 0x2ba016c50900b2 0x90c11e8ce3048a 0x10942ce879c875f 0x2bc3948c7f0816))))) (q (q (q (q (w 0x16dc2e98d5892df 0x7dc6848ba1050a 0xebc33886b512de 0x272410980570f16) (w 0x2d2c11687910722 0xf0402c856b040e 0x73c23183c7078a 0xf1e284802d16ea)) (q (w 0x11ac2de80d109c1 0x1f2625887c889c3 0xe941e384e10d91 0xb62848059005a) (w 0x2d2c2b5822d19f9 0x14241e183a519c2 0x34ba02cc02d0b9e 0x2b0466c8b4b0a96))) (q (q (w 0x2fd402c838f15ba 0x173423185090f32 0x358a02cc02d0b9e 0x34242a5852d0072) (w 0xb42848b4b045a 0x1e641c78cd907c2 0x142401685cf0b9a 0xe944758d5a878f)) (q (w 0x142402c85bd078e 0xa1415340598f46 0x138628483c78b6e 0x17ec5f88c6915b9) (w 0x16dc06a82930586 0xa9a5ddc5090b6a 0xe942708bbb051a 0x16d42db80d50d92)))) (q (q (q (w 0xb4284879900b2 0x15e447e895880b3 0x16dc1428abd1a12 0x138628485cb19aa) (w 0x16410883e90ad5 0x3424284802d09c2 0x14240168285157a 0xf0c2a48bd68b6b)) (q (w 0xa4c3698cd9071e 0x14243cc85cd0b9e 0x138402c80110016 0x16d415385b5005a) (w 0xeba153c02d0a12 0x7dc0fd896f1226 0x8b402b8d091316 0xebe0e78791040e))) (q (q (w 0x1640058ce10ad5 0xa9c2de802d09c2 0xe441d745b58a12 0x1945a589c908c6) (w 0x844684854b0a5a 0x173c27080590b6a 0x142401682a70b6e 0xe3c4c18aba875f)) (q (w 0x14b40fb83af0ae6 0x8445a58d090a96 0x1f342e785b500ca 0x138402c82a70b6e) (w 0xb62848799005a 0x1662b98545071d 0x1642ad8383160d 0x1f342e782a78ba6))))))))) (q (q (q (q (q (q (q (q (w 0x328468482850b6e 0x2c03282111696 0x142429881fd0f32 0x852108c02d115e) (w 0xa2410a43af9906 0x175415344638b6e 0x158468483af08c6 0x14c40fe8799045a)) (q (w 0x84401688af0a12 0x16d61a98214854f 0xa0c33a8c5b0479 0x1a1415f82bb017e) (w 0xb6c2f687170c6a 0x1e5c3c2834d0f1a 0x14cc2cf821505f2 0xa5c10381cf115e))) (q (q (w 0x16d43c487a10b7e 0x8440e383af08c6 0xebe284802d0a62 0x354231c71f0d91) (w 0x17942a48adc8b6b 0x1e642da85b70f9a 0x83c1538b4b0422 0x7f41d78d090c0e)) (q (w 0xb445785090a62 0x341478ca08b6b 0x2f64231c53108c6 0xebc684820f0422) (w 0x22bc284853103fa 0x30842cd471f805a 0x19b445289b891fb 0x1e243948255047a)))) (q (q (q (w 0x1b2466181e1015e 0x156c38f83cb07a6 0x172c3d088fd0f3a 0x16f42df85b50f46) (w 0x8ac10784630b6e 0xa9c1d78d09044e 0x73c29982070422 0x22bc284853103fa)) (q (w 0x1c2c2e44211805a 0x17b4125862d096e 0x1c3c2c588f30be2 0xaec3408927130a) (w 0x1e5c3c2874905c2 0xa143c48531039e 0xa5c2e985b704ee 0x15e43d0879d1a12))) (q (q (w 0x167c30384e10ae2 0x22bc29881fd0a66 0x8442b3856d005a 0x9544ca42858a12) (w 0xf9c057872919c6 0x22bc29984631392 0x15ac0168531039e 0x142410885670ada)) (q (w 0xb5416f8cb4854f 0x90415d804d041a 0x1c0c31a8685047a 0x2bc39482550b16) (w 0xa343c48ca11986 0x16dc13b82a705f2 0xe141e583d30bca 0x1e5c3c287a10ab6))))) (q (q (q (q (w 0x14c40fe81cf0a66 0x1e742b6802d115e 0x8dc1198217038e 0x159c1428cd90b06) (w 0x304a10bc5090422 0x85c2a4838f0b9a 0x336401688af0f32 0x342210bc5090422)) (q (w 0x85c2a28cf31a82 0xb4457853103fa 0x1e2a016c5090422 0x12c43a842119ab2) (w 0xf2c2ad4217900a 0xa3625588de850b 0xa343b384ad10b9 0xebe4648842854f))) (q (q (w 0x118e1c2838908a1 0x12de15383af109d 0x13863ab84ad1061 0x16d624b83c50761) (w 0x187402a840100d5 0x3422200c143028e 0x1e7a38fc26704c2 0x120c5f34799805a)) (q (w 0x1d22464c5fd0bf2 0x5a45ef48df81ca 0x125c1e285fc92df 0x25ae4b58526932b) (w 0xf6c10686690d59 0xd4c1ab878a9373 0x1ca40c78794957b 0x15dc30e48e791ce)))) (q (q (q (w 0x1fa421087dc9777 0x140e50b850297bf 0x1f7a5f3c0870fb9 0xe745264bf598ce) (w 0x300e2ee838e97f7 0x71c4c583ff0c36 0x186c1ff8a149317 0x187250ac3c90c3a)) (q (w 0x65c2804c218696 0x239e4738ce898cf 0x1c82146c28d075d 0x168c33c43af802a) (w 0x1c8621a80688cf3 0x1621c3c3871449 0x131c4ca40598a32 0x227e44f8ad0932b))) (q (q (w 0x2f0a1c6c38d145d 0x70468c4a25895a 0x262e28c898a945f 0x26604c800b0135) (w 0x26e081800d020d 0x102a081c18d16cd 0x41e1cb842300f2 0x2b4642f816f0f05)) (q (w 0x16da5b3c7fd1a0d 0x2cd25e1c7cd0bca 0x340994b35805e 0x37c3a84c838016) (w 0x2afa674c7d719c3 0x1d1255fc8af0a12 0x149267ec8410846 0x1b7c0e64d07872e)))))) (q (q (q (q (q (w 0x145c28c85989a33 0x21041cb88769a5f 0x356e0c087729a83 0x358e2968b750ab5) (w 0x10943ca81a10e51 0x14d44414d658842 0x19410a4d6790ee 0x8526b4c5670aca)) (q (w 0x25645a58065044e 0x1ce03980a49ad7 0x14fa6b6c3730c31 0xac42fc4b6596ca) (w 0x1ce421288328563 0x35c629a87a09adf 0x160a6b9c18b0e91 0x21fa6bac56719b2))) (q (q (w 0x186a6bbc8730a6a 0x543864d798696 0x21ae435800f0026 0x188a686cd0d0a61) (w 0x23f26bdc00b07ce 0x120424d48fd8afe 0x35fe06581009afb 0x1d2257ac57115e9)) (q (w 0x177c5674d818962 0x540da4d838afe 0x361628a800f0026 0x178a6c3c015035d) (w 0x109441e45e38902 0x195c3444d898e82 0x1a2662387de8caf 0x2a926c5c5350bd9)))) (q (q (q (w 0x44c3154d8d88ca 0x49c26f4d8f822a 0x177e2ef86189b23 0x364e1e583c90bf9) (w 0x34326cac0cb0d91 0x14d42914d9783ba 0x366e1cb87909b33 0xeca060c3970181)) (q (w 0x17fc3cc43b387c6 0x12c407288be9b3b 0xbcc6c248bf85c2 0x36125d2c5f9174a) (w 0x288a6cfc2ef05e2 0x2f5e2a18bd7185a 0x30b603080651415 0x329624380fb1949))) (q (q (w 0x368600a800f0361 0x54009800f0f6d 0x75c3ee4da3906e 0x18542cc4da59072) (w 0x28542ce4da78bf2 0x99c2a88da98bfa 0x32cc6d44dab838a 0x15f430e4da98bce)) (q (w 0x153c30d85d7071e 0x36a62f38cb31b52 0x164e30c85930bf1 0x36a244dc89b0481) (w 0x150c5d045938b26 0x36be0d889ce9b5b 0x361400a8013001e 0x164c28d85d91b63))))) (q (q (q (q (w 0x164e6d482611b56 0xcd46d4c60316cd 0x36141d789571a0a 0xd0c2f38cb3002a) (w 0x17e2659c5930682 0x110c1c74dab8b96 0x99c2a88da69b67 0x36ba2c9c5931966)) (q (w 0x164c17982f51b0a 0xbe410a89ce9967 0x164c17982f51b0a 0x1ff419a86189b4f) (w 0x32cc007851b1b4e 0x15c42c982f505e6 0x145c6b68d209967 0x15c465980130a36))) (q (q (w 0x32ce2c982f305ea 0x5428b83730b31 0xbcc17a85711966 0x5428d86190b26) (w 0xbd417985711966 0x17d456743738b26 0xd0c13085930b32 0x20f21b9c57106e6)) (q (w 0x37c3ac459380f2 0x75c51645f581e2 0x5400787be945b 0x6043924acf8026) (w 0x3843fb4185830a 0x2fd2659c7510f16 0x37c3b04bf58bea 0x5d439c4d6d83ae)))) (q (q (q (w 0x4c00b4da782e2 0x215642a8ace9b5f 0x25e2567c0151a09 0x244c2044d0583ae) (w 0x75c43a4913847e 0x10f42ce4db58fda 0x36e623284dc9b6f 0x36ee1e083c91109)) (q (w 0x22f669a80871179 0xe5c6dec0870819 0x370607882be9b7f 0x90411e804d193d) (w 0x371608b896e9b87 0x1bf612986fd1a71 0x148a6e3c66b06c1 0x28c22d0c5ed0b42))) (q (q (w 0x17b447785230b7e 0x28c645289150dc6 0x148a6e4c20f1a2d 0x94c1b246e58dca) (w 0x37360b9875a9b97 0x373e16c817306c5 0x30da6e8c27d0581 0x21c4194c378a96)) (q (w 0x375604389789ba7 0x25da6ebcdcd101d 0x1c2a6ecc25100ea 0x186c428467b8cf6) (w 0x146c28b85f68e17 0x280444488169bb7 0x377e0ff826e9bbb 0x37863b081730f35))))))) (q (q (q (q (q (q (w 0x378e16c89e515c9 0x2c26f2c3970815 0x552058c2370466 0x1d43c9423780ea) (w 0x37a61f188309bcf 0x1a7a6f5c6951681 0xba45a04ded89ca 0x29661948a589bdf)) (q (w 0x17c26f8c8a706c1 0x13943504df3896e 0x12e454f44e589d2 0x37b62748dec953f) (w 0x76a6fac9b306cd 0x37de11e823f003e 0x1e4a6fcc21f110d 0x49c58b4dfb97ea))) (q (q (w 0x17b4309858a9bfb 0x37fe0b987588c27 0xe3a700c06f1809 0x37e46fb4e0396ea) (w 0x1a8434f86610dea 0x14ec29c84b307f2 0x163c2c684f909ee 0x1a443498985121a)) (q (w 0x76c000820c8a77 0x15be1fc856e8cc3 0x1c3c37ac9ab0eb1 0x37e61f18c709bef) (w 0x29ca702c1f71741 0xf8c5534e07896e 0x22e0458c069c13 0x17e2705c11b0c41)))) (q (q (q (w 0xf7c2b44e0d8a86 0x1672708c5731c1f 0xf842b44e138896 0x28a70bc5731c2b) (w 0x97c672406780ce 0x386e54284449c33 0x45c3bb819f1205 0x2b2270ec8470222)) (q (w 0x27946e74e1f885a 0x1f7c3ac8bf505b2 0x3886076862093cb 0x1632711c5471a41) (w 0x3896348898513e2 0x21224d3c5bf134d 0x54a61dc5351876 0x2502713c6490606))) (q (q (w 0x25060a9864b05f6 0x2eec1c74e2985fe 0x38b671382bc9c57 0x2792717c92309f5) (w 0x38a46e7868d1c4e 0x1f7c3ac82d917ea 0x279640687f70f26 0x389e27f8a150a01)) (q (w 0xaea714c6031099 0x37fc4f24e31839e 0x27624f2c80d0f26 0x120c30d4e338b7e) (w 0x38de2e5861a9c6b 0x349271cc3430c9d 0x3496301884d0af2 0x137a71dc41915bd))))) (q (q (q (q (w 0x38f61f18bf10256 0x3d401281cd0a4d 0x9f462d86970c7a 0xaec15f8cb904f2) (w 0x2e9c5eb4cb983ae 0x15025ebc509115e 0xee629185270772 0x15063fb860110a1)) (q (w 0x2fc271fc26b1b6d 0x33ee2848c4d19f6 0x18940e681f30a45 0x20431586210dbe) (w 0x75c11e824300f6 0x90c15c81589c83 0x382e08c8e0a8573 0xee2710c0e71c41))) (q (q (w 0x7444d143b9839a 0x756104820b03aa 0x14da721c06f0481 0x9f44d1862b1a32) (w 0x3904123823c8a6f 0x23bc13c827d0602 0x1a3445889270dc2 0x75c0bd83630c06)) (q (w 0x212c71989aa9a33 0x229411e82531972 0x1a3c45889270dc2 0x208468c81d70d1a) (w 0x32e642287b91086 0x4845a38a4919a1 0x61c42587770ae2 0xd841b1824504a6)))) (q (q (q (w 0xc044774e33908e 0x38cc3468cb9124e 0x34643c98603109a 0x2114410884f128e) (w 0x75c40688430f72 0x34844254cb98fbe 0x2f1c2a78d209a33 0x211c12282531096)) (q (w 0x14cc1678daa978f 0x1b8c34685231c66 0x2f1c11e866d1162 0x9dc18085b913ca) (w 0x172c3ef81d71086 0x180c4268cd50a0a 0x1fdc2a0880d1972 0x94c60c884a978f))) (q (q (w 0x39044d68d2a9c83 0x32e4301884d178e 0x15043ef87f703ae 0x18f407a4bc7901a) (w 0xafc4d58c5b003a 0x249c452823d0486 0x38cc346868f1162 0x16dc4f285bf0292)) (q (w 0x9dc13c827d0602 0x15043ef87b9108a 0x213442485091086 0x2f1c42789470c06) (w 0x1e4a07ac7f7101a 0x18f61b18e3302f6 0x249c3ef80f511dd 0x180c426863d0d1a)))))) (q (q (q (q (q (w 0x210c4068947109e 0x304a07ac7f70a82 0x73c5ba838f0ba2 0x142454780f50c7b) (w 0x1fdc4238603109a 0x3d65e388490a82 0x3352609c57d071d 0x180c4268cb98a12)) (q (w 0x1fdc5e3884901ea 0x269c29640f58a82 0x23ba5e3c5090b6e 0x28ae0eb8d391456) (w 0x73c33fc67f11dd 0x28ac424850916ea 0x15dc425838f04a6 0x18742e8856d0ae2))) (q (q (w 0xbec17e884d0c36 0x1f7c423884f0c06 0x1fdc07a831b0a82 0x172c4264a2b901a) (w 0xc6c51586030e16 0x150430387f701ea 0x1c2e1a8879281eb 0x91429985351a31)) (q (w 0x7401282410a4a 0x28ae1a08e38804b 0x166c5a38ad71b65 0x92442587370ae2) (w 0x92612288470496 0x25f268cc07b0e15 0x7a4127884b0ae2 0x9141248d191346)))) (q (q (q (w 0x2084121823d003a 0x14743dc8847108a 0x99c6904db383ae 0x38ce29985351096) (w 0x28ac32785711869 0x38ce29a8e331096 0x12cc36b87070b91 0x148c2f685f1039a)) (q (w 0x212c1308d208e0f 0x38ce29985351c66 0x38e645286e30e0d 0x36ce0eb8db3057d) (w 0x249c463870f0e0d 0x38e43368db30d02 0x75c426884f0c0e 0x38cc18089db04f2))) (q (q (w 0x210c07a8603109a 0x1f7c42787f70a82 0x249c3878df284f3 0x38cc3ef81d70576) (w 0x213c3fb8603109a 0x2b9c13c854101ea 0x151442542798fbe 0x1c1e0f4824f1742)) (q (w 0xafc68c801d1345 0x276e3dc88451042 0x1c1c4ed89271bed 0x1424121823d0492) (w 0x1bd2383c7df1092 0x1f7c383866d114a 0x211c2848a8f071e 0xe7441846f59092))))) (q (q (q (q (w 0x1c1e00c80851942 0x12403f8de917e1 0x8f412487071346 0x1ee442288210486) (w 0x1f341c787df0fee 0x14242a08a8f04ee 0xf8c67d4707908e 0x5644edc0871062)) (q (w 0xadc3838671129a 0x1f342df86f505be 0x9dc18183010b6e 0x142442185410fbe) (w 0x213442483510f26 0xade07a87f70c06 0xaec71082d50c49 0x1adc328868502b2))) (q (q (w 0x212c418824f19ea 0x31344e783d707c6 0x924103820b060a 0x211441082410486) (w 0x213428488430f72 0x2fd416042498c06 0xadc124866d122a 0x276c42785410fbe)) (q (w 0x212407a83510f26 0x1fdc301884d04f2 0x21242848a8f0c7a 0x211c301884d04f2) (w 0x18a2124c5410fee 0x193a13cc08100f6 0xbcc17a8a2b1a4a 0xe3c5f58830856f)))) (q (q (q (w 0x15b42bb86f91532 0xf3c2918ac50dc2 0xadc4378dab0a66 0x32e4282884903ae) (w 0x212c301884d19aa 0x1fdc423824906e6 0x3d442185410fbe 0x926104823c81eb)) (q (w 0x166a31ec5d10c35 0x1cdc22586f58ae2 0x91412982511096 0x14dc01282be8e0f) (w 0x82445889270dc2 0xd846e3868d0416 0x1ee442288210e0e 0x112c280402583ae))) (q (q (w 0x1c1c6f88bc68413 0x14242e88e028417 0x2b9e2258ae88a6f 0x15c437a8ad70889) (w 0x28ac61a864e978f 0x15c45e3826104ce 0x68462f4a2b908e 0x34665fa82bc99f7)) (q (w 0x82a692c4390b39 0x946e38849039e 0x180c42682770602 0x9d466840258e0e) (w 0x38f45ba8a8f1902 0x73c0eb88490a12 0x180c42687df108e 0x82e07a87f70a82)))))))) (q (q (q (q (q (q (q (w 0x9638380251a55 0x9417d82fd0cfd 0x213c4a389e50416 0x1fdc40687070fbe) (w 0xd62012c54101ea 0x288426f84ff02ba 0x335456285770aba 0x180c4268847004a)) (q (w 0x9607a87f70a82 0x3714105c8e3047d 0x1d643bb807504aa 0x19fe0d0819f0e6e) (w 0x17bc2f885bf1875 0x276c42449e5909a 0x194434282b91b66 0x128c4f287170c6a))) (q (q (w 0x9dc180867f09fe 0x2134515884b0fbe 0x9470e884f0c06 0xae63fb854101ea) (w 0x1cdc3ac807502a1 0xa4a33fc1670342 0x16fc068861b0682 0x28ac42585ef13ca)) (q (w 0x1fdc301884d004a 0x34624f2c54101ea 0x128c4f287170d0a 0xae433f890309fe) (w 0x387442787df108e 0x1c2c3fb80f5004a 0x1d643ef884f05c2 0x15dc51042b9804a)))) (q (q (q (w 0xae415b8ac510de 0x3d4301884d004a 0x963fb88470a82 0x343207ac79306ae) (w 0x2dc45f842b78a12 0xbc432742b987c6 0x8cc2b4467f85de 0x16045d4470b844e)) (q (w 0x247a2c0c59b0b3a 0x16062c0891f8886 0x279613482630c9d 0x2f52515c0910825) (w 0x2d7c5924ba9848a 0x36ac1e78be497ab 0x8bc30e4be590de 0x346659885409877))) (q (q (w 0x20c41f780790811 0x12e425989bd09de 0x243427b84f915ae 0x4d434686930e46) (w 0x208418d834b06ca 0x20344218847108a 0x34ae20c85410c0e 0x80439b88ff0c3a)) (q (w 0x15042b8864f04d2 0x15042b88c3b048a 0x1cdc1288d2a9877 0x27642e8838f0886) (w 0x25f45a381c10c3a 0x213c4238c3b0dea 0x34642a08571101a 0x8541148d829877))))) (q (q (q (q (w 0x142c4e7856500ca 0x15042b88d191876 0x2d4e2848b529877 0x150401287f71c52) (w 0x34ae114861c9a33 0x35ac4ac8e230c9e 0x30ec68c8e290ae2 0x236261dc5410fee)) (q (w 0x185c41888cb07c6 0x34e42c7856d0842 0xc6c1b28691130a 0x203412985411086) (w 0x26cc37e48d98a6a 0x213446c861d0ada 0x213c42487f70c06 0x30ec40685411096))) (q (q (w 0x25646128b4a8dfb 0x162c210856d1062 0x1a4445889850a76 0xad442288210d1a) (w 0x14da29dc51d004a 0xc6c30e861b0aee 0x14b4299853b06ca 0x181c423864f03ba)) (q (w 0x945a9850904a6 0x15e4695895883bb 0x38a4425884f03ba 0x210c3fb8c3b0dfa) (w 0x38a20eec541101a 0x2c9229bc7f71832 0x15b456244438886 0x14ee6d585330b16)))) (q (q (q (w 0x19fc37ec5791589 0x94301884d0a76 0xd9434889851096 0x1e4a29dc7f70636) (w 0x94c29d48d986ae 0x20340ee85371096 0x38dc71445378a82 0x15040ee85370fee)) (q (w 0x7764068843133e 0x35a42b38227145d 0x14ee64589228a6f 0x10ec59082370e6d) (w 0xe3a11bc3e309f6 0xa3c5ec45538aa6 0x2e3409e84dc933f 0x2b5c63d85ad0696))) (q (q (w 0x27645e385370c3a 0x13ea29bc5711662 0x185c20c85bf1982 0x34e429a856d0b1e) (w 0x211c42485371096 0x7744068707109e 0x554182823e8a6f 0x180c426853713b6)) (q (w 0x19240ee87f70e0e 0x261434788a51162 0x1504406868d0d22 0x1dda29bc02511b2) (w 0x14040ce87590eda 0x94442587370896 0x213c29b8df504a6 0x14de0ee880d0fee)))))) (q (q (q (q (q (w 0x15dc33f8a2110dd 0x211c2e58ac514da 0x102459181548cff 0x13ec4188419010e) (w 0x19fc5c58a21046e 0x941ab8793108e 0x15040ee86490e46 0x364c27d42378a6e)) (q (w 0x2eec510838f0cff 0xd9c18d82cf13fe 0x2034383884706ca 0x8dc346854103ba) (w 0x288427f41dd8a6e 0x7746ff80f4846f 0x23242cc40f5901a 0x941a780f483bb))) (q (q (w 0x150603c823e8a6f 0xa0a383c2db0edd 0x9444e5476d8f8a 0x1f161c8852e8eef) (w 0x191600486450239 0x55c464c8e30485 0x47432386ba91b3 0x123a062c0c508b2)) (q (w 0x1db2323c37706f6 0xd9a3b6c1ab0186 0x24fc55b48e384b6 0x195c19849b381e2) (w 0x195e2bd85688663 0x27024e5c32f0ee9 0x20c32249db872e 0x24ec6734a2f80fa)))) (q (q (q (w 0xe3c2aa85fc971b 0x8d41178d42978f 0x12a420f8a7c846b 0x150c3f443938726) (w 0x19f415e4bd98fce 0x306625687528cfb 0x309616c80e513cd 0x30ee39682d90e49)) (q (w 0x1544660c2690b39 0x2f9c3c44d19887a 0x26d4624874e97cf 0x26d450287529893) (w 0x35ae0e787c4940b 0x237e2438bf511bd 0x33ca6d9c2d90ed1 0x21c0ab4dc7841e))) (q (q (w 0x2f5a6f8c0e11bd3 0x4c6d04bd78a86 0x37ce2bb8e0e9b43 0x15926fac25310f1) (w 0x34543654df797de 0xb9419581b89c07 0x94c470836505ce 0x98c13483ae9c1f)) (q (w 0x2b3e4338ace9c3b 0x38ce1288079135d 0x2ab254eca9d0c99 0x1e43984aad84a6) (w 0x9a47114e399016 0x39161298d009c83 0x391e3be832f10f9 0x392669a890f11c1))))) (q (q (q (q (w 0x3172725c5ff1099 0x7ac1984e4d8d3e 0x1a82198c29f0436 0x8fa727c4eb09ce) (w 0x226c2924e5185fa 0x75c6b08de49ca7 0x31e06385069ac3 0xbb2283c6670419)) (q (w 0x904193832b03d6 0x19c4349836506ce 0x144c28785ea85db 0x199e0fb85988a27) (w 0x370272ac5430bf9 0x182c539492b9256 0x391a72cc6111caf 0x36ba723c36311c2))) (q (q (w 0x1dfa6d7c00f002a 0x180c41e4e5b89da 0x397e45788389cbb 0x39861bb8379130d) (w 0xb02731c5770ad1 0x24ec06049a19342 0x75c68340c18e46 0xb6c25585f09a0f)) (q (w 0x399e1cb85269ccb 0x1e0234bc69718b5 0xb6c41f47078e0e 0xd1c5b34e698fba) (w 0x11cc2444e6b8692 0x163c37c893b0182 0x12ac210853509e6 0x15dc6fb44f3872e)))) (q (q (q (w 0xe345e34df7871e 0x2f1e2e785f8871b 0x1fc2736c16f0ee5 0x89c6d04e6f8c06) (w 0x1e446f2879a9ce3 0x39d61a18d829ce7 0x201273bc16f0ee9 0x39e63ff88011b16)) (q (w 0x39ee1a183411b09 0x39f60b781790e4d 0x1ca273fcad10f45 0x1e2a643ce7d190e) (w 0x2a1a73ec7f5010e 0x18043ea4a8782de 0x18044404e8196ce 0x200a742c6031d07))) (q (q (w 0x3a1e74288070bfe 0x14c05e80ed0a0d 0x81c2b689f48a0f 0x5ae0b5877893eb) (w 0x1e82744c3e90375 0x1e743c9879b09e6 0x13ce3c887850f1e 0x3a2e0bd81750ea5)) (q (w 0x1d1a6a3c17b1a8d 0x5be6ae817502de 0x37c46aec4211501 0x14cc29a8e5e9d1b) (w 0x20f452784e709aa 0x180c1c888a50d96 0x192c3248429084e 0x33ac5438a970e32))))))) (q (q (q (q (q (q (w 0x20d440f8775107e 0x2a1e0708e8d0fea 0x21c21081171505 0x1d1c3b187570ea2) (w 0x3a3e1cb88709cbf 0x3a360438e8d1132 0x20fa543ca871075 0x1492748c757097a)) (q (w 0x13cc1cb85350472 0x1e7c016879b1ce6 0x1b2c30187230dc2 0x1e443ce842109f2) (w 0xb63c987a10f16 0x30aa279c4bd1009 0x1cec6d7452585de 0x1d1c0c587268e77))) (q (q (w 0x14d440a4185830a 0x31341168b4a9b5f 0x1da425e88829ce7 0x13ce27987509d27) (w 0x3a563b48df10f45 0x18043c58df10ea1 0x3a5636a86511d2a 0x3a5e3ab8ceb14c5)) (q (w 0x3a663ba84ed1081 0x1c926b9c1791ae5 0x35ce6b9872902ea 0x255a74dc3e317e1) (w 0x15542674957875e 0x3a766d5886f18c6 0x3a3274fc3971131 0x39d2746c4ad02ea)))) (q (q (q (w 0x15c46b44e75838e 0x3a7e0438e9e9d43 0x33aa751c4191499 0x3a960ab8153010e) (w 0x23c2753cc63113d 0x2fcc2f248f197e6 0x3aa620c891c8bcb 0x2014755c6011105)) (q (w 0x13e42108e989d5b 0x21c63c4e9989ea 0x347e2118d1e9d5f 0x15aa758c3a7093d) (w 0x3c6c342138426 0x296c4004d878026 0x233e1d388ce9d67 0x35f64f18d7d0bc1))) (q (q (w 0x1b4275ac4210ead 0x38a43fb46d184aa 0x3ae60d8856a9d6f 0x8fa75dc5ff0fa9) (w 0x17fc42848f791ee 0x1d8c256884a9d7b 0x3b060958db89d7f 0x1d02761c1af1ac5)) (q (w 0xad446f45938b26 0x39ae19f8e6a91bf 0x2eda73ac3731ce9 0x34bc4be4bb78716) (w 0x2d962878b6492fb 0x15ba6c1c1c71b05 0x6ac0ea456f8a22 0x37660bb8dd883ab))))) (q (q (q (q (w 0x16024d1c1ab1345 0x34bc0ee45818392 0x135628984d483bb 0x1602762cb6d1d0d) (w 0x61c551458184c6 0x3b1e21184089547 0x3682227c385089d 0x2e64601422d845a)) (q (w 0x2932601c1cb0c36 0x366c3cd4ec98722 0x3b2e25887249b37 0x3b363ff83970fe9) (w 0x178427d8bf308c5 0x1cba4f1c61b13c6 0x3b463a08ecf8c06 0x1d94769c6030ea1))) (q (q (w 0x28cc22885009dab 0x3b6610b87f69daf 0x1d2276dc1710e4d 0x5a43c14a8b9516) (w 0x5a43be4edd8f46 0x5a476d4edf8f3a 0x2cfc27f4edb9516 0x3b8e29587fe9dc3)) (q (w 0x1fe2323c6471041 0x1d82772c7f70956 0x1b6a773c8490962 0x1dc44c4ee998e2) (w 0x1ce40b587949dd7 0x12ac428416b990e 0x3b7c3b14c8790be 0x3bb62ff887c9dbf)))) (q (q (q (w 0x1de2777c5ff1105 0xe445854ef182d2 0x3bd622e83b09de7 0x11945638a170761) (w 0x1d940b4877e9def 0x110450b84fe9df3 0x1dac0be87288883 0x1e2a545cedb1516)) (q (w 0x180c5674d499a92 0x180c3ff4edb96ce 0x1fe4301885a9df7 0x3bfe03789c69dfb) (w 0x21e4780c6031001 0x212c25588589e07 0x180c4024f0590f6 0x3b92784c87f1e0f))) (q (q (w 0x3bf478484ab1c52 0x3c2e77288049c53 0x136a26ac8a509a9 0x3c3e2328f0d87d2) (w 0x35d2788c3e91415 0xa3c5b14f138362 0x254a234c4691812 0x10846f2495381f2)) (q (w 0x30261748aee96c7 0x1b643d786f70e9a 0x1ebc174874c9e2b 0x3a2c6a3878c9e2f) (w 0x3c6e0fd81e69e33 0x90a0c5c18b0e61 0x17c2722c23d1c8a 0x1a5445288e11b5e)))))) (q (q (q (q (q (w 0x36be27c86d50d9a 0x1d4278ec3531d0d 0x1fd278fc7f1031a 0x397c7468a870c02) (w 0x4ac0928623005a 0x3d45ac805b00c6 0xd3c27884b706a6 0x397e23584dc950f)) (q (w 0x179416681c303cd 0x194474b45e591e2 0x3a6401686d51d2a 0x32c09481230bca) (w 0xa3c23585b91cbe 0x3d466d8a871e2a 0x12dc78e8353069e 0xd5c78c402d89e2))) (q (q (w 0xb61a7802d051f 0x11a478c8f0f1e29 0x3a1c278834f06ae 0x3a4a016c353005a) (w 0xd4c01684f30c02 0x23c625e8752805b 0x1a7a543c56d0c3d 0x22e470784f508f2)) (q (w 0x10a4452868d0d96 0x2a5c3258649084e 0x19ac1b248b982a6 0x3a3617487648cd7) (w 0x206260ecc1d0b1d 0x39743fa4e958c06 0x3a5e75788389cbb 0x20620c5c18b0ea5)))) (q (q (q (w 0x206274cc603188a 0xf5c30184e308d6 0x3a64680880b18f2 0x1ebc3f8835711e2) (w 0xd4c1a7828f069e 0x311476a4e9996b2 0xb32622cf170eae 0x3a6a78ac1b3035e)) (q (w 0x10846224f178a16 0x94c5778c1d05d2 0x254c3a64c458a6a 0x128c25584bd01ea) (w 0x21ca622c34f188a 0x1ffc36c86031cbe 0x3a645ac8353188a 0x202a622c34f051e))) (q (q (w 0x3a6620c84210116 0x9e434380db05d5 0x19440dc865302aa 0x1b54150824f0496) (w 0x2b4c6d78c1d152e 0x1b443988e9909f2 0x14d43d688111012 0x4ac3c688f1102a)) (q (w 0x3d2150c111056a 0xbae25184ab0936 0x10841c88a4d1015 0x16fc56988c50832) (w 0x20642de85b90a0a 0x32c06982eb0c06 0x1fc415087af01a2 0x1e32150c8150a6a))))) (q (q (q (q (w 0xa3c15046879cda 0x1d2445c87468543 0xba43ae874b0eaa 0x1cd245cc0d915de) (w 0x3c6c05748f1980a 0x16cc1664ad39542 0x180c41e856b09b6 0x23c456984130fea)) (q (w 0xb3c20c84211172 0x14d457786d1183a 0x15403182530222 0x16c092812b00c2) (w 0x31141a783530542 0x55404388389173 0x1a3423286491af6 0x180c1b284db10e6))) (q (q (w 0x22e43ff879b12e2 0x4ac03182530222 0xd4c150805b024a 0x3b5245ccc45069e) (w 0x12f407a88f19e1e 0xd3c1a988b90956 0x2b4e065874c9173 0x23126d7c1290e99)) (q (w 0x16e428285bf1d92 0x1a3a462cf170b7a 0x290c1b284e709aa 0x207c3ba86030642) (w 0x34406988c50fea 0x3c5226ac5350266 0x2b4c6d784d50246 0x106421084270852)))) (q (q (q (w 0x2bbc60e82cf05d2 0x109e12986070a6a 0x232c3cd83d71d2d 0x1b64069812918e2) (w 0x180c36d4427884e 0xbac06984650f56 0x12ac25e80f515a6 0x311415088b9084e)) (q (w 0x109e1a7802d06a6 0x1daa26ac11f0e8d 0x1daa26ac4d5024a 0x13541ab86c90246) (w 0x109c0c3817b031a 0xd4c1a78c450542 0x21c6bd883a8543 0x192426d815514b6))) (q (q (w 0x136a213c3650d1a 0x393226acd7b1d66 0x22dc27a841b09ce 0x218c41487c7084e) (w 0x55432486cb0642 0x23c47824427810e 0x37bc54f82e5084e 0x192434686cb06c6)) (q (w 0x135441d808702aa 0x4943ce877d0642 0x444031805b0256 0xd3c40b84f116b2) (w 0x109e1a982a11002 0x20043018e5f10f1 0x157430e44d58dee 0x7041a584db0db3)))))))))) (q (q (q (q (q (w 0x29cc16782cd03ce 0x1df42df85d30642 0x21e409185bd0b72 0x32c06982eb0c06) (w 0x109c37b84d501a2 0x20041a78817005a 0x1e72016c2a106a6 0xb40bd81e786ae)) (q (w 0xb61a782a1102e 0x1daa150c6030fe9 0x109e343818702f6 0x188a147c34f051d) (w 0x397c78444d587c6 0xb45ac870d06a6 0x379435a82ec8d0f 0xe5c5128253010e))) (q (q (w 0x213c6bd883f0842 0x21d443487cf056a 0x4943d0878114be 0x21ec031805b0256) (w 0x20fa176c34f1036 0x554037808709aa 0x94c1b2868d0c92 0xc84234834f1036)) (q (w 0x257409187a10f02 0x201478482ed0e1a 0x13c4343811106a6 0xd3c016881b10f6) (w 0x5ec1ab87a085db 0xd3c016881b05da 0x176032805c805b 0xe3a032c2e711c5)))) (q (q (q (w 0x1bc05642ed8f0e 0x273c1148d8288d3 0x273c5e144d59d42 0x6d40d881bf0366) (w 0x7f410182cc8d0f 0x1c362b88d2112fa 0x3a82166c2cd1542 0x31b23c3c9cf0452)) (q (w 0x344440542ab8556 0x231672588509173 0x142c016835309a9 0xba476a48e39e3a) (w 0x25764de841091e3 0x290e6a086011d99 0x13742358b590d0d 0x1dca550c8e3005a))) (q (q (w 0x188a622c81d09da 0x16f2311c06300b6 0x136a636c0d101a6 0x1afc2448daf88aa) (w 0x3372725c1550c96 0x39361088e7d010e 0x12ac52182111c96 0x15c452f80f51af6)) (q (w 0x16c030812b0ad2 0xd3c1a9868700c6 0x238c0168aa10222 0x11641fa89f89c97) (w 0x13e41dd837b08e6 0x144c2f5848909ea 0x192445286bf0d96 0x84472681550c96))))) (q (q (q (q (w 0x144e2df85e51486 0x1c340ff8c7b1b09 0x3d2166c5d3059a 0xb342f28a090a26) (w 0x4a463685b905d6 0x34406580d3025e 0xb41a78e4b016e 0x238c2cf8aa10222)) (q (w 0x63c0c6872481eb 0x3d614780f4859b 0x261a147c43d0115 0x29b46bc42eb87ae) (w 0x17961ab8c828a27 0x271c5f883ab0a15 0x186a386c00b07c6 0x30243a448e3827a))) (q (q (w 0x5cc3ab49f98f3a 0x248c22e839a9543 0x4c426f439b885a 0x118609484609af3) (w 0x2e22725c12b0cb9 0x165a736c38907fa 0x325a28bc5170a32 0x283c26f4c9781f2)) (q (w 0x94c4904e9787ca 0x24c603492191c2 0x301e23389ea8127 0x35e21eec3dd142d) (w 0xff459f4d7987ca 0x3b262618b969d33 0x78a46fc8df1bf5 0x14bc1ea897b0056)))) (q (q (q (w 0x60c392402b8a8a 0x285c2328ac68307 0x25ee25f8933172e 0x1c9a6fdc4b10ead) (w 0x1d1a766c17f0312 0x6f478941838306 0x3c3e1aa8024837b 0x2d620dec1b50379)) (q (w 0x8c40364b598256 0x2212056c0ad0166 0x150c5da42319952 0x3c4e1e084969953) (w 0x35a78ac12b0db5 0xeac4e340d78192 0x145428c85649e2f 0x3c761ff85649e37))) (q (q (w 0x1dc20c1cecd0305 0x1f62766c75102fe 0x34143ec4f21940a 0x34163c68d01102a) (w 0x3c8e019802f093d 0x2f22792c0df0ed1 0x1cbc12f80df05b2 0x67c0ce87f10ea2)) (q (w 0x369c3ca4bc982ce 0x1cd26b9cd730eb6 0x369e419880b031e 0x1e32793c1750ed1) (w 0x3ca63b9875302d2 0x795c1730e8d 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(16,827042477460455760500823244872),(18,117660227911766),(21,72846304000435343800713398),(22,9150666050926625734753),(35,954875282531164297),(44,1085497817962438868),(46,114363102224523),(50,11806461178465904492561),(51,203543699298603833271004418297796624095009789440016390),(52,1121528814205796553),(57,673463562802440916150167601159),(69,114363102011531),(73,114363102126219),(75,770202407363797126),(76,113260302041231),(77,117659959279767),(86,515044717463179285298995609736),(88,8744693534779314937998),(96,68623707732133345900019043124610875426),(98,34457485285851971472023562),(99,4316911943906366947368),(107,116562393989269),(122,9150620989088540336225),(129,4464548965583463874585),(130,117659959222411),(131,12322888965331752706065),(168,299598114081900267279946555406),(181,1008893188419747873),(183,86871888371745),(193,85771571175457),(194,85771571437601),(197,864770299802419233),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,1135039057291722886),(223,99515601338502),(230,23757471843),(234,30225580726326077035995175),(237,10847144912192706764806),(238,1121528813937164464),(241,100066833784966),(242,126456052383911),(243,131953677172766),(246,7302553858654636807934968194465862),(260,132506251952273),(261,157783140155406),(262,1342104577746755594),(264,138550948642846),(265,124258371461259),(266,102266125508746),(267,1116994968142667834),(273,500916249596007452038377671161135122415682),(278,1067478468093370536),(280,73450766964290252902662348),(282,1121528813870096557),(283,1121521666641985696),(292,1360119526280503334),(300,123616834470152191827386402),(313,131954281685136),(314,123709554942107),(316,14942159955973921456143),(321,11289920815357093109778),(322,1117024664621293736),(326,123159664599129),(327,132505043869835),(329,837769598330101906),(330,1089971177462849682),(336,113262180851790),(339,136354474958935),(341,16980025523),(344,1121523863249158325),(347,8966158068998334627974),(348,15168299194),(355,837771247530205330),(358,79171347292193),(373,61355900246275644908060686),(374,626472622171585122908642083016),(391,1139544311555858619),(401,1134992872366907451),(402,7084252354570109820987),(408,2515266397298923036788905084207132),(441,139104932995265),(448,14499591248083033849922),(451,9298280542513911234761),(454,5132066196407472442726687203328169),(457,3579060206902842753046),(460,12027736550504451858438),(461,73450656270314461604733078),(463,936862535436583047),(471,1026919683100868776),(472,8486475169637500305608),(473,1035945575999725768),(476,7302553929377092452842147573727270),(483,1121530463943147701),(493,181424519471114),(494,8412728726839155613899),(512,76471494841104117466824848),(531,864778000343506977),(536,8265082711157211136016),(544,8412728725739240947857),(545,626472924403067048163498590353),(546,1085492869623087313),(551,1008923428546789520),(556,1522279351851835410),(560,14295490707),(561,1080981022584717456),(564,7674566190327542120463),(588,972895731106103367),(603,136354475982937),(614,9335169526510806311126),(616,136354476007638),(618,9335169527061703049402),(624,963883576465236046),(626,123315045737123898500644930),(631,307039356319737415769300418588),(633,1116994968679555130),(641,8412728725739174199456),(643,12462851243135096229352136712359469079),(645,16242229475),(646,15838961803),(649,9335151485171711508636),(651,16175112400),(658,1139547609419407541),(667,14362820694),(669,1094500068877803727),(670,13282160193960348811304),(671,13282196222757367775272),(672,1360130521396756497),(681,8892380107599735521449),(683,1080992019110232232),(684,74962293209726508034818248),(685,1117024664621220008),(695,37480722217142522764345388),(704,1121528812594897041),(705,1135039063399170220),(713,1089984369185931279),(714,9335174030106943537182),(720,931039112868091513011654033446),(730,8597218685024632193230),(737,13872496542212319518776),(740,13724936101522781667380),(751,9335169527061367193780),(752,1117027414004367540),(753,1135041812513841332),(754,837770146475106439),(762,117651435413527),(770,213863334035514),(777,7627097172625338603273428251639856),(784,14351864145614343323654),(785,8486466158036507517062),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,1508763056686546982),(792,3023169),(793,157783140122638),(794,3547439),(795,3350793),(796,3481873),(797,3547409),(798,139104530112700),(799,3449113),(800,3547417),(801,3186971),(802,163425615864559321056148537350),(803,188030850195478),(804,3383583),(807,963869287847886934),(808,3547423),(809,14499591230488700059682),(810,14647165183078376472610),(811,112713499254954),(812,217711624732730),(813,224308694499386),(814,13892796555),(815,3186983),(816,6044886001461046055642087851098151),(817,3186987),(819,1085497268139008167),(820,3350827),(821,2398346971950981890080),(823,3481903),(825,4169432579003291844622),(826,3186995),(828,1819518576525467666),(829,3055923),(830,1589801458478759958),(831,1121520016770539704),(834,3547447),(835,9150679567770338803846),(836,1117010367546597430),(837,80273610948675),(842,3547457),(843,13097638688034136662050),(844,2028448957264014187361744988487686),(845,3187015),(846,14647165200672710262850),(847,14942313105852063088706),(848,15052993570294320398402),(849,3252579),(851,3187019),(853,3318091),(855,3023183),(857,3481935),(858,3514703),(860,3187027),(862,2810177),(863,3449175),(865,3514711),(867,26296202859679909463449614),(868,711649014735487006),(872,4169432588351824986129),(873,1094477525802115206),(875,3285347),(876,139103456288956),(877,1089951383434608754),(880,3383655),(881,3449191),(882,1400676665629884454),(890,139104395854000),(891,1080944184179867760),(894,139104933011629),(895,702641815480746012),(896,29319698112943136233275424),(899,9150404801458388541468),(900,13245271208861257801798),(901,13557440685),(902,1089984921760546951),(904,36574286124867380446691360),(905,3579064710499651502097),(908,3579060201952221806617),(909,623993417178057513059625566343),(910,1544791853705740358),(911,8892199937224012447774),(912,1121528814205788361),(913,3383631),(917,11806208973589243494429),(925,810742502202146832),(934,80273610948632),(950,282270278373146871828672757766),(955,11806461178466844016657),(963,1139543212044034234),(972,127004197142558),(979,819735405792378934),(981,837749804301860922),(983,864771402066083904),(985,34156139261156903793066016),(987,927821796849270862),(989,14315123807345938333762),(991,1008886590141939808),(992,7822338331537795268742),(994,127558852329543),(996,4464634531228745654297),(998,133605831123122),(1000,24181431311140196295327758),(1002,1135006073687965820),(1066,1008905284121591904),(1077,1116991675178483832),(1079,1139547611231617208),(1090,133605160050886),(1091,1639378441399271468),(1092,105562780868657),(1093,12322934001327489499206),(1094,1080930438539124793),(1095,1026940026280878283),(1096,113813011112078),(1097,1360113478563782673),(1098,2629919),(1099,1445673074652561430),(1100,26599578080260235488075790),(1101,197365558722574),(1102,9150621011627119288416),(1103,9298276039463033012434),(1104,113813211979918),(1105,1292568830941724704),(1106,3449209),(1107,3088705),(1108,1445722008624889912),(1109,3088753),(1110,1117015867454554321),(1111,133606233923782),(1112,3383599),(1113,299615645461932312132019552281),(1114,36574286124865180886564896),(1115,12986944725439260139551),(1116,8486466157489234174016),(1117,2892063),(1118,34155733486838172413583382),(1119,4464580488031405129753),(1120,9187577559523492823249),(1121,36573843430029008950460454),(1122,138554707198038),(1123,3481959),(1124,157782737469454),(1125,1720527),(1126,74962256293719262832951494),(1127,69823878775441777262977166),(1128,16980476021),(1129,1026937277300465809),(1130,1360143716006101034),(1131,307042076661049923723839471650),(1132,1549697656571709014030),(1133,134706483790026),(1134,3023151),(1135,963870386419064855),(1136,1441214007528063008),(1137,1139544856949137563),(1138,8855139778499468304443),(1139,1008911880251637793),(1140,1020099166546597742856454406176),(1141,1094477525801844870),(1142,1013423728900579470),(1143,11437526296992653131814),(1144,1089973372525748281),(1145,1657391190910009385),(1146,118211527385238),(1147,1771076599854733148174),(1148,10551974489564368805902),(1149,837771247731761298),(1150,9335137965575863779358),(1151,139104396050640),(1152,8523422700980246069390),(1153,125359426371738),(1154,1139547611231568050),(1155,139104396001482),(1156,19647258394216945615552526),(1157,851266649557827642),(1158,3514721),(1159,2892097),(1160,1139543211977023648),(1161,2951834876849242325006),(1162,3449143),(1163,29319845686869884500394006),(1164,86322065752122),(1165,1134987379708313724),(1166,1040449725382910154),(1167,1085492868750647441),(1168,4169256925423013724174),(1169,1026944424327389391),(1170,8301989711202151415872),(1171,3383607),(1172,1445722008624758840),(1173,11843201539279130247199),(1174,19647073926779507122053142),(1175,2810167),(1176,1292563883072208918),(1177,2072805),(1178,9335065930524431892640),(1179,2810143),(1180,26599578080260235488083990),(1181,3383639),(1182,3088727),(1183,1292563883072307222),(1184,151046518514938761147261861910),(1185,1292563332980850710),(1186,26599578134329822517215302),(1187,9150548936445525671993),(1188,9150593984536427307062),(1189,12654903332112488210463),(1190,3514655),(1191,16980418748),(1192,16309330098),(1193,118761685704851),(1194,7084265876919165763648),(1195,626472924476817994559859818664),(1196,133606502359210),(1197,2398346971950713405454),(1198,8892357580805170086086),(1199,2892111),(1200,9298280537558256320614),(1201,9187528005075795230806),(1202,1139547611231748312),(1203,2744607),(1204,34155069304946488477171729),(1205,1544791303614152742),(1206,14094557323),(1207,10551785325185745502233),(1208,8486340029205837258813),(1209,8929061886975671803965),(1210,13208413754460270542886),(1211,19647110820264355939139598),(1212,1771058585456223633422),(1213,9335169517714243510472),(1214,9150670557827942449320),(1215,8486340030308973068315),(1216,16711983288),(1217,132505715417264),(1218,3481969),(1219,23879015370781403396653070),(1220,13557538989),(1221,8855504623404659998901),(1222,1080987070167130256),(1223,1040445877024710791),(1224,1441187618644819985),(1225,13557252179),(1226,1121514518809747640),(1227,864792845160382608),(1228,1026938926702100680),(1229,968387732895285383),(1230,113808983597127),(1231,133605830877331),(1232,2029367051181713702926),(1233,2028404386284037923462673126735878),(1234,2028404384168011861222355525255174),(1235,1693488165703065656),(1236,6862832853051513225232),(1237,13872496542762679066649),(1238,963817603619823671),(1239,2398346971950981840910),(1240,936862532081139847),(1241,26296202859679909463449626),(1242,136343804387383),(1243,14094393503),(1244,2804242901064694980618),(1245,774713154689261711),(1246,1085492868750647503),(1247,13872496542762075086873),(1248,1612345298024710199),(1249,16980541549),(1250,15167873163),(1251,13893157006),(1252,15167774859),(1253,7600761188634916823101),(1254,13872496541113814548536),(1255,139104396001450),(1256,34156139261156903524630560),(1257,927808048926761015),(1258,16980541501),(1259,11807055682205630529568),(1260,16980541681),(1261,13208332681419566997559),(1262,7084261359569871495198),(1263,1008906378532102201),(1264,118211057508499),(1265,626472622208523645401456607376),(1266,8892294512816187121750),(1267,19647258430258388293386262),(1268,16979501165),(1269,14094393491),(1270,16980476085),(1271,1103514963975757970),(1272,16980082797),(1273,16979435581),(1274,8744526868602383892494),(1275,132506722107441),(1276,594258975891433294786185134110),(1277,132506252411087),(1278,14094557338),(1279,139104932765884),(1280,131951059542065),(1281,3023191),(1282,136352327213111),(1283,8486470663288824971407),(1284,8486470663288824971398),(1285,133605092835482),(1286,1040449725315760270),(1287,114363102093451),(1288,118211594215559),(1289,118211594494102),(1290,1139536064614637756),(1291,1026944424662982860),(1292,7084401006900703273116),(1293,968389382498336903),(1294,123709018071197),(1295,68917073725762763497234582),(1296,1121521666642092236),(1297,1026940026280837319),(1298,3579060207452397232153),(1299,105563787100214),(1300,13872496542762007986201),(1301,936862535503831185),(1302,3837386676579871416342),(1303,1602473784304346536324238242103311),(1304,8539496118570289373311757392994342),(1305,1117016417008984224),(1306,136905573728361),(1307,15101141152),(1308,16980475965),(1309,139104060383445),(1310,126447528501272),(1311,963886330949066886),(1312,977398780709625990),(1313,9298194954326089850951),(1314,12987016787981636993041),(1315,133605160050838),(1316,1679514),(1317,16309199002),(1318,13960339654),(1319,12986944727638752886809),(1320,1121530462063894697),(1321,136905573990569),(1322,1400655221998616608),(1323,819734300642762767),(1324,123617277192009961460531234),(1325,1080982122229792827),(1326,26599578134303431016529942),(1327,16309215434),(1328,6973675491067398676618),(1329,10551929440923711389721),(1330,1094498968359362743),(1331,123708817023121),(1332,127007620407462),(1333,134156727935186),(1334,16980541613),(1335,16926990841650492131688462),(1336,11806479192865420607517),(1337,36574286084320138514333728),(1338,8855450584058294812829),(1339,1085497268072095913),(1340,1121528813870252208),(1341,1544788004408262688),(1342,29319698144468883111936022),(1343,7626978365443625745080110658355225),(1344,1292586425275514912),(1345,29319698112917294823981070),(1346,9187573055923462873301),(1347,139104597016685),(1348,1040432130444902538),(1349,86871888756769),(1350,1040449725517127830),(1351,16980394189),(1352,16926990841650492131721238),(1353,1544752266454679566),(1354,26599578134303431016497166),(1355,29319698112917294823981078),(1356,13577312604388730871887),(1357,26599578080272879938953242),(1358,1292595222710714416),(1359,12987052816778052313120),(1360,927784408554151967),(1361,4612122915974116999197),(1362,118761685926023),(1363,114363102478471),(1364,968389382498762887),(1365,1121523865061089449),(1366,13577312604388260962369),(1367,136904298914000),(1368,9335174031210213744855),(1369,1661876646850478150),(1370,2292179711696996176202508521848911),(1371,10551929453568162258970),(1372,13208413754460270772294),(1373,1121523315976634537),(1374,12281397278),(1375,8966162581944348033224),(1376,8560329705974331457736),(1377,1121530463808970968),(1378,139104933011692),(1379,1720525),(1380,1035945575999725773),(1381,69521647356566367232450760),(1382,1121529911972389045),(1383,1089970077414260850),(1384,9298167905236373741599),(1385,698140964632444952),(1386,11437373169657520209951),(1387,139104530301141),(1388,100949475365906288218857546),(1389,1040450275608510671),(1390,125358554308808),(1391,1121528814205984976),(1392,36574286084320138514137113),(1393,10551893412126692425745),(1394,11806425149669825052697),(1395,132506251927697),(1396,123709018054801),(1397,123708816728209),(1398,1445722007819452472),(1399,36574175471422335386845216),(1400,596758433233301074223644999712),(1401,34155069322960886986653713),(1402,139104395731131),(1403,139101979893948),(1404,626471715292262001864601960480),(1405,679963),(1406,1540279456911024150),(1407,26599578134303431016529945),(1408,1292568831210225696),(1409,34156139369251542462447686),(1410,139102516641946),(1411,9298253519815964197066),(1412,1135039062660997324),(1413,118761685827607),(1414,12618009843415447429145),(1415,36573216146123571549315086),(1416,931027632942772622292937015328),(1417,103674723629439686550159392),(1418,2271889873848535090615370251567138),(1419,1695898),(1420,1695771),(1421,13892698183),(1422,7626953570371634206016490371997718),(1423,10551929440373620023313),(1424,1654811),(1425,614427),(1426,9335174027361922941128),(1427,1720395),(1428,680011),(1429,75264524642109967228846280),(1430,34155991687204313848217632),(1431,118761685950614),(1432,16980517045),(1433,1139547061408858324),(1434,118211594018951),(1435,14094393501),(1436,931039717331005828323848421448),(1437,139104060186781),(1438,136354476007629),(1439,1139547061408858329),(1440,11806353092076122865689),(1441,1085494518957547718),(1442,132506990485703),(1443,132506990485680),(1444,76171477315283916290687186),(1445,133606502359242),(1446,931043344219167655751412547668),(1447,1139544311555875029),(1448,1139544311555596466),(1449,1139544311891157173),(1450,6775144348107096136484854834585618),(1451,103375628089503363965288518),(1452,1302667),(1453,1286283),(1454,94569476907146),(1455,16175087821),(1456,12323911273100780077126),(1457,100949475365906288218857486),(1458,297137347494716228791800496162),(1459,837768498281513018),(1460,103916332474506),(1461,1094492920508293259),(1462,1532043),(1463,1504313881341321230),(1464,15168258187),(1465,1851531),(1466,127008761258150),(1467,16980222139),(1468,1139544312562475210),(1469,13098692538595090726982),(1470,118211593429015),(1471,1040450275608019079),(1472,1139543211306008777),(1473,139104395927753),(1474,11437508310082001494038),(1475,1139544311555645621),(1476,133055269994698),(1477,16242098381),(1478,15237406969485557424159),(1479,1860102650487038022),(1480,9298240001318688735419),(1481,1085492869623111840),(1482,1261643),(1483,9335169527060830519496),(1484,1139547061408899277),(1485,1090003616613032137),(1486,1040450275608092807),(1487,6774572421017909044438524787998786),(1488,1044962122311057576),(1489,1121523866068074712),(1490,9187577554575019221164),(1491,132506319446221),(1492,132506721067057),(1493,1121521666105204940),(1494,102266125508763),(1495,1017926229285093531),(1496,1121523315976560841),(1497,1040450275608289415),(1498,8560329705974532849870),(1499,1085495068646342861),(1500,16980197549),(1501,16980222140),(1502,16308740243),(1503,16980074669),(1504,139104932552885),(1505,9298276039463032750258),(1506,9335174022963138322619),(1507,1121529913448792245),(1508,4564002723181297032928555589623839),(1509,139104060022941),(1510,16979959965),(1511,1121523315305275561),(1512,1139547611097399465),(1513,9335137996365880893652),(1514,76473745654671270527910088),(1515,75264598474125008059359414),(1516,9187527987483609186358),(1517,1121529914053157080),(1518,12416606363),(1519,8855364996965891448886),(1520,123159866687693),(1521,15101263953),(1522,76473745663680668939780273),(1523,927841589400092687),(1524,1044962122311327951),(1525,14564368591),(1526,133055269953741),(1527,1026937277166215368),(1528,124258371453066),(1529,16443416783),(1530,117659958239255),(1531,10551929453568162258958),(1532,139104396050513),(1533,127007553347785),(1534,100066833784975),(1535,1657452767856173164),(1536,134156727894231),(1537,76473708765689469635887285),(1538,13960339598),(1539,14429937811),(1540,36574175471422335386648601),(1541,1121529913046376658),(1542,133604220297363),(1543,9187564043225576104141),(1544,114363102503110),(1545,9335137999114659856584),(1546,1139543212178481356),(1547,1121528812326559913),(1548,864744460742484032),(1549,819754099772031030),(1550,34155991763778153507848224),(1551,34156139369260888915304480),(1552,76473265818621481326051484),(1553,1040449725315375251),(1554,26296534923593984359268377),(1555,1067478470241165512),(1556,1139544312562606291),(1557,1139547609419415733),(1558,133605092581515),(1559,9335174030109963845837),(1560,16926990841650492131713038),(1561,139104529907893),(1562,1139544312226742453),(1563,1121523315305357481),(1564,1135041812513890484),(1565,819734301381173264),(1566,74962367014717751138255046),(1567,116009685147786),(1568,972895730904776839),(1569,247605539200120032794440384522),(1570,9298023790046486437952),(1571,1116992769119412278),(1572,136351656190009),(1573,819708462119526429),(1574,133606166577322),(1575,8412683685340961161351),(1576,102266796220470),(1577,1085481323206942862),(1578,176474837827598),(1579,123615100291544634567647238),(1580,11806479223652350337056),(1581,14315123796898967068706),(1582,14905419607257672720418),(1583,123708950970513),(1584,819708462119526431),(1585,133605831155925),(1586,139104060137629),(1587,123709018071185),(1588,133606166700245),(1589,114912724074666),(1590,133605830647955),(1591,100059853537310),(1592,1654931),(1593,139104596959389),(1594,106115086336030),(1595,1117027412326662344),(1596,34155733468823776722681870),(1597,16979992749),(1598,7637771781922016583734),(1599,86871082917903),(1600,73450766964290802591318220),(1601,837756402579759239),(1602,1139543210836074669),(1603,9298167937122211668057),(1604,968388282986668167),(1605,16309199055),(1606,972895730300936330),(1607,571996609764109550677930729494),(1608,8265082710607321956496),(1609,98416425255046),(1610,8966135548799832473746),(1611,8486470661088258187398),(1612,1896081971361939512),(1613,133605831139506),(1614,8966135551548611543186),(1615,16616688737389691836617105506075492358),(1616,1040455772025569414),(1617,1040450824827379878),(1618,968361341193633816),(1619,1040455773166624934),(1620,75264524642109967430238414),(1621,8523413693780991590534),(1622,15168299178),(1623,13557383277),(1624,11409399883),(1625,963872585442344983),(1626,11031603344631304355874),(1627,34154552728561728801153046),(1628,1139547611231740086),(1629,1044962121573064870),(1630,128107534688406),(1631,1445686270402904102),(1632,1085495067505139857),(1633,127008760782983),(1634,1040450275608436886),(1635,13557293213),(1636,13556883499),(1637,1657439569421631536),(1638,123155973406774),(1639,1035951071812124711),(1640,1094500067468443802),(1641,1121528813870399654),(1642,1139547611231699126),(1643,16980541645),(1644,15168282794),(1645,138554572750960),(1646,138552290164795),(1647,138551350526011),(1648,837701420219359255),(1649,113260302041103),(1650,13577312602188029493265),(1651,12617969311018801094687),(1652,837769590141607959),(1653,7600896314770914394139),(1654,8855274911783164182555),(1655,12987070831177165439005),(1656,160949132097932079029763121166),(1657,132506319167658),(1658,12322934001327489499150),(1659,827016490278240978391219650574),(1660,927847083938529329),(1661,123708951240849),(1662,9298086833846011830353),(1663,279805884750272098667825020966),(1664,927847086958313487),(1665,711622073411887134),(1666,4665464298171224442130085615763478),(1667,13208337187767973437495),(1668,810742502202261534),(1669,864790096045736000),(1670,8523413693231168536710),(1671,133606166544550),(1672,8486466149785069477952),(1673,133606233923750),(1674,1860043827621675046),(1675,139103388934314),(1676,1121528812259319953),(1677,8892375604000980631728),(1678,36574175471427282584936465),(1679,15237447497483620065294),(1680,139104396050608),(1681,73450730012249808406995078),(1682,1085495068646301872),(1683,7600878270131204579382),(1684,7969961829223346978962),(1685,139104060022955),(1686,1026944424327389329),(1687,16175112368),(1688,132504708554922),(1689,711635268088307742),(1690,12987016787981905813536),(1691,13577348635934797389872),(1692,13577348635934797389889),(1693,1085494518957547689),(1694,8892141388778314014750),(1695,8966144564796388343986),(1696,9298194954321929101383),(1697,1121528814205984944),(1698,139104395690157),(1699,86867928686625),(1700,133053390503966),(1701,7490215850328657715346),(1702,711604479078096926),(1703,819741997962567710),(1704,1085492869623120084),(1705,1139547611298726069),(1706,139104597450940),(1707,139104932790453),(1708,138549068783646),(1709,7084252339176946802713),(1710,10588940058399395668000),(1711,133606166700233),(1712,31133049948876931300982798),(1713,9150666051479267508390),(1714,58336611359628461123166238),(1715,9298276032309361516649),(1716,129757540204716),(1717,127558851551271),(1718,1035858153482477591),(1719,8265069165717538734161),(1720,9150296691430516383774),(1721,123155906691105),(1722,1135039062660710570),(1723,9150675058121249792105),(1724,13893066891),(1725,1035945575932084363),(1726,9150688575523980214422),(1727,819742004003135622),(1728,711635267551420446),(1729,9335169527061702738093),(1730,124806650757288),(1731,1026919682631073959),(1732,8929151952371149840465),(1733,13872496542763753201720),(1734,133605160050823),(1735,123615100178952994481725446),(1736,13557522589),(1737,136903225057464),(1738,5829869268256850755614),(1739,69823804974949733793865862),(1740,13208413754460270772262),(1741,8486430102296889712670),(1742,127004197232670),(1743,1121521114201645228),(1744,1026919682631098536),(1745,927840490828922958),(1746,1035941176207327271),(1747,8265069192107898028065),(1748,837768498281513075),(1749,1139547611231748280),(1750,9187564043226314096808),(1751,1654867),(1752,9335137994163635978408),(1753,1134975280180830263),(1754,1117019163639873575),(1755,1085495067438088337),(1756,16309215386),(1757,133605092892873),(1758,1504245711217672223),(1759,12322888959833657655327),(1760,11437373169657520111647),(1761,411077715929231053555777610326019267510278),(1762,10551803352778528759833),(1763,132506319282349),(1764,139103389049005),(1765,1441214007528095776),(1766,1008859097451470879),(1767,11806208974138932191257),(1768,11437247068317056942099),(1769,1008919572671356943),(1770,2914801757321091604502),(1771,1008911876089978911),(1772,292764764185214993),(1773,16711983320),(1774,131954281414705),(1775,1080969476101775532),(1776,1035914782559445025),(1777,34154552728568325870919702),(1778,12322888959833724805134),(1779,963857187447382031),(1780,1288072926284996630),(1781,15975317252734481530905),(1782,122408351372412926619615298),(1783,11806461196059701379097),(1784,10551929466762301792281),(1785,139102114128042),(1786,1090003058869936177),(1787,9335079446271116304584),(1788,1695891),(1789,927808049665204302),(1790,13893066909),(1791,963817603619627039),(1792,13960339471),(1793,1589827849979445286),(1794,8560329705972183736487),(1795,5030592243525210099403866614726688),(1796,13960339591),(1797,117570471193471488694116358),(1798,1121530463808970936),(1799,8194885798074592952549514999496733),(1800,132505044361386),(1801,1085495068646047889),(1802,15839371434),(1803,16174915754),(1804,13577312602188029632529),(1805,75264598474125008059506897),(1806,8892357563211104788625),(1807,1035951623716331725),(1808,117570471175457090184601610),(1809,1139543212379472041),(1810,11843949209388933840944),(1811,1139536065151336608),(1812,9150675054829426393177),(1813,1139536064279019708),(1814,1022632166377712273343293677590),(1815,1026944424595849423),(1816,1396207697464320050),(1817,2914878330610055905297),(1818,139102785282236),(1819,139104933011644),(1820,927847086018789391),(1821,1121528814205984849),(1822,124258706997407),(1823,1085495067438227601),(1824,1139543212379414673),(1825,166035852754982),(1826,91281500304240868482957350),(1827,96723363809133160428929056),(1828,34155733486838174628380704),(1829,13892837515),(1830,1135020368278568975),(1831,123314123386407213708361757),(1832,1360120626530353166),(1833,3837386676579334406158),(1834,1121528813870317752),(1835,309521583258879161472656015392),(1836,37783396393906147640672288),(1837,8928926761944420720733),(1838,133054732910670),(1839,16308715667),(1840,2914887322415409610766),(1841,139101979885738),(1842,113643491624268673533354039),(1843,13208332681419566997542),(1844,9150512902143969075257),(1845,1139514620849135674),(1846,133056813514957),(1847,105565599457344),(1848,1026919682966642856),(1849,133606166577325),(1850,1139543762806513837),(1851,7600761173241753772063),(1852,931005871798895159290219675704),(1853,1139535513248047272),(1854,927843788423381007),(1855,9298167906338033598497),(1856,1135009372759752872),(1857,138554706378811),(1858,16913416251),(1859,16913416378),(1860,111611772813446),(1861,105559626096671),(1862,1089937637928083513),(1863,8855473044873370263623),(1864,1117005963795832910),(1865,1135043453861503065),(1866,133053792387131),(1867,13960339595),(1868,9335169527060092264651),(1869,124258706997386),(1870,626472924476808986263375249577),(1871,31133086873890274568036377),(1872,1139543212044009644),(1873,13893156945),(1874,708163969013848120569928867862),(1875,9298276039463033053394),(1876,1040449725315760209),(1877,138555109081147),(1878,138555109621880),(1879,34155733468823776722681887),(1880,1040450275608486038),(1881,1080982122230399088),(1882,927803652155514904),(1883,133055269781590),(1884,1017924576259162246),(1885,1135006073687965811),(1886,138552827338838),(1887,1080981565830078553),(1888,133605092483211),(1889,614090803558139162038822322310),(1890,16913416331),(1891,12322861933837510909966),(1892,626472622208469602207874605268),(1893,648584872768233488),(1894,837755296960430113),(1895,102264246001680),(1896,133053390389264),(1897,12483190808),(1898,16241868824),(1899,614090803336724210853124243600),(1900,1117010367815032890),(1901,1089973376486047912),(1902,9297870667660967288857),(1903,1080950782457413665),(1904,9335169527061367496864),(1905,8560307172581151916090),(1906,8265105217604838694970),(1907,1035945570160394329),(1908,1089982169760186482),(1909,217903743965704379781087436817),(1910,138554572169328),(1911,138555109081203),(1912,8264843959342521901081),(1913,118761684787223),(1914,73450730016758360065032392),(1915,73450730070807053285834952),(1916,1089956879381307423),(1917,126456320385126),(1918,133055940870240),(1919,13893156879),(1920,131953878524016),(1921,133057014612080),(1922,9150666047630171045977),(1923,136351925076083),(1924,136355683713144),(1925,9150593984536695742522),(1926,1720459),(1927,117659959287894),(1928,133605092442251),(1929,972895731106586825),(1930,8928940289238125035634),(1931,127007485706375),(1932,105563720261665),(1933,1876170),(1934,124258841370826),(1935,864793389546553377),(1936,1116998272918487097),(1937,118761685377159),(1938,1134975279509528599),(1939,1134975282328117279),(1940,864778000343236641),(1941,702597278212546588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225a647c2e1191d 0x1ce2796cdcf01be 0xb36166875b0312 0x1c92797c5511555) (w 0x3cce0bb8f3182e6 0x22f2066c0cd058d 0x3caa163c17501be 0x5b43ca4f2b82da)) (q (w 0x109e213880f0ef2 0x3c644078dcd0f29 0x3c6649881529b9b 0x1e7279ac571168d) (w 0x189279bc7910842 0x94c1b04f3985ca 0xb340c5880e9e77 0x239647288168317))) (q (q (w 0x1daa79ecc4906cd 0x3ca4795874902fe 0x272e4e588409e53 0x1d42795c4251659) (w 0xb643f44f3f85c2 0x75c3964f418ec6 0x9a45b34f438e7a 0x3c7c3fc4f4584c6)) (q (w 0x3d262828bf09e8f 0x1e8a518c2db1461 0x75c3f44f4b86aa 0x3d3e1298f4d90e2) (w 0x8fa7a8c1750ea1 0x37a27a9c2531cfa 0x97c4bb49319262 0x10642c74f5580ee)))) (q (q (q (w 0x3d6606f89309eaf 0x380a7adc1d71461 0x15c430e4e038a0a 0x2f960ff8be49ebb) (w 0x165a4abcd8512ad 0x22546e54f5f8aa2 0x2c061748b009ec3 0x54a7b1cc2f1441)) (q (w 0x7fc5674f658ca2 0x186c1568ace9ecf 0xe3c2eb8a530bf6 0x3da6433857d0afe) (w 0x185a7b5c3510f3d 0xe1426485d71ed2 0x2fd446f87889ed3 0x1c7638e848891bf))) (q (q (w 0x2682161c2c311f5 0x1c2c2cd48fb83ae 0x24dc2474f6d8aea 0xcc01383d49edf) (w 0xf560eb8dd4804f 0x55a6f3cde70e6d 0x3dce3288f7180ee 0x178a779cef30815)) (q (w 0x178e5618e55055e 0x3dd625a84bb0d41 0x102a17bc2af05ed 0xd4440c4f778722) (w 0xd4457288189ef3 0x3df648784f89ef7 0x1c8c1208d6b0815 0x22540aa4d6b9162))))) (q (q (q (q (w 0x310607f8c409eff 0x1d927c0c3530fd5 0x21c2054f83897a 0x3e1e4b38cf49f0b) (w 0x3d9a712ce2506cd 0x82c0ab4227844e 0x1d927b3c0750417 0x35746f44f89831a)) (q (w 0x11ec05c86989abb 0x8c0f58c9e88f7 0x90411f80bd00a2 0x194431a815702aa) (w 0x119c5464699853e 0x8c028862a993f 0x554120823f017a 0x21c32488b11bd2))) (q (q (w 0x3e2e2eb8ac28047 0x8ce56f823314f1 0x2d927c6cf7d1321 0x2f3456741f583ea) (w 0xd9c34c836496cb 0x2e40a946998d2a 0x331a05cc0db021a 0x3e247bc40db87d2)) (q (w 0x1e7c0ba87649ef3 0x2cdc7434f799ef2 0x3e3c1a28a149f1f 0x59c27f8d2d08fe) (w 0x14044338f7910b6 0x3e467bc885b02ce 0x73c28f852f10e5 0x164c1208ce50816)))) (q (q (q (w 0x147e41e874104aa 0x3e443a081711ed5 0x3be47b54f918eca 0xc6c5434ef99f22) (w 0x3dae09084dc950f 0x13fc2808d2d08fe 0x5fc3cf87410efe 0x20643b281730312)) (q (w 0x59c7bc885b1df2 0x2c0440c4ef990ce 0x213418d834514c6 0x12fc30d876510fe) (w 0x2132580c4830992 0x36477c8a630942 0x1b541c886510eca 0x108427c8a970e02))) (q (q (w 0x21e441e8b0110b6 0x4843cf89d907c6 0x136c26e83d70222 0x3e3c24184a31df2) (w 0x35dc60f4b0188fe 0x50c0c8806a9ef3 0x14ac7bc4f91828a 0x11b450b8bab10b6)) (q (w 0x15b42ae8f910192 0x128c77c8bcd0c3a 0x21e41c783cf0786 0x3df27bcc867182a) (w 0x21fc6f78f938842 0x285c5d5876510b6 0x164a7cac4a310ce 0x31e403781650322)))))) (q (q (q (q (q (w 0x11b40678a1d10b6 0xc6c1a288191f2a 0x20f460a88791ef2 0xf5c1f0888f09ba) (w 0x3a1c663812107c6 0x128c77c886706aa 0x3abc43c4a1d9602 0xf8c1f0883d182a)) (q (w 0xf5c2518ef910ce 0x3e562b0861c9ef3 0x216c50e8f790f3d 0x3abc2cb88789ef3) (w 0xf5c18c85611f2f 0x3e5e1eb8f969f33 0x75c12280f11ba9 0xd4c439859d0fd6))) (q (q (w 0x3e5c2c1855d1a76 0x3e6419d8337159e 0x3541c7883d079e 0x11b426c83e107c6) (w 0x216c7bc8f8f1d0e 0x28743cf84a31df2 0x21345808867111e 0xcee3288156866f)) (q (w 0x2bfc2458a2f1525 0x2dc41e876501c2 0x3a1422a846d07c6 0x3be43e5882b1f1e) (w 0x1e7c58084a3026a 0x21fa549c84d143a 0x362443c8a7f1ec6 0x2294359868d0812)))) (q (q (q (w 0x3dc4325864d0c92 0x128c433883d00ee 0x28a27b1c0e10e82 0x1924452868d13ae) (w 0x2c7a4ebc2e90c96 0xba44eb8b1315fa 0x3d8c5f68a2110fe 0x1d0440c876501c2)) (q (w 0x2a4c280819d033e 0x128c77c884d066e 0x223c1eb8a1d0f3e 0x3a6219bcb0110ce) (w 0x2a4e4338a17098a 0x1924452868d1621 0x260c6fa4afd8c96 0x2c4677c8367048a))) (q (q (w 0x13d41fa847909dd 0x229448685ef09f2 0xba4588868f0d26 0x4d477c882b10ca) (w 0x2a4c42d86070946 0x2c041c783b510fe 0x219c59f83fd0eca 0x12c23d4b11866e)) (q (w 0x54c086810f0036 0xfd4328864111f2 0x17bc45a87110e2e 0x1fac2df82e101be) (w 0x20641a2834f0c36 0xe3c1da87651622 0x219c43f8b3f07fa 0x3be43e5882b10ca))))) (q (q (q (q (w 0x28743cf8b010946 0xff619b8a9310b6 0xff4549c3e11755 0x22d21fec33710ce) (w 0x30c47c04b118856 0x9dc3b2879f05d2 0x2c7c1a68818963f 0x128c77c8f99010e)) (q (w 0xe3c1e7888f0f3e 0x40a447c85b10ce 0xccc40c82e91cae 0x216c43f888f0636) (w 0x20f450b8bab0eca 0x3a1c1f1812707c2 0x219c19b83fd1102 0x287458084a31df2))) (q (q (w 0xff66c88e86866f 0x247427c84211079 0x30243498873121a 0x1d9443c82e911c2) (w 0x219c1c78c150792 0xcc41b2488f8946 0x19bc346824106ce 0x55447b864d0c92)) (q (w 0x3642198c253010e 0x37c6ae491d866e 0xd3c52687eb107a 0x21e41e4876510b6) (w 0x15dc2b8838f142e 0x3be443383450c3a 0xff450e879f0946 0xcdc5c484db0922)))) (q (q (q (w 0x223c43f4a1d9602 0x219c50b8bab10b6 0x20645e682151cc6 0xff448e8b89143a) (w 0x2d6c77c8b01066e 0x137c0948f14866f 0x2441aa870d07c6 0x1a5474688e08123)) (q (w 0x20f421084f90daa 0x3e0c43f8ef90122 0x13ec42d409190fe 0x23da1fec4190842) (w 0x3be42b482071642 0x196a447c56d07ae 0x8c11f8155060a 0x1c0c37c86350ca2))) (q (q (w 0x1f2c415888f0b1a 0x3b22447c4091df2 0x2d7248ec867098a 0x28762b885691772) (w 0x108427c895f0815 0x247625f891c9603 0x26141b28a871559 0x13e436a86cf0d2a)) (q (w 0x2a1e7c4842104a6 0x17262e4867b0505 0x120c5438beb1079 0x65c3cf467b8946) (w 0x362477c85011be2 0x19244c2858d0832 0x20f41b0868d0d22 0x2fac2b6831b05d2))))))) (q (q (q (q (q (q (w 0x186c426887f0eca 0x216c50b84c9167e 0xe2443382530cf6 0xc2c26e467b8906) (w 0x19ec4ec8878950f 0xcbc6e5467b8906 0x19bc359851e963f 0x10241038cb08a3f)) (q (w 0x1eea5aecf670b1a 0x12f427a46058c0a 0x1af635e8b409963 0x37d632589151b81) (w 0x395e1e483c31499 0x1d92449c2551125 0x4b426f4e6381be 0x3a6607087529d1b))) (q (q (w 0x1022764c1710ea5 0x3dbc0ac4f158d5e 0x110a7b3ce991ec7 0x151c17644438892) (w 0xe0c1c4843f176e 0x154e2a98bd285db 0x30e27bcc5950f41 0x2b7c5644c398386)) (q (w 0x1c8639089bd071e 0x17f213fc27f1001 0x3943ec4c17982e 0x31247904f898ea6) (w 0x285c1e78bb49e43 0x34b42804f8f871e 0xd5c3f44f97832e 0x3e6e0b98df09f33)))) (q (q (q (w 0x13fa7cec19d09fd 0x3dcc35b4f9f832e 0x3e860c984fe9ee7 0x27622dac5b50bed) (w 0x4443e84fa38902 0x3e9626d84dd07ae 0x1032460c5d71181 0x1afc359848f1652)) (q (w 0x2fdc078864b0c9a 0xf5c08889869f4f 0x2f527d4c4db09ba 0x4440aa4bd58ae2) (w 0x2f2e2bf8bca9f57 0x18727d6c4190811 0x2f446d1857f046a 0x1f0211acac30bb2))) (q (q (w 0x4c007857d1762 0x8cc56f8d85002a 0x146c2ec8235137a 0x4e5618f8b17a2) (w 0x23fc2a885171b61 0x54642861c802b 0x2c9200acd570ae2 0x5421784351bb6)) (q (w 0x164430a85f6846b 0x26f211ac015046a 0x8d44a7861d1182 0xb344074015802a) (w 0x15fc30b4185830a 0x8d679785251b46 0x20f430183530fe9 0x2f5211ac2350b96))))) (q (q (q (q (w 0x34ac4e74435906e 0x5411a451b8afe 0x369451c866a846b 0x2f4c122891f1b4e) (w 0xe142a78f3500d2 0x20dc4e78435040e 0x142a21ac5711016 0x8d42b88435158a)) (q (w 0x368a009c013002a 0x3354177820314da 0x5643789650b96 0x8d606f81731259) (w 0x3694177c2530eae 0xd543c883530fba 0x20f430187f51076 0x10d64058013002a))) (q (q (w 0x15e46c282ad1c6d 0x21bc4b28203158a 0x52101c4350a16 0x2efc3fa40158a12) (w 0x80c00a883d0c06 0x18742ae8b88886b 0x378c2d4848e8a4b 0x1dd4346817f1276)) (q (w 0x149418d833f06c2 0x20ec129883101ca 0x20f430187f51016 0xe3a292c7570fba) (w 0xe4429283a116ee 0x175c16781f90a5e 0x2f3c55d8a530bfa 0x2f0421a8da30a96)))) (q (q (q (w 0x5441e86030fea 0x5641b80130406 0x2cb2101c1731e59 0xf04295443584a6) (w 0x39a440545259582 0x12c4070848a8b23 0x1f060b98a628eeb 0x55241bc08702b1)) (q (w 0x2032460c7931bce 0xd543c9494f869a 0x14da560cdff14db 0x2b044064bb1869a) (w 0x13e2560c5371762 0x1b2c2f883670b0e 0x192c32488a50d1a 0xac615682b09763))) (q (q (w 0x2f3e56089ad06cd 0x2f4e0e181c704dd 0x17f2179c2f3178d 0xafa17bc5f705ee) (w 0x21c62a4bc78472 0x8d262ac25311c2 0xd340124da784a6 0x37fe1aa8de69b63)) (q (w 0x20c2734c48109b9 0x192404381531632 0x2b9416c868d12ee 0x1f7c560875911be) (w 0x20341298f0f0f26 0xb644bb4f0f9b62 0x1f7c560875911be 0x35414a4f2d8f26)))))) (q (q (q (q (q (w 0x3cb66f38f2c9e5f 0x2b043c988df1261 0xa6c3134faf8fbe 0x3ece21084f89f63) (w 0x13ec30d85d71245 0x7ce0f98b149f6b 0x2c5612289e51e59 0x3c3c42581c31c46)) (q (w 0x193c19c861c9e5b 0x20347968571177e 0x942858355069a 0x212a796cf0f1096) (w 0xce47dbcf0f1eba 0x1f7a7dcc0250c9e 0x3cb44624bcf979e 0x3dd452c8b409e5b))) (q (q (w 0x2114274875905b2 0x2d063ef88210f72 0x110c42789471c0d 0xc6c71987370896) (w 0x2bd430e85bf101a 0x211c560802513b2 0x81c787884b0ae2 0x15c42b283e31062)) (q (w 0x3c3c42588c5139e 0x8047dc44439e5a 0x273c37a88ff041e 0x3cb4787884b118a) (w 0x26b415d48c5804a 0x110e22188c495eb 0x1e4a462c35511bd 0x2b0474684df1f56)))) (q (q (q (w 0x251c2a88daa9c0f 0x110c787884b059e 0xcf46a24f2d9b62 0x94787884b1a8b) (w 0x16c418a84dc9f57 0x16644c18c128b63 0x25942dc81ff08fe 0x25962e585511b56)) (q (w 0x3c3c4258b151a41 0x3edc012833906aa 0x212258acdb1101a 0x2c5429985471eb6) (w 0xd8c3478965109e 0xce4183864f1e5a 0x20347d58fb70636 0x211c3ef8ac11b62))) (q (q (w 0x942218f0f1096 0x73436b867692cb 0xafc29180bf0506 0x47233bc1d70576) (w 0x55c15e804b0186 0x1c5c328868502a6 0x316c321860d0bda 0xd8c62c8f3d14e2)) (q (w 0x7c2e2876c8187 0xaf415f85ed0096 0x249c452815302ae 0x30c346868f0c92) (w 0x21141aa879311be 0x1f7c56088210f72 0x2144221859f05f2 0x213c299802512ca))))) (q (q (q (q (w 0x30e6d88947101a 0x19d434a8c5b06cd 0x2fc33b82830dd2 0x4760eb82bf0576) (w 0x33cc34685051a29 0xca43278363041e 0x73214bcac1052e 0x1a3429183670d2e)) (q (w 0x4743408927118e 0x2b043dc8845052e 0x258c4d681d705f2 0x214429980c30aa2) (w 0x212c221859f12ca 0x253c01287df1e1e 0x14245d040c3804a 0x30c2218849023b))) (q (q (w 0x20c41f18c52852f 0x1bc1aa8793010e 0x22c414b81d70482 0x71c1368bcf0d1a) (w 0x91401287df0386 0x36c44068f0f1096 0x379c31988c08b8b 0x2b0418c83550222)) (q (w 0x1bc43bb83b88c67 0x2964371868d0dbe 0x19ac0f4866d1162 0x18cc1038e7111aa) (w 0x2b043dc884503ae 0x279439b8245108e 0x7dc29646439096 0x110c42482970a12)))) (q (q (q (w 0x37fc4ad42978186 0x2794321831b0c9f 0x91442588511582 0x167c2e281d7101a) (w 0x9478789650886 0x17163ef82971b62 0x904336891515e9 0x9dc1448e1d1bfe)) (q (w 0x203414b81d70b8a 0x211c3ef82451b62 0x94787884b0886 0x213c16781dc852f) (w 0x19b448a88ef0576 0x29b20eec1d70482 0x17166db8831010e 0x3c3c42581dd1bfe))) (q (q (w 0x1f7c14b80c3004a 0x2d0427b41dd84ee 0x2b0434686cb116e 0x1022321c96510a2) (w 0x5540ab82430a0e 0x190c32488b10e46 0x106422587931086 0x20c42e2859d06aa)) (q (w 0x94412687371b6e 0x20843dc81dd048e 0x212c01282f91582 0x75c14b80c31e1e) (w 0x776012894f0fbe 0x2b0404f82510c9d 0xb647d7409f83ae 0x36dc1aa88310eb2)))))))) (q (q (q (q (q (q (q (w 0x203404f87370a0f 0x106427b8611069a 0x214456086d50b3a 0x94787884b12ca) (w 0x1f7c0eb82970186 0x3c3c283884a813f 0x1f7c14b80c3004a 0x9446ff82408a0f)) (q (w 0x75c01285070e6e 0x27c40686350fbe 0x210a04fc025069a 0x30c14b809f1c26) (w 0x381a283cf0f1096 0x19c4319894d0ac2 0x1e44ad82410636 0x9442cc8d251062))) (q (q (w 0xd3440685070e6e 0x2b040ee809f1086 0x30c0128f0f1096 0x27e3ef81d7052e) (w 0x34fa08ec1c30239 0x211c45785090782 0x7762ce859907fe 0x3c3c42585750b31)) (q (w 0x15aa283c2970186 0x149438d840f0da6 0x77428388af0a12 0x16742cc83ff004a) (w 0xa5c04f8849023a 0x212c22189650186 0x27343f340259e1e 0x1c3c53f409f8fda)))) (q (q (q (w 0x2d545b040c38d1a 0x304244837f08ae 0x13e436587231276 0xa8c4d2411d872e) (w 0x4340f8801b0442 0x55c08783670172 0x95c12d8f3883bb 0x25ea0f8c36506c6)) (q (w 0x352c26e42218986 0x3847b1425789b6 0x7760ee836284b7 0x1d8a14bc89706c5) (w 0x3fc37b42a382e6 0xb6c3f840f981f2 0xb6c470437f900a 0x103e3f5881910fe))) (q (q (w 0x25f2221ce8b101d 0x8f222bc1c10afe 0x3054009450784a6 0x123c23884588b8b) (w 0x15cc3904459891a 0x18ce2b88e8688e3 0x3be452280910e81 0x15741f18f8e8123)) (q (w 0x247459f8b891cda 0x2bbc439809110b6 0xb6c43384a30cf6 0x206440186011102) (w 0x1a4c48683550fd6 0x3be42f38357081e 0x118c599464386a2 0x163426f856d07c6))))) (q (q (q (q (w 0x13ec27f841902ba 0x180444082531f3e 0x261440c83551006 0xd5c43c840f0d22) (w 0x242327c3511df2 0x190c327885b1f06 0x21e42078693121a 0xd4440c83571df2)) (q (w 0x3e0c53940918bce 0x276430e85bf0636 0xd5c3f582db1df2 0x2442b883511032) (w 0x2762207c3551d0e 0x57474386439cd2 0xd544338d5109fe 0x103c42d80910c9f))) (q (q (w 0x3be43198af08cef 0xd5c3f582db06aa 0x128c04883511032 0x19ec74346338cee) (w 0x103c42d8633088a 0xd5443380910cee 0x2202048c3511032 0x219c22286011ed2)) (q (w 0x24443f83551006 0x292460a864e881f 0x103c433850102ba 0x103e1aa88031d06) (w 0xd2a319c3551d0d 0x27b41178a1d01b6 0x23fc69083fb0c3a 0x219c2a18c150ae2)))) (q (q (q (w 0x24443f863306aa 0x146c75040db86a2 0x193e28583550a37 0x18ca06dc63301b6) (w 0xf5c68f464f8c9e 0x15a43a085930d1a 0x914113891f06ce 0x16642cb82cf055e)) (q (w 0x150c72a8ac30ae2 0x4c202864f1f16 0x103c42d863301b6 0xd4440c8ef910ce) (w 0x17f2009c09110fe 0x2cb411785331bbe 0x9ba06dc2531c4a 0xb3c2fe854b18f6))) (q (q (w 0x3e7c42d842101b6 0x1804440809110fe 0xd544018ef910f2 0xd4400982731032) (w 0x28847d9885a81b7 0x3dec349890d07c2 0x1fac77c88670eca 0x21e4048887f06ae)) (q (w 0x136a113c4a30026 0x7dc2978a410922 0x854738800b0a96 0xd54048887f10ce) (w 0x1c2c009835117a6 0x15dc511852e84df 0x2b3c2b4854b03ee 0x19ec113870b04de)))))) (q (q (q (q (q (w 0x21fc4338bd301b6 0x4c30088810122 0xd4440c83551006 0x18c455640db880a) (w 0x1d9442d8f7b04df 0x219c2b685771442 0x24443f83570fd6 0x4c43c86011102)) (q (w 0x20641aa88031df2 0xf24057427386a2 0x14ba023c38f008e 0x2eac0238a4103c6) (w 0x22428680571492 0x21fc1ab88670016 0x19ec06d84050122 0xd5440186011102))) (q (q (w 0x9cc2b483511032 0x15a45dc8215044e 0x220430b85f3044e 0x9cc1aa88030c02) (w 0x147a023c09110fe 0x1a4439189851eee 0x372c6c485930d1a 0x18742f9831b008e)) (q (w 0x24443f82730c2e 0x4c43c86011102 0x20641aa88031df2 0x15a2023c40506a2) (w 0x1a34103872316de 0x187418d8dcb1c66 0x18d4728836480af 0x15b42c687030d2a)))) (q (q (q (w 0x94c3a0859300ae 0x4c43c86011102 0x20641aa88031df2 0x25ca02bc40506a2) (w 0x1c0c34a8365198e 0x94c2b6855d0b1a 0xd5477c801310f2 0x14fa057c3511032)) (q (w 0x1a7c2b786ef036e 0x34d41fc83bf08ee 0x24342c6858f09f2 0x372c3488693130a) (w 0x216c057861d0636 0x20ac1fe80571f3e 0x2204129809110ca 0x3be400988790c02))) (q (q (w 0xd4440c83551006 0x25ca023c51d008e 0x17ec1b285d916ca 0x10d438182cf0d2a) (w 0x2aec29983fd0b1e 0x94c048887f1746 0x4c43c86011102 0x20641aa88031df2)) (q (w 0x159a02bc04706a2 0x9cc6b4861d0452 0x1804440804700ae 0x38f2023c3551006) (w 0x1c3436d405786aa 0x392c26f8c7102c2 0x11c41e835507c6 0xd9417e88d4808f))))) (q (q (q (q (w 0x1632048c6950c6a 0xcdc2b680af87fa 0x220418d89730c3a 0x142c02b883d0c02) (w 0x11c43980910e06 0x2064009887904a6 0x1fac1aa880306a2 0x2ba06dcef906ae)) (q (w 0x81c2b3856d04e6 0x24438180db0cd6 0x200c77c8057107a 0x11c43981d70a16) (w 0x206412983570fd6 0xd541a8801310f2 0x11e480884c8027 0x3a0a02bc31d0371))) (q (q (w 0x2934285852911fe 0xa3c21e88031d36 0x3640788046815f 0x142c5ea404790ce) (w 0x3cd42b888671a86 0xd140cf8e2681b7 0x132c1b7867e836f 0x37143b24227946e)) (q (w 0x1e7c1a282738efe 0xdbe1a787eb0026 0xb3c47c80df178d 0x163429985fd0eca) (w 0x1fac009879f0b12 0x1bc05843fd869e 0xbd43b28acf11f2 0xdd45ff85fc8163)))) (q (q (q (w 0xff421587410162 0xd3c3f580130f3e 0x66c13940b18ada 0xff4058842b0e82) (w 0x187430d856d0bb2 0xd3c3f580130f3e 0x26ac3b240b186de 0x26f45f989d884e7)) (q (w 0x3014553809686df 0xf8c2b480af06de 0x3a1c2b8801310ce 0x23dc17f89ae812f) (w 0xff67bf8364815f 0x21c05782fd060a 0x1e7c28fcef9081f 0x25c41e88030026))) (q (q (w 0x14fe74386f5048a 0x13545678b9b1805 0x20641b98e7506d2 0x1bd447f82010a7e) (w 0x3d74742453f9d0e 0x25e22b7c3691006 0x17ce3f581cf1cc6 0x21cc6bb81d70ce5)) (q (w 0x20f404385f30a5e 0xf2c1e084371b26 0x18722f9c4190fd6 0x9c456785f31316) (w 0x9c643c82451df2 0x278c4c685e10c35 0x70c10082650bfa 0x9c42bc861c8be7))))))) (q (q (q (q (q (q (w 0xd3c4338a150be6 0x20f2138c36d06d2 0x16346bb842117f6 0x229413945f38b16) (w 0xe3c2f986fb04e7 0x21fc43385bf0bba 0x31ec2b68acf0bb2 0x1fac30d861d1776)) (q (w 0x21e41b48245069e 0xc140aa45dd84e2 0x1c0c31a86511126 0x1d0403a842b0b1a) (w 0x177430e82650ada 0x21e4138850110b6 0x9141b883690ade 0x3a140098d491df2))) (q (q (w 0x2a740aa42659006 0x6ea138c0750856 0xf8c74b803318e2 0xf6a1b4ca4d180a) (w 0x15be35380498092 0x31c43dd8c830376 0xfbc1db847709be 0x102c27c84f707ae)) (q (w 0x192435986cb0812 0x21c21081550c9a 0x2b3c08b8369107a 0xd141a083430efe) (w 0x352477c88651056 0x177600988031d0a 0x17842858bab186d 0x27bc26f8481138a)))) (q (q (q (w 0x219c00883e91e1a 0xcdc61b45f38386 0x1204099850b0bc2 0x137c26d8c7117e2) (w 0x213219bc1c30026 0x2fdc05880d91afa 0x194434286f902ae 0x3abc35b87230946)) (q (w 0x17cc19b83d70812 0xd3c3f58ef90386 0x21c2ee8bbb0c36 0x200c74280131a92) (w 0x3e0c75740b18842 0x21e40098d491df2 0x554139864a866f 0xcdc1eb84df0222))) (q (q (w 0x2c476d85d910fe 0x35241a787eb010e 0x15e430d85bf1df2 0x4c43c85dd0c3a) (w 0x3ba2058c8031d0a 0x30141f18e970066 0x2c4139c83d149a 0x114c0188a688163)) (q (w 0x37cc285870d011e 0x3a1410a8bf10db6 0x2e9471443379006 0x28342948a9713de) (w 0x16c2858047138e 0x352477c8337138a 0x1064278834f0fd6 0x2ee463884db0162))))) (q (q (q (q (w 0x200c74284df0222 0x12409943378026 0x13bc3dd81350d4e 0x13dc1db847707de) (w 0x1b2c204840b09f2 0x55432686490d66 0x44419b883d010e 0x219441584df18e2)) (q (w 0x200c6a486011df2 0x12605884190026 0x2fdc06c88f51099 0x102435b865102ae) (w 0xf8c226883d010e 0x106402483d707c2 0x352477c84f10162 0x1261a787eb0026))) (q (q (w 0x6843598fad0a01 0x2bcc0aa87410c9a 0xf5c1f1883d010e 0x68428040b19df2) (w 0x2aa19bc4191b12 0x14bc0d081e303f6 0x95429983910e82 0xcdc44785890816)) (q (w 0x55432689850d66 0x78e77c8405010e 0xe4442680751ec5 0x11c4e38a0d0e82) (w 0x78c41e8c050876 0x154285850d0ada 0x115409989c500b6 0x137c26d8c711906)))) (q (q (q (w 0x6dc3bf81170162 0x219c43c804910b6 0x3a140098d490c02 0x9941a787eb1006) (w 0x142c53b8e7a808f 0x36c2b884d50c3a 0x200c7428265008e 0x12040438fa4808f)) (q (w 0x3be406d89d91666 0x12620c883d0ae2 0x200c77c8245081d 0x11c40c80131a92) (w 0x3a140248097107a 0x25c0098d491006 0x147c6a440498a7e 0x200c02388190026))) (q (q (w 0x11c40c8253107a 0xd6202ac04910f2 0x94c2074097856a 0x2dc206dc83d0163) (w 0xae402a41e387c6 0x55417e8f6080ab 0x1eca132c253015e 0x14345ad856d12e6)) (q (w 0x1c3460281b50832 0x31c4088826500de 0x3be41f1825309be 0x20640098d491006) (w 0x1540248879008e 0x2064024887901b6 0x4c77c8d49008e 0x3c542c640499006)))))) (q (q (q (q (q (w 0x11e1a6804680ab 0x1e7a06dca4d1079 0xf8c53a43378026 0xede24084df13b2) (w 0x13e2137c26f1b95 0x275c3e0451f92be 0x29d4226453f82e6 0x1bd410088fe8bbb)) (q (w 0x13cc17488b48be7 0x21c02a46319daa 0x232c1eb87f50842 0x20042b6824509b6) (w 0x1ff471546338ae2 0x3abc0ba8ed48c9f 0x3bf45528d491c52 0x29d448c812107ae))) (q (q (w 0x120c26e84db0fea 0x20042408bf30bae 0x193c30e861b0ae2 0x1ffa327c0490c06) (w 0x25141c88397119a 0x38a477e87f50842 0xf8c2ae8a531d6e 0x11fc22d83b707ae)) (q (w 0x1ff426e84df08aa 0x2d21dbc5711002 0x1c4c2268ed10082 0x15c41c484f10c66) (w 0x14fc76a46338fea 0x285c5108eb71e12 0x121425186331dfa 0xe243fe83e309b2)))) (q (q (q (w 0x4846a489190222 0x2bfc76a453f876e 0x3adc7148efd02f6 0x11fc22d84ff14a6) (w 0x352429f84db08aa 0x48409f813d0282 0x242c30a83b70222 0x185a1dbce6b0c0e)) (q (w 0x23c4539453f8902 0x31e2242c4850b7e 0x3054400844d08d2 0x1c4c7688041090a) (w 0x232c3fa83890ffa 0x38a2020c17b09e2 0x13c402084a3154a 0x10626d83d71e12))) (q (q (w 0x14fc0208ee11df9 0x4fc09e81411a92 0xc6c08889190242 0x2c9473586071216) (w 0x1061c487fd076e 0xedc020853f09b9 0x10602486030c9e 0x15dc1f082150ad1)) (q (w 0x193c1a48041071e 0x10602486030ffa 0x128410a84d90ad1 0x3b5410187d701fe) (w 0x200209fc1110746 0x39f419887d117f2 0x1fd43d487fb0c0e 0xe140a0cb330aaa))))) (q (q (q (q (w 0x352451b8efd02f6 0x4fc5c483d707c6 0x4f46a48111070a 0x2f3409a89190242) (w 0x181c485831b0082 0x4f602486031cd6 0x39ac1c281350281 0x4f426f83e307ae)) (q (w 0x28dc77e817b0292 0x180c303890b0082 0x59c0a0413f8092 0x1041c28135027e) (w 0xf5c73586071216 0x180c09e84df07c6 0x55a09fc1490092 0x279c3248281145e))) (q (q (w 0x373c06f82d90d1a 0x31e20a0c1730c06 0x11b440080b7145e 0x132c2638b831dfa) (w 0x5043eb8aab0946 0x2ccc2aa8ed502e6 0xe1430187a90fe6 0x37bc48788b68283)) (q (w 0xcc67848ed509e6 0x10409a8141027d 0x39ac303890b0636 0xf8c3fa83d709ba) (w 0x124301813d09be 0x3c8c07d803a827f 0x1141d18bab191a 0xe0c3fe87ab08da)))) (q (q (q (w 0x1af45864045870a 0x17f477e87d7059e 0x372a0a0cfa11556 0x200478f84211efa) (w 0x128c2658b831dfa 0x3adc2aa8ed50282 0xe14599804508ce 0x181c48583450636)) (q (w 0x137c1f187f508aa 0x4f426e813f1a92 0x12430180411cd6 0x4f60908f90808b) (w 0xf8c3fa84210c61 0x35240bd8f0909be 0x18c4784413f827a 0x116022861c8283))) (q (q (w 0x37c6028d5d0fe9 0xdd43eb80a9014e 0x2242053c175069e 0x1fd403780a987c6) (w 0xdd65d8842102aa 0x29c3f882e90282 0x50c20081470222 0x5d42798f09179a)) (q (w 0x4441ba40a79daa 0x3c2409f82e90282 0x352476a817509e6 0x2c4209fc383027a) (w 0x66c3eb8ed105c2 0x29c09f87f1069e 0x15c440084f302ea 0x3c242df80490c06))))))))) (q (q (q (q (q (q (q (q (w 0xacc09e8d49055e 0x2f3402286150bc2 0x3b540208383070a 0x3642518eb0814f) (w 0x17bc73c87f50fee 0x22945718a6302a6 0x444346868f0c92 0x97c0a282e906ce)) (q (w 0x67c768806b0fe2 0x3bf451b819d02ce 0x4f46a48ed5014e 0xe0c78485e10566) (w 0x20040208385179a 0x16fc02486030ae2 0x1f5a035c0450c2a 0x2aac3fa8d491792))) (q (q (w 0x28dc5108fb50326 0x29e2aa83830ffa 0x1fc409fc2531c49 0x20042fe82cf05ea) (w 0x155430181750ae2 0x29c77e84211daa 0x1ac5e685d91db6 0x15c440080410c2a)) (q (w 0x5060248603008a 0x28942ae83971dc5 0x131c1e18eb71712 0x3bf42aa84210282) (w 0x2f342ec8edb014e 0x200430a806b070a 0x180c02080450ae2 0x3c8a053ced50092)))) (q (q (q (w 0x2e2444889191756 0xe141c183e309be 0x50405387f48283 0x180c020806b0ffa) (w 0x35c26e40a78092 0x29c6a48121027a 0x1041c28bcd0706 0x1ac2ec80450c2a)) (q (w 0x170c1fa84ee80d7 0x1fec27981030662 0x1a3c45286030fe6 0x5cc78482e906c6) (w 0x97c66540a79daa 0x6742618ed109f6 0x26140538efd146e 0x3c2417483630d22))) (q (q (w 0x5cc1da813514a2 0x39f448440a79daa 0x94c30181730292 0x29c5c48cb307c6) (w 0x181c18d890b1cd6 0x20042b68041070a 0x12430180450ae2 0x186c76a814900d6)) (q (w 0x1ac30d40a780d6 0x35e0c98a3680d7 0x35c77e8f1f04dd 0x1ac18d83451216) (w 0x352466383e30fea 0x15b42b88801014e 0x1243018041008a 0x1a6436a40418c0e))))) (q (q (q (q (w 0x11604382531a6a 0x23da035c2d919e1 0xb647c040a780ea 0xb6c52a88ee81af) (w 0xb640b98c30826b 0x50620e83da827b 0x14c1f7821d1371 0x4fa0a2c4090146)) (q (w 0x16a43e4413f8842 0x108445941478b46 0x16a449d8b0c8337 0xabe5728de30d1a) (w 0x3154356805307b5 0xace0118dbd083a 0x276a198c07512f1 0xdd60eb80871136))) (q (q (w 0x37c1dbc2d9057d 0x1c8c1598f848803 0xace12983670d1a 0x107637487170b41) (w 0x11a60788f6f17ed 0x1e52242cde51081 0x5d43b0453f983e 0x18563cd85a190ae)) (q (w 0x217a221c1730885 0x17fc3b246318bfe 0x8da327c7690c67 0x31aa11bcaeb033a) (w 0x94c3c6467387f6 0x3afc42c46778f3a 0x19fe0c68eb48cf7 0x207229fc53f0f39)))) (q (q (q (w 0x20ea34bc87d04a6 0x259c6de46bd99f2 0x21c3cd46d39bd2 0x1b6e19f8f288daf) (w 0x1c2e3ff860110ed 0x1c360e48e1b0465 0x7d2389c4250815 0x111426743bb8776)) (q (w 0x395453c84831306 0x123238dcd2f1c1a 0x1cde256872181ca 0x1dde491839f1595) (w 0x188a3dcc0d10361 0x2a843c846238016 0x1f7e7458dd68f93 0xd8c40d8a290ea5))) (q (q (w 0x192c32488a50d1a 0x1d4c57f880c8fef 0x22a447047fd8f1a 0xe3c4c18d509007) (w 0x211650b8d509087 0x238205ac1a50169 0x12ac27a4847997e 0x223e25584f8909f)) (q (w 0x137244dc0870d31 0xe5c7d348a988b6 0x23364528a289183 0x1912116c5190459) (w 0x6c09b87a90fe6 0x43c08682ff0096 0x19041b181570172 0x122c36286950ca2)))))) (q (q (q (q (q (w 0x6e070817314ba 0x103209bcaf709b5 0x1acc0aa88f19646 0x122436286c10ca2) (w 0x24661c48bb69217 0x1aa48ec00d192d 0x145c2ac406b82e6 0x251e0a48ea48a2f)) (q (w 0xbb22a9c1c50aa5 0x143c0f942ed8716 0xe2e1b985c483e7 0x1122e2c3850bb9) (w 0x954138404582f6 0x177621d8a2a84e3 0x3d5207ac5e701e9 0x1314110494f82ee))) (q (q (w 0x17161c485c48443 0xff603a825107f9 0x31e24580c70bdd 0xa7423e80bb0b91) (w 0xb844df810d057a 0x1a1432084b101ca 0x2ee49d870f0d8a 0x22fa14ecb130915)) (q (w 0x6a23ec1d70a6a 0xce46c2401b8962 0x3e1c0ab45c9867a 0x258e4ee878892bf) (w 0x185a4b2c24703e5 0x3ecc3ca49678b5a 0x25ee4698c8892e7 0xe9c00588cf1919)))) (q (q (q (w 0x233e6558ca71986 0x22464488c270825 0x21124bec19f09fd 0x10fc60a484588b6) (w 0x30ca4c1c5011266 0x6646b243418682 0x1fe24c5c4051ade 0x37924d2c85f0c02)) (q (w 0x1bfa317c3970c5e 0x1b4a4d6c91b19de 0x17c26f49b9872e 0x1c024eec05b00bf) (w 0x3bc43ad49e3895a 0x32c43d049e582de 0x37c3ab49ef8f2a 0x1d441748804942b))) (q (q (w 0x151c333852c943b 0x288e04387568ccf 0x1db204cc5810131 0x258c3d04a298532) (w 0xdfe1bf87d69457 0x1fa440b82db10f5 0x22ce17488b2945f 0x206c3a9819b102d)) (q (w 0x2906407880b102a 0x1e7439482e11a39 0x1e6c3c487a10e92 0x27e43d04a458f2a) (w 0x97c39449f98f36 0x81c47b4a518f3a 0x374c3ca4a558ad2 0x20fc7488c0894db))))) (q (q (q (q (w 0x29d641c883b0eae 0x1f6453bc0df0ea5 0x1e74043883a94ff 0x2a86170819a953b) (w 0xc8c3b8832f100d 0x2aae2e98c728647 0xa4623582910b71 0x279a561c3970911)) (q (w 0x14ec5264acb85b6 0x1594116856a959f 0x4ac09487ae845b 0x2bd61ab88e695c7) (w 0x1e6a57bce8f1075 0xd2a57fc7e701e2 0x2c361568edb05ea 0x2c463eb86030fd5))) (q (q (w 0x72c0e281c91db5 0x1fc47cd8abc962b 0x19440248603069e 0x1041a54b238daa) (w 0x18744f680610452 0xf842bb8a490ad2 0x3d1c7d94b419d0e 0x3adc25184f11646)) (q (w 0xd3c5a08ed51756 0x200458a80490c06 0x2d045108efd182a 0x180c58a8e87069e) (w 0x3941574b238092 0x3bf44008ed51e8e 0x2eac5108c151d6e 0x2c5474387f11682)))) (q (q (q (w 0x2c8c58880490c06 0x35741a88d48855f 0x2d0674383731002 0x1067438b5b0081) (w 0x2e242b485771755 0x136c26f847f00c2 0x2da42b44b5587d2 0x2d961f085770c3a)) (q (w 0x3b5407281811681 0x128c58a8bab1d6e 0x1dc41578b231622 0xabe02486030082) (w 0x3bf2591cb5516c9 0x3a1c5918a21055e 0x2c8c1c742af962a 0xabc72e8beb1cae))) (q (q (w 0x2d92157cb151d0e 0x15dc2b48a4900c2 0x354a591c3e11d0e 0x176674385d9055e) (w 0x27fc2bc8b0d0bf5 0x3a1c1c78b250bae 0x10459182af162a 0x3a1c68b8eda9683)) (q (w 0x3b6c2bc8d2b0a16 0x3a1c5a085490aaa 0x15e46954b418bb2 0x2d5674385d91db6) (w 0xabc30e834305ed 0x176476d85791682 0x3a543f843439d0e 0x187418d8f3a96cb))))))) (q (q (q (q (q (q (w 0x36f25b4cb651d0e 0x159c6a4850b0f8a 0x39741eb82c906ae 0x1a34391856907c6) (w 0x3c0c1a1834f16d2 0x3b6c2bc8b551682 0x17f41678e870bb2 0x137a164cb41055e)) (q (w 0xda21a1c561175a 0x4fc7128e5d0832 0x274209fce8704a6 0x111c20c8ed104be) (w 0x4fe09f8efd09f6 0x10477c86031d99 0x18742b6813e888f 0xe3c16782af1e06))) (q (q (w 0x1040e08b0d13fe 0x111c58a8b231d0e 0x17f416482f516ca 0x17f209fc2af1682) (w 0x286430e42af859e 0xdcc2b88b25168e 0x2c8c02085d9027e 0x1fba09fce87162a)) (q (w 0x330474042c998a2 0x153c1c285810892 0x1c2c521871c86e7 0x155c5a98cb8888f) (w 0x21ba224c1c30562 0x18043a84557879e 0xd5c10845818ed2 0x1c764c9848e8bb3)))) (q (q (q (w 0x1f1643686010ff5 0x141428485210e15 0x3d1c0c68cde8a43 0x108440549d18b02) (w 0x131c4424b0d902e 0xe444578a430a6e 0xfa45b544c7827e 0x2d4e66e87f49683)) (q (w 0x17f25aac42119b5 0x290c29b4b699442 0x1c2c0e78a110a4e 0x2dae1a882109423) (w 0x26944e8858102ea 0x290c442853696e3 0x173c2fb4b898722 0x2e6e09f854f06e6))) (q (q (w 0x8b25d1c4211001 0x3a025d2c5091576 0x2eb60e581c50392 0x2ec667e86010e5d) (w 0x313251aca35088d 0x10b45648b4b0686 0x395c5f5838f099e 0x173c1e3434387c6)) (q (w 0x231c4ed82c8878f 0x2b0c2fc86c11b3e 0x1424223870b0a66 0x2b1c22a83c70a0a) (w 0xd0c5a985cf0946 0x4fc5d68487038e 0x7b431b86f09593 0x43c1c98423007e))))) (q (q (q (q (w 0xb3c4e88fb309f2 0x74c0ec85f905e6 0x1b2c29085270a66 0x1b0449d8641118e) (w 0x179c07287370d8a 0x173c2c084a30f8a 0x3204521870b16a6 0x269424381c70686)) (q (w 0x14145d68ac91442 0x28d201fc13f078e 0xb245668d9f08aa 0x128c1e38505007e) (w 0xd0c5648c810b9e 0x121c5d6813f038e 0xe3c7398e1e807f 0x395c5f58343099e))) (q (q (w 0xd5c72641d987c6 0x276c20c82c91bca 0x8b411585050806 0x7041f08b530cae) (w 0xc8c6e541ed8af6 0x48471c872702fe 0x2eb403c8e4d1f2e 0xfc0f6422b96a6)) (q (w 0x2b0c36088c70d66 0x288456384550e16 0x121c0ec8b530946 0x262a0f6c13f175a) (w 0x3934043822b032a 0x92c20c82410a02 0x336c355862d16c2 0x2d7c36e86df0532)))) (q (q (q (w 0x6b40e682c1057e 0x167c4ed81d70a0a 0x13c45a987c5027e 0x160407283eb1492) (w 0x1a1431a86950992 0x1b0446386b30d8a 0x288456384551586 0x121c0ec8b530946)) (q (w 0x3a040f4813f175a 0x393412d4195807e 0x65416483570422 0x16043858a4303da) (w 0x44409f848703b2 0x288456384551492 0x14245d74195975a 0x288452483e1032a))) (q (q (w 0x3a7a0cacbad027e 0xd5c14941ed82ea 0x1c2c0f6821108c2 0x117c2418c690b72) (w 0x128c0ca89a5099e 0x7645a9803f0b02 0x65609f8bad090e 0x1cdc0eb850512d5)) (q (w 0x4a41ab82c9192a 0x8441e784c709ba 0x26946af870b03da 0x7645a981950996) (w 0x160409f8bad090e 0xdcc5d8422b8946 0x1acc4a28ad919b6 0x96e5a98ac30d82)))))) (q (q (q (q (q (w 0xd0e39786010e89 0x37940b3806f0159 0xdcc66d84211f66 0x137c090812b0686) (w 0x1b2c083825b07ae 0x2b0c360893b0d66 0x7b4108822b08aa 0x2d4c01f85810946)) (q (w 0x26941e483d10706 0x7641e784c70996 0x357c3858bad090e 0x84201fc13f032a) (w 0x2a4c52f4195944a 0x2eb409f803f0a6e 0x32c0da85bc807f 0xfa424d84dd1926))) (q (q (w 0x76652f8465154a 0xb2410888e71181 0xb2c0af836d00f2 0x2d1c6a885fd0686) (w 0x14dc5d6854f06e6 0x8ae09f803f03b2 0x17f4165815f0135 0x137409f803f03b2)) (q (w 0x269435a8ad882bf 0xf2c29084fb0dce 0x8ac66d815f0a66 0x2d4c1eb81d90a6e) (w 0x2e24385855d09ba 0x173c01f83e30a12 0x4fc2dc85cd071e 0x16020afcbad07c2)))) (q (q (q (w 0xfc0ec85370e6e 0x1602115c9a5027e 0x8ac1648357032a 0x108456c86b10d7e) (w 0x76429b84fb134a 0x2e243858b5307ae 0x65601f813f07c6 0x8440ac80e10b01)) (q (w 0x284401d806f02c2 0x1adc35886510dc6 0x10641e683c1080e 0xf5c0ec8537032a) (w 0x2e2426e811116a6 0x17341c7803f07c6 0x14145d683e1027e 0x16e428483e9036a))) (q (q (w 0x2620b0c15f027e 0x2844164803b06ae 0x101c35886e31ac2 0x10641e680791d02) (w 0x17f41a1824503fe 0xdcc5a28b4700d2 0x57c0b08cdb0a9e 0x16e42e685cf071e)) (q (w 0xf5c0ec8537175a 0x15742828b5307c2 0x2e2438583e9036a 0x4fc01f83e30a12) (w 0x16044e889e280d3 0x16bc16185fa8133 0x1a601f813f00d2 0xd0c4d28b9b16a9))))) (q (q (q (q (w 0x103420c807909f6 0x2d4c1eb803f080e 0xf5c04c415f87c6 0x2664d283e316a6) (w 0x10841a18b9b19b5 0x14dc4d280990846 0x2d4c09f803f03b2 0x56c108409987c6)) (q (w 0x3341628a630076 0xf341e08d9302ce 0x194404c84fb09fe 0x76429b815f0d6e) (w 0xd3c088813f007e 0x152426340998b02 0xfc0ec85371486 0x6cc04c80cd827e))) (q (q (w 0x302c2de8c95071e 0xf8409f8bad00d2 0x1a626e83e307d2 0x1dc27d8d2d0685) (w 0x3ca438c8987134a 0x76429b8bad0b02 0x2ef40888b5307ae 0x16e42e681290422)) (q (w 0x31b42848b8901a2 0xfc1f184dd00d2 0x5861a78099827e 0x25bc38c82270ef1) (w 0x1adc2c080990ca2 0xe3c0b082c902be 0x84428485cd1712 0x3440948c6d0b72)))) (q (q (q (w 0x13740888069177a 0xfc0ec8537175a 0x1a61f183e1027e 0x39407085d90591) (w 0x57c35886bf091e 0x115401f81d90a6e 0x1a422f838f019a 0xf8c5d683e1027e)) (q (w 0xe3c5d780698b02 0x14845d6813f08be 0x115424486c1118e 0x12b403484df09b6) (w 0xfc0ec8537134a 0x2662998581027e 0x7341f886b316f5 0x111c55a89450d82))) (q (q (w 0x108426d84550912 0x1c2c66d8a4d16a6 0x15242a783c50796 0x1a42cf85330132) (w 0x76429b89a5095a 0x2662c0813f007e 0x3363b886010f05 0x3ecc67e8b9b10f9)) (q (w 0x57e27c803f16a6 0x10640af80271809 0x60467784f9135a 0x48409586cb019a) (w 0x1c6424482111276 0x136c638811108aa 0x14dc256806909be 0x9e09f803f03b2)))))))) (q (q (q (q (q (q (w 0x17dc2b985cd071d 0x10642108cdb0b2e 0x57e01f8bad027e 0x334244818114f5) (w 0x137c26d812108aa 0x5862568a250422 0x31c455381b11899 0x57c5a983b31d2e)) (q (w 0x26401381610832 0xfc0ec8537134a 0x9e2c08069027e 0x294244810b091d) (w 0x66431d86bf1112 0x1c4c10886b70d62 0xd0c5a9807912d2 0x3544696892319b6))) (q (q (w 0x59c088845508be 0x13fc26f84db0832 0x14dc5d6802709f6 0x1a409f803f03b2) (w 0xf1c5d240278b02 0x2eb45678a430a12 0x4fc01f81d90a6e 0x2c1a04cc39100d2)) (q (w 0x14244578543175e 0x35cc5418210814b 0x1064469806f012a 0x293420b89bd037a) (w 0x117c0528b890c46 0x137c26d8c710222 0x12b41c88069175a 0x14dc0138099134a)))) (q (q (q (w 0x160409f803f03b2 0x9542b68a54804f 0x254108817904e2 0x269466d81bd0686) (w 0x2b3c4ae88d300de 0xfe5d68a4d082e 0x101c1f78379173d 0x2661e3822c80d3)) (q (w 0x1b143a48deb0f29 0x11542458a5d0ffa 0x136c6e688df0222 0x33542ae8cc709be) (w 0xb3c17a82f10696 0x70c71b831b0dfa 0x2eac29b8a210946 0x172c562857714a6))) (q (q (w 0x2960138933027e 0x15741c7847f09b5 0x2946d58e9d079e 0x24cc5298bab1442) (w 0x9c56285770b96 0x155c22440a5827e 0x2944ab82ad0562 0x2b1471b89330ae2)) (q (w 0x9e09f80270dfa 0x12246738d2715fd 0x2962448d9b0916 0x13d427c841f09c9) (w 0x1d2417487a08217 0x2a946ca849a827f 0x12ac6c6853682bf 0xcd436d41618946))))) (q (q (q (q (w 0x65609389028303 0x285c696844b0b89 0x140a0ffcaeb0a06 0x7fe0ff8aeb0876) (w 0x163a113c6030f15 0x8ae29a8de50d5e 0x96e1cb80f11459 0x3582138c689013d)) (q (w 0x294a158c07904aa 0x12c406142c38b96 0x14bc1c88f848187 0x15c456b8552858b) (w 0xbc63718ab88597 0x1a6217ac2c312ad 0x20a46ee873f02ee 0xdb640b87c710c6))) (q (q (w 0xdce3ce816d0ef9 0x1e821c9c2530b19 0x246450b43c19b02 0xf363e4880a878f) (w 0x24342c6860f09ed 0xd9c3488693130a 0xf460bf8766879f 0xfc642e818f0e85)) (q (w 0xe1a201c00d1a45 0x92431243878b3e 0x92616882d718b6 0x11c2223c0eb1ba1) (w 0x2f742fd43898712 0x173422f8beb0b72 0x11261f189bd09be 0xb0c6ed82ad12ad)))) (q (q (q (w 0x31b2156ce3710de 0x61c3a942c38a12 0x1de2230c7470eb6 0x2e6460a447182fe) (w 0x2fac72b838e898f 0x30140378c308997 0x207447f8b0d0b46 0x26ac2f885c10a66)) (q (w 0x13c422184bd0e2e 0xef423d44cf8832 0x43415f801f00f6 0x1a1447c8153021e) (w 0xfd426786510c82 0x202440884f909ea 0x13c422184bd0f5a 0x9e433c401f81be))) (q (q (w 0x2e415e89ab0b86 0x190434288a511f2 0x7c36a86cd0ca2 0x1eb4404844301be) (w 0x206c3a984bd09e2 0x9b200fcf210fb2 0x27f2087c6f50be6 0x202c4aa846b0252)) (q (w 0x110e1a98026877b 0xac411587d91036 0x1cc440b8ddd084a 0x206c1aa80268563) (w 0x128c6a8880f0956 0x103435886bf1586 0x14c440a8d110562 0x1ebc0188033011a)))))) (q (w 0xf5c22a846b08be 0x1bc40984df09ba 0x137223dc3bd101a 0x1fc4300881d1852) (w 0x142440a82b106aa 0x2554005806f08f6 0xac6406808d001a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,16241647730),(10,9335174016365330169934),(11,657604719695413264),(13,460550267830307604527801688089),(15,74960485185549673909714975),(16,827042477460455760500823244872),(17,1022662088029662530511866953759),(18,14362787926),(19,2039994),(21,72846304000435343800713398),(22,9150666050926625734753),(31,41875611017707683373925655967171690522),(32,16241868957),(34,2292159902540341516345998072627231),(35,16241926258),(36,16241868914),(42,34156139261164601313984526),(43,1000285777286429109445917474850),(44,1085497817962438868),(46,114363102224523),(47,10335936651),(50,11806461178465904492561),(51,203543699298603833271004418297796624095009789440016390),(52,826974172819597133426425659462),(53,2398324453952106733582),(57,673463562802440916150167601159),(69,114363102011531),(72,130870020295329207393058848),(73,114363102126219),(75,105565599809591),(76,1121529913046286504),(77,117659959279767),(79,931005871429744064899861381174),(82,846820507706706249576388157522),(83,1771076599854733148177),(84,13893181582),(86,515044717463179285298995609736),(87,19647221500734295821770766),(88,4169319980767008522271),(90,4543774792309250200229201235247240),(92,708186330525489717430808944659),(93,6957173539756478022558477596229657),(96,68623707732133345900019043124610875426),(97,1020135437826175645975857856537),(98,34457485285851971472023562),(99,511841506800300719987525046715560516452374),(102,138550948626460),(107,8929066367482266591257),(109,1089985472321437774),(122,1035928528602734689),(124,8855405529915917942896),(129,4464548965583463874585),(130,117659959222411),(131,12322888965331752706065),(133,8276094665860160089353458796740640),(135,9335137983169325006992),(142,155185875094005305429377127046687840534551),(154,36572404367797585294180384),(155,139102315454652),(158,2398324455051618361358),(159,1116979573369020446),(160,12175360039941720072202),(162,454662437844692661751063191137870361534478),(163,4464630027627306311705),(168,299598114081900267279946555406),(175,65289927304984464110731294),(176,8965955363578688839769),(181,1008893188419747873),(183,86871888371745),(192,1139514622124212257),(193,85771571175457),(194,1008911880117420065),(197,123158188392481),(202,1026944422649266333),(205,299615645461932311582263738393),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,1139536065151377565),(220,14905419600110310195234),(221,92918531571846),(222,1135039057291722886),(223,99515601338502),(230,23757471843),(234,30225580726326077035995175),(236,16309223639),(237,10847144912192706764806),(238,239478555724302879372056982676053456799775627191435274),(241,15168299147),(242,126456052383911),(243,131953677172766),(246,31133418919791602167963673),(248,7870367244415686452791706793541649),(249,277330306866150144393750085666),(250,297137347494716231541116469282),(255,8412728725735952588945),(257,2398346975798534291481),(260,132506251952273),(261,1771076599854733115406),(262,1342104577746755594),(264,138550948642846),(265,124258371461259),(266,102266125508746),(267,1116994968142667834),(272,139103322185943),(273,500916249596007452038377671161135122415682),(275,102265185525790),(277,299615645461887276137289482254),(278,124258371403944),(280,73450766964290252902662348),(281,1121528813870252205),(282,2398324453952576544793),(283,1121521666641600657),(292,7870322672226120327016601966919714),(299,945858186933665938),(300,123616834470152191827386402),(301,31435871731116144759070751),(306,34154552746572828708651022),(311,34156139337725794375401504),(312,931005871429888218022766116918),(313,133054866538574),(314,123709554942107),(316,14942159955973921456143),(319,8855274888140710928435),(321,11289920815357093109778),(322,1117024664621293736),(326,123159664599129),(327,132505043869835),(328,134156727574675),(329,837769598330101906),(330,1089971177462849682),(331,19647258430245742634549270),(334,5131749237812957813606754799583254),(336,113262180851790),(337,1080925487582421023),(339,136354474958935),(341,16980025523),(342,1139547611231617196),(343,136904768684089),(344,601703543708310077579033894976),(345,2292107900897482954227978061742111),(347,8966158068998334627974),(348,15168299194),(353,133606166192275),(354,100953866267494516076961823),(355,34155733486838173957087257),(356,138550948839478),(357,9335147008512736460969),(358,123154966519841),(373,61355900246275644908060686),(374,9335169526510873321641),(375,62263849025630569610133535),(376,15532703507747674275910),(377,1121529913448865973),(378,76473745663674070930456748),(379,9187523502581048852648),(391,1139544311555858619),(401,1135009371148263485),(402,7084252354570109820987),(408,1771058585456223633425),(411,16241279006),(413,1950076232918024206),(416,139104529948853),(417,138550948528144),(436,13960339625),(438,130875075275209289555501070),(439,1139543212178415823),(441,8855148809891133005857),(442,31133455808771750302711839),(447,9150449853955188408377),(448,14499591248083033849922),(451,9298280541962477576307),(452,9187564041576241553613),(453,9335174030110702010446),(454,5132066196407472442726687203328169),(457,1657386792527724609),(460,12027736550504451858438),(461,73450656270314461604733078),(463,936862535436583047),(471,1026919683100868776),(472,8486475169637500305608),(473,1035945575999725768),(475,11437274089914821189654),(476,7302553929377092452842147573727270),(477,297137347494756763937762803746),(478,8965982398372068835392),(480,1116979574979878942),(483,8892375604000980672727),(486,927847086958428193),(487,309519165554777856006695551008),(488,1116958682647896093),(490,31132754688364717290020886),(493,181424519471114),(494,8412728726839155613899),(504,9150593946049359388705),(510,2398346963154150572049),(512,11437274089914821238809),(513,8966153565948462940307),(519,2914878330060702744607),(526,130568453148416927244681254),(531,1008911880251736097),(536,8265082711157211136016),(538,4169432579004432842784),(544,8412728725739240947857),(545,2039991),(546,1085492869623087313),(547,11437373171306787553299),(548,9187573055923261415631),(551,1008923428546789520),(555,9335169526511208628397),(556,103375628089502813068115986),(560,1008911880116510744),(561,1080981022584717456),(564,26297162157928485549760526),(568,8264843959344669401113),(574,4464621029226292109337),(578,827020116169886806623438635022),(588,972895731106103367),(603,136354475982937),(611,9335169527061703065817),(613,125358889885900),(614,9335169526510806311126),(616,136354476007638),(618,9335169527061703049402),(624,963883576465236046),(631,307039356319737415769300418588),(633,1116994968679555130),(643,1360149214235279398),(645,16242229475),(646,15838961803),(649,9335151485171711508636),(651,9150670557827942711496),(653,139104396001466),(655,1508759207389298720),(658,8560329705974331482318),(667,14362820694),(669,1094500068877803727),(670,13282160193960348811304),(671,4868332949770555592031013840355358),(672,1360130521396756497),(684,74962293209726508034818248),(685,1117024664621220008),(695,213864340357195),(704,16912957464),(705,1135039063399170220),(712,9150512907648506642489),(713,1089984369185931279),(714,9335174030106943537182),(720,1035951066442899487),(728,134706483388595),(730,75264635318065312367788238),(740,1139535512979595432),(750,1013423729169129617),(751,9335169527061367193780),(752,1117027414004367540),(753,76171514204273961841918163),(754,837770146475106439),(761,139104395853993),(762,117651435413527),(770,307043587818360484003345612858),(777,7627097172625338603273428251639856),(778,1035951070201561121),(784,14351864145614343323654),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,31435871731116696058249230),(792,138553498427488),(793,16241369112),(794,3547439),(796,3481873),(798,139104530112700),(799,3449113),(800,3547417),(801,139104395894938),(802,163425615864559321056148537350),(803,188030850195478),(804,3383583),(807,16913416216),(808,3547423),(809,14499591230488700059682),(810,14647165183078376472610),(812,217711624732730),(813,224308694499386),(814,13892796555),(815,3186983),(816,6044886001461046055642087851098151),(817,3186987),(819,1085497268072366249),(820,3350827),(821,2398346971950981890080),(823,3481903),(825,14027432106),(826,3186995),(827,1080969474288787486),(828,1819518576525467666),(829,1080987070233444441),(830,1589801458478759958),(831,7600567518457978429473),(834,3547447),(835,9150679567770338803846),(836,1117010367546597430),(837,80273610948675),(842,3547457),(843,1135039060378615857),(844,8782530966338704686186579215245326),(845,3187015),(846,14647165200672710262850),(847,14942313105852063088706),(848,15052993570294320398402),(849,3252579),(851,3187019),(855,3023183),(857,3481935),(858,3514703),(860,3187027),(862,1080977173152120881),(863,3449175),(865,3514711),(867,26296202859679909463449614),(868,711649014735487006),(872,4169432588351824986129),(873,2914918868503589281814),(875,1035914782559559695),(876,139103456288956),(880,3383655),(881,3449191),(882,1400676665629884454),(890,139104395854000),(891,1080944184179867760),(894,139104933011629),(895,702641815480746012),(896,29319698112943136233275424),(899,9150404801458388541468),(900,13245271208861257801798),(901,138553901662310),(902,9187573055923462873261),(904,36574286124867380446691360),(905,12322933991431280402446),(909,9187564043225508806832),(910,12618482758210296528918),(911,8892199937224012447774),(912,12617969311017995788313),(913,3383631),(917,11806208973589243494429),(923,12618009843414642122777),(925,810742502202146832),(934,80273610948632),(950,282270278373146871828672757766),(954,12618117929806504124441),(955,569521335144991680368236150919),(963,1139543212044034234),(972,127004197142558),(979,819735405792378934),(981,837749804301860922),(983,864771402066083904),(985,34156139261156903793066016),(987,927821796849270862),(988,806238351946498182),(989,14315123807345938333762),(991,1008886590141939808),(992,10551929459065653248025),(994,16912957541),(998,133605831123122),(1000,24181431311140196295327758),(1002,1135006073687965820),(1007,123158187483167),(1019,710652543034696574494954684448),(1025,36574286196931570010882080),(1051,1288072926217846806),(1057,8892357587952331227312),(1058,8892357587952532611276),(1059,34154552733074675485425696),(1063,12987052816778924843040),(1066,1008905284121591904),(1077,1116991675178483832),(1090,133605160050886),(1091,1639378441399271468),(1093,12322934001327489499206),(1094,1080930438539124793),(1095,12987052816778589241376),(1096,8744783628215493673102),(1097,1360149212691685393),(1098,2629919),(1099,1445673074652561430),(1100,26599578080260235488075790),(1101,8782530970267750569991161833062431),(1102,9150621011627119288416),(1103,9298276039463033012434),(1104,113813211979918),(1105,1292568830941724704),(1106,3449209),(1107,3088705),(1108,14430150810),(1109,3088753),(1110,1117015867454554321),(1111,133606233923782),(1112,3383599),(1113,299615645461932312132623532057),(1114,36574286124865180886564896),(1115,12986944725439260139551),(1116,8486466157489234174016),(1117,2892063),(1118,34155733486838172413583382),(1119,4464580488031405129753),(1120,31133049944360135990435854),(1121,36573843430029008950460454),(1122,117660295020567),(1123,3481959),(1124,157782737469454),(1125,1720527),(1126,15532703509395867631641),(1127,69823878815974173909311670),(1128,16980476021),(1129,1026937277300465809),(1130,1360143716006101034),(1131,307042076661049923723839471650),(1132,1549697656571709014030),(1133,134706483790026),(1134,3023151),(1135,117659959279639),(1136,1441214007528063008),(1137,1139544856949137563),(1138,8855301932278463569979),(1140,1020099166546597742856454406176),(1141,1094477525801844870),(1142,1013423728900579470),(1143,11437526296992653131814),(1144,1504245710948884494),(1145,1657391190910009385),(1146,118211527385238),(1147,1771076599854733148174),(1148,10551974489564368805902),(1149,3800277004654282457102),(1150,9335137965575863779358),(1151,139104396050640),(1152,8523422700980246069390),(1153,125359426371738),(1154,1139547611231568050),(1155,139104396001482),(1156,19647258394216945615552526),(1157,217903744076425397510779166734),(1158,3514721),(1159,2892097),(1160,1139543211977023648),(1161,2951834876849242325006),(1162,3449143),(1163,29319845686869884500394006),(1164,132506722246861),(1165,1134987379708313724),(1166,1035946125621125267),(1167,1085492868750647441),(1168,4169256925423013724174),(1169,1026944424327389391),(1170,8301989711202151415872),(1171,3383607),(1172,1445722008624758840),(1173,11843201539279130247199),(1174,19647073926779507122053142),(1175,2810167),(1176,23878351220444054044270614),(1177,2072805),(1178,9335065930524431892640),(1179,2810143),(1180,26599578080260235488083990),(1181,3383639),(1182,3088727),(1183,1292563883072307222),(1184,151046518514938761147261861910),(1185,1292563332980850710),(1186,26599578134329822517215302),(1187,86445796998759649072373782),(1188,9150593984536427307062),(1189,12654903332112488210463),(1190,3514655),(1191,34155069282441684479819793),(1192,16309330098),(1193,118761685704851),(1196,133606502359210),(1197,2398346971950713405454),(1198,8892357580805170086086),(1199,279803768244540444497489870862),(1200,9298280537558256320614),(1201,7084369466306188484638),(1202,277330306866150151540777033762),(1203,1139544312227061971),(1204,34155069304946488477171729),(1206,14094557323),(1207,10551785325185745502233),(1208,8486340029205837258813),(1209,871577493332486215196691660830),(1210,13208413754460270542886),(1211,19647110820264355939139598),(1212,1771058585456223633422),(1213,8412683688093565460615),(1214,123709555220637),(1215,8486340030308973068315),(1216,16711983288),(1217,1139543211977154720),(1218,3481969),(1219,23879015370781403396653070),(1220,13557538989),(1222,1080987070167130256),(1223,1040445877024710791),(1224,1441187618644819985),(1225,13557252179),(1226,1121514518809747640),(1227,864792845160382608),(1228,1026938926702100680),(1229,968387732895285383),(1230,113808983597127),(1231,133605830877331),(1232,2029367051181713702926),(1233,2028404386284037923462673126735878),(1234,138553499009120),(1235,1693488165703065656),(1236,6862832853051513225232),(1237,13872496542762679066649),(1239,2398346971950981840910),(1240,936862532081139847),(1241,26296202859679909463449626),(1242,136343804387383),(1243,14094393503),(1244,31133049944370581350899734),(1245,774713154689261711),(1246,1085492868750647503),(1247,13872496542762075086873),(1248,1612345298024710199),(1249,16980541549),(1250,15167873163),(1251,13893157006),(1252,15167774859),(1253,9298086840439994327101),(1254,13872496541113814548536),(1255,139104396001450),(1257,927808048926761015),(1258,16980541501),(1259,86749762154834328348262425),(1260,16980541681),(1261,13208332681419566997559),(1262,1171595),(1263,1008906378532102201),(1264,118211057508499),(1266,1008893188418838559),(1267,19647258430258388293386262),(1268,16979501165),(1269,14094393491),(1270,16980476085),(1271,871584749322576784880501506073),(1272,16980082797),(1273,16979435581),(1274,8744526868602383892494),(1275,132506722107441),(1276,614090803520939385130840227870),(1277,132506252411087),(1278,14094557338),(1279,139104932765884),(1280,131951059542065),(1281,3023191),(1282,136352327213111),(1283,8486470663288824971407),(1284,8486470663288824971398),(1285,133605092835482),(1286,1040449725315760270),(1287,114363102093451),(1289,118211594494102),(1290,927784407883046935),(1291,1026944424662982860),(1292,7084401006900703273116),(1293,968389382498336903),(1294,1116994966531817529),(1295,68917073725762763497234582),(1296,1121521666642092236),(1297,113251778232335),(1299,105563787100214),(1300,282270278373169389826809610246),(1301,9150449851754554531870),(1302,3837386676579871416342),(1303,9150666030035837517881),(1304,1042418959786412277015595376678),(1305,1117016417008984224),(1307,15101141152),(1308,16980475965),(1309,139104060383445),(1310,126447528501272),(1311,963886330949066886),(1312,5030631862445970944704149973303328),(1313,9298194954326089850951),(1314,614090803521236674389535227934),(1315,133605160050838),(1316,1679514),(1317,16309199002),(1318,13960339654),(1319,12986944727638752886809),(1320,8855148803290908991518),(1321,136905573990569),(1322,71334076058059276346933262),(1323,819734300642762767),(1324,123617277192009961460531234),(1325,1080982122229792827),(1326,26599578134303431016529942),(1327,16309215434),(1328,6973675491067398676618),(1329,10551929440923711389721),(1330,1094498968359362743),(1331,123708817023121),(1332,127007620407462),(1333,134156727935186),(1334,1008919576832638991),(1335,16926990841650492131688462),(1336,11806479192865420607517),(1337,36574286084320138514333728),(1338,614090803521155562861629022240),(1339,864726316518465559),(1340,1121528813870252208),(1342,29319698144468883111936022),(1343,864791188308484119),(1344,1292586425275514912),(1345,29319698112917294823981070),(1346,9187573055923462873301),(1347,14094409915),(1348,1040432130444902538),(1349,86871888756769),(1350,1040449725517127830),(1351,16980394189),(1352,16926990841650492131721238),(1354,26599578134303431016497166),(1355,29319698112917294823981078),(1356,13577312604388730871887),(1357,26599578080272879938953242),(1358,1080977170870697999),(1359,12987052816778052313120),(1360,299615645461932311582196629529),(1361,4612122915974116999197),(1362,118761685926023),(1363,114363102478471),(1364,968389382498762887),(1365,139104529850525),(1366,13577312604388260962369),(1367,136904298914000),(1368,9335174031210213744855),(1369,1661876646850478150),(1371,10551929453568162258970),(1372,13208413754460270772294),(1373,1121523315976634537),(1374,12281397278),(1375,8966162581944348033224),(1376,14362001441),(1377,12618036865563303231567),(1378,139104933011692),(1379,1720525),(1381,36572404390318332344270870),(1383,1094500068877787334),(1384,9298167905236373741599),(1385,698140964632444952),(1386,11437373169657520209951),(1387,139104530301141),(1389,1040450275608510671),(1390,125358554308808),(1391,1121528814205984976),(1392,36574286084320138514137113),(1393,864778550032515136),(1394,11806425149669825052697),(1395,132506251927697),(1396,123709018054801),(1397,123708816728209),(1398,1445722007819452472),(1399,36574175471422335386845216),(1400,596758433233301074223644999712),(1401,34155069322960886986653713),(1402,1008911881929359393),(1403,8855473096552094556231),(1404,626471715292262001864601960480),(1405,679963),(1406,86749762154834878104272928),(1408,34155733468823776454246414),(1409,34156139369251542462447686),(1410,139102516641946),(1412,1135039062660997324),(1413,118761685827607),(1414,8855365002463449587776),(1415,36573216146123571549315086),(1416,133053390700598),(1417,103674723629439686550159392),(1418,16242221242),(1419,1695898),(1420,1695771),(1421,13892698183),(1422,7626953570371634206016490371997718),(1423,11806479219254303653917),(1424,1654811),(1425,16242024634),(1426,9335174027361922941128),(1427,1720395),(1428,680011),(1429,75264524642109967228846280),(1430,34155991687204313848217632),(1431,118761685950614),(1432,16980517045),(1433,1139547061408858324),(1434,118211594018951),(1435,14094393501),(1436,931039717331005828323848421448),(1437,139104060186781),(1438,136354476007629),(1439,1139547061408858329),(1440,133605092466827),(1441,1085494518957547718),(1442,132506990485703),(1443,132506990485680),(1444,76171477315283916290687186),(1446,931043344219167655751412547668),(1447,1139544311555875029),(1448,1139544311555596466),(1449,138552291049550),(1451,103375628089503363965288518),(1452,1302667),(1453,1286283),(1454,500951141668555817952761543786587066867726),(1455,16175087821),(1456,12323911273100780077126),(1457,100949475365906288218857486),(1458,133053793386560),(1459,837768498281513018),(1460,9187523509180333392056),(1461,138551418634270),(1462,1532043),(1463,1504313881341321230),(1464,138553499009057),(1465,1851531),(1466,127008761258150),(1467,16980222139),(1468,1139544312562475210),(1470,118211593429015),(1471,1040450275608019079),(1472,1139543211306008777),(1473,139104395927753),(1474,11437508310082001494038),(1475,1139544311555645621),(1477,16242098381),(1478,15237406969485557424159),(1479,1860102650487038022),(1480,9298240001318688735419),(1481,1085492869623111840),(1482,1261643),(1483,9335169527060830519496),(1484,1139547061408899277),(1486,1040450275608092807),(1487,6774572421017909044438524787998786),(1488,1044962122311057576),(1489,8855274878243026100282),(1491,132506319446221),(1492,132506721067057),(1493,1121521666105204940),(1494,16913309882),(1497,1040450275608289415),(1498,8560329705974532849870),(1502,16308740243),(1503,16980074669),(1504,139104932552885),(1505,9298276039463032750258),(1506,9335174022963138322619),(1509,139104395567261),(1510,16979959965),(1512,1139547611097399465),(1515,75264598474125008059359414),(1516,9187527987483609186358),(1517,1121529914053157080),(1519,8855364996965891448886),(1520,123159866687693),(1521,15101263953),(1522,76473745663680668939722921),(1523,927841589400092687),(1524,1044962122311327951),(1525,14564368591),(1526,133055269953741),(1527,1026937277166215368),(1528,124258371453066),(1529,16443416783),(1530,117659958239255),(1531,10551929453568162258958),(1534,100066833784975),(1536,134156727894231),(1538,13960339598),(1539,14429937811),(1540,36574175471422335386648601),(1541,1121529913046376658),(1542,133604220297363),(1543,9187564043225576104141),(1544,114363102503110),(1546,1139543212178481356),(1547,9187564043775399035049),(1548,864744460742484032),(1549,819754099772031030),(1550,34155991763778153507848224),(1552,76473265818621481326051484),(1553,1040449725315375251),(1554,26296534923593984359268377),(1556,1139544312562606291),(1557,1139547609419415733),(1558,133605092581515),(1559,9335174030109963845837),(1562,1139544312226742453),(1564,1135041812513890473),(1565,819734301381173264),(1566,74962367014717751138255046),(1567,116009685147786),(1568,972895730905047175),(1569,247605539200120032794440384522),(1570,9298023790046486437952),(1571,1116992769119412278),(1572,136351656190009),(1573,819708462119526429),(1574,133606166577322),(1575,8412683685340961161351),(1576,102266796220470),(1578,34155069282441685218099231),(1579,123615100291544634567647238),(1580,11806479223652350337056),(1581,14315123796898967068706),(1582,14905419607257672720418),(1583,123708950970513),(1584,819708462119526431),(1585,133605831155925),(1586,139104060137629),(1587,123709018071185),(1588,133606166700245),(1590,133605830647955),(1591,100059853537310),(1592,1654931),(1594,106115086336030),(1595,1117027412326662344),(1596,34155733468823776722681870),(1598,7637771781922016583734),(1599,86871082917903),(1600,73450766964290802591318220),(1601,837756402579759239),(1602,1139543210836074669),(1603,9298167937122211668057),(1605,16309199055),(1606,972895730300936330),(1607,571996609764109550677863374870),(1608,8265082710607321956496),(1609,98416425255046),(1610,8966135548799832473746),(1612,1896081971361939512),(1613,133605831139506),(1614,8966135551548611543186),(1615,1040449725315334291),(1616,1040455772025569414),(1617,1040450824827379878),(1618,968361341193633816),(1619,1040455773166624934),(1620,75264524642109967430238414),(1621,8523413693780991590534),(1622,15168299178),(1623,13557383277),(1625,963872585442344983),(1626,11031603344631304355874),(1627,34154552728561728801153046),(1628,1139547611231740086),(1629,1044962121573064870),(1630,128107534688406),(1633,127008760782983),(1634,1040450275608436886),(1635,13557293213),(1636,13556883499),(1638,123155973406774),(1639,1035951071812124711),(1640,1094500067468443802),(1641,1121528813870399654),(1642,1139547611231699126),(1643,16980541645),(1644,15168282794),(1645,138554572750960),(1647,138551350526011),(1648,837701420219359255),(1649,113260302041103),(1650,13577312602188029493265),(1651,12617969311018801094687),(1652,837769590141607959),(1653,7600896314770914394139),(1654,8855274911783164182555),(1655,12987070831177165439005),(1658,12322934001327489499150),(1659,827016490278240978391219650574),(1661,123708951240849),(1663,279805884750272098667825020966),(1664,927847086958313487),(1665,711622073411887134),(1666,4665464298171224442130085615763478),(1667,13208337187767973437495),(1668,810742502202261534),(1669,864790096045736000),(1670,8523413693231168536710),(1671,133606166544550),(1673,133606233923750),(1676,1121528812259319953),(1677,8892375604000980631728),(1680,139104396050608),(1682,1085495068646301872),(1684,7969961829223346978962),(1686,1026944424327389329),(1688,132504708554922),(1689,711635268088307742),(1690,12987016787981905813536),(1691,13577348635934797389872),(1692,13577348635934797389889),(1693,1085494518957547689),(1694,8892141388778314014750),(1696,9298194954321929101383),(1697,1121528814205984944),(1698,139104395681965),(1699,86867928686625),(1702,711604479078096926),(1703,819741997962567710),(1704,1085492869623120084),(1706,139104597450940),(1707,139104932790453),(1708,138549068783646),(1709,7084252339176946802713),(1710,34155733468823773904101398),(1711,133606166700233),(1713,9150666051479267508390),(1715,9298276032309361516649),(1716,129757540204716),(1717,124830151204836163210051598),(1718,1035858153482477591),(1720,9150296691430516383774),(1721,123155906691105),(1722,1135039062660710570),(1724,13893066891),(1725,1035945575932084363),(1727,819742004003135622),(1729,9335169527061702738093),(1730,124806650757288),(1731,1026919682631073959),(1733,13872496542763753201720),(1734,133605160050823),(1735,123615100178952994481725446),(1736,13557522589),(1737,136903225057464),(1739,69823804974949733793865862),(1740,13208413754460270772262),(1741,8486430102296889712670),(1742,127004197232670),(1744,1026919682631098536),(1745,927840490828922958),(1746,1035941176207327271),(1747,4169256924873257902105),(1748,837768498281513075),(1750,9187564043226314096808),(1751,1654867),(1753,1134975280180830263),(1754,1117019163639873575),(1756,16309215386),(1757,133605092892873),(1758,1504245711217672223),(1759,12322888959833657655327),(1760,11437373169657520111647),(1761,411077715929231053555777610326019267510278),(1763,132506319282349),(1764,139103389049005),(1765,1441214007528095776),(1766,123158188507169),(1767,11806208974138932191257),(1770,2914801757321091604502),(1772,292764764185214993),(1774,131954281414705),(1775,1080969476101775532),(1776,1035914782559445025),(1777,34154552728568325870919702),(1778,12322888959833724805134),(1780,1288072926284996630),(1782,122408351372412926619615298),(1784,10551929466762301792281),(1786,10588822942266880737311),(1787,9335079446271116304584),(1788,1695891),(1789,927808049665204302),(1790,13893066909),(1792,13960339471),(1793,1589895470011703334),(1794,8560329705972183736487),(1796,13960339591),(1797,117570471193471488694116358),(1798,1121530463808970936),(1799,8194885798074592952549514999496733),(1800,132505044361386),(1802,15839371434),(1803,16174915754),(1804,13577312602188029632529),(1807,1035951623716331725),(1808,117570471175457090184601610),(1809,1139543212379472041),(1811,1139536065151336608),(1812,9150675054829426393177),(1814,1022632166377712273343293677590),(1815,1026944424595849423),(1816,1396207697464320050),(1817,2914878330610055905297),(1818,139102785282236),(1819,139104933011644),(1821,1121528814205984849),(1822,124258706997407),(1823,1085495067438227601),(1824,1139543212379414673),(1825,166035852754982),(1826,91281500304240868482957350),(1827,96723363809133160428929056),(1828,34155733486838174628380704),(1830,1135020368278568975),(1831,123314123386407213708361757),(1833,3837386676579334406158),(1834,1121528813870317752),(1836,37783396393906147640672288),(1837,8928926761944420720733),(1839,16308715667),(1840,2914887322415409610766),(1842,113643491624268673533354039),(1843,13208332681419566997542),(1844,16443416730),(1846,133056813514957),(1847,105565599457344),(1850,1139543762806513837),(1851,7600761173241753772063),(1852,931005871798895159290219675704),(1853,1139535513248047272),(1854,927843788423381007),(1855,9298167906338033598497),(1858,16913416251),(1859,16913416378),(1860,111611772813446),(1862,13557522591),(1865,1135043453861503065),(1867,13960339595),(1868,864738961506164759),(1871,31133086873890274568036377),(1872,1139543212044009644),(1873,13893156945),(1875,9298276039463033053394),(1876,1040449725315760209),(1877,138555109081147),(1878,138555109621880),(1880,1040450275608486038),(1881,1080982122230399088),(1884,1017924576259162246),(1885,1135006073687965811),(1886,138552827338838),(1888,133605092483211),(1889,614090803558139162038822322310),(1890,16913416331),(1891,12322861933837510909966),(1892,864726315042070545),(1893,648584872768233488),(1894,837755296960430113),(1895,102264246001680),(1896,133053390389264),(1897,12483190808),(1898,16241868824),(1899,614090803336724210853124243600),(1900,1117010367815032890),(1902,9297870667660967288857),(1903,1080950782457413665),(1906,8265105217604838694970),(1907,1035945570160394329),(1908,1089982169760186482),(1909,217903743965704379781087436817),(1910,138554572169328),(1911,138555109081203),(1913,100953275899579284265820174),(1914,73450730016758360065032392),(1915,73450730070807053285834952),(1916,16241279009),(1917,126456320385126),(1918,133055940870240),(1919,13893156879),(1920,131953878524016),(1921,133057014612080),(1922,9150666047630171045977),(1923,136351925076083),(1925,9150593984536695742522),(1926,1720459),(1928,133605092442251),(1929,972895731106586825),(1931,127007485706375),(1932,16926990787607296603275286),(1933,1876170),(1934,124258841370826),(1936,136352328237113),(1937,118761685377159),(1938,1134975279509528599),(1939,1134975282328117279),(1940,105563720744993),(1941,279805883864684250897179738129),(1943,1089987120515678387),(1944,648554082684100624),(1945,79169199546399),(1946,139104395796656),(1947,8855364983771751915550),(1950,11807033199941621514272),(1951,837736055037173815),(1952,1080963973643771961),(1953,1035927979517337616),(1954,8892168412026620747834),(1956,111063157784675),(1957,138551015473182),(1958,1080990366620844071),(1959,8855473083354800594983),(1960,837722860897443871),(1961,747778050270980265729415659562),(1963,1657439569421598768),(1964,23878351220444054044270617),(1966,16980517052),(1967,1121528814205796521),(1970,1950076232918056982),(1971,475395272247743958994548637710),(1973,14094164125),(1974,132505111445677),(1975,1292580927314640918),(1976,10551893412126692392977),(1977,12359674331350228451345),(1978,123314123386405014953541657),(1979,1504311682318065678),(1980,9335137963375833579550),(1984,133053457252406),(1988,864791189852258327),(1990,29319698112935438443610129),(1993,11843318655411645177888),(1994,139101845553323),(1996,131952066560054),(1997,10551929466764516384793),(1998,123709554925713),(1999,123709554942097),(2000,123709554942109),(2001,139104395894995),(2002,7747992842361058353166),(2004,7747988333813628657678),(2008,2312442301262406305528384630046738),(2009,12987016787981637378080),(2010,76473745596118427252678844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e223dcd0f1029 0x133e2328b3515c6 0x1eba272ccdf0fe1 0xac402fc05f1cbe) (w 0x305476b42b1899e 0x147a281ca3709fe 0x6142118ec70956 0xf5c1f08503101e)) (q (w 0x1cc440684051026 0x8ac23d41859036 0x2de440b8ddd084a 0x206c40e818509b6) (w 0x1fc401387310c02 0x4840188033011a 0xac4571812d02b6 0x1bc1de84cf101a))) (q (q (w 0x128c58c8a8282b7 0x2a0a0c2ca4d0832 0x203458b81111832 0x203c20c8185110a) (w 0x204c0378acf149a 0x616019815b0f1a 0x1d4a115c4651669 0x1e340378c191132)) (q (w 0x8ac45c880d02b6 0x61401880331a1e 0xef622a8fa88563 0x20343c6806f1216) (w 0x1bc1de447b8456 0x202c11588b90f1a 0xcc687815b030a 0x1bc7d443bd8062)))) (q (q (q (w 0x3d9c3c644cf8f1a 0x1ac4178881a8a07 0xf5c0e6840d004e 0x44462b84df0dbe) (w 0x204c6a888170a06 0x205400c87ad1012 0x117c3f8880d0f1a 0x11a43ec8353099e)) (q (w 0x203c23d84a3077a 0x61440588b90562 0x56c3c6859f00de 0xcc687822b101a) (w 0x23c40ac41858062 0x1b1436086510d66 0x13fc2518e99091a 0x204c567880b1172))) (q (q (w 0x59c687880d0f1a 0x56c11581851b9a 0x61603780310066 0x137402d81230f5d) (w 0x2d6c3d742b1830a 0xac60c282b108d6 0x31c202fc18500bd 0x22e4794898707ae)) (q (w 0x121c3c6806f1016 0x11ac46587af0a3a 0x17c088805b0f5e 0x17e0ad81850562) (w 0x11ac16189fd0139 0x205428489c90f5e 0x17e0ad818500be 0x27243d782c31b71))))) (q (q (q (q (w 0x17c40681850a12 0x32c4658a06813b 0x11940c2805b0f5e 0x36e404e805f101a) (w 0xab202fc05f101a 0x7dc6d6409d8dfa 0x15aa0adccd31a86 0x1cc2156c56513ea)) (q (w 0xe3a158cf331d92 0x136a178cc691abe 0xef66dd84651922 0x234c1cf8bef154d) (w 0x322c1a7808f1026 0x1ebc1a7835316ca 0xd4c5b2439f869e 0x322c3bb447b869e))) (q (q (w 0x133e0c2851d1026 0x22440888ddd14a9 0x2bd464584df137a 0x6141f18aa7099e) (w 0x1cc403a881308f6 0x6161a783570f1a 0x784298850916c9 0xe7c0c288150756)) (q (w 0x6161a783530f5e 0xe7e12880750d31 0x1dea23dc1a50159 0x1e72267c877065e) (w 0x12ac244436d86da 0x21d444788568913 0x5cc3d045039092 0x1ec0ee451f8ece)))) (q (q (q (w 0xd3c1ab8dcc8a43 0x155e01789b08aa7 0x2bc18282fd07f9 0xff63ca87390ff2) (w 0x3a1a115c22b189d 0xdbc4de83531916 0x15ee1f18aa71e36 0x286a2cbc2531839)) (q (w 0x134423f85af81fe 0x248a268c443115a 0x12da268c4d117d6 0x170e2688c410886) (w 0x261410a8caf0725 0x6142e184f90d9e 0xf8c2a9800b001a 0x171620c84d11882))) (q (q (w 0xe3c547857712cd 0xff22e6c4db08be 0x10dc03780951402 0xff61f185cd0152) (w 0x10dc037809506d9 0x13e436a85cd0152 0xff41f185c30b8a 0x31040c285530832)) (q (w 0x15ec005800d09a2 0x236c30f436d869e 0xf8c1b689890af2 0x59c3d9436d8a76) (w 0x185c27f831b0ada 0x12045f5825f0c36 0x10ec49188cb1da2 0x179426f43fd8832)))))) (q (q (q (q (q (w 0xdb61b6804107c6 0xba42588aed11c1 0xd4c1b68e08886f 0x8ae07f822a86db) (w 0x2b3c4c68b21007d 0x34005808f0066 0xce70483e31d0e 0x81c1ab80a70421)) (q (w 0xd0c2a9856904be 0x336c46987771122 0x271c1d58e0907c6 0x6140198b170222) (w 0x2c0068e870456 0x322c1b6857b06a6 0xce1b683531d0e 0xce01983e31e35))) (q (q (w 0x6c201fc28d15c1 0x29e01983e318e2 0x29c6fc81b51959 0x38a455940338066) (w 0x14dc1c883fd0726 0x24044e3856d1e06 0x16c286841906de 0x136c22a84df1d2e)) (q (w 0x2c545b281e30a16 0xd4c013834f1d0e 0x35ea053c03307ca 0x137c030805b189a) (w 0x8ae01983e514be 0x280c24740a7814e 0xf9c02e8568851b 0x283402d8b1680bb)))) (q (q (q (w 0xa341c9436d87c6 0xe4426d8f0308aa 0x271c20c836f0ada 0x137c02d8a0f0a1a) (w 0x2d94285836d0a6e 0xcc0f1822b1d0e 0xd4c1a783e31e36 0x2a92019c0a701b2)) (q (w 0x8142ad40a79d4e 0x3e4c470420587a6 0x47c04481648457 0x328424a8c948113) (w 0xdb6702852c851b 0x32ac5fe8035189d 0x37c3b343fd994e 0x8567b6821489a3))) (q (q (w 0xf7e2178e1107be 0x3bd229dc551182d 0xec2260c3850982 0x64404443b19e26) (w 0x154e3578ce48113 0x217201ec03d00e5 0x1ce3f0875b117e 0x206a0ffc19d03fd)) (q (w 0xb847ac451f8a3e 0x25bc170893e8af3 0x299c510457b81be 0x106413945c389fe) (w 0x1a4c48684f91f66 0x2064174818d11c2 0x3ba2139c4bd008e 0x27622e2c3e31c12))))) (q (q (q (q (w 0x3964440857115f2 0x18346aa88808b9b 0x1c4408185bf0636 0x12f413988790b9a) (w 0x20643b2818d05d2 0x37c6f44103808e 0x37c29088f88b9b 0x110c3f583550f3e)) (q (w 0x634432882b0f96 0x35c0238819004e 0x190401380471032 0x13d436a86950ca2) (w 0x14860238819031a 0x23e4200823906cd 0x4c3f5879f05b2 0x1a54328868506a6))) (q (q (w 0x9c0238819031a 0x24c41c880da8473 0x37c43981d7145a 0x1e7c16c85330a86) (w 0x14ec00987eb05ee 0x1d94023881906a6 0x20f404585c481b7 0x106406d88791a6a)) (q (w 0x128c11c86d509ee 0x1d940c680270a42 0x40c43f80471032 0x20f421e85c48117) (w 0x1261a9804881b7 0x364472d42398fd6 0x350c690855d1102 0x75c439854319a6)))) (q (q (q (w 0x3d6419b42f7839e 0x1e7c32485cc8803 0x9141b380130d1a 0xb640c6840105ee) (w 0x4e43f80471032 0x1fac0138b6d01b6 0x40c43f808b0092 0x4444b740db8eca)) (q (w 0x364426f879f0efe 0x12ec30242f79d1a 0x3ecc1e783f9096a 0x21944158421155a) (w 0x11c40c8253031a 0x20f41f182f6879f 0x19244c2890d079e 0x2b9434686910d26))) (q (q (w 0x1fac16c80db10f2 0x22c01382f90092 0x1d940c6810310fe 0x2062045c0471032) (w 0x8fa06bc04701ae 0x22c43918639028a 0x2644724868d0d22 0x21fc01382f901ae)) (q (w 0x1d940c6807904e6 0x10ac023881904a2 0xbda06bc08b0e82 0x2b94013868d0c92) (w 0xf8c13987eb10fe 0x11c40c818d0066 0x35e3b280d7107a 0x9b47068c391ca9))))))) (q (q (q (q (q (q (w 0x150c11988ff132e 0x12f47c640db94f2 0x9a081c18d05d2 0x1924081887f05ee) (w 0x63416c89910d1a 0x21ca0a2c0471032 0x90442681d7074e 0x30141c8806f0e6e)) (q (w 0x24ec0a28419149a 0xb644c8868d1162 0x20f401983e30fd6 0x1d041288765031a) (w 0x51602388190116 0x1a4c486801309ed 0x9c0c682d91322 0x2064211810310fe))) (q (q (w 0x21fc0138f81008e 0x20643a084230206 0x35c43c8145008e 0x390a009c7650116) (w 0x110c3f58c0503ae 0x22c412880db10e6 0x11c40c89910d1a 0x128c27d408b8e82)) (q (w 0x35e009885b0872 0x15d4692836904d9 0x35c2f88af10a66 0x1a3c452808b10fe) (w 0x1d943a081891322 0x216c21c80471032 0xb6411c408b8026 0x20643b2808b01af)))) (q (q (q (w 0x35c40c408b808e 0x81c449833681b7 0xf8c1c9856d0ad2 0x1a3434888b1130a) (w 0x22c43c80db1322 0x20643b287410312 0x15c4742408b808e 0xe4c3348879041a)) (q (w 0x15a41ed856d0d5a 0xf5c02983f3043a 0x8fc20480a3040e 0x22c439189850c72) (w 0x9444c8868d0d22 0x164c06b80471032 0x1d040c4808b107a 0x22e02388190eca))) (q (q (w 0x1ac3cf80930b89 0xcc60287eb00de 0x1d94045841904a2 0x22e3a080471032) (w 0x2064128806b066d 0x164c11c8741008e 0xcda045c7650116 0x192402487eb0b9a)) (q (w 0x11c40c83670d1a 0xa3c2e240a38eca 0x112c77c80a3107a 0x28e009885b0116) (w 0x216c147844b0b89 0x216a06dc08b0026 0x1faa081c0130a02 0x1a3432480490b9a))))) (q (q (q (q (w 0x6743cf877f14e2 0x36c41e8103032e 0x28c12286f51102 0x4c42d8ef90896) (w 0x22c02388190eca 0x2c2c5248a168093 0x55442683910222 0x21c7cd8de90566)) (q (w 0x1924433882b0f96 0x12443c88e10d1a 0x1d94009885b1df2 0x28e19b80471032) (w 0x1774037806b0f3d 0xcc1f18c050fd6 0x94c051883d0876 0x4c42d804910f2))) (q (q (w 0x22c02388190eca 0x11c40c876501ae 0xe5c255848c8027 0x44459387d0808f) (w 0x43c6428d828093 0x28e1fb88d68117 0x1c8206bc2e1057d 0x12c06240db8962)) (q (w 0x8400083da818b 0x2e7c34d86a70732 0x12cc27582230f76 0x243427c84f7153e) (w 0x1a443498723130a 0x27f2010c4210d1a 0x13e2081c0331e5e 0x1afc365848d133a)))) (q (q (q (w 0x3042087c64b0c92 0x1aec22c4145885a 0xe0c2be8516843b 0x8ce2a987128447) (w 0x285c6088491158d 0x1d5c49187570ebe 0x3bda11cc4bf0ebe 0x8e4202875f0986)) (q (w 0x1d7c5cb864e8473 0x131425f84c30472 0x9b62848b5e8473 0xd4c1b88f3d0ea5) (w 0x1a547698167048a 0x1da42e085eb0e2e 0x2e4c1368013172e 0x13143b384c30946))) (q (q (w 0x15cc2cd89190a66 0x1d7c25f8445142e 0x12445a4426d8472 0x1d7c3038633187a) (w 0x8e425f84c3098a 0x8843b4423984da 0x76400942398472 0x354422e83b084db)) (q (w 0x3e92139c9fb09f6 0x2a94569428f88b6 0x116c4548f0d0936 0xace11c875f1aa2) (w 0x3b5217bcb170ead 0xcde09583551e22 0xcdc6528a471da9 0x13fa19bc23906aa)))))) (q (q (q (q (q (w 0xd7c2c7436982ce 0x8e40ec435f8bda 0x21c14743719daa 0x1d7c21d8d2d0eae) (w 0x13ec20c83690e92 0x1c0a147c3370472 0xe0e12f858d073e 0x10641c1833f13e1)) (q (w 0x13ec27f87250346 0x1d543a5828f06d2 0xcdc3a487530eba 0x8e4159876306e2) (w 0xa3c0ec864e851f 0x3bcc7b842398472 0xd3411c428f80ee 0x1da219bc3710567))) (q (q (w 0x28ec26943718bfe 0x32021c1c5711706 0x4a1cfc50916be 0x41404443b19a1e) (w 0x41671b80128113 0x2c5a1e7ccd50025 0xd6c23083f38242 0x35a21fcc75b1a8e)) (q (w 0x2f342b884dd1852 0x351c09080410b02 0x1d8461f8d0e8803 0x2341c8839702ca) (w 0xf5c22a874d128a 0x331c26e82a7177a 0x1d8c33f8041004e 0x22409083550802)))) (q (q (q (w 0xd6c23083570eb2 0x59c166875b1a8e 0x1d32153c3f90eae 0x13740b28467011a) (w 0x4841538b5b194a 0xd6c1668d4708c2 0x1602153c75b02ce 0x32742ae8b3b069a)) (q (w 0x3b541a6834f177a 0x297c76a42cd869a 0x100664d801287f3 0xb361a682cd07f1) (w 0x27920ecc2f103b1 0x1d4c1a88749059a 0x1dc3ee42cd854e 0x1dc41f43f98e5a))) (q (q (w 0x14d4039442b8e86 0x2174667885710b2 0x37040f7824080e7 0x19bc325891503a2) (w 0x260c27f41ef8c9a 0x237c06f82b2885b 0x118606f83368567 0x104a261c1a10e4d)) (q (w 0x16f400945218872 0x115428285ab0a77 0x15d61a28e268aa7 0xe322c9c9050025) (w 0x17d21c6c9811756 0x2eac615446188c2 0x16f60cf81948b57 0x3e22201c4030025))))) (q (q (q (q (w 0x1d4a2e0c0e5054e 0x3cc439445c5854e 0x6240bb87488bb3 0x69c4d041898bb2) (w 0x29aa0d5c1a90356 0x4a2eacb490baa 0x34cc3d045d992b2 0x119623280128bbb)) (q (w 0x4a144c2890025 0x174c00945cf8b9e 0x16de2db80128ba7 0x4a2dcc5b90025) (w 0x142400945bb8b76 0x17862cf85e08a13 0x4a2f2c8eb0025 0x16b400945b38b66))) (q (q (w 0xa562cf82948b5b 0x4a2e5c5cb0025 0x117400945d18ba2 0x117e22f801288bb) (w 0x4a236c59f08d9 0x282c009446b88d6 0x142e2cf850a8bd7 0x4a2faca650025)) (q (w 0x227c00945f79496 0x181656280128bf3 0x4a307cad70025 0x167c59946239692) (w 0x18de54280128c67 0x4a31dcb4f0025 0x1f34009464f915e 0x19a65ed80128caf)))) (q (q (q (w 0x4a33fcab10025 0x167c5c5469b981a 0x1abe2cf8b968d57 0x4a35dc59f167d) (w 0x318c00946db987a 0x1c4e63480128dbb 0x4a187c30f0025 0x32740094719977a)) (q (w 0x1c9666880128e43 0x4a393cc810025 0x2afc00947399786 0x1d366c680128e83) (w 0x360a3afcc010025 0x2d4400947658b3e 0x177e2cf85de8eef 0x4a3bfcc950025))) (q (q (w 0x36e4009479f985a 0x1f266dd80128f67 0x4a3e5cb870025 0x2f5c00947cd9972) (w 0x1ff62cf8bec8fd7 0x4a409cc4d0025 0x167c743481994d6 0x20f677b80129057)) (q (w 0x3b12424c59f1ce9 0x3b04009484d8b3e 0x21962cf8efc90b7 0x1352433c99f0025) (w 0x167c73644d58b3e 0x21ce2cf8b9890df 0x4a343c6870025 0x31b4009439b8736)))))))) (q (q (q (q (q (q (q (w 0x21fe52f801290f3 0x4a118c2310025 0x2f9400948819462 0x178e2cf85e2910b) (w 0x4a444cd130025 0x16c400942f385e6 0x1c3638680128b63 0x4a448c9510025)) (q (w 0x167c59148939816 0x1bf637e8012913f 0x4a17ac2f50025 0xd0400942cb8596) (w 0x22be55580128683 0x10246bc59f1621 0x58400940418b3e 0x236e5a0801282c3))) (q (q (w 0x4a224c4490025 0x26400942918522 0x18f631e80128133 0x4a161c2c30025) (w 0x17c00942f185e2 0x22e2cf808a80bf 0x4a146c28d0025 0x291c009409d813a)) (q (w 0xef61de801291cf 0x4a475c59f1e5d 0x130400940a7814e 0x23c664580128983) (w 0x40a263c59f098d 0xadc00941038b3e 0x9ce1398012856f 0x4a1cfc39f0025)))) (q (q (q (w 0x30d400941d983b2 0x4e2ea80128b3f 0x217a2eac8e51001 0x250c0ac48e59d26) (w 0x16341dd858a920b 0x242e1a687d88777 0x2f1248cc5ff0fdd 0x3cf249fc9190fca)) (q (w 0xd343f487d904a6 0x17fc34a87ef098e 0x128c3f284f50daa 0x10a460e4943927e) (w 0x3a8c27c44298a72 0x1a4c010890d0fba 0x94c214869f1c1e 0x1e9c3f487d9075a))) (q (q (w 0x1f8c5b684c7069a 0x128c3f287db0f4a 0x301c3f787ed090e 0x250c27684eb09ce) (w 0x1dbc625893f0ede 0x1cb453387d88853 0x1fba29cc17d02fe 0x1f8450b85ff16ee)) (q (w 0x88a214c7e50852 0x17fc3f487ef087e 0x24fc3f684a31812 0xcdc29c84290fce) (w 0x242c3b787e5142e 0x302460a87e88447 0x1fb425187e50e9e 0x17fc3f78b3d0fb2))))) (q (q (q (q (w 0x1f841a687d9030e 0x24fc21487e70446 0x1334111c8d70ede 0x1ff4265442989e2) (w 0x10a46178c14899b 0x128c27c84190fd2 0x13343ee44298fca 0x128c3f284291f66)) (q (w 0x27cc2c644298446 0x14e6210825306ca 0x14e43f486ab1829 0xd343ec84cd0fba) (w 0x1a5430189850fae 0x1f9421486d50d9e 0x10a63b78c4b0446 0x133611188c511ad))) (q (q (w 0x26dc08881530f11 0x275c14e845509ba 0xd343ec8f2102fe 0x1d3c3f6802511ae) (w 0x1334111876f0946 0x13343558a20899b 0x88c3f284290fc2 0x66479042239232)) (q (w 0x1044378c648333 0x88c3f284c51442 0xc62214c5ff0fde 0x1584582846d01aa) (w 0x49c6c88221166e 0x10a402086bb067e 0x10a611185ff0fde 0x11b60c981211205)))) (q (q (q (w 0x1fa41eb8c6118f1 0x1f743c48d91010e 0x29242658355182a 0x1042ff81270fde) (w 0x1f8411184a30fca 0x12b454042238852 0x305422644cd9be2 0xfec1c7826d097e)) (q (w 0x31ba29cc87f0f92 0x31ba3e4c175031a 0x1d3c3b7817f02d2 0x63423687e090df) (w 0x1d3c3f283510fb2 0x15d43ec48c590de 0x1e240ba81730fc2 0x1f943a7886f118a))) (q (q (w 0x11b43c4457582ce 0x1f943a787d902e6 0x16f416448c590de 0x21bc2ba87e5118a) (w 0x1f843e4874e8aeb 0x11fc59b45758aea 0x1f263f28f9d1a5a 0x3c841b188a7013d)) (q (w 0xc6c1a287130fb2 0x1fa43e482c90c7a 0x1a242ba844b1a5a 0x3e7421481ff046e) (w 0x27e0ce85010fca 0x186c27f8a3718ed 0x1e22389c19f068a 0x232c66384550036)))))) (q (q (q (q (q (w 0x1c4c3ec8f2107c6 0xb24012874f0fda 0xf7471747139bfa 0x1f2659b8d9108b6) (w 0xb2446b822104d9 0x1c4e38987e50f92 0x942ba88990f11 0x1f9c56382f08f93)) (q (w 0x1f24587839708aa 0x10a425187e5004a 0xf8443f47c98f12 0x1f943e48a1710df) (w 0x1f743f6874f0852 0x27c39687e508da 0x27c39680790e26 0x11b23e4c7130fba))) (q (q (w 0x1543ee48998fca 0x15b41eb83e314ae 0x235c19f861d1b22 0x1cb43ec841904be) (w 0x24647ce897d09f6 0x10a444c87890fd2 0x2cdc7d187ee80ab 0x1f9446b85ff1aa2)) (q (w 0xa3a02ac0550852 0x25da147c6490e46 0x237c70687d9059e 0x7dc60d85cf05e6) (w 0x1c342978d1b048a 0xe5c3f38bd90c6e 0x1e242ba87e50722 0x9ca179c0250b0a)))) (q (q (q (w 0x9ce2628d510c6e 0x3dc2214c0270e25 0x121c3a788df13ae 0x1cb43ee87ed0aea) (w 0x22643c48429013e 0x31443f781b70fb2 0x13ea2e7c7e5004e 0x15421487c90a72)) (q (w 0x1f940138c510fde 0x652214c5cf004a 0x37622e7c4290fca 0x1a3231bc78911be) (w 0x13ec20c8991051e 0x3c843ee86370aea 0x22643c487130f92 0x67c3ec809f0e5a))) (q (q (w 0xf5c6c8428f8b9e 0x19343598429081a 0x237c39685751ee2 0xa3c3f2827305e6) (w 0x1e2404f83f900aa 0x2882139c7dd1132 0x10e427d84c50712 0x9ce3f2828f04e6)) (q (w 0x3dca147cdfd0851 0xf5c232840911be 0x1542ba8d91166e 0x10943c483f90852) (w 0x9cc3f4828f0fba 0x15644c809f0e5a 0x115a04fc3e11b21 0x15fc30e8273845e))))) (q (q (q (q (w 0x15fc30e82290bb2 0x4444c9428f8dfa 0xfe66a2802685e7 0xa3c1fc82730ec9) (w 0x3c43fb894684e7 0xd2419e831b11fa 0x27642df8c8506de 0xfe43b2822f0392)) (q (w 0x3c1a214c28f1092 0x10b425b8e6f14e6 0x9421484dd02ba 0xcf418d8849056a) (w 0x21cc1c784810b7e 0x7242bf89d9168e 0xa3c1fc8765045e 0x180c76687f082bb))) (q (q (w 0x120424b8a0502ba 0x131c29489d9071e 0x9cc5a385990ace 0xcf41a4822f0452) (w 0x21241fc88730eca 0x5762bf81c9051e 0x8be40d83d10f01 0x1fe2139c3f11035)) (q (w 0x61e3f88771030e 0x2d0a147c18d0b89 0x5bc3ca4349968a 0xd5c2ba43d193ca) (w 0xfe60c6847087e3 0x17141fc8d5b101d 0x10a643c87b287f3 0x16c43af44718e42)))) (q (q (q (w 0x1fba294c4710802 0x1fa43658c1519de 0x1f746f48d5d0c92 0x21fc2ba80d907c6) (w 0x1e2459b876f0946 0x285c3f08465136e 0x15fe3a687e510de 0xe443ee8be7130d)) (q (w 0x1e242bf84a11436 0x21fc1eb8575136e 0x15fe23284dd0222 0x106421085590fd1) (w 0x15743f08bab0e02 0xeb43ee883d07c2 0x128450d83910746 0x14a423287e50aea))) (q (q (w 0x1d34251887f07ae 0x1fa460a82c88a53 0xf8c1f087dd1f66 0x1d34251887f0fca) (w 0x3412b80550fc2 0x1e240a986490d96 0x3642ba857f01f6 0x119426e81110a52)) (q (w 0xf0c2418adc8a53 0x34425088e70b72 0x18c29487a70196 0x11943f2887f09ba) (w 0x183c1a4838e80c7 0x3462848b5f0ae2 0x2ce21a4c06317e9 0x138441943c38dde))))))) (q (q (q (q (q (q (w 0x14a616d836289c3 0xe1a2acc69506c1 0x1eaa2bfcb2b1952 0x20722dcc1290256) (w 0x213a192c323064a 0x8322e7c529121e 0x10642c44637843e 0x145418985668ddf)) (q (w 0x3aec5d688910a32 0x7240e581c51266 0x235431a841c838b 0x24f42f841c98a6a) (w 0xc4e64388828397 0xc8e19283230fe1 0x26a192c94b0915 0x7c3c6409b8066))) (q (q (w 0x14567a8878a803f 0x15aa28cc9dd138d 0x146437ec1b1036a 0x33c4e383e3005e) (w 0xd5c04dc09b092a 0x14660eb8cb6819f 0x33c01b8495147d 0x33c0b18416819f)) (q (w 0x7fa04dc09b07c6 0x7141c740cf838a 0x7fe0e2890282c7 0x285a1c7c1c51245) (w 0x71450f470d838a 0x1c860e289988e27 0x2882222c1c50889 0x714311475f838a)))) (q (q (q (w 0x3e0e2800e8c47 0x2eaa3b2c1c51649 0x71460a47a7838a 0x1f960e28b928f93) (w 0x1aba33fc1c50cfd 0x71436d46af838a 0x1fde0e28c4e8db7 0xeba424c1c51201)) (q (w 0x71439243af838a 0x1c9e0e287268e4b 0x3542437c1c51a59 0x7143f54879838a) (w 0x22460e28da08fd7 0x20f2220c1c50881 0x7144ae483d838a 0xe6e0e2839a9133))) (q (q (w 0x8c21eec1c507b9 0x71448f4231838a 0x23160e28fb4914f 0xdba469c1c511a5) (w 0x7141c5436f838a 0x23f60e28df68717 0x361a480c1c512f5 0x7144674903838a)) (q (w 0x21160e28844919f 0x65217ac1c505e9 0x7145b44195838a 0xf1e0e283c69217) (w 0xe2211bc1c5046d 0x7142244389838a 0xbc60e282f08893 0x38ba1fec1c507f9))))) (q (q (q (q (w 0x714265491f838a 0x131e0e284c68997 0x210a2e1c1c50b85 0x7140ec4843838a) (w 0x4e0e2801283b3 0xe7a2dec1c50b79 0x7142d5439f838a 0x11b60e2846c8b57)) (q (w 0x6da29cc1c50a71 0x71406841b7838a 0x35e07280d681a3 0x191a0e2ca5906c5) (w 0x3ac2491c82101e2 0x1e3a04dcadb0136 0x24f66de893386aa 0x1d5249fc7a70135))) (q (q (w 0x250e410864701ca 0x14a44a2c31b1eb9 0x14245d382f0928f 0x25465f588989297) (w 0x1804417815d1d41 0x255630182f90a12 0x7662848b5f03b1 0xf8c04d83a712a1)) (q (w 0x199c598889092a3 0xd82333c571139e 0x20b418d824505b6 0x36145e88f5d1c46) (w 0x2ddc3e4866713da 0x17fc417815d0ae2 0x36f435b869503b2 0xd344048951103e)))) (q (q (q (w 0x25543f9837906ee 0xdbc704868a8ccf 0x2c5c6bc882f025e 0x207c4aa87f30bfe) (w 0x191c36086b31b7a 0xddc333882101e2 0x2dd40b1495786f2 0x9dc0e7865712b3)) (q (w 0x20b416d8ad51b82 0x14243f58809174e 0x36f440f8957069a 0x1b1436086850d66) (w 0x199c41080f10c8e 0xde41bb89550fe6 0x2d7c0b14647856a 0x1f2460786ba8ccf))) (q (q (w 0x1fca3f5c09b0ae2 0x191c3c7895506aa 0x255623288ca8c8f 0x255e0788b1902a5) (w 0x1fca4aec601105d 0x269c4ec49678c06 0x8f42b882450b32 0x1804180882d105e)) (q (w 0x1e3a2ccc7f3004e 0x2c5c399812d00ea 0x1064203881f087a 0x207a4b5c37906ee) (w 0x1bc4b58c05127a 0x24ca49ec37906ee 0x142c473882101e2 0xf8c708856b0996)))))) (q (q (q (q (q (w 0x1034121881f040e 0x1b9c35a8379127a 0xaec2cc82bf01b2 0x18d4370870f0d0a) (w 0xddc1be85270dd2 0x1666323882703ae 0x191e40482d90ea9 0x24f641682e10ea9)) (q (w 0x191e2cc834d0c8d 0x166432380271279 0x16c62d8861a8b33 0x191e1be83771381) (w 0x90415f814d1265 0xb6c2cc882904a6 0x24f60b98754829b 0x5ec39982371045))) (q (q (w 0x20243c78f2902ee 0x25ee04d881e92d7 0x209c5bb84cb0135 0x231c6de8647103e) (w 0x1a441bc83770d66 0xd9c346893b1246 0x16644148253127a 0x260641682db1266)) (q (w 0xddc6de897b1245 0x209c49d872306f2 0x24cc4bdc6e10c8e 0x17fc4c0882e9267) (w 0x1e9c5bb882e9303 0x24ec4bd89230bfe 0x24f457287549247 0x248c34685991052)))) (q (q (q (w 0x26041aa88090f1e 0x136440949239012 0x142418a83170a76 0x11a43d98820862b) (w 0xc5458b881f010e 0x1e3c4b5837b06ee 0x310a18ac3551246 0xd9416882d70436)) (q (w 0x18d446a896b06ce 0x209c32386e90d2a 0x1ec44128355062a 0x202412982f9000a) (w 0x238218ac5991052 0x1a5431a8685029a 0xddc0eb8ab90dd2 0xb6c2cc882906fa))) (q (q (w 0x162c45585ec8a77 0x22243128533054a 0x1ec441281cf03a2 0x2ca455c5991052) (w 0x22245d081f703f6 0x106405085330e66 0x1bc4c2858d0b16 0xad40a682410d02)) (q (w 0x14242cc882904a6 0x209c2ec856d02ce 0x23cc7d8414d8a76 0x22c448a86f90576) (w 0x198c455814d0cda 0x86c2ec820d0ada 0x143d88825040e 0x20a412982f9000e))))) (q (q (q (q (w 0x14ec41382db0b32 0x1e0848754800b 0x9dc2db85bf0bde 0x229428482bf0576) (w 0x23444174109922a 0x162c30985ed0ada 0x4240e788890a66 0x19b445888a50df2)) (q (w 0xaf20a6c5991052 0x16fc2db8277000e 0x229448a85ed0be2 0x2cc39940078a12) (w 0x1bec2c784190142 0x14cc1028201000e 0x73c03788891ac6 0x140a6823d047e))) (q (q (w 0xb6c2cc882904a6 0x20b429d88270a12 0x14cc003400582ce 0x1a3c08481cf1112) (w 0x20a4129800506c2 0x14ec41382db0b32 0xc342d84005905a 0x15b42db882f0bb2)) (q (w 0x17b42c585bf0c12 0x142441685991052 0x33641788932800f 0x22240e78507040e) (w 0x22944c280070a66 0x1a3434786911162 0x209c284800506ce 0xc5441682db0a76)))) (q (q (q (w 0x1664414880904a6 0x77c1d840059246 0x1ccc6338822800f 0x36c3aa40a18832) (w 0x161a680048167 0x282084c20719b1 0x222c203878f00f2 0x1ad4050cdbd081a)) (q (w 0x142441386470dce 0xad41bc837708e2 0x180c00285991052 0x259a0a6c0050fe6) (w 0xddc05941f7800a 0x1acc05040b39042 0x9c41680b30d82 0x20a41bc8377029a))) (q (q (w 0xae2050c0050b32 0x191c41380b38a12 0x28440f800503ee 0x207a002c6c1118e) (w 0x250c0fb80a112aa 0xddc2444005800a 0x1b7446740a186f6 0x9b20a6c5090136)) (q (w 0x1c320fbcac70e1a 0x17444ae4145828a 0x1a2c0f08b7502c6 0x2b1c2fa8f0d0fe6) (w 0x1f6c28488671032 0xf845f841fb800a 0x2dd41a981630403 0x1424433868b03c2))))))))) (q (q (q (q (q (q (q (q (w 0x117c5b980050fb6 0x1fca0fdc50903f6 0xd5c3c7420586a6 0x1ad4019881f1b7a) (w 0xde41bb8ab90dce 0x143ed882706fa 0x8f4221882c847b 0x8f600287db03f6)) (q (w 0x210a186c4390765 0x398412281111492 0x1f6c1a78809081e 0x183c49e8087000a) (w 0x207c300882f0ae2 0x1fcc1a78809061a 0x20a41ab878f06a6 0x7ec00287db047a))) (q (q (w 0xe145c1887883f7 0x1fcc24381fb12ba 0x1f6c11e882906a6 0x1b4c40f41fb800a) (w 0x239c4aa816701b2 0x1194563870d0fca 0xd5c3c781fb1042 0xde41bb823d1052)) (q (w 0x224a0fdc0050fb6 0x8f4414430d88be 0xc56232896c847b 0xddc0888087130d) (w 0x20243c7817b06f2 0x208c00287db069e 0xc5440f87b303f6 0x1574578431590b6)))) (q (q (q (w 0x29c3aa841905d2 0x1f243458701105a 0x207c48e84a30f4e 0xf8c0ec826d07c2) (w 0xc54232837906ee 0x20243c7817b047a 0x208c00287db069e 0x1f6c1ab887f03f6)) (q (w 0xd5c3ed40a7800a 0x3a5c345423d800a 0x36f440f8df91c12 0x1acc36588b70832) (w 0x12ac05086c11276 0x29c410837906ee 0xd3c404823d0f1e 0x7ec41180050fb6))) (q (q (w 0x1422187da8143 0xe7a050c0a1105a 0x180c10240a79296 0x1605080050fb6) (w 0xe40d783e70e81 0x160c0e08d630ab6 0x18ac10e40398a12 0x7ee453859a8143)) (q (w 0x187a102c3171c29 0x1f04418421d8906 0x228c0aa423d8eae 0x197c3318660862b) (w 0x86c17282e70c4a 0x3d4c4708dcb0482 0x39f43fd87a904a6 0xde651c836486ef))))) (q (q (q (q (w 0x36a41eb82291a61 0x166c20c8b310fa2 0xde4122861d1c46 0x1a341bb88010ae2) (w 0x55432686490cde 0xa844158f071cfa 0x180c0a480271cde 0x1474019834f056a)) (q (w 0x1f542ed81628453 0x142c2a88dc716be 0x39541c385fb0bfa 0x32621bbc5ff1056) (w 0x5540a8864b0b46 0x292404f81111dba 0x1e8c4158eef05c2 0x8121bdc3710bfe))) (q (q (w 0x8165578a4907fe 0x1a943598399173d 0x12d447c83810c9a 0x81442f84210976) (w 0x121c1f5837b12c2 0x210428e886d1056 0x17fc3d184a30136 0x816002853306e2)) (q (w 0x229448a8b850bd9 0x55c0b384fc86f7 0x2394170837b0c96 0x58c2a48a691dde) (w 0xdc42998087040a 0x1e8c3f780d90a5e 0x2ecc5bf845b187e 0x6455283ad173a)))) (q (q (q (w 0x128c04d88411236 0x301c4158b6d0bfe 0x29240b142059056 0xe061a6881c86fb) (w 0x3ec3d183711b4e 0x17fc3f7882b1236 0x20ac0eb8c071dda 0x17fc3f7820510ee)) (q (w 0xe66251849a870f 0x128c24f83a306f9 0x119c48d839908b6 0xdf62ff83870732) (w 0x2c241f18f1d1c11 0x1e0c4b78768870f 0x19bc08482428733 0x75c28583990c9a))) (q (q (w 0x2e442ff820510ee 0x17fc1c38841010e 0x42641582050a16 0x128c08484d90935) (w 0x4b43d181270222 0x359a084c5ff1056 0x148c4988533055e 0x192c2d38edd0dc6)) (q (w 0x3640ac890506e2 0xe1c42080870212 0x4bc096891b0f46 0x75c1be8111024e) (w 0x142c251882b1dda 0x17fc3f7820510ee 0x3bbc16783768213 0x210476e85791262)))))) (q (q (q (q (q (w 0xbc4e3837103ae 0x21dc25180d9006e 0x4b43d18127040a 0x261a017c5ff1056) (w 0x15ac1eb84d90932 0x19343378243040e 0x4440eb808702aa 0x59c3f28ad0855f)) (q (w 0x127422d889886ef 0xabc42083a907c6 0x4b43d1802f06ee 0x21dc251882b024e) (w 0x81428585ff0fde 0xabe251849e805f 0xabc1d18b2f02c5 0x128c102850b16be))) (q (q (w 0x5cc16c8930855f 0x1e8c420838106ef 0x36407d8b1706e2 0x246c01781d7055e) (w 0x17fc3f788771056 0x20aa017c2050212 0x84a017c02f180e 0x142c415802f07d2)) (q (w 0xbe4158353040a 0x58a084c24d0c59 0x21bc27e420587c2 0xabe1a9882a8427) (w 0x5cc2e688951b9d 0xf8c420876906fb 0x1e8c2ff82af0fde 0x20ac1a68355103a)))) (q (q (q (w 0x26fa1c0c31b0bfe 0xe6632585a3114a 0x3bbc04385cd02a2 0x1c343d38e7f06e2) (w 0x4bc26c891b154a 0x1fbc0178111024e 0x21041f483e1055e 0x20ac1aa87a307c6)) (q (w 0x119c26e41518bfe 0x21c09e8768873f 0xd3418c881d04ee 0xe041aa87a302a2) (w 0x1fbc41583e31082 0x391a0a8c5ff055e 0x142c16c8a690056 0x20ac1a6856b103a))) (q (q (w 0x192434685ff0fde 0x44409388371dba 0x36407d87a309be 0x127c64683711082) (w 0x116c0b183a30152 0x213448d8aa51e46 0x5444f085ff055e 0xe642bd402b9056)) (q (w 0x4b43c187a312de 0x20ac2ff8111024e 0xdc477784df025b 0x1fbc017802b0f4e) (w 0xae0a885ff055e 0x39fc21080871505 0xe063d1811110be 0x2abc777812d0ed1))))) (q (q (q (q (w 0x246c70488410702 0x2db404f84df1d1a 0xbc70b86731dda 0x27842ff82af0fde) (w 0xae015882b02a2 0x1c4427a85a30cf9 0xbe17080df02ea 0x20ac096c31709bd)) (q (w 0x17343b441518056 0x21da1c0c8410ca2 0xe660e781d70a62 0xe441cc8f2511b1) (w 0x1fbc1c086b7081a 0x158c1eb8207055e 0xf8c420802b010e 0x17fc79385ff02a2))) (q (q (w 0x3b742de881c8703 0xe621d4c14902e6 0xea446c86d30722 0xe0442f83710566) (w 0xf5c10382af0fde 0xac04381490ac6 0x5441f188411056 0x17fc4158f4b0bfe)) (q (w 0x65c01088648057 0x1e4780872f11c2 0x23d465e8e6f11fe 0xa841a8816706fe) (w 0x2c5c0b2835702c6 0x121c2ff88a91492 0x1fec0138f070056 0xd5430180410ee2)))) (q (q (q (w 0x142a0a8c00500de 0xac26a84c716fe 0x8447042af804e 0x3c1c2ff8865030e) (w 0x180c3b887fb004e 0x3e7a1c0c0051cde 0xabc78083810442 0xdfc15080790e5e)) (q (w 0x121c55e83510fee 0x10401381490056 0x1bc1aa81510b72 0x2a8476940798c06) (w 0x137c638813282a3 0xae4506850a8267 0x1bc3018e7d07c6 0x58a1c0c079055f))) (q (q (w 0x1374509830b1c6a 0x35c43ce43998936 0x29d4043853f0f36 0x1aec2b6855d0a56) (w 0x1e9c2488a6d1b9a 0xf8401584a30442 0x1b221d9c3e31a02 0xe8c1f3c7b7010e)) (q (w 0x32f447f83b3093e 0x301c1cc872111ea 0xe0403c802b069a 0x6921ccc3e307c2) (w 0x338c056c0ad069a 0x1b5c6d243a380de 0x29d404389f88767 0xffe456847a87d7))))))) (q (q (q (q (q (q (w 0xe041cc812d0ad5 0x135c02183fe825b 0x128438687a708b6 0x4b428583ad16fe) (w 0xac6c8834d16ee 0xe6403c899b19c6 0x278437e806f0702 0x1bf203cc3810732)) (q (w 0x21c2ee412d93c2 0xf9a1c0ca7507d6 0xd5409683e3180e 0xbe25e802e825b) (w 0x1eac23380cb09b9 0x4b603c812d0c06 0xf246ef85fd0701 0x69422680ab0796))) (q (q (w 0x338c0378a6d0746 0xe067948d0100da 0x13ec437845b1a51 0xa521ccc00d0442) (w 0x29a41c043a38556 0xd4014844d0703 0x3ec0378037138e 0xf9e03c812d024e)) (q (w 0xf9c5988269001d 0xe641a681a50156 0x1bc01b89c719c6 0x1e407f80fb0052) (w 0x49c036802b025a 0x49c056802b177e 0xdc4e38ce30732 0x3fc07d802900de)))) (q (q (q (w 0x2ae015812d00f2 0x2ac056c5771c29 0xe02055c3170056 0xd4014847b114e) (w 0xdc4e380fb19c6 0x22a40b1806f00f2 0xd3409680ab1492 0xa6015833d067e)) (q (w 0xa40d2c86f09f5 0xdc4e380fb19c6 0x124c09688a900de 0xa603c80ab09ba) (w 0x18742b083a30631 0x3fc00684df0052 0x4b401580ab00f2 0x18ac140857a8053))) (q (q (w 0xba055c0051b1e 0x692017c0051c9e 0x2ac01787f90442 0x1f40b1872f076a) (w 0x1dc44548a4900ee 0x235c3c58ed30542 0x1ea43fd80411906 0x271c01480271e0e)) (q (w 0x6407f80fb006e 0xac3018079025a 0x2d64157401980de 0x6600c8b6d0032) (w 0x28a2014c3e30bd5 0x2fdc1608dc10096 0x143288685156e 0x1cc40b8878c805f))))) (q (q (q (q (w 0x1ce201bc1890ea6 0x299c38640798a12 0x1e8c09081fe8157 0x6340b9878310be) (w 0x17c2096c16702fe 0x30443e870f1ace 0x112c170846f10ee 0x58c25187270832)) (q (w 0x13fc28088831082 0x33ec533882b146e 0x217c3a283a9046e 0xd443d1817502e2) (w 0x207442881670fa6 0x3b720c4c005025a 0x4b440e818906a2 0x217c0678744825b))) (q (q (w 0x1e8c76e817502e2 0x1e0a157c3510313 0xabc40e817f1ed6 0x4b4015818908ca) (w 0x62623281f6825b 0x142444489a70b6d 0xaf415f8277039e 0x33120fbc915114a)) (q (w 0x1282157c16305e2 0x126a1c0c3ad08ca 0xabe17882af08ba 0x1e7c3d987b90801) (w 0x14241c082af19b2 0x21403f8620855f 0xd543ce4399800a 0xea61a987e88747)))) (q (q (q (w 0x4e00985d31031 0x69c0d68e670f85 0x17cc5988da287cf 0x1754676829687d7) (w 0x9c43d88db05d2 0xd4c40b879d02e6 0xd3c07e80f901b2 0xd4c78040f98ec6)) (q (w 0x183a07cc0f901fb 0xf840b186dd0aba 0x3acc4738a1309b6 0x3f407c835319b6) (w 0x3f61d683b081f3 0xdde3b180df06ed 0x1e7454e813d0ec5 0xd407e43ff86aa))) (q (q (w 0xa940f940fd8702 0x4bc09886f68703 0x113608882288887 0x2a744c383d70265) (w 0xcc425883b15ee 0x4bc088801101f2 0xd3c40b83730f3a 0x3c02008c1230252)) (q (w 0x232c2014373825e 0x117606980cb0807 0x2bdc03e80830141 0x192c35f88cb1076) (w 0x117442580f1156e 0x34c08887c7016e 0x443f481290f3a 0x20ea050c00506e6)))))) (q (q (q (q (q (w 0x212a23dc8cb1182 0x32c050847b0806 0x21c4094879d01a6 0x3b7c1b980110fd2) (w 0x3c0416181230252 0x11ac26e8011825e 0x282065cf010143 0x4406582870206)) (q (w 0xd341ff881681a7 0x32c14587e901a6 0x4458b40cb84ee 0x59c0a18ede81a7) (w 0x158c26f410386aa 0x23640e78f4d1a1a 0x3c44f580c90206 0x341a987e91096))) (q (q (w 0x1e740438319040e 0x20ec00880cb06aa 0x36008839f01a6 0x1e743b1837d0751) (w 0x3bb419a881706aa 0xc6c069883b0142 0x360508f01001a 0x46002803d00cd)) (q (w 0x35a01ec0f7055d 0xa8c3ce406783ae 0x2600280088143 0x18aa064c0050c51) (w 0x1427740cb800a 0x3de002869c81a7 0x1eea081c0050d3d 0x143504123800a)))) (q (q (q (w 0xa1e00286208287 0x370a145c0051bd9 0x1413c42a3800a 0xcd60028e2084f3) (w 0x382a1b9c0051345 0x140ea43a9800a 0xffe0028e4e83ab 0x1db2201c0050c89)) (q (w 0x14060447b800a 0x120e00286988183 0x8a244c0051ee9 0x140ee4023800a) (w 0x116002804483bb 0x226a08ec0050239 0x140854491800a 0x1600280208217))) (q (q (w 0x13d2010c4430f65 0x18fc365810d0276 0x80c4b7864b0c92 0x1d8c0bd82d901be) (w 0x1ecc08881270efa 0x128c42c834d102e 0xe8c1a987e90e9a 0xaca010c1890042)) (q (w 0x5d4266410d8292 0x5ee25681ec8277 0x7b60788f6f156d 0xd0c10881791349) (w 0x35ec285887e8407 0x197402d83e503c6 0xe8e14082c08567 0x1974095812507a1))))) (q (q (q (q (w 0x110c21d8a8a8887 0x16c209812b024a 0x89a092c3e50cba 0x204c32e81310256) (w 0xf9432e82b300c2 0x18603088128827 0x110e32e83e50566 0x7b4249c4551195)) (q (w 0x49420b83910222 0xcc50680250826 0xacc32e805b07ca 0x1974098844311ae) (w 0x37e475c405b8066 0x31c402d81b500b6 0xace1438122824b 0xf7a1f2c2510a81))) (q (q (w 0x176217857300ba 0x1fba1efc5bf14e5 0xb6c58e441386a6 0x104c6d982bc882f) (w 0x192c41585a9122a 0x128c0438157152a 0x104e3b481731082 0x1fd43c58f9b0ea1)) (q (w 0x2860508816885f 0x1892221c9d3107d 0xf8c0924499850e 0x1dfa25ace09093b) (w 0x361411644bb8a12 0x13362108fa4845b 0x36a26bc6f90b11 0x132a277c76315ee)))) (q (q (q (w 0x13f604d84f5967a 0x7d213fc27f0fd1 0xd9c7d9829f077e 0x7d634686cb06ca) (w 0x14ae17080df1521 0x102298c57302c5 0x11c229dc16f069a 0x18741a6887f0aba)) (q (w 0x84229dc34f0a76 0x14ee0ba853b069a 0x14ec19983450421 0x5be1a8817502de) (w 0xb32199c2f90081 0x1d6a0b7c4f102de 0x1b6423842cd866e 0xccc4d2834510fe))) (q (q (w 0x1fe2199c34f05f2 0x33c0b78333069a 0xcce2848ba082df 0xf440b380ab09fd) (w 0x21fa055c35102de 0x1c341fd81b70056 0x2a2c6b984ff0a02 0x2ae0b383510156)) (q (w 0x1c7c39d817910a9 0x58a0b7c26704c2 0x6cc39c43a18742 0x88427f41b3836a) (w 0x2ac0c581670056 0x1104280453b811a 0x1cc40be87728883 0x62c19b81210306)))))))) (q (q (q (q (q (q (w 0x3ec29d81650156 0x4841fc417d82ce 0x5940be81838882 0x3ec05581670a76) (w 0x2340c1816482fb 0x60e07d80ab02ce 0x23d422883fb10fd 0x5f407d839b0fca)) (q (w 0x60c0b380ab0316 0x59c0c1818b0a02 0x33c01b417d8156 0x60e0558dcd1e52) (w 0x4a41cf417d82fa 0x1bfc0bf82388253 0x1374095812115c6 0x4ae094817d0156))) (q (q (w 0x11940be86030b71 0x4ae0b381ff0256 0x1e2a0beca1302c5 0x60a0b6c77102da) (w 0x1043d9412b8256 0x60c09583f90242 0x5b473740ab8156 0xc62095c0410c06)) (q (w 0xd540c1416d852a 0x6fc0d940ab8156 0x6d402084708307 0x18120d9c35506ae) (w 0x4840b242398aee 0x6440d9808d01f6 0xd54020408d8252 0x4a408f87b28253)))) (q (q (q (w 0x9dc2a9408d811a 0x47e0eb89db0582 0x2bc200fc01f101d 0xc7c1b241298832) (w 0x6ce08e8a7c8323 0x55c17f81390189 0x1c5c239865114c6 0x16fc2f7803f0e22)) (q (w 0xba400d84551032 0x1a14716403f81c2 0xa5638b870f018b 0x31636a80c50d95) (w 0x122a1cdc93701b5 0x229448a86bf082e 0xfee04388d8873f 0x48a20bc4551529))) (q (q (w 0x251a220cb570d72 0xbcc192453b8d1a 0x69c12142f3952e 0x1b34427453f8352) (w 0x174c1a38d548a83 0x154e0788348868f 0x1b7a2b1cdf517ed 0x50a2b9c1cd0196)) (q (w 0x251c3ee45838966 0x1d422c4c80b107e 0xc7c02b458b8eea 0xa1c06481f100ca) (w 0x2f2c4578d8480af 0x6be0d78ca680cb 0x3c2a061c0c30ed1 0x5120f8c4a30136))))) (q (q (q (q (w 0x163a0a2c09b074e 0x14020fac42103ea 0x36c3a9431f90de 0x106c27484f68b33) (w 0x1226244810a89d3 0xb8e27482e30c5a 0x21cc79a864302c5 0x22c22786328b37)) (q (w 0x3d12045c82b0ae2 0x4442cd808b1662 0x113e301882b0452 0x2cc47a28e2316cd) (w 0x1f5c41585b182ba 0x113e301808b089e 0x1043b881390089 0x1fec3d488010452))) (q (q (w 0x14486888e808b 0x1146e580058d26 0x20143fd80410ee2 0x20043fa87f90842) (w 0x108400240458c0e 0x1b54041833a800b 0x44c69a8335050e 0xffa09cc139022a)) (q (w 0xcee48b8a970972 0x2a0c1ec84b90b05 0xcec19a807d0fa2 0x97412c86250272) (w 0x14a41b3832b064e 0xdfc0208771000a 0x1fec30380450fae 0x1fe421088050f52)))) (q (q (q (w 0x20ac22788010fea 0x1f637c81f4808b 0xf0a022c6030089 0x2a7c427860b0516) (w 0x90a09cc6d50e2e 0x197c14381db00a2 0x93462d80ef01d2 0x124462c8de902aa)) (q (w 0x4e434a86350ca2 0x14740a482b51cfa 0x161440287a90ff6 0x7dc2a04139900e) (w 0x1f5c1bf85531cb2 0x14dc78588070272 0x201402281d901a2 0x1adc67a41398ff2))) (q (q (w 0x94c156848307ae 0x1fec0a48e7d050f 0x4e440084210f52 0x4e602285090ff2) (w 0x188a145c0d11d55 0xea42fb80ef082e 0x11e442742ad8222 0x229436581031672)) (q (w 0x192c324841f0836 0x1bb415681551506 0xb9462e8c5b0ca6 0x93425580870a3a) (w 0x14f45a64103848e 0x1a3c2e383b5114a 0x1bac382862502c6 0xab42fb836314e6)))))) (q (q (q (q (q (w 0x1f4c28e811105fe 0xe041b142ad8c02 0x229434685ef0be2 0x2a0c3258649083e) (w 0x91c08182ad02aa 0x180420787d3049a 0xa2c04384ab0f8a 0x2d7c2c281390a3a)) (q (w 0x3440ec85370a12 0xbfc55b4103808a 0x7dc347864b0a52 0x108414341d985b6) (w 0x21c43487cf10f6 0x8c631d8230850f 0x1c945ba8b5b1511 0x2a3c433811119da))) (q (q (w 0xc740f9428b8a12 0x229434685f106c6 0x2a0c3258649083e 0x91c446828b02aa) (w 0x12ac058840f0f8e 0x2a3c17882310a6e 0x21c284851d0292 0x7cc0588cda83e7)) (q (w 0x4e40228509050e 0x64403e41f38206 0x142414341918d1a 0x12ec22a829c8463) (w 0x14dc255800d145e 0x2a5a143c50908e2 0xa1c210832515f6 0x11c429b82310956)))) (q (q (q (w 0x3147d942878a12 0xa1c1648cdb05b6 0x14dc2a982310956 0x142408181f308e2) (w 0x2692062c139008a 0x40e062804501a2 0x31408180b110b1 0x27143d940c58272)) (q (w 0xabc07e84011926 0xfc3ab41038a12 0x20fc08185370956 0xfe02280c51066) (w 0x12d2022c4191c01 0x3c41cf40c586de 0x7ce02081328273 0xfc02d83e30292))) (q (q (w 0x18ca01fc03f0166 0xfc73742318ae2 0xa2e0688cde850f 0xa7601f87f1050e) (w 0x18d41d881cf1c89 0x2a0c36a8391060a 0x14dc255888f1602 0x1fc40a481031a02)) (q (w 0x205c4078b0d1036 0xa1c01f880b053a 0xfc14380b2807f 0x21e422d84da807f) (w 0x385c2868214850f 0x1c3426f8059088a 0x16614383c7097e 0x254c5d986030f55))))) (q (q (q (w 0x1641f083e90e1a 0x85622684de80b3 0x2ecc74481b51d85 0xf841f4870d12a6) (w 0x16601f8059042a 0x8c44ec81111cd1 0x162a10ac82b0452 0x115412984910d8a)) (q (w 0x2004114811109ba 0x3c1c3fd87a90fea 0x16602c8537042a 0x16210ac2530ec5) (w 0x1660a483590c06 0x1abc1f48c3f14d1 0x22a426f84dd0e26 0x122114c22109f6))) (q (q (w 0x13ec2fb845f0832 0x29c5a9808710f2 0xfc02c810301a2 0x365c7ce8c828093) (w 0xf2c142872508a2 0x2a3c17884fb0a4a 0x35a2118c1030a12 0x2dd46b180390382)) (q (w 0x6f41f081e10762 0x1424433810317e2 0x40e1188b730073 0x14240a4803f0092) (w 0xb0c25d404980b2 0xf0c5f708be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6510960528476104438311727892004893),(3,1040440376916238450),(4,1787947744971800582),(6,16107331696),(7,98967590600839),(8,203543699298621527954084307097896719574600089744842766),(9,1117019715275235442),(10,9335174016365330169934),(11,657604719695413264),(12,14429347855),(13,460550267830307604527801688089),(15,74961665822243225328312384),(16,1080982120619196528),(17,124836680667673517824933919),(18,14362787926),(19,2039994),(20,118211392782450),(21,16913195123),(22,9150666050926625734753),(23,71946777681972486200700469567958466566),(25,1695927),(27,105563720646689),(28,623996742056125354719361187954),(30,1040449722094084210),(31,74961924220780944774397983),(32,12483534963),(34,13892198415),(35,103367622153040725921095702),(36,5030609572270528208473769046704159),(42,123707273224246),(43,435581536260639390488881671462789463490566),(44,5030609572270528208436385651359775),(45,1695883),(46,132505044361402),(47,105562713768000),(48,1040442575000002674),(49,118209714733110),(50,9335137993613074735218),(51,11437526317885521584153),(52,826974172819597133426425659462),(53,2398324453952106733582),(57,74962256289213461228683351),(60,9298276032862875959410),(62,560805281397808215825753889614347641307168),(68,7896026206101581209739),(69,614091105531249589868458803315),(70,118208171581585),(72,130870020295329207393058848),(73,114363102126219),(75,105565599809591),(76,1121520565586559090),(77,127008090284239),(78,139104932790386),(79,13758849181),(80,1080969474289303585),(81,307042076661072441721976324130),(82,846820507706706249576388157522),(83,1085494518353674354),(84,13893181582),(85,1761313),(86,16980222122),(87,19647221500734295821770766),(88,4169319980767008522271),(89,127007486066802),(90,4543774792309250200229201235247240),(92,708186330525489717430808944659),(93,6957173539756478022558477596229657),(96,8376917447770183825685918350172194),(97,8356976751329743082153767724392480),(98,16980517071),(99,511841506800300719987525046715560516452374),(100,1823976541990764550),(101,1841990940500246534),(102,138550948626460),(103,123709487816849),(104,139104396042354),(105,37480390175749196260900892),(107,11437526309087280939033),(109,12618117929805699014681),(122,1035928528602734689),(123,1787984033285242952),(124,131955825238128),(126,127008022519922),(129,41210936219633879221536356720165765234),(130,139104932561010),(131,12322888965331752706065),(132,123616354697173141394128930),(133,1010265462141132823407404638240),(134,8301877106358865879063),(135,710640149700285549333606301718),(142,18943588268311194510422012576793886743),(143,886458763679773548575596142614),(145,1747451636638908488),(146,13893189766),(148,596758430023418982762189094944),(149,864793393640661025),(150,1134975279509544985),(153,909829389914701962),(154,36572404367797585294180384),(155,139102315454652),(156,1042382087327481035551121268767),(157,3579060207453001211929),(158,2398324455051618361358),(159,1116979573369020446),(160,12175360039941720072202),(161,1837523629186318408),(162,127008694264015),(163,4464630027627306311705),(166,1040449725315596402),(168,3772827802529504502886054693888032),(173,9187564045975429071030),(174,139104395567159),(175,65289927304984464110731294),(176,6862796847897752903769),(177,14228750536),(181,1008893188419747873),(182,465521978768795551508016021619),(183,596754805902705669437358473249),(189,3800466176182080233497),(190,968390482211733654),(192,1139514622124212257),(193,9298275986130812846194),(194,7896138809285666750528),(195,8265006138415385100321),(196,15101255794),(197,123158188392481),(200,560805281397808215825753889620395223695392),(202,123707608793245),(204,9150598470542459920441),(205,299615645461932311582263738393),(210,123709555376273),(213,30238918754318),(215,69823804979453880693768326),(216,94018043199622),(217,18943588268311194510422012579209822240),(218,124804368777350),(219,139103321989277),(220,14905419600110310195234),(221,92918531571846),(222,1135039057291722886),(223,99515601338502),(226,8296297847301297351307029624668192),(228,2454456322406842444385121481343014),(229,1544801199621603384),(230,23757471843),(234,3689614557359917850663),(236,38383912832128113174204519543524810774),(237,10847144912192706764806),(238,29233222134314316329594321042099601097795785900042),(240,1040448624394682482),(241,15168299147),(242,126456052383911),(243,131953677172766),(246,26297162157928485549760538),(247,10588822941716185341966),(248,74961924220789191112073274),(249,909829389914554483),(250,4594454426482128090202614164124268826668056608),(251,127247965455200005283831830),(253,1085497266796888209),(255,15100805274),(256,124258572779658),(257,9298167921731330768929),(258,14228742344),(260,132506251952273),(261,1771076599854733115406),(262,1342104577746755594),(264,138550948642846),(265,1013428677642551441),(266,131945757810712),(267,1116994968142667834),(270,1139540462661181628),(272,139103322185943),(273,119309226369078),(275,102265185525790),(276,76473708716141078648143987),(277,34155733468823776118898720),(278,111062755410088),(279,1116998271174115361),(280,42041865998560712719875990945503887474),(281,34155991682703462462791694),(282,2398324453952576544793),(283,136904298438801),(284,139104932700274),(286,86446092236693942233718810),(292,7870322672226120327016601966919714),(299,945858186933665938),(300,123616834470152191827386402),(301,31435871731116144759070751),(306,34154552746572828708651022),(310,14497276018),(311,34156139337725794375401504),(312,931005871429888218022766116918),(313,9150593972439249518625),(314,123709554942107),(316,1823976542863245327),(319,8855274924974552252467),(321,11289920815357093109778),(322,1117024664621293736),(324,102816485367922),(325,8892371080602693664827),(326,4685796232327918672635962653196402),(327,1008911876157349921),(328,134152969150578),(329,837769598330101906),(330,113943435466711315293397014),(331,19647258430245742634549270),(336,113262180851790),(337,50180385232885341968700090921890496518),(339,123149664657432),(341,16980025523),(343,127008022642802),(344,105562780213279),(345,247613398103517339262421909510),(347,8523359645634908962930),(348,15168299194),(353,127003996086386),(354,100953866267494516076961823),(355,34155733486838173957087257),(356,138550948839478),(357,9335137992515979124850),(358,14429192216),(369,3925101312742167678799194081404364583195639833),(373,61355900246275644908060686),(374,9335169526510873321641),(375,62263849025630569610133535),(376,127008157302898),(377,4097286926904836914725048960671766),(378,9335174016363585175666),(379,10335404056),(390,136904366006386),(391,1139534964834394226),(393,9298276029016866521177),(394,19647110820264355939172366),(399,123709286514833),(401,1135012671697158205),(408,1771058585456223633425),(409,1044962119358152818),(411,15101255704),(416,139101174407282),(417,138550948528144),(419,1139543209023873138),(420,819717807968346135),(431,7627097171416228316218063256559649),(436,15101263905),(438,1044962122311057585),(439,139104395862223),(440,16912375832),(441,247605841542286926641138581510),(442,31133455808771750302711839),(443,72539681603370369803403295),(444,11807055747626572316704),(445,127243907144476693860114454),(446,2914878330610928312345),(447,9150449853955188408377),(449,1139547061341593814),(451,1135039062660997255),(452,1121528812729393357),(453,1139547611097301070),(454,626472924366146531271154008233),(455,123709286916303),(457,1657386792527724609),(460,1751943688038268943),(461,10588976081697648336921),(463,1042382087327481035551121268758),(464,1040449725651321031),(465,11437499269896189689875),(471,98968060395688),(472,127006881923186),(473,69520835506141546326319119),(475,11437274089914821189654),(476,7302553929377092452842147573727270),(477,61146921975065661993044060364001869858),(478,8265109733854554488946),(480,1116979574979878942),(486,927847086958428193),(487,1139547610090487922),(488,123155906789409),(490,31132754688364717290020886),(493,181424519471114),(494,1013429227600077003),(495,74051170959814380025741344),(498,1360130522537607185),(499,1612415116274950179),(501,9335137983170264531022),(504,10670751777),(505,13892837533),(508,123158188490785),(509,2914774735723327381526),(510,8523413693780991590568),(512,124259243802738),(513,17530678889124769464139782),(519,2914878330060702744607),(521,5111704548361525822519486275903510),(526,130568453148416927244681254),(531,1008911880251736097),(532,124259243548786),(533,9150512881256066441231),(534,139104395993248),(535,86445796998760752275267642),(536,8265082711157211136016),(538,4169432579004432842784),(539,36574175475925385258205209),(544,6936866365004220860874691359342662),(545,1117005962520502327),(546,132506252378321),(547,11437373171306787553299),(548,1121528812393848946),(555,9335169526511208628397),(556,103375628089502813068115986),(558,1035946122198278258),(559,14295916658),(560,123698749366295),(561,1080981022584717456),(562,14430134386),(564,26297162157928485549760526),(565,14161174642),(566,15100797085),(568,1017931725769457778),(573,34456525915544701768908806),(574,4464621029226292109337),(577,1072086299564922604850210136078),(578,827020116169886806623438635022),(580,8276094665860160089348510792810521),(584,1072086300081508007804458500127),(585,1695827),(588,247603725516224686323537100806),(590,1695878),(602,1704143),(603,136354475982937),(605,8523341620242357043314),(608,9187514494833447780466),(609,8301904116418535981072),(611,1139547061341593715),(613,14564319436),(614,63472774930821286742712334),(615,9298194926832661831741),(616,1116958681976791063),(618,9335169526510940274803),(619,1855545176132223056),(624,1008923978100318286),(626,138551351525440),(628,12987070831176561827872),(631,846823530906807067739085791287),(633,1116994968679555130),(634,136354476007631),(638,1117019716215038159),(641,871584749544235018415329902624),(643,1360149214235279398),(644,15504007282),(645,15436898419),(649,9335151485171711508636),(650,837756398619541537),(651,9150670557827942711496),(652,34155954726156672849616918),(653,139104396001466),(655,1116998271308333089),(656,1085491219147604110),(658,8560329705974331482318),(660,11806461178467179749408),(661,36572035410388216220696601),(664,132507057684680),(667,14362820694),(668,1139528917252161650),(669,124528694558242137040150560),(671,20267163662),(681,819717810182938647),(683,114363102060679),(684,1950094376806318128),(685,1117024664621220008),(689,26296202859673312393682958),(695,213864340357195),(697,4206303523861793161222),(698,12214255649),(700,36572920876625051018059801),(701,36572035410387666330664985),(703,623997044324473768516387455091),(704,16912957464),(708,6490997545790706012679844773085216),(712,9150512907648506642489),(713,1139547609016713330),(714,9335174030106943537182),(715,34155991763778153507987488),(716,103370241671758487270981687),(717,9335169526507584569459),(719,1139540460714762354),(720,1035951066442899487),(725,9335174015815440072885),(726,134705409843314),(727,968389382498607239),(728,76473450461702601539272759),(729,124808731189362),(730,75264635318065312367788238),(731,134155586650226),(732,837756952268292154),(733,1099002567986659442),(736,67706930267846502879862807),(737,1121520015226699921),(738,123158187483160),(740,1139535512979595432),(741,139104933027954),(742,10551893424771143295001),(743,299610809352780439751368302624),(744,139104664330354),(748,129757875617906),(751,9335169523759611019379),(752,1117027411990839411),(753,76171514199764863649734771),(754,842271545871089778),(761,139104395853993),(763,14295449714),(764,9298276030116244635762),(770,139104932954226),(775,139104060350578),(778,1035951070201561121),(785,9298276032865023705202),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(790,15089887040847405711394),(791,31435871731116696058249230),(792,138553498427488),(794,3547439),(795,1342132616232787978),(796,3481873),(798,139102516641906),(799,3449113),(800,3547417),(804,3383583),(807,127558852591730),(808,3547423),(810,14647165183078376472610),(811,124259109585010),(812,217711624732730),(813,224308694499386),(815,3186983),(817,3186987),(819,132506319487176),(820,1121528813870317682),(821,2398346971950981890080),(823,3481903),(825,14027432106),(826,3186995),(827,1080969474288787486),(828,1819518576525467666),(829,1080987070233444441),(831,1139547609486778482),(834,3547447),(835,9150670508343744839794),(836,1117010367546597430),(842,3547457),(843,1135039060378615857),(845,111063224967282),(849,3252579),(851,3187019),(853,14362976371),(857,3481935),(858,3514703),(860,3187027),(862,1080977173152120881),(863,3449175),(865,3514711),(867,26296202859679909463449614),(868,711649014735487006),(872,4169432588351824986129),(877,9150666051477522923634),(880,3383655),(881,3449191),(882,1400676665629884454),(887,1657439569421631592),(890,139104395854000),(891,1080944184179867760),(899,9150404801458388541468),(900,13245271208861257801798),(901,138553901662310),(902,123709622509772),(904,36574286124867380446691360),(908,10537295986),(909,9187564043225508806832),(910,12618482758210296528918),(913,3383631),(914,112163609067634),(915,8523373160834522513522),(917,11806208973589243494429),(923,12618009843414642122777),(928,8560329699376724770930),(934,118761685311602),(943,136904298930380),(946,1139547610761756872),(954,12618117929806504124441),(955,1139534962686836850),(959,8338874179505261527154),(963,1139543212044034234),(972,127004197142558),(979,136903762043084),(981,837749804301860922),(983,864771402066083904),(985,14429667442),(987,927821796849270862),(991,1008886590141939808),(994,16912957541),(996,139104395927756),(997,1139534963089514610),(998,1139547610426032242),(1000,24181431311140196295327758),(1002,1135006073687965820),(1007,123158187483167),(1010,132506252402848),(1013,9335137995815252516979),(1022,117661637386355),(1025,36574286196931570010882080),(1036,134155922456690),(1045,16912957555),(1054,8486515702033878155378),(1058,1085491219684548812),(1059,34154552733074675485425696),(1060,1040449725315334286),(1062,16912572531),(1063,12987052816778924843040),(1074,123157785501792),(1077,1116991675178483832),(1079,123709286916241),(1081,1139547061341495411),(1084,132506252411092),(1087,14430060658),(1088,1042382087290659613793833115686),(1090,76473745650164368942637170),(1091,1639378441399271468),(1092,127558852329586),(1095,12987052816778589241376),(1096,98967590625448),(1099,1445673074652561430),(1102,9150621011627119288416),(1103,13758840947),(1104,113813211979918),(1106,3449209),(1107,132505379938449),(1108,14430150810),(1112,3383599),(1113,299615645461932312132623532057),(1114,36574286124865180886564896),(1116,8486466157489234174016),(1117,2892063),(1118,34155733486838172413583382),(1119,4464580488031405129753),(1120,31133049944360135990435854),(1121,36573843430029008950460454),(1122,9335174021313803706556),(1124,157782737469454),(1125,1720527),(1126,15532703509395867631641),(1129,116562259992721),(1130,1360143716006101034),(1131,102266796138550),(1132,1549697656571709014030),(1133,118208037216370),(1134,3023151),(1135,117659959279639),(1136,1441214007528063008),(1137,1139544856949137563),(1139,118761685434482),(1140,1020099166546597742856454406176),(1141,950359589014364275),(1142,1013423728900579470),(1143,11437526296992653131814),(1144,14295883890),(1147,1771076599854733148174),(1148,10551974489564368805902),(1149,3800277004654282457102),(1150,1139534964767449288),(1151,139104396050640),(1152,968390482009923719),(1153,98967590600871),(1154,16624574865262352122691598),(1155,139104396001482),(1156,19647258394216945615552526),(1157,1121523865665241272),(1158,3514721),(1159,2892097),(1160,1139543211977023648),(1161,2951834876849242325006),(1162,3449143),(1164,138550679855158),(1165,1134987379708313724),(1166,1035946125621125267),(1167,123709555376335),(1168,4169256925423013724174),(1170,8301989711202151415872),(1171,3383607),(1172,1445722008624758840),(1173,11843201539279130247199),(1174,19647073926779507122053142),(1175,2810167),(1176,23878351220444054044270614),(1178,9335065930524431892640),(1180,26599578080260235488083990),(1181,3383639),(1183,1121523315238363340),(1184,151046518514938761147261861910),(1186,16980516925),(1187,96723400707105666021908512),(1188,9150593984536427307062),(1189,1085494518353617010),(1190,3514655),(1191,34155069282441684479819793),(1192,132506655056079),(1194,14430101618),(1195,10552469903117176274975),(1196,1040455772965273766),(1197,2398346971950713405454),(1199,279803768244540444497489870862),(1201,7084369466306188484638),(1202,277330306866150151540777033762),(1204,34155069304946488477171729),(1208,8486340029205837258813),(1209,871577493332486215196691660830),(1210,13208413754460270542886),(1211,19647110820264355939139598),(1212,1771058585456223633422),(1214,123709555220637),(1215,8486340030308973068315),(1218,3481969),(1219,23879015370781403396653070),(1223,1040445877024710791),(1224,1441187618644819985),(1226,1121514518809747640),(1227,864792845160382608),(1232,2029367051181713702926),(1234,138553499009120),(1236,6862832853051513225232),(1237,13872496542762679066649),(1239,2398346971950981840910),(1241,26296202859679909463449626),(1242,136343804387383),(1244,31133049944370581350899734),(1245,774713154689261711),(1248,1612345298024710199),(1249,16980541549),(1251,13893157006),(1253,9298086840439994327101),(1254,13872496541113814548536),(1255,139104396001450),(1258,16980541501),(1259,86749762154834328348262425),(1260,16980541681),(1261,13208332681419566997559),(1263,1008906378532102201),(1264,118211057508499),(1267,19647258430258388293386262),(1268,16979501165),(1270,16980476085),(1271,871584749322576784880501506073),(1272,16980082797),(1275,132506722107441),(1277,132506252411087),(1279,139104932765884),(1280,131951059542065),(1282,136352327213111),(1284,8486470663288824971398),(1289,118211594494102),(1290,927784407883046935),(1292,7084401006900703273116),(1293,968389382498336903),(1294,1116994966531817529),(1297,113251778232335),(1299,105563787100214),(1301,9150449851754554531870),(1302,3837386676579871416342),(1303,9150666030035837517881),(1305,1117016417008984224),(1307,15101141152),(1310,126447528501272),(1312,5030631862445970944704149973303328),(1313,9298194954326089850951),(1314,614090803521236674389535227934),(1316,1679514),(1318,13960339654),(1319,12986944727638752886809),(1320,8855148803290908991518),(1321,136905573990569),(1323,819734300642762767),(1324,123617277192009961460531234),(1325,1080982122229792827),(1326,26599578134303431016529942),(1328,6973675491067398676618),(1332,127007620407462),(1334,1008919576832638991),(1335,16926990841650492131688462),(1336,11806479192865420607517),(1337,36574286084320138514333728),(1338,614090803521155562861629022240),(1339,864726316518465559),(1342,29319698144468883111936022),(1343,864791188308484119),(1347,14094409915),(1349,86871888756769),(1350,1040449725517127830),(1351,16980394189),(1352,16926990841650492131721238),(1354,26599578134303431016497166),(1355,29319698112917294823981078),(1356,13577312604388730871887),(1357,26599578080272879938953242),(1358,1080977170870697999),(1359,12987052816778052313120),(1361,4612122915974116999197),(1364,968389382498762887),(1371,10551929453568162258970),(1372,13208413754460270772294),(1373,1121523315976634537),(1376,14362001441),(1377,12618036865563303231567),(1379,1720525),(1381,36572404390318332344270870),(1391,1121528814205984976),(1393,864778550032515136),(1394,11806425149669825052697),(1395,132506251927697),(1396,123709018054801),(1397,123708816728209),(1399,36574175471422335386845216),(1400,596758433233301074223644999712),(1401,34155069322960886986653713),(1403,8855473096552094556231),(1406,86749762154834878104272928),(1408,34155733468823776454246414),(1409,34156139369251542462447686),(1410,139102516641946),(1414,8855365002463449587776),(1417,103674723629439686550159392),(1419,1695898),(1420,1695771),(1421,13892698183),(1423,11806479219254303653917),(1424,1654811),(1428,680011),(1430,34155991687204313848217632),(1432,16980517045),(1437,139104060186781),(1449,138552291049550),(1452,1302667),(1453,1286283),(1454,500951141668555817952761543786587066867726),(1455,16175087821),(1456,12323911273100780077126),(1457,100949475365906288218857486),(1461,138551418634270),(1462,1532043),(1463,1504313881341321230),(1464,138553499009057),(1466,127008761258150),(1467,16980222139),(1470,118211593429015),(1472,1139543211306008777),(1478,15237406969485557424159),(1479,1860102650487038022),(1482,1261643),(1488,1044962122311057576),(1489,8855274878243026100282),(1492,132506721067057),(1498,8560329705974532849870),(1503,16980074669),(1504,139104932552885),(1510,16979959965),(1512,1139547611097399465),(1519,8855364996965891448886),(1520,123159866687693),(1521,15101263953),(1523,927841589400092687),(1524,1044962122311327951),(1528,124258371453066),(1529,16443416783),(1530,117659958239255),(1531,10551929453568162258958),(1538,13960339598),(1540,36574175471422335386648601),(1549,819754099772031030),(1550,34155991763778153507848224),(1552,76473265818621481326051484),(1553,1040449725315375251),(1554,26296534923593984359268377),(1565,819734301381173264),(1567,116009685147786),(1570,9298023790046486437952),(1571,1116992769119412278),(1572,136351656190009),(1578,34155069282441685218099231),(1580,11806479223652350337056),(1583,123708950970513),(1594,106115086336030),(1595,1117027412326662344),(1598,7637771781922016583734),(1599,86871082917903),(1601,837756402579759239),(1606,972895730300936330),(1607,571996609764109550677863374870),(1608,8265082710607321956496),(1615,1040449725315334291),(1616,1040455772025569414),(1617,1040450824827379878),(1619,1040455773166624934),(1620,75264524642109967430238414),(1622,15168299178),(1625,963872585442344983),(1626,11031603344631304355874),(1629,1044962121573064870),(1633,127008760782983),(1635,13557293213),(1636,13556883499),(1638,123155973406774),(1639,1035951071812124711),(1643,16980541645),(1645,138554572750960),(1647,138551350526011),(1648,837701420219359255),(1649,113260302041103),(1651,12617969311018801094687),(1652,837769590141607959),(1653,7600896314770914394139),(1658,12322934001327489499150),(1659,827016490278240978391219650574),(1663,279805884750272098667825020966),(1664,927847086958313487),(1665,711622073411887134),(1666,4665464298171224442130085615763478),(1667,13208337187767973437495),(1668,810742502202261534),(1669,864790096045736000),(1670,8523413693231168536710),(1676,1121528812259319953),(1684,7969961829223346978962),(1690,12987016787981905813536),(1691,13577348635934797389872),(1692,13577348635934797389889),(1693,1085494518957547689),(1694,8892141388778314014750),(1696,9298194954321929101383),(1697,1121528814205984944),(1702,711604479078096926),(1703,819741997962567710),(1707,139104932790453),(1708,138549068783646),(1710,34155733468823773904101398),(1715,9298276032309361516649),(1717,124830151204836163210051598),(1718,1035858153482477591),(1722,1135039062660710570),(1727,819742004003135622),(1730,124806650757288),(1733,13872496542763753201720),(1736,13557522589),(1737,136903225057464),(1740,13208413754460270772262),(1741,8486430102296889712670),(1742,127004197232670),(1745,927840490828922958),(1746,1035941176207327271),(1747,4169256924873257902105),(1750,9187564043226314096808),(1751,1654867),(1754,1117019163639873575),(1758,1504245711217672223),(1759,12322888959833657655327),(1760,11437373169657520111647),(1763,132506319282349),(1764,139103389049005),(1765,1441214007528095776),(1766,123158188507169),(1770,2914801757321091604502),(1772,292764764185214993),(1774,131954281414705),(1776,1035914782559445025),(1777,34154552728568325870919702),(1778,12322888959833724805134),(1780,1288072926284996630),(1788,1695891),(1789,927808049665204302),(1790,13893066909),(1793,1589895470011703334),(1796,13960339591),(1803,16174915754),(1804,13577312602188029632529),(1807,1035951623716331725),(1809,1139543212379472041),(1816,1396207697464320050),(1817,2914878330610055905297),(1821,1121528814205984849),(1822,124258706997407),(1823,1085495067438227601),(1824,1139543212379414673),(1827,96723363809133160428929056),(1830,1135020368278568975),(1833,3837386676579334406158),(1836,37783396393906147640672288),(1842,113643491624268673533354039),(1847,105565599457344),(1851,7600761173241753772063),(1852,931005871798895159290219675704),(1853,1139535513248047272),(1854,927843788423381007),(1871,31133086873890274568036377),(1876,1040449725315760209),(1877,138555109081147),(1878,138555109621880),(1886,138552827338838),(1893,648584872768233488),(1894,837755296960430113),(1895,102264246001680),(1897,12483190808),(1900,1117010367815032890),(1906,8265105217604838694970),(1907,1035945570160394329),(1909,217903743965704379781087436817),(1910,138554572169328),(1911,138555109081203),(1917,126456320385126),(1919,13893156879),(1920,131953878524016),(1922,9150666047630171045977),(1923,136351925076083),(1925,9150593984536695742522),(1926,1720459),(1931,127007485706375),(1932,16926990787607296603275286),(1936,136352328237113),(1938,1134975279509528599),(1940,105563720744993),(1941,279805883864684250897179738129),(1946,139104395796656),(1947,8855364983771751915550),(1951,837736055037173815),(1952,1080963973643771961),(1953,1035927979517337616),(1956,111063157784675),(1958,1080990366620844071),(1959,8855473083354800594983),(1963,1657439569421598768),(1964,23878351220444054044270617),(1966,16980517052),(1967,1121528814205796521),(1970,1950076232918056982),(1974,132505111445677),(1979,1504311682318065678),(1980,9335137963375833579550),(1988,864791189852258327),(1994,139101845553323),(1996,131952066560054),(1998,123709554925713),(1999,123709554942097),(2000,123709554942109),(2002,7747992842361058353166),(2009,12987016787981637378080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142423880a710f1 0xf2c29240a783c2 0x2a3c178816309f6 0x7dc34742878a12) (w 0xc8a156c529053b 0x1cbc43782ad15d2 0x20043eb837f129e 0xab218ec7f5100a)) (q (w 0x3aac19182c905b6 0xab40ec8054855b 0x29c143831d1d56 0x11c429b855303c2) (w 0xfc02c80490a12 0x4cc5f988e28093 0xf8c27f891f09be 0x10436d405980b6))) (q (q (w 0x4cc21983ab0872 0xf8c02d84b5024a 0x1260a4803f0092 0xa2c3f840a79cde) (w 0x1240a4803f0206 0x337a081c0a70a12 0x11c40ecc1e1050e 0xfc05385090206)) (q (w 0x117a053c0490fe2 0x136c25a838f1cde 0xfc02480a707c6 0x1260a48dcd007f) (w 0x29e0b382090561 0x40e01f81490255 0xd0a01cc2310071 0x2ac0f0828702ee)))) (q (q (q (w 0x3ca45ad80a70072 0x40c0a4803f0092 0x59c01c81e1063e 0x12479480a716b6) (w 0x8260818149007e 0x232c25a845f071d 0x82602481030412 0x2ac3f8803903b1)) (q (w 0x12408180a716b6 0x52401f82091e52 0x17c38c87af1e2e 0x8247948b5b0206) (w 0x2a6201cc149007e 0x42a01fc50f0a22 0x13a454f81430966 0x3b607681568093))) (q (q (w 0x1f1a081c7b30a6d 0x155a085c1a70a0e 0x308c54b81b50832 0x36404d84a30222) (w 0x287457e41438f66 0x21fa0ecc42f042e 0xda104c09b07ba 0x1352118c16718be)) (q (w 0x1d42145c0390a16 0x1ffc3fa84211166 0xe41458f071002 0x16c1f181f28517) (w 0x219430181490516 0x128c7ce41f39056 0x163c11280a28517 0xb94173835d1a6e))))) (q (q (q (q (w 0x1d2c3b080a38a6a 0x89617487630eba 0x162156c56d0ddd 0x115c1a540598996) (w 0xac65988f5d1432 0x14d43018a1d1005 0x186c2df8efb1e02 0x13ea173c31b1056)) (q (w 0x16fc2518617055a 0x22944c28d8b0be2 0x14d41b1868f0d22 0x3c041738a1d055b) (w 0x10477d882b0562 0x7cc01c8f070c06 0xbb416541f39cde 0xb9e0ce831e8597))) (q (q (w 0x3d2174c94700c5 0x4443d940ff81fe 0x7660a481d885db 0xbb429b8033100e) (w 0x29f218ec1f3100a 0x12ac2108b01029e 0x115400d8750829f 0x14dc18e837f09ba)) (q (w 0x4440f9880505da 0x18742d68786863b 0x137418fc57113b2 0x36fa193c111064b) (w 0xf5c56186c10d66 0x14dc26e84df08aa 0x44407a87b302c2 0xcd60198b5310ee)))) (q (q (q (w 0x217c5738e330e89 0x220c3c18b53066a 0xc1417f8117064e 0x2c443d43358066) (w 0x21c219dc033107e 0x38410a434b8162 0xf5c1a5840f1372 0x14d421b87568697)) (q (w 0xd2c1aec83b1072 0x137423284df0a6e 0xcd401981110676 0xcd618e81f30072) (w 0x279c081c0f10205 0xd2e383876f0677 0x220c16482db0675 0x1fb461287668677))) (q (q (w 0x14a45ef888e8703 0x1b1449d86950d96 0x2961f184ab014a 0x154c56580550fc1) (w 0x115429b8381014a 0x137419284df0f66 0xbfc19a834b0676 0x44418e81170606)) (q (w 0x2960f980390292 0x15a17fc3c50a2d 0xbfc47f405780e2 0xa542f840718ae2) (w 0xbfe4a08296852b 0x119422e85af0f55 0x2e0428b431d80b6 0x10647d243258ae2)))))) (q (q (q (q (q (w 0x8740be4335864a 0x136c18d83e10aba 0x18c23888e70a52 0x21c19a421d88ca) (w 0x33c12b433b88ca 0x386439784cd0ff2 0x5240aa864d130a 0xcec40085351cfa)) (q (w 0x20140a48465123a 0x33e01987f50ffe 0x33c29b81d91009 0xc7c26d40cf8066) (w 0x1bd40fd84451922 0x7662b8860f1e6a 0x2be05782fd06c9 0x1a34057824503b1))) (q (q (w 0x7cc01981550c92 0x98c45383ea863f 0x338c2b881d90c1e 0x524019831f010e) (w 0xe40f980a5019e 0x99453a8a6c863f 0x52407c81890162 0x99443d40f98066)) (q (w 0x11543ba82148677 0x2bc67b83d709b6 0x14dc019833b0162 0x1acc32586bf01f2) (w 0x554324868d0c9a 0x2bc132883a815f 0xd7441f40af8066 0x3e429b80af010e)))) (q (q (q (w 0xe418f80cf0066 0x21fa057c1f3014a 0x3fc250839105d6 0x62442f40cf88ca) (w 0x3e60198b53019e 0x3d40b08daf1585 0x379420c80c281ff 0x192435980f90a6e)) (q (w 0x2d4c43b81550c9a 0xcc0a48e4d0066 0x30c058887c8187 0x2bc403888316a6) (w 0x2940f980390066 0x2c62328334815f 0x7cc05888c10a6d 0x2bc3f6803910ea))) (q (q (w 0x15415840c3810e 0x154c3f380470fc2 0x14dc32586bf128e 0x7cc324868d05d2) (w 0xef419240f98072 0x3e40438154842b 0x30e05780a50186 0x16241b780711499)) (q (w 0x31429c40f98072 0x14da174c465064a 0xba617482eb8aa6 0x3e4346864902a6) (w 0x2940f980390186 0x128c13640c3815e 0x13440a940f99f66 0x217407c86d50ca2))))) (q (q (q (q (w 0x2002136c18910f6 0x36417f87f901f2 0x62434686cb043a 0x58a10ec06305b6) (w 0x136c1f0855d0c1e 0x19240a980d91426 0x18c238826d043a 0x281417f421d88ca)) (q (w 0x29405788050fda 0x11c7d9887084db 0xa6c12c431f8956 0xd9c3fd88010cb6) (w 0xb6c29482ff1366 0xf9c13689d70e9e 0x192c32486e30d1a 0x87429b855302a6))) (q (q (w 0x7cc05780a50072 0x1bc58d421d8186 0x1154132848f04db 0x192c35f82659196) (w 0x255429b80f1156e 0x201443d87ed107e 0x1fd450a82fe8537 0xcd6031895505b6)) (q (w 0x1fd42c8855305fd 0x96219dc1f30fba 0x39e42948367054a 0x1f5c1bf88010cb6) (w 0x192c45287fb0f52 0x1fa212cc6490d1a 0x54c32586bf04ca 0x99416d82fe84cb)))) (q (q (q (w 0x7cc01c815304b2 0x223c20c84b484b3 0xa9670f805884cb 0x301439688f111a5) (w 0x19440aa806f00ae 0x1f8413286d50d2a 0x1f5c3f187a5054a 0x96407780f101d2)) (q (w 0xa6c19a85370676 0x2bc0528039043a 0x15e061814903e6 0xbfa061c6950e55) (w 0x220c3f782db1e4a 0x2940578057100e 0x1ecc18e8e7c80af 0x10341eb80fe814b))) (q (q (w 0x192c32686bf0d66 0xf5c35f871c815f 0x1ffc6f489b90c96 0x1ecc29b8a430fea) (w 0x32cc01986070222 0x3a60a481110f66 0x20140a480a5019d 0x2940c489a4814b)) (q (w 0x3a401987f50c0e 0x29601c81f300ae 0x1ae41ed800308b1 0x37941f681230d4e) (w 0x1acc32586bf130e 0x129c72681530c9a 0x1fec0a48939095e 0x181c52187f50ffe))))))) (q (q (q (q (q (q (w 0x29429b8cb30066 0x15c01c880501d2 0x15c300814903e6 0x4440f987b2814b) (w 0x1c4430685ce819f 0x6c2c040e99cb2 0x33c29b84dd08aa 0x201402b86070222)) (q (w 0x1a1a00dc0a506fe 0x39e405b84a30e9a 0x229446d86270bde 0xca4196860d03a6) (w 0x3c64548864b0646 0x15c3038153052e 0x1ffc40287a90ff6 0x7cc00d837f0fae))) (q (q (w 0x1f5c6708039014a 0x85c06340b7814a 0xcb40e988a50d7e 0x26cc14b8f190c96) (w 0x2dc29b80f1156e 0x1ffc3eb837f0036 0xe40528057100a 0x21e200dc0570c02)) (q (w 0x119410a40578c1e 0x2de5908152814b 0x55429b88b9015d 0x205440d80870162) (w 0x180440e83270072 0x7cc00d87f11016 0x6c407814906b2 0x14dc45c814e815f)))) (q (q (q (w 0x2c608887b31016 0x5242328d010999 0x6c405881703e6 0x12ac08e8a96819f) (w 0x3fc067853681ff 0x2bc40b8b0d0162 0x206c3d681f31016 0x6c4078039102a)) (q (w 0x11540f687d8815f 0x37e44658537030a 0x271c088839110fe 0x17c02d83e3162e) (w 0x2be00d81f3015e 0x1d4c39884b11dd5 0x45c0ff8773033a 0x12c449c40b18222))) (q (q (w 0x22e4058875301c2 0x202c3f881890a6e 0x1194509883c8163 0x206c0f980b0819f) (w 0x2c600d80af0072 0x101460288f11249 0x7cc05780b100be 0x2be3ef801b8036)) (q (w 0x2ae2058c1490461 0x38620883911e92 0x15c42f9860f114d 0x185c2df835e81ff) (w 0x1c8c2b688a50df2 0x4762038b030d62 0x53e66b85ad151d 0x13fc2318163126a))))) (q (q (q (q (w 0x59c1a18501146e 0xf5c08e41858256 0x117c29a839709b6 0x28420c851f079a) (w 0x2b040b3850105ce 0x1604050cf290156 0x1d8409580a7030a 0x5dc0b98149015e)) (q (w 0x2bc05880390036 0x53c56340b18036 0x3042b684d6823b 0x4740b1846f0c1e) (w 0x28dc27f84190946 0x4ac300881d0a02 0x202c05388170a6a 0x1eb40558ac102ce))) (q (q (w 0xe440a881b0fe2 0x2bc0a4801b0162 0x52400d80af0462 0x185c2eb88a68037) (w 0x120a053c57111fe 0xd9a057c6350a7e 0x2e8c3fa40b184ba 0x2c616b80b08183)) (q (w 0x6a041c08301d9 0xe5407b40ed804e 0xf6c35986a90816 0x3de0ab895f0c9a) (w 0x16d20a7c4a30139 0x5ce23285cb0cfe 0x58a053c543014d 0xb0c26e41778a92)))) (q (q (q (w 0x95400841858efe 0x74413f827b0502 0x15ec7678f5d0c72 0xdac088864d0af2) (w 0x55c76981a10832 0x1dc427f84fb0452 0x1184020882b0032 0x20143d487fb069e)) (q (w 0x1c32008c6030fea 0x1cba008c011113e 0x44403b81ff0342 0x51c170852b0d8e) (w 0x180c40287f50ea2 0xd3c46b80110a6e 0xd3c28484708023 0x67c0ff41d18022))) (q (q (w 0x7b60d084fe83a7 0xf5c26f80610265 0x25f427d84190812 0x67c161825680c3) (w 0xf5c3e884190a02 0x115426e84db0222 0x1acc03084a319ce 0x37a4325864d0d7e)) (q (w 0x14dc0788149010e 0x7ce0f0828680c3 0x3cfc0fb421596a6 0x7440308214842f) (w 0xb22030c011069e 0x44030806303e6 0x2194008c027069e 0xe445ca8dbc80c3)))))) (q (q (q (q (q (w 0x127c22d83a083a3 0x37c76942158936 0x108c2d88ece843b 0x4ca12bc82b0182) (w 0x139c1eb81230ade 0x95c27b840909d6 0x192435986cb153e 0x1dc46f48e7d0c9a)) (q (w 0x180c3fd88050082 0xa840a48061043a 0x3c429b82af00c3 0xc04160421d81b2) (w 0x2c10042578486 0x73c5ba8d0d02c6 0x14240f0847104ae 0x85c4024201869e))) (q (q (w 0x193448a866f0402 0x1846f480870c96 0x77c4814217843a 0x2d6c1a087b704af) (w 0x3c6212ccbcd0e32 0x73c12c8ceb0886 0x784547816316ea 0x87410b8b530a12)) (q (w 0x9c0a4834f00c2 0x85e1a788d700c3 0x8761a780610692 0xb240688d5d0fd1) (w 0x443f08949043a 0x18410b80630fba 0x6ba008c027069e 0x7044dd4061836a)))) (q (q (q (w 0x156c58b81330ce6 0x25441f18a4d0996 0x1840188cbb1946 0xe9c424805b193e) (w 0x36407885370136 0x2192030c0110292 0x4ce04d882b0442 0x26c09984f109e9)) (q (w 0x1ff402c41338022 0x2da0d7c82b10ca 0x2de1f182651176 0x5240d741c19e0e) (w 0x14dc0e081330022 0x9c00880610266 0x42030c34f11ae 0x50a008c0610166))) (q (q (w 0x1862328a8d00b6 0x3b2a099cdfb107d 0x23320a1c42b00ee 0x2a54537864b0b4a) (w 0x6be17080f117ee 0x7062a28d3b0665 0xe2426585e31195 0x14543fc421792a2)) (q (w 0x1dc40b48ed2843b 0x180c008825d8082 0x1cbc573877084ff 0x5c63a8817102d2) (w 0x802140c27f0165 0x339c36286350d0a 0x393418985f908aa 0xd3c2ba80f10292))))) (q (q (q (q (w 0x9fc00880ab1582 0x2682100c601004e 0x3c40a58303060a 0x232214bc0ab1582) (w 0x56648281590602 0x21c53682591ced 0x2dd40e7829702b2 0x7841008a8f02c6)) (q (w 0x2b042ba80f10292 0x142414080110156 0x702100c34f04fe 0x78433341c18a12) (w 0x80410e42598a12 0x2fc2100c0110292 0x7fc5ad818509b2 0x28cc393421d8a12))) (q (q (w 0x87454585c303da 0x59c0a4834f0166 0x80413f80110156 0x93c12583728023) (w 0x87607880b68403 0x3ab402380b716a5 0x2352125c0270e16 0x6b42b942018402)) (q (w 0x93e03188de835b 0xc7a13fc1110205 0x21d441c86bf0d96 0x2fdc47d864b0c92) (w 0xb0429a86e48503 0x20e46d2883f035a 0xa040438081153a 0x1ecc29b8b190292)))) (q (q (q (w 0x9fc1818111004e 0x180c08d8119060a 0x23ec58b8a6c8233 0xc1413f811910ae) (w 0x180c0a481110606 0x157459d87688233 0x2554504411b90fe 0x11c4232811b1906)) (q (w 0x440a4834f0206 0x3c429b80d901be 0x3692081c6010c06 0x80213fcf4d01f2) (w 0x2a741808839106a 0xb04043808100f6 0x52413f820182b2 0x19bc32589150c06))) (q (q (w 0x54c32486cb0c9a 0x369213fc60312aa 0x5241008db5063e 0x19bc32586bf122a) (w 0x54c32486cb0c9a 0x149c13681588403 0x2dc28288751b6a 0x9fc29b82010572)) (q (w 0x54c32586e3004e 0x1ec13e81ac8403 0x56416085230102 0x215c42c8ccf113a) (w 0x245437182010c06 0x46408181530c96 0x40e0138011069e 0x384469845f09b5)))))))) (q (q (q (q (q (q (q (w 0xf8c13286cb0dc2 0x154c6ae40e180b6 0x1b4439680e10fba 0x18c29a85371292) (w 0x1f9c3f087e90fda 0xd3c30180270206 0x442d041038022 0x52447d86148233)) (q (w 0x2b0407882018022 0x52c1a785750156 0x9b618283030206 0x1bc67180a902c5) (w 0x2cec0ac863d0aee 0x5ac1018f43068a 0x2b0407880110292 0x9b41a785750156))) (q (q (w 0x5ae08181790c06 0x2a605488f102c5 0x1bc04387571142 0x5ac08c81d702b2) (w 0x2ac56080f102ea 0x180c136834f0aea 0x10c405441198206 0x1bc5368075180a)) (q (w 0x9b408c8ccf02b2 0x2b042ba80f10c06 0x5241a781030156 0x153c29841038022) (w 0xd3c17682ea8233 0x5d606282c882d7 0x23ea0bcc53701e2 0x80e38582c91c9a)))) (q (q (q (w 0x25fc3b7837519d5 0x76459d8505048a 0x14dc10185710a36 0x440a4834f05da) (w 0x9b608880288407 0x9c05b80c51d59 0x80c136827d8a6e 0x45c181830502d6)) (q (w 0x46c641416b8c06 0x11c423280df1412 0x5241a787b300c6 0x180c30080d90022) (w 0x46e301834f05d6 0xd3c08d895502f1 0x75c0ac411b8c06 0x5243858e4d02f3))) (q (q (w 0x29413581d88407 0x441a780630406 0x9b608180270c06 0x98473d859f1b09) (w 0x15c428d81d904ce 0x9b429b824b04c3 0x192c35f86030022 0x40c0b5811b02a6)) (q (w 0x5ac4aa827c82d7 0x46e08186030236 0x333c53682e902b1 0x31459d8779022e) (w 0xd3c3f089a50ae2 0x9c30180110292 0xc1410041598206 0x2b04078814b0606))))) (q (q (q (q (w 0x56408d85750156 0x9ac0b7414b869e 0x80c2b881d913da 0x3c430180110292) (w 0x46c2ba80ab1582 0x52c081834f02b2 0x1bc0bc870a82d7 0x17430180a9018a)) (q (w 0x15d4078814b02d6 0x56408d80ab1582 0x176008834f0206 0x174054c34f19d1) (w 0xafc14c847a8207 0x12c0eb80810582 0x46e28582b88097 0xa437481111ec9))) (q (q (w 0x2dc28285370a46 0x12c0ab414b8572 0x12e328868502a6 0x20143fc811b0295) (w 0x52e3ff81d7004e 0x11dc1f7805301ed 0x22f46ae88d912be 0x52c3fa80c11cfa)) (q (w 0x1fe43fd81490206 0x9c40288010a6a 0x1ffc1a787d703ae 0x1fe428a801100ba) (w 0x14da060c05d0292 0xd3c3eb80f112aa 0x3de008811b00ba 0x106415f85e909f1)))) (q (q (q (w 0x914325859d122a 0x1cbc03a833102ae 0x12c29986d51c7e 0x46c0eb80f70296) (w 0xd3c3eb80110ffe 0x17401388050ff2 0x135441540f78182 0x566013814b8a16)) (q (w 0xb0410680030505 0x189448a86630cea 0x86416a82df0c96 0x37544988de911b2) (w 0x40c0ac81d71cfa 0x1fec0a480f70fea 0x1f5c00887ff0f52 0x1740138805069e))) (q (q (w 0x1fe40a485150182 0x306230805d80ba 0x166415889f00b1 0x1ba429185050571) (w 0x52402c81d70096 0x14d41a787d700ba 0x2a43ff8027100a 0x36a02cc0111002)) (q (w 0x3b6417080a98396 0x3de29b88050ea2 0x1fd40eb85790ea1 0x1f5c013880500b2) (w 0x166008834f0ffe 0x5241a780c1049d 0x40e0c4805c8183 0x12c416482e10529)))))) (q (q (q (q (q (w 0x336c7568d670b02 0xd3c0818537054a 0x30430080270022 0x52402e80590c06) (w 0x16430181888207 0x6dc521415980ba 0x13fc08884a31536 0x174008819f03a6)) (q (w 0x7fc03b84c282d7 0x45c675897f1182 0x52402e80110222 0x15742dd407782d6) (w 0x3c3426d8a6102df 0x134c30d861708be 0x7fc27f8a3718ee 0x110c09989cc82f3))) (q (q (w 0x67e41d8839107e 0x1cf43ba8b2915e5 0x72e43888750ec2 0xe5c46081431271) (w 0x5240bc81a10396 0x192c452819f0d7e 0x36c2c0414382a6 0x1afc0a18ead1486)) (q (w 0x5ac03b81530c96 0x9c00881590a6e 0x17402c86030182 0x7b439641438206) (w 0xe5c49c89690946 0x18c3b78537022e 0x1f9c3f480550fba 0x441a781030286)))) (q (q (q (w 0x16430180c100ba 0x40e21c84b480b3 0x9c02c80110295 0x164081805c822f) (w 0x1d4476c8e9e8207 0x9c00887ff0fea 0xe0c02b41438a6e 0xe6c0a940578ae2)) (q (w 0xb2429b814300ee 0x15c7568a430b02 0xd3c06081890a6e 0x9c02c805d0022) (w 0x132a02cc103022e 0x30627f80779c3e 0x40e02c860304b9 0x290c101853501ed))) (q (q (w 0x4443858cdb1d5a 0x2b0407881d3036e 0x304013834f0aea 0x17402c81670156) (w 0x5a42c040118022 0x5240088179019a 0x164055816700ba 0x1602008c103004e)) (q (w 0x5c42168601025a 0x1642ba816700ba 0x2912008c011069e 0x31429b879d01c2) (w 0x89c3cc89550f36 0x9c008834f0f42 0x2dac00883510f2a 0xfc03440598022))))) (q (q (q (q (w 0x12942108d35072e 0xd44113403f8952 0x380c238405d8022 0x12ac0d9406981f2) (w 0x30603485371b36 0x3de362868500cd 0x1e443c285350181 0x1e743cc879b069e)) (q (w 0x1e82060c0111e6e 0x1e6c0eb80c1004e 0x443ca80110f32 0xd4413082108183) (w 0x1741a880c10022 0x441a78c7500b2 0x1761cb81b280b3 0x1da060c36b1eb9))) (q (q (w 0x62415240778312 0x12c46cd80a88207 0x89c08181890a6e 0x1e6c29a874905c2) (w 0x2a600887a10f3a 0x19e03385350ec5 0x145a060c0c10859 0x13fc48887c9087e)) (q (w 0x45e11387988207 0x1d220a1c0ab1581 0x14d40a181d7117e 0x443cd87a10f3a) (w 0x2cec1e8414980b2 0x52410880590ae2 0x45c1a880270022 0x31d202cc3510022)))) (q (q (q (w 0x16602c834f0022 0x2a20a4c45f123d 0x4408b80590182 0xd4401380110422) (w 0x461a7801118ea 0x142c71e4059812e 0x44737409780b2 0x1040c381508153)) (q (w 0x1fe43ff88010fea 0x3c1c04b86030022 0x9204bc50b09aa 0x1a3a060c95501c2) (w 0xdfc3f888e11102 0x201429a8011056a 0x3d5c20a40e183ae 0x230c38a8391130a))) (q (q (w 0x63c7728e651352 0x94c07080ab0286 0x1fc41bf853503ae 0x1fe43ff8801100a) (w 0x25c008801b056a 0x12ac368414b880a 0x2554060880d0e62 0x1d4a060c5350022)) (q (w 0x3040a18151917e 0x203c40b853503ae 0xad400888151036 0xe445c740c1812e) (w 0x9944e386cb09b6 0x920a9c4ab07c6 0x1a4c486895504ca 0x56616d82b511c2))))))) (q (q (q (q (q (q (w 0x9437b809502a5 0x564006895500b6 0x30402c8097056a 0x24840228b2c812b) (w 0x2164667889d04a6 0x30416d82b5012a 0x2560c682a6808b 0x148c19085590dd1)) (q (w 0xae466385050ef2 0x333c44e825307c6 0x11404a885710b2 0x52c02c82b505b6) (w 0x3bfc4ad40458182 0x1e0429383210722 0xae43748cc70a0a 0x21ec129809107c6))) (q (q (w 0x217443a8db5012a 0xad40a580c1008a 0xfc012404580b2 0x12ac02e403f81f2) (w 0x75c034880d0183 0x205c586880b0a6a 0x443d68815101e 0xc044234069856a)) (q (w 0x94c0eb80e111aa 0x386470868d1162 0x20e421080f90a05 0x2384349890d01c2) (w 0x1ba20a5c045012e 0x4844e0877d0186 0x128428284dd0722 0xad452d847101f6)))) (q (q (q (w 0x30e00686f71002 0x21c4033892f09dd 0x30c01283971186 0x3416d86f702c2) (w 0x20ec15a8f4d10e2 0xb6c02c814b16b2 0x19e022809700d2 0x19c42b80e110b1)) (q (w 0x11404b806905b6 0x111c00486a880cf 0x1c2434286b516c2 0x13c04286e90dce) (w 0x75c67f862f12ea 0x2c3440588b90a6a 0x1eb440a880f102e 0x23ba004c0110fe2))) (q (q (w 0x254004404f85f6 0x11403380ab0286 0x129c25782b280d3 0x3ac079807f0e12) (w 0x28b47298d071186 0x20cc44e8253072e 0x214c42b8859199e 0x2416d80690f7a)) (q (w 0xad403380ab0286 0xfc7d94009808a 0x24435b86d50e06 0x21d441f8805056a) (w 0x4440d887b04a6 0x2440d885d012a 0x2604b8011008a 0xfe2558129111d))))) (q (q (q (q (w 0x29423288a70649 0x48a022c5710c1e 0x2b0c427839908e6 0x106c20f8241088e) (w 0x18d434286c3121a 0x12ac37486e700ba 0x914022802513b6 0x75c062880b03b2)) (q (w 0x204440a881b101e 0xad400887f10f5a 0x2428d8505012e 0x1a6062800880cf) (w 0x21600480970089 0xfc42b89db1065 0x24340348085004a 0xb6c34686930dc2))) (q (q (w 0x14142b882b5128e 0x21603380090a36 0x9404886e913b5 0x20fc0ec8045048a) (w 0x2144028875018a 0x141404b82b500ce 0xea033c0090a36 0x145c0f28ae307a6)) (q (w 0x9a40b288ff00e2 0x17c30781d9114e 0x41c023873101b2 0x276c37386b50d86) (w 0x206c40780c51016 0x16415a8011102a 0x146c2828571012e 0x19c0a181670012)))) (q (q (q (w 0x1a1402783608077 0x76437482450d2a 0x215c667883313b6 0xb6c03480950ff2) (w 0x146c2828097056a 0xec03381430012 0xd1c07f886a8077 0x19c01d8273045e)) (q (w 0x4404b800902ba 0xee00884e48013 0x1c2a023c90d04c9 0xb6c08d8cdb01c2) (w 0xea027c0090076 0x66c2c040678012 0x269466d8b530e16 0x24027806705b6))) (q (q (w 0x24756800916e2 0x1cac0238692809f 0x16e2023c2db0f06 0xf8c23280291552) (w 0x9477280e88053 0xad4403802900d3 0x11a014c82b05b6 0x18044aa802507e6)) (q (w 0x16415a882b0052 0x1a2014c0670012 0x2702023c2db056a 0x249c37082bf16fa) (w 0xcb4084406983ae 0x14a41b38c590092 0x1414034868d0d96 0x201c023847108ca)))))) (q (q (q (q (q (w 0x19c16d82b50f52 0xa45a987c51056 0xd0a023c0090e16 0x14a44c88323011a) (w 0x119428280690d1a 0xb6c15a801108e2 0x24ec22040499056 0x173c539868d08f2)) (q (w 0x4d2038c2db0a52 0x14cc03882fb13ee 0x230c20c841b083e 0x941898d4100ba) (w 0x18043e981d70092 0x1f145a9870b008e 0x16415a80291056 0x19c16d804f0012))) (q (q (w 0x19a014c009134a 0x244d28029012a 0x3caa004c0091d5a 0x1744173872914a2) (w 0xc6c190861b0ed6 0xa63ce8535055a 0x28dc050811d08a1 0x8442168501054a)) (q (w 0x11e0b380ab0256 0x146c16580650561 0x62415287910052 0x1e2c0048211044e) (w 0x1e6c15a8a2b0f1a 0x1e3402380110036 0x24008801b0f36 0x64c3f28382808f)))) (q (q (q (w 0x22e42cc40499f42 0x6240a88024809f 0x205c73781d70a6a 0x16615a8011102a) (w 0x3662033c11b00ed 0x13405f8801035a 0x90415f8301003a 0x22c40eb88d5026a)) (q (w 0xd9c34686e1124e 0x524465401d85b6 0x1072026c11b00ce 0x19e29a88e10d2a) (w 0x13bc01240719e02 0x3e7c0c484a31626 0x1c400e82531402 0x16416d82b503ae))) (q (q (w 0x27a41c9401d809a 0x1404251841914e6 0x2384348898509fe 0x30940ea83e480e3) (w 0x65c3b0873d01ae 0x25c4458892700e2 0x624236868d004a 0x21c477d883911c2)) (q (w 0x13400e87ff10c2 0x11c15a805905b6 0x124158401d8012 0x24008801d009b) (w 0x624012401d808e 0x14a4346892701ae 0x75c23685810646 0x74415870b0076))))) (q (q (q (q (w 0x11c00482b50022 0x180c0208ecc803b 0x136c154816e80e3 0x11fc307861b0a26) (w 0x28dc08e816318ee 0x1de008846d09fe 0x16403880ab02ce 0x1660048047003a)) (q (w 0x2402c85710205 0x1cf202cc01d02ce 0x21612885010896 0x11b42c0817f0199) (w 0x11c00e80590076 0x22c446a401d8012 0x309412f868d0602 0x1d9c3a183210e56))) (q (q (w 0x59c0cb81990f02 0x62403b846d004a 0xad443d8f071d5a 0x1e8440d88050012) (w 0x7443a80110036 0x11c0268eac808f 0x6c004801d0f42 0xe3468540098022)) (q (w 0x11e0088358803b 0x1d7c01b8aeb1e51 0xe1c092404d86d2 0x2c6c4e0405987c6) (w 0x13fa046c81500be 0x3ca2048ce1f0ebe 0x4642ce4095846e 0x2204bc8a703f6)))) (q (q (q (w 0x243c01f4009804e 0x3aa401240bf804a 0x7c413283e309f2 0x1fec3fc80050fea) (w 0x16349890d100a 0x30e114822104e9 0x9476c80e5073d 0x1dc40028ed30186)) (q (w 0x20ac02085ff0d1e 0x1fc41bf880111c2 0xe411382b5100a 0x1c430180110012) (w 0x2cc468540058152 0x30e0ae85f30083 0x51435584cb13f5 0x1fac2d8808a819b))) (q (q (w 0x251c05f80110012 0xdfc3fc882b0ae2 0x180c00882b5100a 0x3082045c0a9000a) (w 0x5742b880491662 0xe43c5808b000a 0x180c41580110012 0x4403887f0800b)) (q (w 0x323a002c603000a 0x12ec2798751092a 0xad4157803d01b2 0x142400880390f32) (w 0x1264028009000a 0x263c04980d50375 0x10645d088190b6e 0x13e43fa85330b7e))))))))) (q (q (q (q (q (q (q (q (w 0x24341158e650bde 0x1a4c0128f0b114a 0x1fe447080490d1e 0x1e643f8837f1002) (w 0x146c15a80110072 0x12600480050a12 0x3f4157803d0519 0x9dc718403d8a12)) (q (w 0x1a140b185b716ea 0x1b540f08a8f0b7e 0x202c5868fb3116a 0x142428d88170166) (w 0xf4012880f0956 0x1400880390f32 0x4479082b50012 0xc043354071856a))) (q (q (w 0x22e129884705f6 0x17bc1fa847901a5 0x1c3c27c884f0e56 0x1a0c493890d0d1a) (w 0xbec1ef85b68127 0x3c1404988ef04ee 0x73c045886310b2 0x2a3c0b183b516ea)) (q (w 0x142428d860703c2 0xe43cc803d004a 0xad400480050022 0x12603882db0092) (w 0x78454781cf12b1 0x21ec40282b50116 0x2400285090a36 0x902038c0111036)))) (q (q (q (w 0x73c12484470732 0x6445ba88b1124e 0x784547859102c6 0x217412980710166) (w 0x206c3e7886910f6 0x9428e8049100a 0x4401c8799007a 0x2400285090a36)) (q (w 0x2cc0f94049856a 0xe43cc803d0092 0x1415a80090022 0x336c1158b528093) (w 0x269415a80250956 0x142401d82b905b6 0x143cc82b5007a 0x4402480090072))) (q (q (w 0x1e2038c0491d5a 0x11ac5d081c30526 0x78412c86230a8a 0x12403880798a12) (w 0x1c615a8009000a 0x77c327828509f5 0x1c9c0b18b75074a 0x2d645f8818307c2)) (q (w 0x78403c862308d6 0x12401e80710166 0x142400880390f32 0xf600282b50012) (w 0x2fc461f84d902c9 0x2dd4284818516b2 0x784547805f02c6 0x14240b380390f32))))) (q (q (q (q (w 0x4400282b50012 0xe943df4049807a 0xf840f081630e32 0x12dc0448c8f17e2) (w 0x17142e0818b07f2 0x4401c8799051e 0xf405585090286 0x12400282b50012)) (q (w 0x1c4147885c80e3 0x1dc01e80110092 0x2400880390f32 0xf40558167000a) (w 0x269201dc03b0093 0x12401d803d051e 0x13640ff403b8022 0x7843118b5917e2))) (q (q (w 0xf40b380490076 0xe400287990a12 0x1600482b50022 0x262a58bb51575) (w 0x355c4f685770ebd 0x175c53481628073 0x242c52984fb03f2 0x1201dc54b0ebe)) (q (w 0x3b43c54005804e 0x178c26d403d8022 0x1c62b683ba8093 0x1e6137856d0c09) (w 0x1e603c831b0209 0x1e343ca879d0f22 0x7e43d3871a8113 0x36b41b6857d17a2)))) (q (q (q (w 0x22e2a1852d02b6 0x1d3a049c00511ad 0x24c0318537086e 0x1fa43f687e70a6a) (w 0x4400287d90aea 0xcc3c440a98066 0xce008801b000a 0xd5c054800502e9)) (q (w 0x141f840a98066 0x2a404980b2817f 0xce013803306ae 0x2a620283890715) (w 0x289a059c94b0cd1 0xb22069c0050022 0x17429b40d5800a 0x180c01e40d782c2))) (q (q (w 0x44076878c807b 0x14d40b08c1c81c3 0x1e4421087a1005a 0xb63cd879d0066) (w 0x94c01680891ab1 0x1e2c3ce87950f32 0xf402380e101da 0x24a016c0330022)) (q (w 0x386016809386ae 0xb41ab800500c5 0x30440d40e581c2 0x1eb44058b0d102a) (w 0x165a060c0330022 0x201477287ff0a6a 0x165c29a87ce81d3 0x17621084b700ba)))))) (q (q (q (q (q (w 0x26146e586010449 0x1b54367822b0d2a 0x17443a85030956 0x30453a842101d2) (w 0x39429b803301c2 0x1e406a405d804e 0x1e601980050fba 0xb2060c0d30059)) (q (w 0xbf428340d386ae 0x1a544448dcb039e 0x23a436a85331162 0x25243f68fb30b2e) (w 0x143eb87dd17be 0x39402e803301c2 0x17606980c104a6 0x17406080e100f1))) (q (q (w 0x147cc802d06ae 0x140168ccd005a 0x1fb40cc82ac805b 0x18c06a802700ee) (w 0xc843f38603008e 0x1f643eb80550ede 0xb400287e90022 0x356409f8028808f)) (q (w 0x1e6c3c5878d0f22 0xb4008801b0f42 0xd5c013803d0066 0x18c1434029808e) (w 0x1406a88d703c2 0xb60198029005a 0xd5c008801b022d 0xa60138029005a)))) (q (q (q (w 0xa2016c2330e51 0x4aa01ec0111b9a 0xa2023c0290022 0x1e6c3c680330142) (w 0x11c01e80110036 0x11e008801b0422 0x11c3c88ce30059 0x366c3cd853504a6)) (q (w 0xcc3d080290286 0xb6008801b0f1a 0x6c014812b0f31 0x15d41ab802d0022) (w 0x79a016c0050052 0xa42ba80110036 0xf2016c02d000a 0xa40168011012a))) (q (q (w 0xa40088036805b 0xa601480bf005a 0x84428d80ff00c9 0x4400d8029044e) (w 0x89c05280d6805b 0xa43ca842301ea 0x1e1400287890f42 0x18043d1879b0f22)) (q (w 0x6c3c580330e52 0x62402b403d8022 0x18043d1803d044e 0x6c016878b0052) (w 0x4400d81170022 0xa41588210805b 0x45c008801b005a 0x3ca200dc0110036))))) (q (q (q (q (w 0xa46e6803715ce 0x6e01380110036 0x6a016c4e90911 0x27b46c2403d8126) (w 0x15c428d80ff04c6 0x6cc211872d03b2 0x18c29b8949072e 0xcc3ee87a50052)) (q (w 0xb2401e80050fc2 0xac41644033800a 0x1f9c01980550052 0x6c1ab80050022) (w 0xf406880d48023 0x6c1ab80290022 0x9c00d800507e2 0x12008c2f9000b))) (q (q (w 0xa24002401b869a 0xa619c8004804f 0x12019c20f0009 0x4c4002403d8bca) (w 0x1760978004808f 0x12032c1270009 0xcfc00240778632 0x24e008820c80f3)) (q (w 0x1204ac3530009 0xc5c00240a186aa 0x2fe1838004814b 0x12060c3090009) (w 0xcf400240d38616 0x35e188800481ab 0x1962070cb6d0009 0x4432d40e58022)))) (q (q (q (w 0x3ae5bb800481d3 0x12076c69b0009 0x2f0400240f3977e 0x3ee187800481eb) (w 0x100a07fc7cb0009 0x364400241038022 0x4266fe8004820f 0x12063c011018d)) (q (w 0x17240024117950e 0x46e6e480048233 0x1208ec0110c4d 0x4405d41219b8e) (w 0x48e0ca80048177 0x12092c1810009 0x43400241278522 0x4a60088636821b))) (q (q (w 0x1204fc09f0009 0x44017412b93c2 0x860108004805f 0x12a002c16d0009) (w 0x3e5408340118022 0x4dc0be404b80f2 0x36e05d80da825f 0x1dbc3f7832f06c9)) (q (w 0x1642098c7d900aa 0x1a146e0802f0106 0x1314473402f81e2 0x1fa209ac0d911be) (w 0x13c40d413784e2 0x48e0918f28809f 0x21ea041c0830931 0x4fe3f488170a52))))))) (q (q (q (q (q (q (w 0x158a0a4c92b06c5 0x11a43ec414b85b6 0x9468088b90f1a 0x2c142f0861a82a3) (w 0xb6c12d41598182 0x21dc40e8d671082 0x17fc77687ef0f46 0x56e0158eef1d7a)) (q (w 0x141c11f88d50765 0x1640ad416184a6 0x56400d815b8a16 0x59653b88d882b3) (w 0x20543ec8d0103ae 0x23ac26e41698f1a 0x372c0b5c31b00ee 0x32b40b088b10d1a))) (q (q (w 0x1c0c051416d8a16 0x2f9c2488c55135e 0x1f8c3f387ed0fba 0x32b4303816d0f4a) (w 0x7220b6c2530a16 0x1e243d0896303ae 0x5a4129816d0f36 0x142c0ac801b195a)) (q (w 0xc6c346813e82d3 0x2a7412180051162 0x32b40b48f4d001a 0x4fe28581590036) (w 0x1f640eb8f590ea5 0x14c02887d082d3 0x202c790816880a7 0x6c656878d102a)))) (q (q (q (w 0x24820b6c50b02b2 0x94c03582db147a 0x36d40b5895a82df 0xbba0b5c25302de) (w 0x32b40b5823b010e 0x5b409f850b02b2 0x2f7c27d87e082d7 0x14d4381858f0832)) (q (w 0x88c3f68be70906 0x32b40b587e30fce 0x4fc0d4850b02b2 0x19a09fc16d04a6) (w 0x1e243d0896303ae 0x6c0b6813f0f36 0x4fe1bb883a80cf 0x1e743f48f4d102e))) (q (q (w 0x6c2858cad00ce 0x7fc213406782b2 0x1374475807700f2 0x56400d806702ce) (w 0x592033c01b02b6 0x1e341038b171a02 0x6c3ec881503ae 0x54406a801c82b3)) (q (w 0xb0413b85a900ee 0x24c432582cf122a 0x32b44058a7f1bd2 0x20543ec81d702b2) (w 0x19c00d850b0f1a 0x21c17b401d9492 0xb3c1c6802517ee 0x22c44a6868d11c2))))) (q (q (q (q (w 0x75c46a8da70ce2 0x1d820acc2531492 0x454041415b80d6 0x23dc168832b0226) (w 0x31543bd894d135e 0x20e40258671010e 0x1f0c4308b1702c2 0xcc44881e902b2)) (q (w 0x741298067040e 0x14233812e8107 0x3c418d8025160a 0x288c4bc895b01b2) (w 0x56a002c2531b4e 0x146d281d7010e 0x94c2858083195a 0x3bc0644005803a))) (q (q (w 0xcac1c681b9004a 0xb3c14f8115017a 0x26bc47b820b0ede 0x1f745f3804b18aa) (w 0xcc60d81e9162e 0x94c5248067040e 0x143f187a5003a 0x12e08d8c1a8067)) (q (w 0x2c140b185fd0aaa 0x31544d782cf0636 0x32b43ee82531492 0x102c0a08dbc8107) (w 0x8c24f86ad0722 0xc5434680d900a2 0xb3c12988e112ee 0x1463d28025071a)))) (q (q (q (w 0x2d8c6f28be30fc1 0x1adc041804b00a2 0x32b43ee8be70922 0x1f8c3f382230066) (w 0x19c28580050f4a 0x1600e82531492 0x1a34019cae50e91 0x94c10388d51162)) (q (w 0x143c4879b003a 0x20e6a689208097 0x1b844e040bd8f12 0x2384423868d0b4e) (w 0x32d409440c983ae 0x353406440ef843e 0x44e00c80251b36 0x75c0258cad017a))) (q (q (w 0x74002879b0f12 0x2c5c09f40058a16 0x205c7a687e90f3a 0xf52002c0050036) (w 0x1e8c43b884101e2 0x17fc02c87ef0d2e 0x76285802b1d7a 0x12e13d82d10575)) (q (w 0x1600d80050039 0x1400ec04d1b99 0x177a002c01b00ce 0x1364e785710182) (w 0x34643a240678a16 0x1f6205ec7d51082 0x32b424241158036 0x236432682070d66)))))) (q (q (q (q (q (w 0x4a607881d717ee 0x3af440e814b1ddd 0x4be2ff80670056 0x21c58b804d1081) (w 0x4be2ff850b025e 0x3cd420c82451225 0x81c4488f5f07ae 0x15c41c589070eca)) (q (w 0x25e20a0c121139e 0x3c409485511752 0x5040158ebd0faa 0x75c09085ff16be) (w 0x1d41c580bc82b3 0x6c0978159010e 0x4842ff8b5f03ae 0x50403340758a16))) (q (q (w 0x1fbc0628be700cf 0x142ff850b16be 0x20e40438066817b 0x2d7c03a8877018a) (w 0x132033c5ff0a16 0x2f403387a30b2a 0x142c00281210bfe 0x17fc096837080cf)) (q (w 0x1d400e804c80eb 0x1403385750036 0x71c6ba40058a16 0x13607383a2803b) (w 0x2052033c01b1029 0x20e205ec01b02b6 0x1e6c05e8087162e 0x21c41298066817b)))) (q (q (q (w 0x21dc01480bd1eba 0x2f658b884080cf 0xac75e80f11baa 0x75c59880e78bfe) (w 0x22c429d878c825b 0x273c10388d50036 0x71c09687a31ef2 0x16ac3b3412d8bfe)) (q (w 0x1d4c1b382cf05b6 0x37c078868d004a 0x9044bc801b1162 0x39e0eb80e71492) (w 0x6c41d82ef1015 0x75c0738087162e 0x6c019878c81cf 0x75c12088b10d1a))) (q (q (w 0x3d4515412f8f3a 0x6c6cd878d0192 0x4bc00c8b17004a 0x4b4073879d0f46) (w 0x142c00285ff00ce 0x158c16c83708193 0x2f2073c02b1d7a 0x17fc40e80e7010e)) (q (w 0x210205ec01b1662 0x164078820707f6 0x17fc0158ebd003a 0x39e5028168803b) (w 0x6c07a8b171016 0x78c48081b0825b 0x94454813f195a 0x3407a887b0296))))) (q (q (q (q (w 0x19c0eb812d04a6 0x1af2096c01b1bba 0x6c0968087162e 0x19c0eb80bd003a) (w 0x32428580050bfe 0x6c7ae8676803b 0x32400e87a30052 0x34e200ec5ff000a)) (q (w 0xa407a87ed13e2 0x1f8c05787030fd2 0x2be58b8be680cf 0x1fbc00d80670fb1) (w 0x94c08a40bd8bfe 0x2cc43f480af017a 0x743f387890fde 0x15d200ec0050bfe))) (q (q (w 0x1da00ec01d00ea 0xa415589ed0ac2 0x16002801d09be 0x4a200ec11f091d) (w 0x29344e3841900de 0x16a424783911a82 0x192c48a86bf0582 0x1fbc07881d7156e)) (q (w 0xac75e88770f46 0x14088850b0bfe 0x2be05289ce80eb 0x29465640bd8a16) (w 0x1c42b340c98a16 0x81c0b782d10656 0x5844708dcb04a6 0x261443888150ef6)))) (q (q (q (w 0x1924346864d0cde 0x123c1298af6822b 0x241412085a902a2 0x1940d5811503ae) (w 0x1d4057801b0192 0x192c35f80f10a16 0x9455b864d0cde 0xa8a08fc0050222)) (q (w 0x94c058804b009a 0x369441a87b51b96 0x21c0408a9d1a02 0x2454337868d023e) (w 0x2adc325864d0c92 0x6c0648111004a 0x142c0028075015e 0x125c1c88dbc8097))) (q (q (w 0x205a026c7a7002a 0x94c07340b186ee 0x136402686bd0162 0x90c103856b07ae) (w 0x14fc08a81d70482 0x554326866f0d66 0x444547804b0032 0x2bc00d80c900ca)) (q (w 0x12e285800500ea 0x15b446a88dd0b19 0x38242b282070832 0x20a026c3e3195a) (w 0x134089878d03ae 0x2bc364879d04a6 0x6c3c6805d008e 0x14285804b0f36)))))))) (q (q (q (q (q (w 0x36fc028404780ea 0x15ac3f68c1b07ae 0x372c3ee80a30236 0x81c34680ad195a) (w 0xc5432486b70e06 0x55424188f700ce 0x1f8c3d286070a16 0x1fa412987e70446)) (q (w 0x1f840a987ec8097 0x234c21d80d713fe 0x295c6028025195a 0x12c037801917ce) (w 0x1e2405e801b0fb2 0x4442858075008e 0x42c3d64005800a 0x6c3a940478352))) (q (q (w 0x10647bb404b81be 0x14cc0e788ff0a5e 0x85406c837b057e 0x10645b784da809b) (w 0x21e44ec84fb0902 0x1343c9803f0f2a 0x15c43c88873098e 0x1c8c493868f0b2a)) (q (w 0x251c349890d0d1a 0x6c3c6815d1ef2 0x10e41e08af0809b 0x1fac3c9803f0f2a) (w 0xfe2b8801b0f1a 0x2cc46848d3d1c45 0xfc3c8804d18fe 0x28ac4a38693121a)))) (q (q (q (w 0x1e340ae85951ef2 0x25ca01fc0050036 0x57a026c4a30e1a 0x14bc24a84dd1e1a) (w 0x85406c837b0a66 0x1a4c486868f009a 0x13600d878d11c2 0x1d2446f81471bc5)) (q (w 0x2b4026879300a3 0x73c458823f040e 0x1e8447089210d1a 0xfc3ce82531456) (w 0x1e44002801b0f1a 0x3cc01d8d08809b 0x14cc6b540678072 0x94c47084350d1a))) (q (q (w 0x1e5479b8d4d00eb 0x1e4402680eb00ce 0x6c3c6803f0f3a 0x33241c9404d800a) (w 0x1a444588985047e 0x106401982530d1a 0x1341f1849d1c12 0xfc3ce801b0f1a)) (q (w 0x1e3402887a08067 0x1e7400d80190f26 0x8aa026c033007e 0x353400d878d1a06) (w 0x1aac026806714da 0x1e343c880190f26 0xfc3ce80050036 0x3c5c24e403f8066))))) (q (q (q (w 0xcc037803f009b 0x131c10a4033800a 0xa4435403f90e6 0xde41228e231eba) (w 0x146324868d128e 0x57401f80d902ae 0x25141b140678ae2 0x940288bf68107)) (q (w 0x1462b8815d00ce 0x7c42281170c39 0x7e2b888730036 0x10600d8e230081) (w 0xf5c20484190185 0x91411f82070ad2 0x193433786b30082 0x202c00f802517ee))) (q (q (w 0xcc002801b00a2 0x368a00fc57102ba 0x338c7ae80291c82 0xcc002801f010e) (w 0x304339401f82ba 0x175c7ae8d9302c6 0x2b7c0538617132e 0x5742b8801f1a86)) (w 0xfc0050036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1035927980457484320),(3,1040440376916238450),(4,9187519004480456212649),(6,16107331696),(7,98967590600839),(8,130870426294833414276374550),(9,1117019715275235442),(10,9335174016365330169934),(11,657604719695413264),(12,14429347855),(13,193),(14,7261949482789720653150695157325846),(15,626470505259912500876386164768),(16,131955824672880),(17,124836680667673517824933919),(18,14362787926),(19,12148170866),(20,16980091061),(21,16913195123),(22,1010265462141132823406800273433),(23,4828500659719883984879414827332607612526264351),(25,76471273417100092311339038),(27,105563720646689),(28,139104932864181),(29,9335174024612942545065),(30,98415552807026),(31,76473708761180373456699507),(34,626472622171585120709820137586),(35,166042363494435),(36,76171514199764863649661043),(37,35188063330327),(38,15503843470),(39,6937198172229487595758117332713527),(41,24181431171528607846744075),(42,123707273224246),(43,9335169526510873395314),(44,138554573078735),(45,1695883),(46,1269907),(47,105562713768000),(48,571996912623141076705705459743),(49,118209714733110),(50,1286299),(52,124829523920974710569369655),(53,2398324453952106733582),(56,61149295034321960945753504327458455586),(57,74962256289213461228683351),(58,571962453256084672179557629966),(59,103366039781530),(60,16980091037),(62,560805281397808215825753889614347641307168),(65,11807055750375351451680),(66,72846267147453198104010801),(68,42041886280968200050322748698158956574),(69,9335174030110903517366),(70,886434589000776918328268030007),(72,9187514500331073036448),(73,163830185680906),(74,183),(75,1121528812594921617),(76,1121520565586559090),(77,127008090284239),(78,139104932790386),(79,1679517),(80,159),(82,1400987),(84,1139547611097383119),(85,1761313),(86,16980222122),(89,1121528813870243954),(90,4543774792309250200229201235247240),(91,62566375714019892261019670),(92,708186330525489717430808944659),(93,849264348114804446112893894681),(95,1548467),(98,16980517071),(99,62480652685583583982843168605641965590),(101,1841990940500246534),(102,1085494518890487923),(103,8486515702033877745778),(104,139104396042354),(105,1548443),(106,16980091053),(109,307045703955067151167474892825),(112,139),(114,26576126066),(116,27381432434),(117,2072781),(118,13557194866),(119,32946918167524209728962570),(121,2072749),(122,16980582581),(123,12655011426750351990809),(124,106393404739511548918751264),(125,139103389261938),(126,127008022519922),(127,139103388999794),(129,1254504712646430900230),(130,139104932561010),(131,1654941),(132,1695901),(134,1013409975407730711),(135,710640149700285549333606301718),(140,139103456174248),(141,16980394157),(142,282280554021248159845097685010),(144,16175087789),(145,1013415480013340705),(146,139100905783329),(147,16375767154),(149,14430060691),(152,792357795771178721930381754400),(153,1117005963258945614),(154,9187491958689677328407),(155,931005871798895174687811633206),(156,1042382087327481035551121268767),(157,3579060207453001211929),(158,2398324455051618361358),(161,704545),(162,127008694264015),(163,4464630027627306311705),(164,215421214094086426219935694879),(165,299607786041963093164753674254),(166,1040449725315596402),(167,139104931954777),(177,14228750536),(185,9335174024062515658866),(187,1121524415823773900),(189,3800466176182080233497),(190,968390482211733654),(193,9298275986130812846194),(196,15101255794),(210,123709555376273),(213,30238918754318),(215,2454456314850465771467085281697806),(218,124804368777350),(221,92918531571846),(222,1135039057291722886),(223,99515601338502),(224,1085494517279670386),(226,8296297847301297351307029624668192),(230,23757471843),(232,1504311687284121631),(237,10847144912192706764806),(238,29233222134314316329594321042099601097795785900042),(241,15168299147),(246,123709555220625),(247,10588822941716185341966),(250,4594454426482128090202614164124268826668056608),(251,127247965455200005283831830),(258,14228742344),(260,1040455223410810994),(261,1771076599854733115406),(265,1013428677642551441),(266,1040450275608461462),(267,9298280541963484258419),(270,62566375714019893804531743),(273,119309226369078),(277,34155733468823776118898720),(278,111062755410088),(280,1013423728498032673),(282,2398324453952576544793),(283,136904298438801),(284,139104932700274),(286,86446092236693942233718810),(299,1040430481513177223),(306,12987440139541353783328),(316,1823976542863245327),(323,76473081499814927244312690),(325,123705595404377),(334,97024819964834275916177430),(343,127008022642802),(347,8523359645634908962930),(354,100953866267494516076961823),(355,34155733486838173957087257),(358,14429192216),(369,3925101312742167678799194081404364583195639833),(371,123709286490257),(376,127008157302898),(377,4097286926904836914725048960671766),(378,9335174016363585175666),(390,136904366006386),(393,9298276029016866521177),(409,1044962119358152818),(411,15101255704),(420,819717807968346135),(445,127243907144476693860114454),(446,2914878330610928312345),(455,123709286916303),(457,1657386792527724609),(463,1042382087327481035551121268758),(471,98968060395688),(472,127006881923186),(475,11437274089914821189654),(476,7302553929377092452842147573727270),(477,61146921975065661993044060364001869858),(480,1116979574979878942),(486,927847086958428193),(487,1139547610090487922),(510,8523413693780991590568),(512,124259243802738),(521,5111704548361525822519486275903510),(532,124259243548786),(548,1121528812393848946),(562,14430134386),(574,4464621029226292109337),(577,1072086299564922604850210136078),(585,1695827),(590,1695878),(603,136354475982937),(608,9187514494833447780466),(613,14564319436),(614,63472774930821286742712334),(615,9298194926832661831741),(624,1008923978100318286),(638,1117019716215038159),(644,15504007282),(652,34155954726156672849616918),(655,1116998271308333089),(656,1085491219147604110),(671,20267163662),(689,26296202859673312393682958),(698,12214255649),(703,623997044324473768516387455091),(712,9150512907648506642489),(713,1139547609016713330),(717,9335169526507584569459),(729,124808731189362),(741,139104933027954),(742,10551893424771143295001),(748,129757875617906),(763,14295449714),(764,9298276030116244635762),(775,139104060350578),(786,14315123789751604543522),(790,15089887040847405711394),(792,138553498427488),(798,139102516641906),(799,3449113),(800,3547417),(804,3383583),(808,3547423),(810,14647165183078376472610),(811,124259109585010),(815,3186983),(817,3186987),(820,1121528813870317682),(823,3481903),(828,1819518576525467666),(829,1080987070233444441),(836,1117010367546597430),(842,3547457),(843,1135039060378615857),(849,3252579),(853,14362976371),(857,3481935),(862,1080977173152120881),(863,3449175),(865,3514711),(867,26296202859679909463449614),(868,711649014735487006),(881,3449191),(914,112163609067634),(923,12618009843414642122777),(928,8560329699376724770930),(943,136904298930380),(955,1139534962686836850),(972,127004197142558),(979,136903762043084),(985,14429667442),(996,139104395927756),(998,1139547610426032242),(1062,16912572531),(1090,76473745650164368942637170),(1091,1639378441399271468),(1092,127558852329586),(1099,1445673074652561430),(1106,3449209),(1107,132505379938449),(1112,3383599),(1116,8486466157489234174016),(1122,9335174021313803706556),(1132,1549697656571709014030),(1135,117659959279639),(1136,1441214007528063008),(1139,118761685434482),(1142,1013423728900579470),(1148,10551974489564368805902),(1150,1139534964767449288),(1156,19647258394216945615552526),(1157,1121523865665241272),(1158,3514721),(1162,3449143),(1164,138550679855158),(1165,1134987379708313724),(1168,4169256925423013724174),(1170,8301989711202151415872),(1171,3383607),(1172,1445722008624758840),(1174,19647073926779507122053142),(1176,23878351220444054044270614),(1180,26599578080260235488083990),(1181,3383639),(1183,1121523315238363340),(1194,14430101618),(1195,10552469903117176274975),(1199,279803768244540444497489870862),(1202,277330306866150151540777033762),(1211,19647110820264355939139598),(1212,1771058585456223633422),(1218,3481969),(1226,1121514518809747640),(1237,13872496542762679066649),(1242,136343804387383),(1249,16980541549),(1251,13893157006),(1253,9298086840439994327101),(1258,16980541501),(1263,1008906378532102201),(1271,871584749322576784880501506073),(1272,16980082797),(1279,139104932765884),(1282,136352327213111),(1284,8486470663288824971398),(1293,968389382498336903),(1303,9150666030035837517881),(1310,126447528501272),(1312,5030631862445970944704149973303328),(1316,1679514),(1319,12986944727638752886809),(1324,123617277192009961460531234),(1326,26599578134303431016529942),(1332,127007620407462),(1334,1008919576832638991),(1335,16926990841650492131688462),(1336,11806479192865420607517),(1338,614090803521155562861629022240),(1342,29319698144468883111936022),(1354,26599578134303431016497166),(1358,1080977170870697999),(1361,4612122915974116999197),(1364,968389382498762887),(1394,11806425149669825052697),(1396,123709018054801),(1399,36574175471422335386845216),(1400,596758433233301074223644999712),(1414,8855365002463449587776),(1419,1695898),(1420,1695771),(1423,11806479219254303653917),(1454,500951141668555817952761543786587066867726),(1455,16175087821),(1466,127008761258150),(1478,15237406969485557424159),(1512,1139547611097399465),(1520,123159866687693),(1523,927841589400092687),(1524,1044962122311327951),(1529,16443416783),(1530,117659958239255),(1531,10551929453568162258958),(1538,13960339598),(1540,36574175471422335386648601),(1565,819734301381173264),(1570,9298023790046486437952),(1571,1116992769119412278),(1572,136351656190009),(1598,7637771781922016583734),(1606,972895730300936330),(1616,1040455772025569414),(1619,1040455773166624934),(1620,75264524642109967430238414),(1633,127008760782983),(1639,1035951071812124711),(1643,16980541645),(1649,113260302041103),(1651,12617969311018801094687),(1658,12322934001327489499150),(1664,927847086958313487),(1666,4665464298171224442130085615763478),(1669,864790096045736000),(1684,7969961829223346978962),(1690,12987016787981905813536),(1703,819741997962567710),(1718,1035858153482477591),(1727,819742004003135622),(1741,8486430102296889712670),(1742,127004197232670),(1746,1035941176207327271),(1747,4169256924873257902105),(1754,1117019163639873575),(1765,1441214007528095776),(1766,123158188507169),(1770,2914801757321091604502),(1772,292764764185214993),(1774,131954281414705),(1776,1035914782559445025),(1777,34154552728568325870919702),(1780,1288072926284996630),(1796,13960339591),(1803,16174915754),(1821,1121528814205984849),(1827,96723363809133160428929056),(1836,37783396393906147640672288),(1907,1035945570160394329),(1910,138554572169328),(1911,138555109081203),(1932,16926990787607296603275286),(1936,136352328237113),(1940,105563720744993),(1952,1080963973643771961),(1953,1035927979517337616),(1958,1080990366620844071),(1959,8855473083354800594983),(1966,16980517052),(1974,132505111445677),(1988,864791189852258327),(2009,12987016787981637378080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d8c03a84210599 0xefc4b2404181be 0x9ec452837b0bde 0x29bc32582530b46) (w 0x1040ab81ab12ee 0x1ac3b340418a3a 0x26d4020887b04a6 0x1af403587568083)) (q (w 0xcc00f801b0082 0x12bc4b24041800a 0x9ec43d85ef0bda 0x1b1c4bb88e10b46) (w 0x1a3432588a501e2 0xeea028cbf70c92 0x82c18d821b13e2 0xb6c16882531b96))) (q (q (w 0x26143468051145e 0x2fdc0d5864d0c92 0x1474020802501e2 0x7c01980050036) (w 0x14cc2c382c48083 0x2814498837b039e 0x192c00d881b102e 0x19e0ab864d0d66)) (q (w 0xeb40e88d7f0429 0x14cc2f7852f0946 0x2294537837b0b46 0x55c32686b30c96) (w 0x81c0568979039e 0x281400280330416 0x202c019804b00ce 0x6c020881b003e)))) (q (q (q (w 0x51c3a9404b800a 0x12c0128a050d8e 0xcc00d80411036 0x3c4099839e8083) (w 0x641b380250d1e 0x340435e883f0b22 0xcc00d8041010e 0x5dc2974041803e)) (q (w 0x34a41d6803508b6 0x1e9c10a800d0202 0x86c03e82cc801b 0x94c6e58ae50416) (w 0x6ac324868d001a 0x5410a80d902ae 0x6c28e80eb0f4e 0x142f3801f0066))) (q (q (w 0x69433d400d8082 0xc6c67389ff0946 0x1d8c09e837d0b52 0x6c6ee86bd04a6) (w 0x242c3ad4035804a 0x1d8c0b181f50a92 0xc6c10d89ff0eae 0xd9c1b2820b059e)) (q (w 0x1a34355803500d6 0x193432486bf130a 0x3c45fb81ab0c96 0xcc28e800d004a) (w 0x1402085e7003e 0xec0798d0a801b 0xd600d880f0072 0x58c646854d0a5d))))) (q (q (q (q (w 0x3d407080f3045a 0x13341eb845b092a 0x85406c803512be 0x1d4a01cc0eb0f4e) (w 0xd401dcb0d0276 0x205c01c80250d56 0x1400d800d1016 0x36020801f0066)) (q (w 0x378c34685a91719 0x128c078875715ca 0x2a7400c8015004a 0x10400680871a02) (w 0x36019801b003e 0x13200ac0eb127d 0x34c462401980de 0x132c58b8a6908a6))) (q (q (w 0x1aac704808f0062 0x54054849d009a 0x7e0068005002b 0x34002814509f9) (w 0x2fcc4e14031803e 0x3774492858d006b 0x3824047880f0832 0x261424e804d016e)) (q (w 0x3c42028bf70c9a 0x206c00c801b102e 0x3400280c50036 0xcc0188025003e) (w 0x14744da80508073 0x19bc0238039003e 0x940198bf70c9a 0x64002801b0062)))) (q (q (q (w 0x34062800d000a 0x17f44ff8176801b 0x25dc48482cf0636 0x3ac10a80d9003f) (w 0x6c3ec82530446 0x3ac5fa801e8063 0x1f6411182530062 0x46430e401f8036)) (q (w 0x1fa42b8808b17a2 0x1e241118be7003e 0x1400a8005001a 0x3646248976802b) (w 0x7e12980eb042a 0x198c0ed80010125 0xb9410d86250cbe 0x25dc484820b03d6))) (q (q (w 0x7c5fa80019baa 0x88c28e87e904a6 0x6c3ec87e30f4a 0x3d7200fc7dd0fda) (w 0x4122859b01a6 0x406c803e8003 0x147400040318a3a 0x2f9c00f803117ea)) (q (w 0x1f8c3d287890fba 0x1fb4002801b0fb2 0xe4a000c00d002a 0x1f8420c838f006a) (w 0x1c0c24e82651c12 0x1e2412984830daa 0x6c3ec87e30f4a 0x26c01280150fda)))))) (q (q (q (q (q (w 0x3411180050002 0x5406287e8802b 0x400c800d0002 0x6c40e4001800a) (w 0xfdc029400d8bfe 0xeec37980ef110e 0x8fc168821b0caa 0x210434b88e11b96)) (q (w 0x2614337868d10da 0x19240f785ff1dda 0x3c45fb81ab0c9a 0xac012401586b6) (w 0x14742f3800d002a 0x18c41898fb2802b 0x10945ae40199082 0x6bc3b4401f84aa))) (q (q (w 0x7c3a281ed0946 0x1b2c40e88410032 0x3bb477789850d66 0x2fdc32686490bfe) (w 0x54015802501e2 0x14200cc0050002 0x3bbc3e9885105b6 0x5400c85ff0056)) (q (w 0x5600080050a3a 0x5400ccd9d0f45 0x207200ac0050002 0x38ec204401f8bfe) (w 0x104c02483d70aba 0x193435985ff1082 0x942bf80f117ee 0x7e00d801f0056)))) (q (q (q (w 0x2592006c0010019 0x25dc1bd84af04f6 0x3bbc16d81390d8e 0x3c45fb81ab0c96) (w 0x161428e802b004a 0x4002800d003e 0x40028019002a 0x21c2ff8840801b)) (q (w 0x1400c800d0002 0x1c42b4400d8002 0xb6c16882070436 0x1a5c6e588e1047e) (w 0x1a3400d87d3103a 0x193432489850cde 0xf8c776851d17ee 0x5601585ff10a2))) (q (q (w 0x271c02e83ab1235 0x213400a806f162e 0x14000800d0bfe 0x217c10e8eee802b) (w 0xac0668217004a 0x400680150bfe 0x17400b400d800a 0x301458b83ab087a)) (q (w 0xff200ac05b138e 0x5e6538be903fa 0x4002800d0031 0xf5c083876e800b) (w 0x1adc67a8d3509da 0x1448c400d8daa 0x712000c0950002 0xb4123824d05c6))))) (q (q (q (q (w 0x6634686cb000b 0x48a00fc92906cd 0x373400081670036 0x29f2000c01b0002) (w 0x1d4c7c48b0d095a 0xae243880f1172 0x1da43b18b1f0e8d 0x2018ce4705b2)) (q (w 0xedc3ab40018142 0xe5c00e40339b4a 0xd61f1812a803b 0xf3c09380e10369) (w 0x242201cc0010b96 0x172c6718ddd13aa 0xfe0008dcd0112 0x157c27185b300ed))) (q (q (w 0x1062e586190aba 0x1b444283c90169 0x35403c811905ea 0x1c9402180410052) (w 0x2e00580011492 0x164c05f80010209 0x53c52e40298002 0xa422a800b0222)) (q (w 0x237c015803f0072 0x1f341e78173004a 0x2e0008dcd0112 0x2740058be10f91) (w 0x404a87cd02e6 0xa666b875e8017 0x42e5809d0016 0xae00087b28017)))) (q (q (q (w 0x142415784290201 0x35fc2328a088073 0xae01580010072 0x1a43cd80231071) (w 0x39407486a3039a 0x11c000846500c6 0x94c470868d1162 0x8401580fd1482)) (q (w 0x2c79086070002 0x2f9c0ab40239b9a 0x12343628651005e 0xadc65081cf0722) (w 0x9400085090f32 0x1fa47a685628057 0x29d4115879d153a 0x37347908a4100e6))) (q (q (w 0x37a42f8883e805f 0x1b1449d86510e1e 0xec42998391091a 0x46c00781df1112) (w 0x14243cc802b01fe 0x9446f84b7005e 0x2c79080010046 0x402240239b9a)) (q (w 0xe607e8038805f 0x2052017c001005e 0x203c405875302f6 0x1a34041403f8f1a) (w 0x342020cde90c92 0x2ec39b40438002 0x1e543c48d9b0f42 0x2bc2022c6070e92))))))) (q (q (q (q (q (q (w 0x1cd441f860f114e 0xfc0228dd90082 0x9446f84b70086 0x37340118571005e) (w 0x8e0058f210002 0x142407d8189050d 0x75c498402f8002 0x1f64405881501be)) (q (w 0x36946d3403f8f1a 0x40c440418b9a 0xfc3a940438046 0x24c47a78976807f) (w 0xf040998c47010e 0x2f9c0438032808b 0x94c3468977124e 0x3d340a5403391c2))) (q (q (w 0xcc54e887b0fd2 0x1e6c57787a08093 0xfc02280490f3a 0x18f417340459e42) (w 0x47948037024a 0x12402b80448093 0xbc021802511be 0x25400580010046)) (q (w 0x203c01d880a8017 0x2e455181028047 0x1d5c2708841047a 0x29b4324863f0f6a) (w 0x1a3c03d8081010e 0x94c47089770d1a 0x192400c402f91be 0x21f43f48bf712ee)))) (q (q (q (w 0x20ec3b188630f8e 0x940178a9d10b2 0x1c42ec402f91be 0x81c10d829f130a) (w 0x82c484864d034e 0x40438de91baa 0x1f7201dc2530a3a 0x3d02021c75705b2)) (q (w 0x8c01780430076 0x237c01287990016 0xee6e680010072 0x179c01d8ca90cd1) (w 0xee00080390a12 0x3734012802f0045 0x37a40fb864a8047 0x1e643ec880b1036))) (q (q (w 0x151c3a0402f8002 0x17e40098385001e 0x1d5a007c5090242 0x190441a87b503ba) (w 0x1ec04386950ca2 0x11542458a950d8a 0xac011802f001e 0x373401d8f21096e)) (q (w 0x237c01287990016 0x812007c0010072 0x2419980990a92 0x260008509061a) (w 0x94c43d81f70fd1 0x21c6f489770c96 0xa7447040138002 0x4c41d87dd107e))))) (q (q (q (q (w 0x4e0008799005e 0x27c2fb82f10425 0x59c794803700ca 0x9c1d740238002) (w 0x1d040b185470cae 0x4c0908b5f0382 0x3c0048f210046 0x4284803911be)) (q (w 0x333c00687ee8013 0x1a5404389211ada 0x1043ee400d91c2 0x1a34324800d0eae) (w 0x1e52006c03311c2 0x2434006879101f2 0x2c01f88e10d26 0x40108dcd0012))) (q (q (w 0x311403287b2801b 0x1f644058753058e 0x4010878d101e 0x119426689de801f) (w 0x401080870002 0x340078d4f0086 0xb2006cdcd0016 0x236436582190c5a)) (q (w 0x37c0eb86491a0a 0xfc47c82dd05a6 0x1d4c40e8d01102a 0x204440787d91016) (w 0x3e6e6878d0f5a 0x1d84430800510ed 0x25dc4988ccf03ae 0x1924365868d010e)))) (q (q (q (w 0x143f740139bd2 0x4c3f187e10e9e 0x19bc34686cb0a7e 0x25dc6f4864d0c92) (w 0x2a8c3a34005810e 0x239c3d984a300ca 0x406f875b0ed2 0x14000806301b2)) (q (w 0x94404b872c8027 0x26ac1dc4021848a 0x296430686df0de2 0x1ba438b868d06c6) (w 0x8d40088927049a 0x20e442080df057e 0x20cc3ab87dd1b4a 0x400988350f6a))) (q (q (w 0x249c00c40138b0a 0x1002011c92d057e 0x119413b80690a0a 0x400c89270576) (w 0x75c3d187970f0a 0xb403f80ca8033 0x1a4c458890d0482 0x38c00c83670d1a)) (q (w 0x1e8c0eb802301ba 0x1e443ca87890f36 0x4c3c287970e92 0x81c70b81628027) (w 0x75c23288d9132a 0xb3c00082d90ec2 0x21c624800100c6 0x5f40528e168033)))))) (q (q (q (q (q (w 0x6406c84650f66 0x10c2608d4f0002 0x400680131892 0x2c004800f1b9a) (w 0x1b543088a4e801b 0x20e442080110292 0x20cc3ab87dd1b4a 0x8a002c001000a)) (q (w 0x1e243cd87a303ae 0x1e5c3a487910f2a 0x1d82002c0050f0a 0x1afc48a82d9003a) (w 0x5ec3f340138dc6 0x192c00987e10e9e 0x140218d4f1bd2 0x3c006802511be))) (q (q (w 0x16004800b1b9a 0x199408e80030125 0x86448a86550582 0x75c682864b11b2) (w 0xb7408682d30b9a 0x1d4c6808815007e 0x1eb440887d91016 0x1dba001c0010f1a)) (q (w 0x363f7805514e2 0x3d0c267819d0109 0x344988f4d03ae 0x25dc324868d06c6) (w 0x21c6f480331bb2 0x340868348801b 0x2ba44e5400d8002 0x1cd4346844b06c6)))) (q (q (q (w 0xafc6ec86bd124e 0x1f746d2810d046a 0xc005800d0eae 0x1daa006c009000a) (w 0x1a342258a7115d2 0x944493879d0e52 0x1e8c49682bf04a6 0x36406788de801f)) (q (w 0x1e243cd81d7001e 0x2c000800d0e92 0x3600480050006 0xb6400983370eb1) (w 0x112c26484fa8027 0x9443f48c3b0042 0x1a34009813104a6 0x31246f4864b0c92))) (q (q (w 0x2c6248001026a 0x24001800d0086 0xc0068d4f000a 0x13a001c0050012) (w 0x2e3a9881501ee 0x1a0c361828b0919 0x37840eb8397057e 0x8dc790851f0016)) (q (w 0x15d401b83cd11be 0xc05581431e52 0x28404a8009000a 0x172c014809c8007) (w 0x44aa40058002 0x43c4ab40098006 0x1f6440784ad00be 0x237c012878d0ea6))))) (q (q (q (q (w 0x2e0008003012a 0x404e82390995 0x95c650400d8006 0x46c47e839d16ea) (w 0x25428487770cae 0x124c24540138002 0x66012868d1276 0x23843ce80b710f5)) (q (w 0x237c01280730032 0xeac0034019896e 0x78c08d803d075e 0x4284801301fe) (w 0x347908018800f 0xc00380950016 0x11f440d400b8012 0x1d4c3ec8817102a))) (q (q (w 0x2e413c8678801b 0x1d84245847512ee 0x75c773801f0f36 0x4dc15e82bf1b6a) (w 0x24ec452863f008e 0x1a3c32488b1124e 0x237c12988e10d1a 0x4e0128f21001a)) (q (w 0x1cfc1c8806f11d9 0x3d346ec80db0296 0x1e743f4876310f6 0x14790800d0026) (w 0x2401288df0016 0x1c3038001012a 0x1600180c50006 0x5c3c68061101d)))) (q (q (q (w 0x1e0008003012a 0x1600280491b99 0x14005c50900b1 0x2ca006c0010006) (w 0x36001800d0002 0x1ba2009c4651551 0x1f6440a808d0022 0x4600080950f1a)) (q (w 0x137c0188111112d 0x5e00183e30212 0x6620c84ad05e5 0x24421d80550345) (w 0x5c3a780190fc2 0x237c00880251c12 0x16c07681bd0026 0x1414000809507c6))) (q (q (w 0xc006800500b2 0x1e7428c879a8033 0x4400c87490f12 0x14140de801311be) (w 0x2541f1805901da 0xc02d8001000a 0x6ec116400d801a 0x3db40768e09037e)) (q (w 0x402d83e30892 0x1a006c003001a 0x1e00180010412 0x1f640fb864b12ad) (w 0x1c0128001012a 0x37c006881b1e42 0x1d4c00180950fb2 0x2c6478c40078f1a)))))))) (q (q (q (q (w 0x37c003881503ae 0x3c843c687530fb2 0x1e0018095001a 0x400180950299) (w 0x3b466181828023 0x142400583e3002a 0x237c6ec805b0002 0x3479080050022)) (q (w 0x1e640038003012a 0x12c4063400b8002 0x36d412388a50d7e 0x158c4bb864b03de) (w 0x24e2008cbf70d8e 0x14840888391096e 0x2540128b17138e 0x4451e401387c6))) (q (q (w 0x5c009806f0ac6 0xc04a80251e42 0x1f8429087e88023 0x1cb405b8c0918fa) (w 0x1d3c3f387ed0d12 0x941f180ed0022 0xc04a8f211bb2 0x237c00580050002)) (q (w 0x1c04a800d0012 0x243472c89ee8013 0xafc3ca8683097a 0x3e3d187a1001e) (w 0x119401a8a1b0d91 0x3c06c88df00b6 0x1d243c4879b03ae 0x3c84003800b0012)))) (q (w 0x40018095001a 0x8c46e64001800a 0x6c05080030002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4061,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u23 Z317 23),Z4166,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1251,(R u98 Z2151 98),Z3577⟩,⟨(R Z559 u76 76),(R u61 Z1465 61),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3831⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2795,Z3959⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4081,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),Z2019,Z3317⟩,⟨Z362,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨(R u109 Z648 109),Z1503,(R (R Z2615 u55 55) u59 59),Z3872⟩,⟨Z823,Z1780,(R u61 Z2917 61),Z3979⟩⟩,⟨⟨⟨Z173,Z4113,Z173,Z173⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2052,Z3439⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2252,Z3721⟩,⟨Z705,Z1539,Z2673,Z3915⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2966,Z4004⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4141,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,(R u109 Z2097 109),Z3506⟩,⟨Z519,Z1404,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3784⟩,⟨(R u95 Z764 95),(R (R Z1628 u31 31) u64 64),(R u117 Z2736 117),(R Z3934 u76 76)⟩,⟨Z963,(R u117 (R u109 Z1886 109) 117),Z3015,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z1025 23),(R (R Z1982 u47 47) u55 55),(R u61 Z3182 61)⟩,⟨Z328,Z1268,(R (R Z2191 u47 47) u59 59),Z3602⟩,⟨Z572,(R u95 Z1475 95),(R u117 Z2525 117),Z3848⟩,⟨Z794,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1107 82),Z2028,Z3325⟩,⟨Z395,(R u82 Z1319 82),Z2228,Z3665⟩,⟨(R u109 Z657 109),Z1513,Z2623,Z3897⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,(R u61 Z2931 61),Z3985⟩⟩,⟨⟨⟨Z194,Z4118,Z194,Z194⟩,(R u23 Z1185 23),Z2056,Z3460⟩,⟨(R u65 Z441 65),(R u95 Z1372 95),Z2261,Z3756⟩,⟨Z724,Z1546,Z2681,(R Z3919 u76 76)⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),Z2990,Z4010⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,Z1227,Z2106,Z3525⟩,⟨Z525,Z1413,Z2343,Z3792⟩,⟨Z778,(R u95 Z1634 95),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3939 u76 76)⟩,⟨Z970,(R u117 (R u109 Z1898 109) 117),Z3091,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1059 117),(R (R Z2005 u111 111) u119 119),(R u61 Z3187 61)⟩,⟨Z335,Z1280,Z2198,Z3617⟩,⟨Z618,Z1481,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z805,Z1746,Z2897,Z3969⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1114 82),Z2041,Z3335⟩,⟨Z403,(R u82 Z1332 82),Z2233,Z3683⟩,⟨(R u109 Z664 109),Z1525,(R (R Z2646 u119 119) u123 123),Z3903⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2948,Z3989⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1190 23),Z2060,Z3467⟩,⟨(R u65 Z449 65),Z1395,(R Z2272 u76 76),Z3762⟩,⟨(R Z745 u31 31),(R u127 (R u95 Z1589 95) 127),Z2691,(R Z3924 u76 76)⟩,⟨(R u23 Z922 23),(R u98 Z1840 98),Z2997,Z4014⟩⟩,⟨⟨⟨Z302,Z4154,Z302,Z302⟩,(R Z1231 u87 87),(R u34 Z2119 34),Z3542⟩,⟨Z531,Z1429,Z2435,Z3800⟩,⟨Z782,(R u95 Z1640 95),(R u117 Z2781 117),Z3945⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),(R (R Z3096 u59 59) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4076,Z88,Z88⟩,(R u18 Z1077 18),Z2011,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z350 u87 87),(R u18 Z1290 18),(R Z2218 u111 111),Z3632⟩,⟨Z630,(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3865⟩,⟨Z813,Z1770,(R (R Z2907 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1135 23),Z2045,Z3395⟩,⟨(R u1 Z411 1),Z1355,Z2240,Z3697⟩,⟨Z681,Z1533,Z2664,Z3909⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1197,(R Z2089 u45 45),Z3493⟩,⟨Z512,Z1400,(R u109 Z2320 109),Z3769⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 (R Z1600 u87 87) 95),Z2697,(R Z3929 u76 76)⟩,⟨Z937,Z1856,Z3004,Z4035⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4162,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1236,(R u34 Z2134 34),Z3560⟩,⟨Z554,Z1447,(R (R Z2460 u47 47) u64 64),Z3826⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),(R u117 Z2788 117),Z3952⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4062,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1011 82),(R Z1955 u110 110),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z318,Z4167,Z318,Z318⟩,Z1260,(R u98 Z2157 98),Z3578⟩,⟨(R Z561 u76 76),(R u61 Z1466 61),(R (R Z2486 u111 111) u128 128),Z3832⟩,⟨Z791,(R u98 Z1735 98),Z2805,Z3960⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2020,Z3318⟩,⟨Z377,(R u18 Z1305 18),Z2223,Z3642⟩,⟨(R u109 Z651 109),Z1504,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R Z824 u76 76),Z1781,(R u61 Z2919 61),Z3980⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2053,Z3441⟩,⟨(R u1 Z423 1),(R u95 Z1368 95),Z2254,Z3722⟩,⟨(R Z720 u110 110),Z1541,Z2678,Z3916⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2968,Z4005⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4145,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2100,Z3517⟩,⟨Z520,Z1406,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3787⟩,⟨(R u95 Z767 95),(R (R Z1629 u31 31) u64 64),(R u117 Z2745 117),(R Z3936 u76 76)⟩,⟨(R Z964 u87 87),(R u117 (R u109 Z1892 109) 117),Z3016,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4067,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1037 23),(R (R Z1983 u47 47) u55 55),(R u61 Z3183 61)⟩,⟨Z330,Z1273,(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z574,(R u95 Z1476 95),(R Z2538 u97 97),Z3849⟩,⟨Z795,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),Z2031,Z3327⟩,⟨Z400,(R u82 Z1323 82),Z2229,Z3668⟩,⟨(R u109 Z659 109),Z1514,(R (R Z2641 u119 119) u123 123),Z3899⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,Z2932,Z3986⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1186 23),Z2057,Z3463⟩,⟨(R u65 Z443 65),(R u95 Z1373 95),Z2266,Z3758⟩,⟨Z726,Z1547,Z2682,(R Z3920 u76 76)⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),Z2992,Z4011⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4150,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1228,(R u109 Z2109 109),Z3536⟩,⟨Z528,Z1415,Z2344,Z3793⟩,⟨Z779,(R u95 Z1635 95),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3940⟩,⟨(R u18 Z972 18),Z1905,(R (R Z3092 u59 59) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1069 117),(R (R Z2008 u111 111) u119 119),Z3195⟩,⟨Z341,Z1282,Z2200,Z3618⟩,⟨Z619,(R u95 Z1484 95),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z807,Z1751,Z2898,Z3970⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z2042,Z3337⟩,⟨Z404,(R u82 Z1334 82),Z2235,Z3684⟩,⟨Z665,Z1529,Z2647,Z3904⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),Z2958,Z3991⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4133,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z1191 23),Z2063,Z3488⟩,⟨(R u65 Z450 65),Z1397,(R Z2273 u76 76),Z3763⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),Z2692,(R Z3925 u76 76)⟩,⟨Z926,(R u98 Z1841 98),Z2998,Z4015⟩⟩,⟨⟨⟨Z307,Z4155,Z307,Z307⟩,(R Z1232 u87 87),(R u34 Z2122 34),Z3543⟩,⟨Z532,Z1433,(R (R Z2456 u47 47) u64 64),Z3813⟩,⟨Z783,Z1643,(R u117 Z2782 117),Z3946⟩,⟨(R u18 Z983 18),(R u34 Z1912 34),Z3111,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4077,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),Z2013,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R Z351 u87 87),(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3633⟩,⟨Z632,Z1500,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨Z817,Z1777,(R (R Z2909 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨Z139,Z4110,Z139,Z139⟩,(R u23 Z1141 23),Z2046,Z3399⟩,⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),Z2241,Z3706⟩,⟨Z690,Z1534,Z2665,Z3911⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),(R Z2963 u125 125),Z3996⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4138,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1199,(R u109 Z2091 109),Z3495⟩,⟨Z513,Z1401,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3771⟩,⟨Z752,Z1606,Z2699,(R Z3931 u76 76)⟩,⟨Z941,(R (R Z1877 u45 45) u53 53),Z3007,Z4036⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4163,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1239,(R u34 Z2135 34),Z3561⟩,⟨Z556,(R u61 Z1454 61),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3828⟩,⟨Z787,(R u34 (R u1 Z1668 1) 34),(R u117 Z2789 117),Z3955⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R (R Z3120 u123 123) u128 128),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4063,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1012 82),Z1958,(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨(R u23 Z319 23),Z1265,(R Z2166 u110 110),Z3579⟩,⟨(R Z562 u76 76),(R u61 Z1467 61),Z2488,Z3842⟩,⟨Z792,(R u98 Z1736 98),Z2859,Z3961⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4087,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),Z2021,Z3321⟩,⟨Z378,(R u18 Z1306 18),Z2224,Z3644⟩,⟨(R u109 Z653 109),Z1510,(R (R Z2619 u55 55) u59 59),(R Z3895 u76 76)⟩,⟨(R Z826 u76 76),Z1782,Z2922,Z3983⟩⟩,⟨⟨⟨Z177,Z4116,Z177,Z177⟩,Z1182,Z2054,Z3445⟩,⟨(R u1 Z424 1),Z1369,Z2255,Z3724⟩,⟨(R Z722 u110 110),Z1542,Z2679,Z3917⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z2978,Z4006⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,(R u109 Z2102 109),Z3521⟩,⟨Z522,Z1407,Z2341,Z3789⟩,⟨(R Z772 u111 111),(R (R Z1630 u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3937 u76 76)⟩,⟨(R Z965 u87 87),(R u109 Z1893 109),Z3017,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1048 u53 53),(R (R Z1984 u47 47) u55 55),(R u61 Z3184 61)⟩,⟨Z331,Z1274,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z588,Z1478,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z796,(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64),Z3966⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),Z2039,Z3328⟩,⟨Z401,(R u82 Z1325 82),Z2230,Z3670⟩,⟨(R u109 Z660 109),Z1515,(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,Z2946,Z3987⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1187 23),Z2058,Z3464⟩,⟨(R u65 Z446 65),(R Z1391 u123 123),Z2270,Z3760⟩,⟨Z729,(R u127 (R u95 Z1583 95) 127),Z2683,(R Z3921 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1838 98),Z2994,Z4012⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4151,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1229 u87 87),(R Z2114 u97 97),Z3539⟩,⟨Z529,Z1418,Z2345,Z3794⟩,⟨Z780,(R u95 Z1637 95),Z2753,Z3942⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u87 87),(R (R Z2009 u111 111) u119 119),Z3221⟩,⟨Z344,Z1285,Z2211,Z3619⟩,⟨Z620,(R u95 Z1485 95),(R u98 (R u82 Z2577 82) 98),Z3862⟩,⟨Z811,Z1752,Z2901,Z3972⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2043,Z3339⟩,⟨Z405,Z1341,Z2236,Z3686⟩,⟨Z671,Z1530,Z2652,Z3906⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R (R Z2959 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4134,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1192 23),Z2064,Z3489⟩,⟨(R u65 Z452 65),Z1398,(R Z2274 u76 76),Z3764⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1595 95) 127),Z2693,(R Z3926 u76 76)⟩,⟨(R u23 Z934 23),Z1850,Z3001,Z4016⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4156,(R u23 Z308 23),(R u23 Z308 23)⟩,(R Z1233 u87 87),(R u34 Z2125 34),Z3553⟩,⟨Z534,Z1438,(R (R Z2458 u47 47) u64 64),Z3816⟩,⟨Z784,(R Z1658 u128 128),(R u117 Z2783 117),Z3949⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z3112,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),Z2014,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨(R Z352 u87 87),(R u18 Z1297 18),(R Z2220 u123 123),Z3635⟩,⟨(R Z643 u45 45),Z1501,Z2594,Z3868⟩,⟨Z818,Z1778,(R (R Z2910 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨Z146,Z4111,Z146,Z146⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2047,Z3422⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),Z2242,Z3716⟩,⟨Z700,Z1535,Z2670,Z3912⟩,⟨(R u82 Z902 82),(R u34 Z1812 34),(R (R Z2964 u123 123) u125 125),Z3999⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4139,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1200,Z2093,Z3496⟩,⟨Z515,Z1402,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3773⟩,⟨(R u95 Z753 95),Z1617,(R u117 Z2732 117),(R Z3932 u76 76)⟩,⟨Z952,(R u109 Z1880 109),Z3010,Z4038⟩⟩,⟨⟨⟨Z315,Z4164,Z315,Z315⟩,Z1247,(R u34 Z2137 34),Z3572⟩,⟨Z557,(R u61 Z1456 61),(R (R Z2483 u110 110) u111 111),Z3829⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),Z2793,Z3957⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1023,(R (R Z1979 u47 47) u55 55),Z3177⟩,⟨(R u23 Z320 23),Z1267,Z2170,Z3582⟩,⟨(R Z563 u76 76),(R u95 Z1474 95),(R Z2513 u53 53),Z3847⟩,⟨Z793,(R u98 Z1737 98),Z2878,Z3962⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),Z2025,Z3324⟩,⟨Z382,(R u82 Z1316 82),Z2226,Z3661⟩,⟨(R u109 Z654 109),Z1512,(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R u61 Z2930 61),Z3984⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,(R u23 Z1184 23),Z2055,Z3449⟩,⟨(R u1 Z426 1),Z1370,Z2257,Z3745⟩,⟨(R Z723 u110 110),Z1545,Z2680,(R Z3918 u76 76)⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2981,Z4009⟩⟩,⟨⟨⟨Z249,Z4148,Z249,Z249⟩,Z1226,(R u109 Z2103 109),Z3524⟩,⟨Z524,Z1412,Z2342,Z3791⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3938 u76 76)⟩,⟨(R Z966 u87 87),(R u117 Z1894 117),Z3071,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1058 117),Z1985,(R u61 Z3185 61)⟩,⟨Z333,Z1277,(R (R Z2196 u47 47) u59 59),Z3616⟩,⟨Z590,Z1479,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z797,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2884 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),Z2040,Z3333⟩,⟨Z402,(R u82 Z1329 82),Z2231,Z3680⟩,⟨(R u109 Z663 109),Z1516,(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),Z2947,Z3988⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1189 23),Z2059,Z3465⟩,⟨(R u65 Z447 65),Z1394,(R Z2271 u76 76),Z3761⟩,⟨Z735,(R u127 (R u95 Z1586 95) 127),Z2690,(R Z3923 u76 76)⟩,⟨Z917,(R u98 Z1839 98),Z2995,Z4013⟩⟩,⟨⟨⟨Z300,Z4152,Z300,Z300⟩,(R Z1230 u87 87),Z2117,Z3540⟩,⟨Z530,Z1424,(R Z2354 u45 45),Z3799⟩,⟨Z781,(R u95 Z1638 95),(R Z2778 u53 53),Z3944⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4075,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1076,(R (R Z2010 u111 111) u119 119),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨(R Z347 u87 87),Z1288,(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z621,(R u95 Z1487 95),(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z812,Z1763,(R (R Z2906 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2044,Z3359⟩,⟨Z406,Z1344,Z2239,Z3688⟩,⟨Z677,Z1532,Z2656,Z3907⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4135,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1196,Z2068,Z3491⟩,⟨(R (R Z509 u66 66) u76 76),Z1399,(R Z2275 u76 76),Z3765⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1598 95) 127),Z2696,(R Z3928 u76 76)⟩,⟨(R u23 Z935 23),Z1852,Z3003,Z4034⟩⟩,⟨⟨⟨Z309,Z4157,Z309,Z309⟩,Z1235,(R u34 Z2128 34),Z3559⟩,⟨Z551,(R Z1441 u76 76),(R (R Z2459 u47 47) u64 64),Z3823⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),(R u117 Z2787 117),Z3950⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),Z2016,(R (R Z3228 u110 110) u125 125)⟩,⟨Z353,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨Z646,Z1502,Z2604,Z3869⟩,⟨Z819,Z1779,Z2912,Z3978⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4112,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2051,Z3434⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),Z2250,Z3719⟩,⟨Z703,Z1536,Z2671,Z3914⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),Z2965,Z4000⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4140,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1202,(R u109 Z2096 109),Z3498⟩,⟨Z518,Z1403,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3774⟩,⟨(R u95 Z762 95),Z1623,(R u117 Z2733 117),(R Z3933 u76 76)⟩,⟨Z953,(R u117 Z1881 117),Z3013,Z4039⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4165,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1248,(R u98 Z2145 98),Z3575⟩,⟨Z558,(R u61 Z1457 61),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3830⟩,⟨Z789,(R u34 Z1723 34),Z2794,Z3958⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R u63 (R u61 Z3125 61) 63),Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
