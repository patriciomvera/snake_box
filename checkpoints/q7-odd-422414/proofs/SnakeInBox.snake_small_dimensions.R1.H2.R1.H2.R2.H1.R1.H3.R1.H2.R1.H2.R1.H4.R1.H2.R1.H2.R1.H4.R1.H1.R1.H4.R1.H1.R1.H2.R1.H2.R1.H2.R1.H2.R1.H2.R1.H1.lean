import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2522334 : Store4 := (node (node (node (node (node (lf 548875) (lf 127005338443943) (lf 53331750412365) (lf 3375425)) (node (lf 25840603750411) (lf 97318524493969) (lf 53332287348761) (lf 85771570872336)) (node (lf 87421443301523) (lf 66524816023605) (lf 128108608413863) (lf 12215148598)) (node (lf 121508719730837) (lf 869298094524989600) (lf 1693419988130267192) (lf 15369502784))) (node (node (lf 10134560903) (lf 15637815465) (lf 63227757748243) (lf 3162451)) (node (lf 97316511015049) (lf 32439284424723) (lf 1794139) (lf 86871619387416)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 132506789159081) (lf 16107044899)) (node (lf 720663361889681550) (lf 127008023060679) (lf 1802428) (lf 827470))) (node (node (lf 110512261243017) (lf 3020251149) (lf 1744981) (lf 3440993)) (node (lf 10403094675) (lf 4094074901) (lf 53332555767837) (lf 100066027552796)) (node (lf 50029859676187) (lf 103916399665309) (lf 1974385) (lf 133052584837166)) (node (lf 53330676293661) (lf 14564335817) (lf 3490073) (lf 15369715802))) (node (node (lf 24740957921293) (lf 11879702699) (lf 1761367) (lf 3539315)) (node (lf 117108525670547) (lf 1396146674501828630) (lf 1585320401323032608) (lf 102265185058846)) (node (lf 120407194820755) (lf 1581215) (lf 134156727894194) (lf 12482887738)) (node (lf 1466531) (lf 6241755211) (lf 3309863) (lf 16644874360)))) (node (node (node (lf 1335431) (lf 6715398561535624495238) (lf 53331750412305) (lf 3522881)) (node (lf 87420906365067) (lf 132503030849681) (lf 66526963769369) (lf 100065222246416)) (node (lf 118208171548823) (lf 106115288719513) (lf 127008761233574) (lf 12886237248)) (node (lf 8117414157133615939724) (lf 811075) (lf 136905641238745) (lf 136352327729216))) (node (node (lf 11208351879) (lf 1400875) (lf 133605092925651) (lf 3490135)) (node (lf 114910844690577) (lf 102816485367955) (lf 1558295504352788506) (lf 105563317338136)) (node (lf 101715094462601) (lf 12685107371) (lf 1851594) (lf 100067235512366)) (node (lf 35736342749213) (lf 117661167575174) (lf 3187075) (lf 16241279054))) (node (node (lf 2885804043) (lf 12684992683) (lf 5973385237) (lf 3162467)) (node (lf 12013723795) (lf 16443154611) (lf 121510733455517) (lf 10469621788)) (node (lf 32437673615371) (lf 12685107357) (lf 16175136976) (lf 12214362166)) (node (lf 88521357631633) (lf 14564270217) (lf 3490077) (lf 136354072559706))) (node (node (lf 95118293082253) (lf 11745452175) (lf 1540278906820018198) (lf 3252619)) (node (lf 954862087519248530) (lf 12416639143) (lf 16309346531) (lf 117658348077086)) (node (lf 8043618172539944263826) (lf 1499311) (lf 13724904574675183108148) (lf 12483076154)) (node (lf 1417379) (lf 14832738507) (lf 3277107) (lf 133057014022256)))) (node (node (node (lf 89070240874630) (lf 3825606697) (lf 132505178579089) (lf 3227973)) (node (lf 783713206245908618) (lf 106114751733905) (lf 136903762043081) (lf 9664315408)) (node (lf 118209782145171) (lf 136901614280857) (lf 108807456308923179341512744) (lf 14362632278)) (node (lf 17044242358287) (lf 1876169) (lf 136905574121656) (lf 786499))) (node (node (lf 13356032135) (lf 12550774955) (lf 133605361377491) (lf 3391835)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 990912328639266970) (lf 119856968712216)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 15168258218) (lf 11677581358)) (node (lf 53328528793625) (lf 5973352521) (lf 3326211) (lf 14362124374))) (node (node (lf 10403029131) (lf 846773498580123788) (lf 16443416787) (lf 3342697)) (node (lf 14161436819) (lf 12685058197) (lf 14832803997) (lf 15369207836)) (node (lf 87421711769747) (lf 12953559213) (lf 1990771) (lf 12214599734)) (node (lf 106113677893785) (lf 12175202411205714526218) (lf 3490079) (lf 16107044960))) (node (node (lf 918828892453707914) (lf 62126769446959) (lf 118761685926086) (lf 3473785)) (node (lf 47830836387863) (lf 35737953558581) (lf 958565) (lf 15369224222)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 16443662517) (lf 133053390143546)) (node (lf 1876137) (lf 5436465227) (lf 3506487) (lf 1876137)))) (node (node (node (lf 2617368583) (lf 12416524455) (lf 1728595) (lf 3457353)) (node (lf 82209907429036952849072140) (lf 7084346957107568115856) (lf 136903761928345) (lf 131951059927056)) (node (lf 7896026205551422750854) (lf 136901614182553) (lf 136904835915977) (lf 1335392)) (node (lf 1288046537603203086) (lf 125358554317000) (lf 16443482301) (lf 16643981379))) (node (node (lf 92919001325703) (lf 12550758539) (lf 1089990970954121427) (lf 3244381)) (node (lf 1812111379) (lf 1482805) (lf 1810525) (lf 136349643374616)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 843855) (lf 11677769774)) (node (lf 35736342732825) (lf 14027399367) (lf 3547567) (lf 133055269191766))) (node (node (lf 11476885643) (lf 3154468903) (lf 16443482325) (lf 3359091)) (node (lf 46731190542357) (lf 1499191) (lf 53332555735073) (lf 136349911810076)) (node (lf 120407060603027) (lf 7084401006900703232156) (lf 1666395641519685682) (lf 133053121708086)) (node (lf 352291) (lf 14698504331) (lf 3260709) (lf 15436914790))) (node (node (lf 43431850270727) (lf 62126769446953) (lf 118761685827734) (lf 3219847)) (node (lf 30238650327047) (lf 66524816023607) (lf 1892455) (lf 136350046027806)) (node (lf 103914386186381) (lf 1441187618644951072) (lf 9150688575524852891828) (lf 117660629778496)) (node (lf 1026919682631073954) (lf 5302214671) (lf 3440955) (lf 1026919682631073954))))) (node (node (node (node (lf 9518817198302440800262) (lf 127005875314855) (lf 53331750412361) (lf 3408193)) (node (lf 43432789794827) (lf 132503030849705) (lf 66526426882073) (lf 86871082516496)) (node (lf 118207768879251) (lf 66524816023593) (lf 127558852821190) (lf 12482723875)) (node (lf 6936696433977169445004) (lf 581699) (lf 1693419988130136120) (lf 126456722931776))) (node (node (lf 11208302727) (lf 12416524425) (lf 102157552558725185994768402) (lf 3359063)) (node (lf 114908697059465) (lf 63225878470707) (lf 1558296054712647754) (lf 95667712540696)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 9150634525732254580904) (lf 16107462768)) (node (lf 1318945) (lf 118210990497927) (lf 16376365244) (lf 1876046))) (node (node (lf 900812294115631238) (lf 4094042157) (lf 5973385299) (lf 3490145)) (node (lf 12013707411) (lf 7852236853) (lf 53332555702301) (lf 102265050841116)) (node (lf 50029725442067) (lf 12685107381) (lf 7584161873) (lf 136351119769646)) (node (lf 53328528744465) (lf 15638077641) (lf 3522841) (lf 126458467762266))) (node (node (lf 86321394720907) (lf 11879702695) (lf 1540279456911474758) (lf 3277173)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 1585320401054597152) (lf 105563719991326)) (node (lf 120407194820747) (lf 1532087) (lf 134156727763122) (lf 117660227125306)) (node (lf 1859747) (lf 6241787981) (lf 3244331) (lf 131956831289446)))) (node (node (node (lf 1204363) (lf 1384489) (lf 62127843434513) (lf 3547567)) (node (lf 96216999387275) (lf 106114751766673) (lf 103972048106303450790821912) (lf 102264245534736)) (node (lf 118207768879239) (lf 136902151184567) (lf 1908841) (lf 639011)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 136905641238713) (lf 639043))) (node (node (lf 13355835527) (lf 10994466657705893576714) (lf 118211795902611) (lf 3539287)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 121510733439179) (lf 10201096216)) (node (lf 101715094446217) (lf 103916399648939) (lf 1851562) (lf 102266258800686)) (node (lf 53328528793629) (lf 126457260597382) (lf 3227907) (lf 16643981390))) (node (node (lf 5033287691) (lf 12685025453) (lf 6241820693) (lf 3309923)) (node (lf 14161207443) (lf 12685090997) (lf 14832853197) (lf 117658213859356)) (node (lf 50029859659787) (lf 106115557138589) (lf 16175136944) (lf 12214452278)) (node (lf 88521357598865) (lf 15638012041) (lf 3359007) (lf 827488))) (node (node (lf 112710479126669) (lf 792729753094504590) (lf 119311441748167) (lf 3375481)) (node (lf 1237015) (lf 12282290327) (lf 1089997568963535010) (lf 119857371365406)) (node (lf 8043618172539944263818) (lf 1499295) (lf 13724918087123332661300) (lf 15369453626)) (node (lf 1482915) (lf 13758980237) (lf 3359031) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 3288670217) (lf 132505178546321) (lf 3293509)) (node (lf 783713206245908614) (lf 132504104607913) (lf 119311441666201) (lf 117657408552976)) (node (lf 118208171532423) (lf 106115288604825) (lf 136905372803303) (lf 14630469667)) (node (lf 1288047087694594070) (lf 1745101) (lf 136905573990584) (lf 827459))) (node (node (lf 7305658333200028598407) (lf 11611234443) (lf 120410953375891) (lf 3440987)) (node (lf 7674638256168252850312) (lf 6863008549520194945170) (lf 120960977617050) (lf 10201333784)) (node (lf 7969714099905612644488) (lf 1548349) (lf 925799) (lf 117659421818926)) (node (lf 35736342749201) (lf 7047094345) (lf 3350935) (lf 15369683030))) (node (node (lf 13624254603) (lf 1433647) (lf 14295916693) (lf 3285391)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 14832738461) (lf 126454307012636)) (node (lf 87421711769739) (lf 12953559197) (lf 64329148424243) (lf 15369420854)) (node (lf 106113677893777) (lf 14698520779) (lf 3522847) (lf 16241279072))) (node (node (lf 1171471) (lf 35737416605713) (lf 972895731106496662) (lf 3506553)) (node (lf 47832447000599) (lf 66524279136309) (lf 1876195) (lf 126454441230366)) (node (lf 86322065875085) (lf 11806208974138999439392) (lf 16712114389) (lf 136351925076026)) (node (lf 1482925) (lf 5436465223) (lf 3522871) (lf 1482925)))) (node (node (node (lf 4764852231) (lf 15637749927) (lf 63227757764691) (lf 3342667)) (node (lf 79724190736521) (lf 8855234388183685070992) (lf 1117012018962530504) (lf 133050571571216)) (node (lf 1253401) (lf 7084382990303170461848) (lf 136904835915945) (lf 1876131)) (node (lf 10805829787) (lf 1630279) (lf 1999068) (lf 14362001486))) (node (node (lf 110511187370119) (lf 6862972516324592599178) (lf 981902380739747986) (lf 3318163)) (node (lf 1812127763) (lf 4094074931) (lf 53332555817045) (lf 86871887822876)) (node (lf 7969822190145161560200) (lf 33539064438813) (lf 843823) (lf 15369355310)) (node (lf 53328528777241) (lf 14564270279) (lf 3244303) (lf 136353804124246))) (node (node (lf 13624369291) (lf 3154468879) (lf 14832803989) (lf 3391859)) (node (lf 10182981059645284720658) (lf 30239992635415) (lf 53332287299617) (lf 10940039198)) (node (lf 102814874558603) (lf 1581243) (lf 1666395090623021106) (lf 136351656640566)) (node (lf 811043) (lf 119860459298954) (lf 3309861) (lf 16107044965))) (node (node (lf 25840603766799) (lf 62126769446929) (lf 118211594469526) (lf 3416479)) (node (lf 47830836371463) (lf 66524279136297) (lf 6913024039) (lf 11677319203)) (node (lf 121508719763613) (lf 12953559225) (lf 2039929) (lf 119859653066816)) (node (lf 1368103) (lf 5302181903) (lf 3506491) (lf 1368103))))) (node (node (node (node (lf 1138823) (lf 127005338427527) (lf 62127843434569) (lf 3440961)) (node (lf 43433863667727) (lf 106114751783057) (lf 66526963769429) (lf 10939924496)) (node (lf 87421443301511) (lf 66524816023577) (lf 127558852821158) (lf 12483584058)) (node (lf 8117288054694580748428) (lf 614467) (lf 1693419987324829752) (lf 131954281152576))) (node (node (lf 13355786375) (lf 15637881001) (lf 102158438002440724053245970) (lf 3408215)) (node (lf 114910844559503) (lf 92487031319405306755432466) (lf 1558296054712647706) (lf 100065759117336)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 9150666052578913616040) (lf 16241680498)) (node (lf 18144022470681) (lf 127007083520135) (lf 16376365244) (lf 15435874382))) (node (node (lf 1138699) (lf 3288702989) (lf 7852433491) (lf 3514795)) (node (lf 14161191059) (lf 12416622771) (lf 12839352759550854397980) (lf 105563585773596)) (node (lf 50031738724379) (lf 103916399599773) (lf 7584161841) (lf 102266795671606)) (node (lf 53330676293657) (lf 14027399305) (lf 3375389) (lf 131956025983066))) (node (node (lf 95118293049483) (lf 11879702671) (lf 1540279456911474710) (lf 3309941)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 1859683) (lf 10603749406)) (node (lf 120409073868947) (lf 1532079) (lf 133605831098546) (lf 119859250413626)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 3309867) (lf 133056342933606)))) (node (node (node (lf 1335435) (lf 3288670247) (lf 62128917192721) (lf 3178821)) (node (lf 87420906365063) (lf 132504104607917) (lf 136903762043093) (lf 105562780467216)) (node (lf 118209782161559) (lf 106115288703129) (lf 66528037642343) (lf 1335374)) (node (lf 1302559) (lf 1679561) (lf 136905641107641) (lf 14362001475))) (node (node (lf 11208417415) (lf 11745468587) (lf 133605361361107) (lf 3293529)) (node (lf 7674566190327676371080) (lf 133602810945683) (lf 121510733373595) (lf 10201186328)) (node (lf 119309428007061) (lf 103916399583387) (lf 1654954) (lf 105564793733166)) (node (lf 18144022437905) (lf 1646665) (lf 3285391) (lf 119861129461846))) (node (node (lf 5033517067) (lf 11879686285) (lf 14564368595) (lf 3342691)) (node (lf 12013756563) (lf 12416622741) (lf 121510733389981) (lf 119857237147676)) (node (lf 50031738740763) (lf 12953559221) (lf 16174940336) (lf 117659958689846)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 3408159) (lf 1876064))) (node (node (lf 112711552966797) (lf 1450033) (lf 119311441748119) (lf 3424633)) (node (lf 17044108140563) (lf 828762948696850582) (lf 827491) (lf 10603986974)) (node (lf 8043618172539877081226) (lf 1433759) (lf 16712114419) (lf 126456320278586)) (node (lf 1417385) (lf 14832771277) (lf 3408183) (lf 136355683172466)))) (node (node (node (lf 1006706695) (lf 7046897705) (lf 131955422757064) (lf 3342661)) (node (lf 783713206178758790) (lf 132503030800529) (lf 136903762043033) (lf 9664462864)) (node (lf 118209782145159) (lf 136902151184553) (lf 132506789404873) (lf 14631067738)) (node (lf 1288047087694594062) (lf 1876173) (lf 136904768684216) (lf 15435874371))) (node (node (lf 1122313) (lf 12550791339) (lf 133605092909203) (lf 3490139)) (node (lf 7674638256168252833928) (lf 8929061901273753084066) (lf 120960977551514) (lf 131951596797976)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 925775) (lf 119858445107246)) (node (lf 53328528793617) (lf 5436416009) (lf 3449251) (lf 126458199326806))) (node (node (lf 10403045515) (lf 3288719403) (lf 14832836821) (lf 3309935)) (node (lf 15944596496403) (lf 16443154581) (lf 995415378645057692) (lf 131951865233436)) (node (lf 120407194837147) (lf 12685058205) (lf 1666395641519816786) (lf 126456051843126)) (node (lf 106113677861009) (lf 120410282221707) (lf 3178789) (lf 16643981408))) (node (node (lf 17043571204107) (lf 62126769446957) (lf 118761685926038) (lf 3539321)) (node (lf 30238650327059) (lf 35737953558569) (lf 1908965) (lf 131951999451166)) (node (lf 103914386186389) (lf 1441187618913452064) (lf 16712114357) (lf 12885450816)) (node (lf 1876141) (lf 5436465167) (lf 3359035) (lf 1876141)))) (node (node (node (lf 2617434119) (lf 12416589993) (lf 63228026200147) (lf 3359055)) (node (lf 97316511015053) (lf 1466419) (lf 977398781112287384) (lf 136349106503696)) (node (lf 31337759285257) (lf 9150449853405433594024) (lf 136905372803273) (lf 15435874339)) (node (lf 10805829783) (lf 47834058006599) (lf 1999036) (lf 14630469710))) (node (node (lf 92919001391241) (lf 1417261) (lf 1089988771796639890) (lf 3375457)) (node (lf 5570453523) (lf 7852171315) (lf 53332555817037) (lf 10940022812)) (node (lf 1269787) (lf 35738221912093) (lf 647215) (lf 126455514972206)) (node (lf 35736342732817) (lf 15638012103) (lf 3522833) (lf 14630518874))) (node (node (lf 13624500363) (lf 3154436111) (lf 16443416725) (lf 3424627)) (node (lf 86321931657363) (lf 11437233557518980268054) (lf 1585320401323098192) (lf 95668115193886)) (node (lf 120407060603019) (lf 1581239) (lf 134706483716307) (lf 105565599039546)) (node (lf 1368227) (lf 1679437) (lf 3326245) (lf 16108003440))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 1777753) (lf 3383707)) (node (lf 47832447049751) (lf 66524279136281) (lf 128108608643271) (lf 11678277678)) (node (lf 103914386137229) (lf 12953460897) (lf 66528305946681) (lf 12885688384)) (node (lf 30239724199943) (lf 12322785372643846045710) (lf 3522875) (lf 30239724199943))))) (node (node (node (node (lf 1204359) (lf 127005875298439) (lf 62128917192783) (lf 3506497)) (node (lf 81605370723237347941498886) (lf 132504104607919) (lf 66526963769417) (lf 95667175669776)) (node (lf 100615985504407) (lf 136901614297269) (lf 127558852591782) (lf 12885426211)) (node (lf 8117414157133615939732) (lf 680003) (lf 13872496542763149099064) (lf 133053792796736))) (node (node (lf 10134610055) (lf 15637749897) (lf 120410953392339) (lf 3424599)) (node (lf 97316510998665) (lf 133602945179827) (lf 1558296054712582170) (lf 102264782405656)) (node (lf 101715094462613) (lf 1414162721943142426) (lf 15235375275) (lf 16644333688)) (node (lf 18144022470673) (lf 127008023044231) (lf 3162371) (lf 16107044942))) (node (node (lf 1006739467) (lf 11879686315) (lf 7852466261) (lf 3539297)) (node (lf 10403111059) (lf 12685058227) (lf 14832853205) (lf 10469531676)) (node (lf 32437673615379) (lf 12685107373) (lf 7583965233) (lf 105565330604086)) (node (lf 53330676293649) (lf 15638143177) (lf 3391773) (lf 133055537627226))) (node (node (lf 112710479093899) (lf 11745452199) (lf 1540279456911376406) (lf 3342709)) (node (lf 954862087250813074) (lf 12416639155) (lf 13060754226330580041762) (lf 10603839518)) (node (lf 6862900449933387776138) (lf 1532063) (lf 2007157) (lf 12483035194)) (node (lf 1384611) (lf 14027432139) (lf 3326251) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 3825541159) (lf 101553901283135817486237712) (lf 3195205)) (node (lf 96216999387271) (lf 132503030833297) (lf 119311441764505) (lf 9664225296)) (node (lf 118208171532435) (lf 136902151184565) (lf 62129454243913) (lf 14362001443)) (node (lf 18144022421519) (lf 1745097) (lf 136905574121688) (lf 14630469699))) (node (node (lf 13355901063) (lf 102815948431499) (lf 120410819158163) (lf 3359067)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 120960977617098) (lf 117657945423896)) (node (lf 119309428007049) (lf 12550824107) (lf 15168258218) (lf 11677491246)) (node (lf 35736342749209) (lf 5436416071) (lf 3293443) (lf 14362083414))) (node (node (lf 9597722763) (lf 12684992653) (lf 14832804051) (lf 3211625)) (node (lf 14161240211) (lf 16443187381) (lf 14832853149) (lf 10469769244)) (node (lf 50031738707979) (lf 106115557073053) (lf 132506722107568) (lf 119858981978166)) (node (lf 88521223381137) (lf 1663051) (lf 3440927) (lf 15435874400))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 118211661586583) (lf 3449251)) (node (lf 30238650343447) (lf 1515577) (lf 860261) (lf 10604027934)) (node (lf 85837127663781805736280084) (lf 864793395251757214) (lf 16443662549) (lf 131953878499386)) (node (lf 1482921) (lf 14027432077) (lf 3424567) (lf 1482921)))) (node (node (node (lf 1543626759) (lf 11879653543) (lf 114912656949392) (lf 3375433)) (node (lf 44533509398543) (lf 132504104607889) (lf 136903762026649) (lf 15369109520)) (node (lf 6715326495144419672198) (lf 136902151184537) (lf 132506789404841) (lf 786467)) (node (lf 1288047087694561294) (lf 1876181) (lf 1121530463204868280) (lf 16107044931))) (node (node (lf 84122371432583) (lf 11745452171) (lf 133605361344659) (lf 3539291)) (node (lf 1204243) (lf 8929043885775664726162) (lf 120410617757850) (lf 133051108442136)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 925743) (lf 11677728814)) (node (lf 53330676293663) (lf 99135754527527676485877768) (lf 3514795) (lf 131955757547606))) (node (node (lf 13624270987) (lf 3288719375) (lf 16443449557) (lf 3482023)) (node (lf 29139004497941) (lf 9002857885867424759956) (lf 53332555800609) (lf 133051376877596)) (node (lf 102814874558611) (lf 12684992669) (lf 1666395641519816754) (lf 131953610063926)) (node (lf 319523) (lf 13758980235) (lf 3227941) (lf 15435874405))) (node (node (lf 43431850270731) (lf 35737416572945) (lf 972895731106496662) (lf 3187075)) (node (lf 47830836371475) (lf 35737953558553) (lf 2007269) (lf 133051511095326)) (node (lf 121506572230805) (lf 1441187618913386528) (lf 16443416757) (lf 12885540928)) (node (lf 1876149) (lf 5302214727) (lf 3391803) (lf 1876149)))) (node (node (node (lf 9597689991) (lf 11879653513) (lf 63228026216531) (lf 3244369)) (node (lf 114908697059469) (lf 32439284441139) (lf 1117012018828214424) (lf 85772107743256)) (node (lf 48932092911641) (lf 1531963) (lf 136905372803241) (lf 15436374118)) (node (lf 10671579287) (lf 56630151028807) (lf 16376365244) (lf 786510))) (node (node (lf 110511187435657) (lf 4094009387) (lf 1089990970819895442) (lf 3408225)) (node (lf 10134659219) (lf 3825639445) (lf 53332555816989) (lf 95667980976156)) (node (lf 32437673631771) (lf 12953559227) (lf 1648379043114500142) (lf 131953073193006)) (node (lf 53328528777233) (lf 13490512009) (lf 3178773) (lf 14630559834))) (node (node (lf 1155085) (lf 97318524510375) (lf 9003002018649834406036) (lf 3506547)) (node (lf 117108257235091) (lf 1396146674501828646) (lf 1585320401323098144) (lf 100066161770526)) (node (lf 120409073885339) (lf 1581231) (lf 134156727894226) (lf 12482797626)) (node (lf 1400995) (lf 5436448843) (lf 3162407) (lf 16242221170))) (node (node (lf 43433863553039) (lf 132503030849709) (lf 66526963769431) (lf 83572547584016)) (node (lf 47832446984199) (lf 35737953542169) (lf 128108608643239) (lf 12214255651)) (node (lf 121506572181645) (lf 106115557171377) (lf 1693419988130267224) (lf 12885729344)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3350935) (lf 88859811084653856798556166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa3f7c43108e1 0x1e923f8c7eb0a6a 0xe623f9c5330a6a 0x14dc39e47f58782) (w 0x14ec39f47f78fc6 0x172a3fbc7f70a66 0x1fe630085cb8cfa 0x122435a47fb8326)) (q (w 0x64a3fec7eb0fa2 0x16e430447ff829a 0x181a400c3790c13 0x200e2e883790b6e) (w 0x1814402c66f0cd9 0xde4404c581100f 0x20360a687669017 0x140a407c3c1093d))) (q (q (w 0x124c1cc481189d2 0x19b433786409027 0x20562c184e30cdb 0x18f240bc1b709c5) (w 0x19f42fa48198b96 0x184c31d85da8beb 0x20761c5881b83ca 0x174a40fc3e70fe9)) (q (w 0x12fc36a45d38b72 0x3f43ff48218f8a 0x1b52412c1b71047 0x42c23c48278672) (w 0x20ae0a681949053 0x6cc34a482d836e 0xac400841b3836e 0xbe416f482f83c2)))) (q (q (q (w 0xee41e084789063 0x6c407781969067 0x20de16282b2906b 0x180241cc2490b39) (w 0x12542ca483b8bea 0x20fe2b68562907b 0x21061bb87f9032d 0x1b72421c51d0b1d)) (q (w 0x190a422c36106be 0x211e30386438c8a 0x212e1bb884989c2 0x13822dac5b50bdd) (w 0x19f431745ef9032 0x62a426c63d0c5f 0x16dc2fd484f86a6 0x17de33d85f690a3))) (q (q (w 0x214431a48538b9a 0x1c5638a801090a3 0x42384c7090021 0x1c1400847198e32) (w 0x204e24788128e0b 0x167242ac84706ed 0x7d40fb84f706b2 0x5ac005816890af)) (q (w 0xe6438d801082d3 0x17ae33e85ea82d7 0x180238dc8070b05 0x16dc2f848598bd6) (w 0x21762e882e310b7 0x173c313c66f0c4d 0x188a430c46710bf 0x218e33586238cfa))))) (q (q (q (q (w 0x462432c5b50b9d 0x1c040084867818e 0x1d3417c87ba8e03 0x132c1cc48698ef2) (w 0x1d3423f875a90d7 0x188c31e486d8ea2 0x21c618b813a90df 0x164a2dbc5b70ba1)) (q (w 0xbe43ea45d1892a 0x17a2439c7510efa 0xa962ec82a50b5a 0x16b63d9871103f1) (w 0x16722f4c60d0715 0x14d4373471189ee 0x14d43bb48758dea 0x7942d985dc90ef))) (q (q (w 0xe2c15f881a8b67 0x177606584b2857f 0x11d240dc56d0b25 0x8d429648798866) (w 0x21ee2b68560846b 0x187243ec4e90a55 0x19ec318461d8cfa 0x163a440c62510ff)) (q (w 0x144c39f48838ada 0x60407448858e7a 0x1b9a0c0c2d108b6 0x1dda443c6f30a72) (w 0x222e39688898a7a 0x1ed2446c6fd0021 0x42447c79b0a72 0x10ac23a470d8e1a)))) (q (q (q (w 0x86c2a74891891e 0xf0c2914893842e 0x1b4a44ac54d0a96 0x225e3b686f3027e) (w 0x226627a84f70b21 0x1d0a44dc05b0a59 0x14b244ec73308fe 0x9bc1bc489f8492)) (q (w 0x1976337865c9143 0x180432cc67d0cb1 0x109c239466f8aae 0x228e10e82988cfb) (w 0x229632d867b0bd9 0x169a1e6c2250799 0xc2ea88a78cee 0x142c2c048a983ca))) (q (q (w 0x22b624485829157 0x153232dc67b0cb5 0xf2402148af84da 0x16a42d380029163) (w 0x16a60b087188b4f 0x22ce17b82f90d71 0x1cb245ac83b0649 0x17f245bc72905f2)) (q (w 0xbf445645b98b72 0x78c27984ea8bfb 0x15341e1841689d7 0xbe41bc48ad8a96) (w 0x22ee2b385569173 0x159c2cd48bd8b3a 0x230617c86e2917f 0x21aa461c2a30ab5)))))) (q (q (q (q (q (w 0x115c2bc486b898e 0x231e42c82e0918b 0x2326409810308e5 0x166a465c5670b3d) (w 0xc8a466c5a105a6 0xa4405548cf8546 0x234e28a854891a3 0x188246ac4590b41)) (q (w 0x235e30686218cee 0x12da46cc2fd0f11 0x11541cc48db8862 0xfb4419847511bb) (w 0x1534110852291bf 0x115425945238a92 0xeec1cc48e18732 0x2396227839891c7))) (q (q (w 0x1832473c4830b05 0x18361c58003114e 0x16820f3c1e70021 0x115c2cd48a78666) (w 0x23ae22684ae91d3 0x23b639482f70d45 0x137a477c3bb0751 0x103427148f190aa)) (q (w 0x23d6218847491e7 0x157a414c8131051 0x23de21684b308b2 0x23e62c782250b25) (w 0x23ee23d83bb08e9 0x1672152c2a503c9 0x206426f48fd8652 0x12ca480c19311ff)))) (q (q (q (w 0x64a481c4b707d2 0x19ec2e6490581e2 0xf0c1dc8506920f 0x242e274855e9213) (w 0x24361708865032d 0x152a38dc71b06e9 0x21bc271490f8526 0x241c318491188ce)) (q (w 0x53425387ff0c63 0x244e40c84e2920f 0x1f42048915832a 0x246609f8192922f) (w 0x246e1cc842707b5 0x2136252884d09bd 0xb8242dc85b0c51 0x24760c9886590ca))) (q (q (w 0x64a489c9130325 0x157a430c0fd10c2 0x2486274891f8ade 0x1afa491c40309c5) (w 0x249e25f89258692 0x1a8a30ac6150715 0xdc0984929826a 0x24b608686a29257)) (q (w 0x18a2497c5390e79 0x14e439846298c8a 0x24ce1d584709263 0x11d22f9c60b0be5) (w 0x24cc49ac471005e 0x24de422872c9267 0x24e627088190329 0x199249dc0fd0325))))) (q (q (q (q (w 0xe2c2b486130c76 0x190431384648ad3 0x141410c85948ccb 0xb9c2b0493d8a36) (w 0x146c101850485cf 0x1846308838a8407 0x140c28280310751 0x250629a8730927f)) (q (w 0x166a4a1c5130b1d 0x53425349458ada 0x184e309838a928f 0x13744a4c66d0afd) (w 0x16842ce84b90ace 0x24c6498873c9297 0x5340a089250e55 0x235e46b838a924b))) (q (q (w 0x6d439682970d0d 0x191431a494d836e 0x1cac1b386dc8c6b 0x254607e82e0929f) (w 0x254e0d881c5126d 0x253e0a08145129d 0xf6a4aac4c70b35 0x255e295852900ba)) (q (w 0x1cb445b83051259 0x25664038374925b 0x12e42cd495b8b0a 0x22dc0e0895a92bb) (w 0x142c2a548b78e5a 0xcac124823a92b7 0x2486490893092bf 0x24841cc83e90b41)))) (q (q (q (w 0x14a402e895f0e76 0x24c443e84e90aca 0x144c2a446fd8dfa 0x24c603e81949243) (w 0x8224afc30b0b25 0x13dc2bc420983ba 0xade0f082b68af3 0xad211dc1df0475)) (q (w 0x78415942b583c2 0x149627a85248567 0x231241bc1e1106d 0x76411548c589ee) (w 0x144627785108457 0x15aa1c2c38507a1 0xe1c21143d189e2 0x10961c384248847))) (q (q (w 0x139a0ffc1d703fd 0x40c44841db83b6 0x15ae2d7800289cf 0xa2d7c5b10005) (w 0x17540f240038b56 0x16c62eb81e48b57 0x7922eac5d903c9 0x183c1c541e58bb6)) (q (w 0x175e30c83b68717 0x14fa1dbc617076d 0x19ec2e3453f8caa 0x175e32b85d68b8f) (w 0x17222e0c6450b81 0x182c2de45c98c8a 0x170e30585c28b7b 0x177a2ecc6770c91))))))) (q (q (q (q (q (q (w 0x19e41c545db8cee 0xe33480028717 0x18422d8c6690b61 0x194c2ea45df8cd2) (w 0x182e31d862c8bab 0x184a2b5c63b0ad5 0x17fc2f3460f8c76 0x16be2ff85ae8bcf)) (q (w 0x420eec1dd0021 0x78c00841eb83d6 0x77e0ef801083c7 0x420f0c1e10021) (w 0x1b6c00841e983d2 0x184638f80108bff 0x42309c7250021 0x1af400846178e46))) (q (q (w 0x18b639380108c33 0x7e2008c6850021 0x340fc40098012 0x3e00781f8801b) (w 0x76e276838903b5 0x245a0fcc0591135 0x17dc19144ed836a 0x3400481e08c77)) (q (w 0x192619c83748c8b 0x652329c60906ed 0x18ec2e646558c62 0x195e0a0893a8c77) (w 0x19a62b084510ac9 0x10ea33bc0cb0875 0x201c2c2467981a2 0x9b4285867b86f2)))) (q (q (q (w 0x2232342c54d0a92 0x1af6006800f0012 0x1b6e14e84190ac5 0x247238fc60906e9) (w 0xc1449447238546 0x1c9639682ef125a 0x2232393c3f708c5 0x12bc25980c700b6)) (q (w 0x109c403c475126a 0x2324085888c9123 0x245e2b9859a9137 0x11d2494c13d0965) (w 0xb4c2bc49618832 0x15fc285854892c7 0x128c4b2c633100a 0x166c4b185a092cf))) (q (q (w 0x25a629a873e92c7 0x14a24a0c9410e7d 0xffc2a4496b87d2 0xd5c11d852a92db) (w 0x168435f855d124e 0x249e25c84bf12ba 0x259e1e783e712cd 0x259a4b7c4e9125d)) (q (w 0x255c29483d7124e 0x1d0c37e841912de 0x249e3a087350e62 0x166c4b3c96b12ad) (w 0x1cc4493856712de 0x1cec35e49278e82 0x25c60e088f08d7b 0x2502212c8d70849))))) (q (q (q (q (w 0x15c435e48d7924e 0x148c2a4859b0a2e 0x14ac1f383e90462 0x249e39d89570a52) (w 0x152c2a48295082d 0x14e439e89738a2e 0x15dc1c983570d7a 0x25744b185a10d7e)) (q (w 0x1cc42a884b9097e 0xfcc26e49758e6e 0x21fc313863f08c6 0x21bc23149778c66) (w 0x128c1f883f709ba 0x25044ba886f92ee 0x1cc439b8733083e 0xd5c4b986bc92eb))) (q (q (w 0x16844b9c5770726 0x14e439e859b12c6 0x12fc35f85350e7e 0x154439887370972) (w 0x25e610a851092ef 0x1af42c282d10e49 0xa5c147850b0b3a 0x15243438567052a)) (q (w 0xffc20489650a9a 0x21fc402863f09ba 0x25ee29a873f0c66 0xdac39582a30e51) (w 0x249436e88fd12fb 0x15542ad85670b3a 0x1374272863d0cb2 0xf3c1f885290a5a)))) (q (q (q (w 0x1af24bfc4a3094a 0x92c3928981921e 0x258c2d0845d0aee 0x260e2a587430b36) (w 0x105c22d82970e49 0x15244c183ed0732 0x15fc2c1850b0a96 0xb824c1c7430e76)) (q (w 0x21140758729125a 0x249436e847506d6 0x260c2b385530b3a 0x191c32085f3100a) (w 0x24b620c87430aa2 0x71423a81090d45 0x253414b86dd0e5a 0xffc204854d0d0e))) (q (q (w 0x1caa4c2c4dd09be 0x14b4114832711fa 0x260c1e785670aa6 0x24b42dc8805094e) (w 0x10644c286470c82 0x14d439f897b12fe 0x1cc439b897512ee 0x21ba2a9c7430aa2)) (q (w 0x154c46b48fd883e 0x1cb22a9c7350e6e 0xccc1a9872506ea 0x25744b185a108ba) (w 0x12fc35f84b90e86 0x82c288858091af 0x181435e8725100a 0x11742bb835306ae)))))) (q (q (q (q (q (w 0x258c45f85a111ae 0x193c29c85350b36 0x135c25f838b0d7e 0x1cbc39c84b9097a) (w 0x15442428487113a 0x42423a438b8e86 0x1344269839889af 0xd4c327c5a10a23)) (q (w 0x6ac0db86bf0e5a 0xb542ce48d78e76 0xddc1bc83330e4a 0xa5c14786bd0e5a) (w 0x1534343826d052a 0x1c9627083ff0812 0x13f42a480a50a95 0xf3c09e85290342))) (q (q (w 0x255a052c4a3094a 0x156427288bf09a6 0x294319865d0ab6 0x71c15186bf0d0e) (w 0x1ca4396872b0382 0x10641b5884506ce 0x1b7408484d708f2 0x1afa052c73511ae)) (q (w 0x1cec0a089250c9e 0x129c1fc8194924b 0x18bc32385d3124a 0x13942ad492d8c7a) (w 0x1cac1e782a30a52 0xdac1b384a30e52 0x24b436e84d70832 0x257631e862f0cb2)))) (q (q (q (w 0x106449284d70db9 0xfc431784a3094e 0x257439284e10c02 0x14d439e873f014a) (w 0x1cd4398838b0a72 0x1d0c24486a3113a 0x14a41e784a2814b 0xe2e37e84e90832)) (q (w 0x1534392c24b0b41 0xf5c1f383e90476 0x255c493852b0a52 0x14d439e873f09d2) (w 0x1d04492c7310a72 0x1cdc2a980a5124f 0x154e22a88e8814b 0xd3445b810d05d9))) (q (q (w 0xbb619982cb058e 0xfc44b2894f094d 0x142c2ce894b0ace 0xbb424d48b78a92) (w 0x142c28b86bd116e 0x15342a484ff048e 0xfb435f85290a5a 0x258c24f84d307d2)) (q (w 0x14e439e85530732 0x1d0c39b873b0aa2 0xa3c35e42ed88fa 0x249a45bc2950937) (w 0x2944a0873105da 0x154c4b142ed8e6a 0x12e449389418aa2 0xdd2052c0a505da))))) (q (q (q (q (w 0x32c21f42ed838a 0xe84493c47908e2 0x259628a8502929f 0xe3c4a749758742) (w 0x11f425080a5129f 0x7cc2bc4977913a 0x5ec0e8859d0532 0x141c26a80a9042e)) (q (w 0x14544b1854b0a92 0x25741c6838f0742 0x12844bb81a309c2 0x1cf444e847d0aa2) (w 0x1d0c24486a30a72 0x50432a84a68153 0x73c0e586bf0dba 0x15243438515014a))) (q (q (w 0x136c1f883f50812 0x1cfc25080a907fe 0x1a8c29c873d0a6a 0x1292054c7430912) (w 0x434104417b8832 0x11dc10b802d09b7 0x25344ae83a11212 0x135c36e854b0a92)) (q (w 0x257223bc5390e7a 0x1b7423b851511ae 0x11de29c873d09ae 0x91c0e581cd0531) (w 0x152429686dd0442 0xfb41f4892d0a9a 0x123c05289630346 0x1cec23b84931026)))) (q (q (q (w 0x25fc20c85510942 0x14d439f863d0c5e 0x253c39e41cd8152 0x67423a44778a72) (w 0x11dc052892d0dba 0x203c469419d8942 0x254c0ce8553093e 0x25fc20c81cd0d46)) (q (w 0x2a42a8863d0c5e 0x14e439e85350e7e 0x152428a80a4833b 0x137426f83ff0346) (w 0x14d439f84a1033a 0x23f439985390e7a 0xe3c4b940a58152 0x1cf44b1859b0b42))) (q (q (w 0x12e425f86bf0a72 0x154429a873f014a 0x2a61d08502814b 0x11e20cec10d08f1) (w 0x13a44ba41cd8742 0xef41dc854888ef 0x249423b873c8cab 0x22744b484a10a72)) (q (w 0x152a407c0a50e82 0x11e2496c54d0786 0x8c056494d8212 0x68c28486870052) (w 0x137426f83a70812 0xfac1f3863f111a 0xe2c294887f07ae 0xe6429c873d09d2)))))))) (q (q (q (q (q (q (q (w 0x1cec37e8429086a 0x8e0528741101e 0x1d040118477125d 0x8e05285350e7e) (w 0x1bf41c6896f12ad 0x21bc20c87410942 0x203c05280230e66 0xe2e27485288047)) (q (w 0x152c10b89091249 0x1af449785170a92 0x1cfc2d0835706aa 0x1afc25c84a10a6a) (w 0x8c0528741097e 0x15bc214855e8047 0x18fe1a98380814b 0x1582407c3a10a0d))) (q (q (w 0x105a437c2a70ae2 0xe4c2a4854b116e 0x15fc2858963071e 0x16842cd856705a6) (w 0xc0c0f2488d8e86 0xddc1bc82b9067a 0xa5c14a872d0d7a 0xcf637d873904da)) (q (w 0x22de0d581c1126d 0xe6428b86551021 0xb4c2b783d30d7a 0x166c43e838b0492) (w 0x1bf2492c73b0b42 0x24de39d8399085a 0xcf24aec4b91249 0x13642a68687051e)))) (q (q (q (w 0x138a19ec3ff0812 0x18e4262833d116e 0x1cbc39c85df0c1e 0x142c125854a867b) (w 0xd411185d70d7a 0x119c0758133026a 0x68c4a986a3073a 0x12ca01ac40309c6)) (q (w 0x138c46b86dd02aa 0xcf426183e30d7e 0x18243118643006a 0x19d433586710ce6) (w 0x115c22e838f08a2 0x166c4b1888d05a6 0x1ccc25c87430b42 0x160a01ac735113a))) (q (q (w 0xd2111c57f12f2 0x1cd429c873d12ba 0x24944b140358046 0x14e439e80350882) (w 0xd625c80230e6a 0xcf62aa84e50a05 0x108a01ac03512d1 0x2f62ab8555017a)) (q (w 0x108e21884770df9 0x2242220c3d30a51 0x13162cd896308ae 0x14d439e873f0846) (w 0x12e401187350a72 0xd2c0064035806a 0x175e218880689b3 0x153434385170935))))) (q (q (q (q (w 0x13741ff84090a92 0x258c2bb86730c86 0x14e439e859b111a 0xd429a85510e7e) (w 0x1cb41a689808c73 0x9b4199824b11e2 0x1e403b85ae8ce3 0xcf403084210132)) (q (w 0xae410a86510b66 0x159c2bc85830446 0x2014338894b0b3a 0x19040df85bd0cb2) (w 0x137434386470c7a 0x152413683ff0826 0x145432a892d0d7e 0x131c43584cf075a))) (q (q (w 0x1ce439d85390e7a 0x1cd43a186fb0e5e 0x14d439f87330046 0xd631c8551006a) (w 0x14541c583d3126d 0x249439e40619022 0x1cfc01a87410a72 0x1de01187350a6a)) (q (w 0x1bf203cc4ab0715 0x18403b80790caa 0x14d439f85390e7a 0x8c39a80350e82) (w 0xbac0168208806b 0x141c2a482171066 0x21ac49683a10a2a 0x14e439e8423098a)))) (q (q (q (w 0x14d439f87350e76 0x136a01ac023006a 0x20a423c8507042e 0x132c1d08515125a) (w 0x18639d84c510d6 0x168419682490475 0x226c23940778966 0x1cec03b886b0caa)) (q (w 0x109c255896280ef 0x14ac1e983d900ee 0x11f403084eb0a52 0xd424486a3113a) (w 0x18601187350e86 0x11c443583a1125d 0x1cec03084310bae 0x8c39a889d08fa))) (q (q (w 0x1412011c969006a 0x137a01ac509077a 0xce44b840618cca 0xe2c1f4895680ef) (w 0xe9c23c407989d2 0x101c2a4873e8133 0x88e32a8470842b 0x1522196c5ef0325)) (q (w 0x88c19ec3c1078e 0x255c2ae859c8447 0x12d4067843c8843 0xe3c1dc89268847) (w 0x11ce0758960887b 0x15244ab851509d5 0x14e4469873c8957 0x4ec05f80e8898b)))))) (q (q (q (q (q (w 0x131439f40bf8272 0x8c39b40e98a6a 0x133426483988047 0x16c42f1822a898b) (w 0x12d440f85948993 0xd6435e8155043a 0x152c2b985750496 0x166c28985a10a92)) (q (w 0x21144b483670e76 0x1cd449780230dba 0xffc136884a89b7 0xce44b48549125a) (w 0x1cb41b381c10e56 0x8c36e88450a32 0x16f628e85488b63 0x175e1ff84070e7e))) (q (q (w 0x133c35f85b1125d 0x1cec26d84b910d6 0x82226dc7350e6e 0xd9c4be40318062) (w 0x141401885028b63 0xe8424884788063 0x165417480308bc7 0x105a174c505127a)) (q (w 0x152c2a4821d0936 0x17be20885488937 0x1236248848d0731 0x262054c5190151) (w 0xeec49f4639822a 0x125c1cc46518a06 0x24a449d44978932 0xfb43fa46658832)))) (q (q (q (w 0x87435e467188aa 0x152c2ba85950496 0x19ce2cd85130b42 0x1682211c423095d) (w 0x19cc4b44743913e 0x194c39647f58046 0x1af4271890f0c8e 0xccc136824b07fe)) (q (w 0x152c2a4857511ae 0x166c289833d0b42 0x1fd44b4865388fa 0x136c39b892f0046) (w 0x1af4146872c8feb 0x24b4136821d06f2 0x15d44b4880785de 0x21ac28c858f0b2a))) (q (q (w 0x3a240fc0230e76 0x24ba425c73b0ce2 0x191c304884b103e 0x175c35f81ab09c2) (w 0x1fd425c886b099e 0x1cdc39a80230e76 0x56425944db89b6 0x1afe1a985a08baf)) (q (w 0x244239ac3470b41 0x16823fac1b101e2 0x211c403481f86ae 0x1a1c39681c709c2) (w 0x126c35e8413051a 0x15d410e83ff07da 0x152c2a484b90b2a 0x1cdc33985131286))))) (q (q (q (q (w 0x165224dc9690046 0x19ce28f854b043a 0x221224dc49b125d 0x8c343c5390a6a) (w 0x15243388652900f 0x8c39d85350e7e 0x1cfa329c8070936 0xde429a826d0a96)) (q (w 0x85239dc6470c12 0x1cec271421587fe 0x125435188ed12a6 0x854011849b08fa) (w 0xe740a7860c842b 0x118c25480bb01fe 0x197c314863508ca 0x139425e84bb0ab6))) (q (q (w 0x1ccc328841f11fa 0x1cb4394872b042a 0x21141b585b106ce 0x1cbc39c86530dba) (w 0x11f43a084db0df6 0x1c9a07fc8070936 0x13942ad865f0c52 0x8543998651083e)) (q (w 0x21141b585b10e5a 0x136c07f86530dba 0x201c24d847d0e82 0x1bf207fc92f0e6e) (w 0x13a41dd865108d6 0x10dc2b2414f9022 0xe764358944842b 0xe6224dc0ef0325)))) (q (q (q (w 0x53c39e44db87da 0x3fc01185390d0e 0x16c603480aa829f 0x53c2b686870b1d) (w 0x1582011c02301fe 0xba207fc55f0cf2 0x23a41cc414f89d2 0x194e106881c85d3)) (q (w 0x15542ad82bd07a1 0x21ac48b83988cf3 0x1bee26284b48d0f 0x1cc237ec86b0b35) (w 0x15141bc40238046 0x37c06945458b0a 0x19b633684de8e4f 0x16ca395c38f09a9))) (q (q (w 0x65a39bc27504f2 0xa4104473981fa 0x53e289814e8053 0xcf439dc5530731) (w 0x1cfe40086468e7b 0x243a400c2c70565 0xfa447248078a2e 0x175e21b85d69097)) (q (w 0x138a442c44d087d 0x18a432f488d9292 0x226e1c989629123 0x227628d83190b29) (w 0x253245bc41f08c9 0x5440d048d79026 0x118e20f846291cb 0xc92474c34b0305))))))) (q (q (q (q (q (q (w 0x15d42c948ed90a2 0x166c338858e91fb 0x2436077890c921f 0x149248bc5710b39) (w 0x1ba492c3c70442 0x514252492987d6 0xb406581dc925f 0xf9422482be926f)) (q (w 0x5c40b78211048a 0xafe0a887008423 0x1d6a4a4c1c10ea1 0x54c15f4305860a) (w 0x51c0a485ae857f 0x1de25f80769297 0xbfe19a82ff06e9 0x1c024a6c4110a99))) (q (q (w 0x254e3a9800f001a 0xf1c29a85490ead 0x98c283495d8782 0x25764ae874a92c3) (w 0x166a4a9c00912a5 0x144c2c484eb12d6 0x1ca24b4c5490e7a 0x1d4c4b4496b84c2)) (q (w 0x1d2c29e896a92d3 0x1cf444d83e90a5a 0x25a63a989690a9a 0x115e22b844d0abd) (w 0x25ae3aa85390e95 0x1d2c12f853d0e51 0x13a4284854d10fa 0x1d2a12fc96912d6)))) (q (q (q (w 0x97c4b4c7570a6a 0x25be1b686de84bf 0x11f425a813d09da 0x13b24b8c53d0e52) (w 0x25c43a7896f029a 0x1a243a9867108fa 0x14d43ab87510822 0x97c1f382350e8a)) (q (w 0x2574174853d0e52 0x1d2c3a9825f0ce2 0x97e2748456846b 0x12ba174c5370e51) (w 0x167a4b8c4b5019e 0xd8436f497386aa 0x6d44bbc74712eb 0x229c1bb4979838e))) (q (q (w 0x71c27186470c12 0x9b414386890e8e 0x152c1ff86710822 0x14f4394847d1242) (w 0x14e43aa85130ea2 0x1d4c3a585350eae 0xffc3fa896e850f 0x10243fa496f8ea2)) (q (w 0xa241b686890dbe 0x1a943a6896f0a9e 0x1d441438497091a 0xe6c23e87530a26) (w 0x1d5c29c8755046a 0x1d2c29e87290a6a 0x1fd61008504850f 0x1cee4ae87530e75))))) (q (q (q (q (w 0x257629a854d0ead 0x13f44b7c2610a55 0x14e43aa895d0a92 0x14d43ab853d0e52) (w 0xf9c1c5896292bb 0x8d44ae87530ce2 0x1d54143873b0726 0x19da11ac74b0a72)) (q (w 0x1d4c4a94287889a 0x1b7c0d887508cef 0x624060818a8e77 0x254e1e383988183) (w 0x2576274825f0ca2 0x19da4bdc24b0a99 0x6524bec30d0626 0x6fc35d497f8282))) (q (q (w 0x260e43584b29303 0xb8a4c2c2a30aad 0x159c1778555114a 0x2252452c58f0b2a) (w 0x105a4c3c1ed04fe 0x22d41bb498987ce 0x78606481e0916b 0x15942af82c90565)) (q (w 0x26361dd83aa9317 0x15924c7c4310ac9 0xb26218855f0592 0x10c416482b30ac9) (w 0x238648188e08593 0x140c284821b0411 0xce40de83769323 0x16a60b185a89327)))) (q (q (q (w 0x265623a88fb11c1 0x15624cbc3c70a0d 0x22643f049998546 0x266e15182de9133) (w 0x26761e383bd08f1 0x11ec23a802b1319 0x11d41d088e0931b 0x133c25a48e188f6)) (q (w 0x14124d0c155133f 0x3540b749a38a26 0xcbc29540d58286 0x26962c988370287) (w 0x50e2b681430ac1 0x20dc0fb89530b21 0x3444d281430566 0x50e2b685610abe))) (q (q (w 0xb1c297832b0565 0xcae2cd859d07d2 0x13d432283470b39 0x23e42c78837058a) (w 0x115c0a1452f8b26 0x157c068832b0a5e 0x1a0a0a1c56d0ac2 0x1a4203fc07f010a)) (q (w 0x1fe03f86e700f6 0x2d2195c0fd08c9 0x6d4346445780d6 0x1b22297c77d0dc6) (w 0x19163b086e7027e 0x1dbc37a813f0da9 0x2d40d9852e906f 0x21437149538346)))))) (q (q (q (q (q (w 0x2430949a58eee 0x1c124d3c7df001a 0x3c3b5800d0012 0x26a625c85a08e0b) (w 0x1bc4004800d0bfd 0x1c224d5c6f1001e 0x1e04004800d001e 0x19b63368582935b)) (q (w 0x14224d7c0350751 0x13a428249b189d2 0x26d6227843a9367 0x4ca46ac8d50af1) (w 0x8b429549b78076 0x102420687a69373 0x1d9c25f86c29377 0x26fe2b6859c937b))) (q (q (w 0x2ac05983ef00e1 0x270e27285089383 0x2716047808b0bfd 0x12d226dc45909b5) (w 0x105a4e3c3d902ba 0x8742a549c98726 0x273620384e09397 0x273e16782c50ac1)) (q (w 0x141428183b91125 0xa544d548938a42 0xfc09949d1851e 0xe024eac1d513a7) (w 0x16824ebc219042e 0x152a26dc59d09b6 0x14f436e49d98a26 0x276e49686e704fe)))) (q (q (q (w 0x1d0a4eec53d0dcd 0x276c20b898907da 0x129c1e7889e93bf 0x514270863d0c5e) (w 0x59a4f0c1c1097e 0x12bc4c189e380b6 0x122437486a109ce 0x152c285888d08fe)) (q (w 0x11442b386f90de2 0x1bac34384c70b36 0x1bb41cc81c113c2 0x1aec37189df0822) (w 0xd5c12583510dc2 0xffc4ed84db068e 0xd0c2ce49db8de2 0x19c42a449df8aea))) (q (q (w 0x147c378867313c3 0x25b64b684e293cb 0x152a4f3c6070c86 0x7044f3837704da) (w 0x168419983490d76 0x27964f2851f08fa 0x1bb44f2835b0dc5 0x277e4ef89ab0ce6)) (q (w 0x10924f2c5750b1d 0xf9406c83b10902 0x5bc27084df0546 0xc8c49780d502e2) (w 0x17d431785c70c86 0xdd430086030c0e 0x1bac35d8339028a 0x167c25c886b0a22))))) (q (q (q (q (w 0x1a8436f86ed038a 0xc3c18883070dc6 0x1b9437882ef0596 0x164c28e85750dde) (w 0x19cc4d5857513ca 0x166a06ac9df0dc2 0x22bc03b43e58b12 0x1aec2ce834d0dc6)) (q (w 0x21ac28886710dd6 0x16244d586ed07ca 0x1b84378851f0a3a 0xf9606a847d13be) (w 0xf9406a86f113c1 0x71c42a84e28ddf 0x1bc426d83330dda 0x1b8c1e083ff08fa))) (q (q (w 0x9b44e882930d06 0x3544d5854b0a92 0xb2c2c840d587ca 0x1bbc06a85750b3e) (w 0x104c1cc40d587ca 0x13a4173814287cb 0x1bbe265859a85cf 0x22be1e383bb1021)) (q (w 0x1bd24efc51b0a09 0x149401849e58a6e 0x21d24f3c1ed045a 0x8ec10085050a2e) (w 0x27a602e84e91356 0xea447080790b41 0x9241168031077a 0x33406489e903da)))) (q (q (q (w 0x1c06882ad055e 0x26aa4f4c4e90de2 0x145c2d0854d0496 0x7b41b4823a93d7) (w 0x15c415989eb0a4a 0xf6c1c983e701fe 0xe941d3893f00f2 0x13a402e89e90bfe)) (q (w 0xe64216891e81ff 0x17fc1d280ff07a6 0x17427486f113d2 0x1c21d40ff865e) (w 0x10d42ff432f8752 0xf4c197443b874e 0x10dc2ff432f8732 0xcbc1c683a512ae))) (q (q (w 0x3fc2b286690876 0x14ac27486f100ba 0x21f207fc38b09d2 0xa9c10189ab1072) (w 0x13a42b681430ac2 0x21bc4d540ff81fe 0x1411b82331322 0x204427485090436)) (q (w 0x81411d420381fe 0x158406882ab0bfe 0x14240f985710abe 0x34610180ff09d2) (w 0x2794101c9db0a99 0x26ac123822d0dba 0x13a4284821b01a2 0x13a429580ff1022))))))))) (q (q (q (q (q (q (q (q (w 0x3fe175847881a3 0x8ce28883570b49 0xa9e23f84830d65 0xa9c35c84810fa9) (w 0x1ebc24486ae854f 0x1e6a153c2a70f76 0x24ca155c6ad0902 0x24ba175c471077a)) (q (w 0x26aa197c4190c6a 0x1bda1d2c293051a 0x22442ad40d181a2 0x126a21dc41f116e) (w 0x179c30d4483834a 0x16961df80428937 0x6cc34181c70dd9 0xa1417487568367))) (q (q (w 0x14dc3ab42e9852e 0xa4c14686768bcf 0x19da334c7290bce 0x19a235cc28b0522) (w 0x38c09d466986be 0x1d3c26786c08dbb 0x1d2a408c14d027e 0x191c2e98195010a)) (q (w 0x1d5c14b8688923f 0x1d2c27089cd0812 0x1ca448f87510972 0x20441b086df06be) (w 0xd8436f835b0e8a 0x6d417486889023 0xd8436f87511022 0xba4466866885d3)))) (q (q (q (w 0x15de2bb839885d3 0x1b72334c3c109b5 0x1c02408c4970622 0xa1a48fc101020a) (w 0x14c494428788da 0xba61ae82e888db 0x14ba184c30912f9 0x41c48f41b38366)) (q (w 0x14be2b78954820f 0x261a074c53d01d1 0xf0421e491f83ea 0x10961c38424887b) (w 0x8ca494c18d12a5 0x7dc408423383ea 0x24400280929023 0x24e1c684aa8123))) (q (q (w 0xe00185bb010d 0x59a043c76b0e09 0x12ca255c005000e 0x102436445bb8972) (w 0xf9c1ed47058d02 0x13cc1ca8956927f 0x255627a854a92a7 0x1b124bec56d0b21)) (q (w 0xd429249878376 0x17411d45258a0a 0x8ea4e6c52b0a52 0x21f41c5805d048e) (w 0x1a54205879e80bb 0x34007862c8817 0x1422316c7e10012 0x22dc3d747e1935e))))) (q (q (q (q (w 0x114423a49af8f7a 0x27a646a859c93b7 0x24006800f03c5 0x3c0ee49eb89e6) (w 0x27b6218855e83bb 0x11d423d83bb11b9 0x27c61d3850693df 0x27ce1e183c10b29)) (q (w 0x16ea4fac65b0aad 0xa8c17045bb8832 0x3c00481de93ef 0x34004870c93f3) (w 0x153a4fdc7a3001e 0x147c4fec5950cd2 0x27f20f8c1f10526 0x15324fec57b1132))) (q (q (w 0x22644fe851d09b6 0x4fc36649fd8af6 0x2806289803093ff 0x24501c1df0a55) (w 0x28164f5800f001a 0x7c42ce84f70aea 0x1af20f8c9fd051a 0x226450246bd86be)) (q (w 0x7c41a683510af6 0x226632e85ce83e3 0xa4c4fec51f0a95 0x5344ff41f183e2) (w 0x184629d861093ff 0x24502c53b0fb1 0x7c418a830f0c22 0x1844502800c8c23)))) (q (q (q (w 0x18460f8830f062a 0x3c27a837f0a95 0x7c418783150c22 0x184400784f70b3a) (w 0x28040f88315061e 0xc544f5830b04a6 0xc3c35e81f1061e 0x1672185c1f1062a)) (q (w 0xa340f8854b0b16 0x1aba0f8c30b06a2 0x1c62185c0fd01de 0xc56006800f0012) (w 0x62c0c3805100dd 0x5140a686ba86ff 0x1a94078874c8b17 0x6c434a430b8616))) (q (q (w 0x3400841ad835a 0xc563e683148c23 0x265235ec00f134d 0xf1c3f749a78862) (w 0xf043f743bd877a 0x3f417143c18772 0x120e09f84828fdf 0xdd2118c2310a55)) (q (w 0x2332502c2f7035e 0x107c4cc4a078972 0xf1405180429333 0x13dc27a858e8147) (w 0x13de1ec8530878b 0x7fa298c4871245 0x740ff4923841a 0xbec17985b2803b)))))) (q (q (q (q (q (w 0xbee2b3880885e7 0x21f2404c4e90f69 0x8044ef4a09845a 0x282e1e9852c93bf) (w 0x662506c1b70f5d 0x2812507c32510a6 0x1abc18582f7118e 0x3e42d34a118e9a)) (q (w 0x2856114826a9427 0xb74190807303f6 0x172c2f585f5032e 0x26cc3da4a178c02) (w 0x88410b87b70a66 0xd5c2d64a198506 0x147c3db4a1b86aa 0x287e28b854a943b))) (q (q (w 0x28862d0892d0a21 0x1edc2998a090f69 0x22aa504c7b31442 0x152c3dd88690ace) (w 0x158a455c9450b36 0x534300862f02f6 0x133c17787ad06f2 0x38c2cf82d70972)) (q (w 0x9b413f85ad0ae2 0x60a0bdca191436 0xf7c212424d849a 0x13a401a44258886) (w 0x21aa01ac7b50402 0xfb42a64a21925a 0x164c24b859b1447 0x1ecc17788690ada)))) (q (q (q (w 0x289e50c8a1a944b 0x159c2b685fd0f75 0x1eb42678a270b3e 0x18142e588050ffe) (w 0xbdc3d783790c02 0x1fe417645fd84da 0xce417b87af0906 0x13a443d852485db)) (q (w 0x5ec3db85330f6a 0x1de43b182631432 0x1fd43da417b8dd2 0x16043db850b0a1a) (w 0x15b42ae87bb1156 0x1eb4259859b0ace 0x1eda286c13d029a 0x86c3da85330a96))) (q (q (w 0x1cc50a421b8402 0x17d42e58195064a 0x143426787ac8a4b 0x18144028525029a) (w 0x86c3bc83750c02 0x14cc3da450d9436 0x28944be87b70a36 0x286c28682ef10d2)) (q (w 0x1574282888e8a1b 0x4f40a687ad0966 0x160410d850b0a4a 0x15b42b887bb0b5a) (w 0x10923fac59f0ace 0x1ffc252894701ea 0x13843d683ad029a 0x12e4267851109be))))) (q (q (q (q (w 0x18bc40286430fea 0x180430286070b96 0x15443d987b106ea 0x126428844259412) (w 0x21a42b685930b3e 0x1ecc286842505de 0x2ca212c7790e9a 0x1a4c0e7850d807e)) (q (w 0x138404b807307fe 0x174c31e8379032a 0x25e31b862f0c12 0x24b43db85330069) (w 0x21a201ac5710b5a 0x11f404b82ef0b26 0x158c20c884d094a 0x14443d6814d006a))) (q (q (w 0x28242d084b9099e 0x1de43d984250666 0x1ba43b1817b0f5e 0x1d342fe86e8806b) (w 0x5ee27c888e812f 0x642b585e103fe 0x149441a82e30292 0x180415085cb0bd6)) (q (w 0x2814508820b0436 0x1c3c3c683331436 0xbdc18582530ec6 0x16843d7874d0d5e) (w 0x1abc374830b012e 0x20fc15340978ec6 0x18f425284df0832 0x1ffc2e685cb10fe)))) (q (q (q (w 0x133c3d687af029a 0xd418580970972 0xd637487790ec6 0x202204bc4bf125d) (w 0x130c0b742a18a66 0x169c2df85e901b6 0x3d407c829f0092 0x24640ca8323064a)) (q (w 0x180c2e585f50b8e 0xdd424384850c02 0x15b43dd88690e36 0x1ec43c6859b0ace) (w 0x1de419c874d0e1e 0x1b2c3d7811b027e 0x109637480350ec6 0x15ac2f2c5e50455))) (q (q (w 0x3d407c80490482 0x24640ca832502e2 0x180c2e585f50b8e 0x1c3c3c683770c02) (w 0x9b409f833904a6 0x12e437487790e9a 0x36c22484de8483 0xa7c2d385bf0f5e)) (q (w 0x5bc07a80f9008e 0x24640ca832302e2 0x172c2fa85c70c86 0xdd430086030c0e) (w 0x158415087b7144a 0xce43a6870f0f1a 0x12e408d813f0ef2 0x16b402f825081b7))))))) (q (q (q (q (q (q (w 0x171c133821b02e2 0xdd430086030a4a 0x15b42b8859910d2 0x4fc3bc833901b6) (w 0x1ba421282410972 0x17e3b180350d96 0x1b2c02f82ed0d5d 0x1de43a68763006a)) (q (w 0x11141e840358dd2 0xa0c46685ac80bf 0x1e6c40f85350f6e 0x9064fe8a1a81b7) (w 0x207c23e889d0b59 0x14cc2a387b5102e 0x192c0bd81da84cf 0x65c2ad80f90ad6))) (q (q (w 0x9ac25980730832 0x5340a482290f5a 0x1494190813d028e 0x1e342e585f50cb2) (w 0x5ee3dc82a30e1e 0x21a42c882671439 0x18f41ba837705de 0x286c10d817b0c02)) (q (w 0x1de43a689730b3e 0x106425987ac82f7 0xc8c2ac813d029a 0x168210dc5f50cb2) (w 0x15d413387b70482 0x18f41ba837710d2 0x5ec2b3821b0c02 0x1d343dc82a30ef2)))) (q (q (q (w 0x229c0bdc7af0ec6 0x86e01a86e901b6 0xd64120c2490a55 0x15d42ab84e50b42) (w 0xdd4434859b0ace 0x17d430085f90cba 0x1d343dc82a30646 0x1de43658339027e)) (q (w 0x1ba410d82678ec6 0x36c365421b806a 0x18042fa8323027e 0x1ba43bc826d06ee) (w 0x175c1aa82b281b7 0xc8c0a687ad0b42 0x21a41ba86010bea 0x251414e87790ec6))) (q (q (w 0x2514434417b82f6 0xc8c2fa860106ea 0x5ec3658267027e 0x1ba43bc876301b6) (w 0x36e453821b053a 0xa7415180350f71 0xdca01ac74d0ec6 0x1ba4185826d118e)) (q (w 0x5ee3a686af05ee 0xc2c17b8a171409 0x1ba40bd86af0e9a 0xd406d8779114e) (w 0xf7c30640db8ec6 0x3e4025817b8886 0x129426f84e101ea 0x190c3ff882b128e))))) (q (q (q (q (w 0xc8c2fd85b70c6a 0x1eb41d687af029a 0x1ec43c684cf0a22 0x12e4374870f0f66) (w 0x18042fa83228437 0x11c2d34267827e 0x24640ca80f501f2 0x5c412285ab027e)) (q (w 0xc8c2fd85c90b6e 0xddc1ba82f505e2 0x1d3438787b10f1a 0x99c09f84b90ef2) (w 0x1ba43a6821b0d96 0x3e4024817a808f 0x129426f84e101ea 0x64c0ca8327128e))) (q (q (w 0x172c2fa862f0c86 0x5c60a686010c0e 0x12c1938851128d 0x3d407c85a70092) (w 0x1260a68193032a 0x129426f841d0915 0x17342e5887f0c7a 0x182c40d87b90092)) (q (w 0xbd424c85ab03ca 0x1e34177886905f2 0x46c3a6870f0f62 0x5ee3bc814d075a) (w 0x1edc0e784130a19 0x16ac13b82790d26 0x1e340ca804900e6 0x9b40a6870f0f62)))) (q (q (q (w 0xf7c30785e48093 0x137c270804d0886 0x18f41938947094a 0x17342e585f710fe) (w 0x5c40bd83790092 0x1eb41d687af029a 0xcd436584cf0a22 0x1e3402383370672)) (q (w 0x1d3438787b30f62 0x12e4374877904a6 0xcdc2218652808f 0xf7c25282dd09be) (w 0x18f450282ff06f2 0x5c4196887f0b6a 0x241c2e685cf0b96 0xeb43d7814d0ffe))) (q (q (w 0x1e3426785110f5a 0x12e438787b30f62 0x18ec241404985ee 0x1243658339027e) (w 0x36c02386af0616 0x1de43a68763006a 0x1de43748a0d0dd2 0x11e2b6859e806b)) (q (w 0x233a01ac36d0069 0x36e30080498bea 0x233a01ac35f0069 0x26120b8c6470b72) (w 0x3d4509417b8ace 0x91624384dc8437 0x1ccc133c53d0f35 0x156a01ac035053f)))))) (q (q (q (q (q (w 0x199c0ed855700be 0x16ac2d985d900bf 0x50e27481428543 0x17a16ec90911a5) (w 0x13a43f0405f8c9a 0xbfe123852c85db 0x1534185c41107c9 0xeb6165859c86e7)) (q (w 0x110434343d1859e 0xd41b4873287cb 0x110e274886e884b 0x1092222c41311a5) (w 0x104c2a7426784ce 0x111432744258a2a 0x120e042882a8893 0x1b0210ac2af0429))) (q (q (w 0xe1c234448b85f2 0x9dc1bc43838706 0x24ea286c2f50933 0x2762292c0fd10ca) (w 0x14f43cf45598496 0xf2e1e580428b33 0x26ec34884070d31 0x14f429d87a48b5b)) (q (w 0x16fe0a089008b67 0x12722e4c51b0a0d 0x164c2c88455078e 0x22cc18286a4878f) (w 0x22cc46c86a8860b 0x175e00689f8893b 0xc462ba83110b25 0x179632b84bf11fd)))) (q (q (q (w 0x16fa2fec39b08c5 0x217c39c45bf897e 0x182e3ef86bc8c07 0x183e29e85370f4d) (w 0x14b2290c5210a9d 0xa5450f463b87b2 0x183c4fd87a50c97 0x1852327c53d0a76)) (q (w 0xc9a260c4c30982 0xdda261c2e504b2 0x17dc300832504aa 0x1bca12ac5cd0b96) (w 0x514364465381a2 0x13fc2a546578f3a 0x13c4277857e8ccf 0x15fe289859489df))) (q (q (w 0x1a4e3d680fd0e9d 0x2aa357c0690311 0x3c30846bd807a 0x1c0b646118012) (w 0x13a43fb470f800a 0x1d3619982508e67 0x1aba3cdc06b0309 0xd540c346af86ae)) (q (w 0x56438647a581c6 0x145c2a747ad82ba 0x1ec603180ac8f5f 0x1a023d9c03d0261) (w 0x9123dac1c1038e 0x116c09942458806 0xf0c26d440388aa 0x6121e1c54b0a9a))))) (q (q (q (q (w 0x122c36c47bb8ce2 0x1d2c17c87aa8917 0x2400786188fc3 0x3c30b47f5801a) (w 0x1b223fbc00d0012 0x107c2ad48098382 0x1e5c40e484d8546 0x94240ec7210fb6)) (q (w 0xc644f5425180d2 0x21960d586c490a3 0x175a2fec47d0bf9 0x21be1108869848e) (w 0x27aa43dc35113d1 0x1a02447c351069a 0x1a0a340c1ab036a 0x1b82340c6811302))) (q (q (w 0x2462453c761010a 0x69c36748ab8356 0x17dc2da84c29167 0x1792261c5cd0b9e) (w 0x7143c245e58356 0x6c435448c78d6a 0x71435048d9836e 0x2438a48ff836e)) (q (w 0x1a7a38ac00f001a 0x1aea480c1b10356 0x6ee48086a10376 0x1eaa3fbc7dd0fed) (w 0x1c52480c6ad0912 0xc1c47e47158f82 0x184634b8610860f 0x1a5e14582970fed)))) (q (q (q (w 0x70e0da81c30d41 0x70c34181b10cfd 0x74c14583808387 0x19fe1a5860a83a7) (w 0x1ffa341c1f310f5 0x74a3e0c8b710be 0xe4c24f41d3869e 0x13661a784d8893f)) (q (w 0x776006800903b9 0x214453814d0f39 0x167243dc1970326 0x26f43b248a786a2) (w 0x23144ed8578920f 0x74426c838092fb 0x1fd636887f49303 0x261635a84810f6d))) (q (q (w 0x26ee35384810ec5 0x1a5a00fc01f0145 0x7c434140a38522 0x1a5e4aa88948d07) (w 0xdca44ac1f313d1 0x16fa1b9c28f03ea 0xe3c4e445bf8356 0x167c44d85769393)) (q (w 0xe020fbc1f710d6 0x5143e145778696 0x11fc3b349db8da6 0x14e43d347638ec6) (w 0x1e7a3f1c7f30fc6 0x1bb23f9c7cf0a72 0x1a0634086951166 0x24ba459c1a50d9d)))))))) (q (q (q (q (q (q (q (w 0x17d431783230db6 0x27f621884ae93f3 0x1f42504c13f0645 0x28463f587b708fe) (w 0x1baa509c7630ee5 0x23ca50ac58b13fe 0xa441c048f3836a 0x21e60888878942f)) (q (w 0x286646c88ff0dc5 0x286e3ae81c50d4d 0x12d420c84b900c1 0x73c0984061896e) (w 0xd5400744b781ba 0xfc28886af030e 0x99a50ec0dd007a 0x289623e847f08ea))) (q (q (w 0x32432c8650dc5 0x8dc27b4a27807a 0x28a6214856289ef 0x1512515c1cf0305) (w 0x191c3208609100a 0x151c2a1867a8a8b 0x1aea2a2c54509c6 0x151e43281c1036e)) (q (w 0x19ee3bb81b70dcd 0x1bca432c4cf0965 0x4c2379c783036e 0x17fa458c1351162) (w 0x2b2516c709036e 0x133c36c4a2f807e 0xc0e18184989463 0x273429582491129)))) (q (q (q (w 0x280e0f18a028933 0x2732519c3690045 0x1d8251ac52b0492 0x8a51bc76d0a72) (w 0x33c2b24a3986da 0x6dc4d640cd819a 0x28f60e086189477 0x1ed436281bf0d19)) (q (w 0x1bc40db8780837f 0x1ed62b78a288d1b 0xabe15784350ac9 0x141a27ac4f50a91) (w 0x11c207fc3a101fe 0x12743a34a298772 0xac0138478893b 0x28fe0a684a48057))) (q (q (w 0x1bb2520c7ff0c62 0x6b60e186b3035a 0x1dea0e1c67b0f3d 0x71c348467b836e) (w 0x1baa521c79f0eee 0x3bc3fd467b8cf6 0x13cc4ab47fb940a 0x291633d87bc940b)) (q (w 0x1ddc523c5390f05 0x1e7429c87c29493 0x5344768a3e9497 0x293e1af8022949b) (w 0x288a528c3ed0a45 0xaca511c3e905fe 0x157c2b0830f086a 0x1f8a2b0c95f0b26))))) (q (q (q (q (w 0x120c376495f8a46 0xe8c41444838f7a 0x1b3c0d486ec94a7 0x159252ac5470efa) (w 0x295e23a898b0192 0x4ca42ec85d0325 0x1f4252cc0dd0206 0xe343954a5b8a6a)) (q (w 0xe541f6895e8e57 0x24cc227839589aa 0x28e24afc0790e56 0x14e43ec4a5d8b66) (w 0xd544f547d98f46 0x247c141842112ae 0x1f8c0118223125a 0xc042d54a5f8b66))) (q (q (w 0x297e52f85108603 0x257c03c84d30fb2 0x294422784d48fb3 0x1e43f1495f9266) (w 0x22e0458a2c94c3 0xd62173c56d05cd 0x167442582cb113e 0xf142b6831f0e56)) (q (w 0x14743f1484b9036 0xb9c175884b0a22 0x15b42c783c51036 0xd341c042e78fb2) (w 0x1cac4a9895e85d7 0xd7c011860f00f2 0x88c1cc43c585ce 0xd4c3078a050842)))) (q (q (q (w 0x8c1e284d309a2 0xc8a1e2c2e706be 0x229c4f544218b16 0x206c47c8561061e) (w 0xc7c17383c50ada 0xc3e404877685cf 0xf16395807914a1 0x115418f885709aa)) (q (w 0x281439e456185ce 0xb9c2b084d30fb3 0x202641387848ac3 0x1e7a2b0c56114c1) (w 0x1f8a413c7d10a6a 0x14d43e2484b915e 0x14d436a48578f3a 0x1e43958394914f))) (q (q (w 0x14421cac2e708aa 0xd4c3ec87111096 0x1584173839509a6 0xc3c20388c6872b) (w 0x129226ec4df09ba 0x16e42c584210db6 0x158631e862f0c8e 0x17ea3ecc14513f1)) (q (w 0xb1c1928563065e 0x14b444f83150452 0xccc2b685490a3e 0x143c1db432f828a) (w 0x47430a8405073e 0x1f441bb83750e6e 0x5bc06b80d9065e 0x6e44fc86010b8a)))))) (q (q (q (q (q (w 0x1b3c3e7877d028a 0x1e4438b879f0d66 0x12542b6847d0f96 0x23b449740d78666) (w 0x68c47886c5028a 0x8ec04480590342 0x293406a82610532 0xb1c2b18419050e)) (q (w 0x227c13689eb0452 0x153428f85290a5a 0x15b423e831f0a92 0x27e436440598666) (w 0x71447840d98cae 0x1a7c36286d504e2 0x15841b680230fb2 0x35c02c84dd0c7a))) (q (q (w 0xccc24a856d08fa 0x108436d8a3e80b3 0x120c2e685f710fe 0x8c1b086ed034a) (w 0x1acc1af86cf0f3e 0x1f6445340d78ada 0x6ec26f40d981b2 0x35c06c863d06c2)) (q (w 0x15b423e805903e2 0xfa45258333092a 0x13542ce83dd07da 0x15b422a84b900f2) (w 0x144202cc2e7072a 0x124402c84d3140a 0x21a02cc2e7072a 0x172206bc28f052a)))) (q (q (q (w 0x81428440d98402 0x1154499411d874e 0x14d43b7416f889e 0x1d843b583c5034b) (w 0x5bc26a423b80b2 0x5be39580790476 0x14443b084770349 0x297a0d2c0590ed6)) (q (w 0x5bc0d284d30ed6 0x49c0c1416f80b2 0x8ee29e8022834b 0x50c51b427186be) (w 0x1d5a0b7c05902de 0x16cc01142878a6a 0x1e603c816f06ca 0x1f420b7c30f0f3d))) (q (q (w 0x1be2173c6d50382 0x1b7a187c7d5036e 0x1d82197c751036e 0x8c02c83958a7a) (w 0x1e41b1807906d2 0xfe41f8893880b3 0x6541fa84e080f3 0x18dc31785d30c7a)) (q (w 0x9aa03cc079094e 0xb8c136807303f6 0x174c2f98379032e 0x217c234439f8c12) (w 0x173443f84a4876f 0xfc623984a8878b 0xc6a202c5731285 0xd843c3431b859e))))) (q (q (q (q (w 0x264c3fc81948843 0x12f42704473827e 0x4fc0ca44018802 0x1296144869a8907) (w 0x112e22580b90c19 0x3b409080b90325 0x1d0429e87a88173 0x1bdc26ec36d01db)) (q (w 0xc2c056450f836e 0x172629b87e88b8b 0x171609280e50b89 0x1344288830b145d) (w 0x5e4468860a8c1b 0x1d0232bc34f0696 0x143c210469f8a6e 0x1b6e1af87868843))) (q (q (w 0x2ac0e982910c15 0x496092812701c6 0x17263c382970b91 0x2ac01e81291301) (w 0x15436d87410b92 0x1adc3c387df00c6 0xc3430541298d36 0xa2c148813b0b93)) (q (w 0x2b4055818b0ce2 0x1f9236dc7df024a 0x4ec49285070a66 0x1fa4305830d1022) (w 0x1ac03482970522 0x172238bc6d702e6 0x1c5c1c085c98626 0xbc32b86db00d2)))) (q (q (q (w 0x184c013802d0042 0x1adc3c380c70252 0x18fa010c6d70d36 0x195e03481298b92) (w 0x1fa436dc5350f51 0x1b5c32b82970e2f 0x182c14886bc8caf 0x4940c1834f0696)) (q (w 0x23a2092c6d70cae 0x274148860b01c6 0x6940e941298252 0x4940948069069e) (w 0x1adc34d86d70042 0x1bdc0d881b50356 0x143c3c381a30842 0x2d418587168043))) (q (q (w 0x6240c1845b0256 0xa2c034834f03a6 0xa4431f41258fbe 0x4942e480e30c16) (w 0x60c01e867e8253 0x4942e481290262 0x5f450b860a8253 0x182a0bec5c901c6)) (q (w 0x4c401e80a70aee 0x4942e4812902fa 0x6d40d5869b0dae 0x1e1c0d183610dee) (w 0x4c2092c0210a1e 0x5e40b98381014e 0x184c047869e8253 0x4ac06e80ab00aa))))))) (q (q (q (q (q (q (w 0x19c405a417d8fd2 0xfc28841a58266 0x1f7c0c581a50843 0x5f418580b48aef) (w 0x74c2bb812b01ca 0x1f7c1458069069e 0x5d43d9860a82fb 0x62a0bac5c90696)) (q (w 0x182c07181310842 0x4a40ba83810522 0x1a6c36b817d0b92 0x68c3ef81b50356) (w 0x494010850f0f0e 0x4961b086f68043 0x8628787870042 0x8435b81b10249))) (q (q (w 0x863e9850f0f0e 0x49603181530309 0x1dea094c6650655 0x43c3844175916e) (w 0xedc0cc417d8226 0xa8c09f8524876f 0x164c165859e8843 0x2244234450f8aea)) (q (w 0x35606a86f88aef 0xf6a2e4c6310951 0xa8c3b7460b87d2 0xa8c0a685248c27) (w 0x195e42f84648c63 0x199635480f30e8d 0x128a182c3050939 0x27d4312449d8972)))) (q (q (q (w 0x19fe15182e48c4b 0xf6a34dc3650045 0x26a4270469f8016 0x1cc445086070c86) (w 0x1a443cf8a4304fe 0xdcc2ac89d907fe 0x10143bb89fb1242 0xbbc4a185750ce6)) (q (w 0x10bc22f43738afe 0x1b3a22fc2d103d6 0x1af63be87670c92 0x165a36bc71109b5) (w 0x255a38bc51f1396 0x21aa39bc52907ce 0x1d062c7859b0a3a 0x1dae2d989b90e61))) (q (q (w 0x14ac51182490b41 0xffc2b084e08f67 0x25ec0b7836d0ec2 0x8cc3ce879f068e) (w 0x1d0419984b913d6 0x26fc4a283d10a3a 0x19cc40d88830ada 0x16cc39887a309d6)) (q (w 0x14742cb423386e6 0x182c4fd83e507a2 0x14a43d1859b0e2e 0x147c141854a8ac3) (w 0x8dc2b0857513f6 0x1cc4119876b0a56 0x1382119c3730b66 0x6bc3fd43738972))))) (q (q (q (q (w 0x15863f087768a3f 0xf841c2849b0455 0x28fc254823f009a 0x16e431a83270646) (w 0x5342ad86610cbe 0x8ae27487e2809b 0x8fe04780370165 0x283413383670dd1)) (q (w 0xd6c1ae803487c3 0xc721f0c3e10ef2 0x4ca24dc58d059e 0x27c3dd4597804e) (w 0x1ac20880b48c17 0x1ba606e81848823 0x163a01ac3650069 0xc6c2ca471789fa))) (q (q (w 0x125c1e3431b8b1e 0x103427043c79036 0x9b4285880a881b 0xd601a829e8e63) (w 0xa7e2a687310a91 0x16844f486710ce5 0x13ac28b854903de 0x27dc2be89988ce7)) (q (w 0x18dc2f980fd0656 0x107c319865d0c4e 0x15f6144854c8657 0x5412182c11151) (w 0xde405c81210426 0xc0200ac1970246 0xddc1ba827304ee 0x84e1998a0e8173)))) (q (q (q (w 0x90e25789e30965 0xdd2160c1a90c91 0x6dc3e84015802a 0x44408a86168603) (w 0x119c34986ea8223 0xbe43ae411588c6 0x5343b744638ee6 0x23643be47318f8a)) (q (w 0x1dae2a888948e83 0x27da34bc1ed0d2d 0x8ca3ddc46710b6 0x5341f847cb8e7a) (w 0x14dc01143f18ffe 0x119a3f0c35f0fa7 0x9042d047e587f6 0x79619a81e48483))) (q (q (w 0x1adc3f684970afd 0x1f7c17782f705f2 0x1fb417d859a8d6f 0x27641ed84c706ea) (w 0x15c1cc83330d6e 0x142c1f384db09d6 0x152c2a6852b0a5a 0x1f7c1328269125a)) (q (w 0x9961b487590042 0x4f42a589310949 0x11442c089830a16 0x1f7c435859b0ace) (w 0x172c26e86f70042 0xbee30288050c02 0x1f1c41183f10f71 0x1adc20287ed05f6)))))) (q (q (q (q (q (w 0x1bdc01083930aa6 0x13ac1b4875909ba 0x172c29683cf0a56 0x258a17dc6010c5e) (w 0xe641f383e91242 0x13ac29687df05f6 0x14544b042fb8a56 0xde21edc655125a)) (q (w 0x152413683e70d6e 0x22e21f8c0210a96 0x144c13587ed04da 0xf6c17d83f109fe) (w 0x84295852d09d6 0x1cda17dc3690eb2 0x1f7c4ec84eb07ca 0x1f1a1edc54d125a))) (q (q (w 0x16040a685670dfa 0x18142fa8805064a 0x1fb417c83750c02 0x142c26d833307b6) (w 0x984496854b0a9a 0x843ef82fb0452 0x1d643d484dd0dee 0x8ec3f4826506d2)) (q (w 0x863b886db0f52 0x843c382710f51 0x13e02780708043 0x274a132c0c70bb9) (w 0x8842a442fb839e 0xe3452943db8a9a 0xbdc0d7890c87cb 0x4d41e488dc87e3)))) (q (q (q (w 0xc2c04843c98262 0x10160ab81828123 0x16442b988e30b29 0x13760ea80b4894b) (w 0x155a2a9c6710a99 0x6bc3a045dd8cba 0x286435986ed035f 0x5d60ba87788d6f)) (q (w 0x1f4236dc3e70a59 0x114421f46f7930a 0x1d0634687cc8dfb 0x102e2d6840b0fa1) (w 0x119a2d6c5370fa1 0x1aa23acc48101e6 0x18041ba878911ce 0x1dc62e785cb100a))) (q (q (w 0x137a3bcc4cb1135 0x11fc271478788fe 0xe3c21389828f53 0x1f1e4328a548f73) (w 0xa4614883130701 0x6ba119c1f10465 0x75414841af8236 0x4960e4812483ab)) (q (w 0x1ee2148c9550aa5 0x13d42914397872e 0x148e0c6887a89eb 0x11ca0ecc1d90991) (w 0x7c43e544738352 0xb4e169845e8993 0x105208ac4610229 0x13cc3394415871e))))) (w 0x11860e785c488bf 0x2a9c1cf0c19 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1582191371073917348503010435743750),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(14,10847144907794660253719),(15,114910240563337),(16,16241868914),(17,1425454),(20,819750800968704143),(21,118761685377159),(24,8560329705972183711912),(26,14362787926),(35,136905506914492),(36,15237528551830545948698),(38,2332719768173730046861926101008415),(39,918828892453724301),(44,133605495619799),(46,1094501715527737518),(47,123324084731801904936812594),(48,542278793642921171429886263318),(59,29319808829428677921341469),(60,29319845736435318991872026),(63,86871082655759),(67,837768498281513018),(69,3894655970672827581642032573849633),(72,72846193301957050977468559),(73,1090003615606243529),(75,12765583798204147130397),(76,1040450275608019079),(81,869293696008462448),(82,133605831139541),(84,1121523315976626377),(92,7870367244415686452791706793541649),(94,916177787583101432530488442964),(95,534854176828936409132123234440),(96,8117414157133615882380),(102,133605830647955),(104,127004197142558),(106,1085462078800461854),(107,8892168412026620747834),(108,1121523314097250473),(109,11843327642267988451354),(116,114362699595855),(118,16241770610),(127,8560329700476840386743),(131,716156463526002742),(136,8855405529915917942896),(138,846816880043695580120248672326),(142,1040455773166362759),(146,8117283551094550700171),(148,6937292252650342671580691286982687),(161,136905507004598),(167,9187573055923462799534),(180,981886983952629915),(181,7822338331537795268742),(183,105563585888289),(184,13023919262985399754778),(186,846816881224440323224990384150),(189,13651694059682269716535),(190,7932964730244871307328),(192,121508719665298),(206,972895730301067417),(210,37887480728195765903539943364824760456),(214,86871620321313),(215,105555331112985),(217,105563720646689),(221,711654513232846881),(223,864776900026572833),(225,105563720106017),(230,1040450275608436886),(233,869295894763380881),(234,869298093518168209),(236,30225064158939170161885194),(237,23757373539),(238,1026919682631073959),(239,94018043199622),(240,98416425255046),(241,124804368777350),(242,1000285777286429109445917474850),(243,92918531571846),(244,95117554827398),(245,99515601338502),(248,16712081601),(251,9150675052079707816117),(252,1269899),(255,10847144907794660253702),(257,1085464278830661662),(260,819750800968704134),(264,212523165492200682788326650029407069528578917757329434),(265,57123921881760154756759566),(266,1094498968963309715),(269,117570471175457090184601610),(273,132505581273289),(277,16309420259),(280,15168135341),(281,136905372663886),(282,14564114486),(285,1425487),(287,62870636662092568835793031),(288,15168405677),(289,66499000698567076326113426),(290,12987052816778924777545),(294,56826044448500371395133588),(296,6936768500368374210705),(298,86742825904327641916506138),(303,133606166700245),(306,120960977133715),(307,14362820694),(312,1581135),(323,131953609793590),(328,132505983983792),(335,72845455022315401898295328),(336,61479228978961837655872615892151238690),(338,2312442300355490579888528234397714),(339,136353804386393),(341,963853889651286094),(343,1094498968694874259),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(351,6715331001493094449206),(352,11806208973589243486237),(356,73450582456316567458594962),(361,544759813944144032382082695302),(366,132506654941350),(371,1080949679992610849),(372,12953460790),(373,869295895300407456),(374,1094501717406695558),(377,123617129618052973334986786),(381,65289410557456870878118033),(383,13557440685),(384,1080925487582421023),(385,11806461178465904492561),(386,1116998272919207993),(387,136903694672053),(388,869296444452053046),(389,1085492868750647441),(391,1116979577060073505),(392,136903694655641),(394,98967590600800),(397,75264192533143952200892568),(405,859166961513258265664530341919),(406,29319845686869884500394006),(407,819741997962543137),(414,16175014089),(441,1585388571379499040),(447,544755279439118145865691332752),(449,188022327369750),(450,1486230763086635018),(453,16309346506),(458,12482723887),(459,120410953392282),(462,1121529913180643528),(463,8782716688776668839248514517295126),(466,8892199937224012447774),(470,16376078517),(475,26297162157915291007500302),(478,1094502817254269129),(480,1094495120404390089),(481,132506453508272),(482,1292583676697788442),(483,616567893005260431327701336248),(484,564567458592767445992035500180),(485,1049431081818857606),(486,65289669010057027776749704),(488,1515701),(493,16174940329),(496,14362001441),(498,1026938926030594183),(504,2398324455051618361358),(512,12986944727088460570656),(513,8154420235271450837128),(514,56826413324833400558870668),(517,16107307089),(518,12987016787981905428497),(520,72845344589573134576918664),(522,131955691233484),(528,284752505349182113926925770781),(529,8929215044004330766538),(530,1085494517279621265),(541,34760233285634986286137366),(542,1089990971021205705),(544,15168397517),(545,133606166421685),(546,132506654941329),(548,8892371100398869782673),(549,16617236399593237087901235419493253126),(555,62871706577752443885592712),(559,1090003616210059433),(560,4888625262593950509262858871750796),(561,9150449853946866901047),(566,111611974123661),(569,19647221500728248306376718),(571,1094507216106086601),(577,10551803340134145040398),(581,9150404801458388541468),(582,1121521666105204940),(587,1121521666105114777),(588,1117025763662971054),(589,9039881982802352586920),(590,1558366973212639306),(591,1117012018358452376),(594,9187523509178924064952),(597,837756402579759239),(603,55616380669045303061651592),(608,123314123386407213708361757),(609,86742604520875811462660118),(610,1026942225773822109),(612,1121528813668892750),(619,972895731106177177),(620,8412584596254762442891),(621,125358352957628),(622,62871263855890825760309384),(627,118211795427475),(629,16242229475),(630,3579064710499651502097),(631,206716307021912),(634,1117025214175772872),(635,124259512213643),(646,11806208971389213605905),(647,136903963377845),(648,125359158263965),(655,2398346975798534291481),(656,1085481872895901865),(657,86446239720557494717898774),(658,26296202859679909463449626),(663,16309248213),(664,12987052816778052313120),(671,1819515828954578990),(674,36574175444400737622622240),(675,864778000343506977),(681,596756015861439356207826583692),(684,1121528813870096557),(688,1116998272918601785),(692,289712427268365160154757873716),(693,14942159955973048975366),(699,1670883296013762582),(700,1117027414004367540),(702,132505111224465),(703,1121528813870317752),(709,711654509138894875),(715,65287897906425678936473735),(716,786479),(722,896308694488260742),(723,14351864145614343323654),(724,986375739971518560),(725,14315123789751604543522),(726,16106913839),(727,15089733908562725388294),(728,53199119357155448965939336),(729,1884207),(730,3449143),(731,3514655),(732,3547451),(733,120406858768467),(734,136905372598473),(735,3579078226246335963158),(736,3514649),(737,3547417),(739,3416349),(740,1292583126337929242),(741,3383583),(744,1121530462063755417),(745,3547423),(746,14794739135668052885538),(747,1026919682631098536),(748,3187043),(749,3186983),(750,1896079222515712050),(751,14647165200672710262850),(753,1121523315238314134),(754,29319808829440772280672285),(755,131953609588783),(756,14315123807345938333762),(757,3383607),(759,132506722082961),(761,3547447),(762,3383611),(763,3416379),(766,12618550336945597931607),(767,711649014735487006),(769,12654858277971051143182),(772,3547457),(773,4624926718781908451817054773846159),(775,1966127),(776,810742502202146832),(777,8855274888140710928435),(778,15052993570294320398402),(779,1080944184179867760),(780,702641815480746012),(782,3383631),(784,3187027),(785,3383639),(786,1544798451580813362),(787,3449175),(788,3514711),(790,1116991675178483832),(791,3383643),(792,284753715308032908034016804895),(794,3514715),(796,1040450275608289415),(797,14698233995),(799,869295894964732061),(801,3514721),(802,837756402579128347),(804,11806208973589243494429),(805,132506654679185),(807,98967590412335),(808,1044962122311344342),(809,86869069840414),(810,16174883015),(811,1292581477406097430),(812,3383667),(813,3416435),(814,3449203),(818,7084369463005371957271),(819,1085494519024451751),(820,125358889902268),(822,36574286124867380446691360),(823,1445719259778662450),(824,125359158403281),(827,819754099772031030),(828,112443752355270242096283730),(829,8043645194133748531233),(830,8080646800016091431062),(831,11437499272096353927190),(832,86871888756769),(833,133057081778349),(834,72845455022300008735506464),(835,1121521666239332552),(838,1031429878388105249),(841,8043744286519219970071),(843,1117025214175510701),(845,1531950),(847,119860459298963),(855,8117346603139205382289),(859,105563720712225),(860,7121262966551994310710),(862,96721149956649937485103136),(863,14765531293),(875,14027391164),(877,14027432106),(878,65288783476248604570755208),(884,66496823744058005826723980),(887,16376357069),(889,8486367051903113371681),(891,1080981568514555993),(893,8412701696994047139994),(894,1103514964244193426),(896,819735405792378934),(898,702640713217220636),(900,864771402066083904),(902,80273610948686),(903,981886983952621703),(904,1876156),(906,981883686357368922),(907,9187577554025263595719),(908,80273610948704),(909,36574286084320138514333728),(911,1950094376806318112),(913,284744042757759830836367278102),(914,14765400237),(915,64383048328715367900954771),(917,121510666248348),(920,8855419042361449373723),(921,133606770761902),(922,14765482157),(923,15168389329),(924,10551929453568162258958),(925,819741997224173593),(926,132506453745868),(927,1589806406348177440),(928,125906967576609),(929,14765605037),(934,792728653582663741),(940,12618009843414642122777),(945,963872582959571002),(949,136352059727987),(952,5821665632541562634455208732065824),(956,136355683983565),(963,12987052816778924843040),(973,66498483964537087903039633),(978,8117382631936224346265),(980,12987052816778589241376),(982,986374640459890766),(983,1085494517749383337),(984,62870046285209169762017416),(985,132506319429805),(986,133605092925618),(989,284752808613717738307371589654),(992,284753715345052498618726211606),(995,8080619765770252140577),(1001,1425521),(1004,1022612225890252600466699935773),(1008,1581169),(1009,1966310),(1010,12617969311018599497743),(1015,11437373169657520111647),(1016,16644964472),(1017,1884256),(1018,810742502202245148),(1019,1080962878159519856),(1022,1117024659184681049),(1023,10551947470165694996502),(1024,851282596369686674),(1025,1292568830941724704),(1026,3449209),(1027,132506654875817),(1028,8855301932278463569979),(1030,837722313356206107),(1031,1044962121573015718),(1033,1026940026482163865),(1034,36574286124865180886564896),(1035,12986944725439260139551),(1036,2892063),(1037,136905506881720),(1038,594245071879327059109264850984),(1039,14765367453),(1040,8855419025868775497821),(1042,708131022280062442320593084447),(1043,1966176),(1044,8412683683694915035271),(1045,10551947470165694996494),(1046,86441775180659589822799886),(1047,1094477525801844870),(1048,11437526296992653131814),(1049,118211527385238),(1050,10551974489564368805902),(1051,8855274911783164182555),(1052,16375980203),(1053,2629947),(1054,1121523864993988761),(1055,136905506832562),(1056,19647258394216945615552526),(1057,1121530463808848073),(1058,12952387614),(1059,2892097),(1060,1445708812874547232),(1062,111829881506892948957519927),(1063,8117436675131752743052),(1064,9187500967539676381337),(1065,2580767),(1066,1589806406616612896),(1067,16107913306),(1068,2629943),(1069,2810167),(1070,16926990787607296603275286),(1072,26599578080272879938953242),(1073,3088727),(1074,120410617389210),(1075,7896026205551691227270),(1076,1026919682966642856),(1077,125359158419656),(1078,1117010367546597430),(1079,1049464069583937707),(1080,75263602133733207933354120),(1081,1116998272918749241),(1082,16107421726),(1083,12885827648),(1084,986407080079843475),(1086,16309346474),(1088,2842967),(1089,136905507012824),(1090,1089990971155439762),(1091,15436333086),(1092,12885426223),(1093,12886327360),(1094,36574286156395326617550880),(1095,124807523311784),(1097,1085494518957547689),(1098,136355683729581),(1099,8486340030308973068315),(1100,3039519),(1101,136355683991757),(1102,1121523315305160857),(1103,13557538989),(1105,7084382987553988771984),(1106,5050894460773731803735194545209366),(1109,10551974491763392094230),(1110,132504842797200),(1111,133606166700233),(1112,455612715245090992391564951686),(1113,702614320642777113),(1114,19647258443765338347929626),(1115,12618090910408166268950),(1117,1666466560019808306),(1118,1666435223938416690),(1119,1802357),(1120,7084261359569871495198),(1121,13651108582383788974135),(1122,1117027414004408500),(1124,68916704763853643288092819),(1125,14765490293),(1126,1802421),(1127,11585073225236054728730),(1129,132506654998729),(1130,1117027414004170932),(1131,8412683683694915084441),(1133,1094495120404332698),(1135,8412710711340798976150),(1136,69823878784448976383066262),(1138,5903674262249538740366),(1141,990912329109119178),(1143,119311374540934),(1145,12987016787981636984849),(1146,1094495120471548054),(1147,1094498968963555482),(1148,136905573990569),(1149,118211594494102),(1150,136903694680245),(1151,711652310518341665),(1152,1116976276981882958),(1153,120410617782426),(1154,10551929440923711389721),(1155,981886983817895994),(1156,127007620407462),(1157,134156727935186),(1159,1121530463204966609),(1160,29319698144468883111936022),(1161,29319698112917294823981078),(1162,29319698112917294823981070),(1163,16308994229),(1164,10551803340134145040406),(1165,68916704768357243251392650),(1166,16926990841650492131721238),(1167,1117025214175502509),(1168,136905372786896),(1169,10847144909444330348550),(1171,8929206035155875692742),(1172,62871226962395530910769183),(1173,55616491349509745386070151),(1174,16174882992),(1175,12765561280206010277917),(1177,1035946675981140168),(1178,118761685926023),(1179,116009685147786),(1181,10551929453568162258970),(1182,1121523315976634537),(1183,119860794843274),(1184,136354207572083),(1185,1121530463808970968),(1186,16712098012),(1187,12765561280205473407007),(1188,819690869933482013),(1189,123615100291544634567647238),(1190,132504909906065),(1191,8929264583050610270409),(1192,11437373169657520209951),(1194,16175112368),(1195,15168389324),(1196,1697892797673570336),(1197,16174678121),(1198,8966158076695654613196),(1201,136355683991764),(1202,1085494518957547718),(1203,15168413914),(1204,16107618358),(1205,15436529718),(1206,12987593322951579729952),(1207,15168053423),(1208,120960977551507),(1209,134155184021661),(1210,106115086336030),(1211,100059853537310),(1212,819708462119526417),(1213,132505111339181),(1214,9150688575523980214422),(1215,10551947455322220896270),(1216,564558995374124356240726499467),(1217,1026941125658214554),(1218,8855401009271242760281),(1219,7084252339176946802713),(1220,114912589840528),(1221,8966135548799832473746),(1222,1035946125889290383),(1223,1094498968963571890),(1224,8523413684433464967302),(1225,11806208973588706598929),(1226,8412701704141543784598),(1227,1040450824424702118),(1229,11437499272096421175334),(1230,128107534688406),(1231,120410080518298),(1232,120410080534685),(1233,1121528813870399654),(1234,864777994169081871),(1235,8966144560948835467414),(1237,810742502202261534),(1238,864790096045736000),(1239,103371201321300480420937750),(1240,133606166544550),(1241,133606233923750),(1242,995415378779332754),(1243,65289410570967669760229511),(1244,15168037037),(1245,7896044216647773003834),(1246,837755298839748666),(1247,16712097980),(1248,435806883542358030672054009992),(1249,127006881923171),(1250,6457072074813548388382),(1251,120960977182859),(1252,14295900304),(1254,124257297612972),(1255,133605830893749),(1256,8892141388778314014750),(1258,65289410719586457463455889),(1259,869298093518282912),(1260,136905372786864),(1261,8486484144393913065499),(1262,10603585566),(1263,1121523315976298665),(1264,1085495068847743193),(1266,131951998918686),(1267,614090803558139179633424572587),(1268,136355683729588),(1269,124806650757288),(1270,1099011914909573335),(1271,8412710711340798935190),(1272,1044962121572728967),(1273,136903225057464),(1275,11437499272096421175318),(1277,98967590600782),(1278,1094495670428688586),(1279,981870484633411611),(1280,75264524642109965081100456),(1281,9799024774),(1283,1482845),(1284,11584825526706189361181),(1285,14698520746),(1288,1117024663345430617),(1289,1117010367815032890),(1290,981871590654828571),(1292,864778000075071521),(1293,7084387477404552478753),(1294,564549020739889268130908872841),(1295,132506654736553),(1296,1085492869354709168),(1297,132505983885485),(1298,7748470262960195641433),(1299,68915413320603656676008073),(1300,972895731106586825),(1301,56825306493165181198278796),(1302,58034269170230913495998497),(1304,1117014218320576540),(1305,1499182),(1306,124257499037870),(1307,15436562490),(1308,1302574),(1309,58035080944080237218766879),(1310,47153494035810483368894497),(1311,12765561280206010277919),(1312,27808651527885493341773846),(1313,105562780581921),(1314,981890282486972449),(1315,126456722743360),(1316,15436611648),(1317,15436824666),(1319,1581102),(1322,105563720744993),(1323,73450582442805770187129014),(1324,65289927079803932852248712),(1325,16106913871),(1326,1884319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522334,get4 s2522334 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522334 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10521c8c39107c9 0xc3400443e58726 0x15c0d044158626 0x11fc33645c59342) (w 0x19ce46086de8c1b 0x1b3a3dcc8470f0d 0x286c3b347cb828a 0x6ec45986b28fbf)) (q (w 0x1fb60a080788fd3 0x1cdc2a6886f0a91 0x1440c547f98a56 0x1d820b4c16d02d2) (w 0x1fee373879d029a 0xac621a82b10ac9 0x1e2202ac05502d9 0x118c3a2430f861e))) (q (q (w 0x1e1417c87ea88c7 0x14d43f5480b8eae 0x208e08184b69023 0x34a425c81314b1) (w 0x5a40c3485f8206 0x1eac29c87e682d3 0xb9442d84688fcf 0x110e221814290b7)) (q (w 0x1b3c3be81bd0d29 0x101c3bb41bd837e 0x125423a41bf8f0a 0x21be44f89be880f) (w 0x78406381e30ac9 0x24d41ec84750966 0x4ca43dc9fd0862 0x8420e5c0370396)))) (q (q (q (w 0xa044d542118762 0xd7c35b43b184fa 0x22460dd86ec90ff 0x16c2202c0dd0809) (w 0x4ca44fc08f006e 0x1b0a166c139059a 0x27fc3b281410b16 0x13e02780b28283)) (q (w 0x23e21e2c3c50325 0xce43bb458b8ada 0xbdc3bd48a18d92 0xa0c50f46b18d62) (w 0x1bd40d486d4914f 0x119c1f988168353 0x172c31e85cf0c4e 0x138410884de902f))) (q (q (w 0x180431e837706ea 0xce42e685cb0b8e 0x22dc440892e8423 0x11cc3b345c7883e) (w 0x220636786ed0efa 0x1b3a454c4e90199 0x1de439e41b98372 0x22e61b2875c9167)) (q (w 0x23060d7848912d9 0x3bc2f989f71171 0x142c46081be9173 0x191c33a84e30b0a) (w 0x1d1c3c484891172 0x6fe35481af060a 0x142c2a485430f09 0xffc24486750b0a))))) (q (q (q (q (w 0x2041da844a8a87 0x48c09082e30032 0x170c2f988350326 0x137c1f185430ba6) (w 0x1c1c3ba877f09c6 0x6607781af0912 0x17cc41a825d05c5 0x8c00c86470ba6)) (q (w 0x1e2435480ef037e 0x1c2200cc3050e8e 0xa62040c1030216 0x222a090c54d07b6) (w 0x85c500412386da 0xf1a0d7c9a313b2 0x89c1e541bf8ada 0x107c1958a3e842f))) (q (q (w 0x97c457839885c7 0xf1e26d8548876b 0x105c4c483ed095d 0x6821e5c3c10862) (w 0x622225c08d020a 0x2c03180e705a2 0xb46226813281cf 0x1d32180c3010de9)) (q (w 0x12261bc837504da 0x682168c45305a1 0x268a26dc1530112 0x24ca0eec1dd13d6) (w 0x72426d45439452 0x1c5e38b84708e0f 0x1d361a5834f001d 0x1672010c3650041)))) (q (q (q (w 0x25ec44a477f8666 0x8407641218242 0x3b6510859a8043 0x1cb244ac3f310c1) (w 0x1b12396c35d06d2 0x14d435a48af828a 0x113c2b148b98d5a 0x76419248c188b2)) (q (w 0x13a4220895c83b3 0x1a8c29e86ac864b 0x26c401046a386da 0x12ec25e85e8918f) (w 0x39e073812491a3 0x1a8e35986a311fd 0x21ea46cc98f0041 0x1f43a5487b876a))) (q (q (w 0x1f43d548dd8d12 0x24543cf48e38d3a 0x159401048e78dce 0x15c62b880208acb) (w 0x23a62a6892d0dad 0x53442688990331 0x20fc010489981fa 0x23b602c8944907f)) (q (w 0x1ce2478c2250275 0x18f42e986230fca 0x19923f2c0fd0c8e 0x1aa2079c0f30d46) (w 0x28ec1d846658d46 0x24421d8c27d0502 0x205c0cb83fb07ea 0x23e607884810d53)))))) (q (q (q (q (q (w 0x8243ec87d0041 0xab401044318862 0x157e2af8020855b 0x822b1c5630041) (w 0x15442bc44e989d2 0x20be41780208af3 0xada2aec55d0041 0x154421f42b78aa2)) (q (w 0x15b62b68020887f 0x822b7c56f0041 0x10b401044298852 0x10e62a88438885b) (w 0x8221bc4370041 0x154415a4435886a 0x236e46d8020856b 0x2312275c55109d5))) (q (q (w 0x23dc01048c58aa2 0x23fe4a2802091ef 0x249a486c55112c5 0x29401049118aa2) (w 0x11de23b8020814b 0x82297c52f0041 0xe2c010414f829e 0x24962a8894e8717)) (q (w 0x10f2211c5510845 0x1544049443d8aa2 0x226e2a8889a8127 0x8212fc25f0041) (w 0x154446a42c98592 0x249e4e7802091ab 0x82497c9ed0041 0x15444f44931937e)))) (q (q (q (w 0x24e64c580209267 0x821cec39d0041 0x269c01043c18782 0xef61de8020928b) (w 0x82023c0470041 0x174010481b9036 0x50e0a1802080bb 0x25f2399c7330041)) (q (w 0x242c010494f8aa2 0x7de2a881f69217 0x82341c5510d05 0x85401042af855e) (w 0x1ed63da8020842b 0x1de224cc5510931 0x33401047798aa2 0x16602c8020819b))) (q (q (w 0x824a9ca570041 0x220c01047d98fb2 0x25764d980209107 0x221222fc55108bd) (w 0x154437e48858aa2 0x21be43780208dfb 0x822c5c58b0041 0x6fc01042b18562)) (q (w 0x22a64548020837f 0x4821dac3b50041 0x23d401041218aa2 0xf2e1e5802091eb) (w 0x822a8c5511165 0x230401042ed85da 0xc9619280209167 0x8243dc87b0041))))) (q (q (q (q (w 0x23b401048c1922e 0x8ae115802091db 0x1dba010c4430041 0x9f400644439012) (w 0x17ac4fb427d8502 0x5b40c442818c02 0x71435149178182 0x1dbc29a87608d47)) (q (w 0x127e1c6849e92bf 0x108a475c8eb0845 0x108a4b0c39307a6 0x108e1c983d30996) (w 0x162174c2e90701 0x7144bb49639222 0x25b635287510362 0x1d1c4ba81ab0ea1))) (q (q (w 0x25e43a849499292 0xbec06e870092eb 0x154c2f344db89b6 0x136c083808900c6) (w 0x1d4c288836d0e52 0x4140bb82fa89b7 0x1d4c28884db0896 0x2b4031810682ef)) (q (w 0x8d40bb44db8342 0x2424299875482ef 0x137404880290eae 0xc2435c80690b62) (w 0xd7c0ea82e9061a 0x5dc197874706a6 0x14444ba8689007e 0x25b44a486c109a2)))) (q (q (q (w 0xc22048c1a30ea6 0x1d1c1a982e9103e 0x5de04881a3065e 0x23415f86e90e01) (w 0xa1a04fc09f0112 0x1d4c072874b0616 0x19dc10e8130850f 0x4941aa8357020e)) (q (w 0x27c05582870316 0x5e433481ca824b 0x41c0d082bf02e6 0x1d4c04f812500c6) (w 0x167c10e849a813f 0x5e408381cb0262 0x136c03182bf02e6 0x27c1b080b3015a))) (q (q (w 0x49629c8754813f 0x1ac40988ef0a0e 0x6140998219044a 0x1e9406e84b70cee) (w 0x41c15f87010d5e 0x27c044808d0e96 0x1e9433b409f8ea6 0xdc01e82bf0d5e)) (q (w 0x2440d18177013e 0x2444a486c08123 0x1d1c0e287508123 0x1cec04886a506c2) (w 0x1a22048c0910d4a 0xc72048c09112ea 0xccc1ba409f8596 0x24c41258a20820f))))))) (q (q (q (q (q (q (w 0xf042a4417391fe 0x14f43d54177877a 0x183417c888a8397 0xd40e58599037a) (w 0x8c2ce856702ee 0xa3c146827f0496 0x133c25c82d9125a 0x1a5a0bbc1f510d6)) (q (w 0x5dc2d081cb8496 0x5dc2d0824910fa 0x8ca0b9c1f502e6 0x9fc33880230a7a) (w 0x21ac28e892d0a92 0x13ac295417783ea 0x5cc2d085590492 0x72c3b5417782ee))) (q (q (w 0x2952143c17302ee 0xc143b842bf86da 0x219c01a8739026e 0x80c039801f0956) (w 0xdb4135898308e2 0xb640f9831d057e 0xd1c199868303da 0x13f42a8897b06ae)) (q (w 0x152c124852b09fe 0xe64228845d0ace 0xa1c076892d0ef2 0x5dc3b5824b03ea) (w 0xd1c1b7401f82e6 0xb6400f81770ed6 0x1dca039c1730d06 0x122438d86010092)))) (q (q (q (w 0x67c09a82a71116 0x1cc4c1813d0336 0x7b416c81f3063a 0x93c1a383330d06) (w 0x11742b382490aa2 0x24b43bc839908a2 0x1dac12581f501da 0x12600f817302ee)) (q (w 0xb64011853d0ac1 0x4de29e816e80e7 0x8c23880730092 0x3b41cc8451003e) (w 0x152c295855109fa 0x92c1248287125a 0x5dc3bc876b06ae 0x7e0fa81730d06))) (q (q (w 0x24ca024c3570ed5 0x8a039c1f3068e 0x9fc11d416f826e 0x5ce474828d1486) (w 0x23a20bbc28d11d1 0x5ba0b9c173051e 0xd5c1a88a5506da 0x16f4288416f82e6)) (q (w 0x259a0b9c81f03ea 0x66e1ab893109d6 0xbfc1048005127d 0x2764288827f05ba) (w 0x7b416c81730336 0x5ce40f801f03ea 0x1220cdc65512c9 0x21f42d9404982e6))))) (q (q (q (q (w 0xf0c13f88690046 0x1240fa81ed03e6 0x1794370404986ae 0x1b0c3b287670ec6) (w 0x5da0b9c2d9006a 0x266c370419f86a2 0x142c2c242038fde 0x8c6118876c849f)) (q (w 0x14ec143c9b90045 0x8c62758231054f 0xbc417a82f90541 0x17d432e86010c92) (w 0x1f5c19c88cf0bf2 0x276c36987830e3a 0x1240b7823d054e 0xa8c275801f033e))) (q (q (w 0x22bc3bd42318462 0xf1c39585a0854f 0xafe0fa85130ab2 0x166c25c84e10ecd) (w 0x201432185810ace 0x1d741ba86050c0e 0x152c285877308c6 0x13843e587bc8597)) (q (w 0x181c2fa8643119e 0x5140b842e98c02 0x1af43bd86c509c2 0x1f220b8c2e906ea) (w 0xa9c24582f9028a 0x138432385b9119e 0x12e416c817110e6 0x92c4bd83ff0596)))) (q (q (q (w 0xafc039876b0666 0x67c118801f0092 0x16020a2c2d902de 0x1eac3bb817192b2) (w 0x13942ee42a78ac2 0x285446789570bf2 0xa8c29e802306da 0x92c4bd83ff0596)) (q (w 0x67c039876b0666 0x8c415f889b02de 0x159c16c801f0092 0x159c15381450b36) (w 0x152c28581450b36 0xafc3b583330496 0x5bc00f82d90462 0x5c2039c19f0092))) (q (q (w 0x14e4119414585f2 0x21f20b8c8ff0522 0x1cc34b88e90492 0x9264bd89308463) (w 0x22cc437869f0565 0x23fc12483ed09aa 0x7c0f982d90462 0x8c618f80730092)) (q (w 0x167422c8a2309a9 0x92c2d0801f054f 0x512118c0490462 0x16843b9824b12b6) (w 0x72a159c16f0e6a 0x15bc227859d1216 0x7c1598a2309aa 0x72e11880730092)))))) (q (q (q (q (q (w 0xd1c153c2a70b41 0x12400f81cb0eba 0x1db20e5c231033e 0x15641a3824b02e2) (w 0x8c40e589310567 0xffc42441cb80e6 0xacc231854d06ea 0x92c1a3875d0ece)) (q (w 0x20e443e86968463 0x72c2b3859d0496 0xbbc40d42b380e6 0x92430086710d7a) (w 0x7d43de86cf0fb2 0xd1c2cd84b90462 0x18f427042498b3a 0x1f0c4bd87d907fe))) (q (q (w 0x156412481710da6 0x12e412582310566 0x72c2b3859b0b3a 0x1240b7801f05b2) (w 0xa9a039c073033e 0x7c02480730666 0xb8400e82de8093 0xd5404988c0803b)) (q (w 0x1444268830b099e 0x2d2039c1b30e82 0x1482049c28f00d2 0x1cc049800f052a) (w 0x1adc288830b007e 0x13440d181b30e82 0x5c614b88e880e7 0xc4c007419f86a6)))) (q (q (q (w 0x1c440e5c3c9061a 0x1bc06e8183018e 0xd4c0b7819f035a 0x2c0d184d300e6) (w 0x1bc40d586d080e7 0xfc26e419f8f9a 0x8c614b830b0732 0x1b0c124c2e30ac5)) (q (w 0x40c06586cb06b6 0x1b64005800703c2 0x37c0e540cb83e2 0x116426386cd0196) (w 0x2c25c80710462 0xa9e14b894c8197 0xf841ad824902e5 0x1f540e581e10206))) (q (q (w 0x113c22c84c70f7a 0x32c11881ab01be 0x67c00384b90fd2 0x68c34082a700e2) (w 0x2440f8816f0016 0x32e0398a5506ba 0x5cc23f85c70ac5 0x78408183e106b6)) (q (w 0x131c0e586eb01d6 0x8c406f844f08b2 0x35437686bb0376 0x67c15380710196) (w 0x1a041ae809102de 0x1c005807314aa 0x4ea039c4b90346 0x32065c415006e))))) (q (q (q (q (w 0x289a06ac30d0626 0x3541c0813b069a 0x115422d80cb0bfe 0x8c401f804e82e7) (w 0x6ec0b9830b0732 0xa5c0cf80730dda 0x5bc0d18681054e 0x89c09d404f94aa)) (q (w 0xd34148854b001a 0x5ce06a83810302 0x60638c81ab0c31 0x8c420180271381) (w 0x5cc0388181006e 0xa9c0b7804f0fd2 0x2954340819f052e 0xf0a027c0730346))) (q (q (w 0x6d40084071852e 0xa4c1c040118e32 0x38c00884150012 0x5b4038806f0306) (w 0x134c26780730346 0x5bc027835b06a6 0x1641df891080df 0xf2408c88130276)) (q (w 0xe64149800d01c6 0x1bc00280d502e6 0x133c26880730346 0xd740b7804f09a6) (w 0xd4c03881ac80df 0x1be0378071809e 0x6cc2128a470385 0xf4409d416d836e)))) (q (q (q (w 0xa544d680e3067a 0xfc04981b702da 0x68c02781b30d6e 0x6061e886dc82db) (w 0xfc0498295062a 0x1c62049c1a3009e 0x5fc0318133004e 0x68c04989290166)) (q (w 0xc2c0b686b7007e 0x134c03983990366 0xcf4037804f09a2 0x13c26984d10732) (w 0x134c19e8398804f 0x252037c04f09a2 0x5fc03189c50b2e 0x2742049c0b50166))) (q (q (w 0xfc03780930302 0x68c0d986b70616 0x134c013839900e6 0x462037c04f09a2) (w 0xf2401d83bf12c6 0xe94071830d0dba 0x17fa049c35d0732 0x5b60b98381082a)) (q (w 0x5bc0b6833d0125 0xe64037835300e2 0x134403981a3004e 0x9e02784d3099e) (w 0x1f3434683530e21 0x822013c04f004e 0x2794422404f93ae 0x13e1ae804e80df)))))))) (q (q (q (q (q (q (q (w 0x1f42038c3bb132d 0x9c35b80738fc2 0x1ad2049c1b1031a 0x8c01380930a6e) (w 0x24e0c686b706be 0x5b635083610cc9 0x1bd20b9c361004d 0x14dc422417f86c2)) (q (w 0x5ce049817302fe 0x13ec3c185190a09 0x1e0421d839909ca 0x1ac4182811f03f6) (w 0xb644fb82e505ee 0x7144d7411f8546 0xfdc3cf417582ea 0x1ef420f84690946))) (q (q (w 0x18a431a81750902 0xb64079811f0be2 0xdac04840f387c2 0x134c0b687df01e6) (w 0x12e404984d1099e 0x1ada079c1730d6e 0x3ce079817306ce 0x8ea08fc1230d6d)) (q (w 0x10f4074416d86da 0x1f341cc879f06da 0x1adc332811f038a 0x133c26980f302e6) (w 0x7140dc40e989a2 0x3cc4c3877c81e7 0x47e07480f38cca 0x24c07483611121)))) (q (q (q (w 0x6ac0394093823e 0x3a43f086d481d3 0x9c52a806f01d3 0x5ce32b8196823f) (w 0x236406680c91289 0x66c1cc40cd8592 0x5d627484410a5e 0xcf4421417f8ea6)) (q (w 0x4920c0c39d0ada 0x5fe29a875702fe 0x1384177871f0c8d 0x153414883ff0b26) (w 0x1634462419b8972 0x6e62268438833f 0xaaa0e5c2c70569 0x28f438441e18a6a))) (q (q (w 0xe601c81308463 0x15fc4a182cf03b9 0xdd2124c28304fe 0xaae3dc829185f2) (w 0xace011853d0f45 0x7d60fa84f31399 0x7d44aa84f312dd 0x7d41b282b283eb)) (q (w 0xbe423f854483eb 0x1f7429a87a28567 0x28b438c41f583ea 0x11944318584856b) (w 0x1ffc0a685c8857f 0x14c02d8184858f 0x16e0ae899e80a7 0xb1a164c1b70f09))))) (q (q (q (q (w 0x1bf42cd42cb879e 0xb8e0e8818485bf 0x1b8a008c0110bfd 0xd943af40198032) (w 0x68c0298a5485d3 0xbfe1b6899080a7 0x162182c1f509b1 0x183c0114309887e)) (q (w 0xcbe3078a4e863f 0x74418982930c7d 0xd360fc8182868f 0x85c36e881300ce) (w 0x85e0fa80e3000a 0x204c4f080670315 0x38c00280430dba 0x133c184404383ea))) (q (q (w 0xdfc09d83bf08e2 0x10c1c6838f0926 0xa3400680e3042e 0xc140e88981052e) (w 0x1941a6404383ea 0xc14021812701aa 0x45c0e8832f068e 0x7d41ae80050232)) (q (w 0x42c11d870c800b 0x5da021c35f000a 0x10c08c8415069e 0xc22021c1f506ba) (w 0xe62032c393099a 0x7d4409406783ea 0x4660fa88de822f 0x23220bbc1f510d5)))) (q (q (q (w 0x7d4414421783ea 0xd1e0fa891a860b 0x32007c1f5001d 0x7d4004400d83ea) (w 0xd360fa86868013 0x1cf21bfc1f50919 0x7d4338438f83ea 0xe760fa84c48733)) (q (w 0x125a1ddc1f5121d 0x7d44ca43bd83ea 0xfb60fa88d68787 0x260a21ec1f50a21) (w 0x7d4470445583ea 0x11760fa89ee88b7 0x1122234c1f51289 0x7d42eb444983ea))) (q (q (w 0x122e0fa86fa8903 0x692185c1f50615 0x7d423041a583ea 0x12360fa855288c3) (w 0x182a1e4c1f50791 0x7d4264449783ea 0x128e0fa84a48937 0x1fe220ac1f50829)) (q (w 0x7d40df44a583ea 0xed60fa83b4837f 0x7721e3c1f5078d 0x7d43a641dd83ea) (w 0x3b60fa80ec896f 0x21ea262c1f50aa1 0x7d419244c783ea 0x9f60fa827c864b)))))) (q (q (q (q (q (w 0x212a264c1f51439 0x7d406544cd83ea 0x3560fa80d48197 0x5d2066c1f50199) (w 0x7d40c0417583ea 0x7d60fa82488303 0x926011853b0ca5 0x13461ce8159030d)) (q (w 0x18ac2e9891905d1 0x762174c0fd0706 0xb0419c827305e2 0x18043ba89930a1a) (w 0x17342e5835f0bee 0xd943af813f0906 0x43c9807d034e 0x12e4196400184a6))) (q (q (w 0x139c23a824301d6 0xffc185848f084e 0xce428f86ab0a9a 0x6ac0c6835f0eea) (w 0xd943af813f0512 0x12fc3f641a78d8e 0x1e440d581a70f1e 0x1e3436380010d1e)) (q (w 0x1e4436381ab05d2 0x1b6c03884168003 0xa24130826303ea 0x23a2038c9d91242) (w 0xde4148826d0666 0x22fc0a241a785f2 0x24b42858333087a 0x21f20a2c54b11d2)))) (q (q (q (w 0x19640a282611186 0x1c43cc81a70c02 0xd943af835f0eea 0x600083870712) (w 0x40db835f0ee9 0x131a000c78b0f22 0x1104497806708b2 0x1e2a038c4e908ee)) (q (w 0x9ce39781d98a7a 0xdb413940018002 0x1e2a000c0010dca 0x600087950a72) (w 0x43cb85350f15 0x41b487488003 0x53e192814e8003 0x1cba139c3391411))) (q (q (w 0xd1c25940018002 0x76400042e987a6 0x20c0a581948003 0x766185854c8107) (w 0x141a192c8030329 0x26449b83470a2a 0xf0a1a3c935074e 0x109c03343838866)) (q (w 0x12d44b88166870f 0xe2621a81de82cf 0x1c9a1e1c43d0b41 0xe1c22e44178856) (w 0x71c39f840c870f 0x12f425d8568881b 0x11041da44598002 0x73223bc4e911ea))))) (q (q (q (q (w 0xe220e6c067076a 0x28d21c4c4750132 0x10c418485a10652 0x47412f847b0a56) (w 0x13a40038099074e 0x2734100848084bf 0x806280854913ce 0xc843f884630b0d)) (q (w 0x191c32085b9100a 0xed42718826876b 0x2bc2d0840b0666 0x279a057c52b0452) (w 0x2ba1dac38d0f66 0x89409881a304d2 0xd7c28b82270442 0x142c1da89cd0902))) (q (q (w 0x30c2b3820112ba 0x11ec485829d055a 0x10d415882af0aca 0xe240ef849f08fa) (w 0xfac1eb83e911da 0xe34295838b07ce 0x13a40528477039a 0x72447240a584be)) (q (w 0x30e4b388cc815f 0x1d620e4c35704a1 0x7362e7862707e6 0x77e27187e510e9) (w 0x203a100c0c30949 0xc043c24221933a 0x89e2b98066844b 0x1b5437a81ab0fa1)))) (q (q (q (w 0x1e14221851e84a3 0x202a12fc6f506be 0x24ec16087b7080e 0x17ec2fa85b70c02) (w 0xd7c3c281a904e6 0x31c09e825f0d6a 0x1b540b086f5019e 0x5943b782a302b2)) (q (w 0xd7c3c241658eae 0xabe45487e284d3 0xabc18f836902c9 0x1f443fe866c82cb) (w 0x1fac17e84b90fd6 0x6c43e842af8d6a 0x20fc15742b18dea 0x1ad42b185670562))) (q (q (w 0x11a408781030192 0xabe21b81650966 0x28e2064c0c9107d 0x1f943d342c18c1e) (w 0xc0416086f48603 0x12cc25c898509be 0xabc3db843702ca 0xfd43d343018eae)) (q (w 0x6fa1c4c6f50e72 0x20dc1088785062e 0x12e43ed87210daa 0x219400087d10ede) (w 0xcb44328836837f 0xe22108c6f50972 0x1bd407e8211037e 0x240c3e883010582))))))) (q (q (q (q (q (q (w 0x1edc21b81650966 0x21c20dfc757055e 0x6dc34c8785007e 0x1f441de80dd036a) (w 0x944158839d0d6a 0x6fc0d182c10dea 0x10dc0b284b31206 0x10dc0b28864837f)) (q (w 0x246440c87868423 0x1f4410886d504a2 0x10dc0b284b30972 0x1bd407e87eb0ede) (w 0x110a108c2af0f6e 0x1d5c3c282ab10ca 0x12cc25c83610fd6 0x8443db843702ca))) (q (q (w 0x6fc3ab82af0fa2 0x8461b082108557 0x59443282e70555 0x84416c8785086e) (w 0x1cca0dfc757037e 0x6fe0df821506d2 0x20bc2b283650e65 0x10dc0058007037e)) (q (w 0x1edc47c86b4837f 0xc7a108c7d1036e 0x20dc12f421586d2 0xaae081845c84bf) (w 0x20d2157c365063d 0x1d5c0ef81cd07ea 0x1bdc0d8878506ba 0x1bd43d386b50422)))) (q (q (q (w 0x19a0e6c7d10f6e 0xe742598961085e 0x133c40f87f68423 0x14642ca858f059e) (w 0x1f8c0df81650422 0x22ac42982728563 0x1f8c44e82b085cf 0xd7c3c282e70daa)) (q (w 0xa8c3e8847d1422 0x3f40df82af0ede 0x6fe30780230f6e 0x6dc0cb83f503bd) (w 0x119a0efc0fd102e 0xac61f983f50c06 0xc06189830d0fed 0x1e9c0df81df04d1))) (q (q (w 0x7343e887b70dea 0x1d5a0dfc60f0046 0x97a0dfc1bf042a 0x44435a875710ca) (w 0x12cc481845b0556 0x10cc3f1860f0046 0xabc0b2800b037e 0x59614086488223)) (q (w 0x292088c2c10221 0x1cc439141bf821e 0x14f43d341df8ede 0x23fa12fc3690046) (w 0x290415242698972 0x20fc15d820d0832 0x8f414e837506f2 0x1fdc3f785250f0a))))) (q (q (q (q (w 0x206c18882ef062e 0x3f43ed87210b16 0x172c30085cf0b6a 0x137c23e86f71276) (w 0x24ec2e5863d04d2 0x8363db87d10f8a 0x8340db832f0f09 0x1d5c3e88111016e)) (q (w 0x83616086f504be 0x1afa134c35303a9 0x172c31e84df0972 0x1b5434c81b51276) (w 0x15c416b42818bca 0x9a425b87f7055a 0x179436a80dd0502 0x1f143e8820d1422))) (q (q (w 0x1edc12f87570222 0x932140c2c10dea 0xd3c4588381018e 0x1c14081ed03a6) (w 0x179436a81d101ba 0x1f143e8820d1422 0x1edc12f87570222 0x11620e9c2c10dea)) (q (w 0x18f42c184df057a 0x173c2e583af100a 0x24ec43089130a4a 0xfc21e41ed81fa) (w 0x62c0c180c7034a 0x6d434c828b00d2 0xc4c18084b703da 0x1f6c0e881d305de)))) (q (q (q (w 0x179436a80dd0fd6 0x1f143e8820d1422 0x1edc12f87570222 0x7b2063c2c10dea) (w 0x1f6c3c2880b036e 0x7b20e9c7eb0eae 0x31c35a81b105fa 0x8343f58a1103a6)) (q (w 0x4443e287db0f6e 0x1d5c3e882c10dea 0xecc22c40c784be 0x160c2c284df057a) (w 0x173c2e588050c7a 0x74e0c98913123a 0x20bc16183230edd 0xecc2b18459053a))) (q (q (w 0x160c2c284e30ace 0x172c2fb88050c7a 0x2c00385cd0b9e 0x1fac06384350fb6) (w 0x7b608887c50fa2 0x187c0418075081d 0x12ec46885df0436 0x14c43d3420d8002)) (q (w 0x1f6c39084e3041a 0x157a106c3dd0f8a 0x20142c185670456 0x7b40ca820d0c82) (w 0x10d40758475022e 0x1fac0e980ef0d6a 0x1f6c08887c50fa2 0x97c3ab82c10dea)))))) (q (q (q (q (q (w 0xf741c241ed818e 0x1ad42d781170c36 0x3bc07c804b08ea 0x64c0ca84a701d6) (w 0x18f403c85d30c5e 0x1c8405b84df0c8e 0x1f4416086f50f8a 0x202a05bc0010222)) (q (w 0x12e441081ed0d7e 0x1d5c3e88111016e 0x2de12f80c7086a 0x1a6403584d3109d) (w 0x40c23a8117036a 0x1ad406e80c7086a 0x1e140d586d50362 0x1f4416086f5036e))) (q (q (w 0x11d205bc0b70346 0x11f43fe81ed8206 0x2de0638435016e 0x10d423e80c908e9) (w 0x1e12064c0b7018e 0x11c19983530a3e 0x1b5431e84df0972 0x3bc0c985bf0b96)) (q (w 0x12540f640478362 0x2dc06480470d6a 0x97c3ab80c7086a 0xb0437a81110f8a) (w 0x10d442f40478fa2 0x31e000856a816f 0x17a2064c0010b5d 0x430a41ed8002)))) (q (q (q (w 0x93600085a6841b 0x86a12fc0011295 0x4260421b8002 0x5600080148503) (w 0x2342001c0010005 0xb3c0cf40018002 0x5060c68140833f 0x26d2002c00b0009)) (q (w 0x10c4259428b8612 0xa9612681ec853b 0x22d444b85390c89 0x185a156ca49146e) (w 0x4d409c80dd006e 0x36c1bb42af839e 0x1e1422188370352 0x3bc0ef40db8ede))) (q (q (w 0x32402f41a985ee 0x5c15185390106 0x1e9c0c980f5032a 0x17e432e87c50e42) (w 0x18041ba82f10522 0x233c2fd85b70bea 0x1a6200bc7310ede 0x12540228075055e)) (q (w 0x64c13380eb0436 0x11639081951276 0x196c15084f90fc5 0xbe42d580450b9a) (w 0x1f6c17782f51016 0x1cc415182d90e42 0xcdc19a81a90d6a 0x1dbc00b83710886))))) (q (q (q (q (w 0x11942dd84de808b 0x180430386230c86 0x3261af866480bf 0x46e08d836d10fd) (w 0xd840c9c9dd0045 0x222c0d8811b055f 0xaba08dc11b038a 0x6d434841b186be)) (q (w 0xd7c011853d0362 0xabe1b681b2838b 0x13a4426841f0aed 0x14f434842bb89ca) (w 0xabe0e282af0046 0xabc0e381230365 0x224c1d441c7838a 0x6fc17682ff0052))) (q (q (w 0x284411402989d2 0x144c515854d013e 0xc2c03385ef00d6 0x28606e822109ce) (w 0x10e451581cb01a5 0xe341c9806b0422 0x126c04f42af81ba 0x27e51581850792)) (q (w 0xb1410881b901a5 0x3c21281310266 0x27c034809d0136 0x37410480a1055e) (w 0x1ebc24b81328137 0xa404d8295007a 0x54406e836b015e 0x8c29e83670d92)))) (q (q (q (w 0x1c32014c10106da 0x12340c2409b82da 0x54c031870708c2 0xdb4011853d0d92) (w 0xa404d80890346 0xeb2014c6650346 0x38c1668131033e 0xa54147805d0012)) (q (w 0x5e436b405d806e 0x17405584250166 0x8c1b3853d0d92 0x41401b836d0896) (w 0x48c0e08029011a 0x68c0e3811b0cca 0x17627489388053 0x1bd2014c0290581))) (q (q (w 0x23c045409f8592 0xaec1fd88988117 0x28627484e501fa 0x22c11b866704d5) (w 0x71c29e80230512 0xa40e18535013e 0x40427b87368203 0x68c2a380630162)) (q (w 0x14d404f82890116 0xa40e1853d0046 0x4060148a2d038e 0xb6c0c783270dc1) (w 0x188c10183fd08ce 0x19ac2f985b90c3a 0x16141e7813d0cea 0x14a417789270966))))))))) (q (q (q (q (q (q (q (q (w 0xb4423f80090e6e 0x142c28b81310806 0xf841cd802f061e 0x47428489a30a0a) (w 0xffc44f803706ca 0x68c11f830b01ca 0x8a42a3811b0cca 0x244045820504d6)) (q (w 0x27c144810106d2 0x14f401181c70a6a 0xafa017c0290386 0x12bc36e841905de) (w 0x118a082c39d11d6 0x107c21d82bf0546 0x3ac23f81050cf6 0x24182803307c2))) (q (q (w 0x142c28b84fd061e 0x13a4293854b13b2 0xda4048802f09ca 0x227c208841304d6) (w 0x40401b823f040a 0x27c144808b06ca 0x70c29e85350046 0x46c33281c70346)) (q (w 0x1b82017c0290a8e 0x152a019c75d036e 0xd5c0c5409f8512 0x18c516410180d2) (w 0x28640d180b1047e 0x22e0d9808b0a8e 0x152a058c9eb0a51 0x394082c38f11e2)))) (q (q (q (w 0x6cc01e85470822 0x47614181a31432 0x22e0d9830b0115 0x47404580dd0209) (w 0x28642a3803d0822 0x22e0d182830366 0x1d5a082c2370c75 0x3bc48e411d8c26)) (q (w 0x48e15182fd01df 0x5e6467883b0521 0xa92000c21b0001 0xf7c025841d090e) (w 0x251c04b84df09c2 0x16dc31a8643032a 0x86c0cb404b897e 0x100427081ed07ea))) (q (q (w 0xf0a04bc5b70c86 0x124c21e418f86aa 0x42c01b82cc833f 0x70617d843c8373) (w 0x8a0f6c2850fa5 0x32608d85370192 0x6b406481710d69 0xd8408d81bb06a6)) (q (w 0x5c62cc80228193 0x32606481ad86be 0x6ee052846f118d 0x322101c4e90061) (w 0x20cc0b5420984d2 0x2cc06a841500d6 0x4ac09385b10156 0x49e1c0816901ca))))) (q (q (q (q (w 0x40606e8101001d 0x1540c480630129 0x5a4093812d0056 0xd7c1c0830d0202) (w 0x4b4015405586a6 0x25603481e90316 0x185c2cf8043129d 0xd7c0118537099e)) (q (w 0x3544f58009019a 0xc3418b820906ba 0x3240d183530702 0x16c41ce809481ab) (w 0x2560f480370722 0xe7409588330169 0x140ae81890306 0x32406a8069012a))) (q (q (w 0x2560d183530702 0x374268849313a9 0x3241a980950206 0x4bc23a40958346) (w 0x245c51581a5019e 0x40c06e800f00d2 0x7040b440b58016 0x4bc1cc845681ab)) (q (w 0x3560b480d5022e 0x4b423a828b00a9 0xc3405a80d501ca 0x1f843fb40558702) (w 0x42c002804303d2 0xe0418680b500aa 0x25410481a30192 0x24aa021c35b06a6)))) (q (q (q (w 0x134c06040558216 0x208c09a80a7022e 0x62a04ac0e30206 0x140318135033e) (w 0x38c02a809503d6 0x14dc0514055861a 0x8c0d180c900aa 0x10e1a98043050a)) (q (w 0x1fd44d581ab0629 0x8c0b785ac80ab 0x75402a81ab06be 0x1b2204ac0c90086) (w 0x2541af80230a7a 0xd7c0c940958086 0xd7c1244095812a 0x29e1a880948147))) (q (q (w 0x4ec3da80df1001 0x201c27540b5817e 0x28c03780bf939a 0x29c4d5833f06be) (w 0x1be02180e9012a 0x1bc1af835b017d 0x2541a8804300aa 0x253408b80b48147)) (q (w 0x29c02a803d0626 0x28c037829706b6 0x3241ae81a3012a 0xa5c17540558086) (w 0x32402a830d0346 0xc340d182ea80df 0xc4202ac0c900aa 0x7b402a4095892a)))))) (q (q (q (q (q (w 0x10e021806f04a2 0x7bc14d80270b41 0x1a041a5838103e6 0x68c064830d0086) (w 0xe4004405586be 0x4201cc10b082a 0x1a040648103000a 0xd6c38740058086)) (q (w 0x4c410f838080df 0x169410b40a38626 0x28c007806d099a 0x1bc0028011019e) (w 0x68c0c3818b00a2 0x15402186810192 0x146021868106a6 0x1a040ae81590021))) (q (q (w 0xb8c236848a80df 0x22c4098804100de 0xd3c01c800506f6 0x10c34080c90346) (w 0x19a020c05100aa 0x4cc01d80250cfa 0x42c01c806d022e 0x1040c3818b00de)) (q (w 0x1a0406481a300a2 0x26da012c0550086 0x11e201cc4930216 0x32421e8493077e) (w 0x1401280430d02 0xec0cf81328077 0x1a0406481a3000a 0x10f2002c0250086)))) (q (q (q (w 0x68c01280050072 0x1602186810192 0xe9430881b50629 0x42012c293051a) (w 0x19a006c009001a 0xc4c00640118742 0x68c1a9816f0702 0x37402a80250d02)) (q (w 0x10c34080c9000a 0xd8402181c500e6 0x1429e8a42800b 0xdb4011808d001b) (w 0x11e4442847a804b 0xdb400680228073 0x2cc1f780aa801b 0x44c0528a5c8077))) (q (q (w 0xe40aa81368083 0x68452e83a70082 0x68c1b68023004a 0x960898007000a) (w 0x19c00483a30799 0x2b201cc06b00d2 0x6cc0d180370056 0x1435b8025000a)) (q (w 0x1435b4041804a 0x39401c4043804a 0xdc0dc81390266 0x104021810b0366) (w 0x295401280050346 0x1f3a01cc025000a 0xcc3b340418de6 0x70c047823a8067))))) (q (q (q (q (w 0x1ac0d18037015a 0x140d98a55022e 0x1435b80250072 0x140d94039804a) (w 0xdc35b4043804a 0xde01280050086 0x4e410e87250011 0xe44033803b0372)) (q (w 0x42c09980e50056 0x6cc52a86b7006e 0x19401281a3000a 0x1c1c8893500ce) (w 0x68c085813301ca 0x9452a86b7006e 0x14d41124007800a 0x70c015c30b0013))) (q (q (w 0x6cc35b8007091e 0x1e01280050072 0x9621981590961 0x295421981590f8d) (w 0x16c15a4037800a 0x1452a8007006e 0x2ac13e823a8073 0x3940e18067007e)) (q (w 0x14c02b83d501c6 0xdc15a84cf00c6 0x295435b80070346 0xde01c80050366) (w 0xe608781610705 0x26a01dc53d0e19 0x10e01b8039000e 0x1460d181090b89)))) (q (q (q (w 0x1994029c11b0b31 0x10c028836d0046 0x1c62021c037000a 0x4240d080890462) (w 0x1402180f3037a 0xdc0d18039000e 0x55411885a88087 0xdc01c804302c6)) (q (w 0x4da01bc007000a 0xe61b68023000a 0x5f2021c36d02e1 0x14600281090d46) (w 0x8c26b842b0075 0xee003836d091e 0x11740df81cb030d 0x10ac07080d3131a))) (q (q (w 0x1a8c38480af02a2 0x140d180510076 0xe4c01c836b000e 0x46c332403b8086) (w 0xec383810900ab 0xee0218039000a 0x16202dc15301cd 0x424028805b0126)) (q (w 0x1402a40518346 0x280c0a886e880ab 0x1ac38380070346 0xec028805509a6) (w 0x183a02ac039006e 0x3140c2809d0a9e 0x23ec419899d0046 0x2bc0a8806706da))))))) (q (q (q (q (q (q (w 0x23ec033405b8346 0xc72032c037087e 0x45c1df813911fe 0xfb403381eb03ce) (w 0x16c38486a300ca 0xdac00380050346 0xdc01d80510e0e 0x133202dc0550072)) (q (w 0x24c03281510992 0x14402a805b00b2 0xec01c80370346 0x5b452140398086) (w 0x3601c800c8077 0x132201cc44f00cd 0x292021ca59019e 0x11ac21e804305be))) (q (q (w 0xdc0d98a550346 0x4341dc80070756 0x10e002800d0d6e 0x46424a89410149) (w 0x1adc086804308ea 0x1c1d5800d000a 0x27ac39b40438772 0x10f4188881f113a)) (q (w 0xdbc04f83e480a3 0x1cdc27484fd121a 0x1c1d5843d00a2 0x1adc52a81b30772) (w 0x10c01b800d000a 0x2600280088087 0x1adc021848f0616 0x3400281c30366)))) (q (q (q (w 0x70c01581b28087 0x1400686b7091e 0x10a422782de8057 0xbc23887d10616) (w 0xdc29a85390082 0x6cc01580430386 0x11e2017c005001a 0x10c015802f0206)) (q (w 0xae002800d0d6e 0x102017c5350f09 0x1e6a01bc1c30a72 0x139c23a8067019e) (w 0x22020c10301ba 0x70c29e80230afa 0x6cc015800d000a 0x8a004c00d000a))) (q (q (w 0x14d40e1400d8762 0xf0402b87b08057 0xaac1ce82b5007e 0x10c414e88db1206) (w 0x1adc00381a302be 0x2400281b314aa 0x18c02c8188807f 0x10e00481a302b6)) (q (w 0x20bc0ab80dd016d 0x1adc0048007056a 0x10a028c00514aa 0x1440d9803f0692) (w 0xfe004800514aa 0x10e07183410305 0x1461b182b70661 0x101415a815b045e))))) (q (q (q (q (w 0x68c0f98069068a 0x295435b8009000e 0x15601f80050366 0x68c004804300a1) (w 0x56c005803f0692 0x2400286b714aa 0x692005c0090472 0x3c01e8823043a)) (q (w 0x40c06e8043030a 0x68c00582b502ae 0x295435b8009000e 0x2e02a80050366) (w 0x19c00782a9082d 0x40c06e82fb007a 0xad408b84cd02ae 0x154005806300d6))) (q (q (w 0x68c35b8a550366 0xd9c0048007000a 0x14d435640058012 0x2629e874a800f) (w 0x8a005c51902ed 0x643be400f81b2 0xf61ff86848033 0x13ba01fc4e90401)) (q (w 0x5342e781d3100a 0xfd427140438ffe 0x14640b87e5032e 0x5202ac33d078d) (w 0x170c17b89050296 0x1c0c3b486090ba6 0x1f0431587450eba 0x5202bc0f1116e)))) (q (q (q (w 0x5242e085b70c02 0x27dc48e85f10bd6 0x1d3c3b282f70546 0x15c38987bf0ef6) (w 0x14d43fb401581e2 0x178202bc9fb03ba 0x1ef202dc1ff018e 0xac43d44063901a)) (q (w 0x23344d540658fca 0x1b607e867e80d3 0xf12037c0fd0f81 0xdda039c141137a) (w 0x1672044c60104da 0xa240ec408d86aa 0x3f40bf874a811f 0x23540f782988137))) (q (q (w 0x1dac474859d0892 0x207c46689ea813b 0x28e29e8a32813f 0x9140418485012d) (w 0x281c2e5864309be 0x69c04386010c0e 0x14f40118049114e 0x1dcc3a287030ed2)) (q (w 0x18b2041c7670eba 0x1e44538049140e 0x14f401187d50eb6 0x1fd402486c0812f) (w 0x12e425f88cd013e 0x124c49240a780f2 0x27ac13386cf031e 0x12405083390d66)))))) (q (q (q (q (q (w 0x29c3a881790246 0x14f40118201114e 0x281c4d640a1829a 0x1df40248079114e) (w 0x8c04b80a10e8e 0x28c041814d0a7a 0xfe41fb83b68107 0x24407e832b0952)) (q (w 0xc3c20f814d06d2 0x20c00283e10066 0xfc29e8023031a 0x3f405282668107) (w 0x8840c7409781d6 0x3ac34981fb0d9a 0x17d44fb899b04e6 0x69c4f586010bd6))) (q (q (w 0xa8c1008049114e 0x1d941b4874f05f2 0x63452240a18f92 0x29c050803e814f) (w 0x14f401180830ef6 0x1eac0d3874a8107 0x96c41640a18eee 0x9b419988b504aa)) (q (w 0x249427e854b078e 0x80423e8901033a 0x2282053c3690046 0x95409083330892) (w 0x634473882b07fe 0x272055c0230eee 0x1dc45a86c90666 0x1ddc055825704b6)))) (q (q (q (w 0x99a03bc0230f3e 0xda403b847f014e 0x6343fd87610eee 0x1de041879f0f56) (w 0x168413182dd0879 0x228404ec145013a 0x1eac3a581790666 0x6343bb87610ff6)) (q (w 0x79203bc0770106 0x31c05c8303066e 0x1dc01f40a7849a 0x70a03bc0830f3a) (w 0x27c24c40ab831a 0x20c0558076813f 0x2072041c21500ef 0x13b4192848704ee))) (q (q (w 0x114c0b440ad80fa 0x11d44928041087e 0xb542bc4041839e 0x123c03585a30316) (w 0x1a640e78041022e 0x12e425d84bd015a 0xcd4075826700f2 0x1ad41998809066e)) (q (w 0x6a40bc81df0a4a 0x6343ab880b023a 0x14d403b8811029a 0x103403a800080d7) (w 0x104348827b064a 0x121c0758925087a 0xccc450826708fa 0xacc2a2891d0d5a))))) (q (q (q (q (w 0x1584151812302f2 0x1e8438587ab0e96 0x5340c6806b0f4e 0x209c03b808312be) (w 0x603b885700ee 0x403b818d0449 0x40c6802a8083 0x21dc3c240018082)) (q (w 0x603b80010057 0x217450881fb0375 0x202c04b805d0086 0x1e9c3e880a30eae) (w 0x11c3f587c50ede 0x10600080770e62 0x7ec46340438a6a 0x2944a9885d08de))) (q (q (w 0x99c23e822b012e 0x1d2c2b082b30a8a 0x10c3fd87ab0f3e 0x40208215031a) (w 0xacc133400180ee 0x1dc000802a8083 0x63452d81c28003 0x60008077036e)) (q (w 0x600080770055 0x1152015c3971219 0x24b403380ed08a2 0x28c3b040438ef2) (w 0x133c4e4890c808f 0x9bc23986c90242 0x8c29e807f0d22 0x11c000818d06d2)))) (q (q (q (w 0x994512888c808f 0x152c12183ff0a16 0x193c125881f12f6 0x23342d0856708a2) (w 0x11140bb80670b36 0x1e7c29e87ab0ef2 0x11c1b480230a7a 0x2332023c001031a)) (q (w 0x181c043864306e6 0x8ec0d388a7003e 0x1d143b3868b0812 0x11c00087610ee6) (w 0x11cc51888cc80d7 0x1de34e88e30c5a 0x1b043828849034d 0xce42d084b9099e))) (q (q (w 0x63c30840798666 0xffc204870511a6 0x12e401582668107 0x4f404184e10f52) (w 0xb82015c1950906 0xa8c17c81790322 0x3e4063408391ba 0x524385853f0e96)) (q (w 0x21040ca802b0176 0x172c2f586430106 0x1e41bb86010c0e 0xae03b854109f2) (w 0x1f444084cf1199 0xac3cf8695062a 0x63412988a704fe 0x22b4136806b008e)))))))) (q (q (q (q (q (q (w 0x6341b780010ef2 0x287c043402b808e 0x11140bb88cd01ae 0x11c0008745003e) (w 0x229c316406b8056 0x1d6c29e801f0046 0x21b4446401f8f56 0x26e427e84710ea2)) (q (w 0x152c33b83ff0a16 0x8c14488a70a9a 0x7c0bc874b0a7a 0x114419984b3027a) (w 0x166c46685a10ace 0x1314222817700ce 0xba4245401f8ef2 0x7c035407d938e))) (q (q (w 0x7e00080470056 0x7c10a402b92be 0x11f41278506808f 0x3ac1338099074e) (w 0x201410289f712a2 0x181430b80230bd6 0x133c4e3860f0c02 0x4440c680db06f2)) (q (w 0x20c4307892280d7 0x76c2ad86610be6 0x97c063864d0bc2 0x271c20c86170026) (w 0x51c41b8865099e 0x1c840c6813d0292 0x133c2d040138222 0x4c0bc83331012)))) (q (q (q (w 0x4743ab880b00d6 0x14d427c88110002 0x4e015801f008e 0x88426787ad00f9) (w 0x7ec07586c90132 0x17d44cd89f704e6 0x2f2023c2a30bd6 0x742f6865b1196)) (q (w 0x17642ed862103b6 0xcd445085ab099e 0xa4413a82790666 0x1214023860106f2) (w 0xacc2a2826708fa 0xda43a585610546 0x1c2c3d5860f0046 0x13e400987a70f42))) (q (q (w 0xac00f80010942 0x2009c01f104e 0x7e009801d82ea 0x11fc354402b842a) (w 0x13a406682671022 0x334133809b0002 0x13a4000801f0056 0x7c52d40478026)) (q (w 0x334020401f808e 0x743d3802b0e96 0x13a400f87ab0f3e 0x24b2009c0010026) (w 0x760bb852d04c2 0x7425784271219 0x2254489401d8002 0x11fc07e8061027a))))) (q (q (q (q (w 0x1cb43a3801d04ce 0x1e2400088890046 0x7600987770efa 0xd1c23a84330e11) (w 0x19200fc1170102 0x7c133847f01fa 0x222439687470032 0x63400e83d307b2)) (q (w 0x1ddc3be87890002 0xbc00081750026 0x172009c0130eee 0x13a447b842d1152) (w 0x207c45383148033 0x1f440118027119a 0x29540e185350a7a 0x76009818d036e))) (q (q (w 0x233440f864b1359 0x63452a84cf0366 0xbc0008013003a 0xa02000c01d0eee) (w 0x233c3c3833b05e6 0x172c1d785f70c7a 0x22ac43089130b9a 0x3f423f813f0842)) (q (w 0x13ac1b484988027 0x76000896b0002 0x12b425582d306b1 0x10c47488ad0616) (w 0x28da00fc4c50a9a 0x1e4156402b8002 0xa0c14480770fe6 0xb640c6801f04da)))) (q (q (q (w 0x41400e80490882 0x8a429482010932 0xac00084eb0a56 0xa0c0a287e6803f) (w 0x7c26788cd0902 0x13ac24c852b0402 0x7600e80490002 0x1d940a08907094d)) (q (w 0xbe00087e2803f 0x4524401d803a 0x29a00ec01d0083 0x88c27a404380ea) (w 0x28ca023c4310796 0x8d42a1405d8b66 0xd6414183db028a 0x166c2d089eb0aba))) (q (q (w 0x16cc0118059119a 0x4942b040598402 0x41c2ce406185f2 0x205432385670c12) (w 0x18434283ff0f52 0x247c02c826708fe 0x1742d987f30046 0x1a2202cc001003a)) (q (w 0x3ec30486ff0086 0x191c27880fd01ee 0x1ea440a8913122a 0x10e23f868507fe) (w 0x43f38059005d 0x10c09e805e805f 0x11c133809b08fe 0x1fcc047807906ea)))))) (q (q (q (q (q (w 0x17403080230a5e 0x401587e70b66 0x43f1801d005e 0x43f9401d8082) (w 0x4524801d036e 0xeec2b9830a803b 0x13a4252402b8a92 0x9e41bc40218042)) (q (w 0x97c106402f85ea 0x10e1e9837e8083 0x1d0a023c20713e1 0x1624377405987b2) (w 0x1644f5405d86fe 0x18e443c830703c6 0x146428d817700ba 0x90418389fa80b3))) (q (q (w 0x146c02c805d02ee 0x7e425a40598a32 0x10c4b8405d87b2 0x174386404390f2) (w 0x10e02c80470086 0x10c0bb849101fd 0x91c474404380b2 0x11e51a852b139a)) (q (w 0x276202cc5130055 0x229202ec23503ea 0x11c407581fb0832 0x14641d085e30a0e) (w 0x1104054834c80bf 0x83c0eb805a80c3 0x11e4213801080b7 0x16c172401188ea)))) (q (q (q (w 0x16e15189f7028e 0xebc1f18041064d 0x138c3c3825903fa 0x189c31e806d08ce) (w 0x172c20d85f70b6a 0x1ce40b985cd0b9e 0x10623f82a301fa 0x17c42db86290251)) (q (w 0xa5c21282e5073a 0x1b24020807f04ba 0x4c07e82a308fe 0x1e84385874b0f56) (w 0x6341ae853d0c1e 0x17c432188f28027 0x51c0a4805b0006 0x99c0098a4e8007))) (q (q (w 0x3f415884e28027 0x1d843a28a130fca 0x6b4133835d0026 0x145444982028027) (w 0x6422080670083 0xd74197835f09d2 0xb74016804e80b7 0x4447481f706fa)) (q (w 0x201c1c789fb111e 0x4c3bc80490932 0xd743a5832f00b6 0xf22009c27106be) (w 0x27c1e880e309a6 0x3ac024880713f6 0x1fec09186ad03a2 0xd743a58013031a))))) (q (q (q (w 0x14f430787610f56 0x130c291402d8046 0x63429e87fb0ec2 0x223c32f88bc809f) (w 0x201c100804b09ca 0x1c2c3d0802d0d92 0x6343fd879d0f56 0x13c07c80f50c1e)) (q (w 0x1d2c00987610546 0xb61ae80230a7a 0xb2025c25b064d 0xfc307402d86be) (w 0x6b4009802d149e 0x4c0f8832e8027 0x84038814e8027 0xedc12e885a8043))) (q (q (w 0x133c08f402d81fa 0x11341a780ca809f 0x84425981870e1a 0x3944e380050346) (w 0x17dc025819880b7 0x12e2f885ed0b6e 0x96412e82130701 0x12c4fb806d05de)) (q (w 0x19c02d813d00cb 0x1b24212839d12c2 0x1ab40e281ab052e 0x3f40d180530f3e) (w 0x244151800507c2 0xcbc011853d06ba 0x538026 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019714067316767),(1,705032514755192935483064389577275141177597475305237372934),(2,1761313),(3,10201473048),(4,12214255663),(5,1121524415823847643),(6,475423383278327734429534240801),(7,1121523314097201198),(8,8523382169133892862102),(9,1040437629277175839),(10,36225357568351563639451569706118668313),(11,39881261899389527615105454636196429855),(12,8523382167482679083122),(14,136352328269855),(15,104580127014836858540998687),(16,1121528813869973618),(17,1425454),(18,8117553798961654112403),(19,132505983500321),(20,1040437077709955105),(21,136905372795025),(22,215426352397750163520316760090),(23,11806425149669825126432),(24,8560329705972183711912),(25,864793393640194081),(26,14362787926),(27,126456723390497),(28,121510196510920),(29,105563787755553),(30,72842245140208547279601696),(31,132506655080562),(32,72846304045467490508456050),(33,9187519000632232435790),(34,39881261899389527615105452986928988191),(35,132506319274158),(36,16174653495),(37,93996159416043938032861206),(38,2332719768173730046861926101008415),(39,121510733004833),(40,1967611635298177712997310776205334),(41,571994493959750565598518009887),(42,132506722181308),(43,1121523312889266344),(44,136905372786833),(46,9187564043223361249334),(47,616563963000163946005651013687),(48,1121523315976659159),(49,981886979790856219),(50,2152261497031410082058612950071631532450332694),(51,14228750536),(52,990886487297081374),(54,93695994163116321102151711),(55,284753715345052498620269723679),(57,4422025854442142955601773635821590),(63,86871082655759),(67,837768498281513018),(68,1855580357618270240),(69,72844864969728566370246689),(70,16376045725),(72,12214255649),(73,121506236358689),(74,136903627546777),(78,337600155664656020590266636242878525268000),(80,96723216239703969441103904),(85,105558351028255),(88,111062755410088),(97,15168389301),(104,127004197142558),(119,16926990841650492131721241),(121,105563586494497),(130,14698274955),(138,846816880043695580120248672326),(160,981886983817388059),(161,136904701296754),(178,284745856257174233466464870422),(179,66499000662538279307149450),(186,132506655088754),(188,299616248522722925113529073690),(189,13651694059682269716535),(192,136905372688498),(205,5050924178894372086485868834422816),(211,11807001641209125330976),(214,1581152),(215,9187564043226314096814),(216,1581086),(217,105563720646689),(225,105563720106017),(226,106112536551457),(227,9664471073),(228,792728653582803089),(230,1080981568917536880),(238,9187564043223227007144),(239,39881261899389527615064919489227513878),(240,963853890725093465),(241,124804368777350),(256,16175087834),(272,1040449724912812182),(275,136905641001160),(281,136905372663886),(282,14564114486),(323,15168020526),(335,72845455022315401898295328),(336,61479228978961837655872615892151238690),(339,132504910045329),(349,571996908047808090278646439958),(352,1966239),(355,27506087995559712257204246),(357,61356343022191452939870230),(371,29318849468124207614500886),(392,136903694655641),(394,98967590600800),(397,75264192533143952200892568),(407,1966273),(422,136903896170696),(447,136903762043084),(451,8154447287109207785622),(458,12482723887),(463,8782716688776668839248514517295126),(477,136905574121681),(478,136903761952921),(496,14362001441),(504,2398324455051618361358),(529,120410886217843),(542,14832697501),(544,15168397517),(546,132506654941329),(559,1085492317383893107),(580,96720448908308744310816800),(589,136905372565582),(590,1558366973212639306),(593,1121523864255914168),(610,1117025213437649011),(628,15504007282),(629,15436898419),(647,136903963377845),(655,2398346975798534291481),(658,26296202859679909463449626),(688,1116998272918601785),(694,16712114290),(703,1121528813870317752),(716,786479),(729,1884207),(741,3383583),(744,1121530462063755417),(746,14794739135668052885538),(757,3383607),(762,3383611),(766,12618550336945597931607),(775,1966127),(786,1544798451580813362),(787,3449175),(788,3514711),(792,284753715308032908034016804895),(804,11806208973589243494429),(805,132506654679185),(808,1044962122311344342),(812,3383667),(813,3416435),(814,3449203),(823,1445719259778662450),(825,7084369466306188484638),(828,112443752355270242096283730),(845,1531950),(852,240186967199484584104573526038),(856,8043645190834743615543),(859,105563720712225),(875,14027391164),(877,14027432106),(906,981883686357368922),(907,75264635322574959376261330),(929,14765605037),(956,136354140364915),(959,1998909),(980,12987052816778589241376),(989,284752808613717738307371589654),(1009,1966310),(1017,1884256),(1021,981886983951990811),(1039,14765367453),(1042,708131022280062442320593084447),(1043,1966176),(1048,11437526296992653131814),(1054,1121523864993988761),(1059,2892097),(1062,111829881506892948957519927),(1064,9187500967539676381337),(1066,1589806406616612896),(1067,16107913306),(1068,2629943),(1082,16107421726),(1083,12885827648),(1089,136904768684146),(1091,15436333086),(1092,12885426223),(1100,284755831075917288663582760974),(1102,1121523315305160857),(1105,7084382987553988771984),(1107,132506654728361),(1115,12618090910408166268950),(1116,16107372568),(1117,1666466560019808306),(1126,1802421),(1139,47755816862065678572797966),(1142,136903829151858),(1150,136903694680245),(1151,16711909490),(1160,8043753311868605218931),(1168,136905372786896),(1170,8523377665534265466995),(1174,16174882992),(1176,16711647346),(1182,1121523315976634537),(1192,11437373169657520209951),(1195,15168389324),(1199,16107651130),(1204,16107618358),(1205,15436529718),(1209,134155184021661),(1215,10551947455322220896270),(1234,864777994169081871),(1237,810742502202261534),(1238,864790096045736000),(1245,7896044216647773003834),(1249,127006881923171),(1260,136905372786864),(1262,10603585566),(1263,1121523315976298665),(1269,124806650757288),(1273,136903225057464),(1275,11437499272096421175318),(1277,98967590600782),(1285,14698520746),(1290,981871590654828571),(1305,1499182),(1307,15436562490),(1308,1302574),(1314,981890282486972449),(1316,15436611648),(1317,15436824666),(1322,105563720744993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522334 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xf8407e81a300c9 0xd7404882a3000a 0xe6c0fd89c280b7 0x1ec016806d1132) (w 0x18c34a841f0096 0xf8407e81c70f7a 0xd7404882a3000a 0xb602980230026)) (q (w 0xb414b87fb00b5 0x634011853d00a6 0xb61af8013065e 0xb41af83950045) (w 0x1062748040805b 0x13a400c844100cd 0x71415389568033 0x13a40208019035a))) (q (q (w 0xcbc016801306ba 0xd7c01185b306be 0x8b401140138362 0xb612982988033) (w 0x8a020c25306dd 0x94c451404b84c2 0xc6129803080a7 0x8a023c253008d)) (q (w 0x277c011405b873e 0x19612981ae80c7 0x8a035c1050045 0x229c011406d8116) (w 0x86129802080e3 0xf82011c05d0045 0x9c034405d800a 0x14641138592804f)))) (q (q (q (w 0x139442684e880d3 0x4c00e888680eb 0xf43d440779472 0x16cc03b403d88fe) (w 0x1e617b80ee80ef 0x14ac1a6804b1259 0x1f8c27580770882 0x12e27587e30402)) (q (w 0x1ee03b87e30302 0x1f61ba885912a1 0xccc2e580890335 0xd447f8931104a) (w 0x292c16c88ed0ada 0x292451b888700f6 0x12c51c80130fe6 0x28e401b80770fc6))) (q (q (w 0x21d201bc5b30026 0x28e400980370002 0xf6423803c8097 0x1c404e83551355) (w 0x1de37186f90092 0x12ca01ec03d034d 0x282c1c38067084e 0xc840fd82290442)) (q (w 0x28542f585f51062 0x5e430080eb027a 0x1aec19c864902ca 0x19cc01e803500ee) (w 0xa8c37182d90df2 0x124013403d8dda 0x1b84376803d00da 0x12c00980370002))))) (q (q (q (q (w 0xf630780279472 0x12e0098889004d 0x9642b3877f0641 0x17d432c88310aae) (w 0xa8c0d386010bd6 0x12c02384e50f56 0x9c01e853d0ec2 0x70c014879e807b)) (q (w 0x4c01e80270a7a 0x28e40684027806e 0x9c01b80130002 0x13a4023860e8003) (w 0x601b80270002 0x2442013c01310ed 0x174441e857309fa 0x9c3c2403d892a))) (q (q (w 0xef418840278026 0x143c005831a808f 0xfc400d80028017 0x1ab415187bb00f2) (w 0x1aa44af81cd0e16 0x11c005800388fa 0x9c27c80fd00ae 0x1104020828700c6)) (q (w 0x401b8061006a 0x2e43a82d90026 0x53415180791171 0x15c42b895f012a) (w 0x1c5200dc0370002 0x257a025c0870c62 0xc4423e885700de 0x54353406d8002)))) (q (q (q (w 0x5601a80131376 0x1efc389802f0541 0xcdc0a6865b0c02 0x1f429285ed0bd6) (w 0x1b400a82a313ee 0x3f40ef804b0572 0x13e416c801b006a 0xdc00080630af6)) (q (w 0x9c0058875050e 0x2e16c80130082 0x11c23e86a90d59 0x407e805711fa) (w 0x11c350402f806e 0x110401a802f1356 0x104143806300c2 0xb640098001006e))) (q (q (w 0x2c420f82ca805f 0x52025c0870e2a 0x1b423e86b100de 0xd407e804b11fa) (w 0x18c16c80130036 0xbbc14380370002 0xbbc17b802f10ea 0xb6400980410016)) (q (w 0x17c1a6400b804e 0x6e01b800106fe 0x78c4f583a7001d 0x23340b380250e86) (w 0x6c26583d300d6 0x4c00080370082 0x257a00dc4e505b2 0x1464330858f02f6)))))) (q (q (q (q (q (w 0x15c00c834d00b6 0xdc0008047077a 0xdc27c8002804b 0xe16c803501fa) (w 0xc6c017c5190699 0x108c27280250006 0x2c00d803501fa 0x401b8041004e)) (q (w 0x1eea001c2d90026 0xc644af81cd03c2 0x146c007839b0946 0xd407e84230006) (w 0xdc020800b0036 0xe16c80130002 0x11f41de80510d59 0x3f41a685190b2a))) (q (q (w 0xdc00182ef05ee 0xb6401a80270002 0x21d4005801b0846 0x143c01c87168007) (w 0x6e2ba837f124a 0x50400b851f000d 0x23342ce843d0666 0x15d404a801b071a)) (q (w 0x1c5a003c0370002 0x19c2b9859b089e 0x19ba00bc37f124a 0x166c24482a30ace) (w 0x5c1f483eb12be 0xdc00080190a5a 0x125444e401789ca 0x53415180791172)))) (q (q (q (w 0x401b885712be 0xbdc01e88b88037 0x6c4f5801705de 0x1e01b8001000e) (w 0x25ca00bc77f00f9 0x107c023807309a6 0x15d401a8765002a 0x1b3421e8972802b)) (q (w 0x164423e851900de 0xb9c00b82ef11fa 0x3f42ba80150546 0x2c0018007006a) (w 0x401b8041004e 0x207a00ac2d90026 0x1d9400f841f093a 0xa8c45d80168037))) (q (q (w 0x16c31b86610036 0xf3c01a80fd09ca 0x2c00380190a5a 0x4c02080270006) (w 0x111c2aa401785b2 0x189c32e8679116e 0x175420f86330cc6 0x1c0c3b487650036)) (q (w 0x1a42ca401b847a 0x207c364401f877a 0x107c163402587d2 0xb9c012801f0d62) (w 0x11429a801b0546 0x5c17782f505e2 0x15ec00c852d079e 0x1c01a80fd09ca))))) (q (q (q (q (w 0x104013800b0006 0xb640098001006e 0xcd432d82a0802f 0x17b43df8713066e) (w 0xa8c4fb82bb00fa 0x3f42bd84f912be 0x82c16c8007006a 0xdc000800f0736)) (q (w 0x45415186248037 0x16542b3847d12be 0xe6c00d82ef0b22 0x5c4f5851b001e) (w 0x1040038035002a 0xb640098001006e 0xc00584e5004e 0x1e2ba808c8007))) (q (q (w 0x2e00785fd1139 0xe413800310e9 0x15240ee85750775 0xc289804900e2) (w 0x416c80130082 0x194449e4003806e 0xb04001400f8a36 0x140c10c84a2802b)) (q (w 0x222200bc51b0a0a 0xccc2cc84e310aa 0x14c2bf847d00aa 0x1524015826d07fe) (w 0x5428980490a96 0x400980031472 0xa40204003806e 0x26b40db89aa802b)))) (q (q (q (w 0x18c1438a55000e 0xb6400a401b9472 0x4c00d80370026 0x6e00180370002) (w 0x13c00f881f10a1 0x7e00380050846 0x2c4f580190391 0x291403a865f0c52)) (q (w 0x2954003800d003e 0x28e401981b30d6e 0x17401b80010026 0x24c4b940078006) (w 0x2e2ba804701e6 0x4c00d8015000d 0x1e001803705b2 0xc54143802f0061))) (q (q (w 0x2e22080170016 0x3c18a8537050d 0x416c800b0186 0x4c0018005006e) (w 0x2952002c0070fa2 0x416086b7003e 0x140098003006e 0x28e402686ec8017)) (q (w 0x1ef420f85370a6a 0xa8c00284e50016 0x17400387670fa2 0xec0d940058006) (w 0xc00285130056 0xe01b80010026 0xb6401b81430001 0x28cc36f40018006))))))) (q (q (q (q (w 0xe009801d0002 0x160008a330121 0x183c0008a3312d1 0x2e000896a800f) (w 0x6ca006c0010011 0x14f4001400f8026 0xe009801d0dce 0x2e2d98a330015)) (q (w 0x1c0008a330045 0x563fd88e68027 0x8cc1ff804308fa 0x429e85490e96) (w 0x1c02c807f0a26 0x108c00a40178026 0x8cc24d83ff08fa 0x1fc289853d0a92))) (q (q (w 0x2c009800700b2 0xc00580170006 0x220c51982348027 0x8400385130002) (w 0x2c00180070026 0x162d980050003 0x1c00280590005 0x28e4000c001001e)) (q (w 0x6000836b001a 0xd0c000400386b6 0x1e1a48000800b 0x2005c3630001) (w 0xd9c000400d8d36 0x61948000801f 0x32009c5b30019 0x1804050401593ba)))) (q (q (q (w 0x5e0cb853d0b96 0x463bc84c50021 0x25fc36480070139 0x2843ce86010b96) (w 0x4429e80030f56 0x5c07580fd006a 0x34444800d0006 0x1e00a80130006)) (q (w 0x167436b8567053d 0x1432589fa8023 0x1eac2b084450022 0x1c04289a500fe) (w 0x540098003001a 0x436d40058092 0x15cc22f89f300ce 0x1641dd802d00a6))) (q (q (w 0x1944ec89210a26 0xc0068049000a 0x6006860f0026 0x32002c60f0019) (w 0x600580010012 0xe00188890019 0xc1b8853d0155 0x3c00a8001001a)) (w 0x40ba803e8003 0x680050b66 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h95 h97 h103 h112 h117 h118 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522334 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z950,Z2013,Z3614⟩,⟨Z314,Z1214,Z2230,Z3896⟩,⟨Z539,Z1407,Z2630,Z3984⟩,⟨Z716,(R Z1658 u128 128),(R (R Z3093 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1009 82),Z2080,Z3697⟩,⟨Z385,Z1247,Z2276,Z3919⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),Z2692,Z4009⟩,⟨(R Z772 u111 111),Z1780,(R (R u126 (R (R Z3227 u118 118) u125 125) 126) u128 128),(R Z4106 u103 103)⟩⟩,⟨⟨Z187,(R u18 Z1082 18),Z2117,Z3760⟩,⟨(R u65 Z437 65),(R u18 Z1305 18),Z2342,Z3944⟩,⟨Z622,Z1532,Z2859,Z4031⟩,⟨Z793,(R u98 Z1836 98),Z3437,Z4126⟩⟩,⟨⟨Z261,(R u95 Z1157 95),Z2170,Z3841⟩,⟨Z492,(R (R Z1364 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3965⟩,⟨Z657,(R u127 (R u95 Z1589 95) 127),(R (R Z2960 u123 123) u125 125),(R Z4053 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z3505,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z964,Z2020,Z3619⟩,⟨Z328,Z1218,Z2242,Z3901⟩,⟨Z545,Z1426,(R (R Z2646 u119 119) u123 123),Z3988⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),Z3111,Z4077⟩⟩,⟨⟨(R u65 Z126 65),Z1023,Z2093,Z3722⟩,⟨Z399,Z1267,(R (R Z2302 u47 47) u61 61),Z3925⟩,⟨Z599,(R u95 Z1475 95),(R (R (R (R u117 Z2747 117) u118 118) u119 119) u125 125),Z4017⟩,⟨Z780,(R (R Z1794 u97 97) u103 103),Z3318,(R Z4111 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1107 82),(R u34 Z2132 34),Z3765⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),Z2362,(R Z3949 u103 103)⟩,⟨Z632,(R u126 Z1536 126),(R (R (R Z2906 u118 118) u119 119) u128 128),Z4036⟩,⟨Z805,(R u98 Z1840 98),Z3456,Z4131⟩⟩,⟨⟨Z287,(R u95 Z1169 95),(R (R Z2196 u47 47) u59 59),Z3854⟩,⟨(R Z510 u66 66),(R u95 Z1372 95),(R u117 Z2525 117),Z3970⟩,⟨Z667,(R u127 (R u95 Z1597 95) 127),(R Z2990 u62 62),Z4057⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),Z3559,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z981 18),Z2053,Z3635⟩,⟨(R Z350 u103 103),Z1225,Z2257,(R Z3906 u103 103)⟩,⟨Z554,Z1436,Z2670,Z3996⟩,⟨Z735,(R u98 Z1737 98),(R (R Z3119 u123 123) u128 128),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u117 Z1058 117),Z2102,Z3735⟩,⟨Z403,Z1280,(R Z2324 u111 111),Z3930⟩,⟨Z612,(R Z1498 u125 125),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z4022 u103 103)⟩,⟨Z784,(R u34 Z1810 34),Z3327,Z4116⟩⟩,⟨⟨(R u65 Z225 65),(R Z1126 u118 118),(R u98 Z2151 98),Z3800⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),(R u126 Z2374 126),Z3954⟩,⟨Z645,(R u126 Z1541 126),Z2912,(R Z4041 u112 112)⟩,⟨Z815,(R Z1875 u53 53),Z3465,(R Z4137 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),Z1191,(R (R Z2217 u111 111) u123 123),Z3862⟩,⟨Z519,Z1395,(R u34 (R u18 Z2561 18) 34),Z3974⟩,⟨Z695,Z1606,(R u126 Z2998 126),Z4062⟩,⟨(R u82 Z909 82),(R u55 Z1961 55),Z3578,(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z998 82),Z2064,Z3656⟩,⟨Z377,Z1229,Z2269,Z3914⟩,⟨Z564,Z1440,Z2681,(R Z4000 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z3222 126),Z4099⟩⟩,⟨⟨Z175,(R u117 Z1069 117),(R Z2111 u97 97),Z3745⟩,⟨(R u1 Z411 1),Z1288,Z2329,Z3938⟩,⟨Z616,Z1503,(R u63 (R u55 Z2823 55) 63),Z4026⟩,⟨Z789,(R u98 Z1826 98),Z3339,Z4121⟩⟩,⟨⟨(R u65 Z237 65),(R u55 Z1142 55),(R u98 Z2160 98),Z3833⟩,⟨Z472,Z1341,Z2450,Z3959⟩,⟨Z651,Z1547,(R (R Z2935 u59 59) u61 61),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 Z1898 117),Z3493,Z4142⟩⟩,⟨⟨Z307,Z1200,(R (R Z2221 u111 111) u123 123),Z3868⟩,⟨Z529,Z1401,Z2594,Z3979⟩,⟨Z705,(R (R Z1631 u31 31) u64 64),Z3015,Z4068⟩,⟨(R u82 (R Z916 u66 66) 82),(R u55 Z1974 55),Z3593,(R u82 (R Z916 u66 66) 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z952,Z2016,Z3615⟩,⟨Z315,Z1215,Z2233,Z3897⟩,⟨Z542,Z1412,(R (R Z2641 u119 119) u123 123),Z3985⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R (R Z3094 u59 59) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1010 82),Z2086,Z3716⟩,⟨Z386,Z1248,(R (R Z2297 u47 47) u61 61),Z3922⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),Z2697,Z4010⟩,⟨Z777,Z1781,(R u126 (R (R Z3228 u118 118) u125 125) 126),(R Z4107 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1087 18),(R u34 Z2119 34),Z3762⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),Z2344,Z3945⟩,⟨Z625,(R u126 Z1533 126),(R u55 Z2865 55),Z4032⟩,⟨Z795,(R u98 Z1837 98),Z3439,Z4127⟩⟩,⟨⟨Z275,(R u95 Z1160 95),(R (R Z2191 u47 47) u59 59),Z3847⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3966⟩,⟨Z659,(R u127 (R u95 Z1592 95) 127),(R (R Z2961 u123 123) u125 125),Z4054⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z3521,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z970,Z2021,Z3620⟩,⟨Z329,Z1222,Z2247,Z3902⟩,⟨Z547,Z1427,Z2647,(R Z3993 u103 103)⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),Z3112,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1046 u53 53),Z2094,Z3724⟩,⟨Z400,Z1268,Z2307,Z3926⟩,⟨Z605,Z1478,(R (R (R (R u117 Z2748 117) u118 118) u119 119) u125 125),Z4018⟩,⟨Z781,(R (R Z1795 u97 97) u103 103),Z3321,(R Z4112 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1113 82),(R u34 Z2135 34),Z3773⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R u126 Z2363 126),Z3950⟩,⟨Z633,Z1538,(R (R (R Z2907 u118 118) u119 119) u128 128),(R Z4038 u103 103)⟩,⟨Z808,(R u98 Z1841 98),Z3460,(R Z4133 u112 112)⟩⟩,⟨⟨Z288,(R Z1178 u119 119),Z2198,Z3858⟩,⟨Z512,(R u95 Z1384 95),(R Z2538 u97 97),Z3971⟩,⟨Z668,(R u127 (R u95 Z1598 95) 127),(R Z2991 u62 62),Z4058⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3572,Z4163⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z982 18),Z2056,Z3639⟩,⟨(R Z351 u103 103),Z1226,Z2258,Z3907⟩,⟨Z556,Z1437,Z2678,Z3997⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),(R (R Z3120 u123 123) u128 128),Z4087⟩⟩,⟨⟨Z139,(R u117 Z1059 117),Z2103,Z3737⟩,⟨Z404,Z1282,(R (R Z2325 u111 111) u125 125),(R Z3931 u112 112)⟩,⟨Z613,Z1500,(R u63 (R u55 Z2811 55) 63),Z4023⟩,⟨Z785,(R u34 Z1811 34),Z3328,Z4117⟩⟩,⟨⟨(R u65 Z227 65),Z1129,(R u98 Z2152 98),Z3823⟩,⟨Z455,(R u82 Z1332 82),(R u126 Z2375 126),Z3955⟩,⟨Z646,(R u126 Z1542 126),Z2922,Z4043⟩,⟨Z817,(R u117 Z1886 117),Z3467,(R Z4138 u112 112)⟩⟩,⟨⟨Z300,Z1196,(R Z2218 u111 111),Z3863⟩,⟨Z522,Z1398,(R u98 (R u82 Z2577 82) 98),Z3975⟩,⟨Z702,(R Z1627 u31 31),(R u126 Z3003 126),Z4063⟩,⟨(R u82 Z910 82),(R u55 Z1964 55),Z3579,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1000 82),Z2067,Z3670⟩,⟨Z380,Z1231,(R Z2270 u112 112),Z3915⟩,⟨Z565,Z1441,Z2682,Z4004⟩,⟨(R u95 Z753 95),Z1746,(R (R u126 (R (R Z3224 u118 118) u125 125) 126) u128 128),(R Z4103 u103 103)⟩⟩,⟨⟨Z176,Z1070,(R Z2112 u97 97),Z3756⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2330,Z3940⟩,⟨Z617,Z1508,(R u63 (R u55 Z2824 55) 63),Z4027⟩,⟨Z790,(R u98 Z1827 98),Z3385,Z4122⟩⟩,⟨⟨(R u65 Z238 65),(R u55 Z1145 55),(R u98 Z2161 98),Z3835⟩,⟨(R Z483 u2 2),Z1355,Z2453,Z3962⟩,⟨Z652,(R u127 (R u95 Z1583 95) 127),(R (R Z2938 u59 59) u61 61),Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u97 97) u103 103),Z3495,Z4145⟩⟩,⟨⟨Z308,Z1202,(R (R Z2222 u111 111) u123 123),Z3875⟩,⟨Z530,Z1403,(R u55 Z2607 55),Z3981⟩,⟨Z713,(R u95 Z1633 95),Z3071,Z4069⟩,⟨Z917,(R u55 Z1977 55),Z3595,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z962,Z2017,Z3616⟩,⟨Z320,Z1216,Z2235,Z3899⟩,⟨Z543,Z1413,(R (R Z2642 u119 119) u123 123),Z3986⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),(R (R Z3096 u59 59) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1011 82),Z2088,Z3718⟩,⟨Z389,Z1260,(R (R Z2299 u47 47) u61 61),Z3923⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),Z2699,Z4012⟩,⟨Z778,Z1782,(R (R u126 (R Z3229 u118 118) 126) u128 128),(R Z4108 u103 103)⟩⟩,⟨⟨Z194,(R u18 Z1088 18),(R u34 Z2125 34),Z3763⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R Z2354 u62 62),Z3946⟩,⟨Z628,Z1534,(R u55 Z2866 55),Z4034⟩,⟨Z796,(R u98 Z1838 98),Z3451,Z4129⟩⟩,⟨⟨Z281,(R u95 Z1163 95),(R (R Z2193 u47 47) u59 59),Z3848⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),Z2488,Z3967⟩,⟨Z663,(R u127 (R u95 Z1594 95) 127),(R (R Z2964 u123 123) u125 125),Z4055⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),Z3524,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z971 18),Z2031,Z3632⟩,⟨Z331,Z1223,Z2252,Z3903⟩,⟨Z548,Z1432,Z2652,(R Z3994 u103 103)⟩,⟨Z724,(R u98 Z1735 98),Z3113,Z4081⟩⟩,⟨⟨(R u65 Z128 65),(R u117 Z1053 117),Z2096,Z3730⟩,⟨Z401,Z1271,Z2311,(R Z3928 u103 103)⟩,⟨Z607,Z1481,(R (R (R (R u117 Z2750 117) u118 118) u119 119) u125 125),Z4019⟩,⟨Z782,Z1799,Z3324,Z4114⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1114 82),(R u98 Z2145 98),Z3774⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),Z2364,Z3951⟩,⟨Z634,(R u126 Z1539 126),(R (R (R Z2909 u118 118) u119 119) u128 128),Z4039⟩,⟨Z809,Z1850,Z3462,(R Z4134 u112 112)⟩⟩,⟨⟨Z293,Z1182,Z2200,Z3860⟩,⟨Z513,(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3972 u112 112)⟩,⟨Z670,(R u127 (R u95 Z1599 95) 127),(R u126 Z2992 126),Z4059⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3574,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z985 18),(R (R Z2058 u103 103) u112 112),Z3641⟩,⟨(R Z352 u103 103),Z1227,Z2259,(R Z3909 u112 112)⟩,⟨Z558,Z1438,Z2679,Z3998⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1740 98),(R (R Z3122 u123 123) u128 128),Z4091⟩⟩,⟨⟨Z141,(R u117 Z1064 117),Z2106,Z3739⟩,⟨Z405,Z1283,(R (R Z2326 u111 111) u125 125),Z3936⟩,⟨Z614,Z1501,(R u63 (R u55 Z2814 55) 63),Z4024⟩,⟨Z786,(R u34 Z1812 34),Z3333,Z4118⟩⟩,⟨⟨(R u65 Z231 65),(R u55 Z1133 55),(R u98 Z2154 98),Z3824⟩,⟨Z460,(R u82 Z1334 82),(R Z2377 u112 112),Z3957⟩,⟨Z648,(R u126 Z1545 126),(R (R Z2933 u59 59) u61 61),Z4044⟩,⟨Z820,Z1887,Z3488,(R Z4139 u112 112)⟩⟩,⟨⟨Z302,Z1197,(R (R Z2219 u111 111) u123 123),Z3864⟩,⟨Z524,Z1399,(R u98 (R u82 Z2583 82) 98),Z3977⟩,⟨Z703,(R (R Z1629 u31 31) u64 64),(R u126 Z3004 126),Z4065⟩,⟨(R u82 Z912 82),(R u55 Z1968 55),Z3589,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1007 82),Z2070,Z3680⟩,⟨Z382,Z1235,(R Z2271 u112 112),Z3916⟩,⟨Z579,Z1442,Z2690,Z4005⟩,⟨(R u95 Z756 95),Z1751,(R (R u126 (R (R Z3225 u118 118) u125 125) 126) u128 128),(R Z4104 u103 103)⟩⟩,⟨⟨Z184,Z1076,(R Z2114 u97 97),Z3758⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),Z2331,Z3942⟩,⟨Z618,Z1514,(R u63 (R u55 Z2826 55) 63),Z4028⟩,⟨Z791,(R u98 Z1828 98),Z3399,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u55 Z1148 55),(R u98 Z2163 98),Z3837⟩,⟨Z486,(R Z1362 u31 31),(R (R Z2456 u47 47) u64 64),Z3963⟩,⟨Z653,(R u127 (R u95 Z1586 95) 127),Z2946,Z4050⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3496,Z4146⟩⟩,⟨⟨Z309,Z1211,Z2223,Z3881⟩,⟨Z531,Z1404,Z2623,Z3982⟩,⟨Z714,(R u95 Z1640 95),Z3087,(R Z4070 u112 112)⟩,⟨Z934,(R Z1980 u47 47),Z3596,Z934⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z963,Z2019,Z3618⟩,⟨Z323,Z1217,Z2240,Z3900⟩,⟨Z544,Z1424,(R (R Z2645 u119 119) u123 123),Z3987⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R Z3097 u64 64),Z4076⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1012 82),Z2091,Z3719⟩,⟨Z391,Z1265,(R (R Z2300 u47 47) u61 61),Z3924⟩,⟨Z594,(R (R Z1473 u31 31) u61 61),(R u117 Z2745 117),Z4014⟩,⟨Z779,Z1792,Z3317,(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1103 82),(R u34 Z2131 34),Z3764⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R u126 Z2361 126),Z3947⟩,⟨Z630,(R u126 Z1535 126),(R u55 Z2869 55),Z4035⟩,⟨Z797,(R u98 Z1839 98),Z3452,Z4130⟩⟩,⟨⟨Z282,(R u95 Z1166 95),(R (R Z2195 u47 47) u59 59),Z3849⟩,⟨(R Z509 u66 66),(R u95 Z1368 95),(R Z2511 u53 53),(R Z3969 u103 103)⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2965,(R Z4056 u112 112)⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),Z3525,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z972 18),Z2034,Z3633⟩,⟨Z332,Z1224,Z2253,Z3904⟩,⟨Z551,Z1433,Z2653,Z3995⟩,⟨Z729,(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1057,Z2097,Z3733⟩,⟨Z402,Z1277,(R (R Z2323 u111 111) u125 125),Z3929⟩,⟨Z611,(R u95 Z1484 95),(R (R (R u117 Z2751 117) u118 118) u125 125),Z4020⟩,⟨Z783,(R u34 Z1800 34),Z3325,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1119 82),(R u98 Z2148 98),Z3794⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R u126 Z2365 126),(R Z3952 u112 112)⟩,⟨Z638,Z1540,(R (R Z2910 u119 119) u128 128),Z4040⟩,⟨Z814,Z1852,Z3463,(R Z4135 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),Z1190,Z2211,Z3861⟩,⟨Z518,Z1394,(R u34 (R u18 Z2557 18) 34),Z3973⟩,⟨Z694,(R u95 Z1600 95),(R u126 Z2997 126),Z4061⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3575,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z997 82),(R (R Z2059 u103 103) u112 112),Z3652⟩,⟨Z363,Z1228,Z2265,Z3911⟩,⟨Z559,Z1439,Z2680,(R Z3999 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1742 98),(R Z3123 u128 128),Z4095⟩⟩,⟨⟨Z172,(R u117 Z1065 117),Z2109,Z3741⟩,⟨Z406,Z1285,(R (R Z2328 u111 111) u125 125),Z3937⟩,⟨Z615,Z1502,(R u63 (R u55 Z2815 55) 63),(R Z4025 u112 112)⟩,⟨Z787,Z1824,Z3337,Z4120⟩⟩,⟨⟨(R u65 Z233 65),(R u55 Z1139 55),(R u98 Z2157 98),Z3830⟩,⟨Z471,Z1337,Z2448,Z3958⟩,⟨Z650,(R u126 Z1546 126),(R (R Z2934 u59 59) u61 61),Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 Z1888 117),Z3491,Z4141⟩⟩,⟨⟨Z304,Z1199,(R Z2220 u123 123),Z3866⟩,⟨Z525,Z1400,(R u98 (R u82 Z2587 82) 98),Z3978⟩,⟨Z704,(R (R Z1630 u31 31) u64 64),(R u126 Z3010 126),(R Z4067 u103 103)⟩,⟨(R u82 Z914 82),(R u55 Z1970 55),Z3591,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1008 82),Z2076,Z3691⟩,⟨Z383,Z1236,(R Z2275 u112 112),Z3918⟩,⟨Z584,Z1447,Z2691,Z4006⟩,⟨(R u95 Z762 95),Z1752,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z185,(R u18 Z1081 18),(R Z2115 u97 97),Z3759⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),Z2333,Z3943⟩,⟨Z621,(R u126 Z1530 126),(R u55 (R Z2829 u53 53) 55),Z4030⟩,⟨Z792,(R u98 Z1829 98),Z3412,Z4125⟩⟩,⟨⟨Z247,Z1156,Z2166,Z3840⟩,⟨Z489,(R (R Z1363 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3964⟩,⟨Z654,(R u127 (R u95 Z1588 95) 127),(R (R Z2959 u123 123) u125 125),Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),Z3498,Z4148⟩⟩,⟨⟨Z310,Z1212,Z2229,Z3895⟩,⟨Z532,Z1406,Z2624,Z3983⟩,⟨Z715,Z1643,(R (R Z3092 u59 59) u64 64),Z4071⟩,⟨Z940,Z2011,Z3613,Z940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
