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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102266258800686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293657) (lf 12953526449) (lf 7584161841)) (node (node (lf 918828892453707914) (lf 131956025983066) (lf 918828892453707914) (lf 918828892453707914)) (lf 8560118009301034123400) (lf 13758980237) (lf 3244303)) (node (lf 99516339658901) (lf 8855234388183685070992) (lf 16443482325) (lf 3539287)) (node (lf 50031738707979) (lf 101717107875993) (lf 121510733455517) (lf 10201096216))) (node (node (node (lf 9597689991) (lf 119858981978166) (lf 9597689991) (lf 9597689991)) (lf 1400995) (lf 1630279) (lf 134156727894194)) (node (node (lf 10671480971) (lf 16644874360) (lf 10671480971) (lf 10671480971)) (lf 11879686315) (lf 62128917192777) (lf 3195173)) (node (lf 100615582834835) (lf 8929061900174174208146) (lf 972895731106496662) (lf 3228003)) (node (lf 8043618172539944263818) (lf 1414162721943142426) (lf 827491) (lf 119857237147676))) (node (node (node (lf 92919001391241) (lf 131953878499386) (lf 92919001391241) (lf 92919001391241)) (lf 56628540153895) (lf 5973352521) (lf 2039929)) (node (lf 114910844690577) (lf 11879702671) (lf 50033618214931) (lf 3408183)) (node (lf 1253401) (lf 12685058197) (lf 119311441764505) (lf 3424633)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1044962122311188646) (lf 10603986974))) (node (node (node (lf 10403045515) (lf 15435874371) (lf 10403045515) (lf 10403045515)) (lf 3825541159) (lf 1486229663507824650) (lf 1999068)) (node (lf 10403111059) (lf 91882494582086001678942224) (lf 1089990970954113170) (lf 3547567)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 121510733439179) (lf 9664225296)) (node (lf 18144022470673) (lf 1581215) (lf 8855486620552901755048) (lf 14362001443)))) (node (node (node (node (lf 1204363) (lf 119858445107246) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 581699) (lf 16175136944)) (node (node (lf 25840603766799) (lf 1876064) (lf 25840603766799) (lf 25840603766799)) (lf 102815948431499) (lf 14027415751) (lf 3375385)) (node (lf 1237015) (lf 63225610002451) (lf 1761367) (lf 3440987)) (node (lf 102814874558611) (lf 136901614280857) (lf 14832803997) (lf 126454038577176))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 10773348927599370633250) (lf 13490512007) (lf 66528306159701)) (node (node (lf 11745353871) (lf 133057014022256) (lf 11745353871) (lf 11745353871)) (lf 12684992653) (lf 14027432081) (lf 3326245)) (node (lf 118208171548823) (lf 7852171315) (lf 118211594469526) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 1908965) (lf 131951865233436))) (node (node (node (lf 900812294652502150) (lf 117660629778496) (lf 900812294652502150) (lf 900812294652502150)) (lf 88859811084653856798556166) (lf 14027399367) (lf 1693419988130136120)) (node (lf 7674638256168252850312) (lf 792729753094504590) (lf 118211795902611) (lf 3359035)) (node (lf 84628054252200188107194376) (lf 11437233557518980268054) (lf 136903762026649) (lf 3187075)) (node (lf 1302559) (lf 12685107357) (lf 66528037642343) (lf 131951999451166))) (node (node (node (lf 13624369291) (lf 119861129461846) (lf 13624369291) (lf 13624369291)) (lf 7046766601) (lf 14698520779) (lf 16376365244)) (node (lf 14161240211) (lf 132503030849705) (lf 7852466261) (lf 3293509)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 120960977617098) (lf 15369109520)) (node (lf 35736342749209) (lf 1499311) (lf 1851594) (lf 786467)))) (node (node (node (node (lf 1006706695) (lf 126455514972206) (lf 1006706695) (lf 1006706695)) (lf 106113677861009) (lf 630857) (lf 64329148424243)) (node (node (lf 87420906365067) (lf 16643981408) (lf 87420906365067) (lf 87420906365067)) (lf 11745452171) (lf 13960298694) (lf 3391773)) (node (lf 47832447000599) (lf 102816485367955) (lf 1540279456911474710) (lf 3318163)) (node (lf 102815008776339) (lf 136901614182553) (lf 1585320401323098192) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 105565599039546) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 14430036103) (lf 136905641320661)) (node (lf 82209907429036952849072136) (lf 3288719399) (lf 132505178579089) (lf 3408169)) (node (lf 118208171532435) (lf 7852236853) (lf 66526963769431) (lf 3506547)) (node (lf 121506572230805) (lf 1548349) (lf 7047274535) (lf 10940039198))) (node (node (node (lf 1812062219) (lf 15369502784) (lf 1812062219) (lf 1812062219)) (lf 127004935774343) (lf 14564335817) (lf 136905641107641)) (node (lf 1812111379) (lf 35737416622097) (lf 133605361377491) (lf 3522875)) (node (lf 101715094462601) (lf 1396146124410372118) (lf 1117012018962530456) (lf 83572547584016)) (node (lf 1288046537603203086) (lf 12953559213) (lf 132506789404873) (lf 11678277678))) (node (node (node (lf 42333143965709) (lf 126458199326806) (lf 42333143965709) (lf 42333143965709)) (lf 11342766217) (lf 14698504331) (lf 3285391)) (node (lf 46731190542357) (lf 106114751766673) (lf 7852433429) (lf 3162443)) (node (lf 50029859676187) (lf 35737953443865) (lf 120410617757850) (lf 136349106503696)) (node (lf 53330676293663) (lf 1581121) (lf 15168258218) (lf 15436374118)))) (node (node (node (node (lf 4764852231) (lf 102266795671606) (lf 4764852231) (lf 4764852231)) (lf 352291) (lf 1876169) (lf 1666395090623021106)) (node (node (lf 96216999387271) (lf 16108003440) (lf 96216999387271) (lf 96216999387271)) (lf 4094009387) (lf 13557612686) (lf 3440927)) (node (lf 47830836371463) (lf 133603213598867) (lf 119311441748119) (lf 3490145)) (node (lf 120409073868947) (lf 33539064487963) (lf 1859683) (lf 102265050841116))) (node (node (node (lf 9740205152083657170950) (lf 12483035194) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1876141) (lf 1646665) (lf 16712114389)) (node (lf 97317584773263) (lf 3154436111) (lf 50033618231379) (lf 3162419)) (node (lf 118209782145159) (lf 16443154611) (lf 66526963769417) (lf 3342709)) (node (lf 121506572181645) (lf 33539064438813) (lf 128108608643271) (lf 105563719991326))) (node (node (node (lf 5033517067) (lf 136352327729216) (lf 5033517067) (lf 5033517067)) (lf 6715398561535624495238) (lf 14564270217) (lf 136905573990584)) (node (lf 10134659219) (lf 62126769446957) (lf 1089990970954121427) (lf 3408193)) (node (lf 101715094446217) (lf 12282388631) (lf 1558296054712647754) (lf 95667175669776)) (node (lf 10671546511) (lf 7084401006900703232156) (lf 136905372803273) (lf 12483584058))) (node (node (node (lf 95118293082253) (lf 14630518874) (lf 95118293082253) (lf 95118293082253)) (lf 15637815465) (lf 6241787981) (lf 3449251)) (node (lf 99516071190675) (lf 132504104607913) (lf 14295916693) (lf 3359063)) (node (lf 32437673615371) (lf 101717107974297) (lf 53332555816989) (lf 95667712540696)) (node (lf 53328528777233) (lf 1441187618913386528) (lf 843823) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (lf 53330676293649) (lf 12953460897) (lf 7583965233)) (node (node (lf 1171471) (lf 133055537627226) (lf 1171471) (lf 1171471)) (lf 1400875) (lf 14832771277) (lf 3522833)) (node (lf 117108525703317) (lf 1466419) (lf 14832803989) (lf 3293529)) (node (lf 87421711769747) (lf 136901614297241) (lf 14832853197) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 12214599734) (lf 10134560903) (lf 10134560903)) (lf 1466531) (lf 12027736542807803314182) (lf 134156727763122)) (node (node (lf 11745222795) (lf 131956831289446) (lf 11745222795) (lf 11745222795)) (lf 12684992683) (lf 53331750363153) (lf 3227941)) (node (lf 118207768879251) (lf 8929061901273685835922) (lf 118761685926038) (lf 3309923)) (node (lf 8043618171440365453450) (lf 12685107379) (lf 860261) (lf 10469769244))) (node (node (node (lf 110511187435657) (lf 133053390143546) (lf 110511187435657) (lf 110511187435657)) (lf 30239724199943) (lf 7047094345) (lf 66528305946681)) (node (lf 6493974569610265067656) (lf 11745452199) (lf 102158438002440724053245970) (lf 3424567)) (node (lf 48932092911641) (lf 16443220149) (lf 136903762043081) (lf 3449251)) (node (lf 8117414157133615939724) (lf 12685107381) (lf 127558852591782) (lf 10604027934))) (node (node (node (lf 11476787339) (lf 16107044931) (lf 11476787339) (lf 11476787339)) (lf 7046766631) (lf 14698520779) (lf 1999036)) (node (lf 12013723795) (lf 97318524526737) (lf 1744981) (lf 3178821)) (node (lf 7969714099905612644488) (lf 66524279136309) (lf 121510733439131) (lf 117657408552976)) (node (lf 35736342749213) (lf 1532087) (lf 9150634525732254580904) (lf 14362632278)))) (node (node (node (node (lf 1335435) (lf 11677728814) (lf 1335435) (lf 1335435)) (lf 88521223381137) (lf 614467) (lf 16174940336)) (node (node (lf 25840603750411) (lf 15435874400) (lf 25840603750411) (lf 25840603750411)) (lf 12550774955) (lf 14027415695) (lf 3424537)) (node (lf 17044108140563) (lf 92487031301390908245950482) (lf 48934106587159) (lf 3490139)) (node (lf 120407060603027) (lf 106115288604825) (lf 14832738461) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 1384611) (lf 127008023060679) (lf 13724904574675183108148)) (node (node (lf 6420178585566483398790) (lf 136355548954736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 846773498580123788) (lf 16174948553) (lf 3162407)) (node (lf 100615582834823) (lf 3825639445) (lf 1777753) (lf 3359091)) (node (lf 85837127663781805736280076) (lf 12550824107) (lf 2007269) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 119859653066816) (lf 1138699) (lf 1138699)) (lf 127005338443943) (lf 14564270279) (lf 1693419987324829752)) (node (lf 7674638256168252833928) (lf 1450033) (lf 133605361361107) (lf 3391803)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 136903761928345) (lf 3219847)) (node (lf 1288047087694594070) (lf 106115557138589) (lf 66528037642313) (lf 133051511095326))) (node (node (node (lf 13624500363) (lf 14362083414) (lf 13624500363) (lf 13624500363)) (lf 89464347826477860678582280) (lf 1794251) (lf 3162371)) (node (lf 14161436819) (lf 106114751783057) (lf 5973385237) (lf 3342661)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 990912328639266970) (lf 126453501706256)) (node (lf 53328528793625) (lf 1499295) (lf 1851562) (lf 1335392)))) (node (node (node (node (lf 2617319431) (lf 131953073193006) (lf 2617319431) (lf 2617319431)) (lf 864779649745649808) (lf 11953940565911115726914) (lf 1666395641519816786)) (node (node (lf 96216999387275) (lf 15435874405) (lf 96216999387275) (lf 96216999387275)) (lf 12550758539) (lf 114362766901390) (lf 3490077)) (node (lf 30238650327059) (lf 133603213615283) (lf 1540279456911376406) (lf 3375457)) (node (lf 120407194820755) (lf 7084382990303170461848) (lf 1585320401323098144) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 12482797626) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 15503777927) (lf 136905641320629)) (node (lf 79724190736521) (lf 3288719375) (lf 132505178546321) (lf 3309867)) (node (lf 118209782145171) (lf 12416622771) (lf 53332287348761) (lf 3539315)) (node (lf 103914386186381) (lf 35738222026805) (lf 6913024071) (lf 95668115193886))) (node (node (node (lf 2885804043) (lf 126456722931776) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 15638077641) (lf 136904835801273)) (node (lf 3422724115) (lf 62126769446959) (lf 120410953375891) (lf 3277117)) (node (lf 119307280507017) (lf 101717107957911) (lf 1117012018962432152) (lf 85771570872336)) (node (lf 87421577519247) (lf 12953559197) (lf 132506789404841) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 131955757547606) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 1679437) (lf 3293443)) (node (lf 10182981059645284720658) (lf 132504104607917) (lf 14564368595) (lf 3260747)) (node (lf 50029725442067) (lf 66524816023593) (lf 1810525) (lf 85772107743256)) (node (lf 35736342732825) (lf 11806208974138999439392) (lf 15168258218) (lf 16107044899)))) (node (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 417827) (lf 1745101) (lf 134706483716307)) (node (node (lf 9731956871) (lf 16241279077) (lf 9731956871) (lf 9731956871)) (lf 3020251149) (lf 1712209) (lf 3490079)) (node (lf 47832447049751) (lf 6863008549520194945170) (lf 119311441649815) (lf 3514795)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 13060754226330580041762) (lf 105563585773596))) (node (node (node (lf 84122371432583) (lf 12483076154) (lf 84122371432583) (lf 84122371432583)) (lf 1876149) (lf 5436416071) (lf 16712114357)) (node (lf 97316510998665) (lf 11879702699) (lf 63227757764691) (lf 3277107)) (node (lf 6715326495144419672198) (lf 12685090997) (lf 66526963769369) (lf 3252619)) (node (lf 121508719730837) (lf 35738221912093) (lf 128108608643239) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (lf 8486285992611741450374) (lf 15638012041) (lf 136904768684216)) (node (lf 10403094675) (lf 35737416572945) (lf 981902380739747986) (lf 3440961)) (node (lf 119307280490633) (lf 12282290327) (lf 1558296054712647706) (lf 100065222246416)) (node (lf 720663361889681550) (lf 1581243) (lf 136905372803241) (lf 12885426211))) (node (node (node (lf 112710479126669) (lf 14630559834) (lf 112710479126669) (lf 112710479126669)) (lf 12416524425) (lf 5436448781) (lf 3514795)) (node (lf 117108257235091) (lf 132503030800529) (lf 14832836821) (lf 3408215)) (node (lf 50029859659787) (lf 136901614297269) (lf 53332555702301) (lf 100065759117336)) (node (lf 53330676293661) (lf 1441187618644951072) (lf 201218144911406) (lf 16643981347))))) (node (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 106115557171377) (lf 132506789224625)) (node (node (lf 17043571204107) (lf 136354072559706) (lf 17043571204107) (lf 17043571204107)) (lf 10994466657705893576714) (lf 14027432077) (lf 3178773)) (node (lf 954862087250813074) (lf 32439284441139) (lf 16443416725) (lf 3359067)) (node (lf 87421711769739) (lf 106115288703129) (lf 121510733389981) (lf 119856968712216))) (node (node (node (lf 11208302727) (lf 12214640694) (lf 11208302727) (lf 11208302727)) (lf 1859747) (lf 14430052551) (lf 133605831098546)) (node (node (lf 10671480967) (lf 133056342933606) (lf 10671480967) (lf 10671480967)) (lf 12685025453) (lf 62128917192721) (lf 3260709)) (node (lf 87421443301511) (lf 1482805) (lf 972895731106496662) (lf 3309929)) (node (lf 8043618172539877081226) (lf 12685107371) (lf 958565) (lf 15369207836))) (node (node (node (lf 110512261243017) (lf 136351925076026) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 5436416009) (lf 1693419988130267224)) (node (lf 7674566190327676371080) (lf 11745452175) (lf 120410953392339) (lf 3506487)) (node (lf 84628054252200188107210772) (lf 9002857885867424759956) (lf 119311441666201) (lf 3506553)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 127008761233574) (lf 15369224222))) (node (node (node (lf 13624270987) (lf 16241279043) (lf 13624270987) (lf 13624270987)) (lf 3825606697) (lf 1679563) (lf 16376365244)) (node (lf 14161207443) (lf 132503030849709) (lf 5973385299) (lf 3195205)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 121510733373595) (lf 119856431841296)) (node (lf 53328528793629) (lf 1532079) (lf 9150666052578913616040) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 11677769774) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 680003) (lf 132506722107568)) (node (node (lf 25840603750407) (lf 16107044960) (lf 25840603750407) (lf 25840603750407)) (lf 11611234443) (lf 14027382927) (lf 3490073)) (node (lf 30238650343447) (lf 92487031319405306755432466) (lf 47834326425623) (lf 3539291)) (node (lf 102814874558603) (lf 136902151184553) (lf 995415378645057692) (lf 133051108442136))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 118210990497927) (lf 13724918087123332661300)) (node (node (lf 1187857) (lf 136355683172466) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 14027399313) (lf 3211559)) (node (lf 118207768879239) (lf 7852204085) (lf 53332287348821) (lf 3391859)) (node (lf 86322065875085) (lf 12550758555) (lf 1892455) (lf 136349911810076))) (node (node (node (lf 1006739467) (lf 12885688384) (lf 1006739467) (lf 1006739467)) (lf 100616656707719) (lf 15638012103) (lf 136905641238745)) (node (lf 1204243) (lf 35737416622125) (lf 120410819158163) (lf 3440955)) (node (lf 101715094462613) (lf 1396146674501828630) (lf 1117012018962530504) (lf 3416479)) (node (lf 1288047087694594062) (lf 12953559221) (lf 108807456308923179341512744) (lf 136350046027806))) (node (node (node (lf 7453250302387237781643) (lf 14362124374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 14698504331) (lf 3187075)) (node (lf 7748434236364146507923) (lf 132504104607919) (lf 7852499029) (lf 3211591)) (node (lf 1269787) (lf 35737953542169) (lf 120960977617050) (lf 131951059927056)) (node (lf 35736342749201) (lf 1433759) (lf 15168258218) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 133052584837166) (lf 1543626759) (lf 1543626759)) (lf 864779649745617040) (lf 1679561) (lf 1666395641519816754)) (node (node (lf 9731956875) (lf 15436914790) (lf 9731956875) (lf 9731956875)) (lf 6862972516324592599178) (lf 13960298638) (lf 3359007)) (node (lf 47830836371475) (lf 133602810945683) (lf 1540278906820018198) (lf 3408225)) (node (lf 102815008776331) (lf 9150449853405433594024) (lf 1585320401323032608) (lf 95667980976156))) (node (node (node (lf 7305658333200028598407) (lf 117660227125306) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876137) (lf 127008023044231) (lf 16443662549)) (node (lf 97316511015053) (lf 3154468903) (lf 1080978823225868432) (lf 3326251)) (node (lf 118208171532423) (lf 12685058227) (lf 66526426882073) (lf 3277173)) (node (lf 121506572230797) (lf 35738222026797) (lf 6913024039) (lf 100066161770526))) (node (node (node (lf 5033287691) (lf 131954281152576) (lf 5033287691) (lf 5033287691)) (lf 127005338427527) (lf 14027399305) (lf 136905574121688)) (node (lf 1812127763) (lf 62125695688721) (lf 133605092909203) (lf 3350935)) (node (lf 119309428007063) (lf 12416639143) (lf 1117012018828214424) (lf 86871082516496)) (node (lf 10671579287) (lf 12685058205) (lf 136904835915977) (lf 12215148598))) (node (node (node (lf 112709673787531) (lf 133055269191766) (lf 112709673787531) (lf 112709673787531)) (lf 12416589993) (lf 5436448843) (lf 3326211)) (node (lf 10182981059645553156114) (lf 132503030833297) (lf 14832804051) (lf 3342667)) (node (lf 50031738724379) (lf 66524816023577) (lf 53332555817045) (lf 86871619387416)) (node (lf 53328528777241) (lf 1441187618913452080) (lf 925799) (lf 16107462768)))) (node (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 811043) (lf 1876181) (lf 133605898215603)) (node (node (lf 10671497359) (lf 16242221170) (lf 10671497359) (lf 10671497359)) (lf 4094042157) (lf 62128917192781) (lf 3522847)) (node (lf 47832446984199) (lf 8929061901273753084066) (lf 118211661586583) (lf 3539297)) (node (lf 6862900449933387776138) (lf 1414163272303001626) (lf 16309346531) (lf 10469531676))) (node (node (node (lf 92919001325703) (lf 15369453626) (lf 92919001325703) (lf 92919001325703)) (lf 1026919682631073954) (lf 7047028807) (lf 16443416757)) (node (lf 114910844559501) (lf 97318524510351) (lf 63228026200147) (lf 3309875)) (node (lf 7895918115861830975622) (lf 12416622741) (lf 103972048106303450790821912) (lf 3375481)) (node (lf 6936696433977169445004) (lf 11658617006051033448476) (lf 127558852821190) (lf 117658348077086))) (node (node (node (lf 10403029131) (lf 14630469699) (lf 10403029131) (lf 10403029131)) (lf 1384489) (lf 8560262142083443769480) (lf 1121530463204868280)) (node (lf 12013707411) (lf 62126769446953) (lf 1089988771796639890) (lf 3506497)) (node (lf 119309428007061) (lf 828762948696850582) (lf 1558296054712582170) (lf 102264245534736)) (node (lf 1318945) (lf 1581239) (lf 132506789159081) (lf 12886237248))) (node (node (node (lf 112711552966797) (lf 15369715802) (lf 112711552966797) (lf 112711552966797)) (lf 15637881001) (lf 14027432139) (lf 3547567)) (node (lf 99516339626131) (lf 132504104607889) (lf 16443449557) (lf 3424599)) (node (lf 50031738740763) (lf 106115288719513) (lf 12839366271999003951132) (lf 102264782405656)) (node (lf 35736342700049) (lf 12953559225) (lf 1974385) (lf 16644333688))))) (node (node (node (node (node (lf 1335431) (lf 117659421818926) (lf 1335431) (lf 1335431)) (lf 88521357631633) (lf 869298094524989600) (lf 16175136976)) (node (node (lf 17043571204103) (lf 827488) (lf 17043571204103) (lf 17043571204103)) (lf 11745468587) (lf 14832738445) (lf 3277077)) (node (lf 954862087519248530) (lf 63225878470707) (lf 9003002018649834406036) (lf 3391835)) (node (lf 120407194837147) (lf 136902151184565) (lf 14832853149) (lf 10201333784))) (node (node (node (lf 13355786375) (lf 15369420854) (lf 13355786375) (lf 13355786375)) (lf 434217) (lf 15503794375) (lf 2007157)) (node (node (lf 11745222791) (lf 136354877866086) (lf 11745222791) (lf 11745222791)) (lf 11879686285) (lf 16174948557) (lf 3309861)) (node (lf 100615985504407) (lf 4094074931) (lf 118761685827734) (lf 3244399)) (node (lf 1286173) (lf 12685107355) (lf 1876195) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 12885450816) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628540137479) (lf 7047028745) (lf 1693419988130267192)) (node (lf 7674638256168252850316) (lf 11745419407) (lf 133605092925651) (lf 3522871)) (node (lf 84628054252200188107210760) (lf 1499191) (lf 136903762043033) (lf 3539321)) (node (lf 8117414157133615890572) (lf 12685107373) (lf 1908841) (lf 126454441230366))) (node (node (node (lf 11476885643) (lf 16643981379) (lf 11476885643) (lf 11476885643)) (lf 3288670217) (lf 13758980235) (lf 1802428)) (node (lf 12013756563) (lf 97318524493969) (lf 7852433491) (lf 3260741)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 120410684874907) (lf 9664462864)) (node (lf 18144022437905) (lf 1532063) (lf 15235375275) (lf 14631067738)))) (node (node (node (node (lf 89070240874630) (lf 15369355310) (lf 89070240874630) (lf 89070240874630)) (lf 106113677893777) (lf 811075) (lf 1990771)) (node (node (lf 9961448974183116652550) (lf 16241279072) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12550791339) (lf 13624729743) (lf 3522841)) (node (lf 47830836387863) (lf 133602945179827) (lf 1540279456911474758) (lf 3277149)) (node (lf 120407060603019) (lf 136902151184537) (lf 53332555800609) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 1482915) (lf 15503909063) (lf 16712114419)) (node (lf 44533509398543) (lf 3288719403) (lf 16174948497) (lf 3309863)) (node (lf 118209782161559) (lf 4094074901) (lf 53332287348809) (lf 3424627)) (node (lf 103914386186389) (lf 846779546229620890) (lf 7047274567) (lf 10603487262))) (node (node (node (lf 2885787659) (lf 12885729344) (lf 2885787659) (lf 2885787659)) (lf 127005875314855) (lf 13490512009) (lf 136905641238713)) (node (lf 1543675923) (lf 35737416622121) (lf 133604958691475) (lf 3506491)) (node (lf 119307280507029) (lf 1396146674501730326) (lf 977398781112287384) (lf 3383707)) (node (lf 1288047087694561294) (lf 106115557073053) (lf 136905372803303) (lf 11677319203))) (node (node (node (lf 1155085) (lf 15369683030) (lf 1155085) (lf 1155085)) (lf 12416524455) (lf 1663115) (lf 3227907)) (node (lf 15944596496403) (lf 132503030849681) (lf 6241820693) (lf 3342663)) (node (lf 32437673631771) (lf 66524816023605) (lf 120960977551514) (lf 133050571571216)) (node (lf 53328528793617) (lf 864793395251757214) (lf 1654954) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 136351119769646) (lf 2617368583) (lf 2617368583)) (lf 319523) (lf 1745097) (lf 1666395641519685682)) (node (node (lf 87420906365063) (lf 16107044965) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 13960265870) (lf 3408159)) (node (lf 30238650327047) (lf 133602945163411) (lf 119311441748167) (lf 3440993)) (node (lf 120407194820747) (lf 1531963) (lf 1585320401054597152) (lf 100066027552796))) (node (node (node (lf 22541666230281) (lf 119859250413626) (lf 22541666230281) (lf 22541666230281)) (lf 1482925) (lf 1035945575462789254) (lf 16443662517)) (node (lf 114908697059469) (lf 3154468879) (lf 1728595) (lf 3211569)) (node (lf 118209782210711) (lf 12148170901) (lf 66526963769429) (lf 3309941)) (node (lf 103914386137229) (lf 35738222026781) (lf 6912794663) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 133053792796736) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 15638143177) (lf 136905574121656)) (node (lf 3422773267) (lf 35737416605713) (lf 133605361344659) (lf 3375425)) (node (lf 119307817394325) (lf 12416639127) (lf 1794139) (lf 10939924496)) (node (lf 10671579279) (lf 12684992669) (lf 136904835915945) (lf 12482723875))) (node (node (node (lf 112710479093899) (lf 136353804124246) (lf 112710479093899) (lf 112710479093899)) (lf 11879653513) (lf 6241755211) (lf 3350935)) (node (lf 86321931657363) (lf 106114751733905) (lf 16443416787) (lf 3162451)) (node (lf 32437673615379) (lf 66524279021593) (lf 53332555817037) (lf 10939990040)) (node (lf 35736342732817) (lf 1441187618913452064) (lf 925743) (lf 16241279011)))) (node (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 1368227) (lf 125358554317000) (lf 134156727894226)) (node (node (lf 11745239183) (lf 16643981413) (lf 11745239183) (lf 11745239183)) (lf 3288702989) (lf 53331750395921) (lf 3178789)) (node (lf 87421443301523) (lf 8929043885775664726162) (lf 118761685926086) (lf 3162467)) (node (lf 8043618172539944263826) (lf 1414163272302936090) (lf 1089997568963535010) (lf 117658213859356))) (node (node (node (lf 110511187370119) (lf 126456320278586) (lf 110511187370119) (lf 110511187370119)) (lf 1368103) (lf 4899528713) (lf 9150688575524852891828)) (node (lf 97317584773257) (lf 11879702695) (lf 63228026216531) (lf 3359031)) (node (lf 7896026205551422750854) (lf 16443187381) (lf 136903762043093) (lf 3408249)) (node (lf 8117288054694580748428) (lf 12953559227) (lf 127558852821158) (lf 119857371365406))) (node (node (node (lf 13624254603) (lf 786499) (lf 13624254603) (lf 13624254603)) (lf 3288670247) (lf 1663051) (lf 16443482301)) (node (lf 14161191059) (lf 62126769446929) (lf 1089990970819895442) (lf 3522881)) (node (lf 119309428007049) (lf 1515577) (lf 1558295504352788506) (lf 105562780467216)) (node (lf 18144022470681) (lf 1581231) (lf 136904835670185) (lf 1335363))) (node (node (node (lf 918828891648401546) (lf 126458467762266) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749897) (lf 14832738507) (lf 3326217)) (node (lf 117108525670547) (lf 7084346957107568115856) (lf 14564368533) (lf 3490135)) (node (lf 50031738707987) (lf 136902151184567) (lf 14832853205) (lf 105563317338136)) (node (lf 53328528744465) (lf 12953559217) (lf 7584161873) (lf 100067235512366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5616a82df1005 0xb543ac82d30ebd 0x204404f876a915f 0x107a458c5f50bee) (w 0x126c24a48b388a2 0x12642248494916b 0x228c2fb8810916f 0x17d42fc88129023)) (q (w 0x1d3c34a48119022 0x72c45cc6d70d2b 0x22f629d87889177 0x22ac446853b0f15) (w 0x23060be81ca917f 0x1252461c0630155 0x231e04f88c58952 0xfec36fc67d0dbd))) (q (q (w 0x229c45e888a9193 0xfec33d86dc917b 0x1d0c3a048cb8d36 0x191c467c6db119b) (w 0x5f441c48d187f6 0x2356228855491a7 0x107a46bc59d0b79 0x1d0c38b48d98a8a)) (q (w 0x165c3a0c74111b7 0x7c42cb48dd8c92 0x21fc0be883e91bf 0x238e34a871291c3) (w 0x1d3c39e48e5839e 0x23a63a786c891cf 0x23b61cf88eb8e26 0x8a437487110d4d)))) (q (q (q (w 0x1afa478c41311df 0x11ac2b448e791ce 0x23d613985e491e7 0x22ca47bc029092d) (w 0x23ee24b88f988fa 0x12a447ec4ad083d 0x2406233841e91ff 0x1ea234ec67d0d39)) (q (w 0x1262481c8810af2 0x46c46049058842 0x1ea2484c1f1120f 0x108424b490b876e) (w 0x12940ff8596921b 0x24460968526921f 0x7c4489c17d0399 0x23ee47d8498922b))) (q (q (w 0x245e0f881ed0ecd 0xc661118319001d 0x1a7c35cc7490d71 0xd2a185c2290616) (w 0x1144293491986d2 0x4340e7491b8892 0xccc18d491d83d6 0x24861518662923f)) (q (w 0xe6c491c8e90dad 0x249e27988f8924b 0x196a129c2530b7d 0x18bc31149298a8e) (w 0xfe445c81ce9257 0xf4c1e48830925b 0xf841ef87b2925f 0x24ce1c081609263))))) (q (q (q (q (w 0x1b7438cc71b0e31 0xfe449bc595126b 0x19e633c86c29273 0x238c2ca46c3869e) (w 0x1c163a787049277 0xf4c0e3493d8e26 0x250633d86ce927f 0x1a5c365c74d0d95)) (q (w 0x25064a0870a9287 0x3a3f3c7e7001d 0x1fac00747dd8fba 0x1f663ec800e8fd7) (w 0x15ba4a2c42f0921 0x23624a3c58308c6 0x24d41fc48d98a82 0x684004819e9293))) (q (q (w 0x107c3f6800e833f 0x1afe3a786be8343 0x1b5a3f6c8cf0c91 0x25361a7894b8d7e) (w 0xd3c4a7c67b0d89 0x16ac33049518d36 0x25563a186fc92a7 0x256628989578d32)) (q (w 0x1cf437cc74f0df1 0x257633c869892b7 0x21da3eac7d5001d 0x257e424881f06d2) (w 0x20ba4b0c583083d 0x258e411881f0a62 0x1a6a4b2c6f90e25 0x151c32c467b8cf6)))) (q (q (q (w 0x21341b488908d37 0x19c435d49679046 0x8f2338c6a5061a 0x104a35dc86f0fc6) (w 0x16ac33147e38dc6 0x17dc2fc85cc92d3 0x8a433b86a892d7 0x104c19588ee8cef)) (q (w 0x1aa631786588657 0x23be2d385ab0c41 0x17ba4b6c0a10fb9 0x1b2c360496f851e) (w 0x25ce317862092e3 0x1c1a4bac59d0bd5 0x25e637d89778e9a 0x109424b497b8ab6))) (q (q (w 0x21cc2e7887092fb 0x92c2e985c292ff 0x140c0dd81069303 0x19405541bb8682) (w 0x15a24c1c4970922 0x12fc43f498588da 0x20fc1db87a6930f 0x1eac1db88429313)) (q (w 0x263646581ce9317 0x21e24c7c7d1001d 0x187a4c8c7a302e2 0x148a4c9c5a70b56) (w 0x96a4cac5410992 0x9cc306425b843e 0x114c2f1499784da 0x195a4ccc60b0c12)))))) (q (q (q (q (q (w 0x12d24cdc5a90b56 0x125c24c845108fa 0x267e03485ee933b 0x26864038531102d) (w 0x12d24d1c2a30bdd 0x125a4d2c4170836 0xb441fd49a78866 0x1cbe3a1872e9353)) (q (w 0x1d3c39549ab8d9a 0x14824d6c6d70e57 0x8dc1ca49af898a 0x9d417f49b18462) (w 0x26d63a686c09367 0x10c424c49b78e5a 0x26ee13e845c9373 0x26f609a8131001d))) (q (q (w 0xfda4dfc49b092d 0x1d2433549c18dae 0x8a4000869f1387 0x271e2e38646938b) (w 0x19224e4c6290c91 0x1d3439649cb8a76 0x2736165860a8e5b 0x24e7c459008d)) (q (w 0x10da335c66d0cd6 0xc424b466d8892 0x274e0c987ea93a3 0x239e1a788e70c95) (w 0x19b624c866d0929 0x27561b383690f1d 0x200a4ebc923073d 0x107a4ecc7ff06d2)))) (q (q (q (w 0x19f436849db8956 0x1b461b589ca8cfb 0x167e11285a70b3d 0x272e03380690be5) (w 0x17ca4eec46b0931 0xfea4efc06300ca 0x189c30a49e186d2 0x2796313866093c7)) (q (w 0x189c4f3c3b10cc9 0x27ae1b487b893d3 0x25824f6c3070c31 0x27be2b489618afe) (w 0xd324f8c4fd0c7d 0x48c29049f39296 0xce4332452191b2 0x25c64b8839a93eb))) (q (q (w 0x27de33383430cc1 0x30a4fcc3070739 0x12ac24b49fb85ee 0x27fe2e8860693fb) (w 0x1bda500c5010ccd 0x1bc237bc6e30e92 0x2a44c746f18e92 0x11ac2b84a03814a)) (q (w 0x281e2e385c0940b 0x1db2504c6390cc9 0xb4c505c81305a2 0x22bc5054a0d855a) (w 0x283e1b588589417 0x149a508c427092d 0x13442b84a13884a 0x285e2178498942b))))) (q (q (q (q (w 0x148c50cc4fb083d 0x125250dc4831236 0x10942484a1d8152 0x25b6052896c943f) (w 0x178a493c9270a4d 0x2886303860b04f2 0x15b2511c4310a51 0x107a512c41f09f6)) (q (w 0x26d43834a278896 0x28a627a841e936b 0x1782515c5350c91 0x28b632a865904fa) (w 0x1b8a3bbc777001d 0x1b8e20980011386 0x199a115c22b001d 0x13f433049c38762))) (q (q (w 0x21a40ba879e945f 0x1ffc1b387789463 0x28d64a485929467 0x126251bc4a50b2d) (w 0x28e605081db00d2 0x244251dc4d10a45 0x140430f491191b2 0x28fe265856d147b)) (q (w 0x1962520c46b0921 0x148a521c65504fa 0x8a2522c5290896 0xe9433146718ce2) (w 0x29264718592948f 0x11fc2b64a4b8396 0x43c0e54a4d8ae2 0x29463a68696949f)))) (q (q (q (w 0x294e22984490b85 0x73a52ac59d0c3d 0xfda52bc34d12ba 0xbe430447ed8fda) (w 0x9c227804894b3 0x144c4b2859694b7 0x1c1e528870694bb 0x29460be855d1182)) (q (w 0x165a52fc8f90bd9 0x298e0e68a6191c6 0x2562532c16f0395 0x299e527810f0a66) (w 0x1252534c42f0a51 0x164a535c06900c2 0x1cc2536c55b127a 0x29be38586130e36))) (q (q (w 0x1bd2538c27b008d 0x423086750daa 0x29d623285e894e7 0xd324a7c94f0dfd) (w 0x29de0e5895d92ba 0x1bf637e88db0b25 0x72a46dca610395 0x298608d895992b2)) (q (w 0x29e612785d30b7d 0x167453dc6350c3d 0x29fe136825a94fb 0x1de2540c1e50f29) (w 0xf243ca4a8383d6 0x104a543c579150b 0xec0b046eb8dd6 0x2a2e1ac85229513))))))) (q (q (q (q (q (q (w 0x3a37fc71b0dfd 0x2a3629180e308de 0x148a363c6e10d8d 0x1242547c51f0062) (w 0x2a4e2108a918936 0x2a5624a802d0921 0x288c21880290931 0x2a664988802952f)) (q (w 0x1d6454dc09d0f65 0x124454a8436953b 0x2a8647181cc953f 0x1652551c3dd1005) (w 0x7c43d94aa5927a 0x1d640f787b2954f 0x2aae08d81ca9553 0x18ac37487110e6d))) (q (q (w 0x25542884aad8826 0x9bc32d4aaf8e2e 0x1252558c5d70b7e 0x10cc2e24a9b9536) (w 0x16f447a85c49567 0x2ad62e7865491eb 0x198255bc02b092d 0x2a0c3d94ab98c5e)) (q (w 0x3c4de81231507 0x80c54c49bd8fa2 0x117c2f74abb83de 0x1d6255fc283157b) (w 0x9cc2f04ac19576 0x2b0e0be855c8bc3 0x2792374c6e90825 0x1d043224ac58ae6)))) (q (q (q (w 0x7c41018a9c8e83 0x181c2ed823c953b 0x11fc24183351346 0x18bc55c86230cc6) (w 0x2b262538a20958f 0x203c20f87d1158e 0x2a144004ac79022 0x104a542c17d02e2)) (q (w 0xfe440146f78dee 0x200c17e87589597 0x1c2a566c1f103de 0x25042ae470b8e36) (w 0x268c0ba845f073a 0x290c3ca823d1002 0x16241d883350746 0x2ae4331857309f6))) (q (q (w 0xc0c318880f0fa2 0x2b3e56386310c46 0x2004568c3e70f65 0x20242bf8ab895a7) (w 0xd32567cac7159e 0x18d45634ad58236 0x7ac1008a9895af 0x2b1c27d866095b3)) (q (w 0x5d45694adb95ae 0x40c2834add82e2 0x126c510881095bf 0x1b243a787130b22) (w 0x20044d08add073a 0xec41d1880b0f2a 0x198433185730b12 0xc0c5678ac7101e))))) (q (q (q (q (w 0x198a364cad70c46 0xa4c18d874f866a 0xd64546800f0bde 0x1b242918a8f01c6) (w 0x2b6c56b86230fa2 0x1b262bf866086b3 0x2b5c56383591012 0x23ae475839c86b3)) (q (w 0x1982546c8cf07ed 0x46c3ff4ac78ae6 0xea41518294959f 0x2b6e217851e95af) (w 0x199a53eca7d06b1 0x203c53e841f08fe 0x18942f4806b15ae 0x1f441ac89750b3a))) (q (q (w 0x1f462e7860686b3 0x962190c2230641 0x16ac31f4259843e 0xc7e111831e8c7f) (w 0xc8a14ac2210529 0x88c18e43238446 0xc6e111831a863b 0x178a2f2c5a90bc9)) (q (w 0x88c48f45e38b52 0x282e1f88a0a923f 0x27c2501c0a11405 0x88c56b49f18b56) (w 0x86610c828494fb 0x18aa142c5a30b99 0x102c23045cd8b4a 0x18ae2d2862c88c3)))) (q (q (q (w 0x130a186c21b0619 0x85c12444c3881a 0x108e20484228493 0x25aa2cdc21d0b35) (w 0x48c4ca462d8b46 0xc2e10d830a92d7 0x24cac40b14e5 0x19d400046738ce6)) (q (w 0x633780008ceb 0x8a2337c69f0451 0x1a8c114469f8d42 0x1a8e35282288d43) (w 0x9aa114c6a70451 0x1b94209426b8d62 0x104e37384128d4b 0x1a422fdc7270bf5))) (q (q (w 0x1d0c34546918e9a 0x1a3638d868c8d17 0x1a0a349c71b0d25 0x1b8434746838dc2) (w 0x1a9e3a4871e8d1f 0x1a7a355c7490d55 0x1d2c352469f8e96 0x1ac639d87208d4b)) (q (w 0x1a82000c73b0001 0x1ca437946a18e76 0x1a8e39486a28dc3 0x1c0a209c7290825) (w 0x1c4433946e58e22 0x1b9e38886e88ce7 0x1ad233fc6d50cfd 0x1b5433a46b58daa)))))) (q (q (q (q (q (w 0x87e10f800e8ceb 0x3a117c22f001d 0x8840074225844a 0x88e111800e8443) (w 0x3a116c22d001d 0x1ec400746d58fbe 0x1bce3f8800e8dd3 0x3a381c7f9001d)) (q (w 0x1e4c00747118fea 0x1c7e3fe800e8e37 0x8f2007c757001d 0x2c11e4007800e) (w 0x36006823c8017 0x8f62d0840f0b35 0x299a2cdc067133d 0x18c4c7472183d6))) (q (q (w 0x10842484727892a 0x1cee365839c8e53 0x88a1a9c353123d 0xfda3a1c00b000e) (w 0x1b7c1fc4749876e 0x1d361f587b28e97 0x1af23abc7070399 0x1cec34b46bd8ce6)) (q (w 0x1e4e363834c8e77 0x28f23d8c1711555 0x13dc31247df89ea 0x7343d947f18c42) (w 0x1fe621088f48feb 0x192a3fec0eb09b5 0x171c467c3fb119e 0x267e30586070596)))) (q (q (q (w 0x2c0068007131d 0xc0c25b8622947b 0x171c11f85c294cf 0x2b5e1df866694e7) (w 0x2b3e49883dd159d 0x2b860998139131d 0xfda571c6df07ed 0x14140e04ae59172)) (q (w 0x2a140b886650f2a 0xc1c53b4ae782da 0x2bae088851095d3 0x2bb62cc86270c25) (w 0x263a577c6e70e49 0x20c4864af180ca 0x2a544c7490d8a26 0x7022b3c56714d6))) (q (q (w 0x12fc4034af387a6 0x2bde31c866095eb 0x18fa57cc4b70a45 0x1cbc38443438686) (w 0x29be537855895f7 0x181a57ec02d0a51 0xd0c3334aff8b8e 0x126c30343438cc2)) (q (w 0x28f64078a3c9603 0x200c581c1fb1469 0xb2c1528a3d079a 0x181c30587950ba6) (w 0x198c241858b0762 0x1bdc2614b058cc2 0x15cc54386668987 0x200418387fe8def))))) (q (q (q (q (w 0x27643254b0787d6 0x2c2e09485229613 0x2c362c4858b083d 0x200c1e98b0f8cce) (w 0x203c0f281f10f2a 0x2c4e2cc86189623 0x17a458ac45f0ab1 0xd642ce84b7162f)) (q (w 0x2c6e15286669633 0x2b7e31a84c715bd 0x164a58ec4fb145d 0x2c741a14b1f95b2) (w 0xfda591c60f1643 0x2b3c4014b258402 0x147c07284de964f 0x2cae2158b298a4e))) (q (q (w 0x2caa596c5d10b79 0x12dc2ad4b2b882e 0x2cc621585bc965f 0x181a599c42b0a4d) (w 0x182259ac44d0892 0x149a59bc60b08a6 0x16742f44b398252 0x192c19685cc9677)) (q (w 0x18d4263861e967b 0x2cf659e8644967f 0x170a5a0c3d3080d 0x18dc3104b438856) (w 0x2a62187c30f168b 0xd6254cc1e503f6 0x2d1e407841f0996 0x17a25a4c3d51479)))) (q (q (q (w 0xf2c0054b4b88d2 0x2d3e24080c4969b 0x26f409a812d1505 0x1d363a689d8937b) (w 0x2a0e1fb89350b25 0x10ac46b84570a3d 0xa8c14a4b5186b2 0x2d56238856e96a7)) (q (w 0x922140c0410501 0x25c0ed4b578d5e 0x1e543ac8125030e 0x2b640fd82030ef2) (w 0x24c440187b303ba 0x171422685be96b3 0xe9e1d3866696b7 0x164a5aec3e30ffd))) (q (q (w 0xedc5814aaf955e 0x2d8621a852696bf 0x147a5b1c6071025 0x24ec0e54b65966a) (w 0x114422b860696cf 0x18825b2cb6516d3 0x263a5b5c6370626 0x13725b6c12d0246)) (q (w 0x2be25b7c56f01d2 0x3640834af98212 0x107a06cc16902d6 0x24e22c0c5850b02) (w 0x17643034b718596 0x2dd6019825896e7 0x16f2583c3e7160d 0x165a5bac5bf16ea)))))))) (q (q (q (q (q (q (q (w 0x150c2934b778a56 0x4c44c74b798856 0x196c1aa8b7496f7 0x107a5bec5bf1562) (w 0xa525bfc5430a7e 0x17542de4b8180ce 0x2cc62ea8b309707 0x2e162a58549083d)) (q (w 0x22ce27d84831165 0x28f21d6c3ad1701 0x18ec32d82a504ea 0x19842e786670c12) (w 0x2dbe5b785689703 0x17ca5c3c9a30ccd 0xeb62b78b87075a 0x15b25c4c38f0cb5))) (q (q (w 0xf4c3334b8b8316 0x2e3e1e38666971b 0x2af21d3c3a7128d 0x166451e8a6f0542) (w 0x2df4313863b04ea 0x2ad430485730cb6 0x2af625f8b810b9e 0x2c1e58389e50c2d)) (q (w 0x2d225c0c3d70ccd 0x196a5a4c6651486 0x2e462ed860904ea 0x28f25c9c04102d1) (w 0xa8417f4b958c76 0xf541eb8a3c972f 0x15e43ca86651733 0x2e043ca4b9b8ae6)))) (q (q (q (w 0x19ba5cec5730af2 0x126c3054b9f876a 0x2b362c98591159a 0x2e8640789611571) (w 0xf445d1c1fb1005 0xcec5cc8a3d0f2a 0x2e9e08681ca974b 0x107a5d4c2010b2d)) (q (w 0x14cc5d44bab8906 0xe0c1bf87791006 0x2eb603c80c29753 0x1882568c1f115a1) (w 0x2cc23fec61f0ffa 0x117c3944baf8b3a 0x2ec603182948e53 0x25145d9c59f0bd1))) (q (q (w 0x15625dbc465176b 0x1be4382850f0e52 0x16162c28a808e53 0x1fd25b1c4a516c5) (w 0x12dc2b8816d03ae 0x1c4c34e86f90a1e 0x2ee604185930e3a 0x24c420f858516dd)) (q (w 0x2a743bc88030a92 0x10842258bb915b2 0x14ac4078491092a 0x10bc2de4585900e) (w 0x2ef627988f29777 0x17bc03183a50529 0x10bc47d8b870cce 0x22cc253847d1022))))) (q (q (q (q (w 0x203c5bf853f176e 0x268c5238bb0977f 0x119433185ef092a 0x2b643bc8549083e) (w 0x203c39487130b26 0x22cc3304bc18a56 0x203c22b864d1782 0x11945888a9a9783)) (q (w 0x1de42a58549083e 0x203c5b1875915b2 0x1ca438985930b22 0x107a54dcbc10a56) (w 0x26542398b63945e 0x156c00e805701aa 0x1c1428785110ab2 0x22cc2c887130df2))) (q (q (w 0x12fc54d849b08a2 0x1f3c4078bbf100e 0x2a6e29588151016 0x1fd60418a030fe9) (w 0x164c38e869d11f6 0x5b456c84d30a2e 0x118c4a387790ad2 0x2dfc2a3853f0b06)) (q (w 0x16125dfc52b101e 0x118c5b7458588d6 0x15244b0841f1783 0x2ef42a74bc38a96) (w 0x2f0c2c284511166 0x203c54d8809177e 0x119420f45859016 0x1bbc20884229537)))) (q (q (q (w 0x35606a8675132a 0x15642ad801d00ae 0x1c14208c5110a1e 0x2efe2c887130df2) (w 0x23c25bdcb7b0f65 0x1a7c35b4bc384be 0x2b8409d42e185c2 0x132401481d916da)) (q (w 0x10bc20f8527092e 0x1ade4078adb1656 0x23de21888f70a4d 0x2bda570c6391459) (w 0x2f1e20f8bc58b12 0xa52570c41715c1 0x107c1508639148e 0x181c30585d90bd6))) (q (q (w 0x11bc35b859f1022 0x155c4078bb7176a 0x2ed604a84988d6f 0x10bc59484f515ed) (w 0x12242f44bb795b6 0x263a5e5cb291793 0x2a925e6c09b012a 0x117c2378559137a)) (q (w 0x2ad44d28bcd0932 0x2ca429384f70992 0x202c56d842f096e 0x230a4dec49b0aae) (w 0x12642f680291406 0x12dc264855908be 0xf622f6c51f0a4e 0x1624523833b07fa)))))) (q (q (q (q (q (w 0x17ac33186591242 0x167c5e5863915ee 0x16142ab86b7137a 0x1f8c37884608d6f) (w 0x1864194862a8de3 0x2c9c28a49bd8c26 0x124424a8421153a 0xc1c0f88ad2964f)) (q (w 0x2ea41c787ff1006 0x184c30c86270cb2 0x109c2398bc695a7 0x2b7424886f10f2a) (w 0x14b45d4c45f00ae 0x1ca42ac855b0a5e 0x2014406880f0e0a 0x15645d4855a9797))) (q (q (w 0x2ea6402880d101e 0x19645d2cba50cc5 0x1754232841f0c72 0x16645588b7d164e) (w 0x1c244aa872f15a6 0x14bc29687791752 0x203c2ca859115b2 0x2ac625f8bcb0e26)) (q (w 0x109c04e8b110f65 0x14b424884950b26 0x2c462ac8ba908be 0x26f258fc533163d) (w 0x1b9c39a8723047a 0x2a744014b278826 0x108456784971753 0x14b42c9850f0a22)))) (q (q (q (w 0x1c244aa872f164e 0x128425287591622 0x2f2c3898ab1093a 0x20144068abd1026) (w 0x2ac62d684bf0c82 0x143c288801d01a9 0x2bb45be40d580ae 0x2f1420f85d50caa)) (q (w 0x14b43ca8b2708e6 0x156c06a8add0a5e 0x1be4382872b0ab2 0x1f3c402880d101e) (w 0x2af62d684bf0c82 0x175424c8b891751 0x11cc5e2841f084e 0x15c56e86f10f2a))) (q (q (w 0x203c2ac855b08be 0x2e8a02bc805101a 0x2f1432c8795071e 0x2df4229841f0c72) (w 0x2c9c56984730b32 0x1de402b87090e5e 0x164458f852f0a5a 0x126c55e87130b2a)) (q (w 0x203440785ad1562 0x205425f8641100a 0x202c2c286b7100e 0xa5431d8a4680af) (w 0x182c150846f147a 0x167c5c885eb0bd2 0x1c1458b4a479022 0x1d6455d85950e26))))) (q (q (q (q (w 0x2044523849b095e 0x205425f80570b3e 0x202c2c286b7100e 0x7bc472859480af) (w 0x2f340ec87590f66 0x124424c849b0106 0x149c35bc10908d6 0x239656d842f09a6)) (q (w 0x2bdc5b74a47900e 0x23ca558c80f12c2 0x2ac255ec50109ee 0x2b4e2358491084e) (w 0x96256ec53315d5 0x196c015826f06aa 0x109c52985d50932 0x14242358ad31562))) (q (q (w 0x161402b8809148e 0x13345e643559016 0x161624a8b6f0ad2 0x17a2523c41b1781) (w 0x2b4e4048ab188d6 0x2bae4b08af7083d 0x15c1aa859f15a5 0x23dc578849680af)) (q (w 0x1eca1aac42f128a 0x5b43fa4ad3839e 0x2bc62c0856e95db 0x2dea588c7351379) (w 0x14a40848029039e 0x1a743828559096e 0x2b642c9871d0e26 0x11bc04188d90ef2)))) (q (q (q (w 0x251424b845f08ca 0x2c5e295880f085e 0x2b3c34e8ae703a1 0x200c3d9870109f6) (w 0x2a7404e850f0a9a 0x1254210844b0106 0x201c295880b0922 0x742114b1f83ba)) (q (w 0x25545bdc5110a1e 0x2df622f85590e12 0x18a435286ed163e 0x12742ff87590c8a) (w 0x164c2c884a50942 0x12fc39487130e7a 0x20342958b17100e 0x15c40b880b100a))) (q (q (w 0x149a58fc5ad102a 0x2b6c217835501ca 0x20040be81d086ab 0x1c0456783db0d3a) (w 0x27428788030f66 0x12542108083153a 0x1bb45be8b898922 0x1d6432286290d4a)) (q (w 0x1294250849d0bfe 0x1c4c39e85930b22 0x201c4d084bf0e52 0x20144068b1f06aa) (w 0x205402b88171016 0x764569449d8b5a 0x1042314c0830212 0x22cc5904411897e))))))) (q (q (q (q (q (q (w 0x279453746a5901e 0x16645e6849908be 0x23d44d284f50992 0x10bc59584b71652) (w 0x202440a880f15b6 0x268425f8bbe8ddb 0x126c35286ed100e 0x1f3c40285ad093a)) (q (w 0x205440480571016 0x2d8a24ec8111026 0x1bb645986a5894e 0x203c58b8a6f88a2) (w 0x2c5e27b866095a7 0x2b6c5948b1f89ea 0x2b4e404842f15a6 0x29bc4078b691441))) (q (q (w 0x10945944b21901e 0x18c24a4b63882e 0x2e8e23785f316fb 0x17b25dfc80f1441) (w 0x1c4c38285e90912 0x1d6420f8abb0b2a 0x2efc24d84af094e 0x2b4c2cf8b2116c6)) (q (w 0x15322f6c809101e 0x2762569cb69163a 0x192c3d9893107d6 0x1c4c39e85c7159a) (w 0x2eca394c7290c0e 0x156406a845f0b5a 0x2aec37c870514da 0x12bc2c887590e26)))) (q (q (q (w 0x268425f87290936 0x202424e85ed100e 0x205c40587cf100a 0xd0a06ac81500ae) (w 0x22cc479849d89e6 0x10944b083ac8bdb 0x11ac4a284910b3e 0x147c07286b68e53)) (q (w 0xeb44b084251236 0x1ca42f688e50b3e 0x2ef22f6c46b101e 0x160454046b789f6) (w 0x1d6440185851262 0x109c5dc8abb153a 0x203c24884950842 0x2f344824585900e))) (q (q (w 0x12dc07489a50a1e 0x2584479856f0686 0x1eca394c46b101e 0x14342b881cf03ae) (w 0xe2286c083096e 0x2c433f837506e6 0x200c16a86ef07f6 0x144400e8acf0846)) (q (w 0x20c55d8bb90a1a 0x109c25684990eb2 0x1a0c37c87290872 0x1c7438986df0d3a) (w 0x16b42c2849b0b22 0x11ac4d088071026 0x20444058057102e 0x35402b880b0bda))))) (q (q (q (q (w 0x1adc46c88d4803b 0x203c4a288e5094e 0x15c5d9846b1016 0xe600e80d508d6) (w 0x107c55e89610cc1 0x1614058c4a70956 0x26845d9846b101e 0x354235801d0072)) (q (w 0x269200ec0571016 0x2b6c59484c9179a 0x4240e74039885e 0x107c26487b314d2) (w 0x203c2548bcd013a 0x2db43bc40578106 0x356295853b0a4e 0xb56325860107f5))) (q (q (w 0x108e5d188f7131d 0x23cc2b784d315d9 0x3a42b3450d88d6 0x159e23588f30ade) (w 0x3a428787f51209 0x23cc2b784b702da 0x2e24560458588d6 0x2a7455182588bdb)) (q (w 0x16f424b82730056 0x3ec076467f8b8a 0x1ca620b858c8d07 0x1f3e16c82dd0ced) (w 0x73a472c6110699 0xf4c33249058236 0xd624ecc7950b0e 0x133c20f4a81884a)))) (q (q (q (w 0x10cc213898f06b2 0x2a9c4014aa3901e 0x962553c3dd07d6 0x119459d4acd8056) (w 0x2ebc59f841f15db 0x2ae2590c59d101e 0x17545d087fd0fbe 0x201c287842111ae)) (q (w 0x167452a84b71642 0x1c4c37c88110c5e 0x19645218ba496db 0x12dc23285ec9713) (w 0x2e841ac841f1012 0x151c2a58549100e 0x2b6424d87791712 0x203c5b685930b22))) (q (q (w 0x18a447d45ed8c5e 0x203c56d8a690a7e 0x2b444014b6d885e 0x11fc50c4ad187b6) (w 0x7944ec83ee9713 0x17b440b49d98392 0x108a2f6c01d1016 0x23d426a845308ae)) (q (w 0x203c2ce8b5111ae 0x17b43208423885e 0x1fe42874b51803a 0x187c3fe84b7082e) (w 0x235c2138b188ff3 0x1fe431386450b8e 0x1c5c37c8705119a 0x1904403880f0e26)))))) (q (q (q (q (q (w 0x2a8a3fcc59d0aae 0x126c5d1867f14ea 0x16743fc85930b22 0x235c22984908b23) (w 0x11ac5a58b47084e 0x29cc325467f8b3a 0x164433f88088ff3 0x742f6880b16a2)) (q (w 0xd7c1a545919022 0x29ce23784948bdb 0x148a58ccbcd131e 0x187a5a3c4d50266) (w 0x2a0428f4b518c62 0x1ff427a8ab89503 0x1674590867f14aa 0x205c00e88110c5e))) (q (q (w 0x190421189a08cff 0x1ff623288c48847 0x164433f84231021 0x1f42211c01d1016) (w 0x47c3bc4591894e 0x231623284908cff 0x1c9a4edc4a713b5 0x107c2f784a711ee)) (q (w 0x2a0426a84c7101e 0x287e2558a1e8e4f 0x295620a8465153d 0x263c2ec846f0e4d) (w 0x2a0426a88f70c0e 0x203c54084c713b6 0xffc51a88028e4f 0x182c33182cb0762)))) (q (q (q (w 0x2dfc3bc84a715b2 0x2a06295880f0a8e 0x107a582cb0514a9 0x2c865b48b1d963a) (w 0x2c825d0c8c90e39 0x2a04295880f160a 0x22cc55c4a818c5e 0xd62540c80f1502)) (q (w 0x107c5d2c66109ea 0x18bc4078b05175f 0x203c2538bae960b 0x2ebe31786550bb2) (w 0x19542ec87271609 0x2c165408baf0c5e 0x28f430582a50cc5 0x201c29987790712))) (q (q (w 0x290c5d78b050e4e 0x205c3178a810cb2 0x1c9e211801d1016 0x2a064c7802b0b89) (w 0x1ffc1b587f9069d 0x42446087b3026e 0x125a3fcc42f14d2 0x107c55184cf1502)) (q (w 0x203c2ce8a751746 0xcd418d4a8186b2 0x2e8e2e98a58960b 0x24c4567890d039d) (w 0x2d765ae8800921b 0x73c404817d0236 0x1244041846b039a 0x2a045104baf892e))))) (q (q (q (q (w 0x2e92540c641101e 0x2a04253841f0c6a 0x2c842934a81901e 0x164c38e869d0c52) (w 0x125c248806501aa 0x12ac20a880f084a 0x2ebc3a646299502 0x1be44868803133e)) (q (w 0x164c38e869d0e26 0x19044d08a810956 0x181a314c629100e 0x12ac314874d889a) (w 0xbf459b46299502 0x12ac24b8a9d1006 0x18a455d87590e9a 0x108c3938a810956))) (q (q (w 0x28a200ec01d1016 0x1c14208442388fe 0x10462c987130df2 0x1cda314c4751329) (w 0x10844df47278dce 0x1d3621984988e6f 0x1c4c34e86f90b09 0x126c40585970e3a)) (q (w 0x161600e85730ace 0x2e2a486c2571565 0x10cc2e14a2989ae 0x13cc26f4a8184ae) (w 0x263c0148a691717 0x25141aa849700ca 0x14fc26f4ba5885e 0x15525d7cbb716da)))) (q (q (q (w 0x26940e281c302ae 0x2f3402d8451150a 0x11bc24c80390fea 0x55e5d2842f1012) (w 0x1fe43348a871001 0x203c47d84f309fa 0x1c74363869d0ae6 0x10bc40b8717119a)) (q (w 0x72c54286688ff3 0x2a3c594810909ee 0x24443bc87f90a4e 0x2ebc407849908ca) (w 0x15cc217871d0d3a 0x19a64058809003a 0x122c4d284df152d 0x55c4c78669179a))) (q (q (w 0x1c7434e8baf174a 0x742b985790f2a 0x23520abc80b1012 0x24445348b6109e6) (w 0x1194237898f026a 0x55c3d98a030932 0x10bc4078ba5175e 0x2d720abc71d0d3a)) (q (w 0x29a2334c913123a 0x19a43d98131093a 0x23640418b7f0ef2 0x25141aa849708ca) (w 0x742b9880b101e 0x2c1c055449d885e 0x2dfc25b88fb0952 0x203c5db8b6d0a7e))))))))) (q (q (q (q (q (q (q (q (w 0x1de246ac42f102a 0x119440787f911b2 0x2b6a3fcc42f0932 0x2a16217852701ca) (w 0x1fe402b89a50685 0x127446a8a8508a2 0x1cac0ab80050012 0x15cc38e87130d3a)) (q (w 0x202c4048807003a 0x200c1ee87fe80af 0x17fc325837506d6 0x1de43348699119a) (w 0x1ecc5bf88d9102e 0x125c04e84650106 0x126c3ac894506aa 0x203c02b8597146e))) (q (q (w 0x2024403842f1026 0x9b42e140579016 0x2e642e9860902af 0x13f456d449d8cce) (w 0x127402b466989ee 0x20242bc87950ae6 0x201c217880b003a 0x3a40708a6880af)) (q (w 0x2b6c5bf87f891ab 0x117c2af84b708fa 0x1a7438287f50932 0x126c2cb871d0e26) (w 0x15c0b688d5174a 0x74404880f085e 0x70202bc8071016 0x11bc14a47f58416)))) (q (q (q (w 0x1bdc3fcc5e90bd6 0x2a5e2cf8a87973a 0x74405880900ae 0x205c23780d480af) (w 0x127401c8bc50932 0x202c21783551652 0x15e43ca8a970a56 0x742b9880b1012)) (q (w 0x2e6a01cc80700ae 0x1cca02bc5d70c9a 0x200c3098a3315c6 0x2e641e98627049e) (w 0x16643338ac70762 0x2e1402b85bd0b86 0x15e43ca8573101e 0x28f413885c280af))) (q (q (w 0x107c31d85d508ba 0x2e7402b8bc51692 0x15e43ca8573101e 0x16f422b88f480af) (w 0x9c62b9834281ab 0x1cfc1fc86010c89 0x200c399872d0dbe 0x27941d883d30c26)) (q (w 0x105c47a85990cce 0x1e542b9880f04e2 0x12fc405801d0af2 0x204c40488150072) (w 0x119402b8271902e 0x202401c84bf0922 0x15e405801d102a 0x17ba1aac7410b2d))))) (q (q (q (q (w 0x12645ce86f71762 0x11f45e3449d9016 0x19045938439093a 0x15dc402880d101e) (w 0x742bc87950aea 0x1cac13885ad1016 0x202401c84bf0e26 0x15c24d8597102a)) (q (w 0xf4c56540579016 0x189c33282718762 0x17fc3018b270c8a 0x1c5c39e85970942) (w 0x255437c86df0e5a 0x108428787010df6 0x15cc402880d00ae 0x15e43ca85750aee))) (q (q (w 0xe425f880b003a 0x204c2d68809102a 0x127637f873080af 0x182436f82cb04e1) (w 0x2e6430985d30e66 0x19842cc86670c4e 0x1e542b98057150e 0x12fc405801d0af2)) (q (w 0x2a5c40488150072 0x15e404880b003a 0x175c138c3910cb5 0x2e745ca8b9a8943) (w 0x1bde405801d0942 0x167c00e8a871015 0x268429987790dee 0xe428480570a56)))) (q (q (q (w 0x2d8201cc80b1012 0x1a54014871316ee 0x1264030850d131e 0x11ac24d84d30ade) (w 0x15cc405856711e6 0x15e01c842f003a 0x16145b78af71341 0x742b9880b08d6)) (q (w 0x15e02b88070072 0xeb2286c4271705 0x167c01c857308d6 0x2a1a01cc01d00ae) (w 0x202c404801d0b3a 0x12ac30340578072 0x186c5cc83590bba 0x15cc54386610cce))) (q (q (w 0x20421acc5790f2a 0xe4404835900ae 0x23ca02bc80b003a 0xe400e857309a2) (w 0x161440343ad80ae 0x125a02bc057075a 0x2ae44d045858852 0x202c01c83ad00ae)) (q (w 0x2aa201cc01d0ae6 0x144202bcbcd1406 0x2bd42af43ad897e 0x125424b845f085e) (w 0x125c2198b188def 0x1cfe405803900ae 0x1ecc0ed8ad90cfd 0x25dc37b816d15ce)))))) (q (q (q (q (q (w 0x107c25f850f0df6 0x10842178427100e 0x203c24a849708ca 0x2e34401467f83ba) (w 0x1cfc33f8741953a 0x1e5401c858f0ae6 0x202c00e88090af2 0x202c01c8ac1102a)) (q (w 0x71c03981a48cff 0x200c08183d30382 0x7240f581f10ef2 0x236459c473f83ba) (w 0x17b2501c42f1343 0x1c340b0823f0d8e 0x263c2af803b006a 0x76c51c845f02da))) (q (q (w 0x144421081090932 0x172c58445ed8a1e 0x1c8c5c286e7102e 0x1864313823d0a0e) (w 0x1be4396873d0c2e 0x138425f85ed0df6 0x1ecc4988a03100e 0x200439f8103060e)) (q (w 0x2b6456887ff0ef2 0x20144068057154e 0x15d42bb858f03ba 0x16b42b988151026) (w 0x19fc25484ad083e 0x7440485790f2a 0x15e407880b0072 0xfbc2e5c18303b5)))) (q (q (q (w 0x17ca2f6c109159e 0x8fc2cc85c50912 0x1b1c39683510c32 0x1c8e28887010df6) (w 0x1c8c5678ba90bd9 0x201c25f8b9d052a 0x1de4400896b060e 0x2a9c56c8ad10ffe)) (q (w 0x163c0ee80570012 0x12a4256841f102a 0x20242bc87950cfe 0x203c4058039003a) (w 0x15e40580391582 0x31c06282771731 0x29ac03981c30bdb 0x1c8e25f850e8cff))) (q (q (w 0x107c24085ed0ccd 0x1094218898f12d6 0x108433f8723100e 0x17b64078495092e) (w 0x2a8a02bc0571021 0x125424b867f08ca 0x742b9803903ba 0x107c31a86608e7f)) (q (w 0x203640784a9095a 0x203401c87410e7d 0x15cc40585790f2a 0x15c5608811003a) (w 0x15e40588090072 0x5f43d9811f03b5 0x10cc37b898f02da 0x1bec4bb8a97092e))))) (q (q (q (q (w 0x163c0ee85ed0cfe 0x12bc40a8ad90ef2 0x1e5402b8ad11002 0x742b988090af2) (w 0x58a2f6c80b0072 0x3841c7838513e2 0x71c0e084070166 0x3dc1e982fd0cca)) (q (w 0x17b454e8bcd1006 0x15e43ca81dd0ae6 0x2b643bc801d1012 0xd6440580570072) (w 0x202402b8abb0eb2 0x15e405801d0072 0x15c00e85730acd 0x24c455e89d88167))) (q (q (w 0xd66407841f154e 0x15bc08f846d131d 0x7c40c381db16b2 0x12b41ac880307de) (w 0x2a9c0ee80b30952 0x15c56c877915a2 0x202c01c801d0ae6 0x62c07b8af28167)) (q (w 0x2cc54e8bcd1006 0x1de40ee801d0ae6 0x202c02b803915b2 0x202c01c8a990f2a) (w 0x7601c880b1582 0x145201cc3cb0379 0xe7a02bc55912f2 0x109428f40b39282)))) (q (q (q (w 0x19622b3c4d106b3 0x22cc32a45ed8c76 0x43452b467f8cc2 0x1cfe31b86648def) (w 0x1d0622b82790bc9 0x156a3acc48100fd 0x39410f479582ea 0x10c42934801805e)) (q (w 0x15e41e487969013 0x203614885ee9017 0x203e1ba8ba10b2d 0xa7c23d84eb0655) (w 0x9960d581a904ca 0x208a195c1830fa9 0xdd4417481383f6 0x263e2ce85f2902f))) (q (q (w 0x23ea4ecc5791045 0x288c218852709e6 0xcae0c2832a9407 0x28ce29d83751505) (w 0x2a0e0bb81790ce9 0xb3616682cf0cdd 0xfda167c57916bd 0x28221b6c3b306da)) (q (w 0x12c43054a878b12 0x231e23288c6952f 0x209c006800b0fa9 0x17dc16387fe9533) (w 0x17d441485c3092e 0x112c22b8b691056 0x15e45364a9d88a2 0x2a660038a989547))))))) (q (q (q (q (q (q (w 0x2a9e27e84f30c3d 0x2c72554ca75083d 0x2aee4138a9d118a 0x2aea560c3ed0f69) (w 0x2b2e4138a9d0dda 0x20ac2fb83ed0ffd 0x16745534acb9596 0x244c04188fa95a3)) (q (w 0x1c744b7869d1032 0x17dc0f78a370ffe 0x129c254882b0eb6 0x14ac413841f11f2) (w 0x2b2c3da8abb153a 0x2b2e2fb87fe91f3 0x129c3ea882b014e 0x23ec20f806101d2))) (q (q (w 0x1adc23588f30ade 0x209c55d88b3153a 0x208447c882295b3 0x2aec4598a2f15b2) (w 0x84c0b048f9904e 0x28be05184988427 0x129c20f84f31309 0x28c24a88b3153a)) (q (w 0x167452f4985904e 0xa4435b88f309ba 0x20ac2fa8829085e 0x209c24a88b3130a) (w 0x2616051800911f2 0x237a52fc4f309b5 0x206c37c88230e26 0xfb41ef87230f6a)))) (q (q (q (w 0x1084295859d105a 0x23e4217881f0936 0x17d441482910be6 0x1a944c288211056) (w 0x2a7441384951166 0x17ba352c46f0146 0x26162378b7d08de 0x1ffc2fb882b0dda)) (q (w 0x1a9654e88270d4a 0x1bb62f782bb0c15 0x17e441587ff094e 0x2aee23288290bea) (w 0x129c56cc5b90c0d 0xb1424a4ae394ea 0x12fc4bd4ae78bde 0x1194573497b8e46))) (q (q (w 0x2b8c41585f70ffe 0x237a573c8f91576 0x206c391896592ca 0xfb41ef88210f6a) (w 0x208c59d882d16de 0x1ffc573849b1166 0x207c571882b0bee 0x106c2328abb085e)) (q (w 0x23e4210852b104e 0x23040f8857c9577 0x265437081190e1e 0xe7c23b805908c2) (w 0x206c0be897b0abe 0x69c1e483d31032 0x19f434e84bf0fa6 0x1c8c37d89770e02))))) (q (q (q (q (w 0x27644bd457d8762 0x3342be879702e2 0x17d441484330faa 0x207c59086651056) (w 0x1a9447c84210a56 0x208427e84fb09c6 0x2a7455d841f0d6e 0x20aa271c82d104e)) (q (w 0x20a42fa857d9642 0x23e4271842f0d4b 0x138e56088271576 0x138c3ff85f70af9) (w 0x1a92271c8271576 0x2aec20f84e315a2 0x15a2271ca9d104e 0x19922bec56f01d2))) (q (q (w 0xf843da46a587aa 0x7bc387c81b0dc3 0x270c1fc48f98406 0x276612585be92f7) (w 0x164a54ec2bb0bd5 0x24f42ac4abb8ae6 0x157c4bc850e927b 0x154420b85529583)) (q (w 0x154e3938b3c8aa3 0x208a393c8271531 0x70254cc7b503d6 0x9dc52d4ae38312) (w 0x2b8a52dc0c5018e 0x36c0e340fd81fa 0x2543ea40db8386 0x115c20f4ae38136)))) (q (q (q (w 0x2bce152860a95cf 0x6fc0e082a900fd 0xe141c5872695eb 0x2c1e0b881cc95ef) (w 0x2c264a38427083d 0x124a58cc1f90f21 0x125a249c4310136 0x15b2593c4310136)) (q (w 0x12ac2484b3992c2 0x184c4db834e967b 0x195432d862706be 0x147c40085269693) (w 0x8c4172899896b3 0x275e4eb83f896bb 0x149a5afc94d07f5 0x4d43f54b6d9716))) (q (q (w 0x2e0e071822296ef 0x15c42b784f51755 0x187c19c831a972b 0x249c24b4b998c4a) (w 0x2e6e2688624924f 0x134430f83390c49 0x2e7418d8624973b 0x29345124b9d89a2)) (q (w 0x29361b38b5e944b 0x16f42e2827304b1 0x2e960c281da96bf 0x2ea61db81f707f1) (w 0x149a5d7c0f702c9 0x2ec62188a2309e6 0x269a4e9c19713a5 0x29145124bb3814a)))))) (q (q (q (q (q (w 0x161c3d14a258a46 0x2ee622b85c2976f 0x1dde3c181310eed 0x2e525dec42f0b89) (w 0x2efe24c84950892 0x185a5e0c42f16bd 0x266c4504bc5860e 0x2f2e24184b4978f)) (q (w 0x22525e7c3070695 0x2f462d385a91776 0x10bc50b892714d1 0x13cc28b88fa924f) (w 0x103c2d089c48a2f 0x115c22685268b43 0x1b5c35f834a97a7 0x27d619a89f497ab))) (q (q (w 0x17125ebc27702cd 0x17a25ecc02b005a 0x161c2b74bdb891e 0x137627a84dc97bb) (w 0x27f2122c2451115 0x132c59c49fd8852 0x173c2df4bdf883e 0x2ee62138bb897c3)) (q (w 0x3be0b980ef0351 0x247c0b9c3ab0bd5 0x5cc31043ab8cb2 0x2b9c32b41738c5e) (w 0x5cc18d891f0476 0x188430f80eb0756 0xea418d41738c5e 0x198c23f83350be2)))) (q (q (q (w 0xf1c33143a98cc2 0x247c19985a90e86 0xcce32c8a430caa 0xea41998aa702e5) (w 0x18bc310861f01d6 0x916122882282e7 0x32a199c11b0a21 0x7bc3af43a980f6)) (q (w 0x26321d5c84d0f72 0x245c1d545f1821a 0x295a573c1dd0196 0x1c3814be38236) (w 0x1f625f2c89d0016 0x3441e800b000e 0x2f9e2b986668fb3 0x1f14003800b0dd1))) (q (q (w 0x18fa5f4c7c5001a 0x1f725f5c6630a02 0x2144003800b001a 0x6440ca87dc97db) (w 0x2fc6219803497df 0x16fa5f9c59d0b89 0x2fac5c74bf58b3a 0x13d426d4beb878e)) (q (w 0x2806500863e97ef 0x17aa5fcc03f02c5 0x15e43cc4bfb850e 0x18bc3314bfd9072) (w 0x1bf637e83ac97ff 0x30c06484850101 0x300e2cc85c49803 0x2fa25eacbd507e9))))) (q (q (q (q (w 0x2eaa602c2e905ca 0x115c2f04bab8a02 0x15ba2f0c6570cb2 0x1822603c471031e) (w 0x26c3744c0984ea 0x11244cb4c0b812a 0x30362ee85bf0b7a 0x303e17a82fb17d1)) (q (w 0x844608c04302c5 0x19a633489da9827 0x2eae3318bab0ccd 0xd5260ac5cf0c11) (w 0x189c33487bd0a62 0x2bac33087cd1332 0x276c253849b0afe 0x18242e387c10f8a))) (q (q (w 0x157422f89a28cd3 0x5d42ca87130e0a 0x19a43df8c178af2 0x8c43aa81f70f82) (w 0xf5c3c882a50936 0xf441e387b70f72 0x19a63e284ab1756 0x67260bc1fb182d)) (q (w 0x25ac2b48b3900d2 0x14c429d87bd0eea 0x1f1430485c706aa 0x198427b86270f9a) (w 0x305c3df8aeb0afe 0x12c43e0841f03f6 0x1edc3c887b90cd2 0xf1c1eb82a507a2)))) (q (q (q (w 0x1f1424d84ab1756 0x18ec1e1866286ab 0x2ce645986068cd3 0x305e2ed87c51722) (w 0x1c64580cb010b2d 0xb2c3044c198dba 0x7ec60c83f91837 0x199c1d883c90f22)) (q (w 0x305e60b85db0a56 0x1f0460b83db0f71 0x305e3348be91722 0x130a60cc63b0ca9) (w 0x11ec07884410a66 0x6a42ca8593060e 0xe743ca80ef0356 0x23a438286910e32))) (q (q (w 0xfdc36b86d90dba 0x1efc3c883b702ea 0x19942b98961161a 0x1dd43da87c10402) (w 0xe1c1c4837b0f72 0x1eec3e2835f0676 0x19642ec863b0f86 0x2e445f4863b1832)) (q (w 0x1982077cc170f6e 0x273416740f18c9a 0x1e4433183cd0f72 0x258458688b30f7e) (w 0x19345f487c101e2 0x1edc3e285db0bb2 0x3c6077852b182e 0x3c407787c51671)))))))) (q (q (q (q (q (q (q (w 0x80c4a4859688f7 0x1f145d583b10f82 0x1ee4228849b0a56 0xb2c60782f90eaa) (w 0x3bc5f486090c0e 0xcec32b40ef81e2 0x11ec077863b0cca 0x12cc20f40ef81e2)) (q (w 0x11ee16588c881e3 0x194c13e84570bc9 0x2cec0358a7c8c9b 0x112c46b465392ea) (w 0x175c2df48c988ae 0x29f62fb87c89293 0x133c374846f1675 0x109c576841f14f6))) (q (q (w 0x29ee2ce87c50866 0xa345af830f17d1 0x171413980030522 0xa3653d88d70b3a) (w 0xc4c37482550529 0x18dc30f862101d6 0x29ec2ce85c5046e 0xd54305428d851a)) (q (w 0xa8414387b314fa 0x1714139828d17d2 0x17ac53d88d70b3a 0xd6c293428d8b3a) (w 0xd5623584948627 0x1e1a1adc4530bc9 0x224230fc5310a6a 0x187e30f878f0a66)))) (q (q (q (w 0x21dc435853b0f05 0x14cc447461f8c3e 0x14c442c47b38f1a 0xf3c1e58be894f7) (w 0xbe41798be895db 0x305e14687ca9723 0x12fc1d6849d0c31 0x2e9e0ef8ba69833)) (q (w 0x10742d4854f0ca9 0x1bd260ec4190b56 0x113c02346b58d6a 0x1d5410187c0983f) (w 0x18dc3524917922e 0x2b2e565882a9843 0x20aa611c2fd05d6 0xbcc3934c258bee))) (q (q (w 0x2b2c31d8c2785f2 0xf7c20084e30cb2 0x1ffc6138c249597 0xbc417b8726984f) (w 0x309e1ef8c269853 0x5aa615c023008d 0x246c40f4c2d8202 0x1e5a617c109021e)) (q (w 0x5bc4108c318b0e 0x5a43bd4c3382fa 0x30be22a8109185e 0x7943bd8c2d0f2d) (w 0x11546178b6703d6 0x22cc6198bab0936 0x20641ff8401104e 0xf843da8c2707b6))))) (q (q (q (q (w 0xffe41185730806 0x1574041845f0929 0x1c4c34e8705039a 0x108c24a4c2f8e3a) (w 0x73408480830a46 0x125261ac8270396 0x12c3784c378106 0x148c5478123045e)) (q (w 0x156c2ae84b708ea 0x1dec61a869712ee 0x14ec4b185390a6e 0x207461785930b2a) (w 0x1ed4613882f104a 0x2b2c411857307c2 0x25844104a8f87fe 0x2a82547c827151e))) (q (q (w 0x14ac5c48593186e 0xf843da8827151e 0x2a3e1ff88230ae6 0x149c4c180e515c5) (w 0x109447b84970a3e 0xf7c2c9852b12c6 0x2b2c411857307c2 0x43c3bd4aa187fe)) (q (w 0x112c227881f02d2 0x4240418497084a 0x1c7434e81cb039a 0x1ed42008a8f1542) (w 0x30cc1ff840307c2 0xf843da83db1032 0x7bc611875a87ff 0xf843da882307fe)))) (q (q (q (w 0xffc4fb8c2687ff 0x100e2288baa87ff 0x24e61db81fb1271 0x2a3e5c283891859) (w 0x2a8608f81250fa9 0x178c22b845b02d5 0x178e02f875888af 0x2b3a1ffc3dd07fd)) (q (w 0x27c5e6475987be 0xdf61be8af69597 0x302a1d5c9170755 0x49c5504acf813a) (w 0x1b2631a86c89543 0x1d0a07ec3c101f9 0x12ac5b94743801a 0x2bde11c8b5c95c7))) (q (q (w 0x168256fc54115bd 0x8dc5f5421d843a 0x130e20684c28b43 0x1bc2570c41d15c1) (w 0x72457346f18816 0x17864cd85e095cf 0x2b7a547c23b151d 0x150c5b14adf8b12)) (q (w 0x28ce1008a3296bb 0x23a1d3c583074d 0x1f62000c0010d02 0xa457e408f907a) (w 0xc002819c8d03 0x20f62358bbe8fb3 0x195a57ec5a90c11 0x18bc2f04b738c5e)))))) (q (q (q (q (q (w 0x108422f8ac08bc3 0x7d43cd4bcd892a 0x16fc5ad85e497d7 0x308e1e886ba9817) (w 0x2cec03582a10529 0x28c3744c2792ea 0x3438f4c2f814e 0x30ce45080070016)) (q (w 0x30d6001846f0cd9 0x30de43c83ad10d5 0x198a61cc4f70a45 0x341124c3b9402) (w 0x30f62d380070016 0x1b4a61fc00d043d 0x29c3a646d38d46 0x310603086e88e9b))) (q (q (w 0x148c294844b1431 0x281e2108a069887 0x311622984510cb5 0x1dd2620c0291881) (w 0x1cb430a4c47825e 0x312e2fa87c69893 0xdac29a811111cd 0x3136183834c91cf)) (q (w 0x1dde28481350eed 0x313e00680070441 0x314632d84030c19 0x314e11a82f90bb6) (w 0x31463208bc718a1 0x31442ec8bab0c15 0x1e82628c641178e 0x173c5ba4c5582de)))) (q (q (q (w 0x316611085ea98af 0x30f4006800b000e 0x198c2d5863b18b7 0x314662882f318a6) (w 0x316a51ec3df1479 0xf341e88641178e 0x1cbc34c4bc798a2 0x314e2ed860898a3)) (q (w 0x31525e3cbc705f2 0x17e43794c5582fa 0x317e2fc889498bb 0xe341c38c5d000e) (w 0x317c0054c61978e 0x2f1c1c3838d18c2 0x16a4202860898bf 0xe1c1c68c5f001a))) (q (q (w 0x342d58663178e 0x2f1c1c6838718be 0x30f41bf82ad18ae 0x28f45e38387071a) (w 0xdfe5e3838d070e 0x18241c6c64f0cc5 0xdfc1e882f3178e 0x46c086878286ff)) (q (w 0x193e0848522880b 0x2c00680070fd5 0x70402e807e947b 0x5f43c84bc7838e) (w 0x5c43cc4c5782ea 0x1dec087881e98bf 0x7ac3b34405880a 0x2c0074c6183ce))))) (q (q (q (q (w 0x28f64448a3c98c7 0x2c00680070de5 0x345f24c65912a 0x319e257860c97cb) (w 0xd3a634c4d11449 0x5bc5d34c6b8236 0x31b614585ea974f 0xfda637c8b91555)) (q (w 0x882638c36703d2 0x702639c123025a 0x2632243c1bd090e 0x27da63ac2d10112) (w 0x12fc5e24c778ae6 0x31e64ed8606978b 0x107c53a85b91189 0x31ee4ed8c7913fe))) (q (q (w 0x31f62d585a90ca9 0x22be50688af10a9 0x203a059c0b30ab9 0x1e0c43588770c3e) (w 0x24e4586879e901f 0x198249cc86f0ae6 0x15cc43789db157a 0x1c642ca857910d2)) (q (w 0x126c1d883f90dba 0x21ac25787630406 0x2240e64a0d8f3e 0x2243de4c7f82fa) (w 0x2ace12a8ab29903 0x320e1e383c30d75 0x21c2642c96111e5 0x26c4d34c878b3a)))) (q (q (q (w 0x1aae35582489913 0x25d200dc01b0cde 0x11ac2be4c8b850e 0x323e2368800991b) (w 0x2522648c46b1529 0x11942f749498496 0x325623485ee9927 0x136a64bc1f110d5)) (q (w 0x74264cc6250fe2 0xe1c32c4c9b9286 0x45c3354c9d8c66 0x328614182c8993f) (w 0xd241cd8083047e 0x1a5435f88e9039e 0x2fd44384ca38dae 0x9e413688730bea))) (q (q (w 0xf5c35d4ca585d2 0x176c4394ca787aa 0x32ae2e986089953 0x32b63338b371619) (w 0x21cc2fa8c8b10e1 0x271a645c86f195a 0x21dc4af89c78c4e 0x32b655c86610c12)) (q (w 0x1b5c3828b2f0c45 0xd7c43483fb02fa 0x19941a285730b0e 0xb9435d86370202) (w 0x2cbe6528ca70596 0x130a153c2a70379 0x2d6a261c4e508ea 0x32be438824b0b3a))))))) (q (q (q (q (q (q (w 0x182a658cb3712c1 0x2e143308cb38906 0xd7c4af862f0cb2 0x32946534cb590de) (w 0x18bc3688876996f 0x161c65b86650c4e 0x1a5446688c110d2 0x21ac1fd86d70db6)) (q (w 0x2c9265bc2cb06ce 0xd9c4358ba71172 0x25cc6054b25876e 0x21cc2fa88710b3a) (w 0x20d415f8ca5165e 0x21c2597c7bd1092 0x21cc2e385c913b2 0x186c43b8cad0c8e))) (q (q (w 0x15b433086270c5e 0x17260b6817d10d2 0x21c42fa860910e5 0x328230dc24b04e6) (w 0x1a540e6839f0106 0x161c43449d991d2 0x23344ec817d0b92 0x21241fb86d70db6)) (q (w 0x21c22e4cca70c36 0x2dcc43985d70bea 0x17241af895f196a 0x11ac2b745c9994e) (w 0x32860b6817d10d2 0x1aec30d8cad93b2 0x130a65cc6650c6e 0x23042ad8ac30226)))) (q (q (q (w 0x1654434843902fa 0x15cc2c38b0d0b26 0x1a5438287191972 0x21b41fb86d70dba) (w 0x130e645860f10de 0x1964332854b1619 0x130c1af895f0c5e 0x212440f886f0b92)) (q (w 0x172602180c88987 0x20c24d87630416 0xfec0e68595015e 0x1c1436f869d0e26) (w 0x17d46574cb98e1a 0x18dc35d8b3710e6 0xd7c32c895e995f 0x29b42ad852b1972))) (q (q (w 0x5f46578623096e 0x15cc2c38b0d10d2 0x130c1d88c8b0cce 0x130e435884910de) (w 0x5b40be856f10d1 0x20d459784c29917 0x1cfc35d44c38f7a 0x32dc3de473f994e)) (q (w 0x11ac4344b2f903e 0x1a544ec88c11916 0x329c638861b0dae 0x1e0c20288350762) (w 0x10145978667103e 0x2cbe41a87830f7a 0x164c25b892b0c3d 0x1a544bb87130ab6))))) (q (q (q (q (w 0x21ac0be88c10d2e 0x2cbc2b9858710d2 0x212441a84c3080a 0x15e43ca44c38f7a) (w 0x321e2fa8c86965f 0x1f8c079857b0351 0xc14029866b0d0a 0xe741cf8113022e)) (q (w 0x23a43488a65039a 0x14dc36b86d90d2a 0x257c3f683f70a72 0x1984313862f10ee) (w 0x207c3f0886d10b6 0x5040b78849076e 0x130c41a879f10d6 0x1acc10c45378f7a))) (q (q (w 0x14c14d86730af7 0xe7c0d58113022e 0x23a43488a65039a 0xfe436b86d90d2a) (w 0xedc15687e110b6 0x212440f82cb02de 0x164a359c5730f7a 0x1a1443580f309d6)) (q (w 0x45c02683050cd6 0xe740d581a90226 0x1a4438c8a65039a 0x1b6436e869511d2) (w 0x21cc65a83f70dae 0x1f8442d8621190e 0x5bc42483b7103e 0xaaa079c5730282)))) (q (q (q (w 0x186c0d586bb00de 0x1b644ec86910586 0x197c4af83f70dae 0xedc079862f0c6e) (w 0x1acc2b9816f1092 0x130c3cf87bd0a6e 0x2c943c1406f906a 0x20d4261879f00de)) (q (w 0x1be3de8849103e 0x6a079c4e70c55 0x246462685b104c6 0x21b443b895f0c8e) (w 0x207c43a83070fc2 0x6e42483b3076a 0x16fc13c8b810d75 0x166411f85b510e2))) (q (q (w 0xe8402981cc84c7 0x44c08b821d02f2 0x2f3c1a88365043b 0x185400d863b04c6) (w 0x1cac46689e70c4e 0x1b6c34a86bf11d2 0x207c43a83070dae 0x6e42483b3076a)) (q (w 0x1854131821d06a1 0x1a5435f88e90e56 0x28da10ec875060e 0x21cc32d87630a56) (w 0x21ac174827905ce 0x8743898b810d76 0xd9433286270c76 0x6c1fd835f12be)))))) (q (q (q (q (w 0xec416582ad103e 0x1ef442483b3076a 0x23a4650839c8037 0x6c16583f90dae) (w 0x21d418387bd1092 0x314c653401b903e 0x14ac25086ba843b 0x180c43888df1702)) (q (w 0x195c65482638bea 0xfdc1fc835f12be 0x186c65686d70e26 0x21243528665194e) (w 0x12dc2b688688587 0xe7430b816d02fa 0x199a182c8e90e56 0x18ec1318873043a))) (q (q (w 0x1c4c1fb83f912be 0xb0c31383050dae 0x207c43a83071092 0x270c10ec86b106a) (w 0x1bc3de88350036 0xb0e15185ea84c7 0x18542cc866707b2 0x257c33086270c76)) (q (w 0x1b5c366872f07ee 0x21d4183839d11d2 0x1e7c1db816f103e 0x98c182c8351092) (w 0x1cfa131c06f0f7a 0x1e7c00d8b81194a 0x1b5c474839d02de 0x1ef442482cb07f2)))) (q (w 0x28a41ea831a8037 0xe740be88690cce 0x257c1fb86d711d2 0x2ae41818849106a) (w 0x21d843a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163421989087055435124835434502),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,2453373285449616604563169453555036395873386528),(14,1425454),(28,58337349238422802915295372),(43,27808651550416138681237526),(55,40379641283047197948538549767498285088),(71,837768498281513018),(88,132506453762257),(89,27808651491857247890653210),(106,74962256293719262833090758),(108,534854176828936409132123234440),(109,8117414157133615882380),(119,1121528809910419486),(120,8892357580805304320145),(121,1675405039931908148),(126,8117409665079062012051),(171,1044962120431968425),(185,136905506963638),(207,981886983952629915),(208,7822338331537795268742),(221,121508719665298),(265,3894678253593903689401101198688392),(268,1342097980676988938),(270,164643094154476944916490924879725288097835220918861855),(271,91819019944070),(272,94018043199622),(273,98416089710726),(274,124804368777350),(276,14905419600110310195234),(277,92918531571846),(278,95117554827398),(279,99515601338502),(286,23757373539),(290,1035927976296177703),(292,10847144907794660253702),(297,1044962122311065775),(300,819750800968704134),(301,1035923583082487942),(305,299484043633996306955797335811627772723232),(306,212523165492200682788326650029407069528578917757329434),(309,125732122414916735919767560),(312,1121523865060974745),(320,70124486732194071539032209),(322,13282160193960348811304),(326,133606166216734),(330,837765199746654346),(339,56826044448500371395133588),(353,15168151725),(358,117269494144196338226946082),(359,29319808829428677921341469),(362,931027628072796158036596424736),(368,2271877479334687806636249575604240),(386,40213609532502880639326228145787633695),(389,282280554095039643588122443794),(390,11289920815357093109778),(391,133605830877365),(393,972895730301067431),(396,1094477525801844870),(397,837769598330101906),(398,1089973376620331187),(399,1089971177462849682),(400,1089973376486105234),(401,1089973376620322962),(405,6715331001493094449206),(409,12617969311018801094687),(417,136355683991764),(425,837771247530205330),(426,14698545294),(428,118761685926089),(429,1117024664621293736),(438,11806208973589042167833),(446,869296444452053046),(447,16712081601),(454,136904835563705),(467,14698520763),(468,62871706577752443885592712),(469,105563720646689),(470,12618090910408166268950),(511,12953460790),(513,125358889902268),(514,963870386016215063),(520,19109721485375914416294164928141738016),(521,14794739153262386675778),(529,1026942225236975816),(555,614088687900872197106937569428),(560,181424519471114),(573,1950155949793017888),(579,7564011834922329391252),(585,968388282651123847),(590,3039575),(592,1121523315305160857),(622,1089992620221554834),(625,14564114486),(646,136904701657289),(651,1026940026482221198),(656,68916704763853643288092819),(680,136354006220952),(681,62476170255734852596722090179832643650),(691,1094495120471548105),(701,1819479541178261514),(702,120960977551507),(704,1026942225773822109),(706,114362699333767),(712,136905372786893),(717,1269899),(719,16242229475),(720,136355683721389),(740,62871559003799853940744334),(741,5903674262249538740366),(742,1675403390463148084),(752,9187573055373639614631),(753,111611974123661),(754,1117024664621220008),(758,136903694680245),(760,160949132097932079029763121166),(765,217710819328046),(783,136353804386393),(788,2988710328605905862662),(790,1621353595046060072),(799,1117027414004367540),(806,131957033476281),(807,118761685925911),(809,1094501715729080494),(820,16711639221),(821,14351864145614343323654),(822,1035945575596540038),(823,14315123789751604543522),(824,2312442300355490579888528234397714),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,3449143),(829,3514655),(830,3547451),(831,1121530463204966609),(832,118211594018951),(833,64383048328715367900954771),(837,3449113),(838,3514649),(839,3547417),(840,3416349),(841,3514653),(842,3383583),(845,1121530462063755417),(846,3547423),(847,14499591230488700059682),(848,14647165183078376472610),(849,14794739135668052885538),(850,134155184021661),(851,3187043),(852,136905506881720),(853,14352026281799475060742),(856,3252579),(858,2711851),(859,14698619093),(860,3186995),(861,963869287847886934),(862,11326598117525976858630),(863,3383607),(865,1896046233139855382),(867,3547447),(868,16309248213),(869,3416379),(872,13872496542762679066649),(873,11695686131284848214050),(874,80273610948675),(879,3547457),(880,106115086336030),(881,2028448957264014187361744988487686),(882,3318105),(883,14942313105852063088706),(884,711649014735487006),(885,15052993570294320398402),(886,132505111445679),(888,3689727158897085054986),(889,1035908187906162790),(891,16926990841650492131713038),(892,3383639),(894,284755528881373903497283764246),(895,3514711),(897,1089951383434608754),(898,3383643),(899,2842911),(901,3514715),(903,100059853537310),(904,1080944184179867760),(908,3514721),(909,702641815480746012),(911,1116972981198831736),(912,3579060201952221806617),(913,12618090910408166268998),(915,819754099772031030),(916,995415378108162204),(917,3383667),(918,3416435),(919,3449203),(923,9530122311),(925,1292566082363998234),(928,1117024664621359281),(929,1026919683100868776),(932,11806208973589243494429),(933,1950094376806252576),(934,127007150432391),(935,16376045747),(939,1562766664964194318),(940,106108710928407),(955,7932816107608877383704),(969,1950089428668399638),(970,12765561280206010277917),(984,86441553801710807428620317),(985,1089954680358510679),(999,123616834470152191827386402),(1000,136905372786896),(1002,819735405792378934),(1004,837756402579759239),(1006,864771402066083904),(1007,133605831188693),(1009,14315123807345938333762),(1011,981864992377716826),(1013,80273610948704),(1014,36574286084320138514333728),(1016,133605831123122),(1018,66497856761726133561622673),(1020,124257297612972),(1022,13758505102),(1024,116009685147786),(1028,118761685434503),(1029,57128644878783260614418486),(1030,13557424267),(1031,614082942625095550971297529888),(1032,16108011694),(1033,819690869933482013),(1035,9150404751430072582169),(1054,125359023669390),(1111,8855301942176215605295),(1112,126453434687504),(1113,125359158403281),(1114,13557153873),(1115,13557637262),(1116,2629919),(1117,1445673074652561430),(1118,1117019161626460249),(1119,1117024659184681049),(1120,10551947470165694996502),(1121,6420237140058287759494),(1122,13960323270),(1123,13758750865),(1124,133606166700233),(1125,1292568830941724704),(1126,3449209),(1127,36573843362462369216593952),(1128,36574286156377732283760672),(1129,837722313356206107),(1130,127008022683795),(1131,133606233923782),(1132,1026940026482163865),(1133,29319698112917294823981078),(1134,36574286124865180886564896),(1135,12986944725439260139551),(1136,8486484160886587252763),(1137,2892063),(1138,93696068076206599713513494),(1139,4464580488031405129753),(1140,3383611),(1141,1589803657770450970),(1142,1589803657770385434),(1143,16309330098),(1144,2028448957264014187371642338213922),(1145,14765744338),(1146,74962256293719262832951494),(1147,118761685909639),(1148,819708462119526417),(1149,1026940026280788110),(1150,1026937277300441233),(1151,125358554357905),(1152,1026937276897755275),(1153,8855419025868775497821),(1154,10551929453568162258958),(1155,86441553801713007995387935),(1156,708131022280062442320593084447),(1157,8855139778499468304443),(1158,127008761110663),(1159,12987016787981636935697),(1160,8412683683694915035271),(1161,10551947470165694996494),(1162,86441775180659589822799886),(1163,86871082803233),(1164,11437526296992653131814),(1165,118211527385238),(1166,10551974489564368805902),(1167,837771247731761298),(1168,16375980203),(1169,2629947),(1170,1445688469694595114),(1171,1040456872677785742),(1172,1121523864993988761),(1173,136905506832562),(1174,19647258394216945615552526),(1175,103914385440826),(1176,12952387614),(1177,55314591967526261657600136),(1178,2892097),(1179,1445708812874547232),(1180,4482942421193703342885310529232944),(1181,1292586425543950368),(1182,1589821252104241226),(1183,8117436675131752743052),(1184,2842939),(1185,2580767),(1186,127008023118026),(1187,14698520730),(1188,1121523315976298665),(1189,2629943),(1190,1445686270402805782),(1191,2810167),(1192,1292563883072208918),(1193,1876188),(1194,3449175),(1195,2810143),(1196,26599578080260235488083990),(1197,3088727),(1198,1292563883072307222),(1199,9150548936445525671993),(1200,125359158419656),(1201,1117010367546597430),(1202,12654903332112488210463),(1203,1116998272918749241),(1204,1876156),(1205,118211795427475),(1206,864778549428609088),(1207,13557522607),(1208,1400652473420890154),(1209,136905506963634),(1210,16309346474),(1211,3416411),(1212,2842967),(1213,1441272831400083488),(1214,118211460276366),(1215,9187528005075795230806),(1216,1085494517078286505),(1217,7674737343057508827270),(1218,1704075),(1219,8486484121853924925523),(1220,8486340029205837258813),(1221,8929061886975671803965),(1222,19647110820264355939139598),(1223,133606166577322),(1224,981870487116439579),(1225,16309330130),(1226,2804242887868810346502),(1227,132505111175335),(1228,9150670554529273348264),(1229,16711983288),(1230,1080983220869267598),(1231,72845455022300008735506464),(1232,8412683683694915084441),(1233,13557538989),(1234,131955691233424),(1235,127007552815239),(1236,11806208971939372072977),(1237,3039547),(1238,3039553),(1239,8080646800016091431062),(1240,1116998273120780461),(1241,7084382987553988771984),(1242,2842935),(1243,3039543),(1244,118211057139847),(1245,65289669010057027776749704),(1246,112443752355270242096283730),(1247,13288718417),(1248,1855518784631537696),(1249,1802301),(1250,2028404384168011861222355525255174),(1251,1693488165703065656),(1252,13872496542212319518776),(1253,15167873163),(1254,16174940209),(1255,977373487780929670),(1256,114359343890567),(1257,986375739971518560),(1258,1116976274834137143),(1259,19647258443765338347929626),(1261,132506453704913),(1262,14698463374),(1263,15167774859),(1264,11806461178466844147744),(1265,1666466560019808306),(1266,1802357),(1268,14764908605),(1269,7084261359569871495198),(1270,13651108582383788974135),(1271,1026941125658230984),(1272,1117027414004408500),(1273,1445686270402904086),(1274,14765433011),(1275,1802421),(1276,11585073225236054728730),(1277,58336906516558436010918024),(1278,132504641192071),(1279,132506654998729),(1280,1117027414004170932),(1281,1026938922607952007),(1282,14698561690),(1283,1040455769877454919),(1284,136903963353276),(1285,1080959577744744497),(1286,596751784178492964070069116976),(1287,9150449786876590481433),(1288,127007553298574),(1289,118761685852310),(1290,1094495120404332698),(1291,127008023068814),(1292,1026942225639637192),(1293,8412710711340798976150),(1294,114362766712991),(1295,132505581207753),(1296,9150670554529273610440),(1297,118211594076295),(1298,8412701704141543784598),(1299,1026940026280837319),(1300,1094495670428213395),(1301,13872496542762007986201),(1302,75264635363109006095352008),(1303,111063963394187),(1304,8043744272225300602907),(1305,4464548965583463874585),(1306,29319845722916825407553568),(1307,12987016787981636993041),(1308,891800697821118603),(1309,1094495120471548054),(1310,98967590600800),(1311,1094498968963555482),(1312,14698545350),(1313,136905573990569),(1314,118211594494102),(1315,1089992070801309901),(1316,1292586425544015904),(1317,29319845722898681519357974),(1318,19647073926779507122053142),(1319,10551929440923711389721),(1320,27808651491856696322809878),(1321,127007620407462),(1322,126458200195277),(1323,16926990841650492131688462),(1324,132506721984681),(1325,62871485144761566481203340),(1326,29319698144468883111936022),(1327,981904030141407378),(1328,26599578080272879938953242),(1329,29319698112917294823981070),(1330,10551803340134145040406),(1331,134156726722611),(1332,127008023134358),(1333,13959913611),(1334,29319845736440270149648410),(1335,132506453745873),(1336,900821639964467334),(1337,13959807115),(1338,1851597),(1339,16926990841650492131721238),(1340,1085494518957400233),(1341,9150449805020680085568),(1342,131951998918686),(1343,1035925232752582790),(1344,127558852468871),(1345,123615100291544634567647238),(1346,127008090284179),(1347,136903493386397),(1348,55616491349509745386070151),(1349,972895731106373811),(1350,1697892797673570336),(1351,75263159357832243644145800),(1352,13557612625),(1353,13556654151),(1354,13960298631),(1355,132504909906065),(1356,819741997224173593),(1357,125358554308808),(1358,15168053423),(1359,1035945575999684808),(1360,716156463526002742),(1361,29319808829438021958082586),(1362,1562802403186180128),(1363,133605831155925),(1364,125359493906632),(1365,10551929453568162258970),(1366,289712427268365160154757873716),(1367,29319845722928921511723030),(1368,1851611),(1369,127008761045127),(1370,1121530463808970968),(1371,114362498211975),(1372,16712098012),(1373,1585388571379564576),(1374,16443465941),(1375,614443),(1376,27506309415048039130251290),(1377,12765561280205473407007),(1378,958557),(1379,1998941),(1380,9150670554529273585864),(1381,80274080784430),(1382,819750800968704143),(1383,80274080784414),(1384,133606166700245),(1385,136355616858326),(1386,11437373169657520209951),(1387,14765531323),(1388,1085494519024713927),(1389,127008090284242),(1390,12618009843415447429145),(1391,1094492921246490777),(1392,1121528264047395029),(1393,16712081609),(1394,1292568831210225696),(1395,62871226962395530910769183),(1396,284744042757759830836367278102),(1397,1121521666239332552),(1398,7121294485151041167390),(1399,13318999627365622546498),(1400,8412701696994047139994),(1401,132505111339181),(1402,544755278406032920444406988938),(1403,1117025214175502509),(1404,118761684885527),(1405,3039579),(1406,16175112368),(1407,16174940265),(1408,12987593322951579729952),(1409,29319845722916825407553565),(1410,851282596369686674),(1411,10551947455322220896270),(1412,8523422703179605270682),(1413,972895731106177177),(1414,125359158263965),(1415,125357748879517),(1416,120906233092572646319226962),(1417,1666456664415027250),(1418,1558357077675171922),(1419,14765695187),(1420,5829873742162616893457),(1421,14765400237),(1422,125358889861320),(1423,1745107),(1424,132506453745868),(1425,136354207572083),(1427,118211459817607),(1428,8929206035155875692742),(1429,8929264583050610270409),(1430,1085494518957547718),(1431,12765583798204147130397),(1432,1121523315976626377),(1433,1040450275608436886),(1434,16174883015),(1435,16174882992),(1436,1085495068847743193),(1437,16309346506),(1438,132504708784326),(1439,133605831139541),(1440,869295894964732061),(1441,1044962121573015718),(1442,133605830860978),(1443,1094493471136735379),(1444,5050894460773731803735194545209366),(1445,15168397517),(1446,68915893012521213693763723),(1447,62871706699349633019265160),(1448,1121529913046376658),(1449,851282595832750218),(1450,120960977158283),(1451,14905428604010761609222),(1452,972895730300936330),(1453,127008761258150),(1454,1121529362753708233),(1455,8523413684433464967302),(1456,1040450275608019079),(1457,1089990971088363721),(1458,132505581273289),(1459,29319845686869884500394006),(1460,16175014089),(1461,133605830910133),(1462,73148055835491134084399250),(1463,8929215044004330766538),(1464,53498546600672791179526176),(1465,136905507012792),(1466,8560329705972183711912),(1467,7932816107058786025568),(1468,1121523315238314134),(1469,103375185313602399407587400),(1470,114362766680203),(1471,1121521666105204940),(1472,14765367453),(1473,98416425255046),(1474,1121521666105114777),(1475,14765605037),(1476,1026942225639629000),(1477,1089990971155439762),(1478,14765531293),(1479,14765482157),(1480,8892199937224012447774),(1481,65288783422205408773849233),(1482,8412701700842472407194),(1483,7084346957107501006992),(1484,8966135548799832473746),(1485,1094498968963571890),(1486,73450582456316567458594962),(1487,960671696029296940649682370594),(1488,1589806406348177440),(1489,132506654875817),(1490,5903674262249538699403),(1491,10551803352778528759833),(1492,11806208973588706598929),(1493,125358352957628),(1494,53199119357155448965939336),(1495,65288783381671362860073107),(1496,118211795402887),(1497,127007552954503),(1498,111063963148427),(1499,121510732496924),(1500,127008157278374),(1501,127558852821207),(1502,127008761372838),(1503,1026941125120966798),(1504,8523413693779313803398),(1505,16617053857906804222948496783695994914),(1506,111829918476942290041921591),(1507,544755279439118145865691332752),(1508,15168315591),(1509,1080985420631179408),(1510,515043205641529215043431448602),(1511,11437499272096421175334),(1512,15369691238),(1513,128107534688406),(1514,19647258430258388293517350),(1515,65288783458239153595138196),(1516,127008760782983),(1517,15168233615),(1518,120410080518298),(1519,8966144560948097646746),(1520,1121528813870399654),(1521,26296202859679909463449614),(1522,8929251051358054056050),(1523,1540189),(1524,810742502202261534),(1525,7084252339176946802713),(1526,864790096045736000),(1527,7084391984856363483200),(1528,8523143442064859005063),(1529,133606166544550),(1530,133606233923750),(1531,995415378779332754),(1532,65289410570967669760229511),(1533,15168037037),(1534,837755298839748666),(1535,16712097980),(1536,435806883542358030672054009992),(1537,127006881923171),(1538,8892141388779454971934),(1539,120960977182859),(1540,132506721919145),(1541,9150666051479267508390),(1542,1085494518957547689),(1543,8892141388778314014750),(1544,65289410570967669760229521),(1545,65289410719586457463455889),(1546,136905372786864),(1547,127004197142558),(1548,34760233285634986286137366),(1549,16175136817),(1550,136904567341208),(1551,896308694488260742),(1552,133605428207773),(1553,7896075762191700394070),(1554,131953609588783),(1555,1094501715527737518),(1556,7121262966551994310710),(1557,900812294585450633),(1558,65288783476248604570755208),(1559,788216806007496734),(1560,995415926386376732),(1561,1116991675178483832),(1562,126458199654539),(1563,103371201321300480420937750),(1564,1103500670391722134),(1565,136355683729588),(1566,124806650757288),(1567,68915413320611904489603206),(1568,5829869268257387700254),(1569,8412710711340798935190),(1570,136903225057464),(1571,7932924197298468274200),(1572,1878064824006230066),(1573,126454441320478),(1574,11437499272096421175318),(1575,8412526040113959207050),(1576,3039519),(1578,981870484633411611),(1579,711654509138894875),(1580,124254612963462),(1581,125356406571176),(1582,1035908187906162735),(1583,6862891406993494630427),(1584,79167052046361),(1585,564555065922452710034360025104),(1586,1035926881885814886),(1587,132506721845393),(1588,8966144560948835467414),(1589,11437373169657520111647),(1590,15168135341),(1591,11843201538727830872090),(1592,11806208974138932191257),(1593,968367938397724810),(1594,19647110815760756311769105),(1595,1482845),(1596,132506722271444),(1597,132506655162580),(1598,16711983320),(1599,86441553675605619815735313),(1600,7895918079570966880271),(1601,963874236656844886),(1602,125359024128200),(1604,127007552839815),(1606,14765744275),(1607,986404330495336599),(1608,14698545287),(1609,1679530),(1610,14698520746),(1611,963817603619627039),(1612,8966135553199758000274),(1613,1418650926796947470),(1614,1121529912375124149),(1615,963137299869344482792256454666),(1617,436951805691962506513655571898978661556246),(1619,963874235381686358),(1621,132506654736553),(1624,1085492869354709168),(1625,132505983885488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c1fb8ab912bd 0xc140b7839d11d2 0x20d400d821d0f3e 0x98c18187bd1092) (w 0x1bc43a401b9386 0x207c41a8303060e 0xb2c4f983f280df 0x1e0c1b387bd080a)) (q (w 0x328c638421d903e 0x1e0c40f840506ce 0x21244e187bd043a 0x6e41a806f0036) (w 0x87627284750dc5 0x1654089811700aa 0x244c561855b0b26 0x19ec38587191182))) (q (q (w 0x21ac0be839d0d9e 0x161c58688690872 0x1f84437886d10b6 0xe72131c5730f7a) (w 0xc160b786d711d2 0x44c08b804d0cd5 0x19bc0b78a65039a 0x1a4c33d81ab053e)) (q (w 0xd941b0839d0d9e 0x21b442d83f907ee 0x15cc424881f0fc2 0x98c3cf830502de) (w 0x872026c7bd103e 0x1654089811700a6 0xe84561855b0b26 0x1c1438c81cb039a)))) (q (q (q (w 0x1b5c36e869511d2 0x2504561421d82fa 0x19ac02980550742 0x72c0e68113022e) (w 0x12f429e405382fa 0x25dc389855b0b26 0x21d402986970d2a 0x19bc11486e50d52)) (q (w 0x257c1b483650a96 0x1f84436885b06be 0x5f421c8141103e 0x12cc2e442639092) (w 0xb743b188730416 0x14c041866f05b6 0x1f84436885b039a 0x15ea029c2cb02fa))) (q (q (w 0x16427284750dce 0x2b0c2ad85930b2a 0x1b2c4bb87130742 0xfec02986970d2a) (w 0x21ac0be821d04c6 0x161c58688690872 0xed41db83b30f3e 0x21bc436885b009a)) (q (w 0x2124156881f0fc2 0x2f0a026c5730f7a 0xd242c983b509ca 0xdb41fd84750ab6) (w 0x25dc33c871318e2 0x1a6434a821d16ce 0x5f44608a510d2e 0x2c34434843910d6))))) (q (q (q (q (w 0x21bc436885b0b0e 0x14e1b385730fc2 0xedc0b7873b174d 0x1e0c20280530f3e) (w 0x20d4037801b009a 0x325c3de8849103e 0x199200dc8490f7a 0xfb400d404d8c5e)) (q (w 0x1b5c47489f88037 0x22dc5e5849480a7 0x6e1ef801a80df 0x87638e867d13f1) (w 0x327a131c9710695 0x1a9c11e429f8226 0x6c2fc8806860b 0x2eac32987f08693))) (q (q (w 0x309c3058b3713b6 0x21bc2fb88730b3a 0x98a1f9c01b100e 0x21d41838bd5055e) (w 0x201c40f883507e6 0xfcc43842638036 0xad449283f487e7 0xfcc43a83070562)) (q (w 0x201c40f883504c6 0x21244af88710036 0x18e44ed42638692 0x25fc3e8867f07e7) (w 0x21c443785f710e6 0x18540798618897b 0x19dc3538739047a 0x12f440340f38cde)))) (q (q (q (w 0x16740b944c38036 0xd24261826289cb 0x2c342e88c7884c7 0x21cc1a4c6670b12) (w 0x17e4438886f0bee 0x1e7c1d8801b100e 0x212441a8263076e 0x12f62fc84bc84c7)) (q (w 0x31ea261c3cd1845 0x130c33386630a02 0x21bc2fb88731746 0x98e131801b100e) (w 0x21c2261ca5313fd 0x6c40385f904c6 0x98e4b086648037 0xc6a273c5f710e5))) (q (q (w 0x18d433240eb81d6 0x14de20287bc89d7 0x3c229ec2a10bdd 0xbd435d40f18962) (w 0x1e4063457b85f6 0xcfc19d86628b93 0x6c1f488068c37 0x194e2fc88708c57)) (q (w 0x1a4e35d82a51875 0x1ace30d8275184e 0x1c643238ac50b29 0xfdc36d86dd119a) (w 0x126c2e38bab0762 0x1acc3058609166e 0x21dc156886f0ca6 0x1ace43584e706be)))))) (q (q (q (q (q (w 0xc3a372c6530c55 0x2afc2ae430f8b3a 0x1b5c4748705073e 0x28c43cf83b707f2) (w 0x21bc4b08b0d10d2 0x12cc4ff473b8ae6 0xb2c17f873b0e7f 0xabc47647e19092)) (q (w 0x1cec2ca83b11462 0x126c5d58961161a 0x15cc3f0860b166e 0x21bc119823713ee) (w 0xab4424886b106a 0xa8c5d5473b8c56 0x182c6558b370d76 0x1f864378c2712ea))) (q (q (w 0x24b4282810902cd 0x19841a183b10112 0x24e44078bab0f7a 0x1d8c24d8a5307d6) (w 0x9b417d82770c0e 0x21ac41a886f0ba6 0x1f8400d8ad30d66 0x1f8434982cb055a)) (q (w 0x12bc3b14693855a 0x2eac6538a0d05a2 0x1a4c3058cab166e 0x18ac43786e50e76) (w 0x139e31584e71092 0x1732349c3eb0f79 0x1736323864b09d2 0x139a359cb0d1411)))) (q (q (q (w 0x2c3a273c62b097a 0x152c32d462b8e7e 0x1a4a2a5c3830baa 0x21ac00d84e703e2) (w 0x11540b144e79092 0x1b961b487968d27 0x278235ec6bd0619 0x12fc30b473b85a2)) (q (w 0x102420685148fc3 0x86c06b86bc901f 0x14b424f86ea81af 0xb6c1fd46bd8a5e) (w 0x312a438c36510db 0x2aaa146c7c9051a 0xef2476c11b12ba 0x22449643bd8da6))) (q (q (w 0x24961528c148da7 0x1ec2369c2d10da5 0x22ac3d485311492 0x24e622d8046925b) (w 0x22aa4aec1711495 0x16542c984a50a62 0x25fe2eb85c292e3 0x205e4ea88170ef5)) (q (w 0x27564ea8a0f0efd 0x142420281110ee9 0x27860058c4e93b3 0x279e31d83890cb1) (w 0x27ce3d885791491 0x28f2504c4771329 0x1c8a506c3c70786 0x15e44964a0f8842))))) (q (q (q (q (w 0x2572496c7a91056 0x264c44e495d8af2 0x28c644e8be49327 0x29263b883690eb5) (w 0x292e1fc83f705a2 0x17ba4e1c5731385 0xbec6554abf88e2 0xd4415a83a0961f)) (q (w 0xe7c15783f8964b 0x1a5c34a86cb0dae 0x1f1a5d3c1cd055f 0xadc1cf4bc3982e) (w 0x168c3224bcb91d2 0x2bfc42a45a38b4a 0x2f562e7865a95ff 0x2f96434811b1041))) (q (q (w 0x31aa35ec6770d79 0xbd42e44c159296 0x7c460a83fa8b93 0x1a6415886c2982b) (w 0x308e257860a8d87 0x4ac04d825717e1 0x1e40e14bf18076 0x312e02080c2984f)) (q (w 0x313e003800d18c5 0x314e00180050349 0x1722631c59d1021 0x5f440c4c79895e) (w 0x309e1eb8c2698f7 0x702643c10102c1 0x308a645c10107aa 0x7c45d34c9f8596)))) (q (q (q (w 0x2e9c5e586d6974f 0x18325e5c1f107f2 0xe045c94ca18ba6 0x2e9c1598bca9727) (w 0x2aee38c8aba974f 0x177617d85dd18cd 0xaaa5e5c0730189 0x582633c0790516)) (q (w 0x80c3a94ca38082 0x13ec0b14ca583f6 0x32a609086e8994f 0x32b61b485310c95) (w 0x32be27d850302c5 0x182430584531755 0x1b9637287ac88a7 0x32d639383691865))) (q (q (w 0x2c003800d0e35 0x15240818164996f 0x1c00687109973 0x12fc30c4cbb8016) (w 0x218c4784cbd860e 0x18a2478c7f3112e 0x1e415546298302 0x6060c086728557)) (q (w 0x60265fc39502d1 0xe4461e418182fe 0x24be497879a9983 0x1e6a661c1e50f35) (w 0x14ac5074cc58af2 0x33264ed87d0998f 0xe0c2e7865b0a92 0x332e0c687dc8a93))))))) (q (q (q (q (q (q (w 0x30ea666c2a113c1 0xf3461e4ccf87a2 0x24ec5834cd187a2 0x7bc3a94cd38af2) (w 0xbc0b14cd583ca 0x33663a18c9899af 0x2c6666a8b190ea9 0x1e8a66ac1e514c9)) (q (w 0x19e459241e183c2 0x336e34b86990d96 0x21524f9c1e513e5 0x1dfa66ec78b0402) (w 0x1dd266fc1f103d6 0x3362670c1f10402 0x1f9a66cc00d187a 0x338e006800b000e))) (q (q (w 0x33960f581e50ee5 0x33943ba81f50f21 0x32ee44c8cba99cb 0x313a671c87d19c5) (w 0xbf465d4c4f8ed2 0x7fc3ba4ce785e2 0x7ac3a84ce983de 0x1ea2674cce90eaa)) (q (w 0x101a0fac78b03ea 0x28c2675c20f05e2 0x20c5df4ced8796 0x8dc6674cef82da) (w 0xeb44ab88c0999f 0x33ae1e78cea99e3 0x1d72679c0d50a4d 0x72c044876502fa)))) (q (q (q (w 0x106c2aa4cf5839e 0x4cc09c822499ef 0x2d361e78b4c99f3 0x33ce2178bd119e5) (w 0x2b6c5958c8f1289 0x2eec06a88f506b6 0x302c2d6842f17a2 0x23d62d68cf286b7)) (q (w 0x2ca2647c5a90b79 0x33ce2178adb09ee 0x17ca67dc42f0a4d 0x1c61f4cfd8526) (w 0x112c2aa4c3f8016 0x23ea67fc5230a52 0x5f44214d01885e 0x34165fe88369a07))) (q (q (w 0x18fe4f88c390c7d 0x101a107c20f0381 0x96a4f8c20d169a 0x23043d04b4d8066) (w 0x8842f94c3994ca 0x32de3d28cb69a0f 0x34263c5853310e5 0x342e3be85331069)) (q (w 0x22ba617c0a9185d 0x74c62048af855a 0x1dde094877683a7 0x339a4ecc34713b1) (w 0xdfc6674c4185ee 0x319e17a8c6699cf 0x30ea4cccafd1331 0x7b43694d0d846e))))) (q (q (q (q (w 0x31d60f68c748da7 0x74a2a9c5a30aa5 0xf1463341d381c2 0x25760f2895c98cf) (w 0x2db2669c1e519a5 0x2a8a340c681005a 0xf2c2034aa382ea 0x343e407885a96db)) (q (w 0x34463d3817510fd 0x20d641a85311071 0x2c643b381e10f81 0x77e0ef87a283c3) (w 0xaf62f782bd0929 0x1c141ce8a670f29 0x9cc1ad4a6791d2 0xd6e5dd8bbd11ea))) (q (q (w 0xe7247ac4d10ad1 0x17d441f4bbb82de 0x17d44454d139082 0x20c4ee4d15911a) (w 0x21cc298888c9a2f 0x20d44224d199156 0x34762bc88849a37 0x347e62b8c550f7d)) (q (w 0x101a690c1ef146d 0x17d44534d2385ee 0x1ee2693c8ab1a4b 0x1d7a694ccdf19c2) (w 0x8043be41ff83fe 0x17d43794d2b9062 0x25461a4d2d8e22 0x34c60c78af09a5f)))) (q (q (q (w 0x7943cd81891995 0x32a25f7cbef0f72 0x15cc5574ca9824e 0x2abe2b8856f096e) (w 0x1dfa665c09514e5 0x82c0b04d3383fe 0xf540064d3581ee 0x10c5868c270382)) (q (w 0x139a69bc0f70082 0x34e629585310a46 0x2a661ccc30f71 0x131c3114d3b8082) (w 0x34fe10581bc9a7b 0x1c5c36f88cd05a9 0x17fc46742d58e3a 0xb5616a85970c06))) (q (q (w 0x2042467ccc51095 0x7c43c84cc587d2 0x330e6618d4183f6 0x1f1a6a1c5870ad9) (w 0x5826a2c85303e2 0x1ba24e7c165139e 0x2fbc0c48d4783e2 0x351c3ee4bef9986)) (q (w 0x352602180c49a8f 0x21d2035c06b16f9 0xdcc4364b7d8a62 0x742fc883e90db) (w 0x1ac45b8baa9a97 0x2e9c2f783b100c6 0x22543e3817d08de 0x741f585f910a6)))))) (q (q (q (q (q (w 0xfa41f18d4b07ba 0x17ac1518d0c9a97 0x353e2cf8d4d8ff2 0xbec0064d5187c6) (w 0x2cd459b898305ea 0x18dc31a8b0d13b6 0xec44c486630cce 0x1bcc41f817d174e)) (q (w 0x17e43e38853112a 0x31625d3c01d07d6 0xf745d34c59844a 0x35446a583e3198a) (w 0x2a4622f8a90974f 0x21fa5d3c3e9174d 0xfa400e4d4b8bf2 0x2e9e5d38d4b1aa7))) (q (q (w 0x354a6a5c5f90039 0x9f41ae4d558bf2 0x9ce304899904e6 0x1fe253fc35d14fe) (w 0x5926abc5eb0546 0x113c0b34d598416 0xfa46a84d5b8896 0x12ac59a84909aa3)) (q (w 0x22544a38bdf08d6 0x2e9c6a8801d0bf2 0x12425d3c3e9198a 0xfb400e4d5d93b6) (w 0x11ee23d871c9abf 0x18926adcd5b086d 0x31626b0c0e701d2 0x2c6a2cdcba70b36)))) (q (q (q (w 0x192461e87451576 0x29fc139835f04ea 0x34e431186270c6e 0x38407483e31ac2) (w 0x33141ee859b01ce 0x9ce1f48d51174e 0x166e10182010ea1 0x35123a8c1f117d9)) (q (w 0xf7400e83eb0bf2 0x6345f7427384e6 0x12bc6654a7f9986 0x2c6e0fd871a9577) (w 0x32943cd81f90ebd 0x2e9e021843683f3 0x2142139c3e904e5 0x29025f7c7c503e2))) (q (q (w 0x167a652c46b172a 0x11ac4ee85e90866 0x2ec426f8a229a73 0x143404d51800a) (w 0x170c326835c8d03 0x34f230ecbbd0c3a 0x19424b4d3d8c6a 0x35962d486069ac7)) (q (w 0x29ca06acc8f01a9 0x8945de4a738142 0x2a162178a8516b2 0x14da4d5c9ab13f1) (w 0x11bc542453793b2 0x9624ecc8f7128a 0x11744cb82bf004a 0x11762e8860d0b86))))) (q (q (q (q (w 0x302a647c0a103b5 0x8945d9821f0456 0x65c5aa421f9766 0x6440ca871096ab) (w 0x65644c841e8323 0x149a4eac9d51035 0x156a605c02d0052 0x23043838d6782fa)) (q (w 0x1e1c63087c09ad3 0x7c44254c6199d2 0x1d94101884a99d3 0x33a667487be9ad7) (w 0x22ee638810d1175 0x166c3c381fd0ecd 0x31c667488788b37 0x35b617d82f519c5))) (q (q (w 0x32ca6b7c3df0039 0xd4a659c47f0a7a 0x31f4516435381c6 0x7c45528ac2945b) (w 0x35c614a85ee954b 0x2ca6b9c42d1221 0x181a059c175076e 0x78c3e04d758906)) (q (w 0x35de661884d0f46 0x72a189c31314a5 0x48c0b1495192a2 0x10543944d7981ee) (w 0x35ee1b7866e8e53 0x2132049c0931a8d 0x101a699c59b1a66 0x247c6164d7d879a)))) (q (q (q (w 0x2eac5104d7f8636 0x360e62b839c9b03 0x208a485c90b10a9 0x5d45334d8587ba) (w 0x25fe125897e9b0f 0x22326c4c14d0379 0x1f326c5c7a903f6 0x1ed26c6c89103e2)) (q (w 0x36026c7c82303e2 0x8fc1644d8192d2 0x73c1a782cb0106 0x1b7c34e86c707f6) (w 0x101429b87b49b23 0x14de29e860a880b 0x156a29ec9570a29 0x317a6c9c69712ee))) (q (q (w 0x1d8a62fc1cb1182 0x2dfc5424c819902 0x285c4a284a9012a 0x1a0601486809b2b) (w 0x1f2a6cbc2c90039 0x302c5424d9987da 0x367603981be9b37 0x2ad257ccaf90abd)) (q (w 0xcfc1c94d9f8c72 0x36861f088568727 0x7326d1c9350b2d 0x5bc5d48da59172) (w 0x36a604a84969b4f 0x20225d7c20b175d 0x5bc0e648098272 0xc004813c9b57)))))))) (q (q (q (q (q (q (q (w 0x13bc06886e29b5b 0x36be2698a688dc7 0x93c2e983810501 0x368e6d189a88503) (w 0x42c0a280d10395 0x42e04e81da81a3 0x1eac101876f0306 0x7c43e581dd03f6)) (q (w 0x25c04887029b63 0x58c45980c49b67 0x3120dac1b50362 0x40c0d68db581e2) (w 0x28c419f86649b6f 0x172406282fb0366 0x12c45904db98192 0x36dc0b181611b72))) (q (q (w 0x22a20dac89d036a 0xec0da8db78bee 0x36cc0ed81850e06 0x1dbc1f688151b62) (w 0x1e340fd87ab0406 0x7740f887cb0402 0x36c66db8814836b 0x36d60a581031b69)) (q (w 0x162458680f11a91 0x36c46da81bf1a93 0x1c0c039818507da 0x6d408f81251b66) (w 0x1f2c3c687ab0ede 0x7c410081fb0406 0x28c20dac1dd113a 0xf3c1e581b313f6)))) (q (q (q (w 0x36ce2fb881493f7 0x215a6d0c1b51b41 0xbdc5184db587be 0x53408080c319d6) (w 0xbf46db414b8296 0x5444f84db990ae 0x20546dc80c30082 0x227403980611b6a)) (q (w 0x5463b7878d10ae 0x5ac4f8c3851461 0x71c45982f105ee 0x22740a580c50186) (w 0x36e62fa88a49b6b 0x2a3c0b587410b86 0xbdc4548a31070a 0x6b403d807905fa))) (q (q (w 0xe2c4f847418f56 0x1e43a0840713e3 0x8c01889fb1b6a 0x5443818029005e) (w 0x1dbc3c6885701c2 0x27c45a040238f56 0x125a3a0c07902a3 0x83c27d841f0896)) (q (w 0x28c408083cb185a 0x1d0417b80bd0176 0x227403c807b13e2 0xbdc625420f8f56) (w 0x6f41e783cb1462 0x52e3d5820f0296 0x83e0df88b302d5 0xbdc51881010071))))) (q (q (q (q (w 0x33aa01cc151016a 0xe403c83cf1b12 0x1dbc3d580230296 0x7ac0f781e50f1a) (w 0x215c0ee8da10f96 0x120c47e4023836a 0x6f428181590196 0x1e41e78ceb0386)) (q (w 0x2d0201cc89d05e2 0x27c40808a3105ee 0x10467640b58072 0x27c405a8161037a) (w 0x348c51840b58072 0x52e4f88101036e 0x10405d8b6d1461 0x27c405a814b02c2))) (q (q (w 0x7943b787ab0072 0x7741f087cb03de 0xe601181b510ae 0x6b420380bb02c1) (w 0x2646d940b58366 0x3dc06180610e06 0x32a0a5c8a902b2 0x2c320a8c1631166)) (q (w 0x71c0a881b78086 0x3c40654741913a 0x1d040ac81030296 0xbc403c83cf19d6) (w 0x328c518414b913a 0x6be4f883cb035e 0x4040b081b7038d 0x6bc20382f71462)))) (q (q (q (w 0x1eac0a589f1016a 0x22740f781e50ede 0x8c0da885703ba 0xf843e540238072) (w 0x6d442b80230073 0x1e340f580388047 0x8e0da88570046 0x223a01cc0bd038d)) (q (w 0x2545e540238046 0x1cc0c281be816b 0x1c0434e81ce817b 0x6be1f382948297) (w 0x14c40dac9d910e9 0x227458e41b78a56 0x22cc2dc84908e83 0x18ec30d86610cae))) (q (q (w 0x28740d748fd913a 0x21d44f987cb14e6 0x2c3444189450f56 0x227429589611166) (w 0x28d20d7cc93082a 0x20540fd857905a6 0xf244b788570f56 0x20524b7c3b115ae)) (q (w 0x27661ec85f707be 0x5f408d81f112b1 0x108421788751b32 0x28c442b8db312fe) (w 0x1984333863b07a6 0x27ee225849093e3 0x276250ec74108a2 0x17a433389f111fa)))))) (q (q (q (q (q (w 0x220c5c3852b1086 0x25be4b7866691fb 0x22cc0d789fb0e81 0x14ac2f7828b12de) (w 0x181a4b7c82d113a 0x28c445485d714de 0x17bc334896f0516 0x29bc3e8496f913a)) (q (w 0x6bc1438db293b3 0x25bc47e8a1d1926 0x22744ec88a90aae 0x29c38141af905a) (w 0x2dbc28b82950aaf 0x27bc0338b870afa 0x324c4a383a70b06 0x23f635b889d082a))) (q (q (w 0x25be228844b1481 0x36ca3a0c8fd0e82 0x112c5dc8497058e 0x22744ec88a908a2) (w 0x1d0247ec89d163a 0xfa46d9474188d6 0x6bc44e89d91152 0x1d0444188fd08ca)) (q (w 0xeb442541af911e 0x1c4c39586188e83 0x2766317885891fb 0x23b24f8c53d03a1) (w 0x287618389fb82de 0x24ba537c94f0a25 0x157a497c17d02e2 0xcec3324a73897e)))) (q (q (q (w 0x2b5e31d8659151f 0x2f1224ec49d0a29 0x3bc3e649ab9356 0x1c1e383855e963b) (w 0x276c20f87d114a9 0xc1c4204b4195c6 0xc1c0be88ec96db 0x312e4ab85109797)) (q (w 0x328e3bf81111035 0x15624eac81713a9 0x312437d4ced8ae6 0x348e18383509893) (w 0x72129c2530039 0x2cd45d54d8987ca 0x2c5c28f4d998c0e 0x5f438389129b43))) (q (q (w 0x367c2d58cc89b6b 0x359462d4cc9956a 0x17aa6cfc6070bb6 0xa845ff8dbb8b3e) (w 0x367e6cf8af30c16 0x156a6dec47f1529 0xcec1c64dbf897e 0x181c6cf863b0cb2)) (q (w 0x367e4a1839e871b 0x2fea1c6ccc90719 0x1c4c533801d0b3e 0x334c2ca88310112) (w 0x21343af83c7125e 0x1ee45f6884b0f36 0x2652497c3b10756 0x540428071019e))))) (q (q (q (q (w 0x2c1c0d581a91586 0x1d9c4c8883918be 0x283443c87a30f82 0x1a4438c85950fd2) (w 0x1b6436e86950e0a 0xeac49783f70dae 0x276c57586390762 0x129c255849b18fa)) (q (w 0x33e664838d095e 0x2fb451e893707ed 0xec424d80cf07ae 0x33e1c684af0756) (w 0x6a64ed86390cb1 0x2fb41fc82cb15fa 0x1fa61d884af0756 0x1b7c3f482390351))) (q (q (w 0xeac24d85950e3a 0x22240d447e9895e 0xe34067835f0fd2 0x20e43a487a2819f) (w 0x25a45d541a9909a 0x276a497c4ab0fd3 0x24ba359c4ab0d66 0x290a067c38d019e)) (q (w 0x33c11a89db0c72 0x317c41b40cf871a 0x283619d8658925f 0x30e44974a678c76) (w 0x1c7434e8669125f 0x101261cc49b0b2a 0x20e262fc1091436 0x264445d83b70cd2)))) (q (q (q (w 0x21343d188230f0e 0xe241bd8c5f1872 0x98c332865909ea 0x3bc4ed8a670d66) (w 0x33c11b823b0c76 0xe3425783ab0956 0x98e2d583f2819f 0xfce2b9837b8cc2)) (q (w 0x2dc2067c38d019e 0x2bf42b983b10406 0x254c44489690ed2 0x302432e45ab90a2) (w 0x283462d465d8bb6 0x197424d84af0b56 0x361c4e0465d8cbe 0x21e46dd86a906be))) (q (q (w 0x1e8c41c896103ee 0x214a359c84d0ece 0x1b7c1fb87698bf2 0x76c0ee85950e3a) (w 0x39c1a985ef0916 0x7427a86230636 0x1aa41af83ed13b6 0xf1c15186b3046e)) (q (w 0xec432f865d07ae 0x12ac1f5849b0b56 0x19741518dbb095e 0x16ac2558baa8cbb) (w 0xdec32e849b095e 0x33241c680cf07e6 0xe362b9859486f7 0xfce08681e91499))))))) (q (q (q (q (q (q (w 0x14422d5c1e91175 0xd1232ec535021e 0x1ad410c46b387aa 0x16423b821988c2) (w 0xe746b3855f0532 0x1cc433e870b0742 0xa660be86190e66 0x2b9235ac1e9149d)) (q (w 0x78c5b98b0712be 0x32245dc3b11092 0x1e7a4c8c0990076 0xf9c3de49c18792) (w 0xfc464b84e7141b 0x299e1ee801a949b 0x2936526884907b6 0x24ca273ca6709cd))) (q (q (w 0xe52499c03d0256 0x32a328c651067e 0x6fa258c07b0962 0xf9400d4a6781ee) (w 0x30e62dc865496e3 0xe4e32a83930cb5 0x1aa262dc3db0035 0xd9c4c64c5f970a)) (q (w 0x207c5268783080a 0x12942ca47838f7a 0x33262fb8806992f 0x1572508c4ad1421) (w 0xf946644d878af2 0xa3c2f54cc98036 0x181c24485c2851f 0x36ee2e98cab04da)))) (q (q (q (w 0x198c1e183c70d76 0x33246dd88729b83 0x12f625e85a09b77 0x2eac07882ff166d) (w 0x1aec1e1863d0b43 0x12f6403886f097a 0x234616585c711a1 0x182c303887712be)) (q (w 0x189c6dd84bd0fa2 0x17bc1ed88491b82 0x6c2cf8b71149a 0x181a25eccc910e6) (w 0x1684468c60b11a2 0x1aec31d887712be 0x189c424886f149a 0x21cc33186670a02))) (q (q (w 0x36642e145a19992 0x16842e98cab04da 0x21cc43783db074a 0x12f400d828b1992) (w 0x2eaa136c59f16e2 0x332443984ab10de 0x15740b88a0c897b 0x15e42ca87130e0a)) (q (w 0x11ac43489c1149a 0x21ac24d801b08be 0x9b613685e9097a 0x9b4664860710e5) (w 0x189c6418662897b 0x21244af8a4d11a2 0x21dc2e9826d0036 0x332443984bd0b9e))))) (q (q (q (q (w 0x27424b426d98b6 0x201c1368652897b 0x276c468426d96e2 0x1686313886f149a) (w 0x1d8c43589370e75 0x23442b9849b01e2 0x1cee4378a4d0cce 0xd7c4af85db16e5)) (q (w 0x316c1368cc910e6 0x21dc4af873a90d7 0x1cee5ff86270c6a 0x21cc40f83c70cc6) (w 0x316c424826d1992 0x24de00d83e5100e 0x3324439873b103d 0x201c62d884904da))) (q (q (w 0x1cee331801b07ca 0x176e2ed8c0916e5 0x135c26581070425 0x22ec3c1810910d2) (w 0x9dc3b18c8118ea 0x302430482cb0af6 0x9b466488730c46 0xf9440383e70f7a)) (q (w 0x21ac1e4879f0746 0x24dc00d83c30d76 0x41e62d88490e76 0x194a109c6350b41) (w 0x21dc10981070ba6 0xf0c35d886b0bb6 0xf9440389370e76 0x33244398c5b1092)))) (q (q (q (w 0x2f1200dc01b04da 0x46c1998c4d0c86 0x1cbc4aa870d0d8e 0x1baa083c4bf0e12) (w 0x361a109c52d0a5e 0xbbc305426d82ea 0xa7419789c48667 0x3440a282670022)) (q (w 0x3460e7814707f6 0xfdc16b82db1af5 0x78c3a4426787f2 0xf0c1e38cba853b) (w 0xde41c08cba865f 0x34606883f68703 0x1c422bdc1f11119 0x1efa2d0c1330272))) (q (q (w 0x174e391851317ca 0x176e42283691061 0x194e3e58a611059 0x20b43e580231209) (w 0x22040be88408d77 0x1d8e66f884c8e77 0x26623c1c60f1a19 0x253c62648078462)) (q (w 0x21a6590837a903f 0x157c29584b715b5 0x1c34447817d05aa 0x4242358d911106) (w 0x285c493845f0bce 0xda42fa88a506b6 0x27c011889d115a 0xfa441683df10ae)))))) (q (q (q (q (q (w 0xfb43e583e51086 0x12dc2af45e78bfa 0x2dfc34b8adb12ee 0x220c25488c102fa) (w 0x117c2358109092e 0x227450b8927085e 0xf94421809f0046 0x2be2435c3ed0f96)) (q (w 0x36e243bc8c102fa 0xcca2f3c5e710d6 0x179c4548333895e 0x10bc4528d4b0bcf) (w 0x17dc00e486b892e 0x141a49bc3df1177 0x3ec456895f8c72 0x15cc44787b3036e))) (q (q (w 0x220c20f87031586 0x109c1aa846508de 0x25dc44e8db9134e 0x117c24b852b0d2e) (w 0x14c444741b7892a 0x266406788ac9333 0x22b24d3c52b0392 0x27061bf89999332)) (q (w 0x1e324e2c3ed1b61 0x14c429d88751616 0x189c1d884f70fda 0x8c33086670686) (w 0xfac41683690c82 0x164a506c3e110ae 0x1e3438c8b0b16fa 0x262c3a48a330dba)))) (q (q (q (w 0x8c2c484f50f56 0x20b41b483e71086 0x15cc1f0885707d6 0x16e46ba841e95f3) (w 0x262c5194b0b966a 0x2ca409485870f1a 0x15cc1f088570a4e 0x28342cf8af91616)) (q (w 0xf9c32083ed1a9a 0x1dba519c89d138a 0x1c7407886df1352 0x21d42988593133e) (w 0x28342b98af91466 0xfb400e8023113a 0x215c1f5882d06d2 0x283644789c507c2))) (q (q (w 0x126c45989e511b9 0x8c4cf852b113a 0x215c1f5882d06d2 0x283429589c507c2) (w 0x6bc45249c5911e 0xfb400e85f906f6 0x6be4e288ad07c2 0x36da161c2c30ccd)) (q (w 0x6be1f6801d035e 0x5f45288a9116cd 0x1e342a28526938b 0x42408d810d10ea) (w 0x109c1f4882d138a 0x17dc2fa8815114a 0x2c342c3888f1106 0x1f2c011889d1316))))) (q (q (q (q (w 0x27162b98843035e 0x20c506c92710e9 0x230448989070212 0x6bc3e58023113a) (w 0x28bc4598d9a9467 0x2a462178945142e 0x21d45558cef0d75 0x28cc441846b1522)) (q (w 0x229434a83e9105a 0x17dc2fa86d7102a 0x8c44e89c507f2 0x1aee42181af0f96) (w 0x10844e2c53d0395 0x15a424c816d096e 0x46c23585698ade 0x1f2c01183e9105a))) (q (q (w 0x2a4635d88bb035e 0x28c0538c8d0e05 0x1aec54885f7102a 0x285c51785569523) (w 0x2294235842f0afa 0x21d42fb85f5102a 0x25ea2abc6bb1522 0x20b451986950dae)) (q (w 0x17d440a88a507d2 0x220c42180230bee 0x8a22abc6bb0aae 0x20f444146bb8766) (w 0x1f2c44e816d02fa 0xe34447497b835e 0x27c011846b0ad2 0x20b42f388750236)))) (q (q (q (w 0xe360d787cb07d2 0x1eac2b4c10312bd 0x14ac3d988ad096e 0x32b428a85730af2) (w 0x23fc210859511be 0x227424a8499111e 0x21d408d809f0046 0x1f2c1f4882d0bce)) (q (w 0x15a447f495f835e 0x6dc3d988ad0f56 0x237c656826d0a56 0x1c4c34c88cd113a) (w 0x1f2c56185730d2a 0x223c34b8977035e 0x257c22f855f096e 0x2554389838d1106))) (q (q (w 0x1a6434a8977119a 0x21d44bd8aab0d2e 0x180c30085e7013e 0x20543b783e9105a) (w 0x8c2ab82d305be 0x6de42181af0f96 0x21a46a685b91441 0x125c3fe8607166a)) (q (w 0xccc1f884af113a 0x262a169c1b71152 0xabc45283b10c56 0xb4c04189130bf2) (w 0x1f2c011889d02fa 0xccc00e8843035e 0x167a169c1b71152 0x12bc5588a4115b2))))))))) (q (q (q (q (q (q (q (q (w 0x6dc45482d31106 0x22b45c28bd485a7 0xd7c1b383690f1a 0x46c506438d913a) (w 0x22b22abc89d0212 0xfec1b4838d0b22 0x2f743d5438d8046 0x220c0b6816f08d6)) (q (w 0x1f2c0118913039a 0x15a636b8695035e 0x220c43b8a091acd 0x109425b841f098a) (w 0x29d446c85270a46 0x155c43a878d0b3e 0x20b408d810d0226 0x20540e583e90212))) (q (q (w 0x21c044808512f6 0x1a5438285690106 0x8c44e87f70dae 0x17ca2b4c1af0f96) (w 0x1c0c2f3c46f0522 0x149c212841f12d6 0x167c5018a7511b2 0x4342ab88750f1a)) (q (w 0x22740e58aab0212 0x20b40d787cb0046 0xdb45cf455787d2 0x25ac335878d0b56) (w 0x21942188703019a 0x1f2c01187f71136 0x269c28947f7835e 0x257e43a88778236)))) (q (q (q (w 0x29d420f85e70fee 0xfc40d787cb113a 0x1a644aa83e9105a 0x1fde210897b0aae) (w 0x167c2dc8c1b0719 0x257a1c6c3e9105a 0x10841c687f7084a 0x20b41f881af0f96)) (q (w 0x155c34c895507d2 0x266443a47f792f6 0x237c295851f10d2 0x117c2af888f096e) (w 0x1264441849b094e 0x1fdc46fc9dd092e 0x1a5c34a89770e26 0xfa441688710aae))) (q (q (w 0x21c0448085102a 0x6bc3e58023113a 0x155e4bd856907e2 0x6bc3e5889d11bd) (w 0x21da3fbc97b07e2 0x20b434c895507e2 0x1c4c3fb842107d2 0x73434b89770d2a)) (q (w 0x8c0d787cb12f6 0x262c5438d8090ef 0x25ac3c685ab0762 0x10c42128703083e) (w 0x179c43b8875085e 0x20b43fb838d14ea 0x25dc2b4889d07d2 0x73434a87130d2e))))) (q (q (q (q (w 0x22a4169876f0aae 0x1f2c421897b036e 0x262a1c6c023035e 0xabc45283b10692) (w 0x7341c6801d0bf2 0x8c44e897b0aae 0xb4c3b781af0f96 0xd2642181b71152)) (q (w 0x12ac57189ff1a9d 0x1eac1d88667161a 0x741688da707f2 0x6bc3e58023113a) (w 0x122c2f7438d9086 0xe3416082c50c16 0x1dbc2b483490106 0x6dc454884305a6))) (q (q (w 0x215c1ef8db0836f 0x25ec32942c1836e 0x125c43a84211382 0x2243b784af10d6) (w 0x6bc3e580230106 0x210c1ef801d07ba 0xb4e16081b710ae 0x2bc41a4c4271679)) (q (w 0x22742fc88a508d6 0x5f40b788830f56 0xe360d787cb02da 0x15bc27a8b091ab9) (w 0x122e44e846b140a 0x155e43a89c114c1 0x276c6ae89450842 0x6bc3e58023113a)))) (q (q (q (w 0x155a2b4c3dd105a 0x1f2c0118421085e 0x155e1ee882d035e 0x334c3d583d31755) (w 0x15a420b84910936 0x155c0d787cb113a 0x15cc5c687aa8ca7 0x194c22f8ac304da)) (q (w 0x17e4452869712ee 0x6bc3e5838d039a 0x9b61ef801d0046 0x84106810302c5) (w 0x2ad430f80290fb2 0x2af42cb80ab1b36 0x18424d84af0d6e 0x122c4ee8a410ad2))) (q (q (w 0x155c136888308d6 0x1a5438985f9114a 0xb04169838d039a 0x215c1ef801d111e) (w 0x6bc3e58023036e 0x36941fc40219086 0x9b602d8080836f 0x82160c47d169d)) (q (w 0x6bc3e542d387b6 0xe362c38c06835f 0x181a245c20b1821 0x59a2abc60b04f2) (w 0x11ac45b456981be 0x35ca3e5c0830ca7 0xd9c2f847f7882a 0x59422c8a188be3)))))) (q (q (q (q (q (w 0xb2c655484382c2 0x21de0c481bc90d7 0x196a01cc0c10071 0x30632b8639144e) (w 0x241245bc2110195 0x182a46fc11b0a7a 0x7a43b1495f9166 0x34a43c387c10ec7)) (q (w 0x1d063a0884892f7 0x22324c5c47d0bdd 0x13dc26f49999a12 0x269e5f7888889bf) (w 0x285a4e0c5f71119 0x1b4c3b54a0988de 0x3072369c8530f8e 0x144a506c99b0706))) (q (q (w 0x289e2998a198222 0x11f624c847d092d 0x96e12d8b4d156d 0x125a519cbd90155) (w 0x12dc2874a87813e 0x135409985289523 0x23346564ab5885e 0x9c62ef8270956f)) (q (w 0x165a2efc5310b25 0x2dfc1bd4ad98a62 0x2c2e6d4898295f3 0x35da5a6c5871aed) (w 0xe2c2034b4f9a86 0x4ac6544b7185ee 0xdee1bf837a96fb 0x2dc23b1c1410ec5)))) (q (q (q (w 0xbec14042118422 0x2f610380bc8503 0x257a0f4c1e90be1 0x359451045f195fa) (w 0x2dc60f18da692bf 0x2c2a434c37f10d1 0x14242e94b0b8006 0x187630e8a688ba7)) (q (w 0x9ca5eec20b1a91 0x10643fb42738c82 0x1876217861c8fef 0x6de04482d1036d) (w 0x30261c58385000d 0x30f2608c4210a29 0x1ed260dc3c70786 0x24d42ef49eb93d6))) (q (q (w 0x2c9e47f8b2698b7 0x10bc0018d0116b1 0x2d665e08bbd17b2 0x2e5263ac1750f45) (w 0x188a640c06100ca 0x34ac41c435386a6 0x33940ef87869907 0x27d64fa874283bf)) (q (w 0x71a3abc7570ab5 0x67e0d2819f00ba 0x35da654c0610349 0x2162664c1dd0386) (w 0x27ac3e64cdf9b1a 0x176e2ed881899df 0x20ac42a83691155 0x35260918d349a57))))) (q (q (q (q (w 0x3b26a7c8d91af1 0x32a40e24d738246 0x67c0e041c580b6 0xcfe19f8a8e833f) (w 0x15c2510c62f1441 0x15a226ec56f09ba 0x11ac23784db1002 0x135418b892a8ad3)) (q (w 0x35d61f68d4a951f 0xe82698c46d1a61 0x12fc183855f1282 0xd444a785149af3) (w 0x35ee1f583aa929f 0x361e42a85f510a5 0x17ba6c6c3ed1021 0x7dc3b34b5396a6))) (q (q (w 0x7de0fc87a3109a 0x58a0fcc5470a45 0x24aa6ccc03b0412 0x1f326cdc0e901ce) (w 0x311a6d2c77506ea 0xedc6c14137826e 0x11041324c478f22 0x276c6b18a1e84cb)) (q (w 0xb9c5f44d63884a 0xf7c4bd4d8385c6 0x36c667287c09b4f 0x27e243bc0f710ed) (w 0x17d444a49419282 0x36ee1b488d09b73 0xcf60b4833d02c5 0x20dc0b88c570f31)))) (q (q (q (w 0x255c32e4c5598aa 0x9b613680c88cbb 0x290a4abcd930395 0x27a45e24c578c5e) (w 0x27a639686cb13f2 0x364e3c283671095 0xc8407380dd037d 0x31ee63d882081bb)) (q (w 0x1ea26e0c2e91955 0x1dd26e1c7c903c6 0x164a6e2c7cd0a6a 0xfe41fb859504ca) (w 0x1a5434886d70e26 0x1e52132c3b70d2e 0x1e5625f83ad12f2 0x35825a0c41b1681))) (q (q (w 0x15042914dc78b3a 0x16242754dc9898e 0x1e1c0fd877e89d7 0x7cc3d147738ee6) (w 0x208c47687c083e7 0x3736690884c9b97 0x373e35b896f083d 0x23046e8c3e51061)) (q (w 0x17fc3254dd38d3a 0x374c38e87470b2e 0x17dc00e885913aa 0x375424d8afe9bab) (w 0x1c743a385970c96 0x275442c853b1ba6 0x1dfc40d810d0ec6 0x1d8c29d8b0095ff))))))) (q (q (q (q (q (q (w 0x1b1c6268dd09603 0x15f45654dd1821a 0x243c23583550ebe 0x15cc2e38b0110aa) (w 0x165c2c9864b0936 0x212c6e8871d0e8e 0x216429d82ad15fe 0x1dfc3b189d51036)) (q (w 0x181c2ff8854921f 0x14ec3a3864b0b8e 0x111437147478936 0xd3c00b808b15ff) (w 0x24740e58147028a 0x1d1c34e868f0d8e 0x213c2cb859308f2 0x1d8c29d87db108e))) (q (q (w 0xae41a74747821a 0x1c7434e86c7123a 0x434487801d0e8e 0x275440d88590efe) (w 0x15042328d5c8e8f 0x1d8e67d842f11b2 0x2b22487c4a71189 0x1d8c46c85450a8e)) (q (w 0x4b43ee4ac990a2 0x155c17f4b018246 0x64c5024dd18c16 0x726e9c96d09ae) (w 0x2fcc42985f9014e 0x1f72016c02b005a 0xb46a180610316 0x135c1c687dc9bab)))) (q (q (q (w 0x21321c6c02d1baa 0x28c6a54a7b94f6 0x1f7426b8a049bab 0x21626eac02d1baa) (w 0x164c2ef852b06f6 0x1a543898d87109a 0x23cc2b98d771b56 0x1f7426b81991062)) (q (w 0xe343cd8dd500c2 0x374c3dc802d0106 0x371c502438d8b5a 0x16744ef87dd09ae) (w 0xe36016838d10a6 0xe3442484d11409 0x28ec4b78c849ba7 0x374c03087dd01c2))) (q (q (w 0x2124268802d10a2 0xf946a5438d871a 0x213436889d8990b 0x1a6446686270efe) (w 0x212c418817d03a2 0x32143dc8083071a 0x2e0c09986231036 0x214c08481311602)) (q (w 0x276601687dd09aa 0x21342c98a21158d 0x2152510c52b10a2 0x14ac0f38a211b9a) (w 0x373629484250a46 0x37343af809f1a95 0x20c0e886950e26 0x1354294848d10a6))))) (q (q (q (q (w 0x212c0be802d0fba 0x37363bf8831071a 0x188c2828a8f0aa9 0x43440d831701da) (w 0x1094291877f1b9a 0x1f7426a89d90a52 0x2b246c34555805a 0x13544ec85230aaa)) (q (w 0x722aac02d0fba 0x15543dc80a90ed2 0x206a2aac853190a 0x288442a49d987d2) (w 0x298c34a84a50e26 0x14ac42683ab039a 0x112c246875f0f72 0x148c29480a9013e))) (q (q (w 0x155407480e102da 0xb404180a30fba 0x24e2016c8531a96 0x41c6b3444b84fe) (w 0x11bc5174555897e 0x2886542842f1273 0x2a3e56888c9083d 0x335a564cbab0c0d)) (q (w 0x4940ed4c858076 0xd040e14cd7812e 0x4160048073020a 0x2a521a0c58111e5) (w 0x161647f85851536 0x2a6e1ee809b10a2 0x20f426583410fb1 0xaa45f64341882e)))) (q (q (q (w 0x24cc0df819f06f2 0xec105810302c2 0xaa662983dd0256 0x43c390873711b5) (w 0x1ee43bf8d290a66 0x40c65382a89acf 0x359c095803b0416 0x212c0be809b109a)) (q (w 0xaa61ee87b91062 0x2fc61ee8bf10ed1 0x2fc4653cd671099 0x2a6c1a0884b02fa) (w 0x1ee404d884910a2 0xf741f1883107d6 0x329a54dc3e9003a 0x1ee43cd816f0136))) (q (q (w 0xfac42483dd17e2 0xf8c1f4801d1062 0x34e41544bf187ba 0x2a6c1f5809b1092) (w 0x16145f883dd07c6 0xf743ee88510136 0x16160be855e8553 0x268c6864a9b897e)) (q (w 0x21542e785ef052a 0x2a041f4801d0bee 0x10cc12b85c50b3a 0xf8c3ee8d5510a6) (w 0x35ec6da49a387ba 0x117c235884b097e 0x21242ce88571346 0x7404483e31062)))))) (q (q (q (q (q (w 0xfac3dc875f07d2 0x214c21982570b8a 0xf743ee82a91aaa 0x212627981628553) (w 0x143a4d1c95313e9 0x2243e449f58a62 0x15ec3e44bf18eda 0xce619c874e8af7)) (q (w 0x18bc33088b31b79 0xce41908c5f0d52 0xf8c1ae899b000a 0x107a190c3830256) (w 0x59c62286590a0a 0x96c23e8a0d170a 0xac1f483830256 0x94019824d04ae))) (q (q (w 0x1ad43c540338642 0x2a0212dc7c90e76 0xfa463143218b9e 0x12d219cc321121a) (w 0x26c1908a41148e 0x29465287d90b02 0x17541f1843313ba 0x1d3e19c8a810b52)) (q (w 0xd7414a823701b9 0x151c10a898b090a 0x13145b0841f0c9a 0x1f642c088f30e9e) (w 0x26c05280a70052 0x277465283e31482 0x95c1ee80030672 0x16a419085d50866)))) (q (q (q (w 0x18746a840dd9502 0x95c0018cf916c2 0xfac4bd461d921a 0xfa445d464d87ba) (w 0x12fc0878c4a8e9f 0x22043e4878b04b6 0xcc3a789991152 0xfac00180050552)) (q (w 0x18741f184e70672 0x274206ec32101ba 0x106c434425b8052 0x35940678b690a9e) (w 0xc861ee803307d6 0x108c2318ab91715 0x288c54a8b7f0a86 0x359419088090272))) (q (q (w 0xd7c23d4139800a 0x266c57e864d0b2e 0x2dfc2a388511112 0x126c1ee88090a56) (w 0x222a190c139094e 0x129c43443398bf2 0xc840198c1d08c7 0xce06e8cc50272)) (q (w 0x244447f82c10925 0x269c01d809b0862 0x2ec40ee83dd07d6 0xf746bd40dd8256) (w 0xb061bc8c868273 0x40c0b184fb0071 0x1e415280c511fe 0x10a42a64321975a))))) (q (q (q (q (w 0x24cc5c980350206 0xb041908007049a 0x3741f58d77134e 0x77409c809b0076) (w 0x376095803307ba 0x21343af8a3710a9 0x93627c88488273 0x203206ec0dd0c99)) (q (w 0x38450242c188de 0x1144189432181ca 0x10bc4a28061194a 0x35da189c46b142e) (w 0x1ac036437987ba 0x254535846700ea 0x108404188de80d7 0x116c13f85e480eb))) (q (q (w 0x2c1432f86228853 0x61404881da88a3 0x11ee04e892688b7 0x124e5af851d1731) (w 0x153e61f8c3d17c1 0x107a30ec2830741 0xd4c32c447d88fa 0xd4e26386310a46)) (q (w 0x14dc30582bd0529 0x18c62538c9308ca 0x116a326c10d1181 0x2f4423e465f840e) (w 0x30e428f447d885e 0xf2c1e7800c8fb3 0x21263858558901b 0x308a499c3e50041)))) (q (q (q (w 0xec4331499b85fa 0x20b41f1802093a3 0x17dc61188a88043 0x27dc5184a0d902a) (w 0x15cc50682fb05ea 0x283640a85f71152 0x288e456852b06f5 0x6d629587b30369)) (q (w 0xfec159891d035d 0x164c38e86df0d3a 0x12bc2fc88a5036a 0xd9c2fb88a9141a) (w 0x215c3c68201102a 0x1f4445647b385a6 0x1ecc0104a0d86ea 0xb4c50688568043))) (q (q (w 0x1ece40a85f9114a 0x192c2768aef0c59 0x164c3e888ad0c92 0x1b6c36e88cd0e32) (w 0x128c0da87b31352 0x226c432849b093e 0xb4c42b878d0402 0x36cc45480210ede)) (q (w 0x13b640a85f9114a 0x8041ba853b1b45 0x22b423187d08c5b 0x17e445284ed0c5a) (w 0x215c3c68815113a 0x22a4010876f05a6 0x2ab432444639b66 0x164c0a488ad09de)))))))) (q (q (q (q (q (q (q (w 0x127c25181b50fa2 0x89c44d88650936 0x1b6c34588cd006e 0x22944d486dd0e32) (w 0xdc4100876f0bf2 0x846d988a908c6 0xb4c42b88150f1a 0x18b45118596806f)) (q (w 0x26a436e8719006e 0x36cc454846306e2 0x205410080210ede 0x223c3c682d310ae) (w 0x36cc64f88a88043 0x5260918762806f 0x22940dac4af0fa1 0x592113c8150bf2))) (q (q (w 0xd7c07c8167017e 0x2b4c17a899f1462 0x215c011860b0aae 0x223c456853105a6) (w 0x3224381814910ea 0x22740108abb095e 0x263415c8c14817f 0x424090882d06d2)) (q (w 0xdc11388ad017e 0x3224381814910ea 0x17e44528abb095e 0x8c4478815113a) (w 0x22a401082d310ae 0x227405840219b66 0x137201bc8151b6e 0x2514055800914d6)))) (q (q (q (w 0x22941aa846b1922 0x72440a80370bf2 0x2bcc68640378042 0x22a43e880bf9ba2) (w 0x842fc88a50bee 0x6da07cc2d3102a 0x2eac1d883c91a06 0x126c2558cd30f56)) (q (w 0x220c2fb88a901f2 0x843b78089006e 0x8c4478815113a 0x860d782d310ae) (w 0x82011c53b05a9 0xdac1a740219266 0x13c0388218806f 0x6ac1cf855d0536))) (q (q (w 0x13e34886cb12ee 0x1262038c5351431 0x3e62358431014e 0x1c4c28987370b2d) (w 0x52634c869512aa 0xa620abc27902ad 0xfa440141ab897e 0x5d43cd41af87ba)) (q (w 0x6be2fb81ae8433 0x17aa113c4171ac5 0xf9c14a86070b72 0x12f455d809d0b92) (w 0x1e2c3c48279895e 0xfb43bc85f70bf2 0xb4e5f980208537 0xdc62c7850b0ab5))))) (q (q (q (q (w 0x10c62ba85770fc5 0x61405e84ff0209 0x107c21284bc820b 0x5cc010446391fe) (w 0xfc414d877282e7 0x1e1c0ee859b19c2 0x127e5cd80208537 0x128e3b889711121)) (q (w 0x20aa1c3c3870689 0x82276c78b0222 0x18dc01044ef8c4a 0x182c59b87e889ff) (w 0x14d61ed87f88a17 0x7422adc57313d1 0x46c0be8cbd18a2 0x189649580208b93))) (q (q (w 0x179413ec27d02d5 0xa6c65144298852 0xa6c3bf46378222 0xb9c3a88d828537) (w 0x30ac0b242e785c6 0x8cc616810108aa 0x1a2e0818bc688ab 0x82348c9750041)) (q (w 0xc5401044d189a2 0x18ce3198020862b 0x82310c6210041 0x167401046238c46) (w 0xc6618c80208b3b 0x8218fc60f063d 0x18d4010462f8c5e 0x131e26380208c6b)))) (q (q (q (w 0x82265c4cb0041 0x183c26c44cf899e 0x138630784e089b3 0x8226bc4d70041) (w 0x183c19144d589aa 0xc76307831c8647 0x8218bc3170041 0x183c2cf4703942a)) (q (w 0x1cde51f80208b3f 0xd0a3a8cab90041 0x183c59443438c1e 0x1dbe59f80208ec7) (w 0x823b9c8d70041 0x1f7c010477995be 0x1eae3f880208f1b 0x82364c6c90041))) (q (q (w 0x183c59547b39676 0x1f7e3078b6e8fa3 0x2d8a3f8cb470041 0x2a9c01048038c1e) (w 0x159e2b38020902b 0x82416c60f16b9 0x28a4010485795a2 0x21d65ce802090cb)) (q (w 0x2802441cbdf0041 0x2324010488f8c1e 0x22764b980209137 0x82452cbff0041) (w 0x183c61d48a9968a 0x23265b98020915b 0x8246bcb990041 0x2dac010492b98d2)))))) (q (q (q (q (q (w 0x13602680209267 0x82354c6a90041 0x3264010430f861e 0x1396272802092e3) (w 0x824b9c98f0041 0x318c010428d851a 0xd6e307835a92eb 0x333a31fc60f0c7d)) (q (w 0x183c679498f8c1e 0x28363078ce69403 0x822f0c5e10041 0x183c6a64a159a7a) (w 0x1a0630786809433 0x82511c60f1a71 0x23d40104a299ac2 0x28c666c802091eb))) (q (q (w 0x8251fcc9d0041 0x2fd40104a4798be 0x2a9e3078b8a952b 0x137a477c8ef0041) (w 0x2ad401044df8c1e 0x2ae65a88020956b 0x8226ec60f09b9 0x30840104ad19b36)) (q (w 0x2bbe62b802095bf 0x82275c4eb0041 0x2a3c0104b299b8e 0xe361c68020951f) (w 0x2fa228c4510041 0x124c01040bf8c1e 0xd4e1a980208927 0x82307ca3b0041)))) (q (q (q (w 0xd040104a3b9b92 0x8601680208683 0x2102016ca490ebd 0x36e420f4a499216) (w 0x2cae2f48465032a 0x22420ffc20103fd 0x1afc6264b3b9a3a 0x14c44424b3f8dae)) (q (w 0x24644424b4590f2 0x36c0d281c2968f 0x224459787ac96a3 0x293c25f865c96bb) (w 0x2d8e20a8cf68cbb 0x2dae20d84690fbd 0x106c23485830fbd 0xffe1ff840696df))) (q (q (w 0x22da0adc15b0189 0x8043874b738082 0x1c3e3bd882303d6 0x206c37081e51045) (w 0x23e441148139026 0x122c07b87d491f3 0x2f74612445b88b6 0x116c550809100e6)) (q (w 0x209c58683ed0ffe 0x4940d8848a88b7 0x209c586845b19ae 0x3140398aa08363) (w 0x138c0d8445b83b6 0x1ffe2fa88288363 0x276c566882b14a6 0x30a403c8bad116e))))) (q (q (q (q (w 0x8441ff838506fa 0x363c40d83d307be 0x23e43ad80430362 0x204c3cb8589161a) (w 0x6c60ee88270e1e 0xf4c1ff8b8106f9 0x6c40ee8d8f1036 0xcac53387d486fb)) (q (w 0x2de05b8091012e 0xffe413810311fd 0x2a84393827502c1 0x71c05e83d507ae) (w 0xffe05b80c307fe 0x6b40d984031b31 0x1cc55081db0656 0x2de41380b707fe))) (q (q (w 0x58433282750ca1 0x6b40d98aa11b32 0x31422d80730656 0x27405b83e10192) (w 0x309c6458726816f 0x2dc01d80410656 0x2de0d881dd06fa 0x2de05b88130f2d)) (q (w 0xf8440d82011045 0x1dec54c80b70ef6 0x23e43ad40b7816e 0x140c42140b7816e) (w 0x39c31141ad8836 0x6c619d839481cf 0x6ce0848cfb0809 0x1d4445282a51961)))) (q (q (q (w 0xcee59a8a408657 0x8e44b086c913b6 0x199c152880686fb 0x199c151869106fa) (w 0xcae11c832b06fa 0x181c1bec8b306f5 0xe5611c89610bb2 0x2494151859f0bd5)) (q (w 0xe561ca832b0cce 0xe543c180b115e5 0x3132195c2390656 0x1e0a1cacbc5136e) (w 0xf1c45643ff87ae 0x308c0fb43c7846e 0x1e0c1eb8403854a 0x27fc3b4445b941a))) (q (q (w 0x18d4101841f13b6 0x27fc19c45d98cc6 0x1daa328c41f13b6 0x107c4ed89ff0bf2) (w 0x18d411c86510bb2 0xb9400e845b0cc6 0x142c333858b05e6 0x1766179850a88b7)) (q (w 0x116e2ec845b03ed 0x116c328c2f50a15 0xf5c1e8840288b7 0x7da22dc45b0807) (w 0x116c1bf84030ca2 0x19465718b0c8807 0x2e0422d84030472 0x19445c044038806))))))) (q (q (q (q (q (w 0x2cd459646518472 0xffe32883fe8e1f 0x276c2fc8dbb10a5 0x17e445348138d22) (w 0x74348881311f3 0x8dc22982e5199a 0x194420182390462 0xffc331862709d6)) (q (w 0xb961eb85d907ae 0x20e441a89f30f6d 0xd1c00d8799106e 0x19461e885d887ff) (w 0x20fa409c5c70c95 0x2fec00e483598da 0x20d4550c5f91533 0xda407948358b3e))) (q (q (w 0x1b5c3a4836106ca 0x27e436688e90e5e 0x214c3f78893076e 0xa5c5508d110f4e) (w 0xcac32882e50806 0x20d641a83070b3e 0x212a550c9670351 0x1ca433342198432)) (q (w 0x173c4928ac90e53 0x165441c49258472 0x191c31386610ae6 0x1b6c36e88cd0e32) (w 0x21142ed883107ee 0x21e2564c6090b8e 0x27e42ca8acd98ea 0x1b5c36e88e90e32)))) (q (q (q (w 0x16540ba821c965b 0xfdc0d4884b0f36 0x5d444241a9965a 0x27e410c86e506d2) (w 0x259c2ca871d0cfa 0x2b242b983470352 0xec41528af30936 0xb9449283c70f06)) (q (w 0x100c32888350656 0x2a3432341a9868e 0x212c55b8878843b 0x27e44d586cd110a) (w 0x1f8415a8b468c8f 0x1afc474872b0736 0xfb400e8a4b0dae 0x6c3238d1f0432))) (q (q (w 0x19843138a011846 0x2b2418381a91646 0x2bcc304849b0b8e 0x1e0c1e383b1054a) (w 0xcac1a38835124a 0x6a632882e50806 0x1a4210cc3690439 0x6a4403850b0546)) (q (w 0xdf457988a4843b 0x6a411c821d0ea2 0x1404659858c843b 0xa94333832b0cc6) (w 0x3210ec2e5043a 0x2b8c17a84570c36 0x177439f8c230c0e 0x269c0788b0d03ba))))) (q (q (q (q (w 0x25ec07b85890756 0xbd403c80ca8547 0xb9617e850a854b 0xe2c00642f587a6) (w 0x25a4195c843070a 0x1fc07b81bd01c2 0xf4c22d82f518c2 0x7742c582a306fe)) (q (w 0x7943d242a38012 0x22da17ac8890f8a 0xbf4078841f0086 0xf1e2aa862286fb) (w 0x3943cf83db0f32 0x240028b830246 0xcaa22bc37f0f5a 0x15fc3d0845701f6))) (q (q (w 0x15cc040837d0a02 0xbf454b44578012 0xf6c1e383fe8bbb 0xcac5c18123149a) (w 0x14042bf88791122 0xdf40f280fb09ea 0x142b981df08ae 0x7842ee808105ea)) (q (w 0xdfc22d800903ba 0xa8c6bb83dd016e 0x14c43ca8622878f 0x48c52683db07fe) (w 0xcac3df81091706 0x3ec27a85010afe 0x1f043c88ce506fa 0x177404083c7163a)))) (q (q (w 0xdfc05b845b05ea 0xa8c6bb81e107ba 0x15cc0ee80050012 0x302401d816a8547) (w 0xe141c5800a8657 0x5ac1e68d3a878f 0xcac37483c7080e 0x9b2195c4fb0a06)) (q (w 0x3c420f837d0086 0xa8c3e08ce50656 0x7842ee82fd05ea 0x35dc1bf845b03ba) (w 0x4db 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163421989087055435124835434502),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,14362787926),(14,1425454),(16,8486470653388992168000),(17,36574175444388092634726425),(22,9150449851753615007760),(25,16711606407),(27,11437526291493953937430),(28,66498631664601462463430801),(38,136903963148402),(39,69287875487295499042946359508211023889),(41,11843327642267988451354),(43,27808651550416138681237526),(53,114362967793803),(55,1080985420160958606),(56,12618117929805699014681),(58,60149335686491133622616095),(71,837768498281513018),(73,3894655970672827581642032573849633),(88,132506453762257),(89,27808651491859996669722653),(90,7674566196924947456136),(91,12214255649),(94,8117283551094550700171),(95,74962293083604824123113587),(96,9187523509178924064952),(103,1121528812863488158),(104,239478555724302879372056982676053456799775627191435274),(106,9150666051479267909830),(107,282270278373146871828672757766),(108,534854176828936409132123234440),(109,8117414157133615882380),(110,12282028065),(115,1098993768202395762),(117,950361788171845811),(119,1121528809910419486),(120,1085492868750647441),(121,61479228978961837655872615892151238690),(124,120410953080967),(126,8117409665079062012051),(130,544759207414955676838015410315),(131,859166961513258265664530341919),(133,720663361889681553),(155,968374535332282392),(156,106394327428013047157358624),(164,86745666869564125003120662),(165,1544752266454679566),(168,37887480728195765903539943364824760456),(171,127006882013353),(173,537328847096122236276697055372),(185,136904365752434),(192,122407096840672632358789126),(200,8855279415932480438384),(202,1080980472493310064),(207,4462669911486872350414054800654482),(208,7822338331537795268742),(212,132502761922615),(213,284755831075917288663247339551),(214,68916926138282329018409110),(215,12281847872),(216,9150449855604658192552),(217,8523368639639487447063),(218,136905372786833),(219,19647258389713345988214801),(221,121508719665298),(226,36558191914900458220800452084559372427),(233,85222285762590),(239,711654513232322591),(240,86871888756769),(244,2398324453952106733582),(249,702614322790277145),(250,8855139800492855271457),(251,105563586428961),(252,1121514518809354390),(255,864770299802165273),(263,37887237359087562859652910133361606792),(264,869298093518168209),(265,123314123386405015691821122),(268,36574286156377732552253472),(270,16174653495),(271,74962256293708263219937418),(272,94018043199622),(273,98416089710726),(274,124804368777350),(275,1085492868951908491),(276,14905419600110310195234),(277,92918531571846),(278,95117554827398),(279,99515601338502),(286,23757373539),(290,1035927976296177703),(292,10847144907794660253702),(294,7859263322892843270280),(297,1044962122311065646),(300,819750800968704134),(301,13959880839),(305,136905641304273),(306,390660774542806199975480254115423709274138),(307,7870367244415686452791706793541649),(309,125732122414916735919767560),(310,8892326025917540605982),(312,1121515067961319577),(313,1035928528602734689),(316,72846303811257768353177745),(318,70427898747188300177637512),(320,8892371075658583056529),(322,13282160193960348811304),(326,131951999467550),(327,15168135343),(330,837765199746654346),(332,284755831075894770665110487071),(333,105563317084184),(334,11806208973589243486237),(335,117570471175457090184601610),(337,1085489016835563553),(338,72845455256526777952116872),(339,56826044448500371395133588),(340,963870935370252352),(341,6936768500368374210705),(343,86742825904327641916506138),(350,114362766729391),(352,1433739),(353,15168405677),(358,117269494144196338226946082),(359,29319808829428677921341469),(361,127006881923186),(362,36574175444400737622622240),(368,2271877479334687806636249575604240),(370,132504104698001),(371,475423383278404302773246763041),(378,125904685858849),(386,26106183779),(389,282280554095039643588122443794),(390,11289920815357093109778),(391,127005875413106),(393,8523422703179806466187),(394,99517816004722),(395,100617327632498),(396,842271545871089778),(397,837769598330101906),(398,837769598330101875),(399,819754100241612915),(400,14698078355),(401,837769598262722675),(407,1080967826968477808),(409,16174669969),(412,15435825199),(413,132505849692361),(414,7969808679346279465096),(415,14765465781),(416,564566854461908038103224868978),(417,136354207531123),(420,132506654949577),(425,9187451444438664429682),(426,14698545294),(428,118761685926089),(429,9150666051479267893363),(438,11806208973589042167833),(440,856683826994317094600625569815),(444,100615918420001),(445,16712081624),(446,596756015529609654054310518924),(447,16712081601),(448,8855270421928506237040),(451,75264635151416730710327444),(454,986393881107906624),(457,75264192533143952200892568),(458,287236849089221411387440816150),(467,14698520763),(468,62871706577752443885592712),(469,105563720646689),(470,12618090910408166268950),(478,247606446115881701997610811420),(483,8412584594056007590027),(505,2398324453952576544793),(511,539806541522675632447970295863),(513,16174653473),(514,963870386419859479),(520,19109721485375914416294164928141738016),(521,14794739153262386675778),(529,1026942225236975816),(532,614090803631881119930512515220),(536,117269494288334069109948482),(549,128102769434758),(552,66800900017501816283611250),(553,132506453508272),(554,534853270134576201759936684176),(557,136355616497697),(558,72846304000435343800713398),(560,181424519471114),(561,8412683688093364248721),(573,8523422700977024843921),(574,8523364152535352983654),(579,7564011834922329391252),(581,65289410557456870878118033),(585,38386042735230309766337391595998986354),(590,1670883296013762582),(591,1017933926738837618),(592,1121523315305160857),(593,871584749912809560241613758496),(600,72845344589573134576918664),(606,114362498146449),(609,132506654941350),(611,118211795902578),(613,120410819158130),(615,117112149532786),(616,120410953375858),(618,118211661160562),(619,120410684416114),(620,981902380739747955),(622,8080637785666051260531),(623,1103501769634365555),(624,981902380672106611),(625,14564114486),(626,136904701296754),(627,14362820694),(629,117110606110834),(630,8855256894083166822423),(631,124258908258418),(639,16443154546),(645,16174776496),(646,136904701657289),(651,1026940026482221198),(656,68916704763853643288092819),(666,124257767375020),(667,132505111445677),(670,1292580927314640918),(676,9187564043226448322713),(677,1121523314298642585),(679,75264524642111064458494120),(680,136354006220952),(681,7626485626920758319577906935300162),(682,299616249518986732075724759071),(683,16174940329),(685,1032476752812825342963425402906),(691,986407080079990898),(692,4381530376806428834236605427556488),(701,1080950779504238625),(702,120960977551507),(704,1026942225773822109),(706,12765556771658043711519),(712,136905372786893),(717,83572547919905),(718,15504007282),(719,15436898419),(720,8855405529915917942896),(721,206716307021912),(725,2398346975798534291481),(740,284755831075917288663582760974),(741,5903674262249538740366),(742,113652751966364216383176756),(745,846816880043695580120248672326),(748,132504104698029),(749,9150449853955188408377),(750,132504910045329),(751,12987052816778924843040),(752,9187559539074112217202),(753,111611974123661),(754,1117024664621220008),(755,15168037003),(758,136903694680245),(760,132505983983792),(765,217710819328046),(775,986407080079573106),(781,1515701),(782,1414224295198343194),(783,136353804386393),(784,134155586650226),(785,134154512908402),(786,136903291977842),(788,225329570665063748400385769478),(789,8892371100398869782673),(790,36573585072016539659739153),(791,16712114290),(792,132504909987978),(793,136905640812658),(794,16443416690),(795,58035154640940006470066199),(799,9150688560678224183411),(806,86441553675610017862246425),(807,118761685925911),(809,14698487950),(814,299616249482075199291347124249),(815,716158662482206859),(820,16711639221),(821,14351864145614343323654),(822,1035945575596540038),(823,14315123789751604543522),(824,2312442300355490579888528234397714),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,3449143),(829,3514655),(830,3547451),(831,1121530463204966609),(832,981902925864427635),(833,64383048328715367900954771),(837,4462657536922256616090412386558096),(838,3514649),(839,3547417),(841,65289705903524282327285908),(842,3383583),(845,1121530462063755417),(846,3547423),(847,14499591230488700059682),(848,14647165183078376472610),(849,14794739135668052885538),(850,134155184021661),(851,3187043),(852,136903694680178),(853,14352026281799475060742),(856,3252579),(857,9002839869819446337684),(858,10551929459065653248025),(859,14698619093),(860,3186995),(861,1000285777286429109445917474850),(862,136129065463174158265326177157794008154129),(863,3383607),(865,10588683330128273858582),(867,3547447),(868,14698586226),(869,3416379),(872,13872496542762679066649),(873,569510452340436130371662635030),(874,80273610948675),(879,3547457),(880,106115086336030),(881,16617236399593237087901235419493253126),(882,9150404801458388541468),(883,14942313105852063088706),(884,711649014735487006),(885,15052993570294320398402),(886,132505111445679),(888,3689727158897085054986),(889,1035908187906162790),(891,16926990841650492131713038),(892,3383639),(894,284755528881373903497283764246),(895,3514711),(897,986406529451376754),(898,3383643),(899,1292583126337929242),(901,3514715),(903,132506655146185),(904,1080944184179867760),(908,3514721),(909,702641815480746012),(911,1116972981198831736),(912,3579060201952221806617),(913,12618090910408166268998),(915,819754099772031030),(916,119860257849500),(917,3383667),(918,3416435),(919,3449203),(923,1017933926604423282),(925,8855419042361449373723),(927,132506654941329),(928,846816881224440323224990384150),(929,1026919683100868776),(931,614076294640189571752417296415),(932,11806208973589243494429),(933,1950094376806252576),(934,127007150432391),(935,1499249),(936,16711909490),(939,27808651527870649867649038),(940,106108710928407),(945,8043753311868605218931),(948,126456722620463),(951,124259244089458),(953,127558852591730),(955,968361341193633816),(956,968391028410359922),(961,136352059727987),(966,124259646742642),(969,1950089428668399638),(981,124259109585010),(984,86441553801710807428620317),(985,15503802482),(997,14698487823),(999,123616834470152191827386402),(1000,8523377665534265466995),(1002,819735405792378934),(1004,75264635322574959376261330),(1006,864771402066083904),(1007,8117553798412569755763),(1009,14315123807345938333762),(1011,981864992377716826),(1012,14027391164),(1013,80273610948704),(1014,36574286084320138514333728),(1016,972895729294139506),(1018,66497856761726133561622673),(1019,118210990121095),(1020,124257297612972),(1022,13758505102),(1023,126456051933238),(1024,116009685147786),(1025,981903480452620403),(1028,118761685704839),(1029,57128644878783260614418486),(1030,8412584596254762442899),(1031,188022327369750),(1032,16108011694),(1033,1693481561116835896),(1034,124259378307186),(1035,1116992773347090489),(1039,12654984380961251581974),(1046,1121516168412733555),(1054,125359023669390),(1057,564567458592767445992035500180),(1060,1932094823784398922),(1067,127008157376626),(1074,990912325082046578),(1076,136905372762316),(1077,132506654679089),(1078,11806461178465904492561),(1080,11806208971389213605905),(1082,68312389450507019835555954),(1083,56826413324833400894414988),(1089,8412701698093558743154),(1095,1117027410380226675),(1101,127008157278322),(1102,136904365719666),(1106,16711647346),(1108,124256962101362),(1110,136352059785331),(1111,1080969473349263407),(1112,126453434687504),(1113,125359158403281),(1114,13557153873),(1116,2629919),(1117,1425521),(1118,1117019161626460249),(1119,1117024659184681049),(1120,10551947470165694996502),(1121,6420237140058287759494),(1122,13960323270),(1123,13758750865),(1124,136904768422002),(1125,1292568830941724704),(1126,3449209),(1127,8043645193034236928064),(1128,72845455022315401898295328),(1129,837722313356206107),(1130,127008022683795),(1131,8338874179505261527154),(1132,1026940026482163865),(1133,29319698112917294823981078),(1134,36574286124865180886564896),(1135,26297162157928485549760526),(1136,8486484160886587252763),(1137,2892063),(1138,93696068076206599713513494),(1139,4464580488031405129753),(1140,3383611),(1141,1589803657770450970),(1142,26296202859679909463449626),(1143,15369388146),(1144,594245071879327059109264850984),(1145,14765744338),(1146,990912328974811250),(1147,118761685909639),(1148,136354877866031),(1149,1026940026280788110),(1150,1589833896957722674),(1151,125358554357905),(1152,1026937276897755275),(1153,8855419025868775497821),(1154,10551929453568162258958),(1155,86441553801713007995387935),(1156,708131022280062442320593084447),(1157,8855301932278463569979),(1158,127008761110663),(1159,16174915782),(1160,8412683683694915035271),(1161,10551947470165694996494),(1162,86441775180659589822799886),(1163,86871082803233),(1164,11437526296992653131814),(1165,118211527385238),(1166,10551974489564368805902),(1167,837771247731761298),(1168,16375980203),(1169,2629947),(1171,1040456872677785742),(1172,1121523864993988761),(1173,8412701704137785655410),(1174,41210936098294595000270728518506381343),(1175,86446239720617418101612566),(1176,12952387614),(1177,124257364779122),(1178,2892097),(1179,1581169),(1180,13288988811),(1181,1292586425543950368),(1182,1589821252104241226),(1183,8117436675131752743052),(1184,12802558334100885135386),(1185,2580767),(1186,127008023118026),(1187,14698520730),(1188,1121523315976298665),(1189,2629943),(1190,1445686270402805782),(1191,26297162157928486757777430),(1192,16926990787607296603275286),(1193,1876188),(1194,3449175),(1195,27808651527870649867649046),(1196,26599578080260235488083990),(1197,3088727),(1198,3579078226246335963158),(1199,1117025214175772872),(1200,125359158419656),(1201,1117010367546597430),(1202,12654903332112488210463),(1203,1116998272918749241),(1204,1876156),(1205,118211795427475),(1206,864778549428609088),(1207,14698619081),(1208,8338910223695174844530),(1209,127007150391410),(1210,131956630470770),(1211,3416411),(1212,2842967),(1213,105563720712225),(1214,118211460276366),(1215,1121523314097250473),(1216,1085494517078286505),(1217,7674737343057508827270),(1218,1704075),(1219,8486484121853924925523),(1220,8486340029205837258813),(1221,14027432106),(1222,19647110820264355939139598),(1223,136352395272307),(1224,62870636662092568835793031),(1225,15369650290),(1226,2804242887868810346502),(1227,132505111175335),(1228,1080981568514555993),(1229,16174817425),(1230,1080983220869267598),(1231,72845455022300008735506464),(1232,8412683683694915084441),(1233,120958292951208),(1234,131955691233424),(1235,125906967576609),(1236,11806208971939372072977),(1238,3039553),(1239,8080646800016091431062),(1240,1116998273120780461),(1241,7084382987553988771984),(1242,2842935),(1243,3039543),(1244,118211057139847),(1245,65289669010057027776749704),(1246,112443752355270242096283730),(1247,13288718417),(1248,16106913839),(1249,761917),(1250,26297162157915841098891286),(1251,1693488165703065656),(1252,13872496542212319518776),(1253,15167873163),(1254,16174940209),(1255,455612715245090992391564951686),(1256,1998909),(1257,986375739971518560),(1258,1116998272919207993),(1259,19647258443765338347929626),(1260,105564860842038),(1261,132506453704913),(1262,14698463374),(1263,15167774859),(1264,1026919682631098536),(1265,1666466560019808306),(1266,1802357),(1267,136903694655641),(1268,1032508487927246966222481711130),(1269,7084369466306188484638),(1270,13651108582383788974135),(1271,1026941125658230984),(1272,26297162157915291007500302),(1273,29319808829440772280672285),(1274,12618117935304398225478),(1275,1802421),(1276,11585073225236054728730),(1277,215419400557778545337688121373),(1278,132504641192071),(1279,132506654998729),(1280,9039945047492867580019),(1281,1026938922607952007),(1282,14698561690),(1283,1040455769877454919),(1284,127008022577291),(1285,1080959577744744497),(1286,132504104575091),(1287,12618469225971206258775),(1288,127007083077774),(1289,118761685852310),(1290,118211795632242),(1291,127008023068814),(1292,1117016964885495923),(1293,8412710711340798976150),(1294,284752505349182113926925770781),(1295,132505581207753),(1296,1040450275608223878),(1297,120406053806195),(1298,8412701704141543784598),(1299,12618009843414642122777),(1300,124255217016946),(1301,13872496542762007986201),(1302,9187577558973267247304),(1303,111063963394187),(1304,68916815462319288170643570),(1305,69823804794779357802520714),(1306,29319845722916825407553568),(1307,12987016787981636993041),(1308,891800697821118603),(1309,968391028141899890),(1310,98967590600800),(1311,1121515067424546930),(1312,14698545350),(1313,136905573990569),(1314,118211594494102),(1315,9187505481584932495474),(1316,8855301948774091194429),(1317,792356585258722879859044245536),(1318,14362001441),(1319,10551929440923711389721),(1320,27808651491856696322809878),(1321,127007620407462),(1322,126458200195277),(1323,16926990841650492131688462),(1324,132506721984681),(1325,62871485144761566481203340),(1326,29319698144468883111936022),(1327,981904030141407378),(1328,26599578080272879938953242),(1329,29319698112917294823981070),(1330,10551803340134145040406),(1331,66496823744058005826723980),(1332,127008023134358),(1333,13959913611),(1334,29319845736440270149648410),(1335,1400667868462891030),(1336,900821639964467334),(1337,12765664862997775466522),(1338,1851597),(1339,16926990841650492131721238),(1340,1085494518957400233),(1341,1116998266677551168),(1342,131951998918686),(1343,58035339135439730027274273),(1344,127558852468871),(1345,123615100291544634567647238),(1346,1040450275607920774),(1347,114362498277521),(1348,55616491349509745386070151),(1349,972895731106373811),(1351,1040456872812445810),(1352,1540347076943732806),(1353,13556654151),(1354,127558852329586),(1355,132504909906065),(1356,15168020526),(1357,104576326557677776622018591),(1358,15168053423),(1359,1035945575999684808),(1360,792356585627846976845457915936),(1361,29319808829438023770046493),(1362,240188176272882659873069162527),(1363,981904029939548275),(1364,125359493906632),(1365,10551929453568162258970),(1366,289712427268365160154757873716),(1367,542278793642921171429886263318),(1368,1851611),(1369,127008761045127),(1370,1040449723704696946),(1372,1121520566325100658),(1373,16174424203),(1374,16443465941),(1375,14698233995),(1376,27506309415048039130251290),(1377,12765561280205473407007),(1378,958557),(1379,1998941),(1381,80274080784430),(1382,981870487116668955),(1383,80274080784414),(1384,136899600736370),(1385,136355616858326),(1386,11437373169657520209951),(1387,136903963377845),(1388,12987052816778589241376),(1389,127008090284242),(1390,12618009843415447429145),(1391,120958427046002),(1392,1121528264047395029),(1394,1292568831210225696),(1395,62871226962395530910769183),(1396,284744042757759830836367278102),(1397,1121521666239332552),(1398,7121294485151041167390),(1399,136903694557298),(1400,8412701696994047139994),(1402,544755278406032920444406988938),(1403,1117025214175502509),(1404,9187564041576308637888),(1405,3039579),(1406,16175112368),(1407,136128400686889749762659555718424179056646),(1408,7932964726946336424000),(1409,29319845722916825407553565),(1410,851282596369686674),(1411,10551947455322220896270),(1412,8523422703179605270682),(1413,936857585822449803),(1414,125359158263965),(1415,132506654679185),(1416,120906233092572646319226962),(1417,1666456664415027250),(1418,1558357077675171922),(1419,14765695187),(1420,711654512695975969),(1421,47153494035810483368894497),(1422,1085462078800461854),(1423,1745107),(1424,132506453745868),(1425,136354207572083),(1426,777520038599202472565867233302),(1427,1026938926768726151),(1428,127003996086386),(1429,1080990369574453448),(1431,12765583798204147130397),(1432,1121523315976626377),(1433,1040450275608436886),(1434,16174883015),(1435,16174882992),(1436,1085495068847743193),(1437,1117012562409136157),(1438,132504708784326),(1439,11843327641718031310870),(1440,1121528813668974797),(1441,1044962121573015718),(1442,1117012560395837527),(1444,5050894460773731803735194545209366),(1445,15168397517),(1446,995415927058317345),(1447,8080619765770252140577),(1448,4462669911486872350414054800588938),(1449,909831041061339274),(1450,120960977199243),(1451,14905428604010761609222),(1452,69823878815974173909106862),(1453,127008761258150),(1454,104581233684353502224728123),(1455,8523413684433464967302),(1456,1040450275608019079),(1457,136354006147224),(1458,132505581273289),(1459,29319845686869884500394006),(1460,16175014089),(1461,990912328907726963),(1462,8855274888140710928435),(1463,120410886217843),(1464,19647221500728248306376718),(1465,62871263855899622390243468),(1466,8560329705972183711912),(1467,7932816107058786025568),(1468,1121523315238314134),(1469,103375185313602399407587400),(1470,824242854582894622),(1471,1121521666105204940),(1472,14765367453),(1474,1121521666105114777),(1475,14765605037),(1476,1026942225639629000),(1478,14765531293),(1479,14765482157),(1480,8892199937224012447774),(1482,8412701700842472407194),(1483,7084346957107501006992),(1487,960671696029296940649682370594),(1488,1589806406348177440),(1489,132506654875817),(1490,5903674262249538699403),(1491,69521130730605173451858054),(1492,11806208973588706598929),(1494,53199119357155448965939336),(1495,65288783368158364753354897),(1497,127007552954503),(1498,111063963148427),(1499,121510732496924),(1500,127008157278374),(1501,11584825526706189361181),(1502,127008761372838),(1503,1026941125120966798),(1504,8523413693779313803398),(1505,86869069840414),(1507,544755279439118145865691332752),(1508,15168315591),(1509,284753715308032908034016804895),(1510,515043205641529215043431448602),(1511,11437499272096421175334),(1512,15369691238),(1513,128107534688406),(1514,1121528813870317752),(1515,65288783458239153595138196),(1516,127008760782983),(1517,15168233615),(1521,26296202859679909463449614),(1522,8043744286519219970071),(1523,1540189),(1524,810742502202261534),(1525,7084252339176946802713),(1526,864790096045736000),(1527,1031429878388105249),(1528,8855148803294063091727),(1531,995415378779332754),(1532,65289410570967669760229511),(1533,15168037037),(1534,837755298839748666),(1536,435806883542358030672054009992),(1537,127006881923171),(1538,8892141388779454971934),(1539,120960977182859),(1540,8412584594056007590023),(1541,118761685377159),(1542,1085494518957547689),(1543,8892141388778314014750),(1544,1540340479806816278),(1545,65289410719586457463455889),(1546,240186664156269352916145717279),(1547,127004197142558),(1548,34760233285634986286137366),(1549,124807254859944),(1551,896308694488260742),(1553,16174678161),(1554,131953609588783),(1558,65288783476248604570755208),(1559,96217066496030),(1560,995415926386376732),(1561,1116991675178483832),(1562,126458199654539),(1563,103371201321300480420937750),(1566,124806650757288),(1567,1026919682631073959),(1568,869293696008462448),(1569,8412710711340798935190),(1571,777474102996887604790609461278),(1572,1544798451580813362),(1573,1292581477406097430),(1574,11437499272096421175318),(1575,810742502202146832),(1576,3039519),(1577,981886983952621703),(1578,8043618172539943247899),(1580,9799024774),(1581,11843354684208932642848),(1582,1035908187906162735),(1584,86871620321313),(1586,1035926881885814886),(1587,1085470326144606353),(1589,11437373169657520111647),(1590,15168135341),(1591,11843201538727830872090),(1592,981890282486972449),(1593,968367938397724810),(1595,1482845),(1596,8892109854235006476430),(1597,8043618185727237677083),(1598,16711983320),(1599,86441553675605619815735313),(1600,8412701700842337722507),(1601,864793393237540897),(1602,65288156192370657376477319),(1604,127007552839815),(1605,8117382631936224346265),(1606,14765744275),(1607,720663361889681547),(1608,14698545287),(1609,1679530),(1610,14698520746),(1611,12987016787981905428497),(1613,1418650926796947470),(1616,1085494517749383337),(1618,1026941124987109530),(1620,8043618172539877081231),(1621,132506654736553),(1622,113643491624268673533354039),(1623,8154420235271450837128),(1626,74960116241692341310070841),(1627,810742502202245148),(1628,75263491412736369298186390),(1629,1080962878159519856),(1630,111829881506892948957519927),(1631,41210449345230768672792641907717226632),(1632,9187500967539676381337),(1633,864778000343506977),(1634,16108011703),(1635,12618550336945597931607),(1636,66498004475292510776819745),(1637,13959831691),(1638,1026919682966642856),(1640,124807523311784),(1642,10551974491763392094230),(1643,5903674260600472608903),(1645,86742604520875811462660118),(1646,8855301930079440609313),(1647,1116998271308333089),(1649,981883686357368922),(1650,711654513232846881),(1652,8043645194133748531233),(1653,869295894763380881),(1654,1558366973212639306),(1655,9150449851754554531870),(1656,284753715345052498618726211606),(1658,708167595791243854139286085654),(1660,1022435325195247754),(1661,127008090284182),(1662,124258371461259),(1663,9150553451042148909206),(1664,8523422702080295075982),(1666,981886983817895994),(1667,1017924576259162246),(1668,8855401009271242760281),(1669,7896044216647773003834),(1671,188030850195478),(1673,131956831895610),(1674,16108011616),(1675,14698463247),(1676,1117024663345430617),(1677,1117010367815032890),(1679,981871590654828571),(1680,12987016787981636984849),(1681,11437499272096353927190),(1682,136354877866097),(1683,136355549855864),(1684,864778000075071521),(1685,9150666030035837517881),(1686,1080990364205138054),(1687,126458199679115),(1688,1026941124986773643),(1689,105563317993505),(1690,55616380669045303061651592),(1691,564549020739889268130908872841),(1695,56825306493165181198278796),(1696,711654509541597217),(1697,120410617389210),(1698,8486367051903113371681),(1699,58034269170230913495998497),(1700,64986551913254707258335368),(1701,1425511),(1703,564565645203929936007949082760),(1705,1499182),(1706,1499239),(1707,124257499037870),(1708,65288783368158364753363089),(1709,569517102945257196904988704902),(1710,1085492868750590150),(1711,1302574),(1716,27808651527885493341773846),(1717,8043645186437167136801),(1718,8892312527214696603738),(1719,1581102),(1720,909829390988574858),(1721,64987511238522682488291475),(1722,1302631),(1723,105563720744993),(1724,284753715308100463677694885914),(1725,105565398368289),(1726,869295895300407456),(1727,4381461043096104420541146531512456),(1728,1117025214175707324),(1730,12952797238),(1731,131956831944768),(1732,1531950),(1733,1080949679992610849),(1734,16108011679),(1736,8782716688776668839248514517295126),(1737,8043645190834743615543),(1738,75264155693711646035943558),(1739,792727004046802990),(1742,66496823744058005491163275),(1743,1292566082363932698),(1744,990910679707459782),(1746,9150296712868308394014),(1747,96217871876129),(1748,114362498031755),(1749,10551803340134145040398),(1750,963857191877664907),(1751,1040451924875460755),(1752,711654513232322590),(1754,27506087995559712257204238),(1759,12765664863547799822362),(1760,132506654728361),(1761,8855148809891133005857),(1762,9150296712869919252510),(1765,450657930411919904025178538010),(1767,125359024185548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c13fc27f02d5 0x6ec1e685f10c12 0x1c6a0ddc3c7080e 0x3002195c7eb03ca) (w 0xec1be8caf0052 0x77c0dd80810656 0xbf42ee845b04da 0x35dc0f082f506fe)) (q (w 0x114a040c2a303ba 0x7bc00741df85fa 0xbe4203426d8fd6 0x4041368c09000e) (w 0x6940ef807f037a 0x162c2c382a303ba 0x116c04083db07a6 0x89c09f41a586fe))) (q (q (w 0xbe400581011086 0xc1e381bb083e 0x162415181dd034a 0xdfc22d80810b16) (w 0x77c63041a587ba 0x6940efc08107a6 0x1cc04d8d46834b 0xa8c0ee8ae70192)) (q (w 0xeac4bd80430102 0x2da430d816a85eb 0xbd417d8bed0202 0x25ec02182a503e2) (w 0xbd60ee80810756 0x28f4195c61b1859 0x20402182a505f6 0xa43f542a583ba)))) (q (q (q (w 0x3240dc807302c6 0x10c0ee82a515ce 0xeac07882f512f6 0x16242c582a3083e) (w 0x107c5b481a50102 0x696040858b0b12 0x16242c58b69083d 0x2b3c06442a58102)) (q (w 0xbd41958c0e85eb 0x25ec0788043054a 0x107c15181dd0756 0x2042c4858b034a) (w 0xfc2278982854b 0x2e441c28c2d08aa 0xbb620f82ed05fa 0x6ec2038c090dd1))) (q (q (w 0x6ec5b482ec8377 0xdfc1e981df08b6 0x7740d2841f054a 0x2042c585890546) (w 0x2fbc1e98968834b 0x20604081a51112 0x22320d2ca7d1261 0x2044bd81bb926e)) (q (w 0x1e2a0efc1eb0392 0x7404081df0bee 0x77e0e4897b07be 0xa8e3ba83e10535) (w 0x1f22152c3e10101 0x17dc49842ed87c2 0xa960ef82a505da 0x16d442985d50b7d))))) (q (q (q (q (w 0x214460c841f0b32 0x364c4ea8143047e 0xd1c626835106ce 0x80461b4143860e) (w 0x143444542ed8e82 0x32f428a85990b66 0x222443c841f097e 0x1cb417685330c3e)) (q (w 0x50c36286c10dfe 0x50e52683470c6e 0x50c176c3eb016d 0x161c2c582a31906) (w 0xa944bd81df0b12 0xa941f3897a8287 0x116428f41438286 0x7fa151c0c514b6))) (q (q (w 0xa6c428884d08c6 0x50c2c5858912f6 0xbd60988b7683ff 0x166c100888908c5) (w 0xa944bd829b03fe 0x50e2c4858b0286 0x21320f9c20103e5 0x7ce14d81f317d6)) (q (w 0xf846d841ff8286 0x50e0ff81df0286 0x1ea20efc1e50375 0xd420efc1df126e) (w 0x77c0d241ff8486 0x73a152c0811aee 0x38c49542fb9896 0xcae43a849f1452)))) (q (q (q (w 0x2d2c364870f083d 0x5b4531437d8b3a 0x62c0c787d4879b 0xcd619a831c88a7) (w 0x115e5e789b71979 0x1f7222cc4f509b1 0x80c3ee44639636 0x58224fc00f0fd6)) (q (w 0x2504597403d807a 0x21043d4882b1492 0x13ee1b483f689b3 0xa3c00e450398b6) (w 0xf622bfc5a70bf2 0x2f242de43d98b0e 0x169c2bf8607112a 0x3ac4c9457f8b52))) (q (q (w 0x1fe2075c23b11de 0x2a722cdc2390b4e 0x15fc2cd8afd0b4e 0x2cac2fb82528aff) (w 0x16a420e84190b4e 0x3ae075857f1132 0x94e1b4853105a9 0x8ec4b483d912a5)) (q (w 0x17d45e843d98472 0x269a20cc57f1132 0x1064437441d87da 0x1bf408d8be88833) (w 0x254c295857307da 0x2fb412988a118fa 0x222411c823b046a 0x209c20e857f1132)))))) (q (q (q (q (q (w 0xf6443e80eb07d2 0x17dc44c40eb8832 0xf94075801d0afe 0x3ae2bf88991176) (w 0x169c11ac3df0a69 0x1faa075c0eb0472 0xeac04a82399a8e 0xf662fc87c68477)) (q (w 0x10660728c2f003a 0x74c60b84dd09c1 0xa407286e900ca 0xd5c500865883a7) (w 0x18b43e680eb0626 0x251424d8755026e 0x743dc86e900ca 0x106401481d30a32))) (q (q (w 0x10761ee80e5185e 0x1f3420e83570d51 0x251409b849b0c5a 0x1ee420c81d30a32) (w 0x1ba4032875507ba 0x3940148c2f003a 0x2df40198dc480cb 0x19461a41d38dd2)) (q (w 0xd5e5be87c11a5e 0x126431384230cc1 0x1cf43e48a2b13fa 0x1f346d286f90bea) (w 0xcc01880290a22 0x36b409e877503a6 0x39425b810906ae 0x1ef43e383dd0f72)))) (q (q (q (w 0x138460b435781d6 0x192a20cc0e506ae 0x36942e3851112b6 0x74c0198a810f9a) (w 0x12dc0848dad027a 0x1ef41ee87b901ca 0x126c52e41d386ae 0x126424a85310842)) (q (w 0x152403283ab0f9a 0x4242fb87c91576 0x1f041ab87bd07ba 0x106423683e9003a) (w 0x74e07581d316fa 0x2c2c24c88ff00c9 0x28b21abc3e90f82 0x107604a84199412))) (q (q (w 0x8e3e68da50045 0x8c20e80650831 0x1f0409b87b90f92 0x13dc09783dd12f6) (w 0x39440486e9082e 0x1652011c1d30a32 0x6fc3c88579127a 0x117c02f80690936)) (q (w 0x19410a8499092e 0x2024374851d096e 0x25ec3e080e50a32 0x13d427c812f07ba) (w 0x1960e984c50f7e 0x147403284af1b51 0x74c28c88090dd2 0x3572011c02301ca))))) (q (q (q (q (w 0x19607582271202 0x1464404846f0dd1 0x8c1ab81d301ca 0x1464404851d0dd2) (w 0x8e07580e503a6 0x2545658a8518b9 0x146440480e50932 0x3ac6ae8810825f)) (q (w 0x146440488c312e6 0x204209bc12f07d2 0x2ac09b87630626 0x14644048d5d07d2) (w 0x126458f80eb025e 0x4de0be8706825f 0x74e2fc846f0de5 0x210209bc1371181))) (q (q (w 0x11bc09742158bee 0xfa40e9801c8627 0x20240978313150a 0x2772097c0e50a32) (w 0x39409e81d38052 0x35543794313825e 0x4ae07283130256 0x136c27b8bf70cc1)) (q (w 0x4bc09580e50627 0x74c27082d28257 0x39409585c5044a 0x6fa095c801025e) (w 0x4aa0e9c05f00d2 0x17e4369435788de 0x230c0e289730762 0xc1ee8bb50932)))) (q (q (q (w 0x1b4a0e2ca2f003a 0x25cc2fc88531312 0xc24c80951186 0xd5c0e28a2f003a) (w 0x136c27084f907c6 0x4ac1ee810917ee 0x25d20e2c0e5025e 0x320403084ab09ba)) (q (w 0x28bc4ee8a411562 0x4bc09581c508da 0x52a095c0eb01ca 0x12dc5df85150106) (w 0x158c273846d0842 0x2d41d5412f81d6 0xde46988449089e 0x3ac1ee812f03ba))) (q (q (w 0x63c6bb89c4816b 0x12dc05a856f02da 0x139c236842107ba 0x1474011810907c6) (w 0x82c6ce40b58256 0x4bc1f1892e825f 0x139a0a5c1cb02da 0x19c4b941c587c6)) (q (w 0x7746bb81d3025e 0x1454380869d0296 0x7c442a412f87ba 0x12dc09781c48297) (w 0x138427c8bf70842 0x4be26d8417086e 0x33d20e2c45f026d 0xfa4273801d0a7a))))))) (q (q (q (q (q (q (w 0xf741d58421096e 0xd5e50583f883a7 0x2d409783e303a5 0xc409e80230212) (w 0x8e095851d01ca 0x147411584e11461 0xc4011822f045a 0x2d607580e50256)) (q (w 0x8c05a82251561 0x8e072812b0062 0x4fc014803113b9 0x2bd205ac02301ca) (w 0x21fa095c41b09ea 0x4dc097c8810bea 0x39405a8312827b 0x74e4b28510816b))) (q (q (w 0x3162115c5f51119 0x39447f8b271b52 0x3ac05a84c70a3a 0x19405189748627) (w 0x10662638c5913be 0x106e510859d16bd 0x147409680e50831 0x276c6964419816a)) (q (w 0x106424c849708de 0x8c072812d0836 0x2d4263851d0a32 0xb4c408441981d6) (w 0x131c28e89db005e 0x8c20c813b11ee 0x3ac05a851901ca 0xa3409e8d128837)))) (q (q (q (w 0x276c22f841b07ca 0xa447b82d30932 0x106409d8c61005e 0x12dc08484c70626) (w 0x147428c802301ca 0x1982011c0eb016a 0x1d8c27a80e509be 0x2d428c851d0046)) (q (w 0x4f610681be8047 0x1ee2136c26d0dd1 0x7ac3c243138e8e 0x18c2f744198f7e) (w 0x10764ee846b0837 0x107411082250be5 0x8c4ee846b0052 0x8e05a851d01ca))) (q (q (w 0x2062014c3e51065 0x96a05ac821026e 0x2fda20ec0eb13b6 0xfb45af44238ac2) (w 0x108c58b84da8893 0x3162211c46b01ca 0x3942378423026a 0x7645df44238046)) (q (w 0x108c075802303aa 0x105c3d9843683ab 0x147401884e109b6 0xc60ea842301ca) (w 0x108c01881d90931 0x150447d40238046 0xd62018c0eb0a36 0x167c4ef41d58046))))) (q (q (q (q (w 0x4f422881bc86b3 0xd64649841f0206 0xf74031806100b6 0x3ac1ed8adb041a) (w 0x1de42cf85e880b7 0x2b6c02d849513b6 0xf7c408405b81d6 0x4fc0118adb00c7)) (q (w 0x16c1acc3dd0006 0x4fc09d802303aa 0x296202dc3dd0006 0xf3c1e3800b04fe) (w 0x107c08181bd0796 0x119c02f8359044e 0x4ec106805b00d2 0x3ac1ee8003027e))) (q (q (w 0x83c4a2881080b7 0x3ac03b8467041a 0x17c030803080bf 0x54c46c854100ca) (w 0x16c28d814f02aa 0xc09d813f07be 0x176202dc0eb07ba 0x17e4632405f879e)) (q (w 0x30fc61e813f177a 0x3ac1c283dd000e 0x17e1ef801d00be 0x2362030c0eb083d) (w 0x3ac50d406581d6 0x4ee075896080ef 0x24420a7c0eb0a41 0x3ac47d415381d6)))) (q (q (q (w 0x36075800c82ab 0x1a005c0eb0015 0x3ac575400781d6 0x83e0758b7e83ab) (w 0x22ca13fc0eb1641 0x3ac2c0435981d6 0x108e075867e883f 0x289221bc0eb1709)) (q (w 0x3ac4d0445181d6 0x137e0758b0c88cf 0x249a270c0eb1405 0x3ac5ca44f781d6) (w 0x146e0758bbe8a2b 0x220a28ec0eb0e85 0x3ac4f7452181d6 0x145e07585168a6b))) (q (q (w 0x276a2a4c0eb1611 0x3ac5c4456381d6 0x16060758c428aff 0x27822cdc0eb0c55) (w 0x3ac68045a781d6 0x16d60758af08b53 0x32922ecc0eb1ab9 0x3ac07845dd81d6)) (q (w 0x186e0758d9481e3 0x28c20a8c0eb02a1 0x3ac523461f81d6 0x18b60758ccc8c57) (w 0x23fa31bc0eb1085 0x3ac058464781d6 0x194607588688163 0x30fa33fc0eb1551)))))) (q (q (q (q (q (w 0x3ac060469181d6 0x1b360758b588183 0x3022369c0eb15f1 0x3ac59c470781d6) (w 0x1c6e0758b408e1f 0x2a3a3a1c0eb1079 0x3ac2a7474781d6 0x1e56075880c8a9f)) (q (w 0xd0223dc0eb08f5 0x3ac6e7434181d6 0x89e07582268f33 0x6b23cfc0eb1a6d) (w 0x3ac6a741ad81d6 0xf1e07583c68f4b 0xdf2195c0eb0655 0x44401b40eb81d6))) (q (q (w 0xa7445c8a64806f 0x51a0f1c1e30236 0xdf623c814515fe 0x1f1600e85f91785) (w 0x1f8642d811b1a1d 0x201e56d802319f5 0x216a406c3e70f75 0x83c4034827900e)) (q (w 0x20f61f687ba906b 0x1cc437f880f0236 0x103420783070c32 0x2aac1cc83f69087) (w 0x211c56a885f03e2 0xd9c15983fa8733 0x62c0e04851803a 0x15cc5b34869883e)))) (q (q (q (w 0xb2c1d8850a90df 0xda41fd84fb10eb 0x137c4f2821890fb 0x142c59b85c70762) (w 0xf7c42342198c12 0xda45ea88668b8f 0x1a74363839906be 0x46c40787010dbe)) (q (w 0xe66423880710b6 0x220e2ce8a750e8d 0x11ac35bc6b70bb1 0xa6442d885d085e) (w 0xe6444183071086 0xa4156840d081e 0x103c4f6439987be 0x8743fc440f881a))) (q (q (w 0xe5c1cc88898b3a 0x10342058584912b 0x1e6408d88268b0b 0xa0c15b8c9303a2) (w 0x19f434e83070742 0x21741cc88050e66 0x103c398870b0b0a 0x109c2ec4827912a)) (q (w 0x15bc3ce84f5083e 0x209c0b6816f140a 0x1c2c2c2885d08d6 0x5be44a840f0e62) (w 0x237c3ce81e510bd 0x2514213885b083e 0x20c27a85630bb2 0x11ac3a18a050ade))))) (q (q (q (q (w 0x1ada413c40d0812 0x1ade2358807085e 0x46c2198d1713e1 0x1adc0cc885b0daa) (w 0x1024413816d0336 0x66e0b78833081a 0x22424b84af0ec1 0x7bc42f48278106)) (q (w 0x3f42ab800c912b 0x319c64480fd8daa 0x22543b08abb095e 0x201441381cf03ba) (w 0x15cc0b788330732 0x1c0434e840900ae 0x25dc2af81710f3a 0x142408d8d0f0df6))) (q (q (w 0x66c42e840d0816 0x12bc63380fc904f 0x77444a87611576 0xec43fa40fd8ae6) (w 0x211c42883f90f02 0x1b5403083db01fe 0xacc3b08abb0ffa 0x3f446f80830112)) (q (w 0x1e744138433084e 0x25dc2af816d02e2 0x1c0437d85730dbe 0x142408d8d0f00ae) (w 0x2014206840b0812 0x21740b788330732 0x243c13f40578336 0x15c42d842f100e)))) (q (q (q (w 0x222407ec80d00af 0x15e02b87bb07da 0x12841c481a90a9d 0x217c298886717aa) (w 0x203c29581110f02 0x1bfc20684090a1e 0x5be02b840f0e62 0x201c13f85911645)) (q (w 0x21742ac85730337 0x102c0b7885b0d6e 0x103c398870b081a 0x3f4419405780ae) (w 0x287c20f405780ae 0x3f6268846b11e6 0x1d0c419890710b9 0x72c041816d07ca))) (q (q (w 0x46c206840911be 0x19b41a0856282df 0x161442e846b06aa 0x6a63dd83e51066) (w 0x6a404f88950ec1 0x1bec34e897702de 0x1eec08d8d0f0e02 0x5be42d805707da)) (q (w 0x102c13f864f026d 0x2d9a0d4c7bb081a 0x15cc03bc0770212 0x23cc42f891702da) (w 0x126c3dd8333140a 0xe661ef884709a2 0x129c48b84c70351 0xe6442e83330ac6)))))))) (q (q (q (q (q (q (q (w 0x6a641983df108e 0x1d840f689cd07f5 0x161438686df0666 0x7b641988470f76) (w 0x18c40ce80e10b01 0x3f450288f314d6 0x6a40f6885d09a2 0x5bc1f683df07ca)) (q (w 0xd5416285f281fb 0x161441e416f88d6 0x5bc0f6c85d0353 0x167c20787310e16) (w 0x20ca0b7c05701fa 0x3f42cf816f051e 0x167c147416f80ae 0x17cc0b6861c851f))) (q (q (w 0x142623585150733 0x1c2c25581a910ba 0x103c39987310cfa 0x5bc1478833060e) (w 0x3f602b80fd0b3e 0x3f40b7c5f91009 0x171a07ec05710c2 0x194407e886706d2)) (q (w 0x129c23286ec81fb 0x15c430816f01fa 0x3f62fb886280af 0xa3e43185f71009) (w 0x944169459180ae 0x18762ce8ab08b8f 0x193e206840913e9 0x167440388150d99)))) (q (q (q (w 0x14d44b785668d9b 0x1642268c4d108d6 0x29c270456787ca 0x218c2fa88608ddb) (w 0x25e43f047f580ae 0x38c42e8a690352 0x25dc0d4480d940a 0x135c3f0885d0df6)) (q (w 0x13ba0d4c59109aa 0xfb43dd81a9101a 0x179c55986d51652 0x1fd42c8840f0b3a) (w 0xa62c880290e62 0x29c21989dd03d9 0x285c421885a8353 0x6a436a80a308de))) (q (q (w 0x1fd42c885671066 0x20f20d4c0290e16 0xa437f85910fc2 0x1eec0f5864c83db) (w 0x1e0442e885f1066 0xc44ee83e50262 0xa433d859109ee 0x1fd40f6842f100e)) (q (w 0x1d84690885e881f 0x103c054809f0f76 0x1c642c8805710c6 0x7b4403852b0052) (w 0x15e0d480298fea 0xa42f38ab30da9 0x1fd402b859d0b22 0x15cc24d80768053))))) (q (q (q (q (w 0xa41f5881c80af 0xa41f4881c80ef 0x17ac316860a8153 0x6a62ce8a79061e) (w 0xa440e83e902dd 0x1354312416f90c2 0x2f5414741ed862e 0x219c3c0838307d2)) (q (w 0x143c327852b0a66 0x2074206840910b6 0xedc5dd428f8052 0x2a60548804861f) (w 0x20c4aa84f7051d 0x16146da81090e12 0x7c4206840b026e 0xf7442380770f76))) (q (q (w 0x5bc42f8029103a 0x1d8425780fc8813 0x1eec041808906aa 0xd242da40fd80ee) (w 0x36ac0e6879d02da 0xa3c380869d01fa 0x11ac2fb88630d6e 0x1eec0f8840910ba)) (q (w 0x20741ee884700ee 0x20cc0b7885f0052 0xa6014881d07c6 0x1de40383591289) (w 0x182014c0290151 0x72a054c42708ca 0x232c0e640fd95ca 0xa3e269845082df)))) (q (q (q (w 0x672204c4c500c1 0x2152205c56f0afa 0x294270440d87b6 0x114626f8666881f) (w 0x1a0a2b3c46b0e05 0x10242c045858992 0x16066cf81ca8813 0x16461018ba1192d)) (q (w 0xa42bb85751559 0x7f60fe89a88c5b 0x2cca327c9c70c41 0x16a2341c0610e8e) (w 0x16745b08bd910ae 0x1a0c23287b28b53 0x148a341c59d0ede 0xab440846d5898e))) (q (q (w 0x1d86481888c8e07 0xd3c00d810909ed 0xfec36b86bf18d6 0x1dbe04182b90566) (w 0x191c2cb88af1741 0x1504462888d0936 0x33ec217852b00ca 0x43408d878b0036)) (q (w 0x1e0641583f10212 0x1e040e786c31319 0xfc4695882b0ede 0x81c2e546c38e06) (w 0x188631386208b97 0x2d0a155c3d70555 0x191c665476f97a6 0xbc21a82d28f03)))))) (q (q (q (q (q (w 0x10bc06a45a98b52 0x15ee2bd885481ab 0x22323cec63900c1 0x1eee3d487c903ca) (w 0x14d23f0ca1519fd 0x16aa3fac20f08d2 0x1f241ef88551492 0x21cc0fc8d2a900b)) (q (w 0x19ec36b8aab053a 0x370c18786cf11d2 0x20143c583df10aa 0x1f2407480e102da) (w 0xc1c0c587a90326 0x7e641581991082 0x36ac15982b713ad 0x21043e4816d055e))) (q (q (w 0x370c0cc8a490f52 0x740c5819310aa 0x20162cf8ab0853b 0x1e64479848306a9) (w 0x183e07480e10c1e 0x1fcc13283df10a9 0x2036014888d112e 0x2aac041860f10e5)) (q (w 0x23cc2b9880d1b56 0x20ac40287bb1022 0x1f24074816d198a 0x1ea40cc88410326) (w 0x2036594860f8316 0x2aaa0fcc3e903f1 0x21cc183811b19b6 0xa741ee8daf1056)))) (q (q (q (w 0x3840b681f9003a 0x66442081930f92 0x62c3dd880d0c1e 0x38c31241998326) (w 0x135c0cc8a0483f3 0x8145248356853b 0xf8466e44d78412 0x203647185de8c1f)) (q (w 0x1032407c425029d 0x2232206c7c903e2 0x215240ac49b0b2a 0x2ac101881d87c2) (w 0x12b440a888d0eda 0x2400284271482 0x158428d85730276 0x166447e45618332))) (q (q (w 0x281455884b70ac2 0x21041838199191a 0x17044514561853a 0x112c2cc85b3047e) (w 0x19e40b3861906a2 0x1a64210852b0e5a 0x241446f82fb0d2e 0x7bc44645b38236)) (q (w 0xa7400285b30b83 0x134c43980df096e 0x1db407283ed0f92 0x79c4cc82fa8b67) (w 0x2f8a0f3c8730f16 0x79c2d9835f0b82 0x1f2408d84b70eda 0x79e269887307da))))) (q (q (q (q (w 0x6640f3809f0e85 0x16ce041874283cf 0x20aa0f3c19903ce 0x21020f3c1e707d2) (w 0xfa4415830707ca 0x1d0a0f3c29d03ce 0x66400480050156 0x29022e0c3e703ce)) (q (w 0x12dc03ac74300ea 0x209c206888c904f 0x66432383e70f92 0x20ac2698873099a) (w 0x2042206c5c107c6 0x79c1f5882b0ac2 0x143a180ab081a 0x79e0f381990012))) (q (q (w 0x2ac452085490b3d 0x66426681e70c8e 0x6660cc8a05053a 0x79e66a8943061d) (w 0xa761c583851975 0x1362187cb3f0e91 0x8143d4888d02ea 0x121c21b4175872e)) (q (w 0x3dc0768165066a 0x10364ba8172866b 0x7ec2ef88ab07da 0x1ea41f088551206) (w 0x2d7a0fdc199111a 0x17e4451859d17b6 0x135a243c01d000a 0x121c1f381db03ba)))) (q (q (q (w 0x47c1f0885507da 0x1122266c71d0dbe 0x16640ed84d797b6 0xf9c4208cbd02ea) (w 0x220400284bf1022 0x20ac08f83e10332 0x76a0bac72b10e6 0x13340fd8205090e)) (q (w 0x42a0fdc873023e 0x116419a410b8412 0xec41af8d2b0382 0x223410183f91352) (w 0x1b5c5d487a901ee 0x76c420848702ea 0x1db400e819907ce 0xf8442a810b1416))) (q (q (w 0xeec35e4209823e 0x21c42c9859506c2 0x1b5c38989a906ae 0x1db400e88970fe6) (w 0x5d40fd43358052 0x1ea44468903066a 0x42c10481dd040a 0x47c1f088550332)) (q (w 0x5d61f688731056 0x7ee08f8cfb1021 0x1c643248ac50b25 0x26a436d86dd119a) (w 0x22344558d2b0406 0x1db40fd852b0a8e 0x5d41f6801d0216 0xfac08f83e110aa))))))) (q (q (q (q (q (q (w 0x60c0cc876082eb 0x362c40e41fb82ea 0x21cc46a8d8c840b 0x12fc26c420982ea) (w 0x292428188ab15a2 0x66444083e110aa 0x60c002819102da 0x60c10282091056)) (q (w 0x22340fd83eb02ea 0x646098868282eb 0x7d648181f50b25 0x189c26780ff0a0d) (w 0x17a41b58a2b0152 0x15cc0b988ab0aa2 0x1c4c0fa873d0b26 0x2d7c2108a270df2))) (q (q (w 0x20ac3c58873000a 0x22340c88d0907d6 0x2234307819902ea 0x5d41f6881112ea) (w 0x1c041b387928153 0x210456e8855060e 0xf9c41584ed07c2 0x12fc0ba878b07d6)) (q (w 0x66444080a910e6 0x7d61b381fc81ff 0x125207fc0ff1119 0x12dc58941fb88ca) (w 0x7f64088a691782 0xf8436f81f510a9 0x7f423d87330eda 0xc1c1f6801d1022)))) (q (q (q (w 0xfac41583e71082 0x1405480ff0262 0x5ba054c1750f16 0x1f2400e8a0b17e2) (w 0x210439d8ae881ff 0x1fb44ba862082eb 0x10c2b441f583e2 0x1eac2f4874700c2)) (q (w 0xd744ba8a7509de 0x7d41af8121062e 0x22ac18b8ab51a32 0x740db876d198a) (w 0x215444681f107d2 0x6de05487c907ba 0x178444e85bb1191 0x48418b838306ba))) (q (q (w 0x7f644d854c83eb 0x11c5318427137d 0x59c1058bf10156 0x1a0c68c81fd02ca) (w 0xfa4662801d049e 0xc5c004835d09d6 0x1f241ee885503e2 0x3dc090888d0152)) (q (w 0x7d40db83b1000a 0x6f44ba8a28808f 0x7c407f820b00f2 0x2a43e483dd10aa) (w 0x6dc1d880f7111a 0x11c1c0835f03ea 0xf8c524404787d2 0xf740fa81b7008e))))) (q (q (q (q (w 0x4cc0f687e0808f 0x4ce023831709aa 0x1c84325843d0c59 0x225c45583751456) (w 0x1c4c2c98699119a 0x7c443986b50d2a 0xf8c420836d0ea2 0x1b5c38985930ae6)) (q (w 0x21cc4cc86b50d2a 0x7c4023878b0266 0x66444083dd10aa 0x11e44680a90f92) (w 0x19c2099c5730ea1 0xc9c12f84b71ad2 0xc0c1fb83fb0c4a 0x31ac4768855052e))) (q (q (w 0x279c1af838f1976 0x225c3f98aef0d52 0x1b5c34c86790236 0x14ac4cc8aab0d2a) (w 0x1a5438981330b26 0x21cc44688811556 0x28fc0208cba8267 0xe1a0b3c38f02d6)) (q (w 0x1e5465d83150c66 0x6dc17b8b72836f 0x59c21b807b0952 0x1ea41c78ceb01ee) (w 0x79442a878b0eda 0x7740f881eb03de 0x22340cc80cd0266 0x2a43e480471056)))) (q (q (q (w 0x6de1e9821082cf 0x164c0f6c5731719 0x7bc55586950e26 0x7d64f987a90eda) (w 0x32ec18a84ff0689 0x3dc0fa81b70f2a 0x59c68c89f30f52 0x20ac0cc8881111a)) (q (w 0x2a43e48873008e 0x101c07082a683eb 0x8c467583cf139e 0x83407b800503ea) (w 0x59c68c89f30f52 0x20ac0cc8881111a 0x2a43e48873008e 0x164c194862c83eb))) (q (q (w 0x10ec46687130c92 0x236c47686990d2a 0x7f608d8aab14c2 0x3840a8804309bd) (w 0xbc403c81c7037a 0x1e540fe81ef0eda 0x7d41af838b053a 0x3dc4558897041a)) (q (w 0x59c68c89f30f52 0x20ac0cc8881111a 0x2a43e48873008e 0x34ac0f881fc83eb) (w 0x22ac415889710aa 0x7ac1b581fc840b 0x346410281f50f16 0x225c43981671156)))))) (q (q (q (q (q (w 0x2a43e481991102 0x59e023882b111a 0x164c19484430c59 0x233438986490c96) (w 0x236c53b86990d2a 0xe7442041f58396 0x18b418183190662 0x165c31384430c46)) (q (w 0x233438986490c96 0x1a5c34c86950d96 0x135444b8009000a 0x220444688ab02ce) (w 0x126c0fd41fd8332 0x228a0fdc0830b2e 0xc0c1a585b108fa 0x192432586270c46))) (q (q (w 0x1c7438b86c7119a 0x7f40e6808303f6 0x148c2a08065148a 0x4343c584d50212) (w 0x220444688ab03ea 0x2a43e488970332 0x7ee0b380471056 0x19437a847308c1)) (q (w 0x154291878b0cea 0x1574084810d022e 0x1a7438281cb039a 0x3342c9871d0e26) (w 0x2a43e488810fe6 0x1560148199111a 0x240c0fd8b8d1a55 0x22340cc80550ae6)))) (q (q (q (w 0x11c0b384d51056 0x1ec2c5893e80ab 0x148c03281ef0eda 0x3dc0b384d50246) (w 0x7943d481eb0f16 0x2a43e481f110aa 0x15602a81dd111a 0x22fc08bc1230a45)) (q (w 0x59c26a80550a56 0x14ac0fc852280ab 0x7e602a816709aa 0xec41e985ab10a9) (w 0x1c4c2c98573009a 0x72c4ae86950f52 0x45a0fdc1eb021a 0x7e40fd878b0a8e))) (q (q (w 0x20ac0b384d500aa 0x1f240cc8881008e 0x35ca023c88d0152 0xa4339405589aa) (w 0x59e0148412822f 0x1f8a0fcc0290dcd 0xa437541fb8052 0x826014866a83fb)) (q (w 0x2a0a127c0290821 0xa42a9425f8052 0xa7e014829e853b 0x60206bc02901ad) (w 0xa437141818052 0x34601480d0854f 0x2109c0290425 0xa413240018052))))) (q (q (q (q (w 0xbde014843084cb 0x2042014c02906f9 0x28c3884317900e 0xc9e1cb84e68147) (w 0xde2198c1c918a9 0x2402d43358392 0xd2e1bf86d280b7 0xd5e4038aa714d1)) (q (w 0x21521aec2b313ad 0x11b428d436d835e 0xdf62fb885486f3 0xe0608d853d1555) (w 0x13e41268a7102c9 0x19c55f438789e6 0xeee4e0801c80cf 0xde6236841b06f1))) (q (q (w 0x1d4482849b1275 0x19e033837880eb 0x8940338c8d1a0d 0x7ea1bcc57d00ce) (w 0xd344e483090412 0x10464e581da8613 0x104e25389850c61 0x106e1b488e50c91)) (q (w 0x2a7a218c3591189 0x9c40304459967a 0x9c64f386391976 0x5a407b803b0e21) (w 0xfe2230c20b02ca 0x4340ba405380a6 0x13dc273446d86ce 0x5d447684738212)))) (q (q (q (w 0x121e39d8841060e 0x324c21b82710cb1 0x9c62cf8bfb0506 0x139c084854708c1) (w 0x1b3c33d8aab0396 0x29242f382710742 0x167c39d8841060e 0x34ac1af846d0f16)) (q (w 0x1c42266c3f1068e 0x148c030804b0992 0x20b43768001118e 0x139c08481130a8e) (w 0x73455581cb002a 0x13344fc86cf0cf6 0x1e2c39d88410fe6 0x34ac05682ad08da))) (q (q (w 0x1db427b83f1068e 0x2aac273808305ae 0x1b5c1fb81cb0212 0x734159801d11d2) (w 0x14c4fc86cf0cf6 0xa7a00ac73b1082 0x19bc17080ad810a 0xacc1b28361002a)) (q (w 0x1b5c0e681cb07ee 0x14c36788e90cf6 0x21043f9889713f2 0x11843b640158e76) (w 0xa7c2a3804b010a 0x2aac0e584e70212 0x2042025c7f3039a 0x3cc2d6878b04e2))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c365872d0742 0x34ac1b4866f0096 0x1fcc44b835f06ca 0x1e2c39d8307068e) (w 0x29241da83b308da 0x56420801507e2 0x11140088577054d 0x51c0a285930b2e)) (q (w 0x144362868d0e32 0x7ac37b834d14ee 0x5ec014404b821a 0x24742c985970022) (w 0x19ec38c81470396 0x4608681eb0d1a 0x5ec2bb861114d9 0x1ae41048167061a))) (q (q (w 0x13c407a86850d0e 0x514223801301a6 0xa619481eb028e 0x15dc221830901ad) (w 0x164c2cb817b002e 0x1a5438e81cb123a 0xca401486890d1e 0x1b14368864b069e)) (q (w 0x43402580110e8a 0xde2008c53b03d6 0xa6a014cc9108d6 0xfb46d3404b87be) (w 0x266c3e440518282 0x17dc0a0897b18c2 0x1441f080d3803a 0x9e442940d783d6)))) (q (q (q (w 0x77406b81f310aa 0x17e42fb82010282 0x7ac02880d3003a 0x35c1f08d3281af) (w 0x5040f5805101a6 0x1db40f787c880a3 0x35e200850a81a7 0x6f207ac3e115da)) (q (w 0x1ba464980e100fe 0x4044e7805b052a 0x3d420382f31722 0xf7c63083db03ba) (w 0x18da03fc3e115da 0x324c5e38501083a 0x2e4414a8101068a 0x386001840705e6))) (q (q (w 0xc8c0708a0d0e0d 0x774576807f000a 0x1f141ee83db18c2 0x1f1c5d183df07c2) (w 0xf7c00e85f907c2 0x17e45d1876a800b 0x313a03fc3df003a 0x2f1a070c3cf0796)) (q (w 0x260c462825b0c6e 0x3d630287f90b72 0x129c22a870f178d 0x40407a86070202) (w 0x77420382f3189e 0x38406b80e118c2 0x140f7876b00fe 0x742fb85f901a6))))) (q (q (q (q (w 0x161ef83e107b6 0x1600283e11631 0x215403fc5f71abd 0x80c03f876c81a7) (w 0x35e00283ab01a6 0x307a070c3ed0755 0x5940b1844904f6 0x3d61f588830b3a)) (q (w 0x1832089c3eb09ad 0x123c2dc85371366 0x26cc2f84141891a 0x6c44d881630382) (w 0x5042e185cf0896 0x11720a2c259139e 0x265c5dc81b1884e 0x324c095856300c2))) (q (q (w 0x8c418e829501da 0x3d408981450466 0x47c0c180f703b6 0x3d61f383eb001e) (w 0x167465e84bf0939 0x10842f482598b32 0x12640848a4d04b7 0x11bc6b581db142e)) (q (w 0x77403380a1030a 0x2dc2fc876b03ee 0x741f3875d07d6 0x9c600283ab01c2) (w 0x173c0b089b10ff1 0x9e62e285bd004a 0x9ee65e8afb14e5 0x5b413c85990b3a)))) (q (q (q (w 0x40c22f8d6b149a 0x12644ee815303b6 0x10cc09284a70ac6 0x9c407a80a51766) (w 0xfac1f380b70eba 0x38400e85f90ed6 0xeac028829b03ba 0x38606b800503ee)) (q (w 0x5b4425845f04f5 0x76c5118499149a 0x20c40ee80a5081e 0x3b4095856281eb) (w 0x8cc0ab831d1942 0x60c07b81db028a 0x16742cc80f5044a 0x77451c83ed016e))) (q (q (w 0x35ec1f381f70756 0x9dc65040ed8756 0x5140a0848d02c2 0xfb40c180f703b6) (w 0x10cc0ee83ab03ee 0x1f744b68ba481eb 0x35ec076843301ea 0x3b60fb83ab03ba)) (q (w 0x76a07ac0a10821 0x3d43ee81830226 0x9e207ac1dd0866 0x2ecc1f385630206) (w 0x35ec07a844907da 0x7dc1d581dd01da 0x3d66ba885281db 0xf9c24c825b1061)))))) (q (q (q (q (q (w 0x19c050846f1096 0x2dc3ee8a4d0212 0x494093811f0252 0x38410180f501da) (w 0x1414d83ab01ae 0x167446b40d780a2 0x40c2c480bc81c3 0x26d45e740ed8f02)) (q (w 0x5843a38a7306be 0x3214526888108be 0x12640b68103047e 0x191c01a846713ba) (w 0x10cc092803b19ae 0x2a407687111912 0xfb400e85f71082 0xfac05b87fd07ce))) (q (q (w 0x362a076c1dd013a 0xa6c06980ed00fe 0x2ca203fc0d700a2 0x181c2e785b91432) (w 0x118c08f83e70216 0x14414d83ed1576 0x1fc25784bd1766 0x47c2e540d381ae)) (q (w 0x3b411287f881db 0x2ecc0698c7907ce 0x1fc55d84af07da 0xa6c06b81dd013a) (w 0x32246a3407f80a2 0x1f22069cabb095e 0x163c42440ed8296 0x166465e8c190e62)))) (q (q (q (w 0x4b452684bf0b8a 0xc1c674845f0212 0x2dc4ee8499006a 0x374219803b04aa) (w 0x1edc60b80510536 0x3b42fb801d07ca 0x1c8a06ec07f01ae 0x1cc437f870b06e2)) (q (w 0x17cc2cc8259197a 0x1b452680b702da 0x108421783e919d2 0xa44039806708de) (w 0x1edc06e86e91272 0x746618c1707ca 0x1fc06980ed0bee 0x9642f940dd81ae))) (q (q (w 0x33a40368a7f1062 0x1cc033846f0236 0x10bc6a38a4d0522 0x330c06b84210866) (w 0x2932036c1f100fe 0x4b42cc83070356 0xb4c01a85c51062 0x33a401d825507ca)) (q (w 0x1b449c89dd1a8e 0x3740f881af016e 0x17dc00e80510536 0x1fc06b80d301da) (w 0x34c07685f71596 0x24a01ac07f01ae 0x7c43db406d8132 0x18f435940939062))))) (q (q (q (q (w 0x92c34889a3067e 0xb9c1ea80388133 0x17d46a240399986 0x2e0469481030132) (w 0xe5452640999986 0x5ac0848c7306be 0x33a42d3804102c6 0x18d427e8abd0c7a)) (q (w 0x34a408181dd0c4e 0x2dc14886611986 0x2e041f2809307d2 0xb22069c3ed1986) (w 0x40c01c80d30132 0x34a4661864709be 0x12bc04f83ed0af6 0xf5c0e34039895a))) (q (q (w 0x1cc6a3409980f2 0x34a40ee80c71322 0x1b61d5806d1986 0x1822069cc3d0bd1) (w 0x40c06ec27f04fa 0xeac0208cc30962 0x3d617481dd1a52 0x1b61d580f100d9)) (q (w 0x3d403680f701b9 0x34a466180410962 0x1b60ee82e90756 0x2afa06ecc9b0741) (w 0x2d8c3cc40f58522 0x2db44154113900e 0x4960868a76823f 0x13ea093c30706d6)))) (q (q (q (w 0x1142095c9f91246 0x5f4418414187aa 0x151426f41459096 0x4b401d833c8297) (w 0x55e24584de82a7 0xd4a12ac10300c1 0x24dc3c5425b8a7e 0x1b343c4427186fe)) (q (w 0x22ea13cc01d0bf2 0x12c00e427b85d6 0x1e2a025c0510bee 0xf4c630804b05ca) (w 0x12e1f0805119ca 0x223213ec6810b51 0xf7c00e85f71846 0xbf44e042918096))) (q (q (w 0xf7c00e804b0522 0xa462ce8b748097 0x12e1f0804b18c1 0x246c0d041b7836e) (w 0x3241e3870700f6 0x5640a68bad0186 0x30e203819f0206 0x26607b80990019)) (q (w 0x1ec0d0c42500c1 0x53465485270386 0x67c061810302ba 0xf4c20383850132) (w 0x71c0ae8c0a8133 0x18fa061c079045a 0x161c388866500be 0xcac1ef801d0bee))))))) (q (q (q (q (q (q (w 0xf741e38c3d000e 0x101c1c2838f036e 0x53602581dd07a6 0x1fdc5d6841f0185) (w 0x32a061c22d0076 0x6f420f81591236 0x30c02d818f0386 0x101c025814d00f2)) (q (w 0x304a061c1dd07a6 0x48c07b88690a8a 0x77402583d30186 0x3a40af85228187) (w 0x1e45a88d3f02a2 0x2409180f7001a 0x55e0ab819e829b 0x1940af83590751))) (q (q (w 0x32a0abc19f02ae 0x56404c81b90c8e 0xe140a681570206 0x24dc65d4099880e) (w 0x4b402d805f045a 0x101c1c2814d0132 0x30c0db81dd0096 0x2a2202fc3db07a6)) (q (w 0x162c06d4099825a 0x35240b280bb00ca 0x71a05dc1010246 0x16c03981650296) (w 0x40404c80bb045e 0x17dc6204099870a 0x740ee804b0132 0x17e1e9805f05d6)))) (q (q (q (w 0x32dc5f481e51479 0x7420189c08133 0x84404c81e507be 0x1ea205dc04b00be) (w 0xf7c00e85f71846 0x84404c82f10176 0x1f2205dc05f0096 0xf7c00e85f71846)) (q (w 0x12c108809905e2 0x1f1205dc0bb00be 0xf4405d40c387be 0x285407d8b048197) (w 0x167a06cc0d902d6 0x69406dc7f91746 0x2fa41df83df0186 0x17c0ef80bb0196))) (q (q (w 0xf7c1ed80da81f7 0xf4402f809901f6 0x19406c414d8176 0x264020838b152e) (w 0x3ec17e83db0196 0xf740ee80bb029a 0x35f204cc05f0096 0x2641c281dd05fa)) (q (w 0x7746be40bb8096 0x2660258099070a 0x262065c54713cd 0x17c05d87bb04f6) (w 0x13dc018880680bf 0x26604086668063 0x101c11b82330602 0xe1402f81e10796))))) (q (q (q (q (w 0x2ee1ef81dd0096 0x4b4383803d000d 0x48c02d826c807b 0x16e02f81e10096) (w 0x101a06cc3db18a5 0x3ee1c5816104ee 0x1f43d28c1f029d 0x9b407480fb001a)) (q (w 0x71c02e80d900b6 0x78402581dd0382 0x7841e980bb00be 0x62c136405d80be) (w 0x16d206cc1e1031e 0x11406c813d0bc6 0x16c1fe89cf02c2 0x12c0ee83cf007a))) (q (q (w 0x17405d805f03c2 0x9c4d78060808b 0x1f40328163007e 0x71c06c812d007a) (w 0x77402e80450382 0x2ec02f81e10096 0x15140968bf8804f 0x15142278526807b)) (q (w 0x17c0f0804b09be 0x58a01fc05b004e 0x77402d803f0296 0x9c02f81e10096) (w 0xfc01e84de807f 0x78402581dd004e 0x7bc51e402780be 0xbe41798b91189e)))) (q (q (q (w 0x1c005826c807b 0xf4c20184070716 0x2ec01e81e103ba 0x784025802701ee) (w 0x17c00281bb00be 0x1354073402787c2 0x1dac101888a807b 0x4d4207403f90a6)) (q (w 0x1c21689ba808b 0x1e03d807900c2 0x77401d8c0b0189 0x25ec02280270756) (w 0x25ea025c045004e 0x1a02dc045004e 0x54c0b481630206 0x16c09683ab0076))) (q (q (w 0x11401381dd0096 0x1e02280271aee 0x20e2025cd451115 0x26c062405b8126) (w 0x19403d81dd0076 0x1c01383ab1aee 0x114013897b008a 0x17601383aa800f)) (q (w 0xec4bd405f808a 0x17e022802700be 0x4b40b181030c8d 0x35dc4bd805f03ba) (w 0x1c01380450756 0x17c2a0864680bf 0x9c00383ab12f6 0x62c2b54007808a)))))) (q (q (q (q (q (w 0x62c5a7404589a6 0x17e0138d7709a6 0x1c02f80670471 0x64c147405f804e) (w 0x1ddc085407d8262 0x80c100800f0536 0x1c01387eb0fba 0x3e033805f00fa)) (q (w 0x65c0c3846313a5 0x9c02f807d001e 0x1ff4030400f800e 0x7dc0eb8a4512d6) (w 0x3a401381f30252 0x7dc085800f0346 0x17e01381f30252 0x76c03486470929))) (q (q (w 0x4a40fb805f0122 0x17e01381dd03e6 0x17c2a08b1f0a45 0x17e01381f30252) (w 0x223423d8abb05e9 0x742fc85f71116 0x14ac403406987da 0x4a4028829a80fb)) (q (w 0x1bca028c069004e 0x11ec2e583ed1a96 0x1c04e80510cbe 0x9dc024405180be) (w 0x299a024c0c5018e 0x61464740698306 0x10bc21880648127 0x34cc2fc803f100e)))) (q (q (q (w 0x2ee1f6801d004e 0x18201fc5f9007d 0x119c2918425070e 0x194094800703ba) (w 0x12144a2803e818f 0x31c24f80690902 0x2ec1f68093003a 0x17c0288d330252)) (q (w 0x146003802703ba 0x2a02fc4f500c1 0x3b2005c3d707aa 0x9c403804b0bea) (w 0x194403804b0456 0x25ec1d584a9095e 0x72034c051004e 0xccc00e4093813e))) (q (q (w 0x17d42fc857b0177 0x9c028804b00ba 0x314020800a80bb 0x3162a2848a8017) (w 0x137c03d88d5037d 0x48c0ee80c500c2 0xeac07b805d12d6 0x9c6bb8051004e)) (q (w 0x201c02e40c580a2 0x31e173801c80bb 0x33240e38ca902b5 0x137c1d58d7703ba) (w 0x1cc007854500d2 0x35dc00380c50472 0x9c028805d0756 0x1c062823a801f))))) (q (q (q (q (w 0x3c005802700a2 0x35dc1d5823900e6 0x1c01381dd018a 0x1444bd806900a2) (w 0x3dc02a400b804e 0x1c11c83190312 0x9c6bb897b0016 0x3c3c083aa801f)) (q (w 0x35dc4bd8779004e 0xf040de400f804e 0xc7c1d740518202 0xa2402ec3e300ab) (w 0xf1443b8239031a 0x1c0ee823700f2 0xeac6bb897b0016 0x172034c00f004e))) (q (q (w 0xf240ee800b00a2 0x35dc0c68009001e 0xa4c005802712f6 0x9d40a8400f8016) (w 0x6fc00680411a92 0x62409180f700a2 0x1c0ee800f0472 0xeac6bb897b0016)) (q (w 0x1612007c069004e 0x104030800d0622 0x62409180f70916 0x1ec11c80650f4a) (w 0xeac034800f00e6 0x9c0ee897b1aee 0x2c1f3800b000e 0x8945e08c5c800f)))) (q (q (q (w 0x2e1f6801d07d6 0x2c04b813509c1 0x4c404e85ca8017 0xa8c024400b8016) (w 0x81c1ac8104801b 0x2c011865e801f 0x2f42828660804f 0x3425980f109be)) (q (w 0x2440018207004e 0x2c32f812900e6 0x1464007800c804f 0x1cc0488003040e) (w 0x9c18b865f0252 0x14a2001c3ed0016 0x352a005c5270a2e 0x156c34b400d87be))) (q (q (w 0x16c4355400f9ad2 0x1114009826905ee 0x51c01b85df0c96 0x1a3c36387130e7a) (w 0x1c452e87010df2 0x165a009c36b0222 0xfa40d940278936 0x1062ea813a806f)) (q (w 0x2212024c97f0039 0xc4c4264051875a 0x1a624d899e80bb 0x1c642581450cb9) (w 0x1dca039c81f0759 0x1a6421088cd1026 0x43c0be88c112b2 0x1edc0d3801080f3)))))))) (q (q (q (q (q (q (w 0x20643eb883b07fe 0x17fc2d782848023 0x15dc0fc829d0e4a 0x10ec28885930972) (w 0x236c46689550e26 0x5f434c86950e42 0x208440c87b51182 0x1ee1b58377104a)) (q (w 0x20a446685af0c95 0x5f403c86990e42 0x208440c87b51182 0x23342d1407980f6) (w 0x23040be869903ea 0x16bc2db88e68123 0x1f143e382ad0026 0x4404887c3182e))) (q (q (w 0x4600d807900f6 0x1442009c2050519 0x233433c89550836 0x293c0bd80d080f3) (w 0x1b7c34e868f06ce 0x206441887d71076 0x43c1d68cf10e02 0x19ec36b80d080f7)) (q (w 0x1b1435f81790d1a 0xd9c1838c4d14ee 0x21ec4258821106e 0x1ee087807b0fca) (w 0x25e3da8cf11031 0x2f612481170d5d 0x21f2062c8d310f1 0x31dc12740d18db6)))) (q (q (q (w 0x36629888210fa6 0x1464aa807900a1 0x255a073c9550e82 0x12fc0be889f05ee) (w 0x2d14298852f0236 0x20ba076c32712c6 0x34442540d981b2 0x46c67880e7110a)) (q (w 0x15cc4ab40d1864e 0x3ee4fb8be881e3 0x1c42080c11b1a45 0x349468c41058332) (w 0xb543e4410b8a62 0x4463dc87cd19de 0x255a094c11b19e1 0x20aa096c33117fa))) (q (q (w 0xda40f141318ffe 0x4d641087a1110a 0x211209ec89f0de1 0x4f20a3c81907fe) (w 0x11d425c853100b2 0x257452885810882 0x1662bc8b6712ae 0x198a09ec80d120d)) (q (w 0x53627f814b87aa 0xfe41fb82df0059 0x5462d1889e829f 0x166c447823305fd) (w 0x54e3c1850b0cc6 0xf5c1fc886b1865 0x55e0a983b107aa 0x5665c089f71879))))) (q (q (q (q (w 0x42408d868309cd 0xec072813e82b7 0x31c2072c16b02ca 0x15fc03b413f8392) (w 0x576403819b16d2 0x1cca03ec07d09cd 0x32ac30982cb0e96 0x57e0ac86270762)) (q (w 0x15cc68286610cce 0x20c441c8d1b049e 0x12fc2cc85ad0fae 0x270c157416189ce) (w 0x58e0be89130eae 0x1d4c28087fd0b19 0xedc0a986630cce 0xadc04489d70762))) (q (q (w 0x740b180830566 0x9d45eb417b82fa 0xd0c28281591956 0x15cc56388cf0212) (w 0x1dfc298824f19e2 0x1f6c426885900e2 0x2b4c25f816102f6 0xfa450c815d09ce)) (q (w 0x283c24840718b5a 0x1a6422f849b12aa 0x5f44898db514c6 0x130c26f4183897e) (w 0x8640a98667057e 0x1b6c68d8050830b 0x211440c887d0236 0x1e5a028c4e71062)))) (q (q (q (w 0x2a8c39385731702 0x208c4b180d9049e 0x8f414c821b060e 0xab46e085fb0d62) (w 0x36625f85fd0b5a 0x213442c853101a1 0x57406c817b1036 0x5742738051097e)) (q (w 0x4343c7405180e2 0x14ac44888db00ca 0xc1c1b48dca80e3 0x125a06cc9630a62) (w 0xed435d417b979a 0x82408b826710da 0x1c7404286df030f 0x126c2578ad90eb6))) (q (q (w 0x4640c1808302f6 0x208c41287d3022a 0x72406c812919e2 0x4a20c4c4bf02fa) (w 0x20c239418d8a62 0x131c5458a14831f 0x66e44188068327 0x6c20cfcd570fd1)) (q (w 0x162426f856316d2 0x1674255819e8347 0x1440cfc3e90352 0x6c618a88a88353) (w 0x179c559861f18b2 0x66c2ce8dc117f6 0x1440e481a907de 0x2e409081ac80a3)))))) (q (q (q (w 0x125c4fb878500c2 0x1f9c1af8375118a 0x267c2dc8d6d1912 0x182c05f8ccb13fe) (w 0x2e6442884b0c0e 0xec438e82d10e95 0x12bc3f48ad90eca 0x2d1405c849b0956)) (q (w 0x74442884b10f2 0x139c1f48a190173 0x2fe0cf805102ba 0x5740688b4509cd) (w 0x14405f8821106e 0x21e45a28a5c81a3 0xba465084210936 0x68c56f8ce31302))) (q (q (w 0x66c2738be5026a 0x20dc0e4821d07de 0x14405f88211096 0x56450c405181a2) (w 0xcd45878081017f 0x1440e483ab07d2 0x2b7c5c08a3c81a3 0xcd40f88b0f0102)) (w 0x14406881c90756 0x26b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13903901385238838151036934),(1,118208171581585),(2,106112536551457),(3,1761313),(5,118210788769934),(6,1581159),(7,390663266723591464505920971921363331923990),(8,19915346241570119168204007144909725310719321382934),(9,2765619107595205059084710391686814678769131546),(10,39881261899389527615105452986928988191),(13,14362787926),(14,1425454),(16,8486470653388992168000),(17,1728663),(19,1585381974309797920),(20,14765744336),(22,9150449851753615007760),(24,127008022667406),(25,16711606407),(26,1040437076837539873),(27,8523368635791196749847),(28,7711603810156046721057),(30,1098996516981465202),(31,1035933477075542049),(32,1121524415823847643),(34,8117553798961654112403),(35,1080944732324888602),(36,1121523314097201198),(37,1035933478015516705),(38,136903963148402),(39,69287875487295499042946359508211023889),(40,614091105789558050095920054303),(41,284745856294081232413839851546),(42,465521978768795551508016021619),(43,547234484875516184432147161114),(44,337576226720934541495828388132320079724566),(45,864793393640194081),(46,74960485185573317101117504),(47,121510196510920),(48,14228750536),(49,16108011713),(50,119311441690777),(51,1794187),(52,72842245140208547279601696),(53,114362967793803),(54,72844864969728566370246689),(55,1080985420160958606),(56,41210469684592261009592775615952707610),(57,284753715345052498620337020950),(58,36390740115879210503304710186944684046),(59,127008425828554),(60,1042382087327481035551121268758),(61,36225357568351563639451569706118668313),(62,127006075986006),(63,1040437077709955105),(64,132505983500321),(71,837768498281513018),(72,164715609056293214607369159134857245483030),(73,9731956782),(75,30908242691770971038228546022875070486),(76,132503768907809),(81,8855225365589321105520),(84,131952066846832),(86,117570065252510226595323919),(88,16175030481),(89,27808651491859996669722653),(90,4422025862299828705672540457263126),(91,12214255649),(92,2765620475205572079298574838272948540155813920),(93,16174424110),(94,252553672137058329290067755014),(95,74961518221264640512598131),(96,1121523864255914168),(97,106113476214814),(98,981886979790856219),(99,475423383278327734429534240801),(101,136903627546777),(103,1121528812863488158),(104,5030634338628059546385787218976799),(105,111062755410088),(106,9150666051479267909847),(107,9664471073),(108,2765583716567023417315616195249193847741480986),(109,72844901912759059409608819),(110,17833500702891379806879758),(112,8523341620242357043314),(114,35893496844314223907341769931154948241),(115,69955653855569445169670854628402978838),(117,132506655088754),(118,528159443951261014630463684431807288442911),(119,1121528809910419486),(120,66796509210442440751923222),(121,61479228978961837655872615892151238690),(122,14698274955),(124,120410953080967),(125,990886487297081374),(126,19647258430245742634549270),(127,4868209155767955255592982107389978),(128,93695994163116321102151711),(130,1080984316354281584),(131,859166961513258265664530341919),(133,74962256289207957966233687),(136,5030631850959625915637973905571870),(137,1117019715879493784),(139,1823976541990764550),(143,8855274924974552252467),(146,16926990841650492131721241),(147,299616248301339463385859964953),(148,284753715345052498620269723679),(149,299616248522722925113529073690),(150,4422025854442142955601773635821590),(151,131956832157786),(152,131956831862838),(153,338961118715223423477104695797023345164306),(154,5030634338628059546385787218567199),(155,27506087995559712257204246),(156,106394327428013047157358624),(157,14832853192),(158,2454411750218125035474440857845791),(159,981890277923102751),(160,13423255709),(161,121506236358689),(162,8043645209524696244251),(163,614084153838761846784528711738),(164,86745666869564125003120662),(165,16376045725),(166,12147990642),(167,6490985149463174689204974150713376),(168,206724829847640),(169,614091105789440954305780883571),(170,119311240315022),(171,435602640615303266438241448960794179412000),(173,8523233494260357783575),(174,132506655055987),(175,2732169357407776149537123764144372568314880032),(176,2765620475205572079305224262376265522983944224),(177,225329872527583777730649645070),(179,1805998431794724936),(183,19647110820264355939172366),(185,136904365752434),(186,39881261899389527615064919489227513878),(189,62869381905153601038860314),(192,14942272559708702466054),(193,2332717292293872877562656255631374),(194,337600155664656020590266636242878525268000),(195,435581536260639390488881671462789463490566),(196,2765620472380049639639821445199175748698767391),(198,2454456317570696583682623694700575),(199,1040433774275518479),(200,1040449722094084210),(201,972895731307700338),(202,1080980472493310064),(204,131956093378672),(208,118211728736455),(210,131954348638238),(213,284755831075917288663247339551),(215,12281847872),(216,124256961847410),(217,8523368639639487447063),(218,136905372786833),(226,61356343022191452939870230),(233,240186967199498103152007438358),(234,136903896170696),(241,26296534919090934823247901),(243,29318849468124207614500886),(244,2398324453952106733582),(246,12953296989),(249,105563586494497),(250,1349350269887736214376938461898709597021224982),(252,1824012830304206920),(253,1747451636638908488),(254,1837523629186318408),(255,11437229051170372370439),(260,1751918947952836614),(263,136903762043084),(265,15052993577442018517068),(266,131953878057007),(268,72844274592827019851391008),(270,16174653495),(271,74962256293708263219937418),(272,94018043199622),(273,98416089710726),(274,124804368777350),(275,132505581199499),(276,14905419600110310195234),(282,15168184492),(284,7084261373319203307553),(286,23757373539),(290,1035927976296177703),(292,10847144907794660253702),(294,7859263322892843270280),(295,2332729673507802052770283804442656),(297,36574175444400187866800160),(298,918844285683703957),(300,571996908047808090278646439958),(301,1121514519010951282),(303,15089702383366206349318),(305,136905641304273),(306,47688082829932397421023843468236267546),(309,125732122414916735919767560),(312,136902150914072),(313,1035928528602734689),(316,7932919702495001722904),(318,1040451375119589511),(319,16175014092),(320,8892371075658583056529),(328,8560329681782390980722),(330,837765199746654346),(332,284755831075894770665110487071),(338,121506639347745),(340,963870935370252352),(341,792728653582803089),(343,86742825904327641916506138),(350,114362766729391),(352,1433739),(353,15168405677),(358,117269494144196338226946082),(359,29319808829428677921341469),(362,36574175444400737622622240),(374,10670751777),(381,26599578134303431016497166),(386,26106183779),(389,282280554095039643588122443794),(391,284745856257174233466464870422),(396,842271545871089778),(397,837769598330101906),(400,14698078355),(407,1080967826968477808),(408,981886983817388059),(409,16174669969),(410,100615783194655),(412,15435825199),(413,132505849692361),(416,66196547774632749224222834),(417,136354207531123),(420,132506654949577),(421,136905372655820),(426,14698545294),(427,8523377664980147126387),(428,14832836817),(429,9150666051479267893363),(430,160950341171321148146612125711),(438,131954281734208),(444,120960977551494),(445,16712081624),(446,131954280759343),(447,16712081601),(448,26297162157928485549760538),(454,986393881107906624),(457,75264192533143952200892568),(460,11585573202866460909618),(467,14698520763),(469,105563720646689),(470,12618090910408166268950),(477,16107552864),(478,247606446115881701997610811420),(486,46849454574777929994330126),(492,126454440779806),(505,2398324453952576544793),(514,963870386419859479),(516,8154447287109207785622),(517,66499000662538279307149450),(518,1121528260825825394),(521,16174915770),(524,8043492068447883051041),(527,121510733349021),(529,136905574121681),(532,614090803631881119930512515220),(539,136903761952921),(552,13423313053),(553,8080493645739030790198),(555,284755831075917288663650066470),(556,8892366589104003563718),(557,136355616497697),(558,72846304000435343800713398),(560,4868313150589752855071399657685104),(573,1040449722094108817),(574,8523364152535352983654),(579,326709458124505064582457886336363513774111),(585,38386042735230309766337391595998986354),(592,1121523315305160857),(593,871584749912809560241613758496),(613,120410819158130),(615,117112149532786),(616,14698602610),(622,8080637785666051260531),(623,14832697501),(625,14564114486),(626,136904701296754),(627,14362820694),(629,117110606110834),(631,124258908258418),(635,127008022642830),(637,11806461178467179749408),(644,94909015754472937713262642),(645,16174776496),(646,136904701657289),(650,986403230916870298),(654,98968060395688),(656,986400482003206258),(666,120410617757896),(667,132505111445677),(677,1121523314298642585),(679,9187564043223227007144),(682,299616249518986732075724759071),(683,16174940329),(689,16174973137),(691,120410952908914),(701,1080969474289303585),(712,34155733486830477442940945),(718,15504007282),(719,15436898419),(720,8855405529915917942896),(724,127008022519922),(725,2398346975798534291481),(729,14698102799),(730,986399382491603098),(739,1040440376916238450),(740,284755831075917288663582760974),(742,113652751966364216383176756),(745,846816880043695580120248672326),(748,132505379881158),(749,9150449853955188408377),(750,120409946636442),(751,12987052816778924843040),(754,1117024664621220008),(755,15168037003),(758,136903694680245),(765,217710819328046),(781,9187518998432336453766),(782,15503941746),(783,8043744285425212391538),(786,136903291977842),(788,225329570665063748400385769478),(789,1121508469750571122),(790,289712427268423716297037643828),(791,16712114290),(794,16443416690),(803,14228791441),(806,86441553675610017862246425),(807,113647624244424871515144248),(808,16712081612),(809,14698487950),(820,16711639221),(822,1035945575596540038),(823,14315123789751604543522),(827,15089887040847405711394),(828,3449143),(829,3514655),(830,3547451),(831,15168340168),(832,981902925864427635),(833,127008022642802),(837,4462657536922256616090412386558096),(840,98967590600871),(841,65289705903524282327285908),(842,3383583),(845,1121530462063755417),(846,3547423),(847,14499591230488700059682),(848,14647165183078376472610),(849,14794739135668052885538),(850,134155184021661),(851,3187043),(859,132506655088855),(863,3383607),(865,614090801749844775826272550943),(867,3547447),(868,14698586226),(869,3416379),(874,972895731307430002),(879,3547457),(880,106115086336030),(882,9150404801458388541468),(886,118209245266055),(892,3383639),(894,284755528881373903497283764246),(895,3514711),(897,16108011567),(898,3383643),(901,3514715),(904,1080944184179867760),(908,3514721),(909,136905372647629),(911,1116972981198831736),(912,3579060201952221806617),(915,819754099772031030),(916,119860257849500),(917,3383667),(918,3416435),(919,3449203),(923,1017933926604423282),(925,8855419042361449373723),(927,132506654941329),(929,14698102926),(931,127008157302898),(932,11806208973589243494429),(934,127007150432391),(935,1499249),(936,16711909490),(939,27808651527870649867649038),(940,106108710928407),(945,8043753311868605218931),(948,126456722620463),(951,1040449724912812182),(956,968391028410359922),(966,124259646742642),(972,14698619084),(974,136905641001160),(975,48362825755862776908226697),(981,124259109585010),(984,86441553801710807428620317),(985,15503802482),(989,1080950782457413665),(997,14698487823),(999,123616834470152191827386402),(1000,8523377665534265466995),(1002,819735405792378934),(1004,75264635322574959376261330),(1006,864771402066083904),(1007,8117553798412569755763),(1013,80273610948704),(1016,972895729294139506),(1018,9187464956337192583368),(1020,124257297612972),(1022,13758505102),(1024,116009685147786),(1025,981903480452620403),(1026,15436832883),(1027,15503917271),(1028,118761685704839),(1029,57128644878783260614418486),(1031,7933045819780531167379),(1032,16108011694),(1034,12987588806708575305760),(1035,1116992773347090489),(1046,1121516168412733555),(1050,136904701567180),(1074,990912325082046578),(1079,66796730562364126011801622),(1080,11806208971389213605905),(1082,16173735985),(1086,11807001641209125330976),(1089,15503925362),(1106,16711647346),(1108,124256962101362),(1110,136352059785331),(1111,1080969473349263407),(1112,126453434687504),(1114,13557153873),(1117,1425521),(1118,1117019161626460249),(1120,10551947470165694996502),(1121,6420237140058287759494),(1122,13960323270),(1123,13758750865),(1126,3449209),(1128,72845455022315401898295328),(1130,127008022683795),(1131,8338874179505261527154),(1133,29319698112917294823981078),(1134,36574286124865180886564896),(1135,26297162157928485549760526),(1136,8486484160886587252763),(1137,2892063),(1140,3383611),(1141,1589803657770450970),(1142,26296202859679909463449626),(1144,594245071879327059109264850984),(1145,14765744338),(1146,990912328974811250),(1148,136354877866031),(1154,10551929453568162258958),(1155,86441553801713007995387935),(1156,708131022280062442320593084447),(1157,8855301932278463569979),(1158,127008761110663),(1161,10551947470165694996494),(1162,86441775180659589822799886),(1164,11437526296992653131814),(1165,118211527385238),(1167,837771247731761298),(1168,16375980203),(1172,1121523864993988761),(1174,41210936098294595000270728518506381343),(1177,124257364779122),(1178,2892097),(1179,1581169),(1186,127008023118026),(1187,14698520730),(1188,1121523315976298665),(1189,2629943),(1190,1445686270402805782),(1191,26297162157928486757777430),(1192,16926990787607296603275286),(1194,3449175),(1195,27808651527870649867649046),(1199,1117025214175772872),(1201,1117010367546597430),(1203,1116998272918749241),(1207,14698619081),(1208,8338910223695174844530),(1210,131956630470770),(1211,3416411),(1213,105563720712225),(1214,118211460276366),(1218,1704075),(1219,8486484121853924925523),(1220,8486340029205837258813),(1221,14027432106),(1223,136352395272307),(1224,62870636662092568835793031),(1226,2804242887868810346502),(1228,1080981568514555993),(1229,16174817425),(1230,1080983220869267598),(1231,72845455022300008735506464),(1234,131955691233424),(1238,3039553),(1244,118211057139847),(1246,112443752355270242096283730),(1247,13288718417),(1248,16106913839),(1256,1998909),(1258,1116998272919207993),(1259,19647258443765338347929626),(1260,105564860842038),(1262,14698463374),(1263,15167774859),(1265,1666466560019808306),(1267,136903694655641),(1268,1032508487927246966222481711130),(1269,7084369466306188484638),(1272,26297162157915291007500302),(1275,1802421),(1276,11585073225236054728730),(1277,215419400557778545337688121373),(1278,132504641192071),(1282,14698561690),(1283,1040455769877454919),(1286,132504104575091),(1288,127007083077774),(1289,118761685852310),(1290,118211795632242),(1291,127008023068814),(1292,1117016964885495923),(1294,284752505349182113926925770781),(1297,120406053806195),(1305,69823804794779357802520714),(1306,29319845722916825407553568),(1307,12987016787981636993041),(1309,968391028141899890),(1310,98967590600800),(1312,14698545350),(1313,136905573990569),(1316,8855301948774091194429),(1317,792356585258722879859044245536),(1318,14362001441),(1321,127007620407462),(1322,126458200195277),(1323,16926990841650492131688462),(1327,981904030141407378),(1328,26599578080272879938953242),(1329,29319698112917294823981070),(1330,10551803340134145040406),(1334,29319845736440270149648410),(1335,1400667868462891030),(1337,12765664862997775466522),(1338,1851597),(1339,16926990841650492131721238),(1341,1116998266677551168),(1342,131951998918686),(1347,114362498277521),(1352,1540347076943732806),(1353,13556654151),(1354,127558852329586),(1356,15168020526),(1357,104576326557677776622018591),(1360,792356585627846976845457915936),(1361,29319808829438023770046493),(1362,240188176272882659873069162527),(1365,10551929453568162258970),(1367,542278793642921171429886263318),(1368,1851611),(1369,127008761045127),(1372,1121520566325100658),(1374,16443465941),(1376,27506309415048039130251290),(1377,12765561280205473407007),(1382,981870487116668955),(1386,11437373169657520209951),(1387,136903963377845),(1388,12987052816778589241376),(1390,12618009843415447429145),(1391,120958427046002),(1392,1121528264047395029),(1396,284744042757759830836367278102),(1399,136903694557298),(1403,1117025214175502509),(1408,7932964726946336424000),(1409,29319845722916825407553565),(1411,10551947455322220896270),(1415,132506654679185),(1416,120906233092572646319226962),(1418,1558357077675171922),(1422,1085462078800461854),(1426,777520038599202472565867233302),(1428,127003996086386),(1431,12765583798204147130397),(1432,1121523315976626377),(1434,16174883015),(1435,16174882992),(1437,1117012562409136157),(1442,1117012560395837527),(1444,5050894460773731803735194545209366),(1445,15168397517),(1446,995415927058317345),(1449,909831041061339274),(1450,120960977199243),(1451,14905428604010761609222),(1453,127008761258150),(1454,104581233684353502224728123),(1455,8523413684433464967302),(1458,132505581273289),(1461,990912328907726963),(1463,120410886217843),(1464,19647221500728248306376718),(1466,8560329705972183711912),(1468,1121523315238314134),(1469,103375185313602399407587400),(1472,14765367453),(1475,14765605037),(1478,14765531293),(1479,14765482157),(1483,7084346957107501006992),(1487,960671696029296940649682370594),(1489,132506654875817),(1491,69521130730605173451858054),(1492,11806208973588706598929),(1495,65288783368158364753354897),(1499,121510732496924),(1509,284753715308032908034016804895),(1511,11437499272096421175334),(1513,128107534688406),(1521,26296202859679909463449614),(1523,1540189),(1524,810742502202261534),(1526,864790096045736000),(1528,8855148803294063091727),(1533,15168037037),(1537,127006881923171),(1538,8892141388779454971934),(1539,120960977182859),(1541,118761685377159),(1542,1085494518957547689),(1543,8892141388778314014750),(1544,1540340479806816278),(1546,240186664156269352916145717279),(1547,127004197142558),(1549,124807254859944),(1553,16174678161),(1554,131953609588783),(1560,995415926386376732),(1561,1116991675178483832),(1566,124806650757288),(1571,777474102996887604790609461278),(1572,1544798451580813362),(1574,11437499272096421175318),(1576,3039519),(1580,9799024774),(1584,86871620321313),(1589,11437373169657520111647),(1590,15168135341),(1591,11843201538727830872090),(1592,981890282486972449),(1595,1482845),(1597,8043618185727237677083),(1599,86441553675605619815735313),(1605,8117382631936224346265),(1606,14765744275),(1608,14698545287),(1609,1679530),(1610,14698520746),(1622,113643491624268673533354039),(1626,74960116241692341310070841),(1628,75263491412736369298186390),(1629,1080962878159519856),(1630,111829881506892948957519927),(1631,41210449345230768672792641907717226632),(1632,9187500967539676381337),(1634,16108011703),(1635,12618550336945597931607),(1640,124807523311784),(1647,1116998271308333089),(1649,981883686357368922),(1654,1558366973212639306),(1655,9150449851754554531870),(1656,284753715345052498618726211606),(1658,708167595791243854139286085654),(1660,1022435325195247754),(1662,124258371461259),(1666,981886983817895994),(1669,7896044216647773003834),(1673,131956831895610),(1674,16108011616),(1676,1117024663345430617),(1677,1117010367815032890),(1679,981871590654828571),(1680,12987016787981636984849),(1683,136355549855864),(1685,9150666030035837517881),(1686,1080990364205138054),(1687,126458199679115),(1690,55616380669045303061651592),(1696,711654509541597217),(1697,120410617389210),(1699,58034269170230913495998497),(1705,1499182),(1707,124257499037870),(1708,65288783368158364753363089),(1709,569517102945257196904988704902),(1711,1302574),(1716,27808651527885493341773846),(1719,1581102),(1720,909829390988574858),(1723,105563720744993),(1724,284753715308100463677694885914),(1727,4381461043096104420541146531512456),(1728,1117025214175707324),(1730,12952797238),(1731,131956831944768),(1732,1531950),(1734,16108011679),(1736,8782716688776668839248514517295126),(1737,8043645190834743615543),(1739,792727004046802990),(1744,990910679707459782),(1749,10551803340134145040398),(1754,27506087995559712257204238),(1759,12765664863547799822362),(1760,132506654728361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20456f8b8117d9 0x34409a8159961e 0x1440e483ab066a 0x2044fb8a3c81a3) (w 0x7241d5845b161e 0x27c209ac05103e2 0x125424880830842 0x21640838a7308be)) (q (w 0x12fc09a81451062 0x7241d584af027e 0x293406880b70236 0x562068c051000e) (w 0xeac0688d77026a 0x346a028c1c900a2 0x2102068c52b100e 0x298a09ac0510e9e))) (q (q (w 0x11bc67c413f8106 0x22aa0acc4f7142e 0x230c649419b8e9e 0x67e403827d00ca) (w 0x22342738d190305 0x68c0cf80308347 0x3fc04483750f16 0x7243b683e9003a)) (q (w 0x117c4a240ff82fa 0x12dc279855f0c8e 0x201c217852912ee 0x244c0d185a10d2e) (w 0x2560be8083012a 0x9aa0acc15906b5 0x10fc21e897706e6 0xecc5398ac10452)))) (q (q (q (w 0x45c10481fb076a 0x15dc08a89d7132a 0xae4045808d0aea 0x93c67882b3056e) (w 0x139c68c81a3097e 0xfa400e809502b2 0x22343f9889701fe 0x139a045c17d0b5a)) (q (w 0x2362958531100e 0x1440cd874f0115 0x1d3c440408b826a 0x1a82045c0510116) (w 0x1db40b785fb05b6 0xed41d9809f0106 0x34ac095801d090e 0x225c39d86c31156))) (q (q (w 0x16b441588410fe6 0x20e204ac08b00a2 0x34442285db05aa 0x244c05688c081ff) (w 0x19bc07987330d3a 0x63c0b740ad860e 0x2b41b288ed14ee 0xb7c02983b50766)) (q (w 0x14e183817d0b5a 0x4a414c830501d9 0xc1c44884e7097e 0x26fc03840ad905e) (w 0x1ff40568807085e 0x20bc0298771013e 0x742d6889f0ff6 0x25407f817d0bee))))) (q (q (q (q (w 0x265453940538116 0x21408a85770e0a 0x33c41278713010e 0x139c4b18ad90306) (w 0x1f4c27184a5100e 0x16b41b48967005a 0xb52038c0ff02fa 0x1d9c129807d80fa)) (q (w 0x348441140878eb6 0x13dc27380d90236 0x1a5438c88c10212 0x5bc36b86dd0106) (w 0x1c404382df07f6 0x1c607f817d0392 0x191c3cb81031ab1 0x33c40bd8aa30212))) (q (q (w 0xc42738963097e 0xda440b896709c6 0x2ba2043c17d06be 0x201c27b84e30212) (w 0x4a416a882281db 0x21c07684e701b2 0x5f40298071013e 0x2542fb801d01fe)) (q (w 0x1f2029c08b0392 0x21e4410825306d2 0x14402988851102 0x1d3c44640538116) (w 0x304424c407183e2 0x7422f86ff013e 0x31342fb855f0d8a 0x2dc4b3811b020e)))) (q (q (q (w 0x31444684bf00e2 0x16c66f8c710756 0x7c452680510392 0x4fa029c053000e) (w 0x1c640380310a56 0x1c4032849b1189 0x139c403842f00fb 0x206c093877f031a)) (q (w 0x514425884d035e 0x1441b640879062 0xe424a408b80a6 0x117c1d5884d013e) (w 0x41c2fb8a73003a 0x1c526808b016e 0x20c442c8855010e 0x724029884b028a))) (q (q (w 0x354403405380a2 0x1c4423787b2810f 0x1cec023859d121a 0x22e02980510e9e) (w 0x22c02880ff1081 0x2443418d18812b 0x34ac46b815b0046 0x22ac023888d1056)) (q (w 0x14c2ce808b00a2 0x1a0a06ac09502fa 0x19dc10940d98246 0x53c2bb8a37076a) (w 0x1fec44f84a30ee2 0x1e7c0b540ed9122 0xedc37280f70416 0x3fe40b835f1652)))))) (q (q (q (q (q (w 0x3dc10580e509dd 0x1641ce86e50606 0x3b4463874701fe 0xd8440b80d909ce) (w 0x1440e4835f06ca 0x1a5c365889102fa 0x230434a87130dae 0x7455985e70e3e)) (q (w 0x22c417815b0bee 0x14c2ce80d5012a 0x1dc4463806080b3 0xc0c16f8b5b0f56) (w 0x254453b83fb047e 0x17dc36b801d00b2 0x20bc0ad88c10d2a 0x5f4029808b0b3a))) (q (q (w 0xb202cc0d5012a 0x236c0a484a5013e 0x53a076c17d1182 0x21436f8209173e) (w 0x129451b8a630e3a 0x41e3e988250eb6 0xb6456c830b11d5 0x2ebc3cb41178c06)) (q (w 0x41c07f8117059e 0x138c07681090232 0x36406684e712c6 0xdbc1b988250faa) (w 0xd7c1b4881712ce 0x35404a817d0116 0x16742f38ab300b2 0x258c16a40cd80a6)))) (q (q (q (w 0x233432740d99046 0x8fc34c8303152a 0x56c4a8890711da 0x139c0be859d01b2) (w 0x36406688ba81b3 0x25406a8059010e 0x22c02980510b3a 0x25605380a280b3)) (q (w 0x21e4043825309cd 0x208444288810b3a 0x14c028808b00b2 0x22e028836d00b3) (w 0x14c400e80ed0121 0x213404384e70bee 0x212c029859d02b6 0x14442a88591062))) (q (q (w 0x16602c808b1036 0x2a545ad82550851 0x187a045c7470b3a 0x92c2ce8bfb0362) (w 0x179c04582390147 0x17dc00e88c71566 0x16744bd83ab111a 0x7246bb81dd00a2)) (q (w 0x16400381f100a6 0x231c051808a814f 0x21342fb8035003a 0x35dc0ee897b0756) (w 0x14442a80530392 0x14602c8007014e 0xfa405885371ae1 0x144029c06708d6))))) (q (q (q (q (w 0x20c24d83cc80b3 0x14ac2a285dd0147 0x201c2178159128a 0x66a053c46b0226) (w 0x126c09f40cd80b2 0x32440518a2281ab 0x11ac0cc810509ba 0x139c29885f700ce)) (q (w 0xfa400e80cd014e 0x744e0805100b2 0xa202cc05907d2 0xde2051c0b10276) (w 0xd2405140a78276 0x36602880cd88d6 0x15c404184b700e9 0x1eb420f818b0ca6))) (q (q (w 0x1dc273811b03ce 0x1d3438f83790ae6 0x224445583071176 0x19c2358845105e) (w 0x1e608d807881db 0x1e5c6d587cb0275 0x1a7403c88190b0e 0x14c42ef871d0e2e)) (q (w 0x11ac2b9807709ce 0x3fe2fb86c280f3 0x1e41bc874d003a 0x27ec5db407988d6) (w 0x1d341bc807709ce 0x259c18385f7003a 0x1e441c888d1046 0x11ac02c80d901da)))) (q (q (q (w 0x166028861d00a2 0x164028805306d9 0x126c0b6807080f3 0x10bc4a285450bba) (w 0x2982038c46b100e 0x2abc0b688db1526 0x1c427385310236 0x72403c881b00ba)) (q (w 0x11ac02c884d10b2 0x166028861d00a2 0x1cdc2658b2901c1 0x12b424840798b3a) (w 0xec12640ed884e 0x23cc1bc87df0046 0x14423580ed083e 0x35dc4bd800703ba))) (q (q (w 0x4160e480590756 0x167412b8b4b0115 0x9444548cbe820f 0x1d1c0458d7f1002) (w 0x41c070859d1696 0x1fac01d80eb0117 0x1445a68c0710ca 0xeac6bb897b03ba)) (q (w 0x41402c81f10392 0xec06c808a81d7 0x161c60388651a8e 0x25ec6bb81dd00a2) (w 0x16442681c90756 0x117201dc10501d6 0x2862028c4270956 0x157202cc59f07d2))))))) (q (q (q (q (q (q (w 0x22e41b83311a0a 0x22c06cc2bb0431 0x206443e86d70e0a 0x28642f5884500b2) (w 0x167c2f4846b08be 0x15e405940eb8076 0x137c2448da08167 0x11ac401895f00c2)) (q (w 0x167c53a827f0bd2 0x4140c484e6820b 0x20bc41080b30f2e 0x117c2f582831046) (w 0x1642cf85e908d6 0x221405987ac820b 0x23a436b887d1542 0x257a083c3310742))) (q (q (w 0xd0c29284170912 0x157c0848573096e 0x19ec38581cb1586 0x35e41d084e70d9e) (w 0x117c2f5828302fa 0x167c2f48a7504fe 0x3644424113860e 0x41418381070226)) (q (w 0x117c23580eb00b2 0x28642f585e90506 0x344a02cc03b0b3e 0x18206cc0590076) (w 0x200c2918d2d0992 0x194075c8110dda 0x29d440885e70f16 0x29dc08481270b3e)))) (q (q (q (w 0xc1c097817d06d2 0xb5429580ea820b 0x29dc2738109020a 0x4c41838369031a) (w 0x5f440885e707d2 0x34542cf8a75025e 0x16401d80d91a4e 0x3ae16f859081b3)) (q (w 0x10842738d191521 0x194c4ee89b90a6a 0x19c0cc80950e22 0x19f4284410588d6) (w 0x41432983550e02 0x4ea083c199012a 0x34b41bc84d3101e 0x94c45e84e701f2))) (q (q (w 0xda408385f505aa 0x20441f48131060e 0x167c5a58d271a26 0x36468a846b00ce) (w 0x276202cc0590076 0x2864235884b0226 0x20c401d859f0bd2 0x16401d8d8700b2)) (q (w 0x251c59b852080b3 0x104c0d0800a81b3 0x20c273877d1476 0x7345558109021a) (w 0x21f436b86950396 0x25f403040f99032 0x1ce42e641078c8e 0x302c2958a628227))))) (q (q (q (q (w 0x89c03041178106 0x1fc4404819318b2 0x257a091c41304fe 0x1b540304135889a) (w 0x2c209842504fe 0x2160428186827f 0x257a09ac1350c0d 0x126c014414f96ca)) (q (w 0xa62ef8ad90ae6 0x53410c82e9011d 0x3620acc3e91032 0xcc423580b1057a) (w 0xfa407c816d02b2 0x344c422805915ee 0xec41f85f9003a 0x424041813e81b3))) (q (q (w 0x9945328dab01f3 0x5f43fd889f1676 0x155a0acc891110a 0x1de4619816b8ac6) (w 0x5be0ac86e5029a 0x137c0c3c6350cc1 0xba42ab8b370ac6 0x63e0a68c330313)) (q (w 0x2cec27382651211 0x1fec44f889102de 0x20bc1db85ab0f1e 0x139a0b7c88502fa) (w 0x20bc0ac816f03c6 0x1b2459a85d882b3 0x1eb40ac846b0146 0x741f48af7031e)))) (q (q (q (w 0x5664538d270bf2 0x1c4c1d88be70bbd 0x257a0b7c695055e 0x20c3b589fd095e) (w 0x9cc0b781cd18fe 0x21fc44584e702fa 0xfa400e85f90246 0x2bc2ca4123998a)) (q (w 0x1b6438a8b071752 0xedc2bc804f04ca 0x1de40b58cb4815f 0x1f4c05786e5029a) (w 0xb463d8821104a 0xab44ea836912ce 0x364091833315ee 0x338a016c03b00b2))) (q (q (w 0x31ec0a6821905d2 0x1e5a0b5c17d0662 0x20943e9875b015e 0x72c07c81cc815f) (w 0xfdc43a83fa81f3 0x5ac07c86950dae 0x16406c8123005a 0x32d2016c03b15ee)) (q (w 0x2084057814d0312 0xccc156836912ce 0x1f4c042875a81f3 0x46c08a81190dbe) (w 0x236c531871d0b4a 0x267c24d8ad911ba 0x31bc43e40858a62 0xccc07c80851046)))))) (q (q (q (q (q (w 0x16406c812302d6 0xb4273803b15ee 0x36409181c907de 0x2622016c03b00b2) (w 0x682042c90b0bea 0xa0c0058a151926 0xe741cf80830606 0x42434a88e9039a)) (q (w 0x3e61fb80fd0dae 0x228c3e786010225 0x652089c8930fde 0x125424b8465084a) (w 0x14e443888f0822b 0x165c2ba85770eda 0x45424d88150c8e 0x44c2fa8047012a))) (q (q (w 0x233436b871307f6 0xda440886990d2a 0x2c21284508227 0x72c0e681090106) (w 0xed404284eb0226 0x5f407c83b10766 0x4a005c13106d2 0x2c273810b04a6)) (q (w 0x1640ac81c91a2a 0x3640be803b0262 0x564091802d025e 0x2e01d805901b2) (w 0x28c0588b3508b1 0x2c01d846b09a2 0xfa4098401380b2 0x1c4c37c810504a6)))) (q (q (q (w 0x13442738d150052 0x3640ac80131022 0x2e02c800b0076 0x28ec0328a1300c1) (w 0x72c0b68aae8027 0x275429d81f4805b 0x4fc0848b010efe 0x514160884f0042)) (q (w 0xfa440d88591096 0xec42985f9003a 0x1912010c00b00b2 0x10ec2d785df0c5a) (w 0x236c466871306c6 0x1a6434a809114c2 0x139c48385310236 0x741f4881b0042))) (q (q (w 0x20c442780590bf2 0x212c01d885310b2 0x2c426800b028a 0x86005803b1b0e) (w 0x2af4336803d0fb9 0x1d0c23580670682 0xe0440d403d871a 0x23cc27382a9096e)) (q (w 0x191c03788f5191a 0x5b4210803d0ac6 0x11ac3a189dd06aa 0x1641c681c900ce) (w 0x2e010803b0016 0x3244c88ba7150d 0x7417784af013e 0x25ec1d585f91a2a))))) (q (q (q (q (w 0x77401d81c90096 0x8600581f1000e 0x361c2fc80bb0755 0xec005802110a6) (w 0x1144524400b8392 0xb741fd40218762 0x97c0fe403d86ca 0x1fe4150850a80b3)) (q (w 0x2d22042cd570bd6 0x147c084823f096e 0x17542158b790b86 0x2d2c59881d48123) (w 0x1f642a187f4813f 0x185430c8627096e 0x85c05e40d98b32 0x94434840bd84c2))) (q (q (w 0x5dc05e835081f3 0xb205ec307189a 0x14fc23e402d91c6 0x2dea082c5ad100e) (w 0x28143778439096e 0x5b412f87970b6a 0x73c0e68dab0232 0x1c74389869d0df2)) (q (w 0x139c2d6846b0052 0xf744b1882f0fa6 0x67407485348217 0x1d0c329843308a6) (w 0x42c041846b13ba 0x3a603381c907ba 0x7c23c81f916ad 0x165c2c984bb0876)))) (q (q (q (w 0x42e17d81510a26 0x18640b684b71409 0x2ac415a85990742 0x4041ef8113803a) (w 0x1a64365872d0cf2 0xc1c27389050d2e 0x21bc1bc411981d2 0x1d0c219849b02da)) (q (w 0x20c23589dd06aa 0x139c074811b0232 0x1e8c1dc869e81d3 0x5b40c586ad13f2) (w 0x12dc00f85710492 0x1b2c08d82fb0a26 0x98410b89550d2e 0x241434c86790202))) (q (q (w 0x7e443830717c6 0x12dc2cc83990ae1 0x46623586170c2a 0x22443f58643003d) (w 0xc1c5f1832d00ce 0x44c156874d0232 0x1b2c39686790202 0x16b448286970d32)) (q (w 0x29a00fc46b060e 0x20c4ee86530866 0x3a46c2846b003e 0xb200fc61d09ce) (w 0xb623580290a62 0x211440c811b1072 0x7e1ee84e7003e 0xeea053c98b0f31)))))))) (q (q (q (q (q (q (q (w 0x29c110874d0d6e 0x126c0b688d514c6 0x277452085150106 0x10bc033846b12de) (w 0x7e00f88070a56 0x10ec23c80590741 0x165c2ef82b50486 0x255438981010a26)) (q (w 0x1a5425d86cb0cf2 0x241417d86970d32 0x16629883070236 0x1c4c08082610215) (w 0x1a54466867912aa 0x46c4828a570d32 0x1c6469040a7860e 0x5e405e80010d8a))) (q (q (w 0x29bc1a8400182ee 0xa4200bc0170032 0x33c200cc5d1181a 0x20ac41085f70eb2) (w 0x22aa05ec3dd12c6 0x2aaa074c881031a 0x5c3f281490002 0x46c05381290106)) (q (w 0x14c40564001860e 0x3a42fb8001168a 0x61ee84e7017a 0x22ac093807d0f15) (w 0x24dc21788070e76 0xf74000880709c6 0x2102000c01f0b5a 0x20aa000c001126e)))) (q (q (q (w 0x28ca00bc3dd126e 0x297c3c589df08c2 0x440a4835f0046 0x346455581f501c2) (w 0x24b44558047112e 0x25d42fb873b1102 0x139c08d81c9003a 0x7c1ee801707be)) (q (w 0x167404340118002 0x1a2a000c0010022 0x129c2578a0d07a6 0x1e5c0bd820d0ac6) (w 0x29b455180830ae6 0x25c25f8183080a 0x20644b1882118f6 0x4627381c907ba))) (q (q (w 0x1bfc24b84210ba5 0xd443b286c5095e 0x16404182b90112 0x4a43f2887b110a) (w 0x5e183811b0392 0x28645d18c771879 0x2d1425f8d69043a 0xf741ef801d002e)) (q (w 0x7c00080110236 0x7b437e401789ce 0x5c41b80d1028e 0xf7427380110236) (w 0x46000801f0392 0x46008815d0001 0x44000859d0109 0x2ca40e0400187be))))) (q (q (q (q (w 0x461ee83fd123e 0x5e01180e301c1 0x834081801102c9 0x462ce878d0f56) (w 0x4600880170f55 0x223200bc2b70741 0x16600e85f70002 0xbf430a8c5119e9)) (q (w 0x3344331850b0c4e 0x46c5d18a190b32 0x1646c28307003a 0x139a03ec01f0002) (w 0x20e402c807d02ba 0xc0c59240598002 0x1a643d586cb0cf2 0x230402880610d2e))) (q (q (w 0x21e4062883914ea 0x208c2ce815b1106 0xf7400e80590776 0x61ef8001003e) (w 0x120c0b6811716d5 0x269452981950a2a 0x324404d802b0936 0x66444682251446)) (q (w 0x742fb846b1562 0x3a00fc3df00ce 0x14608d8907097e 0x41429580d51189) (w 0x201c2178835105a 0x2204420805109ce 0x17dc446882b0e76 0xf7400f83df003a)))) (q (q (q (w 0x7e000837f0002 0x1461ef89751561 0x16609984c11ad1 0x400f83dd0819) (w 0x6000837f07be 0x1c44002809b1445 0x19c2fb8199111a 0x1bea00fc01d0002)) (q (w 0x15cc68c83ad13d2 0x22ac39d88810aaa 0x46c00f85f71082 0x1c52683dd016e) (w 0x5a203ec01d0002 0x940158cb902aa 0x962e28b5f005e 0x46c4f882b9129d))) (q (q (w 0xae436381008057 0x166465e85c90e66 0xe3c0158421004a 0x1eec25f81eb04e2) (w 0x47c39d8881111a 0x7740e485f71082 0x405b8007149a 0x7c03e801d07ba)) (q (w 0x962c382a4803f 0x290463080df0d25 0x109c4b780ed140a 0x11ac0ee841f0316) (w 0xf7c00f402f8642 0x74203ec0cd003f 0x1b0433d86cb002e 0x266c00f40178d8a)))))) (q (q (q (q (q (w 0x108411f8c02810f 0x22401581010b92 0x3143b384bf002e 0x293408d80d710f2) (w 0xf7405b8307000e 0x21c03e801d0002 0x266c3ae402b87be 0x4015883903de)) (q (w 0xae406e401f803e 0x7c028402b856a 0x16741ee801080a3 0x247c19b80e48023) (w 0x1d1c4b8831b01c2 0x1e2c39d8a75008e 0xeec2fb81eb000a 0x7241ee801d12ea))) (q (q (w 0x7c000800703ba 0x62028c05107be 0x2d2c03040198b3a 0x106203cc59d00f2) (w 0x5f406283310022 0x18444180790392 0x400c859d14ea 0x461ee8051003e)) (q (w 0x4400b802b06a1 0x29d403087ab0606 0x1c52680b70236 0x400c859d003a) (w 0xf7c1ee801f00a2 0x1674042801d042a 0x41a000c3df003e 0x403140118ffa)))) (q (q (q (w 0x5c2cf8084802f 0x9e200cc00107be 0x43427384130026 0x4e1ee81090236) (w 0x42fc856711c1 0x15cc03a401f82da 0x2814041856f096e 0x17e4470874308d6)) (q (w 0x740b6801f09ce 0x7e1ef80190002 0x4fc293848d0269 0x158c02b81868057) (w 0x9fc0158023029e 0x400f841306fe 0x229a00fc019002e 0x1e9a016c02d06fe))) (q (q (w 0x4f42b98579171a 0xb443f837f114e 0x4c2fc801f09ce 0x7400b80010032) (w 0x17e4414401387be 0xf7c00e80130033 0x222a009c00107ba 0x4009801f801a)) (q (w 0x5c4cd80048027 0x16000801f0026 0x14000800d107d 0x28a002c1a50003) (w 0x14009c0b10676 0x14c4127401787c2 0x57466884e717ce 0x8d42cf85ad1746))))) (q (q (q (q (w 0x1f343df87c10f5e 0x874061800106fe 0xf8400b8001000a 0x1600083dd0dc2) (w 0x240cb847109b9 0x5e41681048013 0x2aa00fc2870039 0xab4461402d855a)) (q (w 0x18e156829480a3 0x7203ac2ad07dd 0xb1c00e4079858a 0x21e171801c80fb) (w 0x7204bc2ad16e9 0xab45af409b918e 0x29e602801c8147 0x2862055c2ad0ff1))) (q (q (w 0xab404240ad855a 0x2c66c8801c810b 0x2e5a05ec9490039 0xab424940c3855a) (w 0x34615680da819b 0xa4206ac0f50039 0xab45a940d7855a 0xe601c801c81b7)) (q (w 0x72036c06d0039 0x370400e4037806e 0x37e156815681bb 0x2fa05cc2ad0171) (w 0x25400e40bf855a 0x38e1568152812b 0x293200ec74d0039 0x17d43e440e5800e)))) (q (q (q (w 0x343e340e98f8e 0x3ea006c3e10002 0x1f2406880f58102 0x35bc002898f126e) (w 0x16000800d182e 0x362ea879d0cb1 0x35bc002837f14f9 0x1672000c3e10002)) (q (w 0x6a002c599197a 0x3462958533100e 0x3ee000800b01d1 0x9041da81810451) (w 0xe6c1d08325048e 0x1afc47480a7179e 0x21f43c886d70432 0x2ec3df83ab0166))) (q (q (w 0x1f043e187af0026 0x117c14183070f72 0x167c05685e90bd6 0x33bc3e387cd0f6e) (w 0x3ec1a380010016 0x5346078c228167 0x1ee43e08d410756 0x53405382188203)) (q (w 0x15e41db804e814f 0x1d5405387911a3e 0x21f436c85f90176 0x1edc00987bf0202) (w 0x2cc00087b90f82 0x2c3e387cd01f6 0x46c3404f8002 0x2ce6c6804e814f))))))) (q (q (q (q (q (q (w 0x13c2cf80ad1abd 0x2ee6af804e815b 0x14d421086f91521 0xa432989dd0e26) (w 0xa6052853108d6 0x1a6298806915b1 0x3ee05d80010ed1 0x53c1818a150ac5)) (q (w 0xac0848023069a 0xce2015c41304fe 0xd1c015801b00d2 0x1afc1b480bb015a) (w 0x21f436e87190dae 0x2ec47c80b301f6 0x27409a84968057 0x13c000803f095e))) (q (q (w 0xae059802b0176 0x24140b685b30289 0x17ca01fc0011556 0x20b4235865300f2) (w 0x29d41078ae100c2 0x16cc470404f8b3e 0x1e64768be302da 0x21fc4c3800f0395)) (q (w 0x6c08d880511c2 0x3e1a3802b009e 0x17d4402801502e9 0x6c689811b001e) (w 0x3e1a3802b009e 0x17d43b588b10021 0xd9c34d87888023 0x17d400880eb06be)))) (q (q (q (w 0x12d4011891a8023 0x45402b84830c8e 0x5f40088047012a 0x1d4412d812f0ae6) (w 0x3c3178d1309a2 0x1d42008c02b1a2a 0xec402640158b0e 0x23846b480fd0ae6)) (q (w 0x189425b8015025e 0x78c03c87a70606 0x5608d8d130056 0x11e52a84830ea1) (w 0xd7c1b3862b0f11 0x16200ac02b002a 0x15cc2c3812f0e76 0x344c0f187a90ea2))) (q (q (w 0xac1a3801b0236 0xd9c315878a809b 0x542fa804d06be 0x3c008801b008e) (w 0x29c015834701d2 0x12c2fa857a801f 0x3e6af8001001e 0x46000803f0f71)) (q (w 0x3a00ac00100e9 0x29d4328400f8e06 0x11e2098650807f 0x492007c00f0056) (w 0x252c56a402b86ce 0x357c008404d87ee 0x741bc80770036 0x461a3800f08d6))))) (q (q (q (q (w 0x1f343e085310221 0x1f02027c01b1abe 0x201c2958d5f0222 0x3c01d804e80af) (w 0xd1c02b8001068e 0x13e000800f0076 0x322017c02f1919 0x5b4645879f018e)) (q (w 0x284401c84df02f6 0x24c01787bf097e 0x35dc3e08531006a 0x3940ee83ab12f6) (w 0x3c01d87cd009e 0x1a2017cd5f0002 0xf545f44035926a 0x1f3410e80dd030a))) (q (q (w 0xd443e40398f72 0x184262856c806b 0xa0c3b78c950812 0x23a448c839b047e) (w 0x4240b68d1f0d7e 0x1d24187812b0dae 0x6c01c8791076e 0xd1c3e689eb006a)) (q (w 0xe63e083070f72 0x1b4027c21d01e9 0xec3db87c10072 0x357c0178001001e) (w 0xba01cc215005f 0x87a02bc00106fa 0x165c4ce849b0142 0x234403842f0e32)))) (q (q (q (w 0x445783fb0dba 0x11ea02cc88d0152 0xc3d4830f0212 0x3c01d8a7d00b2) (w 0xe42fb83690002 0x281a001c02f00ae 0x143c0028cad047e 0x1be439588cd1232)) (q (w 0x16636b86db0d7e 0x1a9c11e82b108ad 0x13ec1fd83b3059a 0xc1c2d684bf00b2) (w 0xa4388405986d2 0x346402c88810012 0x2a444680030036 0xd1c2fb87f3112e))) (q (q (w 0x3c01d802f14fa 0xe02b80390002 0xbc00185f71155 0x29f403f89c08007) (w 0x4007803b005e 0x27dc5f640038006 0x1c64013821d0aae 0x32f412787310ae6)) (q (w 0x2142cc80131096 0x43ed88310b5a 0x57400d800f011a 0xc0178347109a) (w 0x9e000800f10b2 0x5740098161106d 0xe6a014c001010a 0x185415a862713a2)))))) (q (q (q (q (q (w 0x1afc474872b1232 0xe6183887d0dae 0x1b7c38580df16b9 0x12fc65e87330e62) (w 0x574009801b110a 0x9c04285990072 0x401780030052 0x288a013c347001e)) (q (w 0x1fc41c4029814a 0x7fa01cc00100b6 0x1fc4264057823a 0x2c3c02740598f72) (w 0x38c566404f8756 0xad41fa83a10762 0x21e418384570562 0x1b7c33e89670026))) (q (q (w 0x4c43c80050e66 0x166402c804f00fe 0xe4072802f010a 0x401d8003004e) (w 0x305a001c347001e 0x3c000803b1abe 0x64406640278006 0xbe2ce85a90d06)) (q (w 0x105c11985e501ad 0x3844b884db0636 0x16742fb80a91562 0x401d8c17005e) (w 0xc013859d010a 0x1a92001c347001e 0x6c50e879b0b0e 0x20c40078347013e)))) (q (q (q (w 0x9e001863b0002 0x6c08680cb0efd 0x9c0a288ed14ee 0x20c41838003068e) (w 0x1ec3bf40278002 0x20d421b87990036 0xd7c2f6852b14ea 0x2f454c8bed004e)) (q (w 0x3c00183470002 0x1ccc34e8010804f 0x1e6c0b68d428023 0x12dc00d8a1d11da) (w 0xd1c008861901b2 0x20c4183800f0006 0x201a017c5990002 0x4343bf80398a8e))) (q (q (w 0x5144768a770036 0xc0078347005e 0xbe0008831060e 0x189c5b787990cb1) (w 0xc008861501b2 0x44188307001e 0x16e43b140118b32 0x151c34d89290c72)) (q (w 0x20d404d81388077 0x193434a871301a2 0x212c1a3803b0efe 0x13e0d5801a8077) (w 0xd7c008884b0076 0xc1c0138599005e 0x3c03a88310f72 0x461a380010006))))) (q (q (q (q (w 0x279a013c46b01a5 0x1041c9402f886e 0x9c017879915ae 0x2d2c03a8a99017a) (w 0xd1c0008003001e 0x10653a88348077 0x338a02cc00f0006 0xba036c08f1796)) (q (w 0x256001807994ea 0x4685807b0ef9 0xf4079407b8036 0x1cb436b887b0fca) (w 0x1b0435f83b502fa 0xc1c626804d11da 0x1b4192809500f6 0x16400d811b02ea))) (q (q (w 0x2f432085ad068e 0xf654c800f0006 0x1dd4202853300e5 0x29d4020802f0036) (w 0xf43db8be90f7e 0x2a6405e80110076 0x4001800f00ea 0x1e642f6403b868e)) (q (w 0x2f45a58003004e 0xc00780751532 0x71201ec3470002 0x23c67180d3097e) (w 0x364c094807a8083 0x1042f680950a56 0x402c801b0236 0x3c00180bd068e)))) (q (q (q (w 0x1dd2020c35f1532 0xf40208be900f2 0x2a6401d835f06ce 0xc0078075017a) (w 0xee00883470002 0xc107809103a9 0x10d4024403d801e 0x1145c38225187a)) (q (w 0x11a406a89f70816 0x3c03a803d0b06 0x16641a380010006 0x7c23585ee8083) (w 0x9e001802f004e 0x1e641c985d503a9 0xec0208b6f004e 0x4001800f00ea))) (q (q (w 0x109c0304027868e 0x1243cc8a430c72 0xec0208b6f004e 0x4001800f00ea) (w 0x17c3ec4027868e 0x18ec10787d115ae 0x27dc23f80768083 0x3c00180418082)) (q (w 0x198427a87d8808b 0x83c3e880610c72 0xc02cc01f1926 0x10bc024405f801e) (w 0x1ce001800f00db 0x114039805f1879 0x17e4e8804c808b 0xbc096858b0d49))))))))) (q (q (q (q (q (q (q (w 0x6c41b807b097e 0x137c35240738c76 0x14ac2ea81290f42 0x17c1af85ed0cae) (w 0x18ec039830703ce 0x9c022801b0236 0x3c03a80110076 0x1ce1a380010006)) (q (w 0x22c25f8ced1701 0x278c02f4077906e 0x1c343998077060e 0x6c08d85990162) (w 0x11400f85ef08be 0x1d400880270076 0x184a02fc3470002 0x1cbc4de83ad09d2))) (q (q (w 0x12fc384873512aa 0x20ec41b80770d46 0x196a03bc2970fae 0x4da006c437001a) (w 0x324c0068d93097e 0xd7c1b2836100ee 0x7c2f7845f00be 0x6c08d85990c82)) (q (w 0x4401d8027008a 0x4001800f00ea 0x22d40e9405f868e 0x237c29584650106) (w 0x12fc2508391001a 0x3c001883700f6 0x1de1a3801b0236 0xed41d9872d01e5)))) (q (q (q (w 0x134360887b0fca 0x1dc1838c4d04b2 0x6c08d86410b5a 0x108412e8347008a) (w 0x13600780030092 0x1dc2e983071891 0x195c32d86270a56 0x124210804d06be)) (q (w 0x1cc02f8c3d0bae 0x3c03a80450036 0x441a380010006 0x116013803b0b32) (w 0x10403680591879 0x13631d814a8083 0x1260248cc70941 0x2f9c02ccb150bdd))) (q (q (w 0x12461e801f07ae 0x311c56e8775009a 0x1cc433e86ff0e16 0x6c00284bf0e66) (w 0x1edc3df83070082 0x4401d8027008a 0x4001800f00ea 0x1f42e14011868e)) (q (w 0x4ec2ea84270ca6 0x1d4235801d06f2 0x41a38003001e 0x2a6404a8a3c804f) (w 0x1e1c0078003017a 0x442680c50056 0x3a01dc839060e 0xac3c380030072))))) (q (q (q (q (w 0xc1c000884d018a 0xec2cc804f1072 0x1f04183802710f2 0x403a80111072) (w 0x18ec2114011868e 0x87406e86070a9e 0x403a80110b9e 0x460078003068e)) (q (w 0x11a43338b5501b5 0x166401e40278b06 0xae0078003013e 0x17dc05480290e21) (w 0x9c01580098012 0x302013c0111abe 0x175c2df85bd04de 0x17543ce89208053))) (q (q (w 0x17a404b85eb08fe 0xd1c05582310586 0xc00780111abe 0x5c0ec83568057) (w 0x3c6af85f70152 0x261403140398006 0x10dc2cb8c930936 0x13461e84a10a56)) (q (w 0x2b74597878b0f52 0x1cc437f870b0e32 0x210444084bf197a 0xe400d85990bee) (w 0xac001800f1abe 0xee1a38011004e 0x36fc2ac817f0c51 0x1ea45c085730b2a)))) (q (q (q (w 0x1c2c38c8057165e 0x32f439987310d8e 0x210408f8881097e 0x6c01d85f70fe6) (w 0x9c01585990072 0x27040088d5f068e 0x108a008c0111abe 0x9e2e7860704c6)) (q (w 0x4600780030022 0x2fa2015c07f00e9 0x35dc0268bed03e2 0xe66af80bd1532) (w 0x3c00083470055 0x3c00180010072 0x2e0466040398022 0x1c5b78025001a))) (q (q (w 0x7c1554025809a 0x1cc437f8049187a 0x31c0128c71000a 0xeac4bd8d77009a) (w 0xc0008d5f00b6 0x1600880e5001e 0xbc0f981430d49 0xac002403b8c76)) (q (w 0x3c1a380010072 0x29d401d40058022 0xa653a80288057 0xa451e85f71531) (w 0x4400780030056 0xa6002888d0002 0x964bd80251aed 0xc01280091abd)))))) (q (q (q (q (q (w 0x40088007001e 0xa643e040098052 0x21e425f85f71abe 0xc1c01485990012) (w 0x3940028839111a 0x3c00180270022 0x19fc2678ab8800b 0x3c27280028013)) (q (w 0x2fb2001c005068e 0x354c3da40058282 0x357c000800b0006 0x466af87b4801f) (w 0x966a980030261 0x11ac1bc86530275 0xb7c5b88c30804f 0x9c04180930eb6))) (q (q (w 0x20ac235801d06f2 0x2b5c01b80f0803b 0x16ec6cb40278712 0x1c9c00f8a99010e) (w 0x196432a8a43004e 0x26c50880610c72 0x2b5c393401f8f6a 0x2f42868a9909be)) (q (w 0x2e0402487268053 0x1c242b981b312aa 0x206c54d8aa5016a 0x12fc3da88190002) (w 0x138c403801b1042 0xe443bd402b8006 0x2e04390865b0e4e 0x126403784210b72)))) (q (q (q (w 0x1d6c252802b08be 0x12fc00f80af0052 0x20ac4118c7b0036 0x1ed400e88071042) (w 0x138c000881b1032 0x7e001800f004a 0x2c42013c0270bd9 0xa439681670b32)) (q (w 0x1a5c297852d08ee 0x60c3ab8db5015e 0x7c0418093122a 0x208c4128641004e) (w 0x208400d84bf18f6 0x1ed400e84e3100e 0x3c000881b1032 0x357c6a98003004a))) (q (q (w 0x20d420a8104803b 0x9400e84e4803f 0x2da007cd53001e 0x3e001800f1aa6) (w 0xdea00ec71b0ca1 0x4005800309c6 0x354c0018011001e 0x3a008c703001f)) (q (w 0x96000800b07b2 0xfac00780030031 0x57460b4025804a 0x1e440af8660804f) (w 0x93c551857317ce 0x14c2cc80b9097e 0x23401384e7010a 0x305c2fb87c90f82))))) (q (q (q (q (w 0x3c2d687af0f6a 0x1f343db87b90006 0x9e000800b004a 0x2fa014c5f7001d) (w 0xa040008d770102 0x1ed4007897b0756 0x9460b80270006 0x400580290f92)) (q (w 0xc014882a8017 0xae005802787d6 0xec430989ad1495 0x38c2cc8627161e) (w 0x1e5c0428661017e 0x93c25f85790ae6 0x201c27380131042 0x206c2d6800f09c6))) (q (q (w 0x9404687d30002 0x21201bc003105e 0x9400780370b3a 0x9601580031046) (w 0xbb401283eb0015 0x3a001c0030016 0xa4420400b802a 0x194c076802c802b)) (q (w 0x19c23583790276 0x324c30d8050804b 0x9441a801708ca 0x2c000836c802f) (w 0xb61c1800c8057 0x26643c5810f19e1 0x841ae8162806f 0x152c0168c930506)))) (q (q (q (w 0x220439d84bf006e 0xac00a80290f92 0x4012801709ce 0xc0058033001e) (w 0x88c4b840158022 0x17a4232846f106a 0x167430e850d0012 0x2c0198011002a)) (q (w 0x231403040098006 0x32e40218d5b0c8e 0x8e40908d3501ee 0x1c0ee80331a5e) (w 0x25ec1c183ab1aee 0x1ac5c08062800f 0xb42c58c930952 0x35dc4bd8003001e))) (q (q (w 0xc00580070756 0xc02380010012 0x11c0014001804e 0xe1cb80018002) (w 0x2003c3db0001 0xa2c00040098786 0x3e18c80008017 0x2008c3c90001)) (q (w 0x3624000401587c6 0x961f380008043 0x2013c3a30001 0xe9c0004029874a) (w 0xb65c780008057 0x2019c80b0001 0x24cc00040378cd2 0xe00183bc8073))))))) (q (q (q (q (q (w 0x201dccfd0001 0x31b4000403d9836 0x10e19780008083 0x212a000c0550001) (w 0x82022c81b0f62 0xa445640478e06 0x167c01f859f0bd6 0xde01b803f808e)) (q (w 0x30c31384b311a1 0x17ac28586631b02 0xdc45383690012 0x8cc2cf802110a6) (w 0x17e40038047007e 0x6601080190042 0x6401f808113ed 0xd3a00cc0210e06))) (q (q (w 0x4341b381e90562 0x1ef403487c0806f 0x1c6400387b902ba 0x2c74677887d0dba) (w 0x1c3dc821d01de 0xfe0108a7d0032 0xb400085650bdd 0x12840218cbb0016)) (q (w 0x60cc8437005e 0x20d400b802b0d01 0x8200bc021003e 0x7400fc00706fa) (w 0x2dbc000402b802e 0xb42b980588003 0x279c2508cbb0016 0x220425f83ad0a56)))) (q (q (q (w 0x17dc01b878b0002 0x1a644bb867912aa 0x46c01089050d2e 0x305444640018036) (w 0xfcc3c5800d06be 0x2fc43fe82b90566 0xac00080830bee 0x8400b801b003a)) (q (w 0x142000c03f0032 0x1a0464988c50952 0x2134018806500e2 0xfc003802100ba) (w 0x64403842f0002 0x64010815d01fe 0x1e6a005c001007e 0x114587873f000a))) (q (q (w 0x39c04486990ebe 0x212c25f8a7b05f6 0x8400f821d0026 0x46c0008019000e) (w 0x1601f800b0036 0xfc00080ff0041 0x2cec4ab400d800a 0x37c25f87ad02e2)) (q (w 0x1a5436b887d110a 0x5e08d8007120a 0x184004863d0cc5 0x1ff4587873f1866) (w 0x253443e40098ee2 0x22415c800906d2 0x87400980170106 0x6c08d8005001a))))) (q (q (q (q (w 0x8401f80010016 0x33c61240018032 0x1c00084e30042 0x262fb8020800b) (w 0x93c2b980330ccd 0x6c3e9882312c6 0x2441580131042 0x6440380050b5a)) (q (w 0x600a800109c6 0x15ea002c46f0075 0x401080098bee 0x44071400b800e) (w 0xeac6bb81b50042 0x12a005c0010016 0x84000800b0bf2 0x28a000c025000e))) (q (q (w 0x19fc2138b5b01f2 0x167445487ab0082 0x2e00080150042 0x3c28e84330b8d) (w 0x2c01c80050082 0x11c002c0010b3a 0x22940148c928017 0x2f4a006c0010696)) (q (w 0x257c303814f0046 0x36040138a14801f 0x3400784ab0ac6 0x1f32006c0050002) (w 0x3e3da87c1006a 0x4577803d1149 0x4e009800a802f 0x5c01e83590aad)))) (q (q (q (w 0x40b988a50ea2 0x840028768802f 0x31ac03482448033 0x1b5c36e86bf0e32) (w 0xa00ec36910fa 0xdcc1b78cb5052e 0x15cc4cf8557146a 0x4427586670ac6)) (q (w 0x5c0008797029a 0x3602000c8250fa6 0x15e458183b10e52 0x208c0028001034e) (w 0x5c00689631042 0xb44611875a8003 0x23e400e80010596 0x8400c800d0036))) (q (w 0x2c00b8013000a 0x3c006801a8003 0x5c00087b919de 0x22000c0150016) (w 0x35dc01080110132 0x380250002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1958 103)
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
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4018,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z796,(R u95 Z1637 95),(R u55 Z2866 55)⟩,⟨⟨(R Z298 u66 66),Z4129,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1021,(R u98 Z1938 98),Z3385⟩,⟨Z497,Z1231,(R u98 Z2160 98),Z3724⟩,⟨Z638,Z1428,Z2362,Z3926⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z862 65) 82),Z1746,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u103 Z341 103),Z4150,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u82 Z1103 82),Z2028,Z3489⟩,⟨Z541,Z1286,(R Z2218 u111 111),Z3769⟩,⟨Z668,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3951⟩⟩,⟨⟨⟨Z184,Z4061,Z184,Z184⟩,Z926,(R u34 Z1810 34),Z3071⟩,⟨Z399,(R u95 Z1163 95),Z2077,Z3574⟩,⟨Z565,(R u82 Z1331 82),Z2253,Z3860⟩,⟨Z720,Z1532,(R Z2643 u119 119),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4091,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z972 18),(R (R Z1875 u39 39) u53 53),(R (R u126 (R (R Z3224 u118 118) u125 125) 126) u128 128)⟩,⟨(R u65 Z443 65),Z1205,(R Z2116 u97 97),Z3620⟩,⟨Z612,Z1395,Z2307,Z3904⟩,⟨Z779,(R u127 (R u95 Z1589 95) 127),Z2696,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2907 u118 118) u119 119) u128 128)⟩,⟨⟨Z308,(R Z4134 u112 112),Z308,Z308⟩,Z1057,(R u103 Z1985 103),Z3432⟩,⟨Z512,Z1251,Z2170,Z3737⟩,⟨Z650,Z1436,(R u126 Z2374 126),Z3934⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R Z900 u2 2) 18),(R u103 Z1779 103),Z2968⟩,⟨⟨(R u103 Z346 103),Z4162,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u82 Z1119 82),(R u103 Z2041 103),Z3496⟩,⟨Z545,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3823⟩,⟨Z694,Z1478,(R u98 (R u82 Z2583 82) 98),Z3957⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4068,(R Z191 u66 66),(R Z191 u66 66)⟩,Z940,(R u98 Z1826 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z404,(R Z1178 u119 119),Z2094,Z3589⟩,⟨Z591,(R Z1362 u31 31),Z2265,Z3866⟩,⟨Z724,(R u126 Z1536 126),Z2652,Z3977⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4114,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z986 18),(R u117 Z1886 117),(R u126 (R (R Z3228 u118 118) u125 125) 126)⟩,⟨(R u65 Z450 65),Z1215,(R u34 Z2131 34),Z3639⟩,⟨Z616,Z1401,(R (R Z2323 u111 111) u125 125),Z3911⟩,⟨Z783,(R u127 (R u95 Z1597 95) 127),(R (R (R (R u117 Z2747 117) u118 118) u119 119) u125 125),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,Z820,(R u34 Z1719 34),Z2922⟩,⟨⟨Z328,(R Z4139 u112 112),Z328,Z328⟩,(R u117 Z1065 117),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3452⟩,⟨Z522,Z1267,(R (R Z2193 u47 47) u59 59),Z3756⟩,⟨Z656,Z1440,(R (R Z2456 u47 47) u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),(R u103 Z1790 103),Z2994⟩,⟨Z378,(R u55 Z1136 55),Z2053,Z3509⟩,⟨Z551,(R u18 Z1306 18),Z2229,Z3840⟩,⟨Z704,Z1500,(R u55 Z2601 55),Z3962⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4072,(R u1 Z205 1),(R u1 Z205 1)⟩,Z953,(R u98 Z1836 98),Z3113⟩,⟨(R u1 Z411 1),Z1190,Z2102,Z3596⟩,⟨Z599,(R (R Z1367 u31 31) u59 59),(R Z2272 u112 112),Z3895⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1541 126),Z2679,Z3982⟩⟩,⟨⟨⟨Z262,Z4118,Z262,Z262⟩,(R u82 Z999 82),(R u117 Z1898 117),Z3324⟩,⟨Z472,Z1222,(R u34 Z2137 34),Z3661⟩,⟨Z622,Z1411,(R (R Z2328 u111 111) u125 125),Z3916⟩,⟨Z787,Z1606,(R (R (R u117 Z2751 117) u118 118) u125 125),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,(R u18 Z1081 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3463⟩,⟨Z530,Z1280,Z2200,Z3762⟩,⟨Z663,Z1453,Z2488,Z3945⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4056 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z912 82),Z1799,(R u126 Z3003 126)⟩,⟨Z387,(R u55 Z1148 55),Z2065,Z3553⟩,⟨Z558,(R u82 Z1323 82),Z2240,Z3849⟩,⟨Z715,Z1508,Z2623,Z3966⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4077,(R u1 Z213 1),(R u1 Z213 1)⟩,Z964,(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1197,(R Z2111 u97 97),Z3615⟩,⟨Z605,(R u95 Z1379 95),(R (R Z2297 u47 47) u61 61),Z3900⟩,⟨(R u95 Z767 95),Z1547,Z2690,Z3986⟩⟩,⟨⟨⟨Z287,(R Z4124 u112 112),Z287,Z287⟩,(R u82 Z1009 82),(R u34 Z1916 34),Z3333⟩,⟨Z488,Z1226,(R u98 Z2152 98),Z3716⟩,⟨Z632,Z1423,Z2333,Z3922⟩,⟨Z792,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2824 55) 63),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4019,(R u65 Z24 65),(R u65 Z24 65)⟩,Z797,(R u95 Z1640 95),(R u55 Z2869 55)⟩,⟨⟨Z300,Z4130,Z300,Z300⟩,Z1023,(R u98 Z1942 98),Z3399⟩,⟨Z498,Z1235,(R u98 Z2161 98),Z3730⟩,⟨Z645,Z1430,(R u126 Z2363 126),Z3929⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4041 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z864 65) 82),(R Z1769 u39 39),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u103 Z342 103),Z4154,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u82 Z1107 82),Z2029,Z3491⟩,⟨Z542,Z1287,(R (R Z2219 u111 111) u123 123),Z3773⟩,⟨Z669,(R u95 Z1474 95),(R u34 (R u18 Z2557 18) 34),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z185,Z4062,Z185,Z185⟩,Z934,(R u34 Z1811 34),Z3087⟩,⟨Z400,(R u95 Z1166 95),Z2088,Z3575⟩,⟨Z584,(R u82 Z1332 82),Z2257,Z3861⟩,⟨Z721,(R u126 Z1533 126),(R (R Z2645 u119 119) u123 123),Z3973⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4095,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z974 18),(R u103 Z1880 103),(R (R u126 (R (R Z3225 u118 118) u125 125) 126) u128 128)⟩,⟨(R u65 Z446 65),Z1211,Z2117,Z3632⟩,⟨Z613,Z1398,Z2309,Z3907⟩,⟨Z780,(R u127 (R u95 Z1592 95) 127),Z2697,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4025 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z814,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2909 u118 118) u119 119) u128 128)⟩,⟨⟨Z314,(R Z4135 u112 112),Z314,Z314⟩,(R u117 Z1058 117),(R u103 Z1988 103),Z3434⟩,⟨Z513,Z1259,Z2174,Z3739⟩,⟨Z651,Z1437,(R u126 Z2375 126),Z3936⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z901 82),Z1780,(R Z2990 u62 62)⟩,⟨⟨Z347,Z4163,Z347,Z347⟩,(R Z1126 u118 118),(R u103 Z2043 103),Z3498⟩,⟨Z546,(R u18 Z1302 18),Z2223,Z3833⟩,⟨Z695,(R u95 Z1484 95),(R u98 (R u82 Z2587 82) 98),Z3958⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,Z950,(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z405,Z1182,Z2096,Z3591⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),Z2269,Z3868⟩,⟨(R (R Z747 u31 31) u47 47),Z1538,Z2664,Z3978⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4115 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z995,(R u117 (R u103 Z1892 103) 117),Z3317⟩,⟨(R u65 Z452 65),Z1216,(R u34 Z2132 34),Z3641⟩,⟨Z617,Z1404,(R Z2324 u111 111),Z3912⟩,⟨Z784,(R u127 (R u95 Z1598 95) 127),(R (R (R (R u117 Z2748 117) u118 118) u119 119) u125 125),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4030,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z827 u112 112),(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z329,Z4141,Z329,Z329⟩,(R u117 Z1069 117),(R (R u103 Z2006 103) u111 111),Z3456⟩,⟨Z524,Z1268,(R (R Z2195 u47 47) u59 59),Z3758⟩,⟨Z657,Z1441,(R (R Z2458 u47 47) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),(R u103 Z1791 103),Z2995⟩,⟨Z380,(R u55 Z1139 55),Z2056,Z3524⟩,⟨Z554,(R u82 Z1316 82),Z2230,Z3841⟩,⟨Z705,Z1501,(R u55 Z2606 55),Z3963⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4073,(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,(R u98 Z1837 98),Z3117⟩,⟨(R u1 Z414 1),Z1191,Z2103,Z3602⟩,⟨Z600,Z1370,(R Z2274 u112 112),Z3896⟩,⟨Z761,(R u126 Z1542 126),Z2680,Z3983⟩⟩,⟨⟨⟨Z275,Z4120,Z275,Z275⟩,(R u82 Z1000 82),Z1905,Z3325⟩,⟨(R Z483 u2 2),Z1223,(R u98 Z2145 98),Z3666⟩,⟨Z625,Z1412,Z2329,Z3918⟩,⟨Z789,(R Z1627 u31 31),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2946⟩,⟨⟨(R u103 Z333 103),Z4147,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1082 18),Z2011,Z3465⟩,⟨Z531,Z1282,Z2205,Z3763⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),(R Z2511 u53 53),Z3946⟩⟩,⟨⟨⟨Z172,Z4057,Z172,Z172⟩,(R u82 Z914 82),(R u34 Z1800 34),(R u126 Z3004 126)⟩,⟨Z391,(R u95 Z1157 95),Z2067,Z3559⟩,⟨Z559,(R u82 Z1325 82),Z2242,Z3854⟩,⟨Z716,Z1514,Z2624,Z3967⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4081,(R u65 Z221 65),(R u65 Z221 65)⟩,Z966,(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1199,(R Z2112 u97 97),Z3616⟩,⟨Z606,(R u95 Z1384 95),(R (R Z2299 u47 47) u61 61),Z3901⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1583 95) 127),Z2691,Z3987⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u82 Z1010 82),(R u34 Z1918 34),Z3337⟩,⟨Z489,Z1227,(R u98 Z2154 98),Z3718⟩,⟨Z633,Z1424,Z2344,Z3923⟩,⟨Z793,(R (R Z1631 u31 31) u64 64),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,Z1643,Z2904⟩,⟨⟨Z302,Z4131,Z302,Z302⟩,(R Z1046 u53 53),(R u98 Z1944 98),Z3412⟩,⟨(R Z509 u66 66),Z1236,(R u98 Z2163 98),Z3733⟩,⟨Z646,Z1432,Z2364,Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z866 65) 82),(R u103 Z1777 103),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u103 Z344 103),Z4155,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u82 Z1113 82),Z2031,Z3493⟩,⟨Z543,Z1288,(R Z2220 u123 123),Z3799⟩,⟨Z670,(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3954⟩⟩,⟨⟨⟨Z187,Z4063,Z187,Z187⟩,Z935,(R u34 Z1812 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z401,(R u95 Z1169 95),Z2091,Z3578⟩,⟨Z588,Z1337,Z2258,Z3863⟩,⟨Z722,Z1534,(R (R Z2646 u119 119) u123 123),Z3974⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4097,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z981 18),(R u117 (R u103 Z1881 103) 117),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R u65 Z447 65),Z1212,(R u34 Z2119 34),Z3633⟩,⟨Z614,Z1399,Z2311,Z3908⟩,⟨Z781,(R u127 (R u95 Z1594 95) 127),Z2699,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,Z815,(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z317,(R Z4137 u112 112),Z317,Z317⟩,(R u117 Z1059 117),(R u103 Z1991 103),Z3437⟩,⟨Z518,Z1260,Z2185,Z3741⟩,⟨Z652,Z1438,(R Z2377 u112 112),Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z902 82),Z1781,(R Z2991 u62 62)⟩,⟨⟨Z353,Z4165,Z353,Z353⟩,Z1129,(R u103 Z2044 103),Z3500⟩,⟨Z547,(R u18 Z1303 18),Z2224,Z3835⟩,⟨Z702,(R u95 Z1487 95),Z2594,Z3959⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4070 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,Z951,(R u98 Z1828 98),Z3111⟩,⟨Z406,Z1184,Z2097,Z3593⟩,⟨Z594,(R (R Z1364 u31 31) u59 59),(R Z2270 u112 112),Z3875⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1539 126),Z2670,Z3979⟩⟩,⟨⟨⟨Z244,Z4116,Z244,Z244⟩,(R u82 Z997 82),(R u103 Z1893 103),Z3318⟩,⟨Z455,Z1217,(R u34 Z2134 34),Z3644⟩,⟨Z618,Z1406,(R (R Z2325 u111 111) u125 125),Z3914⟩,⟨Z785,(R u127 (R u95 Z1599 95) 127),(R (R (R u117 Z2749 117) u118 118) u119 119),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z828 u112 112),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u103 Z330 103),Z4142,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1070,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3460⟩,⟨Z525,Z1271,(R (R Z2196 u47 47) u59 59),Z3759⟩,⟨Z658,Z1442,(R (R Z2459 u47 47) u64 64),Z3943⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,(R u82 Z909 82),Z1792,(R u126 Z2997 126)⟩,⟨Z382,(R u55 Z1142 55),(R Z2063 u112 112),Z3525⟩,⟨Z556,(R u82 Z1319 82),Z2233,Z3847⟩,⟨Z706,Z1502,(R u55 Z2607 55),Z3964⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4075,(R u1 Z207 1),(R u1 Z207 1)⟩,Z962,(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1192,Z2106,Z3613⟩,⟨Z601,(R u95 Z1372 95),(R Z2275 u112 112),Z3897⟩,⟨(R u95 Z762 95),(R u126 Z1545 126),Z2681,Z3984⟩⟩,⟨⟨⟨Z277,Z4121,Z277,Z277⟩,(R u82 Z1007 82),(R u34 Z1906 34),Z3327⟩,⟨(R Z484 u2 2),Z1224,(R u98 Z2148 98),Z3670⟩,⟨Z628,Z1413,Z2330,Z3919⟩,⟨Z790,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2958⟩,⟨⟨(R u103 Z335 103),Z4148,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u18 Z1087 18),Z2025,Z3467⟩,⟨Z532,Z1283,Z2211,Z3764⟩,⟨Z665,(R (R Z1470 u31 31) u61 61),(R u117 Z2525 117),Z3947⟩⟩,⟨⟨⟨Z175,Z4058,Z175,Z175⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),(R u126 Z3010 126)⟩,⟨Z395,Z1158,Z2070,Z3560⟩,⟨Z560,(R u82 Z1328 82),Z2247,Z3858⟩,⟨Z718,(R Z1525 u62 62),(R (R Z2641 u119 119) u123 123),Z3970⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4083,(R u65 Z225 65),(R u65 Z225 65)⟩,Z970,Z1850,(R Z3123 u128 128)⟩,⟨(R u65 Z440 65),Z1200,(R Z2114 u97 97),Z3618⟩,⟨Z607,(R Z1391 u123 123),(R (R Z2300 u47 47) u61 61),Z3902⟩,⟨Z777,(R u127 (R u95 Z1586 95) 127),Z2692,Z3988⟩⟩,⟨⟨⟨Z293,Z4126,Z293,Z293⟩,(R u82 Z1011 82),(R u98 Z1932 98),Z3339⟩,⟨Z491,Z1228,(R u98 Z2157 98),Z3719⟩,⟨Z634,Z1426,(R Z2355 u62 62),Z3924⟩,⟨Z794,(R u95 Z1633 95),Z2859,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,Z805,(R Z1658 u128 128),(R (R (R Z2906 u118 118) u119 119) u128 128)⟩,⟨⟨Z305,(R Z4133 u112 112),Z305,Z305⟩,(R u117 Z1053 117),(R u98 Z1949 98),Z3417⟩,⟨(R Z510 u66 66),Z1248,Z2166,Z3735⟩,⟨Z648,Z1433,(R u126 Z2365 126),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z891 18),(R u103 Z1778 103),Z2965⟩,⟨⟨(R u103 Z345 103),Z4156,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u82 Z1114 82),(R u103 Z2040 103),Z3495⟩,⟨Z544,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3821⟩,⟨Z671,(R u95 Z1476 95),(R u98 (R u82 Z2577 82) 98),Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4065,(R Z190 u66 66),(R Z190 u66 66)⟩,Z937,(R u34 Z1815 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z403,(R u95 Z1172 95),Z2093,Z3579⟩,⟨Z590,Z1341,Z2259,Z3864⟩,⟨Z723,(R u126 Z1535 126),Z2647,Z3975⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4099,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z982 18),(R u103 Z1882 103),(R (R u126 (R (R Z3227 u118 118) u125 125) 126) u128 128)⟩,⟨(R u65 Z449 65),Z1214,(R u34 Z2125 34),Z3637⟩,⟨Z615,Z1400,Z2320,(R Z3909 u112 112)⟩,⟨Z782,(R u127 (R u95 Z1595 95) 127),(R u117 Z2745 117),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4027,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z817,(R u34 (R u1 Z1669 1) 34),Z2912⟩,⟨⟨(R Z323 u39 39),(R Z4138 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u117 Z1064 117),(R u103 Z1997 103),Z3439⟩,⟨Z519,Z1265,(R (R Z2191 u47 47) u59 59),Z3746⟩,⟨Z653,Z1439,Z2448,Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z903 82),(R u103 Z1789 103),(R u126 Z2992 126)⟩,⟨Z363,(R u55 Z1133 55),(R u103 Z2047 103),Z3505⟩,⟨Z548,(R u18 Z1305 18),Z2228,Z3837⟩,⟨Z703,(R Z1498 u125 125),(R u55 Z2600 55),Z3961⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4071,(R u1 Z200 1),(R u1 Z200 1)⟩,Z952,(R u98 Z1829 98),Z3112⟩,⟨(R u1 Z408 1),Z1187,Z2100,Z3595⟩,⟨Z595,(R (R Z1366 u31 31) u59 59),(R Z2271 u112 112),Z3881⟩,⟨(R (R Z749 u31 31) u47 47),Z1540,Z2678,Z3981⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,(R u82 Z998 82),(R u117 (R u103 Z1894 103) 117),Z3321⟩,⟨Z460,Z1218,(R u34 Z2135 34),Z3651⟩,⟨Z621,Z1407,(R (R Z2326 u111 111) u125 125),Z3915⟩,⟨Z786,(R u95 Z1600 95),(R (R (R (R u117 Z2750 117) u118 118) u119 119) u125 125),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z331,Z4145,Z331,Z331⟩,Z1076,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3462⟩,⟨Z529,Z1277,Z2198,Z3760⟩,⟨Z659,Z1447,(R (R Z2460 u47 47) u64 64),Z3944⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,(R u82 Z910 82),(R Z1796 u97 97),(R u126 Z2998 126)⟩,⟨Z383,(R u55 Z1145 55),Z2064,Z3546⟩,⟨Z557,(R u82 Z1322 82),Z2235,Z3848⟩,⟨Z714,Z1503,(R u55 Z2613 55),Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4076,(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z423 1),Z1196,Z2109,Z3614⟩,⟨Z604,(R u95 Z1373 95),Z2276,Z3899⟩,⟨(R u95 Z764 95),(R u126 Z1546 126),Z2682,Z3985⟩⟩,⟨⟨⟨Z282,Z4122,Z282,Z282⟩,(R u82 Z1008 82),(R u34 Z1910 34),Z3328⟩,⟨Z486,Z1225,(R u98 Z2151 98),Z3697⟩,⟨Z630,Z1414,Z2331,Z3921⟩,⟨Z791,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u103 Z336 103),Z4149,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u18 Z1088 18),Z2026,Z3488⟩,⟨Z539,Z1285,(R (R Z2217 u111 111) u123 123),Z3765⟩,⟨Z667,(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),Z3950⟩⟩,⟨⟨⟨Z176,Z4059,Z176,Z176⟩,Z917,(R u34 Z1803 34),Z3015⟩,⟨Z396,(R u95 Z1160 95),Z2076,Z3572⟩,⟨Z564,(R u82 Z1329 82),Z2252,Z3859⟩,⟨Z719,(R u126 Z1530 126),(R (R Z2642 u119 119) u123 123),Z3971⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4085 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z971 18),Z1852,(R u126 Z3222 126)⟩,⟨(R u65 Z441 65),Z1202,(R Z2115 u97 97),Z3619⟩,⟨Z611,Z1394,(R (R Z2302 u47 47) u61 61),Z3903⟩,⟨Z778,(R u127 (R u95 Z1588 95) 127),Z2693,Z3991⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4127,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1936 98),Z3359⟩,⟨Z492,Z1229,(R u98 Z2158 98),Z3722⟩,⟨Z637,Z1427,(R u126 Z2361 126),Z3925⟩,⟨Z795,(R u95 Z1634 95),(R u55 Z2865 55),Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
